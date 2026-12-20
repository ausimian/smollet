#!/usr/bin/env python3
"""Record smoltcp 0.14.0's TCP socket tests as smollet test vectors.

Downloads smoltcp 0.14.0 from crates.io, checks it against a pinned SHA-256,
overlays the recorder (recorder/vectors.rs and recorder/smoltcp.patch), runs
the crate's TCP socket tests with SMOLTCP_VECTOR_DIR set, and writes one JSON
vector per test plus index.json for each feature set: the IPv4 set to
Tests/vectors/tcp, the IPv6 set to Tests/vectors/tcp-ipv6. See
oracle/README.md.

    python3 oracle/generate.py                # rewrite the vectors of both sets
    python3 oracle/generate.py ipv6           # rewrite one set's
    python3 oracle/generate.py --check        # fail if either set's vectors are stale
    python3 oracle/generate.py --edit           # unpack a copy to change the recorder in
    python3 oracle/generate.py --update-patch   # save that copy's edits as the recorder

Needs Python 3.9+, cargo, `patch`, and network access to static.crates.io on
the first run. Standard library only.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

CRATE = "smoltcp"
VERSION = "0.14.0"
SHA256 = "b6f8b28ad56c6e35524a37dd492af5d1a47e31e1a4d175cd12f89c075f01980f"
URL = f"https://static.crates.io/crates/{CRATE}/{CRATE}-{VERSION}.crate"

# smoltcp's own medium and protocol for the tests, plus Reno (ADR 0002). With
# Reno enabled and CUBIC not, every socket starts with Reno. The IPv6 set
# swaps proto-ipv4 for proto-ipv6 (ADR 0012), and the tests then use fe80::1
# and fe80::2 with a base MSS of 1440 in place of 192.168.1.1 and 192.168.1.2
# with 1460.
FEATURES = {
    "ipv4": ["std", "medium-ip", "proto-ipv4", "socket-tcp", "socket-tcp-reno"],
    "ipv6": ["std", "medium-ip", "proto-ipv6", "socket-tcp", "socket-tcp-reno"],
}
TEST_FILTER = "socket::tcp::test::"

INDEX_FORMAT = "smollet.tcp_vector_index"
INDEX_VERSION = 1

# Caveats on tests that have a vector, checked against the test list.
NOTES = {
    "test_announce_window_after_read": (
        "also asserts the internal window_to_update(), which the vector "
        "does not record"
    ),
    "test_set_hop_limit_zero": (
        "panics in set_hop_limit(Some(0)), which the vector does not record"
    ),
}

ORACLE = Path(__file__).resolve().parent
ROOT = ORACLE.parent
WORK = ORACLE / "work"
OUT = {
    "ipv4": ROOT / "Tests" / "vectors" / "tcp",
    "ipv6": ROOT / "Tests" / "vectors" / "tcp-ipv6",
}


def fetch_crate() -> Path:
    WORK.mkdir(exist_ok=True)
    crate = WORK / f"{CRATE}-{VERSION}.crate"
    if not crate.exists():
        print(f"downloading {URL}", file=sys.stderr)
        with urllib.request.urlopen(URL) as response:
            data = response.read()
        partial = crate.with_suffix(".part")
        partial.write_bytes(data)
        partial.rename(crate)
    digest = hashlib.sha256(crate.read_bytes()).hexdigest()
    if digest != SHA256:
        sys.exit(f"{crate}: sha256 {digest}, expected {SHA256}")
    return crate


BUILD = WORK / "build"
EDIT = WORK / "edit"


def extract(crate: Path, parent: Path) -> Path:
    """Unpack the crate into `parent`, returning its root."""
    parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(crate) as archive:
        prefix = f"{CRATE}-{VERSION}/"
        for member in archive.getmembers():
            if not member.name.startswith(prefix) or ".." in Path(member.name).parts:
                sys.exit(f"unexpected path in crate: {member.name}")
            if not (member.isfile() or member.isdir()):
                sys.exit(f"unexpected entry type in crate: {member.name}")
        if hasattr(tarfile, "data_filter"):
            archive.extractall(parent, filter="data")
        else:
            archive.extractall(parent)
    return parent / f"{CRATE}-{VERSION}"


def unpack(crate: Path, parent: Path) -> tuple:
    """Unpack a fresh copy of the crate into `parent` and overlay the recorder."""
    if parent.exists():
        shutil.rmtree(parent)
    source = extract(crate, parent)
    pristine_tests = list_tests((source / "src/socket/tcp.rs").read_text())
    shutil.copy(ORACLE / "recorder/vectors.rs", source / "src/socket/tcp/vectors.rs")
    subprocess.run(
        ["patch", "-p1", "--quiet", "--forward", "-i", str(ORACLE / "recorder/smoltcp.patch")],
        cwd=source,
        check=True,
    )
    return source, pristine_tests


def list_tests(text: str) -> list:
    """Every `#[test]` in the socket test module, with the features it needs
    and whether it expects a panic, from the pristine source."""
    module = text[text.index("\nmod test {\n") :]
    tests = []
    attributes = []
    for line in module.splitlines():
        stripped = line.strip()
        if stripped.startswith("#["):
            attributes.append(stripped)
            continue
        match = re.match(r"fn (test_\w+)\(", stripped)
        if match and "#[test]" in attributes:
            features = [
                feature
                for attribute in attributes
                for feature in re.findall(r'cfg\(feature = "([^"]+)"\)', attribute)
            ]
            panics = any(a.startswith("#[should_panic") for a in attributes)
            tests.append({"test": match.group(1), "features": features, "panics": panics})
        if stripped and not stripped.startswith("//"):
            attributes = []
    return tests


def edit(crate: Path) -> None:
    """Unpack a copy of the crate with the recorder, to edit the recorder in.
    Generating never touches it, so edits survive until --update-patch."""
    if EDIT.exists():
        sys.exit(f"{EDIT} exists: save its edits with --update-patch, or delete it")
    source, _ = unpack(crate, EDIT)
    print(f"edit the recorder in {source.relative_to(ROOT)}, then run --update-patch")


def update_patch(crate: Path) -> None:
    """Save the edits made to the copy --edit unpacked as the recorder: its
    vectors.rs, and a patch for everything else."""
    source = EDIT / f"{CRATE}-{VERSION}"
    if not source.exists():
        sys.exit(f"{source} does not exist: run --edit first")
    with tempfile.TemporaryDirectory(dir=WORK) as scratch:
        pristine = extract(crate, Path(scratch))
        result = subprocess.run(
            ["diff", "-ruN", "-x", "target", "-x", "vectors.rs", "-x", "Cargo.lock",
             str(pristine), str(source)],
            capture_output=True, text=True,
        )
        if result.returncode not in (0, 1):
            sys.exit(result.stderr)
        lines = []
        for line in result.stdout.splitlines(keepends=True):
            if line.startswith("diff "):
                continue
            for marker, root, side in (("--- ", pristine, "a"), ("+++ ", source, "b")):
                if line.startswith(marker + str(root) + "/"):
                    path = line[len(marker) + len(str(root)) + 1 :].split("\t")[0].rstrip("\n")
                    line = f"{marker}{side}/{path}\n"
            lines.append(line)
    (ORACLE / "recorder/smoltcp.patch").write_text("".join(lines))
    shutil.copy(source / "src/socket/tcp/vectors.rs", ORACLE / "recorder/vectors.rs")
    print("updated oracle/recorder")


def cargo(source: Path, features: list, *args: str, env=None) -> str:
    command = [
        "cargo", "test", "--lib", "--no-default-features",
        "--features", ",".join(features), TEST_FILTER, *args,
    ]
    environment = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "target"))
    environment.update(env or {})
    result = subprocess.run(command, cwd=source, env=environment, capture_output=True, text=True)
    if result.returncode != 0:
        sys.stderr.write(result.stdout + result.stderr)
        sys.exit("cargo test failed")
    return result.stdout


def record(source: Path, pristine_tests: list, features: list, out: Path) -> None:
    listed = cargo(source, features, "--", "--list")
    compiled = {
        line.split("::")[-1].removesuffix(": test")
        for line in listed.splitlines()
        if line.endswith(": test")
    }
    cargo(source, features, "--", "--test-threads=1", env={"SMOLTCP_VECTOR_DIR": str(out)})

    unknown = set(NOTES) - {t["test"] for t in pristine_tests}
    if unknown:
        sys.exit(f"notes name tests that do not exist: {sorted(unknown)}")

    entries = []
    for t in pristine_tests:
        name = t["test"]
        has_vector = (out / f"{name}.json").exists()
        entry = {"test": name, "vector": has_vector}
        if name not in compiled:
            missing = [f for f in t["features"] if f not in features]
            entry["note"] = f"compiled out: needs {', '.join(missing) or 'another feature set'}"
        elif not has_vector:
            entry["note"] = "builds no socket through the test harness"
        elif name in NOTES:
            entry["note"] = NOTES[name]
        if t["panics"]:
            entry["panics"] = True
        entries.append(entry)

    extra = {p.stem for p in out.glob("*.json")} - {t["test"] for t in pristine_tests}
    if extra:
        sys.exit(f"vectors for tests not in the index: {sorted(extra)}")

    index = {
        "format": INDEX_FORMAT,
        "version": INDEX_VERSION,
        "crate": f"{CRATE} {VERSION}",
        "sha256": SHA256,
        "features": features,
        "tests": entries,
    }
    lines = ",\n".join(json.dumps(e, separators=(",", ":")) for e in entries)
    header = json.dumps({k: v for k, v in index.items() if k != "tests"}, separators=(",", ":"))
    (out / "index.json").write_text(header[:-1] + ',"tests":[\n' + lines + "\n]}\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument(
        "sets", nargs="*", metavar="SET",
        help=f"the feature sets to record or check: {', '.join(FEATURES)} (default: all)",
    )
    parser.add_argument("--check", action="store_true", help="fail if the vectors are stale")
    parser.add_argument(
        "--edit", action="store_true", help="unpack a copy of the crate to edit the recorder in"
    )
    parser.add_argument(
        "--update-patch", action="store_true", help="save the edited copy's changes as the recorder"
    )
    args = parser.parse_args()
    unknown = [name for name in args.sets if name not in FEATURES]
    if unknown:
        parser.error(f"unknown feature set {', '.join(unknown)}: choose from {', '.join(FEATURES)}")

    crate = fetch_crate()
    if args.edit:
        edit(crate)
        return
    if args.update_patch:
        update_patch(crate)
        return
    sets = list(dict.fromkeys(args.sets)) or list(FEATURES)
    source, pristine_tests = unpack(crate, BUILD)
    stale_sets = []
    for name in sets:
        target = OUT[name]
        with tempfile.TemporaryDirectory(dir=WORK) as scratch:
            out = Path(scratch)
            record(source, pristine_tests, FEATURES[name], out)
            if args.check:
                fresh = {p.name: p.read_bytes() for p in out.iterdir()}
                committed = (
                    {p.name: p.read_bytes() for p in target.iterdir()} if target.exists() else {}
                )
                stale = sorted(
                    n for n in fresh.keys() | committed.keys() if fresh.get(n) != committed.get(n)
                )
                if stale:
                    print(f"{name}: stale vectors ({len(stale)}): {', '.join(stale[:10])}")
                    stale_sets.append(name)
                else:
                    print(f"{name}: {len(fresh)} files up to date")
            else:
                if target.exists():
                    shutil.rmtree(target)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copytree(out, target)
                print(f"{name}: wrote {len(list(target.iterdir()))} files to {target.relative_to(ROOT)}")
    if stale_sets:
        sys.exit(f"stale vectors in {', '.join(stale_sets)}")


if __name__ == "__main__":
    main()
