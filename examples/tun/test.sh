#!/bin/sh
# End-to-end test of smollet against the kernel's TCP over a TUN device, on
# macOS or Linux. Run it as root from examples/tun after `lake build`:
#
#   sudo ./test.sh [BYTES]
#
# 1. smollet serves: the kernel pings smollet's address, then sends BYTES
#    (4 MiB) to its echo server and checks the echo.
# 2. smollet connects: it sends BYTES to an echo server on the kernel's
#    address and checks the echo.
set -eu

cd "$(dirname "$0")"
BIN=.lake/build/bin/tun
BYTES=${1:-4194304}
ADDR=10.200.0.2
LOG=$(mktemp)
trap 'kill $(jobs -p) 2>/dev/null || true; rm -f "$LOG"' EXIT

# Wait up to 10 s for a line matching $2 in file $1.
wait_for() {
  i=0
  until grep -q "$2" "$1"; do
    i=$((i + 1))
    if [ $i -gt 100 ]; then echo "test.sh: timed out waiting for '$2'" >&2; cat "$1" >&2; exit 1; fi
    sleep 0.1
  done
}

echo "== smollet serves, the kernel connects"
"$BIN" --count 1 serve 7 >"$LOG" 2>&1 &
TUN=$!
wait_for "$LOG" "listening"
ping -c 3 "$ADDR"
python3 echo.py client "$ADDR" 7 "$BYTES"
wait $TUN
cat "$LOG"

echo "== smollet connects, the kernel serves"
python3 echo.py server 7777 >"$LOG" 2>&1 &
ECHO=$!
wait_for "$LOG" "listening"
"$BIN" connect 7777 "$BYTES"
wait $ECHO
cat "$LOG"

echo "test.sh: passed"
