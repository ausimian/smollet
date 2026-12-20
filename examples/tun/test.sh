#!/bin/sh
# End-to-end test of smollet against the kernel's TCP over a TUN device, on
# macOS or Linux, over IPv4 and IPv6. Run it as root from examples/tun after
# `lake build`:
#
#   sudo ./test.sh [BYTES]
#
# 1. smollet serves on [::]: the kernel pings smollet's IPv4 and IPv6
#    addresses, then sends BYTES (4 MiB) to its echo server over each
#    family and checks the echo.
# 2. smollet connects: it sends BYTES to an echo server on the kernel's
#    IPv4 address, then on its IPv6 one, and checks the echo.
#
# The kernel must have IPv6 enabled for the device (on Linux,
# net.ipv6.conf.default.disable_ipv6 = 0).
set -eu

cd "$(dirname "$0")"
BIN=.lake/build/bin/tun
BYTES=${1:-4194304}
ADDR=10.200.0.2
ADDR6=fd00:200::2
LOG=$(mktemp)
trap 'kill $(jobs -p) 2>/dev/null || true; rm -f "$LOG"' EXIT

if [ "$(uname)" = Darwin ]; then PING6=ping6; else PING6="ping -6"; fi

# Wait up to 10 s for a line matching $2 in file $1.
wait_for() {
  i=0
  until grep -q "$2" "$1"; do
    i=$((i + 1))
    if [ $i -gt 100 ]; then echo "test.sh: timed out waiting for '$2'" >&2; cat "$1" >&2; exit 1; fi
    sleep 0.1
  done
}

echo "== smollet serves, the kernel connects over IPv4 and IPv6"
"$BIN" --count 2 serve 7 >"$LOG" 2>&1 &
TUN=$!
wait_for "$LOG" "listening"
ping -c 3 "$ADDR"
$PING6 -c 3 "$ADDR6"
python3 echo.py client "$ADDR" 7 "$BYTES"
python3 echo.py client "$ADDR6" 7 "$BYTES"
wait $TUN
cat "$LOG"

for FAMILY in "" --ipv6; do
  echo "== smollet connects${FAMILY:+ over IPv6}, the kernel serves"
  python3 echo.py server 7777 >"$LOG" 2>&1 &
  ECHO=$!
  wait_for "$LOG" "listening"
  "$BIN" $FAMILY connect 7777 "$BYTES"
  wait $ECHO
  cat "$LOG"
done

echo "test.sh: passed"
