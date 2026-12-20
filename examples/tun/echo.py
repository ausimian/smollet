#!/usr/bin/env python3
"""The kernel's end of the TUN example's test.

  echo.py client HOST PORT BYTES   send BYTES random bytes to an echo server,
                                   reading the echo as it comes, and check it
  echo.py server PORT              echo one connection on any address of either
                                   family, then exit
"""

import os
import socket
import sys
import threading
import time


def client(host: str, port: int, size: int) -> int:
    data = os.urandom(size)
    sock = socket.create_connection((host, port), timeout=30)
    received = bytearray()

    def reader() -> None:
        while chunk := sock.recv(65536):
            received.extend(chunk)

    t = threading.Thread(target=reader)
    t.start()
    start = time.monotonic()
    sock.sendall(data)
    sock.shutdown(socket.SHUT_WR)
    t.join()
    elapsed = time.monotonic() - start
    sock.close()
    mbps = size * 8 / max(elapsed, 1e-9) / 1e6
    print(f"echo.py: sent {size} bytes, received {len(received)} in "
          f"{elapsed * 1000:.0f} ms ({mbps:.0f} Mb/s each way)")
    if bytes(received) != data:
        print("echo.py: echo differs from what was sent", file=sys.stderr)
        return 1
    print("echo.py: echo matches")
    return 0


def server(port: int) -> int:
    with socket.create_server(("::", port), family=socket.AF_INET6, dualstack_ipv6=True) as srv:
        print(f"echo.py: listening on port {port}", flush=True)
        conn, peer = srv.accept()
        with conn:
            total = 0
            while chunk := conn.recv(65536):
                conn.sendall(chunk)
                total += len(chunk)
            conn.shutdown(socket.SHUT_WR)
        host = f"[{peer[0]}]" if ":" in peer[0] else peer[0]
        print(f"echo.py: echoed {total} bytes to {host}:{peer[1]}")
    return 0


def main(argv: list[str]) -> int:
    if len(argv) == 5 and argv[1] == "client":
        return client(argv[2], int(argv[3]), int(argv[4]))
    if len(argv) == 3 and argv[1] == "server":
        return server(int(argv[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
