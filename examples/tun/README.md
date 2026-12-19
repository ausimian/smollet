# smollet over a TUN device

A smollet stack on a macOS utun or Linux TUN device, talking TCP with the
kernel's own stack (ADR 0001). The kernel's end of the device has the
address 10.200.0.1 and smollet's end 10.200.0.2.

The example is a Lake package of its own, so that the library stays free
of FFI: `c/tun.c` opens the device and reads and writes packets, `Tun.lean`
makes the device a smollet link, and `Main.lean` is the program.

## Building

Needs a C compiler (Xcode's command-line tools on macOS, `build-essential`
on Debian and Ubuntu).

```sh
cd examples/tun
lake build
```

## Running

Opening a TUN device needs root. The program then gives the kernel's end
its address and MTU with `ifconfig` on macOS or `ip` on Linux, and the
device goes away when the program exits.

```sh
sudo .lake/build/bin/tun serve            # an echo server on 10.200.0.2:7
ping 10.200.0.2                           # in another terminal
nc 10.200.0.2 7
```

```sh
python3 echo.py server 7777 &             # an echo server for one connection
sudo .lake/build/bin/tun connect 7777     # send 1 MiB and check the echo
```

`tun connect` expects an echo server on the kernel's address: it sends a
block of bytes and checks that the same bytes come back.

`--host` and `--addr` change the addresses, `--mtu` the device's MTU,
`--buffer` each connection's buffers, and `--device` which device to open
(`utun<N>` on macOS). On Linux a persistent device made for your user
needs no root:

```sh
sudo ip tuntap add mode tun user "$USER" name smollet0
sudo ip addr add 10.200.0.1 peer 10.200.0.2 dev smollet0
sudo ip link set smollet0 up
.lake/build/bin/tun --device smollet0 --no-configure serve
```

## Testing

`test.sh` pings smollet, sends 4 MiB to its echo server from a kernel
socket, then has smollet send 4 MiB to an echo server on a kernel socket,
checking each echo. It runs in CI on Linux.

```sh
lake build && sudo ./test.sh [BYTES]
```

On any host with Docker, from the repository's root:

```sh
docker build -f examples/tun/Dockerfile -t smollet-tun .
docker run --rm --cap-add NET_ADMIN --device /dev/net/tun smollet-tun
```
