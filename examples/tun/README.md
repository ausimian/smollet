# smollet over a TUN device

A smollet stack on a macOS utun or Linux TUN device, talking TCP with the
kernel's own stack over IPv4 and IPv6 (ADR 0001, ADR 0012). The kernel's
end of the device has the addresses 10.200.0.1 and `fd00:200::1`, and
smollet's end 10.200.0.2 and `fd00:200::2`.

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
its addresses and MTU with `ifconfig` on macOS or `ip` on Linux, and the
device goes away when the program exits.

```sh
sudo .lake/build/bin/tun serve            # an echo server on [::]:7
ping 10.200.0.2                           # in another terminal
ping6 fd00:200::2                         # ping -6 on Linux
nc 10.200.0.2 7
nc fd00:200::2 7
```

The echo server is bound to `[::]`, so it takes both families, as a
dual-stack socket does: it names IPv4 peers IPv4-mapped
(`[::ffff:10.200.0.1]`).

```sh
python3 echo.py server 7777 &             # an echo server for one connection
sudo .lake/build/bin/tun connect 7777     # send 1 MiB and check the echo
python3 echo.py server 7777 &
sudo .lake/build/bin/tun --ipv6 connect 7777
```

`tun connect` expects an echo server on the kernel's IPv4 address, or
with `--ipv6` its IPv6 one: it sends a block of bytes and checks that
the same bytes come back.

`--host`, `--addr`, `--host6` and `--addr6` change the addresses, `--mtu`
the device's MTU, `--buffer` each connection's buffers, and `--device`
which device to open (`utun<N>` on macOS). On Linux a persistent device
made for your user needs no root:

```sh
sudo ip tuntap add mode tun user "$USER" name smollet0
sudo ip addr add 10.200.0.1 peer 10.200.0.2 dev smollet0
sudo ip link set smollet0 up
sudo ip -6 addr add fd00:200::1 peer fd00:200::2 dev smollet0 nodad
.lake/build/bin/tun --device smollet0 --no-configure serve
```

On Linux the IPv6 run needs IPv6 enabled for the device
(`net.ipv6.conf.default.disable_ipv6` must be 0 when it is made), and
the IPv6 address added once it is up: Linux makes the route to an IPv6
peer only then.

## Testing

`test.sh` pings smollet over both families, sends 4 MiB to its echo
server from a kernel socket over each, then has smollet send 4 MiB to an
echo server on a kernel socket over each, checking every echo. It runs in
CI on Linux.

```sh
lake build && sudo ./test.sh [BYTES]
```

On any host with Docker, from the repository's root:

```sh
docker build -f examples/tun/Dockerfile -t smollet-tun .
docker run --rm --cap-add NET_ADMIN --device /dev/net/tun \
  --sysctl net.ipv6.conf.all.disable_ipv6=0 \
  --sysctl net.ipv6.conf.default.disable_ipv6=0 smollet-tun
```
