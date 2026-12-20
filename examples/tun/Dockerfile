# The TUN example on Linux, for testing from any host with Docker. From the
# repository's root:
#
#   docker build -f examples/tun/Dockerfile -t smollet-tun .
#   docker run --rm --cap-add NET_ADMIN --device /dev/net/tun \
#     --sysctl net.ipv6.conf.all.disable_ipv6=0 \
#     --sysctl net.ipv6.conf.default.disable_ipv6=0 smollet-tun
#
# Docker disables IPv6 in a container unless its network enables it; the
# sysctls enable it for the TUN device, which the IPv6 run needs.
FROM ubuntu:24.04
RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      ca-certificates curl build-essential iproute2 iputils-ping python3 \
 && rm -rf /var/lib/apt/lists/*
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /src
COPY lean-toolchain ./
RUN elan toolchain install "$(cat lean-toolchain)"
COPY . .
RUN cd examples/tun && lake build
CMD ["examples/tun/test.sh"]
