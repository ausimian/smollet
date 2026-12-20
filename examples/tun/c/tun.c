/*
 * The C shim for the TUN example (ADR 0001): open a macOS utun or Linux
 * TUN device, and read and write raw IPv4 and IPv6 packets on it.
 *
 * The descriptor is non-blocking. A write that the device cannot take at
 * once is dropped, as smollet's links may drop (ADR 0008), and a read
 * waits in poll(2) for at most a timeout, so the reading task can notice
 * that it has been asked to stop.
 *
 * On macOS every packet on a utun socket carries a 4-byte header, the
 * protocol family in network byte order: reads strip it, and writes add
 * AF_INET or AF_INET6 as the packet's version says.
 * On Linux the device is opened with IFF_NO_PI, so packets carry no header.
 */

#include <lean/lean.h>

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <net/if_utun.h>
#include <netinet/in.h>
#include <sys/kern_control.h>
#include <sys/sys_domain.h>
#elif defined(__linux__)
#include <linux/if.h>
#include <linux/if_tun.h>
#else
#error "the TUN example supports macOS and Linux only"
#endif

#if defined(__APPLE__)
#define HEADER 4
#else
#define HEADER 0
#endif

static lean_obj_res io_error(int err, const char *what) {
  lean_object *fname = lean_mk_string(what);
  lean_object *e = lean_decode_io_error(err, fname);
  lean_dec(fname);
  return lean_io_result_mk_error(e);
}

static lean_obj_res user_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static int set_flags(int fd) {
  int fl = fcntl(fd, F_GETFL);
  if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0) return -1;
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) return -1;
  return 0;
}

/*
 * Open a device. `name` is the device to open, or "" for the next free one.
 * Gives the descriptor and the device's name.
 */
LEAN_EXPORT lean_obj_res smollet_tun_open(b_lean_obj_arg name_obj) {
  const char *name = lean_string_cstr(name_obj);
  char ifname[IFNAMSIZ];
  int fd;

#if defined(__APPLE__)
  /* utun<N> is control unit N + 1; unit 0 asks for the next free one. */
  unsigned unit = 0;
  if (name[0] != '\0') {
    char *end;
    if (strncmp(name, "utun", 4) != 0 || name[4] == '\0')
      return user_error("tun: on macOS the device must be named utun<N>");
    unsigned long n = strtoul(name + 4, &end, 10);
    if (*end != '\0' || n >= 0xFFFF)
      return user_error("tun: on macOS the device must be named utun<N>");
    unit = (unsigned)n + 1;
  }
  fd = socket(PF_SYSTEM, SOCK_DGRAM, SYSPROTO_CONTROL);
  if (fd < 0) return io_error(errno, "utun socket");
  struct ctl_info info;
  memset(&info, 0, sizeof info);
  strlcpy(info.ctl_name, UTUN_CONTROL_NAME, sizeof info.ctl_name);
  if (ioctl(fd, CTLIOCGINFO, &info) < 0) {
    int err = errno;
    close(fd);
    return io_error(err, "utun CTLIOCGINFO");
  }
  struct sockaddr_ctl addr;
  memset(&addr, 0, sizeof addr);
  addr.sc_len = sizeof addr;
  addr.sc_family = AF_SYSTEM;
  addr.ss_sysaddr = AF_SYS_CONTROL;
  addr.sc_id = info.ctl_id;
  addr.sc_unit = unit;
  if (connect(fd, (struct sockaddr *)&addr, sizeof addr) < 0) {
    int err = errno;
    close(fd);
    return io_error(err, "utun connect");
  }
  socklen_t len = sizeof ifname;
  if (getsockopt(fd, SYSPROTO_CONTROL, UTUN_OPT_IFNAME, ifname, &len) < 0) {
    int err = errno;
    close(fd);
    return io_error(err, "utun UTUN_OPT_IFNAME");
  }
  ifname[sizeof ifname - 1] = '\0';
#else
  if (strlen(name) >= IFNAMSIZ) return user_error("tun: the device name is too long");
  fd = open("/dev/net/tun", O_RDWR);
  if (fd < 0) return io_error(errno, "/dev/net/tun");
  struct ifreq ifr;
  memset(&ifr, 0, sizeof ifr);
  ifr.ifr_flags = IFF_TUN | IFF_NO_PI;
  strncpy(ifr.ifr_name, name, IFNAMSIZ - 1);
  if (ioctl(fd, TUNSETIFF, &ifr) < 0) {
    int err = errno;
    close(fd);
    return io_error(err, "TUNSETIFF");
  }
  memcpy(ifname, ifr.ifr_name, IFNAMSIZ);
  ifname[IFNAMSIZ - 1] = '\0';
#endif

  if (set_flags(fd) < 0) {
    int err = errno;
    close(fd);
    return io_error(err, "tun fcntl");
  }
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)fd));
  lean_ctor_set(pair, 1, lean_mk_string(ifname));
  return lean_io_result_mk_ok(pair);
}

/*
 * Read one packet of at most `max` bytes, waiting up to `timeout_ms` for
 * one to arrive. Gives an empty array if none did.
 */
LEAN_EXPORT lean_obj_res smollet_tun_read(uint32_t fd, uint32_t max, uint32_t timeout_ms) {
  struct pollfd p = {.fd = (int)fd, .events = POLLIN};
  int r;
  do {
    r = poll(&p, 1, (int)timeout_ms);
  } while (r < 0 && errno == EINTR);
  if (r < 0) return io_error(errno, "tun poll");
  if (r == 0) return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  if (p.revents & (POLLERR | POLLHUP | POLLNVAL)) return io_error(EIO, "tun poll");

  lean_object *buf = lean_alloc_sarray(1, 0, (size_t)max + HEADER);
  uint8_t *data = lean_sarray_cptr(buf);
  ssize_t n;
  do {
    n = read((int)fd, data, (size_t)max + HEADER);
  } while (n < 0 && errno == EINTR);
  if (n < 0) {
    int err = errno;
    lean_dec(buf);
    if (err == EAGAIN || err == EWOULDBLOCK)
      return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
    return io_error(err, "tun read");
  }
  if (n < HEADER) n = HEADER;
  if (HEADER > 0) memmove(data, data + HEADER, (size_t)n - HEADER);
  lean_to_sarray(buf)->m_size = (size_t)n - HEADER;
  return lean_io_result_mk_ok(buf);
}

/*
 * Write one IP packet, IPv4 or IPv6. Gives false if the device could not
 * take it at once and dropped it.
 */
LEAN_EXPORT lean_obj_res smollet_tun_write(uint32_t fd, b_lean_obj_arg packet) {
  size_t size = lean_sarray_size(packet);
  uint8_t *data = lean_sarray_cptr(packet);
  ssize_t n;
#if defined(__APPLE__)
  /* The version is the first byte's high four bits (RFC 791, RFC 8200). */
  uint32_t family = htonl(size > 0 && (data[0] >> 4) == 6 ? AF_INET6 : AF_INET);
  struct iovec iov[2] = {{.iov_base = &family, .iov_len = sizeof family},
                         {.iov_base = data, .iov_len = size}};
  do {
    n = writev((int)fd, iov, 2);
  } while (n < 0 && errno == EINTR);
#else
  do {
    n = write((int)fd, data, size);
  } while (n < 0 && errno == EINTR);
#endif
  if (n < 0) {
    int err = errno;
    if (err == EAGAIN || err == EWOULDBLOCK || err == ENOBUFS)
      return lean_io_result_mk_ok(lean_box(0));
    return io_error(err, "tun write");
  }
  return lean_io_result_mk_ok(lean_box(1));
}

/* Close the device, which removes it unless it is persistent. */
LEAN_EXPORT lean_obj_res smollet_tun_close(uint32_t fd) {
  if (close((int)fd) < 0) return io_error(errno, "tun close");
  return lean_io_result_mk_ok(lean_box(0));
}
