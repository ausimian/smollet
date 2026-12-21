/-!
# The errors the socket API raises

The `IO.Error` each socket failure raises (ADR 0007, ADR 0009): the
constructor Lean decodes the failure's errno to, with the errno's value on
the host in `osCode` and libuv's message for it in `details`, as Lean's own
sockets give them. macOS gets its values; every other host gets Linux's.
-/

namespace Smollet.Errno

/-- An errno: its value on Linux and on macOS, and libuv's message. -/
structure Errno where
  linux : UInt32
  darwin : UInt32
  details : String

/-- The errno's value on this host. -/
def Errno.code (e : Errno) : UInt32 := if System.Platform.isOSX then e.darwin else e.linux

def econnreset : Errno := { linux := 104, darwin := 54, details := "connection reset by peer" }
def epipe : Errno := { linux := 32, darwin := 32, details := "broken pipe" }
def econnrefused : Errno := { linux := 111, darwin := 61, details := "connection refused" }
def enetunreach : Errno := { linux := 101, darwin := 51, details := "network is unreachable" }
def ehostunreach : Errno := { linux := 113, darwin := 65, details := "host is unreachable" }
def etimedout : Errno := { linux := 110, darwin := 60, details := "connection timed out" }
def eaddrinuse : Errno := { linux := 98, darwin := 48, details := "address already in use" }
def eaddrnotavail : Errno := { linux := 99, darwin := 49, details := "address not available" }
def eafnosupport : Errno :=
  { linux := 97, darwin := 47, details := "address family not supported" }
def enotconn : Errno := { linux := 107, darwin := 57, details := "socket is not connected" }
def ebadf : Errno := { linux := 9, darwin := 9, details := "bad file descriptor" }
def einval : Errno := { linux := 22, darwin := 22, details := "invalid argument" }
def eisconn : Errno := { linux := 106, darwin := 56, details := "socket is already connected" }

/-! ## The errors, by failure -/

/-- The peer reset the connection. -/
def connectionReset : IO.Error := .resourceVanished econnreset.code econnreset.details

/-- Sending after the connection has closed for sending. -/
def brokenPipe : IO.Error := .resourceVanished epipe.code epipe.details

/-- The peer refused the connection. -/
def connectionRefused : IO.Error := .noSuchThing none econnrefused.code econnrefused.details

/-- No address of the stack can reach the peer. -/
def networkUnreachable : IO.Error := .noSuchThing none enetunreach.code enetunreach.details

/-- The socket is bound to an address that cannot reach the peer: `[::1]`,
for another host (ADR 0016). -/
def hostUnreachable : IO.Error := .noSuchThing none ehostunreach.code ehostunreach.details

/-- The user timeout gave up. -/
def timedOut : IO.Error := .timeExpired etimedout.code etimedout.details

/-- The local endpoint or connection is already in use. -/
def addressInUse : IO.Error := .resourceBusy eaddrinuse.code eaddrinuse.details

/-- Binding to an address the stack lacks, or no ephemeral port is free. -/
def addressNotAvailable : IO.Error :=
  .unsupportedOperation eaddrnotavail.code eaddrnotavail.details

/-- A socket of one family connecting to an address of the other (ADR 0012). -/
def familyNotSupported : IO.Error :=
  .unsupportedOperation eafnosupport.code eafnosupport.details

/-- The call needs a connection and the socket has none. -/
def notConnected : IO.Error := .invalidArgument none enotconn.code enotconn.details

/-- The socket has been closed. -/
def badDescriptor : IO.Error := .invalidArgument none ebadf.code ebadf.details

/-- The call does not apply in the socket's state, such as binding once
connected or listening (ADR 0009). -/
def invalidArgument : IO.Error := .invalidArgument none einval.code einval.details

/-- Connecting a socket that is already connected or connecting (ADR 0009). -/
def alreadyConnected : IO.Error := .alreadyExists none eisconn.code eisconn.details

/-- An argument `Std.Async.TCP` refuses before reaching libuv: `EINVAL`
with Lean's own message. -/
def badArgument (msg : String) : IO.Error := .invalidArgument none einval.code msg

end Smollet.Errno
