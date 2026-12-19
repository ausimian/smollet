import Lake
open Lake DSL System

/-!
The TUN example: smollet over a macOS utun or Linux TUN device, through a
small C shim (ADR 0001). It is a package of its own so that the library
stays free of FFI.
-/

package tun where
  leanOptions := #[⟨`autoImplicit, false⟩]

require smollet from ".." / ".."

/-- The C shim, compiled with the system's C compiler: it needs the OS's
headers, which the toolchain's own compiler does not have. -/
target shim.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "c" / "tun.c")
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "c" / "tun.o") src weakArgs #["-fPIC", "-O2", "-Wall"] "cc"

extern_lib libtunshim pkg := do
  let o ← shim.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "tunshim") #[o]

lean_lib Tun

@[default_target]
lean_exe tun where
  root := `Main
