/-!
# A minimal test harness

Each check records a failure message rather than throwing, so one run reports
every failing check.
-/

namespace Smollet.Tests

structure Results where
  passed : Nat := 0
  failed : Array String := #[]

abbrev TestM := StateT Results IO

def check (name : String) (ok : Bool) (detail : String := "") : TestM Unit :=
  modify fun r =>
    if ok then { r with passed := r.passed + 1 }
    else { r with failed := r.failed.push s!"{name}{if detail.isEmpty then "" else ": " ++ detail}" }

def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  check name (actual == expected) s!"expected {repr expected}, got {repr actual}"

def run (suites : List (String × TestM Unit)) : IO UInt32 := do
  let mut total : Results := {}
  for (suite, t) in suites do
    let ((), r) ← t.run {}
    IO.println s!"{suite}: {r.passed} passed, {r.failed.size} failed"
    for f in r.failed do IO.println s!"  FAIL {f}"
    total := { passed := total.passed + r.passed, failed := total.failed ++ r.failed }
  IO.println s!"total: {total.passed} passed, {total.failed.size} failed"
  return if total.failed.isEmpty then 0 else 1

end Smollet.Tests
