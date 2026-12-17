/-
Print the public declarations of the given modules, one per line, sorted.
Generated auxiliaries (recursors, `match_` and `proof_` helpers, equation
lemmas) are left out: they clash only when the declarations they come from do.

Each module's `.olean` is read on its own, without importing it, so modules
that are never meant to be imported together (such as tests) can't conflict.

Run with `lake env lean --run .github/cell_info.lean <module>...`.
-/
import Lean
open Lean

/--
Last name components of declarations generated for another declaration. Some of
them (`congr_simp`, `hcongr_<n>`, `induct`, ...) are created on demand in whatever
module first needs them, so several modules may hold the same one without conflict.
-/
def auxSuffixes : List String :=
  ["casesOn", "recOn", "brecOn", "binductionOn", "below", "ibelow", "noConfusion", "ctorIdx",
    "eq_def", "eq_unfold", "congr_simp", "hinj", "induct", "induct_unfolding", "mutual_induct",
    "fun_cases"]

/-- Last name components `<pfx><n>` with `n` a numeral, such as `eq_1` or `hcongr_2`. -/
def auxNumberedPrefixes : List String :=
  ["eq_", "hcongr_"]

/-- Whether `n` is private or a generated auxiliary of another declaration. -/
def isAuxiliary (n : Name) : Bool :=
  isPrivateName n || n.components.any (·.isInternalDetail) ||
    match n with
    | .str _ s => auxSuffixes.contains s || auxNumberedPrefixes.any fun pfx =>
        s.startsWith pfx && !(s.drop pfx.length).isEmpty && (s.drop pfx.length).all Char.isDigit
    | _ => false

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut names := #[]
  for mod in args do
    let file ← findOLean mod.toName
    let (data, _) ← readModuleData file
    for n in data.constNames do
      unless isAuxiliary n do
        names := names.push n.toString
  for n in names.qsort (· < ·) do
    IO.println n
  return 0
