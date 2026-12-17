/-
Print the public declarations of the given modules, one per line, sorted.
Generated auxiliaries (recursors, `match_` and `proof_` helpers, equation
lemmas) are left out: they clash only when the declarations they come from do.

Run with `lake env lean --run .github/cell_info.lean <module>...`.
-/
import Lean
open Lean

/-- Whether `n` is a generated auxiliary of another declaration. -/
def isAuxiliary (env : Environment) (n : Name) : Bool :=
  isPrivateName n || isAuxRecursor env n || isNoConfusion env n ||
    n.components.any (·.isInternalDetail) ||
    match n with
    | .str _ s => s == "ctorIdx" || s == "eq_def" ||
        (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
    | _ => false

def main (args : List String) : IO UInt32 := do
  let mods := args.toArray.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := false)
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mods.contains mod do continue
    for n in data.constNames do
      unless isAuxiliary env n do
        names := names.push n.toString
  for n in names.qsort (· < ·) do
    IO.println n
  return 0
