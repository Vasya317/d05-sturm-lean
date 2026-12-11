module

import Lake.CLI.Check
import Lean.Data.Json

/-! Compare local proof exports. This does not run kernels or isolate source compilation. -/

open Lean

private def primitives : Array Name :=
  (#["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
     "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
     "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
     "Char", "optParam", "autoParam", "semiOutParam", "outParam"] : Array String).map String.toName

public def main (args : List String) : IO Unit := do
  let [challengePath, solutionPath] := args
    | throw (IO.userError "usage: CompareProofExports <challenge.ndjson> <solution.ndjson>")
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json") >>=
    fromJson? (α := Lake.Check.Config)
  let names := cfg.theorem_names.map String.toName
  let defs := cfg.definition_names.getD #[] |>.map String.toName
  let allowed := cfg.permitted_axioms.map String.toName
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
  IO.ofExcept <| Lake.Check.compareAt challenge solution (names ++ allowed) defs primitives
  IO.ofExcept <| Lake.Check.checkAxioms solution names defs allowed
  for defName in defs do
    unless challenge.constMap[defName]?.isSome && challenge.constMap[defName]? == solution.constMap[defName]? do
      throw (IO.userError s!"Missing or different definition body: {defName}")
  IO.println s!"PASS: {names.size} statements, {defs.size} exact definition records, and allowed axioms"
