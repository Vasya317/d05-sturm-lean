import Lean

/-! Export the reachable constant graph from the compiled Lean environment. -/

open Lean

private def roots : Array Name := #[`D05Sturm.main, `D05Sturm.F_zero_iff,
  `D05Sturm.middle_nonrealRootCount, `D05Sturm.qLeft_published_endpoints,
  `D05Sturm.qMiddle_published_endpoints, `D05Sturm.qRight_published_endpoints,
  `D05Sturm.A_general_quartic, `D05Sturm.A_eq_cosineDerivativeEval]

private def graph (env : Environment) : IO (Array (Name × Json) × Nat) := do
  let mut todo := roots
  let mut nodes := #[]
  let mut seen : Std.HashSet Name := {}
  let mut edges := 0
  while let some decl := todo.back? do
    todo := todo.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.find? decl
      | throw (IO.userError s!"Missing graph declaration: {decl}")
    let deps := info.getUsedConstantsAsSet.toArray.qsort Name.quickLt
    todo := todo ++ deps
    edges := edges + deps.size
    let origin := (env.getModuleIdxFor? decl).map (fun i => env.header.moduleNames[i.toNat]!)
    let isAxiom := match info with | .axiomInfo _ => true | _ => false
    nodes := nodes.push (decl, Json.mkObj [
      ("name", toJson decl.toString),
      ("module", toJson (origin.map Name.toString)),
      ("axiom", toJson isAxiom),
      ("dependencies", toJson (deps.map Name.toString))])
  return (nodes.qsort (fun a b => Name.quickLt a.1 b.1), edges)

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: ExportProofGraph <output.json>")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `D05Sturm}] {}
  let (nodes, edges) ← graph env
  let report := Json.mkObj [
    ("schema", toJson "d05-lean-proof-dependencies-v1"),
    ("roots", toJson (roots.map Name.toString)),
    ("node_count", toJson nodes.size),
    ("edge_count", toJson edges),
    ("nodes", toJson (nodes.map Prod.snd))]
  IO.FS.writeFile output (report.compress ++ "\n")
  IO.println s!"{nodes.size} declarations, {edges} direct dependencies"
