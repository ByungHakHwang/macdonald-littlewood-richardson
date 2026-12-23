import QtSelection
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Transitive axiom audit

Audit every declaration in the project modules imported by the library root,
including private declarations accessible in the imported environment.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for h : i in *...env.header.moduleData.size do
    let moduleName := env.header.moduleNames[i]!
    if (`QtSelection).isPrefixOf moduleName then
      for name in env.header.moduleData[i].constNames do
        let axioms ← Lean.collectAxioms name
        let disallowed := axioms.filter (fun axiomName ↦ !allowed.contains axiomName)
        unless disallowed.isEmpty do
          throwError "{name} depends on disallowed axioms {disallowed.toList}"
        count := count + 1
  if count == 0 then
    throwError "No QtSelection declarations were imported"
  logInfo m!"Audited {count} QtSelection declarations, using only the standard Lean axioms"
