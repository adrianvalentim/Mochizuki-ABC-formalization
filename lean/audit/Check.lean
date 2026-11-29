import Lean
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Check the transitive axiom dependencies of named declarations and fail on
unknown names, placeholders and any axiom outside Lean's standard classical basis. -/
elab "#audit_abc " decls:ident,+ : command => do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for id in decls.getElems do
    let name ← resolveGlobalConstNoOverload id
    let axioms ← liftCoreM <| collectAxioms name
    let forbidden := axioms.filter (!allowed.contains ·)
    unless forbidden.isEmpty do
      throwErrorAt id "{name} depends on {forbidden}"
    logInfo m!"{name}: {axioms}"
