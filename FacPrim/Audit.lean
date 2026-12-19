module

public import FacPrim
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``FacPrim.exists_unital_af_factor_not_primitive,
    ``FacPrim.exists_prime_unital_af_not_primitive_faithful_cyclic,
    ``FacPrim.exists_nonseparable_af_tracial_gns_typeII1_not_primitive,
    ``FacPrim.remark_D_not_subset_B
  ]
  for nm in targets do
    let used ← collectAxioms nm
    let extra := used.filter fun ax => !permitted.contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms in {nm}: {extra}"
