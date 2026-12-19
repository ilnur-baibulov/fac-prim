module

public import FacPrim
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

-- Definitions of irreducibility and of a state.
#print FacPrim.IsIrreducible
#print FacPrim.IsIrreducibleNonunital
#print FacPrim.IsState

-- Theorem 1, Corollary 1, the assertion in the abstract and the remark in §2.
#check FacPrim.exists_unital_af_factor_not_primitive
#check FacPrim.exists_prime_unital_af_not_primitive_faithful_cyclic
#check FacPrim.exists_nonseparable_af_tracial_gns_typeII1_not_primitive
#check FacPrim.remark_D_not_subset_B

-- Axioms used by each proof.
#print axioms FacPrim.exists_unital_af_factor_not_primitive
#print axioms FacPrim.exists_prime_unital_af_not_primitive_faithful_cyclic
#print axioms FacPrim.exists_nonseparable_af_tracial_gns_typeII1_not_primitive
#print axioms FacPrim.remark_D_not_subset_B

-- Fail if any of the four proofs depends on an axiom outside `permitted`.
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
