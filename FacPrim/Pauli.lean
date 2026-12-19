module

public import FacPrim.Basic
public import FacPrim.VonNeumann
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Topology.Bases

@[expose] public section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProductSpace

namespace FacPrim

section SingleQubitPauli

/-- Multiplication of Pauli labels modulo phase. -/
def pauliMul : Pauli → Pauli → Pauli
  | .I, b => b
  | a, .I => a
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Phase factor `χ(a, b)` in `σ_a σ_b = χ(a, b) σ_{pauliMul a b}`. -/
def pauliPhase : Pauli → Pauli → ℂ
  | .X, .Y => Complex.I
  | .Y, .Z => Complex.I
  | .Z, .X => Complex.I
  | .Y, .X => -Complex.I
  | .Z, .Y => -Complex.I
  | .X, .Z => -Complex.I
  | _, _ => 1

lemma pauliMul_I_left (a : Pauli) : pauliMul .I a = a := by cases a <;> rfl
lemma pauliMul_I_right (a : Pauli) : pauliMul a .I = a := by cases a <;> rfl
lemma pauliMul_self (a : Pauli) : pauliMul a a = .I := by cases a <;> rfl
lemma pauliMul_comm (a b : Pauli) : pauliMul a b = pauliMul b a := by cases a <;> cases b <;> rfl
lemma pauliMul_assoc (a b c : Pauli) :
    pauliMul (pauliMul a b) c = pauliMul a (pauliMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma pauliMul_eq_I_iff (a b : Pauli) : pauliMul a b = .I ↔ a = b := by
  cases a <;> cases b <;> decide

lemma pauliPhase_I_left (a : Pauli) : pauliPhase .I a = 1 := by cases a <;> rfl
lemma pauliPhase_I_right (a : Pauli) : pauliPhase a .I = 1 := by cases a <;> rfl
lemma pauliPhase_self (a : Pauli) : pauliPhase a a = 1 := by cases a <;> rfl

lemma norm_pauliPhase (a b : Pauli) : ‖pauliPhase a b‖ = 1 := by
  cases a <;> cases b <;> simp [pauliPhase]

lemma star_pauliPhase_mul (a b : Pauli) :
    star (pauliPhase a (pauliMul a b)) = pauliPhase a b := by
  cases a <;> cases b <;> simp [pauliMul, pauliPhase]

lemma star_pauliPhase_mul_right (a b : Pauli) :
    star (pauliPhase (pauliMul a b) b) = pauliPhase a b := by
  cases a <;> cases b <;> simp [pauliMul, pauliPhase]

lemma pauliPhase_cocycle (a b c : Pauli) :
    pauliPhase a (pauliMul b c) * pauliPhase b c =
      pauliPhase a b * pauliPhase (pauliMul a b) c := by
  cases a <;> cases b <;> cases c <;>
    simp [pauliMul, pauliPhase, mul_neg, neg_mul, Complex.I_mul_I]

/-- Conjugation sign `χ(a, b) χ(a ⊕ b, a) = ±1`. -/
def pauliConjSign (a b : Pauli) : ℂ :=
  if a = .I ∨ b = .I ∨ a = b then 1 else -1

lemma pauliConjSign_eq (a b : Pauli) :
    pauliPhase a b * pauliPhase (pauliMul a b) a = pauliConjSign a b := by
  cases a <;> cases b <;> simp [pauliMul, pauliPhase, pauliConjSign, Complex.I_mul_I]

lemma pauliConjSign_comm (a b : Pauli) : pauliConjSign a b = pauliConjSign b a := by
  cases a <;> cases b <;> rfl

lemma pauliConjSign_flip {a b : Pauli} (ha : a ≠ .I) (hb : b ≠ .I) (hab : a ≠ b) :
    pauliConjSign a b = -1 := by
  simp only [pauliConjSign, ha, hb, hab, or_self, ↓reduceIte]

lemma pauliConjSign_eq_one {a b : Pauli} (h : a = .I ∨ b = .I ∨ a = b) :
    pauliConjSign a b = 1 := by
  simp only [pauliConjSign, h, ↓reduceIte]

end SingleQubitPauli

section PauliWords

/-- Pointwise multiplication of Pauli words modulo phase. `wordPhase` records the scalar factor. -/
noncomputable def wordMul (p q : Word) : Word :=
  Finsupp.zipWith pauliMul rfl p q

@[simp]
lemma wordMul_apply (p q : Word) (α : Idx) : wordMul p q α = pauliMul (p α) (q α) := rfl

lemma wordMul_comm (p q : Word) : wordMul p q = wordMul q p := by
  ext α; exact pauliMul_comm (p α) (q α)

lemma wordMul_assoc (p q r : Word) : wordMul (wordMul p q) r = wordMul p (wordMul q r) := by
  ext α; exact pauliMul_assoc (p α) (q α) (r α)

lemma wordMul_zero_left (p : Word) : wordMul 0 p = p := by
  ext α
  rw [wordMul_apply, Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I, pauliMul_I_left]

lemma wordMul_zero_right (p : Word) : wordMul p 0 = p := by
  ext α
  rw [wordMul_apply, Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I, pauliMul_I_right]

lemma wordMul_self (p : Word) : wordMul p p = 0 := by
  ext α
  rw [wordMul_apply, pauliMul_self, Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I]

lemma wordMul_eq_zero_iff (p q : Word) : wordMul p q = 0 ↔ p = q := by
  constructor
  · intro h
    ext α
    have := congrArg (fun r : Word ↦ r α) h
    rw [wordMul_apply, Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I, pauliMul_eq_I_iff] at this
    exact this
  · rintro rfl; exact wordMul_self p

lemma support_wordMul_subset (p q : Word) : (wordMul p q).support ⊆ p.support ∪ q.support := by
  intro α hα
  rw [Finsupp.mem_support_iff, wordMul_apply, ← pauli_I_eq_zero] at hα
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff, ← pauli_I_eq_zero]
  by_contra hnot
  push Not at hnot
  apply hα
  rw [hnot.1, hnot.2]
  rfl

/-- Equivalence `w ↦ wordMul p w` on `Word`. -/
noncomputable def wordMulEquiv (p : Word) : Word ≃ Word where
  toFun := wordMul p
  invFun := wordMul p
  left_inv w := by rw [← wordMul_assoc, wordMul_self, wordMul_zero_left]
  right_inv w := by rw [← wordMul_assoc, wordMul_self, wordMul_zero_left]

/-- Total phase factor of multiplying two Pauli words. -/
noncomputable def wordPhase (p q : Word) : ℂ :=
  ∏ α ∈ p.support ∪ q.support, pauliPhase (p α) (q α)

lemma wordPhase_eq_prod_of_subset {s : Finset Idx} {p q : Word}
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) :
    wordPhase p q = ∏ α ∈ s, pauliPhase (p α) (q α) := by
  refine Finset.prod_subset (Finset.union_subset hp hq) fun α _ hα ↦ ?_
  rw [Finset.mem_union, not_or] at hα
  have hp0 : p α = .I := by simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp hα.1
  have hq0 : q α = .I := by simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp hα.2
  rw [hp0, hq0, pauliPhase_I_left]

lemma wordPhase_zero_left (p : Word) : wordPhase 0 p = 1 := by
  refine Finset.prod_eq_one fun α _ ↦ ?_
  rw [Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I, pauliPhase_I_left]

lemma wordPhase_zero_right (p : Word) : wordPhase p 0 = 1 := by
  refine Finset.prod_eq_one fun α _ ↦ ?_
  rw [Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I, pauliPhase_I_right]

lemma wordPhase_self (p : Word) : wordPhase p p = 1 := by
  refine Finset.prod_eq_one fun α _ ↦ pauliPhase_self (p α)

lemma wordPhase_eq_one_of_disjoint {p q : Word} (h : Disjoint p.support q.support) :
    wordPhase p q = 1 := by
  refine Finset.prod_eq_one fun α _ ↦ ?_
  by_cases hp : p α = .I
  · rw [hp, pauliPhase_I_left]
  · have hαp : α ∈ p.support := Finsupp.mem_support_iff.mpr (by rw [← pauli_I_eq_zero]; exact hp)
    have hαq : α ∉ q.support := Finset.disjoint_left.mp h hαp
    have hq0 : q α = .I := by simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp hαq
    rw [hq0, pauliPhase_I_right]

lemma norm_wordPhase (p q : Word) : ‖wordPhase p q‖ = 1 := by
  rw [wordPhase, norm_prod]
  exact Finset.prod_eq_one fun α _ ↦ norm_pauliPhase (p α) (q α)

lemma star_wordPhase_mul (p q : Word) :
    star (wordPhase p (wordMul p q)) = wordPhase p q := by
  classical
  let s : Finset Idx := (p.support ∪ q.support) ∪ (wordMul p q).support
  have hs_p : p.support ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hs_q : q.support ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hs_pq : (wordMul p q).support ⊆ s := Finset.subset_union_right
  rw [wordPhase_eq_prod_of_subset hs_p hs_pq, wordPhase_eq_prod_of_subset hs_p hs_q,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← Complex.star_def]
  exact star_pauliPhase_mul (p α) (q α)

lemma star_wordPhase_mul_right (p q : Word) :
    star (wordPhase (wordMul p q) q) = wordPhase p q := by
  classical
  let s : Finset Idx := (p.support ∪ q.support) ∪ (wordMul p q).support
  have hs_p : p.support ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hs_q : q.support ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hs_pq : (wordMul p q).support ⊆ s := Finset.subset_union_right
  rw [wordPhase_eq_prod_of_subset hs_pq hs_q, wordPhase_eq_prod_of_subset hs_p hs_q,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← Complex.star_def]
  exact star_pauliPhase_mul_right (p α) (q α)

lemma wordPhase_cocycle (p q r : Word) :
    wordPhase p (wordMul q r) * wordPhase q r =
      wordPhase p q * wordPhase (wordMul p q) r := by
  classical
  let s : Finset Idx :=
    p.support ∪ q.support ∪ r.support ∪ (wordMul q r).support ∪ (wordMul p q).support
  have hs_p : p.support ⊆ s := by intro x hx; simp [s, hx]
  have hs_q : q.support ⊆ s := by intro x hx; simp [s, hx]
  have hs_r : r.support ⊆ s := by intro x hx; simp [s, hx]
  have hs_qr : (wordMul q r).support ⊆ s := by intro x hx; simp [s, hx]
  have hs_pq : (wordMul p q).support ⊆ s := by intro x hx; simp [s, hx]
  rw [wordPhase_eq_prod_of_subset hs_p hs_qr, wordPhase_eq_prod_of_subset hs_q hs_r,
    wordPhase_eq_prod_of_subset hs_p hs_q, wordPhase_eq_prod_of_subset hs_pq hs_r,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ pauliPhase_cocycle (p α) (q α) (r α)

/-- Sign `±1` appearing in `W p * W q * W p = wordConjSign p q • W q`. -/
noncomputable def wordConjSign (p q : Word) : ℂ :=
  ∏ α ∈ p.support ∪ q.support, pauliConjSign (p α) (q α)

lemma wordConjSign_eq_prod_of_subset {s : Finset Idx} {p q : Word}
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) :
    wordConjSign p q = ∏ α ∈ s, pauliConjSign (p α) (q α) := by
  refine Finset.prod_subset (Finset.union_subset hp hq) fun α _ hα ↦ ?_
  rw [Finset.mem_union, not_or] at hα
  have hp0 : p α = .I := by simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp hα.1
  exact pauliConjSign_eq_one (Or.inl hp0)

lemma wordConjSign_eq (p q : Word) :
    wordPhase p q * wordPhase (wordMul p q) p = wordConjSign p q := by
  classical
  let s : Finset Idx := p.support ∪ q.support ∪ (wordMul p q).support
  have hs_p : p.support ⊆ s := by intro x hx; simp [s, hx]
  have hs_q : q.support ⊆ s := by intro x hx; simp [s, hx]
  have hs_pq : (wordMul p q).support ⊆ s := by intro x hx; simp [s, hx]
  rw [wordPhase_eq_prod_of_subset hs_p hs_q, wordPhase_eq_prod_of_subset hs_pq hs_p,
    wordConjSign_eq_prod_of_subset hs_p hs_q, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ pauliConjSign_eq (p α) (q α)

lemma wordConjSign_eq_one_of_agree {p q : Word}
    (h : ∀ α : Idx, p α = .I ∨ q α = .I ∨ p α = q α) :
    wordConjSign p q = 1 := by
  rw [wordConjSign]
  exact Finset.prod_eq_one fun α _ ↦ pauliConjSign_eq_one (h α)

lemma wordConjSign_comm (p q : Word) : wordConjSign p q = wordConjSign q p := by
  rw [wordConjSign, wordConjSign, Finset.union_comm]
  refine Finset.prod_congr rfl fun α _ ↦ pauliConjSign_comm (p α) (q α)

lemma wordConjSign_sq (p q : Word) : wordConjSign p q * wordConjSign p q = 1 := by
  rw [wordConjSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun α _ ↦ ?_
  cases p α <;> cases q α <;> simp [pauliConjSign]

end PauliWords

section HilbertSpaceAndOperators

/-- Abbreviation for the underlying `ℓ²` space used in coordinate calculations. -/
abbrev HLp : Type 0 := lp (fun _ : Word ↦ ℂ) 2

/-- GNS Hilbert space `ℓ²(Word)` of the infinite tensor product trace. -/
def H : Type 0 := lp (fun _ : Word ↦ ℂ) 2

noncomputable instance : NormedAddCommGroup H :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : Word ↦ ℂ) 2))

noncomputable instance : InnerProductSpace ℂ H :=
  inferInstanceAs (InnerProductSpace ℂ (lp (fun _ : Word ↦ ℂ) 2))

instance : CompleteSpace H :=
  inferInstanceAs (CompleteSpace (lp (fun _ : Word ↦ ℂ) 2))

/-- View a vector of `H` as an element of `lp (fun _ : Word ↦ ℂ) 2`. -/
abbrev toLp (x : H) : lp (fun _ : Word ↦ ℂ) 2 := x

/-- View an element of `lp (fun _ : Word ↦ ℂ) 2` as a vector of `H`. -/
abbrev ofLp (x : lp (fun _ : Word ↦ ℂ) 2) : H := x

/-- Orthonormal basis vector `w ↦ δ_{w, ·}` in `H`. -/
noncomputable def basisVec (w : Word) : H := ofLp (lp.single 2 w (1 : ℂ))

/-- The basis vector for the empty word, cyclic and separating for `B''`. -/
noncomputable def Ω : H := basisVec 0

lemma norm_basisVec (w : Word) : ‖basisVec w‖ = 1 := by
  change ‖(lp.single 2 w (1 : ℂ) : lp (fun _ : Word ↦ ℂ) 2)‖ = 1
  simp

lemma norm_Ω : ‖Ω‖ = 1 := norm_basisVec 0

lemma inner_basisVec_left (w : Word) (x : H) : ⟪basisVec w, x⟫_ℂ = toLp x w := by
  change ⟪(lp.single 2 w (1 : ℂ) : lp (fun _ : Word ↦ ℂ) 2), toLp x⟫_ℂ = toLp x w
  simp only [lp.inner_single_left]; simp

lemma inner_basisVec_right (x : H) (w : Word) : ⟪x, basisVec w⟫_ℂ = star (toLp x w) := by
  change ⟪toLp x, (lp.single 2 w (1 : ℂ) : lp (fun _ : Word ↦ ℂ) 2)⟫_ℂ = star (toLp x w)
  simp only [lp.inner_single_right]; simp

lemma inner_basisVec_self (w : Word) : ⟪basisVec w, basisVec w⟫_ℂ = 1 := by
  rw [inner_basisVec_left]
  exact lp.single_apply_self (E := fun _ : Word ↦ ℂ) 2 w (1 : ℂ)

lemma inner_basisVec_ne {p q : Word} (hne : p ≠ q) : ⟪basisVec p, basisVec q⟫_ℂ = 0 := by
  rw [inner_basisVec_left]
  exact lp.single_apply_ne (E := fun _ : Word ↦ ℂ) 2 q (1 : ℂ) hne

lemma eq_zero_of_inner_basisVec {x : H} (hx : ∀ w : Word, ⟪basisVec w, x⟫_ℂ = 0) : x = 0 := by
  change toLp x = (0 : lp (fun _ : Word ↦ ℂ) 2)
  ext w
  simpa [inner_basisVec_left] using hx w

lemma span_basisVec_dense :
    (Submodule.span ℂ (Set.range basisVec)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  exact eq_zero_of_inner_basisVec fun w ↦ hx (basisVec w) (Submodule.subset_span ⟨w, rfl⟩)

lemma ext_of_basisVec {S T : H →L[ℂ] H} (h : ∀ w : Word, S (basisVec w) = T (basisVec w)) :
    S = T := by
  ext1 x
  have hmem : x ∈ (Submodule.span ℂ (Set.range basisVec)).topologicalClosure := by
    rw [span_basisVec_dense]; trivial
  have hsub : Submodule.span ℂ (Set.range basisVec) ≤ LinearMap.ker ((S - T) : H →ₗ[ℂ] H) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    simp [h w]
  have hclosed : IsClosed ((LinearMap.ker ((S - T) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    isClosed_singleton.preimage (S - T).continuous
  exact sub_eq_zero.mp (Submodule.topologicalClosure_minimal _ hsub hclosed hmem)

lemma memℓp_perm_phase (φ : Word → ℂ) (hφ : ∀ w : Word, ‖φ w‖ = 1)
    (e : Word ≃ Word) (x : H) : Memℓp (fun w ↦ φ w * toLp x (e w)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hnorm : (fun w ↦ ‖φ w * toLp x (e w)‖ ^ (2 : ℝ≥0∞).toReal) = fun w ↦ ‖toLp x (e w)‖ ^ 2 := by
    ext w; simp [hφ w]
  rw [hnorm]
  exact (e.summable_iff (f := fun w ↦ ‖toLp x w‖ ^ 2)).mpr
    (by simpa using (memℓp_gen_iff (by norm_num)).mp (toLp x).2)

lemma norm_perm_phase (φ : Word → ℂ) (hφ : ∀ w : Word, ‖φ w‖ = 1)
    (e : Word ≃ Word) (x : H) :
    ‖ofLp ⟨fun w ↦ φ w * toLp x (e w), memℓp_perm_phase φ hφ e x⟩‖ = ‖x‖ := by
  let y : HLp := ⟨fun w ↦ φ w * toLp x (e w), memℓp_perm_phase φ hφ e x⟩
  have htwo : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hy_sq : ‖y‖ ^ (2 : ℝ) = ‖toLp x‖ ^ (2 : ℝ) := by
    have hL := lp.norm_rpow_eq_tsum htwo y
    have hR := lp.norm_rpow_eq_tsum htwo (toLp x)
    simp only [ENNReal.toReal_ofNat] at hL hR
    rw [hL, hR]
    have hsimp : (fun w ↦ ‖y w‖ ^ (2 : ℝ)) = fun w ↦ ‖toLp x (e w)‖ ^ (2 : ℝ) := by
      ext w; simp [y, hφ w]
    rw [hsimp]
    exact e.tsum_eq fun w ↦ ‖toLp x w‖ ^ (2 : ℝ)
  exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg (toLp x))).mp (by simpa [Real.rpow_two] using hy_sq)

noncomputable def permPhaseOp (φ : Word → ℂ) (hφ : ∀ w : Word, ‖φ w‖ = 1)
    (e : Word ≃ Word) : H →L[ℂ] H :=
  ({ toFun := fun x ↦ ofLp ⟨fun w ↦ φ w * toLp x (e w), memℓp_perm_phase φ hφ e x⟩
     map_add' := fun x y ↦ by
       change (⟨fun w ↦ φ w * (toLp x (e w) + toLp y (e w)), _⟩ : HLp) = _
       ext w; exact mul_add (φ w) (toLp x (e w)) (toLp y (e w))
     map_smul' := fun c x ↦ by
       change (⟨fun w ↦ φ w * (c * toLp x (e w)), _⟩ : HLp) = _
       ext w; change φ w * (c * toLp x (e w)) = c * (φ w * toLp x (e w)); exact mul_left_comm _ _ _ } :
      H →ₗ[ℂ] H).mkContinuous 1 fun x ↦ by
    change ‖ofLp ⟨fun w ↦ φ w * toLp x (e w), memℓp_perm_phase φ hφ e x⟩‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (norm_perm_phase φ hφ e x).le

/-- Left multiplication operator `W p` associated with a Pauli word `p`. -/
noncomputable def W (p : Word) : H →L[ℂ] H :=
  permPhaseOp (fun w ↦ wordPhase p (wordMul p w))
    (fun w ↦ norm_wordPhase p (wordMul p w)) (wordMulEquiv p)

/-- Right multiplication operator `R p` associated with a Pauli word `p` (commutes with `W`). -/
noncomputable def R (p : Word) : H →L[ℂ] H :=
  permPhaseOp (fun w ↦ wordPhase (wordMul w p) p)
    (fun w ↦ norm_wordPhase (wordMul w p) p) (wordMulEquiv p)

/-- Single-coordinate Pauli operator `σ_j^{(α)}`. -/
noncomputable def σ (j : Fin 3) (α : Idx) : H →L[ℂ] H :=
  W (Finsupp.single α (spinToPauli j))

@[simp]
lemma W_apply_coord (p : Word) (x : H) (w : Word) :
    toLp (W p x) w = wordPhase p (wordMul p w) * toLp x (wordMul p w) := rfl

@[simp]
lemma R_apply_coord (p : Word) (x : H) (w : Word) :
    toLp (R p x) w = wordPhase (wordMul w p) p * toLp x (wordMul w p) := by
  change wordPhase (wordMul w p) p * toLp x (wordMul p w) = _
  rw [wordMul_comm p w]

lemma norm_W_apply (p : Word) (x : H) : ‖W p x‖ = ‖x‖ :=
  norm_perm_phase _ (fun w ↦ norm_wordPhase p (wordMul p w)) (wordMulEquiv p) x

lemma norm_W_le (p : Word) : ‖W p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound (W p) zero_le_one fun x ↦ by
    rw [one_mul]; exact (norm_W_apply p x).le

lemma norm_W (p : Word) : ‖W p‖ = 1 :=
  le_antisymm (norm_W_le p) (by
    have h := (W p).le_opNorm Ω
    rw [norm_W_apply, norm_Ω, mul_one] at h
    exact h)

lemma W_zero : W 0 = 1 := by
  ext1 x; change toLp (W 0 x) = toLp x; ext w; simp [wordMul_zero_left, wordPhase_zero_left]

lemma W_apply_basisVec (p q : Word) : W p (basisVec q) = wordPhase p q • basisVec (wordMul p q) := by
  change toLp (W p (basisVec q)) = wordPhase p q • toLp (basisVec (wordMul p q))
  ext w
  rw [W_apply_coord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : wordMul p q = w
  · subst h
    have hmul : wordMul p (wordMul p q) = q := by rw [← wordMul_assoc, wordMul_self, wordMul_zero_left]
    change wordPhase p (wordMul p (wordMul p q)) * (lp.single 2 q (1 : ℂ) : HLp) (wordMul p (wordMul p q)) =
      wordPhase p q * (lp.single 2 (wordMul p q) (1 : ℂ) : HLp) (wordMul p q)
    simp only [hmul, lp.single_apply_self, mul_one]
  · have hmul : wordMul p w ≠ q := by
      intro heq; apply h; rw [← heq, ← wordMul_assoc, wordMul_self, wordMul_zero_left]
    change wordPhase p (wordMul p w) * (lp.single 2 q (1 : ℂ) : HLp) (wordMul p w) =
      wordPhase p q * (lp.single 2 (wordMul p q) (1 : ℂ) : HLp) w
    simp only [lp.single_apply_ne (E := fun _ : Word ↦ ℂ) 2 q (1 : ℂ) hmul,
      lp.single_apply_ne (E := fun _ : Word ↦ ℂ) 2 (wordMul p q) (1 : ℂ) (Ne.symm h), mul_zero]

lemma R_apply_basisVec (q p : Word) : R p (basisVec q) = wordPhase q p • basisVec (wordMul q p) := by
  change toLp (R p (basisVec q)) = wordPhase q p • toLp (basisVec (wordMul q p))
  ext w
  rw [R_apply_coord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : wordMul q p = w
  · subst h
    have hmul : wordMul (wordMul q p) p = q := by rw [wordMul_assoc, wordMul_self, wordMul_zero_right]
    change wordPhase (wordMul (wordMul q p) p) p * (lp.single 2 q (1 : ℂ) : HLp) (wordMul (wordMul q p) p) =
      wordPhase q p * (lp.single 2 (wordMul q p) (1 : ℂ) : HLp) (wordMul q p)
    simp only [hmul, lp.single_apply_self, mul_one]
  · have hmul : wordMul w p ≠ q := by
      intro heq; apply h; rw [← heq, wordMul_assoc, wordMul_self, wordMul_zero_right]
    change wordPhase (wordMul w p) p * (lp.single 2 q (1 : ℂ) : HLp) (wordMul w p) =
      wordPhase q p * (lp.single 2 (wordMul q p) (1 : ℂ) : HLp) w
    simp only [lp.single_apply_ne (E := fun _ : Word ↦ ℂ) 2 q (1 : ℂ) hmul,
      lp.single_apply_ne (E := fun _ : Word ↦ ℂ) 2 (wordMul q p) (1 : ℂ) (Ne.symm h), mul_zero]

lemma W_apply_Ω (p : Word) : W p Ω = basisVec p := by
  rw [Ω, W_apply_basisVec, wordPhase_zero_right, wordMul_zero_right, one_smul]

lemma R_apply_Ω (p : Word) : R p Ω = basisVec p := by
  rw [Ω, R_apply_basisVec, wordPhase_zero_left, wordMul_zero_left, one_smul]

lemma orthonormal_W_Ω : Orthonormal ℂ (fun p : Word ↦ W p Ω) := by
  refine ⟨fun p ↦ by dsimp only; rw [W_apply_Ω, norm_basisVec], fun p q hne ↦ ?_⟩
  dsimp only
  rw [W_apply_Ω, W_apply_Ω]
  exact inner_basisVec_ne hne

lemma W_injective : Function.Injective W := by
  intro p q heq
  have hv : basisVec p = basisVec q := by rw [← W_apply_Ω p, ← W_apply_Ω q, heq]
  have hp : toLp (basisVec p) p = toLp (basisVec q) p := congrArg (fun x : H ↦ toLp x p) hv
  by_contra hne
  have h1 : toLp (basisVec p) p = 1 := lp.single_apply_self (E := fun _ : Word ↦ ℂ) 2 p (1 : ℂ)
  have h2 : toLp (basisVec q) p = 0 := lp.single_apply_ne (E := fun _ : Word ↦ ℂ) 2 q (1 : ℂ) hne
  exact one_ne_zero (h1.symm.trans (hp.trans h2))

lemma W_mul (p q : Word) : W p * W q = wordPhase p q • W (wordMul p q) := by
  ext1 x; change toLp (W p (W q x)) = toLp (wordPhase p q • W (wordMul p q) x); ext w
  change toLp (W p (W q x)) w = wordPhase p q * toLp (W (wordMul p q) x) w
  rw [W_apply_coord, W_apply_coord, W_apply_coord]
  let u := wordMul q (wordMul p w)
  have hu : wordMul p w = wordMul q u := by
    dsimp [u]; rw [← wordMul_assoc, wordMul_self, wordMul_zero_left]
  have hu2 : wordMul (wordMul p q) w = u := by
    dsimp [u]; rw [wordMul_comm p q, wordMul_assoc]
  rw [hu2]
  change wordPhase p (wordMul p w) * (wordPhase q u * toLp x u) =
    wordPhase p q * (wordPhase (wordMul p q) u * toLp x u)
  rw [hu, ← mul_assoc, ← mul_assoc, wordPhase_cocycle p q u]

@[simp]
lemma W_mul_self (p : Word) : W p * W p = 1 := by
  rw [W_mul, wordPhase_self, wordMul_self, W_zero, one_smul]

lemma W_mul_of_disjoint {p q : Word} (h : Disjoint p.support q.support) :
    W p * W q = W (wordMul p q) := by
  rw [W_mul, wordPhase_eq_one_of_disjoint h, one_smul]

lemma isSelfAdjoint_W (p : Word) : IsSelfAdjoint (W p) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪toLp (W p x), toLp y⟫_ℂ = ⟪toLp x, toLp (W p y)⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine (tsum_congr fun w ↦ ?_).trans
    ((wordMulEquiv p).tsum_eq fun i : Word ↦ ⟪toLp x i, toLp (W p y) i⟫_ℂ)
  simp only [RCLike.inner_apply, W_apply_coord]
  change toLp y w * starRingEnd ℂ (wordPhase p (wordMul p w) * toLp x (wordMul p w)) =
      wordPhase p (wordMul p (wordMul p w)) * toLp y (wordMul p (wordMul p w)) *
        starRingEnd ℂ (toLp x (wordMul p w))
  rw [map_mul, ← wordMul_assoc, wordMul_self, wordMul_zero_left,
    ← Complex.star_def, star_wordPhase_mul p w]
  ring

lemma isProj_W (p : Word) : IsProj (W p) → p = 0 := by
  intro hp
  have h1 : W p = 1 := by
    have := hp.idem; rw [W_mul_self] at this; exact this.symm
  exact W_injective (h1.trans W_zero.symm)

lemma isSelfAdjoint_R (p : Word) : IsSelfAdjoint (R p) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪toLp (R p x), toLp y⟫_ℂ = ⟪toLp x, toLp (R p y)⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine (tsum_congr fun w ↦ ?_).trans
    ((wordMulEquiv p).tsum_eq fun i : Word ↦ ⟪toLp x i, toLp (R p y) i⟫_ℂ)
  simp only [RCLike.inner_apply]
  change toLp y w * starRingEnd ℂ (toLp (R p x) w) =
      toLp (R p y) (wordMul p w) * starRingEnd ℂ (toLp x (wordMul p w))
  rw [R_apply_coord p x w, R_apply_coord p y (wordMul p w), wordMul_comm p w,
    map_mul, wordMul_assoc, wordMul_self, wordMul_zero_right,
    ← Complex.star_def, star_wordPhase_mul_right w p]
  ring

lemma W_comm_R (p q : Word) : W p * R q = R q * W p := by
  ext1 x; change toLp (W p (R q x)) = toLp (R q (W p x)); ext w
  change toLp (W p (R q x)) w = toLp (R q (W p x)) w
  rw [W_apply_coord, R_apply_coord, R_apply_coord, W_apply_coord]
  let u := wordMul (wordMul p w) q
  have h1 : wordMul p w = wordMul u q := by
    dsimp [u]; rw [wordMul_assoc, wordMul_self, wordMul_zero_right]
  have h2 : wordMul w q = wordMul p u := by
    dsimp [u]; rw [← wordMul_assoc, ← wordMul_assoc, wordMul_self, wordMul_zero_left]
  have h3 : wordMul p (wordMul w q) = u := by
    rw [h2, ← wordMul_assoc, wordMul_self, wordMul_zero_left]
  rw [h3]
  change wordPhase p (wordMul p w) * (wordPhase u q * toLp x u) =
    wordPhase (wordMul w q) q * (wordPhase p u * toLp x u)
  rw [h1, h2, ← mul_assoc, ← mul_assoc, wordPhase_cocycle p u q]
  ring

lemma W_conj (p q : Word) : W p * W q * W p = wordConjSign p q • W q := by
  rw [W_mul, smul_mul_assoc, W_mul, smul_smul, wordMul_assoc, wordMul_comm q p,
    ← wordMul_assoc, wordMul_self, wordMul_zero_left, wordConjSign_eq]

lemma W_comm_of_agree {p q : Word} (h : ∀ α : Idx, p α = .I ∨ q α = .I ∨ p α = q α) :
    W p * W q = W q * W p := by
  have hconj := W_conj p q
  rw [wordConjSign_eq_one_of_agree h, one_smul] at hconj
  calc
    W p * W q = W p * W q * (W p * W p) := by rw [W_mul_self, mul_one]
    _ = (W p * W q * W p) * W p := by simp only [mul_assoc]
    _ = W q * W p := by rw [hconj]

lemma W_comm_of_disjoint {p q : Word} (h : Disjoint p.support q.support) :
    W p * W q = W q * W p := by
  refine W_comm_of_agree fun α ↦ ?_
  by_cases hp : p α = .I
  · exact Or.inl hp
  · have hαp : α ∈ p.support := Finsupp.mem_support_iff.mpr (by rw [← pauli_I_eq_zero]; exact hp)
    have hαq : α ∉ q.support := Finset.disjoint_left.mp h hαp
    exact Or.inr (Or.inl (by simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp hαq))

lemma σ_conj_σ (j₁ j₂ : Fin 3) (α β : Idx) :
    σ j₁ α * σ j₂ β * σ j₁ α = (if α = β ∧ j₁ ≠ j₂ then (-1 : ℂ) else 1) • σ j₂ β := by
  rw [σ, σ, W_conj]
  congr 1
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [true_and, ne_eq, not_true_eq_false, ↓reduceIte]
      exact wordConjSign_eq_one_of_agree fun γ ↦ by
        by_cases hγ : γ = α
        · subst hγ; exact Or.inr (Or.inr rfl)
        · exact Or.inl (by simp [Finsupp.single_eq_of_ne hγ, pauli_zero_eq_I])
    · simp only [true_and, ne_eq, hj, not_false_eq_true, ↓reduceIte]
      rw [wordConjSign_eq_prod_of_subset (s := {α})
        (by intro γ hγ; simpa using Finsupp.support_single_subset hγ)
        (by intro γ hγ; simpa using Finsupp.support_single_subset hγ)]
      simp only [Finset.prod_singleton, Finsupp.single_eq_same]
      exact pauliConjSign_flip (spinToPauli_ne_I j₁) (spinToPauli_ne_I j₂)
        (fun h ↦ hj (spinToPauli_injective h))
  · simp only [hαβ, false_and, ↓reduceIte]
    exact wordConjSign_eq_one_of_agree fun γ ↦ by
      by_cases hγ : γ = α
      · subst hγ; exact Or.inr (Or.inl (by simp [Finsupp.single_eq_of_ne hαβ, pauli_zero_eq_I]))
      · exact Or.inl (by simp [Finsupp.single_eq_of_ne hγ, pauli_zero_eq_I])

lemma σ_comm_of_ne {j₁ j₂ : Fin 3} {α β : Idx} (h : α ≠ β) :
    σ j₁ α * σ j₂ β = σ j₂ β * σ j₁ α := by
  have hc := σ_conj_σ j₁ j₂ α β
  simp only [h, false_and, ↓reduceIte, one_smul] at hc
  calc
    σ j₁ α * σ j₂ β = σ j₁ α * σ j₂ β * (σ j₁ α * σ j₁ α) := by rw [σ, W_mul_self, mul_one]
    _ = (σ j₁ α * σ j₂ β * σ j₁ α) * σ j₁ α := by simp only [mul_assoc]
    _ = σ j₂ β * σ j₁ α := by rw [hc]

lemma σ_mul_self (j : Fin 3) (α : Idx) : σ j α * σ j α = 1 := W_mul_self _

lemma isSelfAdjoint_σ (j : Fin 3) (α : Idx) : IsSelfAdjoint (σ j α) := isSelfAdjoint_W _

lemma σ_anticomm_of_ne {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) (α : Idx) :
    σ j₁ α * σ j₂ α * σ j₁ α = - σ j₂ α := by
  have hc := σ_conj_σ j₁ j₂ α α
  simp only [true_and, ne_eq, hj, not_false_eq_true, ↓reduceIte] at hc
  exact hc.trans (neg_one_smul ℂ (σ j₂ α))

lemma W_flip_single {p : Word} (hp : p ≠ 0) :
    ∃ (j : Fin 3) (α : Idx), σ j α * W p * σ j α = - W p := by
  have hsupp : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  obtain ⟨α, hα⟩ := hsupp
  have hpα : p α ≠ .I := by rw [pauli_I_eq_zero]; exact Finsupp.mem_support_iff.mp hα
  let j : Fin 3 := if p α = .X then 1 else 0
  have hj_ne : spinToPauli j ≠ p α := by
    dsimp [j]; split_ifs with hx
    · rw [hx]; decide
    · exact Ne.symm hx
  refine ⟨j, α, ?_⟩
  rw [σ, W_conj]
  have hsign : wordConjSign (Finsupp.single α (spinToPauli j)) p = -1 := by
    rw [wordConjSign]
    have hα_s : α ∈ (Finsupp.single α (spinToPauli j)).support ∪ p.support :=
      Finset.mem_union_right _ hα
    rw [← Finset.mul_prod_erase _ _ hα_s]
    have h1 : pauliConjSign ((Finsupp.single α (spinToPauli j)) α) (p α) = -1 := by
      rw [Finsupp.single_eq_same]
      exact pauliConjSign_flip (spinToPauli_ne_I j) hpα hj_ne
    have h2 : ∏ β ∈ ((Finsupp.single α (spinToPauli j)).support ∪ p.support).erase α,
        pauliConjSign ((Finsupp.single α (spinToPauli j)) β) (p β) = 1 := by
      refine Finset.prod_eq_one fun β hβ ↦ ?_
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      rw [Finsupp.single_eq_of_ne hne, pauli_zero_eq_I]
      exact pauliConjSign_eq_one (Or.inl rfl)
    rw [h1, h2, mul_one]
  rw [hsign, neg_one_smul ℂ (W p)]

lemma W_mem_adjoin_of_subset {p : Word} {T : Set (H →L[ℂ] H)}
    (hT : ∀ α ∈ p.support, W (Finsupp.single α (p α)) ∈ T) :
    W p ∈ StarAlgebra.adjoin ℂ T := by
  classical
  have hgen : ∀ (s : Finset Idx) (q : Word), q.support ⊆ s →
      (∀ α ∈ q.support, W (Finsupp.single α (q α)) ∈ T) →
      W q ∈ StarAlgebra.adjoin ℂ T := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro q hq _
      have h0 : q = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hq)
      rw [h0, W_zero]
      exact one_mem _
    | insert α s hαs ih =>
      intro q hq hqT
      by_cases hαq : α ∈ q.support
      · let q₁ : Word := Finsupp.single α (q α)
        let q₂ : Word := q.erase α
        have hq₂_supp : q₂.support ⊆ s := by
          intro β hβ
          have hne : β ≠ α := (Finsupp.mem_support_iff.mp hβ |> fun h ↦ by
            intro heq; subst heq; exact h (by simp [q₂]))
          rcases Finset.mem_insert.mp (hq (by
            rw [Finsupp.mem_support_iff]; simpa [q₂, Finsupp.erase_ne hne] using
              Finsupp.mem_support_iff.mp hβ)) with rfl | hb
          · exact absurd rfl hne
          · exact hb
        have hdisj : Disjoint q₁.support q₂.support := by
          rw [Finset.disjoint_left]
          intro β h1 h2
          have hba : β = α := by simpa using Finsupp.support_single_subset h1
          subst hba
          exact (Finsupp.mem_support_iff.mp h2) (by simp [q₂])
        have hmul_eq : wordMul q₁ q₂ = q := by
          ext β
          rw [wordMul_apply]
          by_cases hba : β = α
          · subst hba; simp [q₁, q₂, pauli_zero_eq_I, pauliMul_I_right]
          · simp [q₁, q₂, Finsupp.single_eq_of_ne hba, Finsupp.erase_ne hba,
              pauli_zero_eq_I, pauliMul_I_left]
        have hW : W q = W q₁ * W q₂ := by rw [W_mul_of_disjoint hdisj, hmul_eq]
        rw [hW]
        refine mul_mem (StarAlgebra.subset_adjoin ℂ T (hqT α hαq)) (ih q₂ hq₂_supp fun β hβ ↦ ?_)
        have hne : β ≠ α := fun heq ↦ by
          subst heq; exact (Finsupp.mem_support_iff.mp hβ) (by simp [q₂])
        have heq_q : q₂ β = q β := Finsupp.erase_ne hne
        rw [heq_q]
        refine hqT β ?_
        rw [Finsupp.mem_support_iff, ← heq_q]
        exact Finsupp.mem_support_iff.mp hβ
      · refine ih q (fun β hβ ↦ ?_) hqT
        rcases Finset.mem_insert.mp (hq hβ) with rfl | hb
        · exact absurd hβ hαq
        · exact hb
  exact hgen p.support p Finset.Subset.rfl hT

end HilbertSpaceAndOperators

section AlgebraBFAndB

/-- The finite-dimensional unital `⋆`-subalgebra `B_F = span {W p | supp p ⊆ F}`. -/
noncomputable def BF (F : Finset Idx) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := (Submodule.span ℂ {x : H →L[ℂ] H | ∃ p : Word, p.support ⊆ F ∧ x = W p} : Set (H →L[ℂ] H))
  one_mem' := Submodule.subset_span ⟨0, by simp, W_zero.symm⟩
  mul_mem' {x y} hx hy := by
    change x ∈ Submodule.span ℂ _ at hx
    change y ∈ Submodule.span ℂ _ at hy
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨p, hp, rfl⟩
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨q, hq, rfl⟩
        rw [W_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨wordMul p q, (support_wordMul_subset p q).trans (Finset.union_subset hp hq), rfl⟩)
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp only [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c _ _ h₁ => simp only [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h₁ => simp only [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁
  zero_mem' := Submodule.zero_mem _
  add_mem' hx hy := Submodule.add_mem _ hx hy
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, by simp, W_zero.symm⟩)
  star_mem' {x} hx := by
    change x ∈ Submodule.span ℂ _ at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨p, hp, rfl⟩
      rw [(isSelfAdjoint_W p).star_eq]
      exact Submodule.subset_span ⟨p, hp, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [star_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h₁ => simp only [star_smul]; exact Submodule.smul_mem _ _ h₁

lemma W_mem_BF {F : Finset Idx} {p : Word} (hp : p.support ⊆ F) : W p ∈ BF F :=
  Submodule.subset_span ⟨p, hp, rfl⟩

lemma σ_mem_BF {F : Finset Idx} (j : Fin 3) {α : Idx} (hα : α ∈ F) : σ j α ∈ BF F :=
  W_mem_BF (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hα))

lemma BF_mono {F₁ F₂ : Finset Idx} (h : F₁ ⊆ F₂) : BF F₁ ≤ BF F₂ := by
  intro x hx
  change x ∈ Submodule.span ℂ _ at hx
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

instance instFinite_BF (F : Finset Idx) : Module.Finite ℂ (BF F) := by
  have hfin_w : Finite {p : Word // p.support ⊆ F} := by
    refine Finite.of_injective (fun p : {p : Word // p.support ⊆ F} ↦ fun α : F ↦ p.1 α.1) ?_
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    apply Subtype.ext; ext α
    by_cases hα : α ∈ F
    · exact congrFun heq ⟨α, hα⟩
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hα (hp₁ h),
          Finsupp.notMem_support_iff.mp fun h ↦ hα (hp₂ h)]
  have hfin_gen : ({x : H →L[ℂ] H | ∃ p : Word, p.support ⊆ F ∧ x = W p}).Finite := by
    refine (Set.finite_range fun p : {p : Word // p.support ⊆ F} ↦ W p.1).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  exact Module.Finite.span_of_finite ℂ hfin_gen

@[instance]
lemma isClosed_BF (F : Finset Idx) : IsClosed (BF F : Set (H →L[ℂ] H)) := by
  have : Module.Finite ℂ (BF F).toSubalgebra.toSubmodule := instFinite_BF F
  exact Submodule.isClosed_of_finiteDimensional (BF F).toSubalgebra.toSubmodule

/-- The norm closure of the linear span of the Pauli words on `Idx`. -/
noncomputable def B : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range W)).topologicalClosure

@[instance]
lemma isClosed_B : IsClosed (B : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

lemma W_mem_B (p : Word) : W p ∈ B :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨p, rfl⟩)

lemma σ_mem_B (j : Fin 3) (α : Idx) : σ j α ∈ B := W_mem_B _

lemma BF_le_B (F : Finset Idx) : BF F ≤ B := by
  intro x hx
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem _ hu => rcases hu with ⟨p, _, rfl⟩; exact W_mem_B p
  | zero => exact zero_mem B
  | add _ _ _ _ h₁ h₂ => exact B.add_mem h₁ h₂
  | smul c _ _ h₁ => exact B.smul_mem h₁ c

lemma B_eq_closure_span_W :
    (B : Set (H →L[ℂ] H)) = closure (Submodule.span ℂ (Set.range W) : Set (H →L[ℂ] H)) := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { toSubalgebra :=
        { carrier := (Submodule.span ℂ (Set.range W) : Set (H →L[ℂ] H))
          one_mem' := Submodule.subset_span ⟨0, W_zero⟩
          mul_mem' := fun {x y} hx hy ↦ by
            induction hx using Submodule.span_induction with
            | mem u hu =>
              rcases hu with ⟨p, rfl⟩
              induction hy using Submodule.span_induction with
              | mem v hv =>
                rcases hv with ⟨q, rfl⟩
                rw [W_mul]
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨wordMul p q, rfl⟩)
              | zero => simp
              | add _ _ _ _ h₁ h₂ => simp only [mul_add]; exact Submodule.add_mem _ h₁ h₂
              | smul c _ _ h₁ => simp only [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
            | zero => simp
            | add _ _ _ _ h₁ h₂ => simp only [add_mul]; exact Submodule.add_mem _ h₁ h₂
            | smul c _ _ h₁ => simp only [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁
          zero_mem' := Submodule.zero_mem _
          add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
          algebraMap_mem' := fun c ↦ by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, W_zero⟩) }
      star_mem' := fun {x} hx ↦ by
        induction hx using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨p, rfl⟩
          rw [(isSelfAdjoint_W p).star_eq]
          exact Submodule.subset_span ⟨p, rfl⟩
        | zero => simp
        | add _ _ _ _ h₁ h₂ => simp only [star_add]; exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ h₁ => simp only [star_smul]; exact Submodule.smul_mem _ _ h₁ }
  have hS_sub : S ≤ StarAlgebra.adjoin ℂ (Set.range W) := by
    intro x hx
    change x ∈ (Submodule.span ℂ (Set.range W) : Set (H →L[ℂ] H)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact StarAlgebra.subset_adjoin ℂ _ hy
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul c _ _ hx => exact (StarAlgebra.adjoin ℂ (Set.range W)).smul_mem hx c
  have hadj_sub : StarAlgebra.adjoin ℂ (Set.range W) ≤ S :=
    StarAlgebra.adjoin_le fun _ hx ↦ Submodule.subset_span hx
  rw [B, StarSubalgebra.topologicalClosure_coe]
  exact congrArg closure (congrArg SetLike.coe (le_antisymm hadj_sub hS_sub))

lemma B_eq_closure_iUnion_BF :
    (B : Set (H →L[ℂ] H)) = closure (⋃ F : Finset Idx, (BF F : Set (H →L[ℂ] H))) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (Set.iUnion_subset fun F ↦ BF_le_B F) isClosed_B)
  rw [B_eq_closure_span_W]
  refine closure_mono ?_
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨p, rfl⟩
    exact Set.mem_iUnion.mpr ⟨p.support, W_mem_BF Finset.Subset.rfl⟩
  | zero => exact Set.mem_iUnion.mpr ⟨∅, zero_mem (BF ∅)⟩
  | add _ _ _ _ hu hv =>
    rcases Set.mem_iUnion.mp hu with ⟨F₁, h₁⟩
    rcases Set.mem_iUnion.mp hv with ⟨F₂, h₂⟩
    exact Set.mem_iUnion.mpr ⟨F₁ ∪ F₂,
      (BF (F₁ ∪ F₂)).add_mem (BF_mono Finset.subset_union_left h₁) (BF_mono Finset.subset_union_right h₂)⟩
  | smul c _ _ hu =>
    rcases Set.mem_iUnion.mp hu with ⟨F, h⟩
    exact Set.mem_iUnion.mpr ⟨F, (BF F).smul_mem h c⟩

lemma B_eq_closure_adjoin_σ :
    B = (StarAlgebra.adjoin ℂ {x : H →L[ℂ] H | ∃ (j : Fin 3) (α : Idx), x = σ j α}).topologicalClosure := by
  apply le_antisymm
  · refine closure_minimal (StarAlgebra.adjoin_le ?_) (StarSubalgebra.isClosed_topologicalClosure _)
    rintro _ ⟨p, rfl⟩
    refine StarSubalgebra.le_topologicalClosure _ (W_mem_adjoin_of_subset fun α hα ↦ ?_)
    have hne : p α ≠ .I := by rw [pauli_I_eq_zero]; exact Finsupp.mem_support_iff.mp hα
    obtain ⟨j, hj⟩ := exists_spinToPauli_of_ne_I hne
    exact ⟨j, α, by rw [σ, hj]⟩
  · refine closure_minimal (StarAlgebra.adjoin_le ?_) isClosed_B
    rintro _ ⟨j, α, rfl⟩
    exact σ_mem_B j α

lemma BF_singleton_le_adjoin_two {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) (α : Idx) :
    BF {α} ≤ StarAlgebra.adjoin ℂ ({σ j₁ α, σ j₂ α} : Set (H →L[ℂ] H)) := by
  intro x hx
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨p, hp, rfl⟩
    by_cases hp0 : p = 0
    · rw [hp0, W_zero]; exact one_mem _
    · have hsupp : p.support = {α} := by
        apply Finset.Subset.antisymm hp
        obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr hp0
        have : β = α := Finset.mem_singleton.mp (hp hβ)
        subst this; exact Finset.singleton_subset_iff.mpr hβ
      have hα_ne : p α ≠ .I := by
        rw [pauli_I_eq_zero]
        exact Finsupp.mem_support_iff.mp (hsupp ▸ Finset.mem_singleton_self α)
      have hp_eq : p = Finsupp.single α (p α) := by
        ext β
        by_cases hβα : β = α
        · subst hβα; simp
        · rw [Finsupp.single_eq_of_ne hβα, pauli_zero_eq_I]
          have : β ∉ p.support := by rw [hsupp]; simp [hβα]
          simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp this
      rw [hp_eq]
      obtain ⟨j, hj_eq⟩ := exists_spinToPauli_of_ne_I hα_ne
      rw [← hj_eq, show W (Finsupp.single α (spinToPauli j)) = σ j α from rfl]
      by_cases h1 : j = j₁
      · subst h1; exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _)
      · by_cases h2 : j = j₂
        · subst h2; exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · have hmul : σ j₁ α * σ j₂ α = pauliPhase (spinToPauli j₁) (spinToPauli j₂) • σ j α := by
            rw [σ, σ, W_mul]
            have hpm : pauliMul (spinToPauli j₁) (spinToPauli j₂) = spinToPauli j := by
              fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j <;>
                first
                | rfl
                | (exfalso; exact hj rfl)
                | (exfalso; exact h1 rfl)
                | (exfalso; exact h2 rfl)
            have hwm : wordMul (Finsupp.single α (spinToPauli j₁))
                (Finsupp.single α (spinToPauli j₂)) = Finsupp.single α (spinToPauli j) := by
              ext β; rw [wordMul_apply]
              by_cases hβα : β = α
              · subst hβα; simp [hpm]
              · simp [Finsupp.single_eq_of_ne hβα, pauli_zero_eq_I, pauliMul_I_left]
            have hph : wordPhase (Finsupp.single α (spinToPauli j₁))
                (Finsupp.single α (spinToPauli j₂)) =
                pauliPhase (spinToPauli j₁) (spinToPauli j₂) := by
              rw [wordPhase_eq_prod_of_subset (s := {α})
                Finsupp.support_single_subset Finsupp.support_single_subset]
              simp
            rw [hwm, hph, σ]
          have hph_ne : pauliPhase (spinToPauli j₁) (spinToPauli j₂) ≠ 0 := by
            intro h0; have := norm_pauliPhase (spinToPauli j₁) (spinToPauli j₂); simp [h0] at this
          have hσ : σ j α = (pauliPhase (spinToPauli j₁) (spinToPauli j₂))⁻¹ • (σ j₁ α * σ j₂ α) := by
            rw [hmul, smul_smul, inv_mul_cancel₀ hph_ne, one_smul]
          rw [hσ]
          exact Subalgebra.smul_mem _ (mul_mem
            (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _))
            (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) _
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul c _ _ h₁ => exact Subalgebra.smul_mem _ h₁ c

end AlgebraBFAndB

section FactorMAndTrace

lemma R_mem_centralizer_B (p : Word) : R p ∈ Set.centralizer (B : Set (H →L[ℂ] H)) := by
  rw [Set.mem_centralizer_iff]
  intro b hb
  have hcl : ∀ x ∈ (StarAlgebra.adjoin ℂ (Set.range W) : Set (H →L[ℂ] H)),
      x * R p = R p * x := by
    intro x hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem _ hy => rcases hy with ⟨q, rfl⟩; exact W_comm_R q p
    | add _ _ _ _ hx hy => simp [add_mul, mul_add, hx, hy]
    | mul _ _ _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    | star _ _ hx =>
      have h := congrArg star hx
      simpa [star_mul, (isSelfAdjoint_R p).star_eq] using h.symm
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  exact closure_minimal (fun _ hx ↦ hcl _ hx) (isClosed_eq (continuous_mul_const _) (continuous_const_mul _)) hb

/-- The von Neumann algebra `M = B'' ⊆ B(H)`. -/
noncomputable def M : Set (H →L[ℂ] H) :=
  Set.centralizer (Set.centralizer (B : Set (H →L[ℂ] H)))

lemma B_subset_M : (B : Set (H →L[ℂ] H)) ⊆ M := Set.subset_centralizer_centralizer

lemma M_one : (1 : H →L[ℂ] H) ∈ M := B_subset_M (one_mem B)
lemma M_zero : (0 : H →L[ℂ] H) ∈ M := B_subset_M (zero_mem B)
lemma M_add {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : x + y ∈ M :=
  fun z hz ↦ by simp [add_mul, mul_add, hx z hz, hy z hz]
lemma M_sub {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : x - y ∈ M :=
  fun z hz ↦ by simp [sub_mul, mul_sub, hx z hz, hy z hz]
lemma M_mul {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : x * y ∈ M :=
  fun z hz ↦ by calc z * (x * y) = (z * x) * y := (mul_assoc _ _ _).symm
    _ = (x * z) * y := by rw [hx z hz]
    _ = x * (z * y) := mul_assoc _ _ _
    _ = x * (y * z) := by rw [hy z hz]
    _ = (x * y) * z := (mul_assoc _ _ _).symm
lemma M_smul (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : c • x ∈ M :=
  fun z hz ↦ by simp [hx z hz]
lemma M_star {x : H →L[ℂ] H} (hx : x ∈ M) : star x ∈ M :=
  star_mem_centralizer_of_star_closed
    (fun _ hz ↦ star_mem_centralizer_of_star_closed (fun _ hb ↦ star_mem hb) hz) hx

lemma isClosed_centralizer_set (s : Set (H →L[ℂ] H)) : IsClosed (Set.centralizer s) :=
  isClosed_of_isClosed_wot (isClosed_centralizer_wot s)

lemma isClosed_M : IsClosed M := isClosed_centralizer_set _

lemma centralizer_M_eq_centralizer_B :
    Set.centralizer M = Set.centralizer (B : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (Set.centralizer_subset B_subset_M) ?_
  exact fun _ hz _ hx ↦ (hx _ hz).symm

/-- The vector state on `B(H)` induced by `Ω`. Its restriction to `M = B''` is a faithful trace. -/
noncomputable def τ (x : H →L[ℂ] H) : ℂ := ⟪Ω, x Ω⟫_ℂ

@[simp] lemma τ_zero : τ 0 = 0 := by simp [τ]
@[simp] lemma τ_one : τ 1 = 1 := by simp [τ, inner_self_eq_norm_sq_to_K, norm_Ω]
lemma τ_add (x y : H →L[ℂ] H) : τ (x + y) = τ x + τ y := by simp [τ, inner_add_right]
lemma τ_sub (x y : H →L[ℂ] H) : τ (x - y) = τ x - τ y := by simp [τ, inner_sub_right]
lemma τ_smul (c : ℂ) (x : H →L[ℂ] H) : τ (c • x) = c * τ x := by simp [τ, inner_smul_right]
lemma τ_star (x : H →L[ℂ] H) : τ (star x) = star (τ x) := by
  rw [τ, τ, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    Complex.star_def, inner_conj_symm]

lemma continuous_τ : Continuous τ :=
  continuous_const.inner (ContinuousLinearMap.apply ℂ H Ω).continuous

lemma τ_star_mul_self (x : H →L[ℂ] H) : τ (star x * x) = (‖x Ω‖ : ℂ) ^ 2 := by
  change ⟪Ω, ContinuousLinearMap.adjoint x (x Ω)⟫_ℂ = (‖x Ω‖ : ℂ) ^ 2
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma τ_W (p : Word) : τ (W p) = if p = 0 then 1 else 0 := by
  rw [τ, W_apply_Ω, Ω]
  by_cases h : p = 0
  · subst h; rw [ite_eq_left rfl, inner_basisVec_self]
  · simp [h, inner_basisVec_ne (Ne.symm h)]

lemma Ω_separating_M {x : H →L[ℂ] H} (hx : x ∈ M) (h0 : x Ω = 0) : x = 0 := by
  refine ext_of_basisVec fun p ↦ ?_
  rw [← R_apply_Ω p]
  have hcomm : R p * x = x * R p := hx (R p) (R_mem_centralizer_B p)
  calc
    x (R p Ω) = (x * R p) Ω := rfl
    _ = (R p * x) Ω := by rw [← hcomm]
    _ = R p (x Ω) := rfl
    _ = 0 := by rw [h0, map_zero]

lemma τ_tracial_M_W {x : H →L[ℂ] H} (hx : x ∈ M) (p : Word) : τ (x * W p) = τ (W p * x) := by
  rw [τ, τ]
  change ⟪Ω, x (W p Ω)⟫_ℂ = ⟪Ω, W p (x Ω)⟫_ℂ
  rw [W_apply_Ω, ← R_apply_Ω p]
  have hcomm : R p * x = x * R p := hx (R p) (R_mem_centralizer_B p)
  calc
    ⟪Ω, x (R p Ω)⟫_ℂ = ⟪Ω, (x * R p) Ω⟫_ℂ := rfl
    _ = ⟪Ω, R p (x Ω)⟫_ℂ := by rw [← hcomm]; rfl
    _ = ⟪R p Ω, x Ω⟫_ℂ := (isSelfAdjoint_inner_left_eq_right (isSelfAdjoint_R p) Ω (x Ω)).symm
    _ = ⟪W p Ω, x Ω⟫_ℂ := by rw [R_apply_Ω, W_apply_Ω]
    _ = ⟪Ω, W p (x Ω)⟫_ℂ := isSelfAdjoint_inner_left_eq_right (isSelfAdjoint_W p) Ω (x Ω)

lemma τ_tracial_M_B {x : H →L[ℂ] H} (hx : x ∈ M) {b : H →L[ℂ] H} (hb : b ∈ B) :
    τ (x * b) = τ (b * x) := by
  have hclosed : IsClosed {b : H →L[ℂ] H | τ (x * b) = τ (b * x)} :=
    isClosed_eq (continuous_τ.comp (continuous_const_mul x))
      (continuous_τ.comp (continuous_mul_const x))
  have hspan : ∀ y ∈ (Submodule.span ℂ (Set.range W) : Set (H →L[ℂ] H)),
      τ (x * y) = τ (y * x) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hz => rcases hz with ⟨p, rfl⟩; exact τ_tracial_M_W hx p
    | zero => simp
    | add _ _ _ _ hu hv => simp [mul_add, add_mul, τ_add, hu, hv]
    | smul c _ _ hu => simp [τ_smul, hu]
  change b ∈ (B : Set (H →L[ℂ] H)) at hb
  rw [B_eq_closure_span_W] at hb
  exact closure_minimal (fun _ hy ↦ hspan _ hy) hclosed hb

lemma τ_tracial_B {a b : H →L[ℂ] H} (ha : a ∈ B) (hb : b ∈ B) : τ (a * b) = τ (b * a) :=
  τ_tracial_M_B (B_subset_M ha) hb

lemma τ_faithful_M {x : H →L[ℂ] H} (hx : x ∈ M) (h : τ (star x * x) = 0) : x = 0 := by
  rw [τ_star_mul_self] at h
  have hnorm : ‖x Ω‖ = 0 := by
    have hre := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using hre
  exact Ω_separating_M hx (norm_eq_zero.mp hnorm)

/-- `M = B''` is a factor (`M ∩ M' = ℂ1`). -/
theorem M_isFactor {z : H →L[ℂ] H} (hz : z ∈ M)
    (hzc : z ∈ Set.centralizer (B : Set (H →L[ℂ] H))) :
    ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  refine ⟨τ z, ?_⟩
  have hz_diff : z - τ z • (1 : H →L[ℂ] H) ∈ M := M_sub hz (M_smul _ M_one)
  have hτ_van : ∀ p : Word, p ≠ 0 → τ (W p * z) = 0 := by
    intro p hp
    obtain ⟨j, α, hflip⟩ := W_flip_single hp
    have hsj : σ j α ∈ B := σ_mem_B j α
    have hcomm : σ j α * z = z * σ j α := hzc (σ j α) hsj
    have hprod : W p * z ∈ M := M_mul (B_subset_M (W_mem_B p)) hz
    have heq : -(W p * z) = (σ j α * (W p * z)) * σ j α := by
      calc
        -(W p * z) = (- W p) * z := (neg_mul (W p) z).symm
        _ = (σ j α * W p * σ j α) * z := by rw [hflip]
        _ = σ j α * W p * (σ j α * z) := by simp only [mul_assoc]
        _ = σ j α * W p * (z * σ j α) := by rw [hcomm]
        _ = (σ j α * (W p * z)) * σ j α := by simp only [mul_assoc]
    have hneg : τ (W p * z) = - τ (W p * z) := by
      calc
        τ (W p * z) = τ ((W p * z) * (σ j α * σ j α)) := by rw [σ, W_mul_self, mul_one]
        _ = τ (((W p * z) * σ j α) * σ j α) := by simp only [mul_assoc]
        _ = τ (σ j α * ((W p * z) * σ j α)) := τ_tracial_M_B (M_mul hprod (B_subset_M hsj)) hsj
        _ = τ (-(W p * z)) := by rw [← mul_assoc, ← heq]
        _ = τ ((-1 : ℂ) • (W p * z)) := by rw [← neg_one_smul ℂ (W p * z)]
        _ = - τ (W p * z) := by rw [τ_smul]; ring
    linear_combination (2⁻¹ : ℂ) * hneg
  have hΩ0 : (z - τ z • (1 : H →L[ℂ] H)) Ω = 0 := by
    refine eq_zero_of_inner_basisVec fun p ↦ ?_
    rw [← W_apply_Ω p, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right]
    have h1 : ⟪W p Ω, z Ω⟫_ℂ = τ (W p * z) := by
      simpa [τ] using isSelfAdjoint_inner_left_eq_right (isSelfAdjoint_W p) Ω (z Ω)
    have h2 : ⟪W p Ω, Ω⟫_ℂ = τ (W p) := by
      simpa [τ] using isSelfAdjoint_inner_left_eq_right (isSelfAdjoint_W p) Ω Ω
    rw [h1, h2, τ_W p]
    by_cases hp : p = 0
    · subst hp; simp [W_zero, τ]
    · simp [hp, hτ_van p hp]
  exact sub_eq_zero.mp (Ω_separating_M hz_diff hΩ0)

lemma nontrivial_H : Nontrivial H := ⟨⟨Ω, 0, fun h ↦ by simpa [norm_Ω] using congrArg norm h⟩⟩

lemma orthonormal_singleX : Orthonormal ℂ (fun α : Idx ↦ basisVec (Finsupp.single α .X)) := by
  refine ⟨fun α ↦ norm_basisVec _, fun α β hne ↦ ?_⟩
  dsimp only
  apply inner_basisVec_ne
  intro heq
  apply hne
  have h := congrArg (fun p : Word ↦ p α) heq
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h
  cases h

lemma infiniteDimensional_B : ¬ Module.Finite ℂ B := by
  intro hfin
  let evalΩ : B →ₗ[ℂ] H :=
    { toFun := fun b ↦ b.1 Ω
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hli : LinearIndependent ℂ (fun α : Idx ↦ (⟨σ 0 α, σ_mem_B 0 α⟩ : B)) := by
    apply LinearIndependent.of_comp evalΩ
    have hcomp : (evalΩ ∘ fun α : Idx ↦ (⟨σ 0 α, σ_mem_B 0 α⟩ : B)) =
        fun α : Idx ↦ basisVec (Finsupp.single α .X) := by
      ext α : 1; exact W_apply_Ω _
    rw [hcomp]
    exact orthonormal_singleX.linearIndependent
  have : Finite Idx := hli.finite
  exact not_countable_idx inferInstance

/-- Any `⋆`-subalgebra of `B(H)` containing `{σ 0 α | α < ω₁}` is nonseparable. -/
theorem not_separableSpace_of_sigma_subset (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (hS : ∀ α : Idx, σ 0 α ∈ S) : ¬ TopologicalSpace.SeparableSpace S := by
  intro hsep
  obtain ⟨D, hDc, hDd⟩ := hsep.exists_countable_dense
  have hdist : ∀ α β : Idx, α ≠ β → (1 : ℝ) < ‖σ 0 α - σ 0 β‖ := by
    intro α β hne
    have h1 : ‖(σ 0 α - σ 0 β) Ω‖ ≤ ‖σ 0 α - σ 0 β‖ := by
      simpa [norm_Ω] using (σ 0 α - σ 0 β).le_opNorm Ω
    have h2 : ‖(σ 0 α - σ 0 β) Ω‖ ^ 2 = 2 := by
      have hne_w : Finsupp.single α Pauli.X ≠ Finsupp.single β Pauli.X := by
        intro heq
        have h := congrArg (fun p : Word ↦ p α) heq
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h
        cases h
      rw [sub_apply, σ, σ, W_apply_Ω, W_apply_Ω, norm_sub_sq (𝕜 := ℂ),
        norm_basisVec, norm_basisVec]
      have hre0 : ⟪basisVec (Finsupp.single α Pauli.X), basisVec (Finsupp.single β Pauli.X)⟫_ℂ = 0 :=
        inner_basisVec_ne hne_w
      rw [show spinToPauli 0 = Pauli.X from rfl, hre0]
      norm_num
    have h3 : (1 : ℝ) < ‖(σ 0 α - σ 0 β) Ω‖ := by nlinarith [norm_nonneg ((σ 0 α - σ 0 β) Ω)]
    exact h3.trans_le h1
  have hpick : ∀ α : Idx, ∃ d ∈ D, dist d (⟨σ 0 α, hS α⟩ : S) < 1 / 2 := fun α ↦ by
    obtain ⟨d, hd, hlt⟩ := Metric.mem_closure_iff.mp (hDd ⟨σ 0 α, hS α⟩) (1 / 2) (by norm_num)
    exact ⟨d, hd, by rwa [dist_comm]⟩
  choose f hf_mem hf_lt using hpick
  have hinj : Function.Injective f := by
    intro α β heq
    by_contra hne
    have htri : dist (⟨σ 0 α, hS α⟩ : S) ⟨σ 0 β, hS β⟩ ≤
        dist (f α) ⟨σ 0 α, hS α⟩ + dist (f β) ⟨σ 0 β, hS β⟩ := by
      rw [← heq, dist_comm (f α) ⟨σ 0 α, hS α⟩]
      exact dist_triangle _ _ _
    have hlt1 : dist (⟨σ 0 α, hS α⟩ : S) ⟨σ 0 β, hS β⟩ < 1 := by
      linarith [hf_lt α, hf_lt β]
    have hgt1 : (1 : ℝ) < dist (⟨σ 0 α, hS α⟩ : S) ⟨σ 0 β, hS β⟩ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hdist α β hne
    linarith
  have : Countable D := hDc.to_subtype
  exact not_countable_idx (Function.Injective.countable
    (f := fun α : Idx ↦ (⟨f α, hf_mem α⟩ : D)) fun _ _ h ↦ hinj (Subtype.mk.inj h))

end FactorMAndTrace

section DyadicTraceInB

/-- Finite-dimensional qubit Hilbert space `ℂ^{2^{|F|}}` indexed by `F → Bool`. -/
private abbrev FinH (F : Finset Idx) : Type := EuclideanSpace ℂ (F → Bool)

private noncomputable def finE {F : Finset Idx} (ω : F → Bool) : FinH F :=
  EuclideanSpace.single ω 1

private noncomputable def singlePauliAction (a : Pauli) (b : Bool) : Bool × ℂ :=
  match a with
  | .I => (b, 1)
  | .X => (!b, 1)
  | .Y => (!b, if b then -Complex.I else Complex.I)
  | .Z => (b, if b then -1 else 1)

private noncomputable def wordFlip {F : Finset Idx} (p : Word) (ω : F → Bool) : F → Bool :=
  fun α ↦ match p α.1 with
    | .X => !(ω α)
    | .Y => !(ω α)
    | _ => ω α

private noncomputable def wordSign {F : Finset Idx} (p : Word) (ω : F → Bool) : ℂ :=
  ∏ α : F, (singlePauliAction (p α.1) (ω α)).2

private lemma wordFlip_invol {F : Finset Idx} (p : Word) (ω : F → Bool) :
    wordFlip p (wordFlip p ω) = ω := by
  ext α; dsimp [wordFlip]; cases p α.1 <;> simp

private lemma wordFlip_eq_iff {F : Finset Idx} {p q : Word} (ω : F → Bool) :
    wordFlip p ω = wordFlip q ω ↔ ∀ α : F, (p α.1 = .X ∨ p α.1 = .Y) ↔ (q α.1 = .X ∨ q α.1 = .Y) := by
  constructor
  · intro h α
    have hα := congrFun h α
    dsimp [wordFlip] at hα
    cases hp : p α.1 <;> cases hq : q α.1 <;> simp [hp, hq] at hα ⊢
  · intro h; ext α; specialize h α
    dsimp [wordFlip]
    cases hp : p α.1 <;> cases hq : q α.1 <;> simp [hp, hq] at h ⊢

private lemma singlePauli_mul (a b : Pauli) (x : Bool) :
    (singlePauliAction a (singlePauliAction b x).1).1 = (singlePauliAction (pauliMul a b) x).1 ∧
    (singlePauliAction a (singlePauliAction b x).1).2 * (singlePauliAction b x).2 =
      pauliPhase a b * (singlePauliAction (pauliMul a b) x).2 := by
  cases a <;> cases b <;> cases x <;>
    simp [singlePauliAction, pauliMul, pauliPhase, Complex.I_mul_I]

private lemma singlePauli_star (a : Pauli) (x : Bool) :
    star (singlePauliAction a (singlePauliAction a x).1).2 = (singlePauliAction a x).2 := by
  cases a <;> cases x <;> simp [singlePauliAction]

private noncomputable def finW {F : Finset Idx} (p : Word) : FinH F →L[ℂ] FinH F :=
  ({ toFun := fun v ↦ WithLp.toLp 2 fun ω ↦ wordSign p (wordFlip p ω) * v (wordFlip p ω)
     map_add' := fun u v ↦ by ext ω; simp [mul_add]
     map_smul' := fun c v ↦ by ext ω; simp [mul_left_comm] } : FinH F →ₗ[ℂ] FinH F).toContinuousLinearMap

private lemma finW_apply_coord {F : Finset Idx} (p : Word) (v : FinH F) (ω : F → Bool) :
    (finW p v) ω = wordSign p (wordFlip p ω) * v (wordFlip p ω) := rfl

private lemma finW_apply_finE {F : Finset Idx} (p : Word) (ω : F → Bool) :
    finW p (finE ω) = wordSign p ω • finE (wordFlip p ω) := by
  ext ω'
  rw [finW_apply_coord, PiLp.smul_apply, smul_eq_mul]
  by_cases h : wordFlip p ω = ω'
  · subst h; rw [wordFlip_invol]; simp [finE]
  · have hne : wordFlip p ω' ≠ ω := fun heq ↦ h (by rw [← heq, wordFlip_invol])
    simp [finE, hne, Ne.symm h]

private lemma finW_zero {F : Finset Idx} : finW (F := F) 0 = 1 := by
  ext1 v; ext ω
  have hfl : wordFlip (F := F) 0 ω = ω := by
    ext α; simp [wordFlip, pauli_zero_eq_I]
  simp [finW_apply_coord, wordSign, singlePauliAction, pauli_zero_eq_I, hfl]

private lemma finW_mul {F : Finset Idx} (p q : Word) (hp : p.support ⊆ F) (hq : q.support ⊆ F) :
    finW (F := F) p * finW q = wordPhase p q • finW (wordMul p q) := by
  ext1 v
  have hcoord : ∀ (p' q' : Word) (ω : F → Bool),
      wordFlip p' (wordFlip q' ω) = wordFlip (wordMul p' q') ω ∧
      wordSign p' (wordFlip q' ω) * wordSign q' ω =
        (∏ α : F, pauliPhase (p' α.1) (q' α.1)) * wordSign (wordMul p' q') ω := by
    intro p' q' ω
    constructor
    · ext α
      have h1 := (singlePauli_mul (p' α.1) (q' α.1) (ω α)).1
      change (singlePauliAction (p' α.1) (singlePauliAction (q' α.1) (ω α)).1).1 =
        (singlePauliAction (pauliMul (p' α.1) (q' α.1)) (ω α)).1 at *
      have heq_f : ∀ a x, wordFlip a x α = (singlePauliAction (a α.1) (x α)).1 := fun a x ↦ by
        dsimp [wordFlip, singlePauliAction]; cases a α.1 <;> rfl
      rw [heq_f, heq_f, heq_f]; exact h1
    · dsimp [wordSign]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      have heq_f : wordFlip q' ω α = (singlePauliAction (q' α.1) (ω α)).1 := by
        dsimp [wordFlip, singlePauliAction]; cases q' α.1 <;> rfl
      rw [heq_f]
      exact (singlePauli_mul (p' α.1) (q' α.1) (ω α)).2
  have hphase : (∏ α : F, pauliPhase (p α.1) (q α.1)) = wordPhase p q := by
    rw [wordPhase_eq_prod_of_subset hp hq]
    exact Finset.prod_coe_sort F (fun α ↦ pauliPhase (p α) (q α))
  ext ω
  change (finW p (finW q v)) ω = wordPhase p q * (finW (wordMul p q) v) ω
  rw [finW_apply_coord, finW_apply_coord, finW_apply_coord]
  have h1 := hcoord p q (wordFlip (wordMul p q) ω)
  have h2 : wordFlip q (wordFlip p ω) = wordFlip (wordMul p q) ω := by
    rw [wordMul_comm, (hcoord q p ω).1]
  have h3 : wordFlip p ω = wordFlip q (wordFlip (wordMul p q) ω) := by
    rw [← h2, wordFlip_invol]
  rw [h2, h3, ← mul_assoc, h1.2, hphase, mul_assoc]

private lemma finW_star {F : Finset Idx} (p : Word) : star (finW (F := F) p) = finW p := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [PiLp.inner_apply, finW_apply_coord]
  let e : (F → Bool) ≃ (F → Bool) :=
    ⟨wordFlip p, wordFlip p, wordFlip_invol p, wordFlip_invol p⟩
  have hrew : ∀ ω : F → Bool,
      ⟪wordSign p (wordFlip p ω) * u (wordFlip p ω), v ω⟫_ℂ =
      ⟪u (wordFlip p ω), wordSign p (wordFlip p (wordFlip p ω)) * v (wordFlip p (wordFlip p ω))⟫_ℂ := by
    intro ω
    simp only [RCLike.inner_apply, map_mul, wordFlip_invol]
    have hst : starRingEnd ℂ (wordSign p (wordFlip p ω)) = wordSign p ω := by
      dsimp [wordSign]; rw [map_prod]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      have heq_f : wordFlip p ω α = (singlePauliAction (p α.1) (ω α)).1 := by
        dsimp [wordFlip, singlePauliAction]; cases p α.1 <;> rfl
      rw [heq_f, ← Complex.star_def, singlePauli_star]
    rw [hst]; ring
  calc
    ∑ ω : F → Bool, ⟪wordSign p (wordFlip p ω) * u (wordFlip p ω), v ω⟫_ℂ
      = ∑ ω : F → Bool, ⟪u (e ω), wordSign p (wordFlip p (e ω)) * v (wordFlip p (e ω))⟫_ℂ :=
          Finset.sum_congr rfl fun ω _ ↦ hrew ω
    _ = ∑ ω : F → Bool, ⟪u ω, wordSign p (wordFlip p ω) * v (wordFlip p ω)⟫_ℂ :=
          Equiv.sum_comp e (fun ω ↦ ⟪u ω, wordSign p (wordFlip p ω) * v (wordFlip p ω)⟫_ℂ)

private lemma finTr_finW {F : Finset Idx} {p : Word} (hp : p.support ⊆ F) :
    ((2 : ℂ) ^ F.card)⁻¹ * ∑ ω : F → Bool, ⟪finE ω, finW p (finE ω)⟫_ℂ =
      if p = 0 then 1 else 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte, finW_zero, one_apply_eq_self]
    have h1 : ∀ ω : F → Bool, ⟪finE ω, finE ω⟫_ℂ = 1 := fun ω ↦ by simp [finE]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  · simp only [hp0, ↓reduceIte]
    have hsupp_ne : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp0
    obtain ⟨α₀, hα₀⟩ := hsupp_ne
    have hα₀F : α₀ ∈ F := hp hα₀
    have hpα₀ : p α₀ ≠ .I := by rw [pauli_I_eq_zero]; exact Finsupp.mem_support_iff.mp hα₀
    have hzero : ∑ ω : F → Bool, ⟪finE ω, finW p (finE ω)⟫_ℂ = 0 := by
      have hterm : ∀ ω : F → Bool, ⟪finE ω, finW p (finE ω)⟫_ℂ =
          if wordFlip p ω = ω then wordSign p ω else 0 := by
        intro ω; rw [finW_apply_finE, inner_smul_right]
        by_cases h : wordFlip p ω = ω
        · simp [h, finE]
        · rw [ite_eq_right h, finE, finE, EuclideanSpace.inner_single_left]; simp [Ne.symm h]
      simp_rw [hterm]
      by_cases hxy : p α₀ = .X ∨ p α₀ = .Y
      · refine Finset.sum_eq_zero fun ω _ ↦ ?_
        have hne : wordFlip p ω ≠ ω := fun heq ↦ by
          have := congrFun heq ⟨α₀, hα₀F⟩
          dsimp [wordFlip] at this
          rcases hxy with hpx | hpy
          · rw [hpx] at this; simp at this
          · rw [hpy] at this; simp at this
        simp [hne]
      · have hz : p α₀ = .Z := by
          cases h : p α₀
          · exact absurd h hpα₀
          · exact absurd (Or.inl h) hxy
          · exact absurd (Or.inr h) hxy
          · rfl
        let flip : (F → Bool) ≃ (F → Bool) :=
          ⟨fun ω ↦ Function.update ω ⟨α₀, hα₀F⟩ !(ω ⟨α₀, hα₀F⟩),
           fun ω ↦ Function.update ω ⟨α₀, hα₀F⟩ !(ω ⟨α₀, hα₀F⟩),
           fun ω ↦ by ext α; by_cases h : α = ⟨α₀, hα₀F⟩ <;> simp [h],
           fun ω ↦ by ext α; by_cases h : α = ⟨α₀, hα₀F⟩ <;> simp [h]⟩
        have hwf_iff : ∀ ω' : F → Bool,
            (wordFlip p ω' = ω') ↔ ∀ α : F, ¬ (p α.1 = .X ∨ p α.1 = .Y) := fun ω' ↦ by
          constructor
          · intro h α hbad
            have := congrFun h α
            dsimp [wordFlip] at this
            rcases hbad with hx | hy
            · rw [hx] at this; simp at this
            · rw [hy] at this; simp at this
          · intro h; ext α
            dsimp [wordFlip]
            cases hpα : p α.1
            · rfl
            · exact absurd (Or.inl hpα) (h α)
            · exact absurd (Or.inr hpα) (h α)
            · rfl
        have hneg : ∑ ω : F → Bool, (if wordFlip p ω = ω then wordSign p ω else 0) =
            - ∑ ω : F → Bool, (if wordFlip p ω = ω then wordSign p ω else 0) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have hfl : (wordFlip p (flip ω) = flip ω) ↔ (wordFlip p ω = ω) := by
            rw [hwf_iff, hwf_iff]
          by_cases h : wordFlip p ω = ω
          · simp only [hfl.mpr h, h, ↓reduceIte]
            dsimp [wordSign]
            rw [← Finset.mul_prod_erase F.attach _ (Finset.mem_attach F ⟨α₀, hα₀F⟩),
              ← Finset.mul_prod_erase F.attach _ (Finset.mem_attach F ⟨α₀, hα₀F⟩)]
            have hrest : ∏ α ∈ F.attach.erase ⟨α₀, hα₀F⟩,
                (singlePauliAction (p α.1) (flip ω α)).2 =
                ∏ α ∈ F.attach.erase ⟨α₀, hα₀F⟩, (singlePauliAction (p α.1) (ω α)).2 := by
              refine Finset.prod_congr rfl fun α hα ↦ ?_
              have hne : α ≠ ⟨α₀, hα₀F⟩ := (Finset.mem_erase.mp hα).1
              simp [flip, Function.update_of_ne hne]
            have hflip_s : (singlePauliAction (p α₀) (flip ω ⟨α₀, hα₀F⟩)).2 =
                - (singlePauliAction (p α₀) (ω ⟨α₀, hα₀F⟩)).2 := by
              simp [flip, hz, singlePauliAction]; cases ω ⟨α₀, hα₀F⟩ <;> simp
            rw [hrest, hflip_s]; ring
          · simp [mt hfl.mp h, h]
        linear_combination (2⁻¹ : ℂ) * hneg
    rw [hzero, mul_zero]

private noncomputable def lcW (F : Finset Idx) :
    ({p : Word // p.support ⊆ F} →₀ ℂ) →ₗ[ℂ] (H →L[ℂ] H) :=
  Finsupp.linearCombination ℂ fun p : {p : Word // p.support ⊆ F} ↦ W p.1

private noncomputable def lcF (F : Finset Idx) :
    ({p : Word // p.support ⊆ F} →₀ ℂ) →ₗ[ℂ] (FinH F →L[ℂ] FinH F) :=
  Finsupp.linearCombination ℂ fun p : {p : Word // p.support ⊆ F} ↦ finW (F := F) p.1

private lemma linearIndependent_W_BF (F : Finset Idx) :
    LinearIndependent ℂ (fun p : {p : Word // p.support ⊆ F} ↦ W p.1) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hΩ := congrArg (fun T : H →L[ℂ] H ↦ ⟪basisVec i.1, T Ω⟫_ℂ) hc
  simp only [sum_apply, smul_apply, W_apply_Ω, inner_sum,
    inner_smul_right, zero_apply, inner_zero_right] at hΩ
  rw [Finset.sum_eq_single i] at hΩ
  · rw [inner_basisVec_self, mul_one] at hΩ; exact hΩ
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
    rw [inner_basisVec_ne hne, mul_zero]
  · intro hni; exact absurd hi hni

private lemma lcW_injective (F : Finset Idx) : Function.Injective (lcW F) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  exact linearIndependent_iff.mp (linearIndependent_W_BF F) c hc

private lemma exists_coeffBF (F : Finset Idx) (x : BF F) :
    ∃ c : {p : Word // p.support ⊆ F} →₀ ℂ, lcW F c = x.1 := by
  have hx : x.1 ∈ Submodule.span ℂ (Set.range fun p : {p : Word // p.support ⊆ F} ↦ W p.1) := by
    have heq : (Set.range fun p : {p : Word // p.support ⊆ F} ↦ W p.1) =
        {y : H →L[ℂ] H | ∃ p : Word, p.support ⊆ F ∧ y = W p} := by
      ext y; constructor
      · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
    rw [heq]; exact x.2
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hx

private noncomputable def coeffBF (F : Finset Idx) (x : BF F) :
    {p : Word // p.support ⊆ F} →₀ ℂ :=
  (exists_coeffBF F x).choose

private lemma coeffBF_spec (F : Finset Idx) (x : BF F) : lcW F (coeffBF F x) = x.1 :=
  (exists_coeffBF F x).choose_spec

private lemma coeffBF_unique (F : Finset Idx) (x : BF F)
    (c : {p : Word // p.support ⊆ F} →₀ ℂ) (hc : lcW F c = x.1) :
    c = coeffBF F x :=
  lcW_injective F (hc.trans (coeffBF_spec F x).symm)

private lemma lcW_mapRange_star (F : Finset Idx) (c : {p : Word // p.support ⊆ F} →₀ ℂ) :
    lcW F (c.mapRange star (star_zero _)) = star (lcW F c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add p a c' _ _ ih =>
    rw [Finsupp.mapRange_add (fun _ _ ↦ star_add _ _), map_add, map_add, star_add, ih,
      Finsupp.mapRange_single, lcW, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, star_smul, (isSelfAdjoint_W p.1).star_eq]

private lemma lcF_mapRange_star (F : Finset Idx) (c : {p : Word // p.support ⊆ F} →₀ ℂ) :
    lcF F (c.mapRange star (star_zero _)) = star (lcF F c) := by
  induction c using Finsupp.induction with
  | zero =>
    rw [Finsupp.mapRange_zero, map_zero, ContinuousLinearMap.star_eq_adjoint, map_zero]
  | single_add p a c' _ _ ih =>
    rw [Finsupp.mapRange_add (fun _ _ ↦ star_add _ _), map_add, map_add,
      ContinuousLinearMap.star_eq_adjoint, map_add, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, ih,
      Finsupp.mapRange_single, lcF, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    congr 1
    rw [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ,
      ← ContinuousLinearMap.star_eq_adjoint, finW_star]
    rfl

/-- Faithful unital `⋆`-representation of `BF F` on `FinH F`. -/
private noncomputable def repBF (F : Finset Idx) : BF F →⋆ₐ[ℂ] (FinH F →L[ℂ] FinH F) where
  toFun x := lcF F (coeffBF F x)
  map_one' := by
    have h : lcW F (Finsupp.single ⟨0, by simp⟩ 1) = (1 : BF F).1 := by simp [lcW, W_zero]
    rw [← coeffBF_unique F 1 _ h]
    simp [lcF, finW_zero]
  map_zero' := by
    have h : lcW F 0 = (0 : BF F).1 := by simp
    rw [← coeffBF_unique F 0 0 h]
    simp
  map_add' x y := by
    have h : lcW F (coeffBF F x + coeffBF F y) = (x + y).1 := by
      rw [map_add, coeffBF_spec F x, coeffBF_spec F y]; rfl
    rw [← coeffBF_unique F (x + y) _ h, map_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h : lcW F (Finsupp.single ⟨0, by simp⟩ r) = (r • (1 : BF F)).1 := by
      simp [lcW, W_zero]
    rw [← coeffBF_unique F (r • 1) _ h]
    simp [lcF, finW_zero]
  map_star' x := by
    let cs := (coeffBF F x).mapRange star (star_zero _)
    have h : lcW F cs = (star x).1 := by
      change lcW F ((coeffBF F x).mapRange star (star_zero _)) = star x.1
      rw [lcW_mapRange_star, coeffBF_spec F x]
    rw [← coeffBF_unique F (star x) cs h]
    exact lcF_mapRange_star F (coeffBF F x)
  map_mul' x y := by
    let c_xy : {p : Word // p.support ⊆ F} →₀ ℂ :=
      ∑ p ∈ (coeffBF F x).support, ∑ q ∈ (coeffBF F y).support,
        Finsupp.single ⟨wordMul p.1 q.1, (support_wordMul_subset p.1 q.1).trans
          (Finset.union_subset p.2 q.2)⟩ (coeffBF F x p * coeffBF F y q * wordPhase p.1 q.1)
    have h_eq_W : lcW F c_xy = (x * y).1 := by
      have hxy : (x * y).1 = lcW F (coeffBF F x) * lcW F (coeffBF F y) := by
        rw [coeffBF_spec F x, coeffBF_spec F y]; rfl
      rw [hxy]
      dsimp [c_xy]
      rw [map_sum]
      change _ = ((coeffBF F x).sum fun p a ↦ a • W p.1) * ((coeffBF F y).sum fun q b ↦ b • W q.1)
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [lcW, Finsupp.linearCombination_single, smul_mul_assoc, mul_smul_comm, W_mul,
        smul_smul]
      congr 1; ring
    rw [← coeffBF_unique F (x * y) c_xy h_eq_W]
    dsimp [c_xy]
    rw [map_sum]
    change _ = ((coeffBF F x).sum fun p a ↦ a • finW (F := F) p.1) *
      ((coeffBF F y).sum fun q b ↦ b • finW (F := F) q.1)
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [lcF, Finsupp.linearCombination_single, smul_mul_assoc, mul_smul_comm,
      finW_mul p.1 q.1 p.2 q.2, smul_smul]
    congr 1; ring

private lemma repBF_apply_W (F : Finset Idx) (p : Word) (hp : p.support ⊆ F) :
    repBF F ⟨W p, W_mem_BF hp⟩ = finW (F := F) p := by
  change lcF F (coeffBF F ⟨W p, W_mem_BF hp⟩) = finW (F := F) p
  rw [← coeffBF_unique F ⟨W p, W_mem_BF hp⟩ (Finsupp.single ⟨p, hp⟩ 1) (by simp [lcW])]
  simp [lcF]

private lemma finTr_repBF (F : Finset Idx) (b : BF F) :
    ((2 : ℂ) ^ F.card)⁻¹ * ∑ ω : F → Bool, ⟪finE ω, repBF F b (finE ω)⟫_ℂ = τ b.1 := by
  have hgen : ∀ (x : H →L[ℂ] H) (hx : x ∈ BF F),
      ((2 : ℂ) ^ F.card)⁻¹ * ∑ ω : F → Bool, ⟪finE ω, repBF F ⟨x, hx⟩ (finE ω)⟫_ℂ = τ x := by
    intro x hx
    change x ∈ Submodule.span ℂ _ at hx
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨p, hp, rfl⟩
      rw [repBF_apply_W F p hp, finTr_finW hp, τ_W p]
    | zero => simp [show (⟨0, (BF F).zero_mem⟩ : BF F) = 0 from rfl]
    | add u v hu hv ihu ihv =>
      have heq : (⟨u + v, (BF F).add_mem hu hv⟩ : BF F) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rw [heq, map_add, τ_add, ← ihu, ← ihv]
      simp only [add_apply, inner_add_right, Finset.sum_add_distrib, mul_add]
    | smul c u hu ihu =>
      have heq : (⟨c • u, (BF F).smul_mem hu c⟩ : BF F) = c • ⟨u, hu⟩ := rfl
      rw [heq, map_smul, τ_smul, ← ihu]
      simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]; ring
  exact hgen b.1 b.2

private lemma repBF_injective (F : Finset Idx) : Function.Injective (repBF F) := by
  intro b₁ b₂ heq
  apply Subtype.ext
  have hsub : repBF F (b₁ - b₂) = 0 := by rw [map_sub, heq, sub_self]
  have hτ : τ (star (b₁ - b₂).1 * (b₁ - b₂).1) = 0 := by
    change τ ((star (b₁ - b₂) * (b₁ - b₂) : BF F).1) = 0
    rw [← finTr_repBF F (star (b₁ - b₂) * (b₁ - b₂)), map_mul, map_star, hsub, mul_zero]
    simp
  exact sub_eq_zero.mp (τ_faithful_M (B_subset_M (BF_le_B F (b₁ - b₂).2)) hτ)

private lemma spec_gap_of_near_proj {r x : H →L[ℂ] H} (hr : IsProj r) (hrx : ‖r - x‖ < 1 / 6) :
    ∀ t ∈ spectrum ℝ x, t < 1 / 6 ∨ 5 / 6 < t := by
  intro t ht
  by_contra hmid
  push Not at hmid
  let c₁ : ℝ := (1 - t)⁻¹
  let c₂ : ℝ := (-t)⁻¹
  let inv_rt : H →L[ℂ] H := (c₁ : ℂ) • r + (c₂ : ℂ) • (1 - r)
  have h1 : (1 - t : ℂ) ≠ 0 := by exact_mod_cast (show 1 - t ≠ 0 by linarith)
  have h2 : (-t : ℂ) ≠ 0 := by exact_mod_cast (show -t ≠ 0 by linarith)
  have hc1_eq : (c₁ : ℂ) * (1 - (t : ℂ)) = 1 := by dsimp [c₁]; push_cast; exact inv_mul_cancel₀ h1
  have hc2_eq : (c₂ : ℂ) * (-(t : ℂ)) = 1 := by dsimp [c₂]; push_cast; exact inv_mul_cancel₀ h2
  have hmul : inv_rt * (r - (t : ℂ) • (1 : H →L[ℂ] H)) = 1 := by
    dsimp [inv_rt]
    calc ((c₁ : ℂ) • r + (c₂ : ℂ) • (1 - r)) * (r - (t : ℂ) • 1)
      = ((c₁ : ℂ) * (1 - (t : ℂ))) • r + ((c₂ : ℂ) * (-(t : ℂ))) • (1 - r) := by
          simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hr.idem, mul_one,
            show (1 - r) * r = 0 by rw [sub_mul, one_mul, hr.idem, sub_self], smul_zero]
          module
      _ = 1 := by rw [hc1_eq, hc2_eq, one_smul, one_smul, add_sub_cancel]
  have hcomm_rt : (r - (t : ℂ) • (1 : H →L[ℂ] H)) * inv_rt = 1 := by
    dsimp [inv_rt]
    calc (r - (t : ℂ) • 1) * ((c₁ : ℂ) • r + (c₂ : ℂ) • (1 - r))
      = ((c₁ : ℂ) * (1 - (t : ℂ))) • r + ((c₂ : ℂ) * (-(t : ℂ))) • (1 - r) := by
          simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, hr.idem, one_mul,
            show r * (1 - r) = 0 by rw [mul_sub, mul_one, hr.idem, sub_self]]
          module
      _ = 1 := by rw [hc1_eq, hc2_eq, one_smul, one_smul, add_sub_cancel]
  have hnorm_inv : ‖inv_rt‖ ≤ 6 := by
    refine ContinuousLinearMap.opNorm_le_bound inv_rt (by norm_num) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have horth : ⟪r v, (1 - r) v⟫_ℂ = 0 := by
      rw [hr.inner_left_eq_right v ((1 - r) v),
        show r ((1 - r) v) = 0 by
          change (r * (1 - r)) v = 0
          rw [mul_sub, mul_one, hr.idem, sub_self, zero_apply],
        inner_zero_right]
    have hpyth_inv : ‖inv_rt v‖ ^ 2 = c₁ ^ 2 * ‖r v‖ ^ 2 + c₂ ^ 2 * ‖(1 - r) v‖ ^ 2 := by
      change ‖(c₁ : ℂ) • r v + (c₂ : ℂ) • (1 - r) v‖ ^ 2 = _
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, horth,
        mul_zero, mul_zero, RCLike.zero_re, mul_zero, add_zero,
        norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have hpyth_v : ‖v‖ ^ 2 = ‖r v‖ ^ 2 + ‖(1 - r) v‖ ^ 2 := by
      have hv_eq : v = r v + (1 - r) v := by simp [sub_apply]
      conv_lhs => rw [hv_eq]
      rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
    have hc1 : c₁ ^ 2 ≤ 36 := by
      have : c₁ ≤ 6 := by dsimp [c₁]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      nlinarith [show 0 ≤ c₁ by dsimp [c₁]; exact inv_nonneg.mpr (by linarith)]
    have hc2 : c₂ ^ 2 ≤ 36 := by
      have : -c₂ ≤ 6 := by
        dsimp [c₂]; rw [← inv_neg, neg_neg, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      nlinarith [show c₂ ≤ 0 by dsimp [c₂]; rw [inv_nonpos]; linarith]
    rw [hpyth_inv, mul_pow, hpyth_v]; nlinarith [sq_nonneg ‖r v‖, sq_nonneg ‖(1 - r) v‖]
  have hlt1 : ‖inv_rt * (r - x)‖ < 1 := by
    calc
      ‖inv_rt * (r - x)‖ ≤ ‖inv_rt‖ * ‖r - x‖ := norm_mul_le _ _
      _ ≤ 6 * ‖r - x‖ := mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)
      _ < 6 * (1 / 6) := mul_lt_mul_of_pos_left hrx (by norm_num)
      _ = 1 := by norm_num
  have hunit_fac : IsUnit ((1 : H →L[ℂ] H) - inv_rt * (r - x)) :=
    isUnit_one_sub_of_norm_lt_one hlt1
  have hprod : (1 : H →L[ℂ] H) - inv_rt * (r - x) = inv_rt * (x - (t : ℂ) • (1 : H →L[ℂ] H)) := by
    calc
      1 - inv_rt * (r - x) = inv_rt * (r - (t : ℂ) • 1) - inv_rt * (r - x) := by rw [hmul]
      _ = inv_rt * (x - (t : ℂ) • 1) := by rw [← mul_sub]; congr 1; abel
  have hx_u : IsUnit ((t : ℂ) • (1 : H →L[ℂ] H) - x) := by
    rw [show (t : ℂ) • (1 : H →L[ℂ] H) - x = -(x - (t : ℂ) • 1) by abel]
    refine IsUnit.neg ?_
    rw [show x - (t : ℂ) • (1 : H →L[ℂ] H) = (r - (t : ℂ) • 1) * (inv_rt * (x - (t : ℂ) • 1)) by
      rw [← mul_assoc, hcomm_rt, one_mul]]
    exact (isUnit_iff_exists.mpr ⟨inv_rt, hcomm_rt, hmul⟩).mul (hprod ▸ hunit_fac)
  rw [spectrum.mem_iff] at ht
  exact ht (by
    have halg : algebraMap ℝ (H →L[ℂ] H) t = (t : ℂ) • (1 : H →L[ℂ] H) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H),
        show algebraMap ℝ ℂ t = (t : ℂ) from rfl, Algebra.algebraMap_eq_smul_one]
    rw [halg]
    exact hx_u)

private lemma tau_eq_of_proj_norm_sub_lt_one {r q : H →L[ℂ] H} (hrB : r ∈ B) (hqB : q ∈ B)
    (hr : IsProj r) (hq : IsProj q) (hrq_lt : ‖r - q‖ < 1) : τ r = τ q := by
  let z : H →L[ℂ] H := q * r + (1 - q) * (1 - r)
  have hzB : z ∈ B :=
    B.add_mem (B.mul_mem hqB hrB) (B.mul_mem (B.sub_mem (one_mem B) hqB) (B.sub_mem (one_mem B) hrB))
  have hsz : star z = r * q + (1 - r) * (1 - q) := by
    dsimp [z]
    rw [star_add, star_mul, star_mul, hr.sa.star_eq, hq.sa.star_eq,
      hr.one_sub.sa.star_eq, hq.one_sub.sa.star_eq]
  have hzz_star : z * star z = 1 - (r - q) * (r - q) := by
    rw [hsz]; dsimp [z]
    rw [add_mul, mul_add, mul_add,
      mul_assoc q r (r * q), ← mul_assoc r r q, hr.idem,
      mul_assoc q r ((1 - r) * (1 - q)), ← mul_assoc r (1 - r) (1 - q),
      show r * (1 - r) = 0 by rw [mul_sub, mul_one, hr.idem, sub_self], zero_mul, mul_zero,
      mul_assoc (1 - q) (1 - r) (r * q), ← mul_assoc (1 - r) r q,
      show (1 - r) * r = 0 by rw [sub_mul, one_mul, hr.idem, sub_self], zero_mul, mul_zero,
      mul_assoc (1 - q) (1 - r) ((1 - r) * (1 - q)), ← mul_assoc (1 - r) (1 - r) (1 - q),
      hr.one_sub.idem]
    simp only [add_zero, zero_add, sub_mul, mul_sub, one_mul, mul_one, hr.idem, hq.idem]
    abel
  have hstar_zz : star z * z = 1 - (r - q) * (r - q) := by
    rw [hsz]; dsimp [z]
    rw [add_mul, mul_add, mul_add,
      mul_assoc r q (q * r), ← mul_assoc q q r, hq.idem,
      mul_assoc r q ((1 - q) * (1 - r)), ← mul_assoc q (1 - q) (1 - r),
      show q * (1 - q) = 0 by rw [mul_sub, mul_one, hq.idem, sub_self], zero_mul, mul_zero,
      mul_assoc (1 - r) (1 - q) (q * r), ← mul_assoc (1 - q) q r,
      show (1 - q) * q = 0 by rw [sub_mul, one_mul, hq.idem, sub_self], zero_mul, mul_zero,
      mul_assoc (1 - r) (1 - q) ((1 - q) * (1 - r)), ← mul_assoc (1 - q) (1 - q) (1 - r),
      hq.one_sub.idem]
    simp only [add_zero, zero_add, sub_mul, mul_sub, one_mul, mul_one, hr.idem, hq.idem]
    abel
  have hnorm_sq : ‖((r - q) * (r - q))‖ < 1 := by
    calc ‖(r - q) * (r - q)‖ ≤ ‖r - q‖ * ‖r - q‖ := norm_mul_le _ _
      _ < 1 * 1 := by nlinarith [norm_nonneg (r - q)]
      _ = 1 := one_mul 1
  let dB : B := ⟨(r - q) * (r - q), B.mul_mem (B.sub_mem hrB hqB) (B.sub_mem hrB hqB)⟩
  have hu : IsUnit ((1 : B) - dB) := isUnit_one_sub_of_norm_lt_one hnorm_sq
  let uInv : B := ↑hu.unit⁻¹
  have hu_left : uInv.1 * (1 - (r - q) * (r - q)) = 1 :=
    congrArg Subtype.val hu.unit.inv_mul
  have hu_right : (1 - (r - q) * (r - q)) * uInv.1 = 1 :=
    congrArg Subtype.val hu.unit.mul_inv
  let zInv : H →L[ℂ] H := uInv.1 * star z
  have hzInvB : zInv ∈ B := B.mul_mem uInv.2 (B.star_mem' hzB)
  have hleft_z : zInv * z = 1 := by dsimp [zInv]; rw [mul_assoc, hstar_zz, hu_left]
  have hright_z : z * zInv = 1 := by
    have hcomm : z * (1 - (r - q) * (r - q)) = (1 - (r - q) * (r - q)) * z := by
      calc z * (1 - (r - q) * (r - q)) = z * (star z * z) := by rw [hstar_zz]
        _ = (z * star z) * z := (mul_assoc _ _ _).symm
        _ = (1 - (r - q) * (r - q)) * z := by rw [hzz_star]
    have hcomm_inv : z * uInv.1 = uInv.1 * z := by
      calc
        z * uInv.1 = (uInv.1 * (1 - (r - q) * (r - q))) * (z * uInv.1) := by rw [hu_left, one_mul]
        _ = uInv.1 * ((1 - (r - q) * (r - q)) * z) * uInv.1 := by simp only [mul_assoc]
        _ = uInv.1 * (z * (1 - (r - q) * (r - q))) * uInv.1 := by rw [hcomm]
        _ = uInv.1 * z * ((1 - (r - q) * (r - q)) * uInv.1) := by simp only [mul_assoc]
        _ = uInv.1 * z := by rw [hu_right, mul_one]
    dsimp [zInv]; rw [← mul_assoc, hcomm_inv, mul_assoc, hzz_star, hu_left]
  have hzr : z * r = q * z := by
    dsimp [z]
    rw [add_mul, mul_add, mul_assoc q r r, hr.idem,
      mul_assoc (1 - q) (1 - r) r, show (1 - r) * r = 0 by rw [sub_mul, one_mul, hr.idem, sub_self],
      mul_zero, add_zero, ← mul_assoc q q r, hq.idem,
      ← mul_assoc q (1 - q) (1 - r), show q * (1 - q) = 0 by rw [mul_sub, mul_one, hq.idem, sub_self],
      zero_mul, add_zero]
  have hconj : q = z * r * zInv := by
    rw [hzr, mul_assoc, hright_z, mul_one]
  rw [hconj, τ_tracial_B (B.mul_mem hzB hrB) hzInvB, ← mul_assoc, hleft_z, one_mul]

private lemma exists_close_proj_in_BF {r : H →L[ℂ] H} (hrB : r ∈ B) (hr : IsProj r) :
    let h : ℝ → ℝ := fun t ↦ min 1 (max 0 ((t - 1 / 6) * (3 / 2)))
    ∃ (F : Finset Idx) (x q : H →L[ℂ] H) (_ : x ∈ BF F) (_ : q ∈ BF F),
      IsSelfAdjoint x ∧ IsProj q ∧
      (∀ t ∈ spectrum ℝ x, t < 1 / 6 ∨ 5 / 6 < t) ∧
      q = cfc h x ∧ τ r = τ q := by
  intro h
  have hh_cont : Continuous h := by unfold h; fun_prop
  have hh_0 : ∀ t ≤ (1 / 6 : ℝ), h t = 0 := fun t ht ↦ by
    unfold h; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hh_1 : ∀ t ≥ (5 / 6 : ℝ), h t = 1 := fun t ht ↦ by
    unfold h; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hcl : r ∈ closure (⋃ F : Finset Idx, (BF F : Set (H →L[ℂ] H))) :=
    B_eq_closure_iUnion_BF.subset hrB
  obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ := Metric.mem_closure_iff.mp hcl (1 / 6) (by norm_num)
  obtain ⟨F, hx₀F⟩ := Set.mem_iUnion.mp hx₀_mem
  let x : H →L[ℂ] H := (2⁻¹ : ℂ) • (x₀ + star x₀)
  have hxF : x ∈ BF F := (BF F).smul_mem ((BF F).add_mem hx₀F ((BF F).star_mem' hx₀F)) _
  have hx_sa : IsSelfAdjoint x := by
    rw [IsSelfAdjoint]
    dsimp [x]
    rw [star_smul, star_add, star_star, show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num, add_comm]
  have hrx : ‖r - x‖ < 1 / 6 := by
    have hsplit : r - x = (2⁻¹ : ℂ) • ((r - x₀) + star (r - x₀)) := by
      rw [star_sub, hr.sa.star_eq]
      dsimp [x]
      rw [show (r - x₀) + (r - star x₀) = (2 : ℂ) • r - (x₀ + star x₀) by rw [two_smul]; abel,
        smul_sub, smul_smul]; norm_num
    rw [hsplit, norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
    have h1 : ‖r - x₀‖ < 1 / 6 := by simpa [dist_eq_norm] using hx₀_dist
    have h2 : ‖star (r - x₀)‖ = ‖r - x₀‖ := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.adjoint.norm_map (r - x₀)
    linarith [norm_add_le (r - x₀) (star (r - x₀))]
  have hspec_gap : ∀ t ∈ spectrum ℝ x, t < 1 / 6 ∨ 5 / 6 < t :=
    spec_gap_of_near_proj hr hrx
  let q : H →L[ℂ] H := cfc h x
  have hqF : q ∈ BF F := cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) h hxF
  have hq_proj : IsProj q := by
    refine ⟨cfc_predicate h x, ?_⟩
    dsimp [q]
    rw [← cfc_mul h h x hh_cont.continuousOn hh_cont.continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    rcases hspec_gap t ht with hlt | hgt
    · rw [hh_0 t hlt.le, zero_mul]
    · rw [hh_1 t hgt.le, one_mul]
  have hspec_Icc : ∀ t ∈ spectrum ℝ x, t ∈ Set.Icc (-(1 / 6 : ℝ)) (7 / 6) := by
    intro t ht
    have h_lo_op : (-(1 / 6 : ℝ)) • (1 : H →L[ℂ] H) ≤ x := by
      rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
      have hsc_sa : IsSelfAdjoint ((-(1 / 6 : ℝ)) • (1 : H →L[ℂ] H)) := by
        rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
      refine ⟨hx_sa.sub hsc_sa, fun v ↦ ?_⟩
      change 0 ≤ (⟪x v - (-(1 / 6 : ℝ)) • v, v⟫_ℂ).re
      have h1' : 0 ≤ (⟪r v, v⟫_ℂ).re := (ContinuousLinearMap.nonneg_iff_isPositive.mp hr.nonneg).re_inner_nonneg_left v
      have h3' : |(⟪(r - x) v, v⟫_ℂ).re| ≤ (1 / 6 : ℝ) * ‖v‖ ^ 2 := by
        calc |(⟪(r - x) v, v⟫_ℂ).re| ≤ ‖⟪(r - x) v, v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(r - x) v‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖r - x‖ * ‖v‖) * ‖v‖ := by gcongr; exact (r - x).le_opNorm v
          _ ≤ ((1 / 6 : ℝ) * ‖v‖) * ‖v‖ := by gcongr
          _ = (1 / 6 : ℝ) * ‖v‖ ^ 2 := by ring
      rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.sub_re,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero,
        show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; norm_cast]
      rw [sub_apply, inner_sub_left, Complex.sub_re] at h3'
      linarith [(abs_le.mp h3').2]
    have h_hi_op : x ≤ (7 / 6 : ℝ) • (1 : H →L[ℂ] H) := by
      rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
      have hsc_sa : IsSelfAdjoint ((7 / 6 : ℝ) • (1 : H →L[ℂ] H)) := by
        rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
      refine ⟨hsc_sa.sub hx_sa, fun v ↦ ?_⟩
      change 0 ≤ (⟪(7 / 6 : ℝ) • v - x v, v⟫_ℂ).re
      have h2' : (⟪r v, v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
        have := (sub_nonneg.mpr hr.le_one).re_inner_nonneg_left v
        simp only [sub_apply, sub_zero, one_apply_eq_self, inner_sub_left,
          map_sub, RCLike.re_to_complex] at this
        have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        linarith
      have h3' : |(⟪(r - x) v, v⟫_ℂ).re| ≤ (1 / 6 : ℝ) * ‖v‖ ^ 2 := by
        calc |(⟪(r - x) v, v⟫_ℂ).re| ≤ ‖⟪(r - x) v, v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖(r - x) v‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖r - x‖ * ‖v‖) * ‖v‖ := by gcongr; exact (r - x).le_opNorm v
          _ ≤ ((1 / 6 : ℝ) * ‖v‖) * ‖v‖ := by gcongr
          _ = (1 / 6 : ℝ) * ‖v‖ ^ 2 := by ring
      rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.sub_re,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero,
        show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; norm_cast]
      rw [sub_apply, inner_sub_left, Complex.sub_re] at h3'
      linarith [(abs_le.mp h3').1]
    constructor
    · have hsub' : cfc (fun s : ℝ ↦ s - (-(1 / 6 : ℝ))) x = x - (-(1 / 6 : ℝ)) • (1 : H →L[ℂ] H) := by
        rw [cfc_sub (fun s : ℝ ↦ s) (fun _ ↦ -(1 / 6 : ℝ)) x continuousOn_id continuousOn_const,
          cfc_id' ℝ x hx_sa, cfc_const (-(1 / 6 : ℝ)) x hx_sa, Algebra.algebraMap_eq_smul_one]
      have := (cfc_le_iff (fun _ : ℝ ↦ (0 : ℝ)) (fun s : ℝ ↦ s - (-(1 / 6 : ℝ))) x
        continuousOn_const (continuousOn_id.sub continuousOn_const)).mp
        (by rw [cfc_const (0 : ℝ) x hx_sa, map_zero, hsub']; exact sub_nonneg.mpr h_lo_op) t ht
      linarith
    · have hsub' : cfc (fun s : ℝ ↦ (7 / 6 : ℝ) - s) x = (7 / 6 : ℝ) • (1 : H →L[ℂ] H) - x := by
        rw [cfc_sub (fun _ ↦ (7 / 6 : ℝ)) (fun s : ℝ ↦ s) x continuousOn_const continuousOn_id,
          cfc_const (7 / 6 : ℝ) x hx_sa, cfc_id' ℝ x hx_sa, Algebra.algebraMap_eq_smul_one]
      have := (cfc_le_iff (fun _ : ℝ ↦ (0 : ℝ)) (fun s : ℝ ↦ (7 / 6 : ℝ) - s) x
        continuousOn_const (continuousOn_const.sub continuousOn_id)).mp
        (by rw [cfc_const (0 : ℝ) x hx_sa, map_zero, hsub']; exact sub_nonneg.mpr h_hi_op) t ht
      linarith
  have hxq_norm : ‖x - q‖ ≤ 1 / 6 := by
    have hsub : x - q = cfc (fun t : ℝ ↦ t - h t) x := by
      rw [cfc_sub (fun t : ℝ ↦ t) h x continuousOn_id hh_cont.continuousOn, cfc_id' ℝ x hx_sa]
    rw [hsub]
    refine norm_cfc_le (by norm_num) fun t ht ↦ ?_
    have h1 := hspec_Icc t ht
    rcases hspec_gap t ht with hlt | hgt
    · rw [hh_0 t hlt.le, sub_zero, Real.norm_eq_abs, abs_le]; exact ⟨h1.1, hlt.le⟩
    · rw [hh_1 t hgt.le, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hrq_lt : ‖r - q‖ < 1 := by
    calc
      ‖r - q‖ = ‖(r - x) + (x - q)‖ := by congr 1; abel
      _ ≤ ‖r - x‖ + ‖x - q‖ := norm_add_le _ _
      _ < 1 / 6 + 1 / 6 := by linarith
      _ < 1 := by norm_num
  have hτ_eq : τ r = τ q := tau_eq_of_proj_norm_sub_lt_one hrB (BF_le_B F hqF) hr hq_proj hrq_lt
  exact ⟨F, x, q, hxF, hqF, hx_sa, hq_proj, hspec_gap, rfl, hτ_eq⟩

/-- Every projection `r ∈ B` has dyadic trace `k / 2^n` (Section 2 Remark). -/
theorem exists_dyadic_trace_of_proj_B {r : H →L[ℂ] H} (hrB : r ∈ B) (hr : IsProj r) :
    ∃ (k n : ℕ), τ r = (k : ℂ) / (2 ^ n : ℂ) := by
  let h : ℝ → ℝ := fun t ↦ min 1 (max 0 ((t - 1 / 6) * (3 / 2)))
  have hh_cont : Continuous h := by unfold h; fun_prop
  have hh_0 : ∀ t ≤ (1 / 6 : ℝ), h t = 0 := fun t ht ↦ by
    unfold h; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hh_1 : ∀ t ≥ (5 / 6 : ℝ), h t = 1 := fun t ht ↦ by
    unfold h; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  obtain ⟨F, x, q, hxF, hqF, hx_sa, _, hspec_gap, hq_cfc, hτ_eq⟩ := exists_close_proj_in_BF hrB hr
  -- Spectral decomposition of `repBF F ⟨x, hxF⟩` on finite-dimensional `FinH F`.
  let xB : BF F := ⟨x, hxF⟩
  let X : FinH F →L[ℂ] FinH F := repBF F xB
  have hX_sa : IsSelfAdjoint X := (show IsSelfAdjoint xB from Subtype.ext hx_sa.star_eq).map (repBF F)
  have hX_sym : X.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hX_sa
  let d : ℕ := Module.finrank ℂ (FinH F)
  let ev := hX_sym.eigenvectorBasis (rfl : Module.finrank ℂ (FinH F) = d)
  let eigs : Fin d → ℝ := hX_sym.eigenvalues (rfl : Module.finrank ℂ (FinH F) = d)
  -- Compute `τ q = tr(repBF F ⟨q, hqF⟩) = k / 2^|F|` via Parseval on the eigenbasis `ev`.
  let Q : FinH F →L[ℂ] FinH F := repBF F ⟨q, hqF⟩
  let k : ℕ := (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) ≤ eigs i).card
  refine ⟨k, F.card, ?_⟩
  rw [hτ_eq, ← finTr_repBF F ⟨q, hqF⟩]
  have hQ_eq : Q = cfc h X := by
    have hxB_sa : IsSelfAdjoint xB := Subtype.ext hx_sa.star_eq
    have hsub_cfc : (BF F).subtype (cfc h xB) = q := by
      rw [hq_cfc]
      exact (BF F).subtype.map_cfc h xB hh_cont.continuousOn continuous_subtype_val hxB_sa hx_sa
    have hq_eq : (⟨q, hqF⟩ : BF F) = cfc h xB := Subtype.ext hsub_cfc.symm
    change repBF F ⟨q, hqF⟩ = cfc h (repBF F xB)
    rw [hq_eq]
    exact (repBF F).map_cfc h xB hh_cont.continuousOn (starAlgHom_continuous (repBF F)) hxB_sa hX_sa
  have hQ_eig : ∀ i : Fin d, Q (ev i) = (h (eigs i) : ℂ) • ev i := by
    intro i
    have heig : X (ev i) = (eigs i : ℂ) • ev i := hX_sym.apply_eigenvectorBasis rfl i
    have hpoly : ∀ p : Polynomial ℝ, (Polynomial.aeval X p) (ev i) = ((p.eval (eigs i) : ℝ) : ℂ) • ev i := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, add_smul]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, smul_apply, Complex.ofReal_mul, Complex.ofReal_pow, mul_smul]
        congr 1
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, ihn, map_smul, heig, smul_smul]
          congr 1; ring
    have hsp_eq : spectrum ℝ X ⊆ Set.range eigs := by
      intro t ht
      by_contra hnot
      have hne : ∀ i : Fin d, eigs i ≠ t := fun i heq ↦ hnot ⟨i, heq⟩
      let S_inv : FinH F →L[ℂ] FinH F :=
        ∑ i : Fin d, ((t - eigs i)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ (ev i) (ev i)
      have hmul : (algebraMap ℝ _ t - X) * S_inv = 1 := by
        ext1 v
        rw [← ev.sum_repr v, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul]
        congr 1
        change (algebraMap ℝ (FinH F →L[ℂ] FinH F) t - X) (S_inv (ev j)) = ev j
        have hsj : S_inv (ev j) = ((t - eigs j)⁻¹ : ℂ) • ev j := by
          dsimp [S_inv]
          rw [sum_apply, Finset.sum_eq_single j]
          · simp [InnerProductSpace.rankOne_apply]
          · intro i _ hij
            simp [InnerProductSpace.rankOne_apply, ev.orthonormal.2 hij]
          · intro hnj; exact absurd (Finset.mem_univ j) hnj
        have heig_j : X (ev j) = (eigs j : ℂ) • ev j := hX_sym.apply_eigenvectorBasis rfl j
        rw [hsj, map_smul, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, heig_j, ← Complex.coe_smul, ← sub_smul,
          smul_smul, inv_mul_cancel₀ (by exact_mod_cast sub_ne_zero.mpr (Ne.symm (hne j))), one_smul]
      exact ht (by
        have hmul2 : S_inv * (algebraMap ℝ _ t - X) = 1 := by
          ext1 v
          rw [← ev.sum_repr v, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, map_smul]
          congr 1
          change S_inv ((t • 1 - X) (ev j)) = ev j
          have heig_j : X (ev j) = (eigs j : ℂ) • ev j := hX_sym.apply_eigenvectorBasis rfl j
          rw [sub_apply, smul_apply, one_apply_eq_self, heig_j,
            ← Complex.coe_smul, ← sub_smul, map_smul]
          dsimp [S_inv]
          rw [sum_apply, Finset.sum_eq_single j]
          · simp [InnerProductSpace.rankOne_apply, smul_smul,
              mul_inv_cancel₀ (by exact_mod_cast sub_ne_zero.mpr (Ne.symm (hne j)) : (t - eigs j : ℂ) ≠ 0)]
          · intro i _ hij
            simp [InnerProductSpace.rankOne_apply, ev.orthonormal.2 hij]
          · intro hnj; exact absurd (Finset.mem_univ j) hnj
        exact isUnit_iff_exists.mpr ⟨S_inv, hmul, hmul2⟩)
    obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ i : Fin d, p.eval (eigs i) = h (eigs i) := by
      classical
      let S : Finset ℝ := Finset.univ.image eigs
      let L (a : ℝ) : Polynomial ℝ :=
        ∏ b ∈ S.erase a, Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)
      let p : Polynomial ℝ := ∑ a ∈ S, Polynomial.C (h a) * L a
      refine ⟨p, fun i ↦ ?_⟩
      have hiS : eigs i ∈ S := Finset.mem_image_of_mem eigs (Finset.mem_univ i)
      dsimp [p]
      rw [show (∑ a ∈ S, Polynomial.C (h a) * L a).eval (eigs i) =
          ∑ a ∈ S, (Polynomial.C (h a) * L a).eval (eigs i) from
            map_sum (Polynomial.evalRingHom (eigs i)) _ S,
        Finset.sum_eq_single (eigs i)]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, L, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        have : ∏ b ∈ S.erase (eigs i), (eigs i - b)⁻¹ * (eigs i - b) = 1 :=
          Finset.prod_eq_one fun b hb ↦ inv_mul_cancel₀
            (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
        rw [this, mul_one]
      · intro a ha hne
        simp only [Polynomial.eval_mul, Polynomial.eval_C, L, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        have hmem : eigs i ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, hiS⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
      · intro hni; exact absurd hiS hni
    have hcfc_eq : cfc h X = Polynomial.aeval X p := by
      rw [← cfc_polynomial p X hX_sa]
      refine cfc_congr fun t ht ↦ ?_
      obtain ⟨i, rfl⟩ := hsp_eq ht
      exact (hp i).symm
    rw [hQ_eq, hcfc_eq, hpoly p, hp i]
  have htr_Q : ∑ ω : F → Bool, ⟪finE ω, Q (finE ω)⟫_ℂ = (k : ℂ) := by
    have h1 : ∀ ω : F → Bool, ⟪finE ω, Q (finE ω)⟫_ℂ =
        ∑ i : Fin d, (h (eigs i) : ℂ) * ⟪finE ω, ev i⟫_ℂ * ⟪ev i, finE ω⟫_ℂ := by
      intro ω
      have hQω : Q (finE ω) = ∑ i : Fin d, ev.repr (finE ω) i • Q (ev i) := by
        calc Q (finE ω) = Q (∑ i : Fin d, ev.repr (finE ω) i • ev i) := by
              rw [ev.sum_repr (finE ω)]
          _ = ∑ i : Fin d, ev.repr (finE ω) i • Q (ev i) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul Q _ _
      rw [hQω, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hQ_eig i, inner_smul_right, inner_smul_right, ev.repr_apply_apply]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin d,
        ∑ ω : F → Bool, (h (eigs i) : ℂ) * ⟪finE ω, ev i⟫_ℂ * ⟪ev i, finE ω⟫_ℂ = (h (eigs i) : ℂ) := by
      intro i
      have hfactor : ∀ ω : F → Bool,
          (h (eigs i) : ℂ) * ⟪finE ω, ev i⟫_ℂ * ⟪ev i, finE ω⟫_ℂ =
          (h (eigs i) : ℂ) * ((‖ev i ω‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
        have ha : ⟪finE ω, ev i⟫_ℂ = ev i ω := by rw [finE, EuclideanSpace.inner_single_left]; simp
        have hb : ⟪ev i, finE ω⟫_ℂ = star (ev i ω) := by rw [finE, EuclideanSpace.inner_single_right]; simp
        rw [ha, hb, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hfactor, ← Finset.mul_sum]
      have hsum_n : ∑ ω : F → Bool, ‖ev i ω‖ ^ 2 = 1 := by
        have h := PiLp.norm_sq_eq_of_L2 (fun _ : F → Bool ↦ ℂ) (ev i)
        rw [ev.orthonormal.1 i, one_pow] at h
        exact h.symm
      have hsum_c : ∑ ω : F → Bool, ((‖ev i ω‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hsum_n
      rw [hsum_c, mul_one]
    simp_rw [h2]
    have hval : ∀ i : Fin d, h (eigs i) = if (1 / 2 : ℝ) ≤ eigs i then 1 else 0 := by
      intro i
      have hmem_sp : eigs i ∈ spectrum ℝ X := by
        rw [spectrum.mem_iff]; intro hu
        have heig_i : X (ev i) = (eigs i : ℂ) • ev i := hX_sym.apply_eigenvectorBasis rfl i
        have h0 : (algebraMap ℝ _ (eigs i) - X) (ev i) = 0 := by
          rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
            heig_i, Complex.coe_smul, sub_self]
        have hne : ev i ≠ 0 := by intro hz; have := ev.orthonormal.1 i; simp [hz] at this
        have hinv : ((↑hu.unit⁻¹ : FinH F →L[ℂ] FinH F) * (algebraMap ℝ _ (eigs i) - X)) (ev i) = ev i := by
          rw [show (↑hu.unit⁻¹ : FinH F →L[ℂ] FinH F) * (algebraMap ℝ _ (eigs i) - X) = 1 from
            hu.unit.inv_mul]
          rfl
        change (↑hu.unit⁻¹ : FinH F →L[ℂ] FinH F) ((algebraMap ℝ _ (eigs i) - X) (ev i)) = ev i at hinv
        rw [h0, map_zero] at hinv
        exact hne hinv.symm
      have hmem_x : eigs i ∈ spectrum ℝ x := by
        have h1 : eigs i ∈ spectrum ℝ xB := by
          rw [spectrum.mem_iff] at hmem_sp ⊢
          intro hu
          have hu' : IsUnit (((repBF F).toAlgHom.restrictScalars ℝ) (algebraMap ℝ (BF F) (eigs i) - xB)) :=
            hu.map ((repBF F).toAlgHom.restrictScalars ℝ)
          rw [map_sub, AlgHom.commutes] at hu'
          exact hmem_sp hu'
        have h1c : (eigs i : ℂ) ∈ spectrum ℂ xB := by
          rw [spectrum.mem_iff] at h1 ⊢
          intro hu
          exact h1 (by
            have halg : algebraMap ℝ (BF F) (eigs i) = algebraMap ℂ (BF F) (eigs i : ℂ) := by
              rw [IsScalarTower.algebraMap_apply ℝ ℂ (BF F)]; rfl
            rwa [halg])
        have hxc : (eigs i : ℂ) ∈ spectrum ℂ x :=
          (StarSubalgebra.spectrum_eq (S := BF F) (a := xB)) ▸ h1c
        rw [spectrum.mem_iff] at hxc ⊢
        intro hu
        exact hxc (by
          have halg : algebraMap ℝ (H →L[ℂ] H) (eigs i) = algebraMap ℂ (H →L[ℂ] H) (eigs i : ℂ) := by
            rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H)]; rfl
          rwa [← halg])
      rcases hspec_gap (eigs i) hmem_x with hlt | hgt
      · rw [hh_0 _ hlt.le, ite_eq_right (by linarith)]
      · rw [hh_1 _ hgt.le, ite_eq_left (by linarith)]
    simp_rw [hval]
    have hsum_k : ∑ i : Fin d, ((if (1 / 2 : ℝ) ≤ eigs i then (1 : ℝ) else 0 : ℝ) : ℂ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (1 / 2 : ℝ) ≤ eigs i), (1 : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_k, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [htr_Q, div_eq_inv_mul]

end DyadicTraceInB

end FacPrim
