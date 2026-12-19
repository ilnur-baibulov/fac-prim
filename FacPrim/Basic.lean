module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace FacPrim

section OrdinalsAndPauli

open Cardinal

/-- The first uncountable ordinal `ω₁`. -/
noncomputable def ω₁ : Ordinal.{0} := (Cardinal.aleph.{0} 1).ord

/-- Well-ordered index type in `Type 0` of order type `ω₁`. -/
noncomputable abbrev Idx : Type 0 := ω₁.ToType

lemma zero_lt_aleph_one : (0 : Cardinal.{0}) < aleph.{0} 1 :=
  aleph0_pos.trans aleph0_lt_aleph_one

lemma ω₁_ne_zero : ω₁ ≠ 0 :=
  (ord_pos.mpr zero_lt_aleph_one).ne'

instance : Nonempty Idx :=
  Ordinal.nonempty_toType_iff.mpr ω₁_ne_zero

instance : NoMaxOrder Idx :=
  Cardinal.noMaxOrder aleph0_lt_aleph_one.le

lemma cardinalMk_idx : #Idx = aleph.{0} 1 :=
  Cardinal.mk_ord_toType (aleph.{0} 1)

lemma cof_idx_eq : Order.cof Idx = aleph.{0} 1 := by
  rw [Ordinal.cof_toType, ω₁, isRegular_aleph_one.cof_ord]

lemma cof_idx_ne_aleph0 : Order.cof Idx ≠ ℵ₀ := by
  rw [cof_idx_eq]
  exact aleph0_lt_aleph_one.ne'

lemma not_countable_idx : ¬ Countable Idx := by
  intro h
  have hle : #Idx ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [cardinalMk_idx] at hle
  exact aleph0_lt_aleph_one.not_ge hle

lemma countable_Iio_idx (α : Idx) : Countable (Set.Iio α) := by
  have hlt : #(Set.Iio α) < aleph.{0} 1 := by
    calc
      #(Set.Iio α) < #Idx :=
        Cardinal.mk_Iio_lt α (by rw [cardinalMk_idx, Ordinal.type_toType, ω₁])
      _ = aleph.{0} 1 := cardinalMk_idx
  rw [← Cardinal.succ_aleph0, Order.lt_succ_iff, Cardinal.le_aleph0_iff_set_countable] at hlt
  exact hlt.to_subtype

lemma set_countable_Iio_idx (α : Idx) : (Set.Iio α).Countable :=
  Set.countable_coe_iff.mp (countable_Iio_idx α)

lemma set_countable_Iic_idx (α : Idx) : (Set.Iic α).Countable := by
  obtain ⟨β, hβ⟩ := exists_gt α
  exact (set_countable_Iio_idx β).mono fun x (hx : x ≤ α) ↦ hx.trans_lt hβ

lemma countable_Iic_idx (α : Idx) : Countable (Set.Iic α) :=
  (set_countable_Iic_idx α).to_subtype

lemma bddAbove_of_countable {s : Set Idx} (hs : s.Countable) : BddAbove s := by
  by_contra hnb
  have hcof : IsCofinal s := not_bddAbove_iff_isCofinal.mp hnb
  have hle1 : Order.cof Idx ≤ #s := Order.cof_le hcof
  have hle2 : #s ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hs
  have hle3 : aleph.{0} 1 ≤ ℵ₀ := by
    rw [← cof_idx_eq]
    exact hle1.trans hle2
  exact aleph0_lt_aleph_one.not_ge hle3

lemma exists_gt_of_countable {s : Set Idx} (hs : s.Countable) :
    ∃ α : Idx, ∀ β ∈ s, β < α := by
  obtain ⟨u, hu⟩ := bddAbove_of_countable hs
  obtain ⟨α, hα⟩ := exists_gt u
  exact ⟨α, fun β hβ ↦ (hu hβ).trans_lt hα⟩

/-- Least upper bound in `Idx` of any bounded-above set. -/
noncomputable def idxLub (s : Set Idx) (hs : BddAbove s) : Idx :=
  wellFounded_lt.min (upperBounds s) hs

lemma le_idxLub {s : Set Idx} (hs : BddAbove s) {a : Idx} (ha : a ∈ s) :
    a ≤ idxLub s hs :=
  wellFounded_lt.min_mem (upperBounds s) hs ha

lemma idxLub_le {s : Set Idx} (hs : BddAbove s) {u : Idx} (hu : ∀ a ∈ s, a ≤ u) :
    idxLub s hs ≤ u :=
  le_of_not_gt (wellFounded_lt.not_lt_min (upperBounds s) hu)

lemma isLUB_idxLub {s : Set Idx} (hs : BddAbove s) : IsLUB s (idxLub s hs) :=
  ⟨fun _ ha ↦ le_idxLub hs ha, fun _ hu ↦ idxLub_le hs hu⟩

/-- Strictly increasing sequences of order type `ω` in `Idx`. -/
noncomputable abbrev Seq : Type 0 := ℕ ↪o Idx

/-- Supremum of a strictly increasing sequence `e : ℕ ↪o Idx`. -/
noncomputable def supSeq (e : Seq) : Idx :=
  idxLub (Set.range e) (bddAbove_of_countable (Set.countable_range e))

lemma le_supSeq (e : Seq) (n : ℕ) : e n ≤ supSeq e :=
  le_idxLub _ ⟨n, rfl⟩

lemma lt_supSeq (e : Seq) (n : ℕ) : e n < supSeq e :=
  (e.strictMono (Nat.lt_succ_self n)).trans_le (le_supSeq e (n + 1))

lemma supSeq_le_iff {e : Seq} {u : Idx} : supSeq e ≤ u ↔ ∀ n : ℕ, e n ≤ u := by
  constructor
  · intro h n
    exact (le_supSeq e n).trans h
  · intro h
    refine idxLub_le _ ?_
    rintro _ ⟨n, rfl⟩
    exact h n

lemma lt_supSeq_iff {e : Seq} {α : Idx} : α < supSeq e ↔ ∃ n : ℕ, α < e n := by
  rw [← not_le, supSeq_le_iff]
  push Not
  rfl

lemma isSuccLimit_supSeq (e : Seq) : Order.IsSuccLimit (supSeq e) := by
  refine ⟨not_isMin_of_lt (lt_supSeq e 0), fun b hb ↦ ?_⟩
  obtain ⟨n, hn⟩ := lt_supSeq_iff.mp hb.lt
  exact hb.2 hn (lt_supSeq e n)

lemma finite_inter_of_supSeq_ne {e₁ e₂ : Seq} (h : supSeq e₁ ≠ supSeq e₂) :
    (Set.range e₁ ∩ Set.range e₂).Finite := by
  rcases h.lt_or_gt with hlt | hgt
  · obtain ⟨N, hN⟩ := lt_supSeq_iff.mp hlt
    have hsub : Set.range e₁ ∩ Set.range e₂ ⊆ e₂ '' (Finset.range N : Set ℕ) := by
      rintro x ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨k₂, ?_, hk₂⟩
      rw [Finset.mem_coe, Finset.mem_range, ← e₂.strictMono.lt_iff_lt, hk₂]
      exact (le_supSeq e₁ k₁).trans_lt hN
    exact ((Finset.finite_toSet (Finset.range N)).image e₂).subset hsub
  · obtain ⟨N, hN⟩ := lt_supSeq_iff.mp hgt
    have hsub : Set.range e₁ ∩ Set.range e₂ ⊆ e₁ '' (Finset.range N : Set ℕ) := by
      rintro x ⟨⟨k₁, hk₁⟩, ⟨k₂, rfl⟩⟩
      refine ⟨k₁, ?_, hk₁⟩
      rw [Finset.mem_coe, Finset.mem_range, ← e₁.strictMono.lt_iff_lt, hk₁]
      exact (le_supSeq e₂ k₂).trans_lt hN
    exact ((Finset.finite_toSet (Finset.range N)).image e₁).subset hsub

/-- The property that `S ⊆ ω₁` has order type `ω`. -/
def IsOmegaSet (S : Set Idx) : Prop :=
  ∃ e : Seq, Set.range e = S

/-- The family `𝒮` of all subsets of `ω₁` of order type `ω`. -/
abbrev OmegaSet : Type 0 := {S : Set Idx // IsOmegaSet S}

/-- Chosen strictly increasing enumeration of `S ∈ 𝒮`. -/
noncomputable def enumSeq (S : OmegaSet) : Seq :=
  S.2.choose

lemma range_enumSeq (S : OmegaSet) : Set.range (enumSeq S) = S.1 :=
  S.2.choose_spec

lemma countable_omegaSet (S : OmegaSet) : S.1.Countable := by
  rw [← range_enumSeq S]
  exact Set.countable_range (enumSeq S)

/-- Supremum `sup S < ω₁` of a subset `S ∈ 𝒮`. -/
noncomputable def supOmegaSet (S : OmegaSet) : Idx :=
  idxLub S.1 (bddAbove_of_countable (countable_omegaSet S))

lemma supOmegaSet_eq_supSeq_of_range {S : OmegaSet} {e : Seq} (he : Set.range e = S.1) :
    supOmegaSet S = supSeq e := by
  have h1 : IsLUB S.1 (supOmegaSet S) := isLUB_idxLub _
  have h2 : IsLUB S.1 (supSeq e) := by
    rw [← he]
    exact isLUB_idxLub _
  exact h1.unique h2

lemma supOmegaSet_eq_supSeq (e : Seq) : supOmegaSet ⟨Set.range e, e, rfl⟩ = supSeq e :=
  supOmegaSet_eq_supSeq_of_range rfl

lemma finite_inter_of_supOmegaSet_ne {S T : OmegaSet} (h : supOmegaSet S ≠ supOmegaSet T) :
    (S.1 ∩ T.1).Finite := by
  rw [← range_enumSeq S, ← range_enumSeq T]
  apply finite_inter_of_supSeq_ne
  rwa [← supOmegaSet_eq_supSeq_of_range (range_enumSeq S),
    ← supOmegaSet_eq_supSeq_of_range (range_enumSeq T)]

lemma infinite_omegaSet (S : OmegaSet) : S.1.Infinite := by
  rw [← range_enumSeq S]
  exact Set.infinite_range_of_injective (enumSeq S).injective

/-- Single-qubit Pauli labels `I, X, Y, Z`. -/
inductive Pauli : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete x := by cases x <;> simp

instance : Zero Pauli := ⟨.I⟩

lemma pauli_zero_eq_I : (0 : Pauli) = .I := rfl

lemma pauli_I_eq_zero : Pauli.I = (0 : Pauli) := rfl

/-- The labels `0, 1, 2` in `Fin 3` correspond to `X, Y, Z`, numbered `1, 2, 3` in the paper. -/
def spinToPauli : Fin 3 → Pauli
  | 0 => .X
  | 1 => .Y
  | 2 => .Z

lemma spinToPauli_ne_I (j : Fin 3) : spinToPauli j ≠ .I := by
  fin_cases j <;> decide

lemma spinToPauli_injective : Function.Injective spinToPauli := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [spinToPauli]

lemma exists_spinToPauli_of_ne_I {a : Pauli} (ha : a ≠ .I) :
    ∃ j : Fin 3, spinToPauli j = a := by
  cases a with
  | I => exact absurd rfl ha
  | X => exact ⟨0, rfl⟩
  | Y => exact ⟨1, rfl⟩
  | Z => exact ⟨2, rfl⟩

/-- A Pauli word assigns the identity to all but finitely many indices in `Idx`. -/
noncomputable abbrev Word : Type 0 := Idx →₀ Pauli

end OrdinalsAndPauli

section NormAndIrreducible

universe u v w

/-- A unital `⋆`-homomorphism between unital C⋆-algebras is contractive. -/
lemma starAlgHom_norm_le {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) (a : A) : ‖π a‖ ≤ ‖a‖ := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim a 0]
  have ha : IsSelfAdjoint (star a * a) := .star_mul_self a
  have hpi : IsSelfAdjoint (π (star a * a)) := ha.map π
  have hspec : spectrum ℝ (π (star a * a)) ⊆ spectrum ℝ (star a * a) :=
    AlgHom.spectrum_apply_subset (π.restrictScalars ℝ) (star a * a)
  have hrad : spectralRadius ℝ (π (star a * a)) ≤ spectralRadius ℝ (star a * a) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    exact iSup_le fun x ↦ iSup_le fun hx ↦
      le_iSup₂ (f := fun y (_ : y ∈ spectrum ℝ (star a * a)) ↦ (‖y‖₊ : ENNReal)) x (hspec hx)
  have hne : spectralRadius ℝ (star a * a) ≠ ⊤ := by
    rw [spectralRadius_eq_of_unital]
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := ‖star a * a‖₊)) ?_
    exact iSup₂_le fun x hx ↦ ENNReal.coe_le_coe.mpr (spectrum.norm_le_norm_of_mem hx)
  have hsq : ‖π a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    calc
      ‖π a‖ ^ 2 = ‖star (π a) * π a‖ := by rw [sq, CStarRing.norm_star_mul_self]
      _ = ‖π (star a * a)‖ := by rw [map_mul, map_star]
      _ = (spectralRadius ℝ (π (star a * a))).toReal := hpi.toReal_spectralRadius_eq_norm.symm
      _ ≤ (spectralRadius ℝ (star a * a)).toReal := ENNReal.toReal_mono hne hrad
      _ = ‖star a * a‖ := ha.toReal_spectralRadius_eq_norm
      _ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  exact le_of_sq_le_sq hsq (norm_nonneg a)

/-- A unital `⋆`-homomorphism between unital C⋆-algebras is continuous. -/
lemma starAlgHom_continuous {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) : Continuous π := by
  let L : A →L[ℂ] B := (π : A →ₗ[ℂ] B).mkContinuous 1 fun a ↦ by
    simpa [one_mul] using starAlgHom_norm_le π a
  change Continuous L
  exact L.continuous

/-- A unital representation `π` on a Hilbert space `K` is irreducible if `K` is nontrivial
and its only closed `π(A)`-invariant subspaces are `⊥` and `⊤`. -/
def IsIrreducible {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) : Prop :=
  Nontrivial K ∧
    ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A, ∀ x ∈ L, π a x ∈ L) → L = ⊥ ∨ L = ⊤

/-- Irreducibility for representations that are not assumed to be unital. -/
def IsIrreducibleNonunital {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) : Prop :=
  Nontrivial K ∧
    ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A, ∀ x ∈ L, π a x ∈ L) → L = ⊥ ∨ L = ⊤

lemma IsIrreducible.cyclic_of_ne_zero {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : A →⋆ₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducible π) {ξ : K} (hξ : ξ ≠ 0) :
    (Submodule.span ℂ (Set.range fun a : A ↦ π a ξ)).topologicalClosure = ⊤ := by
  let L : Submodule ℂ K := (Submodule.span ℂ (Set.range fun a : A ↦ π a ξ)).topologicalClosure
  have hL_closed : IsClosed (L : Set K) := isClosed_closure
  have hL_inv : ∀ a : A, ∀ x ∈ L, π a x ∈ L := by
    intro a x hx
    have hmem : ∀ y ∈ Submodule.span ℂ (Set.range fun b : A ↦ π b ξ), π a y ∈ L := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨b, rfl⟩
        apply Submodule.le_topologicalClosure
        apply Submodule.subset_span
        exact ⟨a * b, by simp [map_mul]⟩
      | zero => simp
      | add u v _ _ hu hv => simpa [map_add] using L.add_mem hu hv
      | smul c u _ hu => simpa [map_smul] using L.smul_mem c hu
    have hcont : Continuous (fun y : K ↦ π a y) := (π a).continuous
    have hcl : π a x ∈ closure ((fun z : K ↦ π a z) ''
        (Submodule.span ℂ (Set.range fun b : A ↦ π b ξ) : Set K)) :=
      hcont.continuousOn.image_closure (Set.mem_image_of_mem (fun z : K ↦ π a z) hx)
    refine closure_minimal ?_ hL_closed hcl
    rintro _ ⟨z, hz, rfl⟩
    exact hmem z hz
  have hξL : ξ ∈ L := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [hbot] at hξL
    exact hξ ((Submodule.mem_bot ℂ).mp hξL)
  rcases hπ.2 L hL_closed hL_inv with hbot | htop
  · exact absurd hbot hne
  · exact htop

lemma IsIrreducible.eq_zero_of_apply_cyclic {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : A →⋆ₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducible π) {ξ : K} (hξ : ξ ≠ 0) {p : A}
    (hp : ∀ a : A, π p (π a ξ) = 0) : π p = 0 := by
  ext x
  have hdense : x ∈ (Submodule.span ℂ (Set.range fun a : A ↦ π a ξ)).topologicalClosure := by
    rw [hπ.cyclic_of_ne_zero hξ]; trivial
  have hker : Submodule.span ℂ (Set.range fun a : A ↦ π a ξ) ≤ LinearMap.ker (π p : K →ₗ[ℂ] K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact hp a
  have hker_closed : IsClosed ((LinearMap.ker (π p : K →ₗ[ℂ] K) : Submodule ℂ K) : Set K) :=
    isClosed_singleton.preimage (π p).continuous
  have hle : (Submodule.span ℂ (Set.range fun a : A ↦ π a ξ)).topologicalClosure ≤
      LinearMap.ker (π p : K →ₗ[ℂ] K) :=
    Submodule.topologicalClosure_minimal _ hker hker_closed
  exact hle hdense

lemma IsIrreducible.transfer_of_equiv {A : Type u} [CStarAlgebra A]
    {K₁ : Type v} {K₂ : Type w}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)}
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (hU : ∀ a : A, ∀ x : K₁, U (π₁ a x) = π₂ a (U x))
    (hπ₁ : IsIrreducible π₁) : IsIrreducible π₂ := by
  refine ⟨?_, fun L hL_closed hL_inv ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hπ₁.1
    exact ⟨U x, U y, fun h ↦ hxy (U.injective h)⟩
  · let L₁ : Submodule ℂ K₁ := L.comap U.toLinearMap
    have hL₁_closed : IsClosed (L₁ : Set K₁) := hL_closed.preimage U.continuous
    have hL₁_inv : ∀ a : A, ∀ x ∈ L₁, π₁ a x ∈ L₁ := by
      intro a x hx
      show U (π₁ a x) ∈ L
      rw [hU a x]
      exact hL_inv a (U x) hx
    rcases hπ₁.2 L₁ hL₁_closed hL₁_inv with hbot | htop
    · left
      ext y
      constructor
      · intro hy
        have hy₁ : U.symm y ∈ L₁ := by simpa [L₁] using hy
        rw [hbot] at hy₁
        have hy₀ : U.symm y = 0 := (Submodule.mem_bot ℂ).mp hy₁
        have hy' : y = 0 := by simpa using congrArg U hy₀
        exact (Submodule.mem_bot ℂ).mpr hy'
      · intro hy
        rw [(Submodule.mem_bot ℂ).mp hy]
        exact L.zero_mem
    · right
      ext y
      constructor
      · intro _; trivial
      · intro _
        have hy₁ : U.symm y ∈ L₁ := by rw [htop]; trivial
        simpa [L₁] using hy₁

/-- Restrict a `⋆`-representation `π` on `K` to a closed `π(A)`-invariant subspace `L`. -/
noncomputable def restrictRep {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) {L : Submodule ℂ K}
    (hL_closed : IsClosed (L : Set K)) (hL : ∀ a : A, ∀ x ∈ L, π a x ∈ L) :
    A →⋆ₐ[ℂ] (L →L[ℂ] L) where
  toFun a :=
    ({ toFun := fun x ↦ ⟨π a x, hL a x x.2⟩
       map_add' := fun x y ↦ Subtype.ext (by simp)
       map_smul' := fun c x ↦ Subtype.ext (by simp) } : L →ₗ[ℂ] L).mkContinuous
      ‖π a‖ fun x ↦ by
        change ‖π a (x : K)‖ ≤ ‖π a‖ * ‖(x : K)‖
        exact (π a).le_opNorm x
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [map_mul]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [map_add]
  map_star' a := by
    have : CompleteSpace L := hL_closed.completeSpace_coe
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
    simp only [LinearMap.mkContinuous_apply, Submodule.coe_inner, map_star]
    exact ContinuousLinearMap.adjoint_inner_left (π a) (y : K) (x : K)
  commutes' r := by ext x; simp [Algebra.algebraMap_eq_smul_one]

@[simp]
lemma restrictRep_apply {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) {L : Submodule ℂ K}
    (hL_closed : IsClosed (L : Set K)) (hL : ∀ a : A, ∀ x ∈ L, π a x ∈ L) (a : A) (x : L) :
    ((restrictRep π hL_closed hL a x : L) : K) = π a (x : K) := rfl

lemma closed_span_invariant_of_rep {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K) :
    ∀ a : A, ∀ x ∈ (Submodule.span ℂ (Set.range fun b : A ↦ π b ξ)).topologicalClosure,
      π a x ∈ (Submodule.span ℂ (Set.range fun b : A ↦ π b ξ)).topologicalClosure := by
  let L := (Submodule.span ℂ (Set.range fun b : A ↦ π b ξ)).topologicalClosure
  intro a x hx
  have hmem : ∀ y ∈ Submodule.span ℂ (Set.range fun b : A ↦ π b ξ), π a y ∈ L := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨b, rfl⟩
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨a * b, by simp [map_mul]⟩
    | zero => simp
    | add u v _ _ hu hv => simpa [map_add] using L.add_mem hu hv
    | smul c u _ hu => simpa [map_smul] using L.smul_mem c hu
  have hcont : Continuous (fun y : K ↦ π a y) := (π a).continuous
  have hcl : π a x ∈ closure ((fun z : K ↦ π a z) ''
      (Submodule.span ℂ (Set.range fun b : A ↦ π b ξ) : Set K)) :=
    hcont.continuousOn.image_closure (Set.mem_image_of_mem (fun z : K ↦ π a z) hx)
  exact closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact hmem z hz) isClosed_closure hcl

end NormAndIrreducible

end FacPrim
