module

public import FacPrim.Combinatorics
public import FacPrim.Irreducible

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace FacPrim

section MainConstruction

/-- The sequence of functions `f_n : ω₁ → Fin 3` from Lemma 9. -/
noncomputable def canonicalF : ℕ → Idx → Fin 3 := lemma_extensions.choose

lemma canonicalF_spec :
    ∀ (F : Finset Idx) (p : Idx → Fin 3), ∃ n : ℕ, ∀ α ∈ F, canonicalF n α = p α :=
  lemma_extensions.choose_spec

/-- The partition `(L_n)` of `ω₁` from Lemma 10, encoded by `ℓ : Idx → ℕ` with `L_n = ℓ⁻¹({n})`. -/
noncomputable def canonicalEll : Idx → ℕ := lemma_domains.choose

lemma canonicalEll_spec :
    ∀ (n : ℕ) (ℱ : Set (Finset Idx)), ¬ ℱ.Countable →
      ∃ S : OmegaSet, canonicalEll (supOmegaSet S) = n ∧
        {F ∈ ℱ | (F : Set Idx) ⊆ S.1}.Infinite :=
  lemma_domains.choose_spec

/-- The labelings in (6.1), obtained by restricting `f_n` to `S` when `sup S ∈ L_n`. -/
noncomputable def canonicalLabeling : Labeling :=
  mkLabeling canonicalEll canonicalF

/-- The labelings defined by `canonicalLabeling` satisfy (C1). -/
theorem condC1_canonicalLabeling : CondC1 canonicalLabeling :=
  mkLabeling_finite_diff canonicalEll canonicalF

/-- The labelings defined by `canonicalLabeling` satisfy (C2). -/
theorem condC2_canonicalLabeling : CondC2 canonicalLabeling := by
  intro P hP_unc
  have hcover : P ⊆ ⋃ n : ℕ, {p ∈ P | ∀ α ∈ p.support, p α = spinToPauli (canonicalF n α)} := by
    intro p hp
    obtain ⟨n, hn⟩ := word_extended_by_seq canonicalF_spec p
    exact Set.mem_iUnion.mpr ⟨n, hp, hn⟩
  have hex_n : ∃ n : ℕ, ¬ ({p ∈ P | ∀ α ∈ p.support, p α = spinToPauli (canonicalF n α)}).Countable := by
    by_contra hall; push Not at hall
    exact hP_unc ((Set.countable_iUnion hall).mono hcover)
  obtain ⟨n, hP1_unc⟩ := hex_n
  let P₁ : Set Word := {p ∈ P | ∀ α ∈ p.support, p α = spinToPauli (canonicalF n α)}
  let ℱ : Set (Finset Idx) := (fun p : Word ↦ p.support) '' P₁
  have hinj_supp : Set.InjOn (fun p : Word ↦ p.support) P₁ := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    ext α
    by_cases hα : α ∈ p₁.support
    · have hα₂ : α ∈ p₂.support := heq ▸ hα
      rw [hp₁.2 α hα, hp₂.2 α hα₂]
    · have hα₂ : α ∉ p₂.support := heq ▸ hα
      rw [Finsupp.notMem_support_iff.mp hα, Finsupp.notMem_support_iff.mp hα₂]
  have hℱ_unc : ¬ ℱ.Countable := by
    intro hℱ_c
    have : Countable ℱ := hℱ_c.to_subtype
    have : Countable P₁ := Function.Injective.countable
      (f := fun p : P₁ ↦ (⟨p.1.support, p.1, p.2, rfl⟩ : ℱ))
      fun p q h ↦ Subtype.ext (hinj_supp p.2 q.2 (Subtype.mk.inj h))
    exact hP1_unc this
  obtain ⟨S, hS_ell, hS_inf⟩ := canonicalEll_spec n ℱ hℱ_unc
  refine ⟨S, ?_⟩
  let G : Set (Finset Idx) := {F ∈ ℱ | (F : Set Idx) ⊆ S.1}
  have hto : ∀ F : G, ∃ p ∈ P, W p ∈ DAlg canonicalLabeling S ∧ p.support = F.1 := by
    rintro ⟨F, ⟨⟨p, hpP1, rfl⟩, hsub⟩⟩
    refine ⟨p, hpP1.1, W_mem_DAlg_of_label canonicalLabeling S hsub fun α hα ↦ ?_, rfl⟩
    change p α = spinToPauli (canonicalF (canonicalEll (supOmegaSet S)) α)
    rw [hS_ell]
    exact hpP1.2 α hα
  choose pOf hpOf_P hpOf_D hpOf_supp using hto
  have hinj_p : Function.Injective pOf := fun F₁ F₂ heq ↦
    Subtype.ext (by rw [← hpOf_supp F₁, ← hpOf_supp F₂, heq])
  have : Infinite G := hS_inf.to_subtype
  exact Set.infinite_of_injective_forall_mem hinj_p fun F ↦ ⟨hpOf_P F, hpOf_D F⟩

/-- The unital AF-algebra `A₀ = A canonicalLabeling` used in Theorem 1 and Corollary 1. -/
noncomputable abbrev A₀ : StarSubalgebra ℂ (H →L[ℂ] H) := A canonicalLabeling

lemma isAF_A₀ :
    ∃ ℱ : Set (StarSubalgebra ℂ A₀),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, Module.Finite ℂ F) ∧
      DirectedOn (· ≤ ·) ℱ ∧ closure (⋃ F ∈ ℱ, (F : Set A₀)) = Set.univ :=
  lemma_af canonicalLabeling condC1_canonicalLabeling

/-- **Theorem 1** (`thm:main`). There is a unital AF-algebra `A₀` with a faithful factor
representation but no faithful irreducible representation. The factor representation is
the inclusion of `A₀` in `B(K₀)`. -/
theorem exists_unital_af_factor_not_primitive.{v} :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (A₀ : StarSubalgebra ℂ (K₀ →L[ℂ] K₀))
      (_ : IsClosed (A₀ : Set (K₀ →L[ℂ] K₀))),
      Nontrivial K₀ ∧
      (∃ ℱ : Set (StarSubalgebra ℂ A₀),
        ℱ.Nonempty ∧ (∀ F ∈ ℱ, Module.Finite ℂ F) ∧
        DirectedOn (· ≤ ·) ℱ ∧ closure (⋃ F ∈ ℱ, (F : Set A₀)) = Set.univ) ∧
      (∀ z : K₀ →L[ℂ] K₀,
        z ∈ Set.centralizer (Set.centralizer (A₀ : Set (K₀ →L[ℂ] K₀))) →
        z ∈ Set.centralizer (A₀ : Set (K₀ →L[ℂ] K₀)) →
        ∃ c : ℂ, z = c • (1 : K₀ →L[ℂ] K₀)) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)),
        IsIrreducible π → ¬ Function.Injective π) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
        IsIrreducibleNonunital π → ¬ Function.Injective π) := by
  refine ⟨H, inferInstance, inferInstance, inferInstance, A₀, isClosed_A canonicalLabeling,
    nontrivial_H, isAF_A₀, ?_, ?_, ?_⟩
  · intro z hz hzc; exact A_isFactor canonicalLabeling hz hzc
  · intro K _ _ _ π hπ; exact lemma_no_irred canonicalLabeling condC1_canonicalLabeling condC2_canonicalLabeling π hπ
  · intro K _ _ _ π hπ
    exact lemma_no_irred_nonunital canonicalLabeling condC1_canonicalLabeling condC2_canonicalLabeling π hπ

/-- **Corollary 1** (`cor:cyclic`). There is a prime unital AF-algebra `A₀` that is not primitive
and admits a faithful cyclic representation. The statement expresses primeness both in terms
of two-sided ideals and by the condition that if `a * c * b = 0` for every `c ∈ A₀`, then
`a = 0` or `b = 0`. -/
theorem exists_prime_unital_af_not_primitive_faithful_cyclic.{v} :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (A₀ : StarSubalgebra ℂ (K₀ →L[ℂ] K₀))
      (_ : IsClosed (A₀ : Set (K₀ →L[ℂ] K₀))),
      Nontrivial K₀ ∧
      (∃ ℱ : Set (StarSubalgebra ℂ A₀),
        ℱ.Nonempty ∧ (∀ F ∈ ℱ, Module.Finite ℂ F) ∧
        DirectedOn (· ≤ ·) ℱ ∧ closure (⋃ F ∈ ℱ, (F : Set A₀)) = Set.univ) ∧
      (∀ I₁ I₂ : TwoSidedIdeal A₀, (∀ x ∈ I₁, ∀ y ∈ I₂, x * y = 0) → I₁ = ⊥ ∨ I₂ = ⊥) ∧
      (∀ a b : A₀, (∀ c : A₀, a * c * b = 0) → a = 0 ∨ b = 0) ∧
      (∃ Ω₀ : K₀, ‖Ω₀‖ = 1 ∧
        (Submodule.span ℂ (Set.range fun a : A₀ ↦ A₀.subtype a Ω₀)).topologicalClosure = ⊤) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)),
        IsIrreducible π → ¬ Function.Injective π) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
        IsIrreducibleNonunital π → ¬ Function.Injective π) := by
  have hfac : ∀ z : H →L[ℂ] H,
      z ∈ Set.centralizer (Set.centralizer (Set.range A₀.subtype)) →
      z ∈ Set.centralizer (Set.range A₀.subtype) →
      ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
    have hrange : Set.range A₀.subtype = (A₀ : Set (H →L[ℂ] H)) := Subtype.range_coe
    rw [hrange]
    exact fun z hz hzc ↦ A_isFactor canonicalLabeling hz hzc
  refine ⟨H, inferInstance, inferInstance, inferInstance, A₀, isClosed_A canonicalLabeling,
    nontrivial_H, isAF_A₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact isPrime_twoSidedIdeal_of_faithful_factor_rep A₀.subtype Subtype.val_injective hfac
  · exact isPrime_alg_of_faithful_factor_rep A₀.subtype Subtype.val_injective hfac
  · exact ⟨Ω, norm_Ω, cyclic_Ω_of_B_le A₀ (B_le_A canonicalLabeling)⟩
  · intro K _ _ _ π hπ; exact lemma_no_irred canonicalLabeling condC1_canonicalLabeling condC2_canonicalLabeling π hπ
  · intro K _ _ _ π hπ
    exact lemma_no_irred_nonunital canonicalLabeling condC1_canonicalLabeling condC2_canonicalLabeling π hπ

/-- **Abstract.** There is a nonseparable unital AF-algebra `A₀` with a faithful tracial
state whose GNS representation is faithful and generates a factor of type `II₁`. Every
irreducible representation of `A₀` has nonzero kernel.
The type `II₁` condition is expressed by requiring the factor to be infinite-dimensional
and to admit a faithful normal tracial state. -/
theorem exists_nonseparable_af_tracial_gns_typeII1_not_primitive.{v} :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (A₀ : StarSubalgebra ℂ (K₀ →L[ℂ] K₀))
      (_ : IsClosed (A₀ : Set (K₀ →L[ℂ] K₀))),
      Nontrivial K₀ ∧
      ¬ TopologicalSpace.SeparableSpace A₀ ∧
      (∃ ℱ : Set (StarSubalgebra ℂ A₀),
        ℱ.Nonempty ∧ (∀ F ∈ ℱ, Module.Finite ℂ F) ∧
        DirectedOn (· ≤ ·) ℱ ∧ closure (⋃ F ∈ ℱ, (F : Set A₀)) = Set.univ) ∧
      (∃ (φ : A₀ →L[ℂ] ℂ) (hφ : IsState φ),
         (∀ a b : A₀, φ (a * b) = φ (b * a)) ∧
         (∀ a : A₀, φ (star a * a) = 0 → a = 0) ∧
         Function.Injective (gnsRep hφ) ∧
         (let N : Set (GNS hφ →L[ℂ] GNS hφ) :=
            Set.centralizer (Set.centralizer (Set.range (gnsRep hφ)))
          let τN : (GNS hφ →L[ℂ] GNS hφ) → ℂ := fun x ↦ ⟪gnsVec hφ, x (gnsVec hφ)⟫_ℂ
          Set.centralizer (Set.centralizer N) = N ∧
          (∀ z ∈ N, z ∈ Set.centralizer N → ∃ c : ℂ, z = c • (1 : GNS hφ →L[ℂ] GNS hφ)) ∧
          (¬ Module.Finite ℂ (Submodule.span ℂ N)) ∧
          τN 1 = 1 ∧
          (∀ x : GNS hφ →L[ℂ] GNS hφ, 0 ≤ x → 0 ≤ τN x) ∧
          (∀ x y : GNS hφ →L[ℂ] GNS hφ, x ∈ N → y ∈ N → τN (x * y) = τN (y * x)) ∧
          (∀ x : GNS hφ →L[ℂ] GNS hφ, x ∈ N → τN (star x * x) = 0 → x = 0))) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)),
        IsIrreducible π → ¬ Function.Injective π) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
        IsIrreducibleNonunital π → ¬ Function.Injective π) := by
  obtain ⟨hφ, _, htr, hfaith, hinj, _, hN⟩ := lemma_factor canonicalLabeling
  refine ⟨H, inferInstance, inferInstance, inferInstance, A₀, isClosed_A canonicalLabeling,
    nontrivial_H, not_separableSpace_A canonicalLabeling, isAF_A₀, ?_, ?_, ?_⟩
  · exact ⟨vectorState A₀.subtype Ω, hφ, htr, hfaith, hinj, hN⟩
  · intro K _ _ _ π hπ; exact lemma_no_irred canonicalLabeling condC1_canonicalLabeling condC2_canonicalLabeling π hπ
  · intro K _ _ _ π hπ
    exact lemma_no_irred_nonunital canonicalLabeling condC1_canonicalLabeling condC2_canonicalLabeling π hπ

end MainConstruction

end FacPrim
