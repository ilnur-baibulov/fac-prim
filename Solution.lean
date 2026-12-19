module

public import FacPrim
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace FactorNonprimitive

/-- **Theorem 1.** There is a unital AF-algebra `A₀` with a faithful factor representation
but no faithful irreducible representation. The factor representation is the inclusion of
`A₀` in `B(K₀)`. The conclusion holds on every complex Hilbert space `K : Type v`,
without assuming that the irreducible representation is unital. -/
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
        (Nontrivial K ∧
          ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) →
            L = ⊥ ∨ L = ⊤) →
        ¬ Function.Injective π) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
        (Nontrivial K ∧
          ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) →
            L = ⊥ ∨ L = ⊤) →
        ¬ Function.Injective π) :=
  FacPrim.exists_unital_af_factor_not_primitive.{v}

/-- **Corollary 1.** There is a prime unital AF-algebra `A₀` that is not primitive and
admits a faithful cyclic representation. The statement expresses primeness both in terms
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
        (Nontrivial K ∧
          ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) →
            L = ⊥ ∨ L = ⊤) →
        ¬ Function.Injective π) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
        (Nontrivial K ∧
          ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) →
            L = ⊥ ∨ L = ⊤) →
        ¬ Function.Injective π) :=
  FacPrim.exists_prime_unital_af_not_primitive_faithful_cyclic.{v}

private lemma cyclic_transfer_of_equiv {K₁ K₂ A : Type}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (v₁ : A → K₁) (v₂ : A → K₂) (U : K₁ ≃ₗᵢ[ℂ] K₂)
    (hUv : ∀ a : A, U (v₁ a) = v₂ a)
    (hcyc : (Submodule.span ℂ (Set.range v₂)).topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.range v₁)).topologicalClosure = ⊤ := by
  have hsp : ∀ w ∈ Submodule.span ℂ (Set.range v₂),
      U.symm w ∈ Submodule.span ℂ (Set.range v₁) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hm =>
      rcases hm with ⟨a, rfl⟩
      have heq : U.symm (v₂ a) = v₁ a :=
        U.injective (by rw [U.apply_symm_apply, hUv a])
      rw [heq]; exact Submodule.subset_span ⟨a, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
    | smul c u _ ihu => rw [map_smul]; exact Submodule.smul_mem _ c ihu
  rw [eq_top_iff]
  intro x _
  have hUx : U x ∈ closure (Submodule.span ℂ (Set.range v₂) : Set K₂) := by
    change U x ∈ (Submodule.span ℂ (Set.range v₂)).topologicalClosure
    rw [hcyc]; trivial
  have hcl : U.symm (U x) ∈ U.symm.toHomeomorph ''
      closure (Submodule.span ℂ (Set.range v₂) : Set K₂) := ⟨U x, hUx, rfl⟩
  rw [U.symm.toHomeomorph.image_closure, U.symm_apply_apply] at hcl
  exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hsp w hw) hcl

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
      (∃ (φ : A₀ →L[ℂ] ℂ)
         (Kφ : Type) (_ : NormedAddCommGroup Kφ) (_ : InnerProductSpace ℂ Kφ)
         (_ : CompleteSpace Kφ) (πφ : A₀ →⋆ₐ[ℂ] (Kφ →L[ℂ] Kφ)) (Ωφ : Kφ),
         (∀ a : A₀, (0 : K₀ →L[ℂ] K₀) ≤ a.1 → 0 ≤ φ a) ∧
         φ 1 = 1 ∧
         (∀ a b : A₀, φ (a * b) = φ (b * a)) ∧
         (∀ a : A₀, φ (star a * a) = 0 → a = 0) ∧
         ‖Ωφ‖ = 1 ∧
         (∀ a : A₀, φ a = ⟪Ωφ, πφ a Ωφ⟫_ℂ) ∧
         (Submodule.span ℂ (Set.range fun a : A₀ ↦ πφ a Ωφ)).topologicalClosure = ⊤ ∧
         Function.Injective πφ ∧
         (let N : Set (Kφ →L[ℂ] Kφ) := Set.centralizer (Set.centralizer (Set.range πφ))
          let τN : (Kφ →L[ℂ] Kφ) → ℂ := fun x ↦ ⟪Ωφ, x Ωφ⟫_ℂ
          Set.centralizer (Set.centralizer N) = N ∧
          (∀ z ∈ N, z ∈ Set.centralizer N → ∃ c : ℂ, z = c • (1 : Kφ →L[ℂ] Kφ)) ∧
          (¬ Module.Finite ℂ (Submodule.span ℂ N)) ∧
          τN 1 = 1 ∧
          (∀ x : Kφ →L[ℂ] Kφ, 0 ≤ x → 0 ≤ τN x) ∧
          (∀ x y : Kφ →L[ℂ] Kφ, x ∈ N → y ∈ N → τN (x * y) = τN (y * x)) ∧
          (∀ x : Kφ →L[ℂ] Kφ, x ∈ N → τN (star x * x) = 0 → x = 0))) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)),
        (Nontrivial K ∧
          ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) →
            L = ⊥ ∨ L = ⊤) →
        ¬ Function.Injective π) ∧
      (∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
        (Nontrivial K ∧
          ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) →
            L = ⊥ ∨ L = ⊤) →
        ¬ Function.Injective π) := by
  have hfac := FacPrim.lemma_factor FacPrim.canonicalLabeling
  rcases hfac with ⟨hφ, hφ_eq, htr, hfaith, hinj, ⟨U, hUΩ, hU_int⟩, hN⟩
  refine ⟨FacPrim.H, inferInstance, inferInstance, inferInstance, FacPrim.A₀,
    FacPrim.isClosed_A FacPrim.canonicalLabeling, FacPrim.nontrivial_H,
    FacPrim.not_separableSpace_A FacPrim.canonicalLabeling, FacPrim.isAF_A₀, ?_, ?_, ?_⟩
  · refine ⟨FacPrim.vectorState FacPrim.A₀.subtype FacPrim.Ω,
      FacPrim.GNS hφ, inferInstance, inferInstance, inferInstance,
      FacPrim.gnsRep hφ, FacPrim.gnsVec hφ,
      fun _ ha ↦ hφ.map_nonneg ha, hφ.map_one, htr, hfaith,
      (U.norm_map (FacPrim.gnsVec hφ)).symm.trans ((congrArg norm hUΩ).trans FacPrim.norm_Ω),
      fun a ↦ (hφ_eq a).trans <|
        (congrArg (fun y ↦ ⟪FacPrim.Ω, a.1 y⟫_ℂ) hUΩ.symm).trans <|
        (congrArg (fun y ↦ ⟪y, a.1 (U (FacPrim.gnsVec hφ))⟫_ℂ) hUΩ.symm).trans <|
        (congrArg (fun z ↦ ⟪U (FacPrim.gnsVec hφ), z⟫_ℂ) (hU_int a (FacPrim.gnsVec hφ)).symm).trans
          (U.inner_map_map (FacPrim.gnsVec hφ) (FacPrim.gnsRep hφ a (FacPrim.gnsVec hφ))),
      cyclic_transfer_of_equiv
        (fun a : FacPrim.A₀ ↦ FacPrim.gnsRep hφ a (FacPrim.gnsVec hφ))
        (fun a : FacPrim.A₀ ↦ FacPrim.A₀.subtype a FacPrim.Ω)
        U (fun a ↦ (hU_int a (FacPrim.gnsVec hφ)).trans (congrArg a.1 hUΩ))
        (FacPrim.cyclic_Ω_of_B_le FacPrim.A₀ (FacPrim.B_le_A FacPrim.canonicalLabeling)),
      hinj, hN⟩
  · intro K _ _ _ π hπ
    exact FacPrim.lemma_no_irred FacPrim.canonicalLabeling
      FacPrim.condC1_canonicalLabeling FacPrim.condC2_canonicalLabeling π hπ
  · intro K _ _ _ π hπ
    exact FacPrim.lemma_no_irred_nonunital FacPrim.canonicalLabeling
      FacPrim.condC1_canonicalLabeling FacPrim.condC2_canonicalLabeling π hπ

end FactorNonprimitive
