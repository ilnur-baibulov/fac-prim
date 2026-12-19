module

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
        ¬ Function.Injective π) := by
  sorry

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
        ¬ Function.Injective π) := by
  sorry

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
  sorry

end FactorNonprimitive
