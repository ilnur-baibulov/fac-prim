module

public import FacPrim.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace FacPrim

section Schur

universe u v

private lemma schur_selfAdjoint {C : Type u} [CStarAlgebra C]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : C →⋆ₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducible π)
    {S : K →L[ℂ] K} (hS : IsSelfAdjoint S)
    (hS_comm : ∀ c : C, S * π c = π c * S) :
    ∃ r : ℝ, S = (r : ℂ) • (1 : K →L[ℂ] K) := by
  have : Nontrivial K := hπ.1
  have : Nontrivial (K →L[ℂ] K) := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : K)
    refine ⟨⟨1, 0, fun h ↦ hξ ?_⟩⟩
    simpa using congrArg (fun T : K →L[ℂ] K ↦ T ξ) h
  have hspec_ne : (spectrum ℝ S).Nonempty := by
    rw [← hS.spectrumRestricts.image]
    exact (spectrum.nonempty S).image _
  have hspec_sub : (spectrum ℝ S).Subsingleton := by
    intro a ha b hb
    by_contra hne
    let r : ℝ := |a - b| / 2
    have hr_pos : 0 < r := by positivity
    let f : C(spectrum ℝ S, ℝ) :=
      ⟨fun t ↦ max (r - |t.1 - a|) 0, by fun_prop⟩
    let g : C(spectrum ℝ S, ℝ) :=
      ⟨fun t ↦ max (r - |t.1 - b|) 0, by fun_prop⟩
    have hfg : f * g = 0 := by
      ext t
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, f, g, ContinuousMap.coe_mk]
      by_cases hta : |t.1 - a| < r
      · have htb : r ≤ |t.1 - b| := by
          have htri : |a - b| ≤ |a - t.1| + |t.1 - b| := by
            have heq : a - b = (a - t.1) + (t.1 - b) := by ring
            rw [heq]
            exact abs_add_le _ _
          have hta' : |a - t.1| = |t.1 - a| := abs_sub_comm a t.1
          have hr2 : |a - b| = 2 * r := by dsimp [r]; ring
          linarith
        have hg0 : max (r - |t.1 - b|) 0 = 0 := max_eq_right (sub_nonpos.mpr htb)
        simp [hg0]
      · have hle : r ≤ |t.1 - a| := le_of_not_gt hta
        have hf0 : max (r - |t.1 - a|) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
        simp [hf0]
    have hf_ne : f ≠ 0 := by
      intro h0
      have hval := congrArg (fun h : C(spectrum ℝ S, ℝ) ↦ h ⟨a, ha⟩) h0
      simp only [ContinuousMap.zero_apply, f, ContinuousMap.coe_mk, sub_self, abs_zero,
        sub_zero, max_eq_left hr_pos.le] at hval
      exact hr_pos.ne' hval
    have hg_ne : g ≠ 0 := by
      intro h0
      have hval := congrArg (fun h : C(spectrum ℝ S, ℝ) ↦ h ⟨b, hb⟩) h0
      simp only [ContinuousMap.zero_apply, g, ContinuousMap.coe_mk, sub_self, abs_zero,
        sub_zero, max_eq_left hr_pos.le] at hval
      exact hr_pos.ne' hval
    let Tf : K →L[ℂ] K := cfcHom hS f
    let Tg : K →L[ℂ] K := cfcHom hS g
    have hTf_ne : Tf ≠ 0 := by
      intro h0
      apply hf_ne
      exact cfcHom_injective hS (h0.trans (map_zero (cfcHom hS)).symm)
    have hTg_ne : Tg ≠ 0 := by
      intro h0
      apply hg_ne
      exact cfcHom_injective hS (h0.trans (map_zero (cfcHom hS)).symm)
    have hTfTg : Tf * Tg = 0 := by
      rw [show Tf * Tg = cfcHom hS f * cfcHom hS g from rfl, ← map_mul (cfcHom hS), hfg, map_zero]
    let L : Submodule ℂ K := LinearMap.ker (Tf : K →ₗ[ℂ] K)
    have hL_closed : IsClosed (L : Set K) := isClosed_singleton.preimage Tf.continuous
    have hL_inv : ∀ c : C, ∀ x ∈ L, π c x ∈ L := by
      intro c x hx
      show Tf (π c x) = 0
      have hcomm : Commute Tf (π c) := hS.commute_cfcHom hS (hS_comm c) f
      have hx0 : Tf x = 0 := hx
      calc
        Tf (π c x) = (Tf * π c) x := rfl
        _ = (π c * Tf) x := by rw [hcomm.eq]
        _ = π c (Tf x) := rfl
        _ = 0 := by rw [hx0, map_zero]
    rcases hπ.2 L hL_closed hL_inv with hbot | htop
    · obtain ⟨y, hy⟩ := ContinuousLinearMap.exists_ne_zero hTg_ne
      have hTg_mem : Tg y ∈ L := by
        show Tf (Tg y) = 0
        change (Tf * Tg) y = 0
        rw [hTfTg]
        simp
      rw [hbot] at hTg_mem
      exact hy ((Submodule.mem_bot ℂ).mp hTg_mem)
    · apply hTf_ne
      ext x
      have hx : x ∈ L := by rw [htop]; trivial
      exact hx
  obtain ⟨r, hr⟩ := hspec_ne
  refine ⟨r, ?_⟩
  have hdiff : cfcHom hS ((ContinuousMap.id ℝ).restrict (spectrum ℝ S) -
      algebraMap ℝ C(spectrum ℝ S, ℝ) r) = 0 := by
    have hfun : (ContinuousMap.id ℝ).restrict (spectrum ℝ S) -
        algebraMap ℝ C(spectrum ℝ S, ℝ) r = 0 := by
      ext ⟨t, ht⟩
      simp [hspec_sub ht hr]
    rw [hfun, map_zero]
  have hmap : cfcHom hS (algebraMap ℝ C(spectrum ℝ S, ℝ) r) = (r : ℂ) • (1 : K →L[ℂ] K) := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact (Complex.coe_smul r (1 : K →L[ℂ] K)).symm
  rw [map_sub, cfcHom_id hS, hmap, sub_eq_zero] at hdiff
  exact hdiff

/-- **Schur's lemma.** Every operator commuting with an irreducible representation is scalar. -/
theorem schur_lemma {C : Type u} [CStarAlgebra C]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : C →⋆ₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducible π)
    {T : K →L[ℂ] K} (hT : ∀ c : C, T * π c = π c * T) :
    ∃ z : ℂ, T = z • (1 : K →L[ℂ] K) := by
  have hT_star : ∀ c : C, star T * π c = π c * star T := by
    intro c
    have h := congrArg star (hT (star c))
    simpa [star_mul, map_star] using h.symm
  let S₁ : K →L[ℂ] K := (2⁻¹ : ℂ) • (T + star T)
  let S₂ : K →L[ℂ] K := (-(Complex.I * 2⁻¹)) • (T - star T)
  have h2star : star (2⁻¹ : ℂ) = 2⁻¹ := by norm_num [Complex.star_def]
  have hIstar : star (-(Complex.I * 2⁻¹)) = Complex.I * 2⁻¹ := by
    norm_num [Complex.star_def]
  have hS₁_sa : IsSelfAdjoint S₁ := by
    change star S₁ = S₁
    simp only [S₁, star_smul, star_add, star_star, h2star, add_comm]
  have hS₂_sa : IsSelfAdjoint S₂ := by
    change star S₂ = S₂
    simp only [S₂, star_smul, star_sub, star_star, hIstar]
    rw [← neg_sub T (star T), smul_neg, ← neg_smul]
  have hS₁_comm : ∀ c : C, S₁ * π c = π c * S₁ := fun c ↦ by
    simp only [S₁, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hT c, hT_star c]
  have hS₂_comm : ∀ c : C, S₂ * π c = π c * S₂ := fun c ↦ by
    simp only [S₂, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hT c, hT_star c]
  obtain ⟨r₁, hr₁⟩ := schur_selfAdjoint hπ hS₁_sa hS₁_comm
  obtain ⟨r₂, hr₂⟩ := schur_selfAdjoint hπ hS₂_sa hS₂_comm
  have hdecomp : T = S₁ + Complex.I • S₂ := by
    simp only [S₁, S₂, smul_smul]
    have h1 : (2⁻¹ : ℂ) + Complex.I * -(Complex.I * 2⁻¹) = 1 := by
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (2⁻¹ : ℂ) * (-hi)
    have h2 : (2⁻¹ : ℂ) - Complex.I * -(Complex.I * 2⁻¹) = 0 := by
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(2⁻¹ : ℂ) * (-hi)
    calc
      T = ((2⁻¹ : ℂ) + Complex.I * -(Complex.I * 2⁻¹)) • T +
          ((2⁻¹ : ℂ) - Complex.I * -(Complex.I * 2⁻¹)) • star T := by
            rw [h1, h2, one_smul, zero_smul, add_zero]
      _ = (2⁻¹ : ℂ) • (T + star T) + (Complex.I * -(Complex.I * 2⁻¹)) • (T - star T) := by
          simp only [add_smul, sub_smul, smul_add, smul_sub]; abel
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  rw [hdecomp, hr₁, hr₂, add_smul, mul_smul]

/-- A unital representation on a nontrivial Hilbert space with scalar commutant is irreducible. -/
theorem isIrreducible_of_trivial_commutant {C : Type u} [CStarAlgebra C]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (hN : Nontrivial K) {π : C →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hcomm : ∀ T : K →L[ℂ] K, (∀ c : C, T * π c = π c * T) → ∃ z : ℂ, T = z • (1 : K →L[ℂ] K)) :
    IsIrreducible π := by
  refine ⟨hN, fun L hL_closed hL_inv ↦ ?_⟩
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let P : K →L[ℂ] K := L.starProjection
  have hP_range : ∀ x : K, P x ∈ L := L.starProjection_apply_mem
  have hP_eq_self : ∀ x ∈ L, P x = x := fun x hx ↦
    Submodule.starProjection_eq_self_iff.mpr hx
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_starProjection L
  have hP_left : ∀ c : C, P * π c * P = π c * P := by
    intro c
    ext x
    change P (π c (P x)) = π c (P x)
    exact hP_eq_self _ (hL_inv c (P x) (hP_range x))
  have hP_comm : ∀ c : C, P * π c = π c * P := by
    intro c
    have hR : P * π c * P = P * π c := by
      have h := congrArg star (hP_left (star c))
      simpa [star_mul, map_star, hP_sa.star_eq, mul_assoc] using h
    exact hR.symm.trans (hP_left c)
  obtain ⟨z, hz⟩ := hcomm P hP_comm
  have hP_idem : P * P = P := by
    ext x
    change P (P x) = P x
    exact hP_eq_self _ (hP_range x)
  have hz2 : z * z = z := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : K)
    have hval := congrArg (fun T : K →L[ℂ] K ↦ T ξ) hP_idem
    rw [hz, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul] at hval
    have hval' : (z * z) • ξ = z • ξ := by simpa only [smul_apply, one_apply_eq_self] using hval
    exact smul_left_injective ℂ hξ hval'
  have hz01 : z = 0 ∨ z = 1 := by
    have : z * (z - 1) = 0 := by linear_combination hz2
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hz01 with rfl | rfl
  · left
    ext x
    constructor
    · intro hx
      have hpx := hP_eq_self x hx
      rw [hz, zero_smul] at hpx
      exact (Submodule.mem_bot ℂ).mpr hpx.symm
    · intro hx
      rw [(Submodule.mem_bot ℂ).mp hx]
      exact L.zero_mem
  · right
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : P x ∈ L := hP_range x
      simpa [hz] using hx

/-- If `π` is irreducible, then the bicommutant of `Set.range π` is all of `B(K)`. -/
theorem bicommutant_eq_univ_of_isIrreducible {C : Type u} [CStarAlgebra C]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : C →⋆ₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducible π) :
    Set.centralizer (Set.centralizer (Set.range π)) = Set.univ := by
  ext T
  simp only [Set.mem_univ, iff_true, Set.mem_centralizer_iff]
  intro S hS
  obtain ⟨z, rfl⟩ := schur_lemma hπ (fun c ↦ (hS (π c) ⟨c, rfl⟩).symm)
  simp

/-- Every nonzero irreducible representation of a unital C⋆-algebra is unital (Dixmier 2.3.2).
This allows us to pass from `→⋆ₙₐ[ℂ]` to `→⋆ₐ[ℂ]` without changing the map. -/
theorem unital_of_isIrreducibleNonunital_of_ne_zero {C : Type u} [CStarAlgebra C]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : C →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hπ : IsIrreducibleNonunital π) (h1 : π 1 ≠ 0) :
    ∃ π' : C →⋆ₐ[ℂ] (K →L[ℂ] K), (∀ c : C, π' c = π c) ∧ IsIrreducible π' := by
  let P : K →L[ℂ] K := π 1
  let L : Submodule ℂ K :=
    { carrier := {x : K | P x = x}
      zero_mem' := by simp
      add_mem' := fun {x y} (hx : P x = x) (hy : P y = y) ↦ by
        show P (x + y) = x + y
        rw [map_add, hx, hy]
      smul_mem' := fun c {x} (hx : P x = x) ↦ by
        show P (c • x) = c • x
        rw [map_smul, hx] }
  have hL_closed : IsClosed (L : Set K) := isClosed_eq P.continuous continuous_id
  have hL_inv : ∀ a : C, ∀ x ∈ L, π a x ∈ L := by
    intro a x _
    show P (π a x) = π a x
    change (π 1 * π a) x = π a x
    rw [← map_mul, one_mul]
  rcases hπ.2 L hL_closed hL_inv with hbot | htop
  · exfalso
    apply h1
    ext1 x
    have hmem : P x ∈ L := by
      show P (P x) = P x
      change (π 1 * π 1) x = P x
      rw [← map_mul, mul_one]
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  · have hP1 : π 1 = 1 := by
      ext1 x
      have hx : x ∈ L := by rw [htop]; trivial
      exact hx
    let π' : C →⋆ₐ[ℂ] (K →L[ℂ] K) :=
      { toFun := π
        map_one' := hP1
        map_mul' := map_mul π
        map_zero' := map_zero π
        map_add' := map_add π
        map_star' := map_star π
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hP1] }
    exact ⟨π', fun _ ↦ rfl, hπ⟩

end Schur

end FacPrim
