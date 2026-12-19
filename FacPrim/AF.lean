module

public import FacPrim.Algebra

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace FacPrim

section ConditionC1AndAF

/-- **Condition (C1).** For all `S, T ∈ 𝒮`, the labelings `g_S` and `g_T` differ at only
finitely many indices in `S ∩ T`. -/
def CondC1 (g : Labeling) : Prop :=
  ∀ S T : OmegaSet,
    {α : Idx | ∃ (hS : α ∈ S.1) (hT : α ∈ T.1), g S ⟨α, hS⟩ ≠ g T ⟨α, hT⟩}.Finite

/-- If `s` is a self-adjoint unitary, then `(1 + s) / 2` is a projection. -/
private lemma half_one_add_isProj {s : H →L[ℂ] H} (hsa : IsSelfAdjoint s) (hsq : s * s = 1) :
    IsProj ((2⁻¹ : ℂ) • (1 + s)) := by
  refine ⟨?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_add, star_one, hsa.star_eq,
      show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
      one_mul, mul_one, hsq,
      show (1 : H →L[ℂ] H) + 1 * s + (s + 1) = (2 : ℂ) • (1 + s) by rw [one_mul, two_smul]; abel,
      smul_smul]
    norm_num

/-- **Lemma 2, one index.** For `α ∈ S ∖ F`, write `x ∈ D_{S,F}` as `e₊ * x₊ + e₋ * x₋`,
where `e₊` and `e₋` are projections in `B_{α}` and `x₊` and `x₋` belong to `D_{S,F ∪ {α}}`.
If `x` is a projection, so are `x₊` and `x₋`. -/
private lemma split_step (g : Labeling) (S : OmegaSet) (F : Finset Idx)
    (α : S.1) (hαF : α.1 ∉ F) {x : H →L[ℂ] H} (hx : x ∈ DSFAlg g S F) :
    ∃ (e₁ e₂ x₁ x₂ : H →L[ℂ] H),
      e₁ ∈ BF {α.1} ∧ e₂ ∈ BF {α.1} ∧
      IsProj e₁ ∧ IsProj e₂ ∧
      x₁ ∈ DSFAlg g S (insert α.1 F) ∧ x₂ ∈ DSFAlg g S (insert α.1 F) ∧
      x = e₁ * x₁ + e₂ * x₂ ∧
      (IsProj x → IsProj x₁ ∧ IsProj x₂) := by
  let s : H →L[ℂ] H := σ (g S α) α.1
  have hs_sa : IsSelfAdjoint s := isSelfAdjoint_σ _ _
  have hs_sq : s * s = 1 := σ_mul_self _ _
  have hs_mem : s ∈ DSFAlg g S F := σ_mem_DSFAlg g S F α hαF
  let j : Fin 3 := if g S α = 0 then 1 else 0
  have hj_ne : j ≠ g S α := by
    dsimp [j]
    split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  let v : H →L[ℂ] H := σ j α.1
  have hv_sa : IsSelfAdjoint v := isSelfAdjoint_σ _ _
  have hv_sq : v * v = 1 := σ_mul_self _ _
  have hvs : v * s * v = -s := σ_anticomm_of_ne hj_ne α.1
  have hneg_sa : IsSelfAdjoint (-s) := hs_sa.neg
  have hneg_sq : (-s) * (-s) = 1 := by simp [hs_sq]
  let e₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (1 + s)
  let e₂ : H →L[ℂ] H := (2⁻¹ : ℂ) • (1 + -s)
  have he₁_proj : IsProj e₁ := half_one_add_isProj hs_sa hs_sq
  have he₂_proj : IsProj e₂ := half_one_add_isProj hneg_sa hneg_sq
  have he₁_BF : e₁ ∈ BF {α.1} :=
    (BF {α.1}).smul_mem ((BF {α.1}).add_mem (one_mem _) (σ_mem_BF _ (Finset.mem_singleton_self _))) _
  have he₂_BF : e₂ ∈ BF {α.1} :=
    (BF {α.1}).smul_mem ((BF {α.1}).add_mem (one_mem _) (neg_mem (σ_mem_BF _ (Finset.mem_singleton_self _)))) _
  have he_sum : e₁ + e₂ = 1 := by
    dsimp [e₁, e₂]; rw [← smul_add]
    rw [show (1 : H →L[ℂ] H) + s + (1 + -s) = (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
    norm_num
  have he_orth₁ : e₁ * e₂ = 0 := by
    dsimp [e₁, e₂]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
      one_mul, one_mul, mul_one, mul_neg, hs_sq]
    simp
  have he_orth₂ : e₂ * e₁ = 0 := by
    dsimp [e₁, e₂]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
      one_mul, one_mul, mul_one, neg_mul, hs_sq]
    simp
  have hv_e₁ : v * e₁ * v = e₂ := by
    dsimp [e₁, e₂]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hv_sq, hvs]
  have hv_e₂ : v * e₂ * v = e₁ := by
    dsimp [e₁, e₂]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hv_sq, mul_neg, neg_mul, hvs, neg_neg]
  have hv_comm_rest : ∀ a ∈ DSFGen g S (insert α.1 F), v * a = a * v := by
    rintro _ ⟨β, hβ, rfl⟩
    have hne : α.1 ≠ β.1 := fun heq ↦ hβ (heq ▸ Finset.mem_insert_self α.1 F)
    exact σ_comm_of_ne hne
  have hv_comm_DSF : ∀ y ∈ DSFAlg g S (insert α.1 F), v * y = y * v := fun y hy ↦
    hy v fun a ha ↦ (hv_comm_rest a ha).symm
  have hv_conj_mem : ∀ y ∈ DSFAlg g S F, v * y * v ∈ DSFAlg g S F := by
    intro y hy a ha
    have hv_a_v : v * a * v ∈ Set.centralizer (DSFGen g S F) := by
      rintro _ ⟨β, hβF, rfl⟩
      by_cases hβα : β = α
      · subst hβα
        have hc : s * (v * a * v) = -(v * (s * a) * v) := by
          calc
            s * (v * a * v) = v * (v * s * v) * a * v := by
              simp only [mul_assoc, ← mul_assoc v v, hv_sq, one_mul]
            _ = v * (-s) * a * v := by rw [hvs]
            _ = -(v * (s * a) * v) := by simp [mul_assoc]
        have hc2 : v * a * v * s = -(v * (a * s) * v) := by
          calc
            v * a * v * s = v * a * (v * s * v) * v := by
              simp only [mul_assoc, hv_sq, mul_one]
            _ = v * a * (-s) * v := by rw [hvs]
            _ = -(v * (a * s) * v) := by simp [mul_assoc]
        rw [hc, hc2, ha s ⟨β, hβF, rfl⟩]
      · have hne : α.1 ≠ β.1 := fun heq ↦ hβα (Subtype.ext heq.symm)
        have hvc : v * σ (g S β) β.1 = σ (g S β) β.1 * v := σ_comm_of_ne hne
        calc
          σ (g S β) β.1 * (v * a * v) = (v * σ (g S β) β.1) * a * v := by rw [hvc]; simp only [mul_assoc]
          _ = v * (σ (g S β) β.1 * a) * v := by simp only [mul_assoc]
          _ = v * (a * σ (g S β) β.1) * v := by rw [ha _ ⟨β, hβF, rfl⟩]
          _ = v * a * (σ (g S β) β.1 * v) := by simp only [mul_assoc]
          _ = v * a * v * σ (g S β) β.1 := by rw [← hvc]; simp only [mul_assoc]
    have hcomm := hy (v * a * v) hv_a_v
    calc
      a * (v * y * v) = v * ((v * a * v) * y) * v := by
        simp only [mul_assoc, ← mul_assoc v v, hv_sq, one_mul]
      _ = v * (y * (v * a * v)) * v := by rw [hcomm]
      _ = (v * y * v) * a := by simp only [mul_assoc, hv_sq, mul_one]
  -- Define `Φ(e, e', T) = e * T + e' * (v * T * v)` and show it sends `D_{S, F}` into `D_{S, F ∪ {α}}`.
  have hΦ_mem : ∀ (e e' : H →L[ℂ] H) (he_sa : IsSelfAdjoint e) (he'_sa : IsSelfAdjoint e')
      (hve : v * e * v = e') (hve' : v * e' * v = e)
      (he_comm : ∀ y ∈ DSFAlg g S F, e * y = y * e)
      (he_val : s * e = e ∨ s * e = -e)
      (he_sum' : e + e' = 1) (he_orth : e * e' = 0)
      (hT : x ∈ DSFAlg g S F),
      e * x + e' * (v * x * v) ∈ DSFAlg g S (insert α.1 F) := by
    intro e e' he_sa he'_sa hve hve' he_comm he_val he_sum' he_orth hx'
    let Φ : (H →L[ℂ] H) → (H →L[ℂ] H) := fun T ↦ e * T + e' * (v * T * v)
    have hΦ_wot : @Continuous (H →L[ℂ] H) (H →L[ℂ] H) (wotTopology H) (wotTopology H) Φ := by
      let _ : TopologicalSpace (H →L[ℂ] H) := wotTopology H
      have h1 : Continuous fun T : H →L[ℂ] H ↦ e * T := continuous_mul_left_wot e
      have h2 : Continuous fun T : H →L[ℂ] H ↦ e' * (v * T * v) :=
        (continuous_mul_left_wot e').comp ((continuous_mul_right_wot v).comp (continuous_mul_left_wot v))
      rw [show wotTopology H = TopologicalSpace.induced (fun (T : H →L[ℂ] H) (uv : H × H) ↦ ⟪uv.1, T uv.2⟫_ℂ)
        Pi.topologicalSpace from rfl, continuous_induced_rng]
      refine continuous_pi fun uv ↦ ?_
      have heq : (fun T : H →L[ℂ] H ↦ ⟪uv.1, (e * T + e' * (v * T * v)) uv.2⟫_ℂ) =
          fun T ↦ ⟪uv.1, (e * T) uv.2⟫_ℂ + ⟪uv.1, (e' * (v * T * v)) uv.2⟫_ℂ := by
        ext T; simp [add_apply, inner_add_right]
      dsimp only [Function.comp_def]; rw [heq]
      have heval : Continuous fun T : H →L[ℂ] H ↦ ⟪uv.1, T uv.2⟫_ℂ :=
        @Continuous.comp _ _ _ (wotTopology H) Pi.topologicalSpace _ _ _
          (@continuous_apply (H × H) (fun _ ↦ ℂ) _ uv)
          (@continuous_induced_dom (H →L[ℂ] H) (H × H → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace)
      exact (heval.comp h1).add (heval.comp h2)
    have hpre_mem : ∀ T ∈ (DSFPre g S F : Set (H →L[ℂ] H)), Φ T ∈ DSFAlg g S (insert α.1 F) := by
      have hS_comm : ∀ y ∈ DSFPre g S F, y ∈ DSFAlg g S F := fun y hy ↦ DSFPre_le_DSFAlg g S F hy
      have hΦ_mul : ∀ T₁ ∈ DSFAlg g S F, ∀ T₂ ∈ DSFAlg g S F, Φ (T₁ * T₂) = Φ T₁ * Φ T₂ := by
        intro T₁ h₁ T₂ h₂
        have he'_comm : ∀ y ∈ DSFAlg g S F, e' * y = y * e' := fun y hy ↦ by
          have : e' = 1 - e := eq_sub_of_add_eq' he_sum'
          rw [this, sub_mul, mul_sub, one_mul, mul_one, he_comm y hy]
        have hvc1 : v * T₁ * v ∈ DSFAlg g S F := hv_conj_mem T₁ h₁
        have hvc2 : v * T₂ * v ∈ DSFAlg g S F := hv_conj_mem T₂ h₂
        have he_orth' : e' * e = 0 := by rw [show e' = 1 - e from eq_sub_of_add_eq' he_sum', sub_mul, one_mul,
          show e * e = e by
            have := congrArg (e * ·) he_sum'
            rw [mul_add, mul_one, he_orth, add_zero] at this; exact this, sub_self]
        have he_idem : e * e = e := by
          have := congrArg (e * ·) he_sum'
          rw [mul_add, mul_one, he_orth, add_zero] at this; exact this
        have he'_idem : e' * e' = e' := by
          have := congrArg (· * e') he_sum'
          rw [add_mul, one_mul, he_orth, zero_add] at this; exact this
        have hv_mul : v * (T₁ * T₂) * v = (v * T₁ * v) * (v * T₂ * v) := by
          calc v * (T₁ * T₂) * v = v * T₁ * (v * v) * T₂ * v := by simp only [hv_sq, mul_one, mul_assoc]
            _ = (v * T₁ * v) * (v * T₂ * v) := by simp only [mul_assoc]
        dsimp [Φ]; rw [hv_mul, add_mul, mul_add, mul_add]
        have ht1 : e * T₁ * (e * T₂) = e * (T₁ * T₂) := by
          calc e * T₁ * (e * T₂) = e * (T₁ * e) * T₂ := by simp only [mul_assoc]
            _ = e * (e * T₁) * T₂ := by rw [he_comm T₁ h₁]
            _ = (e * e) * (T₁ * T₂) := by simp only [mul_assoc]
            _ = e * (T₁ * T₂) := by rw [he_idem]
        have ht2 : e * T₁ * (e' * (v * T₂ * v)) = 0 := by
          calc e * T₁ * (e' * (v * T₂ * v)) = e * (T₁ * e') * (v * T₂ * v) := by simp only [mul_assoc]
            _ = e * (e' * T₁) * (v * T₂ * v) := by rw [he'_comm T₁ h₁]
            _ = (e * e') * (T₁ * (v * T₂ * v)) := by simp only [mul_assoc]
            _ = 0 := by rw [he_orth, zero_mul]
        have ht3 : e' * (v * T₁ * v) * (e * T₂) = 0 := by
          calc e' * (v * T₁ * v) * (e * T₂) = e' * ((v * T₁ * v) * e) * T₂ := by simp only [mul_assoc]
            _ = e' * (e * (v * T₁ * v)) * T₂ := by rw [he_comm _ hvc1]
            _ = (e' * e) * ((v * T₁ * v) * T₂) := by simp only [mul_assoc]
            _ = 0 := by rw [he_orth', zero_mul]
        have ht4 : e' * (v * T₁ * v) * (e' * (v * T₂ * v)) = e' * ((v * T₁ * v) * (v * T₂ * v)) := by
          calc e' * (v * T₁ * v) * (e' * (v * T₂ * v))
            = e' * ((v * T₁ * v) * e') * (v * T₂ * v) := by simp only [mul_assoc]
            _ = e' * (e' * (v * T₁ * v)) * (v * T₂ * v) := by rw [he'_comm _ hvc1]
            _ = (e' * e') * ((v * T₁ * v) * (v * T₂ * v)) := by simp only [mul_assoc]
            _ = e' * ((v * T₁ * v) * (v * T₂ * v)) := by rw [he'_idem]
        rw [ht1, ht2, ht3, ht4, add_zero, zero_add]
      have hΦ_star : ∀ T ∈ DSFAlg g S F, Φ (star T) = star (Φ T) := by
        intro T hT
        have he'_comm : ∀ y ∈ DSFAlg g S F, e' * y = y * e' := fun y hy ↦ by
          rw [show e' = 1 - e from eq_sub_of_add_eq' he_sum', sub_mul, mul_sub, one_mul, mul_one,
            he_comm y hy]
        have hTst : star T ∈ DSFAlg g S F := (DSFAlg g S F).star_mem' hT
        have hvTst : v * star T * v ∈ DSFAlg g S F := hv_conj_mem (star T) hTst
        dsimp [Φ]
        rw [star_add, star_mul, star_mul, star_mul, star_mul, he_sa.star_eq, he'_sa.star_eq,
          hv_sa.star_eq, ← he_comm (star T) hTst, ← mul_assoc v (star T) v,
          ← he'_comm (v * star T * v) hvTst]
      intro T hT
      induction hT using StarAlgebra.adjoin_induction with
      | mem _ hy =>
        rcases hy with ⟨β, hβF, rfl⟩
        by_cases hβα : β = α
        · subst hβα
          have hvs' : v * s * v = -s := hvs
          rcases he_val with h1 | h1
          · have h2 : e' * (-s) = e' := by
              calc e' * (-s) = (v * e * v) * (v * s * v) := by rw [hve, hvs]
                _ = v * (e * s) * v := by simp only [mul_assoc, ← mul_assoc v v, hv_sq, one_mul]
                _ = v * (s * e) * v := by rw [he_comm s hs_mem]
                _ = v * e * v := by rw [h1]
                _ = e' := hve
            have heq : Φ s = 1 := by
              dsimp [Φ]; rw [hvs']
              rw [show e * s = s * e from he_comm s hs_mem, h1, h2, he_sum']
            rw [heq]; exact one_mem _
          · have h2 : e' * (-s) = -e' := by
              calc e' * (-s) = (v * e * v) * (v * s * v) := by rw [hve, hvs]
                _ = v * (e * s) * v := by simp only [mul_assoc, ← mul_assoc v v, hv_sq, one_mul]
                _ = v * (s * e) * v := by rw [he_comm s hs_mem]
                _ = v * (-e) * v := by rw [h1]
                _ = -(v * e * v) := by simp [mul_assoc]
                _ = -e' := by rw [hve]
            have heq : Φ s = -1 := by
              dsimp [Φ]; rw [hvs']
              rw [show e * s = s * e from he_comm s hs_mem, h1, h2, ← neg_add, he_sum']
            rw [heq]; exact neg_mem (one_mem _)
        · have hne : α.1 ≠ β.1 := fun heq ↦ hβα (Subtype.ext heq.symm)
          have hβins : β.1 ∉ insert α.1 F := fun hm ↦ by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hne h1.symm
            · exact hβF h2
          have hvc : v * σ (g S β) β.1 * v = σ (g S β) β.1 := by
            rw [σ_comm_of_ne hne, mul_assoc, hv_sq, mul_one]
          have heq : Φ (σ (g S β) β.1) = σ (g S β) β.1 := by
            dsimp [Φ]; rw [hvc, ← add_mul, he_sum', one_mul]
          rw [heq]; exact σ_mem_DSFAlg g S (insert α.1 F) β hβins
      | add T₁ T₂ h₁ h₂ ih₁ ih₂ =>
        have : Φ (T₁ + T₂) = Φ T₁ + Φ T₂ := by dsimp [Φ]; simp only [mul_add, add_mul]; abel
        rw [this]; exact (DSFAlg g S (insert α.1 F)).add_mem ih₁ ih₂
      | mul T₁ T₂ h₁ h₂ ih₁ ih₂ =>
        rw [hΦ_mul T₁ (hS_comm T₁ h₁) T₂ (hS_comm T₂ h₂)]
        exact (DSFAlg g S (insert α.1 F)).mul_mem ih₁ ih₂
      | star T h₁ ih =>
        rw [hΦ_star T (hS_comm T h₁)]
        exact (DSFAlg g S (insert α.1 F)).star_mem' ih
      | algebraMap c =>
        have : Φ (algebraMap ℂ (H →L[ℂ] H) c) = algebraMap ℂ (H →L[ℂ] H) c := by
          dsimp [Φ]
          simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
            mul_one, hv_sq, ← smul_add, he_sum']
        rw [this]; exact (DSFAlg g S (insert α.1 F)).algebraMap_mem' c
    have hcl : @IsClosed _ (wotTopology H) (Φ ⁻¹' (DSFAlg g S (insert α.1 F) : Set (H →L[ℂ] H))) :=
      @IsClosed.preimage _ _ (wotTopology H) (wotTopology H) Φ hΦ_wot _ (DSFAlg_isClosed_wot g S (insert α.1 F))
    have hsub : wotClosure (DSFPre g S F : Set (H →L[ℂ] H)) ⊆
        Φ ⁻¹' (DSFAlg g S (insert α.1 F) : Set (H →L[ℂ] H)) :=
      @closure_minimal _ (wotTopology H) _ _ hpre_mem hcl
    exact hsub (by rwa [← DSFAlg_eq_wotClosure_DSFPre g S F])
  have he₁_comm : ∀ y ∈ DSFAlg g S F, e₁ * y = y * e₁ := fun y hy ↦ by
    have hsy : s * y = y * s := hy s (fun a ha ↦ by
      rcases ha with ⟨β, hβF, rfl⟩
      exact DGen_pairwise_comm g S ⟨β, rfl⟩ ⟨α, rfl⟩)
    dsimp [e₁]; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hsy]
  have he₂_comm : ∀ y ∈ DSFAlg g S F, e₂ * y = y * e₂ := fun y hy ↦ by
    rw [show e₂ = 1 - e₁ from eq_sub_of_add_eq' he_sum, sub_mul, mul_sub, one_mul, mul_one, he₁_comm y hy]
  have hse₁ : s * e₁ = e₁ := by
    dsimp [e₁]; rw [mul_smul_comm, mul_add, mul_one, hs_sq, add_comm]
  have hse₂ : s * e₂ = -e₂ := by
    dsimp [e₂]; rw [mul_smul_comm, mul_add, mul_one, mul_neg, hs_sq, ← smul_neg]; congr 1; abel
  let x₁ : H →L[ℂ] H := e₁ * x + e₂ * (v * x * v)
  let x₂ : H →L[ℂ] H := e₂ * x + e₁ * (v * x * v)
  have hx₁_mem : x₁ ∈ DSFAlg g S (insert α.1 F) :=
    hΦ_mem e₁ e₂ he₁_proj.sa he₂_proj.sa hv_e₁ hv_e₂ he₁_comm (Or.inl hse₁) he_sum he_orth₁ hx
  have hx₂_mem : x₂ ∈ DSFAlg g S (insert α.1 F) :=
    hΦ_mem e₂ e₁ he₂_proj.sa he₁_proj.sa hv_e₂ hv_e₁ he₂_comm (Or.inr hse₂)
      (by rw [add_comm, he_sum]) he_orth₂ hx
  have hdecomp : x = e₁ * x₁ + e₂ * x₂ := by
    dsimp [x₁, x₂]
    rw [mul_add, mul_add, ← mul_assoc e₁ e₁, he₁_proj.idem, ← mul_assoc e₁ e₂, he_orth₁, zero_mul,
      ← mul_assoc e₂ e₂, he₂_proj.idem, ← mul_assoc e₂ e₁, he_orth₂, zero_mul,
      add_zero, add_zero, ← add_mul, he_sum, one_mul]
  have hproj_of : ∀ (e e' : H →L[ℂ] H), IsProj e → IsProj e' →
      e * e' = 0 → e' * e = 0 → v * e * v = e' →
      (e * x = x * e) → (e' * x = x * e') →
      IsProj x → IsProj (e * x + e' * (v * x * v)) := by
    intro e e' he he' ho1 ho2 hve hce hce' hxp
    have h1 : IsProj (e * x) := he.mul_of_comm hxp hce
    have h2 : IsProj (v * e * x * v) := by
      refine ⟨?_, ?_⟩
      · rw [IsSelfAdjoint, star_mul, star_mul, star_mul, hv_sa.star_eq, hxp.sa.star_eq, he.sa.star_eq]
        calc v * (x * (e * v)) = v * (x * e) * v := by simp only [mul_assoc]
          _ = v * (e * x) * v := by rw [← hce]
          _ = v * e * x * v := by simp only [mul_assoc]
      · calc (v * e * x * v) * (v * e * x * v)
          = v * e * x * (v * v) * e * x * v := by simp only [mul_assoc]
          _ = v * ((e * x) * (e * x)) * v := by simp only [hv_sq, mul_one, mul_assoc]
          _ = v * e * x * v := by rw [h1.idem]; simp only [mul_assoc]
    have hve_eq : v * e * x * v = e' * (v * x * v) := by
      calc v * e * x * v = v * e * (v * v) * x * v := by simp only [hv_sq, mul_one, mul_assoc]
        _ = (v * e * v) * (v * x * v) := by simp only [mul_assoc]
        _ = e' * (v * x * v) := by rw [hve]
    rw [← hve_eq]
    refine h1.add_of_orthog h2 ?_ ?_
    · rw [hve_eq]
      calc e * x * (e' * (v * x * v)) = e * (x * e') * (v * x * v) := by simp only [mul_assoc]
        _ = e * (e' * x) * (v * x * v) := by rw [← hce']
        _ = (e * e') * (x * (v * x * v)) := by simp only [mul_assoc]
        _ = 0 := by rw [ho1, zero_mul]
    · rw [hve_eq]
      have heq' : e' * (v * x * v) = (v * x * v) * e' := by
        have := congrArg (fun X ↦ v * X * v) hce
        calc e' * (v * x * v) = (v * e * v) * (v * x * v) := by rw [hve]
          _ = v * (e * x) * v := by simp only [mul_assoc, ← mul_assoc v v, hv_sq, one_mul]
          _ = v * (x * e) * v := by rw [this]
          _ = (v * x * v) * (v * e * v) := by simp only [mul_assoc, ← mul_assoc v v, hv_sq, one_mul]
          _ = (v * x * v) * e' := by rw [hve]
      calc e' * (v * x * v) * (e * x) = ((v * x * v) * e') * (e * x) := by rw [heq']
        _ = (v * x * v) * (e' * e) * x := by simp only [mul_assoc]
        _ = 0 := by rw [ho2, mul_zero, zero_mul]
  refine ⟨e₁, e₂, x₁, x₂, he₁_BF, he₂_BF, he₁_proj, he₂_proj, hx₁_mem, hx₂_mem, hdecomp, fun hxp ↦ ?_⟩
  exact ⟨hproj_of e₁ e₂ he₁_proj he₂_proj he_orth₁ he_orth₂ hv_e₁ (he₁_comm x hx) (he₂_comm x hx) hxp,
    hproj_of e₂ e₁ he₂_proj he₁_proj he_orth₂ he_orth₁ hv_e₂ (he₂_comm x hx) (he₁_comm x hx) hxp⟩

/-- **Lemma 2** (`lem:split`). For each finite `F ⊆ ω₁`, every `x ∈ D_S` is a finite sum of
products `b * d` with `b ∈ B_F` and `d ∈ D_{S,F}`. If `x` is a projection, both factors in
each product can be chosen to be projections. -/
theorem lemma_split (g : Labeling) (S : OmegaSet) (F : Finset Idx)
    {x : H →L[ℂ] H} (hx : x ∈ DAlg g S) :
    ∃ l : List ((H →L[ℂ] H) × (H →L[ℂ] H)),
      (∀ p ∈ l, p.1 ∈ BF F ∧ p.2 ∈ DSFAlg g S F) ∧
      (IsProj x → ∀ p ∈ l, IsProj p.1 ∧ IsProj p.2) ∧
      x = (l.map fun p ↦ p.1 * p.2).sum := by
  have hgen : ∀ (G : Finset Idx) (y : H →L[ℂ] H),
      y ∈ DAlg g S →
      ∃ l : List ((H →L[ℂ] H) × (H →L[ℂ] H)),
        (∀ p ∈ l, p.1 ∈ BF G ∧ p.2 ∈ DSFAlg g S G) ∧
        (IsProj y → ∀ p ∈ l, IsProj p.1 ∧ IsProj p.2) ∧
        y = (l.map fun p ↦ p.1 * p.2).sum := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro y hy
      have hy0 : y ∈ DSFAlg g S ∅ := by
        have hgen_eq : DSFGen g S ∅ = DGen g S := by
          ext T; simp [DSFGen, DGen, eq_comm]
        change y ∈ Set.centralizer (Set.centralizer (DSFGen g S ∅))
        rw [hgen_eq]; exact hy
      refine ⟨[(1, y)], ?_, ?_, by simp⟩
      · rintro p hp; simp only [List.mem_singleton] at hp; subst hp
        exact ⟨one_mem _, hy0⟩
      · intro hyp p hp; simp only [List.mem_singleton] at hp; subst hp
        exact ⟨isProj_one, hyp⟩
    | insert α G hαG ih =>
      intro y hy
      obtain ⟨l, hl_mem, hl_proj, hl_sum⟩ := ih y hy
      by_cases hαS : α ∈ S.1
      · have hsplit_each : ∀ p ∈ l,
            ∃ lp : List ((H →L[ℂ] H) × (H →L[ℂ] H)),
              (∀ q ∈ lp, q.1 ∈ BF (insert α G) ∧ q.2 ∈ DSFAlg g S (insert α G)) ∧
              (IsProj p.1 ∧ IsProj p.2 → ∀ q ∈ lp, IsProj q.1 ∧ IsProj q.2) ∧
              p.1 * p.2 = (lp.map fun q ↦ q.1 * q.2).sum := by
          intro p hp
          have hp1 : p.1 ∈ BF G := (hl_mem p hp).1
          have hp2 : p.2 ∈ DSFAlg g S G := (hl_mem p hp).2
          obtain ⟨e₁, e₂, d₁, d₂, he₁_BF, he₂_BF, he₁_p, he₂_p, hd₁_m, hd₂_m, hdec, hdp⟩ :=
            split_step g S G ⟨α, hαS⟩ hαG hp2
          have hBF_mono_ins : BF G ≤ BF (insert α G) := BF_mono (Finset.subset_insert α G)
          have he₁_ins : e₁ ∈ BF (insert α G) :=
            BF_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self α G)) he₁_BF
          have he₂_ins : e₂ ∈ BF (insert α G) :=
            BF_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self α G)) he₂_BF
          have hcomm_e : ∀ e ∈ BF {α}, e * p.1 = p.1 * e := by
            intro e he
            change e ∈ Submodule.span ℂ _ at he
            induction he using Submodule.span_induction with
            | mem _ hu =>
              rcases hu with ⟨w₁, hw₁, rfl⟩
              have hcomm_w : ∀ b ∈ BF G, W w₁ * b = b * W w₁ := by
                intro b hb
                change b ∈ Submodule.span ℂ _ at hb
                induction hb using Submodule.span_induction with
                | mem _ hv =>
                  rcases hv with ⟨w₂, hw₂, rfl⟩
                  refine W_comm_of_disjoint ?_
                  rw [Finset.disjoint_left]
                  intro β h1 h2
                  exact hαG ((Finset.mem_singleton.mp (hw₁ h1)) ▸ hw₂ h2)
                | zero => simp
                | add _ _ _ _ h₁ h₂ => simp [mul_add, add_mul, h₁, h₂]
                | smul c _ _ h₁ => simp [h₁]
              exact hcomm_w p.1 hp1
            | zero => simp
            | add _ _ _ _ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
            | smul c _ _ h₁ => simp [h₁]
          refine ⟨[(p.1 * e₁, d₁), (p.1 * e₂, d₂)], ?_, ?_, ?_⟩
          · rintro q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨(BF (insert α G)).mul_mem (hBF_mono_ins hp1) he₁_ins, hd₁_m⟩
            · exact ⟨(BF (insert α G)).mul_mem (hBF_mono_ins hp1) he₂_ins, hd₂_m⟩
          · rintro ⟨hp1p, hp2p⟩ q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨hp1p.mul_of_comm he₁_p (hcomm_e e₁ he₁_BF).symm, (hdp hp2p).1⟩
            · exact ⟨hp1p.mul_of_comm he₂_p (hcomm_e e₂ he₂_BF).symm, (hdp hp2p).2⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [hdec, mul_add, mul_assoc, mul_assoc]
        choose f hf_mem hf_proj hf_sum using fun p : {p // p ∈ l} ↦ hsplit_each p.1 p.2
        refine ⟨l.attach.flatMap f, ?_, ?_, ?_⟩
        · intro q hq
          rw [List.mem_flatMap] at hq
          obtain ⟨p, _, hqp⟩ := hq
          exact hf_mem p q hqp
        · intro hyp q hq
          rw [List.mem_flatMap] at hq
          obtain ⟨p, _, hqp⟩ := hq
          exact hf_proj p (hl_proj hyp p.1 p.2) q hqp
        · rw [hl_sum, List.map_flatMap]
          have hsum_flat : ∀ (xs : List {p // p ∈ l}),
              (xs.flatMap fun p ↦ (f p).map fun q ↦ q.1 * q.2).sum =
                (xs.map fun p ↦ ((f p).map fun q ↦ q.1 * q.2).sum).sum := by
            intro xs; induction xs with
            | nil => simp
            | cons a t iht => simp [List.sum_append, iht]
          rw [hsum_flat]
          have hattach : l = l.attach.map Subtype.val := (List.attach_map_subtype_val l).symm
          conv_lhs => rw [hattach, List.map_map]
          exact congrArg List.sum (List.map_congr_left fun p _ ↦ hf_sum p)
      · have hgen_eq : DSFGen g S (insert α G) = DSFGen g S G := by
          ext T; simp only [DSFGen, Set.mem_ofPred_eq, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨β, ⟨_, hβG⟩, hT⟩; exact ⟨β, hβG, hT⟩
          · rintro ⟨β, hβG, hT⟩
            exact ⟨β, ⟨fun heq ↦ hαS (heq ▸ β.2), hβG⟩, hT⟩
        have hDSF_eq : DSFAlg g S (insert α G) = DSFAlg g S G := by
          apply StarSubalgebra.ext; intro T
          change T ∈ Set.centralizer (Set.centralizer (DSFGen g S (insert α G))) ↔
            T ∈ Set.centralizer (Set.centralizer (DSFGen g S G))
          rw [hgen_eq]
        refine ⟨l, fun p hp ↦ ⟨BF_mono (Finset.subset_insert α G) (hl_mem p hp).1,
          by rw [hDSF_eq]; exact (hl_mem p hp).2⟩, hl_proj, hl_sum⟩
  exact hgen F x hx

/-- `D_{S, F}` commutes with `D_T` whenever `g_S` and `g_T` agree on `(S ∩ T) \ F`. -/
lemma DSFAlg_comm_DAlg (g : Labeling) (S T : OmegaSet) (F : Finset Idx)
    (hagree : ∀ (α : Idx) (hS : α ∈ S.1) (hT : α ∈ T.1), α ∉ F → g S ⟨α, hS⟩ = g T ⟨α, hT⟩)
    {x y : H →L[ℂ] H} (hx : x ∈ DSFAlg g S F) (hy : y ∈ DAlg g T) : x * y = y * x := by
  have hgen_comm : ∀ a ∈ DSFGen g S F, a ∈ Set.centralizer (DGen g T) := by
    rintro _ ⟨α, hαF, rfl⟩ _ ⟨β, rfl⟩
    by_cases heq : β.1 = α.1
    · have hαT : α.1 ∈ T.1 := heq ▸ β.2
      have hβeq : β = ⟨α.1, hαT⟩ := Subtype.ext heq
      rw [hβeq]
      dsimp only
      rw [hagree α.1 α.2 hαT hαF]
    · exact σ_comm_of_ne heq
  have hDT_sub : ∀ a ∈ DSFGen g S F, a * y = y * a := fun a ha ↦ hy a (hgen_comm a ha)
  exact (hx y hDT_sub).symm

/-- **Lemma 3** (`lem:af`). Under (C1), `A` is an AF-algebra, the norm closure of a directed
union of finite-dimensional unital `⋆`-subalgebras. -/
theorem lemma_af (g : Labeling) (hC1 : CondC1 g) :
    ∃ ℱ : Set (StarSubalgebra ℂ (A g)),
      ℱ.Nonempty ∧
      (∀ E ∈ ℱ, Module.Finite ℂ E) ∧
      DirectedOn (· ≤ ·) ℱ ∧
      closure (⋃ E ∈ ℱ, (E : Set (A g))) = Set.univ := by
  classical
  let IsDProj (r : H →L[ℂ] H) : Prop := IsProj r ∧ ∃ S : OmegaSet, r ∈ DAlg g S
  let mkSub (F₀ : Finset Idx) (X : Finset (H →L[ℂ] H)) : StarSubalgebra ℂ (A g) :=
    (StarAlgebra.adjoin ℂ ((A g).subtype ⁻¹'
      ((BF F₀ : Set (H →L[ℂ] H)) ∪ (X : Set (H →L[ℂ] H))))).topologicalClosure
  let ℱ : Set (StarSubalgebra ℂ (A g)) :=
    {E | ∃ (F₀ : Finset Idx) (X : Finset (H →L[ℂ] H)), (∀ r ∈ X, IsDProj r) ∧ E = mkSub F₀ X}
  have hmk_mono : ∀ {F₁ F₂ : Finset Idx} {X₁ X₂ : Finset (H →L[ℂ] H)},
      F₁ ⊆ F₂ → X₁ ⊆ X₂ → mkSub F₁ X₁ ≤ mkSub F₂ X₂ := by
    intro F₁ F₂ X₁ X₂ hF hX
    refine closure_minimal (StarAlgebra.adjoin_le fun a ha ↦
      StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ?_))
      (StarSubalgebra.isClosed_topologicalClosure _)
    rcases ha with haB | haX
    · exact Or.inl (BF_mono hF haB)
    · exact Or.inr (hX haX)
  refine ⟨ℱ, ⟨mkSub ∅ ∅, ∅, ∅, by simp, rfl⟩, ?_, ?_, ?_⟩
  · -- Finite-dimensionality of `mkSub F₀ X`.
    rintro _ ⟨F₀, X, hX, rfl⟩
    let SOf (r : X) : OmegaSet := (hX r.1 r.2).2.choose
    have hSOf_mem : ∀ r : X, r.1 ∈ DAlg g (SOf r) := fun r ↦ (hX r.1 r.2).2.choose_spec
    let diffSet (r₁ r₂ : X) : Finset Idx := (hC1 (SOf r₁) (SOf r₂)).toFinset
    let F : Finset Idx := F₀ ∪ (Finset.univ.biUnion fun r₁ : X ↦
      Finset.univ.biUnion fun r₂ : X ↦ diffSet r₁ r₂)
    have hF₀_sub : F₀ ⊆ F := Finset.subset_union_left
    have hagree : ∀ (r₁ r₂ : X) (α : Idx) (h1 : α ∈ (SOf r₁).1) (h2 : α ∈ (SOf r₂).1),
        α ∉ F → g (SOf r₁) ⟨α, h1⟩ = g (SOf r₂) ⟨α, h2⟩ := by
      intro r₁ r₂ α h1 h2 hαF
      by_contra hne
      apply hαF
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_univ _, ?_⟩⟩)
      exact (Set.Finite.mem_toFinset _).mpr ⟨h1, h2, hne⟩
    -- Apply Lemma 2 to each `r ∈ X` with the enlarged finite set `F`.
    choose lOf hl_mem hl_proj hl_sum using fun r : X ↦ lemma_split g (SOf r) F (hSOf_mem r)
    let QList : List (H →L[ℂ] H) := X.attach.toList.flatMap fun r ↦ (lOf r).map Prod.snd
    let QFin : Finset (H →L[ℂ] H) := QList.toFinset
    have hQ_info : ∀ q ∈ QFin, IsProj q ∧ ∃ r : X, q ∈ DSFAlg g (SOf r) F := by
      intro q hq
      rw [List.mem_toFinset, List.mem_flatMap] at hq
      obtain ⟨r, _, hqr⟩ := hq
      rw [List.mem_map] at hqr
      obtain ⟨p, hpl, rfl⟩ := hqr
      exact ⟨(hl_proj r (hX r.1 r.2).1 p hpl).2, r, (hl_mem r p hpl).2⟩
    have hQ_comm : ∀ {q₁ q₂ : H →L[ℂ] H}, q₁ ∈ QFin → q₂ ∈ QFin → q₁ * q₂ = q₂ * q₁ := by
      intro q₁ q₂ h1 h2
      obtain ⟨_, r₁, hm₁⟩ := hQ_info q₁ h1
      obtain ⟨_, r₂, hm₂⟩ := hQ_info q₂ h2
      exact DSFAlg_comm_DAlg g (SOf r₁) (SOf r₂) F (hagree r₁ r₂) hm₁ (DSFAlg_le_DAlg g _ F hm₂)
    have hQ_comm_BF : ∀ {b q : H →L[ℂ] H}, b ∈ BF F → q ∈ QFin → b * q = q * b := by
      intro b q hb hq
      obtain ⟨_, r, hm⟩ := hQ_info q hq
      exact DSFAlg_comm_BF g (SOf r) F hb hm
    have hQ_proj : ∀ q ∈ QFin, IsProj q := fun q hq ↦ (hQ_info q hq).1
    -- Define the finite set of subset products `prodQ T = ∏_{q ∈ T} q` for `T ⊆ QFin`.
    let prodQ (T : Finset (H →L[ℂ] H)) : H →L[ℂ] H :=
      (QFin.toList.filter (· ∈ T)).prod
    have hprodQ_mul : ∀ {T₁ T₂ : Finset (H →L[ℂ] H)}, T₁ ⊆ QFin → T₂ ⊆ QFin →
        prodQ T₁ * prodQ T₂ = prodQ (T₁ ∪ T₂) := by
      intro T₁ T₂ hT₁ hT₂
      -- Use `List.prod` since the projections commute but the ambient algebra is noncommutative.
      have hlist_mul : ∀ (xs : List (H →L[ℂ] H)), (∀ q ∈ xs, q ∈ QFin) →
          (xs.filter (· ∈ T₁)).prod * (xs.filter (· ∈ T₂)).prod =
          (xs.filter (· ∈ T₁ ∪ T₂)).prod := by
        intro xs hxs
        have hcomm_list : ∀ (a : H →L[ℂ] H), a ∈ QFin → ∀ (ys : List (H →L[ℂ] H)),
            (∀ q ∈ ys, q ∈ QFin) → ys.prod * a = a * ys.prod := by
          intro a ha ys hys
          induction ys with
          | nil => simp
          | cons b bs ihb =>
            simp only [List.prod_cons, mul_assoc]
            rw [ihb (fun q hq ↦ hys q (List.mem_cons_of_mem _ hq)),
              ← mul_assoc, hQ_comm (hys b List.mem_cons_self) ha, mul_assoc]
        induction xs with
        | nil => simp
        | cons a u ih =>
          have ha : a ∈ QFin := hxs a List.mem_cons_self
          have hu : ∀ q ∈ u, q ∈ QFin := fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq)
          have hih := ih hu
          have hfp : ∀ (T : Finset (H →L[ℂ] H)), a ∈ T →
              List.filter (fun x ↦ decide (x ∈ T)) (a :: u) = a :: List.filter (fun x ↦ decide (x ∈ T)) u :=
            fun T h ↦ List.filter_cons_of_pos (decide_eq_true h)
          have hfn : ∀ (T : Finset (H →L[ℂ] H)), a ∉ T →
              List.filter (fun x ↦ decide (x ∈ T)) (a :: u) = List.filter (fun x ↦ decide (x ∈ T)) u :=
            fun T h ↦ List.filter_cons_of_neg (by rw [decide_eq_false h]; exact Bool.false_ne_true)
          by_cases h1 : a ∈ T₁ <;> by_cases h2 : a ∈ T₂
          · rw [hfp T₁ h1, hfp T₂ h2, hfp (T₁ ∪ T₂) (Finset.mem_union_left T₂ h1)]
            simp only [List.prod_cons]
            have hcf := hcomm_list a ha (u.filter (· ∈ T₁))
              (fun q hq ↦ hu q (List.mem_of_mem_filter hq))
            calc a * (u.filter (· ∈ T₁)).prod * (a * (u.filter (· ∈ T₂)).prod)
              = a * ((u.filter (· ∈ T₁)).prod * a) * (u.filter (· ∈ T₂)).prod := by simp only [mul_assoc]
              _ = (a * a) * ((u.filter (· ∈ T₁)).prod * (u.filter (· ∈ T₂)).prod) := by
                  rw [hcf]; simp only [mul_assoc]
              _ = a * (u.filter (· ∈ T₁ ∪ T₂)).prod := by rw [(hQ_proj a ha).idem, hih]
          · rw [hfp T₁ h1, hfn T₂ h2, hfp (T₁ ∪ T₂) (Finset.mem_union_left T₂ h1)]
            simp only [List.prod_cons]
            rw [mul_assoc, hih]
          · rw [hfn T₁ h1, hfp T₂ h2, hfp (T₁ ∪ T₂) (Finset.mem_union_right T₁ h2)]
            simp only [List.prod_cons]
            have hcf := hcomm_list a ha (u.filter (· ∈ T₁))
              (fun q hq ↦ hu q (List.mem_of_mem_filter hq))
            rw [← mul_assoc, hcf, mul_assoc, hih]
          · have h12 : a ∉ T₁ ∪ T₂ := by simp [h1, h2]
            rw [hfn T₁ h1, hfn T₂ h2, hfn (T₁ ∪ T₂) h12, hih]
      exact hlist_mul QFin.toList (fun q hq ↦ Finset.mem_toList.mp hq)
    have hprodQ_empty : prodQ ∅ = 1 := by
      dsimp [prodQ]; simp
    have hprodQ_sing : ∀ {q : H →L[ℂ] H}, q ∈ QFin → prodQ {q} = q := by
      intro q hq
      have hlist : ∀ (xs : List (H →L[ℂ] H)), xs.Nodup → q ∈ xs →
          (xs.filter (· ∈ ({q} : Finset (H →L[ℂ] H)))).prod = q := by
        intro xs hnd hqxs
        induction xs with
        | nil => cases hqxs
        | cons a u ih =>
          have ha_not : a ∉ u := (List.nodup_cons.mp hnd).1
          have hu_nd : u.Nodup := (List.nodup_cons.mp hnd).2
          by_cases haq : a = q
          · subst haq
            have hfilt : u.filter (· ∈ ({a} : Finset (H →L[ℂ] H))) = [] :=
              List.filter_eq_nil_iff.mpr fun b hb ↦ by
                simp only [decide_eq_true_eq, Finset.mem_singleton]
                intro hba; exact ha_not (hba ▸ hb)
            rw [List.filter_cons_of_pos (by simp), hfilt]
            simp
          · have hqu : q ∈ u := (List.mem_cons.mp hqxs).resolve_left (Ne.symm haq)
            have hne : a ∉ ({q} : Finset (H →L[ℂ] H)) := by simp [haq]
            rw [List.filter_cons_of_neg (by rw [decide_eq_false hne]; exact Bool.false_ne_true),
              ih hu_nd hqu]
      exact hlist QFin.toList QFin.nodup_toList (Finset.mem_toList.mpr hq)
    have hprodQ_sa : ∀ T : Finset (H →L[ℂ] H), T ⊆ QFin → IsSelfAdjoint (prodQ T) := by
      intro T hT
      have hlist : ∀ (ys : List (H →L[ℂ] H)), (∀ q ∈ ys, q ∈ QFin) → IsSelfAdjoint ys.prod := by
        intro ys hys
        induction ys with
        | nil => exact IsSelfAdjoint.one _
        | cons a u ih =>
          have ha : a ∈ QFin := hys a List.mem_cons_self
          have hu : ∀ q ∈ u, q ∈ QFin := fun q hq ↦ hys q (List.mem_cons_of_mem _ hq)
          have hih := ih hu
          have hcomm : ∀ (zs : List (H →L[ℂ] H)), (∀ q ∈ zs, q ∈ QFin) → zs.prod * a = a * zs.prod := by
            intro zs hzs
            induction zs with
            | nil => simp
            | cons b bs ihb =>
              simp only [List.prod_cons, mul_assoc]
              rw [ihb (fun q hq ↦ hzs q (List.mem_cons_of_mem _ hq)),
                ← mul_assoc, hQ_comm (hzs b List.mem_cons_self) ha, mul_assoc]
          rw [List.prod_cons, IsSelfAdjoint, star_mul, hih.star_eq, (hQ_proj a ha).sa.star_eq,
            hcomm u hu]
      exact hlist _ fun q hq ↦ Finset.mem_toList.mp (List.mem_of_mem_filter hq)
    have hprodQ_comm_BF : ∀ {b : H →L[ℂ] H}, b ∈ BF F → ∀ T : Finset (H →L[ℂ] H),
        b * prodQ T = prodQ T * b := by
      intro b hb T
      have hlist : ∀ (ys : List (H →L[ℂ] H)), (∀ q ∈ ys, q ∈ QFin) → b * ys.prod = ys.prod * b := by
        intro ys hys
        induction ys with
        | nil => simp
        | cons a u ih =>
          rw [List.prod_cons, ← mul_assoc, hQ_comm_BF hb (hys a List.mem_cons_self), mul_assoc,
            ih (fun q hq ↦ hys q (List.mem_cons_of_mem _ hq)), ← mul_assoc]
      exact hlist _ fun q hq ↦ Finset.mem_toList.mp (List.mem_of_mem_filter hq)
    -- Build the finite-dimensional closed `StarSubalgebra` `E_big = span {W p * prodQ T | supp p ⊆ F, T ⊆ QFin}`.
    let genSet : Set (H →L[ℂ] H) :=
      {z | ∃ (p : Word) (T : Finset (H →L[ℂ] H)), p.support ⊆ F ∧ T ⊆ QFin ∧ z = W p * prodQ T}
    have hgen_fin : genSet.Finite := by
      have hfin_w : ({p : Word | p.support ⊆ F}).Finite := by
        have : Finite {p : Word // p.support ⊆ F} := by
          refine Finite.of_injective (fun p : {p : Word // p.support ⊆ F} ↦ fun α : F ↦ p.1 α.1) ?_
          rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
          apply Subtype.ext; ext α
          by_cases hα : α ∈ F
          · exact congrFun heq ⟨α, hα⟩
          · rw [Finsupp.notMem_support_iff.mp fun h ↦ hα (hp₁ h),
                Finsupp.notMem_support_iff.mp fun h ↦ hα (hp₂ h)]
        exact Set.finite_coe_iff.mp this
      have hfin_T : ({T : Finset (H →L[ℂ] H) | T ⊆ QFin}).Finite :=
        Set.finite_coe_iff.mp (QFin.powerset.finite_toSet.subset (by
          intro T hT; simpa using hT))
      refine ((hfin_w.prod hfin_T).image fun pT ↦ W pT.1 * prodQ pT.2).subset ?_
      rintro z ⟨p, T, hp, hT, rfl⟩
      exact ⟨(p, T), ⟨hp, hT⟩, rfl⟩
    let E_big : StarSubalgebra ℂ (H →L[ℂ] H) :=
      { carrier := (Submodule.span ℂ genSet : Set (H →L[ℂ] H))
        one_mem' := Submodule.subset_span ⟨0, ∅, by simp, Finset.empty_subset _, by rw [W_zero, hprodQ_empty, mul_one]⟩
        mul_mem' := fun {u v} hu hv ↦ by
          change u ∈ Submodule.span ℂ genSet at hu
          change v ∈ Submodule.span ℂ genSet at hv
          induction hu using Submodule.span_induction with
          | mem _ h1 =>
            rcases h1 with ⟨p₁, T₁, hp₁, hT₁, rfl⟩
            induction hv using Submodule.span_induction with
            | mem _ h2 =>
              rcases h2 with ⟨p₂, T₂, hp₂, hT₂, rfl⟩
              have hmid : (W p₁ * prodQ T₁) * (W p₂ * prodQ T₂) =
                  wordPhase p₁ p₂ • (W (wordMul p₁ p₂) * prodQ (T₁ ∪ T₂)) := by
                calc (W p₁ * prodQ T₁) * (W p₂ * prodQ T₂)
                  = W p₁ * (prodQ T₁ * W p₂) * prodQ T₂ := by simp only [mul_assoc]
                  _ = W p₁ * (W p₂ * prodQ T₁) * prodQ T₂ := by rw [← hprodQ_comm_BF (W_mem_BF hp₂) T₁]
                  _ = (W p₁ * W p₂) * (prodQ T₁ * prodQ T₂) := by simp only [mul_assoc]
                  _ = wordPhase p₁ p₂ • (W (wordMul p₁ p₂) * prodQ (T₁ ∪ T₂)) := by
                      rw [W_mul, hprodQ_mul hT₁ hT₂, smul_mul_assoc]
              rw [hmid]
              exact Submodule.smul_mem _ _ (Submodule.subset_span
                ⟨wordMul p₁ p₂, T₁ ∪ T₂, (support_wordMul_subset p₁ p₂).trans (Finset.union_subset hp₁ hp₂),
                  Finset.union_subset hT₁ hT₂, rfl⟩)
            | zero => simp
            | add _ _ _ _ a₁ a₂ => simp only [mul_add]; exact Submodule.add_mem _ a₁ a₂
            | smul c _ _ a₁ => simp only [mul_smul_comm]; exact Submodule.smul_mem _ _ a₁
          | zero => simp
          | add _ _ _ _ a₁ a₂ => simp only [add_mul]; exact Submodule.add_mem _ a₁ a₂
          | smul c _ _ a₁ => simp only [smul_mul_assoc]; exact Submodule.smul_mem _ _ a₁
        zero_mem' := Submodule.zero_mem _
        add_mem' := fun hu hv ↦ Submodule.add_mem _ hu hv
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span
            ⟨0, ∅, by simp, Finset.empty_subset _, by rw [W_zero, hprodQ_empty, mul_one]⟩)
        star_mem' := fun {u} hu ↦ by
          change u ∈ Submodule.span ℂ genSet at hu
          induction hu using Submodule.span_induction with
          | mem _ h1 =>
            rcases h1 with ⟨p, T, hp, hT, rfl⟩
            rw [star_mul, (hprodQ_sa T hT).star_eq, (isSelfAdjoint_W p).star_eq,
              ← hprodQ_comm_BF (W_mem_BF hp) T]
            exact Submodule.subset_span ⟨p, T, hp, hT, rfl⟩
          | zero => simp
          | add _ _ _ _ a₁ a₂ => simp only [star_add]; exact Submodule.add_mem _ a₁ a₂
          | smul c _ _ a₁ => simp only [star_smul]; exact Submodule.smul_mem _ _ a₁ }
    have hE_big_fin : Module.Finite ℂ E_big := Module.Finite.span_of_finite ℂ hgen_fin
    have hE_big_closed : IsClosed (E_big : Set (H →L[ℂ] H)) := by
      have : Module.Finite ℂ E_big.toSubalgebra.toSubmodule := hE_big_fin
      exact Submodule.isClosed_of_finiteDimensional E_big.toSubalgebra.toSubmodule
    have hBF_le_E : BF F ≤ E_big := by
      intro b hb
      change b ∈ Submodule.span ℂ _ at hb
      induction hb using Submodule.span_induction with
      | mem _ hu =>
        rcases hu with ⟨p, hp, rfl⟩
        exact Submodule.subset_span ⟨p, ∅, hp, Finset.empty_subset _, by rw [hprodQ_empty, mul_one]⟩
      | zero => exact zero_mem E_big
      | add _ _ _ _ a₁ a₂ => exact E_big.add_mem a₁ a₂
      | smul c _ _ a₁ => exact E_big.smul_mem a₁ c
    have hX_sub_E : (X : Set (H →L[ℂ] H)) ⊆ (E_big : Set (H →L[ℂ] H)) := by
      intro r hr
      have hval := hl_sum ⟨r, hr⟩
      dsimp only at hval
      rw [hval]
      refine list_sum_mem fun z hz ↦ ?_
      rw [List.mem_map] at hz
      obtain ⟨p, hpl, rfl⟩ := hz
      have hp1 : p.1 ∈ E_big := hBF_le_E (hl_mem ⟨r, hr⟩ p hpl).1
      have hp2_Q : p.2 ∈ QFin := by
        rw [List.mem_toFinset, List.mem_flatMap]
        exact ⟨⟨r, hr⟩, by simp, List.mem_map.mpr ⟨p, hpl, rfl⟩⟩
      have hp2 : p.2 ∈ E_big := Submodule.subset_span
        ⟨0, {p.2}, by simp, Finset.singleton_subset_iff.mpr hp2_Q, by rw [W_zero, one_mul, hprodQ_sing hp2_Q]⟩
      exact E_big.mul_mem hp1 hp2
    have hmk_le_E : ∀ a ∈ mkSub F₀ X, a.1 ∈ E_big := by
      have hcl : IsClosed ((A g).subtype ⁻¹' (E_big : Set (H →L[ℂ] H))) :=
        hE_big_closed.preimage continuous_subtype_val
      have hadj : StarAlgebra.adjoin ℂ ((A g).subtype ⁻¹'
          ((BF F₀ : Set (H →L[ℂ] H)) ∪ (X : Set (H →L[ℂ] H)))) ≤
          E_big.comap (A g).subtype := by
        refine StarAlgebra.adjoin_le fun a ha ↦ ?_
        rcases ha with haB | haX
        · exact hBF_le_E (BF_mono hF₀_sub haB)
        · exact hX_sub_E haX
      exact closure_minimal hadj hcl
    let ι : mkSub F₀ X →ₗ[ℂ] E_big :=
      { toFun := fun a ↦ ⟨a.1.1, hmk_le_E a.1 a.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : E_big ↦ z.1) h))
    exact Module.Finite.of_injective ι hinj
  · -- Directedness of `ℱ`.
    rintro _ ⟨F₁, X₁, hX₁, rfl⟩ _ ⟨F₂, X₂, hX₂, rfl⟩
    refine ⟨mkSub (F₁ ∪ F₂) (X₁ ∪ X₂),
      ⟨F₁ ∪ F₂, X₁ ∪ X₂, fun r hr ↦ by
        rcases Finset.mem_union.mp hr with h1 | h2
        · exact hX₁ r h1
        · exact hX₂ r h2, rfl⟩,
      hmk_mono Finset.subset_union_left Finset.subset_union_left,
      hmk_mono Finset.subset_union_right Finset.subset_union_right⟩
  · -- Density of `⋃ E ∈ ℱ, E` in `A g`.
    apply Set.Subset.antisymm (Set.subset_univ _)
    let U : StarSubalgebra ℂ (A g) :=
      (StarAlgebra.adjoin ℂ (⋃ E ∈ ℱ, (E : Set (A g)))).topologicalClosure
    have hU_eq : closure (⋃ E ∈ ℱ, (E : Set (A g))) = (U : Set (A g)) := by
      have hdir : DirectedOn (· ≤ ·) ℱ := by
        rintro _ ⟨F₁, X₁, hX₁, rfl⟩ _ ⟨F₂, X₂, hX₂, rfl⟩
        exact ⟨mkSub (F₁ ∪ F₂) (X₁ ∪ X₂),
          ⟨F₁ ∪ F₂, X₁ ∪ X₂, fun r hr ↦ (Finset.mem_union.mp hr).elim (hX₁ r) (hX₂ r), rfl⟩,
          hmk_mono Finset.subset_union_left Finset.subset_union_left,
          hmk_mono Finset.subset_union_right Finset.subset_union_right⟩
      let V : StarSubalgebra ℂ (A g) :=
        { carrier := ⋃ E ∈ ℱ, (E : Set (A g))
          one_mem' := Set.mem_biUnion (⟨∅, ∅, by simp, rfl⟩ : mkSub ∅ ∅ ∈ ℱ) (one_mem _)
          zero_mem' := Set.mem_biUnion (⟨∅, ∅, by simp, rfl⟩ : mkSub ∅ ∅ ∈ ℱ) (zero_mem _)
          add_mem' := fun {x y} hx hy ↦ by
            obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨E₂, hE₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
            obtain ⟨E₃, hE₃, h13, h23⟩ := hdir E₁ hE₁ E₂ hE₂
            exact Set.mem_biUnion hE₃ (E₃.add_mem (h13 hx₁) (h23 hy₂))
          mul_mem' := fun {x y} hx hy ↦ by
            obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨E₂, hE₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
            obtain ⟨E₃, hE₃, h13, h23⟩ := hdir E₁ hE₁ E₂ hE₂
            exact Set.mem_biUnion hE₃ (E₃.mul_mem (h13 hx₁) (h23 hy₂))
          algebraMap_mem' := fun c ↦
            Set.mem_biUnion (⟨∅, ∅, by simp, rfl⟩ : mkSub ∅ ∅ ∈ ℱ) (algebraMap_mem _ c)
          star_mem' := fun {x} hx ↦ by
            obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_biUnion hE₁ (E₁.star_mem' hx₁) }
      have hV : StarAlgebra.adjoin ℂ (⋃ E ∈ ℱ, (E : Set (A g))) = V :=
        le_antisymm (StarAlgebra.adjoin_le fun _ h ↦ h) (fun _ h ↦ StarAlgebra.subset_adjoin ℂ _ h)
      rw [show (U : Set (A g)) = closure (StarAlgebra.adjoin ℂ (⋃ E ∈ ℱ, (E : Set (A g))) : Set (A g)) from
        StarSubalgebra.topologicalClosure_coe _, hV]
      rfl
    rw [hU_eq]
    have hcl_img : IsClosed ((A g).subtype '' (U : Set (A g))) := by
      have : IsClosed (U : Set (A g)) := StarSubalgebra.isClosed_topologicalClosure _
      exact (Topology.IsClosedEmbedding.subtypeVal (isClosed_A g)).isClosed_iff_image_isClosed.mp this
    let U_amb : StarSubalgebra ℂ (H →L[ℂ] H) :=
      { carrier := (A g).subtype '' (U : Set (A g))
        one_mem' := ⟨1, one_mem U, rfl⟩
        zero_mem' := ⟨0, zero_mem U, rfl⟩
        add_mem' := fun {x y} ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦ ⟨a + b, U.add_mem ha hb, by rw [← hax, ← hby]; rfl⟩
        mul_mem' := fun {x y} ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ ↦ ⟨a * b, U.mul_mem ha hb, by rw [← hax, ← hby]; rfl⟩
        algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ (A g) c, U.algebraMap_mem' c, rfl⟩
        star_mem' := fun {x} ⟨a, ha, hax⟩ ↦ ⟨star a, U.star_mem' ha, by rw [← hax]; rfl⟩ }
    have hA_sub_U : (A g : Set (H →L[ℂ] H)) ⊆ (U_amb : Set (H →L[ℂ] H)) := by
      refine closure_minimal (StarAlgebra.adjoin_le ?_) hcl_img
      rintro x (hxB | hxD)
      · rw [B_eq_closure_iUnion_BF] at hxB
        refine closure_minimal (Set.iUnion_subset fun F b hb ↦ ?_) hcl_img hxB
        refine ⟨⟨b, B_le_A g (BF_le_B F hb)⟩, StarSubalgebra.le_topologicalClosure _
          (StarAlgebra.subset_adjoin ℂ _ (Set.mem_biUnion ⟨F, ∅, by simp, rfl⟩
            (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inl hb))))), rfl⟩
      · rcases Set.mem_iUnion.mp hxD with ⟨S, hxS⟩
        have hsp : x ∈ closure (Submodule.span ℂ
            {p : H →L[ℂ] H | IsProj p ∧ p ∈ Set.centralizer (Set.centralizer (DGen g S))} : Set (H →L[ℂ] H)) :=
          mem_closure_span_proj (M₀ := Set.centralizer (DGen g S))
            (fun a ha d hd ↦ by
              have := congrArg star (ha (star d) (DGen_star_closed g S d hd))
              simpa [star_mul] using this.symm)
            hxS
        have hproj_sub : Submodule.span ℂ
            {p : H →L[ℂ] H | IsProj p ∧ p ∈ Set.centralizer (Set.centralizer (DGen g S))} ≤
            U_amb.toSubmodule := by
          refine Submodule.span_le.mpr fun r ⟨hrp, hrD⟩ ↦ ?_
          refine ⟨⟨r, DAlg_le_A g S hrD⟩, StarSubalgebra.le_topologicalClosure _
            (StarAlgebra.subset_adjoin ℂ _ (Set.mem_biUnion
              ⟨∅, {r}, fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact ⟨hrp, S, hrD⟩, rfl⟩
              (StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _
                (Or.inr (Finset.mem_singleton_self r)))))), rfl⟩
        exact closure_minimal hproj_sub hcl_img hsp
    intro a _
    obtain ⟨b, hb, hba⟩ := hA_sub_U a.2
    have : b = a := Subtype.ext hba
    rwa [← this]
