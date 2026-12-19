module

public import FacPrim.Restriction

@[expose] public section

open Filter Topology
open scoped Classical ComplexOrder InnerProductSpace

namespace FacPrim

section ConditionC2AndNonprimitivity

/-- **Condition (C2).** For every uncountable set of Pauli words, there is an `S ∈ 𝒮` such that
`D_S` contains infinitely many of them. -/
def CondC2 (g : Labeling) : Prop :=
  ∀ P : Set Word, ¬ P.Countable → ∃ S : OmegaSet, {p ∈ P | W p ∈ DAlg g S}.Infinite

private lemma norm_W_le_one (p : Word) : ‖W p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 : ⟪W p x, W p x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← (isSelfAdjoint_inner_left_eq_right (isSelfAdjoint_W p) (W p x) x),
      show W p (W p x) = (W p * W p) x from rfl, W_mul_self, one_apply_eq_self]
  have hre := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
  exact_mod_cast hre.le

private lemma finite_words_subset (F : Finset Idx) :
    ({p : Word | p.support ⊆ F}).Finite := by
  have : Finite {p : Word // p.support ⊆ F} := by
    refine Finite.of_injective (fun p : {p : Word // p.support ⊆ F} ↦ fun α : F ↦ p.1 α.1) ?_
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    apply Subtype.ext; ext α
    by_cases hα : α ∈ F
    · exact congrFun heq ⟨α, hα⟩
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hα (hp₁ h),
          Finsupp.notMem_support_iff.mp fun h ↦ hα (hp₂ h)]
  exact Set.finite_coe_iff.mp this

private lemma tendsto_W_wot_zero {p : ℕ → Word} (hp : Function.Injective p) :
    Tendsto (fun k : ℕ ↦ W (p k)) atTop (@nhds (H →L[ℂ] H) (wotTopology H) 0) := by
  let _ : TopologicalSpace (H →L[ℂ] H) := wotTopology H
  rw [show wotTopology H = TopologicalSpace.induced
    (fun (T : H →L[ℂ] H) (uv : H × H) ↦ ⟪uv.1, T uv.2⟫_ℂ) Pi.topologicalSpace from rfl,
    nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rintro ⟨ξ, η⟩
  change Tendsto (fun k : ℕ ↦ ⟪ξ, W (p k) η⟫_ℂ) atTop (nhds ⟪ξ, (0 : H →L[ℂ] H) η⟫_ℂ)
  simp only [zero_apply, inner_zero_right]
  have hbasis : ∀ r q : Word,
      Tendsto (fun k : ℕ ↦ ⟪basisVec r, W (p k) (basisVec q)⟫_ℂ) atTop (nhds 0) := by
    intro r q
    let F : Finset Idx := q.support ∪ r.support
    have hfin : ({k : ℕ | (p k).support ⊆ F}).Finite :=
      (finite_words_subset F).preimage hp.injOn
    refine tendsto_atTop_of_eventually_const (i₀ := hfin.toFinset.sup id + 1) fun k hk ↦ ?_
    have hnot : ¬ (p k).support ⊆ F := fun hsub ↦ by
      have hm : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hsub
      have := Finset.le_sup (f := id) hm
      dsimp at this
      omega
    obtain ⟨α, hαp, hαF⟩ := Finset.not_subset.mp hnot
    have hαq : q α = .I := by
      have h : α ∉ q.support := fun h' ↦ hαF (Finset.mem_union_left _ h')
      simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp h
    have hαr : r α = .I := by
      have h : α ∉ r.support := fun h' ↦ hαF (Finset.mem_union_right _ h')
      simpa [pauli_zero_eq_I] using Finsupp.notMem_support_iff.mp h
    have hne : wordMul r (wordMul (p k) q) ≠ 0 := by
      intro h0
      have := congrArg (fun w : Word ↦ w α) h0
      rw [wordMul_apply, wordMul_apply, hαr, hαq, pauliMul_I_left, pauliMul_I_right,
        Finsupp.coe_zero, Pi.zero_apply, pauli_zero_eq_I] at this
      exact (Finsupp.mem_support_iff.mp hαp) (by rw [← pauli_I_eq_zero]; exact this)
    rw [← W_apply_Ω r, ← W_apply_Ω q,
      isSelfAdjoint_inner_left_eq_right (isSelfAdjoint_W r) Ω (W (p k) (W q Ω))]
    change τ (W r * (W (p k) * W q)) = 0
    rw [W_mul, mul_smul_comm, W_mul, smul_smul, τ_smul, τ_W, ite_eq_right hne, mul_zero]
  have hspan : ∀ ξ' ∈ Submodule.span ℂ (Set.range basisVec),
      ∀ η' ∈ Submodule.span ℂ (Set.range basisVec),
        Tendsto (fun k : ℕ ↦ ⟪ξ', W (p k) η'⟫_ℂ) atTop (nhds 0) := by
    intro ξ' hξ'
    induction hξ' using Submodule.span_induction with
    | mem _ h1 =>
      rcases h1 with ⟨r, rfl⟩
      intro η' hη'
      induction hη' using Submodule.span_induction with
      | mem _ h2 => rcases h2 with ⟨q, rfl⟩; exact hbasis r q
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => simpa [map_add, inner_add_right] using ih₁.add ih₂
      | smul c _ _ ih₁ => simpa [map_smul, inner_smul_right] using ih₁.const_mul c
    | zero => intro _ _; simp
    | add _ _ _ _ ih₁ ih₂ => intro η' hη'; simpa [inner_add_left] using (ih₁ η' hη').add (ih₂ η' hη')
    | smul c _ _ ih₁ => intro η' hη'; simpa [inner_smul_left] using (ih₁ η' hη').const_mul (starRingEnd ℂ c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hCξ : 0 < ‖ξ‖ + 1 := by positivity
  have hξ_cl : ξ ∈ (Submodule.span ℂ (Set.range basisVec)).topologicalClosure := by
    rw [span_basisVec_dense]; trivial
  obtain ⟨ξ', hξ', hξd⟩ := Metric.mem_closure_iff.mp hξ_cl
    (ε / (3 * (‖η‖ + 1))) (by positivity)
  have hCη : 0 < ‖η‖ + 1 := by positivity
  have hCξ' : 0 < ‖ξ'‖ + 1 := by positivity
  have hη_cl : η ∈ (Submodule.span ℂ (Set.range basisVec)).topologicalClosure := by
    rw [span_basisVec_dense]; trivial
  obtain ⟨η', hη', hηd⟩ := Metric.mem_closure_iff.mp hη_cl
    (ε / (3 * (‖ξ'‖ + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan ξ' hξ' η' hη') (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have h1 : ‖⟪ξ - ξ', W (p k) η⟫_ℂ‖ < ε / 3 := by
    calc ‖⟪ξ - ξ', W (p k) η⟫_ℂ‖
      ≤ ‖ξ - ξ'‖ * ‖W (p k) η‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ - ξ'‖ * (‖W (p k)‖ * ‖η‖) := by gcongr; exact (W (p k)).le_opNorm η
      _ ≤ ‖ξ - ξ'‖ * (1 * ‖η‖) := by gcongr; exact norm_W_le_one (p k)
      _ ≤ ‖ξ - ξ'‖ * (‖η‖ + 1) := by linarith [norm_nonneg (ξ - ξ')]
      _ < (ε / (3 * (‖η‖ + 1))) * (‖η‖ + 1) := by
          gcongr; simpa [dist_eq_norm] using hξd
      _ = ε / 3 := by field_simp [hCη.ne']
  have h2 : ‖⟪ξ', W (p k) (η - η')⟫_ℂ‖ < ε / 3 := by
    calc ‖⟪ξ', W (p k) (η - η')⟫_ℂ‖
      ≤ ‖ξ'‖ * ‖W (p k) (η - η')‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ'‖ * (‖W (p k)‖ * ‖η - η'‖) := by gcongr; exact (W (p k)).le_opNorm _
      _ ≤ ‖ξ'‖ * (1 * ‖η - η'‖) := by gcongr; exact norm_W_le_one (p k)
      _ ≤ (‖ξ'‖ + 1) * ‖η - η'‖ := by linarith [norm_nonneg (η - η')]
      _ < (‖ξ'‖ + 1) * (ε / (3 * (‖ξ'‖ + 1))) := by
          gcongr; simpa [dist_eq_norm] using hηd
      _ = ε / 3 := by field_simp [hCξ'.ne']
  have h3 : ‖⟪ξ', W (p k) η'⟫_ℂ‖ < ε / 3 := by simpa [dist_zero_right] using hN k hk
  have hsplit : ⟪ξ, W (p k) η⟫_ℂ =
      ⟪ξ - ξ', W (p k) η⟫_ℂ + ⟪ξ', W (p k) (η - η')⟫_ℂ + ⟪ξ', W (p k) η'⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [hsplit]
  calc ‖⟪ξ - ξ', W (p k) η⟫_ℂ + ⟪ξ', W (p k) (η - η')⟫_ℂ + ⟪ξ', W (p k) η'⟫_ℂ‖
    ≤ ‖⟪ξ - ξ', W (p k) η⟫_ℂ + ⟪ξ', W (p k) (η - η')⟫_ℂ‖ + ‖⟪ξ', W (p k) η'⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖⟪ξ - ξ', W (p k) η⟫_ℂ‖ + ‖⟪ξ', W (p k) (η - η')⟫_ℂ‖ + ‖⟪ξ', W (p k) η'⟫_ℂ‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Lemma 7** (`lem:support`). Under (C2), every continuous linear functional `φ` on `A` whose
restriction to the unit ball of each `D_S` is WOT-continuous vanishes on all but countably many
Pauli words. -/
theorem lemma_support (g : Labeling) (hC2 : CondC2 g) (φ : A g →L[ℂ] ℂ)
    (hφ_wot : ∀ S : OmegaSet,
      @ContinuousOn (H →L[ℂ] H) ℂ (wotTopology H) inferInstance
        (fun x ↦ if hx : x ∈ A g then φ ⟨x, hx⟩ else 0)
        {x : H →L[ℂ] H | x ∈ DAlg g S ∧ ‖x‖ ≤ 1}) :
    {p : Word | φ ⟨W p, W_mem_A g p⟩ ≠ 0}.Countable := by
  by_contra hunc
  have hcover : {p : Word | φ ⟨W p, W_mem_A g p⟩ ≠ 0} ⊆
      ⋃ n : ℕ, {p : Word | 1 / ((n : ℝ) + 1) ≤ ‖φ ⟨W p, W_mem_A g p⟩‖} := by
    intro p hp
    have hpos : 0 < ‖φ ⟨W p, W_mem_A g p⟩‖ := norm_pos_iff.mpr hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have hex_n : ∃ n : ℕ, ¬ ({p : Word | 1 / ((n : ℝ) + 1) ≤ ‖φ ⟨W p, W_mem_A g p⟩‖}).Countable := by
    by_contra hall; push Not at hall
    exact hunc ((Set.countable_iUnion hall).mono hcover)
  obtain ⟨n, hP_unc⟩ := hex_n
  obtain ⟨S, hinf⟩ := hC2 {p : Word | 1 / ((n : ℝ) + 1) ≤ ‖φ ⟨W p, W_mem_A g p⟩‖} hP_unc
  let f : ℕ ↪ {p : Word // p ∈ {p : Word | 1 / ((n : ℝ) + 1) ≤ ‖φ ⟨W p, W_mem_A g p⟩‖} ∧ W p ∈ DAlg g S} :=
    have : Infinite {p : Word // p ∈ {p : Word | 1 / ((n : ℝ) + 1) ≤ ‖φ ⟨W p, W_mem_A g p⟩‖} ∧ W p ∈ DAlg g S} :=
      hinf.to_subtype
    Infinite.natEmbedding _
  let p : ℕ → Word := fun k ↦ (f k).1
  have hp_inj : Function.Injective p := fun i j hij ↦ f.injective (Subtype.ext hij)
  have hp_D : ∀ k : ℕ, W (p k) ∈ DAlg g S := fun k ↦ (f k).2.2
  have hp_ge : ∀ k : ℕ, 1 / ((n : ℝ) + 1) ≤ ‖φ ⟨W (p k), W_mem_A g (p k)⟩‖ := fun k ↦ (f k).2.1
  let _ : TopologicalSpace (H →L[ℂ] H) := wotTopology H
  have hW_tend : Tendsto (fun k : ℕ ↦ W (p k)) atTop (nhds 0) := tendsto_W_wot_zero hp_inj
  have hW_mem : ∀ k : ℕ, W (p k) ∈ {x : H →L[ℂ] H | x ∈ DAlg g S ∧ ‖x‖ ≤ 1} :=
    fun k ↦ ⟨hp_D k, norm_W_le_one (p k)⟩
  have h0_mem : (0 : H →L[ℂ] H) ∈ {x : H →L[ℂ] H | x ∈ DAlg g S ∧ ‖x‖ ≤ 1} :=
    ⟨zero_mem _, by simp⟩
  have hW_nhds : Tendsto (fun k : ℕ ↦ W (p k)) atTop
      (nhdsWithin 0 {x : H →L[ℂ] H | x ∈ DAlg g S ∧ ‖x‖ ≤ 1}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hW_tend (Eventually.of_forall hW_mem)
  have hφ_t : Tendsto (fun k : ℕ ↦ φ ⟨W (p k), W_mem_A g (p k)⟩) atTop (nhds 0) := by
    have h := (hφ_wot S).continuousWithinAt h0_mem |>.tendsto.comp hW_nhds
    have hval0 : (if hx : (0 : H →L[ℂ] H) ∈ A g then φ ⟨0, hx⟩ else 0) = 0 := by
      rw [dite_eq_left (zero_mem _), show (⟨0, zero_mem _⟩ : A g) = 0 from rfl, map_zero]
    rw [hval0] at h
    exact h.congr fun k ↦ dite_eq_left (W_mem_A g (p k))
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨k, hk⟩ := (hφ_t.norm.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / ((n : ℝ) + 1) by simpa only [norm_zero] using hpos))).exists
  linarith [hp_ge k]

/-- **Lemma 8** (`lem:no-irred`). Under (C1) and (C2), every unital irreducible representation
of `A` has nonzero kernel. -/
theorem lemma_no_irred.{v} (g : Labeling) (hC1 : CondC1 g) (hC2 : CondC2 g)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A g →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : IsIrreducible π) :
    ¬ Function.Injective π := by
  intro hinj
  -- By Lemma 6, `π(B)'' = B(K)`. We will contradict this equality by finding two
  -- orthogonal unit vectors that induce the same state on `π(B)`.
  obtain ⟨hbicomm, _⟩ := lemma_restriction g hC1 π hπ hinj
  let πB : B →⋆ₐ[ℂ] (K →L[ℂ] K) := π.comp (StarSubalgebra.inclusion (B_le_A g))
  have : Nontrivial K := hπ.1
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : K)
  let ξ : K := ((‖ξ₀‖⁻¹ : ℝ) : ℂ) • ξ₀
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀)]
  let φ : A g →L[ℂ] ℂ :=
    ({ toFun := fun a ↦ ⟪ξ, π a ξ⟫_ℂ
       map_add' := fun a b ↦ by simp [map_add, inner_add_right]
       map_smul' := fun c a ↦ by simp [map_smul, inner_smul_right] } : A g →ₗ[ℂ] ℂ).mkContinuous 1
      fun a ↦ by
        rw [one_mul]
        calc ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π a ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ‖ * (‖π a‖ * ‖ξ‖) := by gcongr; exact (π a).le_opNorm ξ
          _ = ‖π a‖ := by rw [hξ_norm]; ring
          _ ≤ ‖a‖ := starAlgHom_norm_le π a
  have hφ_wot : ∀ S : OmegaSet,
      @ContinuousOn (H →L[ℂ] H) ℂ (wotTopology H) inferInstance
        (fun x ↦ if hx : x ∈ A g then φ ⟨x, hx⟩ else 0)
        {x : H →L[ℂ] H | x ∈ DAlg g S ∧ ‖x‖ ≤ 1} := by
    intro S
    have hcont := lemma_normal g hC1 π hπ hinj S
    have heval : @Continuous (K →L[ℂ] K) ℂ (wotTopology K) inferInstance
        (fun T : K →L[ℂ] K ↦ ⟪ξ, T ξ⟫_ℂ) :=
      @Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
        (@continuous_apply (K × K) (fun _ ↦ ℂ) _ (ξ, ξ))
        (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv ↦ ⟪uv.1, T uv.2⟫_ℂ)
          Pi.topologicalSpace)
    let _ : TopologicalSpace (H →L[ℂ] H) := wotTopology H
    let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
    refine (heval.comp_continuousOn hcont).congr fun x _ ↦ ?_
    dsimp only [Function.comp_def]
    split_ifs <;> simp [φ]
  have hP_count : {p : Word | φ ⟨W p, W_mem_A g p⟩ ≠ 0}.Countable :=
    lemma_support g hC2 φ hφ_wot
  have hU_count : (⋃ p ∈ {p : Word | φ ⟨W p, W_mem_A g p⟩ ≠ 0}, (p.support : Set Idx)).Countable :=
    hP_count.biUnion fun p _ ↦ p.support.countable_toSet
  have hex_α : ∃ α : Idx, α ∉ ⋃ p ∈ {p : Word | φ ⟨W p, W_mem_A g p⟩ ≠ 0}, (p.support : Set Idx) := by
    by_contra hall; push Not at hall
    exact not_countable_idx (Set.countable_univ_iff.mp
      (hU_count.mono fun α _ ↦ hall α))
  obtain ⟨α, hα⟩ := hex_α
  have hφ_van : ∀ p : Word, α ∈ p.support → φ ⟨W p, W_mem_A g p⟩ = 0 := fun p hαp ↦ by
    by_contra hne
    exact hα (Set.mem_biUnion hne hαp)
  let v : H →L[ℂ] H := σ 0 α
  have hv_mem : v ∈ A g := σ_mem_A g 0 α
  let η : K := π ⟨v, hv_mem⟩ ξ
  have hη_norm : ‖η‖ = 1 := by
    have h1 : ⟪η, η⟫_ℂ = 1 := by
      calc ⟪π ⟨v, hv_mem⟩ ξ, π ⟨v, hv_mem⟩ ξ⟫_ℂ
        = ⟪ξ, (star (π ⟨v, hv_mem⟩) * π ⟨v, hv_mem⟩) ξ⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint]
            exact (ContinuousLinearMap.adjoint_inner_right (π ⟨v, hv_mem⟩) ξ _).symm
        _ = ⟪ξ, π ⟨star v * v, (A g).mul_mem ((A g).star_mem' hv_mem) hv_mem⟩ ξ⟫_ℂ := by
            rw [← map_star, ← map_mul]; rfl
        _ = ⟪ξ, ξ⟫_ℂ := by
            have hvv : (⟨star v * v, (A g).mul_mem ((A g).star_mem' hv_mem) hv_mem⟩ : A g) = 1 :=
              Subtype.ext (show star v * v = 1 by rw [(isSelfAdjoint_σ 0 α).star_eq, σ_mul_self])
            rw [hvv, map_one, one_apply_eq_self]
        _ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ_norm]; norm_num
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    have hsq : ‖η‖ ^ 2 = 1 := by exact_mod_cast hre
    nlinarith [norm_nonneg η]
  have hξ_orth_η : ⟪ξ, η⟫_ℂ = 0 := by
    change φ ⟨W (Finsupp.single α (spinToPauli 0)), W_mem_A g _⟩ = 0
    refine hφ_van _ ?_
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same, ← pauli_I_eq_zero]
    exact spinToPauli_ne_I 0
  have hstate_W : ∀ p : Word, ⟪η, π ⟨W p, W_mem_A g p⟩ η⟫_ℂ = ⟪ξ, π ⟨W p, W_mem_A g p⟩ ξ⟫_ℂ := by
    intro p
    have hlhs : ⟪η, π ⟨W p, W_mem_A g p⟩ η⟫_ℂ = φ ⟨v * W p * v,
        (A g).mul_mem ((A g).mul_mem hv_mem (W_mem_A g p)) hv_mem⟩ := by
      calc ⟪π ⟨v, hv_mem⟩ ξ, π ⟨W p, W_mem_A g p⟩ (π ⟨v, hv_mem⟩ ξ)⟫_ℂ
        = ⟪ξ, ContinuousLinearMap.adjoint (π ⟨v, hv_mem⟩)
            (π ⟨W p, W_mem_A g p⟩ (π ⟨v, hv_mem⟩ ξ))⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right (π ⟨v, hv_mem⟩) ξ _).symm
        _ = ⟪ξ, (star (π ⟨v, hv_mem⟩) * π ⟨W p, W_mem_A g p⟩ * π ⟨v, hv_mem⟩) ξ⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint]; rfl
        _ = ⟪ξ, π (star ⟨v, hv_mem⟩ * ⟨W p, W_mem_A g p⟩ * ⟨v, hv_mem⟩) ξ⟫_ℂ := by
            rw [← map_star, ← map_mul, ← map_mul]
        _ = φ ⟨v * W p * v, (A g).mul_mem ((A g).mul_mem hv_mem (W_mem_A g p)) hv_mem⟩ := by
            rw [show star (⟨v, hv_mem⟩ : A g) = ⟨v, hv_mem⟩ from
              Subtype.ext (isSelfAdjoint_σ 0 α).star_eq]
            rfl
    rw [hlhs]
    by_cases hαp : α ∈ p.support
    · have h0 : φ ⟨W p, W_mem_A g p⟩ = 0 := hφ_van p hαp
      have hconj : v * W p * v = wordConjSign (Finsupp.single α (spinToPauli 0)) p • W p :=
        W_conj _ p
      have heq_sub : (⟨v * W p * v, (A g).mul_mem ((A g).mul_mem hv_mem (W_mem_A g p)) hv_mem⟩ : A g) =
          wordConjSign (Finsupp.single α (spinToPauli 0)) p • ⟨W p, W_mem_A g p⟩ := Subtype.ext hconj
      rw [heq_sub, map_smul, smul_eq_mul, h0, mul_zero]; exact h0.symm
    · have hdisj : Disjoint (Finsupp.single α (spinToPauli 0)).support p.support := by
        rw [Finset.disjoint_left]
        intro β h1 h2
        have : β = α := by simpa using Finsupp.support_single_subset h1
        exact hαp (this ▸ h2)
      have hcomm : v * W p = W p * v := W_comm_of_disjoint hdisj
      have hconj : v * W p * v = W p := by rw [hcomm, mul_assoc, σ_mul_self, mul_one]
      exact congrArg φ (Subtype.ext hconj)
  have hstate_B : ∀ b : B, ⟪η, πB b η⟫_ℂ = ⟪ξ, πB b ξ⟫_ℂ := by
    let ψ : B →L[ℂ] ℂ :=
      ({ toFun := fun b ↦ ⟪η, πB b η⟫_ℂ - ⟪ξ, πB b ξ⟫_ℂ
         map_add' := fun b₁ b₂ ↦ by simp [map_add, inner_add_right]; ring
         map_smul' := fun c b ↦ by simp [map_smul, inner_smul_right]; ring } : B →ₗ[ℂ] ℂ).mkContinuous 2
        fun b ↦ by
          calc ‖⟪η, πB b η⟫_ℂ - ⟪ξ, πB b ξ⟫_ℂ‖
            ≤ ‖⟪η, πB b η⟫_ℂ‖ + ‖⟪ξ, πB b ξ⟫_ℂ‖ := norm_sub_le _ _
            _ ≤ ‖η‖ * ‖πB b η‖ + ‖ξ‖ * ‖πB b ξ‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
            _ ≤ ‖η‖ * (‖πB b‖ * ‖η‖) + ‖ξ‖ * (‖πB b‖ * ‖ξ‖) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left ((πB b).le_opNorm η) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left ((πB b).le_opNorm ξ) (norm_nonneg _))
            _ = 2 * ‖πB b‖ := by rw [hη_norm, hξ_norm]; ring
            _ ≤ 2 * ‖b‖ := by gcongr; exact starAlgHom_norm_le πB b
    intro b
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
    have hb_cl : b.1 ∈ closure (Submodule.span ℂ (Set.range W) : Set (H →L[ℂ] H)) := by
      rw [← B_eq_closure_span_W]; exact b.2
    have hzero_sp : ∀ x ∈ Submodule.span ℂ (Set.range W), ∃ hx : x ∈ B, ψ ⟨x, hx⟩ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hw =>
        rcases hw with ⟨p, rfl⟩
        exact ⟨W_mem_B p, sub_eq_zero.mpr (hstate_W p)⟩
      | zero => exact ⟨zero_mem B, map_zero ψ⟩
      | add _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨h₁, hz₁⟩; rcases ih₂ with ⟨h₂, hz₂⟩
        exact ⟨B.add_mem h₁ h₂, by
          change ψ (⟨_, h₁⟩ + ⟨_, h₂⟩) = 0; rw [map_add, hz₁, hz₂, add_zero]⟩
      | smul c _ _ ih₁ =>
        rcases ih₁ with ⟨h₁, hz₁⟩
        exact ⟨B.smul_mem h₁ c, by
          change ψ (c • ⟨_, h₁⟩) = 0; rw [map_smul, hz₁, smul_zero]⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨x, hx_sp, hx_dist⟩ := Metric.mem_closure_iff.mp hb_cl (ε / 2) (half_pos hε)
    obtain ⟨hxB, hψx⟩ := hzero_sp x hx_sp
    calc ‖ψ b‖ = ‖ψ (b - ⟨x, hxB⟩)‖ := by rw [map_sub, hψx, sub_zero]
      _ ≤ 2 * ‖b - ⟨x, hxB⟩‖ := by
          have := ψ.le_opNorm (b - ⟨x, hxB⟩)
          calc ‖ψ (b - ⟨x, hxB⟩)‖ ≤ ‖ψ‖ * ‖b - ⟨x, hxB⟩‖ := this
            _ ≤ 2 * ‖b - ⟨x, hxB⟩‖ := by
                gcongr; exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
      _ ≤ 2 * (ε / 2) := by
          have : ‖b - ⟨x, hxB⟩‖ < ε / 2 := by simpa [dist_eq_norm] using hx_dist
          linarith
      _ = ε := by ring
  -- Approximate the projection onto `ℂ ∙ ξ` simultaneously on `ξ` and `η`.
  let L : Submodule ℂ K := Submodule.span ℂ {ξ}
  have : CompleteSpace L := (Submodule.isClosed_of_finiteDimensional L).completeSpace_coe
  let P : K →L[ℂ] K := L.starProjection
  have hPξ : P ξ = ξ := Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton ξ))
  have hPη : P η = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff L).mpr ?_
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, hξ_orth_η, mul_zero]
  let S_alg : StarSubalgebra ℂ (K →L[ℂ] K) := πB.range
  have hP_bicomm : P ∈ Set.centralizer (Set.centralizer (S_alg : Set (K →L[ℂ] K))) := by
    change P ∈ Set.centralizer (Set.centralizer (Set.range πB))
    rw [hbicomm]; trivial
  obtain ⟨s, hs_mem, hs_approx⟩ := vonNeumann_bicommutant_sot S_alg hP_bicomm 2 ![ξ, η] (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨b, rfl⟩ := hs_mem
  have hξ_d : ‖ξ - πB b ξ‖ < 1 / 3 := by simpa [hPξ] using hs_approx 0
  have hη_d : ‖πB b η‖ < 1 / 3 := by simpa [hPη, norm_neg] using hs_approx 1
  have h1 : ‖1 - ⟪ξ, πB b ξ⟫_ℂ‖ < 1 / 3 := by
    have heq : 1 - ⟪ξ, πB b ξ⟫_ℂ = ⟪ξ, ξ - πB b ξ⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hξ_norm]; norm_num
    rw [heq]
    calc ‖⟪ξ, ξ - πB b ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖ξ - πB b ξ‖ := norm_inner_le_norm _ _
      _ = ‖ξ - πB b ξ‖ := by rw [hξ_norm, one_mul]
      _ < 1 / 3 := hξ_d
  have h2 : ‖⟪η, πB b η⟫_ℂ‖ < 1 / 3 := by
    calc ‖⟪η, πB b η⟫_ℂ‖ ≤ ‖η‖ * ‖πB b η‖ := norm_inner_le_norm _ _
      _ = ‖πB b η‖ := by rw [hη_norm, one_mul]
      _ < 1 / 3 := hη_d
  rw [hstate_B b] at h2
  have htri : (1 : ℝ) ≤ ‖1 - ⟪ξ, πB b ξ⟫_ℂ‖ + ‖⟪ξ, πB b ξ⟫_ℂ‖ := by
    have := norm_add_le (1 - ⟪ξ, πB b ξ⟫_ℂ) ⟪ξ, πB b ξ⟫_ℂ
    simpa using this
  linarith

/-- **Lemma 8, general case.** Under (C1) and (C2), every irreducible representation of `A`
has nonzero kernel, even when the representation is not assumed to be unital. -/
theorem lemma_no_irred_nonunital.{v} (g : Labeling) (hC1 : CondC1 g) (hC2 : CondC2 g)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A g →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hπ : IsIrreducibleNonunital π) :
    ¬ Function.Injective π := by
  intro hinj
  have h1_ne : π 1 ≠ 0 := by
    intro h0
    have h10 : (1 : A g) = 0 := hinj (h0.trans (map_zero π).symm)
    have h := congrArg (fun x : A g ↦ ‖x.1 Ω‖) h10
    simp [norm_Ω] at h
  obtain ⟨π', hπ'_eq, hπ'_irred⟩ := unital_of_isIrreducibleNonunital_of_ne_zero π hπ h1_ne
  exact lemma_no_irred g hC1 hC2 π' hπ'_irred fun a b hab ↦
    hinj (by simpa [hπ'_eq] using hab)

end ConditionC2AndNonprimitivity

end FacPrim
