module

public import FacPrim.Basic
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace FacPrim

section WeakOperatorTopology

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

set_option warn.classDefReducibility false in
/-- The weak operator topology on `B(K)`. The norm topology remains the default. -/
noncomputable def wotTopology (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    TopologicalSpace (K →L[ℂ] K) :=
  TopologicalSpace.induced (fun (T : K →L[ℂ] K) (uv : K × K) ↦ ⟪uv.1, T uv.2⟫_ℂ) Pi.topologicalSpace

/-- Closure of a subset of `B(K)` in the weak operator topology. -/
noncomputable def wotClosure (s : Set (K →L[ℂ] K)) : Set (K →L[ℂ] K) :=
  @closure _ (wotTopology K) s

/-- Convergence in the weak operator topology on `B(K)`. -/
def TendstoWOT {ι : Type*} (f : ι → K →L[ℂ] K) (l : Filter ι) (x : K →L[ℂ] K) : Prop :=
  @Tendsto _ _ f l (@nhds _ (wotTopology K) x)

lemma tendstoWOT_iff {ι : Type*} {f : ι → K →L[ℂ] K} {l : Filter ι} {x : K →L[ℂ] K} :
    TendstoWOT f l x ↔ ∀ u v : K, Tendsto (fun i ↦ ⟪u, f i v⟫_ℂ) l (nhds ⟪u, x v⟫_ℂ) := by
  unfold TendstoWOT wotTopology
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  simp only [Function.comp_def, Prod.forall]

lemma mem_wotClosure_iff_exists_sot {s : Set (K →L[ℂ] K)} {x : K →L[ℂ] K}
    (hs : ∀ (n : ℕ) (v : Fin n → K) {ε : ℝ}, 0 < ε →
      ∃ y ∈ s, ∀ i : Fin n, ‖x (v i) - y (v i)‖ < ε) :
    x ∈ wotClosure s := by
  unfold wotClosure wotTopology
  rw [@mem_closure_iff _ (TopologicalSpace.induced _ Pi.topologicalSpace)]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [isOpen_pi_iff] at hV
  obtain ⟨I, u, hIu, hsub⟩ := hV (fun uv : K × K ↦ ⟪uv.1, x uv.2⟫_ℂ) hxU
  have hε_ex : ∀ p : I, ∃ ε : ℝ, 0 < ε ∧ Metric.ball ⟪p.1.1, x p.1.2⟫_ℂ ε ⊆ u p.1 := by
    intro p
    exact Metric.isOpen_iff.mp (hIu p.1 p.2).1 _ (hIu p.1 p.2).2
  choose ε hε_pos hε_sub using hε_ex
  let n : ℕ := Fintype.card ↥I
  let e : Fin n ≃ ↥I := (Fintype.equivFin I).symm
  let v : Fin n → K := fun i ↦ (e i).1.2
  by_cases hn : n = 0
  · obtain ⟨y, hy, _⟩ := hs 0 Fin.elim0 one_pos
    refine ⟨y, hsub fun p hp ↦ ?_, hy⟩
    have : IsEmpty ↥I := Fintype.card_eq_zero_iff.mp hn
    exact (this.false ⟨p, hp⟩).elim
  · have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin n) := ⟨⟨0, hpos_n⟩⟩
    have hδ_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ ε (e i) / (‖(e i).1.1‖ + 1)) := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have := hε_pos (e i)
      positivity
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin n ↦ ε (e i) / (‖(e i).1.1‖ + 1))
    obtain ⟨y, hy, hy_approx⟩ := hs n v hδ_pos
    refine ⟨y, hsub fun p hp ↦ ?_, hy⟩
    let i : Fin n := e.symm ⟨p, hp⟩
    have hei : e i = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
    have hdist : ‖⟪p.1, y p.2⟫_ℂ - ⟪p.1, x p.2⟫_ℂ‖ < ε ⟨p, hp⟩ := by
      rw [← inner_sub_right]
      have h1 : ‖⟪p.1, y p.2 - x p.2⟫_ℂ‖ ≤ ‖p.1‖ * ‖y p.2 - x p.2‖ := norm_inner_le_norm _ _
      have h2 : ‖y p.2 - x p.2‖ < δ := by
        rw [norm_sub_rev]
        have := hy_approx i
        have hp2 : v i = p.2 := by dsimp [v]; rw [hei]
        rwa [hp2] at this
      have h3 : δ ≤ ε ⟨p, hp⟩ / (‖p.1‖ + 1) := by
        have hle := Finset.inf'_le (f := fun j : Fin n ↦ ε (e j) / (‖(e j).1.1‖ + 1))
          (Finset.mem_univ i)
        simpa [hei] using hle
      have h4 : ‖p.1‖ * ‖y p.2 - x p.2‖ < (‖p.1‖ + 1) * (ε ⟨p, hp⟩ / (‖p.1‖ + 1)) := by
        calc
          ‖p.1‖ * ‖y p.2 - x p.2‖ ≤ ‖p.1‖ * δ :=
            mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
          _ ≤ ‖p.1‖ * (ε ⟨p, hp⟩ / (‖p.1‖ + 1)) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ < (‖p.1‖ + 1) * (ε ⟨p, hp⟩ / (‖p.1‖ + 1)) := by
            gcongr
            · exact div_pos (hε_pos ⟨p, hp⟩) (by positivity)
            · linarith
      have h5 : (‖p.1‖ + 1) * (ε ⟨p, hp⟩ / (‖p.1‖ + 1)) = ε ⟨p, hp⟩ := by
        have hne : ‖p.1‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
      exact h1.trans_lt (h4.trans_eq h5)
    exact hε_sub ⟨p, hp⟩ (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)

lemma wotClosure_subset_closure_of_sot {s : Set (K →L[ℂ] K)} {t : Set (K →L[ℂ] K)}
    (hst : s ⊆ t) (ht : @IsClosed _ (wotTopology K) t) : wotClosure s ⊆ t := by
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  exact closure_minimal hst ht

lemma continuous_mul_left_wot [CompleteSpace K] (a : K →L[ℂ] K) :
    @Continuous (K →L[ℂ] K) (K →L[ℂ] K) (wotTopology K) (wotTopology K) (fun T ↦ a * T) := by
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  rw [show wotTopology K = TopologicalSpace.induced (fun (T : K →L[ℂ] K) (uv : K × K) ↦ ⟪uv.1, T uv.2⟫_ℂ)
    Pi.topologicalSpace from rfl, continuous_induced_rng]
  refine continuous_pi fun uv ↦ ?_
  have heq : (fun T : K →L[ℂ] K ↦ ⟪uv.1, (a * T) uv.2⟫_ℂ) =
      fun T ↦ ⟪ContinuousLinearMap.adjoint a uv.1, T uv.2⟫_ℂ := by
    ext T
    exact (ContinuousLinearMap.adjoint_inner_left a (T uv.2) uv.1).symm
  dsimp only [Function.comp_def]
  rw [heq]
  exact @Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
    (@continuous_apply (K × K) (fun _ ↦ ℂ) _ (ContinuousLinearMap.adjoint a uv.1, uv.2))
    (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace)

lemma continuous_mul_right_wot (b : K →L[ℂ] K) :
    @Continuous (K →L[ℂ] K) (K →L[ℂ] K) (wotTopology K) (wotTopology K) (fun T ↦ T * b) := by
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  rw [show wotTopology K = TopologicalSpace.induced (fun (T : K →L[ℂ] K) (uv : K × K) ↦ ⟪uv.1, T uv.2⟫_ℂ)
    Pi.topologicalSpace from rfl, continuous_induced_rng]
  refine continuous_pi fun uv ↦ ?_
  dsimp only [Function.comp_def]
  exact @Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
    (@continuous_apply (K × K) (fun _ ↦ ℂ) _ (uv.1, b uv.2))
    (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace)

lemma continuous_smul_wot (c : ℂ) :
    @Continuous (K →L[ℂ] K) (K →L[ℂ] K) (wotTopology K) (wotTopology K) (fun T ↦ c • T) := by
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  rw [show wotTopology K = TopologicalSpace.induced (fun (T : K →L[ℂ] K) (uv : K × K) ↦ ⟪uv.1, T uv.2⟫_ℂ)
    Pi.topologicalSpace from rfl, continuous_induced_rng]
  refine continuous_pi fun uv ↦ ?_
  have heq : (fun T : K →L[ℂ] K ↦ ⟪uv.1, (c • T) uv.2⟫_ℂ) =
      fun T ↦ c * ⟪uv.1, T uv.2⟫_ℂ := by
    ext T; simp [inner_smul_right]
  dsimp only [Function.comp_def]
  rw [heq]
  exact continuous_const.mul
    (@Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
      (@continuous_apply (K × K) (fun _ ↦ ℂ) _ uv)
      (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace))

lemma continuous_star_wot [CompleteSpace K] :
    @Continuous (K →L[ℂ] K) (K →L[ℂ] K) (wotTopology K) (wotTopology K) star := by
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  rw [show wotTopology K = TopologicalSpace.induced (fun (T : K →L[ℂ] K) (uv : K × K) ↦ ⟪uv.1, T uv.2⟫_ℂ)
    Pi.topologicalSpace from rfl, continuous_induced_rng]
  refine continuous_pi fun uv ↦ ?_
  have heq : (fun T : K →L[ℂ] K ↦ ⟪uv.1, star T uv.2⟫_ℂ) =
      fun T ↦ starRingEnd ℂ ⟪uv.2, T uv.1⟫_ℂ := by
    ext T
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  dsimp only [Function.comp_def]
  rw [heq]
  exact Complex.continuous_conj.comp
    (@Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
      (@continuous_apply (K × K) (fun _ ↦ ℂ) _ (uv.2, uv.1))
      (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace))

lemma isClosed_centralizer_wot [CompleteSpace K] (s : Set (K →L[ℂ] K)) :
    @IsClosed _ (wotTopology K) (Set.centralizer s) := by
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  have heq : Set.centralizer s = ⋂ a ∈ s, ⋂ u : K, ⋂ v : K,
      {T : K →L[ℂ] K | ⟪u, (a * T) v⟫_ℂ = ⟪u, (T * a) v⟫_ℂ} := by
    ext T
    simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h a ha u v; rw [h a ha]
    · intro h a ha
      ext1 v
      apply ext_inner_left ℂ
      intro u
      exact h a ha u v
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_
  have heval : @Continuous (K →L[ℂ] K) ℂ (wotTopology K) inferInstance
      fun T : K →L[ℂ] K ↦ ⟪u, T v⟫_ℂ :=
    @Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
      (@continuous_apply (K × K) (fun _ ↦ ℂ) _ (u, v))
      (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace)
  exact isClosed_eq (heval.comp (continuous_mul_left_wot a)) (heval.comp (continuous_mul_right_wot a))

lemma isClosed_of_isClosed_wot [CompleteSpace K] {s : Set (K →L[ℂ] K)}
    (hs : @IsClosed _ (wotTopology K) s) : IsClosed s := by
  have hcont : Continuous[ContinuousLinearMap.topologicalSpace, wotTopology K] id := by
    unfold wotTopology
    rw [continuous_induced_rng]
    refine continuous_pi fun uv ↦ ?_
    exact continuous_const.inner (ContinuousLinearMap.apply ℂ K uv.2).continuous
  exact @IsClosed.preimage _ _ ContinuousLinearMap.topologicalSpace (wotTopology K) id hcont s hs

lemma wotClosure_subset_centralizer_centralizer [CompleteSpace K] (s : Set (K →L[ℂ] K)) :
    wotClosure s ⊆ Set.centralizer (Set.centralizer s) :=
  @closure_minimal _ (wotTopology K) _ _ Set.subset_centralizer_centralizer (isClosed_centralizer_wot _)

lemma star_mem_centralizer_of_star_closed [CompleteSpace K] {s : Set (K →L[ℂ] K)}
    (hs : ∀ a ∈ s, star a ∈ s) {x : K →L[ℂ] K} (hx : x ∈ Set.centralizer s) :
    star x ∈ Set.centralizer s := by
  intro a ha
  have h := congrArg star (hx (star a) (hs a ha))
  simpa [star_mul] using h.symm

noncomputable def centralizer_starSubalgebra [CompleteSpace K] (s : Set (K →L[ℂ] K))
    (hs : ∀ a ∈ s, star a ∈ s) : StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := Set.centralizer s
  one_mem' := fun a _ ↦ by simp
  mul_mem' {x y} hx hy := fun a ha ↦ by
    calc
      a * (x * y) = (a * x) * y := (mul_assoc _ _ _).symm
      _ = (x * a) * y := by rw [hx a ha]
      _ = x * (a * y) := mul_assoc _ _ _
      _ = x * (y * a) := by rw [hy a ha]
      _ = (x * y) * a := (mul_assoc _ _ _).symm
  zero_mem' := fun a _ ↦ by simp
  add_mem' {x y} hx hy := fun a ha ↦ by simp [mul_add, add_mul, hx a ha, hy a ha]
  algebraMap_mem' c := fun a _ ↦ by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  star_mem' hx := star_mem_centralizer_of_star_closed hs hx

noncomputable def starSubalgebra_of_wotClosure [CompleteSpace K] (S : StarSubalgebra ℂ (K →L[ℂ] K)) :
    StarSubalgebra ℂ (K →L[ℂ] K) :=
  centralizer_starSubalgebra (Set.centralizer (S : Set (K →L[ℂ] K))) fun _ hx ↦
    star_mem_centralizer_of_star_closed (fun _ ha ↦ star_mem ha) hx

end WeakOperatorTopology

section VonNeumannBicommutant

noncomputable def diagOp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (T : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 fun i ↦ T (x i)
     map_add' := fun x y ↦ by ext i; simp
     map_smul' := fun c x ↦ by ext i; simp } :
      PiLp 2 (fun _ : Fin n ↦ K) →ₗ[ℂ] PiLp 2 (fun _ : Fin n ↦ K)).mkContinuous ‖T‖ fun x ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := T.le_opNorm (x i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa [mul_pow] using hsq

@[simp]
lemma diagOp_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (T : K →L[ℂ] K) (x : PiLp 2 (fun _ : Fin n ↦ K)) (i : Fin n) :
    (diagOp n T x) i = T (x i) := rfl

lemma diagOp_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (S T : K →L[ℂ] K) :
    diagOp n (S * T) = diagOp n S * diagOp n T := by
  ext x i; simp

lemma diagOp_star {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (T : K →L[ℂ] K) :
    diagOp n (star T) = star (diagOp n T) := by
  simp_rw [ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, diagOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ContinuousLinearMap.adjoint_inner_left T (y i) (x i)

noncomputable def coordEmb {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (j : Fin n) :
    K →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K) :=
  ({ toFun := fun ξ ↦ WithLp.toLp 2 fun i ↦ if i = j then ξ else 0
     map_add' := fun x y ↦ by ext i; by_cases hi : i = j <;> simp [hi]
     map_smul' := fun c x ↦ by ext i; by_cases hi : i = j <;> simp [hi] } :
      K →ₗ[ℂ] PiLp 2 (fun _ : Fin n ↦ K)).mkContinuous 1 fun ξ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin n, ‖if i = j then ξ else 0‖ ^ 2) = ‖ξ‖ ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa using hsum.le

noncomputable def coordProj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (i : Fin n) :
    PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] K :=
  ({ toFun := fun x ↦ x i
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
      PiLp 2 (fun _ : Fin n ↦ K) →ₗ[ℂ] K).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact PiLp.norm_apply_le x i

/-- Von Neumann's bicommutant theorem (strong operator density of a unital `⋆`-subalgebra in its bicommutant). -/
theorem vonNeumann_bicommutant_sot {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : StarSubalgebra ℂ (K →L[ℂ] K))
    {x : K →L[ℂ] K} (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (K →L[ℂ] K))))
    (n : ℕ) (v : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ S, ∀ i : Fin n, ‖x (v i) - s (v i)‖ < ε := by
  let Kn := PiLp 2 (fun _ : Fin n ↦ K)
  let v₀ : Kn := WithLp.toLp 2 v
  let L₀ : Set Kn := Set.range fun s : S ↦ diagOp n s.1 v₀
  let L : Submodule ℂ Kn := (Submodule.span ℂ L₀).topologicalClosure
  have hL_sub : (Submodule.span ℂ L₀ : Set Kn) = L₀ := by
    apply Set.Subset.antisymm _ Submodule.subset_span
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact ⟨0, by ext i; simp⟩
    | add _ _ _ _ hu hv =>
      rcases hu with ⟨s₁, rfl⟩
      rcases hv with ⟨s₂, rfl⟩
      exact ⟨s₁ + s₂, by ext i; change (s₁.1 + s₂.1) (v i) = s₁.1 (v i) + s₂.1 (v i); rfl⟩
    | smul c _ _ hu =>
      rcases hu with ⟨s, rfl⟩
      exact ⟨c • s, by ext i; change (c • s.1) (v i) = c • s.1 (v i); rfl⟩
  have hL_inv : ∀ s : S, ∀ y ∈ L, diagOp n s.1 y ∈ L := by
    intro s y hy
    have hspan : ∀ z ∈ Submodule.span ℂ L₀, diagOp n s.1 z ∈ L := by
      intro z hz
      change z ∈ (Submodule.span ℂ L₀ : Set Kn) at hz
      rw [hL_sub] at hz
      rcases hz with ⟨t, rfl⟩
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨s * t, ?_⟩
      change diagOp n (s.1 * t.1) v₀ = diagOp n s.1 (diagOp n t.1 v₀)
      rw [diagOp_mul]
      rfl
    have hcl : diagOp n s.1 y ∈ closure (diagOp n s.1 '' (Submodule.span ℂ L₀ : Set Kn)) :=
      (diagOp n s.1).continuous.continuousOn.image_closure (Set.mem_image_of_mem _ hy)
    refine closure_minimal ?_ isClosed_closure hcl
    rintro _ ⟨z, hz, rfl⟩
    exact hspan z hz
  let P : Kn →L[ℂ] Kn := L.starProjection
  have hP_range : ∀ y : Kn, P y ∈ L := L.starProjection_apply_mem
  have hP_eq : ∀ y ∈ L, P y = y := fun y hy ↦ Submodule.starProjection_eq_self_iff.mpr hy
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_starProjection L
  have hP_comm_diag : ∀ s : S, P * diagOp n s.1 = diagOp n s.1 * P := by
    intro s
    have hleft : ∀ t : S, P * diagOp n t.1 * P = diagOp n t.1 * P := by
      intro t
      ext1 y
      change P (diagOp n t.1 (P y)) = diagOp n t.1 (P y)
      exact hP_eq _ (hL_inv t (P y) (hP_range y))
    have hright : P * diagOp n s.1 * P = P * diagOp n s.1 := by
      have h := congrArg star (hleft (star s))
      simpa [star_mul, diagOp_star, hP_sa.star_eq, mul_assoc] using h
    exact hright.symm.trans (hleft s)
  have hPij_comm_S : ∀ (i j : Fin n),
      (coordProj n i ∘L P ∘L coordEmb n j) ∈ Set.centralizer (S : Set (K →L[ℂ] K)) := by
    intro i j s hs
    ext1 ξ
    change s (coordProj n i (P (coordEmb n j ξ))) = coordProj n i (P (coordEmb n j (s ξ)))
    have hemb : coordEmb n j (s ξ) = diagOp n s (coordEmb n j ξ) := by
      ext k; by_cases hk : k = j <;> simp [coordEmb, hk]
    have hproj : ∀ y : Kn, s (coordProj n i y) = coordProj n i (diagOp n s y) := fun _ ↦ rfl
    rw [hemb, hproj]
    have hcomm := congrArg (fun T : Kn →L[ℂ] Kn ↦ coordProj n i (T (coordEmb n j ξ)))
      (hP_comm_diag ⟨s, hs⟩)
    exact hcomm.symm
  have hPij_comm_x : ∀ (i j : Fin n),
      (coordProj n i ∘L P ∘L coordEmb n j) * x = x * (coordProj n i ∘L P ∘L coordEmb n j) :=
    fun i j ↦ hx _ (hPij_comm_S i j)
  have hv₀_mem : v₀ ∈ L := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1, by ext i; simp [v₀]⟩
  have hsum_emb : ∀ y : Kn, y = ∑ j : Fin n, coordEmb n j (y j) := by
    intro y; ext i; simp [coordEmb]
  have hdiag_x_comm_P : diagOp n x * P = P * diagOp n x := by
    ext1 y
    ext i
    change x ((P y) i) = (P (diagOp n x y)) i
    have hPy : (P y) i = ∑ j : Fin n, (P (coordEmb n j (y j))) i := by
      change coordProj n i (P y) = ∑ j : Fin n, coordProj n i (P (coordEmb n j (y j)))
      conv_lhs => rw [hsum_emb y]
      rw [map_sum, map_sum]
    have hxy : (P (diagOp n x y)) i = ∑ j : Fin n, (P (coordEmb n j (x (y j)))) i := by
      change coordProj n i (P (diagOp n x y)) =
        ∑ j : Fin n, coordProj n i (P (coordEmb n j (x (y j))))
      rw [show diagOp n x y = ∑ j : Fin n, coordEmb n j (x (y j)) from by
        ext k; simp [coordEmb]]
      rw [map_sum, map_sum]
    rw [hPy, map_sum, hxy]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun T : K →L[ℂ] K ↦ T (y j)) (hPij_comm_x i j).symm
  have hxv₀_mem : diagOp n x v₀ ∈ L := by
    have heq : diagOp n x v₀ = P (diagOp n x v₀) := by
      calc
        diagOp n x v₀ = diagOp n x (P v₀) := by rw [hP_eq v₀ hv₀_mem]
        _ = (diagOp n x * P) v₀ := rfl
        _ = (P * diagOp n x) v₀ := by rw [hdiag_x_comm_P]
        _ = P (diagOp n x v₀) := rfl
    rw [heq]
    exact hP_range _
  have hcl : diagOp n x v₀ ∈ closure L₀ := by
    change diagOp n x v₀ ∈ closure (Submodule.span ℂ L₀ : Set Kn) at hxv₀_mem
    rwa [hL_sub] at hxv₀_mem
  obtain ⟨y, hyL₀, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  rcases hyL₀ with ⟨s, rfl⟩
  refine ⟨s.1, s.2, fun i ↦ ?_⟩
  have hi_le : ‖x (v i) - s.1 (v i)‖ ≤ dist (diagOp n x v₀) (diagOp n s.1 v₀) := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (diagOp n x v₀ - diagOp n s.1 v₀) i
  exact hi_le.trans_lt hdist

/-- For any unital `⋆`-subalgebra `S ⊆ B(K)`, its WOT closure equals its bicommutant `S''`. -/
theorem wotClosure_eq_bicommutant {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : StarSubalgebra ℂ (K →L[ℂ] K)) :
    wotClosure (S : Set (K →L[ℂ] K)) = Set.centralizer (Set.centralizer (S : Set (K →L[ℂ] K))) := by
  refine Set.Subset.antisymm (wotClosure_subset_centralizer_centralizer _) ?_
  intro x hx
  exact mem_wotClosure_iff_exists_sot fun n v _ hε ↦ vonNeumann_bicommutant_sot S hx n v hε

end VonNeumannBicommutant

section ProjectionsAndVigier

/-- A projection in a `⋆`-algebra is a self-adjoint idempotent. -/
def IsProj {R : Type*} [Mul R] [Star R] (p : R) : Prop :=
  IsSelfAdjoint p ∧ p * p = p

lemma IsProj.sa {R : Type*} [Mul R] [Star R] {p : R} (hp : IsProj p) : IsSelfAdjoint p := hp.1
lemma IsProj.idem {R : Type*} [Mul R] [Star R] {p : R} (hp : IsProj p) : p * p = p := hp.2

lemma isProj_zero {R : Type*} [NonUnitalNonAssocSemiring R] [StarAddMonoid R] :
    IsProj (0 : R) := ⟨by simp [IsSelfAdjoint], by simp⟩

lemma isProj_one {R : Type*} [Monoid R] [StarMul R] : IsProj (1 : R) :=
  ⟨by simp [IsSelfAdjoint], by simp⟩

lemma IsProj.one_sub {R : Type*} [Ring R] [StarRing R] {p : R} (hp : IsProj p) :
    IsProj (1 - p) := by
  refine ⟨by rw [IsSelfAdjoint, star_sub, star_one, hp.sa.star_eq], ?_⟩
  rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hp.idem]
  abel

lemma IsProj.mul_of_comm {R : Type*} [Semigroup R] [StarMul R] {p q : R}
    (hp : IsProj p) (hq : IsProj q) (hcomm : p * q = q * p) : IsProj (p * q) := by
  refine ⟨?_, ?_⟩
  · rw [IsSelfAdjoint, star_mul, hq.sa.star_eq, hp.sa.star_eq, hcomm]
  · calc
      (p * q) * (p * q) = p * (q * p) * q := by simp only [mul_assoc]
      _ = p * (p * q) * q := by rw [hcomm]
      _ = (p * p) * (q * q) := by simp only [mul_assoc]
      _ = p * q := by rw [hp.idem, hq.idem]

lemma IsProj.add_of_orthog {R : Type*} [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    {p q : R} (hp : IsProj p) (hq : IsProj q) (hpq : p * q = 0) (hqp : q * p = 0) :
    IsProj (p + q) := by
  refine ⟨hp.sa.add hq.sa, ?_⟩
  rw [add_mul, mul_add, mul_add, hp.idem, hq.idem, hpq, hqp, add_zero, zero_add]

lemma IsProj.sub_of_mul_eq {R : Type*} [Ring R] [StarRing R] {p q : R}
    (hp : IsProj p) (hq : IsProj q) (hqp : q * p = q) : IsProj (p - q) := by
  have hpq : p * q = q := by
    have h := congrArg star hqp
    simpa [star_mul, hp.sa.star_eq, hq.sa.star_eq] using h
  refine ⟨hp.sa.sub hq.sa, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, hp.idem, hq.idem, hpq, hqp]
  abel

lemma IsProj.inner_left_eq_right {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : K →L[ℂ] K} (hp : IsProj p) (x y : K) :
    ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right p x y
  rw [← ContinuousLinearMap.star_eq_adjoint, hp.sa.star_eq] at h
  exact h.symm

lemma isSelfAdjoint_inner_left_eq_right {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K} (hT : IsSelfAdjoint T)
    (x y : K) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right T x y
  rw [← ContinuousLinearMap.star_eq_adjoint, hT.star_eq] at h
  exact h.symm

lemma IsProj.nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : K →L[ℂ] K} (hp : IsProj p) : (0 : K →L[ℂ] K) ≤ p := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.IsPositive.of_isStarProjection ⟨hp.idem, hp.sa⟩

lemma IsProj.le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : K →L[ℂ] K} (hp : IsProj p) : p ≤ (1 : K →L[ℂ] K) := by
  rw [← sub_nonneg]
  exact hp.one_sub.nonneg

lemma IsProj.norm_apply_sq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : K →L[ℂ] K} (hp : IsProj p) (x : K) :
    ‖p x‖ ^ 2 = (⟪x, p x⟫_ℂ).re := by
  have hc : ((‖p x‖ ^ 2 : ℝ) : ℂ) = ⟪p x, p x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hpp : ⟪p x, p x⟫_ℂ = ⟪x, p x⟫_ℂ := by
    rw [hp.inner_left_eq_right x (p x)]
    change ⟪x, (p * p) x⟫_ℂ = ⟪x, p x⟫_ℂ
    rw [hp.idem]
  have hr := congrArg Complex.re (hc.trans hpp)
  rw [Complex.ofReal_re] at hr
  exact hr

lemma IsProj.norm_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : K →L[ℂ] K} (hp : IsProj p) : ‖p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound p zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff : 0 ≤ ((‖x‖ ^ 2 - ‖p x‖ ^ 2 : ℝ)) := by
    have h1 := hp.one_sub.norm_apply_sq x
    have h2 : ⟪x, (1 - p) x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪x, p x⟫_ℂ := by
      simp [sub_apply, inner_sub_right]
    rw [h2, Complex.sub_re] at h1
    have h3 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    linarith [hp.norm_apply_sq x, sq_nonneg ‖(1 - p) x‖]
  linarith

lemma IsProj.le_iff_mul_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p q : K →L[ℂ] K} (hp : IsProj p) (hq : IsProj q) :
    p ≤ q ↔ p * q = p := by
  constructor
  · intro hle
    have hnn : ∀ x : K, 0 ≤ (⟪x, (q - p) x⟫_ℂ).re := fun x ↦ by
      have hpos : (q - p).IsPositive := hle
      exact hpos.re_inner_nonneg_right x
    have hqp_zero : ∀ x : K, (1 - q) (p x) = 0 := fun x ↦ by
      have h1 : (⟪p x, (q - p) (p x)⟫_ℂ).re = -‖(1 - q) (p x)‖ ^ 2 := by
        have hqp_re : (⟪p x, q (p x)⟫_ℂ).re = ‖q (p x)‖ ^ 2 := (hq.norm_apply_sq (p x)).symm
        have hpp_re : (⟪p x, p (p x)⟫_ℂ).re = ‖p x‖ ^ 2 := by
          have : p (p x) = p x := by change (p * p) x = p x; rw [hp.idem]
          rw [this, inner_self_eq_norm_sq_to_K]; norm_cast
        have h1q_re := hq.one_sub.norm_apply_sq (p x)
        have h1q_eq : (⟪p x, (1 - q) (p x)⟫_ℂ).re = ‖p x‖ ^ 2 - ‖q (p x)‖ ^ 2 := by
          rw [sub_apply, inner_sub_right, Complex.sub_re, one_apply_eq_self, hqp_re]
          have : (⟪p x, p x⟫_ℂ).re = ‖p x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
          linarith
        rw [sub_apply, inner_sub_right, Complex.sub_re, hqp_re, hpp_re]
        linarith
      have h0 : ‖(1 - q) (p x)‖ ^ 2 ≤ 0 := by linarith [hnn (p x)]
      have h0' : ‖(1 - q) (p x)‖ = 0 := by nlinarith [norm_nonneg ((1 - q) (p x))]
      exact norm_eq_zero.mp h0'
    have hqp : q * p = p := by
      ext1 x
      have hx := hqp_zero x
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hx
      exact hx.symm
    have h := congrArg star hqp
    simpa [star_mul, hp.sa.star_eq, hq.sa.star_eq] using h
  · intro hpq
    have hqp : q * p = p := by
      have h := congrArg star hpq
      simpa [star_mul, hp.sa.star_eq, hq.sa.star_eq] using h
    have hsub : IsProj (q - p) := hq.sub_of_mul_eq hp hpq
    exact sub_nonneg.mp hsub.nonneg

lemma IsProj.mul_eq_of_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p q : K →L[ℂ] K} (hp : IsProj p) (hq : IsProj q) (hle : p ≤ q) :
    q * p = p := by
  have hpq : p * q = p := (hp.le_iff_mul_eq hq).mp hle
  have h := congrArg star hpq
  simpa [star_mul, hp.sa.star_eq, hq.sa.star_eq] using h

/-- Strong operator limit of a decreasing sequence of orthogonal projections. -/
theorem tendsto_decreasing_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (P : ℕ → K →L[ℂ] K)
    (hP : ∀ n : ℕ, IsProj (P n))
    (hP_dec : ∀ {m n : ℕ}, m ≤ n → P n * P m = P n) :
    ∃ Q : K →L[ℂ] K,
      IsProj Q ∧
      (∀ x : K, Tendsto (fun n : ℕ ↦ P n x) atTop (nhds (Q x))) ∧
      (∀ n : ℕ, Q ≤ P n) ∧
      (∀ R : K →L[ℂ] K, IsProj R → (∀ n : ℕ, R ≤ P n) → R ≤ Q) ∧
      (∀ T : K →L[ℂ] K, (∀ n : ℕ, P n * T = T * P n) → Q * T = T * Q) := by
  have hP_mul_right : ∀ {m n : ℕ}, m ≤ n → P m * P n = P n := by
    intro m n hmn
    have h := congrArg star (hP_dec hmn)
    simpa [star_mul, (hP m).sa.star_eq, (hP n).sa.star_eq] using h
  have hP_diff_norm_sq : ∀ {m n : ℕ}, m ≤ n → ∀ x : K,
      ‖P m x - P n x‖ ^ 2 = ‖P m x‖ ^ 2 - ‖P n x‖ ^ 2 := by
    intro m n hmn x
    have hD : IsProj (P m - P n) := (hP m).sub_of_mul_eq (hP n) (hP_dec hmn)
    change ‖(P m - P n) x‖ ^ 2 = ‖P m x‖ ^ 2 - ‖P n x‖ ^ 2
    rw [hD.norm_apply_sq x, sub_apply, inner_sub_right, Complex.sub_re,
      ← (hP m).norm_apply_sq x, ← (hP n).norm_apply_sq x]
  let L : Submodule ℂ K :=
    { carrier := {x : K | ∀ n : ℕ, P n x = x}
      zero_mem' := fun n ↦ by simp
      add_mem' := fun {x y} hx hy n ↦ by simp [hx n, hy n]
      smul_mem' := fun c {x} hx n ↦ by simp [hx n] }
  have hL_closed : IsClosed (L : Set K) := by
    have heq : (L : Set K) = ⋂ n : ℕ, {x : K | P n x = x} := by ext x; simp [L]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_eq (P n).continuous continuous_id
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let Q : K →L[ℂ] K := L.starProjection
  have hQ_proj : IsProj Q := ⟨isSelfAdjoint_starProjection L, by
    ext x; exact Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x)⟩
  have hQ_tend : ∀ x : K, Tendsto (fun n : ℕ ↦ P n x) atTop (nhds (Q x)) := by
    intro x
    have hanti : Antitone fun n : ℕ ↦ ‖P n x‖ ^ 2 := by
      intro m n hmn
      have hnn := sq_nonneg ‖P m x - P n x‖
      rw [hP_diff_norm_sq hmn x] at hnn
      linarith
    have ht_sq : Tendsto (fun n : ℕ ↦ ‖P n x‖ ^ 2) atTop (nhds (iInf fun n : ℕ ↦ ‖P n x‖ ^ 2)) :=
      tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ sq_nonneg _⟩
    have hcauchy : CauchySeq fun n : ℕ ↦ P n x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_sq (ε ^ 2 / 2) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hdiff_sq : ‖P m x - P n x‖ ^ 2 < ε ^ 2 := by
        rcases le_total m n with hmn | hnm
        · rw [hP_diff_norm_sq hmn x]
          have hm1 := abs_lt.mp (by simpa [Real.dist_eq] using hN m hm)
          have hn1 := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
          linarith
        · rw [norm_sub_rev, hP_diff_norm_sq hnm x]
          have hm1 := abs_lt.mp (by simpa [Real.dist_eq] using hN m hm)
          have hn1 := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
          linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hdiff_sq
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hyL : y ∈ L := by
      intro k
      have h1 : Tendsto (fun n : ℕ ↦ P k (P n x)) atTop (nhds (P k y)) :=
        (P k).continuous.continuousAt.tendsto.comp hy
      have h2 : Tendsto (fun n : ℕ ↦ P k (P n x)) atTop (nhds y) := by
        refine hy.congr' ?_
        filter_upwards [eventually_ge_atTop k] with n hn
        change P n x = (P k * P n) x
        rw [hP_mul_right hn]
      exact tendsto_nhds_unique h1 h2
    have hxy_orth : x - y ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have h1 : Tendsto (fun n : ℕ ↦ ⟪z, x - P n x⟫_ℂ) atTop (nhds ⟪z, x - y⟫_ℂ) :=
        continuous_const.inner (continuous_const.sub continuous_id) |>.continuousAt.tendsto.comp hy
      have h0 : ∀ n : ℕ, ⟪z, x - P n x⟫_ℂ = 0 := fun n ↦ by
        rw [inner_sub_right, ← (hP n).inner_left_eq_right z x, hz n, sub_self]
      simp_rw [h0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hQy : Q x = y := by
      have hQxy0 : Q (x - y) = 0 := by
        have h0 : ⟪Q (x - y), Q (x - y)⟫_ℂ = 0 := by
          rw [hQ_proj.inner_left_eq_right (x - y) (Q (x - y))]
          have hmem : Q (x - y) ∈ L := L.starProjection_apply_mem (x - y)
          rw [show Q (Q (x - y)) = Q (x - y) from Submodule.starProjection_eq_self_iff.mpr hmem]
          have hsym := (Submodule.mem_orthogonal L (x - y)).mp hxy_orth (Q (x - y)) hmem
          rw [← inner_conj_symm, hsym, map_zero]
        exact inner_self_eq_zero.mp h0
      have hsplit : x = y + (x - y) := by abel
      rw [hsplit, map_add,
        show Q y = y from Submodule.starProjection_eq_self_iff.mpr hyL, hQxy0, add_zero]
    rwa [hQy]
  refine ⟨Q, hQ_proj, hQ_tend, ?_, ?_, ?_⟩
  · intro n
    refine (hQ_proj.le_iff_mul_eq (hP n)).mpr ?_
    have hPnQ : P n * Q = Q := by
      ext1 x
      exact L.starProjection_apply_mem x n
    have h := congrArg star hPnQ
    simpa [star_mul, hQ_proj.sa.star_eq, (hP n).sa.star_eq] using h
  · intro R hR hRle
    refine (hR.le_iff_mul_eq hQ_proj).mpr ?_
    have hQR : Q * R = R := by
      ext1 x
      apply Submodule.starProjection_eq_self_iff.mpr
      intro n
      change (P n * R) x = R x
      rw [hR.mul_eq_of_le (hP n) (hRle n)]
    have h := congrArg star hQR
    simpa [star_mul, hQ_proj.sa.star_eq, hR.sa.star_eq] using h
  · intro T hT
    ext1 x
    have h1 : Tendsto (fun n : ℕ ↦ P n (T x)) atTop (nhds (Q (T x))) := hQ_tend (T x)
    have h2 : Tendsto (fun n : ℕ ↦ T (P n x)) atTop (nhds (T (Q x))) :=
      T.continuous.continuousAt.tendsto.comp (hQ_tend x)
    have heq : ∀ n : ℕ, P n (T x) = T (P n x) := fun n ↦
      congrArg (fun S : K →L[ℂ] K ↦ S x) (hT n)
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

/-- Strong operator limit of an increasing sequence of orthogonal projections. -/
theorem tendsto_increasing_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (P : ℕ → K →L[ℂ] K)
    (hP : ∀ n : ℕ, IsProj (P n))
    (hP_inc : ∀ {m n : ℕ}, m ≤ n → P m ≤ P n) :
    ∃ Q : K →L[ℂ] K,
      IsProj Q ∧
      (∀ x : K, Tendsto (fun n : ℕ ↦ P n x) atTop (nhds (Q x))) ∧
      (∀ n : ℕ, P n ≤ Q) ∧
      (∀ R : K →L[ℂ] K, IsProj R → (∀ n : ℕ, P n ≤ R) → Q ≤ R) ∧
      (∀ T : K →L[ℂ] K, (∀ n : ℕ, P n * T = T * P n) → Q * T = T * Q) := by
  let P' : ℕ → K →L[ℂ] K := fun n ↦ 1 - P n
  have hP' : ∀ n : ℕ, IsProj (P' n) := fun n ↦ (hP n).one_sub
  have hP'_dec : ∀ {m n : ℕ}, m ≤ n → P' n * P' m = P' n := by
    intro m n hmn
    have h1 : P m * P n = P m := ((hP m).le_iff_mul_eq (hP n)).mp (hP_inc hmn)
    have h2 : P n * P m = P m := (hP m).mul_eq_of_le (hP n) (hP_inc hmn)
    dsimp [P']
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, h2]
    abel
  obtain ⟨Q', hQ'_proj, hQ'_tend, hQ'_le, hQ'_glb, hQ'_comm⟩ := tendsto_decreasing_proj P' hP' hP'_dec
  let Q : K →L[ℂ] K := 1 - Q'
  refine ⟨Q, hQ'_proj.one_sub, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := tendsto_const_nhds (x := x) |>.sub (hQ'_tend x)
    have heq : (fun n ↦ x - P' n x) = fun n ↦ P n x := by
      ext n; simp [P', sub_apply, one_apply_eq_self]
    rw [heq] at h
    simpa [Q, sub_apply, one_apply_eq_self] using h
  · intro n
    have h := hQ'_le n
    rw [← sub_nonneg] at h ⊢
    convert h using 1
    dsimp [Q, P']; abel
  · intro R hR hRge
    have hle' : 1 - R ≤ Q' := hQ'_glb (1 - R) hR.one_sub fun n ↦ by
      have h := hRge n
      rw [← sub_nonneg] at h ⊢
      convert h using 1
      dsimp [P']; abel
    rw [← sub_nonneg] at hle' ⊢
    convert hle' using 1
    dsimp [Q]; abel
  · intro T hT
    have hcomm' : Q' * T = T * Q' := hQ'_comm T fun n ↦ by
      dsimp [P']; rw [sub_mul, mul_sub, one_mul, mul_one, hT n]
    dsimp [Q]; rw [sub_mul, mul_sub, one_mul, mul_one, hcomm']

/-- The projection `1 - ∏_{j < n} (1 - h j)` onto the join of finitely many commuting projections. -/
noncomputable def finSupProj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (h : ℕ → K →L[ℂ] K) : ℕ → K →L[ℂ] K
  | 0 => 0
  | n + 1 => finSupProj h n + (1 - finSupProj h n) * h n

lemma finSupProj_spec {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (h : ℕ → K →L[ℂ] K)
    (hh : ∀ j : ℕ, IsProj (h j))
    (hcomm : ∀ i j : ℕ, h i * h j = h j * h i) :
    ∀ n : ℕ,
      IsProj (finSupProj h n) ∧
      (∀ j : ℕ, finSupProj h n * h j = h j * finSupProj h n) ∧
      (∀ j < n, h j ≤ finSupProj h n) ∧
      (∀ {R : K →L[ℂ] K}, IsProj R → (∀ j < n, h j ≤ R) → finSupProj h n ≤ R) ∧
      (∀ (x : K), (⟪x, finSupProj h n x⟫_ℂ).re ≤ ∑ j ∈ Finset.range n, (⟪x, h j x⟫_ℂ).re) := by
  intro n
  induction n with
  | zero =>
    refine ⟨isProj_zero, fun _ ↦ by simp [finSupProj], fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
      fun hR _ ↦ hR.nonneg, fun _ ↦ by simp [finSupProj]⟩
  | succ n ih =>
    obtain ⟨hp, hc, hge, hle, htr⟩ := ih
    let q := finSupProj h n
    let hn := h n
    let d := (1 - q) * hn
    have hcomm_n : q * hn = hn * q := hc n
    have hcomm_1q : (1 - q) * hn = hn * (1 - q) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hcomm_n]
    have hd_proj : IsProj d := hp.one_sub.mul_of_comm (hh n) hcomm_1q
    have hqd : q * d = 0 := by
      dsimp [d]
      rw [← mul_assoc, mul_sub, mul_one, hp.idem, sub_self, zero_mul]
    have hdq : d * q = 0 := by
      dsimp [d]
      rw [mul_assoc, ← hcomm_n, ← mul_assoc, sub_mul, one_mul, hp.idem, sub_self, zero_mul]
    have hsucc_proj : IsProj (finSupProj h (n + 1)) := hp.add_of_orthog hd_proj hqd hdq
    have hsucc_comm : ∀ j : ℕ, finSupProj h (n + 1) * h j = h j * finSupProj h (n + 1) := by
      intro j
      change (q + (1 - q) * hn) * h j = h j * (q + (1 - q) * hn)
      have h1 : q * h j = h j * q := hc j
      have h2 : (1 - q) * h j = h j * (1 - q) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, h1]
      rw [add_mul, mul_add, h1, mul_assoc (1 - q) hn (h j), hcomm n j,
        ← mul_assoc (1 - q) (h j) hn, h2, mul_assoc]
    have hsucc_ge : ∀ j < n + 1, h j ≤ finSupProj h (n + 1) := by
      intro j hj
      refine ((hh j).le_iff_mul_eq hsucc_proj).mpr ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hqj : h j * q = h j := ((hh j).le_iff_mul_eq hp).mp (hge j hlt)
        change h j * (q + (1 - q) * hn) = h j
        rw [mul_add, hqj, ← mul_assoc, mul_sub, mul_one, hqj, sub_self, zero_mul, add_zero]
      · change h j * (q + (1 - q) * h j) = h j
        have hc_j : q * h j = h j * q := hc j
        have hc_1q : (1 - q) * h j = h j * (1 - q) := by
          rw [sub_mul, mul_sub, one_mul, mul_one, hc_j]
        rw [mul_add, ← hc_j,
          show h j * ((1 - q) * h j) = (1 - q) * h j by
            rw [← mul_assoc (h j) (1 - q) (h j), ← hc_1q, mul_assoc, (hh j).idem],
          ← add_mul, add_sub_cancel, one_mul]
    have hsucc_le : ∀ {R : K →L[ℂ] K}, IsProj R → (∀ j < n + 1, h j ≤ R) →
        finSupProj h (n + 1) ≤ R := by
      intro R hR hRge
      have hqR : q ≤ R := hle hR fun j hj ↦ hRge j (Nat.lt_succ_of_lt hj)
      have hqRm : q * R = q := (hp.le_iff_mul_eq hR).mp hqR
      have hnRm : hn * R = hn := ((hh n).le_iff_mul_eq hR).mp (hRge n (Nat.lt_succ_self n))
      refine (hsucc_proj.le_iff_mul_eq hR).mpr ?_
      change (q + (1 - q) * hn) * R = q + (1 - q) * hn
      rw [add_mul, hqRm, mul_assoc, hnRm]
    have hsucc_tr : ∀ x : K, (⟪x, finSupProj h (n + 1) x⟫_ℂ).re ≤
        ∑ j ∈ Finset.range (n + 1), (⟪x, h j x⟫_ℂ).re := by
      intro x
      have hd_le : d ≤ hn := by
        refine (hd_proj.le_iff_mul_eq (hh n)).mpr ?_
        dsimp [d]; rw [mul_assoc, (hh n).idem]
      have hpos : (hn - d).IsPositive := hd_le
      have hdle : (⟪x, d x⟫_ℂ).re ≤ (⟪x, hn x⟫_ℂ).re := by
        have h0 : 0 ≤ (⟪x, (hn - d) x⟫_ℂ).re := hpos.re_inner_nonneg_right x
        rw [sub_apply, inner_sub_right, Complex.sub_re] at h0
        linarith
      rw [Finset.sum_range_succ]
      change (⟪x, (q + d) x⟫_ℂ).re ≤ _
      rw [add_apply, inner_add_right, Complex.add_re]
      linarith [htr x]
    exact ⟨hsucc_proj, hsucc_comm, hsucc_ge, hsucc_le, hsucc_tr⟩

/-- Strong operator sum of an arbitrary family of mutually orthogonal projections. -/
theorem tendsto_sum_orthog_proj {K I : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (d : I → K →L[ℂ] K)
    (hd : ∀ i : I, IsProj (d i))
    (horth : ∀ {i j : I}, i ≠ j → d i * d j = 0) :
    ∃ Q : K →L[ℂ] K,
      IsProj Q ∧
      (∀ x : K, Tendsto (fun J : Finset I ↦ (∑ i ∈ J, d i) x) atTop (nhds (Q x))) ∧
      (∀ i : I, d i ≤ Q) ∧
      (∀ P : K →L[ℂ] K, IsProj P → (∀ i : I, d i ≤ P) → Q ≤ P) ∧
      (∀ {P : K →L[ℂ] K}, IsProj P → (∀ i : I, d i ≤ P) → Q ≠ P →
        ∃ η : K, ‖η‖ = 1 ∧ P η = η ∧ ∀ i : I, d i η = 0) := by
  classical
  have hsum_proj : ∀ J : Finset I, IsProj (∑ i ∈ J, d i) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simpa using isProj_zero
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      refine (hd a).add_of_orthog ih ?_ ?_
      · rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun b hb ↦ horth (fun heq ↦ has (heq ▸ hb))
      · rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun b hb ↦ horth (fun heq ↦ has (heq ▸ hb))
  let L₀ : Submodule ℂ K := ⨆ i : I, LinearMap.range (d i : K →ₗ[ℂ] K)
  let L : Submodule ℂ K := L₀.topologicalClosure
  have hL_closed : IsClosed (L : Set K) := isClosed_closure
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let Q : K →L[ℂ] K := L.starProjection
  have hQ_proj : IsProj Q := ⟨isSelfAdjoint_starProjection L, by
    ext x; exact Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x)⟩
  have hsum_on_L₀ : ∀ y ∈ L₀, ∃ J₀ : Finset I, ∀ J : Finset I, J₀ ⊆ J → (∑ i ∈ J, d i) y = y := by
    intro y hy
    refine Submodule.iSup_induction (fun i ↦ LinearMap.range (d i : K →ₗ[ℂ] K))
      (motive := fun y ↦ ∃ J₀ : Finset I, ∀ J : Finset I, J₀ ⊆ J → (∑ i ∈ J, d i) y = y)
      hy (fun i z hz ↦ ?_) ⟨∅, fun J _ ↦ by simp⟩ ?_
    · rcases hz with ⟨w, rfl⟩
      refine ⟨{i}, fun J hJ ↦ ?_⟩
      rw [sum_apply, Finset.sum_eq_single i]
      · change (d i * d i) w = d i w
        rw [(hd i).idem]
      · intro j _ hji
        change (d j * d i) w = 0
        rw [horth hji, zero_apply]
      · intro hi
        exact absurd (hJ (Finset.mem_singleton_self i)) hi
    · rintro y₁ y₂ ⟨J₁, h₁⟩ ⟨J₂, h₂⟩
      refine ⟨J₁ ∪ J₂, fun J hJ ↦ ?_⟩
      rw [map_add, h₁ J (Finset.subset_union_left.trans hJ),
        h₂ J (Finset.subset_union_right.trans hJ)]
  have hsum_on_orth : ∀ z ∈ Lᗮ, ∀ J : Finset I, (∑ i ∈ J, d i) z = 0 := by
    intro z hz J
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : d i z ∈ L :=
      Submodule.le_topologicalClosure L₀
        (Submodule.mem_iSup_of_mem i ⟨z, rfl⟩)
    have h0 : ⟪d i z, d i z⟫_ℂ = 0 := by
      rw [(hd i).inner_left_eq_right z (d i z),
        show d i (d i z) = d i z from congrArg (fun T : K →L[ℂ] K ↦ T z) (hd i).idem]
      have hsym := (Submodule.mem_orthogonal L z).mp hz (d i z) hmem
      rw [← inner_conj_symm, hsym, map_zero]
    exact inner_self_eq_zero.mp h0
  have hQ_tend : ∀ x : K, Tendsto (fun J : Finset I ↦ (∑ i ∈ J, d i) x) atTop (nhds (Q x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hQx : Q x ∈ closure (L₀ : Set K) := L.starProjection_apply_mem x
    obtain ⟨y, hyL₀, hy_dist⟩ := Metric.mem_closure_iff.mp hQx (ε / 2) (half_pos hε)
    obtain ⟨J₀, hJ₀⟩ := hsum_on_L₀ y hyL₀
    refine ⟨J₀, fun J hJ ↦ ?_⟩
    rw [dist_eq_norm]
    have hx_split : x = Q x + (x - Q x) := by abel
    have horth_x : x - Q x ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have h1 : Q w = w := Submodule.starProjection_eq_self_iff.mpr hw
      rw [inner_sub_right, ← hQ_proj.inner_left_eq_right w x, h1, sub_self]
    have hsum_x : (∑ i ∈ J, d i) x = (∑ i ∈ J, d i) (Q x) := by
      conv_lhs => rw [hx_split]
      rw [map_add, hsum_on_orth (x - Q x) horth_x J, add_zero]
    have hdiff : (∑ i ∈ J, d i) x - Q x = (∑ i ∈ J, d i) (Q x - y) + (y - Q x) := by
      rw [hsum_x, map_sub, hJ₀ J hJ]
      abel
    rw [hdiff]
    calc
      ‖(∑ i ∈ J, d i) (Q x - y) + (y - Q x)‖
        ≤ ‖(∑ i ∈ J, d i) (Q x - y)‖ + ‖y - Q x‖ := norm_add_le _ _
      _ ≤ ‖∑ i ∈ J, d i‖ * ‖Q x - y‖ + ‖Q x - y‖ := by
          rw [norm_sub_rev y (Q x)]
          gcongr
          exact (∑ i ∈ J, d i).le_opNorm _
      _ ≤ 1 * ‖Q x - y‖ + ‖Q x - y‖ := by
          gcongr
          exact (hsum_proj J).norm_le_one
      _ = 2 * dist (Q x) y := by rw [dist_eq_norm]; ring
      _ < 2 * (ε / 2) := by gcongr
      _ = ε := by ring
  have hd_le_Q : ∀ i : I, d i ≤ Q := by
    intro i
    refine ((hd i).le_iff_mul_eq hQ_proj).mpr ?_
    have hQd : Q * d i = d i := by
      ext1 x
      exact Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure L₀ (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩))
    have h := congrArg star hQd
    simpa [star_mul, hQ_proj.sa.star_eq, (hd i).sa.star_eq] using h
  have hQ_le : ∀ P : K →L[ℂ] K, IsProj P → (∀ i : I, d i ≤ P) → Q ≤ P := by
    intro P hP hdi
    refine (hQ_proj.le_iff_mul_eq hP).mpr ?_
    have hPQ : P * Q = Q := by
      ext1 x
      have hmem : Q x ∈ L := L.starProjection_apply_mem x
      have hsub : L₀ ≤ LinearMap.ker ((1 - P) : K →ₗ[ℂ] K) := by
        refine iSup_le fun i ↦ ?_
        rintro _ ⟨w, rfl⟩
        change (1 - P) (d i w) = 0
        rw [sub_apply, one_apply_eq_self,
          show P (d i w) = d i w from congrArg (fun T : K →L[ℂ] K ↦ T w)
            ((hd i).mul_eq_of_le hP (hdi i)), sub_self]
      have hker_closed : IsClosed ((LinearMap.ker ((1 - P) : K →ₗ[ℂ] K) : Submodule ℂ K) : Set K) :=
        isClosed_singleton.preimage (1 - P).continuous
      have hQ0 : (1 - P) (Q x) = 0 := Submodule.topologicalClosure_minimal L₀ hsub hker_closed hmem
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hQ0
      exact hQ0.symm
    have h := congrArg star hPQ
    simpa [star_mul, hQ_proj.sa.star_eq, hP.sa.star_eq] using h
  refine ⟨Q, hQ_proj, hQ_tend, hd_le_Q, hQ_le, ?_⟩
  intro P hP hdi hne
  have hQP : Q ≤ P := hQ_le P hP hdi
  have hQP_mul : Q * P = Q := (hQ_proj.le_iff_mul_eq hP).mp hQP
  have hPQ_mul : P * Q = Q := hQ_proj.mul_eq_of_le hP hQP
  have hD_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨ξ, hξ⟩ := ContinuousLinearMap.exists_ne_zero hD_ne
  let η : K := (‖(P - Q) ξ‖⁻¹ : ℂ) • (P - Q) ξ
  have hη_norm : ‖η‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hD_proj : IsProj (P - Q) := hP.sub_of_mul_eq hQ_proj hQP_mul
  have hPη : P η = η := by
    have hPD : P * (P - Q) = P - Q := by
      rw [mul_sub, hP.idem, hPQ_mul]
    calc
      P η = (‖(P - Q) ξ‖⁻¹ : ℂ) • ((P * (P - Q)) ξ) := by simp [η, map_smul]
      _ = η := by rw [hPD]
  have hdiη : ∀ i : I, d i η = 0 := fun i ↦ by
    have hdiQ : d i * Q = d i := ((hd i).le_iff_mul_eq hQ_proj).mp (hd_le_Q i)
    have hdiP : d i * P = d i := ((hd i).le_iff_mul_eq hP).mp (hdi i)
    have hdiD : d i * (P - Q) = 0 := by rw [mul_sub, hdiP, hdiQ, sub_self]
    calc
      d i η = (‖(P - Q) ξ‖⁻¹ : ℂ) • ((d i * (P - Q)) ξ) := by simp [η, map_smul]
      _ = 0 := by rw [hdiD]; simp
  exact ⟨η, hη_norm, hPη, hdiη⟩

private lemma norm_sq_le_mul_re_inner_of_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {S : K →L[ℂ] K} {R : ℝ}
    (_hR : 0 ≤ R) (hS0 : 0 ≤ S) (hSR : S ≤ (R : ℝ) • (1 : K →L[ℂ] K)) (v : K) :
    ‖S v‖ ^ 2 ≤ R * (⟪v, S v⟫_ℂ).re := by
  have hS_sa : IsSelfAdjoint S := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hspec : ∀ t ∈ spectrum ℝ S, 0 ≤ t ∧ t ≤ R := by
    intro t ht
    refine ⟨?_, ?_⟩
    · exact QuasispectrumRestricts.nnreal_iff.mp (sub_zero S ▸ hS0.spectrumRestricts) t
        (by rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl ht)
    · have hnn : (0 : K →L[ℂ] K) ≤ (R : ℝ) • (1 : K →L[ℂ] K) - S := sub_nonneg.mpr hSR
      have hsub : cfc (fun s : ℝ ↦ R - s) S = (R : ℝ) • (1 : K →L[ℂ] K) - S := by
        rw [cfc_sub (fun _ : ℝ ↦ R) (fun s : ℝ ↦ s) S continuousOn_const continuousOn_id,
          cfc_const R S hS_sa, cfc_id' ℝ S hS_sa]
        exact congrArg (· - S) (Algebra.algebraMap_eq_smul_one R)
      have hle' := (cfc_le_iff (fun _ : ℝ ↦ (0 : ℝ)) (fun s : ℝ ↦ R - s) S
        continuousOn_const (continuousOn_const.sub continuousOn_id)).mp
        (by rw [show cfc (fun _ : ℝ ↦ (0 : ℝ)) S = 0 from cfc_zero ℝ S, hsub]; exact hnn) t ht
      linarith
  have hsq_le : S * S ≤ (R : ℝ) • S := by
    have h1 : cfc (fun s : ℝ ↦ s * s) S = S * S := by
      rw [cfc_mul (fun s : ℝ ↦ s) (fun s : ℝ ↦ s) S continuousOn_id continuousOn_id, cfc_id' ℝ S hS_sa]
    have h2 : cfc (fun s : ℝ ↦ R * s) S = (R : ℝ) • S := by
      rw [cfc_const_mul R (fun s : ℝ ↦ s) S continuousOn_id, cfc_id' ℝ S hS_sa]
    rw [← h1, ← h2]
    exact (cfc_le_iff (fun s : ℝ ↦ s * s) (fun s : ℝ ↦ R * s) S
      (continuousOn_id.mul continuousOn_id) (continuousOn_const.mul continuousOn_id)).mpr
      fun t ht ↦ by
        obtain ⟨ht0, htR⟩ := hspec t ht
        nlinarith
  have hpos : ((R : ℝ) • S - S * S).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hsq_le)
  have hnn : 0 ≤ (⟪v, ((R : ℝ) • S - S * S) v⟫_ℂ).re := hpos.re_inner_nonneg_right v
  rw [sub_apply, inner_sub_right, Complex.sub_re] at hnn
  have hRS : (⟪v, ((R : ℝ) • S) v⟫_ℂ).re = R * (⟪v, S v⟫_ℂ).re := by
    change (⟪v, (R : ℝ) • S v⟫_ℂ).re = _
    rw [← Complex.coe_smul, inner_smul_right]
    simp [Complex.mul_re]
  have hSS : (⟪v, (S * S) v⟫_ℂ).re = ‖S v‖ ^ 2 := by
    have hi : ⟪S v, S v⟫_ℂ = ⟪v, (S * S) v⟫_ℂ := by
      rw [isSelfAdjoint_inner_left_eq_right hS_sa v (S v)]; rfl
    have hc : ((‖S v‖ ^ 2 : ℝ) : ℂ) = ⟪S v, S v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hr := congrArg Complex.re (hc.trans hi)
    rw [Complex.ofReal_re] at hr
    exact hr.symm
  rw [hRS, hSS] at hnn
  linarith

/-- **Vigier's theorem for sequences.** A bounded increasing sequence of self-adjoint operators
converges in the strong operator topology to a self-adjoint operator. -/
theorem tendsto_monotone_selfAdjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T : ℕ → K →L[ℂ] K) {C : ℝ}
    (hT_sa : ∀ n : ℕ, IsSelfAdjoint (T n))
    (hT_mono : Monotone T)
    (hT_le : ∀ n : ℕ, T n ≤ (C : ℝ) • (1 : K →L[ℂ] K)) :
    ∃ Tlim : K →L[ℂ] K,
      IsSelfAdjoint Tlim ∧
      (∀ v : K, Tendsto (fun n : ℕ ↦ T n v) atTop (nhds (Tlim v))) ∧
      (∀ n : ℕ, T n ≤ Tlim) ∧
      Tlim ≤ (C : ℝ) • (1 : K →L[ℂ] K) ∧
      (∀ M₀ : Set (K →L[ℂ] K), (∀ n : ℕ, T n ∈ Set.centralizer M₀) → Tlim ∈ Set.centralizer M₀) := by
  by_cases hnt : Nontrivial K
  swap
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨0, IsSelfAdjoint.zero _,
      fun v ↦ by simp [Subsingleton.elim (T _ v) 0, Subsingleton.elim ((0 : K →L[ℂ] K) v) 0],
      fun n ↦ by rw [Subsingleton.elim (T n) 0],
      by rw [Subsingleton.elim ((C : ℝ) • (1 : K →L[ℂ] K)) 0],
      fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  have h0_le_C : 0 ≤ C + ‖T 0‖ := by
    have h1 : (-‖T 0‖ : ℝ) • (1 : K →L[ℂ] K) ≤ T 0 := by
      have hpos : (T 0 - (-‖T 0‖ : ℝ) • (1 : K →L[ℂ] K)).IsPositive := by
        refine (ContinuousLinearMap.isPositive_def'.mpr ⟨(hT_sa 0).sub ?_, fun v ↦ ?_⟩)
        · rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
        · change 0 ≤ (⟪T 0 v - (-‖T 0‖ : ℝ) • v, v⟫_ℂ).re
          rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.sub_re]
          have h1' : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast
          have h2' : |(⟪T 0 v, v⟫_ℂ).re| ≤ ‖T 0‖ * ‖v‖ ^ 2 := by
            calc
              |(⟪T 0 v, v⟫_ℂ).re| ≤ ‖⟪T 0 v, v⟫_ℂ‖ := Complex.abs_re_le_norm _
              _ ≤ ‖T 0 v‖ * ‖v‖ := norm_inner_le_norm _ _
              _ ≤ (‖T 0‖ * ‖v‖) * ‖v‖ := by gcongr; exact (T 0).le_opNorm v
              _ = ‖T 0‖ * ‖v‖ ^ 2 := by ring
          have h3' := (abs_le.mp h2').1
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1']
          nlinarith
      exact sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
    have h2 : (-‖T 0‖ : ℝ) • (1 : K →L[ℂ] K) ≤ (C : ℝ) • (1 : K →L[ℂ] K) := h1.trans (hT_le 0)
    obtain ⟨v, hv⟩ := exists_ne (0 : K)
    have hpos : ((C : ℝ) • (1 : K →L[ℂ] K) - (-‖T 0‖ : ℝ) • (1 : K →L[ℂ] K)).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h2)
    have hnn : 0 ≤ (⟪v, ((C : ℝ) • (1 : K →L[ℂ] K) - (-‖T 0‖ : ℝ) • (1 : K →L[ℂ] K)) v⟫_ℂ).re :=
      hpos.re_inner_nonneg_right v
    rw [sub_apply, inner_sub_right, Complex.sub_re] at hnn
    have hvv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hre : ∀ r : ℝ, (⟪v, ((r : ℝ) • (1 : K →L[ℂ] K)) v⟫_ℂ).re = r * ‖v‖ ^ 2 := fun r ↦ by
      have hv2 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      change (⟪v, r • v⟫_ℂ).re = _
      rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv2]
    rw [hre C, hre (-‖T 0‖)] at hnn
    nlinarith
  let R : ℝ := C + ‖T 0‖
  have hR_nn : 0 ≤ R := h0_le_C
  let S : ℕ → K →L[ℂ] K := fun n ↦ T n + (‖T 0‖ : ℝ) • (1 : K →L[ℂ] K)
  have hS_sa : ∀ n : ℕ, IsSelfAdjoint (S n) := fun n ↦
    (hT_sa n).add (by rw [IsSelfAdjoint, star_smul, star_trivial, star_one])
  have hS_mono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun {m n} hmn ↦
    ContinuousLinearMap.le_def.mpr (by
      rw [show S n - S m = T n - T m by dsimp [S]; abel]
      exact ContinuousLinearMap.le_def.mp (hT_mono hmn))
  have hS0 : ∀ n : ℕ, (0 : K →L[ℂ] K) ≤ S n := fun n ↦ by
    have h1 : (0 : K →L[ℂ] K) ≤ S 0 := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨hS_sa 0, fun v ↦ ?_⟩
      change 0 ≤ (⟪T 0 v + ‖T 0‖ • v, v⟫_ℂ).re
      rw [inner_add_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.add_re]
      have h1' : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h2' : |(⟪T 0 v, v⟫_ℂ).re| ≤ ‖T 0‖ * ‖v‖ ^ 2 := by
        calc
          |(⟪T 0 v, v⟫_ℂ).re| ≤ ‖⟪T 0 v, v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖T 0 v‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖T 0‖ * ‖v‖) * ‖v‖ := by gcongr; exact (T 0).le_opNorm v
          _ = ‖T 0‖ * ‖v‖ ^ 2 := by ring
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1']
      linarith [(abs_le.mp h2').1]
    exact h1.trans (hS_mono (Nat.zero_le n))
  have hS_le : ∀ n : ℕ, S n ≤ (R : ℝ) • (1 : K →L[ℂ] K) := fun n ↦
    ContinuousLinearMap.le_def.mpr (by
      rw [show (R : ℝ) • (1 : K →L[ℂ] K) - S n = (C : ℝ) • (1 : K →L[ℂ] K) - T n by
        dsimp [S, R]; rw [add_smul]; abel]
      exact ContinuousLinearMap.le_def.mp (hT_le n))
  have hS_norm_le : ∀ n : ℕ, ‖S n‖ ≤ R := fun n ↦ by
    have hR1 : ‖(R : ℝ) • (1 : K →L[ℂ] K)‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg hR_nn]
      exact mul_le_of_le_one_right hR_nn ContinuousLinearMap.norm_id_le
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hS_le n) (hS0 n)).trans hR1
  have hS_cauchy : ∀ v : K, CauchySeq fun n : ℕ ↦ S n v := by
    intro v
    have hmono : Monotone fun n : ℕ ↦ (⟪v, S n v⟫_ℂ).re := fun m n hmn ↦ by
      have hpos : (S n - S m).IsPositive :=
        ContinuousLinearMap.le_def.mp (hS_mono hmn)
      have hnn : 0 ≤ (⟪v, (S n - S m) v⟫_ℂ).re := hpos.re_inner_nonneg_right v
      rw [sub_apply, inner_sub_right, Complex.sub_re] at hnn
      linarith
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ (⟪v, S n v⟫_ℂ).re) := by
      refine ⟨R * ‖v‖ ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      calc
        (⟪v, S n v⟫_ℂ).re ≤ ‖⟪v, S n v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖S n v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖S n‖ * ‖v‖) := by gcongr; exact (S n).le_opNorm v
        _ ≤ ‖v‖ * (R * ‖v‖) := by gcongr; exact hS_norm_le n
        _ = R * ‖v‖ ^ 2 := by ring
    have ht := tendsto_atTop_ciSup hmono hbdd
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hR0 : R = 0
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      rw [dist_eq_norm]
      have hm0 : S m = 0 := norm_eq_zero.mp (le_antisymm (hR0 ▸ hS_norm_le m) (norm_nonneg _))
      have hn0 : S n = 0 := norm_eq_zero.mp (le_antisymm (hR0 ▸ hS_norm_le n) (norm_nonneg _))
      simpa [hm0, hn0] using hε
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε ^ 2 / (2 * R)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖S m v - S n v‖ ^ 2 < ε ^ 2 := by
        rcases le_total m n with hmn | hnm
        · rw [norm_sub_rev]
          have hdiff0 : (0 : K →L[ℂ] K) ≤ S n - S m := ContinuousLinearMap.le_def.mpr (by
            simpa using ContinuousLinearMap.le_def.mp (hS_mono hmn))
          have hdiffR : S n - S m ≤ (R : ℝ) • (1 : K →L[ℂ] K) :=
            ContinuousLinearMap.le_def.mpr (by
              rw [show (R : ℝ) • (1 : K →L[ℂ] K) - (S n - S m) =
                ((R : ℝ) • (1 : K →L[ℂ] K) - S n) + S m by abel]
              exact (ContinuousLinearMap.le_def.mp (hS_le n)).add
                (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS0 m)))
          have hbd := norm_sq_le_mul_re_inner_of_le hR_nn hdiff0 hdiffR v
          rw [sub_apply, inner_sub_right, Complex.sub_re] at hbd
          have hm1 := abs_lt.mp (by simpa [Real.dist_eq] using hN m hm)
          have hn1 := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
          have hRmul : R * (ε ^ 2 / R) = ε ^ 2 := mul_div_cancel₀ _ hR_pos.ne'
          have hdiff_lt : (⟪v, (S n) v⟫_ℂ).re - (⟪v, (S m) v⟫_ℂ).re < ε ^ 2 / R := by
            have : ε ^ 2 / (2 * R) + ε ^ 2 / (2 * R) = ε ^ 2 / R := by field_simp [hR_pos.ne']; ring
            linarith
          have hmul_lt := mul_lt_mul_of_pos_left hdiff_lt hR_pos
          rw [hRmul] at hmul_lt
          linarith
        · have hdiff0 : (0 : K →L[ℂ] K) ≤ S m - S n := ContinuousLinearMap.le_def.mpr (by
            simpa using ContinuousLinearMap.le_def.mp (hS_mono hnm))
          have hdiffR : S m - S n ≤ (R : ℝ) • (1 : K →L[ℂ] K) :=
            ContinuousLinearMap.le_def.mpr (by
              rw [show (R : ℝ) • (1 : K →L[ℂ] K) - (S m - S n) =
                ((R : ℝ) • (1 : K →L[ℂ] K) - S m) + S n by abel]
              exact (ContinuousLinearMap.le_def.mp (hS_le m)).add
                (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS0 n)))
          have hbd := norm_sq_le_mul_re_inner_of_le hR_nn hdiff0 hdiffR v
          rw [sub_apply, inner_sub_right, Complex.sub_re] at hbd
          have hm1 := abs_lt.mp (by simpa [Real.dist_eq] using hN m hm)
          have hn1 := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
          have hRmul : R * (ε ^ 2 / R) = ε ^ 2 := mul_div_cancel₀ _ hR_pos.ne'
          have hdiff_lt : (⟪v, (S m) v⟫_ℂ).re - (⟪v, (S n) v⟫_ℂ).re < ε ^ 2 / R := by
            have : ε ^ 2 / (2 * R) + ε ^ 2 / (2 * R) = ε ^ 2 / R := by field_simp [hR_pos.ne']; ring
            linarith
          have hmul_lt := mul_lt_mul_of_pos_left hdiff_lt hR_pos
          rw [hRmul] at hmul_lt
          linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hS_lim : ∀ v : K, ∃ y : K, Tendsto (fun n : ℕ ↦ S n v) atTop (nhds y) := fun v ↦
    cauchySeq_tendsto_of_complete (hS_cauchy v)
  let SlimFun : K → K := fun v ↦ (hS_lim v).choose
  have hSlim_tend : ∀ v : K, Tendsto (fun n : ℕ ↦ S n v) atTop (nhds (SlimFun v)) := fun v ↦
    (hS_lim v).choose_spec
  let Slim : K →L[ℂ] K :=
    ({ toFun := SlimFun
       map_add' := fun u v ↦ by
         have h1 := hSlim_tend (u + v)
         have h2 := (hSlim_tend u).add (hSlim_tend v)
         simp_rw [← map_add] at h2
         exact tendsto_nhds_unique h1 h2
       map_smul' := fun c v ↦ by
         have h1 := hSlim_tend (c • v)
         have h2 := (hSlim_tend v).const_smul c
         simp_rw [← map_smul] at h2
         exact tendsto_nhds_unique h1 h2 } : K →ₗ[ℂ] K).mkContinuous R fun v ↦ by
      have ht : Tendsto (fun n : ℕ ↦ ‖S n v‖) atTop (nhds ‖SlimFun v‖) :=
        continuous_norm.continuousAt.tendsto.comp (hSlim_tend v)
      exact le_of_tendsto ht (Eventually.of_forall fun n ↦
        ((S n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hS_norm_le n) (norm_nonneg v)))
  let Tlim : K →L[ℂ] K := Slim - (‖T 0‖ : ℝ) • (1 : K →L[ℂ] K)
  have hT_tend : ∀ v : K, Tendsto (fun n : ℕ ↦ T n v) atTop (nhds (Tlim v)) := fun v ↦ by
    have h := (hSlim_tend v).sub (tendsto_const_nhds (x := (‖T 0‖ : ℝ) • v))
    have heq : (fun n : ℕ ↦ S n v - ‖T 0‖ • v) = fun n ↦ T n v := by
      ext n; simp [S, add_apply, smul_apply]
    rw [heq] at h
    have heq_lim : SlimFun v - (‖T 0‖ : ℝ) • v = Tlim v := rfl
    rwa [heq_lim] at h
  have hTlim_sa : IsSelfAdjoint Tlim := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    have h1 : Tendsto (fun n : ℕ ↦ ⟪T n u, v⟫_ℂ) atTop (nhds ⟪Tlim u, v⟫_ℂ) :=
      ((hT_tend u).inner tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ ⟪u, T n v⟫_ℂ) atTop (nhds ⟪u, Tlim v⟫_ℂ) :=
      (tendsto_const_nhds.inner (hT_tend v))
    have heq : ∀ n : ℕ, ⟪T n u, v⟫_ℂ = ⟪u, T n v⟫_ℂ := fun n ↦
      isSelfAdjoint_inner_left_eq_right (hT_sa n) u v
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨Tlim, hTlim_sa, hT_tend, ?_, ?_, ?_⟩
  · intro n
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨hTlim_sa.sub (hT_sa n), fun v ↦ ?_⟩
    have h1 : Tendsto (fun k : ℕ ↦ (⟪T k v - T n v, v⟫_ℂ).re) atTop
        (nhds (⟪Tlim v - T n v, v⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (((hT_tend v).sub tendsto_const_nhds).inner tendsto_const_nhds)
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have hpos : (T k - T n).IsPositive := ContinuousLinearMap.le_def.mp (hT_mono hk)
    exact hpos.re_inner_nonneg_left v
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(by rw [IsSelfAdjoint, star_smul, star_trivial, star_one] :
      IsSelfAdjoint ((C : ℝ) • (1 : K →L[ℂ] K))).sub hTlim_sa, fun v ↦ ?_⟩
    have h1 : Tendsto (fun k : ℕ ↦ (⟪C • v - T k v, v⟫_ℂ).re) atTop
        (nhds (⟪C • v - Tlim v, v⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub (hT_tend v)).inner tendsto_const_nhds)
    refine ge_of_tendsto h1 (Eventually.of_forall fun k ↦ ?_)
    have hpos : ((C : ℝ) • (1 : K →L[ℂ] K) - T k).IsPositive :=
      ContinuousLinearMap.le_def.mp (hT_le k)
    exact hpos.re_inner_nonneg_left v
  · intro M₀ hM₀ a ha
    ext1 v
    have h1 : Tendsto (fun n : ℕ ↦ a (T n v)) atTop (nhds (a (Tlim v))) :=
      a.continuous.continuousAt.tendsto.comp (hT_tend v)
    have h2 : Tendsto (fun n : ℕ ↦ T n (a v)) atTop (nhds (Tlim (a v))) := hT_tend (a v)
    have heq : ∀ n : ℕ, a (T n v) = T n (a v) := fun n ↦
      congrArg (fun X : K →L[ℂ] K ↦ X v) (hM₀ n a ha)
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

end ProjectionsAndVigier

section SpectralApproximation

/-- Continuous ramp approximating the indicator function of `(t, ∞)` from below. -/
def rampFun (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 (((k : ℝ) + 1) * (s - t)))

lemma continuous_rampFun (t : ℝ) (k : ℕ) : Continuous (rampFun t k) := by
  unfold rampFun; fun_prop

lemma rampFun_nonneg (t : ℝ) (k : ℕ) (s : ℝ) : 0 ≤ rampFun t k s :=
  le_min zero_le_one (le_max_left _ _)

lemma rampFun_le_one (t : ℝ) (k : ℕ) (s : ℝ) : rampFun t k s ≤ 1 :=
  min_le_left _ _

lemma rampFun_mono (t : ℝ) {k m : ℕ} (hkm : k ≤ m) (s : ℝ) :
    rampFun t k s ≤ rampFun t m s := by
  unfold rampFun
  by_cases hs : t ≤ s
  · refine min_le_min le_rfl (max_le_max le_rfl ?_)
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkm
    exact mul_le_mul_of_nonneg_right hkm' (sub_nonneg.mpr hs)
  · have hlt : s - t < 0 := sub_neg.mpr (lt_of_not_ge hs)
    have hk0 : ((k : ℝ) + 1) * (s - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlt.le
    have hm0 : ((m : ℝ) + 1) * (s - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlt.le
    rw [max_eq_left hk0, max_eq_left hm0]

private lemma rampFun_mul_diff_le (t : ℝ) {k m : ℕ} (_hkm : k ≤ m) (s : ℝ) :
    |rampFun t k s - rampFun t k s * rampFun t m s| ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
  have hk_nn : 0 ≤ rampFun t k s := rampFun_nonneg t k s
  have hm_le : rampFun t m s ≤ 1 := rampFun_le_one t m s
  have hd_nn : 0 ≤ rampFun t k s * (1 - rampFun t m s) :=
    mul_nonneg hk_nn (sub_nonneg.mpr hm_le)
  have heq : rampFun t k s - rampFun t k s * rampFun t m s =
      rampFun t k s * (1 - rampFun t m s) := by ring
  rw [heq, abs_of_nonneg hd_nn]
  by_cases hs1 : s ≤ t
  · have hk0 : rampFun t k s = 0 := by
      unfold rampFun
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs1)),
        min_eq_right zero_le_one]
    rw [hk0, zero_mul]
    positivity
  · by_cases hs2 : 1 ≤ ((m : ℝ) + 1) * (s - t)
    · have hm1 : rampFun t m s = 1 := by
        unfold rampFun
        rw [max_eq_right (zero_le_one.trans hs2), min_eq_left hs2]
      rw [hm1, sub_self, mul_zero]
      positivity
    · have hst : 0 < s - t := sub_pos.mpr (lt_of_not_ge hs1)
      have hst_le : s - t ≤ 1 / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hkle : rampFun t k s ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
        calc
          rampFun t k s ≤ max 0 (((k : ℝ) + 1) * (s - t)) := min_le_right _ _
          _ = ((k : ℝ) + 1) * (s - t) := max_eq_right (mul_nonneg (by positivity) hst.le)
          _ ≤ ((k : ℝ) + 1) * (1 / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hst_le (by positivity)
          _ = ((k : ℝ) + 1) / ((m : ℝ) + 1) := by ring
      have h1m : 1 - rampFun t m s ≤ 1 := by linarith [rampFun_nonneg t m s]
      exact (mul_le_of_le_one_right hk_nn h1m).trans hkle

/-- For a positive contraction `x ∈ Set.centralizer M₀`, the operators `cfc (rampFun t k) x`
converge strongly to the spectral projection for `(t, ∞)`, which lies in `Set.centralizer M₀`. -/
lemma exists_spectral_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {M₀ : Set (K →L[ℂ] K)} {x : K →L[ℂ] K}
    (hx_mem : x ∈ Set.centralizer M₀) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (t : ℝ) :
    ∃ p : K →L[ℂ] K,
      IsProj p ∧ p ∈ Set.centralizer M₀ ∧
      (∀ k : ℕ, cfc (rampFun t k) x ≤ p) ∧
      (∀ v : K, Tendsto (fun k : ℕ ↦ cfc (rampFun t k) x v) atTop (nhds (p v))) ∧
      (∀ T : K →L[ℂ] K, x * T = T * x → p * T = T * p) := by
  have hx_sa : IsSelfAdjoint x := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx0).isSelfAdjoint
  let A : ℕ → K →L[ℂ] K := fun k ↦ cfc (rampFun t k) x
  have hA_sa : ∀ k : ℕ, IsSelfAdjoint (A k) := fun k ↦ cfc_predicate (rampFun t k) x
  have hA_mono : Monotone A := fun k m hkm ↦
    (cfc_le_iff (rampFun t k) (rampFun t m) x (continuous_rampFun t k).continuousOn
      (continuous_rampFun t m).continuousOn).mpr fun s _ ↦ rampFun_mono t hkm s
  have hA_le : ∀ k : ℕ, A k ≤ (1 : ℝ) • (1 : K →L[ℂ] K) := fun k ↦ by
    rw [one_smul, ← cfc_one ℝ x hx_sa]
    exact (cfc_le_iff (rampFun t k) (fun _ ↦ (1 : ℝ)) x (continuous_rampFun t k).continuousOn
      continuousOn_const).mpr fun s _ ↦ rampFun_le_one t k s
  have hA_comm_M₀ : ∀ k : ℕ, A k ∈ Set.centralizer M₀ := fun k a ha ↦
    (hx_sa.commute_cfc (hx_mem a ha).symm (rampFun t k)).eq.symm
  obtain ⟨p, hp_sa, hp_tend, hp_ge, hp_le, hp_comm⟩ :=
    tendsto_monotone_selfAdjoint A hA_sa hA_mono hA_le
  have hA_mul_p : ∀ k : ℕ, A k * p = A k := by
    intro k
    ext1 v
    have ht1 : Tendsto (fun m : ℕ ↦ (A k * A m) v) atTop (nhds ((A k * p) v)) :=
      (A k).continuous.continuousAt.tendsto.comp (hp_tend v)
    have ht2 : Tendsto (fun m : ℕ ↦ ‖A k v - (A k * A m) v‖) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun m : ℕ ↦ (((k : ℝ) + 1) / ((m : ℝ) + 1)) * ‖v‖) ?_ ?_
      · filter_upwards [eventually_ge_atTop k] with m hkm
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hdiff : A k - A k * A m =
            cfc (fun s : ℝ ↦ rampFun t k s - rampFun t k s * rampFun t m s) x := by
          rw [cfc_sub (rampFun t k) (fun s ↦ rampFun t k s * rampFun t m s) x
            (continuous_rampFun t k).continuousOn
            ((continuous_rampFun t k).mul (continuous_rampFun t m)).continuousOn,
            cfc_mul (rampFun t k) (rampFun t m) x (continuous_rampFun t k).continuousOn
              (continuous_rampFun t m).continuousOn]
        have hnorm : ‖A k - A k * A m‖ ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
          rw [hdiff]
          exact norm_cfc_le (by positivity) fun s _ ↦ rampFun_mul_diff_le t hkm s
        exact ((A k - A k * A m).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
      · have h0 : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / ((m : ℝ) + 1))) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 := (h0.const_mul ((k : ℝ) + 1)).mul_const ‖v‖
        simpa [div_eq_mul_inv] using h1
    have ht3 : Tendsto (fun m : ℕ ↦ (A k * A m) v) atTop (nhds (A k v)) := by
      rw [Metric.tendsto_atTop] at ht2 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := ht2 ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      simpa [Real.dist_eq, dist_eq_norm, norm_sub_rev] using hN m hm
    exact tendsto_nhds_unique ht1 ht3
  have hp_idem : p * p = p := by
    have hp_mul_A : ∀ k : ℕ, p * A k = A k := fun k ↦ by
      have h := congrArg star (hA_mul_p k)
      simpa [star_mul, hp_sa.star_eq, (hA_sa k).star_eq] using h
    ext1 v
    have h1 : Tendsto (fun k : ℕ ↦ p (A k v)) atTop (nhds (p (p v))) :=
      p.continuous.continuousAt.tendsto.comp (hp_tend v)
    have h2 : Tendsto (fun k : ℕ ↦ A k v) atTop (nhds (p v)) := hp_tend v
    have heq : ∀ k : ℕ, p (A k v) = A k v := fun k ↦
      congrArg (fun T : K →L[ℂ] K ↦ T v) (hp_mul_A k)
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨p, ⟨hp_sa, hp_idem⟩, hp_comm M₀ hA_comm_M₀, hp_ge, hp_tend, fun T hT ↦ ?_⟩
  exact (hp_comm {T} (fun k _ hmem ↦ by
    rw [Set.mem_singleton_iff.mp hmem]
    exact (hx_sa.commute_cfc hT (rampFun t k)).eq.symm) T (Set.mem_singleton T)).symm

/-- Real-valued Riemann-sum bounds for `rampFun` on `[0, 1]`. -/
private lemma ramp_sum_bounds {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : N ≤ k) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ s - (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s ∧
    s - (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s ≤ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let m : ℕ := Nat.floor ((N : ℝ) * s)
  have hlo : (m : ℝ) ≤ (N : ℝ) * s := Nat.floor_le (by positivity)
  have hhi : (N : ℝ) * s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_N : m ≤ N := Nat.floor_le_of_le (by nlinarith)
  have hsum_upper : ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s ≤ (N : ℝ) * s := by
    have hsplit : ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s ≤
        ∑ j ∈ (Finset.Ico 1 N).filter (· ≤ m), rampFun ((j : ℝ) / (N : ℝ)) k s := by
      refine le_of_eq (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjf ↦ ?_).symm
      have hmj : m < j := Nat.lt_of_not_ge fun hle ↦ hjf (Finset.mem_filter.mpr ⟨hj, hle⟩)
      have hmj' : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmj
      have hsj : s ≤ (j : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hN_pos]; linarith
      unfold rampFun
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsj)),
        min_eq_right zero_le_one]
    refine hsplit.trans ?_
    by_cases hm0 : m = 0
    · have hempty : (Finset.Ico 1 N).filter (· ≤ m) = ∅ := by ext j; simp [hm0]; omega
      rw [hempty, Finset.sum_empty]
      positivity
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsub : (Finset.Ico 1 N).filter (· ≤ m) ⊆ insert m (Finset.Ico 1 m) := by
        intro j hj
        obtain ⟨hj1, hjm⟩ := Finset.mem_filter.mp hj
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj1).1, hlt⟩)
      have h1 : ∑ j ∈ (Finset.Ico 1 N).filter (· ≤ m), rampFun ((j : ℝ) / (N : ℝ)) k s ≤
          ∑ j ∈ insert m (Finset.Ico 1 m), rampFun ((j : ℝ) / (N : ℝ)) k s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rampFun_nonneg _ _ _
      rw [Finset.sum_insert (by simp : m ∉ Finset.Ico 1 m)] at h1
      have h2 : ∑ j ∈ Finset.Ico 1 m, rampFun ((j : ℝ) / (N : ℝ)) k s ≤ (m : ℝ) - 1 := by
        calc
          ∑ j ∈ Finset.Ico 1 m, rampFun ((j : ℝ) / (N : ℝ)) k s
            ≤ ∑ _j ∈ Finset.Ico 1 m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ rampFun_le_one _ _ _
          _ = ((m - 1 : ℕ) : ℝ) := by simp [Nat.card_Ico]
          _ = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos, Nat.cast_one]
      have h3 : rampFun ((m : ℝ) / (N : ℝ)) k s ≤ 1 := rampFun_le_one _ _ _
      linarith
  have hsum_lower : (N : ℝ) * s - 2 ≤ ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s := by
    by_cases hm0 : m = 0
    · have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s :=
        Finset.sum_nonneg fun _ _ ↦ rampFun_nonneg _ _ _
      have hm0' : (m : ℝ) = 0 := by simp [hm0]
      linarith
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsub : Finset.Ico 1 m ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_right hm_le_N
      have h1 : ∑ j ∈ Finset.Ico 1 m, rampFun ((j : ℝ) / (N : ℝ)) k s ≤
          ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rampFun_nonneg _ _ _
      have h2 : ∑ j ∈ Finset.Ico 1 m, rampFun ((j : ℝ) / (N : ℝ)) k s =
          ∑ _j ∈ Finset.Ico 1 m, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
        have hjm' : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
        have hdiff : 1 / (N : ℝ) ≤ s - (j : ℝ) / (N : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN_pos]
          linarith
        have hprod : 1 ≤ ((k : ℝ) + 1) * (s - (j : ℝ) / (N : ℝ)) := by
          have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by
            have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          calc
            (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp [hN_pos.ne']
            _ ≤ ((k : ℝ) + 1) * (s - (j : ℝ) / (N : ℝ)) :=
              mul_le_mul hNk hdiff (by positivity) (by positivity)
        unfold rampFun
        rw [max_eq_right (zero_le_one.trans hprod), min_eq_left hprod]
      have h3 : ∑ _j ∈ Finset.Ico 1 m, (1 : ℝ) = (m : ℝ) - 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
      linarith
  constructor
  · have : (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s ≤ s := by
      rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]; linarith
    linarith
  · have : s - (2 / (N : ℝ)) ≤
        (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s := by
      rw [one_div_mul_eq_div, le_div_iff₀ hN_pos]
      have hmul : (s - 2 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * s - 2 := by field_simp [hN_pos.ne']
      linarith
    linarith

/-- Norm approximation of a positive contraction `x ∈ Set.centralizer M₀` from below by a
finite positive linear combination of projections in `Set.centralizer M₀`. -/
theorem approx_pos_contraction_by_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {M₀ : Set (K →L[ℂ] K)} {x : K →L[ℂ] K}
    (hx_mem : x ∈ Set.centralizer M₀) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : Finset.Ico 1 N → K →L[ℂ] K,
      (∀ j, IsProj (p j) ∧ p j ∈ Set.centralizer M₀) ∧
      0 ≤ x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, p j ∧
      x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, p j ≤ (2 / (N : ℝ)) • (1 : K →L[ℂ] K) := by
  have hx_sa : IsSelfAdjoint x := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx0).isSelfAdjoint
  have hex : ∀ j : Finset.Ico 1 N, ∃ p : K →L[ℂ] K,
      IsProj p ∧ p ∈ Set.centralizer M₀ ∧
      (∀ k : ℕ, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x ≤ p) ∧
      (∀ v : K, Tendsto (fun k : ℕ ↦ cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x v) atTop (nhds (p v))) := by
    intro j
    obtain ⟨p, hp, hm, hge, ht, _⟩ :=
      exists_spectral_proj hx_mem hx0 hx1 ((j.1 : ℝ) / (N : ℝ))
    exact ⟨p, hp, hm, hge, ht⟩
  choose p hp_proj hp_mem hp_ge hp_tend using hex
  have hspec : ∀ s ∈ spectrum ℝ x, 0 ≤ s ∧ s ≤ 1 := by
    intro s hs
    refine ⟨QuasispectrumRestricts.nnreal_iff.mp (sub_zero x ▸ hx0.spectrumRestricts) s
      (by rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hs), ?_⟩
    have hnn : (0 : K →L[ℂ] K) ≤ (1 : K →L[ℂ] K) - x := sub_nonneg.mpr hx1
    have hsub : cfc (fun t : ℝ ↦ (1 : ℝ) - t) x = (1 : K →L[ℂ] K) - x := by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) x continuousOn_const continuousOn_id,
        cfc_const 1 x hx_sa, cfc_id' ℝ x hx_sa]
      simp
    have hle := (cfc_le_iff (fun _ : ℝ ↦ (0 : ℝ)) (fun t : ℝ ↦ (1 : ℝ) - t) x
      continuousOn_const (continuousOn_const.sub continuousOn_id)).mp
      (by rw [show cfc (fun _ : ℝ ↦ (0 : ℝ)) x = 0 from cfc_zero ℝ x, hsub]; exact hnn) s hs
    linarith
  have hc_sum_all : ∀ k : ℕ, Continuous (fun s : ℝ ↦ ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s) := by
    intro k
    induction (Finset.Ico 1 N) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (continuous_rampFun _ _).add ih
  have hsum_cfc : ∀ k : ℕ,
      cfc (fun s : ℝ ↦ s - (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s) x =
      x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x := by
    intro k
    have hc_sum := hc_sum_all k
    have hcfc_finset : ∀ (t : Finset ℕ),
        cfc (fun s : ℝ ↦ ∑ j ∈ t, rampFun ((j : ℝ) / (N : ℝ)) k s) x =
        ∑ j ∈ t, cfc (rampFun ((j : ℝ) / (N : ℝ)) k) x := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a u hau ih =>
        have hcu : Continuous (fun s : ℝ ↦ ∑ j ∈ u, rampFun ((j : ℝ) / (N : ℝ)) k s) := by
          clear ih hau
          induction u using Finset.induction_on with
          | empty => simp [continuous_const]
          | insert b v hbv ihv =>
            simp_rw [Finset.sum_insert hbv]
            exact (continuous_rampFun _ _).add ihv
        simp_rw [Finset.sum_insert hau]
        rw [cfc_add x (rampFun ((a : ℝ) / (N : ℝ)) k) _
          (continuous_rampFun _ _).continuousOn hcu.continuousOn, ih]
    rw [cfc_sub (fun s : ℝ ↦ s) (fun s : ℝ ↦ (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s) x
        continuousOn_id (continuousOn_const.mul hc_sum.continuousOn),
      cfc_id' ℝ x hx_sa,
      cfc_const_mul (1 / (N : ℝ)) (fun s : ℝ ↦ ∑ j ∈ Finset.Ico 1 N, rampFun ((j : ℝ) / (N : ℝ)) k s) x hc_sum.continuousOn,
      hcfc_finset (Finset.Ico 1 N)]
    rw [← Finset.sum_attach (Finset.Ico 1 N)
      (fun j ↦ cfc (rampFun ((j : ℝ) / (N : ℝ)) k) x)]
    rfl
  have hlo_k : ∀ k : ℕ, N ≤ k →
      (0 : K →L[ℂ] K) ≤ x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x := by
    intro k hk
    rw [← hsum_cfc k, ← cfc_zero ℝ x]
    exact (cfc_le_iff _ _ x continuousOn_const
      (continuousOn_id.sub (continuousOn_const.mul (hc_sum_all k).continuousOn))).mpr
      fun s hs ↦ (ramp_sum_bounds hN hk (hspec s hs).1 (hspec s hs).2).1
  have hhi_k : ∀ k : ℕ, N ≤ k →
      x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x ≤
      (2 / (N : ℝ)) • (1 : K →L[ℂ] K) := by
    intro k hk
    rw [← hsum_cfc k]
    have hconst : cfc (fun _ : ℝ ↦ (2 / (N : ℝ) : ℝ)) x = (2 / (N : ℝ)) • (1 : K →L[ℂ] K) := by
      rw [cfc_const (2 / (N : ℝ)) x hx_sa, Algebra.algebraMap_eq_smul_one]
    rw [← hconst]
    exact (cfc_le_iff _ _ x
      (continuousOn_id.sub (continuousOn_const.mul (hc_sum_all k).continuousOn))
      continuousOn_const).mpr
      fun s hs ↦ (ramp_sum_bounds hN hk (hspec s hs).1 (hspec s hs).2).2
  have hPsum_sa : IsSelfAdjoint (∑ j : Finset.Ico 1 N, p j) :=
    isSelfAdjoint_sum _ fun j _ ↦ (hp_proj j).sa
  have hD_sa : IsSelfAdjoint (x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, p j) :=
    hx_sa.sub (by rw [IsSelfAdjoint, star_smul, star_trivial, hPsum_sa.star_eq])
  have hD_tend : ∀ v : K, Tendsto
      (fun k : ℕ ↦ (x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x) v)
      atTop (nhds ((x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, p j) v)) := by
    intro v
    have hsum_t : Tendsto
        (fun k : ℕ ↦ ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x v)
        atTop (nhds (∑ j : Finset.Ico 1 N, p j v)) := by
      clear hsum_cfc hlo_k hhi_k
      induction (Finset.univ : Finset (Finset.Ico 1 N)) using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact (hp_tend a v).add ih
    have h := tendsto_const_nhds (x := x v) |>.sub (hsum_t.const_smul (1 / (N : ℝ)))
    simpa [sub_apply, smul_apply, sum_apply] using h
  refine ⟨p, fun j ↦ ⟨hp_proj j, hp_mem j⟩, ?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hD_sa, fun v ↦ ?_⟩
    have ht : Tendsto (fun k : ℕ ↦ (⟪(x - (1 / (N : ℝ)) •
        ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x) v, v⟫_ℂ).re)
        atTop (nhds (⟪(x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, p j) v, v⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp ((hD_tend v).inner tendsto_const_nhds)
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hlo_k k hk)).re_inner_nonneg_left v
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(by rw [IsSelfAdjoint, star_smul, star_trivial, star_one] :
      IsSelfAdjoint ((2 / (N : ℝ)) • (1 : K →L[ℂ] K))).sub hD_sa, fun v ↦ ?_⟩
    have ht : Tendsto (fun k : ℕ ↦ (⟪(2 / (N : ℝ)) • v -
        (x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x) v, v⟫_ℂ).re)
        atTop (nhds (⟪(2 / (N : ℝ)) • v - (x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, p j) v, v⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub (hD_tend v)).inner tendsto_const_nhds)
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hnn : 0 ≤ (⟪((2 / (N : ℝ)) • (1 : K →L[ℂ] K) -
        (x - (1 / (N : ℝ)) • ∑ j : Finset.Ico 1 N, cfc (rampFun ((j.1 : ℝ) / (N : ℝ)) k) x)) v, v⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr (hhi_k k hk))).re_inner_nonneg_left v
    simpa [sub_apply, smul_apply] using hnn

/-- In any von Neumann algebra `Set.centralizer M₀`, the projections have norm-dense linear span. -/
theorem mem_closure_span_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {M₀ : Set (K →L[ℂ] K)} (hM₀_star : ∀ a ∈ M₀, star a ∈ M₀)
    {y : K →L[ℂ] K} (hy : y ∈ Set.centralizer M₀) :
    y ∈ closure (Submodule.span ℂ {p : K →L[ℂ] K | IsProj p ∧ p ∈ Set.centralizer M₀} : Set (K →L[ℂ] K)) := by
  let PSub : Submodule ℂ (K →L[ℂ] K) :=
    (Submodule.span ℂ {p : K →L[ℂ] K | IsProj p ∧ p ∈ Set.centralizer M₀}).topologicalClosure
  have hpos_mem : ∀ x : K →L[ℂ] K, x ∈ Set.centralizer M₀ → 0 ≤ x → x ∈ PSub := by
    intro x hx hx0
    by_cases hx_zero : x = 0
    · rw [hx_zero]; exact PSub.zero_mem
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_zero
      let x₀ : K →L[ℂ] K := ‖x‖⁻¹ • x
      have hx₀_mem : x₀ ∈ Set.centralizer M₀ := fun a ha ↦ by
        simp [x₀, hx a ha]
      have hx₀_0 : 0 ≤ x₀ := smul_nonneg (inv_nonneg.mpr hnorm_pos.le) hx0
      have hx₀_sa : IsSelfAdjoint x₀ := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx₀_0).isSelfAdjoint
      have : Nontrivial (K →L[ℂ] K) := ⟨⟨x, 0, hx_zero⟩⟩
      have hx₀_1 : x₀ ≤ 1 := by
        rw [← cfc_id' ℝ x₀ hx₀_sa, ← cfc_one ℝ x₀ hx₀_sa]
        refine (cfc_le_iff (fun s : ℝ ↦ s) (fun _ ↦ (1 : ℝ)) x₀ continuousOn_id continuousOn_const).mpr fun s hs ↦ ?_
        have hle : |s| ≤ ‖x₀‖ := spectrum.norm_le_norm_of_mem hs
        have hnx₀ : ‖x₀‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
        linarith [(abs_le.mp hle).2]
      have hx₀_in : x₀ ∈ PSub := by
        change x₀ ∈ closure (Submodule.span ℂ
          {p : K →L[ℂ] K | IsProj p ∧ p ∈ Set.centralizer M₀} : Set (K →L[ℂ] K))
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (half_pos hε)
        let N₁ := N + 1
        have hN₁ : 1 ≤ N₁ := Nat.succ_pos N
        obtain ⟨p, hp, hlo, hhi⟩ := approx_pos_contraction_by_proj hx₀_mem hx₀_0 hx₀_1 hN₁
        let s : K →L[ℂ] K := (1 / (N₁ : ℝ)) • ∑ j : Finset.Ico 1 N₁, p j
        have hs_mem : s ∈ Submodule.span ℂ {p : K →L[ℂ] K | IsProj p ∧ p ∈ Set.centralizer M₀} := by
          dsimp [s]
          rw [← Complex.coe_smul (1 / (N₁ : ℝ))]
          refine Submodule.smul_mem _ _ (sum_mem fun j _ ↦ Submodule.subset_span (hp j))
        have hnorm : ‖x₀ - s‖ ≤ 2 / (N₁ : ℝ) := by
          have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hhi hlo
          have h2 : ‖(2 / (N₁ : ℝ)) • (1 : K →L[ℂ] K)‖ ≤ 2 / (N₁ : ℝ) := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
          exact h1.trans h2
        refine ⟨s, hs_mem, ?_⟩
        rw [dist_eq_norm]
        have hlt : 2 / (N₁ : ℝ) < ε := by
          have h1 : 1 / (N₁ : ℝ) < ε / 2 := by simpa [N₁, Nat.cast_add, Nat.cast_one] using hN_lt
          have h2 : 2 / (N₁ : ℝ) = 2 * (1 / (N₁ : ℝ)) := by ring
          linarith
        exact hnorm.trans_lt hlt
      have heq : x = (‖x‖ : ℂ) • x₀ := by
        rw [Complex.coe_smul]; simp [x₀, smul_smul, hnorm_pos.ne']
      rw [heq]
      exact PSub.smul_mem (‖x‖ : ℂ) hx₀_in
  have hsa_mem : ∀ h : K →L[ℂ] K, h ∈ Set.centralizer M₀ → IsSelfAdjoint h → h ∈ PSub := by
    intro h hh hh_sa
    have hadd_nn : 0 ≤ h + (‖h‖ : ℝ) • (1 : K →L[ℂ] K) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨hh_sa.add (by rw [IsSelfAdjoint, star_smul, star_trivial, star_one]), fun v ↦ ?_⟩
      change 0 ≤ (⟪h v + ‖h‖ • v, v⟫_ℂ).re
      rw [inner_add_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.add_re]
      have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h2 : |(⟪h v, v⟫_ℂ).re| ≤ ‖h‖ * ‖v‖ ^ 2 := by
        calc
          |(⟪h v, v⟫_ℂ).re| ≤ ‖⟪h v, v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖h v‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖h‖ * ‖v‖) * ‖v‖ := by gcongr; exact h.le_opNorm v
          _ = ‖h‖ * ‖v‖ ^ 2 := by ring
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1]
      linarith [(abs_le.mp h2).1]
    have hadd_mem : h + (‖h‖ : ℝ) • (1 : K →L[ℂ] K) ∈ Set.centralizer M₀ := fun a ha ↦ by
      simp [add_mul, mul_add, hh a ha]
    have h1_mem : (1 : K →L[ℂ] K) ∈ PSub :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨isProj_one, fun a _ ↦ by simp⟩)
    have hsplit : h = (h + (‖h‖ : ℝ) • (1 : K →L[ℂ] K)) - (‖h‖ : ℂ) • (1 : K →L[ℂ] K) := by
      rw [Complex.coe_smul]; abel
    rw [hsplit]
    exact PSub.sub_mem (hpos_mem _ hadd_mem hadd_nn) (PSub.smul_mem (‖h‖ : ℂ) h1_mem)
  have hy_star : star y ∈ Set.centralizer M₀ := star_mem_centralizer_of_star_closed hM₀_star hy
  let S₁ : K →L[ℂ] K := (2⁻¹ : ℂ) • (y + star y)
  let S₂ : K →L[ℂ] K := (-(Complex.I * 2⁻¹)) • (y - star y)
  have h2s : star (2⁻¹ : ℂ) = 2⁻¹ := by norm_num [Complex.star_def]
  have hS₁_sa : IsSelfAdjoint S₁ := by
    rw [IsSelfAdjoint]; simp [S₁, star_smul, star_add, h2s, add_comm]
  have hS₂_sa : IsSelfAdjoint S₂ := by
    rw [IsSelfAdjoint]; simp [S₂, star_smul, star_sub]
    rw [← neg_sub y (star y), smul_neg, ← neg_smul]
  have hS₁_mem : S₁ ∈ Set.centralizer M₀ := fun a ha ↦ by
    simp [S₁, mul_add, add_mul, hy a ha, hy_star a ha]
  have hS₂_mem : S₂ ∈ Set.centralizer M₀ := fun a ha ↦ by
    simp [S₂, mul_sub, sub_mul, hy a ha, hy_star a ha]
  have hdecomp : y = S₁ + Complex.I • S₂ := by
    simp only [S₁, S₂, smul_smul]
    have h1 : (2⁻¹ : ℂ) + Complex.I * -(Complex.I * 2⁻¹) = 1 := by
      linear_combination (2⁻¹ : ℂ) * (-Complex.I_mul_I)
    have h2 : (2⁻¹ : ℂ) - Complex.I * -(Complex.I * 2⁻¹) = 0 := by
      linear_combination -(2⁻¹ : ℂ) * (-Complex.I_mul_I)
    calc
      y = ((2⁻¹ : ℂ) + Complex.I * -(Complex.I * 2⁻¹)) • y +
          ((2⁻¹ : ℂ) - Complex.I * -(Complex.I * 2⁻¹)) • star y := by
            rw [h1, h2, one_smul, zero_smul, add_zero]
      _ = (2⁻¹ : ℂ) • (y + star y) + (Complex.I * -(Complex.I * 2⁻¹)) • (y - star y) := by
          simp only [add_smul, sub_smul, smul_add, smul_sub]; abel
  rw [hdecomp]
  exact PSub.add_mem (hsa_mem S₁ hS₁_mem hS₁_sa) (PSub.smul_mem Complex.I (hsa_mem S₂ hS₂_mem hS₂_sa))

end SpectralApproximation

section KaplanskyDensity

/-- Self-adjoint SOT density in `S₀''` (first step of Kaplansky's density theorem). -/
private lemma kaplansky_sot_sa {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S₀ : StarSubalgebra ℂ (K →L[ℂ] K))
    {x : K →L[ℂ] K} (hx : x ∈ Set.centralizer (Set.centralizer (S₀ : Set (K →L[ℂ] K))))
    (hx_sa : IsSelfAdjoint x) (n : ℕ) (v : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ S₀, IsSelfAdjoint a ∧ ∀ i : Fin n, ‖x (v i) - a (v i)‖ < ε := by
  let Kn := PiLp 2 (fun _ : Fin n ↦ K)
  let v₀ : Kn := WithLp.toLp 2 v
  let L_set : Set Kn := {w : Kn | ∃ a ∈ S₀, IsSelfAdjoint a ∧ w = diagOp n a v₀}
  let L : Submodule ℝ Kn := (Submodule.span ℝ L_set).topologicalClosure
  have hL_closed : IsClosed (L : Set Kn) := isClosed_closure
  have hspan_eq : (Submodule.span ℝ L_set : Set Kn) = L_set := by
    apply Set.Subset.antisymm _ Submodule.subset_span
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact ⟨0, zero_mem S₀, IsSelfAdjoint.zero _, by ext i; simp⟩
    | add _ _ _ _ hu hv =>
      rcases hu with ⟨a₁, ha₁, hs₁, rfl⟩
      rcases hv with ⟨a₂, ha₂, hs₂, rfl⟩
      exact ⟨a₁ + a₂, S₀.add_mem ha₁ ha₂, hs₁.add hs₂, by ext i; rfl⟩
    | smul r _ _ hu =>
      rcases hu with ⟨a, ha, hs, rfl⟩
      refine ⟨(r : ℂ) • a, S₀.smul_mem ha (r : ℂ), ?_, by ext i; exact (Complex.coe_smul r (a (v i))).symm⟩
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hs.star_eq]
  have hxv_mem : diagOp n x v₀ ∈ L := by
    let d : ℝ := ⨅ w : L, ‖diagOp n x v₀ - w.1‖
    have hd_bdd : BddBelow (Set.range fun w : L ↦ ‖diagOp n x v₀ - w.1‖) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
    have hpick : ∀ k : ℕ, ∃ w : L, ‖diagOp n x v₀ - w.1‖ < d + 1 / ((k : ℝ) + 1) := fun k ↦
      exists_lt_of_ciInf_lt (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    choose wseq hwseq using hpick
    have hd_le : ∀ w ∈ L, d ≤ ‖diagOp n x v₀ - w‖ := fun w hw ↦ ciInf_le hd_bdd ⟨w, hw⟩
    have hpar : ∀ a b : Kn, ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
      have hnorm_re : ∀ z : Kn, (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z ↦ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
        have h : ⟪a + b, a + b⟫_ℂ = ⟪a, a⟫_ℂ + ⟪a, b⟫_ℂ + (⟪b, a⟫_ℂ + ⟪b, b⟫_ℂ) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
        have hr := congrArg Complex.re h
        simp only [Complex.add_re, hnorm_re] at hr
        have hsym : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by rw [← inner_conj_symm a b]; exact Complex.conj_re _
        linarith
      have h2 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
        have h : ⟪a - b, a - b⟫_ℂ = ⟪a, a⟫_ℂ - ⟪a, b⟫_ℂ - (⟪b, a⟫_ℂ - ⟪b, b⟫_ℂ) := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]
        have hr := congrArg Complex.re h
        simp only [Complex.sub_re, hnorm_re] at hr
        have hsym : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by rw [← inner_conj_symm a b]; exact Complex.conj_re _
        linarith
      linarith
    have hcauchy : CauchySeq fun k : ℕ ↦ (wseq k).1 := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hd_nn : 0 ≤ d := le_ciInf fun w ↦ norm_nonneg _
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < min (ε ^ 2 / (8 * (d + 1))) 1 by positivity)
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      rw [dist_eq_norm]
      have hk1 : 1 / ((k : ℝ) + 1) < min (ε ^ 2 / (8 * (d + 1))) 1 :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)) hN
      have hm1 : 1 / ((m : ℝ) + 1) < min (ε ^ 2 / (8 * (d + 1))) 1 :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)) hN
      have ha_bd : ‖diagOp n x v₀ - (wseq k).1‖ < d + 1 / ((k : ℝ) + 1) := hwseq k
      have hb_bd : ‖diagOp n x v₀ - (wseq m).1‖ < d + 1 / ((m : ℝ) + 1) := hwseq m
      have hmid_mem : (2⁻¹ : ℝ) • ((wseq k).1 + (wseq m).1) ∈ L :=
        L.smul_mem (2⁻¹ : ℝ) (L.add_mem (wseq k).2 (wseq m).2)
      have hmid_ge : d ≤ ‖diagOp n x v₀ - (2⁻¹ : ℝ) • ((wseq k).1 + (wseq m).1)‖ :=
        ciInf_le hd_bdd ⟨_, hmid_mem⟩
      have hmid_eq : ‖(diagOp n x v₀ - (wseq k).1) + (diagOp n x v₀ - (wseq m).1)‖ =
          2 * ‖diagOp n x v₀ - (2⁻¹ : ℝ) • ((wseq k).1 + (wseq m).1)‖ := by
        have heq : (diagOp n x v₀ - (wseq k).1) + (diagOp n x v₀ - (wseq m).1) =
            (2 : ℝ) • (diagOp n x v₀ - (2⁻¹ : ℝ) • ((wseq k).1 + (wseq m).1)) := by
          rw [smul_sub, smul_smul]; norm_num; rw [two_smul]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hp := hpar (diagOp n x v₀ - (wseq k).1) (diagOp n x v₀ - (wseq m).1)
      have hsub_eq : (diagOp n x v₀ - (wseq k).1) - (diagOp n x v₀ - (wseq m).1) =
          (wseq m).1 - (wseq k).1 := by abel
      rw [hsub_eq, norm_sub_rev, hmid_eq] at hp
      have hsq_k : ‖diagOp n x v₀ - (wseq k).1‖ ^ 2 ≤ (d + 1 / ((k : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ha_bd.le 2
      have hsq_m : ‖diagOp n x v₀ - (wseq m).1‖ ^ 2 ≤ (d + 1 / ((m : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb_bd.le 2
      have hsq_mid : 4 * d ^ 2 ≤ (2 * ‖diagOp n x v₀ - (2⁻¹ : ℝ) • ((wseq k).1 + (wseq m).1)‖) ^ 2 := by
        nlinarith
      have hlt_k : (d + 1 / ((k : ℝ) + 1)) ^ 2 - d ^ 2 < ε ^ 2 / 4 := by
        have h1 := hk1.trans_le (min_le_left _ _)
        have h2 := hk1.trans_le (min_le_right _ _)
        have h3 : (d + 1 / ((k : ℝ) + 1)) ^ 2 - d ^ 2 = (1 / ((k : ℝ) + 1)) * (2 * d + 1 / ((k : ℝ) + 1)) := by ring
        rw [h3]
        have h4 : 2 * d + 1 / ((k : ℝ) + 1) ≤ 2 * (d + 1) := by linarith
        have h5 : (1 / ((k : ℝ) + 1)) * (2 * d + 1 / ((k : ℝ) + 1)) ≤
            (1 / ((k : ℝ) + 1)) * (2 * (d + 1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h6 : (ε ^ 2 / (8 * (d + 1))) * (2 * (d + 1)) = ε ^ 2 / 4 := by
          have : d + 1 ≠ 0 := by positivity
          field_simp [this]; ring
        have h7 : (1 / ((k : ℝ) + 1)) * (2 * (d + 1)) < (ε ^ 2 / (8 * (d + 1))) * (2 * (d + 1)) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
        linarith
      have hlt_m : (d + 1 / ((m : ℝ) + 1)) ^ 2 - d ^ 2 < ε ^ 2 / 4 := by
        have h1 := hm1.trans_le (min_le_left _ _)
        have h2 := hm1.trans_le (min_le_right _ _)
        have h3 : (d + 1 / ((m : ℝ) + 1)) ^ 2 - d ^ 2 = (1 / ((m : ℝ) + 1)) * (2 * d + 1 / ((m : ℝ) + 1)) := by ring
        rw [h3]
        have h4 : 2 * d + 1 / ((m : ℝ) + 1) ≤ 2 * (d + 1) := by linarith
        have h5 : (1 / ((m : ℝ) + 1)) * (2 * d + 1 / ((m : ℝ) + 1)) ≤
            (1 / ((m : ℝ) + 1)) * (2 * (d + 1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h6 : (ε ^ 2 / (8 * (d + 1))) * (2 * (d + 1)) = ε ^ 2 / 4 := by
          have : d + 1 ≠ 0 := by positivity
          field_simp [this]; ring
        have h7 : (1 / ((m : ℝ) + 1)) * (2 * (d + 1)) < (ε ^ 2 / (8 * (d + 1))) * (2 * (d + 1)) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
        linarith
      have hsq_final : ‖(wseq k).1 - (wseq m).1‖ ^ 2 < ε ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_final
    obtain ⟨p₀, hp₀_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hp₀_mem : p₀ ∈ L :=
      hL_closed.mem_of_tendsto hp₀_tend (Eventually.of_forall fun k ↦ (wseq k).2)
    have hp₀_min : ‖diagOp n x v₀ - p₀‖ = d := by
      refine le_antisymm ?_ (ciInf_le hd_bdd ⟨p₀, hp₀_mem⟩)
      have hnt : Tendsto (fun k : ℕ ↦ ‖diagOp n x v₀ - (wseq k).1‖) atTop
          (nhds ‖diagOp n x v₀ - p₀‖) :=
        continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.sub hp₀_tend)
      have hdt : Tendsto (fun k : ℕ ↦ d + 1 / ((k : ℝ) + 1)) atTop (nhds d) := by
        simpa using tendsto_const_nhds (x := d) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto_of_tendsto hnt hdt (Eventually.of_forall fun k ↦ (hwseq k).le)
    let u : Kn := diagOp n x v₀ - p₀
    have hu_orth : ∀ w ∈ L, (⟪u, w⟫_ℂ).re = 0 := fun w hw ↦ by
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (⟪u, w⟫_ℂ).re + t ^ 2 * ‖w‖ ^ 2 := fun t ↦ by
        have h3' : ‖diagOp n x v₀ - p₀‖ ≤ ‖diagOp n x v₀ - (p₀ + (-t) • w)‖ := by
          rw [hp₀_min]
          exact hd_le (p₀ + (-t) • w) (L.add_mem hp₀_mem (L.smul_mem (-t) hw))
        have h4' : diagOp n x v₀ - (p₀ + (-t) • w) = u + t • w := by dsimp [u]; rw [neg_smul]; abel
        rw [h4'] at h3'
        have hle' := pow_le_pow_left₀ (norm_nonneg _) h3' 2
        have hexp' : ‖u + t • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * (⟪u, w⟫_ℂ).re + t ^ 2 * ‖w‖ ^ 2 := by
          have hinner : (⟪u + t • w, u + t • w⟫_ℂ).re = ‖u + t • w‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K]; norm_cast
          have hinner_u : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
          have hinner_w : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
          have hsym : (⟪w, u⟫_ℂ).re = (⟪u, w⟫_ℂ).re := by
            rw [← inner_conj_symm u w]; exact Complex.conj_re _
          rw [← hinner, ← Complex.coe_smul t w, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
            Complex.conj_ofReal]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hinner_u, hinner_w, hsym]
          ring
        nlinarith
      by_contra hne
      have hW_pos : 0 < ‖w‖ ^ 2 + 1 := by positivity
      let t : ℝ := -(⟪u, w⟫_ℂ).re / (‖w‖ ^ 2 + 1)
      have hq := hquad t
      have hval : 2 * t * (⟪u, w⟫_ℂ).re + t ^ 2 * ‖w‖ ^ 2 < 0 := by
        have hpos_r : 0 < ((⟪u, w⟫_ℂ).re) ^ 2 := sq_pos_of_ne_zero hne
        have heq : 2 * t * (⟪u, w⟫_ℂ).re + t ^ 2 * ‖w‖ ^ 2 =
            -((⟪u, w⟫_ℂ).re) ^ 2 * (‖w‖ ^ 2 + 2) / (‖w‖ ^ 2 + 1) ^ 2 := by
          dsimp [t]; field_simp [hW_pos.ne']; ring
        rw [heq]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg ‖w‖]) (sq_pos_of_pos hW_pos)
      linarith
    have hu0 : u = 0 := by
      by_contra hne
      have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      obtain ⟨b, hb, happrox⟩ := vonNeumann_bicommutant_sot S₀ hx (2 * n)
        (fun i ↦ if hi : i.1 < n then v ⟨i.1, hi⟩ else u ⟨i.1 - n, by omega⟩)
        (show 0 < ‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1)) by positivity)
      let a : K →L[ℂ] K := (2⁻¹ : ℂ) • (b + star b)
      have ha_mem : a ∈ S₀ := S₀.smul_mem (S₀.add_mem hb (S₀.star_mem' hb)) _
      have ha_sa : IsSelfAdjoint a := by
        rw [IsSelfAdjoint]; simp [a, star_smul, star_add, show star (2⁻¹ : ℂ) = 2⁻¹ by norm_num, add_comm]
      have h_re_eq : (⟪u, diagOp n x v₀⟫_ℂ).re = (⟪u, diagOp n (x - a) v₀⟫_ℂ).re := by
        have h0 : (⟪u, diagOp n a v₀⟫_ℂ).re = 0 :=
          hu_orth _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha_mem, ha_sa, rfl⟩))
        rw [show diagOp n (x - a) v₀ = diagOp n x v₀ - diagOp n a v₀ by ext i; rfl,
          inner_sub_right, Complex.sub_re, h0, sub_zero]
      have h_re_xa : (⟪u, diagOp n (x - a) v₀⟫_ℂ).re =
          (2⁻¹ : ℝ) * ((⟪u, diagOp n (x - b) v₀⟫_ℂ).re + (⟪diagOp n (x - b) u, v₀⟫_ℂ).re) := by
        have hsub : x - a = (2⁻¹ : ℂ) • ((x - b) + star (x - b)) := by
          ext1 ξ
          simp only [a, star_sub, hx_sa.star_eq, sub_apply, add_apply, smul_apply]
          module
        rw [hsub]
        have hadd : diagOp n ((2⁻¹ : ℂ) • ((x - b) + star (x - b))) v₀ =
            (2⁻¹ : ℂ) • (diagOp n (x - b) v₀ + diagOp n (star (x - b)) v₀) := by
          ext i; rfl
        rw [hadd, inner_smul_right, inner_add_right]
        have hst : ⟪u, diagOp n (star (x - b)) v₀⟫_ℂ = ⟪diagOp n (x - b) u, v₀⟫_ℂ := by
          rw [diagOp_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rw [hst]
        simp [Complex.mul_re]
      have hδ_lt : ‖diagOp n (x - b) v₀‖ < ‖u‖ ^ 2 / (2 * (‖u‖ + 1)) ∧
          ‖diagOp n (x - b) u‖ < ‖u‖ ^ 2 / (2 * (‖v₀‖ + 1)) := by
        have hbound : ∀ (w : Fin n → K) (hw : ∀ i : Fin n,
            ‖(x - b) (w i)‖ < ‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))),
            ‖diagOp n (x - b) (WithLp.toLp 2 w)‖ ^ 2 ≤
              (n : ℝ) * (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))) ^ 2 := by
          intro w hw
          rw [PiLp.norm_sq_eq_of_L2]
          calc
            ∑ i : Fin n, ‖(x - b) (w i)‖ ^ 2
              ≤ ∑ _i : Fin n, (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw i).le 2
            _ = (n : ℝ) * (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))) ^ 2 := by simp
        have h1 := hbound v fun i ↦ by
          have := happrox ⟨i.1, by omega⟩
          simpa [i.isLt, sub_apply] using this
        have h2 := hbound (fun i ↦ u i) fun i ↦ by
          have := happrox ⟨n + i.1, by omega⟩
          simpa [show ¬ (n + i.1 < n) by omega, Nat.add_sub_cancel_left, sub_apply] using this
        have hsq_le : ∀ (y : Kn) (d : ℝ), 0 ≤ d →
            ‖y‖ ^ 2 ≤ (n : ℝ) * (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))) ^ 2 →
            d ≤ ‖u‖ + ‖v₀‖ → ‖y‖ < ‖u‖ ^ 2 / (2 * (d + 1)) := by
          intro y d hd hy hdle
          have hn_le : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          have hstep : ‖y‖ ^ 2 ≤ (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1))) ^ 2 := by
            calc
              ‖y‖ ^ 2 ≤ (n : ℝ) * (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))) ^ 2 := hy
              _ ≤ ((n : ℝ) + 1) ^ 2 * (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1) * (n + 1))) ^ 2 := by
                gcongr
              _ = (‖u‖ ^ 2 / (4 * (‖u‖ + ‖v₀‖ + 1))) ^ 2 := by
                have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hn0]
          have hnorm_le := le_of_sq_le_sq hstep (by positivity)
          refine hnorm_le.trans_lt ?_
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact ⟨hsq_le _ ‖u‖ (norm_nonneg _) h1 (by linarith [norm_nonneg v₀]),
          hsq_le _ ‖v₀‖ (norm_nonneg _) h2 (by linarith [norm_nonneg u])⟩
      have hLHS : (⟪u, diagOp n x v₀⟫_ℂ).re = ‖u‖ ^ 2 := by
        have h0 : (⟪u, p₀⟫_ℂ).re = 0 := hu_orth _ hp₀_mem
        have h1 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [show u = diagOp n x v₀ - p₀ from rfl, inner_sub_right, Complex.sub_re, h0, sub_zero] at h1
        exact h1
      have hbd1 : |(⟪u, diagOp n (x - b) v₀⟫_ℂ).re| < ‖u‖ ^ 2 / 2 := by
        calc
          |(⟪u, diagOp n (x - b) v₀⟫_ℂ).re| ≤ ‖⟪u, diagOp n (x - b) v₀⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖u‖ * ‖diagOp n (x - b) v₀‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖u‖ ^ 2 / (2 * (‖u‖ + 1))) := by gcongr; exact hδ_lt.1.le
          _ < (‖u‖ + 1) * (‖u‖ ^ 2 / (2 * (‖u‖ + 1))) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ‖u‖ ^ 2 / 2 := by
            have hne' : ‖u‖ + 1 ≠ 0 := by positivity
            field_simp [hne']
      have hbd2 : |(⟪diagOp n (x - b) u, v₀⟫_ℂ).re| < ‖u‖ ^ 2 / 2 := by
        calc
          |(⟪diagOp n (x - b) u, v₀⟫_ℂ).re| ≤ ‖⟪diagOp n (x - b) u, v₀⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖diagOp n (x - b) u‖ * ‖v₀‖ := norm_inner_le_norm _ _
          _ ≤ (‖u‖ ^ 2 / (2 * (‖v₀‖ + 1))) * ‖v₀‖ := by gcongr; exact hδ_lt.2.le
          _ < (‖u‖ ^ 2 / (2 * (‖v₀‖ + 1))) * (‖v₀‖ + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ‖u‖ ^ 2 / 2 := by
            have hne' : ‖v₀‖ + 1 ≠ 0 := by positivity
            field_simp [hne']
      have hcontr : ‖u‖ ^ 2 < ‖u‖ ^ 2 / 2 := by
        rw [← hLHS, h_re_eq, h_re_xa]
        linarith [(abs_lt.mp hbd1).2, (abs_lt.mp hbd2).2]
      linarith
    have heq : diagOp n x v₀ = p₀ := sub_eq_zero.mp hu0
    rw [heq]
    exact hp₀_mem
  have hcl : diagOp n x v₀ ∈ closure L_set := by
    change diagOp n x v₀ ∈ closure (Submodule.span ℝ L_set : Set Kn) at hxv_mem
    rwa [hspan_eq] at hxv_mem
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  rcases hy with ⟨a, ha, ha_sa, rfl⟩
  refine ⟨a, ha, ha_sa, fun i ↦ ?_⟩
  have hi : ‖x (v i) - a (v i)‖ ≤ dist (diagOp n x v₀) (diagOp n a v₀) := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (diagOp n x v₀ - diagOp n a v₀) i
  exact hi.trans_lt hdist

private lemma kaplansky_cayley_identity {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a y : K →L[ℂ] K} (ha : IsSelfAdjoint a) (hy : IsSelfAdjoint y) :
    let f : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2)
    let r : ℝ → ℝ := fun t ↦ 1 / (1 + t ^ 2)
    let q : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
    cfc f a - cfc f y =
      (2 : ℝ) • (cfc r a * (a - y) * cfc r y - cfc q a * (a - y) * cfc q y) := by
  intro f r q
  have hpos : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
  have hr_cont : Continuous r := continuous_const.div (continuous_const.add (continuous_pow 2)) hpos
  have hq_cont : Continuous q := continuous_id.div (continuous_const.add (continuous_pow 2)) hpos
  have hf_cont : Continuous f :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2)) hpos
  have hfa : cfc f a = (2 : ℝ) • (cfc r a * a) := by
    have h1 : cfc r a * a = cfc (fun t ↦ r t * t) a := by
      have hid : cfc r a * a = cfc r a * cfc id a := congrArg (cfc r a * ·) (cfc_id ℝ a ha).symm
      rw [hid]
      exact (cfc_mul r id a hr_cont.continuousOn continuousOn_id).symm
    rw [h1, ← cfc_const_mul (2 : ℝ) (fun t ↦ r t * t) a (hr_cont.mul continuous_id).continuousOn]
    congr 1; ext t; dsimp [f, r]; ring
  have hfy : cfc f y = (2 : ℝ) • (y * cfc r y) := by
    have h1 : y * cfc r y = cfc (fun t ↦ t * r t) y := by
      have hid : y * cfc r y = cfc id y * cfc r y := congrArg (· * cfc r y) (cfc_id ℝ y hy).symm
      rw [hid]
      exact (cfc_mul id r y continuousOn_id hr_cont.continuousOn).symm
    rw [h1, ← cfc_const_mul (2 : ℝ) (fun t ↦ t * r t) y (continuous_id.mul hr_cont).continuousOn]
    congr 1; ext t; dsimp [f, r]; ring
  have hqa : cfc q a = cfc r a * a := by
    have h1 : cfc r a * a = cfc (fun t ↦ r t * t) a := by
      have hid : cfc r a * a = cfc r a * cfc id a := congrArg (cfc r a * ·) (cfc_id ℝ a ha).symm
      rw [hid]
      exact (cfc_mul r id a hr_cont.continuousOn continuousOn_id).symm
    rw [h1]; congr 1; ext t; dsimp [q, r]; ring
  have hqy : cfc q y = y * cfc r y := by
    have h1 : y * cfc r y = cfc (fun t ↦ t * r t) y := by
      have hid : y * cfc r y = cfc id y * cfc r y := congrArg (· * cfc r y) (cfc_id ℝ y hy).symm
      rw [hid]
      exact (cfc_mul id r y continuousOn_id hr_cont.continuousOn).symm
    rw [h1]; congr 1; ext t; dsimp [q, r]; ring
  have hra_id : cfc r a + cfc q a * a = 1 := by
    have h1 : cfc q a * a = cfc (fun t ↦ q t * t) a := by
      have hid : cfc q a * a = cfc q a * cfc id a := congrArg (cfc q a * ·) (cfc_id ℝ a ha).symm
      rw [hid]
      exact (cfc_mul q id a hq_cont.continuousOn continuousOn_id).symm
    rw [h1, ← cfc_add a r (fun t ↦ q t * t) hr_cont.continuousOn (hq_cont.mul continuous_id).continuousOn,
      ← cfc_one ℝ a ha]
    congr 1; ext t; dsimp [r, q]; field_simp [hpos t]
  have hry_id : cfc r y + y * cfc q y = 1 := by
    have h1 : y * cfc q y = cfc (fun t ↦ t * q t) y := by
      have hid : y * cfc q y = cfc id y * cfc q y := congrArg (· * cfc q y) (cfc_id ℝ y hy).symm
      rw [hid]
      exact (cfc_mul id q y continuousOn_id hq_cont.continuousOn).symm
    rw [h1, ← cfc_add y r (fun t ↦ t * q t) hr_cont.continuousOn (continuous_id.mul hq_cont).continuousOn,
      ← cfc_one ℝ y hy]
    congr 1; ext t; dsimp [r, q]; field_simp [hpos t]
  have hinner : cfc r a * a - y * cfc r y =
      cfc r a * (a - y) * cfc r y - cfc q a * (a - y) * cfc q y := by
    have h1 : cfc r a * a = cfc r a * a * (cfc r y + y * cfc q y) := by rw [hry_id, mul_one]
    have h2 : y * cfc r y = (cfc r a + cfc q a * a) * (y * cfc r y) := by rw [hra_id, one_mul]
    rw [h1, h2, hqa, hqy]
    have hcomm_a : a * cfc r a = cfc r a * a :=
      (ha.commute_cfc (Commute.refl a) r).eq.symm
    have hcomm_y : cfc r y * y = y * cfc r y :=
      (hy.commute_cfc (Commute.refl y) r).eq
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel_nf
  rw [hfa, hfy, ← smul_sub, hinner]

/-- Self-adjoint unit-ball SOT density in `S₀''` (Kaplansky's density theorem for self-adjoint operators). -/
private lemma kaplansky_sot_sa_unitBall {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S₀ : StarSubalgebra ℂ (K →L[ℂ] K)) [IsClosed (S₀ : Set (K →L[ℂ] K))]
    {x : K →L[ℂ] K} (hx : x ∈ Set.centralizer (Set.centralizer (S₀ : Set (K →L[ℂ] K))))
    (hx_sa : IsSelfAdjoint x) (hx_norm : ‖x‖ ≤ 1)
    (n : ℕ) (v : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ S₀, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧ ∀ i : Fin n, ‖x (v i) - b (v i)‖ < ε := by
  let g : ℝ → ℝ := fun t ↦ t / (1 + Real.sqrt (1 - t ^ 2))
  let f : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2)
  let r : ℝ → ℝ := fun t ↦ 1 / (1 + t ^ 2)
  let q : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
  have hpos_sq : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_id.div (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_pow 2)))) (fun t ↦ by positivity)
  have hf_cont : Continuous f := by
    unfold f
    exact (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2)) hpos_sq
  have hr_cont : Continuous r := by
    unfold r
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) hpos_sq
  have hq_cont : Continuous q := by
    unfold q
    exact continuous_id.div (continuous_const.add (continuous_pow 2)) hpos_sq
  let y : K →L[ℂ] K := cfc g x
  have hy_sa : IsSelfAdjoint y := cfc_predicate g x
  have hy_mem : y ∈ Set.centralizer (Set.centralizer (S₀ : Set (K →L[ℂ] K))) :=
    fun z hz ↦ (hx_sa.commute_cfc (hx z hz).symm g).eq.symm
  have hfy_eq : cfc f y = x := by
    have h1 : cfc f y = cfc (f ∘ g) x :=
      (cfc_comp (R := ℝ) (p := IsSelfAdjoint) f g x hx_sa hf_cont.continuousOn hg_cont.continuousOn).symm
    have h2 : cfc (f ∘ g) x = cfc (fun t : ℝ ↦ t) x := by
      refine cfc_congr (R := ℝ) (a := x) fun t ht ↦ ?_
      by_cases hnt : Nontrivial K
      · have : NormOneClass (K →L[ℂ] K) := ContinuousLinearMap.normOneClass
        have htabs : |t| ≤ 1 := (spectrum.norm_le_norm_of_mem ht).trans hx_norm
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp htabs]
        have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht2)
        have hden1 : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
        change 2 * (t / (1 + Real.sqrt (1 - t ^ 2))) / (1 + (t / (1 + Real.sqrt (1 - t ^ 2))) ^ 2) = t
        field_simp [hden1]
        have hden2 : (1 + Real.sqrt (1 - t ^ 2)) ^ 2 + t ^ 2 = 2 * (1 + Real.sqrt (1 - t ^ 2)) := by
          nlinarith [hsq]
        rw [hden2]; ring
      · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
        have hsub : Subsingleton (K →L[ℂ] K) := inferInstance
        simp [spectrum.of_subsingleton] at ht
    exact (h1.trans h2).trans (cfc_id' ℝ x hx_sa)
  have hr_norm_le : ∀ a : K →L[ℂ] K, ‖cfc r a‖ ≤ 1 := fun a ↦
    norm_cfc_le zero_le_one fun t _ ↦ by
      rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
      dsimp [r]; rw [div_le_one (by positivity)]; linarith [sq_nonneg t]
  have hq_norm_le : ∀ a : K →L[ℂ] K, ‖cfc q a‖ ≤ 1 := fun a ↦
    norm_cfc_le zero_le_one fun t _ ↦ by
      dsimp [q]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
        div_le_one (by positivity)]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  let w : Fin (2 * n) → K := fun i ↦
    if hi : i.1 < n then cfc r y (v ⟨i.1, hi⟩) else cfc q y (v ⟨i.1 - n, by omega⟩)
  obtain ⟨a, ha_mem, ha_sa, ha_approx⟩ := kaplansky_sot_sa S₀ hy_mem hy_sa (2 * n) w (show 0 < ε / 4 by positivity)
  let b : K →L[ℂ] K := cfc f a
  have hb_mem : b ∈ S₀ := cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) f ha_mem
  have hb_sa : IsSelfAdjoint b := cfc_predicate f a
  have hb_norm : ‖b‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ ↦ by
    dsimp [f]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), div_le_one (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  refine ⟨b, hb_mem, hb_sa, hb_norm, fun i ↦ ?_⟩
  have hdiff : b - x = (2 : ℝ) • (cfc r a * (a - y) * cfc r y - cfc q a * (a - y) * cfc q y) := by
    rw [← hfy_eq]
    exact kaplansky_cayley_identity ha_sa hy_sa
  have h1 : ‖(a - y) (cfc r y (v i))‖ < ε / 4 := by
    have h0 := ha_approx ⟨i.1, by omega⟩
    have hw0 : w ⟨i.1, by omega⟩ = cfc r y (v i) := by simp [w, i.isLt]
    rw [hw0] at h0
    change ‖a (cfc r y (v i)) - y (cfc r y (v i))‖ < ε / 4
    rwa [norm_sub_rev]
  have h2 : ‖(a - y) (cfc q y (v i))‖ < ε / 4 := by
    have h0 := ha_approx ⟨n + i.1, by omega⟩
    have hw0 : w ⟨n + i.1, by omega⟩ = cfc q y (v i) := by
      simp [w, show ¬ (n + i.1 < n) by omega]
    rw [hw0] at h0
    change ‖a (cfc q y (v i)) - y (cfc q y (v i))‖ < ε / 4
    rwa [norm_sub_rev]
  rw [norm_sub_rev, ← sub_apply, hdiff, smul_apply,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    sub_apply]
  calc
    2 * ‖(cfc r a * (a - y) * cfc r y) (v i) - (cfc q a * (a - y) * cfc q y) (v i)‖
      ≤ 2 * (‖cfc r a ((a - y) (cfc r y (v i)))‖ + ‖cfc q a ((a - y) (cfc q y (v i)))‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 2 * (‖cfc r a‖ * ‖(a - y) (cfc r y (v i))‖ + ‖cfc q a‖ * ‖(a - y) (cfc q y (v i))‖) := by
        gcongr
        · exact (cfc r a).le_opNorm _
        · exact (cfc q a).le_opNorm _
    _ ≤ 2 * (1 * ‖(a - y) (cfc r y (v i))‖ + 1 * ‖(a - y) (cfc q y (v i))‖) := by
        gcongr
        · exact hr_norm_le a
        · exact hq_norm_le a
    _ < 2 * (ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

/-- **Kaplansky's density theorem.** For any norm-closed unital `⋆`-subalgebra `S₀ ⊆ B(K)`,
the unit ball of `S₀` is dense in the unit ball of `S₀''` in the weak operator topology. -/
theorem kaplansky_density_wot {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S₀ : StarSubalgebra ℂ (K →L[ℂ] K)) [IsClosed (S₀ : Set (K →L[ℂ] K))]
    {x : K →L[ℂ] K} (hx : x ∈ Set.centralizer (Set.centralizer (S₀ : Set (K →L[ℂ] K))))
    (hx_norm : ‖x‖ ≤ 1) :
    x ∈ wotClosure {b ∈ (S₀ : Set (K →L[ℂ] K)) | ‖b‖ ≤ 1} := by
  let K2 := PiLp 2 (fun _ : Fin 2 ↦ K)
  let entry (i j : Fin 2) (T : K2 →L[ℂ] K2) : K →L[ℂ] K :=
    coordProj 2 i ∘L T ∘L coordEmb 2 j
  let mat2 (a₀₀ a₀₁ a₁₀ a₁₁ : K →L[ℂ] K) : K2 →L[ℂ] K2 :=
    coordEmb 2 0 ∘L a₀₀ ∘L coordProj 2 0 + coordEmb 2 0 ∘L a₀₁ ∘L coordProj 2 1 +
    coordEmb 2 1 ∘L a₁₀ ∘L coordProj 2 0 + coordEmb 2 1 ∘L a₁₁ ∘L coordProj 2 1
  have hentry_cont : ∀ i j : Fin 2, Continuous (entry i j) := fun i j ↦
    (ContinuousLinearMap.compL ℂ K K2 K (coordProj 2 i)).continuous.comp
      ((ContinuousLinearMap.compL ℂ K K2 K2).flip (coordEmb 2 j)).continuous
  have hEmb_apply : ∀ (j k : Fin 2) (ξ : K), (coordEmb 2 j ξ).ofLp k = if k = j then ξ else 0 :=
    fun _ _ _ ↦ rfl
  have hProj_apply : ∀ (i : Fin 2) (w : K2), coordProj 2 i w = w.ofLp i :=
    fun _ _ ↦ rfl
  have hsum2 : ∀ w : K2, w = coordEmb 2 0 (w 0) + coordEmb 2 1 (w 1) := by
    intro w; ext k; fin_cases k <;> simp [hEmb_apply]
  have hmat2_apply : ∀ a₀₀ a₀₁ a₁₀ a₁₁ (w : K2),
      mat2 a₀₀ a₀₁ a₁₀ a₁₁ w =
        WithLp.toLp 2 ![a₀₀ (w 0) + a₀₁ (w 1), a₁₀ (w 0) + a₁₁ (w 1)] := by
    intro a₀₀ a₀₁ a₁₀ a₁₁ w; ext k
    fin_cases k
    · change (a₀₀ (w.ofLp 0)) + (a₀₁ (w.ofLp 1)) + 0 + 0 = a₀₀ (w.ofLp 0) + a₀₁ (w.ofLp 1)
      simp
    · change 0 + 0 + (a₁₀ (w.ofLp 0)) + (a₁₁ (w.ofLp 1)) = a₁₀ (w.ofLp 0) + a₁₁ (w.ofLp 1)
      simp
  have hentry_mul : ∀ (S T : K2 →L[ℂ] K2) (i j : Fin 2),
      entry i j (S * T) = entry i 0 S * entry 0 j T + entry i 1 S * entry 1 j T := by
    intro S T i j
    ext1 ξ
    change (S (T (coordEmb 2 j ξ))) i =
      (S (coordEmb 2 0 ((T (coordEmb 2 j ξ)) 0))) i +
      (S (coordEmb 2 1 ((T (coordEmb 2 j ξ)) 1))) i
    conv_lhs => rw [hsum2 (T (coordEmb 2 j ξ))]
    rw [map_add, PiLp.add_apply]
  have hentry_star : ∀ (T : K2 →L[ℂ] K2) (i j : Fin 2),
      entry i j (star T) = star (entry j i T) := by
    intro T i j
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_
    have h1 : ∀ (k : Fin 2) (a : K) (w : K2), ⟪a, w k⟫_ℂ = ⟪coordEmb 2 k a, w⟫_ℂ := by
      intro k a w
      simp [PiLp.inner_apply, coordEmb, Fin.sum_univ_two]
      fin_cases k <;> simp
    have h2 : ∀ (k : Fin 2) (a : K) (w : K2), ⟪w k, a⟫_ℂ = ⟪w, coordEmb 2 k a⟫_ℂ := by
      intro k a w
      rw [← inner_conj_symm, ← inner_conj_symm w _, h1]
    change ⟪(ContinuousLinearMap.adjoint T (coordEmb 2 j u)) i, v⟫_ℂ =
      ⟪u, (T (coordEmb 2 i v)) j⟫_ℂ
    rw [h2 i v _, ContinuousLinearMap.adjoint_inner_left, h1 j u _]
  let M2S : StarSubalgebra ℂ (K2 →L[ℂ] K2) :=
    { carrier := {T : K2 →L[ℂ] K2 | ∀ i j : Fin 2, entry i j T ∈ S₀}
      one_mem' := fun i j ↦ by
        have h : entry i j 1 = if i = j then 1 else 0 := by
          ext1 ξ
          change (coordEmb 2 j ξ).ofLp i = (if i = j then (1 : K →L[ℂ] K) else 0) ξ
          rw [hEmb_apply]
          split_ifs <;> rfl
        rw [h]; split_ifs
        · exact one_mem S₀
        · exact zero_mem S₀
      mul_mem' := fun {S T} hS hT i j ↦ by
        rw [hentry_mul]
        exact S₀.add_mem (S₀.mul_mem (hS i 0) (hT 0 j)) (S₀.mul_mem (hS i 1) (hT 1 j))
      zero_mem' := fun i j ↦ by
        have : entry i j 0 = 0 := by ext1 ξ; simp [entry]
        rw [this]; exact zero_mem S₀
      add_mem' := fun {S T} hS hT i j ↦ by
        have : entry i j (S + T) = entry i j S + entry i j T := by
          ext1 ξ; simp [entry, hProj_apply]
        rw [this]; exact S₀.add_mem (hS i j) (hT i j)
      algebraMap_mem' := fun c i j ↦ by
        have h : entry i j (algebraMap ℂ (K2 →L[ℂ] K2) c) =
            if i = j then algebraMap ℂ (K →L[ℂ] K) c else 0 := by
          ext1 ξ
          change (c • (coordEmb 2 j ξ)).ofLp i =
            (if i = j then c • (1 : K →L[ℂ] K) else 0) ξ
          change c • (coordEmb 2 j ξ).ofLp i = _
          rw [hEmb_apply]
          split_ifs <;> simp
        rw [h]; split_ifs
        · exact algebraMap_mem S₀ c
        · exact zero_mem S₀
      star_mem' := fun {T} hT i j ↦ by
        rw [hentry_star]; exact S₀.star_mem' (hT j i) }
  have : IsClosed (M2S : Set (K2 →L[ℂ] K2)) := by
    have heq : (M2S : Set (K2 →L[ℂ] K2)) = ⋂ i : Fin 2, ⋂ j : Fin 2, entry i j ⁻¹' (S₀ : Set (K →L[ℂ] K)) := by
      ext T; simp [M2S]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ‹IsClosed (S₀ : Set (K →L[ℂ] K))›.preimage (hentry_cont i j)
  let X : K2 →L[ℂ] K2 := mat2 0 x (star x) 0
  have hX0 : ∀ w : K2, (X w).ofLp 0 = x (w.ofLp 1) := fun w ↦ by
    change (mat2 0 x (star x) 0 w).ofLp 0 = _
    rw [hmat2_apply]; simp
  have hX1 : ∀ w : K2, (X w).ofLp 1 = star x (w.ofLp 0) := fun w ↦ by
    change (mat2 0 x (star x) 0 w).ofLp 1 = _
    rw [hmat2_apply]; simp
  have hX_sa : IsSelfAdjoint X := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    suffices h : ∑ i : Fin 2, ⟪v.ofLp i, (X u).ofLp i⟫_ℂ = ∑ i : Fin 2, ⟪(X v).ofLp i, u.ofLp i⟫_ℂ by
      change ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ
      rw [← inner_conj_symm (X u) v, ← inner_conj_symm u (X v)]
      exact congrArg (starRingEnd ℂ) h
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hX0 u, hX1 u, hX0 v, hX1 v]
    have h1 : ⟪v.ofLp 0, x (u.ofLp 1)⟫_ℂ = ⟪star x (v.ofLp 0), u.ofLp 1⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have h2 : ⟪v.ofLp 1, star x (u.ofLp 0)⟫_ℂ = ⟪x (v.ofLp 1), u.ofLp 0⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, h2, add_comm]
  have hX_norm : ‖X‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound X zero_le_one fun w ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, hX0 w, hX1 w]
    have h1 : ‖x (w.ofLp 1)‖ ≤ ‖w.ofLp 1‖ :=
      (x.le_opNorm (w.ofLp 1)).trans (mul_le_of_le_one_left (norm_nonneg _) hx_norm)
    have h2 : ‖star x (w.ofLp 0)‖ ≤ ‖w.ofLp 0‖ :=
      ((star x).le_opNorm (w.ofLp 0)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by simpa [norm_star] using hx_norm))
    nlinarith [norm_nonneg (x (w.ofLp 1)), norm_nonneg (star x (w.ofLp 0)),
      norm_nonneg (w.ofLp 0), norm_nonneg (w.ofLp 1)]
  have hX_bicomm : X ∈ Set.centralizer (Set.centralizer (M2S : Set (K2 →L[ℂ] K2))) := by
    intro W hW
    have hE_mem : ∀ i j : Fin 2, coordEmb 2 i ∘L coordProj 2 j ∈ M2S := by
      intro i j r s
      have h : entry r s (coordEmb 2 i ∘L coordProj 2 j) = if r = i ∧ s = j then 1 else 0 := by
        ext1 ξ
        change (coordEmb 2 i ((coordEmb 2 s ξ).ofLp j)).ofLp r =
          (if r = i ∧ s = j then (1 : K →L[ℂ] K) else 0) ξ
        rw [hEmb_apply, hEmb_apply]
        by_cases hr : r = i <;> by_cases hs : s = j
        · subst hr hs; simp
        · subst hr; simp [hs, Ne.symm hs]
        · subst hs; simp [hr]
        · simp [hr, hs]
      rw [h]; split_ifs
      · exact one_mem S₀
      · exact zero_mem S₀
    have hW_off : ∀ i j : Fin 2, i ≠ j → entry i j W = 0 := by
      intro i j hij
      have hc := hW _ (hE_mem i i)
      ext1 ξ
      have h := congrArg (fun T : K2 →L[ℂ] K2 ↦ (T (coordEmb 2 j ξ)) i) hc
      change (coordEmb 2 i ((W (coordEmb 2 j ξ)).ofLp i)).ofLp i =
        (W (coordEmb 2 i ((coordEmb 2 j ξ).ofLp i))).ofLp i at h
      rw [hEmb_apply, hEmb_apply] at h
      simp only [↓reduceIte, hij, map_zero, PiLp.zero_apply] at h
      exact h
    have hW_diag_eq : entry 0 0 W = entry 1 1 W := by
      have hc := hW _ (hE_mem 0 1)
      ext1 ξ
      have h := congrArg (fun T : K2 →L[ℂ] K2 ↦ (T (coordEmb 2 1 ξ)) 0) hc
      change (coordEmb 2 0 ((W (coordEmb 2 1 ξ)).ofLp 1)).ofLp 0 =
        (W (coordEmb 2 0 ((coordEmb 2 1 ξ).ofLp 1))).ofLp 0 at h
      rw [hEmb_apply, hEmb_apply] at h
      simp only [↓reduceIte] at h
      exact h.symm
    let w : K →L[ℂ] K := entry 0 0 W
    have hW_eq_diag : W = diagOp 2 w := by
      ext1 u; ext k
      conv_lhs => rw [hsum2 u]
      rw [map_add]
      fin_cases k
      · change (entry 0 0 W) (u 0) + (entry 0 1 W) (u 1) = w (u 0)
        rw [hW_off 0 1 (by decide)]; simp [w]
      · change (entry 1 0 W) (u 0) + (entry 1 1 W) (u 1) = w (u 1)
        rw [hW_off 1 0 (by decide), ← hW_diag_eq]; simp [w]
    have hw_comm : w ∈ Set.centralizer (S₀ : Set (K →L[ℂ] K)) := by
      intro s hs
      have hd_mem : diagOp 2 s ∈ M2S := by
        intro i j
        have h : entry i j (diagOp 2 s) = if i = j then s else 0 := by
          ext1 ξ
          change s ((coordEmb 2 j ξ).ofLp i) = (if i = j then s else 0) ξ
          rw [hEmb_apply]
          split_ifs <;> simp
        rw [h]; split_ifs
        · exact hs
        · exact zero_mem S₀
      have hc := hW (diagOp 2 s) hd_mem
      rw [hW_eq_diag, ← diagOp_mul, ← diagOp_mul] at hc
      ext1 ξ
      exact congrArg (fun T : K2 →L[ℂ] K2 ↦ (T (coordEmb 2 0 ξ)) 0) hc
    have hwx : w * x = x * w := hx w hw_comm
    have hwx_star : w * star x = star x * w :=
      (star_mem_centralizer_of_star_closed (s := Set.centralizer (S₀ : Set (K →L[ℂ] K)))
        (fun _ ha ↦ star_mem_centralizer_of_star_closed (fun _ hb ↦ S₀.star_mem' hb) ha)
        hx) w hw_comm
    rw [hW_eq_diag]
    ext1 u; ext k
    fin_cases k
    · change w ((X u).ofLp 0) = (X (diagOp 2 w u)).ofLp 0
      rw [hX0 u, hX0 (diagOp 2 w u)]
      exact congrArg (fun T : K →L[ℂ] K ↦ T (u.ofLp 1)) hwx
    · change w ((X u).ofLp 1) = (X (diagOp 2 w u)).ofLp 1
      rw [hX1 u, hX1 (diagOp 2 w u)]
      exact congrArg (fun T : K →L[ℂ] K ↦ T (u.ofLp 0)) hwx_star
  refine mem_wotClosure_iff_exists_sot fun n v ε hε ↦ ?_
  let v2 : Fin n → K2 := fun i ↦ coordEmb 2 1 (v i)
  obtain ⟨B, hB_mem, _, hB_norm, hB_approx⟩ :=
    kaplansky_sot_sa_unitBall M2S hX_bicomm hX_sa hX_norm n v2 hε
  let b : K →L[ℂ] K := entry 0 1 B
  have hb_mem : b ∈ S₀ := hB_mem 0 1
  have hb_norm : ‖b‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound b zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    calc
      ‖(B (coordEmb 2 1 ξ)) 0‖ ≤ ‖B (coordEmb 2 1 ξ)‖ := PiLp.norm_apply_le _ 0
      _ ≤ ‖B‖ * ‖coordEmb 2 1 ξ‖ := B.le_opNorm _
      _ ≤ 1 * ‖ξ‖ := by
        gcongr
        calc ‖coordEmb 2 1 ξ‖ ≤ 1 * ‖ξ‖ := by
              rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
              simp [coordEmb, Fin.sum_univ_two]
          _ = ‖ξ‖ := one_mul _
      _ = ‖ξ‖ := one_mul _
  refine ⟨b, ⟨hb_mem, hb_norm⟩, fun i ↦ ?_⟩
  have h0 : ‖(X (v2 i) - B (v2 i)) 0‖ ≤ ‖X (v2 i) - B (v2 i)‖ := PiLp.norm_apply_le _ 0
  have hX0 : (X (v2 i)) 0 = x (v i) := by simp [X, v2, hmat2_apply, coordEmb]
  have hB0 : (B (v2 i)) 0 = b (v i) := rfl
  rw [show (X (v2 i) - B (v2 i)) 0 = x (v i) - b (v i) by
    change (X (v2 i)) 0 - (B (v2 i)) 0 = _; rw [hX0, hB0]] at h0
  exact h0.trans_lt (hB_approx i)

end KaplanskyDensity

section NormalityOnAbelian

private lemma pos_bound_on_abelian
    {K K₁ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    (N : StarSubalgebra ℂ (K →L[ℂ] K))
    (hN_vN : Set.centralizer (Set.centralizer (N : Set (K →L[ℂ] K))) = N)
    (hN_abelian : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (Ω₀ : K) (π₀ : N →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (ξ : K₁) (hξ_norm : ‖ξ‖ = 1)
    (c : ℝ) (hc : 0 < c) (q : K →L[ℂ] K) (hqN : q ∈ N) (hq : IsProj q)
    (hle : ∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * q = p →
      (⟪ξ, π₀ ⟨p, hpN⟩ ξ⟫_ℂ).re ≤ c * (⟪Ω₀, p Ω₀⟫_ℂ).re)
    (x : K →L[ℂ] K) (hxN : x ∈ N) :
    ‖π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ‖ ^ 2 ≤ c * ‖(x * q) Ω₀‖ ^ 2 := by
  let M₀ : Set (K →L[ℂ] K) := Set.centralizer (N : Set (K →L[ℂ] K))
  have hmem_N_iff : ∀ y : K →L[ℂ] K, y ∈ N ↔ y ∈ Set.centralizer M₀ := fun y ↦ by
    change y ∈ (N : Set (K →L[ℂ] K)) ↔ y ∈ Set.centralizer M₀
    rw [← hN_vN]
  let τ₀ (y : K →L[ℂ] K) : ℝ := (⟪Ω₀, y Ω₀⟫_ℂ).re
  let φ (y : K →L[ℂ] K) (hy : y ∈ N) : ℝ := (⟪ξ, π₀ ⟨y, hy⟩ ξ⟫_ℂ).re
  have hτ₀_le_of_le : ∀ {a b : K →L[ℂ] K}, a ≤ b → τ₀ a ≤ τ₀ b := fun {a b} hab ↦ by
    have hnn : 0 ≤ (⟪Ω₀, (b - a - 0) Ω₀⟫_ℂ).re := (sub_nonneg.mpr hab).re_inner_nonneg_right Ω₀
    rw [sub_zero, sub_apply, inner_sub_right, Complex.sub_re] at hnn
    linarith
  let w : K →L[ℂ] K := star (x * q) * (x * q)
  have hwN : w ∈ N := N.mul_mem (N.star_mem' (N.mul_mem hxN hqN)) (N.mul_mem hxN hqN)
  have hw0 : 0 ≤ w := star_mul_self_nonneg (x * q)
  have hLHS : ‖π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ‖ ^ 2 = φ w hwN := by
    have h1 : ⟪π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ, π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ⟫_ℂ =
        ⟪ξ, π₀ ⟨w, hwN⟩ ξ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp,
        ← map_mul]
      rfl
    have hre := congrArg Complex.re h1
    have hnl : (⟪π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ, π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ⟫_ℂ).re =
        ‖π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hnl] at hre
    exact hre
  have hRHS : ‖(x * q) Ω₀‖ ^ 2 = τ₀ w := by
    have h1 : ⟪(x * q) Ω₀, (x * q) Ω₀⟫_ℂ = ⟪Ω₀, w Ω₀⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint]
      rfl
    have hre := congrArg Complex.re h1
    have hnl : (⟪(x * q) Ω₀, (x * q) Ω₀⟫_ℂ).re = ‖(x * q) Ω₀‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hnl] at hre
    exact hre
  rw [hLHS, hRHS]
  by_cases hw_zero : w = 0
  · simp only [hw_zero, φ, τ₀]
    have hsub0 : (⟨0, hw_zero ▸ hwN⟩ : N) = 0 := rfl
    rw [hsub0, map_zero]; simp
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_zero
    have : Nontrivial (K →L[ℂ] K) := ⟨⟨w, 0, hw_zero⟩⟩
    let w₀ : K →L[ℂ] K := ‖w‖⁻¹ • w
    have hw₀N : w₀ ∈ N := N.smul_mem hwN _
    have hw₀0 : 0 ≤ w₀ := smul_nonneg (inv_nonneg.mpr hnorm_pos.le) hw0
    have hw₀_sa : IsSelfAdjoint w₀ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hw₀0).isSelfAdjoint
    have hw₀_1 : w₀ ≤ 1 := by
      rw [← cfc_id' ℝ w₀ hw₀_sa, ← cfc_one ℝ w₀ hw₀_sa]
      refine (cfc_le_iff (fun s : ℝ ↦ s) (fun _ ↦ (1 : ℝ)) w₀ continuousOn_id continuousOn_const).mpr fun s hs ↦ ?_
      have hns : ‖w₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      linarith [(abs_le.mp ((spectrum.norm_le_norm_of_mem hs).trans_eq hns)).2]
    have hw₀_q : w₀ * q = w₀ := by
      dsimp [w₀, w]; rw [smul_mul_assoc, mul_assoc (star (x * q)) (x * q) q, mul_assoc x q q, hq.idem]
    have hq_w₀ : q * w₀ = w₀ := by
      rw [hN_abelian _ hqN _ hw₀N, hw₀_q]
    have hw₀_bound : φ w₀ hw₀N ≤ c * τ₀ w₀ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
      let M₁ := M + 1
      obtain ⟨p, hp, hlo, hhi⟩ :=
        approx_pos_contraction_by_proj ((hmem_N_iff w₀).mp hw₀N) hw₀0 hw₀_1 (Nat.succ_pos M)
      let pq : Finset.Ico 1 M₁ → K →L[ℂ] K := fun j ↦ p j * q
      have hpqN : ∀ j, pq j ∈ N := fun j ↦ N.mul_mem ((hmem_N_iff _).mpr (hp j).2) hqN
      have hpq_p : ∀ j, IsProj (pq j) := fun j ↦
        (hp j).1.mul_of_comm hq (hN_abelian _ ((hmem_N_iff _).mpr (hp j).2) _ hqN)
      have hpq_le : ∀ j, pq j * q = pq j := fun j ↦ by dsimp [pq]; rw [mul_assoc, hq.idem]
      let S_op : K →L[ℂ] K := (1 / (M₁ : ℝ)) • ∑ j : Finset.Ico 1 M₁, pq j
      have hSN : S_op ∈ N := N.smul_mem (sum_mem fun j _ ↦ hpqN j) _
      have hconj_eq : q * (w₀ - (1 / (M₁ : ℝ)) • ∑ j : Finset.Ico 1 M₁, p j) * q = w₀ - S_op := by
        rw [mul_sub, sub_mul, hq_w₀, hw₀_q]
        congr 1
        dsimp [S_op, pq]
        rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hN_abelian _ hqN _ ((hmem_N_iff _).mpr (hp j).2), mul_assoc, hq.idem]
      have hlo' : (0 : K →L[ℂ] K) ≤ w₀ - S_op := by
        rw [← hconj_eq]
        have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hlo).conj_adjoint q
        rw [ContinuousLinearMap.nonneg_iff_isPositive]
        rw [show ContinuousLinearMap.adjoint q = q by
          rw [← ContinuousLinearMap.star_eq_adjoint, hq.sa.star_eq]] at hpos
        exact hpos
      have hhi' : w₀ - S_op ≤ (2 / (M₁ : ℝ)) • (1 : K →L[ℂ] K) := by
        rw [← hconj_eq]
        have hnn := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hhi)
        have hpos := hnn.conj_adjoint q
        rw [show ContinuousLinearMap.adjoint q = q by
          rw [← ContinuousLinearMap.star_eq_adjoint, hq.sa.star_eq]] at hpos
        have h1 : q * ((2 / (M₁ : ℝ)) • (1 : K →L[ℂ] K) -
            (w₀ - (1 / (M₁ : ℝ)) • ∑ j : Finset.Ico 1 M₁, p j)) * q =
            (2 / (M₁ : ℝ)) • q - q * (w₀ - (1 / (M₁ : ℝ)) • ∑ j : Finset.Ico 1 M₁, p j) * q := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hq.idem]
        have h2 : (0 : K →L[ℂ] K) ≤ (2 / (M₁ : ℝ)) • q -
            q * (w₀ - (1 / (M₁ : ℝ)) • ∑ j : Finset.Ico 1 M₁, p j) * q := by
          rw [← h1, ContinuousLinearMap.nonneg_iff_isPositive]
          exact hpos
        exact (sub_nonneg.mp h2).trans (smul_le_smul_of_nonneg_left hq.le_one (by positivity))
      have hφ_S : φ S_op hSN ≤ c * τ₀ S_op := by
        have hφ_eq : φ S_op hSN = (1 / (M₁ : ℝ)) * ∑ j : Finset.Ico 1 M₁, φ (pq j) (hpqN j) := by
          dsimp only [φ]
          have hsub_eq : (⟨S_op, hSN⟩ : N) =
            ((1 / (M₁ : ℝ) : ℝ) : ℂ) • ∑ j : Finset.Ico 1 M₁, (⟨pq j, hpqN j⟩ : N) := by
            apply Subtype.ext
            change (1 / (M₁ : ℝ)) • ∑ j : Finset.Ico 1 M₁, pq j =
              ((1 / (M₁ : ℝ) : ℝ) : ℂ) • (∑ j : Finset.Ico 1 M₁, (⟨pq j, hpqN j⟩ : N) : N).1
            rw [Complex.coe_smul]
            congr 1
            exact (map_sum N.subtype.toAddMonoidHom (fun j : Finset.Ico 1 M₁ ↦ (⟨pq j, hpqN j⟩ : N)) Finset.univ).symm
          rw [hsub_eq, map_smul, map_sum, smul_apply, sum_apply,
            inner_smul_right, inner_sum]
          simp [Complex.mul_re]
        have hτ_eq : τ₀ S_op = (1 / (M₁ : ℝ)) * ∑ j : Finset.Ico 1 M₁, τ₀ (pq j) := by
          dsimp only [τ₀, S_op]
          rw [smul_apply, sum_apply, ← Complex.coe_smul, inner_smul_right, inner_sum]
          simp [Complex.mul_re]
        rw [hφ_eq, hτ_eq, ← mul_assoc, mul_comm c, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) M₁))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (s := (Finset.univ : Finset (Finset.Ico 1 M₁))) fun j _ ↦
          hle (pq j) (hpqN j) (hpq_p j) (hpq_le j)
      have hτ_S : τ₀ S_op ≤ τ₀ w₀ := hτ₀_le_of_le (sub_nonneg.mp hlo')
      have hφ_diff : φ w₀ hw₀N - φ S_op hSN ≤ 2 / (M₁ : ℝ) := by
        let dOp : K →L[ℂ] K := (2 / (M₁ : ℝ)) • (1 : K →L[ℂ] K) - (w₀ - S_op)
        have hdN : dOp ∈ N := N.sub_mem (N.smul_mem (one_mem N) _) (N.sub_mem hw₀N hSN)
        have hpos_d : (0 : K →L[ℂ] K) ≤ dOp := sub_nonneg.mpr hhi'
        have hnn_d : 0 ≤ (⟪ξ, π₀ ⟨dOp, hdN⟩ ξ⟫_ℂ).re := by
          have hd_sa : IsSelfAdjoint dOp :=
            (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos_d).isSelfAdjoint
          let sOp : K →L[ℂ] K := cfc Real.sqrt dOp
          have hs_sa : IsSelfAdjoint sOp := cfc_predicate Real.sqrt dOp
          have hsN : sOp ∈ N := (hmem_N_iff sOp).mpr fun a ha ↦
            (hd_sa.commute_cfc ((hmem_N_iff dOp).mp hdN a ha).symm Real.sqrt).eq.symm
          have hsq : sOp * sOp = dOp := by
            have h1 : sOp * sOp = cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) dOp :=
              (cfc_mul Real.sqrt Real.sqrt dOp Real.continuous_sqrt.continuousOn
                Real.continuous_sqrt.continuousOn).symm
            have h2 : cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) dOp = cfc (fun t : ℝ ↦ t) dOp := by
              refine cfc_congr (R := ℝ) (a := dOp) fun t ht ↦ ?_
              have ht0 : 0 ≤ t := QuasispectrumRestricts.nnreal_iff.mp
                (sub_zero dOp ▸ hpos_d.spectrumRestricts) t
                (by rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl ht)
              exact Real.mul_self_sqrt ht0
            exact (h1.trans h2).trans (cfc_id' ℝ dOp hd_sa)
          have hm : (0 : K₁ →L[ℂ] K₁) ≤ π₀ ⟨dOp, hdN⟩ := by
            have heq : (⟨dOp, hdN⟩ : N) = star ⟨sOp, hsN⟩ * ⟨sOp, hsN⟩ :=
              Subtype.ext (by change dOp = star sOp * sOp; rw [hs_sa.star_eq, hsq])
            rw [heq, map_mul, map_star]
            exact star_mul_self_nonneg (π₀ ⟨sOp, hsN⟩)
          simpa using hm.re_inner_nonneg_right ξ
        have hcalc : (⟪ξ, π₀ ⟨dOp, hdN⟩ ξ⟫_ℂ).re =
            2 / (M₁ : ℝ) - (φ w₀ hw₀N - φ S_op hSN) := by
          have hsub1 : (⟨dOp, hdN⟩ : N) =
              ((2 / (M₁ : ℝ) : ℝ) : ℂ) • (1 : N) - (⟨w₀, hw₀N⟩ - ⟨S_op, hSN⟩) := by
            apply Subtype.ext; change dOp = ((2 / (M₁ : ℝ) : ℝ) : ℂ) • 1 - (w₀ - S_op)
            rw [Complex.coe_smul]
          rw [hsub1, map_sub, map_smul, map_one, map_sub, sub_apply, smul_apply,
            one_apply_eq_self, sub_apply, inner_sub_right, inner_smul_right, inner_sub_right]
          simp [φ, inner_self_eq_norm_sq_to_K, hξ_norm]
        linarith
      have h2M : 2 / (M₁ : ℝ) < ε := by
        have h1 : 1 / (M₁ : ℝ) < ε / 2 := by simpa [M₁, Nat.cast_add, Nat.cast_one] using hM
        have h2 : 2 / (M₁ : ℝ) = 2 * (1 / (M₁ : ℝ)) := by ring
        linarith
      nlinarith
    have hφ_sc : φ w hwN = ‖w‖ * φ w₀ hw₀N := by
      dsimp [φ]
      have : (⟨w, hwN⟩ : N) = (‖w‖ : ℂ) • ⟨w₀, hw₀N⟩ := by
        apply Subtype.ext; change w = (‖w‖ : ℂ) • (‖w‖⁻¹ • w)
        rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [this, map_smul, smul_apply, inner_smul_right]; simp
    have hτ_sc : τ₀ w = ‖w‖ * τ₀ w₀ := by
      dsimp [τ₀]
      have : w = ‖w‖ • w₀ := by dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      conv_lhs => rw [this]
      rw [smul_apply, ← Complex.coe_smul, inner_smul_right]; simp
    rw [hφ_sc, hτ_sc]
    exact (mul_le_mul_of_nonneg_left hw₀_bound hnorm_pos.le).trans_eq (by ring)

private lemma approx_vector_state_wot
    {K K₁ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    (N : StarSubalgebra ℂ (K →L[ℂ] K))
    (hN_vN : Set.centralizer (Set.centralizer (N : Set (K →L[ℂ] K))) = N)
    (hN_abelian : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (Ω₀ : K) (π₀ : N →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (ξ : K₁) (hξ_norm : ‖ξ‖ = 1)
    (hφ_one : (⟪ξ, π₀ ⟨1, one_mem N⟩ ξ⟫_ℂ).re = 1)
    (hφ_proj_le : ∀ {p q : K →L[ℂ] K} (hpN : p ∈ N) (hqN : q ∈ N),
      IsProj p → IsProj q → p ≤ q → (⟪ξ, π₀ ⟨p, hpN⟩ ξ⟫_ℂ).re ≤ (⟪ξ, π₀ ⟨q, hqN⟩ ξ⟫_ℂ).re)
    (h_abs_cont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → (⟪Ω₀, p Ω₀⟫_ℂ).re < δ →
        (⟪ξ, π₀ ⟨p, hpN⟩ ξ⟫_ℂ).re < ε)
    (h_hahn : ∀ c : ℝ, 0 < c → ∃ (q : K →L[ℂ] K) (_ : q ∈ N), IsProj q ∧
      (∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * q = p →
        (⟪ξ, π₀ ⟨p, hpN⟩ ξ⟫_ℂ).re ≤ c * (⟪Ω₀, p Ω₀⟫_ℂ).re) ∧
      (∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * (1 - q) = p →
        c * (⟪Ω₀, p Ω₀⟫_ℂ).re ≤ (⟪ξ, π₀ ⟨p, hpN⟩ ξ⟫_ℂ).re))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ζ ω : K, ∀ (x : K →L[ℂ] K) (hxN : x ∈ N), ‖x‖ ≤ 1 →
      ‖⟪ξ, π₀ ⟨x, hxN⟩ ξ⟫_ℂ - ⟪ζ, x ω⟫_ℂ‖ < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := h_abs_cont (ε ^ 2) (sq_pos_of_pos hε)
  let c : ℝ := 2 / δ
  have hc_pos : 0 < c := by positivity
  obtain ⟨q, hqN, hq_p, hq_le, hq_ge⟩ := h_hahn c hc_pos
  have hτ_1q : (⟪Ω₀, (1 - q) Ω₀⟫_ℂ).re < δ := by
    have h1 : c * (⟪Ω₀, (1 - q) Ω₀⟫_ℂ).re ≤ (⟪ξ, π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ⟫_ℂ).re :=
      hq_ge (1 - q) (N.sub_mem (one_mem N) hqN) hq_p.one_sub hq_p.one_sub.idem
    have h2 : (⟪ξ, π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ⟫_ℂ).re ≤ 1 := by
      rw [← hφ_one]
      exact hφ_proj_le (N.sub_mem (one_mem N) hqN) (one_mem N) hq_p.one_sub isProj_one hq_p.one_sub.le_one
    have h3 : (⟪Ω₀, (1 - q) Ω₀⟫_ℂ).re ≤ δ / 2 := by
      have : (2 / δ) * (⟪Ω₀, (1 - q) Ω₀⟫_ℂ).re ≤ 1 := h1.trans h2
      rw [div_mul_eq_mul_div, div_le_one hδ_pos] at this
      linarith
    linarith
  have hφ_1q : (⟪ξ, π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ⟫_ℂ).re < ε ^ 2 :=
    hδ (1 - q) (N.sub_mem (one_mem N) hqN) hq_p.one_sub hτ_1q
  let L₀ : Submodule ℂ K := Submodule.span ℂ (Set.range fun x : N ↦ (x.1 * q) Ω₀)
  let L : Submodule ℂ K := L₀.topologicalClosure
  have hL_closed : IsClosed (L : Set K) := isClosed_closure
  have : CompleteSpace L := hL_closed.completeSpace_coe
  have hsub_eq : (L₀ : Set K) = Set.range fun x : N ↦ (x.1 * q) Ω₀ := by
    apply Set.Subset.antisymm _ Submodule.subset_span
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hu hv =>
      rcases hu with ⟨x₁, rfl⟩; rcases hv with ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, by simp [add_mul, add_apply]⟩
    | smul a _ _ hu =>
      rcases hu with ⟨x₁, rfl⟩
      exact ⟨a • x₁, by simp [smul_apply]⟩
  have hbd : ∀ x : N, ‖⟪ξ, π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ⟫_ℂ‖ ≤ Real.sqrt c * ‖(x.1 * q) Ω₀‖ := by
    intro x
    have hcs : ‖⟪ξ, π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ⟫_ℂ‖ ≤ ‖π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ‖ := by
      have hni : ‖⟪ξ, π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ⟫_ℂ‖ ≤
          ‖ξ‖ * ‖π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ‖ := norm_inner_le_norm _ _
      rwa [hξ_norm, one_mul] at hni
    have hsq := pos_bound_on_abelian N hN_vN hN_abelian Ω₀ π₀ ξ hξ_norm c hc_pos q hqN hq_p hq_le x.1 x.2
    have hsqrt : ‖π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ‖ ≤ Real.sqrt c * ‖(x.1 * q) Ω₀‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ)),
        ← Real.sqrt_sq (norm_nonneg ((x.1 * q) Ω₀)), ← Real.sqrt_mul hc_pos.le]
      exact Real.sqrt_le_sqrt hsq
    exact hcs.trans hsqrt
  have hmem_range : ∀ y : L₀, ∃ x : N, (x.1 * q) Ω₀ = y.1 := fun y ↦ by
    have hy : y.1 ∈ (L₀ : Set K) := y.2
    rwa [hsub_eq] at hy
  obtain ⟨fFun, hfFun_spec⟩ : ∃ fFun : L₀ → ℂ,
      ∀ (y : L₀) (x : N), (x.1 * q) Ω₀ = y.1 →
        fFun y = ⟪ξ, π₀ ⟨x.1 * q, N.mul_mem x.2 hqN⟩ ξ⟫_ℂ := by
    refine ⟨fun y ↦ ⟪ξ, π₀ ⟨(hmem_range y).choose.1 * q, N.mul_mem (hmem_range y).choose.2 hqN⟩ ξ⟫_ℂ,
      fun y x hx ↦ ?_⟩
    have hdiff0 : (((hmem_range y).choose.1 - x.1) * q) Ω₀ = 0 := by
      rw [sub_mul, sub_apply, (hmem_range y).choose_spec, hx, sub_self]
    have hbd0 := hbd ((hmem_range y).choose - x)
    change ‖⟪ξ, π₀ ⟨((hmem_range y).choose.1 - x.1) * q, _⟩ ξ⟫_ℂ‖ ≤
      Real.sqrt c * ‖(((hmem_range y).choose.1 - x.1) * q) Ω₀‖ at hbd0
    rw [hdiff0, norm_zero, mul_zero] at hbd0
    have heq0 : ⟪ξ, π₀ ⟨((hmem_range y).choose.1 - x.1) * q,
        N.mul_mem (N.sub_mem (hmem_range y).choose.2 x.2) hqN⟩ ξ⟫_ℂ = 0 :=
      norm_eq_zero.mp (le_antisymm hbd0 (norm_nonneg _))
    have hsub' : (⟨((hmem_range y).choose.1 - x.1) * q,
          N.mul_mem (N.sub_mem (hmem_range y).choose.2 x.2) hqN⟩ : N) =
        ⟨(hmem_range y).choose.1 * q, N.mul_mem (hmem_range y).choose.2 hqN⟩ -
          ⟨x.1 * q, N.mul_mem x.2 hqN⟩ :=
      Subtype.ext (sub_mul _ _ _)
    rw [hsub', map_sub, sub_apply, inner_sub_right, sub_eq_zero] at heq0
    exact heq0
  have hfFun_add : ∀ y₁ y₂ : L₀, fFun (y₁ + y₂) = fFun y₁ + fFun y₂ := by
    intro y₁ y₂
    rcases hmem_range y₁ with ⟨x₁, hx₁⟩
    rcases hmem_range y₂ with ⟨x₂, hx₂⟩
    have hsum : ((x₁ + x₂).1 * q) Ω₀ = (y₁ + y₂).1 := by
      change ((x₁.1 + x₂.1) * q) Ω₀ = y₁.1 + y₂.1
      rw [add_mul, add_apply, hx₁, hx₂]
    rw [hfFun_spec (y₁ + y₂) (x₁ + x₂) hsum, hfFun_spec y₁ x₁ hx₁, hfFun_spec y₂ x₂ hx₂]
    have hsub' : (⟨(x₁ + x₂).1 * q, N.mul_mem (x₁ + x₂).2 hqN⟩ : N) =
        ⟨x₁.1 * q, N.mul_mem x₁.2 hqN⟩ + ⟨x₂.1 * q, N.mul_mem x₂.2 hqN⟩ :=
      Subtype.ext (add_mul _ _ _)
    rw [hsub', map_add, add_apply, inner_add_right]
  have hfFun_smul : ∀ (a : ℂ) (y : L₀), fFun (a • y) = a • fFun y := by
    intro a y
    rcases hmem_range y with ⟨x, hx⟩
    have hsm : ((a • x).1 * q) Ω₀ = (a • y).1 := by
      change ((a • x.1) * q) Ω₀ = a • y.1
      rw [smul_mul_assoc, smul_apply, hx]
    rw [hfFun_spec (a • y) (a • x) hsm, hfFun_spec y x hx]
    have hsub' : (⟨(a • x).1 * q, N.mul_mem (a • x).2 hqN⟩ : N) =
        a • ⟨x.1 * q, N.mul_mem x.2 hqN⟩ :=
      Subtype.ext (by change (a • x.1) * q = a • (x.1 * q); exact smul_mul_assoc a x.1 q)
    rw [hsub', map_smul, smul_apply, inner_smul_right]; rfl
  have hfFun_bd : ∀ y : L₀, ‖fFun y‖ ≤ Real.sqrt c * ‖y‖ := by
    intro y
    rcases hmem_range y with ⟨x, hx⟩
    rw [hfFun_spec y x hx]
    exact (hbd x).trans_eq (congrArg (Real.sqrt c * ‖·‖) hx)
  let f₀Lin : L₀ →ₗ[ℂ] ℂ :=
    { toFun := fFun
      map_add' := hfFun_add
      map_smul' := hfFun_smul }
  let f₀ : L₀ →L[ℂ] ℂ := f₀Lin.mkContinuous (Real.sqrt c) hfFun_bd
  let ι : L₀ →ₗᵢ[ℂ] L :=
    { toLinearMap := Submodule.inclusion (Submodule.le_topologicalClosure L₀)
      norm_map' := fun _ ↦ rfl }
  have hι_dense : DenseRange ι := by
    rw [denseRange_iff_closure_range]
    apply Set.Subset.antisymm (Set.subset_univ _)
    rintro ⟨y, hy⟩ _
    change y ∈ closure (L₀ : Set K) at hy
    rw [Metric.mem_closure_iff] at hy ⊢
    intro r hr
    obtain ⟨z, hz, hdist⟩ := hy r hr
    exact ⟨⟨z, Submodule.le_topologicalClosure L₀ hz⟩, ⟨⟨z, hz⟩, rfl⟩, hdist⟩
  let f : StrongDual ℂ L := f₀Lin.extendOfNorm ι.toLinearMap
  have hf_eq : ∀ y : L₀, f (ι y) = f₀ y :=
    LinearMap.extendOfNorm_eq hι_dense ⟨Real.sqrt c, hfFun_bd⟩
  have hN_closed : IsClosed (N : Set (K →L[ℂ] K)) := by
    rw [show (N : Set (K →L[ℂ] K)) = Set.centralizer (Set.centralizer (N : Set (K →L[ℂ] K))) from
      hN_vN.symm]
    exact isClosed_of_isClosed_wot (isClosed_centralizer_wot _)
  let _ : IsClosed (N : Set (K →L[ℂ] K)) := hN_closed
  let ζL : L := (InnerProductSpace.toDual ℂ L).symm f
  refine ⟨ζL.1, q Ω₀, fun x hxN hx_norm ↦ ?_⟩
  have hinner_eq : ⟪ζL.1, x (q Ω₀)⟫_ℂ = ⟪ξ, π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ⟫_ℂ := by
    have h1 : ⟪ζL.1, x (q Ω₀)⟫_ℂ = f (ι ⟨(x * q) Ω₀, Submodule.subset_span ⟨⟨x, hxN⟩, rfl⟩⟩) := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := L)
        (x := ι ⟨(x * q) Ω₀, Submodule.subset_span ⟨⟨x, hxN⟩, rfl⟩⟩) (y := f)
      exact this
    rw [h1, hf_eq]
    exact hfFun_spec _ ⟨x, hxN⟩ rfl
  rw [hinner_eq]
  have hdiff_eq : ⟪ξ, π₀ ⟨x, hxN⟩ ξ⟫_ℂ - ⟪ξ, π₀ ⟨x * q, N.mul_mem hxN hqN⟩ ξ⟫_ℂ =
      ⟪ξ, π₀ ⟨x, hxN⟩ (π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ)⟫_ℂ := by
    rw [← inner_sub_right]
    congr 1
    have hs : (⟨x, hxN⟩ : N) - ⟨x * q, N.mul_mem hxN hqN⟩ =
        ⟨x, hxN⟩ * ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ :=
      Subtype.ext (by change x - x * q = x * (1 - q); rw [mul_sub, mul_one])
    change (π₀ ⟨x, hxN⟩ - π₀ ⟨x * q, N.mul_mem hxN hqN⟩) ξ = _
    rw [← map_sub, hs, map_mul]; rfl
  rw [hdiff_eq]
  have hπ1q_norm : ‖π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ‖ < ε := by
    have hπp : IsProj (π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩) :=
      ⟨(show IsSelfAdjoint (⟨1 - q, N.sub_mem (one_mem N) hqN⟩ : N) from
          Subtype.ext hq_p.one_sub.sa.star_eq).map π₀,
        by rw [← map_mul]; exact congrArg π₀ (Subtype.ext hq_p.one_sub.idem)⟩
    have hsq : ‖π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ‖ ^ 2 =
        (⟪ξ, π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ⟫_ℂ).re := hπp.norm_apply_sq ξ
    rw [← sq_lt_sq₀ (norm_nonneg _) hε.le, hsq]
    exact hφ_1q
  calc
    ‖⟪ξ, π₀ ⟨x, hxN⟩ (π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ)⟫_ℂ‖
      ≤ ‖ξ‖ * ‖π₀ ⟨x, hxN⟩ (π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖π₀ ⟨x, hxN⟩‖ * ‖π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ‖) := by
        rw [hξ_norm]; gcongr; exact (π₀ ⟨x, hxN⟩).le_opNorm _
    _ ≤ 1 * (‖x‖ * ‖π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ‖) := by
        gcongr; exact starAlgHom_norm_le π₀ ⟨x, hxN⟩
    _ ≤ 1 * (1 * ‖π₀ ⟨1 - q, N.sub_mem (one_mem N) hqN⟩ ξ‖) := by gcongr
    _ < ε := by simpa using hπ1q_norm

open Classical in
/-- **Blackadar, Theorem III.2.1.4.** Let `N ⊆ B(K)` be an abelian von Neumann algebra with a
separating unit vector `Ω₀`. Any unital representation `π₀ : N →⋆ₐ[ℂ] B(K₁)` preserving strong
limits of projections decreasing to `0` is continuous on the unit ball of `N` in the WOT. -/
theorem wotContinuousOnUnitBall_of_proj_sot
    {K K₁ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    (N : StarSubalgebra ℂ (K →L[ℂ] K))
    (hN_vN : Set.centralizer (Set.centralizer (N : Set (K →L[ℂ] K))) = N)
    (hN_abelian : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (Ω₀ : K) (hΩ₀_norm : ‖Ω₀‖ = 1) (hΩ₀_sep : ∀ x ∈ N, x Ω₀ = 0 → x = 0)
    (π₀ : N →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁))
    (hπ₀_seq : ∀ (P : ℕ → K →L[ℂ] K) (hP_mem : ∀ n, P n ∈ N),
      (∀ n, IsProj (P n)) →
      (∀ {m n}, m ≤ n → P n * P m = P n) →
      (∀ v : K, Tendsto (fun n ↦ P n v) atTop (nhds 0)) →
      ∀ ξ : K₁, Tendsto (fun n ↦ ⟪ξ, π₀ ⟨P n, hP_mem n⟩ ξ⟫_ℂ) atTop (nhds 0)) :
    @ContinuousOn (K →L[ℂ] K) (K₁ →L[ℂ] K₁) (wotTopology K) (wotTopology K₁)
      (fun x ↦ if hx : x ∈ N then π₀ ⟨x, hx⟩ else 0)
      {x : K →L[ℂ] K | x ∈ N ∧ ‖x‖ ≤ 1} := by
  classical
  let M₀ : Set (K →L[ℂ] K) := Set.centralizer (N : Set (K →L[ℂ] K))
  have hM₀_star : ∀ a ∈ M₀, star a ∈ M₀ := fun _ ha ↦
    star_mem_centralizer_of_star_closed (fun _ hx ↦ star_mem hx) ha
  have hmem_N_iff : ∀ x : K →L[ℂ] K, x ∈ N ↔ x ∈ Set.centralizer M₀ := fun x ↦ by
    change x ∈ (N : Set (K →L[ℂ] K)) ↔ x ∈ Set.centralizer M₀
    rw [← hN_vN]
  let τ₀ (x : K →L[ℂ] K) : ℝ := (⟪Ω₀, x Ω₀⟫_ℂ).re
  have hτ₀_proj_nn : ∀ {p : K →L[ℂ] K}, IsProj p → 0 ≤ τ₀ p := fun hp ↦ by
    dsimp [τ₀]; rw [← hp.norm_apply_sq Ω₀]; exact sq_nonneg _
  have hτ₀_proj_eq_zero : ∀ {p : K →L[ℂ] K}, p ∈ N → IsProj p → τ₀ p = 0 → p = 0 := by
    intro p hpN hp h0
    dsimp [τ₀] at h0
    rw [← hp.norm_apply_sq Ω₀] at h0
    exact hΩ₀_sep p hpN (norm_eq_zero.mp (by nlinarith [norm_nonneg (p Ω₀)]))
  have hτ₀_add : ∀ x y : K →L[ℂ] K, τ₀ (x + y) = τ₀ x + τ₀ y := fun x y ↦ by
    simp [τ₀, add_apply, inner_add_right]
  have hτ₀_sub : ∀ x y : K →L[ℂ] K, τ₀ (x - y) = τ₀ x - τ₀ y := fun x y ↦ by
    simp [τ₀, sub_apply, inner_sub_right]
  have hτ₀_one : τ₀ 1 = 1 := by simp [τ₀, inner_self_eq_norm_sq_to_K, hΩ₀_norm]
  have hτ₀_le_of_le : ∀ {x y : K →L[ℂ] K}, x ≤ y → τ₀ x ≤ τ₀ y := fun {x y} hxy ↦ by
    have hnn : 0 ≤ (⟪Ω₀, (y - x - 0) Ω₀⟫_ℂ).re := (sub_nonneg.mpr hxy).re_inner_nonneg_right Ω₀
    rw [sub_zero, sub_apply, inner_sub_right, Complex.sub_re] at hnn
    linarith
  -- First prove continuity on the unit ball for the vector state of a unit vector `ξ`.
  have h_vec_cont : ∀ (ξ : K₁), ‖ξ‖ = 1 →
      @ContinuousOn (K →L[ℂ] K) ℂ (wotTopology K) inferInstance
        (fun x ↦ if hx : x ∈ N then ⟪ξ, π₀ ⟨x, hx⟩ ξ⟫_ℂ else 0)
        {x : K →L[ℂ] K | x ∈ N ∧ ‖x‖ ≤ 1} := by
    intro ξ hξ_norm
    let φ (x : K →L[ℂ] K) (hx : x ∈ N) : ℝ := (⟪ξ, π₀ ⟨x, hx⟩ ξ⟫_ℂ).re
    have hφ_proj_nn : ∀ {p : K →L[ℂ] K} (hpN : p ∈ N), IsProj p → 0 ≤ φ p hpN := by
      intro p hpN hp
      have hπp : IsProj (π₀ ⟨p, hpN⟩) :=
        ⟨(show IsSelfAdjoint (⟨p, hpN⟩ : N) from Subtype.ext hp.sa.star_eq).map π₀,
          by rw [← map_mul]; exact congrArg π₀ (Subtype.ext hp.idem)⟩
      dsimp [φ]; rw [← hπp.norm_apply_sq ξ]; exact sq_nonneg _
    have hφ_proj_le : ∀ {p q : K →L[ℂ] K} (hpN : p ∈ N) (hqN : q ∈ N),
        IsProj p → IsProj q → p ≤ q → φ p hpN ≤ φ q hqN := by
      intro p q hpN hqN hp hq hle
      have hsub : IsProj (q - p) := hq.sub_of_mul_eq hp ((hp.le_iff_mul_eq hq).mp hle)
      have hnn := hφ_proj_nn (N.sub_mem hqN hpN) hsub
      have heq : φ (q - p) (N.sub_mem hqN hpN) = φ q hqN - φ p hpN := by
        simp [φ, show (⟨q - p, N.sub_mem hqN hpN⟩ : N) = ⟨q, hqN⟩ - ⟨p, hpN⟩ from rfl,
          map_sub, sub_apply, inner_sub_right]
      linarith
    have hφ_one : φ 1 (one_mem N) = 1 := by
      dsimp [φ]
      change (⟪ξ, (π₀ 1) ξ⟫_ℂ).re = 1
      rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ_norm]
      norm_num
    have hφ_add : ∀ {x y : K →L[ℂ] K} (hx : x ∈ N) (hy : y ∈ N),
        φ (x + y) (N.add_mem hx hy) = φ x hx + φ y hy := fun {x y} hx hy ↦ by
      dsimp only [φ]
      rw [show (⟨x + y, N.add_mem hx hy⟩ : N) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl]
      simp only [map_add, add_apply, inner_add_right, Complex.add_re]
    have hφ_sub : ∀ {x y : K →L[ℂ] K} (hx : x ∈ N) (hy : y ∈ N),
        φ (x - y) (N.sub_mem hx hy) = φ x hx - φ y hy := fun {x y} hx hy ↦ by
      dsimp only [φ]
      rw [show (⟨x - y, N.sub_mem hx hy⟩ : N) = ⟨x, hx⟩ - ⟨y, hy⟩ from rfl]
      simp only [map_sub, sub_apply, inner_sub_right, Complex.sub_re]
    have hfinSup_mem : ∀ (h : ℕ → K →L[ℂ] K), (∀ j, h j ∈ N) → ∀ n : ℕ, finSupProj h n ∈ N := by
      intro h hm n
      induction n with
      | zero => exact zero_mem N
      | succ n ih => exact N.add_mem ih (N.mul_mem (N.sub_mem (one_mem N) ih) (hm n))
    have hjoin : ∀ (h : ℕ → K →L[ℂ] K), (∀ j, h j ∈ N) → (∀ j, IsProj (h j)) →
        ∃ q : K →L[ℂ] K, q ∈ N ∧ IsProj q ∧ (∀ j, h j ≤ q) ∧
          (∀ R : K →L[ℂ] K, IsProj R → (∀ j, h j ≤ R) → q ≤ R) ∧
          (∀ v : K, Tendsto (fun n ↦ finSupProj h n v) atTop (nhds (q v))) ∧
          (Summable (fun j ↦ τ₀ (h j)) → τ₀ q ≤ ∑' j : ℕ, τ₀ (h j)) := by
      intro h hm hp
      have hcomm : ∀ i j, h i * h j = h j * h i := fun i j ↦ hN_abelian _ (hm i) _ (hm j)
      have hsp := finSupProj_spec h hp hcomm
      have hinc : ∀ {m n}, m ≤ n → finSupProj h m ≤ finSupProj h n := fun hmn ↦
        (hsp _).2.2.2.1 (hsp _).1 fun j hj ↦ (hsp _).2.2.1 j (lt_of_lt_of_le hj hmn)
      obtain ⟨q, hq_proj, hq_tend, hq_ge, hq_lub, hq_comm⟩ :=
        tendsto_increasing_proj (finSupProj h) (fun n ↦ (hsp n).1) hinc
      have hq_mem : q ∈ N := (hmem_N_iff q).mpr fun a ha ↦
        (hq_comm a fun n ↦ ha _ (hfinSup_mem h hm n)).symm
      refine ⟨q, hq_mem, hq_proj,
        fun j ↦ ((hsp (j + 1)).2.2.1 j (Nat.lt_succ_self j)).trans (hq_ge (j + 1)),
        fun R hR hRge ↦ hq_lub R hR fun n ↦ (hsp n).2.2.2.1 hR fun j _ ↦ hRge j, hq_tend,
        fun hsum ↦ ?_⟩
      have ht : Tendsto (fun n : ℕ ↦ τ₀ (finSupProj h n)) atTop (nhds (τ₀ q)) :=
        Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (hq_tend Ω₀))
      exact le_of_tendsto ht (Eventually.of_forall fun n ↦
        ((hsp n).2.2.2.2 Ω₀).trans (hsum.sum_le_tsum (Finset.range n) fun j _ ↦ hτ₀_proj_nn (hp j)))
    -- Subtract the limit projection to reduce to a sequence decreasing strongly to zero.
    have hφ_dec_tend : ∀ (P : ℕ → K →L[ℂ] K) (hPm : ∀ n, P n ∈ N)
        (hPp : ∀ n, IsProj (P n)) (hPd : ∀ {m n}, m ≤ n → P n * P m = P n)
        (Q : K →L[ℂ] K) (hQm : Q ∈ N) (hQp : IsProj Q)
        (hQt : ∀ v : K, Tendsto (fun n ↦ P n v) atTop (nhds (Q v)))
        (hQle : ∀ n, Q ≤ P n),
        Tendsto (fun n ↦ φ (P n) (hPm n)) atTop (nhds (φ Q hQm)) := by
      intro P hPm hPp hPd Q hQm hQp hQt hQle
      let D : ℕ → K →L[ℂ] K := fun n ↦ P n - Q
      have hDm : ∀ n, D n ∈ N := fun n ↦ N.sub_mem (hPm n) hQm
      have hDp : ∀ n, IsProj (D n) := fun n ↦
        (hPp n).sub_of_mul_eq hQp ((hQp.le_iff_mul_eq (hPp n)).mp (hQle n))
      have hDd : ∀ {m n}, m ≤ n → D n * D m = D n := fun {m n} hmn ↦ by
        have h1 : Q * P m = Q := (hQp.le_iff_mul_eq (hPp m)).mp (hQle m)
        have h2 : P n * Q = Q := hQp.mul_eq_of_le (hPp n) (hQle n)
        dsimp [D]
        rw [sub_mul, mul_sub, mul_sub, hPd hmn, h2, h1, hQp.idem]
        abel
      have hDt : ∀ v : K, Tendsto (fun n ↦ D n v) atTop (nhds 0) := fun v ↦ by
        have h := (hQt v).sub (tendsto_const_nhds (x := Q v))
        simpa [D, sub_apply] using h
      have h0 := Complex.continuous_re.continuousAt.tendsto.comp
        (hπ₀_seq D hDm hDp hDd hDt ξ)
      have hadd := h0.add (tendsto_const_nhds (x := φ Q hQm))
      have heq : (fun n ↦ (⟪ξ, π₀ ⟨D n, hDm n⟩ ξ⟫_ℂ).re + φ Q hQm) =
          fun n ↦ φ (P n) (hPm n) := by
        ext n
        have := hφ_sub (hPm n) hQm
        change φ (D n) (hDm n) + φ Q hQm = φ (P n) (hPm n)
        linarith
      simpa [heq] using hadd
    -- On projections, `φ` is absolutely continuous with respect to `τ₀`.
    have h_abs_cont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → τ₀ p < δ → φ p hpN < ε := by
      intro ε hε
      by_contra hno
      push Not at hno
      have hex : ∀ k : ℕ, ∃ p : K →L[ℂ] K, ∃ hpN : p ∈ N, IsProj p ∧
          τ₀ p < (1 / 2 : ℝ) ^ (k + 1) ∧ ε ≤ φ p hpN := fun k ↦ hno _ (by positivity)
      choose e he_mem he_proj he_τ he_φ using hex
      have htail : ∀ n : ℕ, ∃ q : K →L[ℂ] K, ∃ hqN : q ∈ N, IsProj q ∧
          (∀ j : ℕ, e (n + j) ≤ q) ∧
          (∀ R : K →L[ℂ] K, IsProj R → (∀ j : ℕ, e (n + j) ≤ R) → q ≤ R) ∧
          τ₀ q ≤ (1 / 2 : ℝ) ^ n := by
        intro n
        obtain ⟨q, hqN, hqp, hge, hlub, _, htr⟩ :=
          hjoin (fun j ↦ e (n + j)) (fun j ↦ he_mem (n + j)) (fun j ↦ he_proj (n + j))
        have hsum_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (n + j + 1)) := by
          have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (n + j + 1)) =
              fun j ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ j := by ext j; rw [← pow_add]; ring_nf
          rw [heq]; exact summable_geometric_two.mul_left _
        have hsum_e : Summable (fun j : ℕ ↦ τ₀ (e (n + j))) :=
          Summable.of_nonneg_of_le (fun j ↦ hτ₀_proj_nn (he_proj (n + j)))
            (fun j ↦ (he_τ (n + j)).le) hsum_geom
        have htsum : ∑' j : ℕ, τ₀ (e (n + j)) ≤ (1 / 2 : ℝ) ^ n := by
          refine (Summable.tsum_le_tsum (fun j ↦ (he_τ (n + j)).le) hsum_e hsum_geom).trans_eq ?_
          have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (n + j + 1)) =
              fun j ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ j := by ext j; rw [← pow_add]; ring_nf
          rw [heq, tsum_mul_left, tsum_geometric_two]; ring
        exact ⟨q, hqN, hqp, hge, hlub, (htr hsum_e).trans htsum⟩
      choose Q hQ_mem hQ_proj hQ_ge hQ_lub hQ_τ using htail
      have hQ_dec : ∀ {m n : ℕ}, m ≤ n → Q n * Q m = Q n := fun {m n} hmn ↦
        ((hQ_proj n).le_iff_mul_eq (hQ_proj m)).mp
          (hQ_lub n (Q m) (hQ_proj m) fun j ↦ by
            have := hQ_ge m (n - m + j)
            rwa [show m + (n - m + j) = n + j by omega] at this)
      obtain ⟨Qinf, hQinf_proj, hQinf_tend, hQinf_le, _, hQinf_comm⟩ :=
        tendsto_decreasing_proj Q hQ_proj hQ_dec
      have hQinf_mem : Qinf ∈ N := (hmem_N_iff Qinf).mpr fun a ha ↦
        (hQinf_comm a fun n ↦ ha _ (hQ_mem n)).symm
      have hQinf_zero : Qinf = 0 := by
        refine hτ₀_proj_eq_zero hQinf_mem hQinf_proj ?_
        have hle : ∀ n : ℕ, τ₀ Qinf ≤ (1 / 2 : ℝ) ^ n := fun n ↦
          (hτ₀_le_of_le (hQinf_le n)).trans (hQ_τ n)
        have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hle)) (hτ₀_proj_nn hQinf_proj)
      have hQ_tend0 : ∀ v : K, Tendsto (fun n ↦ Q n v) atTop (nhds 0) := fun v ↦ by
        simpa [hQinf_zero] using hQinf_tend v
      have hφ_tend0 := Complex.continuous_re.continuousAt.tendsto.comp
        (hπ₀_seq Q hQ_mem hQ_proj hQ_dec hQ_tend0 ξ)
      have hge_ε : ∀ n : ℕ, ε ≤ (⟪ξ, π₀ ⟨Q n, hQ_mem n⟩ ξ⟫_ℂ).re := fun n ↦
        (he_φ n).trans (hφ_proj_le (he_mem n) (hQ_mem n) (he_proj n) (hQ_proj n)
          (by simpa using hQ_ge n 0))
      have hcontr : ε ≤ 0 := ge_of_tendsto hφ_tend0 (Eventually.of_forall hge_ε)
      linarith
    -- For each `c > 0`, split `1` into parts on which `φ ≤ c τ₀` and `φ ≥ c τ₀`, respectively.
    have h_hahn : ∀ c : ℝ, 0 < c → ∃ q : K →L[ℂ] K, ∃ hqN : q ∈ N, IsProj q ∧
        (∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * q = p → φ p hpN ≤ c * τ₀ p) ∧
        (∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * (1 - q) = p → c * τ₀ p ≤ φ p hpN) := by
      intro c hc
      let Δ (p : K →L[ℂ] K) (hpN : p ∈ N) : ℝ := φ p hpN - c * τ₀ p
      let 𝒬 : Set (K →L[ℂ] K) :=
        {q : K →L[ℂ] K | ∃ hqN : q ∈ N, IsProj q ∧
          ∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * q = p → Δ p hpN ≤ 0}
      have h0_mem : (0 : K →L[ℂ] K) ∈ 𝒬 := ⟨zero_mem N, isProj_zero, fun p hpN _ hp0 ↦ by
        simp only [mul_zero] at hp0; subst hp0
        dsimp only [Δ, φ, τ₀]
        change (⟪ξ, (π₀ 0) ξ⟫_ℂ).re - c * (⟪Ω₀, (0 : K →L[ℂ] K) Ω₀⟫_ℂ).re ≤ 0
        rw [map_zero]; simp⟩
      let s : ℝ := sSup (τ₀ '' 𝒬)
      have hbdd : BddAbove (τ₀ '' 𝒬) := ⟨1, by
        rintro _ ⟨q, ⟨_, hqp, _⟩, rfl⟩
        exact (hτ₀_le_of_le hqp.le_one).trans_eq hτ₀_one⟩
      have hpick : ∀ k : ℕ, ∃ q ∈ 𝒬, s - 1 / ((k : ℝ) + 1) < τ₀ q := fun k ↦ by
        have hlt : s - 1 / ((k : ℝ) + 1) < s := by
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        obtain ⟨_, ⟨q, hq, rfl⟩, hgt⟩ :=
          exists_lt_of_lt_csSup (⟨τ₀ 0, Set.mem_image_of_mem τ₀ h0_mem⟩ : (τ₀ '' 𝒬).Nonempty) hlt
        exact ⟨q, hq, hgt⟩
      choose qseq hq_in hq_gt using hpick
      have hq_mem : ∀ k, qseq k ∈ N := fun k ↦ (hq_in k).choose
      have hq_proj : ∀ k, IsProj (qseq k) := fun k ↦ (hq_in k).choose_spec.1
      have hq_neg : ∀ k (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * qseq k = p → Δ p hpN ≤ 0 :=
        fun k ↦ (hq_in k).choose_spec.2
      -- Build `qstar` as the increasing SOT limit of `Qn n = finSupProj qseq n`.
      let Qn : ℕ → K →L[ℂ] K := finSupProj qseq
      have hQn_mem : ∀ n, Qn n ∈ N := hfinSup_mem qseq hq_mem
      have hsp := finSupProj_spec qseq hq_proj fun i j ↦ hN_abelian _ (hq_mem i) _ (hq_mem j)
      have hQn_proj : ∀ n, IsProj (Qn n) := fun n ↦ (hsp n).1
      have hQn_inc : ∀ {m n}, m ≤ n → Qn m ≤ Qn n := fun hmn ↦
        (hsp _).2.2.2.1 (hsp _).1 fun j hj ↦ (hsp _).2.2.1 j (lt_of_lt_of_le hj hmn)
      obtain ⟨qstar, hqs_proj, hqs_tend, hqs_ge, _, hqs_comm⟩ :=
        tendsto_increasing_proj Qn hQn_proj hQn_inc
      have hqs_mem : qstar ∈ N := (hmem_N_iff qstar).mpr fun a ha ↦
        (hqs_comm a fun n ↦ ha _ (hQn_mem n)).symm
      have hQn_neg : ∀ n (r : K →L[ℂ] K) (hrN : r ∈ N), IsProj r → r * Qn n = r → Δ r hrN ≤ 0 := by
        intro n; induction n with
        | zero =>
          intro r hrN _ hr0; simp [Qn, finSupProj] at hr0; subst hr0
          dsimp only [Δ, φ, τ₀]
          change (⟪ξ, (π₀ 0) ξ⟫_ℂ).re - c * (⟪Ω₀, (0 : K →L[ℂ] K) Ω₀⟫_ℂ).re ≤ 0
          rw [map_zero]; simp
        | succ n ih =>
          intro r hrN hr hrq
          have hqn_p : IsProj (Qn n) := hQn_proj n
          have hcn : Qn n * qseq n = qseq n * Qn n := (hsp n).2.1 n
          have hr_c_qn : r * Qn n = Qn n * r := hN_abelian _ hrN _ (hQn_mem n)
          let r₁ := r * Qn n
          let r₂ := r * (1 - Qn n)
          have hr₁_m : r₁ ∈ N := N.mul_mem hrN (hQn_mem n)
          have hr₂_m : r₂ ∈ N := N.mul_mem hrN (N.sub_mem (one_mem N) (hQn_mem n))
          have hr₁_p : IsProj r₁ := hr.mul_of_comm hqn_p hr_c_qn
          have hr₂_p : IsProj r₂ := hr.mul_of_comm hqn_p.one_sub
            (by rw [mul_sub, sub_mul, mul_one, one_mul, hr_c_qn])
          have hr₁_le : r₁ * Qn n = r₁ := by dsimp [r₁]; rw [mul_assoc, hqn_p.idem]
          have hr₂_le : r₂ * qseq n = r₂ := by
            have h1 : (1 - Qn n) * Qn (n + 1) = (1 - Qn n) * qseq n := by
              change (1 - Qn n) * (Qn n + (1 - Qn n) * qseq n) = _
              rw [mul_add,
                show (1 - Qn n) * Qn n = 0 by rw [sub_mul, one_mul, hqn_p.idem, sub_self],
                zero_add, ← mul_assoc, hqn_p.one_sub.idem]
            have h2 : r₂ * qseq n = r * ((1 - Qn n) * Qn (n + 1)) := by
              dsimp [r₂]; rw [mul_assoc, h1]
            have h3 : r₂ = r * (1 - Qn n) := rfl
            have hcomm1 : (1 - Qn n) * Qn (n + 1) = Qn (n + 1) * (1 - Qn n) :=
              hN_abelian _ (N.sub_mem (one_mem N) (hQn_mem n)) _ (hQn_mem (n + 1))
            rw [h2, hcomm1, ← mul_assoc, hrq]
          have hsum_r : r₁ + r₂ = r := by dsimp [r₁, r₂]; rw [← mul_add, add_sub_cancel, mul_one]
          have hΔ_eq : Δ r hrN = Δ r₁ hr₁_m + Δ r₂ hr₂_m := by
            have h1 := hφ_add hr₁_m hr₂_m
            have h2 := hτ₀_add r₁ r₂
            have hφ_eq : φ (r₁ + r₂) (N.add_mem hr₁_m hr₂_m) = φ r hrN := by
              dsimp only [φ]
              rw [show (⟨r₁ + r₂, N.add_mem hr₁_m hr₂_m⟩ : N) = ⟨r, hrN⟩ from Subtype.ext hsum_r]
            rw [hφ_eq] at h1
            rw [hsum_r] at h2
            dsimp only [Δ]; rw [h1, h2]; ring
          rw [hΔ_eq]
          linarith [ih r₁ hr₁_m hr₁_p hr₁_le, hq_neg n r₂ hr₂_m hr₂_p hr₂_le]
      have hqs_neg : ∀ (p : K →L[ℂ] K) (hpN : p ∈ N), IsProj p → p * qstar = p → Δ p hpN ≤ 0 := by
        intro p hpN hp hpq
        let Pseq : ℕ → K →L[ℂ] K := fun n ↦ p - p * Qn n
        have hP_m : ∀ n, Pseq n ∈ N := fun n ↦ N.sub_mem hpN (N.mul_mem hpN (hQn_mem n))
        have hP_p : ∀ n, IsProj (Pseq n) := fun n ↦ by
          have hsub_p := hp.mul_of_comm (hQn_proj n) (hN_abelian _ hpN _ (hQn_mem n))
          exact hp.sub_of_mul_eq hsub_p
            (by rw [mul_assoc, hN_abelian _ (hQn_mem n) _ hpN, ← mul_assoc, hp.idem])
        have hP_d : ∀ {m n}, m ≤ n → Pseq n * Pseq m = Pseq n := fun {m n} hmn ↦ by
          have hmn_q : Qn m * Qn n = Qn m := ((hQn_proj m).le_iff_mul_eq (hQn_proj n)).mp (hQn_inc hmn)
          have hnm_q : Qn n * Qn m = Qn m := (hQn_proj m).mul_eq_of_le (hQn_proj n) (hQn_inc hmn)
          have h1 : (p * Qn n) * p = p * Qn n := by
            rw [mul_assoc, hN_abelian _ (hQn_mem n) _ hpN, ← mul_assoc, hp.idem]
          have h2 : p * (p * Qn m) = p * Qn m := by rw [← mul_assoc, hp.idem]
          have h3 : (p * Qn n) * (p * Qn m) = p * Qn m := by
            calc
              (p * Qn n) * (p * Qn m) = p * (Qn n * p) * Qn m := by simp only [mul_assoc]
              _ = p * (p * Qn n) * Qn m := by rw [hN_abelian _ (hQn_mem n) _ hpN]
              _ = (p * p) * (Qn n * Qn m) := by simp only [mul_assoc]
              _ = p * Qn m := by rw [hp.idem, hnm_q]
          dsimp [Pseq]; rw [sub_mul, mul_sub, mul_sub, hp.idem, h1, h2, h3]; abel
        have hP_t : ∀ v : K, Tendsto (fun n ↦ Pseq n v) atTop (nhds 0) := fun v ↦ by
          have h := tendsto_const_nhds (x := p v) |>.sub
            (p.continuous.continuousAt.tendsto.comp (hqs_tend v))
          simpa [Pseq, sub_apply, show p (qstar v) = p v from
            congrArg (fun T : K →L[ℂ] K ↦ T v) hpq] using h
        have hφ_lim : Tendsto (fun n ↦ φ (p * Qn n) (N.mul_mem hpN (hQn_mem n))) atTop (nhds (φ p hpN)) := by
          have h0 := Complex.continuous_re.continuousAt.tendsto.comp
            (hπ₀_seq Pseq hP_m hP_p hP_d hP_t ξ)
          have h1 := tendsto_const_nhds (x := φ p hpN) |>.sub h0
          have heq : (fun n ↦ φ p hpN - (⟪ξ, π₀ ⟨Pseq n, hP_m n⟩ ξ⟫_ℂ).re) =
              fun n ↦ φ (p * Qn n) (N.mul_mem hpN (hQn_mem n)) := by
            ext n; have := hφ_sub hpN (N.mul_mem hpN (hQn_mem n)); dsimp [Pseq] at *; linarith
          simpa [heq] using h1
        have hτ_lim : Tendsto (fun n ↦ τ₀ (p * Qn n)) atTop (nhds (τ₀ p)) := by
          have h := Complex.continuous_re.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := Ω₀)).inner (p.continuous.continuousAt.tendsto.comp (hqs_tend Ω₀)))
          simpa [Function.comp_def, τ₀,
            show p (qstar Ω₀) = p Ω₀ from congrArg (fun T : K →L[ℂ] K ↦ T Ω₀) hpq] using h
        have hΔ_lim : Tendsto (fun n ↦ Δ (p * Qn n) (N.mul_mem hpN (hQn_mem n))) atTop (nhds (Δ p hpN)) :=
          hφ_lim.sub (hτ_lim.const_mul c)
        refine le_of_tendsto hΔ_lim (Eventually.of_forall fun n ↦ ?_)
        refine hQn_neg n (p * Qn n) (N.mul_mem hpN (hQn_mem n))
          (hp.mul_of_comm (hQn_proj n) (hN_abelian _ hpN _ (hQn_mem n))) ?_
        rw [mul_assoc, (hQn_proj n).idem]
      have hqs_in_𝒬 : qstar ∈ 𝒬 := ⟨hqs_mem, hqs_proj, hqs_neg⟩
      have hτ_qs : τ₀ qstar = s := by
        refine le_antisymm (le_csSup hbdd ⟨qstar, hqs_in_𝒬, rfl⟩) ?_
        have hle : ∀ k : ℕ, s - 1 / ((k : ℝ) + 1) ≤ τ₀ qstar := fun k ↦
          (hq_gt k).le.trans (hτ₀_le_of_le (((hsp (k + 1)).2.2.1 k (Nat.lt_succ_self k)).trans
            (hqs_ge (k + 1))))
        have ht : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ) + 1)) atTop (nhds s) := by
          simpa using tendsto_const_nhds (x := s) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto ht (Eventually.of_forall hle)
      refine ⟨qstar, hqs_mem, hqs_proj, fun p hpN hp hpq ↦ by linarith [hqs_neg p hpN hp hpq], ?_⟩
      -- If `Δ p₀ < 0`, extract a nonzero `r ≤ p₀` in `𝒬` to contradict maximality of `τ₀ qstar`.
      intro p₀ hp₀N hp₀ hp₀_orth
      by_contra hlt
      push Not at hlt
      have hΔ₀_neg : Δ p₀ hp₀N < 0 := by linarith
      have h_extract_clean : ∃ r : K →L[ℂ] K, ∃ hrN : r ∈ N, IsProj r ∧ r * p₀ = r ∧ r ≠ 0 ∧ r ∈ 𝒬 := by
        let goodSet (w : K →L[ℂ] K) : Set ℝ :=
          {t : ℝ | ∃ b : K →L[ℂ] K, ∃ hbN : b ∈ N, IsProj b ∧ b * w = b ∧ 0 < Δ b hbN ∧ τ₀ b = t}
        have hgood_bdd : ∀ w : K →L[ℂ] K, BddAbove (goodSet w) := fun w ↦
          ⟨1, by rintro _ ⟨b, _, hbp, _, _, rfl⟩; exact (hτ₀_le_of_le hbp.le_one).trans_eq hτ₀_one⟩
        let chooseB (w : K →L[ℂ] K) (hwN : w ∈ N) (hwp : IsProj w) : K →L[ℂ] K :=
          if hne : (goodSet w).Nonempty then
            (exists_lt_of_lt_csSup hne (half_lt_self (by
              obtain ⟨_, b, hbN, hbp, hbw, hΔp, rfl⟩ := hne
              have hbne : b ≠ 0 := by
                rintro rfl
                dsimp only [Δ, φ, τ₀] at hΔp
                change 0 < (⟪ξ, (π₀ 0) ξ⟫_ℂ).re - c * (⟪Ω₀, (0 : K →L[ℂ] K) Ω₀⟫_ℂ).re at hΔp
                rw [map_zero] at hΔp; simp at hΔp
              exact (lt_of_le_of_ne (hτ₀_proj_nn hbp)
                (fun h0 ↦ hbne (hτ₀_proj_eq_zero hbN hbp h0.symm))).trans_le
                (le_csSup (hgood_bdd w) ⟨b, hbN, hbp, hbw, hΔp, rfl⟩)))).choose_spec.1.choose
          else 0
        have hcb_spec : ∀ (w : K →L[ℂ] K) (hwN : w ∈ N) (hwp : IsProj w),
            ∃ hbN : chooseB w hwN hwp ∈ N, IsProj (chooseB w hwN hwp) ∧
              chooseB w hwN hwp * w = chooseB w hwN hwp ∧
              ((∀ b' (hb'N : b' ∈ N), IsProj b' → b' * w = b' → Δ b' hb'N ≤ 0) ∧
                  chooseB w hwN hwp = 0 ∨
               (0 < Δ (chooseB w hwN hwp) hbN ∧ sSup (goodSet w) / 2 < τ₀ (chooseB w hwN hwp))) := by
          intro w hwN hwp
          by_cases hne : (goodSet w).Nonempty
          · have hsup_pos : 0 < sSup (goodSet w) := by
              obtain ⟨_, b, hbN, hbp, hbw, hΔp, rfl⟩ := hne
              have hbne : b ≠ 0 := by
                rintro rfl
                dsimp only [Δ, φ, τ₀] at hΔp
                change 0 < (⟪ξ, (π₀ 0) ξ⟫_ℂ).re - c * (⟪Ω₀, (0 : K →L[ℂ] K) Ω₀⟫_ℂ).re at hΔp
                rw [map_zero] at hΔp; simp at hΔp
              exact (lt_of_le_of_ne (hτ₀_proj_nn hbp)
                (fun h0 ↦ hbne (hτ₀_proj_eq_zero hbN hbp h0.symm))).trans_le
                (le_csSup (hgood_bdd w) ⟨b, hbN, hbp, hbw, hΔp, rfl⟩)
            have hex := exists_lt_of_lt_csSup hne (half_lt_self hsup_pos)
            have heq : chooseB w hwN hwp = hex.choose_spec.1.choose := by simp [chooseB, hne]
            have hsp' := hex.choose_spec.1.choose_spec
            have hb_mem : chooseB w hwN hwp ∈ N := by rw [heq]; exact hsp'.choose
            have hb_Δ : 0 < Δ (chooseB w hwN hwp) hb_mem := by
              have h0 := hsp'.choose_spec.2.2.1
              dsimp only [Δ, φ] at h0 ⊢
              have hsub_eq : (⟨chooseB w hwN hwp, hb_mem⟩ : N) = ⟨hex.choose_spec.1.choose, hsp'.choose⟩ :=
                Subtype.ext heq
              rw [hsub_eq, heq]; exact h0
            refine ⟨hb_mem,
              by rw [heq]; exact hsp'.choose_spec.1,
              by rw [heq]; exact hsp'.choose_spec.2.1,
              Or.inr ⟨hb_Δ, by rw [heq, hsp'.choose_spec.2.2.2]; exact hex.choose_spec.2⟩⟩
          · have heq : chooseB w hwN hwp = 0 := by simp [chooseB, hne]
            refine ⟨by rw [heq]; exact zero_mem N,
              by rw [heq]; exact isProj_zero,
              by rw [heq]; simp,
              Or.inl ⟨fun b' hb'N hb'p hb'w ↦ ?_, heq⟩⟩
            by_contra hpos; push Not at hpos
            exact hne ⟨τ₀ b', b', hb'N, hb'p, hb'w, hpos, rfl⟩
        let stepC (st : {w : K →L[ℂ] K // w ∈ N ∧ IsProj w}) :
            {w : K →L[ℂ] K // w ∈ N ∧ IsProj w} :=
          let sp := hcb_spec st.1 st.2.1 st.2.2
          ⟨st.1 - chooseB st.1 st.2.1 st.2.2, N.sub_mem st.2.1 sp.choose,
            st.2.2.sub_of_mul_eq sp.choose_spec.1 sp.choose_spec.2.1⟩
        let seqC : ℕ → {w : K →L[ℂ] K // w ∈ N ∧ IsProj w} :=
          Nat.rec ⟨p₀, hp₀N, hp₀⟩ fun _ st ↦ stepC st
        let bC : ℕ → K →L[ℂ] K := fun k ↦ chooseB (seqC k).1 (seqC k).2.1 (seqC k).2.2
        have hbC_m : ∀ k, bC k ∈ N := fun k ↦ (hcb_spec (seqC k).1 (seqC k).2.1 (seqC k).2.2).choose
        have hbC_p : ∀ k, IsProj (bC k) := fun k ↦ (hcb_spec (seqC k).1 (seqC k).2.1 (seqC k).2.2).choose_spec.1
        have hbC_w : ∀ k, bC k * (seqC k).1 = bC k := fun k ↦
          (hcb_spec (seqC k).1 (seqC k).2.1 (seqC k).2.2).choose_spec.2.1
        have hbC_or : ∀ k,
            ((∀ b' (hb'N : b' ∈ N), IsProj b' → b' * (seqC k).1 = b' → Δ b' hb'N ≤ 0) ∧ bC k = 0) ∨
            (0 < Δ (bC k) (hbC_m k) ∧ sSup (goodSet (seqC k).1) / 2 < τ₀ (bC k)) := fun k ↦
          (hcb_spec (seqC k).1 (seqC k).2.1 (seqC k).2.2).choose_spec.2.2
        have hwC_succ : ∀ k, (seqC (k + 1)).1 = (seqC k).1 - bC k := fun _ ↦ rfl
        have hwC_dec : ∀ {m n}, m ≤ n → (seqC n).1 * (seqC m).1 = (seqC n).1 := by
          intro m n hmn; induction hmn with
          | refl => exact (seqC m).2.2.idem
          | @step k _ ih =>
            have hbm : bC k * (seqC m).1 = bC k := by
              rw [← hbC_w k, mul_assoc, ih, hbC_w k]
            rw [hwC_succ k, sub_mul, ih, hbm]
        have hΔC_step : ∀ k, Δ (seqC (k + 1)).1 (seqC (k + 1)).2.1 ≤ Δ (seqC k).1 (seqC k).2.1 := fun k ↦ by
          have hadd_w : (seqC (k + 1)).1 + bC k = (seqC k).1 := by rw [hwC_succ k]; abel
          have hΔ_eq : Δ (seqC k).1 (seqC k).2.1 =
              Δ (seqC (k + 1)).1 (seqC (k + 1)).2.1 + Δ (bC k) (hbC_m k) := by
            have h1 := hφ_add (seqC (k + 1)).2.1 (hbC_m k)
            have h2 := hτ₀_add (seqC (k + 1)).1 (bC k)
            have hφ_eq : φ ((seqC (k + 1)).1 + bC k) (N.add_mem (seqC (k + 1)).2.1 (hbC_m k)) =
                φ (seqC k).1 (seqC k).2.1 := by
              dsimp only [φ]
              rw [show (⟨(seqC (k + 1)).1 + bC k, N.add_mem (seqC (k + 1)).2.1 (hbC_m k)⟩ : N) =
                ⟨(seqC k).1, (seqC k).2.1⟩ from Subtype.ext hadd_w]
            rw [hφ_eq] at h1; rw [hadd_w] at h2
            dsimp only [Δ]; rw [h1, h2]; ring
          have hbn : 0 ≤ Δ (bC k) (hbC_m k) := by
            rcases hbC_or k with ⟨_, h0⟩ | ⟨hp', _⟩
            · dsimp only [Δ, φ, τ₀]
              have hsub_eq : (⟨bC k, hbC_m k⟩ : N) = 0 := Subtype.ext h0
              rw [hsub_eq, h0, map_zero]; simp
            · exact hp'.le
          linarith
        have hΔC_le : ∀ n, Δ (seqC n).1 (seqC n).2.1 ≤ Δ p₀ hp₀N := fun n ↦ by
          induction n with
          | zero => exact le_rfl
          | succ n ih => exact (hΔC_step n).trans ih
        have hwC_sum : ∀ n, (seqC n).1 + ∑ k ∈ Finset.range n, bC k = p₀ := by
          intro n; induction n with
          | zero => simp [seqC]
          | succ n ih =>
            rw [hwC_succ n, Finset.sum_range_succ]
            rw [show (seqC n).1 - bC n + (∑ k ∈ Finset.range n, bC k + bC n) =
              (seqC n).1 + ∑ k ∈ Finset.range n, bC k by abel]
            exact ih
        have hτC_sum : ∀ n, ∑ k ∈ Finset.range n, τ₀ (bC k) ≤ τ₀ p₀ := fun n ↦ by
          have hs' : τ₀ (∑ k ∈ Finset.range n, bC k) = ∑ k ∈ Finset.range n, τ₀ (bC k) := by
            induction n with
            | zero => simp [τ₀]
            | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hτ₀_add, ih]
          have h := congrArg τ₀ (hwC_sum n)
          rw [hτ₀_add, hs'] at h; linarith [hτ₀_proj_nn (seqC n).2.2]
        have hτC_t0 : Tendsto (fun k ↦ τ₀ (bC k)) atTop (nhds 0) :=
          (summable_of_sum_range_le (fun k ↦ hτ₀_proj_nn (hbC_p k)) hτC_sum).tendsto_atTop_zero
        obtain ⟨r, hr_p, hr_t, hr_le, _, hr_c⟩ :=
          tendsto_decreasing_proj (fun n ↦ (seqC n).1) (fun n ↦ (seqC n).2.2) hwC_dec
        have hr_m : r ∈ N := (hmem_N_iff r).mpr fun a ha ↦
          (hr_c a fun n ↦ ha _ (seqC n).2.1).symm
        have hr_le_p0 : r * p₀ = r := (hr_p.le_iff_mul_eq hp₀).mp (hr_le 0)
        have hr_in_𝒬 : r ∈ 𝒬 := by
          refine ⟨hr_m, hr_p, fun b' hb'N hb'p hb'r ↦ ?_⟩
          by_contra hpos; push Not at hpos
          have hb'ne : b' ≠ 0 := by
            rintro rfl
            dsimp only [Δ, φ, τ₀] at hpos
            change 0 < (⟪ξ, (π₀ 0) ξ⟫_ℂ).re - c * (⟪Ω₀, (0 : K →L[ℂ] K) Ω₀⟫_ℂ).re at hpos
            rw [map_zero] at hpos; simp at hpos
          have hτb'_pos : 0 < τ₀ b' := lt_of_le_of_ne (hτ₀_proj_nn hb'p)
            (fun h0 ↦ hb'ne (hτ₀_proj_eq_zero hb'N hb'p h0.symm))
          obtain ⟨k, hk⟩ := eventually_atTop.mp (hτC_t0.eventually (gt_mem_nhds (half_pos hτb'_pos)))
          have hb'_wk : b' * (seqC k).1 = b' := by
            rw [← hb'r, mul_assoc, (hr_p.le_iff_mul_eq (seqC k).2.2).mp (hr_le k)]
          rcases hbC_or k with ⟨hneg_k, _⟩ | ⟨_, hgt_k⟩
          · linarith [hneg_k b' hb'N hb'p hb'_wk]
          · have hle_s : τ₀ b' ≤ sSup (goodSet (seqC k).1) :=
              le_csSup (hgood_bdd _) ⟨b', hb'N, hb'p, hb'_wk, hpos, rfl⟩
            linarith [hk k le_rfl]
        have hr_ne0 : r ≠ 0 := by
          intro hr0
          have hφl := hφ_dec_tend (fun n ↦ (seqC n).1) (fun n ↦ (seqC n).2.1)
            (fun n ↦ (seqC n).2.2) hwC_dec r hr_m hr_p hr_t hr_le
          have hτl : Tendsto (fun n ↦ τ₀ (seqC n).1) atTop (nhds (τ₀ r)) :=
            Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (hr_t Ω₀))
          have hΔl : Tendsto (fun n ↦ Δ (seqC n).1 (seqC n).2.1) atTop (nhds 0) := by
            have h0 : φ r hr_m - c * τ₀ r = 0 := by
              dsimp only [φ, τ₀]
              have hsub_eq : (⟨r, hr_m⟩ : N) = 0 := Subtype.ext hr0
              rw [hsub_eq, hr0, map_zero]; simp
            have ht := hφl.sub (hτl.const_mul c)
            rwa [h0] at ht
          have hge : 0 ≤ Δ p₀ hp₀N :=
            le_of_tendsto hΔl (Eventually.of_forall hΔC_le)
          linarith
        exact ⟨r, hr_m, hr_p, hr_le_p0, hr_ne0, hr_in_𝒬⟩
      obtain ⟨r, hrN, hrp, hr_p0, hr_ne, _, _, hr_neg⟩ := h_extract_clean
      have hr_orth : r * qstar = 0 := by
        have h1 : p₀ * qstar = 0 := by
          have := hp₀_orth
          rw [mul_sub, mul_one] at this
          have h0 : p₀ * qstar = 0 := by
            have := congrArg (· - p₀) this; simpa [sub_eq_zero] using this.symm
          exact h0
        rw [← hr_p0, mul_assoc, h1, mul_zero]
      have hqs_orth_r : qstar * r = 0 := by
        rw [hN_abelian _ hqs_mem _ hrN, hr_orth]
      have hbig_mem : qstar + r ∈ N := N.add_mem hqs_mem hrN
      have hbig_proj : IsProj (qstar + r) := hqs_proj.add_of_orthog hrp hqs_orth_r hr_orth
      have hbig_in : qstar + r ∈ 𝒬 := by
        refine ⟨hbig_mem, hbig_proj, fun p hpN hp hp_big ↦ ?_⟩
        have hpc1 : p * qstar = qstar * p := hN_abelian _ hpN _ hqs_mem
        have hpc2 : p * r = r * p := hN_abelian _ hpN _ hrN
        let p₁ := p * qstar
        let p₂ := p * r
        have hp₁_m : p₁ ∈ N := N.mul_mem hpN hqs_mem
        have hp₂_m : p₂ ∈ N := N.mul_mem hpN hrN
        have hp₁_p : IsProj p₁ := hp.mul_of_comm hqs_proj hpc1
        have hp₂_p : IsProj p₂ := hp.mul_of_comm hrp hpc2
        have hsum_p : p₁ + p₂ = p := by dsimp [p₁, p₂]; rw [← mul_add, hp_big]
        have hΔ_eq : Δ p hpN = Δ p₁ hp₁_m + Δ p₂ hp₂_m := by
          have h1 := hφ_add hp₁_m hp₂_m
          have h2 := hτ₀_add p₁ p₂
          have hφ_eq : φ (p₁ + p₂) (N.add_mem hp₁_m hp₂_m) = φ p hpN := by
            dsimp only [φ]
            rw [show (⟨p₁ + p₂, N.add_mem hp₁_m hp₂_m⟩ : N) = ⟨p, hpN⟩ from Subtype.ext hsum_p]
          rw [hφ_eq] at h1; rw [hsum_p] at h2
          dsimp only [Δ]; rw [h1, h2]; ring
        rw [hΔ_eq]
        linarith [hqs_neg p₁ hp₁_m hp₁_p (by dsimp [p₁]; rw [mul_assoc, hqs_proj.idem]),
          hr_neg p₂ hp₂_m hp₂_p (by dsimp [p₂]; rw [mul_assoc, hrp.idem])]
      have hτ_r_pos : 0 < τ₀ r := lt_of_le_of_ne (hτ₀_proj_nn hrp)
        (fun h0 ↦ hr_ne (hτ₀_proj_eq_zero hrN hrp h0.symm))
      have hle_s : τ₀ (qstar + r) ≤ s := le_csSup hbdd ⟨qstar + r, hbig_in, rfl⟩
      rw [hτ₀_add, hτ_qs] at hle_s
      linarith
    -- Approximate the vector state uniformly on the unit ball by a vector functional on `B(K)`.
    have h_approx_wot : ∀ ε : ℝ, 0 < ε → ∃ ζ ω : K,
        ∀ (x : K →L[ℂ] K) (hxN : x ∈ N), ‖x‖ ≤ 1 →
          ‖⟪ξ, π₀ ⟨x, hxN⟩ ξ⟫_ℂ - ⟪ζ, x ω⟫_ℂ‖ < ε :=
      approx_vector_state_wot N hN_vN hN_abelian Ω₀ π₀ ξ hξ_norm hφ_one
        hφ_proj_le h_abs_cont h_hahn
    -- The uniform limit is continuous on the unit ball in the weak operator topology.
    intro x hx
    change Filter.Tendsto (fun y : K →L[ℂ] K ↦ if hy : y ∈ N then ⟪ξ, π₀ ⟨y, hy⟩ ξ⟫_ℂ else 0)
      (@nhdsWithin _ (wotTopology K) x {y : K →L[ℂ] K | y ∈ N ∧ ‖y‖ ≤ 1})
      (nhds (if hx : x ∈ N then ⟪ξ, π₀ ⟨x, hx⟩ ξ⟫_ℂ else 0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ζ, ω, happrox⟩ := h_approx_wot (ε / 3) (by positivity)
    have hcont : @Continuous (K →L[ℂ] K) ℂ (wotTopology K) inferInstance
        (fun y : K →L[ℂ] K ↦ ⟪ζ, y ω⟫_ℂ) :=
      @Continuous.comp _ _ _ (wotTopology K) Pi.topologicalSpace _ _ _
        (@continuous_apply (K × K) (fun _ ↦ ℂ) _ (ζ, ω))
        (@continuous_induced_dom (K →L[ℂ] K) (K × K → ℂ) (fun T uv' ↦ ⟪uv'.1, T uv'.2⟫_ℂ) Pi.topologicalSpace)
    let U : Set (K →L[ℂ] K) := (fun y : K →L[ℂ] K ↦ ⟪ζ, y ω⟫_ℂ) ⁻¹' Metric.ball ⟪ζ, x ω⟫_ℂ (ε / 3)
    have hU_open : @IsOpen (K →L[ℂ] K) (wotTopology K) U :=
      @IsOpen.preimage _ _ (wotTopology K) _ _ hcont _ Metric.isOpen_ball
    have hxU : x ∈ U := Metric.mem_ball_self (by positivity)
    let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hxU),
      self_mem_nhdsWithin] with y hyU hy
    rw [dite_eq_left hy.1, dite_eq_left hx.1, dist_eq_norm]
    have h1 := happrox y hy.1 hy.2
    have h2 := happrox x hx.1 hx.2
    have h3 : ‖⟪ζ, y ω⟫_ℂ - ⟪ζ, x ω⟫_ℂ‖ < ε / 3 := by
      simpa [U, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hyU
    have htri : ‖⟪ξ, π₀ ⟨y, hy.1⟩ ξ⟫_ℂ - ⟪ξ, π₀ ⟨x, hx.1⟩ ξ⟫_ℂ‖ ≤
        ‖⟪ξ, π₀ ⟨y, hy.1⟩ ξ⟫_ℂ - ⟪ζ, y ω⟫_ℂ‖ +
        ‖⟪ζ, y ω⟫_ℂ - ⟪ζ, x ω⟫_ℂ‖ +
        ‖⟪ξ, π₀ ⟨x, hx.1⟩ ξ⟫_ℂ - ⟪ζ, x ω⟫_ℂ‖ := by
      calc
        ‖⟪ξ, π₀ ⟨y, hy.1⟩ ξ⟫_ℂ - ⟪ξ, π₀ ⟨x, hx.1⟩ ξ⟫_ℂ‖
          = ‖(⟪ξ, π₀ ⟨y, hy.1⟩ ξ⟫_ℂ - ⟪ζ, y ω⟫_ℂ) + (⟪ζ, y ω⟫_ℂ - ⟪ζ, x ω⟫_ℂ) -
              (⟪ξ, π₀ ⟨x, hx.1⟩ ξ⟫_ℂ - ⟪ζ, x ω⟫_ℂ)‖ := by ring_nf
        _ ≤ ‖(⟪ξ, π₀ ⟨y, hy.1⟩ ξ⟫_ℂ - ⟪ζ, y ω⟫_ℂ) + (⟪ζ, y ω⟫_ℂ - ⟪ζ, x ω⟫_ℂ)‖ +
              ‖⟪ξ, π₀ ⟨x, hx.1⟩ ξ⟫_ℂ - ⟪ζ, x ω⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  -- Scale to obtain continuity for arbitrary vectors.
  have h_diag_cont : ∀ ξ : K₁,
      @ContinuousOn (K →L[ℂ] K) ℂ (wotTopology K) inferInstance
        (fun x ↦ if hx : x ∈ N then ⟪ξ, π₀ ⟨x, hx⟩ ξ⟫_ℂ else 0)
        {x : K →L[ℂ] K | x ∈ N ∧ ‖x‖ ≤ 1} := by
    intro ξ
    by_cases h0 : ξ = 0
    · subst h0
      have : (fun x : K →L[ℂ] K ↦ if hx : x ∈ N then ⟪(0 : K₁), π₀ ⟨x, hx⟩ 0⟫_ℂ else 0) =
          fun _ ↦ 0 := by ext x; split_ifs <;> simp
      rw [this]
      exact @continuousOn_const _ _ (wotTopology K) _ _ _
    · let u : K₁ := (‖ξ‖⁻¹ : ℂ) • ξ
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      have heq : (fun x : K →L[ℂ] K ↦ if hx : x ∈ N then ⟪ξ, π₀ ⟨x, hx⟩ ξ⟫_ℂ else 0) =
          fun x ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (if hx : x ∈ N then ⟪u, π₀ ⟨x, hx⟩ u⟫_ℂ else 0) := by
        ext x
        split_ifs with hx
        · have hξ_eq : ξ = (‖ξ‖ : ℂ) • u := by
            simp [u, smul_smul, norm_ne_zero_iff.mpr h0]
          conv_lhs => rw [hξ_eq]
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          push_cast; ring
        · simp
      rw [heq]
      let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
      exact continuousOn_const.mul (h_vec_cont u hu)
  -- Polarization gives continuity of all matrix coefficients.
  let _ : TopologicalSpace (K →L[ℂ] K) := wotTopology K
  let _ : TopologicalSpace (K₁ →L[ℂ] K₁) := wotTopology K₁
  rw [continuousOn_iff_continuous_domRestrict,
    show wotTopology K₁ = TopologicalSpace.induced (fun (T : K₁ →L[ℂ] K₁) (uv : K₁ × K₁) ↦ ⟪uv.1, T uv.2⟫_ℂ)
      Pi.topologicalSpace from rfl, continuous_induced_rng]
  refine continuous_pi fun ⟨η, ξ⟩ ↦ ?_
  have hpol_cont : ContinuousOn
      (fun x : K →L[ℂ] K ↦ ⟪η, (if hx : x ∈ N then π₀ ⟨x, hx⟩ else 0) ξ⟫_ℂ)
      {x : K →L[ℂ] K | x ∈ N ∧ ‖x‖ ≤ 1} := by
    have hpol : (fun x : K →L[ℂ] K ↦ ⟪η, (if hx : x ∈ N then π₀ ⟨x, hx⟩ else 0) ξ⟫_ℂ) =
        fun x ↦ (4⁻¹ : ℂ) *
          ((if hx : x ∈ N then ⟪ξ + η, π₀ ⟨x, hx⟩ (ξ + η)⟫_ℂ else 0) -
           (if hx : x ∈ N then ⟪ξ - η, π₀ ⟨x, hx⟩ (ξ - η)⟫_ℂ else 0) +
           Complex.I * (if hx : x ∈ N then ⟪ξ + Complex.I • η, π₀ ⟨x, hx⟩ (ξ + Complex.I • η)⟫_ℂ else 0) -
           Complex.I * (if hx : x ∈ N then ⟪ξ - Complex.I • η, π₀ ⟨x, hx⟩ (ξ - Complex.I • η)⟫_ℂ else 0)) := by
      ext x
      split_ifs with hx
      · set T := π₀ ⟨x, hx⟩
        simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          Complex.conj_I]
        linear_combination (4⁻¹ : ℂ) * (⟪η, T ξ⟫_ℂ - ⟪ξ, T η⟫_ℂ) * (2 * Complex.I_mul_I)
      · simp
    rw [hpol]
    refine continuousOn_const.mul ?_
    exact (((h_diag_cont (ξ + η)).sub (h_diag_cont (ξ - η))).add
      (continuousOn_const.mul (h_diag_cont (ξ + Complex.I • η)))).sub
      (continuousOn_const.mul (h_diag_cont (ξ - Complex.I • η)))
  exact continuousOn_iff_continuous_domRestrict.mp hpol_cont

end NormalityOnAbelian

end FacPrim

