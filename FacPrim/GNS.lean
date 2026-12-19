module

public import FacPrim.Pauli
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace FacPrim

section TypeII1Factor

/-- `τ` is tracial on the whole von Neumann factor `M = B''`. -/
theorem τ_tracial_M {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) : τ (x * y) = τ (y * x) := by
  by_contra hne
  have hpos : 0 < ‖τ (x * y) - τ (y * x)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε : ℝ := ‖τ (x * y) - τ (y * x)‖
  let δ : ℝ := ε / (2 * (‖star x Ω‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨b, hb, happrox⟩ := vonNeumann_bicommutant_sot B hy 2 ![Ω, x Ω] hδ
  have h0 : ‖y Ω - b Ω‖ < δ := by simpa using happrox 0
  have h1 : ‖y (x Ω) - b (x Ω)‖ < δ := by simpa using happrox 1
  have hxy : τ (x * y) - τ (x * b) = ⟪star x Ω, y Ω - b Ω⟫_ℂ := by
    rw [τ, τ, ← inner_sub_right]
    change ⟪Ω, x (y Ω) - x (b Ω)⟫_ℂ = ⟪star x Ω, y Ω - b Ω⟫_ℂ
    rw [← map_sub, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hyx : τ (y * x) - τ (b * x) = ⟪Ω, y (x Ω) - b (x Ω)⟫_ℂ := by
    rw [τ, τ, ← inner_sub_right]
    rfl
  have hb1 : ‖τ (x * y) - τ (x * b)‖ ≤ ‖star x Ω‖ * δ := by
    rw [hxy]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h0.le (norm_nonneg _))
  have hb2 : ‖τ (y * x) - τ (b * x)‖ < δ := by
    rw [hyx]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    rwa [norm_Ω, one_mul]
  have hsplit : τ (x * y) - τ (y * x) = (τ (x * y) - τ (x * b)) + (τ (b * x) - τ (y * x)) := by
    rw [τ_tracial_M_B hx hb]
    ring
  have hlt : ‖τ (x * y) - τ (y * x)‖ < ε := by
    rw [hsplit]
    have htri : ‖(τ (x * y) - τ (x * b)) + (τ (b * x) - τ (y * x))‖ < ‖star x Ω‖ * δ + δ :=
      (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hb1 (by rwa [norm_sub_rev]))
    have hsum : ‖star x Ω‖ * δ + δ = ε / 2 := by
      dsimp [δ]
      have hne0 : ‖star x Ω‖ + 1 ≠ 0 := by positivity
      field_simp [hne0]
    exact htri.trans (hsum.trans_lt (half_lt_self hpos))
  exact (lt_irrefl ε) hlt

/-- The von Neumann factor `M = B''` bundled as a closed unital `⋆`-subalgebra. -/
noncomputable def MAlg : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := M
  one_mem' := M_one
  mul_mem' := fun hx hy ↦ M_mul hx hy
  zero_mem' := M_zero
  add_mem' := fun hx hy ↦ M_add hx hy
  algebraMap_mem' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact M_smul c M_one
  star_mem' := fun hx ↦ M_star hx

@[instance]
lemma isClosed_MAlg : IsClosed (MAlg : Set (H →L[ℂ] H)) := isClosed_M

theorem infiniteDimensional_MAlg : ¬ Module.Finite ℂ MAlg := by
  intro hfin
  let ι : B →ₗ[ℂ] MAlg :=
    (StarSubalgebra.inclusion (show B ≤ MAlg from fun _ hx ↦ B_subset_M hx)).toLinearMap
  have hinj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : MAlg ↦ (x : H →L[ℂ] H)) h)
  exact infiniteDimensional_B (Module.Finite.of_injective ι hinj)

/-- The vector state `τ` is continuous in the weak operator topology on `B(H)`. -/
theorem τ_continuous_wot {ι : Type*} {l : Filter ι} {f : ι → H →L[ℂ] H} {x : H →L[ℂ] H}
    (hf : ∀ u v : H, Tendsto (fun i ↦ ⟪u, f i v⟫_ℂ) l (nhds ⟪u, x v⟫_ℂ)) :
    Tendsto (fun i ↦ τ (f i)) l (nhds (τ x)) :=
  hf Ω Ω

end TypeII1Factor

section GNSAndProperties

universe u v

variable {A₀ : Type u} [CStarAlgebra A₀] [PartialOrder A₀] [StarOrderedRing A₀]

/-- A state on a unital ordered C⋆-algebra `A₀` is a positive linear functional with `φ 1 = 1`. -/
def IsState (φ : A₀ →L[ℂ] ℂ) : Prop :=
  (∀ a : A₀, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1

omit [StarOrderedRing A₀] in
lemma IsState.map_nonneg {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) {a : A₀} (ha : 0 ≤ a) :
    0 ≤ φ a :=
  hφ.1 a ha

omit [StarOrderedRing A₀] in
lemma IsState.map_one {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : φ 1 = 1 :=
  hφ.2

lemma IsState.monotone {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : Monotone φ :=
  monotone_iff_map_nonneg (φ : A₀ →ₗ[ℂ] ℂ) |>.mpr hφ.1

/-- Convert a state to a `PositiveLinearMap`. -/
def stateToPos {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : A₀ →ₚ[ℂ] ℂ where
  __ := φ
  monotone' := hφ.monotone

/-- The vector functional `a ↦ ⟪ξ, π a ξ⟫_ℂ`. It is a state when `‖ξ‖ = 1`. -/
noncomputable def vectorState {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K) : A₀ →L[ℂ] ℂ :=
  ({ toFun := fun a ↦ ⟪ξ, π a ξ⟫_ℂ
     map_add' := fun a b ↦ by simp [map_add, inner_add_right]
     map_smul' := fun c a ↦ by simp [map_smul, inner_smul_right] } : A₀ →ₗ[ℂ] ℂ).mkContinuous
    (‖ξ‖ ^ 2) fun a ↦ by
      calc
        ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π a ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖π a‖ * ‖ξ‖) := by gcongr; exact (π a).le_opNorm ξ
        _ ≤ ‖ξ‖ * (‖a‖ * ‖ξ‖) := by gcongr; exact starAlgHom_norm_le π a
        _ = ‖ξ‖ ^ 2 * ‖a‖ := by ring

@[simp]
lemma vectorState_apply {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) (ξ : K) (a : A₀) :
    vectorState π ξ a = ⟪ξ, π a ξ⟫_ℂ := rfl

lemma isState_vectorState {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) {ξ : K} (hξ : ‖ξ‖ = 1) :
    IsState (vectorState π ξ) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hpos : (0 : K →L[ℂ] K) ≤ π a := by simpa using OrderHomClass.mono π ha
    rw [ContinuousLinearMap.le_def] at hpos
    rw [vectorState_apply, Complex.le_def]
    have hnn := (RCLike.nonneg_iff (K := ℂ)).mp (by simpa using hpos.inner_nonneg_right ξ)
    exact ⟨by simpa using hnn.1, by simpa using hnn.2.symm⟩
  · simp [vectorState_apply, inner_self_eq_norm_sq_to_K, hξ]

/-- The GNS Hilbert space of a state `φ`. -/
def GNS {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : Type u :=
  (stateToPos hφ).GNS

noncomputable instance {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : NormedAddCommGroup (GNS hφ) :=
  inferInstanceAs (NormedAddCommGroup (stateToPos hφ).GNS)

noncomputable instance {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : InnerProductSpace ℂ (GNS hφ) :=
  inferInstanceAs (InnerProductSpace ℂ (stateToPos hφ).GNS)

instance {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : CompleteSpace (GNS hφ) :=
  inferInstanceAs (CompleteSpace (stateToPos hφ).GNS)

/-- The GNS representation of a state `φ`. -/
noncomputable def gnsRep {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) :
    A₀ →⋆ₐ[ℂ] (GNS hφ →L[ℂ] GNS hφ) :=
  (stateToPos hφ).gnsStarAlgHom

/-- The canonical cyclic unit vector in the GNS space of `φ`. -/
noncomputable def gnsVec {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) : GNS hφ :=
  ((stateToPos hφ).toPreGNS 1 : (stateToPos hφ).GNS)

lemma gnsRep_apply_vec {φ : A₀ →L[ℂ] ℂ} (hφ : IsState φ) (a : A₀) :
    gnsRep hφ a (gnsVec hφ) = ((stateToPos hφ).toPreGNS a : (stateToPos hφ).GNS) := by
  change (stateToPos hφ).gnsStarAlgHom a
    (((stateToPos hφ).toPreGNS 1 : (stateToPos hφ).PreGNS) : (stateToPos hφ).GNS) = _
  rw [PositiveLinearMap.gnsStarAlgHom_apply]
  change (stateToPos hφ).gnsNonUnitalStarAlgHom a
    (((stateToPos hφ).toPreGNS 1 : (stateToPos hφ).PreGNS) : (stateToPos hφ).GNS) = _
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
  simp [PositiveLinearMap.leftMulMapPreGNS]

/-- Uniqueness of the GNS representation on the cyclic subspace generated by a unit vector `ξ`. -/
noncomputable def gns_intertwine_of_cyclic {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) {ξ : K}
    (hξ : ‖ξ‖ = 1) :
    let hφ := isState_vectorState π hξ
    let L := (Submodule.span ℂ (Set.range fun b : A₀ ↦ π b ξ)).topologicalClosure
    { U : GNS hφ ≃ₗᵢ[ℂ] L //
      U (gnsVec hφ) = ⟨ξ, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)⟩ ∧
      ∀ a : A₀, ∀ x : GNS hφ,
        U (gnsRep hφ a x) =
          restrictRep π (isClosed_closure : IsClosed (L : Set K))
            (closed_span_invariant_of_rep π ξ) a (U x) } := by
  intro hφ L
  let hL_closed : IsClosed (L : Set K) := isClosed_closure
  haveI : CompleteSpace L := hL_closed.completeSpace_coe
  let T₀ : (stateToPos hφ).PreGNS →ₗᵢ[ℂ] L :=
    { toFun := fun x ↦ ⟨π ((stateToPos hφ).ofPreGNS x) ξ,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul])
      norm_map' := fun x ↦ by
        let a := (stateToPos hφ).ofPreGNS x
        change ‖π a ξ‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have h0 : ⟪π a ξ, π a ξ⟫_ℂ = ⟪ξ, π (star a * a) ξ⟫_ℂ := by
          rw [map_mul, map_star]
          exact (ContinuousLinearMap.adjoint_inner_right (π a) ξ ((π a) ξ)).symm
        have h1 : (‖π a ξ‖ : ℂ) ^ 2 = ⟪ξ, π (star a * a) ξ⟫_ℂ := by
          simpa [inner_self_eq_norm_sq_to_K] using h0
        have h2 : (‖x‖ : ℂ) ^ 2 = ⟪ξ, π (star a * a) ξ⟫_ℂ := by
          rw [PositiveLinearMap.preGNS_norm_sq]
          rfl
        have h3 := congrArg Complex.re (h1.trans h2.symm)
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at h3
        exact h3 }
  let T : (stateToPos hφ).GNS →ₗᵢ[ℂ] L := T₀.fromCompletion
  have hT_coe (b : (stateToPos hφ).PreGNS) : T (b : (stateToPos hφ).GNS) = T₀ b :=
    T₀.fromCompletion_apply_coe b
  have hT_dense : DenseRange T := by
    rw [denseRange_iff_closure_range]
    apply Set.Subset.antisymm (Set.subset_univ _)
    rintro ⟨y, hy⟩ _
    have hmem_range : ∀ z ∈ Submodule.span ℂ (Set.range fun b : A₀ ↦ π b ξ),
        ∃ hz : z ∈ L, (⟨z, hz⟩ : L) ∈ Set.range T := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨b, rfl⟩
        refine ⟨Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, rfl⟩),
          ((stateToPos hφ).toPreGNS b : (stateToPos hφ).GNS), ?_⟩
        rw [hT_coe]
        exact Subtype.ext (by simp [T₀])
      | zero => exact ⟨L.zero_mem, 0, Subtype.ext (by simp)⟩
      | add u v _ _ hu hv =>
        rcases hu with ⟨huL, a₁, ha₁⟩
        rcases hv with ⟨hvL, a₂, ha₂⟩
        refine ⟨L.add_mem huL hvL, a₁ + a₂, ?_⟩
        rw [map_add, ha₁, ha₂]
        rfl
      | smul c u _ hu =>
        rcases hu with ⟨huL, a₁, ha₁⟩
        refine ⟨L.smul_mem c huL, c • a₁, ?_⟩
        rw [map_smul, ha₁]
        rfl
    have hy' : y ∈ closure (Submodule.span ℂ (Set.range fun b : A₀ ↦ π b ξ) : Set K) := hy
    rw [Metric.mem_closure_iff] at hy'
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz, hdist⟩ := hy' ε hε
    obtain ⟨hzL, x, hx⟩ := hmem_range z hz
    exact ⟨⟨z, hzL⟩, ⟨x, hx⟩, hdist⟩
  have hT_closed : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
  have hT_surj : Function.Surjective T := by
    intro y
    have hy : y ∈ closure (Set.range T) := hT_dense.closure_range ▸ Set.mem_univ y
    rwa [hT_closed.closure_eq] at hy
  let U_raw : (stateToPos hφ).GNS ≃ₗᵢ[ℂ] L :=
    { toLinearEquiv := LinearEquiv.ofBijective T.toLinearMap ⟨T.injective, hT_surj⟩
      norm_map' := T.norm_map }
  let U : GNS hφ ≃ₗᵢ[ℂ] L := U_raw
  refine ⟨U, ?_, ?_⟩
  · change T (gnsVec hφ) = _
    dsimp [gnsVec]
    rw [hT_coe]
    exact Subtype.ext (by simp [T₀])
  · intro a
    change ∀ y : (stateToPos hφ).GNS,
      U_raw ((stateToPos hφ).gnsStarAlgHom a y) =
        restrictRep π hL_closed (closed_span_invariant_of_rep π ξ) a (U_raw y)
    intro y
    induction y using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (U_raw.continuous.comp ((stateToPos hφ).gnsStarAlgHom a).continuous)
        ((restrictRep π hL_closed (closed_span_invariant_of_rep π ξ) a).continuous.comp
          U_raw.continuous)
    | ih b =>
      have h1 : (stateToPos hφ).gnsStarAlgHom a (b : (stateToPos hφ).GNS) =
          ((stateToPos hφ).toPreGNS (a * (stateToPos hφ).ofPreGNS b) : (stateToPos hφ).GNS) := by
        rw [PositiveLinearMap.gnsStarAlgHom_apply]
        change (stateToPos hφ).gnsNonUnitalStarAlgHom a (b : (stateToPos hφ).GNS) = _
        rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
        rfl
      rw [h1]
      change T ((stateToPos hφ).toPreGNS (a * (stateToPos hφ).ofPreGNS b) : (stateToPos hφ).GNS) =
        restrictRep π hL_closed (closed_span_invariant_of_rep π ξ) a (T (b : (stateToPos hφ).GNS))
      rw [hT_coe, hT_coe]
      apply Subtype.ext
      rw [restrictRep_apply]
      simp [T₀, map_mul]

/-- Unitary equivalence of the GNS space with `K` when `π(A₀)ξ` is dense in `K`. -/
noncomputable def gns_equiv_of_cyclic_top {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) {ξ : K}
    (hξ : ‖ξ‖ = 1)
    (htop : (Submodule.span ℂ (Set.range fun b : A₀ ↦ π b ξ)).topologicalClosure = ⊤) :
    let hφ := isState_vectorState π hξ
    { U : GNS hφ ≃ₗᵢ[ℂ] K //
      U (gnsVec hφ) = ξ ∧ ∀ a : A₀, ∀ x : GNS hφ, U (gnsRep hφ a x) = π a (U x) } := by
  intro hφ
  let L := (Submodule.span ℂ (Set.range fun b : A₀ ↦ π b ξ)).topologicalClosure
  let h := gns_intertwine_of_cyclic π hξ
  let E : L ≃ₗᵢ[ℂ] K :=
    { toLinearEquiv := LinearEquiv.ofBijective L.subtype
        ⟨Subtype.coe_injective, fun x ↦ ⟨⟨x, by have hL : L = ⊤ := htop; rw [hL]; trivial⟩, rfl⟩⟩
      norm_map' := fun _ ↦ rfl }
  refine ⟨h.1.trans E, ?_, ?_⟩
  · exact congrArg Subtype.val h.2.1
  · intro a x
    exact congrArg Subtype.val (h.2.2 a x)

/-- Existential (`Prop`-valued) version of `gns_equiv_of_cyclic_top`. -/
theorem exists_gns_equiv_of_cyclic_top {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) {ξ : K}
    (hξ : ‖ξ‖ = 1) (hφ : IsState (vectorState π ξ))
    (htop : (Submodule.span ℂ (Set.range fun b : A₀ ↦ π b ξ)).topologicalClosure = ⊤) :
    ∃ U : GNS hφ ≃ₗᵢ[ℂ] K,
      U (gnsVec hφ) = ξ ∧ ∀ a : A₀, ∀ x : GNS hφ, U (gnsRep hφ a x) = π a (U x) := by
  have heq : hφ = isState_vectorState π hξ := Subsingleton.elim _ _
  subst heq
  rcases gns_equiv_of_cyclic_top π hξ htop with ⟨U, h1, h2⟩
  exact ⟨U, h1, h2⟩

end GNSAndProperties

section ConcreteTypeII1AndBetween

instance starOrderedRingClosed {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : StarSubalgebra ℂ (K →L[ℂ] K)) [IsClosed (S : Set (K →L[ℂ] K))] :
    StarOrderedRing S :=
  Subtype.starOrderedRing S

lemma selfAdjointDecomposeClosed {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : StarSubalgebra ℂ (K →L[ℂ] K)) [IsClosed (S : Set (K →L[ℂ] K))] :
    SelfAdjointDecompose S :=
  inferInstance

/-- The canonical faithful tracial vector state `τM` on `MAlg`. -/
noncomputable def τM : MAlg →L[ℂ] ℂ := vectorState MAlg.subtype Ω

lemma isState_τM : IsState τM := isState_vectorState MAlg.subtype norm_Ω

/-- `M` is an infinite-dimensional von Neumann factor carrying the faithful WOT-continuous
tracial state `τM`. -/
theorem M_typeII1 :
    Set.centralizer (Set.centralizer (MAlg : Set (H →L[ℂ] H))) = MAlg ∧
    (∀ z ∈ MAlg, z ∈ Set.centralizer (MAlg : Set (H →L[ℂ] H)) →
      ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)) ∧
    ¬ Module.Finite ℂ MAlg ∧
    IsState τM ∧
    (∀ x y : MAlg, τM (x * y) = τM (y * x)) ∧
    (∀ x : MAlg, τM (star x * x) = 0 → x = 0) ∧
    (∀ x : MAlg, τM x = ⟪Ω, x.1 Ω⟫_ℂ) := by
  refine ⟨?_, ?_, infiniteDimensional_MAlg, isState_τM, ?_, ?_, fun _ ↦ vectorState_apply _ _ _⟩
  · change Set.centralizer (Set.centralizer M) = M
    rw [centralizer_M_eq_centralizer_B]
    rfl
  · intro z hz hzc
    have hzcB : z ∈ Set.centralizer (B : Set (H →L[ℂ] H)) := by
      rwa [← centralizer_M_eq_centralizer_B]
    exact M_isFactor hz hzcB
  · intro x y; exact τ_tracial_M x.2 y.2
  · intro x hx; exact Subtype.ext (τ_faithful_M x.2 hx)

/-- Conjugation by a unitary `U : K₁ ≃ₗᵢ[ℂ] K₂` as a `⋆`-algebra equivalence between `B(K₁)` and `B(K₂)`. -/
noncomputable def conjByEquiv {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (T : K₁ →L[ℂ] K₁) : K₂ →L[ℂ] K₂ :=
  U.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp U.symm.toLinearIsometry.toContinuousLinearMap)

lemma conjByEquiv_apply {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (T : K₁ →L[ℂ] K₁) (x : K₂) :
    conjByEquiv U T x = U (T (U.symm x)) := rfl

lemma conjByEquiv_mul {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (S T : K₁ →L[ℂ] K₁) :
    conjByEquiv U (S * T) = conjByEquiv U S * conjByEquiv U T := by
  ext1 x; simp [conjByEquiv_apply, mul_apply_eq_comp]

lemma conjByEquiv_star {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (T : K₁ →L[ℂ] K₁) :
    conjByEquiv U (star T) = star (conjByEquiv U T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  calc
    ⟪U (ContinuousLinearMap.adjoint T (U.symm x)), y⟫_ℂ
      = ⟪ContinuousLinearMap.adjoint T (U.symm x), U.symm y⟫_ℂ := by
          rw [← U.inner_map_map, U.apply_symm_apply]
    _ = ⟪U.symm x, T (U.symm y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T _ _
    _ = ⟪x, U (T (U.symm y))⟫_ℂ := by rw [← U.inner_map_map, U.apply_symm_apply]

lemma conjByEquiv_symm_cancel {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (T : K₁ →L[ℂ] K₁) :
    conjByEquiv U.symm (conjByEquiv U T) = T := by
  ext1 x; simp [conjByEquiv_apply]

lemma conjByEquiv_one {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) : conjByEquiv U 1 = 1 := by
  ext1 x; simp [conjByEquiv_apply]

lemma conjByEquiv_smul {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (c : ℂ) (T : K₁ →L[ℂ] K₁) :
    conjByEquiv U (c • T) = c • conjByEquiv U T := by
  ext1 x; simp [conjByEquiv_apply, map_smul]

lemma conjByEquiv_zero {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) : conjByEquiv U 0 = 0 := by
  ext1 x; simp [conjByEquiv_apply]

lemma conjByEquiv_add {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (S T : K₁ →L[ℂ] K₁) :
    conjByEquiv U (S + T) = conjByEquiv U S + conjByEquiv U T := by
  ext1 x; simp [conjByEquiv_apply, map_add]

lemma conjByEquiv_sub {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (S T : K₁ →L[ℂ] K₁) :
    conjByEquiv U (S - T) = conjByEquiv U S - conjByEquiv U T := by
  ext1 x; simp [conjByEquiv_apply, map_sub]

lemma conjByEquiv_injective {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) : Function.Injective (conjByEquiv U) := by
  intro S T h
  have := congrArg (conjByEquiv U.symm) h
  simpa [conjByEquiv_symm_cancel] using this

lemma conjByEquiv_intertwine {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {A₀ : Type*} [Semiring A₀] [Star A₀] [Algebra ℂ A₀]
    (π : A₀ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (U : K₁ ≃ₗᵢ[ℂ] K₂) (T : A₀ →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂))
    (hU : ∀ (a : A₀) (x : K₁), U (π a x) = T a (U x)) (a : A₀) :
    conjByEquiv U (π a) = T a := by
  ext1 x; simp [conjByEquiv_apply, hU a (U.symm x)]

private lemma conjByEquiv_mem_centralizer {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (s : Set (K₁ →L[ℂ] K₁)) (T : K₁ →L[ℂ] K₁) :
    T ∈ Set.centralizer s ↔ conjByEquiv U T ∈ Set.centralizer (conjByEquiv U '' s) := by
  constructor
  · rintro hT _ ⟨S, hS, rfl⟩
    rw [← conjByEquiv_mul, ← conjByEquiv_mul, hT S hS]
  · intro hT S hS
    apply conjByEquiv_injective U
    rw [conjByEquiv_mul, conjByEquiv_mul]
    exact hT _ ⟨S, hS, rfl⟩

private lemma conjByEquiv_image_centralizer {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (s : Set (K₁ →L[ℂ] K₁)) :
    conjByEquiv U '' Set.centralizer s = Set.centralizer (conjByEquiv U '' s) := by
  ext S; constructor
  · rintro ⟨R, hR, rfl⟩; exact (conjByEquiv_mem_centralizer U s R).mp hR
  · intro hS
    refine ⟨conjByEquiv U.symm S, ?_, by ext1 x; simp [conjByEquiv_apply]⟩
    rw [conjByEquiv_mem_centralizer U s]
    simpa [show conjByEquiv U (conjByEquiv U.symm S) = S by ext1 x; simp [conjByEquiv_apply]]
      using hS

private lemma conjByEquiv_mem_bicommutant {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (s : Set (K₁ →L[ℂ] K₁)) (T : K₁ →L[ℂ] K₁) :
    T ∈ Set.centralizer (Set.centralizer s) ↔
      conjByEquiv U T ∈ Set.centralizer (Set.centralizer (conjByEquiv U '' s)) := by
  rw [← conjByEquiv_image_centralizer U s]
  exact conjByEquiv_mem_centralizer U (Set.centralizer s) T

private lemma inner_conjByEquiv {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (ξ : K₁) (T : K₁ →L[ℂ] K₁) :
    ⟪ξ, T ξ⟫_ℂ = ⟪U ξ, conjByEquiv U T (U ξ)⟫_ℂ := by
  rw [conjByEquiv_apply, U.symm_apply_apply, U.inner_map_map]

/-- For any unital C⋆-algebra `A₀` with `B ⊆ A₀ ⊆ M`, the bicommutant `A₀''` equals `M`. -/
lemma bicommutant_eq_M_of_between (A₀ : StarSubalgebra ℂ (H →L[ℂ] H))
    (hBA : B ≤ A₀) (hAM : (A₀ : Set (H →L[ℂ] H)) ⊆ M) :
    Set.centralizer (Set.centralizer (A₀ : Set (H →L[ℂ] H))) = M := by
  have hc : Set.centralizer (A₀ : Set (H →L[ℂ] H)) = Set.centralizer (B : Set (H →L[ℂ] H)) := by
    apply Set.Subset.antisymm
    · exact Set.centralizer_subset hBA
    · rw [← centralizer_M_eq_centralizer_B]
      exact Set.centralizer_subset hAM
  rw [hc]; rfl

/-- Every unital C⋆-algebra `A₀` with `B ⊆ A₀ ⊆ M` generates a factor. -/
theorem isFactor_of_between (A₀ : StarSubalgebra ℂ (H →L[ℂ] H))
    (hBA : B ≤ A₀) (hAM : (A₀ : Set (H →L[ℂ] H)) ⊆ M)
    {z : H →L[ℂ] H}
    (hz : z ∈ Set.centralizer (Set.centralizer (A₀ : Set (H →L[ℂ] H))))
    (hzc : z ∈ Set.centralizer (A₀ : Set (H →L[ℂ] H))) :
    ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  rw [bicommutant_eq_M_of_between A₀ hBA hAM] at hz
  exact M_isFactor hz (Set.centralizer_subset hBA hzc)

/-- `Ω` is a cyclic unit vector for any `⋆`-subalgebra `A₀` containing `B`. -/
lemma cyclic_Ω_of_B_le (A₀ : StarSubalgebra ℂ (H →L[ℂ] H)) (hBA : B ≤ A₀) :
    (Submodule.span ℂ (Set.range fun a : A₀ ↦ A₀.subtype a Ω)).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro x _
  change x ∈ closure (Submodule.span ℂ (Set.range fun a : A₀ ↦ a.1 Ω) : Set H)
  have hB : (Submodule.span ℂ (Set.range basisVec) : Set H) ⊆
      (Submodule.span ℂ (Set.range fun a : A₀ ↦ a.1 Ω) : Set H) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨⟨W p, hBA (W_mem_B p)⟩, W_apply_Ω p⟩
  have hx_cl : x ∈ (Submodule.span ℂ (Set.range basisVec)).topologicalClosure := by
    rw [span_basisVec_dense]; trivial
  exact (closure_mono hB) hx_cl

private lemma typeII1_transfer_via_equiv {K₁ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    (U : K₁ ≃ₗᵢ[ℂ] H) (ξ : K₁) (hξ : U ξ = Ω) (S : Set (K₁ →L[ℂ] K₁))
    (hS : conjByEquiv U '' Set.centralizer (Set.centralizer S) = M) :
    let N : Set (K₁ →L[ℂ] K₁) := Set.centralizer (Set.centralizer S)
    let τN : (K₁ →L[ℂ] K₁) → ℂ := fun x ↦ ⟪ξ, x ξ⟫_ℂ
    Set.centralizer (Set.centralizer N) = N ∧
    (∀ z ∈ N, z ∈ Set.centralizer N → ∃ c : ℂ, z = c • (1 : K₁ →L[ℂ] K₁)) ∧
    (¬ Module.Finite ℂ (Submodule.span ℂ N)) ∧
    τN 1 = 1 ∧
    (∀ x : K₁ →L[ℂ] K₁, 0 ≤ x → 0 ≤ τN x) ∧
    (∀ x y : K₁ →L[ℂ] K₁, x ∈ N → y ∈ N → τN (x * y) = τN (y * x)) ∧
    (∀ x : K₁ →L[ℂ] K₁, x ∈ N → τN (star x * x) = 0 → x = 0) := by
  intro N τN
  have hmem_N : ∀ T : K₁ →L[ℂ] K₁, T ∈ N ↔ conjByEquiv U T ∈ M := by
    intro T
    have hN_bicomm : Set.centralizer (Set.centralizer N) = N :=
      Set.Subset.antisymm (fun x hx y hy ↦ hx y (fun z hz ↦ (hz y hy).symm))
        Set.subset_centralizer_centralizer
    have hM_bicomm : Set.centralizer (Set.centralizer M) = M := by
      rw [centralizer_M_eq_centralizer_B]; rfl
    rw [← hN_bicomm, ← hM_bicomm, ← hS]
    exact conjByEquiv_mem_bicommutant U N T
  have hτN_eq : ∀ T : K₁ →L[ℂ] K₁, τN T = τ (conjByEquiv U T) := fun T ↦ by
    dsimp [τN]; rw [τ, ← hξ]; exact inner_conjByEquiv U ξ T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.Subset.antisymm
      (fun x hx y hy ↦ hx y (fun z hz ↦ (hz y hy).symm))
      Set.subset_centralizer_centralizer
  · intro z hz hzc
    have hzM : conjByEquiv U z ∈ M := (hmem_N z).mp hz
    have hzcB : conjByEquiv U z ∈ Set.centralizer (B : Set (H →L[ℂ] H)) := by
      intro b hb
      have hbc : conjByEquiv U.symm b ∈ N := by
        rw [hmem_N]
        have : conjByEquiv U (conjByEquiv U.symm b) = b := by ext1 x; simp [conjByEquiv_apply]
        rw [this]; exact B_subset_M hb
      have h := congrArg (conjByEquiv U) (hzc _ hbc)
      rw [conjByEquiv_mul, conjByEquiv_mul] at h
      simpa [show conjByEquiv U (conjByEquiv U.symm b) = b by ext1 x; simp [conjByEquiv_apply]]
        using h
    obtain ⟨c, hc⟩ := M_isFactor hzM hzcB
    refine ⟨c, conjByEquiv_injective U ?_⟩
    rw [hc, conjByEquiv_smul, conjByEquiv_one]
  · intro hfin
    let ι : B →ₗ[ℂ] Submodule.span ℂ N :=
      { toFun := fun b ↦ ⟨conjByEquiv U.symm b.1, Submodule.subset_span (by
          rw [hmem_N]
          have : conjByEquiv U (conjByEquiv U.symm b.1) = b.1 := by ext1 x; simp [conjByEquiv_apply]
          rw [this]; exact B_subset_M b.2)⟩
        map_add' := fun a b ↦ Subtype.ext (conjByEquiv_add U.symm a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (conjByEquiv_smul U.symm c a.1) }
    have hinj : Function.Injective ι := fun a b h ↦
      Subtype.ext (conjByEquiv_injective U.symm (congrArg Subtype.val h))
    exact infiniteDimensional_B (Module.Finite.of_injective ι hinj)
  · rw [hτN_eq, conjByEquiv_one, τ_one]
  · intro x hx
    rw [Complex.le_def]
    have hnn := (RCLike.nonneg_iff (K := ℂ)).mp
      (by simpa using (ContinuousLinearMap.nonneg_iff_isPositive.mp hx).inner_nonneg_right ξ)
    exact ⟨by simpa using hnn.1, by simpa using hnn.2.symm⟩
  · intro x y hx hy
    rw [hτN_eq, hτN_eq, conjByEquiv_mul, conjByEquiv_mul]
    exact τ_tracial_M ((hmem_N x).mp hx) ((hmem_N y).mp hy)
  · intro x hx h0
    rw [hτN_eq, conjByEquiv_mul, conjByEquiv_star] at h0
    exact conjByEquiv_injective U (by
      rw [conjByEquiv_zero]; exact τ_faithful_M ((hmem_N x).mp hx) h0)

/-- For a unital C⋆-algebra `A₀` with `B ⊆ A₀ ⊆ M`, the GNS representation of `τ|_A₀` is unitarily
equivalent to the inclusion `A₀ ↪ B(H)`. It is faithful and generates a type `II₁` factor. -/
theorem gns_typeII1_of_between (A₀ : StarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A₀ : Set (H →L[ℂ] H))]
    (hBA : B ≤ A₀) (hAM : (A₀ : Set (H →L[ℂ] H)) ⊆ M) :
    let φ : A₀ →L[ℂ] ℂ := vectorState A₀.subtype Ω
    ∃ hφ : IsState φ,
      (∀ a : A₀, φ a = τ a.1) ∧
      (∀ a b : A₀, φ (a * b) = φ (b * a)) ∧
      (∀ a : A₀, φ (star a * a) = 0 → a = 0) ∧
      Function.Injective (gnsRep hφ) ∧
      (∃ U : GNS hφ ≃ₗᵢ[ℂ] H,
        U (gnsVec hφ) = Ω ∧
        ∀ (a : A₀) (x : GNS hφ), U (gnsRep hφ a x) = a.1 (U x)) ∧
      (let N : Set (GNS hφ →L[ℂ] GNS hφ) :=
          Set.centralizer (Set.centralizer (Set.range (gnsRep hφ)))
        let τN : (GNS hφ →L[ℂ] GNS hφ) → ℂ := fun x ↦ ⟪gnsVec hφ, x (gnsVec hφ)⟫_ℂ
        Set.centralizer (Set.centralizer N) = N ∧
        (∀ z ∈ N, z ∈ Set.centralizer N → ∃ c : ℂ, z = c • (1 : GNS hφ →L[ℂ] GNS hφ)) ∧
        (¬ Module.Finite ℂ (Submodule.span ℂ N)) ∧
        τN 1 = 1 ∧
        (∀ x : GNS hφ →L[ℂ] GNS hφ, 0 ≤ x → 0 ≤ τN x) ∧
        (∀ x y : GNS hφ →L[ℂ] GNS hφ, x ∈ N → y ∈ N → τN (x * y) = τN (y * x)) ∧
        (∀ x : GNS hφ →L[ℂ] GNS hφ, x ∈ N → τN (star x * x) = 0 → x = 0)) := by
  dsimp only
  have hφ : IsState (vectorState A₀.subtype Ω) := isState_vectorState A₀.subtype norm_Ω
  have htop := cyclic_Ω_of_B_le A₀ hBA
  have hEx := exists_gns_equiv_of_cyclic_top A₀.subtype norm_Ω hφ htop
  rcases hEx with ⟨U, hUΩ, hUint⟩
  have hconj_range : conjByEquiv U '' Set.range (gnsRep hφ) = (A₀ : Set (H →L[ℂ] H)) := by
    ext T; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      have heq : conjByEquiv U (gnsRep hφ a) = a.1 := by
        ext1 x; simp [conjByEquiv_apply, hUint a (U.symm x)]
      rw [heq]; exact a.2
    · intro hT
      refine ⟨gnsRep hφ ⟨T, hT⟩, ⟨⟨T, hT⟩, rfl⟩, ?_⟩
      ext1 x; simp [conjByEquiv_apply, hUint ⟨T, hT⟩ (U.symm x)]
  have hS_M : conjByEquiv U '' Set.centralizer (Set.centralizer (Set.range (gnsRep hφ))) = M :=
    (conjByEquiv_image_centralizer U _).trans <|
      (congrArg (fun s : Set (H →L[ℂ] H) ↦ Set.centralizer s) (conjByEquiv_image_centralizer U _)).trans <|
        (congrArg (fun s : Set (H →L[ℂ] H) ↦ Set.centralizer (Set.centralizer s)) hconj_range).trans
          (bicommutant_eq_M_of_between A₀ hBA hAM)
  have hN := typeII1_transfer_via_equiv U (gnsVec hφ) hUΩ (Set.range (gnsRep hφ)) hS_M
  refine ⟨hφ, fun _ ↦ rfl, fun a b ↦ τ_tracial_M (hAM a.2) (hAM b.2),
    fun a ha ↦ Subtype.ext (τ_faithful_M (hAM a.2) ha), ?_, ⟨U, hUΩ, hUint⟩, hN⟩
  intro a₁ a₂ heq
  apply Subtype.ext; ext1 x
  exact (congrArg a₁.1 (U.apply_symm_apply x)).symm.trans <|
    (hUint a₁ (U.symm x)).symm.trans <|
      (congrArg U (DFunLike.congr_fun heq (U.symm x))).trans <|
        (hUint a₂ (U.symm x)).trans (congrArg a₂.1 (U.apply_symm_apply x))

end ConcreteTypeII1AndBetween

section DixmierPrimeness

/-- **Dixmier, Proposition 5.7.6 (elements).** If `A₀` has a faithful factor representation,
then `a * c * b = 0` for all `c ∈ A₀` implies `a = 0` or `b = 0`. -/
theorem isPrime_alg_of_faithful_factor_rep {A₀ : Type*} [Ring A₀] [Algebra ℂ A₀]
    [StarMul A₀] [StarModule ℂ A₀] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)) (hinj : Function.Injective π)
    (hfac : ∀ z : K →L[ℂ] K,
      z ∈ Set.centralizer (Set.centralizer (Set.range π)) →
      z ∈ Set.centralizer (Set.range π) →
      ∃ c : ℂ, z = c • (1 : K →L[ℂ] K)) :
    ∀ a b : A₀, (∀ c : A₀, a * c * b = 0) → a = 0 ∨ b = 0 := by
  intro a b hab
  let S : Set K := {w : K | ∃ (c : A₀) (v : K), w = π (c * b) v}
  let L : Submodule ℂ K := (Submodule.span ℂ S).topologicalClosure
  have hL_closed : IsClosed (L : Set K) := isClosed_closure
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let p : K →L[ℂ] K := L.starProjection
  have hp_idem : p * p = p := by
    ext1 v
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem L v)
  have hinv_comm : ∀ T : K →L[ℂ] K,
      (∀ v ∈ L, T v ∈ L) → (∀ v ∈ L, star T v ∈ L) → T * p = p * T := by
    intro T hT hTstar
    ext1 v
    have hL_v : T (p v) ∈ L := hT _ (Submodule.starProjection_apply_mem L v)
    have hO_v : T (v - p v) ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have h1 : ⟪u, T (v - p v)⟫_ℂ = ⟪star T u, v - p v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [h1]
      exact Submodule.inner_right_of_mem_orthogonal (hTstar u hu)
        (Submodule.sub_starProjection_mem_orthogonal (K := L) v)
    have hp1 : p (T (p v)) = T (p v) := Submodule.starProjection_eq_self_iff.mpr hL_v
    have hp2 : p (T (v - p v)) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff L).mpr hO_v
    have hdecomp : T v = T (p v) + T (v - p v) := by
      rw [← map_add, add_sub_cancel]
    change T (p v) = p (T v)
    rw [hdecomp, map_add, hp1, hp2, add_zero]
  have hL_inv_of_comm : ∀ T : K →L[ℂ] K,
      (∀ w ∈ S, T w ∈ S) → ∀ v ∈ L, T v ∈ L := by
    intro T hTS
    have hspan : Submodule.span ℂ S ≤ L.comap T.toLinearMap := by
      refine Submodule.span_le.mpr fun w hw ↦ ?_
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hTS w hw))
    have hclosed : IsClosed ((L.comap T.toLinearMap : Submodule ℂ K) : Set K) :=
      hL_closed.preimage T.continuous
    exact fun v hv ↦ Submodule.topologicalClosure_minimal _ hspan hclosed hv
  have hp_comm_range : p ∈ Set.centralizer (Set.range π) := by
    rintro _ ⟨d, rfl⟩
    have hinv : ∀ d' : A₀, ∀ v ∈ L, π d' v ∈ L := fun d' ↦
      hL_inv_of_comm (π d') fun w ⟨c, v, hw⟩ ↦
        ⟨d' * c, v, by rw [hw, ← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩
    exact hinv_comm (π d) (hinv d) (by rw [← map_star]; exact hinv (star d))
  have hp_bicomm : p ∈ Set.centralizer (Set.centralizer (Set.range π)) := by
    intro T hT
    have hT_star : star T ∈ Set.centralizer (Set.range π) :=
      star_mem_centralizer_of_star_closed (by rintro _ ⟨d, rfl⟩; exact ⟨star d, map_star π d⟩) hT
    have hinv : ∀ R : K →L[ℂ] K, R ∈ Set.centralizer (Set.range π) → ∀ v ∈ L, R v ∈ L :=
      fun R hR ↦ hL_inv_of_comm R fun w ⟨c, v, hw⟩ ↦
        ⟨c, R v, by rw [hw]; exact congrArg (fun X : K →L[ℂ] K ↦ X v) (hR _ ⟨c * b, rfl⟩).symm⟩
    exact hinv_comm T (hinv T hT) (hinv (star T) hT_star)
  by_cases hK : Nontrivial K
  swap
  · left; have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    exact hinj (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := hfac p hp_bicomm hp_comm_range
  have hc_eq : c = 0 ∨ c = 1 := by
    have hmul : (c * c - c) • (1 : K →L[ℂ] K) = 0 := by
      have : p * p - p = 0 := sub_eq_zero.mpr hp_idem
      rw [hc] at this
      simpa [smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul] using this
    obtain ⟨v, hv⟩ := exists_ne (0 : K)
    have hv0 := congrArg (fun T : K →L[ℂ] K ↦ T v) hmul
    simp only [smul_apply, one_apply_eq_self, zero_apply] at hv0
    have hc0 : c * c - c = 0 := (smul_eq_zero.mp hv0).resolve_right hv
    have hfac0 : c * (c - 1) = 0 := by linear_combination hc0
    rcases mul_eq_zero.mp hfac0 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc_eq with rfl | rfl
  · right
    rw [zero_smul] at hc
    apply hinj; rw [map_zero]; ext1 v
    have hmem : π (1 * b) v ∈ L := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, v, rfl⟩)
    have hp0 : p (π b v) = 0 := by rw [hc]; rfl
    rw [one_mul] at hmem
    rwa [Submodule.starProjection_eq_self_iff.mpr hmem] at hp0
  · left
    rw [one_smul] at hc
    have hL_top : L = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hpv : p v = v := by rw [hc]; rfl
      rw [← hpv]; exact Submodule.starProjection_apply_mem L v
    apply hinj; rw [map_zero]; ext1 v
    have hmem : v ∈ L := by rw [hL_top]; trivial
    have hspan : Submodule.span ℂ S ≤ LinearMap.ker (π a).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨d, u, rfl⟩
      change π a (π (d * b) u) = 0
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, hab d, map_zero, zero_apply]
    have hker_closed : IsClosed ((LinearMap.ker (π a).toLinearMap : Submodule ℂ K) : Set K) :=
      isClosed_singleton.preimage (π a).continuous
    exact Submodule.topologicalClosure_minimal _ hspan hker_closed hmem

/-- **Dixmier, Proposition 5.7.6 (ideals).** If a C⋆-algebra has a faithful factor representation,
then any two-sided ideals `I₁` and `I₂` with `I₁ * I₂ = 0` satisfy `I₁ = ⊥` or `I₂ = ⊥`. -/
theorem isPrime_twoSidedIdeal_of_faithful_factor_rep {A₀ : Type*} [Ring A₀] [Algebra ℂ A₀]
    [StarMul A₀] [StarModule ℂ A₀] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hinj : Function.Injective π)
    (hfac : ∀ z : K →L[ℂ] K,
      z ∈ Set.centralizer (Set.centralizer (Set.range π)) →
      z ∈ Set.centralizer (Set.range π) →
      ∃ c : ℂ, z = c • (1 : K →L[ℂ] K))
    (I₁ I₂ : TwoSidedIdeal A₀)
    (hprod : ∀ x ∈ I₁, ∀ y ∈ I₂, x * y = 0) :
    I₁ = ⊥ ∨ I₂ = ⊥ := by
  by_cases h₂ : I₂ = ⊥
  · exact Or.inr h₂
  · left
    have hex_b : ∃ b ∈ I₂, b ≠ 0 := by
      by_contra hAll; push Not at hAll
      apply h₂; ext x; constructor
      · intro hx; rw [TwoSidedIdeal.mem_bot]; exact hAll x hx
      · intro hx; rw [TwoSidedIdeal.mem_bot] at hx; rw [hx]; exact I₂.zero_mem
    obtain ⟨b, hbI, hb0⟩ := hex_b
    ext a; constructor
    · intro haI
      have h0 : a = 0 ∨ b = 0 := isPrime_alg_of_faithful_factor_rep π hinj hfac a b fun c ↦ by
        rw [mul_assoc]; exact hprod a haI (c * b) (I₂.mul_mem_left c b hbI)
      rw [TwoSidedIdeal.mem_bot]; exact h0.resolve_right hb0
    · intro ha; rw [TwoSidedIdeal.mem_bot] at ha; rw [ha]; exact I₁.zero_mem

end DixmierPrimeness

end FacPrim
