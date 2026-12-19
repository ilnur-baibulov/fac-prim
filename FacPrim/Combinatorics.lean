module

public import FacPrim.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

namespace FacPrim

section ExtensionsAndDomains

open Cardinal

/-- Partition of `ω₁` into countably many stationary sets via an Ulam matrix. -/
theorem exists_stationary_partition :
    ∃ ℓ : Idx → ℕ, ∀ n : ℕ, IsStationary (ℓ ⁻¹' {n}) := by
  classical
  have hinj_pred : ∀ α : Idx, ∃ h : Set.Iio α → ℕ, Function.Injective h := fun α ↦ by
    have : Countable (Set.Iio α) := countable_Iio_idx α
    exact exists_injective_nat (Set.Iio α)
  choose h hh using hinj_pred
  let U : ℕ → Idx → Set Idx := fun n β ↦ {α | ∃ hβα : β < α, h α ⟨β, hβα⟩ = n}
  have hdisj : ∀ n : ℕ, ∀ {β₁ β₂ : Idx}, β₁ ≠ β₂ → Disjoint (U n β₁) (U n β₂) := by
    intro n β₁ β₂ hne
    rw [Set.disjoint_left]
    rintro α ⟨h1, e1⟩ ⟨h2, e2⟩
    have heq : (⟨β₁, h1⟩ : Set.Iio α) = ⟨β₂, h2⟩ := hh α (e1.trans e2.symm)
    exact hne (Subtype.mk.inj heq)
  have hunion : ∀ β : Idx, (⋃ n : ℕ, U n β) = Set.Ioi β := by
    intro β
    ext α
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Ioi, U]
    constructor
    · rintro ⟨n, hβα, _⟩; exact hβα
    · intro hβα; exact ⟨h α ⟨β, hβα⟩, hβα, rfl⟩
  have hstat_beta : ∀ β : Idx, ∃ n : ℕ, IsStationary (U n β) := by
    intro β
    have hst : IsStationary (⋃ n : ℕ, U n β) := by
      rw [hunion β]
      exact (isClub_Ioi β).isStationary cof_idx_ne_aleph0
    exact (isStationary_iUnion_iff_of_countable cof_idx_ne_aleph0).mp hst
  choose nOf hnOf using hstat_beta
  have hex_n₀ : ∃ n₀ : ℕ, ¬ (nOf ⁻¹' {n₀}).Countable := by
    by_contra hAll
    push Not at hAll
    have huniv : (Set.univ : Set Idx) = ⋃ n : ℕ, nOf ⁻¹' {n} := by
      ext β; simp
    have hc : (Set.univ : Set Idx).Countable := by
      rw [huniv]; exact Set.countable_iUnion hAll
    exact not_countable_idx (Set.countable_univ_iff.mp hc)
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  have hinf : (nOf ⁻¹' {n₀}).Infinite := fun hf ↦ hn₀ hf.countable
  have : Infinite (nOf ⁻¹' {n₀}) := hinf.to_subtype
  let embSub : ℕ ↪ ↥(nOf ⁻¹' {n₀}) := Infinite.natEmbedding _
  let b : ℕ ↪ Idx := embSub.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hb_mem : ∀ k : ℕ, nOf (b k) = n₀ := fun k ↦ (embSub k).2
  let ℓ : Idx → ℕ := fun α ↦ if hEx : ∃ k : ℕ, α ∈ U n₀ (b k) then hEx.choose else 0
  refine ⟨ℓ, fun k ↦ ?_⟩
  have hsub : U n₀ (b k) ⊆ ℓ ⁻¹' {k} := by
    intro α hα
    have hEx : ∃ j : ℕ, α ∈ U n₀ (b j) := ⟨k, hα⟩
    have hchoose : hEx.choose = k := by
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj n₀ (b.injective.ne hne))) hEx.choose_spec hα
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ℓ, hEx, ↓reduceDIte, hchoose]
  have hstat_bk : IsStationary (U n₀ (b k)) := by
    simpa [hb_mem k] using hnOf (b k)
  exact hstat_bk.mono hsub

/-- **Lemma 9** (`lem:extensions`). There is a sequence of functions `f n : Idx → Fin 3`
such that every labeling of a finite subset of `Idx` extends to some `f n`. -/
theorem lemma_extensions :
    ∃ f : ℕ → Idx → Fin 3,
      ∀ (F : Finset Idx) (p : Idx → Fin 3), ∃ n : ℕ, ∀ α ∈ F, f n α = p α := by
  classical
  have hle : #Idx ≤ #(ℕ → Bool) := by
    have hmk : #(ℕ → Bool) = 𝔠 := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fintype,
        Fintype.card_bool, Nat.cast_ofNat, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    rw [cardinalMk_idx, hmk]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨φ⟩ := (Cardinal.le_def _ _).mp hle
  let Codes : Type 0 := Σ k : ℕ, (Fin k → Bool) → Fin 3
  have : Countable Codes := inferInstance
  have : Nonempty Codes := ⟨⟨0, fun _ ↦ 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Codes
  let f : ℕ → Idx → Fin 3 := fun n α ↦ (enum n).2 (fun i ↦ φ α i.1)
  refine ⟨f, fun F p ↦ ?_⟩
  have hsep : ∀ xy ∈ (F ×ˢ F).filter (fun xy : Idx × Idx ↦ xy.1 ≠ xy.2),
      ∃ m : ℕ, φ xy.1 m ≠ φ xy.2 m := by
    rintro ⟨α, β⟩ hmem
    have hne_ab : α ≠ β := (Finset.mem_filter.mp hmem).2
    have hne_φ : φ α ≠ φ β := fun heq ↦ hne_ab (φ.injective heq)
    by_contra hAll
    push Not at hAll
    exact hne_φ (funext hAll)
  choose mOf hmOf using fun (xy : {xy : Idx × Idx // xy ∈ (F ×ˢ F).filter (fun z ↦ z.1 ≠ z.2)}) ↦
    hsep xy.1 xy.2
  let k : ℕ := ((F ×ˢ F).filter (fun xy ↦ xy.1 ≠ xy.2)).attach.sup (fun xy ↦ mOf xy + 1)
  let ψ : (Fin k → Bool) → Fin 3 := fun v ↦
    if h : ∃ α ∈ F, (fun i : Fin k ↦ φ α i.1) = v then p h.choose else 0
  obtain ⟨n, hn⟩ := henum ⟨k, ψ⟩
  have hfun_eq : ∀ (n' : ℕ) (c : Codes), enum n' = c → ∀ α : Idx,
      f n' α = c.2 (fun i ↦ φ α i.1) := by
    rintro n' c rfl α; rfl
  refine ⟨n, fun α hα ↦ ?_⟩
  rw [hfun_eq n ⟨k, ψ⟩ hn α]
  have hEx : ∃ β ∈ F, (fun i : Fin k ↦ φ β i.1) = (fun i : Fin k ↦ φ α i.1) := ⟨α, hα, rfl⟩
  simp only [ψ, hEx, ↓reduceDIte]
  have hβ_eq : hEx.choose = α := by
    by_contra hne_ba
    have hmem : (hEx.choose, α) ∈ (F ×ˢ F).filter (fun xy ↦ xy.1 ≠ xy.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hEx.choose_spec.1, hα⟩, hne_ba⟩
    let xy : {xy : Idx × Idx // xy ∈ (F ×ˢ F).filter (fun z ↦ z.1 ≠ z.2)} := ⟨(hEx.choose, α), hmem⟩
    have hm_lt : mOf xy < k :=
      Nat.lt_of_succ_le (Finset.le_sup (f := fun z ↦ mOf z + 1) (Finset.mem_attach _ xy))
    have heq_m := congrFun hEx.choose_spec.2 ⟨mOf xy, hm_lt⟩
    exact hmOf xy heq_m
  rw [hβ_eq]

/-- Corollary of Lemma 9 for Pauli words. -/
lemma word_extended_by_seq {f : ℕ → Idx → Fin 3}
    (hf : ∀ (F : Finset Idx) (p : Idx → Fin 3), ∃ n : ℕ, ∀ α ∈ F, f n α = p α)
    (p : Word) : ∃ n : ℕ, ∀ α ∈ p.support, p α = spinToPauli (f n α) := by
  classical
  let q : Idx → Fin 3 := fun α ↦
    if h : p α ≠ .I then (exists_spinToPauli_of_ne_I h).choose else 0
  obtain ⟨n, hn⟩ := hf p.support q
  refine ⟨n, fun α hα ↦ ?_⟩
  have hne : p α ≠ .I := Finsupp.mem_support_iff.mp hα
  have hq : q α = (exists_spinToPauli_of_ne_I hne).choose := by
    dsimp only [q]; split_ifs; rfl
  rw [hn α hα, hq, (exists_spinToPauli_of_ne_I hne).choose_spec]

/-- The Δ-system lemma for an uncountable family of `d`-element subsets of `ω₁`. -/
theorem delta_system (d : ℕ) (FSet : Set (Finset Idx)) (hunc : ¬ FSet.Countable)
    (hcard : ∀ F ∈ FSet, F.card = d) :
    ∃ (R : Finset Idx) (GSet : Set (Finset Idx)),
      GSet ⊆ FSet ∧ ¬ GSet.Countable ∧ (∀ F ∈ GSet, R ⊆ F) ∧
      GSet.Pairwise fun F₁ F₂ ↦ F₁ ∩ F₂ = R := by
  classical
  induction d generalizing FSet with
  | zero =>
    exfalso
    have hsub : FSet ⊆ ({∅} : Set (Finset Idx)) := by
      intro F hF
      rw [Set.mem_singleton_iff, ← Finset.card_eq_zero]
      exact hcard F hF
    exact hunc ((Set.countable_singleton (∅ : Finset Idx)).mono hsub)
  | succ d ih =>
    by_cases hfreq : ∃ α : Idx, ¬ ({F ∈ FSet | α ∈ F}).Countable
    · obtain ⟨α, hα⟩ := hfreq
      let Fα : Set (Finset Idx) := {F ∈ FSet | α ∈ F}
      let F' : Set (Finset Idx) := (fun F : Finset Idx ↦ F.erase α) '' Fα
      have hinj : Set.InjOn (fun F : Finset Idx ↦ F.erase α) Fα := by
        intro F₁ hF₁ F₂ hF₂ heq
        dsimp only at heq
        rw [← Finset.insert_erase hF₁.2, ← Finset.insert_erase hF₂.2, heq]
      have hunc' : ¬ F'.Countable := by
        intro hc
        have : Countable F' := hc.to_subtype
        have : Countable Fα := Function.Injective.countable
          (f := fun x : Fα ↦ (⟨x.1.erase α, x.1, x.2, rfl⟩ : F'))
          fun x y h ↦ Subtype.ext (hinj x.2 y.2 (Subtype.mk.inj h))
        exact hα this
      have hcard' : ∀ G ∈ F', G.card = d := by
        rintro G ⟨F, ⟨hF, hαF⟩, rfl⟩
        rw [Finset.card_erase_of_mem hαF, hcard F hF, Nat.add_sub_cancel]
      obtain ⟨R', G', hG'_sub, hG'_unc, hR'_sub, hG'_pair⟩ := ih F' hunc' hcard'
      refine ⟨insert α R', (fun G : Finset Idx ↦ insert α G) '' G', ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨G, hG, rfl⟩
        obtain ⟨F, ⟨hF, hαF⟩, rfl⟩ := hG'_sub hG
        simpa [Finset.insert_erase hαF] using hF
      · intro hc
        have hinj_ins : Set.InjOn (fun G : Finset Idx ↦ insert α G) G' := by
          intro G₁ hG₁ G₂ hG₂ heq
          dsimp only at heq
          obtain ⟨F₁, ⟨_, hα₁⟩, rfl⟩ := hG'_sub hG₁
          obtain ⟨F₂, ⟨_, hα₂⟩, rfl⟩ := hG'_sub hG₂
          have hne₁ : α ∉ F₁.erase α := Finset.notMem_erase α F₁
          have hne₂ : α ∉ F₂.erase α := Finset.notMem_erase α F₂
          have h := congrArg (fun S : Finset Idx ↦ S.erase α) heq
          simpa [Finset.erase_insert hne₁, Finset.erase_insert hne₂] using h
        have : Countable ((fun G : Finset Idx ↦ insert α G) '' G') := hc.to_subtype
        have : Countable G' := Function.Injective.countable
          (f := fun x : G' ↦ (⟨insert α x.1, x.1, x.2, rfl⟩ : (fun G ↦ insert α G) '' G'))
          fun x y h ↦ Subtype.ext (hinj_ins x.2 y.2 (Subtype.mk.inj h))
        exact hG'_unc this
      · rintro _ ⟨G, hG, rfl⟩
        exact Finset.insert_subset_insert α (hR'_sub G hG)
      · rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hne
        have hneG : G₁ ≠ G₂ := fun h ↦ hne (by rw [h])
        have hpair := hG'_pair hG₁ hG₂ hneG
        ext x
        have hx := Finset.ext_iff.mp hpair x
        simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
        tauto
    · push Not at hfreq
      have hstep : ∀ (η : Idx) (g : ∀ θ : Idx, θ < η → Finset Idx),
          ∃ F ∈ FSet, ∀ θ (h : θ < η), Disjoint F (g θ h) := by
        intro η g
        let bad : Set (Finset Idx) := ⋃ θ : Set.Iio η, ⋃ α : g θ.1 θ.2, {F ∈ FSet | α.1 ∈ F}
        have hbad_count : bad.Countable := by
          have : Countable (Set.Iio η) := countable_Iio_idx η
          exact Set.countable_iUnion fun θ ↦ Set.countable_iUnion fun α ↦ hfreq α.1
        have hdiff_ne : (FSet \ bad).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hunc (hbad_count.mono hemp)
        obtain ⟨F, hF, hFnb⟩ := hdiff_ne
        refine ⟨F, hF, fun θ hθ ↦ ?_⟩
        rw [Finset.disjoint_left]
        intro α hαF hαg
        exact hFnb (Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Set.mem_iUnion.mpr ⟨⟨α, hαg⟩, ⟨hF, hαF⟩⟩⟩)
      let G : Idx → Finset Idx := wellFounded_lt.fix fun η g ↦ (hstep η g).choose
      have hG_spec : ∀ η : Idx, G η ∈ FSet ∧ ∀ θ < η, Disjoint (G η) (G θ) := by
        intro η
        have hG_eq : G η = (hstep η fun θ _ ↦ G θ).choose := wellFounded_lt.fix_eq _ η
        obtain ⟨hmem, hdisj⟩ := (hstep η fun θ _ ↦ G θ).choose_spec
        refine ⟨by rw [hG_eq]; exact hmem, fun θ hθ ↦ ?_⟩
        rw [hG_eq]
        exact hdisj θ hθ
      have hG_inj : Function.Injective G := by
        intro η₁ η₂ heq
        rcases lt_trichotomy η₁ η₂ with hlt | rfl | hgt
        · have hdisj := (hG_spec η₂).2 η₁ hlt
          rw [heq, Finset.disjoint_self_iff_empty, ← Finset.card_eq_zero,
            hcard (G η₂) (hG_spec η₂).1] at hdisj
          exact absurd hdisj (Nat.succ_ne_zero d)
        · rfl
        · have hdisj := (hG_spec η₁).2 η₂ hgt
          rw [← heq, Finset.disjoint_self_iff_empty, ← Finset.card_eq_zero,
            hcard (G η₁) (hG_spec η₁).1] at hdisj
          exact absurd hdisj (Nat.succ_ne_zero d)
      refine ⟨∅, Set.range G, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨η, rfl⟩; exact (hG_spec η).1
      · intro hc
        have : Countable (Set.range G) := hc.to_subtype
        have hcount_idx : Countable Idx :=
          Function.Injective.countable (f := fun η : Idx ↦ (⟨G η, η, rfl⟩ : Set.range G))
            fun a b h ↦ hG_inj (Subtype.mk.inj h)
        exact not_countable_idx hcount_idx
      · intro F _; exact Finset.empty_subset F
      · rintro _ ⟨η₁, rfl⟩ _ ⟨η₂, rfl⟩ hne
        have hne_η : η₁ ≠ η₂ := fun h ↦ hne (by rw [h])
        rcases hne_η.lt_or_gt with hlt | hgt
        · exact Finset.disjoint_iff_inter_eq_empty.mp ((hG_spec η₂).2 η₁ hlt).symm
        · exact Finset.disjoint_iff_inter_eq_empty.mp ((hG_spec η₁).2 η₂ hgt)

private lemma exists_cofinal_strictMono_Iio (ζ : Idx) (hζ : Order.IsSuccLimit ζ) :
    ∃ ξ : ℕ → Idx, StrictMono ξ ∧ (∀ k : ℕ, ξ k < ζ) ∧ ∀ η < ζ, ∃ k : ℕ, η ≤ ξ k := by
  have : Nonempty (Set.Iio ζ) := hζ.nonempty_Iio.to_subtype
  have : Countable (Set.Iio ζ) := countable_Iio_idx ζ
  obtain ⟨eζ, heζ⟩ := exists_surjective_nat (Set.Iio ζ)
  have hsucc_lt : ∀ x : Idx, x < ζ → Order.succ x < ζ := by
    intro x hx
    have hcov : ¬ x ⋖ ζ := hζ.isSuccPrelimit x
    have hnot_max : ¬ IsMax x := not_isMax_of_lt hx
    have hle : Order.succ x ≤ ζ := Order.succ_le_of_lt hx
    refine lt_of_le_of_ne hle fun heq ↦ hcov ?_
    rw [← heq]
    exact Order.covBy_succ_of_not_isMax hnot_max
  let ξ : ℕ → Idx := Nat.rec (eζ 0).1 fun n x ↦ max (Order.succ x) (eζ (n + 1)).1
  have hξ_lt : ∀ k : ℕ, ξ k < ζ := by
    intro k
    induction k with
    | zero => exact (eζ 0).2
    | succ k ih => exact max_lt (hsucc_lt (ξ k) ih) (eζ (k + 1)).2
  have hξ_step : ∀ k : ℕ, ξ k < ξ (k + 1) := by
    intro k
    exact (Order.lt_succ_of_not_isMax (not_isMax_of_lt (hξ_lt k))).trans_le (le_max_left _ _)
  have hξ_ge : ∀ k : ℕ, (eζ k).1 ≤ ξ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨ξ, strictMono_nat_of_lt_succ hξ_step, hξ_lt, fun η hη ↦ ?_⟩
  obtain ⟨k, hk⟩ := heζ ⟨η, hη⟩
  exact ⟨k, (congrArg Subtype.val hk ▸ le_rfl : η ≤ (eζ k).1).trans (hξ_ge k)⟩

private lemma enumerate_union_tail (R : Finset Idx) (E : ℕ → Finset Idx)
    (hE_ne : ∀ k : ℕ, (E k).Nonempty)
    (hRE : ∀ r ∈ R, ∀ α ∈ E 0, r < α)
    (hEE : ∀ k : ℕ, ∀ α ∈ E k, ∀ β ∈ E (k + 1), α < β) :
    ∃ e : Seq, Set.range e = (R : Set Idx) ∪ ⋃ k : ℕ, (E k : Set Idx) := by
  let S : Set Idx := (R : Set Idx) ∪ ⋃ k : ℕ, (E k : Set Idx)
  have hE_sub : ∀ k : ℕ, (E k : Set Idx) ⊆ S := fun k _ hx ↦
    Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, hx⟩)
  have hE_min_gt : ∀ k : ℕ, ∀ x ∈ R, x < (E k).min' (hE_ne k) := by
    intro k x hxR
    induction k with
    | zero => exact hRE x hxR _ (Finset.min'_mem (E 0) (hE_ne 0))
    | succ k ih =>
      exact ih.trans (hEE k _ (Finset.min'_mem (E k) (hE_ne k)) _
        (Finset.min'_mem (E (k + 1)) (hE_ne (k + 1))))
  have hE_mono_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → ∀ α ∈ E k₁, ∀ β ∈ E k₂, α < β := by
    intro k₁ k₂ hlt
    induction hlt with
    | refl => exact hEE k₁
    | step _ ih =>
      intro α hα γ hγ
      obtain ⟨β, hβ⟩ := hE_ne _
      exact (ih α hα β hβ).trans (hEE _ β hβ γ hγ)
  have hS_ne : S.Nonempty := ⟨(E 0).min' (hE_ne 0), hE_sub 0 (Finset.min'_mem _ _)⟩
  have hS_noMax : ∀ x ∈ S, (S ∩ Set.Ioi x).Nonempty := by
    intro x hx
    rcases hx with hxR | hxE
    · exact ⟨(E 0).min' (hE_ne 0), hE_sub 0 (Finset.min'_mem _ _),
        hRE x hxR _ (Finset.min'_mem _ _)⟩
    · rw [Set.mem_iUnion] at hxE
      obtain ⟨k, hxk⟩ := hxE
      let β := (E (k + 1)).min' (hE_ne (k + 1))
      exact ⟨β, hE_sub (k + 1) (Finset.min'_mem _ _), hEE k x hxk β (Finset.min'_mem _ _)⟩
  let next : {x : Idx // x ∈ S} → {x : Idx // x ∈ S} := fun x ↦
    let ne := hS_noMax x.1 x.2
    ⟨wellFounded_lt.min (S ∩ Set.Ioi x.1) ne,
      (wellFounded_lt.min_mem (S ∩ Set.Ioi x.1) ne).1⟩
  have hnext_gt : ∀ x : {x : Idx // x ∈ S}, x.1 < (next x).1 := fun x ↦
    (wellFounded_lt.min_mem (S ∩ Set.Ioi x.1) (hS_noMax x.1 x.2)).2
  have hnext_min : ∀ x : {x : Idx // x ∈ S}, ∀ y ∈ S, x.1 < y → (next x).1 ≤ y :=
    fun x y hyS hxy ↦ le_of_not_gt (wellFounded_lt.not_lt_min (S ∩ Set.Ioi x.1) ⟨hyS, hxy⟩)
  let seqSub : ℕ → {x : Idx // x ∈ S} :=
    Nat.rec ⟨wellFounded_lt.min S hS_ne, wellFounded_lt.min_mem S hS_ne⟩ fun _ x ↦ next x
  have hseq_lt : ∀ n : ℕ, (seqSub n).1 < (seqSub (n + 1)).1 := fun n ↦ hnext_gt (seqSub n)
  let e : Seq := OrderEmbedding.ofStrictMono (fun n ↦ (seqSub n).1) (strictMono_nat_of_lt_succ hseq_lt)
  have he_mem : ∀ n : ℕ, e n ∈ S := fun n ↦ (seqSub n).2
  have hS_init_fin : ∀ x ∈ S, (S ∩ Set.Iio x).Finite := by
    intro x hx
    rcases hx with hxR | hxE
    · refine (Finset.finite_toSet R).subset ?_
      rintro y ⟨hyS, hyx⟩
      rcases hyS with hyR | hyE
      · exact hyR
      · rw [Set.mem_iUnion] at hyE
        obtain ⟨k, hyk⟩ := hyE
        exfalso
        exact (hyx.trans_le ((hE_min_gt k x hxR).le.trans (Finset.min'_le (E k) y hyk))).false
    · rw [Set.mem_iUnion] at hxE
      obtain ⟨k, hxk⟩ := hxE
      let B : Finset Idx := R ∪ (Finset.range (k + 1)).biUnion E
      refine (Finset.finite_toSet B).subset ?_
      rintro y ⟨hyS, hyx⟩
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
      rcases hyS with hyR | hyE
      · exact Or.inl hyR
      · rw [Set.mem_iUnion] at hyE
        obtain ⟨m, hym⟩ := hyE
        right
        refine ⟨m, Finset.mem_range.mpr ?_, hym⟩
        by_contra hle; push Not at hle
        exact (hyx.trans (hE_mono_lt (Nat.lt_of_succ_le hle) x hxk y hym)).false
  have he_surj : Set.range e = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩; exact he_mem n
    · intro x hx
      by_contra hnot
      have hsub_fin : ∃ n : ℕ, x ≤ e n := by
        by_contra hAll; push Not at hAll
        have hinf : (S ∩ Set.Iio x).Infinite :=
          Set.infinite_of_injective_forall_mem e.injective fun n ↦ ⟨he_mem n, hAll n⟩
        exact hinf (hS_init_fin x hx)
      let n := Nat.find hsub_fin
      have hn_le : x ≤ e n := Nat.find_spec hsub_fin
      have hx_lt : x < e n := lt_of_le_of_ne hn_le fun heq ↦ hnot ⟨n, heq.symm⟩
      cases hn0 : n with
      | zero =>
        rw [hn0] at hx_lt
        exact (wellFounded_lt.not_lt_min S hx) (by simpa [e, seqSub] using hx_lt)
      | succ m =>
        rw [hn0] at hx_lt
        have hm_lt : e m < x := by
          by_contra hm_ge; push Not at hm_ge
          exact Nat.find_min hsub_fin (by change m < n; omega) hm_ge
        exact ((hnext_min (seqSub m) x hx hm_lt).trans_lt hx_lt).false
  exact ⟨e, he_surj⟩

/-- **Lemma 10** (`lem:domains`). There is a partition `(L_n)` of `ω₁` such that for each `n` and each
uncountable family of finite subsets, some `S ∈ 𝒮` with `sup S ∈ L_n` contains infinitely many of them. -/
theorem lemma_domains :
    ∃ ℓ : Idx → ℕ, ∀ (n : ℕ) (ℱ : Set (Finset Idx)), ¬ ℱ.Countable →
      ∃ S : OmegaSet, ℓ (supOmegaSet S) = n ∧
        {F ∈ ℱ | (F : Set Idx) ⊆ S.1}.Infinite := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_stationary_partition
  refine ⟨ℓ, fun n ℱ hℱ_unc ↦ ?_⟩
  -- Pass to a single finite cardinality `d`.
  have hunion : ℱ = ⋃ d : ℕ, {F ∈ ℱ | F.card = d} := by
    ext F; simp
  have hex_d : ∃ d : ℕ, ¬ ({F ∈ ℱ | F.card = d}).Countable := by
    by_contra hAll; push Not at hAll
    exact hℱ_unc (hunion ▸ Set.countable_iUnion hAll)
  obtain ⟨d, hd_unc⟩ := hex_d
  let ℱ₀ : Set (Finset Idx) := {F ∈ ℱ | F.card = d}
  obtain ⟨R, 𝒢, h𝒢_sub, h𝒢_unc, hR_sub, h𝒢_pair⟩ :=
    delta_system d ℱ₀ hd_unc (fun F hF ↦ hF.2)
  -- Remove the root `R` to obtain an uncountable family `ℰ` of pairwise disjoint nonempty finite sets.
  have hR_lt : R.card < d := by
    have h𝒢_ne : 𝒢.Nonempty := Set.nonempty_iff_ne_empty.mpr fun heq ↦ h𝒢_unc (by simp [heq])
    obtain ⟨F₁, hF₁⟩ := h𝒢_ne
    have hex_ne : ∃ F₂ ∈ 𝒢, F₂ ≠ F₁ := by
      by_contra hAll; push Not at hAll
      exact h𝒢_unc ((Set.countable_singleton F₁).mono fun x hx ↦ Set.mem_singleton_iff.mpr (hAll x hx))
    obtain ⟨F₂, hF₂, hne⟩ := hex_ne
    have hssub : R ⊂ F₁ := by
      rw [← h𝒢_pair hF₁ hF₂ (Ne.symm hne)]
      exact Finset.inter_subset_left.ssubset_of_ne fun heq ↦ by
        have hsub12 : F₁ ⊆ F₂ := heq ▸ Finset.inter_subset_right
        have hc12 : F₁.card = F₂.card := (h𝒢_sub hF₁).2.trans (h𝒢_sub hF₂).2.symm
        exact hne.symm (Finset.eq_of_subset_of_card_le hsub12 hc12.ge)
    simpa [(h𝒢_sub hF₁).2] using Finset.card_lt_card hssub
  let ℰ : Set (Finset Idx) := (fun F : Finset Idx ↦ F \ R) '' 𝒢
  have hℰ_ne : ∀ E ∈ ℰ, E.Nonempty := by
    rintro _ ⟨F, hF, rfl⟩
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub
    have hle : F.card ≤ R.card := Finset.card_le_card hsub
    rw [(h𝒢_sub hF).2] at hle
    exact (hR_lt.trans_le hle).false
  have hℰ_unc : ¬ ℰ.Countable := by
    intro hc
    have hinj : Set.InjOn (fun F : Finset Idx ↦ F \ R) 𝒢 := by
      intro F₁ hF₁ F₂ hF₂ heq
      dsimp only at heq
      rw [← Finset.sdiff_union_of_subset (hR_sub F₁ hF₁),
        ← Finset.sdiff_union_of_subset (hR_sub F₂ hF₂), heq]
    have : Countable ℰ := hc.to_subtype
    have : Countable 𝒢 := Function.Injective.countable
      (f := fun x : 𝒢 ↦ (⟨x.1 \ R, x.1, x.2, rfl⟩ : ℰ))
      fun x y h ↦ Subtype.ext (hinj x.2 y.2 (Subtype.mk.inj h))
    exact h𝒢_unc this
  have hℰ_disj : ℰ.Pairwise Disjoint := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ hne
    have hneF : F₁ ≠ F₂ := fun h ↦ hne (by rw [h])
    rw [Finset.disjoint_left]
    intro α h1 h2
    rw [Finset.mem_sdiff] at h1 h2
    have hi : α ∈ F₁ ∩ F₂ := Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
    rw [h𝒢_pair hF₁ hF₂ hneF] at hi
    exact h1.2 hi
  -- For any `γ < ω₁`, there is a block `E ∈ ℰ` lying strictly above `γ`.
  have hℰ_above : ∀ γ : Idx, ∃ E ∈ ℰ, ∀ α ∈ E, γ < α := by
    intro γ
    let hit : Set (Finset Idx) := ⋃ α : Set.Iic γ, {E ∈ ℰ | α.1 ∈ E}
    have hhit_c : hit.Countable := by
      have : Countable (Set.Iic γ) := countable_Iic_idx γ
      refine Set.countable_iUnion fun α ↦ Set.Subsingleton.countable fun E₁ h₁ E₂ h₂ ↦ ?_
      by_contra hne
      exact Finset.disjoint_left.mp (hℰ_disj h₁.1 h₂.1 hne) h₁.2 h₂.2
    have hne_sdiff : (ℰ \ hit).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact hℰ_unc (hhit_c.mono hemp)
    obtain ⟨E, hE, hEn⟩ := hne_sdiff
    refine ⟨E, hE, fun α hα ↦ ?_⟩
    by_contra hle; push Not at hle
    exact hEn (Set.mem_iUnion.mpr ⟨⟨α, hle⟩, ⟨hE, hα⟩⟩)
  -- The union of `R` and successive nonempty finite blocks above `R` has order type `ω`.
  let BlockSeq (E : ℕ → Finset Idx) : Prop :=
    (∀ k : ℕ, E k ∈ ℰ) ∧
    (∀ r ∈ R, ∀ α ∈ E 0, r < α) ∧
    (∀ k : ℕ, ∀ α ∈ E k, ∀ β ∈ E (k + 1), α < β)
  have hblock_lub : ∀ {E : ℕ → Finset Idx}, BlockSeq E → ∀ θ : Idx,
      IsLUB (⋃ k : ℕ, (E k : Set Idx)) θ →
      ∃ S : OmegaSet, S.1 = (R : Set Idx) ∪ ⋃ k : ℕ, (E k : Set Idx) ∧ supOmegaSet S = θ := by
    intro E hE θ hθ
    obtain ⟨e, he⟩ := enumerate_union_tail R E (fun k ↦ hℰ_ne _ (hE.1 k)) hE.2.1 hE.2.2
    let S : OmegaSet := ⟨(R : Set Idx) ∪ ⋃ k : ℕ, (E k : Set Idx), e, he⟩
    have hS_lub : IsLUB S.1 θ := by
      refine ⟨fun x hx ↦ ?_, fun u hu ↦ hθ.2 fun x hx ↦ hu (Set.mem_union_right _ hx)⟩
      rcases hx with hxR | hxE
      · obtain ⟨α, hα⟩ := hℰ_ne (E 0) (hE.1 0)
        exact (hE.2.1 x hxR α hα).le.trans (hθ.1 (Set.mem_iUnion.mpr ⟨0, hα⟩))
      · exact hθ.1 hxE
    exact ⟨S, rfl, (isLUB_idxLub _).unique hS_lub⟩
  let C : Set Idx := {θ : Idx | ∃ E : ℕ → Finset Idx, BlockSeq E ∧ IsLUB (⋃ k : ℕ, (E k : Set Idx)) θ}
  have hblock_lt : ∀ {E : ℕ → Finset Idx}, BlockSeq E → ∀ {k₁ k₂ : ℕ}, k₁ < k₂ →
      ∀ α ∈ E k₁, ∀ β ∈ E k₂, α < β := by
    intro E hE k₁ k₂ hlt
    induction hlt with
    | refl => exact hE.2.2 k₁
    | step _ ih =>
      intro α hα γ hγ
      obtain ⟨β, hβ⟩ := hℰ_ne _ (hE.1 _)
      exact (ih α hα β hβ).trans (hE.2.2 _ β hβ γ hγ)
  -- Verify `C` is a club in `ω₁`.
  have hC_club : IsClub C := by
    refine ⟨fun t ht ht_ne _ θ hθ ↦ ?_, fun β ↦ ?_⟩
    · -- Closedness. Either `θ ∈ t`, or some strictly increasing sequence in `t` has supremum `θ`.
      by_cases hmem : θ ∈ t
      · exact ht hmem
      · have hθ_lim : Order.IsSuccLimit θ := by
          obtain ⟨x₀, hx₀⟩ := ht_ne
          refine ⟨not_isMin_of_lt (lt_of_le_of_ne (hθ.1 hx₀) (fun h ↦ hmem (h ▸ hx₀))), fun b hb ↦ ?_⟩
          have hex : ∃ x ∈ t, b < x := by
            by_contra hAll; push Not at hAll
            exact (hθ.2 hAll).not_gt hb.lt
          obtain ⟨x, hx, hbx⟩ := hex
          exact hb.2 hbx (lt_of_le_of_ne (hθ.1 hx) fun h ↦ hmem (h ▸ hx))
        obtain ⟨ξ, _, hξ_lt, hξ_cof⟩ := exists_cofinal_strictMono_Iio θ hθ_lim
        have hpick_t : ∀ (γ : Idx), γ < θ → ∃ x ∈ t, γ < x ∧ x < θ := fun γ hγ ↦ by
          have hex : ∃ x ∈ t, γ < x := by
            by_contra hAll; push Not at hAll
            exact (hθ.2 hAll).not_gt hγ
          obtain ⟨x, hx, hγx⟩ := hex
          exact ⟨x, hx, hγx, lt_of_le_of_ne (hθ.1 hx) fun h ↦ hmem (h ▸ hx)⟩
        let θsub : ℕ → {x : Idx // x ∈ t ∧ x < θ} :=
          Nat.rec
            (let h := hpick_t (ξ 0) (hξ_lt 0); ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩)
            fun k prev ↦
              let h := hpick_t (max prev.1 (ξ (k + 1))) (max_lt prev.2.2 (hξ_lt (k + 1)))
              ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
        have hθ_mem : ∀ k : ℕ, (θsub k).1 ∈ t := fun k ↦ (θsub k).2.1
        have hθ_lt : ∀ k : ℕ, (θsub k).1 < θ := fun k ↦ (θsub k).2.2
        have hθ_step : ∀ k : ℕ, (θsub k).1 < (θsub (k + 1)).1 := fun k ↦ by
          have hspec := (hpick_t (max (θsub k).1 (ξ (k + 1)))
            (max_lt (θsub k).2.2 (hξ_lt (k + 1)))).choose_spec
          exact (le_max_left _ _).trans_lt hspec.2.1
        have hξ_lt_θ : ∀ k : ℕ, ξ k < (θsub k).1 := fun k ↦ by
          cases k with
          | zero => exact (hpick_t (ξ 0) (hξ_lt 0)).choose_spec.2.1
          | succ k =>
            have hspec := (hpick_t (max (θsub k).1 (ξ (k + 1)))
              (max_lt (θsub k).2.2 (hξ_lt (k + 1)))).choose_spec
            exact (le_max_right _ _).trans_lt hspec.2.1
        have hθ_cof : ∀ η : Idx, η < θ → ∃ k : ℕ, η < (θsub k).1 := fun η hη ↦ by
          obtain ⟨k, hk⟩ := hξ_cof η hη
          exact ⟨k, hk.trans_lt (hξ_lt_θ k)⟩
        have hchoose_blk : ∀ k : ℕ, ∃ S : Finset Idx, S ∈ ℰ ∧
            (∀ α ∈ S, (θsub k).1 < α) ∧ (∀ α ∈ S, α < (θsub (k + 1)).1) := fun k ↦ by
          obtain ⟨Sseq, hSseq, hSseq_lub⟩ := ht (hθ_mem (k + 1))
          have hex : ∃ x ∈ ⋃ m : ℕ, (Sseq m : Set Idx), (θsub k).1 < x := by
            by_contra hAll; push Not at hAll
            exact (hSseq_lub.2 hAll).not_gt (hθ_step k)
          obtain ⟨x, hxU, hθx⟩ := hex
          obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
          refine ⟨Sseq (m + 1), hSseq.1 (m + 1), ?_, ?_⟩
          · intro α hα
            exact hθx.trans (hSseq.2.2 m x hxm α hα)
          · intro α hα
            obtain ⟨β, hβ⟩ := hℰ_ne (Sseq (m + 2)) (hSseq.1 (m + 2))
            exact (hSseq.2.2 (m + 1) α hα β hβ).trans_le
              (hSseq_lub.1 (Set.mem_iUnion.mpr ⟨m + 2, hβ⟩))
        have hR_lt_θ0 : ∀ r ∈ R, r < (θsub 0).1 := by
          intro r hr
          obtain ⟨Sseq0, hSseq0, hSseq0_lub⟩ := ht (hθ_mem 0)
          obtain ⟨α, hα⟩ := hℰ_ne (Sseq0 0) (hSseq0.1 0)
          exact (hSseq0.2.1 r hr α hα).trans_le
            (hSseq0_lub.1 (Set.mem_iUnion.mpr ⟨0, hα⟩))
        let E : ℕ → Finset Idx := fun k ↦ (hchoose_blk k).choose
        have hE_spec : ∀ k : ℕ, E k ∈ ℰ ∧
            (∀ α ∈ E k, (θsub k).1 < α) ∧ (∀ α ∈ E k, α < (θsub (k + 1)).1) :=
          fun k ↦ (hchoose_blk k).choose_spec
        refine ⟨E, ⟨fun k ↦ (hE_spec k).1, ?_, ?_⟩, ?_, ?_⟩
        · intro r hr α hα
          exact (hR_lt_θ0 r hr).trans ((hE_spec 0).2.1 α hα)
        · intro k α hα β hβ
          exact ((hE_spec k).2.2 α hα).trans ((hE_spec (k + 1)).2.1 β hβ)
        · intro α hα
          obtain ⟨k, hαk⟩ := Set.mem_iUnion.mp hα
          exact ((hE_spec k).2.2 α hαk).le.trans (hθ_lt (k + 1)).le
        · intro u hu
          by_contra hnot; push Not at hnot
          obtain ⟨k, hk⟩ := hθ_cof u hnot
          obtain ⟨α, hα⟩ := hℰ_ne (E k) (hE_spec k).1
          exact (hk.trans ((hE_spec k).2.1 α hα)).not_ge
            (hu (Set.mem_iUnion.mpr ⟨k, hα⟩))
    · -- Unboundedness. Choose `E₀` above `R ∪ {β}` and `E_{k+1}` above `E_k` recursively.
      have hmaxR : ∃ γ : Idx, β < γ ∧ ∀ r ∈ R, r < γ := by
        obtain ⟨γ, hγ⟩ := exists_gt_of_countable ((Finset.countable_toSet R).insert β)
        exact ⟨γ, hγ β (Set.mem_insert _ _), fun r hr ↦ hγ r (Set.mem_insert_of_mem _ hr)⟩
      obtain ⟨γ₀, hβγ₀, hRγ₀⟩ := hmaxR
      let Esub : ℕ → {S : Finset Idx // S ∈ ℰ} :=
        Nat.rec
          ⟨(hℰ_above γ₀).choose, (hℰ_above γ₀).choose_spec.1⟩
          fun _ prev ↦
            let h := hℰ_above (prev.1.max' (hℰ_ne prev.1 prev.2))
            ⟨h.choose, h.choose_spec.1⟩
      let E : ℕ → Finset Idx := fun k ↦ (Esub k).1
      have hE_mem : ∀ k : ℕ, E k ∈ ℰ := fun k ↦ (Esub k).2
      have hE_block : BlockSeq E := by
        refine ⟨hE_mem, ?_, ?_⟩
        · intro r hr α hα
          exact (hRγ₀ r hr).trans ((hℰ_above γ₀).choose_spec.2 α hα)
        · intro k α hα γ hγ
          have hspec := (hℰ_above ((Esub k).1.max' (hℰ_ne (Esub k).1 (Esub k).2))).choose_spec
          exact (Finset.le_max' (Esub k).1 α hα).trans_lt (hspec.2 γ hγ)
      have hU_count : (⋃ k : ℕ, (E k : Set Idx)).Countable :=
        Set.countable_iUnion fun k ↦ Finset.countable_toSet (E k)
      have hU_bdd : BddAbove (⋃ k : ℕ, (E k : Set Idx)) := bddAbove_of_countable hU_count
      refine ⟨idxLub _ hU_bdd, ⟨E, hE_block, isLUB_idxLub hU_bdd⟩, ?_⟩
      obtain ⟨α₀, hα₀⟩ := hℰ_ne (E 0) (hE_mem 0)
      exact (hβγ₀.trans ((hℰ_above γ₀).choose_spec.2 α₀ hα₀)).le.trans
        (le_idxLub hU_bdd (Set.mem_iUnion.mpr ⟨0, hα₀⟩))
  obtain ⟨θ, hθℓ, hθC⟩ := hℓ n hC_club
  obtain ⟨E, hE, hE_lub⟩ := hθC
  obtain ⟨S, hS_eq, hS_sup⟩ := hblock_lub hE θ hE_lub
  refine ⟨S, by rw [hS_sup, hθℓ], ?_⟩
  have hmem_F : ∀ k : ℕ, R ∪ E k ∈ {F ∈ ℱ | (F : Set Idx) ⊆ S.1} := by
    intro k
    obtain ⟨F, hF𝒢, hFE⟩ := hE.1 k
    have hEq : R ∪ E k = F := by
      rw [← hFE, Finset.union_comm, Finset.sdiff_union_of_subset (hR_sub F hF𝒢)]
    refine ⟨hEq ▸ (h𝒢_sub hF𝒢).1, ?_⟩
    intro α hα
    rw [hS_eq]
    rcases Finset.mem_union.mp hα with hR | hEk
    · exact Set.mem_union_left _ hR
    · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, hEk⟩)
  have hinj_E : Function.Injective fun k : ℕ ↦ R ∪ E k := by
    intro k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      dsimp only at heq
      obtain ⟨α, hα⟩ := hℰ_ne (E k₁) (hE.1 k₁)
      have hα_in : α ∈ R ∪ E k₂ := heq ▸ Finset.mem_union_right _ hα
      rcases Finset.mem_union.mp hα_in with hR | hEk₂
      · obtain ⟨F, _, hFE⟩ := hE.1 k₁
        rw [← hFE] at hα
        exact (Finset.mem_sdiff.mp hα).2 hR
      · exact (hblock_lt hE hlt α hα α hEk₂).false
    · rfl
    · exfalso
      dsimp only at heq
      obtain ⟨α, hα⟩ := hℰ_ne (E k₂) (hE.1 k₂)
      have hα_in : α ∈ R ∪ E k₁ := heq.symm ▸ Finset.mem_union_right _ hα
      rcases Finset.mem_union.mp hα_in with hR | hEk₁
      · obtain ⟨F, _, hFE⟩ := hE.1 k₂
        rw [← hFE] at hα
        exact (Finset.mem_sdiff.mp hα).2 hR
      · exact (hblock_lt hE hgt α hα α hEk₁).false
  exact Set.infinite_of_injective_forall_mem hinj_E hmem_F

/-- The labeling in (6.1) (`eq:labeling`) is `g_S = f_n|_S` when `sup S ∈ L_n`. -/
noncomputable def mkLabeling (ℓ : Idx → ℕ) (f : ℕ → Idx → Fin 3) (S : OmegaSet) (α : S.1) :
    Fin 3 :=
  f (ℓ (supOmegaSet S)) α.1

/-- The labelings defined in (6.1) satisfy (C1). For `S, T ∈ 𝒮`, the maps `g_S` and `g_T` differ
at only finitely many indices in `S ∩ T`. -/
theorem mkLabeling_finite_diff (ℓ : Idx → ℕ) (f : ℕ → Idx → Fin 3) (S T : OmegaSet) :
    {α : Idx | ∃ (hS : α ∈ S.1) (hT : α ∈ T.1),
      mkLabeling ℓ f S ⟨α, hS⟩ ≠ mkLabeling ℓ f T ⟨α, hT⟩}.Finite := by
  by_cases heq : supOmegaSet S = supOmegaSet T
  · refine Set.finite_empty.subset ?_
    rintro α ⟨hS, hT, hne⟩
    exact hne (by dsimp [mkLabeling]; rw [heq])
  · refine (finite_inter_of_supOmegaSet_ne heq).subset ?_
    rintro α ⟨hS, hT, _⟩
    exact ⟨hS, hT⟩

end ExtensionsAndDomains

end FacPrim
