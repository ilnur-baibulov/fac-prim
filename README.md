# The kernel of a factor representation need not be primitive

We construct a nonseparable unital AF-algebra with a faithful tracial state. The associated GNS representation is faithful and generates a type $\mathrm{II}_1$ factor, whereas every irreducible representation of the algebra has nonzero kernel.

This repository contains a Lean 4 formalization of [arXiv:2612.32451](https://arxiv.org/abs/2612.32451).

Dixmier proved that every closed prime ideal of a separable C<sup>∗</sup>-algebra is primitive (_Sur les C<sup>∗</sup>-algèbres_, 1960, Corollary 1) and later asked whether the separability assumption could be omitted (_C<sup>∗</sup>-Algebras_, 1977, §3.9.1(c)). Weaver gave a counterexample in _A prime C<sup>∗</sup>-algebra that is not primitive_ (2003). Weaver’s algebra admits no faithful factor representation (p. 361, note added in proof). It remained unknown whether the kernel of every nonzero factor representation is primitive.

## Formal statements

The proofs of Theorem 1, Corollary 1 and the assertion in the abstract use the same algebra, `FacPrim.A₀`. Corollary 1 shows that this algebra is prime and admits a faithful cyclic representation, although it is not primitive.

The irreducible representations need not be unital. Their Hilbert spaces may belong to any Lean universe `v`.

| Paper | Statement | Proof | Declaration |
|---|---|---|---|
| Theorem 1 | [Challenge.lean](Challenge.lean#L19) | [Solution.lean](Solution.lean#L20) | [FacPrim/Main.lean](FacPrim/Main.lean#L95) |
| Corollary 1 | [Challenge.lean](Challenge.lean#L49) | [Solution.lean](Solution.lean#L50) | [FacPrim/Main.lean](FacPrim/Main.lean#L124) |
| Abstract | [Challenge.lean](Challenge.lean#L80) | [Solution.lean](Solution.lean#L110) | [FacPrim/Main.lean](FacPrim/Main.lean#L163) |

## How to check the proof yourself

The project uses the Lean 4.36.0 `module` system and Mathlib v4.36.0. With `elan` installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The three `declaration uses 'sorry'` warnings in `Challenge.lean` are expected. This file states the results without proofs. `Solution.lean` proves the same statements using the results in `FacPrim/Main.lean`.

During the build, `FacPrim/Audit.lean` checks that the three results and the remark in §2 depend only on `propext`, `Classical.choice` and `Quot.sound`. The last command prints the definitions, the statements and the following list of axioms for each proof.

```text
'FacPrim.exists_unital_af_factor_not_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'FacPrim.exists_prime_unital_af_not_primitive_faithful_cyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FacPrim.exists_nonseparable_af_tracial_gns_typeII1_not_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FacPrim.remark_D_not_subset_B' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To inspect Theorem 1 separately, put the following lines in a Lean file in the project directory.

```lean
import FacPrim

example := FacPrim.exists_unital_af_factor_not_primitive.{0}
#print axioms FacPrim.exists_unital_af_factor_not_primitive
```

[comparator.json](comparator.json) lists the statements to compare and the permitted axioms. [formalization.yaml](formalization.yaml) records the scope of the formalization and the tools used.

## Reading the Lean statements

| Mathematics | Lean / Mathlib |
|---|---|
| Nontrivial complex Hilbert space $K_0$ | `(K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀)` with `Nontrivial K₀` |
| Unital C<sup>∗</sup>-algebra $A_0 \subseteq \mathcal{B}(K_0)$ | `(A₀ : StarSubalgebra ℂ (K₀ →L[ℂ] K₀))` with `IsClosed (A₀ : Set (K₀ →L[ℂ] K₀))` |
| Nonseparable C<sup>∗</sup>-algebra | `¬ TopologicalSpace.SeparableSpace A₀` |
| Unital AF-algebra (closure of a directed union of finite-dimensional C<sup>∗</sup>-subalgebras) | `∃ ℱ : Set (StarSubalgebra ℂ A₀), ℱ.Nonempty ∧ (∀ F ∈ ℱ, Module.Finite ℂ F) ∧ DirectedOn (· ≤ ·) ℱ ∧ closure (⋃ F ∈ ℱ, (F : Set A₀)) = Set.univ` |
| Factor representation (the center of $A_0''$ consists of scalar operators) | `∀ z : K₀ →L[ℂ] K₀, z ∈ Set.centralizer (Set.centralizer (A₀ : Set (K₀ →L[ℂ] K₀))) → z ∈ Set.centralizer (A₀ : Set (K₀ →L[ℂ] K₀)) → ∃ c : ℂ, z = c • (1 : K₀ →L[ℂ] K₀)` |
| Faithful representation on a Hilbert space $K$ in universe `v` | `π : A₀ →⋆ₐ[ℂ] (K →L[ℂ] K)` or `π : A₀ →⋆ₙₐ[ℂ] (K →L[ℂ] K)` with `Function.Injective π` |
| Topologically irreducible representation | `Nontrivial K ∧ ∀ L : Submodule ℂ K, IsClosed (L : Set K) → (∀ a : A₀, ∀ x ∈ L, π a x ∈ L) → L = ⊥ ∨ L = ⊤` (`FacPrim.IsIrreducible`, `FacPrim.IsIrreducibleNonunital`) |
| Prime algebra (two-sided ideals) | `∀ I₁ I₂ : TwoSidedIdeal A₀, (∀ x ∈ I₁, ∀ y ∈ I₂, x * y = 0) → I₁ = ⊥ ∨ I₂ = ⊥` |
| Prime algebra (elements) | `∀ a b : A₀, (∀ c : A₀, a * c * b = 0) → a = 0 ∨ b = 0` |
| Cyclic unit vector $\Omega_0$ for $A_0 \hookrightarrow \mathcal{B}(K_0)$ | `∃ Ω₀ : K₀, ‖Ω₀‖ = 1 ∧ (Submodule.span ℂ (Set.range fun a : A₀ ↦ A₀.subtype a Ω₀)).topologicalClosure = ⊤` |
| State $\varphi$ | `φ : A₀ →L[ℂ] ℂ` is positive and satisfies `φ 1 = 1` (`FacPrim.IsState φ`) |
| Traciality | `∀ a b : A₀, φ (a * b) = φ (b * a)` |
| Faithfulness of $\varphi$ | `∀ a : A₀, φ (star a * a) = 0 → a = 0` |
| GNS triple $(K_\varphi, \pi_\varphi, \Omega_\varphi)$ | Given `hφ : FacPrim.IsState φ`, the triple is `(FacPrim.GNS hφ, FacPrim.gnsRep hφ, FacPrim.gnsVec hφ)`. The cyclic unit vector `Ωφ` satisfies `φ a = ⟪Ωφ, πφ a Ωφ⟫_ℂ`. |
| Von Neumann factor $N = \pi_\varphi(A_0)''$ of type $\mathrm{II}_1$ | `N'' = N`, `N ∩ N' = ℂ ∙ 1` and `¬ Module.Finite ℂ (Submodule.span ℂ N)`. The state `τN x = ⟪Ωφ, x Ωφ⟫_ℂ` is normal because it is a vector state. The proof shows that it is tracial and faithful on `N`. |

## Correspondence with the paper

The [proof guide](docs/Proof.md) describes the formalization section by section and includes a diagram of the dependencies between files.

| Manuscript item | Lean file and declaration |
|---|---|
| Abstract | [FacPrim/Main.lean](FacPrim/Main.lean#L163) (`exists_nonseparable_af_tracial_gns_typeII1_not_primitive`) |
| Theorem 1 | [FacPrim/Main.lean](FacPrim/Main.lean#L95) (`exists_unital_af_factor_not_primitive`) |
| Corollary 1 | [FacPrim/Main.lean](FacPrim/Main.lean#L124) (`exists_prime_unital_af_not_primitive_faithful_cyclic`) |
| §2 Pauli algebra $B$, factor $M = B''$, trace $\tau$ | [FacPrim/Pauli.lean](FacPrim/Pauli.lean#L795) (`B`), [L983](FacPrim/Pauli.lean#L983) (`M`), [L1017](FacPrim/Pauli.lean#L1017) (`τ`), [L1092](FacPrim/Pauli.lean#L1092) (`M_isFactor`) |
| §2 Lemma 1 | [FacPrim/Algebra.lean](FacPrim/Algebra.lean#L262) (`lemma_factor`), [FacPrim/GNS.lean](FacPrim/GNS.lean#L590) (`gns_typeII1_of_between`) |
| §2 Remark ($D_S \not\subseteq B$) | [FacPrim/Algebra.lean](FacPrim/Algebra.lean#L287) (`remark_D_not_subset_B`), [FacPrim/Pauli.lean](FacPrim/Pauli.lean#L1874) (`exists_dyadic_trace_of_proj_B`) |
| §3 Condition `(C1)` | [FacPrim/AF.lean](FacPrim/AF.lean#L16) (`CondC1`) |
| §3 Lemma 2 | [FacPrim/AF.lean](FacPrim/AF.lean#L337) (`lemma_split`) |
| §3 Lemma 3 | [FacPrim/AF.lean](FacPrim/AF.lean#L472) (`lemma_af`) |
| §4 Lemma 4 | [FacPrim/Restriction.lean](FacPrim/Restriction.lean#L206) (`lemma_decomposition`) |
| §4 Lemma 5 | [FacPrim/Restriction.lean](FacPrim/Restriction.lean#L355) (`lemma_normal_orthog_proj`), [L582](FacPrim/Restriction.lean#L582) (`lemma_normal`) |
| §4 Lemma 6 | [FacPrim/Restriction.lean](FacPrim/Restriction.lean#L702) (`lemma_restriction`) |
| §5 Condition `(C2)` | [FacPrim/Irreducible.lean](FacPrim/Irreducible.lean#L16) (`CondC2`) |
| §5 Lemma 7 | [FacPrim/Irreducible.lean](FacPrim/Irreducible.lean#L144) (`lemma_support`) |
| §5 Lemma 8 | [FacPrim/Irreducible.lean](FacPrim/Irreducible.lean#L192) (`lemma_no_irred`), [L389](FacPrim/Irreducible.lean#L389) (`lemma_no_irred_nonunital`) |
| §6 Lemma 9 | [FacPrim/Combinatorics.lean](FacPrim/Combinatorics.lean#L75) (`lemma_extensions`) |
| §6 Lemma 10 | [FacPrim/Combinatorics.lean](FacPrim/Combinatorics.lean#L382) (`lemma_domains`) |
| §6 Canonical labelings $g_S$, `(C1)`, `(C2)` | [FacPrim/Main.lean](FacPrim/Main.lean#L32) (`canonicalLabeling`), [L36](FacPrim/Main.lean#L36) (`condC1_canonicalLabeling`), [L40](FacPrim/Main.lean#L40) (`condC2_canonicalLabeling`) |

## Differences between the proofs

**The Hilbert space.** The paper starts with the GNS space of the product trace $\tau$ on the tensor product $B$. Lean starts with $\ell^2(\mathcal P)$, where $\mathcal P$ indexes the Pauli words. If $\Omega$ is the cyclic vector, the unitary between the two spaces sends $w_p\Omega$ to the basis vector $\delta_p$ for each Pauli word $w_p$. For every intermediate C<sup>∗</sup>-algebra $B \subseteq A \subseteq B''$, the [formal proof](FacPrim/GNS.lean#L590) shows that the GNS representation of $\tau|_A$ is unitarily equivalent to the inclusion of $A$ in $B''$.

**The stationary sets.** In the proof of Lemma 10 the paper uses Solovay’s theorem to partition $\omega_1$ into countably many stationary sets. The [Lean proof](FacPrim/Combinatorics.lean#L18) constructs such a partition directly using an Ulam matrix.

## Authorship and AI disclosure

OpenAI’s GPT-6.3 Astra produced the proof in ZFC. Ilnur Baibulov reorganized the argument and prepared the manuscript. Google Gemini wrote the Lean proofs. OpenAI Codex assisted with checking the statements, verifying the proofs and preparing the documentation.

**License.** [Apache 2.0](LICENSE).
