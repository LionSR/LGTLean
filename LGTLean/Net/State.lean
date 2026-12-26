/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# States and ground states of a C*-algebra

A state of a C*-algebra is a positive linear functional `ω` with `ω(1) = 1` (`ManyBody.IsState`).
Let `τ_t` be a one-parameter group of automorphisms. The state is a ground state for `τ`
(`ManyBody.IsGroundState`) if it is invariant, `t ↦ ω(A τ_t(B))` is continuous, and

`∫ f(t) ω(A* τ_t(A)) dt = 0`

for every element `A` and every integrable `f` with `∫ f(t) e^{i t a} dt = 0` for all `a ≥ 0`. In
the representation of the state the first two conditions give a continuous unitary group
`e^{i t H_ω}` with `H_ω Ω = 0`, `ω(A* τ_t(A)) = ⟨A Ω, e^{i t H_ω} A Ω⟩`, and the third one says that
the spectrum of `H_ω` lies in `[0, ∞)`. This representation is not constructed here.

A gap `m` above the state, that is, no spectrum of `H_ω` in `(0, m)` and a one-dimensional kernel,
is stated in the same way (`ManyBody.HasGap`).

The file also contains the vector states of an algebra of operators on a Hilbert space and the
argument by which a sequence of functionals has a convergent subsequence: if every element is
approximated, uniformly along the sequence, by elements of the span of a countable set, then along a
subsequence the functionals converge on every element
(`ManyBody.exists_strictMono_forall_exists_tendsto`).

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.IsState` — the states of a C*-algebra.
* `ManyBody.IsGroundState` — **the ground states of a one-parameter group**.
* `ManyBody.HasGap` — **a gap above an invariant state**.
* `ManyBody.vectorState` — the functional `A ↦ ⟨ψ, A ψ⟩`.

## Main results

* `ManyBody.IsState.of_tendsto` — a pointwise limit of states is a state.
* `ManyBody.exists_strictMono_forall_exists_tendsto` — **the diagonal sequence**.
* `ManyBody.norm_vectorFunctional_sub_compress_le` — a vector state and its compression.
-/

open Filter Topology MeasureTheory
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### States -/

section State

variable {𝒬 : Type*} [NormedRing 𝒬] [NormedAlgebra ℂ 𝒬] [StarRing 𝒬]

/-- **A state**: a positive linear functional with `ω(1) = 1`. The inequality between complex
numbers says that `ω(A* A)` is real and nonnegative. -/
structure IsState (ω : 𝒬 →L[ℂ] ℂ) : Prop where
  map_one : ω 1 = 1
  nonneg : ∀ A, 0 ≤ ω (star A * A)

/-- **A ground state** of a one-parameter group `τ` of automorphisms: an invariant state for which
the functions `t ↦ ω(A τ_t(B))` are continuous and `∫ f(t) ω(A* τ_t(A)) dt = 0` for every integrable
`f` with `∫ f(t) e^{i t a} dt = 0` for all `a ≥ 0`. The last condition says that the generator of
the group in the representation of the state is nonnegative.

This is the standard notion. The characterization of a ground state by O. Bratteli and D. W.
Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, Proposition 5.3.19, is, as quoted
in arXiv:2608.16588, `(4.1)`, that `ω(τ_h(A)* τ_h(A)) = 0`, `τ_h(A) = ∫ h(t) τ_t(A) dt`, for all
functions `h` whose Fourier transform is smooth with compact support in `(-∞, 0)`. For an invariant
state the left side is `∫ f(t) ω(A* τ_t(A)) dt` with `f(t) = ∫ conj h(s) h(s + t) ds`, and the
Fourier transform of `f` is the squared modulus of that of `h`. The proof of Theorem 3.9 of
arXiv:1512.06319 verifies the same condition in the representation of the state. -/
structure IsGroundState (τ : ℝ → 𝒬 → 𝒬) (ω : 𝒬 →L[ℂ] ℂ) : Prop extends IsState ω where
  invariant : ∀ t A, ω (τ t A) = ω A
  continuous : ∀ A B, Continuous fun t ↦ ω (A * τ t B)
  integral_eq_zero : ∀ (A : 𝒬) (f : ℝ → ℂ), Integrable f →
    (∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) →
      ∫ t, f t * ω (star A * τ t A) = 0

omit [StarRing 𝒬] in
/-- **A gap `m` above an invariant state** `ω` of a one-parameter group `τ` of automorphisms:

`|∫ f(t) (ω(A τ_t(B)) - ω(A) ω(B)) dt| ≤ ε ‖A‖ ‖B‖`

for every integrable `f` with `|∫ f(t) e^{i t a} dt| ≤ ε` for all `a ≥ m`. In the representation of
the state, in which `τ` is implemented by a group `e^{i t H}` with `H Ω = 0` for the vector `Ω` of
the state, `ω(A τ_t(B)) - ω(A) ω(B) = ⟨A* Ω, (e^{i t H} - |Ω⟩⟨Ω|) B Ω⟩`. The condition says that the
operator `∫ f(t) e^{i t H} dt` on the orthogonal complement of `Ω` has at most the norm
`sup_{a ≥ m} |∫ f(t) e^{i t a} dt|`, that is, that the spectrum of `H` there is contained in
`[m, ∞)`. In particular the integral vanishes if `∫ f(t) e^{i t a} dt = 0` for all `a ≥ m`, and for
`m > 0` the vector `Ω` is the only invariant vector, up to multiples. The formulation without the
representation is the library's own. -/
def HasGap (τ : ℝ → 𝒬 → 𝒬) (ω : 𝒬 →L[ℂ] ℂ) (m : ℝ) : Prop :=
  ∀ (A B : 𝒬) (f : ℝ → ℂ) (ε : ℝ), Integrable f →
    (∀ a : ℝ, m ≤ a → ‖∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)‖ ≤ ε) →
      ‖∫ t, f t * (ω (A * τ t B) - ω A * ω B)‖ ≤ ε * (‖A‖ * ‖B‖)

omit [StarRing 𝒬] in
/-- **The spectral form of the gap**: `∫ f(t) (ω(A τ_t(B)) - ω(A) ω(B)) dt = 0` if the Fourier
transform of `f` vanishes on `[m, ∞)`. -/
theorem HasGap.integral_eq_zero {τ : ℝ → 𝒬 → 𝒬} {ω : 𝒬 →L[ℂ] ℂ} {m : ℝ} (h : HasGap τ ω m)
    (A B : 𝒬) {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, m ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0) :
    ∫ t, f t * (ω (A * τ t B) - ω A * ω B) = 0 := by
  have h1 := h A B f 0 hf fun a ha ↦ by rw [hf0 a ha, norm_zero]
  rwa [zero_mul, norm_le_zero_iff] at h1

/-- A pointwise limit of states is a state. -/
theorem IsState.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → 𝒬 →L[ℂ] ℂ}
    (hρ : ∀ i, IsState (ρ i)) {ω : 𝒬 →L[ℂ] ℂ} (h : ∀ A, Tendsto (fun i ↦ ρ i A) l (𝓝 (ω A))) :
    IsState ω where
  map_one := tendsto_nhds_unique (h 1) (tendsto_const_nhds.congr fun i ↦ (hρ i).map_one.symm)
  nonneg A := ge_of_tendsto (h _) (Eventually.of_forall fun i ↦ (hρ i).nonneg A)

end State

/-! ### The diagonal sequence -/

/-- **The diagonal sequence.** Let `ρ_n` be a bounded sequence of functionals on a normed space and
`D` a countable set. There is a subsequence that converges on every `A` with the property: for every
`ε > 0` there is `B` in the span of `D` with `|ρ_n(A) - ρ_n(B)| ≤ ε` for all `n`. -/
theorem exists_strictMono_forall_exists_tendsto {𝓔 : Type*} [SeminormedAddCommGroup 𝓔]
    [NormedSpace ℂ 𝓔] {D : Set 𝓔} (hD : D.Countable) {ρ : ℕ → 𝓔 →L[ℂ] ℂ} {C : ℝ}
    (hρ : ∀ n, ‖ρ n‖ ≤ C) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ A, (∀ ε : ℝ, 0 < ε → ∃ B ∈ Submodule.span ℂ D, ∀ n, ‖ρ n A - ρ n B‖ ≤ ε) →
        ∃ a, Tendsto (fun n ↦ ρ (φ n) A) atTop (𝓝 a) := by
  have := hD.to_subtype
  -- a subsequence that converges on `D`
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ_pi fun B : D ↦
    isCompact_closedBall (0 : ℂ) (C * ‖(B : 𝓔)‖)).tendsto_subseq (x := fun n (B : D) ↦ ρ n B)
    fun n B _ ↦ by
      rw [mem_closedBall_zero_iff]
      exact ((ρ n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hρ n) (norm_nonneg _))
  refine ⟨φ, hφ, fun A hA ↦ ?_⟩
  -- it converges on the span
  have hspan : ∀ B ∈ Submodule.span ℂ D, ∃ b, Tendsto (fun n ↦ ρ (φ n) B) atTop (𝓝 b) := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem B hB => exact ⟨_, (tendsto_pi_nhds.1 ha) ⟨B, hB⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add B B' _ _ h h' =>
      obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro h h'
      exact ⟨b + b', by simpa using hb.add hb'⟩
    | smul z B _ h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨z * b, by simpa using hb.const_mul z⟩
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨B, hB, hAB⟩ := hA (ε / 4) (by positivity)
  obtain ⟨b, hb⟩ := hspan B hB
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hb.cauchySeq (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1 ⊢
  calc ‖ρ (φ n) A - ρ (φ N) A‖ = ‖(ρ (φ n) A - ρ (φ n) B) + (ρ (φ n) B - ρ (φ N) B) -
        (ρ (φ N) A - ρ (φ N) B)‖ := by
        congr 1
        ring
    _ ≤ ε / 4 + ε / 4 + ε / 4 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hAB _) h1.le)) (hAB _))
    _ < ε := by linarith

/-! ### Vector states -/

section Vector

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The functional `A ↦ ⟨ψ, A ψ⟩` on the bounded operators. -/
def vectorFunctional (ψ : 𝓗) : (𝓗 →L[ℂ] 𝓗) →L[ℂ] ℂ :=
  (innerSL ℂ ψ).comp (ContinuousLinearMap.apply ℂ 𝓗 ψ)

theorem vectorFunctional_apply (ψ : 𝓗) (A : 𝓗 →L[ℂ] 𝓗) : vectorFunctional ψ A = ⟪ψ, A ψ⟫_ℂ :=
  rfl

theorem norm_vectorFunctional_apply_le (ψ : 𝓗) (A : 𝓗 →L[ℂ] 𝓗) :
    ‖vectorFunctional ψ A‖ ≤ ‖A‖ * ‖ψ‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖ψ‖ * ‖A ψ‖ ≤ ‖ψ‖ * (‖A‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm ψ) (norm_nonneg _)
    _ = _ := by ring

theorem norm_vectorFunctional_le (ψ : 𝓗) : ‖vectorFunctional ψ‖ ≤ ‖ψ‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A ↦ by
    rw [mul_comm]
    exact norm_vectorFunctional_apply_le ψ A

/-- **The compression to a subspace that contains almost all of the state**: for a self-adjoint
contraction `P`, `|⟨ψ, A ψ⟩ - ⟨ψ, P A P ψ⟩| ≤ 2 ‖A‖ ‖ψ‖ ‖ψ - P ψ‖`. -/
theorem norm_vectorFunctional_sub_compress_le [CompleteSpace 𝓗] (ψ : 𝓗) (A : 𝓗 →L[ℂ] 𝓗)
    {P : 𝓗 →L[ℂ] 𝓗} (hP : IsSelfAdjoint P) (hP1 : ‖P ψ‖ ≤ ‖ψ‖) :
    ‖vectorFunctional ψ A - vectorFunctional ψ (P * A * P)‖ ≤
      2 * ‖A‖ * (‖ψ‖ * ‖ψ - P ψ‖) := by
  have h1 : vectorFunctional ψ (P * A * P) = ⟪P ψ, A (P ψ)⟫_ℂ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP) ψ (A (P ψ))).symm
  have h2 : vectorFunctional ψ A - ⟪P ψ, A (P ψ)⟫_ℂ =
      ⟪ψ - P ψ, A ψ⟫_ℂ + ⟪P ψ, A (ψ - P ψ)⟫_ℂ := by
    rw [vectorFunctional_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h1, h2]
  have h3 := (norm_inner_le_norm (𝕜 := ℂ) (ψ - P ψ) (A ψ)).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm ψ) (norm_nonneg _))
  have h4 := (norm_inner_le_norm (𝕜 := ℂ) (P ψ) (A (ψ - P ψ))).trans
    (mul_le_mul hP1 (A.le_opNorm (ψ - P ψ)) (norm_nonneg _) (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
  ring

variable [CompleteSpace 𝓗] (𝒬 : StarSubalgebra ℂ (𝓗 →L[ℂ] 𝓗))

/-- **The vector state** `A ↦ ⟨ψ, A ψ⟩` of an algebra `𝒬` of bounded operators. -/
def vectorState (ψ : 𝓗) : 𝒬 →L[ℂ] ℂ :=
  (vectorFunctional ψ).comp 𝒬.toSubalgebra.toSubmodule.subtypeL

theorem vectorState_apply (ψ : 𝓗) (A : 𝒬) :
    vectorState 𝒬 ψ A = ⟪ψ, (A : 𝓗 →L[ℂ] 𝓗) ψ⟫_ℂ :=
  rfl

/-- The functional of a normalized vector is a state. -/
theorem isState_vectorState {ψ : 𝓗} (hψ : ‖ψ‖ = 1) :
    IsState (vectorState 𝒬 ψ) where
  map_one := by
    change ⟪ψ, ψ⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  nonneg A := by
    change 0 ≤ ⟪ψ, ContinuousLinearMap.adjoint (A : 𝓗 →L[ℂ] 𝓗) ((A : 𝓗 →L[ℂ] 𝓗) ψ)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact (Complex.zero_le_real.2 (sq_nonneg ‖(A : 𝓗 →L[ℂ] 𝓗) ψ‖)).trans_eq
      (Complex.ofReal_pow _ _)

end Vector

end ManyBody
