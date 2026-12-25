/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Stators of arbitrary Hilbert spaces

The statements of `LGTLean.Reduction.Digital.Stator` for a system `A` and an ancilla `B` that are
arbitrary complex Hilbert spaces, as in the source. The joint space is the Hilbert tensor product
`A ⊗̂ B`, the completion of the algebraic tensor product, and operators are bounded. A stator is
the map `S = U |v⟩ : |ψ⟩ ↦ U (|ψ⟩ ⊗ |v⟩)` from `A` to `A ⊗̂ B` for a unitary `U` and a unit vector
`v`. It is an isometry; for a Hilbert basis `|i⟩` of `B` its Kraus operators `M_i` satisfy
`S |ψ⟩ = Σ_i M_i |ψ⟩ ⊗ |i⟩` and `Σ_i ⟨M_i φ, M_i ψ⟩ = ⟨φ, ψ⟩`, which is `Σ_i M_i† M_i = 1` in the
weak operator topology. If `Θ_B S = S Θ_A` then `e^{Θ_B} S = S e^{Θ_A}`, and undoing `U` returns
the ancilla to `|v⟩` and leaves the system evolved.

The finite-dimensional statements over an arbitrary commutative ring, for matrices, are those of
`LGTLean.Reduction.Digital.Stator`, and are what the lattice constructions use. Nothing here
mentions a gauge theory, and this module moves to QICLean with that one.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`, section
"Stators", lines 455–499. The relation `H' S = S H` with `H'` Hermitian (line 479) is used
without Hermiticity, which the identities do not need.

## Main definitions

* `LGT.Stator.Joint` — the Hilbert tensor product `A ⊗̂ B`.
* `LGT.Stator.attach` — `|ψ⟩ ↦ |ψ⟩ ⊗ |v⟩`.
* `LGT.Stator.onAncilla` — the algebra homomorphism `Θ ↦ 1 ⊗ Θ`.
* `LGT.Stator.stator` — the stator `S = U |v⟩`.
* `LGT.Stator.kraus` — its Kraus operators `(1 ⊗ ⟨w|) S`.

## Main results

* `LGT.Stator.norm_stator_apply` — a stator is an isometry (lines 464–466).
* `LGT.Stator.hasSum_attach_kraus`, `LGT.Stator.hasSum_inner_kraus` — the Kraus expansion and
  its normalization (lines 460–465).
* `LGT.Stator.exp_onAncilla_comp` — `e^{Θ_B} S = S e^{Θ_A}` (lines 479–486).
* `LGT.Stator.digital_evolution` — `U† e^{cΘ_B} U |ψ⟩|v⟩ = (e^{cΘ_A} |ψ⟩) ⊗ |v⟩` (lines 494–499).
-/

open scoped TensorProduct InnerProductSpace
open UniformSpace (Completion)

noncomputable section

namespace LGT

namespace Stator

variable (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B]
  [InnerProductSpace ℂ B]

/-- **The Hilbert tensor product** `A ⊗̂ B` of the system and the ancilla. -/
abbrev Joint : Type _ :=
  Completion (A ⊗[ℂ] B)

variable {A B}

variable (A) in
/-- Attaching an ancilla in the state `v`: `|ψ⟩ ↦ |ψ⟩ ⊗ |v⟩`. -/
def attach (v : B) : A →L[ℂ] Joint A B :=
  Completion.toComplL ∘L (TensorProduct.mkL ℂ A B).flip v

theorem attach_apply (v : B) (ψ : A) : attach A v ψ = ((ψ ⊗ₜ[ℂ] v : A ⊗[ℂ] B) : Joint A B) :=
  rfl

/-- `⟨φ ⊗ v, ψ ⊗ w⟩ = ⟨φ, ψ⟩ ⟨v, w⟩`. -/
theorem inner_attach (v w : B) (φ ψ : A) :
    ⟪attach A v φ, attach A w ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ * ⟪v, w⟫_ℂ := by
  rw [attach_apply, attach_apply, Completion.inner_coe, TensorProduct.inner_tmul]

theorem norm_attach (v : B) (ψ : A) : ‖attach A v ψ‖ = ‖ψ‖ * ‖v‖ := by
  rw [attach_apply, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Bounded operators on `A ⊗̂ B` that agree on the product vectors are equal. -/
theorem ext_attach {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {X Y : Joint A B →L[ℂ] F}
    (h : ∀ v ψ, X (attach A v ψ) = Y (attach A v ψ)) : X = Y := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq X.continuous Y.continuous
  | ih x =>
    induction x using TensorProduct.inductionOn with
    | tmul ψ v => exact h v ψ
    | add x y hx hy => rw [Completion.coe_add, map_add, map_add, hx, hy]

variable (A) in
/-- **The operators of the ancilla on the joint space**, `Θ ↦ 1 ⊗ Θ`. -/
def onAncilla : (B →L[ℂ] B) →ₐ[ℂ] (Joint A B →L[ℂ] Joint A B) :=
  AlgHom.ofLinearMap
    { toFun := fun T ↦ (T.lTensor A).completion
      map_add' := fun T T' ↦ ext_attach fun v ψ ↦ by
        simp [attach_apply, Completion.coe_add]
      map_smul' := fun c T ↦ ext_attach fun v ψ ↦ by
        simp [attach_apply, Completion.coe_smul] }
    (ext_attach fun v ψ ↦ by simp [attach_apply])
    (fun T T' ↦ ext_attach fun v ψ ↦ by simp [attach_apply])

@[simp]
theorem onAncilla_attach (T : B →L[ℂ] B) (v : B) (ψ : A) :
    onAncilla A T (attach A v ψ) = attach A (T v) ψ :=
  ContinuousLinearMap.completion_apply_coe _ _

variable (A) in
theorem norm_onAncilla_le (T : B →L[ℂ] B) : ‖onAncilla A T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    change ‖(T.lTensor A).completion x‖ ≤ _
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact ((T.lTensor A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_lTensor_le _ T) (norm_nonneg x))

variable (A B) in
theorem continuous_onAncilla : Continuous (onAncilla A : (B →L[ℂ] B) → _) :=
  AddMonoidHomClass.continuous_of_bound (onAncilla A) 1 fun T ↦ by
    simpa using norm_onAncilla_le A T

/-- **The stator** `S = U |v⟩` of an operator `U` of the joint space and a state `v` of the
ancilla: `|ψ⟩ ↦ U (|ψ⟩ ⊗ |v⟩)`. Source: arXiv:1607.08121, lines 458–463. -/
def stator (U : Joint A B →L[ℂ] Joint A B) (v : B) : A →L[ℂ] Joint A B :=
  U ∘L attach A v

theorem stator_apply (U : Joint A B →L[ℂ] Joint A B) (v : B) (ψ : A) :
    stator U v ψ = U (attach A v ψ) :=
  rfl

/-- **A stator is an isometry** when `U` preserves the inner product and `v` is a unit vector.
Source: arXiv:1607.08121, lines 464–466. -/
theorem inner_stator {U : Joint A B →L[ℂ] Joint A B} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    {v : B} (hv : ‖v‖ = 1) (φ ψ : A) : ⟪stator U v φ, stator U v ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [stator_apply, stator_apply, hU, inner_attach, inner_self_eq_norm_sq_to_K, hv]
  simp

theorem norm_stator_apply {U : Joint A B →L[ℂ] Joint A B} (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    {v : B} (hv : ‖v‖ = 1) (ψ : A) : ‖stator U v ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_stator hU hv, ← @norm_eq_sqrt_re_inner ℂ]

/-! ### The Kraus expansion -/

section Kraus

variable [CompleteSpace A]

/-- **The Kraus operators** `M_w = (1 ⊗ ⟨w|) S` of a map `S` from `A` to `A ⊗̂ B`. Source:
arXiv:1607.08121, lines 460–465. -/
def kraus (S : A →L[ℂ] Joint A B) (w : B) : A →L[ℂ] A :=
  ContinuousLinearMap.adjoint (attach A w) ∘L S

/-- `1 ⊗ ⟨w|` sends `|ψ⟩ ⊗ |v⟩` to `⟨w, v⟩ |ψ⟩`. -/
theorem adjoint_attach_attach (v w : B) (ψ : A) :
    ContinuousLinearMap.adjoint (attach A w) (attach A v ψ) = ⟪w, v⟫_ℂ • ψ := by
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_attach, inner_smul_right, mul_comm]

variable {ι : Type*} (b : HilbertBasis ι ℂ B)

theorem norm_sum_attach_adjoint_le (s : Finset ι) (x : Joint A B) :
    ‖∑ i ∈ s, attach A (b i) (ContinuousLinearMap.adjoint (attach A (b i)) x)‖ ≤ ‖x‖ := by
  classical
  set P := ∑ i ∈ s, attach A (b i) (ContinuousLinearMap.adjoint (attach A (b i)) x) with hP
  have h1 : ⟪P, x⟫_ℂ = ⟪P, P⟫_ℂ := by
    have hi : ∀ i ∈ s, ContinuousLinearMap.adjoint (attach A (b i)) P =
        ContinuousLinearMap.adjoint (attach A (b i)) x := fun i hi ↦ by
      rw [hP, map_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ by
        rw [adjoint_attach_attach, b.orthonormal.2 (Ne.symm hj), zero_smul], adjoint_attach_attach,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    have hs : ∀ y, ⟪P, y⟫_ℂ = ∑ i ∈ s,
        ⟪attach A (b i) (ContinuousLinearMap.adjoint (attach A (b i)) x), y⟫_ℂ := fun y ↦ by
      rw [hP, sum_inner]
    rw [hs, hs]
    refine Finset.sum_congr rfl fun i his ↦ ?_
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm.trans
      ((congrArg _ (hi i his).symm).trans (ContinuousLinearMap.adjoint_inner_right _ _ _))
  have h2 : ‖P‖ * ‖P‖ ≤ ‖P‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) P x
    rwa [h1, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at this
  rcases (norm_nonneg P).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg x
  · exact le_of_mul_le_mul_left h2 h0

/-- **A vector of the joint space is the sum of its components along a Hilbert basis of the
ancilla**, `x = Σ_i (1 ⊗ |i⟩⟨i|) x`. -/
theorem hasSum_attach_adjoint (x : Joint A B) :
    HasSum (fun i ↦ attach A (b i) (ContinuousLinearMap.adjoint (attach A (b i)) x)) x := by
  classical
  -- the partial sums are contractions, so the convergent vectors form a closed subspace
  let P : Finset ι → Joint A B →L[ℂ] Joint A B := fun s ↦
    ∑ i ∈ s, attach A (b i) ∘L ContinuousLinearMap.adjoint (attach A (b i))
  have hPa : ∀ s y, P s y =
      ∑ i ∈ s, attach A (b i) (ContinuousLinearMap.adjoint (attach A (b i)) y) := fun s y ↦ by
    simp [P]
  have hP : ∀ s, ‖P s‖ ≤ 1 := fun s ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [hPa, one_mul]
      exact norm_sum_attach_adjoint_le b s y
  have key : Filter.Tendsto (fun s ↦ P s x) Filter.atTop (nhds x) := by
    induction x using Completion.induction_on with
    | hp =>
      refine isClosed_iff_clusterPt.2 fun y hy ↦ ?_
      refine (Metric.tendsto_atTop (β := Finset ι)).2 ?_
      intro ε hε
      obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hy) (ε / 3)
        (by positivity)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop (β := Finset ι)).1 hz (ε / 3) (by positivity)
      refine ⟨N, fun s hs ↦ ?_⟩
      have h1 : dist (P s y) (P s z) ≤ dist y z := by
        rw [dist_eq_norm, ← map_sub, dist_eq_norm]
        exact ((P s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP s))
      have h2 := hN s hs
      have h3 := dist_triangle4 (P s y) (P s z) z y
      rw [dist_comm z y] at h3
      linarith
    | ih x =>
      induction x using TensorProduct.inductionOn with
      | tmul ψ v =>
        have h := (b.hasSum_repr v).map ((TensorProduct.mkL ℂ A B ψ : B →L[ℂ] _))
          (TensorProduct.mkL ℂ A B ψ).continuous
        have h' := h.map (Completion.toComplL (S := ℂ) (α := A ⊗[ℂ] B))
          Completion.toComplL.continuous
        refine h'.congr fun s ↦ ?_
        rw [hPa]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← attach_apply, adjoint_attach_attach, ← b.repr_apply_apply, map_smul]
        change Completion.toComplL (S := ℂ) (TensorProduct.mkL ℂ A B ψ (b.repr v i • b i)) = _
        rw [map_smul, map_smul]
        rfl
      | add x y hx hy => simpa only [Completion.coe_add, map_add] using hx.add hy
  exact key.congr fun s ↦ hPa s x

/-- **The Kraus expansion of a stator** `S = Σ_i M_i ⊗ |i⟩`: `S |ψ⟩ = Σ_i M_i |ψ⟩ ⊗ |i⟩` for a
Hilbert basis `|i⟩` of the ancilla. Source: arXiv:1607.08121, lines 460–465. -/
theorem hasSum_attach_kraus (S : A →L[ℂ] Joint A B) (ψ : A) :
    HasSum (fun i ↦ attach A (b i) (kraus S (b i) ψ)) (S ψ) :=
  hasSum_attach_adjoint b (S ψ)

/-- **The Kraus operators of a stator are normalized**, `Σ_i M_i† M_i = 1`, in the weak operator
topology: `Σ_i ⟨M_i φ, M_i ψ⟩ = ⟨φ, ψ⟩`. Source: arXiv:1607.08121, lines 464–466. -/
theorem hasSum_inner_kraus {U : Joint A B →L[ℂ] Joint A B}
    (hU : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) {v : B} (hv : ‖v‖ = 1) (φ ψ : A) :
    HasSum (fun i ↦ ⟪kraus (stator U v) (b i) φ, kraus (stator U v) (b i) ψ⟫_ℂ) ⟪φ, ψ⟫_ℂ := by
  have h := (hasSum_attach_kraus b (stator U v) ψ).mapL (innerSL ℂ (stator U v φ))
  simp only [innerSL_apply_apply, inner_stator hU hv] at h
  refine h.congr fun s ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

end Kraus

/-! ### Eigenoperator pairs and evolution -/

section Evolution

variable [CompleteSpace A] [CompleteSpace B]

/-- **The stator trick**: if `Θ_B S = S Θ_A`, then `e^{Θ_B} S = S e^{Θ_A}`. Source:
arXiv:1607.08121, lines 479–486. -/
theorem exp_onAncilla_comp {S : A →L[ℂ] Joint A B} {ΘA : A →L[ℂ] A} {ΘB : B →L[ℂ] B}
    (h : onAncilla A ΘB ∘L S = S ∘L ΘA) :
    onAncilla A (NormedSpace.exp ΘB) ∘L S = S ∘L NormedSpace.exp ΘA := by
  have hpow : ∀ k : ℕ, onAncilla A (ΘB ^ k) ∘L S = S ∘L ΘA ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, map_one]; rfl
    | succ k ih =>
      rw [pow_succ, map_mul, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc, h, ← ContinuousLinearMap.comp_assoc, ih,
        ContinuousLinearMap.comp_assoc]
  have hB := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ΘB).map (onAncilla A)
    (continuous_onAncilla A B)).mapL
      ((ContinuousLinearMap.compL ℂ A (Joint A B) (Joint A B)).flip S)
  have hA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ΘA).mapL
    (ContinuousLinearMap.compL ℂ A A (Joint A B) S)
  refine hB.unique (hA.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [ContinuousLinearMap.compL_apply, ← hpow k]

/-- **Digital evolution through an ancilla**: if `Θ_B S = S Θ_A` for the stator `S = U |v⟩` and
`U' U = 1`, then creating the stator, evolving the ancilla by `e^{cΘ_B}` and undoing the stator
evolves the system by `e^{cΘ_A}` and returns the ancilla to `|v⟩`; with `c = -it` and `U' = U†`
this is `U† e^{-iH't} U |ψ⟩|in⟩ = e^{-iHt} |ψ⟩ ⊗ |in⟩`. Source: arXiv:1607.08121,
lines 476–499. -/
theorem digital_evolution {U U' : Joint A B →L[ℂ] Joint A B} (hU : U' * U = 1) {v : B}
    {ΘA : A →L[ℂ] A} {ΘB : B →L[ℂ] B} (h : onAncilla A ΘB ∘L stator U v = stator U v ∘L ΘA)
    (c : ℂ) (ψ : A) :
    U' (onAncilla A (NormedSpace.exp (c • ΘB)) (U (attach A v ψ))) =
      attach A v (NormedSpace.exp (c • ΘA) ψ) := by
  have h' : onAncilla A (c • ΘB) ∘L stator U v = stator U v ∘L (c • ΘA) := by
    rw [map_smul, ContinuousLinearMap.smul_comp, h, ContinuousLinearMap.comp_smul]
  have := congrArg (fun X : A →L[ℂ] Joint A B ↦ U' (X ψ)) (exp_onAncilla_comp h')
  simp only [ContinuousLinearMap.comp_apply, stator_apply] at this
  rw [this]
  exact congrArg (· (attach A v (NormedSpace.exp (c • ΘA) ψ))) (congrArg DFunLike.coe hU)

end Evolution

end Stator

end LGT
