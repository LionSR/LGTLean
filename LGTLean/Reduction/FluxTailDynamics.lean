/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTail
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Truncated dynamics of low-energy states

For the operators `H` of `LGT.FluxTail.HopData` on `ℓ²(X)`, with an unbounded diagonal term `d`,
and a set `B` of configurations on which `d` is bounded, let `H_B = 1_B H 1_B` be the truncated
Hamiltonian (`LGT.FluxTail.truncated`), a bounded self-adjoint operator. Let `u(t)` be a solution of
`u' = -i H u` in `ℓ²(X)`. Then

`‖u(t) - e^{-i t H_B} 1_B u(0)‖ ≤ (1 + 2 Σ_k B_k |t|) sup_s ‖1_{Bᶜ} u(s)‖`

(`LGT.FluxTail.norm_sub_truncated_le`; for an arbitrary bounded self-adjoint operator in place of
the hopping terms, `LGT.FluxTail.norm_sub_truncatedOp_le`): the diagonal term commutes with the
truncation, so only the bounded hopping terms transfer weight between `B` and its complement. A
state in a low-energy window stays there, so the tail bound of `LGT.FluxTail.tsum_tail_le` bounds
the right-hand side at all times, and the truncation error grows at most linearly in time. For a
combination of eigenvectors the solution is explicit (`LGT.FluxTail.evolution`), and no functional
calculus of the unbounded operator is used.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.hopOp`, `LGT.FluxTail.hoppingPart` — the bounded part of `H`.
* `LGT.FluxTail.cut` — the projection `1_B`.
* `LGT.FluxTail.truncatedOp`, `LGT.FluxTail.truncated` — the truncated Hamiltonian `1_B H 1_B`.
* `LGT.FluxTail.evolution` — the evolution of a combination of eigenvectors.
* `LGT.FluxTail.box` — the configurations with bounded flux coordinates.

## Main results

* `LGT.FluxTail.norm_sub_truncatedOp_le`, `LGT.FluxTail.norm_sub_truncated_le` — **the truncation
  error of the dynamics**.
* `LGT.FluxTail.hasDerivAt_evolution` — the evolution solves the Schrödinger equation.
* `LGT.FluxTail.norm_evolution_sub_truncated_le` — **flux truncation of the dynamics of low-energy
  states**, the combination with the flux tails.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace FluxTail

variable {X K : Type*} [Fintype K]

/-! ### Comparison with a bounded evolution -/

section Duhamel

variable {𝓔 : Type*} [NormedAddCommGroup 𝓔] [InnerProductSpace ℂ 𝓔] [CompleteSpace 𝓔]

/-- The unitary group of a bounded self-adjoint operator preserves the norm. -/
theorem norm_exp_smul_apply {T : 𝓔 →L[ℂ] 𝓔} (hT : IsSelfAdjoint T) (t : ℝ) (ψ : 𝓔) :
    ‖NormedSpace.exp ((t : ℂ) • (Complex.I • T)) ψ‖ = ‖ψ‖ := by
  have h : (t : ℂ) • (Complex.I • T) ∈ skewAdjoint (𝓔 →L[ℂ] 𝓔) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hT.star_eq, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]
  let : NormedAlgebra ℚ (𝓔 →L[ℂ] 𝓔) := .restrictScalars ℚ ℂ _
  exact ContinuousLinearMap.norm_map_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h) ψ

/-- The product rule for `e^{sT} w(s)`. -/
theorem hasDerivAt_exp_apply (T : 𝓔 →L[ℂ] 𝓔) {w : ℝ → 𝓔} {w' : 𝓔} {s : ℝ}
    (hw : HasDerivAt w w' s) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • T) (w s))
      (NormedSpace.exp ((s : ℂ) • T) (T (w s) + w')) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • T))
      (NormedSpace.exp ((s : ℂ) • T) * T) s := by
    simpa [Function.comp_def] using (hasDerivAt_exp_smul_const (𝕂 := ℂ) T (s : ℂ)).scomp s
      (Complex.ofRealCLM.hasDerivAt (x := s))
  have h2 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝓔) (F := 𝓔)).hasFDerivAt
    (NormedSpace.exp ((s : ℂ) • T), w s)).restrictScalars ℝ
  have h3 := HasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ ↦ (NormedSpace.exp ((s : ℂ) • T), w s)) s h2 (h1.prodMk hw)
  exact h3.congr_deriv (by rw [map_add]; exact add_comm _ _)

/-- **Duhamel's bound.** If `w' = -i k` and `T w - k` has norm at most `c` between the times `0`
and `t`, with `T` bounded and self-adjoint, then `‖w(t) - e^{-i t T} w(0)‖ ≤ c |t|`. -/
theorem norm_sub_exp_le_of_uIcc {T : 𝓔 →L[ℂ] 𝓔} (hT : IsSelfAdjoint T) {w k : ℝ → 𝓔}
    (hw : ∀ t, HasDerivAt w (-Complex.I • k t) t) {c t : ℝ}
    (hc : ∀ s ∈ Set.uIcc 0 t, ‖T (w s) - k s‖ ≤ c) :
    ‖w t - NormedSpace.exp ((-t : ℂ) • (Complex.I • T)) (w 0)‖ ≤ c * |t| := by
  -- the interaction picture
  set v : ℝ → 𝓔 := fun s ↦ NormedSpace.exp ((s : ℂ) • (Complex.I • T)) (w s) with hv
  have hderiv : ∀ s : ℝ, HasDerivAt v
      (NormedSpace.exp ((s : ℂ) • (Complex.I • T)) (Complex.I • (T (w s) - k s))) s := fun s ↦
    (hasDerivAt_exp_apply (Complex.I • T) (hw s)).congr_deriv (by
      rw [smul_apply, smul_sub, neg_smul, sub_eq_add_neg])
  have hbound : ∀ s ∈ Set.uIcc 0 t,
      ‖NormedSpace.exp ((s : ℂ) • (Complex.I • T)) (Complex.I • (T (w s) - k s))‖ ≤ c :=
    fun s hs ↦ by
      rw [norm_exp_smul_apply hT, norm_smul, Complex.norm_I, one_mul]
      exact hc s hs
  have hmv : ‖v t - v 0‖ ≤ c * ‖t - 0‖ :=
    (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound Set.left_mem_uIcc Set.right_mem_uIcc
  -- back to the Schrödinger picture
  have hinv : NormedSpace.exp ((-t : ℂ) • (Complex.I • T)) *
      NormedSpace.exp ((t : ℂ) • (Complex.I • T)) = 1 := by
    let : NormedAlgebra ℚ (𝓔 →L[ℂ] 𝓔) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hback : w t - NormedSpace.exp ((-t : ℂ) • (Complex.I • T)) (w 0) =
      NormedSpace.exp ((-t : ℂ) • (Complex.I • T)) (v t - v 0) := by
    have h0 : v 0 = w 0 := by simp [hv]
    have h1 : NormedSpace.exp ((-t : ℂ) • (Complex.I • T)) (v t) = w t := by
      exact congrArg (fun A : 𝓔 →L[ℂ] 𝓔 ↦ A (w t)) hinv
    rw [map_sub, h0, h1]
  rw [hback, show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, norm_exp_smul_apply hT]
  simpa using hmv

/-- **Duhamel's bound**, with the defect bounded at all times. -/
theorem norm_sub_exp_le {T : 𝓔 →L[ℂ] 𝓔} (hT : IsSelfAdjoint T) {w k : ℝ → 𝓔}
    (hw : ∀ t, HasDerivAt w (-Complex.I • k t) t) {c : ℝ} (hc : ∀ t, ‖T (w t) - k t‖ ≤ c) (t : ℝ) :
    ‖w t - NormedSpace.exp ((-t : ℂ) • (Complex.I • T)) (w 0)‖ ≤ c * |t| :=
  norm_sub_exp_le_of_uIcc hT hw fun s _ ↦ hc s

/-- `Σ_k (A_k + A_k†)` is self-adjoint. -/
theorem isSelfAdjoint_sum_add_adjoint (A : K → 𝓔 →L[ℂ] 𝓔) :
    IsSelfAdjoint (∑ k, (A k + ContinuousLinearMap.adjoint (A k))) :=
  isSelfAdjoint_sum _ fun _ _ ↦ IsSelfAdjoint.add_star_self _

/-- `D + P T P` is self-adjoint for self-adjoint `D`, `P`, `T`. -/
theorem isSelfAdjoint_add_conj {D P T : 𝓔 →L[ℂ] 𝓔} (hD : IsSelfAdjoint D) (hP : IsSelfAdjoint P)
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (D + P * T * P) := by
  refine hD.add ?_
  have h := hT.conjugate P
  rwa [hP.star_eq] at h

end Duhamel

/-! ### The bounded part of the Hamiltonian -/

/-- The weighted permutation `(A ψ)(x) = c(x) ψ(σ x)` on `ℓ²(X)`, `|c| ≤ C`. -/
def hopOp (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x ↦ c x * ψ (σ x), memℓp_mul_comp (lp.memℓp ψ) hc σ⟩
      map_add' := fun ψ χ ↦ lp.ext <| funext fun x ↦ mul_add (c x) (ψ (σ x)) (χ (σ x))
      map_smul' := fun a ψ ↦ lp.ext <| funext fun x ↦ mul_left_comm (c x) a (ψ (σ x)) }
    |C| fun ψ ↦ by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← tsum_norm_sq, mul_pow, ← tsum_norm_sq, ← σ.tsum_eq (fun x ↦ ‖ψ x‖ ^ 2),
        ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun x ↦ ?_) (summable_norm_sq _)
        (((σ.summable_iff (f := fun x ↦ ‖ψ x‖ ^ 2)).2 (summable_norm_sq ψ)).mul_left _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((hc x).trans (le_abs_self C)) 2) (by positivity)

@[simp]
theorem hopOp_apply (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) (ψ : ℓ²(X, ℂ))
    (x : X) : hopOp c hc σ ψ x = c x * ψ (σ x) :=
  rfl

theorem norm_hopOp_le (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) :
    ‖hopOp c hc σ‖ ≤ |C| :=
  LinearMap.mkContinuous_norm_le _ (abs_nonneg C) _

/-- The adjoint of a weighted permutation. -/
theorem adjoint_hopOp (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) :
    ContinuousLinearMap.adjoint (hopOp c hc σ) =
      hopOp (fun x ↦ conj (c (σ.symm x))) (C := C) (fun x ↦ by simpa using hc _) σ.symm := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
  have h1 : inner ℂ (hopOp (fun x ↦ conj (c (σ.symm x))) (C := C) (fun x ↦ by simpa using hc _)
      σ.symm ψ) χ = ∑' x, χ x * conj (conj (c (σ.symm x)) * ψ (σ.symm x)) :=
    lp.inner_eq_tsum _ _
  have h2 : inner ℂ ψ (hopOp c hc σ χ) = ∑' x, c x * χ (σ x) * conj (ψ x) :=
    lp.inner_eq_tsum _ _
  rw [h1, h2, ← σ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [Equiv.symm_apply_apply, map_mul, Complex.conj_conj]
  ring

theorem isSelfAdjoint_mulOp (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C) :
    IsSelfAdjoint (mulOp G C hG) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ χ
  change inner ℂ (mulOp G C hG ψ) χ = inner ℂ ψ (mulOp G C hG χ)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [mulOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

variable (𝓗 : HopData X K)

/-- **The hopping part of the Hamiltonian**, the bounded self-adjoint operator `Σ_k (A_k + A_k†)`,
`(A_k ψ)(x) = c_k(x) ψ(σ_k x)`. -/
def hoppingPart : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ∑ k, (hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k) +
    ContinuousLinearMap.adjoint (hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k)))

theorem isSelfAdjoint_hoppingPart : IsSelfAdjoint (hoppingPart 𝓗) :=
  isSelfAdjoint_sum_add_adjoint fun k ↦ hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k)

theorem norm_hoppingPart_le : ‖hoppingPart 𝓗‖ ≤ 2 * ∑ k, |𝓗.bound k| := by
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ ↦ (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, ← two_mul]
  exact mul_le_mul_of_nonneg_left (norm_hopOp_le _ _ _) zero_le_two

/-- The Hamiltonian is the diagonal term plus the hopping part. -/
theorem act_eq (ψ : ℓ²(X, ℂ)) (x : X) : 𝓗.act ψ x = 𝓗.diag x * ψ x + hoppingPart 𝓗 ψ x := by
  rw [HopData.act, hoppingPart, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [adjoint_hopOp]
  rfl

/-! ### The truncated Hamiltonian -/

open Classical in
/-- The projection `1_B` onto the functions supported on `B`. -/
def cut (B : Set X) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (B.indicator 1) 1 fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]

theorem cut_apply_of_mem {B : Set X} {x : X} (hx : x ∈ B) (ψ : ℓ²(X, ℂ)) : cut B ψ x = ψ x := by
  simp [cut, hx]

theorem cut_apply_of_notMem {B : Set X} {x : X} (hx : x ∉ B) (ψ : ℓ²(X, ℂ)) : cut B ψ x = 0 := by
  simp [cut, hx]

theorem isSelfAdjoint_cut (B : Set X) : IsSelfAdjoint (cut B) :=
  isSelfAdjoint_mulOp _ _ _

/-- The restrictions of a square-summable function to finite sets converge to it. -/
theorem tendsto_cut (u : ℓ²(X, ℂ)) :
    Tendsto (fun S : Finset X ↦ cut (S : Set X) u) atTop (𝓝 u) := by
  classical
  refine (lp.hasSum_single (p := 2) (by norm_num) u).congr fun S ↦ ?_
  refine lp.ext <| funext fun x ↦ ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem (Finset.mem_coe.2 hx), Finset.sum_eq_single_of_mem x hx fun y _ hy ↦
      lp.single_apply_ne _ _ _ hy.symm, lp.single_apply_self]
  · rw [cut_apply_of_notMem (fun h ↦ hx (Finset.mem_coe.1 h))]
    exact Finset.sum_eq_zero fun y hy ↦ lp.single_apply_ne _ _ _ fun h ↦ hx (h ▸ hy)

theorem norm_cut_apply_le (B : Set X) (ψ : ℓ²(X, ℂ)) : ‖cut B ψ‖ ≤ ‖ψ‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [← tsum_norm_sq, ← tsum_norm_sq]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) (summable_norm_sq _) (summable_norm_sq _)
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx]
    simp

theorem sub_cut_apply (B : Set X) (ψ : ℓ²(X, ℂ)) : ψ - cut B ψ = cut Bᶜ ψ := by
  refine lp.ext <| funext fun x ↦ ?_
  change ψ x - cut B ψ x = cut Bᶜ ψ x
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx, cut_apply_of_notMem (by simpa using hx), sub_self]
  · rw [cut_apply_of_notMem hx, cut_apply_of_mem (by simpa using hx), sub_zero]

/-- The weight outside `B`. -/
theorem norm_cut_sq (B : Set X) (ψ : ℓ²(X, ℂ)) :
    ‖cut B ψ‖ ^ 2 = ∑' x, B.indicator (fun x ↦ ‖ψ x‖ ^ 2) x := by
  rw [← tsum_norm_sq]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx, Set.indicator_of_mem hx]
  · rw [cut_apply_of_notMem hx, Set.indicator_of_notMem hx]
    simp

/-- The cutoff is symmetric. -/
theorem inner_cut_left (B : Set X) (u v : ℓ²(X, ℂ)) :
    inner ℂ (cut B u) v = inner ℂ u (cut B v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx, cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
    simp

/-- The cutoffs to a set and to its complement add up to the identity. -/
theorem cut_add_cut_compl (R : Set X) (y : ℓ²(X, ℂ)) : cut R y + cut Rᶜ y = y := by
  rw [← sub_cut_apply, add_sub_cancel]

/-- The cutoffs to a set and to its complement are orthogonal. -/
theorem inner_cut_cut_compl (R : Set X) (y z : ℓ²(X, ℂ)) :
    inner ℂ (cut R y) (cut Rᶜ z) = (0 : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : x ∈ R
  · rw [cut_apply_of_notMem (Set.notMem_compl_iff.2 hx), inner_zero_right]
  · rw [cut_apply_of_notMem hx, inner_zero_left]

/-- The weights inside and outside a set add up to the total weight. -/
theorem norm_cut_sq_add_norm_cut_compl_sq (R : Set X) (y : ℓ²(X, ℂ)) :
    ‖cut R y‖ ^ 2 + ‖cut Rᶜ y‖ ^ 2 = ‖y‖ ^ 2 := by
  conv_rhs => rw [← cut_add_cut_compl R y]
  rw [@norm_add_sq ℂ, inner_cut_cut_compl, map_zero, mul_zero, add_zero]

/-- **The weight of a union** is at most the sum of the weights. -/
theorem norm_sq_cut_le_sum {L : Type*} [Fintype L] {B : Set X} {S : L → Set X}
    (hB : ∀ x ∈ B, ∃ e, x ∈ S e) (ψ : ℓ²(X, ℂ)) : ‖cut B ψ‖ ^ 2 ≤ ∑ e, ‖cut (S e) ψ‖ ^ 2 := by
  have hs := summable_norm_sq ψ
  simp only [norm_cut_sq]
  rw [← Summable.tsum_finsetSum fun e _ ↦ hs.indicator _]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) (hs.indicator _) (summable_sum fun e _ ↦ hs.indicator _)
  have h0 : ∀ e ∈ Finset.univ, 0 ≤ (S e).indicator (fun x ↦ ‖ψ x‖ ^ 2) x :=
    fun e _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  by_cases hx : x ∈ B
  · obtain ⟨e, he⟩ := hB x hx
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (Finset.mem_univ e))
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem he]
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg h0

section Truncated

variable (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))

/-- **The truncated operator** `1_B (d + T) 1_B`, for a diagonal term `d` bounded by `C` on the set
`B` and a bounded operator `T`. -/
def truncatedOp (B : Set X) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x ∈ B, |d x| ≤ C) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (B.indicator d) C (fun x ↦ by
    by_cases hx : x ∈ B
    · simpa [hx] using hB x hx
    · simpa [hx] using hC) + cut B * T * cut B

variable {d T}

theorem isSelfAdjoint_truncatedOp (hT : IsSelfAdjoint T) (B : Set X) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x ∈ B, |d x| ≤ C) : IsSelfAdjoint (truncatedOp d T B hC hB) :=
  isSelfAdjoint_add_conj (isSelfAdjoint_mulOp _ _ _) (isSelfAdjoint_mulOp _ _ _) hT

/-- The truncated operator and the truncation of `(d + T) u` differ by the transfer by `T` from `Bᶜ`
to `B`: the diagonal term commutes with the truncation. -/
theorem truncatedOp_cut_sub {B : Set X} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x ∈ B, |d x| ≤ C)
    {u h : ℓ²(X, ℂ)} (hh : ∀ x, h x = d x * u x + T u x) :
    truncatedOp d T B hC hB (cut B u) - cut B h = -cut B (T (cut Bᶜ u)) := by
  have hcc : cut B (cut B u) = cut B u := by
    refine lp.ext <| funext fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  have hdiag : cut B h = mulOp (B.indicator d) C (fun x ↦ by
      by_cases hx : x ∈ B
      · simpa [hx] using hB x hx
      · simpa [hx] using hC) (cut B u) + cut B (T u) := by
    refine lp.ext <| funext fun x ↦ ?_
    rw [lp.coeFn_add, Pi.add_apply, mulOp_apply]
    by_cases hx : x ∈ B
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, cut_apply_of_mem hx, hh,
        Set.indicator_of_mem hx]
    · simp only [cut_apply_of_notMem hx, mul_zero, add_zero]
  rw [hdiag, ← sub_cut_apply, truncatedOp, add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, hcc, map_sub, map_sub]
  abel

/-- **The truncation error of the dynamics.** Let `u` solve `u' = -i H u` in `ℓ²(X)`,
`H = d + T` with an unbounded diagonal term `d` and a bounded self-adjoint operator `T` of norm at
most `v`, and let the weight of `u(s)` outside `B` be at most `η²` for all `s`. Then the evolution
under the truncated Hamiltonian `H_B = 1_B H 1_B` of the truncated initial state differs from `u(t)`
by at most `(1 + v |t|) η`. -/
theorem norm_sub_truncatedOp_le (hT : IsSelfAdjoint T) {v : ℝ} (hv : ‖T‖ ≤ v) {B : Set X} {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ x ∈ B, |d x| ≤ C) {u h : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t) (hh : ∀ t x, h t x = d x * u t x + T (u t) x)
    {η : ℝ} (hη : ∀ t, ‖cut Bᶜ (u t)‖ ≤ η) (t : ℝ) :
    ‖u t - NormedSpace.exp ((-t : ℂ) • (Complex.I • truncatedOp d T B hC hB)) (cut B (u 0))‖ ≤
      (1 + v * |t|) * η := by
  have h1 : ∀ s, HasDerivAt (fun s ↦ cut B (u s)) (-Complex.I • cut B (h s)) s := fun s ↦ by
    rw [← map_smul]
    exact ((cut B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)
  have h2 := norm_sub_exp_le (isSelfAdjoint_truncatedOp hT B hC hB) h1
    (c := v * η) (fun s ↦ by
      rw [truncatedOp_cut_sub hC hB (hh s), norm_neg]
      refine (norm_cut_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      exact mul_le_mul hv (hη s) (norm_nonneg _) ((norm_nonneg _).trans hv)) t
  have hsplit : ∀ a : ℓ²(X, ℂ), u t - a = cut Bᶜ (u t) + (cut B (u t) - a) := fun a ↦ by
    rw [← sub_cut_apply]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith [hη t]

end Truncated

/-- **The truncated Hamiltonian** `1_B H 1_B`, for a set `B` on which the diagonal term is bounded
by `C`. -/
def truncated (B : Set X) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x ∈ B, |𝓗.diag x| ≤ C) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  truncatedOp 𝓗.diag (hoppingPart 𝓗) B hC hB

/-! ### The dynamics -/

/-- **The truncation error of the dynamics** of a hopping Hamiltonian,
`LGT.FluxTail.norm_sub_truncatedOp_le` for the bounded part `Σ_k (A_k + A_k†)`. -/
theorem norm_sub_truncated_le {B : Set X} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x ∈ B, |𝓗.diag x| ≤ C)
    {u h : ℝ → ℓ²(X, ℂ)} (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t x, h t x = 𝓗.act (u t) x) {η : ℝ} (hη : ∀ t, ‖cut Bᶜ (u t)‖ ≤ η) (t : ℝ) :
    ‖u t - NormedSpace.exp ((-t : ℂ) • (Complex.I • truncated 𝓗 B hC hB)) (cut B (u 0))‖ ≤
      (1 + 2 * (∑ k, |𝓗.bound k|) * |t|) * η :=
  norm_sub_truncatedOp_le (isSelfAdjoint_hoppingPart 𝓗) (norm_hoppingPart_le 𝓗) hC hB hu
    (fun t x ↦ by rw [hh, act_eq]) hη t

/-- **The evolution of a combination of eigenvectors** `Σ_j c_j ψ_j` with eigenvalues `ε_j`:
`u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. -/
def evolution {ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (ε : ι → ℝ) (c : ι → ℂ) (t : ℝ) :
    ℓ²(X, ℂ) :=
  ∑ j, (c j * Complex.exp (-Complex.I * ε j * t)) • ψ j

theorem evolution_mem_span {ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (ε : ι → ℝ) (c : ι → ℂ)
    (t : ℝ) : evolution ψ ε c t ∈ Submodule.span ℂ (Set.range ψ) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem norm_evolution {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ)
    (ε : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ‖evolution ψ ε c t‖ = ‖evolution ψ ε c 0‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [evolution, evolution, norm_sq_sum_smul ho, norm_sq_sum_smul ho]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : ∀ s : ℝ, ‖Complex.exp (-Complex.I * ε j * s)‖ = 1 := fun s ↦ by
    rw [show -Complex.I * ε j * s = ((-(ε j * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, this, this]

/-- A constant added to the energies in `Σ_j ε_j c_j(t) ψ_j`. -/
theorem evolution_add_const_mul {ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (ε : ι → ℝ) (c : ι → ℂ)
    (b t : ℝ) : evolution ψ ε (fun j ↦ ((ε j + b : ℝ) : ℂ) * c j) t =
      evolution ψ ε (fun j ↦ ε j * c j) t + (b : ℂ) • evolution ψ ε c t := by
  rw [evolution, evolution, evolution, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- The combination of orthonormal vectors with coefficients multiplied by numbers of modulus at
most `a` is at most `a` times as long. -/
theorem norm_evolution_mul_le {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ)
    (ε : ι → ℝ) (c : ι → ℂ) {α : ι → ℝ} {a : ℝ} (h0 : 0 ≤ a) (ha : ∀ j, |α j| ≤ a) (t : ℝ) :
    ‖evolution ψ ε (fun j ↦ α j * c j) t‖ ≤ a * ‖evolution ψ ε c t‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, evolution, evolution, norm_sq_sum_smul ho, norm_sq_sum_smul ho, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha j) 2) (by positivity)

/-- **The evolution solves the Schrödinger equation** `u' = -i h`, `h = Σ_j ε_j c_j(t) ψ_j`. -/
theorem hasDerivAt_evolution {ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (ε : ι → ℝ) (c : ι → ℂ)
    (t : ℝ) : HasDerivAt (evolution ψ ε c)
      (-Complex.I • evolution ψ ε (fun j ↦ ε j * c j) t) t := by
  rw [evolution, Finset.smul_sum]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * ε j * (s : ℂ)) (-Complex.I * ε j) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ε j : ℂ))
  convert ((h1.cexp.const_mul (c j)).smul_const (ψ j)) using 1
  rw [smul_smul]
  congr 1
  ring

omit [Fintype K] in
/-- On the evolution of a combination of eigenvectors of a linear operator `A`,
`A u(t) = Σ_j ε_j c_j(t) ψ_j`. -/
theorem linear_evolution {A : ℓ²(X, ℂ) → X → ℂ} {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)}
    (hA : ∀ (c : ι → ℂ) (x : X), A (∑ i, c i • ψ i) x = ∑ i, c i * A (ψ i) x) {ε : ι → ℝ}
    (hε : ∀ i x, A (ψ i) x = ε i * ψ i x) (c : ι → ℂ) (t : ℝ) (x : X) :
    evolution ψ ε (fun j ↦ ε j * c j) t x = A (evolution ψ ε c t) x := by
  rw [evolution, evolution, hA, sum_smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hε]
  ring

/-- On the evolution of a combination of eigenvectors, `H u(t) = Σ_j ε_j c_j(t) ψ_j`. -/
theorem act_evolution {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} {ε : ι → ℝ}
    (hε : ∀ i x, 𝓗.act (ψ i) x = ε i * ψ i x) (c : ι → ℂ) (t : ℝ) (x : X) :
    evolution ψ ε (fun j ↦ ε j * c j) t x = 𝓗.act (evolution ψ ε c t) x :=
  linear_evolution (A := fun ψ ↦ 𝓗.act ψ) (fun c x ↦ by
    rw [← 𝓗.act_sum]
    exact congrArg (fun f : X → ℂ ↦ 𝓗.act f x) (funext (sum_smul_apply ψ c))) hε c t x

omit [Fintype K] in
/-- **The truncation error of the evolution of eigenvectors.** Let `A = d + T`, with an unbounded
diagonal term `d` and a bounded self-adjoint operator `T` of norm at most `v`, let `ψ_j` be
orthonormal eigenvectors of `A` in `ℓ²(X)`, and let the weight outside `B` of every state `χ` in
their span be at most `(η ‖χ‖)²`. Then the evolution under `1_B A 1_B` of the truncated initial
state differs from `u(t) = Σ_j c_j e^{-i ε_j t} ψ_j` by at most `(1 + v |t|) η ‖u(0)‖`. -/
theorem norm_evolution_sub_truncatedOp_le {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hT : IsSelfAdjoint T) {v : ℝ} (hv : ‖T‖ ≤ v) {A : ℓ²(X, ℂ) → X → ℂ}
    (hA : ∀ χ x, A χ x = d x * χ x + T χ x) {B : Set X} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x ∈ B, |d x| ≤ C) {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ i x, A (ψ i) x = ε i * ψ i x) {η : ℝ}
    (hη : ∀ χ ∈ Submodule.span ℂ (Set.range ψ), ‖cut Bᶜ χ‖ ≤ η * ‖χ‖) (c : ι → ℂ) (t : ℝ) :
    ‖evolution ψ ε c t - NormedSpace.exp ((-t : ℂ) • (Complex.I • truncatedOp d T B hC hB))
        (cut B (evolution ψ ε c 0))‖ ≤ (1 + v * |t|) * (η * ‖evolution ψ ε c 0‖) := by
  have hlin : ∀ (c : ι → ℂ) (x : X), A (∑ i, c i • ψ i) x = ∑ i, c i * A (ψ i) x := fun c x ↦ by
    simp only [hA, map_sum, map_smul, sum_smul_apply, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine norm_sub_truncatedOp_le hT hv hC hB (hasDerivAt_evolution ψ ε c)
    (fun s x ↦ (linear_evolution hlin hε c s x).trans (hA _ x)) (fun s ↦ ?_) t
  rw [← norm_evolution ho ε c s]
  exact hη _ (evolution_mem_span ψ ε c s)

/-! ### Truncation to a flux box -/

section Box

variable {𝓗} {L : Type*} [Fintype L] {m : L → X → ℤ} {a v : ℝ}

/-- The configurations with `|m_e| < 2Λ₀` for every flux coordinate. -/
def box (m : L → X → ℤ) (Λ₀ : ℕ) : Set X :=
  {x | ∀ e, |m e x| < 2 * (Λ₀ : ℤ)}

/-- **The weight of a low-energy state outside a flux box**: the sum of the tails of the
coordinates. -/
theorem norm_cut_compl_box_sq_le (h : ∀ e, IsFluxCoordinate 𝓗 (m e) a v) (ha : 0 < a) (hv : 0 < v)
    {E₀ ω : ℝ} (hE : 𝓗.IsLowerBound E₀) {W : Submodule ℂ ℓ²(X, ℂ)} (hW : 𝓗.IsWindow W E₀ ω)
    {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω : ω ≤ a * Λ₀ ^ 2 / 4) {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ‖cut (box m Λ₀)ᶜ ψ‖ ^ 2 ≤ Fintype.card L *
      (8 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2) := by
  refine (norm_sq_cut_le_sum (S := fun e ↦ {x | 2 * (Λ₀ : ℤ) ≤ |m e x|}) (fun x hx ↦ ?_) ψ).trans ?_
  · simpa [box, not_forall, not_lt] using hx
  · refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ ↦ ?_).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])
    rw [norm_cut_sq]
    exact (h e).tsum_tail_le ha hv hE hW hΛ₀ hω hψ

/-- **Flux truncation of the dynamics of low-energy states.** Let `ψ_j` be orthonormal eigenvectors
of the untruncated Hamiltonian with energies `ε_j ∈ [E₀, E₀ + ω]`, `E₀` a lower bound of the energy,
and `u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let every `m_e`, `e ∈ L`, be a flux coordinate, and `H_Λ` the
Hamiltonian truncated to the box `|m_e| < 2Λ₀`, with `ω ≤ a Λ₀² / 4`. Then for all times

`‖u(t) - e^{-i t H_Λ} 1_Λ u(0)‖ ≤
  (1 + 2 Σ_k B_k |t|) √(8 |L|) exp(-2Λ₀ arsinh(√(a/v) Λ₀ / 8)) ‖u(0)‖`. -/
theorem norm_evolution_sub_truncated_le (h : ∀ e, IsFluxCoordinate 𝓗 (m e) a v) (ha : 0 < a)
    (hv : 0 < v) {E₀ ω : ℝ} (hE : 𝓗.IsLowerBound E₀) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω0 : 0 ≤ ω)
    (hω : ω ≤ a * Λ₀ ^ 2 / 4) {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ i x, 𝓗.act (ψ i) x = ε i * ψ i x) (h0 : ∀ i, E₀ ≤ ε i)
    (h1 : ∀ i, ε i ≤ E₀ + ω) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x ∈ box m Λ₀, |𝓗.diag x| ≤ C)
    (c : ι → ℂ) (t : ℝ) :
    ‖evolution ψ ε c t - NormedSpace.exp ((-t : ℂ) • (Complex.I • truncated 𝓗 (box m Λ₀) hC hB))
        (cut (box m Λ₀) (evolution ψ ε c 0))‖ ≤
      (1 + 2 * (∑ k, |𝓗.bound k|) * |t|) * (√(8 * Fintype.card L) *
        Real.exp (-(2 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8))) * ‖evolution ψ ε c 0‖) := by
  have hW := isWindow_span 𝓗 ho hε h0 h1 hω0
  refine norm_evolution_sub_truncatedOp_le (isSelfAdjoint_hoppingPart 𝓗) (norm_hoppingPart_le 𝓗)
    (act_eq 𝓗) hC hB ho hε (fun χ hχ ↦ ?_) c t
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (norm_cut_compl_box_sq_le h ha hv hE hW hΛ₀ hω hχ).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  push_cast
  rw [show (2 : ℝ) * -(2 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8)) =
    -(4 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8)) by ring]
  ring

end Box

end FluxTail

end LGT
