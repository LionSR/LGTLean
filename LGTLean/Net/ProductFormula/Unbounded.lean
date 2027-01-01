/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Basic
import LGTLean.Net.Leakage.Generator
import LGTLean.Net.ProductFormula.GeneratorGraph
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Product formulas for an unbounded and a bounded operator

Let `A` be self-adjoint and in general unbounded, given by its unitary group `V t = e^{-itA}`
(`ManyBody.UnitaryFlow`), let `B` be bounded and symmetric, and let `U` be the evolution generated
by `A + B` (`ManyBody.UnitaryFlow.perturb`). The operator norm of the error of a product formula is
in general not small in the step, uniformly in the state: the nested commutators with `A` are
unbounded. On a state `x` in the domain of `A` it is.

* *First order, any state.* If `‖e^{-irA} B e^{irA} U(s) x - B U(s) x‖ ≤ K |r|` along the exact
  path, the error of `N` steps `e^{-itA/N} e^{-itB/N}` on `x` is at most `K t² / (2 N)`
  (`ManyBody.UnitaryFlow.norm_lieStep_iterate_sub_perturb_le`). No domain and no commutator occurs
  in this statement.
* *First order.* If `‖[A, B] φ‖ ≤ a ‖φ‖ + b ‖A φ‖` on an invariant core, one may take
  `K = a ‖x‖ + b (‖A x‖ + 2 ‖B‖ ‖x‖)`
  (`ManyBody.UnitaryFlow.IsInvariantCore.norm_lieStep_iterate_sub_perturb_le`).
* *Second order.* If in addition `‖[B, [A, B]] φ‖ ≤ d ‖φ‖` and
  `‖[A, [A, B]] φ‖ ≤ a ‖φ‖ + b ‖A φ‖`, the error of `N` steps
  `e^{-itA/2N} e^{-itB/N} e^{-itA/2N}` is at most
  `(d ‖x‖ / 12 + (a ‖x‖ + b (‖A x‖ + 2 ‖B‖ ‖x‖)) / 24) |t|³ / N²`
  (`ManyBody.UnitaryFlow.IsInvariantCore.norm_strangStep_iterate_sub_perturb_le`).

* *Second order, general bounds.* The double commutators may instead be bounded by functions `p₂`
  and `p₁` of the state, with values at most `K₂` and `K₁` along the path; the error is at most
  `(K₂ / 12 + K₁ / 24) |t|³ / N²`
  (`ManyBody.UnitaryFlow.IsCommutator.norm_strangStep_iterate_sub_perturb_le`).

The bounds hold at all times without a hypothesis on the path of the state, for two reasons. The
error of a step is an integral over the *exact* evolution, on which `A + B` is conserved, so that
`‖A U(s) x‖ ≤ ‖A x‖ + 2 ‖B‖ ‖x‖`; and conjugation by `e^{isB}`, which does not conserve `A`, meets
only `[B, [A, B]]`, which is bounded when `A` is of second order in the momenta and `B` a
multiplication operator, as in lattice gauge theory.

The commutators are those of linear maps `A₀` and `B₀` of the core. On the domain of `A` with the
graph norm, a Banach space, the operator `B` is bounded, and so is the extension of `-i [A, B]`
(`ManyBody.UnitaryFlow.IsCommutator`); the exponentials of `B` on that space give the derivatives.

For a bounded `A` the core is the whole space
(`ManyBody.UnitaryFlow.isInvariantCore_boundedFlow`), and with `b = 0` the constants are those of
Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `prefactor.tex`, for two terms. The
bounds of any order and for any number of terms in a Banach algebra are in
`LGTLean/Net/ProductFormula/CommutatorScaling.lean`. For a diagonal operator `A` on `ℓ²` the
finitely supported vectors are a core (`ManyBody.UnitaryFlow.isInvariantCore_diagonalFlow`), and
`LGTLean/Net/ProductFormula/ChargeSteps.lean` gives the constants for an energy of charges.

The source treats bounded operators only. Bounds of this kind for unbounded operators are due to
Jahnke and Lubich, BIT Numer. Math. 40 (2000) 735. This file mentions no gauge theory and belongs in
QICLean.
-/

open Filter Topology NormedSpace
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### Two elementary estimates -/

theorem _root_.LinearIsometry.map_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : F →ₗᵢ[ℂ] F) (r : ℝ) (x : F) : T (r • x) = r • T x :=
  (T.toLinearMap.restrictScalars ℝ).map_smul r x

/-- A curve whose derivative is at most `K |s|ⁿ` for `s` between `0` and `t` moves by at most
`K |t|ⁿ⁺¹ / (n + 1)`. -/
theorem _root_.norm_sub_le_of_norm_deriv_le_pow_of_mem {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : ℝ → F} {K t : ℝ} {n : ℕ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.uIcc 0 t, ‖f' s‖ ≤ K * |s| ^ n) :
    ‖f t - f 0‖ ≤ K / (n + 1) * |t| ^ (n + 1) := by
  have h1 : ∀ u : ℝ, HasDerivAt (fun u ↦ f (u * t) - f 0) (t • f' (u * t)) u := fun u ↦ by
    have h := HasDerivAt.scomp_of_eq (h := fun u : ℝ ↦ u * t) u (hf (u * t))
      ((hasDerivAt_id u).mul_const t) rfl
    simpa [Function.comp_def] using h.sub_const (f 0)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun u ↦ f (u * t) - f 0) (f' := fun u ↦ t • f' (u * t))
    (B := fun u ↦ K * |t| ^ (n + 1) * (u ^ (n + 1) / (n + 1)))
    (B' := fun u ↦ K * |t| ^ (n + 1) * u ^ n)
    (fun u _ ↦ (h1 u).continuousAt.continuousWithinAt) (fun u _ ↦ (h1 u).hasDerivWithinAt)
    (by simp) (fun u ↦ by
      refine (((hasDerivAt_pow (n + 1) u).div_const _).const_mul _).congr_deriv ?_
      push_cast
      field_simp) (fun u hu ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hf' (u * t) ?_) (abs_nonneg t)).trans_eq ?_
      · rcases le_total 0 t with ht | ht
        · rw [Set.uIcc_of_le ht]
          exact ⟨mul_nonneg hu.1 ht, mul_le_of_le_one_left ht hu.2.le⟩
        · rw [Set.uIcc_of_ge ht]
          exact ⟨by nlinarith [hu.2.le], mul_nonpos_of_nonneg_of_nonpos hu.1 ht⟩
      · rw [abs_mul, abs_of_nonneg hu.1]
        ring) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_mul, one_pow] at h
  exact h.trans_eq (by ring)

/-- A curve whose derivative is at most `K |s|ⁿ` moves by at most `K |t|ⁿ⁺¹ / (n + 1)`. -/
theorem _root_.norm_sub_le_of_norm_deriv_le_pow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : ℝ → F} {K t : ℝ} {n : ℕ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, |s| ≤ |t| → ‖f' s‖ ≤ K * |s| ^ n) :
    ‖f t - f 0‖ ≤ K / (n + 1) * |t| ^ (n + 1) :=
  norm_sub_le_of_norm_deriv_le_pow_of_mem hf fun s hs ↦
    hf' s (by simpa using Set.abs_sub_left_of_mem_uIcc hs)

/-- **Telescoping along the exact path.** If `S` does not increase distances, the error of `N` steps
is at most `N` times the largest error of a step on the vectors of the exact path. -/
theorem _root_.norm_iterate_sub_iterate_le {F : Type*} [SeminormedAddCommGroup F] {S R : F → F}
    (hS : ∀ x y, ‖S x - S y‖ ≤ ‖x - y‖) (x : F) {ε : ℝ} (N : ℕ)
    (h : ∀ j < N, ‖S (R^[j] x) - R (R^[j] x)‖ ≤ ε) : ‖S^[N] x - R^[N] x‖ ≤ N * ε := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := (hS (S^[N] x) (R^[N] x)).trans (ih fun j hj ↦ h j (by omega))
    have h2 := h N (by omega)
    have h3 := norm_add_le (S (S^[N] x) - S (R^[N] x)) (S (R^[N] x) - R (R^[N] x))
    rw [sub_add_sub_cancel] at h3
    push_cast
    linarith

/-! ### The unitary group of a bounded operator -/

variable (E) in
/-- The constant unitary group. -/
def trivialFlow : UnitaryFlow E where
  toFun _ := LinearIsometry.id
  map_zero' _ := rfl
  map_add' _ _ _ := rfl
  continuous' _ := continuous_const

section Bounded

variable [CompleteSpace E] {B : E →L[ℂ] E} (hB : (B : E →ₗ[ℂ] E).IsSymmetric)

variable (B) in
/-- **The unitary group `e^{-itB}`** of a bounded symmetric operator `B`. -/
def boundedFlow : UnitaryFlow E := (trivialFlow E).perturb B hB

/-- For bounded operators the evolution generated by `A + B` is `e^{-it(A + B)}`. -/
theorem perturb_boundedFlow {A : E →L[ℂ] E} (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (h : ((A + B : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric) :
    (boundedFlow A hA).perturb B hB = boundedFlow (A + B) h :=
  ((trivialFlow E).perturb_add hA hB h).symm

theorem hasDerivAt_boundedFlow (x : E) (t : ℝ) :
    HasDerivAt (fun t ↦ boundedFlow B hB t x) (-Complex.I • B (boundedFlow B hB t x)) t :=
  (trivialFlow E).hasDerivAt_perturb hB x t

theorem mem_generatorGraph_boundedFlow (x : E) :
    (x, -Complex.I • B x) ∈ (boundedFlow B hB).generatorGraph := by
  have h := hasDerivAt_boundedFlow hB x 0
  rwa [UnitaryFlow.map_zero] at h

/-- The exponential of an operator applied to a differentiable curve. -/
theorem hasDerivAt_exp_smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (X : F →L[ℂ] F) {f : ℝ → F} {w : F} {s : ℝ} (hf : HasDerivAt f w s) :
    HasDerivAt (fun s : ℝ ↦ exp (s • X) (f s)) (exp (s • X) (X (f s) + w)) s := by
  have h1 := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X s)
  refine (h1.clm_apply hf).congr_deriv ?_
  rw [map_add]
  rfl

/-- The group `e^{-itB}` is given by the exponential series. -/
theorem boundedFlow_apply (t : ℝ) (x : E) :
    boundedFlow B hB t x = exp (t • (-Complex.I • B)) x := by
  set W := boundedFlow B hB
  have h1 : ∀ s, HasDerivAt (fun s : ℝ ↦ exp (s • (Complex.I • B)) (W s x)) 0 s := fun s ↦ by
    refine (hasDerivAt_exp_smul_apply (Complex.I • B)
      (hasDerivAt_boundedFlow hB x s)).congr_deriv ?_
    simp only [smul_apply, neg_smul]
    rw [add_neg_cancel, map_zero]
  have h3 : exp (t • (Complex.I • B)) (W t x) = x := by
    rw [is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt) (fun s ↦ (h1 s).deriv) t 0]
    simp
  have h4 : exp (t • (-Complex.I • B)) * exp (t • (Complex.I • B)) = 1 := by
    have h := ProductFormula.exp_neg_smul_mul_exp_smul (Complex.I • B) t
    rwa [neg_smul, ← smul_neg, ← neg_smul] at h
  rw [← h3, ← mul_apply_eq_comp, h4, h3]
  rfl

end Bounded

/-! ### First order, along the path of a state -/

section Path

variable [CompleteSpace E] (V : UnitaryFlow E) {B : E →L[ℂ] E}
  (hB : (B : E →ₗ[ℂ] E).IsSymmetric)

/-- **One step of the first-order formula, for any state.** Let `U` be the evolution generated by
`A + B`, with `V t = e^{-itA}` arbitrary and `B` bounded. If
`‖e^{-isA} B e^{isA} U(s) x - B U(s) x‖ ≤ K |s|` for `|s| ≤ |t|`, then
`‖e^{-itA} e^{-itB} x - U(t) x‖ ≤ K t² / 2`. Neither the domain of `A` nor a commutator is
mentioned. -/
theorem norm_lieStep_sub_perturb_le (x : E) {t K : ℝ}
    (hK : ∀ s, |s| ≤ |t| → ‖V s (B (V (-s) (V.perturb B hB s x))) - B (V.perturb B hB s x)‖ ≤
      K * |s|) :
    ‖V t (boundedFlow B hB t x) - V.perturb B hB t x‖ ≤ K / 2 * |t| ^ 2 := by
  set U := V.perturb B hB
  set W := boundedFlow B hB
  have h1 : ∀ s, HasDerivAt (fun s ↦ W (-1 * s) (V (-s) (U s x)))
      (W (-1 * s) ((-1 : ℝ) • (-Complex.I • B (V (-s) (U s x))) +
        V.interaction (B : E →ₗ[ℂ] E) s (V (-s) (U s x)))) s := fun s ↦
    hasDerivAt_apply_comp (V.hasDerivAt_perturb hB x s) (mem_generatorGraph_boundedFlow hB _) (-1)
  have h2 := norm_sub_le_of_norm_deriv_le_pow (K := K) (t := t) (n := 1) h1 fun s hs ↦ by
    rw [(W _).norm_map, pow_one]
    refine le_trans (le_of_eq ?_) (hK s hs)
    rw [← (V s).norm_map, interaction_apply, V.apply_neg_apply, neg_one_smul, map_add, map_neg,
      map_smul, map_smul, V.apply_neg_apply, ContinuousLinearMap.coe_coe, neg_smul, neg_smul,
      neg_neg, ← sub_eq_add_neg, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  simp only [neg_one_mul, neg_zero, UnitaryFlow.map_zero] at h2
  have h3 : V t (W t (W (-t) (V (-t) (U t x)) - x)) = U t x - V t (W t x) := by
    rw [map_sub, map_sub, W.apply_neg_apply, V.apply_neg_apply]
  rw [norm_sub_rev, ← h3, (V t).norm_map, (W t).norm_map]
  norm_num at h2 ⊢
  exact h2

omit [CompleteSpace E] in
/-- The times of the steps lie between `0` and `t`. -/
theorem _root_.abs_add_mul_div_le {s t : ℝ} {j N : ℕ} (hj : j < N) (hs : |s| ≤ |t / N|) :
    |s + j * (t / N)| ≤ |t| := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  calc |s + j * (t / N)| ≤ |s| + |j * (t / N)| := abs_add_le _ _
    _ ≤ |t / N| + j * |t / N| := by rw [abs_mul, Nat.abs_cast]; gcongr
    _ = (j + 1) * |t / N| := by ring
    _ ≤ N * |t / N| := by gcongr
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

/-- **`N` steps of the first-order formula, for any state.** If
`‖e^{-irA} B e^{irA} U(s) x - B U(s) x‖ ≤ K |r|` along the exact path `U(s) x`, `|s| ≤ |t|`, then
`‖(e^{-itA/N} e^{-itB/N})^N x - U(t) x‖ ≤ K t² / (2 N)`. -/
theorem norm_lieStep_iterate_sub_perturb_le (x : E) {K : ℝ} (t : ℝ)
    (hK : ∀ r s, |s| ≤ |t| →
      ‖V r (B (V (-r) (V.perturb B hB s x))) - B (V.perturb B hB s x)‖ ≤ K * |r|)
    {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ V (t / N) (boundedFlow B hB (t / N) y))^[N] x - V.perturb B hB t x‖ ≤
      K / 2 * (|t| ^ 2 / N) := by
  have h1 := norm_iterate_sub_iterate_le
    (S := fun y ↦ V (t / N) (boundedFlow B hB (t / N) y)) (R := V.perturb B hB (t / N))
    (fun y z ↦ by rw [← map_sub, ← map_sub, (V _).norm_map, (boundedFlow B hB _).norm_map]) x N
    (ε := K / 2 * |t / N| ^ 2) fun j hj ↦ by
      refine V.norm_lieStep_sub_perturb_le hB _ fun s hs ↦ ?_
      rw [iterate_apply, ← UnitaryFlow.map_add]
      exact hK s _ (abs_add_mul_div_le hj hs)
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [iterate_apply, mul_div_cancel₀ _ hN'] at h1
  refine h1.trans_eq ?_
  rw [abs_div, Nat.abs_cast]
  field_simp

end Path

/-! ### The commutator as an operator on the graph -/

section Commutator

variable {V : UnitaryFlow E}

/-- The unitary group on the graph of its generator. -/
def applyGraph (V : UnitaryFlow E) (t : ℝ) (z : V.generatorGraph) : V.generatorGraph :=
  ⟨(V t z.val.1, V t z.val.2), apply_mem_generatorGraph z.property t⟩

/-- An element of the graph is determined by its first component. -/
theorem graph_ext {z w : V.generatorGraph} (h : z.val.1 = w.val.1) : z = w := by
  refine Subtype.ext (Prod.ext h (snd_eq_of_mem (V := V) (x := z.val.1) z.property ?_))
  rw [h]
  exact w.property

/-- **The operator `C` is the commutator** `-i [A, B]`, defined on the domain of `A` with the graph
norm: `B` maps the domain to itself and `-i A B x = B (-i A x) + C x`. -/
def IsCommutator (V : UnitaryFlow E) (B : E →L[ℂ] E) (C : V.generatorGraph →L[ℂ] E) : Prop :=
  ∀ z : V.generatorGraph, (B z.val.1, B z.val.2 + C z) ∈ V.generatorGraph

theorem continuous_applyGraph (t : ℝ) : Continuous (V.applyGraph t) :=
  Continuous.subtype_mk (by fun_prop) _

section Core

variable [CompleteSpace E] {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : M →ₗ[ℂ] E}
  {A₀ B₀ : Module.End ℂ M} (h : V.IsInvariantCore ι A₀) {B : E →L[ℂ] E}
  (hι : ∀ m, B (ι m) = ι (B₀ m))

include hι in
/-- **A commutator that is relatively bounded on an invariant core extends to the domain.** -/
theorem IsInvariantCore.exists_isCommutator {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ m, ‖ι (⁅A₀, B₀⁆ m)‖ ≤ a * ‖ι m‖ + b * ‖ι (A₀ m)‖) :
    ∃ C : V.generatorGraph →L[ℂ] E, V.IsCommutator B C ∧
      (∀ m, C (h.toGraph m) = -Complex.I • ι (⁅A₀, B₀⁆ m)) ∧
      ∀ z, ‖C z‖ ≤ a * ‖z.val.1‖ + b * ‖z.val.2‖ := by
  have hd := h.denseRange_toGraph
  have h2 : ∀ m, ‖(-Complex.I • ι ∘ₗ ⁅A₀, B₀⁆) m‖ ≤
      a * ‖(h.toGraph m).val.1‖ + b * ‖(h.toGraph m).val.2‖ := fun m ↦ by
    rw [h.toGraph_fst, h.toGraph_snd]
    simpa [norm_smul] using h1 m
  have h3 : ∀ m, ‖(-Complex.I • ι ∘ₗ ⁅A₀, B₀⁆) m‖ ≤ (a + b) * ‖h.toGraph m‖ := fun m ↦ by
    refine (h2 m).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) ha)
      (mul_le_mul_of_nonneg_left (norm_snd_le _) hb)
  set C := (-Complex.I • ι ∘ₗ ⁅A₀, B₀⁆).extendOfNorm h.toGraph with hC
  have h4 : ∀ m, C (h.toGraph m) = -Complex.I • ι (⁅A₀, B₀⁆ m) := fun m ↦
    LinearMap.extendOfNorm_eq hd ⟨_, h3⟩ m
  refine ⟨C, fun z ↦ ?_, h4, fun z ↦ ?_⟩
  · refine hd.induction_on (p := fun z ↦ (B z.val.1, B z.val.2 + C z) ∈ V.generatorGraph) z
      (V.isClosed_generatorGraph.preimage (by fun_prop)) fun m ↦ ?_
    rw [h.toGraph_fst, h.toGraph_snd, h4]
    convert h.mem_graph (B₀ m) using 2
    · exact hι m
    · rw [map_smul, hι, ← smul_add, ← map_add, Ring.lie_def]
      simp
  · refine hd.induction_on (p := fun z ↦ ‖C z‖ ≤ a * ‖z.val.1‖ + b * ‖z.val.2‖) z
      (isClosed_le (by fun_prop) (by fun_prop)) fun m ↦ ?_
    rw [h4]
    simpa using h2 m

/-- A curve in a subspace is differentiable if it is in the ambient space. -/
theorem hasDerivAt_of_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S : Submodule ℂ F} {f : ℝ → S} {w : S} {s : ℝ}
    (hf : HasDerivAt (fun s ↦ (f s : F)) (w : F) s) : HasDerivAt f w s := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  rw [tendsto_subtype_rng]
  refine hf.congr fun u ↦ ?_
  simp [slope_def_module]

/-- A bound of the commutator on the core holds on the domain. The bound is any continuous function
of the graph norm. -/
theorem IsInvariantCore.norm_commutator_le {C : V.generatorGraph →L[ℂ] E}
    (hC : ∀ m, C (h.toGraph m) = -Complex.I • ι (⁅A₀, B₀⁆ m)) {p : V.generatorGraph → ℝ}
    (hp : Continuous p) (h1 : ∀ m, ‖ι (⁅A₀, B₀⁆ m)‖ ≤ p (h.toGraph m)) (z : V.generatorGraph) :
    ‖C z‖ ≤ p z := by
  refine h.denseRange_toGraph.induction_on (p := fun z ↦ ‖C z‖ ≤ p z) z
    (isClosed_le (by fun_prop) hp) fun m ↦ ?_
  rw [hC, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact h1 m

/-- **The second commutator bounds the variation of the first**: if `‖[A, [A, B]] φ‖ ≤ p(φ)` on the
core, with `p` continuous in the graph norm and invariant under `e^{-irA}`, then
`‖e^{-irA} C e^{irA} φ - C φ‖ ≤ p(φ) |r|` on the whole domain. -/
theorem IsInvariantCore.norm_conj_commutator_sub_le {C : V.generatorGraph →L[ℂ] E}
    (hC : ∀ m, C (h.toGraph m) = -Complex.I • ι (⁅A₀, B₀⁆ m)) {p : V.generatorGraph → ℝ}
    (hp : Continuous p) (hpV : ∀ r z, p (V.applyGraph r z) = p z)
    (h3 : ∀ m, ‖ι (⁅A₀, ⁅A₀, B₀⁆⁆ m)‖ ≤ p (h.toGraph m)) (r : ℝ) (z : V.generatorGraph) :
    ‖V r (C (V.applyGraph (-r) z)) - C z‖ ≤ p z * |r| := by
  refine h.denseRange_toGraph.induction_on
    (p := fun z ↦ ‖V r (C (V.applyGraph (-r) z)) - C z‖ ≤ p z * |r|) z
    (isClosed_le ?_ (by fun_prop)) fun m ↦ ?_
  · have := continuous_applyGraph (V := V) (-r)
    fun_prop
  have h4 : ∀ s, ∃ w, HasDerivAt (fun s ↦ V (1 * s) (C (V.applyGraph (-1 * s) (h.toGraph m)))) w s ∧
      ‖w‖ ≤ p (h.toGraph m) := fun s ↦ by
    obtain ⟨m', h5, h6⟩ := h.exists_apply_eq (-1 * s) m
    have h7 : V.applyGraph (-1 * s) (h.toGraph m) = h.toGraph m' := graph_ext h5
    have h8 : V.applyGraph (-1 * s) (h.toGraph (-Complex.I • A₀ m)) =
        h.toGraph (-Complex.I • A₀ m') := graph_ext (by
      change V (-1 * s) (ι (-Complex.I • A₀ m)) = ι (-Complex.I • A₀ m')
      rw [map_smul, map_smul, h6, map_smul])
    have h9 : HasDerivAt (fun s ↦ V.applyGraph (-1 * s) (h.toGraph m))
        ((-1 : ℝ) • V.applyGraph (-1 * s) (h.toGraph (-Complex.I • A₀ m))) s := by
      refine hasDerivAt_of_coe ?_
      have h10 := fun m ↦ hasDerivAt_apply_comp (V := V) (hasDerivAt_const s (ι m))
        (h.mem_graph m) (-1)
      have h11 := (h10 m).prodMk (h10 (-Complex.I • A₀ m))
      simp only [add_zero] at h11
      refine (h11.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      · refine Prod.ext ?_ ?_
        · change _ = (-1 : ℝ) • V (-1 * s) (ι (-Complex.I • A₀ m))
          simp only [map_smul ι, neg_one_smul, map_neg]
        · change _ = (-1 : ℝ) • V (-1 * s) (-Complex.I • ι (A₀ (-Complex.I • A₀ m)))
          simp only [neg_one_smul, map_neg]
      · refine Prod.ext rfl ?_
        change V (-1 * s) (-Complex.I • ι (A₀ m)) = V (-1 * s) (ι (-Complex.I • A₀ m))
        rw [map_smul ι]
    have h11 := (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h9
    have h12 := hasDerivAt_apply_comp (V := V) (v := -Complex.I • ι (A₀ (-Complex.I • ⁅A₀, B₀⁆ m')))
      h11 (by
        convert h.mem_graph (-Complex.I • ⁅A₀, B₀⁆ m') using 2
        change C (V.applyGraph (-1 * s) (h.toGraph m)) = _
        rw [h7, hC, map_smul]) 1
    refine ⟨_, h12, ?_⟩
    rw [(V _).norm_map]
    have h13 := h3 m'
    rw [← h7, hpV] at h13
    refine le_trans (le_of_eq ?_) h13
    rw [← norm_neg]
    congr 1
    rw [Ring.lie_def A₀ ⁅A₀, B₀⁆, ContinuousLinearMap.coe_restrictScalars', neg_one_smul, map_neg,
      h8, hC]
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [map_smul, one_smul, map_sub, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    abel
  choose w h5 h6 using h4
  have h7 := norm_sub_le_of_norm_deriv_le_pow (n := 0) (t := r) h5 fun s _ ↦ by
    rw [pow_zero, mul_one]
    exact h6 s
  simp only [CharP.cast_eq_zero, zero_add, div_one, pow_one, one_mul, neg_one_mul, neg_zero,
    UnitaryFlow.map_zero] at h7
  have h8 : V.applyGraph 0 (h.toGraph m) = h.toGraph m := graph_ext (V.map_zero _)
  rwa [h8] at h7

include hι in
/-- A bound of the commutator of `B` with `[A, B]` on the core holds on the whole domain. -/
theorem IsInvariantCore.norm_lie_commutator_le {C : V.generatorGraph →L[ℂ] E}
    (hCB : V.IsCommutator B C) (hC : ∀ m, C (h.toGraph m) = -Complex.I • ι (⁅A₀, B₀⁆ m))
    {p : V.generatorGraph → ℝ} (hp : Continuous p)
    (h2 : ∀ m, ‖ι (⁅B₀, ⁅A₀, B₀⁆⁆ m)‖ ≤ p (h.toGraph m)) (z : V.generatorGraph) :
    ‖B (C z) - C ⟨_, hCB z⟩‖ ≤ p z := by
  have hcont : Continuous fun z : V.generatorGraph ↦ (⟨_, hCB z⟩ : V.generatorGraph) :=
    Continuous.subtype_mk (by fun_prop) _
  refine h.denseRange_toGraph.induction_on
    (p := fun z ↦ ‖B (C z) - C ⟨_, hCB z⟩‖ ≤ p z) z
    (isClosed_le (by fun_prop) (by fun_prop)) fun m ↦ ?_
  have h3 : (⟨_, hCB (h.toGraph m)⟩ : V.generatorGraph) = h.toGraph (B₀ m) := graph_ext (hι m)
  rw [h3, hC, hC, map_smul, hι, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
    ← map_sub]
  exact h2 m

end Core

variable {B : E →L[ℂ] E} {C : V.generatorGraph →L[ℂ] E}

/-- The derivative of `e^{-irA} B e^{irA}` on the domain is `e^{-irA} C e^{irA}`. -/
theorem IsCommutator.hasDerivAt_conj (hC : V.IsCommutator B C) (z : V.generatorGraph) (r : ℝ) :
    HasDerivAt (fun r ↦ V r (B (V (-r) z.val.1))) (V r (C (V.applyGraph (-r) z))) r := by
  have h1 := hasDerivAt_apply_comp (V := V) (hasDerivAt_const r z.val.1) z.property (-1)
  have h2 := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h1
  have h3 := hasDerivAt_apply_comp (V := V) h2 (hC (V.applyGraph (-1 * r) z)) 1
  simp only [neg_one_mul, one_mul, one_smul, neg_one_smul, add_zero, map_neg,
    ContinuousLinearMap.coe_restrictScalars', Function.comp_apply] at h3
  refine h3.congr_deriv (congrArg _ ?_)
  change B (V (-r) z.val.2) + C (V.applyGraph (-r) z) + -B (V (-r) z.val.2) = _
  abel

/-- **First order in the group**: `‖e^{-irA} B e^{irA} x - B x‖ ≤ |r| p(x)` if `‖[A, B] x‖ ≤ p(x)`
on the domain, with `p` invariant under `e^{-irA}`. -/
theorem IsCommutator.norm_conj_sub_le (hC : V.IsCommutator B C) {p : V.generatorGraph → ℝ}
    (hpV : ∀ r z, p (V.applyGraph r z) = p z) (h1 : ∀ z, ‖C z‖ ≤ p z) (z : V.generatorGraph)
    (r : ℝ) : ‖V r (B (V (-r) z.val.1)) - B z.val.1‖ ≤ p z * |r| := by
  have h := norm_sub_le_of_norm_deriv_le_pow (n := 0) (t := r) (K := p z)
    (hC.hasDerivAt_conj z) fun s _ ↦ by
      rw [(V s).norm_map, pow_zero, mul_one]
      exact (h1 _).trans_eq (hpV _ _)
  simpa using h

/-- **Second order in the group**: `‖e^{-irA} B e^{irA} x - B x - r C x‖ ≤ K r² / 2`, if the
conjugates of the commutator `C` vary by at most `K |r|` on `x`. -/
theorem IsCommutator.norm_conj_sub_sub_le (hC : V.IsCommutator B C) {K : ℝ} (z : V.generatorGraph)
    (h3 : ∀ r, ‖V r (C (V.applyGraph (-r) z)) - C z‖ ≤ K * |r|) (r : ℝ) :
    ‖V r (B (V (-r) z.val.1)) - B z.val.1 - r • C z‖ ≤ K / 2 * |r| ^ 2 := by
  have h := norm_sub_le_of_norm_deriv_le_pow (n := 1) (t := r) (K := K)
    (fun s ↦ (hC.hasDerivAt_conj z s).fun_sub ((hasDerivAt_id s).smul_const (C z))) fun s _ ↦ by
      rw [one_smul, pow_one]
      exact h3 s
  simp only [id, zero_smul, sub_zero, neg_zero, UnitaryFlow.map_zero] at h
  norm_num at h ⊢
  rwa [sub_right_comm] at h

/-! ### Conjugating `A` by the exponential of `B` -/

/-- The operator `B` on the domain of `A` with the graph norm. -/
def IsCommutator.lift (hC : V.IsCommutator B C) : V.generatorGraph →L[ℂ] V.generatorGraph :=
  ((B ∘L ContinuousLinearMap.fst ℂ E E ∘L V.generatorGraph.subtypeL).prod
    (B ∘L ContinuousLinearMap.snd ℂ E E ∘L V.generatorGraph.subtypeL + C)).codRestrict _ hC

theorem IsCommutator.lift_apply (hC : V.IsCommutator B C) (z : V.generatorGraph) :
    hC.lift z = ⟨_, hC z⟩ := rfl

/-- `e^{isB}` on the domain of `A` with the graph norm. -/
def IsCommutator.expGraph (hC : V.IsCommutator B C) (z : V.generatorGraph) (s : ℝ) :
    V.generatorGraph := exp (s • (Complex.I • hC.lift)) z

theorem IsCommutator.expGraph_zero (hC : V.IsCommutator B C) (z : V.generatorGraph) :
    hC.expGraph z 0 = z := by
  simp [expGraph]

variable [CompleteSpace E]

theorem IsCommutator.hasDerivAt_expGraph (hC : V.IsCommutator B C) (z : V.generatorGraph) (s : ℝ) :
    HasDerivAt (hC.expGraph z) (Complex.I • hC.lift (hC.expGraph z s)) s := by
  refine (hasDerivAt_exp_smul_apply (Complex.I • hC.lift) (hasDerivAt_const s z)).congr_deriv ?_
  rw [add_zero, ← mul_apply_eq_comp,
    (((Commute.refl (Complex.I • hC.lift)).smul_left s).exp_left).eq]
  rfl

theorem IsCommutator.hasDerivAt_expGraph_fst (hC : V.IsCommutator B C) (z : V.generatorGraph)
    (s : ℝ) : HasDerivAt (fun s ↦ (hC.expGraph z s).val.1)
      (Complex.I • B (hC.expGraph z s).val.1) s :=
  ((ContinuousLinearMap.fst ℂ E E ∘L V.generatorGraph.subtypeL).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt s (hC.hasDerivAt_expGraph z s)

theorem IsCommutator.hasDerivAt_expGraph_snd (hC : V.IsCommutator B C) (z : V.generatorGraph)
    (s : ℝ) : HasDerivAt (fun s ↦ (hC.expGraph z s).val.2)
      (Complex.I • (B (hC.expGraph z s).val.2 + C (hC.expGraph z s))) s :=
  ((ContinuousLinearMap.snd ℂ E E ∘L V.generatorGraph.subtypeL).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt s (hC.hasDerivAt_expGraph z s)

variable (hB : (B : E →ₗ[ℂ] E).IsSymmetric)

/-- The product rule for `e^{-isB}` applied to a curve. -/
theorem hasDerivAt_boundedFlow_comp {f : ℝ → E} {w : E} {s : ℝ} (hf : HasDerivAt f w s) :
    HasDerivAt (fun s ↦ boundedFlow B hB s (f s)) (boundedFlow B hB s (w - Complex.I • B (f s)))
      s := by
  have h := hasDerivAt_apply_comp hf (mem_generatorGraph_boundedFlow hB (f s)) 1
  simp only [one_mul, one_smul] at h
  refine h.congr_deriv (congrArg _ ?_)
  rw [neg_smul]
  abel

/-- `e^{isB}` on the domain is the restriction of `e^{isB}`. -/
theorem IsCommutator.boundedFlow_expGraph_fst (hC : V.IsCommutator B C) (z : V.generatorGraph)
    (s : ℝ) : boundedFlow B hB s (hC.expGraph z s).val.1 = z.val.1 := by
  have h1 : ∀ s, HasDerivAt (fun s ↦ boundedFlow B hB s (hC.expGraph z s).val.1) 0 s := fun s ↦ by
    refine (hasDerivAt_boundedFlow_comp hB (hC.hasDerivAt_expGraph_fst z s)).congr_deriv ?_
    rw [sub_self, map_zero]
  rw [is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt) (fun s ↦ (h1 s).deriv) s 0,
    hC.expGraph_zero, UnitaryFlow.map_zero]

/-- **Conjugating `A` by `e^{-isB}`, to second order, seen by a functional.** Let `Λ` be a
real-linear functional, for example the first variation of an expectation value. If
`Λ e^{-iuB} [B, C] e^{iuB} x` is bounded by `K` for `u` between `0` and `s`, then
`e^{-isB} (-iA) e^{isB} x = -iA x + i s C x` up to an error on which `Λ` is at most `K s² / 2`. -/
theorem IsCommutator.norm_apply_boundedFlow_expGraph_snd_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Λ : E →L[ℝ] F) (hC : V.IsCommutator B C) {K : ℝ}
    (z : V.generatorGraph) (s : ℝ)
    (h2 : ∀ u ∈ Set.uIcc 0 s, ‖Λ (boundedFlow B hB u
      (B (C (hC.expGraph z u)) - C ⟨_, hC (hC.expGraph z u)⟩))‖ ≤ K) :
    ‖Λ (boundedFlow B hB s (hC.expGraph z s).val.2 - z.val.2 - s • (Complex.I • C z))‖ ≤
      K / 2 * |s| ^ 2 := by
  set W := boundedFlow B hB
  set k := hC.expGraph z with hk
  have h3 : ∀ s, HasDerivAt (fun s ↦ W s (k s).val.2) (W s (Complex.I • C (k s))) s := fun s ↦ by
    refine (hasDerivAt_boundedFlow_comp hB (hC.hasDerivAt_expGraph_snd z s)).congr_deriv
      (congrArg _ ?_)
    rw [smul_add]
    abel
  have h4 : ∀ s, HasDerivAt (fun s ↦ W s (Complex.I • C (k s)))
      (W s (B (C (k s)) - C ⟨_, hC (k s)⟩)) s := fun s ↦ by
    have h5 := ((C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hC.hasDerivAt_expGraph z s)).const_smul Complex.I
    refine (hasDerivAt_boundedFlow_comp hB h5).congr_deriv (congrArg _ ?_)
    change Complex.I • C (Complex.I • hC.lift (k s)) - Complex.I • B (Complex.I • C (k s)) = _
    rw [map_smul, map_smul, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul,
      hC.lift_apply]
    abel
  have h6 : ∀ v ∈ Set.uIcc 0 s, ‖Λ (W v (Complex.I • C (k v)) - Complex.I • C z)‖ ≤ K * |v| := by
    intro v hv
    have h := norm_sub_le_of_norm_deriv_le_pow_of_mem (n := 0) (t := v) (K := K)
      (fun u ↦ Λ.hasFDerivAt.comp_hasDerivAt u (h4 u)) fun u hu ↦ by
        rw [pow_zero, mul_one]
        exact h2 u (Set.uIcc_subset_uIcc Set.left_mem_uIcc hv hu)
    simpa [hk, hC.expGraph_zero] using h
  have h7 := norm_sub_le_of_norm_deriv_le_pow_of_mem (n := 1) (t := s) (K := K)
    (fun s ↦ Λ.hasFDerivAt.comp_hasDerivAt s
      ((h3 s).fun_sub ((hasDerivAt_id s).smul_const (Complex.I • C z)))) fun u hu ↦ by
      rw [one_smul, pow_one]
      exact h6 u hu
  simp only [Function.comp_apply, ← map_sub, id, zero_smul, sub_zero, UnitaryFlow.map_zero, hk,
    hC.expGraph_zero] at h7
  norm_num at h7 ⊢
  rwa [sub_right_comm] at h7

/-- **Conjugating `A` by `e^{-isB}`, to second order**: if `[B, [A, B]]` is bounded by `K` on the
vectors `e^{iuB} x`, `|u| ≤ |s|`, then `e^{-isB} (-iA) e^{isB} x = -iA x + i s C x` up to an error
at most `K s² / 2`. -/
theorem IsCommutator.norm_boundedFlow_expGraph_snd_sub_le (hC : V.IsCommutator B C) {K : ℝ}
    (z : V.generatorGraph) (s : ℝ)
    (h2 : ∀ u, |u| ≤ |s| →
      ‖B (C (hC.expGraph z u)) - C ⟨_, hC (hC.expGraph z u)⟩‖ ≤ K) :
    ‖boundedFlow B hB s (hC.expGraph z s).val.2 - z.val.2 - s • (Complex.I • C z)‖ ≤
      K / 2 * |s| ^ 2 :=
  hC.norm_apply_boundedFlow_expGraph_snd_sub_le hB (.id ℝ E) z s fun u hu ↦
    ((boundedFlow B hB u).norm_map _).trans_le
      (h2 u (by simpa using Set.abs_sub_left_of_mem_uIcc hu))

end Commutator

/-! ### Second order -/

section Strang

variable {V : UnitaryFlow E} [CompleteSpace E] {B : E →L[ℂ] E}
  {C : V.generatorGraph →L[ℂ] E} (hB : (B : E →ₗ[ℂ] E).IsSymmetric)

/-- **The derivative of the symmetric step in the interaction picture.** With
`y = e^{isA/2} U(s) x` and `r = -s/2`, the derivative of `e^{isA/2} e^{isB} e^{isA/2} U(s) x` is
`e^{isA/2} e^{isB} (-P/2 - iQ)`, where `P` is the remainder of second order of
`e^{-isB} (-iA) e^{isB} y` and `Q` that of `e^{-irA} B e^{irA} y`. -/
theorem IsCommutator.hasDerivAt_strangStep (hC : V.IsCommutator B C) (x : E) (s : ℝ)
    (z : V.generatorGraph) (hz : z.val.1 = V (-(1 / 2) * s) (V.perturb B hB s x)) :
    HasDerivAt (fun s ↦ V (-(1 / 2) * s) (boundedFlow B hB (-1 * s)
        (V (-(1 / 2) * s) (V.perturb B hB s x))))
      (V (-(1 / 2) * s) (boundedFlow B hB (-1 * s)
        ((-(1 / 2) : ℝ) • (boundedFlow B hB s (hC.expGraph z s).val.2 - z.val.2 -
            s • (Complex.I • C z)) -
          Complex.I • (V (-(1 / 2) * s) (B (V (-(-(1 / 2) * s)) z.val.1)) - B z.val.1 -
            (-(1 / 2) * s) • C z)))) s := by
  set U := V.perturb B hB with hU
  set W := boundedFlow B hB with hW
  set ω := V (-(-(1 / 2) * s)) z.val.2 with hωd
  have hUs : V (-(-(1 / 2) * s)) z.val.1 = U s x := by rw [hz, V.neg_apply_apply]
  have hω : (U s x, ω) ∈ V.generatorGraph := by
    rw [← hUs]; exact apply_mem_generatorGraph z.property _
  have hz2 : z.val.2 = V (-(1 / 2) * s) ω := by rw [hωd, V.apply_neg_apply]
  have hUd : HasDerivAt (fun s ↦ U s x) (ω - Complex.I • B (U s x)) s :=
    hasDerivAt_of_apply_mem (mem_generatorGraph_perturb hB hω)
  have h5 := hasDerivAt_apply_comp (hasDerivAt_apply_comp hUd hω (-(1 / 2)))
    (mem_generatorGraph_boundedFlow hB _) (-1)
  have h6 : W (-1 * s) (V (-(1 / 2) * s) (U s x)) = (hC.expGraph z s).val.1 := by
    rw [← hz, ← hC.boundedFlow_expGraph_fst hB z s, neg_one_mul, W.neg_apply_apply]
  have h7 := hasDerivAt_apply_comp (V := V) h5 (v := (hC.expGraph z s).val.2) (by
    rw [← hW, h6]
    exact (hC.expGraph z s).property) (-(1 / 2))
  refine h7.congr_deriv (congrArg _ ?_)
  rw [hUs]
  have h8 : ∀ {p q : E}, W s p = q → p = W (-1 * s) q := fun h ↦ by
    rw [← h, neg_one_mul, W.neg_apply_apply]
  refine h8 ?_
  rw [← hz, map_add, LinearIsometry.map_real_smul, neg_one_mul, W.apply_neg_apply,
    map_add, map_sub, LinearIsometry.map_real_smul, ← hz2, map_smul]
  module

/-- **One step of the symmetric formula.** Let `C = -i [A, B]` on the domain of `A`, with
`‖[B, [A, B]] φ‖ ≤ p₂(φ)` and `‖[A, [A, B]] φ‖ ≤ p₁(φ)` in the form of `h2` and `h3`, and `p₁`
invariant under `e^{-irA}`. If `p₁ ≤ K₁` on the exact path `U(s) x`, `|s| ≤ |t|`, and `p₂ ≤ K₂` on
the vectors `e^{iuB} e^{isA/2} U(s) x`, `|u| ≤ |s| ≤ |t|`, then the error of the step is at most
`(K₂ / 12 + K₁ / 24) |t|³`. -/
theorem IsCommutator.norm_strangStep_sub_perturb_le (hC : V.IsCommutator B C)
    {p₁ p₂ : V.generatorGraph → ℝ} {K₁ K₂ : ℝ} (h2 : ∀ z, ‖B (C z) - C ⟨_, hC z⟩‖ ≤ p₂ z)
    (h3 : ∀ z r, ‖V r (C (V.applyGraph (-r) z)) - C z‖ ≤ p₁ z * |r|)
    (hpV : ∀ r z, p₁ (V.applyGraph r z) = p₁ z) {x v : E} (hx : (x, v) ∈ V.generatorGraph) (t : ℝ)
    (hK₁ : ∀ (z : V.generatorGraph) (s : ℝ), |s| ≤ |t| → z.val.1 = V.perturb B hB s x → p₁ z ≤ K₁)
    (hK₂ : ∀ (z : V.generatorGraph) (s u : ℝ), |s| ≤ |t| → |u| ≤ |s| →
      boundedFlow B hB u z.val.1 = V (-(1 / 2) * s) (V.perturb B hB s x) → p₂ z ≤ K₂) :
    ‖V (t / 2) (boundedFlow B hB t (V (t / 2) x)) - V.perturb B hB t x‖ ≤
      (K₂ / 12 + K₁ / 24) * |t| ^ 3 := by
  have hR := fun s ↦ exists_perturb_mem_generatorGraph hB hx s
  set U := V.perturb B hB with hU
  set W := boundedFlow B hB with hW
  choose ω hω _ using hR
  set y : ℝ → V.generatorGraph := fun s ↦ V.applyGraph (-(1 / 2) * s) ⟨_, hω s⟩ with hy
  have hy1 : ∀ s, (y s).val.1 = V (-(1 / 2) * s) (U s x) := fun s ↦ rfl
  have h8 := norm_sub_le_of_norm_deriv_le_pow (n := 2) (t := t) (K := K₂ / 4 + K₁ / 8)
    (fun s ↦ hC.hasDerivAt_strangStep hB x s (y s) (hy1 s)) fun s hs ↦ by
      rw [(V _).norm_map, (boundedFlow B hB _).norm_map]
      have h9 := hC.norm_boundedFlow_expGraph_snd_sub_le hB (y s) s (K := K₂) fun u hu ↦
        (h2 _).trans (hK₂ _ s u hs hu (hC.boundedFlow_expGraph_fst hB (y s) u))
      have h10 := hC.norm_conj_sub_sub_le (y s) (h3 (y s)) (-(1 / 2) * s)
      have h13 : p₁ (y s) ≤ K₁ := (hpV _ _).trans_le (hK₁ _ s hs rfl)
      set P := W s (hC.expGraph (y s) s).val.2 - (y s).val.2 - s • (Complex.I • C (y s)) with hP
      set Q := V (-(1 / 2) * s) (B (V (-(-(1 / 2) * s)) (y s).val.1)) - B (y s).val.1 -
        (-(1 / 2) * s) • C (y s) with hQ
      have h15 := norm_sub_le ((-(1 / 2) : ℝ) • P) (Complex.I • Q)
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul] at h15
      have h16 : |-(1 / 2) * s| ^ 2 = |s| ^ 2 / 4 := by rw [sq_abs, sq_abs]; ring
      rw [h16] at h10
      have h18 : ‖(-(1 / 2) : ℝ)‖ = 1 / 2 := by norm_num
      rw [h18] at h15
      have h19 : p₁ (y s) / 2 * (|s| ^ 2 / 4) ≤ K₁ / 2 * (|s| ^ 2 / 4) := by gcongr
      linarith
  have h20 : ‖V (t / 2) (W t (V (t / 2) x)) - U t x‖ =
      ‖V (-(1 / 2) * t) (W (-1 * t) (V (-(1 / 2) * t) (U t x))) - x‖ := by
    have e : -(1 / 2) * t = -(t / 2) := by ring
    rw [norm_sub_rev, ← (V (-(1 / 2) * t)).norm_map, ← (W (-1 * t)).norm_map,
      ← (V (-(1 / 2) * t)).norm_map, map_sub, map_sub, map_sub, e, neg_one_mul, V.neg_apply_apply,
      W.neg_apply_apply, V.neg_apply_apply]
  rw [h20]
  simp only [mul_zero, UnitaryFlow.map_zero] at h8
  refine h8.trans_eq ?_
  push_cast
  ring

/-- **`N` steps of the symmetric formula**, with the notation of
`ManyBody.UnitaryFlow.IsCommutator.norm_strangStep_sub_perturb_le`. -/
theorem IsCommutator.norm_strangStep_iterate_sub_perturb_le (hC : V.IsCommutator B C)
    {p₁ p₂ : V.generatorGraph → ℝ} {K₁ K₂ : ℝ} (h2 : ∀ z, ‖B (C z) - C ⟨_, hC z⟩‖ ≤ p₂ z)
    (h3 : ∀ z r, ‖V r (C (V.applyGraph (-r) z)) - C z‖ ≤ p₁ z * |r|)
    (hpV : ∀ r z, p₁ (V.applyGraph r z) = p₁ z) {x v : E} (hx : (x, v) ∈ V.generatorGraph) (t : ℝ)
    (hK₁ : ∀ (z : V.generatorGraph) (s : ℝ), |s| ≤ |t| → z.val.1 = V.perturb B hB s x → p₁ z ≤ K₁)
    (hK₂ : ∀ (z : V.generatorGraph) (s r u : ℝ), |s| ≤ |t| → |u| ≤ |t| →
      boundedFlow B hB u z.val.1 = V r (V.perturb B hB s x) → p₂ z ≤ K₂) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ V (t / N / 2) (boundedFlow B hB (t / N) (V (t / N / 2) y)))^[N] x -
        V.perturb B hB t x‖ ≤ (K₂ / 12 + K₁ / 24) * (|t| ^ 3 / N ^ 2) := by
  have h1 := norm_iterate_sub_iterate_le
    (S := fun y ↦ V (t / N / 2) (boundedFlow B hB (t / N) (V (t / N / 2) y)))
    (R := V.perturb B hB (t / N))
    (fun y z ↦ by
      rw [← map_sub, ← map_sub, ← map_sub, (V _).norm_map, (boundedFlow B hB _).norm_map,
        (V _).norm_map]) x N
    (ε := (K₂ / 12 + K₁ / 24) * |t / N| ^ 3) fun j hj ↦ by
      rw [iterate_apply]
      obtain ⟨w, hw, -⟩ := exists_perturb_mem_generatorGraph hB hx (j * (t / N))
      refine hC.norm_strangStep_sub_perturb_le hB h2 h3 hpV hw (t / N) (fun z s hs hz ↦ ?_)
        fun z s u hs hu hz ↦ ?_ <;> rw [← UnitaryFlow.map_add] at hz
      · exact hK₁ z _ (abs_add_mul_div_le hj hs) hz
      · refine hK₂ z _ _ u (abs_add_mul_div_le hj hs) ((hu.trans hs).trans ?_) hz
        rw [abs_div, Nat.abs_cast]
        exact div_le_self (abs_nonneg t) (by exact_mod_cast hN)
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [iterate_apply, mul_div_cancel₀ _ hN'] at h1
  refine h1.trans_eq ?_
  rw [abs_div, Nat.abs_cast]
  field_simp

end Strang

/-! ### The bounds in terms of nested commutators on an invariant core -/

section Main

variable {V : UnitaryFlow E} [CompleteSpace E] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ι : M →ₗ[ℂ] E} {A₀ B₀ : Module.End ℂ M} (h : V.IsInvariantCore ι A₀) {B : E →L[ℂ] E}
  (hB : (B : E →ₗ[ℂ] E).IsSymmetric) (hι : ∀ m, B (ι m) = ι (B₀ m))

include h hι

/-- **The first-order product formula for an unbounded `A` and a bounded `B`.** Let
`V t = e^{-itA}` with an invariant core on which `B` acts and `‖[A, B] φ‖ ≤ a ‖φ‖ + b ‖A φ‖`. For
the evolution `U` generated by `A + B` and every `x` in the domain of `A`, with `v = -i A x`,
`‖(e^{-itA/N} e^{-itB/N})^N x - U(t) x‖ ≤ (a ‖x‖ + b (‖A x‖ + 2 ‖B‖ ‖x‖)) t² / (2 N)`. -/
theorem IsInvariantCore.norm_lieStep_iterate_sub_perturb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ m, ‖ι (⁅A₀, B₀⁆ m)‖ ≤ a * ‖ι m‖ + b * ‖ι (A₀ m)‖) {x v : E}
    (hx : (x, v) ∈ V.generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ V (t / N) (boundedFlow B hB (t / N) y))^[N] x - V.perturb B hB t x‖ ≤
      (a * ‖x‖ + b * (‖v‖ + 2 * ‖B‖ * ‖x‖)) / 2 * (|t| ^ 2 / N) := by
  obtain ⟨C, hC, -, h2⟩ := h.exists_isCommutator hι ha hb h1
  refine V.norm_lieStep_iterate_sub_perturb_le hB x t (fun r s _ ↦ ?_) hN
  obtain ⟨w, hw, hw'⟩ := exists_perturb_mem_generatorGraph hB hx s
  refine (hC.norm_conj_sub_le (fun r z ↦ ?_) h2 ⟨_, hw⟩ r).trans ?_
  · change a * ‖V r z.val.1‖ + b * ‖V r z.val.2‖ = _
    rw [(V _).norm_map, (V _).norm_map]
  dsimp only
  rw [(V.perturb B hB s).norm_map]
  gcongr

/-- **The symmetric second-order product formula for an unbounded `A` and a bounded `B`.** Let
`V t = e^{-itA}` with an invariant core on which `B` acts, `[A, B]` is relatively bounded by `A`,
`‖[B, [A, B]] φ‖ ≤ d ‖φ‖` and `‖[A, [A, B]] φ‖ ≤ a ‖φ‖ + b ‖A φ‖`. For the evolution `U` generated
by `A + B` and every `x` in the domain of `A`, with `v = -i A x`,
`‖(e^{-itA/2N} e^{-itB/N} e^{-itA/2N})^N x - U(t) x‖ ≤
  (d ‖x‖ / 12 + (a ‖x‖ + b (‖A x‖ + 2 ‖B‖ ‖x‖)) / 24) |t|³ / N²`. -/
theorem IsInvariantCore.norm_strangStep_iterate_sub_perturb_le
    (h1 : ∃ a b : ℝ, ∀ m, ‖ι (⁅A₀, B₀⁆ m)‖ ≤ a * ‖ι m‖ + b * ‖ι (A₀ m)‖) {d : ℝ}
    (h2 : ∀ m, ‖ι (⁅B₀, ⁅A₀, B₀⁆⁆ m)‖ ≤ d * ‖ι m‖) {a b : ℝ} (hb : 0 ≤ b)
    (h3 : ∀ m, ‖ι (⁅A₀, ⁅A₀, B₀⁆⁆ m)‖ ≤ a * ‖ι m‖ + b * ‖ι (A₀ m)‖) {x v : E}
    (hx : (x, v) ∈ V.generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ V (t / N / 2) (boundedFlow B hB (t / N) (V (t / N / 2) y)))^[N] x -
        V.perturb B hB t x‖ ≤
      (d * ‖x‖ / 12 + (a * ‖x‖ + b * (‖v‖ + 2 * ‖B‖ * ‖x‖)) / 24) * (|t| ^ 3 / N ^ 2) := by
  obtain ⟨a', b', h1⟩ := h1
  obtain ⟨C, hC, hC', -⟩ := h.exists_isCommutator hι (abs_nonneg a') (abs_nonneg b') fun m ↦
    (h1 m).trans (by gcongr <;> exact le_abs_self _)
  have hpV : ∀ (r : ℝ) (z : V.generatorGraph),
      a * ‖(V.applyGraph r z).val.1‖ + b * ‖(V.applyGraph r z).val.2‖ =
        a * ‖z.val.1‖ + b * ‖z.val.2‖ := fun r z ↦ by
    change a * ‖V r z.val.1‖ + b * ‖V r z.val.2‖ = _
    rw [(V _).norm_map, (V _).norm_map]
  refine hC.norm_strangStep_iterate_sub_perturb_le hB
    (h.norm_lie_commutator_le hι hC hC' (p := fun z ↦ d * ‖z.val.1‖) (by fun_prop) h2)
    (fun z r ↦ h.norm_conj_commutator_sub_le hC'
      (p := fun z ↦ a * ‖z.val.1‖ + b * ‖z.val.2‖) (by fun_prop) hpV (fun m ↦ ?_) r z)
    hpV hx t (fun z s _ hz ↦ ?_) (fun z s r u _ _ hz ↦ le_of_eq ?_) hN
  · rw [h.toGraph_fst, h.toGraph_snd, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact h3 m
  · obtain ⟨w, hw, hw'⟩ := exists_perturb_mem_generatorGraph hB hx s
    have h4 : z.val.2 = w := snd_eq_of_mem z.property (by rw [hz]; exact hw)
    rw [h4, hz, (V.perturb B hB s).norm_map]
    gcongr
  · rw [← (boundedFlow B hB u).norm_map, hz, (V _).norm_map, (V.perturb B hB s).norm_map]

omit h hι in
/-- **For a bounded `A` the whole space is an invariant core**, so that the bounded case is the case
`b = 0`: the constants are `‖[A, B]‖ / 2` for the first order, and
`‖[B, [A, B]]‖ / 12 + ‖[A, [A, B]]‖ / 24` for the second. -/
theorem isInvariantCore_boundedFlow {A : E →L[ℂ] E} (hA : (A : E →ₗ[ℂ] E).IsSymmetric) :
    (boundedFlow A hA).IsInvariantCore LinearMap.id (A : E →ₗ[ℂ] E) where
  denseRange := Function.surjective_id.denseRange
  mem_graph := mem_generatorGraph_boundedFlow hA
  invariant _ _ := ⟨_, rfl⟩

end Main

end ManyBody.UnitaryFlow

/-! ### Diagonal operators -/

namespace ManyBody

open LGT
open scoped lp

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {ω : κ → ℝ}
  {D : Module.End ℂ M}

/-- **The finitely supported vectors are an invariant core of a diagonal operator** on the
square-summable functions. -/
theorem isInvariantCore_diagonalFlow (hD : ∀ k, D (b k) = (ω k : ℂ) • b k) :
    (diagonalFlow ω).IsInvariantCore (toL2 b) D where
  denseRange := denseRange_toL2 b
  mem_graph := isGeneratedBy_diagonalFlow hD
  invariant t m := by
    refine ⟨b.constr ℂ (fun k ↦ Complex.exp ((-(t * ω k) : ℝ) * Complex.I) • b k) m, ?_⟩
    have h : toL2 b ∘ₗ b.constr ℂ (fun k ↦ Complex.exp ((-(t * ω k) : ℝ) * Complex.I) • b k) =
        (diagonalFlow ω t).toLinearMap ∘ₗ toL2 b := b.ext fun k ↦ by
      simp only [LinearMap.comp_apply, b.constr_basis, map_smul, LinearIsometry.coe_toLinearMap,
        diagonalFlow_toL2_basis]
    exact LinearMap.congr_fun h m

end ManyBody

end
