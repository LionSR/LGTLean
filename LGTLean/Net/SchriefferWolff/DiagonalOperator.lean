/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Configurations
import LGTLean.Net.SchriefferWolff.UnboundedOperator
import LGTLean.Net.ProductFormula.Basic

/-!
# The expansion about an unbounded diagonal operator

Let `H = ω + Σ_a T_a` on a space with a basis indexed by configurations `κ`, with a real function
`ω`, bounded or not, and symmetric terms with `‖T_a‖ ≤ C_a` in the `ℓ²` norm of the coefficients
(`ManyBody.IsDiagonalAddTerms`): for instance a lattice Hamiltonian with unbounded electric or
bosonic occupation energies. On the Hilbert space `ℓ²(κ, ℂ)` it is the self-adjoint operator
`ω + V` with the domain of `ω` (`ManyBody.isSelfAdjoint_vadd_diagonalOperator`). Let `P` be the
projection onto the level `ω = c`, of any degeneracy, let all other values of `ω` have distance at
least `Δ` from `c`, and let `v = Σ_a C_a` with `5 v ≤ Δ`. Then:

* there are a unitary `U` and a bounded self-adjoint `B` with `P B = B P`, `‖B‖ ≤ (13 / 8) v`, such
  that `U (ω + V) U* = ω + B`; the eigenvectors of `H` for eigenvalues `z` with
  `|z - c| < Δ - (13 / 8) v` correspond to those of `c + P B P` on the level; and
  `‖P B P - (P V P - P V R V P)‖ ≤ (125 / 8) v³ / Δ²` with `R = (ω - c)⁻¹ (1 - P)`
  (`ManyBody.IsDiagonalAddTerms.exists_effective`);
* for a nondegenerate level `k₀` there is exactly one such eigenvalue `E`, with a one-dimensional
  eigenspace, and it is
  `ω(k₀) + ⟨k₀|V|k₀⟩ - Σ_{k ≠ k₀} |⟨k|V|k₀⟩|² / (ω(k) - ω(k₀))`
  up to `(125 / 8) v³ / Δ²` (`ManyBody.IsDiagonalAddTerms.exists_eigenvalue`); if `k₀` minimizes
  `ω`, it is the ground state energy (`ManyBody.IsDiagonalAddTerms.exists_groundState`).

The condition `5 v ≤ Δ` bounds the sum of all terms, so that it restricts the coupling in terms of
the size of the system; `LGTLean.Net.LocalSchriefferWolff` treats sums of local terms uniformly in
the size.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `Heff` and `H1`, lines 981 and 1003, for matrices and without the error
bounds.

## Main definitions

* `ManyBody.diagonalOperator` — multiplication by `ω`, with its maximal domain.
* `ManyBody.multiplication` — multiplication by a bounded function.
* `ManyBody.levelResolvent` — the reduced resolvent `(ω - c)⁻¹ (1 - P)`.
-/

open Finset
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

open LGT

variable {κ : Type*}

/-! ### Multiplication operators -/

/-- The norm of `ℓ²` is monotone in the absolute values of the coordinates. -/
theorem norm_le_mul_norm_of_forall {x y : ℓ²(κ, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖y k‖ ≤ C * ‖x k‖) : ‖y‖ ≤ C * ‖x‖ := by
  have h1 : ‖((C : ℂ) • x : ℓ²(κ, ℂ))‖ = C * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
  rw [← h1]
  refine lp.norm_mono (by simp) fun k ↦ (h k).trans_eq ?_
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]

/-- **Multiplication by a function bounded by `C`**, as a bounded operator on `ℓ²(κ, ℂ)`. -/
def multiplication (f : κ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ k, ‖f k‖ ≤ C) :
    ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ f k * x k, ((lp.memℓp x).const_smul (C : ℂ)).mono' fun k ↦ by
        rw [norm_mul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)⟩
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ mul_add (f k) (x k) (y k))
      map_smul' := fun a x ↦ lp.ext (funext fun k ↦ mul_left_comm (f k) a (x k)) }
    C fun x ↦ norm_le_mul_norm_of_forall hC fun k ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _))

@[simp]
theorem multiplication_apply {f : κ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ k, ‖f k‖ ≤ C)
    (x : ℓ²(κ, ℂ)) (k : κ) : multiplication f C hC hf x k = f k * x k :=
  rfl

/-- **Multiplication by a real function `ω`**, bounded or not, on `ℓ²(κ, ℂ)`, with the domain of
all `x` for which `ω x` is square-summable. -/
def diagonalOperator (ω : κ → ℝ) : ℓ²(κ, ℂ) →ₗ.[ℂ] ℓ²(κ, ℂ) :=
  Submodule.toLinearPMap
    { carrier := {z | ∀ k, z.2 k = ω k * z.1 k}
      zero_mem' := fun k ↦ (mul_zero _).symm
      add_mem' := fun {z w} hz hw k ↦ by
        change z.2 k + w.2 k = ω k * (z.1 k + w.1 k)
        rw [hz, hw, mul_add]
      smul_mem' := fun a z hz k ↦ by
        change a * z.2 k = ω k * (a * z.1 k)
        rw [hz, mul_left_comm] }

variable {ω : κ → ℝ}

theorem mem_graph_diagonalOperator {x y : ℓ²(κ, ℂ)} :
    (x, y) ∈ (diagonalOperator ω).graph ↔ ∀ k, y k = ω k * x k := by
  rw [diagonalOperator, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨x, y⟩ h (rfl : x = 0)
    exact lp.ext (funext fun k ↦ (h k).trans (mul_zero _))

section Basis

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- The vectors with finitely many coordinates are in the domain. -/
theorem toL2_mem_graph_diagonalOperator {D : Module.End ℂ M} (hD : ∀ k, D (b k) = (ω k : ℂ) • b k)
    (x : M) : (toL2 b x, toL2 b (D x)) ∈ (diagonalOperator ω).graph := by
  classical
  rw [mem_graph_diagonalOperator]
  intro k
  rw [toL2_apply, toL2_apply]
  induction b.mem_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [hD, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, Finsupp.add_apply, hy, hz, map_add,
      Finsupp.add_apply, mul_add]
  | smul a y _ hy => rw [map_smul, map_smul, Finsupp.smul_apply, hy, map_smul,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

end Basis

theorem dense_domain_diagonalOperator :
    Dense ((diagonalOperator ω).domain : Set ℓ²(κ, ℂ)) := by
  refine (denseRange_toL2 (Finsupp.basisSingleOne (R := ℂ) (ι := κ))).mono ?_
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph (toL2_mem_graph_diagonalOperator
    (D := (Finsupp.basisSingleOne (R := ℂ) (ι := κ)).constr ℂ
      fun k ↦ (ω k : ℂ) • Finsupp.basisSingleOne k)
    (fun k ↦ Module.Basis.constr_basis _ ℂ _ k) x)

/-- **Multiplication by a real function is self-adjoint** on its maximal domain. -/
theorem isSelfAdjoint_diagonalOperator (ω : κ → ℝ) : IsSelfAdjoint (diagonalOperator ω) := by
  classical
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨x, y⟩
  change _ ∈ ((diagonalOperator ω).adjoint).graph ↔ _
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint dense_domain_diagonalOperator,
    Submodule.mem_adjoint_iff]
  constructor
  · intro h
    rw [mem_graph_diagonalOperator]
    intro k
    have h1 := h (lp.single 2 k 1) ((ω k : ℂ) • lp.single 2 k 1)
      (mem_graph_diagonalOperator.mpr fun j ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = k
        · rw [hj]
        · rw [lp.single_apply_ne _ _ _ hj, mul_zero, mul_zero])
    rw [inner_smul_left, lp.inner_single_left, lp.inner_single_left, Complex.conj_ofReal,
      sub_eq_zero] at h1
    simpa using h1.symm
  · intro h u w huw
    rw [mem_graph_diagonalOperator] at h huw
    rw [sub_eq_zero, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    change ⟪w k, x k⟫_ℂ = ⟪u k, y k⟫_ℂ
    rw [h, huw, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]

/-- **The configurations with `|ω - c| ≤ r` separate the spectrum of `ω`** if `ω` has no value at
distance between `r` and `r + Δ` from `c`. -/
theorem isSpectralSeparation_diagonalOperator {c r Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ)
    (h : ∀ k, r < |ω k - c| → r + Δ ≤ |ω k - c|) :
    IsSpectralSeparation (diagonalOperator ω)
      (cutoffSpace fun k ↦ |ω k - c| ≤ r).starProjection c r Δ := by
  classical
  have hsub : ∀ {x y : ℓ²(κ, ℂ)}, (∀ k, y k = ω k * x k) → ∀ k,
      ‖(y - (c : ℂ) • x) k‖ = |ω k - c| * ‖x k‖ := fun hxy k ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, hxy, smul_eq_mul, ← sub_mul,
      norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun {x y} hxy ↦ ?_, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩ <;>
    rw [mem_graph_diagonalOperator] at hxy
  · rw [mem_graph_diagonalOperator]
    intro k
    rw [starProjection_cutoffSpace_apply, starProjection_cutoffSpace_apply, hxy]
    split_ifs
    · rfl
    · rw [mul_zero]
  · refine norm_le_mul_norm_of_forall hr fun k ↦ ?_
    rw [hsub hxy]
    by_cases hk : |ω k - c| ≤ r
    · gcongr
    · rw [← hx, starProjection_cutoffSpace_apply, ite_eq_right hk, norm_zero, mul_zero, mul_zero]
  · have hR : 0 < r + Δ := by positivity
    rw [← le_div_iff₀' hR, div_eq_inv_mul]
    refine norm_le_mul_norm_of_forall (inv_pos.mpr hR).le fun k ↦ ?_
    rw [hsub hxy, inv_mul_eq_div, le_div_iff₀ hR, mul_comm]
    by_cases hk : |ω k - c| ≤ r
    · have h1 := congrArg (fun z : ℓ²(κ, ℂ) ↦ z k) hx
      simp only [starProjection_cutoffSpace_apply, ite_eq_left hk] at h1
      rw [h1, lp.coeFn_zero, Pi.zero_apply, norm_zero, mul_zero, mul_zero]
    · gcongr
      exact h k (not_le.mp hk)

/-! ### A level and its reduced resolvent -/

variable {c Δ : ℝ}

/-- **The reduced resolvent** `(ω - c)⁻¹ (1 - P)`, with `P` the projection onto the level `ω = c`,
when all other values of `ω` have distance at least `Δ` from `c`. -/
def levelResolvent (ω : κ → ℝ) (c Δ : ℝ) (hΔ : 0 < Δ) (h : ∀ k, ω k ≠ c → Δ ≤ |ω k - c|) :
    ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  multiplication (fun k ↦ ((ω k - c)⁻¹ : ℝ)) Δ⁻¹ (inv_pos.mpr hΔ).le fun k ↦ by
    rw [Complex.norm_real, norm_inv, Real.norm_eq_abs]
    by_cases hk : ω k = c
    · rw [hk, sub_self, abs_zero, inv_zero]
      positivity
    · exact inv_anti₀ hΔ (h k hk)

theorem levelResolvent_apply (hΔ : 0 < Δ) (h : ∀ k, ω k ≠ c → Δ ≤ |ω k - c|) (x : ℓ²(κ, ℂ))
    (k : κ) : levelResolvent ω c Δ hΔ h x k = ((ω k - c)⁻¹ : ℝ) * x k :=
  rfl

/-- The projection onto the level `ω = c` separates the spectrum of `ω`. -/
theorem isSpectralSeparation_level (hΔ : 0 < Δ) (h : ∀ k, ω k ≠ c → Δ ≤ |ω k - c|) :
    IsSpectralSeparation (diagonalOperator ω) (cutoffSpace fun k ↦ ω k = c).starProjection
      c 0 Δ := by
  have h1 := isSpectralSeparation_diagonalOperator (ω := ω) (c := c) le_rfl hΔ fun k hk ↦ by
    rw [zero_add]
    exact h k fun h2 ↦ by simp [h2] at hk
  have h2 : (fun k ↦ |ω k - c| ≤ 0) = fun k ↦ ω k = c := funext fun k ↦ by
    rw [abs_nonpos_iff, sub_eq_zero]
  rwa [h2] at h1

theorem levelResolvent_spec (hΔ : 0 < Δ) (h : ∀ k, ω k ≠ c → Δ ≤ |ω k - c|) (x : ℓ²(κ, ℂ)) :
    (cutoffSpace fun k ↦ ω k = c).starProjection (levelResolvent ω c Δ hΔ h x) = 0 ∧
      (levelResolvent ω c Δ hΔ h x, x - (cutoffSpace fun k ↦ ω k = c).starProjection x +
        (c : ℂ) • levelResolvent ω c Δ hΔ h x) ∈ (diagonalOperator ω).graph := by
  classical
  refine ⟨lp.ext (funext fun k ↦ ?_), mem_graph_diagonalOperator.mpr fun k ↦ ?_⟩
  · rw [starProjection_cutoffSpace_apply, levelResolvent_apply]
    split_ifs with hk
    · rw [hk, sub_self, inv_zero, Complex.ofReal_zero, zero_mul]
      rfl
    · rfl
  · rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      starProjection_cutoffSpace_apply, levelResolvent_apply]
    split_ifs with hk
    · rw [hk, sub_self, sub_self, inv_zero, Complex.ofReal_zero, zero_mul, smul_zero, mul_zero,
        add_zero]
    · have h1 : (ω k : ℂ) - c ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hk)
      rw [sub_zero, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_sub]
      field_simp
      ring

/-! ### Diagonal operators with bounded terms -/

/-- A sum over the support of a combination of basis functions that are distinct where the
coefficients do not vanish. -/
theorem _root_.Finsupp.sum_support_sum_single {X Q : Type*} [Fintype Q] {s : Q → X} {a : Q → ℂ}
    (hs : Set.InjOn s {q | a q ≠ 0}) (w : X → ℝ) :
    ∑ k ∈ (∑ q, Finsupp.single (s q) (a q)).support,
        w k * ‖(∑ q, Finsupp.single (s q) (a q)) k‖ ^ 2 = ∑ q, w (s q) * ‖a q‖ ^ 2 := by
  classical
  set Q' := univ.filter fun q ↦ a q ≠ 0
  have h0 : ∑ q, Finsupp.single (s q) (a q) = ∑ q ∈ Q', Finsupp.single (s q) (a q) := by
    refine (sum_filter_of_ne (p := fun q ↦ a q ≠ 0) fun q _ hq h ↦ hq ?_).symm
    rw [h, Finsupp.single_zero]
  have hs' : Set.InjOn s Q' := fun q hq q' hq' h ↦
    hs (mem_filter.mp hq).right (mem_filter.mp hq').right h
  have h1 : ∀ q ∈ Q', (∑ q ∈ Q', Finsupp.single (s q) (a q)) (s q) = a q := fun q hq ↦ by
    rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem q hq fun q' hq' hne ↦
      Finsupp.single_eq_of_ne fun h ↦ hne (hs' hq' hq h.symm), Finsupp.single_eq_same]
  have h2 : ∀ k ∉ Q'.image s, (∑ q ∈ Q', Finsupp.single (s q) (a q)) k = 0 := fun k hk ↦ by
    rw [Finsupp.finsetSum_apply]
    refine sum_eq_zero fun q hq ↦ Finsupp.single_eq_of_ne fun h ↦ hk ?_
    rw [h]
    exact mem_image_of_mem s hq
  have h3 : (∑ q ∈ Q', Finsupp.single (s q) (a q)).support ⊆ Q'.image s := fun k hk ↦ by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (h2 k h)
  rw [h0, sum_subset h3 fun k _ hk ↦ by
    rw [Finsupp.notMem_support_iff.mp hk, norm_zero, zero_pow two_ne_zero, mul_zero],
    sum_image hs', sum_congr rfl fun q hq ↦ by rw [h1 q hq]]
  exact sum_filter_of_ne (p := fun q ↦ a q ≠ 0) fun q _ hq h ↦ hq (by
    rw [h, norm_zero, zero_pow two_ne_zero, mul_zero])

namespace IsDiagonalAddTerms

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {τ : Type*}
  [Fintype τ] {H : Module.End ℂ M} {T : τ → Module.End ℂ M} {C : τ → ℝ}
  (hH : IsDiagonalAddTerms b H ω T C)
include hH

/-- `ω + V` is self-adjoint on the domain of `ω`, for `V` the sum of the terms. -/
theorem isSelfAdjoint_vadd_diagonalOperator :
    IsSelfAdjoint ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω) :=
  (isSelfAdjoint_diagonalOperator ω).vadd (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (hH.isSymmetric_sum univ))

/-- The operator `ω + V` extends `H`. -/
theorem toL2_mem_graph (x : M) : (toL2 b x, toL2 b (H x)) ∈
    ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω).graph := by
  rw [LinearPMap.mem_graph_vadd_iff, ContinuousLinearMap.coe_coe,
    extendL2_toL2 (hH.isL2Bounded_sum univ), ← map_sub, ← LinearMap.sub_apply]
  refine toL2_mem_graph_diagonalOperator (fun k ↦ ?_) x
  rw [LinearMap.sub_apply, hH.apply_basis', add_sub_cancel_right]

/-- **The eigenvalues are real and at least `m - v`** if `ω ≥ m`. -/
theorem im_eq_zero_and_le_re {m : ℝ} (hm : ∀ k, m ≤ ω k) {z : ℂ} {x : ℓ²(κ, ℂ)} (hx0 : x ≠ 0)
    (hx : (x, z • x) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
      diagonalOperator ω).graph) : z.im = 0 ∧ m - ∑ a, C a ≤ z.re := by
  set V := extendL2 b (∑ a, T a)
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hVn : ‖V‖ ≤ ∑ a, C a := norm_extendL2_le (hH.sum_nonneg univ) (hH.isL2Bounded_sum univ)
  constructor
  · have h1 := hH.isSelfAdjoint_vadd_diagonalOperator.mem_graph_iff_inner.mp hx _ _ hx
    rw [inner_smul_left, inner_smul_right, hxx] at h1
    exact Complex.conj_eq_iff_im.mp
      (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne') h1)
  · rw [LinearPMap.mem_graph_vadd_iff, mem_graph_diagonalOperator] at hx
    have h1 : m * ‖x‖ ^ 2 ≤ (⟪x, z • x - V x⟫_ℂ).re := by
      have h2 := lp.hasSum_inner (𝕜 := ℂ) x (z • x - V x)
      have h3 := (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) x x)).mul_left m
      rw [hxx, Complex.ofReal_re] at h3
      refine hasSum_le (fun k ↦ ?_) h3 (Complex.hasSum_re h2)
      have h4 : (⟪x k, (z • x - V x) k⟫_ℂ).re = ω k * (⟪x k, x k⟫_ℂ).re := by
        rw [show (z • x - V x) k = ω k * x k from hx k, ← smul_eq_mul, inner_smul_right,
          Complex.re_ofReal_mul]
      rw [h4]
      exact mul_le_mul_of_nonneg_right (hm k) (inner_self_nonneg (𝕜 := ℂ) (x := x k))
    rw [inner_sub_right, inner_smul_right, hxx, Complex.sub_re, Complex.re_mul_ofReal] at h1
    have h2 : -(⟪x, V x⟫_ℂ).re ≤ (∑ a, C a) * ‖x‖ ^ 2 := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans ?_))
      calc ‖x‖ * ‖V x‖ ≤ ‖x‖ * ((∑ a, C a) * ‖x‖) := by
            gcongr
            exact (V.le_opNorm x).trans (by gcongr)
        _ = _ := by ring
    refine le_of_mul_le_mul_right ?_ hn
    linarith

/-- **The Schrieffer–Wolff transformation of a diagonal operator with bounded terms.** Let all
values of `ω` other than `c` have distance at least `Δ` from `c`, and let the terms have norms of
sum `v` with `5 v ≤ Δ`. There are a unitary `U` and a bounded self-adjoint `B` commuting with the
projection `P` onto the level `ω = c`, such that `U (ω + V) U* = ω + B` including the domains; the
eigenvectors of `ω + V` for eigenvalues `z` with `|z - c| < Δ - (13 / 8) v` are those of
`c + P B P` on the level, transported by `U`; and `P B P` is `P V P - P V R V P` up to
`(125 / 8) v³ / Δ²`. Source: arXiv:1105.0675, `Heff` and `H1`, lines 981 and 1003, for matrices
and without the bound. -/
theorem exists_effective (hΔ : 0 < Δ) (h : ∀ k, ω k ≠ c → Δ ≤ |ω k - c|)
    (hv : 5 * ∑ a, C a ≤ Δ) :
    ∃ U B : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), U ∈ unitary (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) ∧ IsSelfAdjoint B ∧
      ‖B‖ ≤ 13 / 8 * ∑ a, C a ∧ Commute (cutoffSpace fun k ↦ ω k = c).starProjection B ∧
      (∀ x y, (U x, U y) ∈ ((B : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω).graph ↔
        (x, y) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
          diagonalOperator ω).graph) ∧
      (∀ z : ℂ, ‖z - c‖ < Δ - 13 / 8 * ∑ a, C a → ∀ x,
        (x, z • x) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
            diagonalOperator ω).graph ↔
          U x ∈ cutoffSpace (fun k ↦ ω k = c) ∧ (c : ℂ) • U x + B (U x) = z • U x) ∧
      ‖(cutoffSpace fun k ↦ ω k = c).starProjection * B *
            (cutoffSpace fun k ↦ ω k = c).starProjection -
          ((cutoffSpace fun k ↦ ω k = c).starProjection * extendL2 b (∑ a, T a) *
              (cutoffSpace fun k ↦ ω k = c).starProjection -
            (cutoffSpace fun k ↦ ω k = c).starProjection * extendL2 b (∑ a, T a) *
              levelResolvent ω c Δ hΔ h * extendL2 b (∑ a, T a) *
                (cutoffSpace fun k ↦ ω k = c).starProjection)‖ ≤
        125 / 8 * (∑ a, C a) ^ 3 / Δ ^ 2 := by
  set K := cutoffSpace fun k ↦ ω k = c
  set P := K.starProjection
  set V := extendL2 b (∑ a, T a)
  set v := ∑ a, C a
  have hv0 : 0 ≤ v := hH.sum_nonneg univ
  have hVn : ‖V‖ ≤ v := norm_extendL2_le hv0 (hH.isL2Bounded_sum univ)
  have hV : IsSelfAdjoint V := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (hH.isSymmetric_sum univ)
  have hT := isSelfAdjoint_diagonalOperator ω
  have hp : IsStarProjection P := isStarProjection_starProjection
  have hs := isSpectralSeparation_level hΔ h
  obtain ⟨L, hL⟩ := hs.exists_derivationInverse hT hp le_rfl hΔ
  have hκ : 0 ≤ Δ⁻¹ := (inv_pos.mpr hΔ).le
  have hε : 5 * Δ⁻¹ * ‖V‖ * |(1 : ℝ)| ≤ 1 := by
    rw [abs_one, mul_one, mul_right_comm, ← div_eq_mul_inv, div_le_one hΔ]
    linarith
  have hδ := isSkewSymmetric_operatorDerivation hT
  have hS := SchriefferWolff.star_generatorSum hp hL hκ hε hδ hV
  have hpert : SchriefferWolff.perturbed (diagonalOperator ω) V 1 =
      (V : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω := by
    rw [SchriefferWolff.perturbed, Complex.ofReal_one, one_smul]
  have hBn := SchriefferWolff.norm_transformedPerturbation_le hp hL hκ hε
  have hBc := SchriefferWolff.commute_transformedPerturbation hp hL hκ hε
  have hgraph := @SchriefferWolff.mem_graph_exp_iff _ _ _ _ _ _ _ _ _ _ hT hV hp hL hκ hε
  have heig := @SchriefferWolff.eigenvector_iff _ _ _ _ _ _ _ _ _ _ hT hV hp hL hκ hε _ _ hs
  have hsecond := SchriefferWolff.norm_effectivePerturbation_sub_second_order_le hp hL hκ hε
  rw [SchriefferWolff.effectiveCoeff_two_eq_resolvent hT hp hL hΔ hs
    (levelResolvent_spec hΔ h)] at hsecond
  rw [hpert] at hgraph heig
  rw [abs_one, one_mul] at hBn hsecond heig
  rw [Complex.ofReal_one, one_smul, one_pow, one_smul, ← sub_eq_add_neg] at hsecond
  refine ⟨NormedSpace.exp (SchriefferWolff.generatorSum P L V 1),
    SchriefferWolff.transformedPerturbation P L V 1, ?_,
    SchriefferWolff.isSelfAdjoint_transformedPerturbation hp hL hκ hε hδ hV,
    hBn.trans (by gcongr), hBc, fun x y ↦ hgraph, fun z hz x ↦ ?_, ?_⟩
  · rw [Unitary.mem_iff, DirectRotation.star_exp hS]
    exact ⟨ProductFormula.exp_neg_mul_exp _, ProductFormula.exp_mul_exp_neg _⟩
  · rw [heig (hz.trans_le (by gcongr)), Submodule.starProjection_eq_self_iff]
    refine and_congr_right fun hx ↦ ?_
    set φ := NormedSpace.exp (SchriefferWolff.generatorSum P L V 1) x
    have h1 : P φ = φ := K.starProjection_eq_self_iff.mpr hx
    have h2 : SchriefferWolff.effectivePerturbation P L V 1 φ =
        SchriefferWolff.transformedPerturbation P L V 1 φ := by
      change P (SchriefferWolff.transformedPerturbation P L V 1 (P φ)) = _
      have h3 := congrArg (fun A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ A φ) hBc.eq
      change P (SchriefferWolff.transformedPerturbation P L V 1 φ) =
        SchriefferWolff.transformedPerturbation P L V 1 (P φ) at h3
      rw [h1, h3, h1]
    rw [h2]
  · refine hsecond.trans ?_
    rw [inv_pow, mul_right_comm, ← div_eq_mul_inv]
    gcongr

/-- **A nondegenerate level**, to second order with error bound: let `k₀` be a configuration such
that all others have `|ω(k) - ω(k₀)| ≥ Δ`, and let `5 v ≤ Δ` for the sum `v` of the bounds of the
terms. Then there is a real `E` such that `ω + V` has the eigenvalue `E`, with a one-dimensional
eigenspace, and no other eigenvalue `z` with `|z - ω(k₀)| < Δ - (13 / 8) v`, and
`E = ω(k₀) + ⟨k₀|V|k₀⟩ - Σ_{k ≠ k₀} |⟨k|V|k₀⟩|² / (ω(k) - ω(k₀))` up to `(125 / 8) v³ / Δ²`. The
sum runs over the finitely many configurations that occur in `V k₀`. -/
theorem exists_eigenvalue {k₀ : κ} (hΔ : 0 < Δ) (h : ∀ k, k ≠ k₀ → Δ ≤ |ω k - ω k₀|)
    (hv : 5 * ∑ a, C a ≤ Δ) :
    ∃ (E : ℝ) (x₀ : ℓ²(κ, ℂ)), x₀ ≠ 0 ∧
      (x₀, (E : ℂ) • x₀) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
        diagonalOperator ω).graph ∧
      (∀ z : ℂ, ‖z - ω k₀‖ < Δ - 13 / 8 * ∑ a, C a → ∀ x, x ≠ 0 →
        (x, z • x) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
          diagonalOperator ω).graph → z = E ∧ x ∈ Submodule.span ℂ {x₀}) ∧
      ‖(E : ℂ) - (ω k₀ + b.repr ((∑ a, T a) (b k₀)) k₀ -
          ∑ k ∈ (b.repr ((∑ a, T a) (b k₀))).support,
            ((ω k - ω k₀)⁻¹ * ‖b.repr ((∑ a, T a) (b k₀)) k‖ ^ 2 : ℝ))‖ ≤
        125 / 8 * (∑ a, C a) ^ 3 / Δ ^ 2 := by
  classical
  have h' : ∀ k, ω k ≠ ω k₀ → Δ ≤ |ω k - ω k₀| := fun k hk ↦ h k fun h1 ↦ hk (by rw [h1])
  have hk₀ : ∀ k, ω k = ω k₀ ↔ k = k₀ := fun k ↦ ⟨fun h1 ↦ by
    by_contra h2
    have h3 := h k h2
    rw [h1, sub_self, abs_zero] at h3
    exact absurd h3 (not_le.mpr hΔ), fun h1 ↦ by rw [h1]⟩
  obtain ⟨U, B, hU, hB, hBn, hBc, -, heig, hsec⟩ := hH.exists_effective hΔ h' hv
  have hbd := hH.isL2Bounded_sum univ
  have hv0 : 0 ≤ ∑ a, C a := hH.sum_nonneg univ
  set K := cutoffSpace fun k ↦ ω k = ω k₀
  set V := extendL2 b (∑ a, T a)
  set e₀ : ℓ²(κ, ℂ) := toL2 b (b k₀)
  have he₀ : ∀ k, e₀ k = if k = k₀ then 1 else 0 := fun k ↦ by
    change b.repr (b k₀) k = _
    rw [b.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hinner : ∀ x : ℓ²(κ, ℂ), ⟪e₀, x⟫_ℂ = x k₀ := fun x ↦ by
    rw [lp.inner_eq_tsum, tsum_eq_single k₀]
    · rw [he₀, ite_eq_left rfl]
      simp
    · intro k hk
      rw [he₀, ite_eq_right hk, inner_zero_left]
  have hen : ‖e₀‖ = 1 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₀
    rw [hinner, he₀, ite_eq_left rfl] at h1
    have h2 : ‖e₀‖ ^ 2 = 1 := Complex.ofReal_injective (by
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      exact h1.symm)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have heK : e₀ ∈ K := fun k hk ↦ by
    rw [he₀, ite_eq_right fun h1 ↦ hk ((hk₀ k).mpr h1)]
  have hKe : ∀ x ∈ K, x = x k₀ • e₀ := fun x hx ↦ lp.ext (funext fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, he₀]
    split_ifs with h1
    · rw [h1, smul_eq_mul, mul_one]
    · rw [smul_zero]
      exact hx k fun h2 ↦ h1 ((hk₀ k).mp h2))
  have hPe : K.starProjection e₀ = e₀ := K.starProjection_eq_self_iff.mpr heK
  -- the effective Hamiltonian on the level is a real number
  have hBK : B e₀ = B e₀ k₀ • e₀ := hKe _ (by
    rw [← K.starProjection_eq_self_iff]
    have h1 := congrArg (fun A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ A e₀) hBc.eq
    change K.starProjection (B e₀) = B (K.starProjection e₀) at h1
    rw [h1, hPe])
  have hreal : ((B e₀ k₀).re : ℂ) = B e₀ k₀ := by
    refine Complex.conj_eq_iff_re.mp ?_
    rw [← hinner, inner_conj_symm]
    exact hB.isSymmetric e₀ e₀
  have hBle : ‖B e₀ k₀‖ ≤ 13 / 8 * ∑ a, C a := by
    rw [← hinner]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hen, one_mul]
    exact (B.le_opNorm _).trans (by rw [hen, mul_one]; exact hBn)
  have hUU : ∀ x, U (star U x) = x := fun x ↦
    congrArg (fun A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ A x) (Unitary.mul_star_self_of_mem hU)
  have hUU' : ∀ x, star U (U x) = x := fun x ↦
    congrArg (fun A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) ↦ A x) (Unitary.star_mul_self_of_mem hU)
  have hE : ((ω k₀ + (B e₀ k₀).re : ℝ) : ℂ) = ω k₀ + B e₀ k₀ := by
    rw [Complex.ofReal_add, hreal]
  refine ⟨ω k₀ + (B e₀ k₀).re, star U e₀, fun h1 ↦ ?_, ?_, fun z hz x hx0 hx ↦ ?_, ?_⟩
  · have h2 := hUU e₀
    rw [h1, map_zero] at h2
    rw [← h2, norm_zero] at hen
    exact zero_ne_one hen
  · rw [hE, heig _ (by rw [add_sub_cancel_left]; linarith), hUU]
    exact ⟨heK, by rw [add_smul, ← hBK]⟩
  · obtain ⟨h1, h2⟩ := (heig z hz x).mp hx
    have h3 := hKe _ h1
    set a := U x k₀
    have ha : a ≠ 0 := fun h4 ↦ hx0 (by rw [← hUU' x, h3, h4, zero_smul, map_zero])
    constructor
    · rw [hE]
      have h4 := congrArg (fun y : ℓ²(κ, ℂ) ↦ y k₀) h2
      rw [h3, map_smul] at h4
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, he₀, ite_true,
        smul_eq_mul, mul_one] at h4
      refine mul_right_cancel₀ ha ?_
      rw [← h4]
      ring
    · rw [← hUU' x, h3, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · -- the second-order formula
    set R := levelResolvent ω (ω k₀) Δ hΔ h'
    have hVe : V e₀ = toL2 b ((∑ a, T a) (b k₀)) := extendL2_toL2 hbd _
    have hVs : IsSelfAdjoint V := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (hH.isSymmetric_sum univ)
    have hPk : ∀ x : ℓ²(κ, ℂ), K.starProjection x k₀ = x k₀ := fun x ↦ by
      rw [starProjection_cutoffSpace_apply, ite_eq_left rfl]
    have h1 : V (R (V e₀)) k₀ = ∑ k ∈ (b.repr ((∑ a, T a) (b k₀))).support,
        (((ω k - ω k₀)⁻¹ * ‖b.repr ((∑ a, T a) (b k₀)) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hinner]
      have h2 : ⟪e₀, V (R (V e₀))⟫_ℂ = ⟪V e₀, R (V e₀)⟫_ℂ := (hVs.isSymmetric _ _).symm
      rw [h2, lp.inner_eq_tsum, tsum_eq_sum]
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [levelResolvent_apply, hVe, toL2_apply, ← smul_eq_mul, inner_smul_right,
          inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      · intro k hk
        rw [hVe, toL2_apply, Finsupp.notMem_support_iff.mp hk, inner_zero_left]
    have h2 := (ContinuousLinearMap.le_opNorm _ e₀).trans
      (mul_le_mul_of_nonneg_right hsec (norm_nonneg e₀))
    rw [hen, mul_one] at h2
    refine le_trans ?_ ((lp.norm_apply_le_norm two_ne_zero _ k₀).trans h2)
    refine le_of_eq (congrArg norm ?_)
    change _ = K.starProjection (B (K.starProjection e₀)) k₀ -
      (K.starProjection (V (K.starProjection e₀)) k₀ -
        K.starProjection (V (R (V (K.starProjection e₀)))) k₀)
    rw [hE, hPe, hPk, hPk, hPk, h1, hVe, toL2_apply, Complex.ofReal_sum]
    ring

/-- **A nondegenerate ground level**, to second order with error bound. Let `ω(k) ≥ ω(k₀) + Δ` for
all configurations `k ≠ k₀`, let `V k₀ = Σ_q a_q |s_q⟩` with configurations `s_q ≠ k₀` that are
distinct where `a_q ≠ 0`, and let `5 v ≤ Δ` for the sum `v` of the bounds of the terms. Then
`ω + V` has a ground state, unique up to a factor, with energy
`E = ω(k₀) - Σ_q |a_q|² / (ω(s_q) - ω(k₀))` up to `(125 / 8) v³ / Δ²`, and every other eigenvalue
is at least `ω(k₀) + Δ - (13 / 8) v`. -/
theorem exists_groundState {k₀ : κ} (hΔ : 0 < Δ) (h : ∀ k, k ≠ k₀ → ω k₀ + Δ ≤ ω k)
    (hv : 5 * ∑ a, C a ≤ Δ) {Q : Type*} [Fintype Q] {s : Q → κ} {a : Q → ℂ}
    (hVk : (∑ a, T a) (b k₀) = ∑ q, a q • b (s q)) (hs : Set.InjOn s {q | a q ≠ 0})
    (hs₀ : ∀ q, a q ≠ 0 → s q ≠ k₀) :
    ∃ (E : ℝ) (x₀ : ℓ²(κ, ℂ)), x₀ ≠ 0 ∧
      (x₀, (E : ℂ) • x₀) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
        diagonalOperator ω).graph ∧
      E < ω k₀ + Δ - 13 / 8 * ∑ a, C a ∧
      (∀ (z : ℂ) (x : ℓ²(κ, ℂ)), x ≠ 0 →
        (x, z • x) ∈ ((extendL2 b (∑ a, T a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ
          diagonalOperator ω).graph →
          z.im = 0 ∧ (z = E ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ω k₀ + Δ - 13 / 8 * ∑ a, C a ≤ z.re)) ∧
      |E - (ω k₀ - ∑ q, ‖a q‖ ^ 2 / (ω (s q) - ω k₀))| ≤
        125 / 8 * (∑ a, C a) ^ 3 / Δ ^ 2 := by
  classical
  have hv0 : 0 ≤ ∑ a, C a := hH.sum_nonneg univ
  have hmin : ∀ k, ω k₀ ≤ ω k := fun k ↦ by
    by_cases hk : k = k₀
    · rw [hk]
    · linarith [h k hk]
  obtain ⟨E, x₀, h1, h2, h3, h4⟩ := hH.exists_eigenvalue hΔ
    (fun k hk ↦ (le_sub_iff_add_le'.mpr (h k hk)).trans (le_abs_self _)) hv
  have hvec : b.repr ((∑ a, T a) (b k₀)) = ∑ q, Finsupp.single (s q) (a q) := by
    rw [hVk, map_sum]
    exact sum_congr rfl fun q _ ↦ by rw [map_smul, b.repr_self, Finsupp.smul_single_one]
  have h0 : (∑ q, Finsupp.single (s q) (a q) : κ →₀ ℂ) k₀ = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine sum_eq_zero fun q _ ↦ ?_
    by_cases hq : a q = 0
    · rw [hq, Finsupp.single_zero, Finsupp.zero_apply]
    · exact Finsupp.single_eq_of_ne (hs₀ q hq).symm
  rw [hvec, h0,
    Finsupp.sum_support_sum_single hs fun k ↦ (ω k - ω k₀)⁻¹, add_zero, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
  simp only [inv_mul_eq_div] at h4
  have h5 : 125 / 8 * (∑ a, C a) ^ 3 / Δ ^ 2 ≤ 5 / 8 * ∑ a, C a := by
    rw [div_le_iff₀ (by positivity)]
    calc 125 / 8 * (∑ a, C a) ^ 3 = 5 / 8 * (∑ a, C a) * (5 * ∑ a, C a) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h6 : 0 ≤ ∑ q, ‖a q‖ ^ 2 / (ω (s q) - ω k₀) :=
    Finset.sum_nonneg fun q _ ↦ div_nonneg (by positivity) (sub_nonneg.mpr (hmin _))
  refine ⟨E, x₀, h1, h2, ?_, fun z x hx0 hx ↦ ?_, h4⟩
  · have h7 := (abs_le.mp h4).right
    linarith
  · obtain ⟨h8, h9⟩ := hH.im_eq_zero_and_le_re hmin hx0 hx
    refine ⟨h8, or_iff_not_imp_right.mpr fun h10 ↦ h3 z ?_ x hx0 hx⟩
    have h11 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h8)
    rw [h11, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

end IsDiagonalAddTerms

end ManyBody

end
