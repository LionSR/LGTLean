/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.EnergyBound
import LGTLean.Net.MatrixSelfAdjoint
import LGTLean.Net.StoneTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Propagation of exponential weights for rates that grow linearly

Let `H` be a symmetric operator on the finite combinations of a set of configurations, with a
self-adjoint closure and arbitrary diagonal, and let `U(t) = e^{-itH}`. Let `F ≥ 0` be a function of
the configurations, for example an occupation number or a sum of occupation numbers with weights
that decrease with the distance from a point. Suppose that every matrix element of `H` changes `F`
at most by one and that
```
Σ_j |H_jk| |F_j - F_k| ≤ γ F_k + β        for every configuration k
```
(`ManyBody.IsLinearRate`). This includes the hopping and the creation of pairs of bosons, whose
amplitudes grow like the first power of the occupation, and bounded terms, `γ = 0`. For functions
`s ≥ 0` and `p` on `[0, T]` with `s' ≤ -γ sinh s` and `p' ≥ β sinh s`,
```
‖e^{s(T) F} U(±T) x‖ ≤ e^{p(T) - p(0)} ‖e^{s(0) F} x‖
```
(`ManyBody.IsLinearRate.expWeight_le`). The exponent `s` decreases, but stays positive at all times.
`LGTLean/Net/Leakage/LinearRate.lean` draws the consequences for cutoffs.

*Proof.* The matrix elements of `H` between `e^{s F} x` and `e^{-s F} y` have the factors
`e^{s (F_j - F_k)}`, and only `sinh (s (F_j - F_k))` contributes to the derivative of the norm. As
`sinh (s d) ≤ d sinh s` for `0 ≤ d ≤ 1`, the Schur test bounds it by `2 sinh s (γ F + β)`, and the
term with `F` is cancelled by the derivative of `s`. To avoid unbounded weights the inequality is
derived for `min F R`, which satisfies the hypothesis with the same `γ` and `β` for `R ≥ 1`
(`ManyBody.IsLinearRate.min_const`). The quadratic form inequality holds on the finite combinations
and extends to the domain of the generator, because this is the closure of `H`.

The matrix elements may be replaced by blocks and their norms. For the blocks of a height with
values in `ℕ`, and `H` that connects neighbouring heights with norms `≤ g (n + 1) + c`, see
`ManyBody.IsLinearRate.of_levels`.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source. arXiv:2110.06942 assumes steps of norm at most `χ (n + 1)^r` with `r < 1`
(`eq:conditions_ham_general`, `main_quantum.tex`, lines 600–608); the case `r = 1` is outside its
hypotheses.

## Main definitions and results

* `ManyBody.IsLinearRate`, `ManyBody.IsLinearRate.of_entries`,
  `ManyBody.IsLinearRate.of_monomials`, `ManyBody.IsLinearRate.of_levels`
* `ManyBody.expWeight` — `‖e^{s F} x‖²`, with values in `[0, ∞]`
* `ManyBody.IsLinearRate.expWeight_le`
-/

open Filter Topology LGT NormedSpace
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace ManyBody

/-! ### Two inequalities -/

/-- `sinh (s d) ≤ d sinh s` for `0 ≤ d ≤ 1` and `0 ≤ s`. -/
theorem sinh_mul_le {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Real.sinh (s * d) ≤ d * Real.sinh s := by
  have h : MonotoneOn (fun u : ℝ ↦ d * Real.sinh u - Real.sinh (u * d)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have h1 : HasDerivAt (fun u : ℝ ↦ d * Real.sinh u - Real.sinh (u * d))
        (d * Real.cosh u - Real.cosh (u * d) * (1 * d)) u :=
      ((Real.hasDerivAt_sinh u).const_mul d).sub
        ((Real.hasDerivAt_sinh _).comp u ((hasDerivAt_id u).mul_const d))
    have hu0 : (0 : ℝ) < u := hu
    have h2 : Real.cosh (u * d) ≤ Real.cosh u := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_pos hu0]
      exact mul_le_of_le_one_right hu0.le hd1
    rw [h1.deriv]
    nlinarith
  have h1 := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simp only [Real.sinh_zero, mul_zero, zero_mul, sub_self] at h1
  linarith

/-- `|e^{2 s u} - e^{2 s v}| ≤ 2 sinh s |u - v| e^{s u} e^{s v}` for `|u - v| ≤ 1`. -/
theorem abs_exp_sub_exp_le {s u v : ℝ} (hs : 0 ≤ s) (h : |u - v| ≤ 1) :
    |Real.exp (2 * s * u) - Real.exp (2 * s * v)| ≤
      2 * Real.sinh s * |u - v| * (Real.exp (s * u) * Real.exp (s * v)) := by
  have h1 : Real.exp (2 * s * u) - Real.exp (2 * s * v) =
      2 * Real.sinh (s * (u - v)) * (Real.exp (s * u) * Real.exp (s * v)) := by
    rw [Real.sinh_eq, ← Real.exp_add]
    have e1 : 2 * s * u = s * (u - v) + (s * u + s * v) := by ring
    have e2 : 2 * s * v = -(s * (u - v)) + (s * u + s * v) := by ring
    rw [e1, e2, Real.exp_add, Real.exp_add (-(s * (u - v)))]
    ring
  rw [h1, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < Real.exp (s * u) * _),
    Real.abs_sinh, abs_mul, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [sinh_mul_le hs (abs_nonneg (u - v)) h]

/-- One pair of blocks in the Schur bound. -/
private theorem abs_exp_sub_exp_mul_le {s u v A m n q : ℝ} (hs : 0 ≤ s) (h : |u - v| ≤ 1)
    (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq : q ≤ n * (A * m)) :
    |Real.exp (2 * s * u) - Real.exp (2 * s * v)| * q ≤
      Real.sinh s * (A * |v - u| * (Real.exp (2 * s * u) * m ^ 2)) +
        Real.sinh s * (A * |u - v| * (Real.exp (2 * s * v) * n ^ 2)) := by
  have hc : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
  have e1 : ∀ x, Real.exp (2 * s * x) = Real.exp (s * x) ^ 2 := fun x ↦ by
    rw [sq, ← Real.exp_add]
    ring_nf
  calc _ ≤ 2 * Real.sinh s * |u - v| * (Real.exp (s * u) * Real.exp (s * v)) * (n * (A * m)) :=
        mul_le_mul (abs_exp_sub_exp_le hs h) hq hq0 (by positivity)
    _ = Real.sinh s * (A * |u - v|) *
        (2 * (Real.exp (s * u) * m) * (Real.exp (s * v) * n)) := by ring
    _ ≤ Real.sinh s * (A * |u - v|) *
        ((Real.exp (s * u) * m) ^ 2 + (Real.exp (s * v) * n) ^ 2) :=
        mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) (by positivity)
    _ = _ := by rw [e1 u, e1 v, abs_sub_comm v u]; ring

/-! ### The rate -/

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {B : Type*} {π : κ → B} {F : B → ℝ} {a : B → B → ℝ} {γ β : ℝ}

variable (b H π F a γ β) in
/-- **The rate of change of `F` under `H` is at most linear in `F`.** The basis is divided into
blocks by `π`, and `F ≥ 0` is a function of the block. The block of `H` from `i` to `j ≠ i` has norm
at most `a j i = a i j`. It changes `F` at most by one, and `∑_j a j i |F j - F i| ≤ γ F i + β`. The
diagonal blocks of `H` are arbitrary. For blocks with one configuration `a j i` is the modulus of a
matrix element, see `ManyBody.IsLinearRate.of_entries`. -/
structure IsLinearRate : Prop where
  nonneg (i : B) : 0 ≤ F i
  weight_nonneg (j i : B) : 0 ≤ a j i
  symm (j i : B) : a j i = a i j
  norm_le (j i : B) (h : j ≠ i) (x : M) :
    ‖toL2 b (blockPart b π j (H (blockPart b π i x)))‖ ≤ a j i * ‖toL2 b x‖
  abs_sub_le (j i : B) (h : a j i ≠ 0) : |F j - F i| ≤ 1
  sum_le (i : B) (s : Finset B) : ∑ j ∈ s, a j i * |F j - F i| ≤ γ * F i + β

theorem basisInner_blockPart (i : B) (x y : M) :
    basisInner b (blockPart b π i x) y = basisInner b x (blockPart b π i y) := by
  classical
  rw [basisInner_eq_sum b (Finset.subset_union_left (s₂ := (b.repr x).support)),
    basisInner_eq_sum b (Finset.subset_union_right (s₁ := (b.repr (blockPart b π i x)).support))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_blockPart, repr_blockPart]
  split_ifs <;> simp

namespace IsLinearRate

/-- The case of matrix elements. -/
theorem of_entries {F : κ → ℝ} (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y))
    (h0 : ∀ k, 0 ≤ F k) (h1 : ∀ k j, b.repr (H (b k)) j ≠ 0 → |F j - F k| ≤ 1)
    (h2 : ∀ k, ∑ j ∈ (b.repr (H (b k))).support, ‖b.repr (H (b k)) j‖ * |F j - F k| ≤
      γ * F k + β) :
    IsLinearRate b H id F (fun j k ↦ ‖b.repr (H (b k)) j‖) γ β where
  nonneg := h0
  weight_nonneg _ _ := norm_nonneg _
  symm := norm_repr_comm hH
  norm_le j k _ x := norm_blockPart_id_le j k x
  abs_sub_le j k h := h1 k j (norm_ne_zero_iff.mp h)
  sum_le k s := by
    classical
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left
      (s₂ := (b.repr (H (b k))).support)) fun _ _ _ ↦ by positivity).trans ?_
    refine ((Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_).symm).trans_le (h2 k)
    rw [Finsupp.notMem_support_iff.mp hj, norm_zero, zero_mul]

/-- **The case of a diagonal operator and monomial operators**: let
`H b_k = ω_k b_k + ∑_i a_{i,k} b_{σ_i k}`, let every step change `F` at most by one, and let
`∑_i |a_{i,k}| |F (σ_i k) - F k| ≤ γ F k + β`. The hopping of bosons, the creation of pairs and
the action of link operators on fluxes are of this form. -/
theorem of_monomials {ι : Type*} [Fintype ι] {ω : κ → ℂ} {c : ι → κ → ℂ} {σ : ι → κ → κ}
    {F : κ → ℝ} (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y))
    (hHb : ∀ k, H (b k) = ω k • b k + ∑ i, c i k • b (σ i k)) (h0 : ∀ k, 0 ≤ F k)
    (h1 : ∀ i k, c i k ≠ 0 → |F (σ i k) - F k| ≤ 1)
    (h2 : ∀ k, ∑ i, ‖c i k‖ * |F (σ i k) - F k| ≤ γ * F k + β) :
    IsLinearRate b H id F (fun j k ↦ ‖b.repr (H (b k)) j‖) γ β := by
  classical
  have h3 : ∀ k j, j ≠ k → b.repr (H (b k)) j = ∑ i, if σ i k = j then c i k else 0 :=
    fun k j h ↦ by
      rw [hHb, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, b.repr_self,
        Finsupp.single_eq_of_ne h, smul_zero, zero_add, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
  refine of_entries hH h0 (fun k j h ↦ ?_) fun k ↦ ?_
  · rcases eq_or_ne j k with rfl | hjk
    · simp
    rw [h3 k j hjk] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨rfl, h4⟩ := ite_ne_right_iff.mp hi
    exact h1 i k h4
  · refine le_trans ?_ (h2 k)
    calc _ ≤ ∑ j ∈ (b.repr (H (b k))).support, ∑ i,
          if σ i k = j then ‖c i k‖ * |F (σ i k) - F k| else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rcases eq_or_ne j k with rfl | hjk
          · rw [sub_self, abs_zero, mul_zero]
            exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
          rw [h3 k j hjk]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (abs_nonneg _)).trans_eq ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h
          · rw [h]
          · rw [norm_zero, zero_mul]
      _ ≤ _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · positivity

/-- **A tridiagonal Hamiltonian whose steps grow linearly**: let `f` be a height with values in `ℕ`,
let `H` connect only neighbouring heights, and let its part from the height `n` to `n + 1` have norm
at most `g (n + 1) + c`. Then the rate of change of `f` is at most `2 g f + (g + 2 c)`. The case
`g = 0` is that of bounded steps. -/
theorem of_levels {f : κ → ℕ} (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y))
    {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (h0 : ∀ m n, m ≠ n → m ≠ n + 1 → n ≠ m + 1 → ∀ x,
      blockPart b f m (H (blockPart b f n x)) = 0)
    (h1 : ∀ n x, ‖toL2 b (blockPart b f (n + 1) (H (blockPart b f n x)))‖ ≤
      (g * (n + 1) + c) * ‖toL2 b x‖) :
    IsLinearRate b H f (fun n ↦ (n : ℝ)) (fun m n ↦ (if m = n + 1 then g * (n + 1) + c else 0) +
      if n = m + 1 then g * (m + 1) + c else 0) (2 * g) (g + 2 * c) where
  nonneg n := Nat.cast_nonneg n
  weight_nonneg m n := by
    have : ∀ k : ℕ, 0 ≤ g * (k + 1) + c := fun k ↦ by positivity
    split_ifs
    · omega
    all_goals simp [this]
  symm m n := add_comm _ _
  norm_le m n hmn x := by
    rcases eq_or_ne m (n + 1) with rfl | h2
    · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      exact h1 n x
    rcases eq_or_ne n (m + 1) with rfl | h3
    · -- the step down is the adjoint of the step up
      rw [ite_eq_right (by omega), zero_add, ite_eq_left rfl]
      set z := blockPart b f m (H (blockPart b f (m + 1) x)) with hz
      have h4 : ⟪toL2 b z, toL2 b z⟫_ℂ =
          ⟪toL2 b x, toL2 b (blockPart b f (m + 1) (H (blockPart b f m z)))⟫_ℂ := by
        rw [inner_toL2, inner_toL2, basisInner_blockPart, hH, basisInner_blockPart]
      have h5 := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left (h1 m z) (norm_nonneg (toL2 b x)))
      rw [← h4, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq,
        ← mul_assoc, mul_comm ‖toL2 b x‖] at h5
      rcases (norm_nonneg (toL2 b z)).eq_or_lt with h6 | h6
      · rw [← h6]
        positivity
      · exact le_of_mul_le_mul_right h5 h6
    · rw [h0 m n hmn h2 h3, map_zero, norm_zero, ite_eq_right h2, ite_eq_right h3, add_zero,
        zero_mul]
  abs_sub_le m n h := by
    have h2 : m = n + 1 ∨ n = m + 1 := by
      by_contra h3
      rw [not_or] at h3
      exact h (by rw [ite_eq_right h3.1, ite_eq_right h3.2, add_zero])
    rcases h2 with rfl | rfl <;> simp
  sum_le n s := by
    have h2 : ∀ m : ℕ, ((if m = n + 1 then g * (n + 1) + c else 0) +
        if n = m + 1 then g * (m + 1) + c else 0) * |(m : ℝ) - n| =
          (if m = n + 1 then g * (n + 1) + c else 0) +
            if n = m + 1 then g * (m + 1) + c else 0 := fun m ↦ by
      by_cases h3 : m = n + 1
      · subst h3; simp
      by_cases h4 : n = m + 1
      · subst h4; simp
      · simp [h3, h4]
    have h3 : 0 ≤ g * n + c := by positivity
    simp only [h2, Finset.sum_add_distrib]
    have h4 : ∑ m ∈ s, (if m = n + 1 then g * (n + 1) + c else 0) ≤ g * (n + 1) + c := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    have h5 : ∑ m ∈ s, (if n = m + 1 then g * (m + 1) + c else 0) ≤ g * n + c := by
      rcases n with _ | k
      · simpa using hc
      · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq]
        split_ifs
        · push_cast
          exact le_rfl
        · exact h3
    linarith

/-- The function may be replaced by its minimum with a constant, with the same constants. -/
theorem min_const (h : IsLinearRate b H π F a γ β) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) {R : ℝ}
    (hR : 1 ≤ R) : IsLinearRate b H π (fun k ↦ min (F k) R) a γ β where
  nonneg k := le_min (h.nonneg k) (by linarith)
  weight_nonneg := h.weight_nonneg
  symm := h.symm
  norm_le := h.norm_le
  abs_sub_le j k hj := by
    have h1 := abs_min_sub_min_le_max (F j) R (F k) R
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h1
    exact h1.trans (h.abs_sub_le j k hj)
  sum_le k s := by
    rcases le_or_gt (F k) R with hk | hk
    · rw [min_eq_left hk]
      refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
        (h.weight_nonneg j k)).trans (h.sum_le k s)
      have h1 := abs_min_sub_min_le_max (F j) R (F k) R
      rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _), min_eq_left hk] at h1
    rw [min_eq_right hk.le]
    -- a step from a point above `R` is shortened at least by the factor `1 - (F k - R)`
    set c := max (1 - (F k - R)) 0 with hc
    have h1 : ∀ j ∈ s, a j k * |min (F j) R - R| ≤ c * (a j k * |F j - F k|) := fun j _ ↦ by
      rcases eq_or_ne (a j k) 0 with h0 | h0
      · simp [h0]
      have h2 := h.abs_sub_le j k h0
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (h.weight_nonneg j k)
      rcases le_or_gt R (F j) with hj' | hj'
      · rw [min_eq_right hj', sub_self, abs_zero]
        exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
      · rw [min_eq_left hj'.le, abs_of_neg (by linarith)]
        rw [abs_of_neg (by linarith)] at h2 ⊢
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
        nlinarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.sum_le k s) (le_max_right _ _)).trans ?_
    rcases le_total (1 - (F k - R)) 0 with h3 | h3
    · rw [max_eq_right h3, zero_mul]
      positivity
    · rw [max_eq_left h3]
      have h4 : (1 - (F k - R)) * F k ≤ R := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hγ, mul_nonneg hβ (by linarith : 0 ≤ F k - R)]

end IsLinearRate

/-! ### Diagonal operators and blocks -/

theorem toL2_diagonalEnd {g : κ → ℂ} {C : ℝ} (hg : ∀ k, ‖g k‖ ≤ C) (y : M) :
    toL2 b (diagonalEnd b g y) = diagonalL2 g (toL2 b y) :=
  lp.ext (funext fun k ↦ by rw [diagonalL2_apply hg, toL2_apply, toL2_apply, repr_diagonalEnd])

open Classical in
/-- The expectation value of a function of the block. -/
theorem basisInner_diagonalEnd_self (w : B → ℂ) (y : M) :
    basisInner b y (diagonalEnd b (fun k ↦ w (π k)) y) =
      ∑ i ∈ (b.repr y).support.image π, w i * (‖toL2 b (blockPart b π i y)‖ ^ 2 : ℝ) := by
  have h1 : diagonalEnd b (fun k ↦ w (π k)) y =
      ∑ i ∈ (b.repr y).support.image π, w i • blockPart b π i y := by
    conv_lhs => rw [← sum_blockPart π y (s := (b.repr y).support.image π) subset_rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ diagonalEnd_blockPart π w i y
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : basisInner b y (blockPart b π i y) =
      basisInner b (blockPart b π i y) (blockPart b π i y) := by
    rw [basisInner_blockPart, blockPart_blockPart]
  rw [map_smul, smul_eq_mul, h2, ← inner_toL2, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The Schur bound**: for `g = e^{2 s F}` the modulus of `⟨y, [H, g] y⟩` is at most
`2 sinh s ⟨y, (γ F + β) g y⟩`. -/
theorem IsLinearRate.norm_basisInner_lie_le (h : IsLinearRate b H π F a γ β) {s : ℝ} (hs : 0 ≤ s)
    (y : M) :
    ‖basisInner b y (⁅H, diagonalEnd b fun k ↦ (Real.exp (2 * s * F (π k)) : ℂ)⁆ y)‖ ≤
      (basisInner b y (diagonalEnd b (fun k ↦ ((2 * Real.sinh s * (γ * F (π k) + β) *
        Real.exp (2 * s * F (π k)) : ℝ) : ℂ)) y)).re := by
  classical
  set g : B → ℝ := fun i ↦ Real.exp (2 * s * F i) with hg
  set G := diagonalEnd b fun k ↦ (g (π k) : ℂ) with hG
  set S := (b.repr y).support.image π with hS
  set n : B → ℝ := fun i ↦ ‖toL2 b (blockPart b π i y)‖ with hn
  set c := Real.sinh s with hc
  have hc0 : 0 ≤ c := Real.sinh_nonneg_iff.mpr hs
  have hsum : ∑ i ∈ S, blockPart b π i y = y := sum_blockPart π y subset_rfl
  -- the expansion in blocks
  have h1 : basisInner b y (⁅H, G⁆ y) =
      ∑ i ∈ S, ∑ j ∈ S, ((g i - g j : ℝ) : ℂ) *
        basisInner b (blockPart b π j y) (blockPart b π j (H (blockPart b π i y))) := by
    have h2 : ∀ i j, basisInner b (blockPart b π j y) (⁅H, G⁆ (blockPart b π i y)) =
        ((g i - g j : ℝ) : ℂ) *
          basisInner b (blockPart b π j y) (blockPart b π j (H (blockPart b π i y))) :=
      fun i j ↦ by
        rw [← blockPart_blockPart π j y, basisInner_blockPart, blockPart_blockPart,
          Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hG,
          diagonalEnd_blockPart π (fun i ↦ (g i : ℂ)), map_sub, map_smul, map_smul,
          blockPart_diagonalEnd π (fun i ↦ (g i : ℂ)), ← sub_smul, map_smul, smul_eq_mul,
          Complex.ofReal_sub]
    conv_lhs => rw [← hsum]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h2 i j
  set w : B → B → ℝ := fun j i ↦ a j i * |F j - F i| with hw
  have hw_symm : ∀ j i, w j i = w i j := fun j i ↦ by
    rw [hw]
    simp only [h.symm j i, abs_sub_comm (F j)]
  have hterm : ∀ i j, ‖((g i - g j : ℝ) : ℂ) *
      basisInner b (blockPart b π j y) (blockPart b π j (H (blockPart b π i y)))‖ ≤
        c * (w j i * (g i * n i ^ 2)) + c * (w i j * (g j * n j ^ 2)) := fun i j ↦ by
    have hg0 : ∀ i, 0 ≤ g i := fun i ↦ (Real.exp_pos _).le
    have hr : 0 ≤ c * (w j i * (g i * n i ^ 2)) + c * (w i j * (g j * n j ^ 2)) := by
      have := h.weight_nonneg j i
      have := h.weight_nonneg i j
      have := hg0 i
      have := hg0 j
      positivity
    rcases eq_or_ne j i with rfl | hji
    · simpa using hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← inner_toL2]
    have h3 : ‖⟪toL2 b (blockPart b π j y), toL2 b (blockPart b π j
        (H (blockPart b π i y)))⟫_ℂ‖ ≤ n j * (a j i * n i) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have := h.norm_le j i hji (blockPart b π i y)
      rwa [blockPart_blockPart] at this
    rcases eq_or_ne (a j i) 0 with h0 | h0
    · rw [h0, zero_mul, mul_zero] at h3
      exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) h3).trans hr
    have h4 := abs_exp_sub_exp_mul_le hs (abs_sub_comm (F i) (F j) ▸ h.abs_sub_le j i h0)
      (h.weight_nonneg j i) (norm_nonneg _) h3
    have h5 : w i j = a j i * |F i - F j| := by rw [hw]; simp only [h.symm i j]
    rw [h5]
    exact h4
  have h5 : ∀ i ∈ S, ∑ j ∈ S, c * (w j i * (g i * n i ^ 2)) ≤
      c * ((γ * F i + β) * (g i * n i ^ 2)) := fun i _ ↦ by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.sum_le i S)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) hc0
  rw [h1, basisInner_diagonalEnd_self (fun i ↦ ((2 * c * (γ * F i + β) * g i : ℝ) : ℂ)),
    Complex.re_sum]
  calc _ ≤ ∑ i ∈ S, ∑ j ∈ S, (c * (w j i * (g i * n i ^ 2)) + c * (w i j * (g j * n j ^ 2))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ hterm i j))
    _ = 2 * ∑ i ∈ S, ∑ j ∈ S, c * (w j i * (g i * n i ^ 2)) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j ↦ c * (w i j * (g j * n j ^ 2))), two_mul]
    _ ≤ 2 * ∑ i ∈ S, c * ((γ * F i + β) * (g i * n i ^ 2)) := by
        gcongr with i hi
        exact h5 i hi
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        ring

/-! ### Functions of a bounded diagonal operator -/

/-- The expectation values of diagonal operators are monotone. -/
theorem re_inner_diagonalL2_mono {κ : Type*} {u w : κ → ℝ} {C C' : ℝ} (hu : ∀ k, |u k| ≤ C)
    (hw : ∀ k, |w k| ≤ C') (h : ∀ k, u k ≤ w k) (x : ℓ²(κ, ℂ)) :
    (⟪x, diagonalL2 (fun k ↦ (u k : ℂ)) x⟫_ℂ).re ≤
      (⟪x, diagonalL2 (fun k ↦ (w k : ℂ)) x⟫_ℂ).re :=
  hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right (h k) (sq_nonneg _))
    (hasSum_re_inner_diagonalL2 hu x) (hasSum_re_inner_diagonalL2 hw x)

/-- The exponential of an operator on an eigenvector. -/
theorem exp_apply_of_apply_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} {x : E} {c : ℂ} (h : T x = c • x) :
    exp T x = Complex.exp c • x := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ E x)
  have h2 : ∀ n : ℕ, (T ^ n) x = c ^ n • x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']
  have h3 := (exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const x
  rw [← Complex.exp_eq_exp_ℂ] at h3
  refine h1.unique (h3.congr_fun fun n ↦ ?_)
  change ((n.factorial : ℂ)⁻¹) • (T ^ n) x = _
  rw [h2, smul_assoc]

theorem exp_smul_diagonalL2 {κ : Type*} {f : κ → ℝ} {C : ℝ} (hf : ∀ k, |f k| ≤ C) (r : ℝ) :
    exp (r • diagonalL2 fun k ↦ (f k : ℂ)) = diagonalL2 fun k ↦ (Real.exp (r * f k) : ℂ) := by
  have h1 : ∀ k, ‖(Real.exp (r * f k) : ℂ)‖ ≤ Real.exp (|r| * C) := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)
  refine clm_ext_basis (Finsupp.basisSingleOne (R := ℂ) (ι := κ)) fun k ↦ ?_
  rw [diagonalL2_toL2_basis _ h1, exp_apply_of_apply_eq_smul (c := ((r * f k : ℝ) : ℂ)),
    Complex.ofReal_exp]
  rw [smul_apply, diagonalL2_toL2_basis (C := C) _ fun k ↦ by
    rw [Complex.norm_real]; exact hf k]
  refine (Complex.coe_smul r _).symm.trans ?_
  rw [smul_smul, Complex.ofReal_mul]

/-- The derivative of `e^{r(t) D} z(t)`. -/
theorem hasDerivAt_exp_comp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E →L[ℂ] E) {z : ℝ → E} {w : E} {r : ℝ → ℝ} {r' t : ℝ}
    (hz : HasDerivAt z w t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun t ↦ exp (r t • D) (z t)) (r' • exp (r t • D) (D (z t)) + exp (r t • D) w)
      t := by
  have h1 := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const (𝕂 := ℝ) D (r t)).scomp t hr)
  exact (h1.clm_apply hz).congr_deriv rfl

/-! ### The differential inequality -/

variable {U : UnitaryFlow ℓ²(κ, ℂ)}

private theorem abs_exp_mul_le {r x R : ℝ} (h0 : 0 ≤ x) (hR : x ≤ R) :
    |Real.exp (r * x)| ≤ Real.exp (|r| * R) := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self r) h0).trans
    (mul_le_mul_of_nonneg_left hR (abs_nonneg r))

private theorem abs_rate_mul_exp_le {s x R : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hs : 0 ≤ s) (h0 : 0 ≤ x)
    (hR : x ≤ R) : |2 * Real.sinh s * (γ * x + β) * Real.exp (2 * s * x)| ≤
      2 * Real.sinh s * (γ * R + β) * Real.exp (|2 * s| * R) := by
  have h1 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
  have h2 : 0 ≤ R := h0.trans hR
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have := abs_exp_mul_le (r := 2 * s) h0 hR
  gcongr

/-- **The derivative of an exponential weight**, for a bounded function `F`, on the domain of the
generator: `|2 Re ⟨-i H z, g z⟩| ≤ 2 sinh s ⟨z, (γ F + β) g z⟩` with `g = e^{2 s F}`. -/
theorem IsLinearRate.abs_re_inner_generator_le (h : IsLinearRate b H π F a γ β) (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) {R : ℝ} (hR : ∀ i, F i ≤ R) (hU : IsGeneratedBy b U H)
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {s : ℝ} (hs : 0 ≤ s)
    {z v : ℓ²(κ, ℂ)} (hz : (z, v) ∈ U.generatorGraph) :
    |2 * (⟪v, diagonalL2 (fun k ↦ (Real.exp (2 * s * F (π k)) : ℂ)) z⟫_ℂ).re| ≤
      (⟪z, diagonalL2 (fun k ↦ ((2 * Real.sinh s * (γ * F (π k) + β) *
        Real.exp (2 * s * F (π k)) : ℝ) : ℂ)) z⟫_ℂ).re := by
  set G := diagonalL2 fun k ↦ (Real.exp (2 * s * F (π k)) : ℂ) with hG
  set W := diagonalL2 fun k ↦ ((2 * Real.sinh s * (γ * F (π k) + β) *
    Real.exp (2 * s * F (π k)) : ℝ) : ℂ) with hW
  have hg : ∀ k, ‖(Real.exp (2 * s * F (π k)) : ℂ)‖ ≤ Real.exp (|2 * s| * R) := fun k ↦ by
    rw [Complex.norm_real]
    exact abs_exp_mul_le (h.nonneg _) (hR _)
  have hw : ∀ k, ‖((2 * Real.sinh s * (γ * F (π k) + β) * Real.exp (2 * s * F (π k)) : ℝ) : ℂ)‖ ≤
      2 * Real.sinh s * (γ * R + β) * Real.exp (|2 * s| * R) := fun k ↦ by
    rw [Complex.norm_real]
    exact abs_rate_mul_exp_le hγ hβ hs (h.nonneg _) (hR _)
  rw [U.mem_generatorGraph_iff_generator,
    generator_eq_closure_operatorOn (denseRange_toL2 b) hH hU] at hz
  have h1 : (z, Complex.I • v) ∈ {q : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) |
      |2 * (⟪-Complex.I • q.2, G q.1⟫_ℂ).re| ≤ (⟪q.1, W q.1⟫_ℂ).re} := by
    refine forall_mem_graph_closure_operatorOn (denseRange_toL2 b)
      (inner_symm_of_mem_generatorGraph hU) (isClosed_le ?_ ?_) (fun y ↦ ?_) hz
    · exact (continuous_const.mul (Complex.continuous_re.comp (((continuous_const_smul _).comp
        continuous_snd).inner (G.continuous.comp continuous_fst)))).abs
    · exact Complex.continuous_re.comp (continuous_fst.inner (W.continuous.comp continuous_fst))
    · have h2 := h.norm_basisInner_lie_le hs y
      have h3 : basisInner b y (⁅H, diagonalEnd b fun k ↦ (Real.exp (2 * s * F (π k)) : ℂ)⁆ y) =
          ⟪toL2 b (H y), G (toL2 b y)⟫_ℂ - ⟪G (toL2 b y), toL2 b (H y)⟫_ℂ := by
        have h4 : ⟪G (toL2 b y), toL2 b (H y)⟫_ℂ = ⟪toL2 b y, G (toL2 b (H y))⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (isSelfAdjoint_diagonalL2 (C := Real.exp (|2 * s| * R)) fun k ↦
              abs_exp_mul_le (h.nonneg _) (hR _))) _ _
        rw [h4, hG, ← toL2_diagonalEnd hg, ← toL2_diagonalEnd hg,
          inner_symm_of_mem_generatorGraph hU, ← inner_sub_right, ← map_sub, inner_toL2]
        rfl
      rw [h3, ← inner_toL2, toL2_diagonalEnd hw, ← inner_conj_symm (G (toL2 b y)),
        Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] at h2
      refine le_of_eq_of_le ?_ h2
      rw [inner_smul_left, ← abs_neg]
      congr 1
      simp
  rwa [Set.mem_ofPred_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1

/-- The propagation of the weight `e^{2 s F}` for a bounded function `F`. -/
private theorem IsLinearRate.re_inner_le_of_bounded (h : IsLinearRate b H π F a γ β) (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) {R : ℝ} (hR : ∀ i, F i ≤ R) (hU : IsGeneratedBy b U H)
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {s s' p p' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsc : ContinuousOn s (Set.Icc 0 T)) (hpc : ContinuousOn p (Set.Icc 0 T))
    (hs0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ s t) (hs : ∀ t ∈ Set.Ioo 0 T, HasDerivAt s (s' t) t)
    (hs' : ∀ t ∈ Set.Ioo 0 T, s' t ≤ -(γ * Real.sinh (s t)))
    (hp : ∀ t ∈ Set.Ioo 0 T, HasDerivAt p (p' t) t)
    (hp' : ∀ t ∈ Set.Ioo 0 T, β * Real.sinh (s t) ≤ p' t) {σ : ℝ} (hσ : |σ| ≤ 1)
    (x : ℓ²(κ, ℂ)) :
    (⟪U (σ * T) x, diagonalL2 (fun k ↦ (Real.exp (2 * s T * F (π k)) : ℂ)) (U (σ * T) x)⟫_ℂ).re ≤
      Real.exp (2 * (p T - p 0)) *
        (⟪x, diagonalL2 (fun k ↦ (Real.exp (2 * s 0 * F (π k)) : ℂ)) x⟫_ℂ).re := by
  set D := diagonalL2 fun k ↦ (F (π k) : ℂ) with hD
  have hF : ∀ k, |F (π k)| ≤ R := fun k ↦ by rw [abs_of_nonneg (h.nonneg _)]; exact hR _
  have hE : ∀ r : ℝ, exp (r • D) = diagonalL2 fun k ↦ (Real.exp (r * F (π k)) : ℂ) :=
    exp_smul_diagonalL2 hF
  -- it is enough to consider finite combinations of configurations
  refine (denseRange_toL2 b).induction_on x (isClosed_le ?_ ?_) fun y ↦ ?_
  · exact Complex.continuous_re.comp ((U _).continuous.inner
      ((ContinuousLinearMap.continuous _).comp (U _).continuous))
  · exact continuous_const.mul (Complex.continuous_re.comp (continuous_id.inner
      (ContinuousLinearMap.continuous _)))
  set z : ℝ → ℓ²(κ, ℂ) := fun t ↦ U (σ * t) (toL2 b y) with hzdef
  set v : ℝ → ℓ²(κ, ℂ) := fun t ↦ U (σ * t) (-Complex.I • toL2 b (H y)) with hv
  have hzv : ∀ t, (z t, v t) ∈ U.generatorGraph := fun t ↦
    UnitaryFlow.apply_mem_generatorGraph (z := (toL2 b y, -Complex.I • toL2 b (H y))) (hU y) _
  have hz : ∀ t, HasDerivAt z (σ • v t) t := fun t ↦ by
    have h1 := (UnitaryFlow.hasDerivAt_of_mem
      (z := (toL2 b y, -Complex.I • toL2 b (H y))) (hU y) (σ * t)).scomp t
      ((hasDerivAt_id t).const_mul σ)
    rw [mul_one] at h1
    exact h1
  set φ : ℝ → ℝ := fun t ↦ (⟪z t, exp ((2 * s t) • D) (z t)⟫_ℂ).re with hφ
  have hφ' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ
      ((⟪z t, (2 * s' t) • exp ((2 * s t) • D) (D (z t)) + exp ((2 * s t) • D) (σ • v t)⟫_ℂ +
        ⟪σ • v t, exp ((2 * s t) • D) (z t)⟫_ℂ).re) t := fun t ht ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hz t).inner ℂ
      (hasDerivAt_exp_comp_smul_apply D (hz t) ((hs t ht).const_mul 2))))
  -- the differential inequality
  have hineq : ∀ t ∈ Set.Ioo 0 T,
      ((⟪z t, (2 * s' t) • exp ((2 * s t) • D) (D (z t)) + exp ((2 * s t) • D) (σ • v t)⟫_ℂ +
        ⟪σ • v t, exp ((2 * s t) • D) (z t)⟫_ℂ).re) ≤ 2 * p' t * φ t := fun t ht ↦ by
    have hst := hs0 t (Set.Ioo_subset_Icc_self ht)
    set g : κ → ℝ := fun k ↦ Real.exp (2 * s t * F (π k)) with hg
    have hgb : ∀ k, |g k| ≤ Real.exp (|2 * s t| * R) := fun k ↦ abs_exp_mul_le (h.nonneg _) (hR _)
    have hgsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_diagonalL2 hgb)
    have hgn : ∀ k, ‖(g k : ℂ)‖ ≤ Real.exp (|2 * s t| * R) := fun k ↦ by
      rw [Complex.norm_real]; exact hgb k
    have hFn : ∀ k, ‖(F (π k) : ℂ)‖ ≤ R := fun k ↦ by rw [Complex.norm_real]; exact hF k
    -- the derivative of the state
    have h1 := h.abs_re_inner_generator_le hγ hβ hR hU hH hst (hzv t)
    set w : κ → ℝ := fun k ↦ 2 * Real.sinh (s t) * (γ * F (π k) + β) *
      Real.exp (2 * s t * F (π k)) with hw
    have hwb : ∀ k, |w k| ≤ _ := fun k ↦ abs_rate_mul_exp_le hγ hβ hst (h.nonneg (π k)) (hR _)
    have h2 : (⟪z t, diagonalL2 (fun k ↦ (g k : ℂ)) (σ • v t)⟫_ℂ).re +
        (⟪σ • v t, diagonalL2 (fun k ↦ (g k : ℂ)) (z t)⟫_ℂ).re ≤
          (⟪z t, diagonalL2 (fun k ↦ (w k : ℂ)) (z t)⟫_ℂ).re := by
      have h3 : (⟪z t, diagonalL2 (fun k ↦ (g k : ℂ)) (σ • v t)⟫_ℂ).re =
          (⟪σ • v t, diagonalL2 (fun k ↦ (g k : ℂ)) (z t)⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
        exact congrArg Complex.re (hgsa _ _)
      have h4 : σ • v t = (σ : ℂ) • v t := (Complex.coe_smul σ _).symm
      rw [h3, h4, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ← two_mul,
        mul_left_comm]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans h1
    have hub : ∀ k, |2 * s' t * (g k * F (π k))| ≤
        |2 * s' t| * (Real.exp (|2 * s t| * R) * R) := fun k ↦ by
      rw [abs_mul, abs_mul (g k)]
      have := hgb k
      have := hF k
      gcongr
    -- the derivative of the weight
    have h4 : (⟪z t, (2 * s' t) • diagonalL2 (fun k ↦ (g k : ℂ)) (D (z t))⟫_ℂ).re =
        (⟪z t, diagonalL2 (fun k ↦ ((2 * s' t * (g k * F (π k)) : ℝ) : ℂ)) (z t)⟫_ℂ).re := by
      congr 2
      refine lp.ext (funext fun k ↦ ?_)
      rw [lp.coeFn_smul, Pi.smul_apply, diagonalL2_apply hgn, hD, diagonalL2_apply hFn,
        diagonalL2_apply (C := |2 * s' t| * (Real.exp (|2 * s t| * R) * R)) fun k ↦ ?_]
      · rw [Complex.real_smul]
        push_cast
        ring
      · rw [Complex.norm_real]
        exact hub k
    have hφt : φ t = (⟪z t, diagonalL2 (fun k ↦ (g k : ℂ)) (z t)⟫_ℂ).re := by
      rw [hφ]
      simp only [hE, hg]
    rw [hφt, hE, inner_add_right, Complex.add_re, Complex.add_re, add_assoc, h4]
    refine (add_le_add (le_refl (⟪z t, diagonalL2 (fun k ↦
      ((2 * s' t * (g k * F (π k)) : ℝ) : ℂ)) (z t)⟫_ℂ).re) h2).trans ?_
    have h6 : ∀ k, 2 * s' t * (g k * F (π k)) + w k ≤ 2 * p' t * g k := fun k ↦ by
      have h7 := mul_le_mul_of_nonneg_right (hs' t ht) (h.nonneg (π k))
      calc _ = 2 * (s' t * F (π k) + Real.sinh (s t) * (γ * F (π k) + β)) * g k := by
            rw [hw]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hp' t ht]) (Real.exp_pos _).le
    refine hasSum_le (fun k ↦ ?_) ((hasSum_re_inner_diagonalL2 hub (z t)).add
      (hasSum_re_inner_diagonalL2 hwb (z t)))
      ((hasSum_re_inner_diagonalL2 hgb (z t)).mul_left (2 * p' t))
    have h8 := mul_le_mul_of_nonneg_right (h6 k) (sq_nonneg ‖z t k‖)
    linarith
  have hanti : AntitoneOn (fun t ↦ Real.exp (-2 * p t) * φ t) (Set.Icc 0 T) := by
    have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · refine (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpc)).mul
        (Complex.continuous_re.comp_continuousOn (hzc.continuousOn.inner ?_))
      have h0 : Continuous fun r : ℝ ↦ exp (r • D) := continuous_iff_continuousAt.mpr fun r ↦
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) D r).continuousAt
      have h1 : ContinuousOn (fun t ↦ exp ((2 * s t) • D)) (Set.Icc 0 T) :=
        h0.comp_continuousOn (continuousOn_const.mul hsc)
      exact h1.clm_apply hzc.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (((hp t ht).const_mul (-2)).exp.mul (hφ' t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : HasDerivAt (fun t ↦ Real.exp (-2 * p t) * φ t) _ t :=
        ((hp t ht).const_mul (-2)).exp.mul (hφ' t ht)
      rw [h0.deriv]
      have h1 := mul_le_mul_of_nonneg_left (hineq t ht) (Real.exp_pos (-2 * p t)).le
      linarith
  have h1 := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  have h2 : φ T ≤ Real.exp (2 * (p T - p 0)) * φ 0 := by
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * p T)).le
    simp only [← mul_assoc, ← Real.exp_add] at h3
    rw [show 2 * p T + -2 * p T = 0 by ring, Real.exp_zero, one_mul,
      show 2 * p T + -2 * p 0 = 2 * (p T - p 0) by ring] at h3
    exact h3
  simpa only [hφ, hzdef, hE, mul_zero, UnitaryFlow.map_zero] using h2

/-! ### The propagation of the weight -/

/-- **The exponential weight** `∑_k e^{2 s F(k)} |x_k|²` of a state, that is `‖e^{s F} x‖²`, as a
number in `[0, ∞]`. -/
def expWeight {κ : Type*} (s : ℝ) (F : κ → ℝ) (x : ℓ²(κ, ℂ)) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (Real.exp (2 * s * F k) * ‖x k‖ ^ 2)

theorem ofReal_re_inner_diagonalL2 {κ : Type*} {u : κ → ℝ} {C : ℝ} (hu : ∀ k, |u k| ≤ C)
    (h0 : ∀ k, 0 ≤ u k) (x : ℓ²(κ, ℂ)) :
    ENNReal.ofReal (⟪x, diagonalL2 (fun k ↦ (u k : ℂ)) x⟫_ℂ).re =
      ∑' k, ENNReal.ofReal (u k * ‖x k‖ ^ 2) := by
  have h1 := hasSum_re_inner_diagonalL2 hu x
  rw [← h1.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (h0 k) (sq_nonneg _)) h1.summable

/-- **Propagation of an exponential weight, with any decreasing exponent.** Let the rate of change
of `F` be at most linear, `∑_j a j i |F j - F i| ≤ γ F i + β`, and let `H` have a self-adjoint
closure and generate `U`. If `s ≥ 0` and `s' ≤ -γ sinh s`, `p' ≥ β sinh s` on `[0, T]`, then
`‖e^{s(T) F} U(±T) x‖ ≤ e^{p(T) - p(0)} ‖e^{s(0) F} x‖`. -/
theorem IsLinearRate.expWeight_le (h : IsLinearRate b H π F a γ β) (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) (hU : IsGeneratedBy b U H)
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {s s' p p' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsc : ContinuousOn s (Set.Icc 0 T)) (hpc : ContinuousOn p (Set.Icc 0 T))
    (hs0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ s t) (hs : ∀ t ∈ Set.Ioo 0 T, HasDerivAt s (s' t) t)
    (hs' : ∀ t ∈ Set.Ioo 0 T, s' t ≤ -(γ * Real.sinh (s t)))
    (hp : ∀ t ∈ Set.Ioo 0 T, HasDerivAt p (p' t) t)
    (hp' : ∀ t ∈ Set.Ioo 0 T, β * Real.sinh (s t) ≤ p' t) {σ : ℝ} (hσ : |σ| ≤ 1)
    (x : ℓ²(κ, ℂ)) :
    expWeight (s T) (fun k ↦ F (π k)) (U (σ * T) x) ≤
      ENNReal.ofReal (Real.exp (2 * (p T - p 0))) * expWeight (s 0) (fun k ↦ F (π k)) x := by
  rw [expWeight, tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  -- the minimum of `F` with a constant that is not smaller than `F` on `S`
  set R := 1 + ∑ k ∈ S, F (π k) with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ h.nonneg _)
  have hRS : ∀ k ∈ S, F (π k) ≤ R := fun k hk ↦
    (Finset.single_le_sum (f := fun k ↦ F (π k)) (fun k _ ↦ h.nonneg _) hk).trans
      (le_add_of_nonneg_left zero_le_one)
  have h' := h.min_const hγ hβ hR1
  have key := h'.re_inner_le_of_bounded hγ hβ (fun i ↦ min_le_right (F i) R) hU hH hT hsc hpc hs0
    hs hs' hp hp' hσ x
  have hb : ∀ t, ∀ k, |Real.exp (2 * s t * min (F (π k)) R)| ≤ Real.exp (|2 * s t| * R) :=
    fun t k ↦ abs_exp_mul_le (h'.nonneg _) (min_le_right _ _)
  calc _ = ∑ k ∈ S, ENNReal.ofReal
          (Real.exp (2 * s T * min (F (π k)) R) * ‖U (σ * T) x k‖ ^ 2) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [min_eq_left (hRS k hk)]
    _ ≤ _ := sum_le_tsum S
    _ = _ := (ofReal_re_inner_diagonalL2 (hb T) (fun _ ↦ (Real.exp_pos _).le) _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal key
    _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_re_inner_diagonalL2 (hb 0) fun _ ↦ (Real.exp_pos _).le]
    _ ≤ _ := by
        gcongr
        refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (min_le_left _ _)
          (mul_nonneg zero_le_two (hs0 0 (Set.left_mem_Icc.mpr hT)))

end ManyBody
