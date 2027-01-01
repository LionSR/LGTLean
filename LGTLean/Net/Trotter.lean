/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Order
import QICLean.Analysis.Exponential.HermitianUnitaryPath
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Trotter error bounds

For elements `H_1, …, H_p` of a complete normed `ℂ`-algebra with sum `H`, the first-order
product formula
`𝒰_N(t) = (∏_j e^{-i H_j t/N})^N` and the second-order formula
`𝒰_{2,N}(t) = (e^{-i H_1 t/2N} ⋯ e^{-i H_{p-1} t/2N} e^{-i H_p t/N} e^{-i H_{p-1} t/2N} ⋯
e^{-i H_1 t/2N})^N` approximate `𝒰(t) = e^{-itH}`. If every `e^{-iuH_j}`, `u` real, is a
contraction, for instance for self-adjoint elements of a C*-algebra, then

* `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) ∑_{j<k} ‖[H_j, H_k]‖` (`Firstorder`);
* `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) ∑_k (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)`,
  `R_k = H_{k+1} + ⋯ + H_p` (`Secondorder`).

These are the sharp constants. The bounds of any order in
`LGTLean.Net.ProductFormula.CommutatorScaling` sum over all words of indices and give twice the
first bound at order one, and the constant `1/3` in place of `1/12` and `1/24` at order two.

The first bound is QICLean's `ProductFormula.norm_lie_sub_exp_le` with the constant `1` for all
exponentials, restated here with the product and the sum over pairs written as in the source. The
hypothesis on the exponentials of the partial sums that it needs follows from that on the summands
(`ProductFormula.expGrowth_sum`). QICLean bounds the second-order formula only by
first-order commutators times the total norm; the nested-commutator bound is proved here.

One symmetric step for two elements is bounded by differentiating
`Φ(s) = e^{(1-s)(2h+y)} e^{sh} e^{sy} e^{sh}`: its derivative is
`e^{(1-s)(2h+y)} e^{sh} γ(s) e^{sy} e^{sh}` with
`γ(s) = (e^{sy} h e^{-sy} - h) + (y - e^{-sh} y e^{sh})`. Since `γ(0) = 0` and the derivative of
`γ` is `(e^{-sh} C e^{sh} - C) - (e^{sy} C e^{-sy} - C)`, `C = [h, y]`, one gets
`‖γ(s)‖ ≤ s²/2 (‖[h, C]‖ + ‖[y, C]‖)` when all exponentials are contractions, and
`‖e^h e^y e^h - e^{2h + y}‖ ≤ (‖[h, C]‖ + ‖[y, C]‖)/6`. With `h = -iτH_k/2` and
`y = -iτR_k` this is `τ³/12 (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)`; the symmetric
formula peels off one `H_k` at a time, and the errors of `N` steps add up.

These statements mention no gauge theory and move to QICLean, next to
`QICLean/Analysis/Exponential/ProductFormula.lean`, once their interface is settled.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, section "Error bounds
for Trotterized time evolutions in lattice gauge theory": the first-order formula and its
bound `Firstorder` (lines 531–540), the second-order formula `ZweiteOrdnung` and its bound
`Secondorder` (lines 543–555). The source states the second-order bound with `t³` for `t ≥ 0`;
the statement here carries `|t|³` and holds for every real `t`.

## Main definitions

* `ProductFormula.trotter`, `ProductFormula.symmetricTrotter` — the product formulas `𝒰_N(t)`
  and `𝒰_{2,N}(t)`, for elements of a normed algebra.
* `ProductFormula.nestedSum` — `∑_k (‖[[A_k, R_k], R_k]‖ + ½ ‖[[A_k, R_k], A_k]‖)`.

## Main results

* `ProductFormula.norm_exp_mul_mul_exp_neg_sub_le` — `‖e^{sx} c e^{-sx} - c‖ ≤ s ‖[x, c]‖`.
* `ProductFormula.commSum_ofFn`, `ProductFormula.nestedSum_ofFn` — the commutator sums over
  `List.ofFn` as sums over positions.
* `ProductFormula.norm_exp_mul_exp_mul_exp_sub_exp_le_nested` — one symmetric step for two
  elements, in nested commutators.
* `ProductFormula.norm_symmStep_sub_exp_le_nested_of_contractive` — one symmetric step for a family.
* `ProductFormula.norm_strang_sub_exp_le_nested_of_contractive` — the second-order formula for contractive
  exponentials, in nested commutators.
* `ProductFormula.norm_exp_sub_trotter_le` — `Firstorder`, as stated in the source.
* `ProductFormula.norm_exp_sub_trotter_perm_le` — the same bound for every order of the factors.
* `ProductFormula.norm_exp_sub_symmetricTrotter_le` — `Secondorder`, as stated in the source.
-/

open NormedSpace Set

namespace ProductFormula

/-! ### Conjugation by contractive exponentials -/

section Nested

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

private theorem hasDerivAt_exp_neg_smul' (x : 𝔸) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp ((-u) • x)) (-(x * exp ((-u) • x))) u := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) x (-u)).scomp u (hasDerivAt_neg u)
  rwa [neg_one_smul] at h

private theorem hasDerivAt_exp_neg_smul (x : 𝔸) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp ((-u) • x)) (-(exp ((-u) • x) * x)) u := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) x (-u)).scomp u (hasDerivAt_neg u)
  rwa [neg_one_smul] at h

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_mul_le_of_norm_le_one_left {a b : 𝔸} (ha : ‖a‖ ≤ 1) : ‖a * b‖ ≤ ‖b‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_mul_le_of_norm_le_one_right {a b : 𝔸} (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

/-- Conjugating by `e^{sx}`, `s ≥ 0`, moves `c` by at most `s ‖[x, c]‖` when every `e^{ux}` is a
contraction. -/
theorem norm_exp_mul_mul_exp_neg_sub_le {x : 𝔸} (hx : ∀ u : ℝ, ‖exp (u • x)‖ ≤ 1) (c : 𝔸)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • x) * c * exp ((-s) • x) - c‖ ≤ s * ‖x * c - c * x‖ := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ exp (u • x) * c * exp ((-u) • x))
      (exp (u • x) * (x * c - c * x) * exp ((-u) • x)) u := fun u ↦
    (((hasDerivAt_exp_smul_const (𝕂 := ℝ) x u).mul_const c).mul
      (hasDerivAt_exp_neg_smul' x u)).congr_deriv (by noncomm_ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (fun u _ ↦ (hd u).hasDerivWithinAt)
    (fun u _ ↦ (norm_mul_le_of_norm_le_one_right (hx _)).trans
      (norm_mul_le_of_norm_le_one_left (hx _))) s ⟨hs, le_rfl⟩
  simp only [zero_smul, neg_zero, exp_zero, one_mul, mul_one, sub_zero] at h
  rwa [mul_comm] at h

/-- Conjugating by `e^{-sx}`, `s ≥ 0`, moves `c` by at most `s ‖[x, c]‖`. -/
theorem norm_exp_neg_mul_mul_exp_sub_le {x : 𝔸} (hx : ∀ u : ℝ, ‖exp (u • x)‖ ≤ 1) (c : 𝔸)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖exp ((-s) • x) * c * exp (s • x) - c‖ ≤ s * ‖x * c - c * x‖ := by
  have h := norm_exp_mul_mul_exp_neg_sub_le (x := -x) (fun u ↦ by
    rw [smul_neg, ← neg_smul]; exact hx _) c hs
  rwa [smul_neg, ← neg_smul, neg_smul_neg, show -x * c - c * -x = -(x * c - c * x) by
    noncomm_ring, norm_neg] at h

/-- The defect `γ(s) = (e^{sy} h e^{-sy} - h) + (y - e^{-sh} y e^{sh})` of one symmetric step
is at most `s²/2 (‖[h, [h, y]]‖ + ‖[y, [h, y]]‖)`. -/
private theorem norm_defect_le {h y : 𝔸} (hh : ∀ u : ℝ, ‖exp (u • h)‖ ≤ 1)
    (hy : ∀ u : ℝ, ‖exp (u • y)‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • y) * h * exp ((-s) • y) - h + (y - exp ((-s) • h) * y * exp (s • h))‖ ≤
      (‖h * (h * y - y * h) - (h * y - y * h) * h‖ +
        ‖y * (h * y - y * h) - (h * y - y * h) * y‖) * (s ^ 2 / 2) := by
  set C := h * y - y * h with hC
  set K := ‖h * C - C * h‖ + ‖y * C - C * y‖ with hK
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ ↦ exp (u • y) * h * exp ((-u) • y) - h + (y - exp ((-u) • h) * y * exp (u • h)))
      ((exp ((-u) • h) * C * exp (u • h) - C) - (exp (u • y) * C * exp ((-u) • y) - C)) u := by
    intro u
    refine (((((hasDerivAt_exp_smul_const (𝕂 := ℝ) y u).mul_const h).mul
      (hasDerivAt_exp_neg_smul' y u)).sub_const h).add
      ((((hasDerivAt_exp_neg_smul h u).mul_const y).mul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) h u)).const_sub y)).congr_deriv ?_
    rw [hC]
    noncomm_ring
  have hbound : ∀ u ∈ Ico (0 : ℝ) s,
      ‖(exp ((-u) • h) * C * exp (u • h) - C) - (exp (u • y) * C * exp ((-u) • y) - C)‖ ≤
        K * u := fun u hu ↦
    (norm_sub_le _ _).trans <| (add_le_add (norm_exp_neg_mul_mul_exp_sub_le hh C hu.1)
      (norm_exp_mul_mul_exp_neg_sub_le hy C hu.1)).trans_eq (by rw [hK]; ring)
  have hB : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ K * (u ^ 2 / 2)) (K * u) u := fun u ↦
    (((hasDerivAt_pow 2 u).div_const 2).const_mul K).congr_deriv (by norm_num)
  exact (image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) (fun u _ ↦ (hd u).hasDerivWithinAt)
    (by simp) hB hbound (right_mem_Icc.2 hs))

/-- **One symmetric step for two elements, in nested commutators.** If every `e^{uh}`, `e^{uy}`
and `e^{u(2h + y)}`, `u` real, is a contraction, then
`‖e^h e^y e^h - e^{2h + y}‖ ≤ (‖[h, [h, y]]‖ + ‖[y, [h, y]]‖)/6`. -/
theorem norm_exp_mul_exp_mul_exp_sub_exp_le_nested {h y : 𝔸}
    (hh : ∀ u : ℝ, ‖exp (u • h)‖ ≤ 1) (hy : ∀ u : ℝ, ‖exp (u • y)‖ ≤ 1)
    (hhy : ∀ u : ℝ, ‖exp (u • (h + h + y))‖ ≤ 1) :
    ‖exp h * exp y * exp h - exp (h + h + y)‖ ≤
      (‖h * (h * y - y * h) - (h * y - y * h) * h‖ +
        ‖y * (h * y - y * h) - (h * y - y * h) * y‖) / 6 := by
  set z := h + h + y with hz
  set K := ‖h * (h * y - y * h) - (h * y - y * h) * h‖ +
    ‖y * (h * y - y * h) - (h * y - y * h) * y‖ with hK
  -- `γ(s)` and the derivative of `Φ(s) = e^{(1-s) z} e^{sh} e^{sy} e^{sh}`
  let γ : ℝ → 𝔸 := fun s ↦
    exp (s • y) * h * exp ((-s) • y) - h + (y - exp ((-s) • h) * y * exp (s • h))
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ ↦ exp ((1 - s) • z) * (exp (s • h) * exp (s • y) * exp (s • h)))
      (exp ((1 - s) • z) * (exp (s • h) * γ s * exp (s • y) * exp (s • h))) s := by
    intro s
    have hzs : HasDerivAt (fun s : ℝ ↦ exp ((1 - s) • z)) (-(exp ((1 - s) • z) * z)) s := by
      have h' := (hasDerivAt_exp_smul_const (𝕂 := ℝ) z (1 - s)).scomp s
        ((hasDerivAt_id' s).const_sub 1)
      rwa [neg_one_smul] at h'
    refine (hzs.mul (((hasDerivAt_exp_smul_const' (𝕂 := ℝ) h s).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) y s)).mul
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) h s))).congr_deriv ?_
    set E := exp (s • h)
    set Ei := exp ((-s) • h)
    set F := exp (s • y)
    set Fi := exp ((-s) • y)
    have hEEi : E * Ei = 1 := exp_smul_mul_exp_neg_smul h s
    have hFiF : Fi * F = 1 := exp_neg_smul_mul_exp_smul y s
    have hEh : h * E = E * h := (((Commute.refl h).smul_right s).exp_right).eq
    have key : E * γ s * F * E = E * F * E * h - h * (E * F * E) + E * y * F * E -
        y * (E * F * E) := by
      have e : E * γ s * F * E - (E * F * E * h - h * (E * F * E) + E * y * F * E -
          y * (E * F * E)) = E * F * h * (Fi * F - 1) * E + E * F * (h * E - E * h) -
            (E * h - h * E) * F * E - (E * Ei - 1) * y * E * F * E := by
        simp only [γ]
        noncomm_ring
      rw [hEEi, hFiF, hEh, sub_self, sub_self] at e
      simpa only [mul_zero, zero_mul, add_zero, sub_zero, sub_eq_zero] using e
    simp only [Pi.mul_apply]
    rw [key, hz]
    noncomm_ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖exp ((1 - s) • z) * (exp (s • h) * γ s * exp (s • y) * exp (s • h))‖ ≤ K * (s ^ 2 / 2) :=
    fun s hs ↦ (norm_mul_le_of_norm_le_one_left (hhy _)).trans <|
      (norm_mul_le_of_norm_le_one_right (hh _)).trans <|
        (norm_mul_le_of_norm_le_one_right (hy _)).trans <|
          (norm_mul_le_of_norm_le_one_left (hh _)).trans (norm_defect_le hh hy hs.1)
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ K * (s ^ 3 / 6)) (K * (s ^ 2 / 2)) s := fun s ↦
    (((hasDerivAt_pow 3 s).div_const 6).const_mul K).congr_deriv (by ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s : ℝ ↦ exp ((1 - s) • z) * (exp (s • h) * exp (s • y) * exp (s • h)) - exp z)
    (fun s _ ↦ ((hd s).sub_const _).continuousAt.continuousWithinAt)
    (fun s _ ↦ ((hd s).sub_const _).hasDerivWithinAt) (by simp) hB hbound
    (right_mem_Icc.2 zero_le_one)
  simp only [sub_self, zero_smul, exp_zero, one_mul, one_smul] at h
  linarith

end Nested

/-! ### Sums over the positions of a list -/

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- The sum over the positions after the first one. -/
theorem sum_filter_zero_lt {p : ℕ} (g : Fin (p + 1) → M) :
    ∑ j with (0 : Fin (p + 1)) < j, g j = ∑ j : Fin p, g j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos]

/-- The sum over the positions after `i + 1`. -/
theorem sum_filter_succ_lt {p : ℕ} (i : Fin p) (g : Fin (p + 1) → M) :
    ∑ j with i.succ < j, g j = ∑ j with i < j, g j.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

end Sums

private theorem reverse_ofFn {α : Type*} {p : ℕ} (f : Fin p → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  simp only [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map]

/-! ### Families -/

section Family

variable {𝔸 κ : Type*} [NormedRing 𝔸]

/-- `∑_k (‖[[A_k, R_k], R_k]‖ + ½ ‖[[A_k, R_k], A_k]‖)` over the positions `k` of `order`, where
`R_k` is the sum of the generators after the position `k`: the sum in the second-order bound
`Secondorder` of arXiv:1804.02082 (lines 549–555). -/
noncomputable def nestedSum (A : κ → 𝔸) : List κ → ℝ
  | [] => 0
  | a :: l =>
    ‖(A a * gen A l - gen A l * A a) * gen A l - gen A l * (A a * gen A l - gen A l * A a)‖ +
      ‖(A a * gen A l - gen A l * A a) * A a - A a * (A a * gen A l - gen A l * A a)‖ / 2 +
        nestedSum A l

variable (A : κ → 𝔸)

@[simp] theorem nestedSum_nil : nestedSum A [] = 0 := rfl

theorem nestedSum_cons (a : κ) (l : List κ) :
    nestedSum A (a :: l) =
      ‖(A a * gen A l - gen A l * A a) * gen A l - gen A l * (A a * gen A l - gen A l * A a)‖ +
        ‖(A a * gen A l - gen A l * A a) * A a - A a * (A a * gen A l - gen A l * A a)‖ / 2 +
          nestedSum A l := rfl

theorem nestedSum_nonneg : ∀ l : List κ, 0 ≤ nestedSum A l
  | [] => le_rfl
  | a :: l => by
    rw [nestedSum_cons]
    have := nestedSum_nonneg l
    positivity

/-- `nestedSum` over `List.ofFn f` as a sum over positions, with `R_k = ∑_{j > k} A_{f j}`. -/
theorem nestedSum_ofFn : ∀ {p : ℕ} (f : Fin p → κ),
    nestedSum A (List.ofFn f) = ∑ k, (‖(A (f k) * ∑ j with k < j, A (f j) -
      (∑ j with k < j, A (f j)) * A (f k)) * ∑ j with k < j, A (f j) -
        (∑ j with k < j, A (f j)) * (A (f k) * ∑ j with k < j, A (f j) -
          (∑ j with k < j, A (f j)) * A (f k))‖ +
      ‖(A (f k) * ∑ j with k < j, A (f j) - (∑ j with k < j, A (f j)) * A (f k)) * A (f k) -
        A (f k) * (A (f k) * ∑ j with k < j, A (f j) -
          (∑ j with k < j, A (f j)) * A (f k))‖ / 2)
  | 0, _ => by simp
  | p + 1, f => by
    have hgen : gen A (List.ofFn fun i ↦ f i.succ) = ∑ j with 0 < j, A (f j) := by
      rw [sum_filter_zero_lt (fun j ↦ A (f j)), gen, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [List.ofFn_succ, nestedSum_cons, nestedSum_ofFn fun i ↦ f i.succ, Fin.sum_univ_succ,
      hgen]
    simp only [sum_filter_succ_lt _ fun j ↦ A (f j), add_assoc]

/-- `commSum` over `List.ofFn f` as the sum over the pairs of positions `j < k`. -/
theorem commSum_ofFn : ∀ {p : ℕ} (f : Fin p → κ),
    commSum A (List.ofFn f) = ∑ j, ∑ k with j < k, ‖A (f j) * A (f k) - A (f k) * A (f j)‖
  | 0, _ => by simp
  | p + 1, f => by
    rw [List.ofFn_succ, commSum_cons, commSum_ofFn fun i ↦ f i.succ, Fin.sum_univ_succ,
      sum_filter_zero_lt (fun k ↦ ‖A (f 0) * A (f k) - A (f k) * A (f 0)‖), List.map_ofFn,
      List.sum_ofFn]
    simp only [sum_filter_succ_lt _ fun k ↦ ‖A (f _) * A (f k) - A (f k) * A (f _)‖]
    rfl

/-- **The sum of the commutators does not depend on the order of the generators**, since
`‖[A_j, A_k]‖ = ‖[A_k, A_j]‖`. -/
theorem commSum_perm {l l' : List κ} (h : l.Perm l') : commSum A l = commSum A l' := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [commSum_cons, commSum_cons, ih, (h.map _).sum_eq]
  | swap a b l =>
    simp only [commSum_cons, List.map_cons, List.sum_cons]
    rw [norm_sub_rev]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable [NormedAlgebra ℂ 𝔸]

private theorem smul_mul_smul_sub (d e : ℂ) (x y : 𝔸) :
    d • x * (e • y) - e • y * (d • x) = (d * e) • (x * y - y * x) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm e d, smul_sub]

/-- Scaling the generators by `c` scales `nestedSum` by `‖c‖³`. -/
theorem nestedSum_smul (c : ℂ) : ∀ l : List κ,
    nestedSum (fun k ↦ c • A k) l = ‖c‖ ^ 3 * nestedSum A l
  | [] => by simp
  | a :: l => by
    simp only [nestedSum_cons, gen_smul, nestedSum_smul c l, smul_mul_smul_sub, norm_smul,
      norm_mul]
    ring

variable [CompleteSpace 𝔸] {A}

/-- **One symmetric step of a family, in nested commutators.** If `e^{u ∑_{k ∈ l} A_k}` is a
contraction for every list `l` and real `u`, then for real `r`
`‖∏^{sym}_{k ∈ order} e^{r A_k} - e^{r ∑_k A_k}‖ ≤ |r|³/12 ∑_k (‖[[A_k, R_k], R_k]‖ +
½ ‖[[A_k, R_k], A_k]‖)`. -/
theorem norm_symmStep_sub_exp_le_nested_of_contractive
    (hA : ∀ (l : List κ) (u : ℝ), ‖exp ((u : ℂ) • gen A l)‖ ≤ 1) (r : ℝ) :
    ∀ order : List κ,
      ‖symmStep A order r - exp ((r : ℂ) • gen A order)‖ ≤ |r| ^ 3 / 12 * nestedSum A order
  | [] => by simp [symmStep]
  | a :: l => by
    have hA' : ∀ (l : List κ) (c u : ℝ), ‖exp (u • ((c : ℂ) • gen A l))‖ ≤ 1 := by
      intro l c u
      rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
      exact hA l _
    have h2 : ((r : ℂ) / 2) = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
    set h := ((r / 2 : ℝ) : ℂ) • A a with hh
    set y := (r : ℂ) • gen A l with hy
    set R := gen A l
    set X := A a * R - R * A a
    have hha : A a = gen A [a] := by simp [gen]
    have hexph : ∀ u : ℝ, ‖exp (u • h)‖ ≤ 1 := fun u ↦ by rw [hh, hha]; exact hA' _ _ u
    have hexpy : ∀ u : ℝ, ‖exp (u • y)‖ ≤ 1 := fun u ↦ hA' l r u
    have hhhy : h + h + y = (r : ℂ) • gen A (a :: l) := by
      rw [hh, hy, gen_cons, smul_add, ← add_smul, ← Complex.ofReal_add, add_halves]
    have hexphhy : ∀ u : ℝ, ‖exp (u • (h + h + y))‖ ≤ 1 := fun u ↦ by
      rw [hhhy]; exact hA' _ r u
    have hstep : symmStep A (a :: l) r = exp h * symmStep A l r * exp h := by
      rw [symmStep_cons, h2]
    have hsplit : exp h * symmStep A l r * exp h - exp (h + h + y) =
        exp h * (symmStep A l r - exp y) * exp h + (exp h * exp y * exp h - exp (h + h + y)) := by
      noncomm_ring
    have h1 : ‖exp h * (symmStep A l r - exp y) * exp h‖ ≤ |r| ^ 3 / 12 * nestedSum A l := by
      have e1 := hexph 1
      rw [one_smul] at e1
      exact (norm_mul_le_of_norm_le_one_right e1).trans <|
        (norm_mul_le_of_norm_le_one_left e1).trans (norm_symmStep_sub_exp_le_nested_of_contractive hA r l)
    have hC : h * y - y * h = ((r / 2 : ℝ) * r : ℂ) • X := by
      rw [hh, hy, smul_mul_smul_sub]
    have hn : ‖exp h * exp y * exp h - exp (h + h + y)‖ ≤
        |r| ^ 3 / 12 * (‖X * R - R * X‖ + ‖X * A a - A a * X‖ / 2) := by
      refine (norm_exp_mul_exp_mul_exp_sub_exp_le_nested hexph hexpy hexphhy).trans_eq ?_
      rw [hC, hh, hy, smul_mul_smul_sub, smul_mul_smul_sub, norm_smul, norm_smul,
        norm_sub_rev (X * R), norm_sub_rev (X * A a)]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      ring
    rw [hstep, ← hhhy, hsplit, nestedSum_cons]
    refine (norm_add_le _ _).trans ((add_le_add h1 hn).trans_eq ?_)
    ring

end Family

/-! ### Contractive exponentials -/

section Contractive

variable {𝔸 κ : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {A : κ → 𝔸}
  (hA : ∀ (k : κ) (u : ℝ), ‖exp (u • A k)‖ ≤ 1)
include hA

/-- If every `e^{uA_k}` is a contraction, so is every `e^{u ∑_{k ∈ l} A_k}`. -/
private theorem norm_exp_ofReal_smul_gen_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (l : List κ) (u : ℝ) :
    ‖exp ((u : ℂ) • gen A l)‖ ≤ 1 := by
  rw [Complex.coe_smul]
  simpa using expGrowth_gen (fun k ↦ expGrowth_zero_iff.mpr (hA k)) h1 l u

/-- **First-order error, for contractive exponentials.** If `e^{uA_k}` is a contraction for every
`k` and every real `u`, then `‖lie A order t m - e^{t ∑ A_k}‖ ≤ t²/(2m) ∑_{i<j} ‖[A_i, A_j]‖`. -/
theorem norm_lie_sub_exp_le_of_contractive (order : List κ) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖lie A order t m - exp ((t : ℂ) • gen A order)‖ ≤ t ^ 2 / (2 * m) * commSum A order := by
  rcases order with - | ⟨a, l⟩
  · simp [lie]
  have h1 : ‖(1 : 𝔸)‖ ≤ 1 := by simpa using hA a 0
  have hM : ExpBound A (a :: l) ((t : ℂ) / m) 1 := fun l' _ s _ ↦ by
    have e : s • (((t : ℂ) / m) • gen A l') = ((s * (t / m) : ℝ) : ℂ) • gen A l' := by
      rw [← Complex.coe_smul s, smul_smul]
      push_cast
      rfl
    rw [e]
    exact norm_exp_ofReal_smul_gen_le hA h1 l' _
  refine (norm_lie_sub_exp_le A hm hM le_rfl).trans_eq ?_
  rw [one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **Second-order error, in nested commutators, for contractive exponentials.** If `e^{uA_k}` is
a contraction for every `k` and every real `u`, then
`‖strang A order t m - e^{t ∑ A_k}‖ ≤ |t|³/(12m²) ∑_k (‖[[A_k, R_k], R_k]‖ +
½ ‖[[A_k, R_k], A_k]‖)`, `R_k` the sum after the position `k`. -/
theorem norm_strang_sub_exp_le_nested_of_contractive (order : List κ) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖strang A order t m - exp ((t : ℂ) • gen A order)‖ ≤
      |t| ^ 3 / (12 * m ^ 2) * nestedSum A order := by
  rcases order with - | ⟨a, l⟩
  · simp [strang, symmStep]
  have h1 : ‖(1 : 𝔸)‖ ≤ 1 := by simpa using hA a 0
  have hr : (t : ℂ) / m = ((t / m : ℝ) : ℂ) := by push_cast; ring
  have hstep : ‖symmStep A (a :: l) ((t / m : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← productFormula_strangList]
    have h := norm_expProd_le h1 (expGrowth_exponents (fun k ↦ expGrowth_zero_iff.mpr (hA k))
      (strangList (a :: l))) (t / m)
    simpa only [mul_zero, List.map_const', List.sum_replicate, smul_zero, Real.exp_zero,
      productFormula] using h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := ProductFormula.norm_pow_sub_pow_le hstep
    (norm_exp_ofReal_smul_gen_le hA h1 (a :: l) (t / m)) m
  rw [← hr, exp_smul_div_pow hm.ne', hr, one_pow, mul_one] at h
  rw [strang, hr]
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_symmStep_sub_exp_le_nested_of_contractive
    (norm_exp_ofReal_smul_gen_le hA h1) (t / m) (a :: l)) hm'.le).trans_eq ?_)
  rw [abs_div, Nat.abs_cast]
  field_simp

end Contractive

/-! ### Commutators of sums -/

section Commutator

variable {R : Type*} [NormedRing R]

/-- `‖[a, b]‖ ≤ 2 ‖a‖ ‖b‖`. -/
theorem norm_mul_sub_mul_le (a b : R) : ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ :=
  calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖b‖ := by ring

end Commutator

/-! ### The product formulas -/

section Formula

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {p : ℕ} (H : Fin p → 𝔸)

/-- **The first-order product formula** `𝒰_N(t) = (∏_j e^{-i H_j t/N})^N`, the product written
with `H_1` on the left. arXiv:1804.02082, lines 531–533. -/
noncomputable def trotter (t : ℝ) (N : ℕ) : 𝔸 :=
  (List.ofFn fun j ↦ exp ((-Complex.I * (t / N : ℝ)) • H j)).prod ^ N

/-- **The symmetric second-order product formula**
`𝒰_{2,N}(t) = (e^{-i H_1 t/2N} ⋯ e^{-i H_p t/2N} e^{-i H_p t/2N} ⋯ e^{-i H_1 t/2N})^N`, in which
the two middle factors are `e^{-i H_p t/N}`. arXiv:1804.02082, `ZweiteOrdnung`,
lines 543–545. -/
noncomputable def symmetricTrotter (t : ℝ) (N : ℕ) : 𝔸 :=
  ((List.ofFn fun j ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • H j)).prod *
    (List.ofFn fun j ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • H j)).reverse.prod) ^ N

private theorem smul_neg_I_smul (s : ℝ) (x : 𝔸) :
    s • ((-Complex.I) • x) = (-Complex.I * s) • x := by
  rw [← Complex.coe_smul, smul_smul, mul_comm]

/-- `𝒰_N(t)` is the `N`-th power of `𝒮₁(t/N)` for the generators `-i H_j`. -/
theorem trotter_eq_productFormula {p : ℕ} (H : Fin p → 𝔸) (t : ℝ) (N : ℕ) :
    trotter H t N =
      productFormula (fun j ↦ (-Complex.I) • H j) (lieList (List.finRange p).reverse) (t / N) ^
        N := by
  rw [trotter, productFormula_eq_prod, lieList, List.map_map, List.map_reverse,
    List.reverse_reverse, List.ofFn_eq_map]
  simp only [Function.comp_def, mul_one, smul_neg_I_smul]

/-- `𝒰_{2,N}(t)` is the `N`-th power of `𝒮₂(t/N)` for the generators `-i H_j`. -/
theorem symmetricTrotter_eq_productFormula {p : ℕ} (H : Fin p → 𝔸) (t : ℝ) (N : ℕ) :
    symmetricTrotter H t N =
      productFormula (fun j ↦ (-Complex.I) • H j) (strangList (List.finRange p)) (t / N) ^ N := by
  have h2 : t / (2 * N) = t / N * (1 / 2) := by ring
  rw [symmetricTrotter, productFormula_eq_prod, strangList, List.ofFn_eq_map, h2]
  simp only [List.map_append, List.map_map, List.map_reverse, List.reverse_append,
    List.reverse_reverse, List.prod_append, Function.comp_def, smul_neg_I_smul]

/-- **The product formula in the order of a list**: if every part occurs once in `order`, then
`(∏_{j ∈ order} e^{-i H_j t/N})^N` is `𝒰_N(t)` for a permutation of the parts. -/
theorem exists_trotter_comp_perm_eq {order : List (Fin p)}
    (h : order.Perm (List.finRange p)) : ∃ σ : Equiv.Perm (Fin p), ∀ (t : ℝ) (N : ℕ),
      trotter (H ∘ σ) t N =
        (order.map fun j ↦ exp ((-Complex.I * (t / N : ℝ)) • H j)).prod ^ N := by
  have hp : order.length = p := by rw [h.length_eq, List.length_finRange]
  have hinj : Function.Injective fun i : Fin p ↦ order.get (i.cast hp.symm) := fun i j hij ↦
    Fin.cast_injective _ (List.nodup_iff_injective_get.mp
      (h.nodup_iff.mpr (List.nodup_finRange p)) hij)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun t N ↦ ?_⟩
  have e : List.ofFn (fun i : Fin p ↦ order.get (i.cast hp.symm)) = order :=
    List.ext_get (by simp [hp]) fun i _ _ ↦ by simp
  conv_rhs => rw [← e, List.map_ofFn]
  rfl

end Formula

/-! ### The bounds of arXiv:1804.02082 -/

section Source

variable {𝔸 : Type*}

/-- For a self-adjoint element `H` of a C*-algebra and real `u`, `e^{-iuH}` is a contraction (it is
unitary). -/
theorem norm_exp_neg_I_smul_le_one [CStarAlgebra 𝔸] {H : 𝔸} (hH : IsSelfAdjoint H) (u : ℝ) :
    ‖exp ((-Complex.I * u) • H)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  refine CStarRing.norm_le_one_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint ?_)
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq, ← neg_smul]
  simp

variable [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {p : ℕ} (H : Fin p → 𝔸)
  (hH : ∀ (j : Fin p) (u : ℝ), ‖exp ((-Complex.I * u) • H j)‖ ≤ 1)
include hH

/-- **First-order Trotter error** (arXiv:1804.02082, `Firstorder`, lines 531–540). For elements
`H_1, …, H_p` of a complete normed algebra whose exponentials `e^{-iuH_j}` are contractions, such
as the self-adjoint elements of a C*-algebra (`ProductFormula.norm_exp_neg_I_smul_le_one`), with
sum `H` and `𝒰(t) = e^{-itH}`, `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) ∑_{j<k} ‖[H_j, H_k]‖`. -/
theorem norm_exp_sub_trotter_le (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ j, H j) - trotter H t N‖ ≤
      t ^ 2 / (2 * N) * ∑ j, ∑ k with j < k, ‖H j * H k - H k * H j‖ := by
  have h := norm_lie_sub_exp_le_of_contractive (A := fun j ↦ (-Complex.I) • H j)
    (fun k u ↦ by rw [smul_neg_I_smul]; exact hH k u) (List.ofFn Fin.rev) t hN
  have hprod : lie (fun j ↦ (-Complex.I) • H j) (List.ofFn Fin.rev) t N = trotter H t N := by
    rw [trotter, lie, step, List.map_ofFn, reverse_ofFn, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div]
    simp only [Function.comp_def, Fin.rev_rev, Complex.coe_smul, smul_neg_I_smul]
  have hgen : gen H (List.ofFn Fin.rev) = ∑ j, H j := by
    rw [gen, List.map_ofFn, List.sum_ofFn]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hcomm : commSum H (List.ofFn Fin.rev) =
      ∑ j, ∑ k with j < k, ‖H j * H k - H k * H j‖ := by
    rw [commSum_ofFn]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦
      Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev, norm_sub_rev (H j.rev * _)]
  rwa [hprod, gen_smul, hgen, commSum_smul, hcomm, norm_sub_rev, Complex.coe_smul,
    smul_neg_I_smul, norm_neg, Complex.norm_I, one_pow, one_mul] at h

/-- **First-order Trotter error in every order of the factors.** The bound of
`ProductFormula.norm_exp_sub_trotter_le` is a sum over unordered pairs, and holds with the same
right-hand side for the product formula with the factors `H_{σ 1}, …, H_{σ p}`. The source
(arXiv:1804.02082) uses the two orders `sequence` (line 520) and `Trott` (line 560). -/
theorem norm_exp_sub_trotter_perm_le (σ : Equiv.Perm (Fin p)) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ j, H j) - trotter (H ∘ σ) t N‖ ≤
      t ^ 2 / (2 * N) * ∑ j, ∑ k with j < k, ‖H j * H k - H k * H j‖ := by
  have h := norm_exp_sub_trotter_le (H ∘ σ) (fun j ↦ hH (σ j)) t hN
  have e := (commSum_ofFn H σ).symm.trans
    ((commSum_perm H (Equiv.Perm.ofFn_comp_perm σ id)).trans (commSum_ofFn H id))
  exact (Equiv.sum_comp σ H ▸ h).trans_eq (congrArg _ e)

/-- **Second-order Trotter error** (arXiv:1804.02082, `ZweiteOrdnung` and `Secondorder`,
lines 543–555). For elements `H_1, …, H_p` of a complete normed algebra whose exponentials
`e^{-iuH_j}` are contractions, with sum `H`,
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) ∑_k (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)` with
`R_k = H_{k+1} + ⋯ + H_p`. The term `k = p` of the sum vanishes; the source sums to `p - 1`. -/
theorem norm_exp_sub_symmetricTrotter_le (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ j, H j) - symmetricTrotter H t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * ∑ k, (‖(H k * ∑ j with k < j, H j - (∑ j with k < j, H j) * H k) *
        ∑ j with k < j, H j - (∑ j with k < j, H j) * (H k * ∑ j with k < j, H j -
          (∑ j with k < j, H j) * H k)‖ +
        ‖(H k * ∑ j with k < j, H j - (∑ j with k < j, H j) * H k) * H k -
          H k * (H k * ∑ j with k < j, H j - (∑ j with k < j, H j) * H k)‖ / 2) := by
  have h := norm_strang_sub_exp_le_nested_of_contractive (A := fun j ↦ (-Complex.I) • H j)
    (fun k u ↦ by rw [smul_neg_I_smul]; exact hH k u) (List.ofFn id) t hN
  have hprod : strang (fun j ↦ (-Complex.I) • H j) (List.ofFn id) t N =
      symmetricTrotter H t N := by
    rw [symmetricTrotter_eq_productFormula, strang, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, productFormula_strangList, List.ofFn_id]
  have hgen : gen H (List.ofFn id) = ∑ j, H j := by
    rw [gen, List.map_ofFn, List.sum_ofFn]
    rfl
  rwa [hprod, gen_smul, hgen, nestedSum_smul, nestedSum_ofFn, norm_sub_rev, Complex.coe_smul,
    smul_neg_I_smul, norm_neg, Complex.norm_I, one_pow, one_mul] at h

end Source

end ProductFormula
