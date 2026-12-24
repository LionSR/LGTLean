/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import QICLean.Analysis.Exponential.HermitianProductFormula

/-!
# Trotter error bounds

For Hermitian matrices `H_1, …, H_p` with sum `H`, the first-order product formula
`𝒰_N(t) = (∏_j e^{-i H_j t/N})^N` and the second-order formula
`𝒰_{2,N}(t) = (e^{-i H_1 t/2N} ⋯ e^{-i H_{p-1} t/2N} e^{-i H_p t/N} e^{-i H_{p-1} t/2N} ⋯
e^{-i H_1 t/2N})^N` approximate `𝒰(t) = e^{-itH}` in operator norm:

* `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) ∑_{j<k} ‖[H_j, H_k]‖` (`Firstorder`);
* `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) ∑_k (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)`,
  `R_k = H_{k+1} + ⋯ + H_p` (`Secondorder`).

The two products are QICLean's `ProductFormula.lieEvolution` and `ProductFormula.strangEvolution`,
and the first bound is its `ProductFormula.norm_lieEvolution_sub_le`, restated here with the sum
over pairs written as in the source. QICLean bounds the second-order formula
only by first-order commutators times the total norm; the nested-commutator bound is proved here.

One symmetric step for two elements is bounded by differentiating
`Φ(s) = e^{(1-s)(2h+y)} e^{sh} e^{sy} e^{sh}`: its derivative is
`e^{(1-s)(2h+y)} e^{sh} γ(s) e^{sy} e^{sh}` with
`γ(s) = (e^{sy} h e^{-sy} - h) + (y - e^{-sh} y e^{sh})`. Since `γ(0) = 0` and the derivative of
`γ` is `(e^{-sh} C e^{sh} - C) - (e^{sy} C e^{-sy} - C)`, `C = [h, y]`, one gets
`‖γ(s)‖ ≤ s²/2 (‖[h, C]‖ + ‖[y, C]‖)` when all exponentials are contractions, and
`‖e^h e^y e^h - e^{2h + y}‖ ≤ (‖[h, C]‖ + ‖[y, C]‖)/6`. With `h = -iτH_k/2` and
`y = -iτR_k` this is `τ³/12 (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)`; the symmetric
formula peels off one `H_k` at a time, and `N` steps of unitaries add up.

These statements mention no gauge theory and move to QICLean, next to
`QICLean/Analysis/Exponential/HermitianProductFormula.lean`, once their interface is settled.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, section "Error bounds
for Trotterized time evolutions in lattice gauge theory": the first-order formula and its
bound `Firstorder` (lines 532–541), the second-order formula `ZweiteOrdnung` and its bound
`Secondorder` (lines 543–557). The source states the second-order bound with `t³` for `t ≥ 0`;
the statement here carries `|t|³` and holds for every real `t`.

## Main definitions

* `ProductFormula.nestedSum` — `∑_k (‖[[A_k, R_k], R_k]‖ + ½ ‖[[A_k, R_k], A_k]‖)`.

## Main results

* `ProductFormula.lieEvolution_finRange_reverse`, `ProductFormula.strangEvolution_finRange` — the
  product formulas of QICLean, for a family over `Fin p`, are `𝒰_N(t)` and `𝒰_{2,N}(t)`.
* `ProductFormula.norm_exp_mul_mul_exp_neg_sub_le` — `‖e^{sx} c e^{-sx} - c‖ ≤ s ‖[x, c]‖`.
* `ProductFormula.commSum_ofFn`, `ProductFormula.nestedSum_ofFn` — the commutator sums over
  `List.ofFn` as sums over positions.
* `ProductFormula.norm_lie_sum_sum_le_sum_norm` — the commutator of two sums of terms, counting
  only the pairs that need not commute.
* `ProductFormula.norm_exp_mul_exp_mul_exp_sub_exp_le_nested` — one symmetric step for two
  elements, in nested commutators.
* `ProductFormula.norm_symmStep_sub_exp_le_nested` — one symmetric step for a family.
* `ProductFormula.norm_strangEvolution_sub_le_nested` — the second-order formula for Hermitian
  matrices, in nested commutators.
* `ProductFormula.norm_exp_sub_trotter_le` — `Firstorder`, as stated in the source.
* `ProductFormula.norm_exp_sub_symmetricTrotter_le` — `Secondorder`, as stated in the source.
-/

open NormedSpace Set Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

/-! ### Commutators of sums -/

section Commutator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [NormedRing R]

/-- `‖[a, b]‖ = ‖[b, a]‖`. -/
theorem norm_lie_comm (a b : R) : ‖⁅a, b⁆‖ = ‖⁅b, a⁆‖ := by
  rw [← lie_skew, norm_neg]

/-- `‖[x, y]‖ ≤ 2 a b` for `‖x‖ ≤ a` and `‖y‖ ≤ b`. -/
theorem norm_lie_le_of_le {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⁅x, y⁆‖ ≤ 2 * a * b := by
  have ha := (norm_nonneg x).trans hx
  calc ‖x * y - y * x‖ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ a * b + b * a := by gcongr; exact (norm_nonneg y).trans hy
    _ = 2 * a * b := by ring

variable {α β : Type*} (s : Finset α) (s' : Finset β) (f : α → R) (g : β → R) (r : α → β → Prop)
  [∀ a b, Decidable (r a b)] (hc : ∀ a ∈ s, ∀ b ∈ s', ¬r a b → Commute (f a) (g b))
include hc

/-- **The commutator of two sums of local terms**: if `f a` and `g b` commute unless `r a b` (for
local terms: unless their supports meet), then
`‖[∑_a f a, ∑_b g b]‖ ≤ ∑_a ∑_{b, r a b} ‖[f a, g b]‖`. The local commutators enter exactly, so
that sharp bounds on them, as in arXiv:1804.02082, lines 1104–1122, can be used. -/
theorem norm_lie_sum_sum_le_sum_norm :
    ‖⁅∑ a ∈ s, f a, ∑ b ∈ s', g b⁆‖ ≤ ∑ a ∈ s, ∑ b ∈ s' with r a b, ‖⁅f a, g b⁆‖ := by
  have e : ⁅∑ a ∈ s, f a, ∑ b ∈ s', g b⁆ = ∑ a ∈ s, ∑ b ∈ s' with r a b, ⁅f a, g b⁆ := by
    rw [sum_lie]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [lie_sum]
    exact (Finset.sum_filter_of_ne fun b hb hne ↦ not_not.mp fun h ↦
      hne (hc a ha b hb h).lie_eq).symm
  rw [e]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)

/-- **The commutator of two sums of local terms, counted**: if moreover `‖[f a, g b]‖ ≤ κ` for the
pairs related by `r`, then `‖[∑_a f a, ∑_b g b]‖ ≤ κ #{(a, b) | r a b}`. -/
theorem norm_lie_sum_sum_le {κ : ℝ} (h : ∀ a ∈ s, ∀ b ∈ s', r a b → ‖⁅f a, g b⁆‖ ≤ κ) :
    ‖⁅∑ a ∈ s, f a, ∑ b ∈ s', g b⁆‖ ≤ κ * ∑ a ∈ s, ((s'.filter (r a)).card : ℝ) := by
  refine (norm_lie_sum_sum_le_sum_norm s s' f g r hc).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ (Finset.sum_le_card_nsmul _ _ κ fun b hb ↦ ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_comm])
  exact h a ha b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2

end Commutator

/-- The pairs `(a, b)` related by `r` with `a` in an earlier part than `b`, counted part by part. -/
theorem sum_sum_card_fiber {T : Type*} [Fintype T] {p : ℕ} (grp : T → Fin p) (r : T → T → Prop)
    [DecidableRel r] :
    ∑ i, ∑ j with i < j, ∑ a with grp a = i,
        ((Finset.univ.filter fun b ↦ grp b = j ∧ r a b).card : ℝ) =
      ∑ a, ((Finset.univ.filter fun b ↦ grp a < grp b ∧ r a b).card : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ grp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain rfl := (Finset.mem_filter.mp ha).2
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [ite_and]

/-! ### Conjugation by contractive exponentials -/

section Nested

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- `e^{ux} e^{-ux} = 1`. -/
theorem exp_smul_mul_exp_neg_smul (x : 𝔸) (u : ℝ) : exp (u • x) * exp ((-u) • x) = 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [← exp_add_of_commute (((Commute.refl x).smul_left u).smul_right (-u)), ← add_smul,
    add_neg_cancel, zero_smul, exp_zero]

/-- `e^{-ux} e^{ux} = 1`. -/
theorem exp_neg_smul_mul_exp_smul (x : 𝔸) (u : ℝ) : exp ((-u) • x) * exp (u • x) = 1 := by
  simpa only [neg_neg] using exp_smul_mul_exp_neg_smul x (-u)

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
    ‖exp (s • x) * c * exp ((-s) • x) - c‖ ≤ s * ‖⁅x, c⁆‖ := by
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
    ‖exp ((-s) • x) * c * exp (s • x) - c‖ ≤ s * ‖⁅x, c⁆‖ := by
  have h := norm_exp_mul_mul_exp_neg_sub_le (x := -x) (fun u ↦ by
    rw [smul_neg, ← neg_smul]; exact hx _) c hs
  rwa [smul_neg, ← neg_smul, neg_smul_neg, neg_lie, norm_neg] at h

/-- The defect `γ(s) = (e^{sy} h e^{-sy} - h) + (y - e^{-sh} y e^{sh})` of one symmetric step
is at most `s²/2 (‖[h, [h, y]]‖ + ‖[y, [h, y]]‖)`. -/
private theorem norm_defect_le {h y : 𝔸} (hh : ∀ u : ℝ, ‖exp (u • h)‖ ≤ 1)
    (hy : ∀ u : ℝ, ‖exp (u • y)‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • y) * h * exp ((-s) • y) - h + (y - exp ((-s) • h) * y * exp (s • h))‖ ≤
      (‖⁅h, ⁅h, y⁆⁆‖ + ‖⁅y, ⁅h, y⁆⁆‖) * (s ^ 2 / 2) := by
  set C := ⁅h, y⁆ with hC
  set K := ‖⁅h, C⁆‖ + ‖⁅y, C⁆‖ with hK
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ ↦ exp (u • y) * h * exp ((-u) • y) - h + (y - exp ((-u) • h) * y * exp (u • h)))
      ((exp ((-u) • h) * C * exp (u • h) - C) - (exp (u • y) * C * exp ((-u) • y) - C)) u := by
    intro u
    refine (((((hasDerivAt_exp_smul_const (𝕂 := ℝ) y u).mul_const h).mul
      (hasDerivAt_exp_neg_smul' y u)).sub_const h).add
      ((((hasDerivAt_exp_neg_smul h u).mul_const y).mul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) h u)).const_sub y)).congr_deriv ?_
    rw [hC, Ring.lie_def]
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
      (‖⁅h, ⁅h, y⁆⁆‖ + ‖⁅y, ⁅h, y⁆⁆‖) / 6 := by
  set z := h + h + y with hz
  set K := ‖⁅h, ⁅h, y⁆⁆‖ + ‖⁅y, ⁅h, y⁆⁆‖ with hK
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

/-- The sum over the positions after the first. -/
theorem sum_filter_zero_lt {p : ℕ} (g : Fin (p + 1) → M) :
    ∑ j with (0 : Fin (p + 1)) < j, g j = ∑ j : Fin p, g j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos]

/-- The sum over the positions after `i + 1`, one position further on. -/
theorem sum_filter_succ_lt {p : ℕ} (i : Fin p) (g : Fin (p + 1) → M) :
    ∑ j with i.succ < j, g j = ∑ j with i < j, g j.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

end Sums

/-! ### Families -/

section Family

variable {𝔸 κ : Type*} [NormedRing 𝔸]

/-- `∑_k (‖[[A_k, R_k], R_k]‖ + ½ ‖[[A_k, R_k], A_k]‖)` over the positions `k` of `order`, where
`R_k` is the sum of the generators after the position `k`: the sum in the second-order bound
`Secondorder` of arXiv:1804.02082 (lines 551–556). -/
noncomputable def nestedSum (A : κ → 𝔸) : List κ → ℝ
  | [] => 0
  | a :: l => ‖⁅⁅A a, gen A l⁆, gen A l⁆‖ + ‖⁅⁅A a, gen A l⁆, A a⁆‖ / 2 + nestedSum A l

variable (A : κ → 𝔸)

@[simp] theorem nestedSum_nil : nestedSum A [] = 0 := rfl

theorem nestedSum_cons (a : κ) (l : List κ) :
    nestedSum A (a :: l) =
      ‖⁅⁅A a, gen A l⁆, gen A l⁆‖ + ‖⁅⁅A a, gen A l⁆, A a⁆‖ / 2 + nestedSum A l := rfl

theorem nestedSum_nonneg : ∀ l : List κ, 0 ≤ nestedSum A l
  | [] => le_rfl
  | a :: l => by
    rw [nestedSum_cons]
    have := nestedSum_nonneg l
    positivity

/-- `nestedSum` over `List.ofFn f` as a sum over positions, with `R_k = ∑_{j > k} A_{f j}`. -/
theorem nestedSum_ofFn : ∀ {p : ℕ} (f : Fin p → κ),
    nestedSum A (List.ofFn f) =
      ∑ k, (‖⁅⁅A (f k), ∑ j with k < j, A (f j)⁆, ∑ j with k < j, A (f j)⁆‖ +
        ‖⁅⁅A (f k), ∑ j with k < j, A (f j)⁆, A (f k)⁆‖ / 2)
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
    commSum A (List.ofFn f) = ∑ j, ∑ k with j < k, ‖⁅A (f j), A (f k)⁆‖
  | 0, _ => by simp
  | p + 1, f => by
    rw [List.ofFn_succ, commSum_cons, commSum_ofFn fun i ↦ f i.succ, Fin.sum_univ_succ,
      sum_filter_zero_lt (fun k ↦ ‖⁅A (f 0), A (f k)⁆‖), List.map_ofFn,
      List.sum_ofFn]
    simp only [sum_filter_succ_lt _ fun k ↦ ‖⁅A (f _), A (f k)⁆‖]
    rfl

variable [NormedAlgebra ℂ 𝔸]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Scaling the generators by `c` scales `nestedSum` by `‖c‖³`. -/
theorem nestedSum_smul (c : ℂ) : ∀ l : List κ,
    nestedSum (fun k ↦ c • A k) l = ‖c‖ ^ 3 * nestedSum A l
  | [] => by simp
  | a :: l => by
    simp only [nestedSum_cons, gen_smul, nestedSum_smul c l, smul_lie, lie_smul, norm_smul]
    ring

variable [CompleteSpace 𝔸] {A}

/-- **One symmetric step of a family, in nested commutators.** If `e^{u ∑_{k ∈ l} A_k}` is a
contraction for every list `l` and real `u`, then for real `r`
`‖∏^{sym}_{k ∈ order} e^{r A_k} - e^{r ∑_k A_k}‖ ≤ |r|³/12 ∑_k (‖[[A_k, R_k], R_k]‖ +
½ ‖[[A_k, R_k], A_k]‖)`. -/
theorem norm_symmStep_sub_exp_le_nested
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
        (norm_mul_le_of_norm_le_one_left e1).trans (norm_symmStep_sub_exp_le_nested hA r l)
    have hn : ‖exp h * exp y * exp h - exp (h + h + y)‖ ≤
        |r| ^ 3 / 12 * (‖⁅⁅A a, R⁆, R⁆‖ + ‖⁅⁅A a, R⁆, A a⁆‖ / 2) := by
      refine (norm_exp_mul_exp_mul_exp_sub_exp_le_nested hexph hexpy hexphhy).trans_eq ?_
      rw [norm_lie_comm _ R, norm_lie_comm _ (A a)]
      simp only [hh, hy, smul_lie, lie_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_two]
      ring
    rw [hstep, ← hhhy, hsplit, nestedSum_cons]
    refine (norm_add_le _ _).trans ((add_le_add h1 hn).trans_eq ?_)
    ring

end Family

/-! ### Hermitian matrices -/

section Hermitian

variable {n κ : Type*} [Fintype n] [DecidableEq n] {H : κ → Matrix n n ℂ}

/-- `e^{-isG}` is the unitary path of `G` at `-s`. -/
theorem exp_neg_I_mul_smul (G : Matrix n n ℂ) (s : ℝ) :
    exp ((-Complex.I * s) • G) = hermitianUnitaryPath G (-s) := by
  rw [hermitianUnitaryPath, ← Complex.coe_smul, smul_smul]
  congr 2
  push_cast
  ring

private theorem norm_exp_ofReal_smul_gen_le (hH : ∀ k, (H k).IsHermitian) (l : List κ) (u : ℝ) :
    ‖exp ((u : ℂ) • gen (fun k ↦ Complex.I • H k) l)‖ ≤ 1 := by
  rw [gen_smul, Complex.coe_smul]
  exact CStarRing.norm_le_one_of_mem_unitary
    (hermitianUnitaryPath_mem_unitary (isHermitian_gen hH l) u)

/-- **Second-order error, in nested commutators.** For Hermitian `H_k`,
`‖strangEvolution H order t m - e^{-itH}‖ ≤ |t|³/(12m²) ∑_k (‖[[H_k, R_k], R_k]‖ +
½ ‖[[H_k, R_k], H_k]‖)`, `H = ∑_{k ∈ order} H_k` and `R_k` the sum after the position `k`. -/
theorem norm_strangEvolution_sub_le_nested (hH : ∀ k, (H k).IsHermitian) (order : List κ)
    (t : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖strangEvolution H order t m - hermitianUnitaryPath (gen H order) (-t)‖ ≤
      |t| ^ 3 / (12 * m ^ 2) * nestedSum H order := by
  set A : κ → Matrix n n ℂ := fun k ↦ Complex.I • H k with hA
  have hr : ((-t : ℝ) : ℂ) / m = ((-t / m : ℝ) : ℂ) := by push_cast; ring
  have hstep : ‖symmStep A order ((-t / m : ℝ) : ℂ)‖ ≤ 1 := by
    have h2 : ((-t / m : ℝ) : ℂ) / 2 = ((-t / m / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [symmStep, h2]
    exact CStarRing.norm_le_one_of_mem_unitary
      (mul_mem (step_smul_I_mem_unitary hH _ _) (step_smul_I_mem_unitary hH _ _))
  have hexp : hermitianUnitaryPath (gen H order) (-t) =
      exp (((-t / m : ℝ) : ℂ) • gen A order) ^ m := by
    rw [← hr, exp_smul_div_pow hm.ne', hA, gen_smul, Complex.coe_smul]
    rfl
  have h := ProductFormula.norm_pow_sub_pow_le hstep
    (norm_exp_ofReal_smul_gen_le hH order (-t / m)) m
  rw [strangEvolution, strang, hr, hexp]
  refine h.trans ?_
  have h1 := norm_symmStep_sub_exp_le_nested (norm_exp_ofReal_smul_gen_le hH) (-t / m) order
  simp only [nestedSum_smul, Complex.norm_I, one_pow, one_mul] at h1
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc (m : ℝ) * 1 ^ (m - 1) * ‖symmStep A order ((-t / m : ℝ) : ℂ) -
        exp (((-t / m : ℝ) : ℂ) • gen A order)‖
      ≤ m * (|-t / m| ^ 3 / 12 * nestedSum H order) := by
        rw [one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left h1 hm'.le
    _ = |t| ^ 3 / (12 * m ^ 2) * nestedSum H order := by
        rw [abs_div, abs_neg, Nat.abs_cast]
        field_simp

end Hermitian

/-! ### The bounds of arXiv:1804.02082 -/

section Source

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} (H : Fin p → Matrix n n ℂ)

/-- **The first-order product formula of a finite family**:
`𝒰_N(t) = (∏_j e^{-i H_j t/N})^N`, the product written with `H_1` on the left
(arXiv:1804.02082, lines 532–535), is QICLean's `lieEvolution` for the reversed order. -/
theorem lieEvolution_finRange_reverse (t : ℝ) (N : ℕ) :
    lieEvolution H (List.finRange p).reverse t N =
      (List.ofFn fun j ↦ exp ((-Complex.I * (t / N : ℝ)) • H j)).prod ^ N := by
  rw [lieEvolution_eq, List.map_reverse, List.reverse_reverse, List.ofFn_eq_map]
  simp only [exp_neg_I_mul_smul, neg_div]

/-- **The second-order product formula of a finite family**, `ZweiteOrdnung` of
arXiv:1804.02082 (lines 543–548):
`𝒰_{2,N}(t) = (e^{-i H_1 t/2N} ⋯ e^{-i H_p t/2N} e^{-i H_p t/2N} ⋯ e^{-i H_1 t/2N})^N`, in which
the two middle factors are `e^{-i H_p t/N}`, is QICLean's `strangEvolution`. -/
theorem strangEvolution_finRange (t : ℝ) (N : ℕ) :
    strangEvolution H (List.finRange p) t N =
      ((List.ofFn fun j ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • H j)).prod *
        (List.ofFn fun j ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • H j)).reverse.prod) ^ N := by
  have h : ∀ j, exp ((((-t : ℝ) : ℂ) / N / 2) • (Complex.I • H j)) =
      exp ((-Complex.I * (t / (2 * N) : ℝ)) • H j) := fun j ↦ by
    rw [smul_smul]
    congr 2
    push_cast
    ring
  simp only [strangEvolution, strang, symmStep, step, List.map_reverse, List.reverse_reverse,
    List.ofFn_eq_map, h]

private theorem gen_finRange : gen H (List.finRange p) = ∑ j, H j := by
  rw [gen, ← List.ofFn_eq_map, List.sum_ofFn]

/-- **First-order Trotter error** (arXiv:1804.02082, `Firstorder`, lines 532–541). For
Hermitian `H_1, …, H_p` with sum `H`, `𝒰(t) = e^{-itH}` and `𝒰_N(t) = (∏_j e^{-i H_j t/N})^N`
(`lieEvolution_finRange_reverse`), `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) ∑_{j<k} ‖[H_j, H_k]‖`. -/
theorem norm_exp_sub_trotter_le (hH : ∀ j, (H j).IsHermitian) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ j, H j) - lieEvolution H (List.finRange p).reverse t N‖ ≤
      t ^ 2 / (2 * N) * ∑ j, ∑ k with j < k, ‖⁅H j, H k⁆‖ := by
  have h := norm_lieEvolution_sub_le hH (List.finRange p).reverse t hN
  have hgen : gen H (List.finRange p).reverse = ∑ j, H j := by
    rw [← gen_finRange, gen, gen, List.map_reverse, List.sum_reverse]
  have hcomm : commSum H (List.finRange p).reverse = ∑ j, ∑ k with j < k, ‖⁅H j, H k⁆‖ := by
    rw [List.finRange_reverse, ← List.ofFn_eq_map, commSum_ofFn]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦
      Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev, norm_lie_comm (H j.rev)]
  rwa [hgen, hcomm, norm_sub_rev, ← exp_neg_I_mul_smul] at h

/-- **Second-order Trotter error** (arXiv:1804.02082, `ZweiteOrdnung` and `Secondorder`,
lines 543–557). For Hermitian `H_1, …, H_p` with sum `H` and the symmetric product `𝒰_{2,N}(t)`
(`strangEvolution_finRange`),
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) ∑_k (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)` with
`R_k = H_{k+1} + ⋯ + H_p`. The term `k = p` of the sum vanishes; the source sums to `p - 1`. -/
theorem norm_exp_sub_symmetricTrotter_le (hH : ∀ j, (H j).IsHermitian) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ j, H j) - strangEvolution H (List.finRange p) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * ∑ k, (‖⁅⁅H k, ∑ j with k < j, H j⁆, ∑ j with k < j, H j⁆‖ +
        ‖⁅⁅H k, ∑ j with k < j, H j⁆, H k⁆‖ / 2) := by
  have h := norm_strangEvolution_sub_le_nested hH (List.finRange p) t hN
  rwa [gen_finRange, ← List.ofFn_id, nestedSum_ofFn, List.ofFn_id, norm_sub_rev,
    ← exp_neg_I_mul_smul] at h

end Source

end ProductFormula
