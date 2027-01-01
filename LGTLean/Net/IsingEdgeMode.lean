/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FieldResponse

/-!
# An end spin of an open quantum Ising chain

Write `Z j` for the spin at site `p j` and `X i` for the flip of spin `i`. In the
convention of minus the Hamiltonian the interaction is `a Z j Z (j+1)` and the
transverse field is `b X i`. If `q a = b`, set
```
A = ∑_{j=0}^n q^j Z j X (p 0) ... X (p (j-1)).
```
Consecutive terms in the commutator with the Hamiltonian cancel. We use both signs
of a field at the left endpoint and the two trial functions `g ± x A g`. This gives
a lower bound on the response with an explicit error from the right endpoint.

Compare Fendley, arXiv:1209.0472, (8)–(10), for the edge mode. Here the chain is
finite and we allow extra spins subject only to the same transverse field.
**Local fix.** The left commutator printed after (10) needs a factor `-2i` in
the notation of the paper. See `docs/paper-gaps/f12_ising_commutator.tex`.

This calculation belongs with `LGT.FieldResponse` when that file moves to QICLean.
-/

open Matrix Finset LGT.FieldResponse

noncomputable section

namespace LGT.Ising.EdgeMode

variable {G I : Type*} [CommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

/-- An open chain on `n + 1` sites, in a possibly larger set of spins. -/
structure IsChain (M : Matrix G G ℝ) (d : I → G) (p : ℕ → I)
    (Z : ℕ → G → ℝ) (n : ℕ) (a b c : ℝ) : Prop where
  inj : Set.InjOn p (Set.Iic n)
  flip : ∀ i, d i * d i = 1
  sign : ∀ j ≤ n, ∀ x, Z j x * Z j x = 1
  move : ∀ j ≤ n, ∀ i x, Z j (x * d i) = if i = p j then -Z j x else Z j x
  act : ∀ g x, (M *ᵥ g) x =
    (c + a * ∑ j ∈ range n, Z j x * Z (j + 1) x) * g x + b * ∑ i, g (x * d i)

variable {M : Matrix G G ℝ} {d : I → G} {p : ℕ → I}
  {Z : ℕ → G → ℝ} {n : ℕ} {a b c : ℝ} (h : IsChain M d p Z n a b c)

/-- Flip the first `k` spins of the chain. -/
def prefixFlip (d : I → G) (p : ℕ → I) (k : ℕ) : G := ∏ j ∈ range k, d (p j)

omit [Fintype G] [Fintype I] [DecidableEq I] in
private theorem next (k : ℕ) :
    prefixFlip d p (k + 1) = prefixFlip d p k * d (p k) := prod_range_succ _ _

include h in
private theorem twice (k : ℕ) : prefixFlip d p k * prefixFlip d p k = 1 := by
  simp only [prefixFlip, ← prod_mul_distrib, h.flip, prod_const_one]

include h in
private theorem moved {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n + 1) (x : G) :
    Z j (x * prefixFlip d p k) = if j < k then -Z j x else Z j x := by
  induction k with
  | zero => simp [prefixFlip]
  | succ k ih =>
    have he : p k = p j ↔ k = j := ⟨fun e ↦ h.inj (show k ≤ n by omega) hj e, congrArg p⟩
    rw [next, ← mul_assoc, h.move j hj, ih (by omega)]
    simp only [he]
    split_ifs <;> first | rfl | omega

/-- A spin at `p j` times a string of flips stopping just before it. -/
def majorana (d : I → G) (p : ℕ → I) (Z : ℕ → G → ℝ) (j : ℕ) (g : G → ℝ) (x : G) : ℝ :=
  Z j x * g (x * prefixFlip d p j)

/-- A finite sum of Majorana operators localized near `p 0` for `|q| < 1`. -/
def mode (d : I → G) (p : ℕ → I) (Z : ℕ → G → ℝ) (n : ℕ) (q : ℝ)
    (g : G → ℝ) (x : G) : ℝ :=
  ∑ j ∈ range (n + 1), q ^ j * majorana d p Z j g x

include h in
private theorem norm_string {j : ℕ} (hj : j ≤ n) (r : G) (g : G → ℝ) :
    ∑ x, (Z j x * g (x * r)) ^ 2 = ∑ x, g x ^ 2 := by
  simp only [mul_pow, show ∀ x, Z j x ^ 2 = 1 from fun x ↦ (sq _).trans (h.sign j hj x), one_mul]
  exact Equiv.sum_comp (Equiv.mulRight r) (fun x ↦ g x ^ 2)

include h in
private theorem ortho {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) {g : G → ℝ}
    (hg : ∑ x, g x ^ 2 = 1) :
    ∑ x, majorana d p Z j g x * majorana d p Z k g x = if j = k then 1 else 0 := by
  split_ifs with he
  · subst k
    simp only [← sq, majorana, norm_string h hj, hg]
  set r := prefixFlip d p j
  set s := prefixFlip d p k
  let F (x : G) := majorana d p Z j g x * majorana d p Z k g x
  have hh : ∑ x, F x = -∑ x, F x := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (r * s))]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    change F (x * (r * s)) = -F x
    have e₁ : x * (r * s) * r = x * s := by
      rw [mul_assoc, mul_right_comm r s r, show r * r = 1 from twice h _, one_mul]
    have e₂ : x * (r * s) * s = x * r := by
      rw [mul_assoc, mul_assoc r s s, show s * s = 1 from twice h _, mul_one]
    dsimp only [F, majorana]
    rw [e₁, e₂, ← mul_assoc x r s]
    simp only [r, s, moved h hj (show k ≤ n + 1 by omega), moved h hk (show k ≤ n + 1 by omega),
      moved h hj (show j ≤ n + 1 by omega), moved h hk (show j ≤ n + 1 by omega), lt_self_iff_false,
      ite_false]
    rcases lt_or_gt_of_ne he with hl | hl <;>
      simp only [hl, not_lt.mpr hl.le, ite_true, ite_false] <;> ring
  exact eq_zero_of_neg_eq hh.symm

include h in
private theorem dot_mode {g : G → ℝ} (hg : ∑ x, g x ^ 2 = 1) {i : ℕ} (hi : i ≤ n) (q : ℝ) :
    ∑ x, majorana d p Z i g x * mode d p Z n q g x = q ^ i := by
  simp only [mode, mul_sum, mul_left_comm (majorana d p Z i g _) (q ^ _) _]
  rw [sum_comm, sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [← mul_sum, ortho h hi hi hg, ite_eq_left rfl, mul_one]
  · intro j hj hji
    rw [← mul_sum, ortho h hi (Nat.le_of_lt_succ (mem_range.mp hj)) hg,
      ite_eq_right hji.symm, mul_zero]

include h in
/-- The normalization of the mode is independent of the unit vector it acts on. -/
theorem norm_mode {g : G → ℝ} (hg : ∑ x, g x ^ 2 = 1) (q : ℝ) :
    ∑ x, mode d p Z n q g x ^ 2 = ∑ j ∈ range (n + 1), (q ^ 2) ^ j := by
  simp only [sq (mode _ _ _ _ _ _ _)]
  conv_lhs => arg 2; ext x; lhs; unfold mode
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_sum, dot_mode h hg (Nat.le_of_lt_succ (mem_range.mp hj)), ← sq,
    ← pow_mul, mul_comm j, pow_mul]

include h in
/-- The overlap with the left endpoint is exactly one, before normalization. -/
theorem left_overlap {g : G → ℝ} (hg : ∑ x, g x ^ 2 = 1) (q : ℝ) :
    ∑ x, Z 0 x * g x * mode d p Z n q g x = 1 := by
  have he : majorana d p Z 0 g = fun x ↦ Z 0 x * g x := by
    funext x
    simp [majorana, prefixFlip]
  simpa only [he, pow_zero] using dot_mode h hg (Nat.zero_le n) q

include h in
private theorem bond_diff {k : ℕ} (hk : k < n) (x : G) :
    (∑ j ∈ range n, Z j x * Z (j + 1) x) -
    (∑ j ∈ range n, Z j (x * prefixFlip d p (k + 1)) * Z (j + 1) (x * prefixFlip d p (k + 1))) =
      2 * Z k x * Z (k + 1) x := by
  rw [← sum_sub_distrib, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [moved h hk.le (by omega), moved h (show k + 1 ≤ n by omega) (by omega),
      ite_eq_left (Nat.lt_succ_self k), ite_eq_right (lt_irrefl _)]
    ring
  · intro j hj hjk
    have hjn := mem_range.mp hj
    rw [moved h hjn.le (by omega), moved h (show j + 1 ≤ n by omega) (by omega)]
    split_ifs <;> first | ring1 | omega

include h in
private theorem flip_diff {j : ℕ} (hj : j ≤ n) (g : G → ℝ) (x : G) :
    (∑ i, majorana d p Z j g (x * d i)) -
      Z j x * (∑ i, g (x * prefixFlip d p j * d i)) =
      -2 * Z j x * g (x * prefixFlip d p (j + 1)) := by
  rw [mul_sum, ← sum_sub_distrib, sum_eq_single (p j)]
  · rw [majorana, h.move j hj, ite_eq_left rfl, next, ← mul_assoc, mul_right_comm x]
    ring
  · intro i _ hi
    rw [majorana, h.move j hj, ite_eq_right hi, mul_right_comm x, sub_self]
  · simp

include h in
private theorem comm_zero (g : G → ℝ) (x : G) :
    (M *ᵥ majorana d p Z 0 g) x - majorana d p Z 0 (M *ᵥ g) x =
    -(2 * b * Z 0 x * g (x * prefixFlip d p 1)) := by
  rw [h.act, majorana, majorana, h.act]
  have ht := flip_diff h (Nat.zero_le n) g x
  have he : x * prefixFlip d p 0 = x := by simp [prefixFlip]
  rw [he] at ht ⊢
  linear_combination b * ht

include h in
private theorem comm_next {k : ℕ} (hk : k < n) (g : G → ℝ) (x : G) :
    (M *ᵥ majorana d p Z (k + 1) g) x - majorana d p Z (k + 1) (M *ᵥ g) x =
    2 * a * Z k x * g (x * prefixFlip d p (k + 1)) -
    2 * b * Z (k + 1) x * g (x * prefixFlip d p (k + 2)) := by
  rw [h.act, majorana, majorana, h.act]
  have ht := flip_diff h (show k + 1 ≤ n from hk) g x
  have hu := bond_diff h hk x
  have hs := h.sign (k + 1) hk x
  linear_combination b * ht +
    a * Z (k + 1) x * g (x * prefixFlip d p (k + 1)) * hu +
    2 * a * Z k x * g (x * prefixFlip d p (k + 1)) * hs

include h in
/-- In Fendley, arXiv:1209.0472, (8)–(10), take `M = -H`, `n = L-1`, `a = J` and
`b = f`. The commutator is the right endpoint spin times the full string of flips,
with a coefficient going to zero geometrically when `0 ≤ q < 1`. -/
theorem commutator {q : ℝ} (hq : q * a = b) (g : G → ℝ) (x : G) :
    (M *ᵥ mode d p Z n q g) x - mode d p Z n q (M *ᵥ g) x =
      -(2 * b * q ^ n * (Z n x * g (x * prefixFlip d p (n + 1)))) := by
  have ht (r : ℕ) (hr : r ≤ n) :
      ∑ j ∈ range (r + 1), q ^ j *
        ((M *ᵥ majorana d p Z j g) x - majorana d p Z j (M *ᵥ g) x) =
        -(2 * b * q ^ r * (Z r x * g (x * prefixFlip d p (r + 1)))) := by
    induction r with
    | zero =>
      rw [sum_range_one, comm_zero h]
      ring
    | succ r ih =>
      rw [sum_range_succ, ih (by omega), comm_next h hr, pow_succ]
      linear_combination 2 * q ^ r * Z r x * g (x * prefixFlip d p (r + 1)) * hq
  have hx : (M *ᵥ mode d p Z n q g) x =
      ∑ j ∈ range (n + 1), q ^ j * (M *ᵥ majorana d p Z j g) x := by
    simp only [mulVec, dotProduct, mode, mul_sum, mul_left_comm (M x _) (q ^ _) _]
    rw [sum_comm]
  rw [hx, mode, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact ht n le_rfl

variable [DecidableEq G] {g : G → ℝ} {v Δ t : ℝ}

omit [CommGroup G] in
private theorem trial {S : G → ℝ} (hg : ∑ x, g x ^ 2 = 1) (he : M *ᵥ g = v • g)
    (hp : ∀ f, form (addField M S t) f ≤ (v + Δ) * ∑ x, f x ^ 2)
    (hm : ∀ f, form (addField M S (-t)) f ≤ (v + Δ) * ∑ x, f x ^ 2) (y : G → ℝ) :
    2 * t * (∑ x, S x * g x * y x) ≤
        (v * ∑ x, y x ^ 2) - form M y + Δ * (1 + ∑ x, y x ^ 2) := by
  have hh := add_le_add (hp (g + y)) (hm (g - y))
  rw [form_addField, form_addField, form, form, mulVec_add, mulVec_sub, he] at hh
  have heq : (∑ x, g x * g x) = 1 := by simpa only [sq] using hg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq, add_mul, sub_mul, mul_add,
    mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm (g _) v _, mul_left_comm (y _) v _,
    ← mul_sum, heq, mul_comm (y _) (g _)] at hh
  simp only [form, sq, mul_assoc (S _) (g _) _]
  linarith

omit [DecidableEq G] in
include h in
private theorem defect {q : ℝ} (hq : q * a = b) (he : M *ᵥ g = v • g)
    (r : ℝ) (x : G) :
    (M *ᵥ r • mode d p Z n q g) x =
    v * (r • mode d p Z n q g) x -
      2 * b * q ^ n * r * (Z n x * g (x * prefixFlip d p (n + 1))) := by
  have ht := commutator h hq g x
  have heq : mode d p Z n q (v • g) x = v * mode d p Z n q g x := by
    simp only [mode, majorana, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he, heq] at ht
  rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination r * ht

omit [DecidableEq G] in
include h in
private theorem mode_form {q : ℝ} (hq : q * a = b) (he : M *ᵥ g = v • g)
    (r : ℝ) :
    let y := r • mode d p Z n q g
    form M y = (v * ∑ x, y x ^ 2) -
      2 * b * q ^ n * r * ∑ x, y x * (Z n x * g (x * prefixFlip d p (n + 1))) := by
  intro y
  rw [form, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold y
  rw [defect h hq he]
  ring

include h in
private theorem response_aux {q r : ℝ} (hq : q * a = b) (hq₀ : 0 ≤ q) (hb : 0 ≤ b)
    (hg : ∑ x, g x ^ 2 = 1) (he : M *ᵥ g = v • g)
    (hp : ∀ f, form (addField M (Z 0) t) f ≤ (v + Δ) * ∑ x, f x ^ 2)
    (hm : ∀ f, form (addField M (Z 0) (-t)) f ≤ (v + Δ) * ∑ x, f x ^ 2)
    (hr : 0 ≤ r) (hr' : r ^ 2 * ∑ j ∈ range (n + 1), (q ^ 2) ^ j ≤ 1) :
    r * (t - b * q ^ n) ≤ Δ := by
  let y := r • mode d p Z n q g
  let w (x : G) := Z n x * g (x * prefixFlip d p (n + 1))
  have hΔ : 0 ≤ Δ := by
    simpa [form] using trial hg he hp hm 0
  have hy : ∑ x, y x ^ 2 ≤ 1 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, norm_mode h hg]
    exact hr'
  have hw : ∑ x, w x ^ 2 = 1 := (norm_string h le_rfl _ _).trans hg
  have hu : ∑ x, y x * w x ≤ 1 := by
    have hu := sq_sum_mul_le y w
    rw [hw, mul_one] at hu
    nlinarith
  have hz : ∑ x, Z 0 x * g x * y x = r := by
    simp only [y, Pi.smul_apply, smul_eq_mul, mul_left_comm (Z 0 _ * g _) r _,
      ← mul_sum, left_overlap h hg q, mul_one]
  have hform : form M y = (v * ∑ x, y x ^ 2) -
      2 * b * q ^ n * r * ∑ x, y x * w x := mode_form h hq he r
  have ht := trial hg he hp hm y
  rw [hform, hz] at ht
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * b * q ^ n * r by positivity),
    mul_le_mul_of_nonneg_left hy hΔ]

include h in
/-- **End magnetization estimate.** Suppose a field of either sign at `p 0`
increases the largest eigenvalue by at most `Δ`. If the transverse field is a
fraction `q` of the bond strength, the increase is at least `√(1 - q²)` times
the field, up to an explicit boundary term. -/
theorem response {q : ℝ} (hq : q * a = b) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hb : 0 ≤ b)
    (hg : ∑ x, g x ^ 2 = 1) (he : M *ᵥ g = v • g)
    (hp : ∀ f, form (addField M (Z 0) t) f ≤ (v + Δ) * ∑ x, f x ^ 2)
    (hm : ∀ f, form (addField M (Z 0) (-t)) f ≤ (v + Δ) * ∑ x, f x ^ 2) :
    t * √(1 - q ^ 2) - b * q ^ n ≤ Δ := by
  have hs : 0 ≤ 1 - q ^ 2 := by nlinarith
  have hr : √(1 - q ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have ht := response_aux h hq hq₀ hb hg he hp hm (Real.sqrt_nonneg (1 - q ^ 2)) (by
    rw [Real.sq_sqrt hs, mul_neg_geom_sum]
    exact sub_le_self _ (by positivity))
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ b * q ^ n by positivity)]

omit [DecidableEq G] in
include h in
/-- The trial vector built from the mode bounds any gap in its sector. Multiplying
by the exact norm keeps the estimate informative for `q` close to one. -/
theorem gap_le {q m : ℝ} (hq : q * a = b) (hq₀ : 0 ≤ q) (hb : 0 ≤ b)
    (hg : ∑ x, g x ^ 2 = 1) (he : M *ᵥ g = v • g)
    (hm : form M (mode d p Z n q g) ≤ (v - m) * ∑ x, mode d p Z n q g x ^ 2) :
    m * √(∑ j ∈ range (n + 1), (q ^ 2) ^ j) ≤ 2 * b * q ^ n := by
  classical
  let y := mode d p Z n q g
  let w (x : G) := Z n x * g (x * prefixFlip d p (n + 1))
  let C := ∑ j ∈ range (n + 1), (q ^ 2) ^ j
  have hc : 0 < C := sum_pos' (fun _ _ ↦ by positivity)
    ⟨0, mem_range.mpr (by omega), by simp⟩
  have hy : ∑ x, y x ^ 2 = C := norm_mode h hg q
  have hw : ∑ x, w x ^ 2 = 1 := (norm_string h le_rfl _ _).trans hg
  have hu : ∑ x, y x * w x ≤ √C := by
    have hu := sq_sum_mul_le y w
    rw [hw, mul_one, hy] at hu
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hu))
  have hs : form M y = v * C - 2 * b * q ^ n * ∑ x, y x * w x := by
    rw [← hy]
    simpa only [one_smul, mul_one] using mode_form h hq he 1
  change form M y ≤ (v - m) * ∑ x, y x ^ 2 at hm
  rw [hs, hy] at hm
  change m * √C ≤ _
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hc)
  rw [mul_assoc, Real.mul_self_sqrt hc.le]
  linarith only [hm, mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * b * q ^ n by positivity)]

end LGT.Ising.EdgeMode
