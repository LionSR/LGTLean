/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.PlaneMass

/-!
# Fourier modes of spatial averages and their change under spin flips

Let `Ω` be a finite set of spin configurations, `ψ ∈ ℓ²(Ω)`, `τ_a` the single spin flips, and
`B_{jk}`, `j, k ∈ ℤ/N`, functions on `Ω`, for instance the translates of a local observable. Let
`spatialWindow n B` be the average of `B` over the squares of side `n`, and `planeMode` the
Fourier transform in both indices. We prove three facts.

* Suppose that `|B_i(τ_a x) - B_i(x)| ≤ c`, that for each flip a fraction at most `q` of the
  indices `i` is affected, and that the expected number of flips that change a given `B_i` is at
  most `m`. Then `∑_{a,x} |ψ(x)|² (E_i |B_i(τ_a x) - B_i(x)|)² ≤ c² q m`.
* If this sum is at most `e` for the family `B_{jk}`, then
  `∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e` for every Fourier mode `f` of `spatialWindow n B`.
* Let `|B_{jk}| ≤ 1`, let `ψ` be an invariant unit vector, `‖(spatialWindow n B)_{00} ψ‖² ≥ d`,
  `0 < R ≤ N` and `R² ≤ d n² / 64`. Then some mode `p ∈ shortArc N R × shortArc N R` of
  `spatialWindow n B` has squared norm at least `d R² / (32 N²)`.

For the last statement, averages over squares of side `n` change by at most `2/n` under a
translation by one, so that half of the weight is at small momenta (`LGT.Winding.mass_shortArc`),
and there are at most `(4N/R)²` pairs of these.

## Main definitions

* `LGT.Winding.spatialWindow`: the average over squares.

## Main results

* `LGT.Winding.response_le_of_sensitive`, `LGT.Winding.planeMode_window_response`,
  `LGT.Winding.exists_ordered_mode`: the three facts.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {τ : ι → Ω → Ω} {c q m : ℝ}

/-- Let a flip change `B_i` by at most `c`. Let `q` bound, for every flip and configuration, the
fraction of the indices `i` for which `B_i` changes, and let `m` bound, for every `i`, the
expected number of flips that change `B_i`, in the probability `|ψ|²`. Then
`∑_{a,x} |ψ(x)|² (E_i |B_i(τ_a x) - B_i(x)|)² ≤ c² q m`. -/
theorem response_le_of_sensitive {I : Type*} [Fintype I] [Nonempty I]
    (B : I → Ω → ℂ) (hq : 0 ≤ q)
    (hchange : ∀ i a x, ‖B i (τ a x) - B i x‖ ≤ c)
    (hsite : ∀ a x, (𝔼 i, if B i (τ a x) = B i x then (0 : ℝ) else 1) ≤ q)
    (hcount : ∀ i, ∑ a, ∑ x, ‖ψ x‖ ^ 2 *
      (if B i (τ a x) = B i x then (0 : ℝ) else 1) ≤ m) :
    ∑ a, ∑ x, ‖ψ x‖ ^ 2 * (𝔼 i, ‖B i (τ a x) - B i x‖) ^ 2 ≤ c ^ 2 * q * m := by
  let D (i a x) := if B i (τ a x) = B i x then (0 : ℝ) else 1
  have h (a x) : (𝔼 i, ‖B i (τ a x) - B i x‖) ^ 2 ≤ c ^ 2 * q * 𝔼 i, D i a x := by
    have h₀ : 0 ≤ 𝔼 i, D i a x :=
      expect_nonneg fun i _ ↦ by unfold D; split <;> norm_num
    have h₁ : (𝔼 i, ‖B i (τ a x) - B i x‖) ≤ c * 𝔼 i, D i a x := by
      rw [mul_expect]
      refine expect_le_expect fun i _ ↦ ?_
      unfold D
      split_ifs with he
      · simp [he]
      simpa using hchange i a x
    calc
      _ ≤ (c * 𝔼 i, D i a x) ^ 2 := pow_le_pow_left₀
        (expect_nonneg fun _ _ ↦ norm_nonneg _) h₁ _
      _ = c ^ 2 * (𝔼 i, D i a x) * 𝔼 i, D i a x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsite a x) (sq_nonneg _)) h₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (expect_le univ_nonempty fun i _ ↦ hcount i) (by positivity : 0 ≤ c ^ 2 * q))
  simp only [expect_sum_comm, ← mul_expect, mul_sum]
  exact sum_le_sum fun a _ ↦ sum_le_sum fun x _ ↦ by
    rw [mul_left_comm (c ^ 2 * q)]
    exact mul_le_mul_of_nonneg_left (h a x) (sq_nonneg _)

variable {N n : ℕ} [NeZero N] {B : ZMod N → ZMod N → Ω → ℂ}

omit [Fintype Ω] in
/-- The average of the functions `B_{j+u₁, k+u₂}` over the square `0 ≤ u₁, u₂ < n`. -/
def spatialWindow (n : ℕ) (B : ZMod N → ZMod N → Ω → ℂ)
    (j k : ZMod N) (x : Ω) : ℂ :=
  𝔼 u ∈ range n ×ˢ range n, B (j + u.1) (k + u.2) x

omit [Fintype Ω] [NeZero N] in
private theorem difference_interval (n : ℕ) (f : ZMod N → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (j : ZMod N) :
    ‖(𝔼 i ∈ range n, f (j + 1 + i)) - 𝔼 i ∈ range n, f (j + i)‖ ≤ 2 / n := by
  let g (i : ℕ) := f (j + i)
  have he (i : ℕ) : f (j + 1 + i) = g (i + 1) := by
    unfold g
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, add_assoc]
  simp_rw [he]
  change ‖(𝔼 i ∈ range n, g (i + 1)) - 𝔼 i ∈ range n, g i‖ ≤ 2 / n
  rw [← expect_sub_distrib, expect_eq_sum_div_card, sum_range_sub, card_range, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (show ‖g n‖ + ‖g 0‖ ≤ 2 by
    unfold g; linarith only [hf (j + n), hf (j + (0 : ℕ))])) (Nat.cast_nonneg _)

omit [Fintype Ω] [NeZero N] in
/-- If `|B_{jk}| ≤ 1`, the average over a square of side `n` changes by at most `2/n` under a unit
translation in the first direction. -/
theorem difference_window₁ (hn : 0 < n) (hb : ∀ j k x, ‖B j k x‖ ≤ 1) (j k x) :
    ‖spatialWindow n B (j + 1) k x - spatialWindow n B j k x‖ ≤ 2 / n := by
  rw [spatialWindow, spatialWindow, expect_product, expect_product,
    expect_comm (range n), expect_comm (range n) (range n) (fun i l ↦ B (j + i) (k + l) x),
    ← expect_sub_distrib]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩) fun l _ ↦
      difference_interval n (fun i ↦ B i (k + l) x) (fun _ ↦ hb _ _ _) j)

omit [Fintype Ω] [NeZero N] in
/-- If `|B_{jk}| ≤ 1`, the average over a square of side `n` changes by at most `2/n` under a unit
translation in the second direction. -/
theorem difference_window₂ (hn : 0 < n) (hb : ∀ j k x, ‖B j k x‖ ≤ 1) (j k x) :
    ‖spatialWindow n B j (k + 1) x - spatialWindow n B j k x‖ ≤ 2 / n := by
  rw [spatialWindow, spatialWindow, expect_product, expect_product, ← expect_sub_distrib]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩) fun l _ ↦
      difference_interval n (fun i ↦ B (j + l) i x) (fun _ ↦ hb _ _ _) k)

omit [Fintype Ω] in
private theorem mean_window_change (hn : 0 < n) (x y : Ω) :
    (𝔼 j, 𝔼 k, ‖spatialWindow n B j k x - spatialWindow n B j k y‖) ≤
      𝔼 j, 𝔼 k, ‖B j k x - B j k y‖ := by
  let S := range n ×ˢ range n
  calc
    _ ≤ 𝔼 j, 𝔼 k, 𝔼 u ∈ S, ‖B (j + u.1) (k + u.2) x - B (j + u.1) (k + u.2) y‖ := by
      refine expect_le_expect fun j _ ↦ expect_le_expect fun k _ ↦ ?_
      rw [spatialWindow, spatialWindow, ← expect_sub_distrib]
      exact RCLike.norm_expect_le (K := ℂ)
    _ = _ := by
      simp only [expect_comm (univ : Finset (ZMod N)) S]
      have h : S.Nonempty := ⟨(0, 0), mem_product.mpr ⟨mem_range.mpr hn, mem_range.mpr hn⟩⟩
      refine Eq.trans ?_ (expect_const h (𝔼 j, 𝔼 k, ‖B j k x - B j k y‖))
      refine expect_congr rfl fun u _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.addRight (u.1 : ZMod N)) _ _ fun j ↦ ?_
      exact Fintype.expect_equiv (Equiv.addRight (u.2 : ZMod N)) _ _ fun k ↦ rfl

/-- If `∑_{a,x} |ψ(x)|² (E_{jk} |B_{jk}(τ_a x) - B_{jk}(x)|)² ≤ e`, then each Fourier mode `f` of
the averages over squares satisfies `∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e`. -/
theorem planeMode_window_response (hn : 0 < n) (p : ZMod N × ZMod N) {e : ℝ}
    (h : ∑ a, ∑ x, ‖ψ x‖ ^ 2 * (𝔼 j, 𝔼 k, ‖B j k (τ a x) - B j k x‖) ^ 2 ≤ e) :
    let f := planeMode (spatialWindow n B) p
    ∑ a, ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 ≤ e := by
  refine le_trans (sum_le_sum fun a _ ↦ sum_le_sum fun x _ ↦ ?_) h
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
  exact (norm_mode_sub_le _ _ _).trans ((expect_le_expect (fun _ _ ↦ norm_mode_sub_le _ _ _)).trans
    (mean_window_change hn _ _))

variable {T S : Equiv.Perm Ω} {d : ℝ} {R : ℕ}

omit [Fintype Ω] [NeZero N] in
theorem window_translate₁ (n : ℕ) (h : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (j k x) : spatialWindow n B j k (T x) = spatialWindow n B (j + 1) k x := by
  unfold spatialWindow
  exact expect_congr rfl fun u _ ↦ by rw [h, add_right_comm]

omit [Fintype Ω] [NeZero N] in
theorem window_translate₂ (n : ℕ) (h : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (j k x) : spatialWindow n B j k (S x) = spatialWindow n B j (k + 1) x := by
  unfold spatialWindow
  exact expect_congr rfl fun u _ ↦ by rw [h, add_right_comm]

/-- If `ψ` is invariant under `T`, which permutes the family `A_j`, a lower bound `d` for
`‖A_0 ψ‖²` holds for all `‖A_j ψ‖²`. -/
theorem ordered_shift {A : ZMod N → Ω → ℂ}
    (ht : ∀ x, ψ (T x) = ψ x) (h : ∀ j x, A j (T x) = A (j + 1) x)
    (ho : d ≤ ‖trial ψ (A 0)‖ ^ 2) (j : ZMod N) : d ≤ ‖trial ψ (A j)‖ ^ 2 := by
  suffices ∀ k : ℕ, d ≤ ‖trial ψ (A k)‖ ^ 2 by simpa using this j.val
  intro k
  induction k with
  | zero => simpa
  | succ k ih =>
    refine ih.trans_eq ?_
    rw [norm_trial_sq, norm_trial_sq, Nat.cast_succ]
    exact (Fintype.sum_equiv T _ _ (fun x ↦ by rw [ht, h])).symm

/-- Let `ψ` be a unit vector invariant under both translations, `|B_{jk}| ≤ 1`,
`‖(spatialWindow n B)_{00} ψ‖² ≥ d`, `0 < R ≤ N` and `R² ≤ d n² / 64`. Then there is a pair `p` of
momenta in `shortArc N R` for which the mode of `spatialWindow n B` has
`‖f_p ψ‖² ≥ d R² / (32 N²)`. -/
theorem exists_ordered_mode (hn : 0 < n) (hR : 0 < R) (hN : R ≤ N)
    (hsep : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64)
    (hu : ‖ψ‖ = 1) (ht : ∀ x, ψ (T x) = ψ x) (hs : ∀ x, ψ (S x) = ψ x)
    (h₁ : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (hb : ∀ j k x, ‖B j k x‖ ≤ 1) (ho : d ≤ ‖trial ψ (spatialWindow n B 0 0)‖ ^ 2) :
    ∃ p ∈ shortArc N R ×ˢ shortArc N R,
      d * (R : ℝ) ^ 2 / (32 * (N : ℝ) ^ 2) ≤ ‖trial ψ (planeMode (spatialWindow n B) p)‖ ^ 2 := by
  let A := spatialWindow n B
  have ha (j k) : d ≤ ‖trial ψ (A j k)‖ ^ 2 :=
    ordered_shift (A := fun l ↦ A l k) ht (fun l ↦ window_translate₁ n h₁ l k)
      (ordered_shift hs (window_translate₂ n h₂ 0) ho k) j
  have he : 2 * (2 * (R : ℝ) * (2 / n)) ^ 2 ≤ d / 2 := by
    field_simp
    linarith only [hsep]
  have hm := mass_shortArc hu ha (difference_window₁ hn hb) (difference_window₂ hn hb) he
  let D := shortArc N R ×ˢ shortArc N R
  let m (p) := ‖trial ψ (planeMode A p)‖ ^ 2
  have hz : (0 : ZMod N) ∈ shortArc N R := by simp [mem_shortArc]
  obtain ⟨p, hp, hmax⟩ := exists_max_image D m ⟨(0, 0), mem_product.mpr ⟨hz, hz⟩⟩
  have hc : (#(shortArc N R) : ℝ) ≤ 4 * (N : ℝ) / R :=
    (le_div_iff₀ (by positivity)).mpr (card_shortArc hR hN)
  have he' : d / 2 ≤ (4 * (N : ℝ) / R) ^ 2 * m p := by
    refine hm.trans ((sum_le_sum hmax).trans ?_)
    rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (sq_nonneg _)
  refine ⟨p, hp, ?_⟩
  change _ ≤ m p
  have hN' := NeZero.pos N
  field_simp at he' ⊢
  linarith only [he']

end LGT.Winding
