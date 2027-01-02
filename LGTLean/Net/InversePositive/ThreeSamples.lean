/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Deflation

/-!
# Determining three coefficients from three coordinates

Let `v, x, y` be real vectors on consecutive sites with `v > 0`, such that `x i / v i` strictly
increases and the slopes

  `(y (i+1) / v (i+1) - y i / v i) / (x (i+1) / v (i+1) - x i / v i)`

strictly increase. Then for any three sites `i < j < k` the `3 × 3` matrix with rows `(v, x, y)` at
`i`, `j`, `k` has positive determinant (`det_samples_pos`). Hence a linear combination of `v`, `x`,
`y` is determined by its values at any three distinct sites. Geometrically, the points
`(x i / v i, y i / v i)` lie on a strictly convex curve, and three of them are not collinear.

## Main definitions

* `ManyBody.InversePositive.samples`: the matrix of the values.

## Main results

* `ManyBody.InversePositive.slope_strict`, `ManyBody.InversePositive.det_samples_pos`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ}

private theorem rise_interval (f : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (h : i < j)
    (hs : ∀ k : Fin n, i.val ≤ k.val → k.val < j.val → f k.castSucc < f k.succ) :
    f i < f j := by
  induction j using Fin.induction with
  | zero => exact False.elim (Fin.not_lt_zero _ h)
  | succ j ih =>
    have he := hs j (Nat.le_of_lt_succ h) (Nat.lt_succ_self _)
    rcases lt_or_eq_of_le (show i ≤ j.castSucc by
      simpa only [Fin.le_def, Fin.val_castSucc, Fin.lt_def, Fin.val_succ, Nat.lt_succ_iff] using h)
      with hl|rfl
    · exact (ih hl (fun k hk h' ↦ hs k hk (h'.trans (Nat.lt_succ_self _)))).trans he
    · exact he

/-- If `f` strictly increases and the slopes of `g` with respect to `f` between consecutive sites
strictly increase, the slope from `i` to `j` is smaller than that from `j` to `k`, for
`i < j < k`. -/
theorem slope_strict {f g : Fin (n + 1) → ℝ} (hf : StrictMono f)
    (hg : StrictMono (delta n g / delta n f)) (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k) :
    (g j - g i) * (f k - f j) < (g k - g j) * (f j - f i) := by
  let a : Fin n := ⟨j.val - 1, by omega⟩
  let b : Fin n := ⟨j.val, by omega⟩
  obtain ⟨r, har, hrb⟩ := exists_between (hg (show a < b by change j.val - 1 < j.val; omega))
  have hp (l : Fin n) : 0 < delta n f l := sub_pos.mpr (hf Fin.castSucc_lt_succ)
  have hl : r * f i - g i < r * f j - g j := by
    apply rise_interval (fun l ↦ r * f l - g l) _ _ hij
    intro l _ hlj
    have hu := (hg.monotone (show l ≤ a by change l.val ≤ j.val - 1; omega)).trans_lt har
    have hv := (div_lt_iff₀ (hp l)).mp hu
    simp only [delta_apply] at hv
    linarith only [hv]
  have hr : g j - r * f j < g k - r * f k := by
    apply rise_interval (fun l ↦ g l - r * f l) _ _ hjk
    intro l hjl _
    have hu := hrb.trans_le (hg.monotone (show b ≤ l from hjl))
    have hv := (lt_div_iff₀ (hp l)).mp hu
    simp only [delta_apply] at hv
    linarith only [hv]
  linarith only [mul_lt_mul_of_pos_right hl (sub_pos.mpr (hf hjk)),
    mul_lt_mul_of_pos_right hr (sub_pos.mpr (hf hij))]

/-- The `3 × 3` matrix with the values of `v`, `x`, `y` at the sites `i`, `j`, `k` as rows. -/
def samples {K : Type*} (v x y : Fin n → K) (i j k : Fin n) : Matrix (Fin 3) (Fin 3) K :=
  !![v i, x i, y i; v j, x j, y j; v k, x k, y k]

/-- If `v > 0`, `x / v` strictly increases and the slopes of `y / v` with respect to `x / v`
strictly increase, the matrix of the values at three sites `i < j < k` has positive determinant. -/
theorem det_samples_pos {v x y : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) (hx : StrictMono (x / v))
    (hy : StrictMono (project v y / project v x)) (i j k : Fin (n + 1))
    (hij : i < j) (hjk : j < k) : 0 < (samples v x y i j k).det := by
  have he := slope_strict (g := y / v) hx hy i j k hij hjk
  apply (mul_pos (sub_pos.mpr he) (mul_pos (mul_pos (hv i) (hv j)) (hv k))).trans_eq
  rw [det_fin_three]
  simp [samples]
  have hi := (hv i).ne'
  have hj := (hv j).ne'
  have hk := (hv k).ne'
  field_simp
  ring

end ManyBody.InversePositive

end
