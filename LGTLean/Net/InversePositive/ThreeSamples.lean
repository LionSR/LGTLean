/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Deflation

/-!
# Reconstructing a three-mode state from any three sites

Strict increase of the slopes forces all ordered three-row minors to
be positive. Site locations may be chosen independently of the modes.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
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

/-- Rows of three modes sampled at the chosen sites. -/
def samples {K : Type*} (v x y : Fin n → K) (i j k : Fin n) : Matrix (Fin 3) (Fin 3) K :=
  !![v i, x i, y i; v j, x j, y j; v k, x k, y k]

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
