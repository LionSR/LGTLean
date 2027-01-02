/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Symmetry

/-!
# Reduction to one family of even distances

For every axial pair on a periodic square, choose a shortest direction.
The resulting separation differs by at most two steps from 2r with
4r+1 ≤ L. A power law for these even distances thus controls the
amplitudes for all axial pairs.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L] {a b c : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

theorem axis_of_constant_face (ha : 0 < a) (hb : 0 < b) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L))))
    (x : 𝕍) (μ : Fin 2) (j : ZMod L) :
    c * (a / (a + 4 * b)) ^ 2 ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j)) := by
  let h := boundaryAmplitude ((𝕄).eigenfunction i)
  have hh : IsMoment h := (ground_moment ha hb hi).2
  let d := a / (a + 4 * b)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < a + 4 * b)).mpr (by linarith)
  have hL : 1 ≤ L := Nat.one_le_of_lt (NeZero.pos L)
  have hs (x : 𝕍) (n : ℕ) (hn : n ≤ L / 2) :
      c * d ^ 2 ≤ h (pairCharge x (x + Pi.single μ (n : ZMod L))) := by
    let r := min (n / 2) ((L - 1) / 4)
    let t := n - 2 * r
    have ht : t ≤ 2 := by unfold t r; omega
    have hn' : 2 * r + t = n := by unfold t r; omega
    have hr : 4 * r + 1 ≤ L := by unfold r; omega
    let y := x + Pi.single μ ((2 * r : ℕ) : ZMod L)
    have h₁ : c ≤ h (pairCharge x y) := by
      by_cases hz : r = 0
      · have hy : y = x := by simp [y, hz]
        rw [hy, pair_self, hh.zero]
        exact hc'
      have hr' : 1 ≤ r := by omega
      unfold y h
      rw [boundary_pair_axis ha hb hi]
      exact hp r hr' hr
    have h₂ : d ^ 2 ≤ h (pairCharge y (y + Pi.single μ (t : ZMod L))) :=
      (pow_le_pow_of_le_one hd.le hd' ht).trans
        (hh.axial_nat ha hb.le (boundary_eigenvector i) y μ t)
    have h₃ := (mul_le_mul h₁ h₂ (sq_nonneg d) (hh.nonneg _)).trans (hh.bounds.1.2 _ _)
    rw [pair_add] at h₃
    have hy : y + Pi.single μ (t : ZMod L) = x + Pi.single μ (n : ZMod L) := by
      rw [← hn', Nat.cast_add, Pi.single_add, ← add_assoc]
    rw [hy] at h₃
    exact h₃
  by_cases hj : j.val ≤ L / 2
  · simpa only [ZMod.natCast_zmod_val] using hs x j.val hj
  have hn : j ≠ 0 := by rintro rfl; simp at hj
  have hk : (-j).val ≤ L / 2 := by rw [ZMod.neg_val, ite_eq_right hn]; omega
  have hh' := hs (x + Pi.single μ j) (-j).val hk
  rw [ZMod.natCast_zmod_val, add_assoc x, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero,
    pair_comm] at hh'
  exact hh'

theorem axis_of_face (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c / (r : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L))))
    (x : 𝕍) (μ : Fin 2) (j : ZMod L) :
    c * (a / (a + 4 * b)) ^ 2 / (L : ℝ) ^ 5 ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j)) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hh : c / (L : ℝ) ^ 5 ≤ 1 :=
    (div_le_one (by positivity)).mpr (hc'.trans (one_le_pow₀ hl))
  rw [← div_mul_eq_mul_div]
  refine axis_of_constant_face ha hb hh hi ?_ x μ j
  intro r hr hr'
  exact (div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega : r ≤ L)) _)).trans
    (hp r hr hr')

/-- The even gap from the amplitudes at even axial distances. -/
theorem hasEvenGap_of_face (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c / (r : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L)))) :
    HasEvenGap L a b (a ^ 2 * (c * (a / (a + 4 * b)) ^ 2) ^ 2 /
      (24 * (a + 4 * b) * (L : ℝ) ^ 16)) :=
  hasEvenGap_of_axis_polynomial ha hb (by positivity) hi (axis_of_face ha hb hc hc' hi hp)

end LGT.Ising.Boundary
