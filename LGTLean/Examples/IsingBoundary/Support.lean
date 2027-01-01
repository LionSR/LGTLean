/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Intertwine
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# All even sources occur

Positive coupling on the torus propagates the nearest-neighbour
estimate along paths. Consequently every pair has positive amplitude.
A vanishing component must then change sign under the flip of all
spins, by removing two sources at a time.
-/

open LGT.GroupElement (sgn)
open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv pairCharge)
open Z2 (flipAll)

variable {L : ℕ} [NeZero L]
  {h : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {a b r : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

theorem IsMoment.axial_nat (hh : IsMoment h) (ha : 0 < a) (hb : 0 ≤ b)
    (he : squareAction L a b h = r • h) (x : 𝕍) (μ : Fin 2) (n : ℕ) :
    (a / (a + 4*b)) ^ n ≤ h (pairCharge x (x + Pi.single μ (n : ZMod L))) := by
  induction n with
  | zero => simp [hh.zero]
  | succ n ih =>
    let y := x + Pi.single μ (n : ZMod L)
    rw [pow_succ]
    have hc := mul_le_mul ih (hh.nearest ha hb he y μ) (by positivity) (hh.nonneg _)
    refine (hc.trans (hh.bounds.1.2 _ _)).trans_eq ?_
    rw [pair_add]
    simp only [y,add_assoc,Nat.cast_succ,Pi.single_add]

theorem IsMoment.axial (hh : IsMoment h) (ha : 0 < a) (hb : 0 ≤ b)
    (he : squareAction L a b h = r • h) (x : 𝕍) (μ : Fin 2) (j : ZMod L) :
    (a / (a + 4*b)) ^ (L/2) ≤ h (pairCharge x (x + Pi.single μ j)) := by
  let d := a / (a + 4*b)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < a + 4*b)).mpr (by linarith)
  have hs (x : 𝕍) (k : ZMod L) (hk : k.val ≤ L / 2) :
      d^(L/2) ≤ h (pairCharge x (x + Pi.single μ k)) := by
    have hc := (pow_le_pow_of_le_one hd.le hd' hk).trans (hh.axial_nat ha hb he x μ k.val)
    simpa only [ZMod.natCast_zmod_val] using hc
  by_cases hj : j.val ≤ L / 2
  · exact hs x j hj
  have hn : j ≠ 0 := by rintro rfl; simp at hj
  have hk : (-j).val ≤ L/2 := by rw [ZMod.neg_val,ite_eq_right hn]; omega
  have hc := hs (x + Pi.single μ j) (-j) hk
  rw [add_assoc x,← Pi.single_add,add_neg_cancel,Pi.single_zero,add_zero,
    pair_comm] at hc
  exact hc

theorem IsMoment.pair_pos (hh : IsMoment h) (ha : 0 < a) (hb : 0 ≤ b)
    (he : squareAction L a b h = r • h) (x y : 𝕍) : 0 < h (pairCharge x y) := by
  let z := x + Pi.single 0 (y 0 - x 0)
  have hy : z + Pi.single 1 (y 1 - x 1) = y := by
    ext i
    fin_cases i <;> simp [z]
  have hp : 0 < h (pairCharge x z) :=
    lt_of_lt_of_le (by positivity) (hh.axial ha hb he x 0 (y 0-x 0))
  have hq : 0 < h (pairCharge z y) :=
    lt_of_lt_of_le (by positivity : 0 < (a/(a+4*b))^(L/2))
      (by simpa only [hy] using hh.axial ha hb he z 1 (y 1-x 1))
  rw [← pair_add x z y]
  exact (mul_pos hp hq).trans_le (hh.bounds.1.2 _ _)

private theorem pair_flip (x y : 𝕍) (U : 𝕌) :
    chi (pairCharge x y) (signEquiv ∘ flipAll U) = chi (pairCharge x y) (signEquiv ∘ U) := by
  have hf (p : 𝕍) : flipAll U p = Multiplicative.ofAdd 1 * U p := rfl
  simp only [pairCharge,chi_add,chi_single,Function.comp_apply,hf]
  have he (g : Multiplicative (ZMod 2)) : ((signEquiv g : ℤ) : ℝ) = sgn g := rfl
  simp only [he, signR_ofAdd_mul,neg_mul_neg]

theorem odd_if_zero (hh : IsMoment h) (hp : ∀ x y, 0 < h (pairCharge x y))
    (u : 𝕊) (hz : h u = 0) (U : 𝕌) :
    chi u (signEquiv ∘ flipAll U) = -chi u (signEquiv ∘ U) := by
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h₁
    have h₂ : u = 0 := funext h₁
    simp [h₂,hh.zero] at hz
  by_cases hy : ∃ y, u y ≠ 0 ∧ x ≠ y
  · obtain ⟨y,hy,hxy⟩ := hy
    let p := pairCharge x y
    have hz' : h (u+p) = 0 := by
      have hc := hh.bounds.1.2 (u+p) p
      rw [cancel_pair,hz] at hc
      exact (nonpos_of_mul_nonpos_left hc (hp x y)).antisymm (hh.nonneg _)
    have ih := odd_if_zero hh hp (u+p) hz' U
    rw [← cancel_pair u p,chi_add (u+p) p,chi_add (u+p) p,ih,neg_mul]
    rw [show chi p (signEquiv ∘ flipAll U) = _ from pair_flip x y U]
  have hu : u = Pi.single x 1 := by
    ext z
    by_cases hzx : z = x
    · rw [hzx,Pi.single_eq_same,(ZMod.eq_zero_or_one _).resolve_left hx]
    rw [Pi.single_eq_of_ne hzx]
    exact not_not.mp fun h ↦ hy ⟨z,h,Ne.symm hzx⟩
  rw [hu,chi_single,chi_single]
  exact signR_ofAdd_mul _
termination_by #(live univ u)
decreasing_by
  exact lt_of_le_of_lt (card_le_card (live_removed hx hy hxy))
    (card_erase_lt_of_mem (mem_live.mpr ⟨mem_univ _,hx⟩))

theorem IsMoment.support (hh : IsMoment h) (ha : 0 < a) (hb : 0 ≤ b)
    (he : squareAction L a b h = r • h) {f : 𝕌 → ℝ} (hf : ∀ U, f (flipAll U) = f U)
    (u : 𝕊) (hz : h u = 0) : amplitude f u = 0 := by
  have hc := sum_flipAll fun U ↦ chi u (signEquiv ∘ U) * f U
  simp only [odd_if_zero hh (hh.pair_pos ha hb he) u hz,neg_mul,sum_neg_distrib,hf] at hc
  rw [amplitude_apply]
  linarith only [hc]

end LGT.Ising.Boundary
