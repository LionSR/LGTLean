/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballNeighbours
import LGTLean.Examples.GlueballParityShift
import LGTLean.Reduction.PairedDifferences

/-!
# A Dirichlet form for the lighter parity

Multiply the amplitude of each reversed square by the sign of the
lighter parity. At second order the bottom eigenvector then becomes
constant. Some edge weights in the corresponding Dirichlet form have
the wrong sign. To estimate the sum, group the four edges between
two neighbouring squares. The surplus after subtracting a fixed
multiple of the ordinary Dirichlet form pays for the reversal of a
square, with a balance determined by the splitting at zero momentum.
-/

open Matrix

noncomputable section

namespace LGT.YangMills

variable {N D L : ℕ}

/-- The sign change which makes the lighter polarization constant. -/
def lightSign (N D : ℕ) (u : Bool) : ℝ :=
  if u then bandSign (lightParity N D) else 1

theorem abs_lightSign (N D : ℕ) (u : Bool) : |lightSign N D u| = 1 := by
  simp [lightSign, bandSign, apply_ite abs]

theorem lightSign_mul_self (N D : ℕ) (u : Bool) : lightSign N D u * lightSign N D u = 1 := by
  cases u <;> simp [lightSign, bandSign_mul_self]

/-- Comparison constant for the entire form. -/
def glueballCoercivity (N D : ℕ) : ℝ :=
  let s := bandSign (lightParity N D)
  let d : ℝ := 8 * D - 12
  min (parityHopping N (lightParity N D) / 2)
    ((d * (s * parallelExchange N) - s * orientationShift N) / (d + 1))

theorem glueballCoercivity_pos (hN : 4 ≤ N) (hD : 2 ≤ D) :
    0 < glueballCoercivity N D := by
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have he := parityLower_light_lt hN hD
  have hs := parityLower_sub N D
  refine lt_min (half_pos (parityHopping_pos (by omega) _)) (div_pos ?_ (by linarith))
  cases h : lightParity N D <;> rw [h] at he <;> simp only [bandSign, Bool.not_false,
    Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at he ⊢ <;> linarith

private theorem reversal_le (N : ℕ) (hD : 2 ≤ D) :
    let s := bandSign (lightParity N D)
    let d : ℝ := 8 * D - 12
    let c := glueballCoercivity N D
    c - d * (s * parallelExchange N - c) ≤ -s * orientationShift N := by
  intro s d c
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have h : c ≤ (d * (s * parallelExchange N) - s * orientationShift N) / (d + 1) :=
    min_le_right _ _
  rw [le_div_iff₀ (by dsimp [d]; linarith)] at h
  linarith

private theorem signed_exchange_bounds (hN : 4 ≤ N) (hL : 3 ≤ L)
    {z : Fin D → ZMod L} {i j : Directions D} (h : IsNeighbour z i j) :
    let s := bandSign (lightParity N D)
    let A := squareExchange N ((z, i), false) ((0, j), false)
    let B := squareExchange N ((z, i), false) ((0, j), true)
    s * parallelExchange N ≤ A ∧ s * parallelExchange N ≤ s * B ∧
      2 * glueballCoercivity N D ≤ A + s * B := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro s A B
  have hc := card_inter_links_eq hL (z, i) (0, j)
  rw [ite_eq_right (Ne.symm h.1), ite_eq_right (fun k ↦ h.2 k.symm)] at hc
  have ht := parityExchange_light N h.1
  have hu := parityExchange_even N (z, i) (0, j)
  rw [parityExchange, hc, Nat.cast_one, one_mul] at ht hu
  have hA : parallelExchange N ≤ A := parallelExchange_le_squareExchange (by omega) h.2
  have hB : parallelExchange N ≤ B := parallelExchange_le_squareExchange (by omega) h.2
  change A + s * B = _ at ht
  change A + 1 * B = _ at hu
  have hk : glueballCoercivity N D ≤ parityHopping N (lightParity N D) / 2 := min_le_left _ _
  refine ⟨?_, ?_, by linarith⟩
  · have hp := parallelExchange_pos (show 3 ≤ N by omega)
    dsimp [s]
    cases lightParity N D <;> simp [bandSign] <;> linarith
  · simp only [parityHopping] at ht hu
    change A + s * B = oppositeExchange N + s * parallelExchange N at ht
    dsimp [s] at ht ⊢
    cases he : lightParity N D <;> rw [he] at ht <;> simp [bandSign] at ht hu ⊢ <;> linarith

variable [NeZero L]

/-- The negative real part of the second-order coefficient after
changing the sign of the reversed orientation in the odd case. -/
def glueballWeight (N : ℕ) (z : Fin D → ZMod L) (i j : Directions D × Bool) : ℝ :=
  -(lightSign N D i.2 * lightSign N D j.2 *
    (glueballMatrix N 1 (fun _ ↦ -((1 : ℝ) : ℂ)) ((z, i.1), i.2) ((0, j.1), j.2)).re)

theorem glueballWeight_scale (N : ℕ) (a x : ℝ) (z : Fin D → ZMod L)
    (i j : Directions D × Bool) :
    x ^ 2 / a * glueballWeight N z i j =
      -(lightSign N D i.2 * lightSign N D j.2 *
        (glueballMatrix N a (fun _ ↦ -(x : ℂ)) ((z, i.1), i.2) ((0, j.1), j.2)).re) := by
  have he := glueballMatrix_scale (L := L) (D := D) N a (fun _ ↦ -((1 : ℝ) : ℂ)) x
  simp only [mul_neg, Complex.ofReal_one, mul_one] at he
  rw [he, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, glueballWeight,
    Complex.ofReal_one]
  ring

private theorem glueballWeight_of_ne (hL : 3 ≤ L) (N : ℕ) {z : Fin D → ZMod L}
    {i j : Directions D} (h : (z, i) ≠ (0, j)) (b c : Bool) :
    glueballWeight N z (i, b) (j, c) =
      lightSign N D b * lightSign N D c * squareExchange N ((z, i), b) ((0, j), c) := by
  have hh : ((z, i), b) ≠ ((0, j), c) := fun he ↦ h (congrArg Prod.fst he)
  simp only [glueballWeight, glueballMatrix_const_neg hL, ite_eq_right hh, ite_eq_right h,
    one_pow, div_one, mul_one, Complex.ofReal_re, mul_neg, neg_neg]

private theorem glueballWeight_flip (hL : 3 ≤ L) (N : ℕ) (z : Fin D → ZMod L)
    (i j : Directions D) (b c : Bool) :
    glueballWeight N z (i, !b) (j, !c) = glueballWeight N z (i, b) (j, c) := by
  have he : lightSign N D (!b) * lightSign N D (!c) = lightSign N D b * lightSign N D c := by
    cases b <;> cases c <;> simp [lightSign, bandSign_mul_self]
  simp only [glueballWeight, he, glueballMatrix_flip hL]

private theorem glueballWeight_reverse (hL : 3 ≤ L) (N : ℕ) (i : Directions D) :
    glueballWeight N (0 : Fin D → ZMod L) (i, false) (i, true) =
      -bandSign (lightParity N D) * orientationShift N := by
  rw [glueballWeight, glueballMatrix_const_neg hL]
  simp [lightSign]

private theorem weight_neighbour (hN : 4 ≤ N) (hL : 3 ≤ L) {z : Fin D → ZMod L}
    {i j : Directions D} (h : IsNeighbour z i j) (u v w y : ℂ) :
    let s := bandSign (lightParity N D)
    let c := glueballCoercivity N D
    let x := ‖u - w‖ ^ 2 + ‖v - y‖ ^ 2
    let t := ‖u - y‖ ^ 2 + ‖v - w‖ ^ 2
    c * (x + t) + (s * parallelExchange N - c) * (‖u - v‖ ^ 2 + ‖w - y‖ ^ 2) ≤
      glueballWeight N z (i, false) (j, false) * x +
      glueballWeight N z (i, false) (j, true) * t := by
  obtain ⟨h₁, h₂, h₃⟩ := signed_exchange_bounds hN hL h
  simp only [glueballWeight_of_ne hL N h.1, lightSign, Bool.false_eq_true, ite_false,
    ite_true, one_mul]
  exact paired_differences_le h₁ h₂ h₃ u v w y

private def orientationDifference (v : Directions D × Bool → ℂ) (i : Directions D) : ℝ :=
  ‖v (i, false) - v (i, true)‖ ^ 2

open Classical in
private theorem weight_pair (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 3 ≤ L) (z : Fin D → ZMod L)
    (i j : Directions D) (v : Directions D × Bool → ℂ) (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (h0 : z = 0 → ξ = 1) :
    let c := glueballCoercivity N D
    let k := bandSign (lightParity N D) * parallelExchange N - c
    let d : ℝ := 8 * D - 12
    let f := orientationDifference v
    let q := fun b b' ↦ ‖v (i, b) - ξ * v (j, b')‖ ^ 2
    c * (∑ b, ∑ b', if (z, i) = (0, j) ∨ IsNeighbour z i j then q b b' else 0) +
      k * (if IsNeighbour z i j then f i + f j else 0) -
      2 * d * k * (if (z, i) = (0, j) then f i else 0) ≤
        ∑ b, ∑ b', glueballWeight N z (i, b) (j, b') * q b b' := by
  intro c k d f q
  have hf : glueballWeight N z (i, true) (j, false) =
      glueballWeight N z (i, false) (j, true) := glueballWeight_flip hL N z i j false true
  have hg : glueballWeight N z (i, true) (j, true) =
      glueballWeight N z (i, false) (j, false) := glueballWeight_flip hL N z i j false false
  simp only [Fintype.sum_bool, hf, hg]
  by_cases he : (z, i) = (0, j)
  · have hz : z = 0 := congrArg Prod.fst he
    have hi : i = j := congrArg Prod.snd he
    have hn : ¬IsNeighbour z i j := fun h ↦ h.1 he
    simp only [ite_eq_left (Or.inl he), ite_eq_left he, ite_eq_right hn]
    simp only [q, h0 hz, one_mul,
      hi, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_add, hz, glueballWeight_reverse hL,
      norm_sub_rev (v (j, true)) (v (j, false))]
    have h := mul_le_mul_of_nonneg_right (reversal_le N hD)
      (sq_nonneg ‖v (j, false) - v (j, true)‖)
    dsimp only [f, orientationDifference, k, d, c]
    linarith
  by_cases hn : IsNeighbour z i j
  · have hw := weight_neighbour hN hL hn (v (i, false)) (v (i, true))
      (ξ * v (j, false)) (ξ * v (j, true))
    simp only [← mul_sub, norm_mul, hξ, one_mul] at hw
    simp only [ite_eq_left (Or.inr hn), ite_eq_left hn, ite_eq_right he, mul_zero, sub_zero,
      q, f, orientationDifference, k, c]
    linarith only [hw]
  · have hd : Disjoint (hypercubicSquares L D (z, i)).2.links
        (hypercubicSquares L D (0, j)).2.links := by
      by_contra hd
      exact hn ⟨he, hd⟩
    simp [he, hn, glueballWeight_of_ne hL N he, squareExchange,
      Finset.disjoint_iff_inter_eq_empty.1 hd]

private theorem group_orientations (g : Directions D × Bool → Directions D × Bool → ℝ) :
    ∑ i, ∑ j, g i j = ∑ i, ∑ j, ∑ b, ∑ b', g (i, b) (j, b') := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Uniform coercivity of the second-order form at every momentum.
No volume enters the comparison constant. -/
theorem glueballWeight_lower (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 3 ≤ L)
    {χ : (Fin D → ZMod L) → ℂ} (h0 : χ 0 = 1) (hχ : ∀ z, ‖χ z‖ = 1)
    (v : Directions D × Bool → ℂ) :
    glueballCoercivity N D * internalNeighbourForm χ v ≤
      ∑ z, ∑ i, ∑ j, glueballWeight N z i j * ‖v i - χ z * v j‖ ^ 2 := by
  classical
  let c := glueballCoercivity N D
  let k := bandSign (lightParity N D) * parallelExchange N - c
  let d : ℝ := 8 * D - 12
  let f := orientationDifference v
  have he : k * (∑ z : Fin D → ZMod L, ∑ i, ∑ j,
        if IsNeighbour z i j then f i + f j else 0) -
      2 * d * k * (∑ z : Fin D → ZMod L, ∑ i, ∑ j : Directions D,
        if (z, i) = (0, j) then f i else 0) = 0 := by
    rw [sum_neighbour_pair hL, sum_same_square]
    dsimp only [d]
    ring
  rw [← add_zero (glueballCoercivity N D * _), ← he, ← add_sub_assoc, internalNeighbourForm]
  have hg (z : Fin D → ZMod L) := group_orientations (D := D) fun i j ↦
    if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then ‖v i - χ z * v j‖ ^ 2 else 0
  have hh (z : Fin D → ZMod L) := group_orientations (D := D) fun i j ↦
    glueballWeight N z i j * ‖v i - χ z * v j‖ ^ 2
  simp_rw [hg, hh]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [Finset.mul_sum] using weight_pair hN hD hL z i j v (χ z) (hχ z)
    (fun h ↦ h ▸ h0)

omit [NeZero L] in
private theorem oppositeExchange_le_half (hN : 3 ≤ N) : oppositeExchange N ≤ 1 / 2 := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : 1 ≤ 4 * LGT.RepFunctions.fundamentalCasimir (Fin N) := by
    simp only [LGT.RepFunctions.fundamentalCasimir, Fintype.card_fin]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith
  rw [oppositeExchange, div_le_iff₀ (by nlinarith)]
  exact (inv_le_one_of_one_le₀ hc).trans (by nlinarith)

/-- Upper bound on an edge between different translates, in the
exponential weight used for the higher orders of the expansion. -/
theorem glueballWeight_upper (hN : 4 ≤ N) (hL : 3 ≤ L) {z : Fin D → ZMod L} (hz : z ≠ 0)
    (i j : Directions D × Bool) :
    glueballWeight N z i j ≤ Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) := by
  have hi : (z, i.1) ≠ (0, j.1) := fun he ↦ hz (congrArg Prod.fst he)
  have hn : 3 ≤ N := by omega
  have : Fact (1 < L) := ⟨by omega⟩
  rw [glueballWeight_of_ne hL N hi]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_lightSign, abs_lightSign, one_mul, one_mul,
    abs_of_nonneg (squareExchange_nonneg hn _ _)]
  by_cases hd : Disjoint (hypercubicSquares L D (z, i.1)).2.links
      (hypercubicSquares L D (0, j.1)).2.links
  · rw [squareExchange, Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.sum_empty]
    exact (Real.exp_pos _).le
  have hh : IsNeighbour z i.1 j.1 := ⟨hi, hd⟩
  have hc := card_inter_links_eq hL (z, i.1) (0, j.1)
  rw [ite_eq_right (Ne.symm hi), ite_eq_right (fun k ↦ hd k.symm)] at hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hc
  have ht : ((hypercubicNeighbours L D).dist 0 z : ℝ) ≤ 2 := by exact_mod_cast hh.dist_le
  rw [squareExchange, he, Finset.sum_singleton]
  refine le_trans (b := oppositeExchange N) ?_ ((oppositeExchange_le_half hn).trans ?_)
  · split_ifs
    · exact (parallelExchange_lt_oppositeExchange hn).le
    · exact le_rfl
  · exact (show (1 : ℝ) / 2 ≤ -(1 / 4 * (hypercubicNeighbours L D).dist 0 z) + 1
      by linarith).trans (Real.add_one_le_exp _)

end LGT.YangMills
