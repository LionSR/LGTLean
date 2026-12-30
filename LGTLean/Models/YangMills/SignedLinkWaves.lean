/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicLinkWaves
import LGTLean.Models.YangMills.OrientedGeometry

/-!
# The signed incidence matrix of plaquettes at fixed momentum

The two forward and two backward links are taken from the oriented
path itself. Their signs change the sums in the unsigned incidence
matrix into differences. This is the Fourier transform of the boundary
from oriented faces to links.
-/

open Finset

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ}

/-- Which way the positively oriented face crosses a link, used only on its support. -/
def boundaryEntry (p : PlaquetteIndex L D) (e : TorusEdge L D) : ℂ :=
  if squareDirection (p, false) e then -1 else 1

/-- The signed analogue of `LGT.linkWave`. -/
def boundaryWave (k : Fin D → ℂ) (κ : Fin D) (q : Directions D) : ℂ :=
  (if κ = q.val.1 then 1 - Complex.exp (Complex.I * k q.val.2) else 0) +
    if κ = q.val.2 then Complex.exp (Complex.I * k q.val.1) - 1 else 0

/-- The contraction of the oriented boundaries of two faces. -/
def boundaryGram (p q : PlaquetteIndex L D) :=
  ∑ e ∈ faceLinks p ∩ faceLinks q, boundaryEntry p e * boundaryEntry q e

variable [NeZero L] [Fact (1 < L)]

omit [NeZero L] in
private theorem directions (x : Fin D → ZMod L) (q : Directions D) :
    boundaryEntry (x, q) (x, q.val.1) = 1 ∧
    boundaryEntry (x, q) (x + Pi.single q.val.2 1, q.val.1) = -1 ∧
    boundaryEntry (x, q) (x, q.val.2) = -1 ∧
    boundaryEntry (x, q) (x + Pi.single q.val.1 1, q.val.2) = 1 := by
  have h (e : TorusEdge L D) (s : Bool) (he : (e, s) ∈ orientedSteps (x, q) false) :
      boundaryEntry (x, q) e = if s then -1 else 1 := by
    rw [boundaryEntry, squareDirection_of_mem he]
  refine ⟨h _ false ?_, h _ true ?_, h _ true ?_, h _ false ?_⟩ <;>
    simp [orientedSteps, hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps]

variable {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))

include hk

omit [Fact (1 < L)] in
private theorem backward_wave (q : Directions D) (e : TorusEdge L D) :
    ∑ z : Fin D → ZMod L, (if (e, true) ∈ orientedSteps (z, q) false then χ (-z) else 0) =
    χ (-e.1) * ((if e.2 = q.val.1 then Complex.exp (Complex.I * k q.val.2) else 0) +
      if e.2 = q.val.2 then 1 else 0) := by
  obtain ⟨w, κ⟩ := e
  have hm (z : Fin D → ZMod L) :
      ((w, κ), true) ∈ orientedSteps (z, q) false ↔
        (w - Pi.single q.val.2 1 = z ∧ κ = q.val.1) ∨ (w = z ∧ κ = q.val.2) := by
    simp [orientedSteps, hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps,
      sub_eq_iff_eq_add]
  have hn := q.property.ne
  simp only [hm]
  by_cases h : κ = q.val.1
  · simp only [h, hn, and_true, and_false, or_false, ite_true, ite_false, add_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ _), neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul, hk]
  · by_cases h' : κ = q.val.2
    · simp [h', hn.symm]
    · simp [h, h']

theorem sum_boundaryEntry (q : Directions D) (e : TorusEdge L D) :
    ∑ z, (if e ∈ faceLinks (z, q) then χ (-z) * boundaryEntry (z, q) e else 0) =
      χ (-e.1) * boundaryWave k e.2 q := by
  have h (z : Fin D → ZMod L) :
      (if e ∈ faceLinks (z, q) then χ (-z) * boundaryEntry (z, q) e else 0) =
        (if e ∈ faceLinks (z, q) then χ (-z) else 0) -
          2 * (if (e, true) ∈ orientedSteps (z, q) false then χ (-z) else 0) := by
    by_cases he : (e, true) ∈ orientedSteps (z, q) false
    · have hm := (mem_map_fst_orientedSteps (z, q) false e).mp (List.mem_map_of_mem he)
      rw [boundaryEntry, squareDirection_of_mem he, ite_eq_left hm, ite_eq_left hm, ite_eq_left he]
      simp
      ring
    · simp [boundaryEntry, squareDirection, he]
  simp_rw [h]
  rw [sum_sub_distrib, ← Finset.mul_sum, backward_wave hk, sum_addChar_mem_links hk,
    linkWave, boundaryWave]
  split_ifs <;> ring

/-- Fourier transform of the signed common-link count. -/
theorem sum_boundaryGram (q q' : Directions D) :
    ∑ z, χ (-z) * boundaryGram (z, q) (0, q') =
      ∑ κ, boundaryWave k κ q * boundaryWave (-k) κ q' := by
  have h₁ (z : Fin D → ZMod L) : χ (-z) * boundaryGram (z, q) (0, q') =
      ∑ e ∈ faceLinks (0, q'), (if e ∈ faceLinks (z, q) then
        χ (-z) * boundaryEntry (z, q) e else 0) * boundaryEntry (0, q') e := by
    simp only [boundaryGram, ite_mul, zero_mul, mul_assoc, sum_ite_mem, Finset.mul_sum]
    rw [inter_comm]
  simp_rw [h₁]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul, sum_boundaryEntry hk]
  have h₂ (μ : Fin D) : χ (-Pi.single μ 1) = Complex.exp (Complex.I * (-k) μ) := by
    rw [AddChar.map_neg_eq_inv, hk, ← Complex.exp_neg, Pi.neg_apply, mul_neg]
  rw [faceLinks, sum_links_hypercubicSquares]
  obtain ⟨ha, hb, hc, hd⟩ := directions (0 : Fin D → ZMod L) q'
  rw [ha, hb, hc, hd]
  simp only [zero_add, neg_zero, AddChar.map_zero_eq_one, one_mul, h₂]
  have h₃ (κ : Fin D) : boundaryWave k κ q * boundaryWave (-k) κ q' =
      (if κ = q'.val.1 then
        boundaryWave k κ q * (1 - Complex.exp (Complex.I * (-k) q'.val.2)) else 0) +
      if κ = q'.val.2 then
        boundaryWave k κ q * (Complex.exp (Complex.I * (-k) q'.val.1) - 1) else 0 := by
    rw [boundaryWave.eq_1 (-k), mul_add, mul_ite, mul_ite, mul_zero]
  simp_rw [h₃]
  rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)]
  ring

omit hk [NeZero L] [Fact (1 < L)] in
theorem boundaryWave_neg_ofReal (k : Fin D → ℝ) (κ : Fin D) (q : Directions D) :
    boundaryWave (-fun μ ↦ (k μ : ℂ)) κ q = starRingEnd ℂ
      (boundaryWave (fun μ ↦ (k μ : ℂ)) κ q) := by
  simp [boundaryWave, apply_ite (starRingEnd ℂ), ← Complex.exp_conj]

omit hk [NeZero L] [Fact (1 < L)] in
theorem boundaryWave_zero (κ : Fin D) (q : Directions D) : boundaryWave 0 κ q = 0 := by
  simp [boundaryWave]

end LGT.YangMills

end
