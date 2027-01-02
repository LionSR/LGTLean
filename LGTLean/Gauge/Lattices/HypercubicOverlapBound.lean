/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourSpectrum

/-!
# The number of common links of two plaquettes

On the torus `(ℤ_L)^D` a plaquette is a pair `(z, q)` of a vertex `z` and a pair of directions
`q = (μ, ν)`, `μ < ν`. This file counts the common links of `(z, q)` and `(0, p)`
(`LGT.plaquetteOverlap z q p`) for all `L ≥ 2`. Two plaquettes in different planes, `q ≠ p`, have
at most one common link. Two different plaquettes in the same plane have at most two, and two occur
only for `L = 2`, where the plaquettes `(0, q)` and `(e_μ, q)` are joined on both sides. A
plaquette has four links in common with itself. The number of common links of a given plaquette
with all plaquettes together is `8 (D - 1)`, since each of its four links lies in `2 (D - 1)`
plaquettes, counted with multiplicity for `L = 2`.

## Main results

* `LGT.plaquetteOverlap_parallel` — at most two common links in the same plane.
* `LGT.plaquetteOverlap_ne` — at most one common link in different planes.
* `LGT.sum_plaquetteOverlap`, `LGT.sum_plaquetteOverlap_rev` — the total number `8 (D - 1)`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ} [Fact (1 < L)]

omit [Fact (1 < L)] in
private theorem no_shift {x z : Fin D → ZMod L} {μ ρ : Fin D}
    (h : z ρ ≠ 0) (hne : ρ ≠ μ) (hx : x = 0 ∨ x = (0 : Fin D → ZMod L) + Pi.single μ 1)
    (hz : x = z ∨ x = z + Pi.single μ 1) : False := by
  have a : x ρ = 0 := by rcases hx with h | h <;> simp [h, hne]
  have b : x ρ = z ρ := by rcases hz with h | h <;> simp [h, hne]
  exact h (b.symm.trans a)

/-- For `L ≥ 2` and `z ≠ 0`, the parallel plaquettes `(z, q)` and `(0, q)` have at most two common
links. -/
theorem plaquetteOverlap_parallel {z : Fin D → ZMod L} (hz : z ≠ 0)
    (q : PairIndex (Fin D)) : plaquetteOverlap z q q ≤ 2 := by
  obtain ⟨ρ, hρ⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
  obtain ⟨⟨μ, ν⟩, hμν⟩ := q
  change μ < ν at hμν
  unfold plaquetteOverlap
  have hb (i j : Fin D) :
      (#{((0 : Fin D → ZMod L), i), ((Pi.single j 1 : Fin D → ZMod L), i)} : ℝ) ≤ 2 := by
    exact_mod_cast (card_insert_le _ _).trans (by simp)
  rcases ne_or_eq ρ μ with h | rfl
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb μ ν)
    rintro ⟨x, i⟩ he
    obtain ⟨a, b⟩ := mem_inter.mp he
    rw [hypercubicSquares, mem_links_hypercubicPlaquette_iff] at a b
    rcases a with ⟨rfl, a⟩ | ⟨rfl, a⟩
    · rcases a with rfl | rfl <;> simp
    rcases b with ⟨h', _⟩ | ⟨-, b⟩
    · exact (hμν.ne h'.symm).elim
    exact (no_shift hρ h a b).elim
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb ν ρ)
    rintro ⟨x, i⟩ he
    obtain ⟨a, b⟩ := mem_inter.mp he
    rw [hypercubicSquares, mem_links_hypercubicPlaquette_iff] at a b
    rcases a with ⟨rfl, a⟩ | ⟨rfl, a⟩
    · rcases b with ⟨-, b⟩ | ⟨h', _⟩
      · exact (no_shift hρ hμν.ne a b).elim
      exact (hμν.ne h').elim
    rcases a with rfl | rfl <;> simp

/-- For `L ≥ 2`, two plaquettes in different planes have at most one common link. -/
theorem plaquetteOverlap_ne {z : Fin D → ZMod L} {q p : PairIndex (Fin D)} (h : q ≠ p) :
    plaquetteOverlap z q p ≤ 1 := by
  unfold plaquetteOverlap
  exact_mod_cast card_inter_links_of_ne_planes (p := ((0 : Fin D → ZMod L), p))
    (q := (z, q)) (Ne.symm h)

/-- For `L ≥ 2`, a plaquette has four links. -/
theorem plaquetteOverlap_zero (p : PairIndex (Fin D)) :
    plaquetteOverlap (0 : Fin D → ZMod L) p p = 4 := by
  simp [plaquetteOverlap, card_links_hypercubicSquares]

omit [Fact (1 < L)] in
/-- Plaquettes with disjoint sets of links have no common link. -/
theorem plaquetteOverlap_of_disjoint {z : Fin D → ZMod L} {q p : PairIndex (Fin D)}
    (hd : Disjoint (hypercubicSquares L D (z, q)).2.links
      (hypercubicSquares L D (0, p)).2.links) :
    plaquetteOverlap z q p = 0 := by
  simp [plaquetteOverlap, disjoint_iff_inter_eq_empty.mp hd.symm]

variable [NeZero L]

private theorem sum_overlap_zero (p q : PairIndex (Fin D)) :
    ∑ z : Fin D → ZMod L, plaquetteOverlap z p q =
      ((pairFactor 1 (plusWave (0 : Fin D → ℝ)) *
        (pairFactor 1 (plusWave (0 : Fin D → ℝ)))ᴴ) p q).re := by
  rw [pair_wave_entry (L := L) (χ := 1) (k := 0) (by simp)]
  simp

/-- For `L ≥ 2` and `D ≥ 2`, the numbers of common links of `(z, p)` and `(0, q)`, summed over all
`z` and `q`, give `8 (D - 1)`. -/
theorem sum_plaquetteOverlap (hD : 2 ≤ D) (p : PairIndex (Fin D)) :
    ∑ z : Fin D → ZMod L, ∑ q, plaquetteOverlap z p q = 8 * (D - 1 : ℝ) := by
  rw [sum_comm]
  simp_rw [sum_overlap_zero]
  rw [← Complex.re_sum]
  have h := congrFun (pair_wave_row_zero hD) p
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h
  rw [h, Complex.ofReal_re]

/-- For `L ≥ 2` and `D ≥ 2`, the numbers of common links of `(z, q)` and `(0, p)`, summed over all
`z` and `q`, give `8 (D - 1)`. -/
theorem sum_plaquetteOverlap_rev (hD : 2 ≤ D) (p : PairIndex (Fin D)) :
    ∑ z : Fin D → ZMod L, ∑ q, plaquetteOverlap z q p = 8 * (D - 1 : ℝ) := by
  rw [← sum_plaquetteOverlap (L := L) hD p, sum_comm, sum_comm (s := univ (α := Fin D → ZMod L))]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_overlap_zero, sum_overlap_zero]
  have h := Matrix.isHermitian_mul_conjTranspose_self (pairFactor 1 (plusWave (0 : Fin D → ℝ)))
  simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re (h.apply p q)

end LGT

end
