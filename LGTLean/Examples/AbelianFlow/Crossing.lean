/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.WindingStrip
import LGTLean.Net.SpectralFlow.Uncertainty

/-!
# Parallel loop operators with small expectation values

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Two kinds of loop operators commute with the Hamiltonian at zero fields,
`twoFieldMatrix G L 0 b J 0`, which contains only the plaquette and the vertex terms:

* `rowCharacter y χ`, multiplication by the value of the character `χ` on the holonomy of the row
  `y`;
* `windingShift (z, 0) (a, 1)`, multiplication of the horizontal links in the column `z` by `a ∈ G`.

A row and a column meet in one horizontal link, and the two operators commute up to the phase
`χ(a)`. For `G ≠ 1` and `a ≠ 1` one can choose `χ` such that `2 ≤ (2 + |1 - χ(a)|) (4 / 5) ^ 2`. By
the uncertainty relation for unitaries that commute up to a phase
(`ManyBody.SpectralFlow.crossing_dichotomy`), for every unit vector `x` one of the following holds:
there is a `χ` with `|⟨x, rowCharacter y χ x⟩| ≤ 4 / 5` for all rows `y`, or there is an `a` with
`|⟨x, windingShift (z, 0) (a, 1) x⟩| ≤ 4 / 5` for all columns `z`. The vector `x` need not be an
eigenvector of any Hamiltonian.

The same is true in every unital *-representation of the algebra of the link operators, in
particular for joint states of the links and further registers.

## Main definitions

* `LGT.AbelianFields.windingRow`: the horizontal links of a row.
* `LGT.AbelianFields.rowCharacter`: the character of a row holonomy.

## Main results

* `LGT.AbelianFields.rowCharacter_mul_windingShift`: the commutation relation.
* `LGT.AbelianFields.parallel_loop_dichotomy_map`, `LGT.AbelianFields.parallel_loop_dichotomy`: the
  alternative above.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

omit [DecidableEq G] [Fintype G] in
/-- For every `a ≠ 1` in a finite abelian group there is a character `χ` with
`2 ≤ (2 + |1 - χ(a)|) (4 / 5) ^ 2`. -/
theorem exists_crossing_character [Finite G] {a : G} (ha : a ≠ 1) :
    ∃ χ : Dual G, 2 ≤ (2 + ‖1 - chr χ a‖) * (4 / 5 : ℝ) ^ 2 := by
  classical
  let _ := Fintype.ofFinite G
  have h : ∃ χ : Dual G, (chr χ a).re ≤ 0 := by
    by_contra! hpos
    have h1 := sum_pos (s := univ) (fun i _ ↦ hpos i) univ_nonempty
    rw [← Complex.re_sum, sum_dual_chr, ite_eq_right ha, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ, ?_⟩
  have hn : ‖chr χ a‖ = 1 := AddChar.norm_apply χ _
  have h1 : 2 ≤ ‖1 - chr χ a‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_one, hn, RCLike.inner_apply, map_one, mul_one,
      RCLike.re_to_complex]
    linarith
  nlinarith [norm_nonneg (1 - chr χ a)]

/-- The horizontal links whose base point lies in the row `y`. -/
def windingRow (y : ZMod L) : Finset (TorusLink L L) :=
  univ.image fun x ↦ ((x, y), false)

/-- The diagonal operator with the entries `χ(∏ x, g ((x, y), false))`: the character `χ` of the
holonomy of the row `y`. -/
def rowCharacter (y : ZMod L) (χ : Dual G) : LinkMatrix G L :=
  diagonal fun g ↦ chr χ (rowHolonomy y g)

/-- The operator `rowCharacter y χ` is supported on the horizontal links of the row `y`. -/
theorem rowCharacter_mem (y : ZMod L) (χ : Dual G) :
    rowCharacter y χ ∈ (linkNet G L).region (windingRow y) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ congrArg (chr χ) ?_
  exact prod_congr rfl fun x _ ↦ h ((x, y), false) (mem_image.2 ⟨x, mem_univ _, rfl⟩)

/-- The operator `rowCharacter y χ` is unitary. -/
theorem rowCharacter_unitary (y : ZMod L) (χ : Dual G) :
    rowCharacter y χ ∈ unitary (LinkMatrix G L) := by
  rw [mem_unitaryGroup_iff, rowCharacter, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext g
  let a := rowHolonomy y g
  change chr χ a * (starRingEnd ℂ) (chr χ a) = 1
  rw [conj_chr, chr_mul_chr_inv]

/-- The operator `rowCharacter y χ` commutes with the Hamiltonian at zero fields. -/
theorem commute_zeroField_rowCharacter (b J : ℝ) (y : ZMod L) (χ : Dual G) :
    Commute (twoFieldMatrix G L 0 b J 0) (rowCharacter y χ) := by
  have he : rowCharacter y χ =
      ∑ i : G × G, chr χ i.1 • labelTest (holonomies G (0, y)) i := by
    ext g k
    by_cases h : g = k
    · subst k
      rw [Matrix.sum_apply, sum_eq_single (holonomies G (0, y) g)]
      · simp [rowCharacter, labelTest, holonomies]
      · intro i _ hi
        simp [labelTest, Ne.symm hi]
      · simp
    · simp [rowCharacter, Matrix.sum_apply, labelTest, diagonal_apply_ne _ h]
  rw [he]
  exact Commute.sum_right _ _ _ fun i _ ↦
    (commute_zeroField_labelTest b J (0, y) i).smul_right _

/-- The character of a row holonomy and the winding shift by `a` in a column commute up to the phase
`χ(a)`. -/
theorem rowCharacter_mul_windingShift (y x : ZMod L) (χ : Dual G) (a : G) :
    rowCharacter y χ * windingShift (x, 0) (a, 1) =
      chr χ a • (windingShift (x, 0) (a, 1) * rowCharacter y χ) := by
  ext g k
  rw [rowCharacter, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : g = windingLoop x (0 : ZMod L) a 1 * k
  · rw [h, map_mul, rowHolonomy_windingLoop, chr_mul]
    ring
  · simp [windingShift, regularRep, h]

/-- Let `G` be nontrivial and let `π` be a unital *-representation of the link operators on `ℂⁿ`.
For every unit vector `x`, either there is a character `χ` such that the images of
`rowCharacter y χ` have expectation values of modulus at most `4 / 5` for all rows `y`, or there is
an `a ∈ G` such that the images of `windingShift (z, 0) (a, 1)` have this property for all columns
`z`. -/
theorem parallel_loop_dichotomy_map [Nontrivial G] {n : Type*} [Fintype n] [DecidableEq n]
    (π : LinkMatrix G L →⋆ₐ[ℂ] Matrix n n ℂ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    (∃ χ : Dual G, ∀ y : ZMod L, ‖expect x (π (rowCharacter y χ))‖ ≤ 4 / 5) ∨
    (∃ a : G, ∀ z : ZMod L, ‖expect x (π (windingShift (z, 0) (a, 1)))‖ ≤ 4 / 5) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_crossing_character ha
  have hu (z : ZMod L) : windingShift (z, 0) (a, 1) ∈ unitary (LinkMatrix G L) :=
    regularRep_mem_unitaryGroup (TorusLink L L → G) (windingLoop z 0 a 1)
  have hn : ‖chr χ a‖ = 1 := AddChar.norm_apply χ _
  have he (y z : ZMod L) :
      π (rowCharacter y χ) * π (windingShift (z, 0) (a, 1)) =
        chr χ a • (π (windingShift (z, 0) (a, 1)) * π (rowCharacter y χ)) := by
    rw [← map_mul, rowCharacter_mul_windingShift, map_smul, map_mul]
  exact (crossing_dichotomy hx (fun y ↦ Unitary.map_mem π (rowCharacter_unitary y χ))
    (fun z ↦ Unitary.map_mem π (hu z)) hn he (by norm_num) hχ).imp
    (fun h ↦ ⟨χ, h⟩) (fun h ↦ ⟨a, h⟩)

/-- **Small expectation values for a whole family of parallel loops.** Let `G` be nontrivial. For
every unit vector `x` of the link space, either `|⟨x, rowCharacter y χ x⟩| ≤ 4 / 5` for one
character `χ` and all rows `y`, or `|⟨x, windingShift (z, 0) (a, 1) x⟩| ≤ 4 / 5` for one `a ∈ G` and
all columns `z`. -/
theorem parallel_loop_dichotomy [Nontrivial G] {x : EuclideanSpace ℂ (TorusLink L L → G)}
    (hx : ‖x‖ = 1) :
    (∃ χ : Dual G, ∀ y : ZMod L, ‖expect x (rowCharacter y χ)‖ ≤ 4 / 5) ∨
    (∃ a : G, ∀ z : ZMod L, ‖expect x (windingShift (z, 0) (a, 1))‖ ≤ 4 / 5) := by
  exact parallel_loop_dichotomy_map (StarAlgHom.id ℂ (LinkMatrix G L)) hx

end LGT.AbelianFields

end
