/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.WindingStrip
import LGTLean.Net.SpectralFlow.Uncertainty

/-!
# Crossing a character loop and a winding translation

Any nonidentity winding translation has a character that detects it with a phase whose
real part is nonpositive. Thus every state has small absolute expectation on an entire
family of parallel loops. All loops preserve every zero-field eigenspace on the full
link space. We use the existing row holonomy and the character convention of
`LGT.AbelianPotts`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

omit [DecidableEq G] [Fintype G] in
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

/-- Horizontal links based on one row. -/
def windingRow (y : ZMod L) : Finset (TorusLink L L) :=
  univ.image fun x ↦ ((x, y), false)

/-- Character of a horizontal holonomy as a diagonal observable. -/
def rowCharacter (y : ZMod L) (χ : Dual G) : LinkMatrix G L :=
  diagonal fun g ↦ chr χ (rowHolonomy y g)

theorem rowCharacter_mem (y : ZMod L) (χ : Dual G) :
    rowCharacter y χ ∈ (linkNet G L).region (windingRow y) := by
  refine diagonal_mem_supportedOperators fun g k h ↦ congrArg (chr χ) ?_
  exact prod_congr rfl fun x _ ↦ h ((x, y), false) (mem_image.2 ⟨x, mem_univ _, rfl⟩)

theorem rowCharacter_unitary (y : ZMod L) (χ : Dual G) :
    rowCharacter y χ ∈ unitary (LinkMatrix G L) := by
  rw [mem_unitaryGroup_iff, rowCharacter, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext g
  let a := rowHolonomy y g
  change chr χ a * (starRingEnd ℂ) (chr χ a) = 1
  rw [conj_chr, chr_mul_chr_inv]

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

/-- A single intersection contributes exactly one character value. -/
theorem rowCharacter_mul_windingShift (y x : ZMod L) (χ : Dual G) (a : G) :
    rowCharacter y χ * windingShift (x, 0) (a, 1) =
      chr χ a • (windingShift (x, 0) (a, 1) * rowCharacter y χ) := by
  ext g k
  rw [rowCharacter, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : g = windingLoop x (0 : ZMod L) a 1 * k
  · rw [h, map_mul, rowHolonomy_windingLoop, chr_mul]
    ring
  · simp [windingShift, regularRep, h]

/-- The crossing argument in any unital star representation. In particular
the joint state of the links and auxiliary registers can be arbitrary. -/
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

/-- **One family of parallel loops has small expectation everywhere.** The constant
is uniform over all nontrivial finite abelian groups. -/
theorem parallel_loop_dichotomy [Nontrivial G] {x : EuclideanSpace ℂ (TorusLink L L → G)}
    (hx : ‖x‖ = 1) :
    (∃ χ : Dual G, ∀ y : ZMod L, ‖expect x (rowCharacter y χ)‖ ≤ 4 / 5) ∨
    (∃ a : G, ∀ z : ZMod L, ‖expect x (windingShift (z, 0) (a, 1))‖ ≤ 4 / 5) := by
  exact parallel_loop_dichotomy_map (StarAlgHom.id ℂ (LinkMatrix G L)) hx

end LGT.AbelianFields

end
