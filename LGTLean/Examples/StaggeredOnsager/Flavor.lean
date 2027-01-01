/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Charges
import LGTLean.Examples.StaggeredOnsager.TasteAlgebra
import Mathlib.Algebra.Lie.Prod

/-!
# The flavor symmetry with fixed particle number is `U(2ⁿ)`

arXiv:2612.10180, caption of the table of doublers and symmetries, conjectures from the cases
`d ≤ 4` that a part of the Onsager charges of the staggered fermion generates in the continuum
limit the symmetry `U(2ⁿ)` for `d = 2n`, and `U(2ⁿ⁻¹)_L × U(2ⁿ⁻¹)_R` for `d = 2n - 1`.

The combinations of Onsager charges commuting with the particle number `Q₀` form the Lie algebra
`numberFlavor d`. It is isomorphic to `u(2ⁿ)` for `d = 2n` (`numberFlavor_even`) and to
`u(2ⁿ) × u(2ⁿ)` for `d = 2n + 1` (`numberFlavor_odd`).
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ}

section SkewHermitian

variable (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- The Lie algebra of anti-Hermitian elements of a star algebra. -/
def antiHermitian : LieSubalgebra ℝ A where
  carrier := {a | star a = -a}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at *; rw [star_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' c a ha := by
    change star (c • a) = -(c • a)
    rw [star_smul, show star a = -a from ha, star_trivial, smul_neg]
  lie_mem' {a b} ha hb := by
    change star ⁅a, b⁆ = -⁅a, b⁆
    rw [Ring.lie_def, star_sub, star_mul, star_mul, show star a = -a from ha,
      show star b = -b from hb]
    noncomm_ring

variable {A}

lemma mem_antiHermitian {a : A} : a ∈ antiHermitian A ↔ star a = -a := Iff.rfl

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]

/-- An isomorphism of star algebras restricts to the anti-Hermitian elements. -/
def antiHermitianCongr (φ : A ≃⋆ₐ[ℝ] B) : antiHermitian A ≃ₗ⁅ℝ⁆ antiHermitian B where
  toFun a := ⟨φ a.1, by rw [mem_antiHermitian, ← map_star, mem_antiHermitian.1 a.2, map_neg]⟩
  invFun b := ⟨φ.symm b.1, by
    rw [mem_antiHermitian, ← map_star, mem_antiHermitian.1 b.2, map_neg]⟩
  map_add' a b := Subtype.ext (map_add φ _ _)
  map_smul' c a := Subtype.ext (map_smul φ c _)
  map_lie' {a b} := Subtype.ext (by
    change φ (a.1 * b.1 - b.1 * a.1) = φ a.1 * φ b.1 - φ b.1 * φ a.1
    rw [map_sub, map_mul, map_mul])
  left_inv a := Subtype.ext (φ.symm_apply_apply _)
  right_inv b := Subtype.ext (φ.apply_symm_apply _)

/-- The anti-Hermitian elements of a product. -/
def antiHermitianProd : antiHermitian (A × B) ≃ₗ⁅ℝ⁆ antiHermitian A × antiHermitian B where
  toFun a := (⟨a.1.1, congrArg Prod.fst a.2⟩, ⟨a.1.2, congrArg Prod.snd a.2⟩)
  invFun b := ⟨(b.1.1, b.2.1), Prod.ext b.1.2 b.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end SkewHermitian

/-- The Lie algebra `u(N)` of the unitary group `U(N)`. -/
noncomputable abbrev unitaryLie (N : ℕ) : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  antiHermitian _

/-- The combinations of Onsager charges which commute with the particle number `Q₀`. -/
def numberFlavor (d : ℕ) : LieSubalgebra ℝ (Bilinear d) where
  carrier := {X | X ∈ flavor d ∧ Commute X (chargeQ 0)}
  add_mem' hX hY := ⟨add_mem hX.1 hY.1, hX.2.add_left hY.2⟩
  zero_mem' := ⟨zero_mem _, Commute.zero_left _⟩
  smul_mem' c _ hX := ⟨(flavor d).smul_mem c hX.1, hX.2.smul_left c⟩
  lie_mem' hX hY := ⟨(flavor d).lie_mem hX.1 hY.1,
    (hX.2.mul_left hY.2).sub_left (hY.2.mul_left hX.2)⟩

/-- The complex matrix `P + i R`. -/
def toComplex (P R : Matrix (Parity d) (Parity d) ℝ) : Matrix (Parity d) (Parity d) ℂ :=
  of fun r q ↦ ⟨P r q, R r q⟩

lemma toComplex_mul (P R P' R' : Matrix (Parity d) (Parity d) ℝ) :
    toComplex P R * toComplex P' R' = toComplex (P * P' - R * R') (P * R' + R * P') := by
  ext r q
  simp only [toComplex, Matrix.mul_apply, of_apply, Matrix.sub_apply, Matrix.add_apply]
  apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, sum_sub_distrib, sum_add_distrib]

lemma velocity_eq_toComplex (S : Parity d) : velocity ℂ S = toComplex (velocity ℝ S) 0 := by
  ext r q
  simp only [velocity, toComplex, of_apply, sgn]
  split_ifs <;> apply Complex.ext <;> simp

lemma toComplex_inj {P R P' R' : Matrix (Parity d) (Parity d) ℝ} :
    toComplex P R = toComplex P' R' ↔ P = P' ∧ R = R' := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun r q ↦ ?_, Matrix.ext fun r q ↦ ?_⟩
    · exact congrArg Complex.re (congrFun₂ h r q)
    · exact congrArg Complex.im (congrFun₂ h r q)
  · rintro ⟨rfl, rfl⟩; rfl

lemma toComplex_commute {P R : Matrix (Parity d) (Parity d) ℝ} (S : Parity d) :
    Commute (toComplex P R) (velocity ℂ S) ↔
      Commute P (velocity ℝ S) ∧ Commute R (velocity ℝ S) := by
  simp [Commute, SemiconjBy, velocity_eq_toComplex, toComplex_mul, toComplex_inj]

lemma star_toComplex (P R : Matrix (Parity d) (Parity d) ℝ) :
    star (toComplex P R) = toComplex Pᵀ (-Rᵀ) := by
  ext r q; apply Complex.ext <;> simp [toComplex, star_apply]

lemma mem_numberFlavor {P R R' P' : Matrix (Parity d) (Parity d) ℝ} :
    fromBlocks P R R' P' ∈ numberFlavor d ↔ (P' = P ∧ R' = -R) ∧ (Pᵀ = -P ∧ Rᵀ = R) ∧
      ∀ i, Commute P (velocity ℝ (Pi.single i 1)) ∧ Commute R (velocity ℝ (Pi.single i 1)) := by
  change (_ ∧ _) ↔ _
  rw [mem_flavor, fromBlocks_transpose, fromBlocks_neg, fromBlocks_inj]
  simp only [commute_kinetic_iff]
  have h : Commute (fromBlocks P R R' P') (chargeQ 0) ↔ P' = P ∧ R' = -R := by
    simp only [Commute, SemiconjBy, chargeQ, taste_zero, transpose_one, fromBlocks_multiply,
      fromBlocks_inj]
    simp only [mul_zero, zero_mul, mul_neg, neg_mul, mul_one, one_mul, zero_add, add_zero]
    constructor
    · rintro ⟨h1, h2, -, -⟩; exact ⟨h2.symm, h1 ▸ by simp⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [h]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, hc⟩, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, ⟨h1, by simpa using h3⟩, fun i ↦ (hc i).1⟩
  · rintro ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, hc⟩
    exact ⟨⟨⟨h1, by simp [h2], by simp [h2], h1⟩,
      fun i ↦ ⟨hc i, (hc i).2.neg_left, (hc i).1⟩⟩, rfl, rfl⟩

lemma mem_numberFlavor' {X : Bilinear d} (hX : X ∈ numberFlavor d) :
    X = fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ (-X.toBlocks₁₂) X.toBlocks₁₁ := by
  have h := hX
  rw [← fromBlocks_toBlocks X, mem_numberFlavor] at h
  conv_lhs => rw [← fromBlocks_toBlocks X, h.1.1, h.1.2]

lemma toComplex_lie (P R P' R' : Matrix (Parity d) (Parity d) ℝ) :
    let X := fromBlocks P R (-R) P
    let Y := fromBlocks P' R' (-R') P'
    toComplex (X * Y - Y * X).toBlocks₁₁ (X * Y - Y * X).toBlocks₁₂ =
      toComplex P R * toComplex P' R' - toComplex P' R' * toComplex P R := by
  intro X Y
  have h : X * Y - Y * X = fromBlocks (P * P' - R * R' - (P' * P - R' * R))
      (P * R' + R * P' - (P' * R + R' * P)) (-(P * R' + R * P' - (P' * R + R' * P)))
      (P * P' - R * R' - (P' * P - R' * R)) := by
    simp only [X, Y, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> simp <;> abel
  rw [h, toComplex_mul, toComplex_mul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
  ext r q
  apply Complex.ext <;> simp [toComplex]

/-- The charges commuting with the particle number are the anti-Hermitian complex matrices
commuting with the kinetic term. -/
def numberFlavorEquiv (d : ℕ) : numberFlavor d ≃ₗ⁅ℝ⁆ antiHermitian (tasteAlgebra d) where
  toFun X := ⟨⟨toComplex X.1.toBlocks₁₁ X.1.toBlocks₁₂, fun i ↦ by
      have h := X.2
      rw [← fromBlocks_toBlocks X.1, mem_numberFlavor] at h
      exact (toComplex_commute _).2 (h.2.2 i)⟩, by
    have h := X.2
    rw [← fromBlocks_toBlocks X.1, mem_numberFlavor] at h
    refine mem_antiHermitian.2 (Subtype.ext ?_)
    change star (toComplex _ _) = -toComplex _ _
    rw [star_toComplex, h.2.1.1, h.2.1.2]
    ext r q; apply Complex.ext <;> simp [toComplex]⟩
  invFun Z := ⟨fromBlocks (Z.1.1.map Complex.re) (Z.1.1.map Complex.im)
      (-Z.1.1.map Complex.im) (Z.1.1.map Complex.re), by
    have hZ : Z.1.1 = toComplex (Z.1.1.map Complex.re) (Z.1.1.map Complex.im) := rfl
    have h1 : star Z.1.1 = -Z.1.1 := congrArg Subtype.val (mem_antiHermitian.1 Z.2)
    refine mem_numberFlavor.2 ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, fun i ↦ (toComplex_commute _).1 (Z.1.2 i)⟩
    · ext r q
      simpa [star_apply] using congrArg Complex.re (congrFun₂ h1 r q)
    · ext r q
      simpa [star_apply] using congrArg Complex.im (congrFun₂ h1 r q)⟩
  map_add' X Y := by
    refine Subtype.ext (Subtype.ext (Matrix.ext fun r q ↦ ?_)); rfl
  map_smul' c X := by
    refine Subtype.ext (Subtype.ext (Matrix.ext fun r q ↦ ?_))
    apply Complex.ext <;> simp [toComplex, toBlocks₁₁, toBlocks₁₂]
  map_lie' {X Y} := by
    refine Subtype.ext (Subtype.ext ?_)
    change toComplex (X.1 * Y.1 - Y.1 * X.1).toBlocks₁₁ (X.1 * Y.1 - Y.1 * X.1).toBlocks₁₂ =
      toComplex _ _ * toComplex _ _ - toComplex _ _ * toComplex _ _
    have h := toComplex_lie X.1.toBlocks₁₁ X.1.toBlocks₁₂ Y.1.toBlocks₁₁ Y.1.toBlocks₁₂
    rwa [← mem_numberFlavor' X.2, ← mem_numberFlavor' Y.2] at h
  left_inv X := Subtype.ext (mem_numberFlavor' X.2).symm
  right_inv _ := rfl

/-- **The flavor symmetry in even dimension**: for `d = 2n` the combinations of Onsager charges
commuting with the particle number form `u(2ⁿ)`, the entry of the table of arXiv:2612.10180
conjectured for general `n`. -/
theorem numberFlavor_even (n : ℕ) :
    Nonempty (numberFlavor (2 * n) ≃ₗ⁅ℝ⁆ unitaryLie (2 ^ n)) := by
  obtain ⟨φ⟩ := tasteAlgebra_even n
  exact ⟨(numberFlavorEquiv _).trans (antiHermitianCongr (φ.restrictScalars ℝ))⟩

/-- **The flavor symmetry in odd dimension**: for `d = 2n + 1` the combinations of Onsager charges
commuting with the particle number form `u(2ⁿ) × u(2ⁿ)`, the entry of the table of
arXiv:2612.10180 conjectured for general `n`. -/
theorem numberFlavor_odd (n : ℕ) :
    Nonempty (numberFlavor (2 * n + 1) ≃ₗ⁅ℝ⁆ unitaryLie (2 ^ n) × unitaryLie (2 ^ n)) := by
  obtain ⟨φ⟩ := tasteAlgebra_odd n
  exact ⟨((numberFlavorEquiv _).trans (antiHermitianCongr (φ.restrictScalars ℝ))).trans
    antiHermitianProd⟩

end LGT.StaggeredOnsager
