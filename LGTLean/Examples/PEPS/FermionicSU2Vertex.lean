/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FermionicGaugedVertex
import LGTLean.Realization.SU2Half
import LGTLean.Realization.SU2Schur

/-!
# The fiducial states of the fermionic `SU(2)` PEPS

Every leg at a vertex carries a doublet of fermions; the matter fermion counts as a leg. At an even
vertex the right legs `R` (`ψ, l, d` on the square lattice of the source) transform by right
rotations and the left legs `L` (`r, u`) by left rotations
(`LGTLean.Examples.PEPS.FermionicGaugedVertex`). The numbers of right and left legs are arbitrary.

* `LGT.FermionicPEPS.SU2.forall_commute_evenGauss_iff` — Statement 1 of the source: the virtual
  Gauss laws of even and odd vertices are equivalent.
* `LGT.FermionicPEPS.SU2.evenGauss_gaussianState_iff` — the fiducial states
  `exp(Σ T̂ α† α†) |Ω⟩` that satisfy the Gauss law are the states `exp(Σ T_{ij} a_i† b_j†) |Ω⟩` with
  `T = [[λ^R, ρ], [-ρᵀ, λ^L]]`, `λ^R` and `λ^L` symmetric, and `T` is unique. For three right and
  two left legs there are `6 + 3 + 6 = 15` parameters.
* `LGT.FermionicPEPS.SU2.eq_of_forall_inverse_matter` — with the inverse matter transformation at
  an odd vertex the matter fermion would decouple.

In the source the block of `T̂` between left legs is `λ^L ε`. In the matrix `T` the rows of the
left legs are the second components, so this block enters `T` as `-λ^L`; the sign is absorbed in the
name of the free symmetric matrix `λ^L`. The equation of line 465 for the mixed block prints
`T̂^{LL}` for `T̂^{RL}`.

As in the case of `U(1)`, the states of the form `exp(Σ T̂ α† α†) |Ω⟩`, with which the source starts
(lines 287–291), are the even Gaussian states with nonzero vacuum amplitude.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 283–291, 330–361 and
412–488.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock

namespace SU2

open SU2Half SU2Irreps

/-! ### Schur's lemma for two spins one half -/

/-- `diag(i, -i)` as an element of `SU(2)`. -/
def tau : SU2 :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    refine ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

/-- `ε` as an element of `SU(2)`. -/
def epsilon : SU2 :=
  ⟨ε, by
    refine ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [ε, Matrix.det_fin_two]⟩

/-- The transpose of an element of `SU(2)`. -/
def transpose (g : SU2) : SU2 :=
  ⟨(g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, transpose_mem_specialUnitaryGroup g.property⟩

/-- **Bilinear invariants**: `g A gᵀ = A` for all `g ∈ SU(2)` if and only if `A = λ ε`. -/
theorem forall_mul_mul_transpose_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ) * A * (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = A) ↔
      A = A 0 1 • ε := by
  constructor
  · intro h
    have h1 := h tau
    have h2 := h epsilon
    have e00 := congrFun (congrFun h1 0) 0
    have e11 := congrFun (congrFun h1 1) 1
    have e10 := congrFun (congrFun h2 1) 0
    simp only [tau, epsilon, ε, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at e00 e11 e10
    have i2 := Complex.I_mul_I
    have e00' : A 0 0 = 0 := by linear_combination (-1 / 2 : ℂ) * e00 + (1 / 2 : ℂ) * A 0 0 * i2
    have e11' : A 1 1 = 0 := by linear_combination (-1 / 2 : ℂ) * e11 + (1 / 2 : ℂ) * A 1 1 * i2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε, e00', e11']
    linear_combination -e10
  · intro h g
    have hg : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.property.2
    rw [h, Matrix.mul_smul, Matrix.smul_mul, mul_ε_mul_transpose, hg, one_smul]

/-- **Schur's lemma** for the spin one half: `g A g⁻¹ = A` for all `g` if and only if `A = ρ 1`. -/
theorem forall_mul_mul_inv_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ) * A * (g⁻¹ : SU2).val = A) ↔ A = A 0 0 • 1 := by
  have hinv : ∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ) * (g⁻¹ : SU2).val = 1 := fun g ↦
    congrArg Subtype.val (mul_inv_cancel g)
  constructor
  · intro h
    have h' : ∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ) * A = A * g := fun g ↦ by
      have h1 := congrArg Subtype.val (inv_mul_cancel g)
      change (g⁻¹ : SU2).val * g.val = 1 at h1
      conv_rhs => rw [← h g]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    have h1 := h' tau
    have h2 := h' epsilon
    have e01 := congrFun (congrFun h1 0) 1
    have e10 := congrFun (congrFun h1 1) 0
    have e11 := congrFun (congrFun h2 0) 1
    simp only [tau, epsilon, ε, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at e01 e10 e11
    have i2 := Complex.I_mul_I
    have e01' : A 0 1 = 0 := by
      linear_combination (-Complex.I / 2) * e01 + A 0 1 * i2
    have e10' : A 1 0 = 0 := by
      linear_combination (Complex.I / 2) * e10 + A 1 0 * i2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01', e10']
    linear_combination e11
  · intro h g
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinv]

/-- `g S g = S` for all `g ∈ SU(2)` only if `S = 0`. -/
theorem eq_zero_of_forall_mul_mul_self {S : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ) * S * g = S) : S = 0 := by
  have hx := h tau
  have h1 := h epsilon
  have h2 := h (epsilon * tau)
  have e00 := congrFun (congrFun hx 0) 0
  have e11 := congrFun (congrFun hx 1) 1
  have e01 := congrFun (congrFun h1 0) 1
  have f01 := congrFun (congrFun h2 0) 1
  simp only [tau, epsilon, ε, Matrix.mul_apply, Fin.sum_univ_two, Submonoid.coe_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at e00 e11 e01 f01
  have i2 := Complex.I_mul_I
  have e00' : S 0 0 = 0 := by linear_combination (-1 / 2 : ℂ) * e00 + (1 / 2 : ℂ) * S 0 0 * i2
  have e11' : S 1 1 = 0 := by linear_combination (-1 / 2 : ℂ) * e11 + (1 / 2 : ℂ) * S 1 1 * i2
  have e : S 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * (e01 + f01) + S 1 0 / 2 * i2
  have e' : S 1 0 = 0 := by linear_combination e01 + e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00', e11', e, e']

/-! ### The invariant quadratic exponents -/

variable {R L : Type*}

/-- **The negative modes** `a = {ψ₁, l₁, d₁, r₂, u₂}`, which lower `G_z`: the first component of a
right leg, the second of a left leg. Source: arXiv:1607.08115, lines 472–473. -/
def negMode : R ⊕ L → Fin 2 × (R ⊕ L) :=
  Sum.elim (fun i ↦ (0, .inl i)) fun i ↦ (1, .inr i)

/-- **The positive modes** `b = {ψ₂, l₂, d₂, r₁, u₁}`, which raise `G_z`: the second component of a
right leg, the first of a left leg. Source: arXiv:1607.08115, lines 474–475. -/
def posMode : R ⊕ L → Fin 2 × (R ⊕ L) :=
  Sum.elim (fun i ↦ (1, .inl i)) fun i ↦ (0, .inr i)

/-- Every mode is a negative or a positive mode. -/
theorem bijective_modes :
    Function.Bijective (Sum.elim (negMode (R := R) (L := L)) posMode) := by
  constructor
  · rintro ((i | i) | (i | i)) ((j | j) | (j | j)) h <;> simp_all [negMode, posMode]
  · rintro ⟨k, i | i⟩ <;> fin_cases k
    · exact ⟨.inl (.inl i), rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩
    · exact ⟨.inr (.inr i), rfl⟩
    · exact ⟨.inl (.inr i), rfl⟩

/-- **The matrices `T` of the source**, `T = [[λ^R, ρ], [-ρᵀ, λ^L]]` with `λ^R` and `λ^L` symmetric
and `ρ` arbitrary. Source: arXiv:1607.08115, `TSU2` (lines 476–488). -/
structure IsSchurForm (S : Matrix (R ⊕ L) (R ⊕ L) ℂ) : Prop where
  /-- The block `λ^R` is symmetric. -/
  right : ∀ i j, S (.inl i) (.inl j) = S (.inl j) (.inl i)
  /-- The block `λ^L` is symmetric. -/
  left : ∀ i j, S (.inr i) (.inr j) = S (.inr j) (.inr i)
  /-- The lower left block is `-ρᵀ`. -/
  mixed : ∀ i j, S (.inr j) (.inl i) = -S (.inl i) (.inr j)

/-- **The invariant matrices, block by block**: `N_x(g) A_{xy} N_y(g)ᵀ = A_{xy}` for all `g ∈ SU(2)`
if and only if the blocks between legs of the same kind are multiples of `ε` and those between a
right and a left leg multiples of the identity. Source: arXiv:1607.08115, lines 439–467. -/
theorem forall_evenLeg_iff {A : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ} :
    (∀ (g : SU2) x y, evenLeg R L (Submonoid.subtype _) g x *
        Matrix.of (fun i j ↦ A (i, x) (j, y)) * (evenLeg R L (Submonoid.subtype _) g y)ᵀ =
          Matrix.of fun i j ↦ A (i, x) (j, y)) ↔
      (∀ i j, Matrix.of (fun k l ↦ A (k, .inl i) (l, .inl j)) =
        A (0, .inl i) (1, .inl j) • ε) ∧
      (∀ i j, Matrix.of (fun k l ↦ A (k, .inr i) (l, .inr j)) =
        A (0, .inr i) (1, .inr j) • ε) ∧
      (∀ i j, Matrix.of (fun k l ↦ A (k, .inl i) (l, .inr j)) =
        A (0, .inl i) (0, .inr j) • 1) ∧
      ∀ i j, Matrix.of (fun k l ↦ A (k, .inr i) (l, .inl j)) =
        A (0, .inr i) (0, .inl j) • 1 := by
  have hT : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g : SU2, (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * B * (g : Matrix (Fin 2) (Fin 2) ℂ) = B) ↔
        B = B 0 1 • ε := fun B ↦ by
    rw [← forall_mul_mul_transpose_iff]
    exact ⟨fun h g ↦ h (transpose g), fun h g ↦ h (transpose g)⟩
  have hI : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g : SU2, (g⁻¹ : SU2).val * B * ((g⁻¹ : SU2).val)ᵀ = B) ↔ B = B 0 1 • ε := fun B ↦ by
    rw [← forall_mul_mul_transpose_iff]
    exact ⟨fun h g ↦ by simpa using h g⁻¹, fun h g ↦ h g⁻¹⟩
  have hR : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g : SU2, (g⁻¹ : SU2).val * B * (g.valᵀ)ᵀ = B) ↔ B = B 0 0 • 1 := fun B ↦ by
    rw [← forall_mul_mul_inv_iff]
    exact ⟨fun h g ↦ by simpa using h g⁻¹, fun h g ↦ by simpa using h g⁻¹⟩
  have hL : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g : SU2, g.valᵀ * B * ((g⁻¹ : SU2).val)ᵀ = B) ↔ B = B 0 0 • 1 := fun B ↦ by
    have h1 : (∀ g : SU2, g.valᵀ * B * ((g⁻¹ : SU2).val)ᵀ = B) ↔
        ∀ g : SU2, (g⁻¹ : SU2).val * Bᵀ * (g.valᵀ)ᵀ = Bᵀ := by
      refine forall_congr' fun g ↦ ?_
      rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc]
    rw [h1, hR, ← Matrix.transpose_inj]
    simp
  constructor
  · intro h
    exact ⟨fun i j ↦ (hI _).mp fun g ↦ h g (.inl i) (.inl j),
      fun i j ↦ (hT _).mp fun g ↦ h g (.inr i) (.inr j),
      fun i j ↦ (hR _).mp fun g ↦ h g (.inl i) (.inr j),
      fun i j ↦ (hL _).mp fun g ↦ h g (.inr i) (.inl j)⟩
  · rintro ⟨h1, h2, h3, h4⟩ g (i | i) (j | j)
    · exact (hI _).mpr (h1 i j) g
    · exact (hR _).mpr (h3 i j) g
    · exact (hL _).mpr (h4 i j) g
    · exact (hT _).mpr (h2 i j) g

variable [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]

variable (R L) in
/-- The matrix of the virtual Gauss transformation `Θ̂_g` of an even vertex on the modes. -/
abbrev evenGauss (g : SU2) : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ :=
  blockDiagonal (evenLeg R L (Submonoid.subtype _) g)

variable (R L) in
/-- The matrix of the virtual Gauss transformation of an odd vertex on the modes. -/
abbrev oddGauss (g : SU2) : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ :=
  blockDiagonal (oddLeg R L (Submonoid.subtype _) g)

/-- **Statement 1 of the source**: an operator on the fermions at a vertex commutes with all `Θ̂_g`,
`g ∈ SU(2)`, if and only if it commutes with all the transformations of an odd vertex. The closure
of `D(G)` under transposition, on which the proof rests, holds for `SU(2)`. Source:
arXiv:1607.08115, Statement 1 (lines 333–361). -/
theorem forall_commute_evenGauss_iff (A : Module.End ℂ (Fock (Fin 2 × (R ⊕ L)))) :
    (∀ g, Commute (secondQ (evenGauss R L g)) A) ↔
      ∀ g, Commute (secondQ (oddGauss R L g)) A :=
  forall_commute_evenLeg_iff (fun g ↦ ⟨transpose g, rfl⟩) A

/-- **The fiducial states of the `SU(2)` Gauss law.** A state `exp(Σ_{ij} T̂_{ij} α_i† α_j†) |Ω⟩` is
multiplied by a function `χ` of the group under the virtual Gauss transformations if and only if
`χ = 1` and it is `exp(Σ_{ij} T_{ij} a_i† b_j†) |Ω⟩` with `T = [[λ^R, ρ], [-ρᵀ, λ^L]]`, `λ^R` and
`λ^L` symmetric. The matrix `T` is unique. That invariance involves no phase, an assumption of the
source (line 361), is a conclusion here. Source: arXiv:1607.08115, `Ageneric` and `TSU2`
(lines 412–488). -/
theorem evenGauss_gaussianState_iff (F : Fock (Fin 2 × (R ⊕ L))) (χ : SU2 → ℂ) :
    ((∃ T, F = gaussianState T) ∧ ∀ g, secondQ (evenGauss R L g) F = χ g • F) ↔
      (∀ g, χ g = 1) ∧ ∃! S : Matrix (R ⊕ L) (R ⊕ L) ℂ,
        IsSchurForm S ∧ F = IsNilpotent.exp (pairingOf negMode posMode S) 1 := by
  constructor
  · rintro ⟨⟨T, rfl⟩, hF⟩
    have h1 := fun g ↦ (secondQ_gaussianState_eq_smul_iff _ T _).mp (hF g)
    refine ⟨fun g ↦ (h1 g).1, ?_⟩
    obtain ⟨hR, hL, hM, hM'⟩ := forall_evenLeg_iff.mp fun g ↦
      (blockDiagonal_mul_mul_transpose_eq_iff _ _).mp (h1 g).2
    have eR := fun i j k l ↦ congrFun (congrFun (hR i j) k) l
    have eL := fun i j k l ↦ congrFun (congrFun (hL i j) k) l
    have eM := fun i j k l ↦ congrFun (congrFun (hM i j) k) l
    have eM' := fun i j k l ↦ congrFun (congrFun (hM' i j) k) l
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul] at eR eL eM eM'
    have hs := gaussianState_eq_exp_pairingOf (bijective_modes (R := R) (L := L)) T ?_ ?_
    · refine ⟨_, ⟨⟨?_, ?_, ?_⟩, hs⟩, fun S hS ↦
        exp_pairingOf_one_injective bijective_modes.1 (hS.2.symm.trans hs)⟩
      · intro i j
        have := eR i j 1 0
        simp only [ε, negMode, posMode, Matrix.of_apply, Sum.elim_inl, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢
        linear_combination this
      · intro i j
        have := eL i j 1 0
        simp only [ε, negMode, posMode, Matrix.of_apply, Sum.elim_inr, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢
        linear_combination this
      · intro i j
        have := eM i j 1 1
        simp only [negMode, posMode, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
          Matrix.one_apply_eq] at this ⊢
        linear_combination -this
    · rintro (i | i) (j | j)
      · have := eR i j 0 0
        simpa [ε, sub_eq_zero, negMode] using this
      · have := eM i j 0 1
        simpa [sub_eq_zero, negMode] using this
      · have := eM' i j 1 0
        simpa [sub_eq_zero, negMode] using this
      · have := eL i j 1 1
        simpa [ε, sub_eq_zero, negMode] using this
    · rintro (i | i) (j | j)
      · have := eR i j 1 1
        simpa [ε, sub_eq_zero, posMode] using this
      · have := eM i j 1 0
        simpa [sub_eq_zero, posMode] using this
      · have := eM' i j 0 1
        simpa [sub_eq_zero, posMode] using this
      · have := eL i j 0 0
        simpa [ε, sub_eq_zero, posMode] using this
  · rintro ⟨hχ, S, ⟨hS, rfl⟩, -⟩
    rw [exp_pairingOf]
    refine ⟨⟨_, rfl⟩, fun g ↦ (secondQ_gaussianState_eq_smul_iff _ _ _).mpr ⟨hχ g, ?_⟩⟩
    refine (blockDiagonal_mul_mul_transpose_eq_iff _ _).mpr ?_
    revert g
    refine forall_evenLeg_iff.mpr ?_
    have hinj := (bijective_modes (R := R) (L := L)).1
    generalize hA : (1 : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ).submatrix id negMode * S *
      ((1 : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ).submatrix id posMode)ᵀ = A
    have h1 : ∀ p q, (A - Aᵀ) (negMode p) (posMode q) = S p q := fun p q ↦ by
      rw [← hA]
      exact extend_sub_transpose_apply_inl_inr hinj S p q
    have h2 : ∀ p q, (A - Aᵀ) (posMode q) (negMode p) = -S p q := fun p q ↦ by
      rw [← h1 p q]
      simp
    have h3 : ∀ p q, (A - Aᵀ) (negMode p) (negMode q) = 0 := fun p q ↦ by
      rw [Matrix.sub_apply, Matrix.transpose_apply, ← hA, extend_apply_inl_inl hinj,
        extend_apply_inl_inl hinj, sub_zero]
    have h4 : ∀ p q, (A - Aᵀ) (posMode p) (posMode q) = 0 := fun p q ↦ by
      rw [Matrix.sub_apply, Matrix.transpose_apply, ← hA, extend_apply_inr_inr hinj,
        extend_apply_inr_inr hinj, sub_zero]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have e1 := h1 (.inl i) (.inl j)
      have e2 := h2 (.inl j) (.inl i)
      have e3 := h3 (.inl i) (.inl j)
      have e4 := h4 (.inl i) (.inl j)
      simp only [negMode, posMode, Sum.elim_inl] at e1 e2 e3 e4
      ext k l
      rw [Matrix.of_apply, e1]
      fin_cases k <;> fin_cases l <;> simp [ε, e1, e2, e3, e4, hS.right i j]
    · have e1 := h1 (.inr i) (.inr j)
      have e2 := h2 (.inr j) (.inr i)
      have e3 := h3 (.inr i) (.inr j)
      have e4 := h4 (.inr i) (.inr j)
      simp only [negMode, posMode, Sum.elim_inr] at e1 e2 e3 e4
      ext k l
      rw [Matrix.of_apply, e2]
      fin_cases k <;> fin_cases l <;> simp [ε, e1, e2, e3, e4, hS.left i j]
    · have e1 := h1 (.inl i) (.inr j)
      have e2 := h2 (.inr j) (.inl i)
      have e3 := h3 (.inl i) (.inr j)
      have e4 := h4 (.inl i) (.inr j)
      simp only [negMode, posMode, Sum.elim_inl, Sum.elim_inr] at e1 e2 e3 e4
      ext k l
      rw [Matrix.of_apply, e1]
      fin_cases k <;> fin_cases l <;> simp [e1, e2, e3, e4, hS.mixed i j]
    · have e1 := h1 (.inr i) (.inl j)
      have e2 := h2 (.inl j) (.inr i)
      have e3 := h3 (.inr i) (.inl j)
      have e4 := h4 (.inr i) (.inl j)
      simp only [negMode, posMode, Sum.elim_inl, Sum.elim_inr] at e1 e2 e3 e4
      ext k l
      rw [Matrix.of_apply, e2]
      fin_cases k <;> fin_cases l <;> simp [e1, e2, e3, e4, hS.mixed j i]

/-- **The inverse matter transformation decouples the matter fermion.** If the fiducial state were
fixed at an odd vertex by the transformations with `Θ̃^p†_g` in place of `Θ̃^p_g` for the matter leg
`p`, for all `g ∈ SU(2)`, then its exponent would not couple `p` to any other leg. So the printed
Gauss transformation of odd vertices (arXiv:1607.08115, lines 866–872) is not a symmetry of the
states of the source, for which the matter transformation is `Θ̃^p_g`
(`LGT.FermionicPEPS.commute_gaugedOp_odd`). -/
theorem eq_of_forall_inverse_matter {T : Matrix (Fin 2 × (R ⊕ L)) (Fin 2 × (R ⊕ L)) ℂ} (p : R)
    (hT : ∀ g : SU2, secondQ (blockDiagonal (Function.update
      (oddLeg R L (Submonoid.subtype _) g) (.inl p) ((g⁻¹ : SU2).val)ᵀ)) (gaussianState T) =
        gaussianState T) {y : R ⊕ L} (hy : y ≠ .inl p) (k l : Fin 2) :
    T (k, .inl p) (l, y) = T (l, y) (k, .inl p) := by
  have h := fun g ↦ (blockDiagonal_mul_mul_transpose_eq_iff _ _).mp
    ((secondQ_gaussianState_eq_iff _ T).mp (hT g)) (.inl p) y
  simp only [Function.update_self, Function.update_of_ne hy] at h
  suffices h0 : Matrix.of (fun i j ↦ (T - Tᵀ) (i, .inl p) (j, y)) = 0 by
    have := congrFun (congrFun h0 k) l
    simpa [sub_eq_zero] using this
  generalize Matrix.of (fun i j ↦ (T - Tᵀ) (i, .inl p) (j, y)) = B at h
  have hinv : ∀ g : SU2, ε * (g⁻¹ : SU2).valᵀ = g.val * ε := fun g ↦ by
    have h1 : (g⁻¹ : SU2).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have hg : g.val.det = 1 := g.property.2
    have h2 := mul_ε_mul_transpose g.val
    rw [hg, one_smul] at h2
    have h3 : g.valᵀ * (g⁻¹ : SU2).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc ε * (g⁻¹ : SU2).valᵀ = g.val * ε * g.valᵀ * (g⁻¹ : SU2).valᵀ := by rw [h2]
      _ = g.val * ε := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
  have hεε : ε * ε = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, Fin.sum_univ_two]
  rcases y with y | y
  · have h1 : ε * B = 0 := eq_zero_of_forall_mul_mul_self fun g ↦ by
      have h2 := congrArg (ε * ·) (h g)
      simp only [oddLeg, Sum.elim_inl, Submonoid.coe_subtype, Matrix.transpose_transpose] at h2
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.mul_assoc g.val] at h2
    have h2 := congrArg (ε * ·) h1
    simpa [← Matrix.mul_assoc, hεε] using h2
  · refine eq_zero_of_forall_mul_mul_self fun g ↦ ?_
    have h2 := h (transpose g)⁻¹
    simpa [oddLeg, transpose] using h2

end SU2

end FermionicPEPS

end LGT
