/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxDuality
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# A particle on the links of a torus that hops through the vertices

Let a particle live on the links of the hypercubic torus `(ℤ_L)^D` and hop from a link `e'` to every
link `e` with a common vertex, with the amplitude `τ_e τ̄_{e'}`, where the `τ_e` are numbers of one
absolute value `|τ_e|² = s`. With the number `2 s` on the diagonal the matrix is `B Bᴴ`, where
`B` is the incidence matrix of links and vertices with the factors `τ_e`
(`LGT.starMatrix`, `LGT.starMatrix_mul_conjTranspose_apply`).

**The spectrum** (`LGT.charpoly_starMatrix`). `Bᴴ B` is a matrix on the vertices, with `2 D s` on
the diagonal and `s` between neighbours: the phases of the `τ_e` cancel. So with multiplicity `B Bᴴ`
has the eigenvalues

* `s ∑_μ (2 + 2 cos (2 π k_μ / L))`, one for each `k ∈ (ℤ_L)^D`;
* `0`, with the multiplicity `(D - 1) L^D`.

For `D ≥ 2` the lowest `D - 1` of `D` bands are flat, for all phases of the `τ_e`. This is the
well-known spectrum of a line graph. The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

variable {L D : ℕ}

/-- The matrix `B_{e v}`: the number `τ_e` if the link `e` begins or ends at `v`. -/
def starMatrix (τ : (Fin D → ZMod L) × Fin D → ℂ) :
    Matrix ((Fin D → ZMod L) × Fin D) (Fin D → ZMod L) ℂ :=
  .of fun e v ↦ (if e.1 = v then τ e else 0) + if e.1 + Pi.single e.2 1 = v then τ e else 0

/-- The energy `s ∑_μ (2 + 2 cos (2 π k_μ / L))` of the band that is not flat. -/
def starEnergy (s : ℝ) (k : Fin D → ZMod L) : ℝ :=
  s * ∑ μ, (2 + 2 * Real.cos (2 * Real.pi * ((k μ).val / L)))

theorem starEnergy_nonneg {s : ℝ} (hs : 0 ≤ s) (k : Fin D → ZMod L) : 0 ≤ starEnergy s k :=
  mul_nonneg hs (Finset.sum_nonneg fun μ _ ↦ by
    linarith [Real.neg_one_le_cos (2 * Real.pi * ((k μ).val / L))])

/-- The characteristic polynomial of a matrix with an invertible matrix of eigenvectors. -/
theorem charpoly_of_mul_eq_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {M F : Matrix n n ℂ} {lam : n → ℂ} (hF : IsUnit F.det) (h : M * F = F * diagonal lam) :
    M.charpoly = ∏ i, (X - C (lam i)) := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det F).2 hF
  have h1 : M = u.val * diagonal lam * u⁻¹.val := by
    rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [h1, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

variable [NeZero L]

/-- The entries of `B Bᴴ`: a hop from `e'` to `e` for every common vertex. -/
theorem starMatrix_mul_conjTranspose_apply (τ : (Fin D → ZMod L) × Fin D → ℂ)
    (e e' : (Fin D → ZMod L) × Fin D) :
    (starMatrix τ * (starMatrix τ)ᴴ) e e' = τ e * star (τ e') *
      ((if e.1 = e'.1 then 1 else 0) + (if e.1 = e'.1 + Pi.single e'.2 1 then 1 else 0) +
        ((if e.1 + Pi.single e.2 1 = e'.1 then 1 else 0) +
          if e.1 + Pi.single e.2 1 = e'.1 + Pi.single e'.2 1 then 1 else 0)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, starMatrix, Matrix.of_apply, star_add,
    apply_ite star, star_zero, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero, mul_one]
  ring

/-- **The matrix on the vertices** applied to a plane wave. -/
theorem conjTranspose_mul_starMatrix_mulVec {τ : (Fin D → ZMod L) × Fin D → ℂ} {s : ℝ}
    (hτ : ∀ e, ‖τ e‖ ^ 2 = s) (χ : AddChar (Fin D → ZMod L) ℂ) (v : Fin D → ZMod L) :
    ∑ w, ((starMatrix τ)ᴴ * starMatrix τ) v w * χ w =
      s * (∑ μ, (2 + χ (Pi.single μ 1) + χ (-Pi.single μ 1))) * χ v := by
  have h1 : ∀ e, star (τ e) * τ e = s := fun e ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← hτ e]
    push_cast
    rfl
  have h2 : ∀ e, ∑ w, starMatrix τ e w * χ w = τ e * (χ e.1 + χ (e.1 + Pi.single e.2 1)) :=
    fun e ↦ by
      simp only [starMatrix, Matrix.of_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_add]
  have h3 : ∑ w, ((starMatrix τ)ᴴ * starMatrix τ) v w * χ w =
      ∑ e, star (starMatrix τ e v) * ∑ w, starMatrix τ e w * χ w := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [h3, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h4 : ∀ x : Fin D → ZMod L, (x + Pi.single μ 1 = v) = (x = v - Pi.single μ 1) := fun x ↦
    propext eq_sub_iff_add_eq.symm
  simp only [h2]
  simp only [starMatrix, Matrix.of_apply, star_add, apply_ite star, star_zero, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, h4, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc, ← mul_assoc, h1, h1, sub_add_cancel, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  ring

/-- The plane waves form an invertible matrix. -/
theorem isUnit_det_planeWaves : IsUnit (Matrix.of fun v k : Fin D → ZMod L ↦
    ZMod.stdAddChar (v ⬝ᵥ k) : Matrix _ _ ℂ).det := by
  set F : Matrix (Fin D → ZMod L) (Fin D → ZMod L) ℂ :=
    .of fun v k ↦ ZMod.stdAddChar (v ⬝ᵥ k) with hF
  have h1 : F * (.of fun k v ↦ ZMod.stdAddChar (-(v ⬝ᵥ k))) =
      ((L : ℂ) ^ D) • (1 : Matrix (Fin D → ZMod L) (Fin D → ZMod L) ℂ) := by
    ext v w
    simp only [hF, Matrix.mul_apply, Matrix.of_apply, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
      ← sub_dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [dotProduct_comm (v - w)]
    rw [FluxDuality.sum_stdAddChar_dotProduct]
    simp [sub_eq_zero]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h2
  refine isUnit_of_mul_isUnit_left (y := (Matrix.of fun k v : Fin D → ZMod L ↦
    ZMod.stdAddChar (-(v ⬝ᵥ k)) : Matrix _ _ ℂ).det) ?_
  rw [h2]
  exact (isUnit_iff_ne_zero.2 (by simp [NeZero.ne L]) : IsUnit ((L : ℂ) ^ D)).pow _

/-- **The spectrum of the hops through the vertices.** The eigenvalues are labelled by the vectors
`k` of the torus and by `D` bands: the first one has the energy `LGT.starEnergy`, the others are
flat, with the eigenvalue `0`. -/
theorem charpoly_starMatrix [NeZero D] {τ : (Fin D → ZMod L) × Fin D → ℂ} {s : ℝ}
    (hτ : ∀ e, ‖τ e‖ ^ 2 = s) :
    (starMatrix τ * (starMatrix τ)ᴴ).charpoly = ∏ i : (Fin D → ZMod L) × Fin D,
      (X - C (((if i.2 = 0 then starEnergy s i.1 else 0 : ℝ)) : ℂ)) := by
  classical
  -- the matrix on the vertices
  have h1 : ((starMatrix τ)ᴴ * starMatrix τ).charpoly =
      ∏ k : Fin D → ZMod L, (X - C ((starEnergy s k : ℝ) : ℂ)) := by
    refine charpoly_of_mul_eq_mul_diagonal isUnit_det_planeWaves ?_
    ext v k
    let χ : AddChar (Fin D → ZMod L) ℂ :=
      ZMod.stdAddChar.compAddMonoidHom
        { toFun := fun w ↦ w ⬝ᵥ k, map_zero' := zero_dotProduct _
          map_add' := fun a b ↦ add_dotProduct _ _ _ }
    have h2 := conjTranspose_mul_starMatrix_mulVec hτ χ v
    have h3 : ∀ w, χ w = ZMod.stdAddChar (w ⬝ᵥ k) := fun w ↦ rfl
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.of_apply, ← h3]
    rw [h2, mul_comm (χ v)]
    congr 1
    rw [starEnergy, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have h4 : χ (Pi.single μ 1) =
        Complex.exp ((2 * Real.pi * ((k μ).val / L) : ℝ) * Complex.I) := by
      rw [h3, single_dotProduct, one_mul, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      congr 1
      push_cast
      ring
    rw [AddChar.map_neg_eq_inv, h4, ← Complex.exp_neg, add_assoc, ← neg_mul, ← Complex.two_cos]
    push_cast
    ring
  have hcard : Fintype.card (Fin D → ZMod L) ≤ Fintype.card ((Fin D → ZMod L) × Fin D) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos D)
  rw [Matrix.charpoly_mul_comm_of_le _ _ hcard, h1, Fintype.prod_prod_type,
    Finset.prod_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin D)), mul_comm]
  congr 1
  rw [Finset.prod_congr rfl fun μ hμ ↦ Finset.prod_congr rfl fun k _ ↦ by
    rw [ite_eq_right (Finset.ne_of_mem_erase hμ), Complex.ofReal_zero, map_zero, sub_zero]]
  simp only [Finset.prod_const, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _),
    Fintype.card_prod, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_sub, mul_one]

end LGT

end
