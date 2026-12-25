/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLimit
import LGTLean.Models.Orbifold.Action

/-!
# The ground energy of the orbifold Hamiltonian on a lattice

The general limit of `LGTLean/Models/Orbifold/HamiltonianLimit.lean` applied to the orbifold
Hamiltonian `eq:Hamiltonian_orbifold` with `eq:H_add` of arXiv:2506.00755v4 on a finite spatial
lattice, without the linear term `eq:H_add_linear`.

With `Z = √c Y`, `c = a^(d-2) / (2 g²)`, the kinetic term `Tr P P̄` is `-(1 / (4 c)) Δ_Y`,
where `Δ_Y` is the Laplacian in the real and imaginary parts of the entries. Hence `2 c H` is `-½
Δ_Y` plus
`2 c` times the potential. The energies below are those of `2 c H`. On unitary links the
potential is the magnetic energy of the Kogut–Susskind Hamiltonian
(`LGT.Orbifold.magneticPotential_unitary`),
and the kinetic term becomes the electric energy, half the squared gradient along the group.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n Λ D : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [DecidableEq Λ] [Fintype D]
  [LinearOrder D] (e : D → Equiv.Perm Λ) (P : Couplings)

/-- The second and third terms of `eq:Hamiltonian_orbifold`, for a spatial lattice `Λ` with the
shifts `e j`. -/
def magneticPotential (Z : Λ × D → Matrix n n ℂ) : ℝ :=
  ∑ x, (P.g ^ 2 / (2 * P.a ^ Fintype.card D) *
      ‖∑ j, (Z (x, j) * (Z (x, j))ᴴ - (Z ((e j).symm x, j))ᴴ * Z ((e j).symm x, j))‖ ^ 2 +
    2 * P.g ^ 2 / P.a ^ Fintype.card D *
      ∑ j, ∑ k with j < k, ‖Z (x, j) * Z (e j x, k) - Z (x, k) * Z (e k x, j)‖ ^ 2)

/-- The mass term `eq:H_add`, with `m2 = m²` and `mU2 = m²_U(1)`. -/
def massHamiltonian (m2 mU2 : ℝ) (Z : Λ × D → Matrix n n ℂ) : ℝ :=
  m2 * P.g ^ 2 / (2 * P.a ^ ((Fintype.card D : ℤ) - 2)) *
      ∑ l, ‖Z l * (Z l)ᴴ - (P.scale D : ℂ) • (1 : Matrix n n ℂ)‖ ^ 2 +
    mU2 * P.a ^ ((Fintype.card D : ℤ) - 2) / (2 * P.g ^ 2) *
      ∑ l, ‖((P.scale D ^ (-(Fintype.card n : ℝ) / 2) : ℝ) : ℂ) * (Z l).det - 1‖ ^ 2

theorem magneticPotential_nonneg (Z : Λ × D → Matrix n n ℂ) : 0 ≤ magneticPotential e P Z := by
  have ha := P.a_pos
  have hg := P.g_pos
  unfold magneticPotential
  positivity

theorem continuous_magneticPotential :
    Continuous (magneticPotential (n := n) e P) := by
  have hstar : Continuous fun A : Matrix n n ℂ ↦ Aᴴ := (starL (n := n)).continuous
  have hl : ∀ l : Λ × D, Continuous fun Z : Λ × D → Matrix n n ℂ ↦ Z l := continuous_apply
  unfold magneticPotential
  refine continuous_finsetSum _ fun x _ ↦ (continuous_const.mul ?_).add
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦ ?_))
  · exact (continuous_finsetSum _ fun j _ ↦ ((hl _).mul (hstar.comp (hl _))).sub
      ((hstar.comp (hl _)).mul (hl _))).norm.pow 2
  · exact (((hl _).mul (hl _)).sub ((hl _).mul (hl _))).norm.pow 2

/-- **On unitary links the potential is the magnetic energy** of the Kogut–Susskind Hamiltonian, a
sum of `2 N - Re Tr (U_p + U_pᴴ)` over the plaquettes. -/
theorem magneticPotential_unitary {V : Λ × D → Matrix n n ℂ} (hV : ∀ l, V l * (V l)ᴴ = 1) :
    magneticPotential e P (√(P.scale D) • V) =
      2 * P.g ^ 2 / P.a ^ Fintype.card D * P.scale D ^ 2 * ∑ x, ∑ j, ∑ k with j < k,
        (2 * Fintype.card n - (trace (V (x, j) * V (e j x, k) * (V (e k x, j))ᴴ * (V (x, k))ᴴ +
          V (x, k) * V (e k x, j) * (V (e j x, k))ᴴ * (V (x, j))ᴴ)).re) := by
  have hc : 0 < P.scale D := P.scale_pos
  have hV' : ∀ l, (V l)ᴴ * V l = 1 := fun l ↦ mul_eq_one_comm.1 (hV l)
  set c := P.scale D with hcdef
  have hs2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hsm : ∀ l, (√c • V) l = √c • V l := fun l ↦ rfl
  have hct : ∀ l, (√c • V l)ᴴ = √c • (V l)ᴴ := fun l ↦ by
    rw [conjTranspose_smul, star_trivial]
  have hn : ∀ (r : ℝ) (A : Matrix n n ℂ), ‖r • A‖ ^ 2 = r ^ 2 * ‖A‖ ^ 2 := fun r A ↦ by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have t2 : ∀ x, ∑ j, ((√c • V) (x, j) * ((√c • V) (x, j))ᴴ -
      ((√c • V) ((e j).symm x, j))ᴴ * (√c • V) ((e j).symm x, j)) = 0 := by
    intro x
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hsm, hsm, hct, hct, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hV, hV', sub_self]
  have t3 : ∀ x j k, ‖(√c • V) (x, j) * (√c • V) (e j x, k) -
      (√c • V) (x, k) * (√c • V) (e k x, j)‖ ^ 2 =
      c ^ 2 * (2 * Fintype.card n -
        (trace (V (x, j) * V (e j x, k) * (V (e k x, j))ᴴ * (V (x, k))ᴴ +
          V (x, k) * V (e k x, j) * (V (e j x, k))ᴴ * (V (x, j))ᴴ)).re) := by
    intro x j k
    rw [hsm, hsm, hsm, hsm]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← smul_sub, ← smul_sub, hn, hn, hs2,
      norm_sub_sq_unitary (mul_unitary (hV _) (hV _)) (mul_unitary (hV _) (hV _)),
      conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    ring
  unfold magneticPotential
  simp only [t2, t3, norm_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [← Finset.mul_sum]
  ring

/-- The mass term in units of the scale. -/
theorem massHamiltonian_smul (κ m2 : ℝ) (Y : Λ × D → Matrix n n ℂ) :
    massHamiltonian P m2 (κ / 4 * m2) (√(P.scale D) • Y) =
      m2 * (P.scale D / 4) * massPotential κ Y := by
  let Q : Couplings := { P with aₜ := 1, aₜ_pos := one_pos }
  have h := massAction_smul Q κ m2 Y
  have hQ : Q.scale D = P.scale D := rfl
  have hQm : Q.massCoeff D = P.scale D / 4 := by rw [Couplings.massCoeff, hQ]; simp [Q]
  rw [hQ, hQm] at h
  rw [massPotential, ← h, massHamiltonian, massAction, hQ]
  have ha : P.a ^ (2 - (Fintype.card D : ℤ)) = (P.a ^ ((Fintype.card D : ℤ) - 2))⁻¹ := by
    rw [← _root_.zpow_neg]; ring_nf
  simp only [Q]
  rw [ha]
  have := P.a_pos
  field_simp

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

/-- **The infinite-mass limit of the ground energy of the orbifold Hamiltonian**
(arXiv:2506.00755v4, Section 3), in units of `1 / (2 c)`. On a finite spatial lattice of any
dimension, for every `N ≥ 1` and every fixed ratio `m²_U(1) / m² = κ / 4 > 0`, the ground
energy with the magnetic terms minus the ground energy of the scalars without them converges, as
`m² → ∞`, to
the ground energy of the Kogut–Susskind Hamiltonian of `SU(N)`. -/
theorem tendsto_orbifold_groundEnergy [Nonempty n] [ν.IsHaarMeasure]
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun m2 : ℝ ↦
      groundEnergy μ (fun Y ↦ 2 * P.scale D * (massHamiltonian P m2 (κ / 4 * m2)
        (√(P.scale D) • Y) + magneticPotential e P (√(P.scale D) • Y))) -
      groundEnergy μ (fun Y ↦ 2 * P.scale D * massHamiltonian P m2 (κ / 4 * m2)
        (√(P.scale D) • Y))) atTop
      (𝓝 (kogutSusskindEnergy ν fun Y ↦
        2 * P.scale D * magneticPotential e P (√(P.scale D) • Y))) := by
  have hc : 0 < P.scale D := P.scale_pos
  set c := P.scale D with hcdef
  have hS0 : ∀ Y : Λ × D → Matrix n n ℂ, 0 ≤ 2 * c * magneticPotential e P (√c • Y) := fun Y ↦
    mul_nonneg (by positivity) (magneticPotential_nonneg e P _)
  have hSc : Continuous fun Y : Λ × D → Matrix n n ℂ ↦ 2 * c * magneticPotential e P (√c • Y) :=
    continuous_const.mul ((continuous_magneticPotential e P).comp (continuous_const_smul _))
  have h := tendsto_groundEnergy_sub ν (μ := μ) hκ hS0 hSc
  have ht : Tendsto (fun m2 : ℝ ↦ √(m2 * (c ^ 2 / 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const (by positivity))
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m2 hm
  have hsq : √(m2 * (c ^ 2 / 2)) ^ 2 = m2 * (c ^ 2 / 2) := Real.sq_sqrt (by positivity)
  have e1 : ∀ Y : Λ × D → Matrix n n ℂ, 2 * c * massHamiltonian P m2 (κ / 4 * m2) (√c • Y) =
      √(m2 * (c ^ 2 / 2)) ^ 2 * massPotential κ Y := fun Y ↦ by
    rw [hsq, hcdef, massHamiltonian_smul]; ring
  simp only [Function.comp, mul_add, e1]

end LGT.Orbifold
