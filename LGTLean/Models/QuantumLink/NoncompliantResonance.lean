/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.Defs

/-!
# The noncompliant sequence does not protect the gauge symmetry beyond times of order `V`
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLink

/-! ### The two resonant states -/

/-- The six configurations of the resonant state, with two pairs of links up at the distances two
and three. They satisfy Gauss's law. -/
def physConfig : Fin 6 → Config 6 :=
  ![(![true, false, true, false, false, false], ![false, false, false, false, true, true]),
    (![false, true, false, true, false, false], ![true, false, false, false, false, true]),
    (![false, false, false, true, false, true], ![false, true, true, false, false, false]),
    (![true, false, false, false, true, false], ![false, false, true, true, false, false]),
    (![false, true, false, false, true, false], ![true, false, false, true, false, false]),
    (![false, false, true, false, false, true], ![false, true, false, false, true, false])]

/-- The signs of the resonant state. -/
def physSign : Fin 6 → ℤ := ![1, -1, 1, -1, 1, -1]

/-- The three configurations of the state with the charges `q_3 = 1` and `q_5 = -1`. -/
def chargedConfig : Fin 3 → Config 6 :=
  ![(![true, false, true, false, false, false], ![false, false, false, true, true, false]),
    (![false, true, false, true, false, false], ![true, false, false, true, false, false]),
    (![false, false, true, true, false, false], ![true, true, false, false, false, false])]

/-- The signs of the charged state. -/
def chargedSign : Fin 3 → ℤ := ![-1, -1, 1]

/-- The gauge-invariant state, not normalized. -/
def physVec : Config 6 → ℂ := superpose physSign fun i ↦ some (physConfig i)

/-- The state that violates Gauss's law at the sites `3` and `5`, not normalized. -/
def chargedVec : Config 6 → ℂ := superpose chargedSign fun i ↦ some (chargedConfig i)

theorem charge_physConfig : ∀ i j, charge j (physConfig i) = 0 := by decide +kernel

theorem charge_chargedConfig : ∀ i, charge 3 (chargedConfig i) = 1 := by decide +kernel

theorem totalCharge_chargedConfig : ∀ i, totalCharge (chargedConfig i) = 0 := by decide +kernel

/-! ### The energy -/

private theorem hop_phys : ∀ p : Fin 6 × Fin 6, ((some (physConfig p.2)).bind (hopMove p.1)).isSome →
    ∑ p' : Fin 6 × Fin 6, (if (some (physConfig p'.2)).bind (hopMove p'.1) =
      (some (physConfig p.2)).bind (hopMove p.1) then physSign p'.2 else 0) = 0 := by
  decide +kernel

private theorem hopBack_phys : ∀ p : Fin 6 × Fin 6,
    ((some (physConfig p.2)).bind (hopBack p.1)).isSome →
    ∑ p' : Fin 6 × Fin 6, (if (some (physConfig p'.2)).bind (hopBack p'.1) =
      (some (physConfig p.2)).bind (hopBack p.1) then physSign p'.2 else 0) = 0 := by
  decide +kernel

private theorem hop_charged : ∀ p : Fin 6 × Fin 3,
    ((some (chargedConfig p.2)).bind (hopMove p.1)).isSome →
    ∑ p' : Fin 6 × Fin 3, (if (some (chargedConfig p'.2)).bind (hopMove p'.1) =
      (some (chargedConfig p.2)).bind (hopMove p.1) then chargedSign p'.2 else 0) = 0 := by
  decide +kernel

private theorem hopBack_charged : ∀ p : Fin 6 × Fin 3,
    ((some (chargedConfig p.2)).bind (hopBack p.1)).isSome →
    ∑ p' : Fin 6 × Fin 3, (if (some (chargedConfig p'.2)).bind (hopBack p'.1) =
      (some (chargedConfig p.2)).bind (hopBack p.1) then chargedSign p'.2 else 0) = 0 := by
  decide +kernel

/-- The common energy `-μ + (3/4) g² a` of the two states. -/
def resonantEnergy (a μ g : ℝ) : ℝ := -μ + 3 / 4 * (g ^ 2 * a)

/-- A superposition of configurations with two occupied sites on which the assisted pair creation
and annihilation cancel is an eigenvector of `H₀`, for all parameters. -/
private theorem hamiltonian_mulVec {κ : Type*} [Fintype κ] {s : κ → ℤ} {f : κ → Config 6}
    (h1 : ∀ p : Fin 6 × κ, ((some (f p.2)).bind (hopMove p.1)).isSome →
      ∑ p' : Fin 6 × κ, (if (some (f p'.2)).bind (hopMove p'.1) =
        (some (f p.2)).bind (hopMove p.1) then s p'.2 else 0) = 0)
    (h2 : ∀ p : Fin 6 × κ, ((some (f p.2)).bind (hopBack p.1)).isSome →
      ∑ p' : Fin 6 × κ, (if (some (f p'.2)).bind (hopBack p'.1) =
        (some (f p.2)).bind (hopBack p.1) then s p'.2 else 0) = 0)
    (h3 : ∀ k, ∑ j, (if (f k).2 j then 1 else -1 : ℤ) = -2) (J a μ g : ℝ) :
    hamiltonian 6 J a μ g *ᵥ superpose s (fun k ↦ some (f k)) =
      (resonantEnergy a μ g : ℂ) • superpose s fun k ↦ some (f k) := by
  have e1 : (∑ j : Fin 6, pairHop j) *ᵥ superpose s (fun k ↦ some (f k)) = 0 := by
    simp only [pairHop_eq, sum_moveMatrix_mulVec_superpose]
    exact superpose_eq_zero h1
  have e2 : (∑ j : Fin 6, (pairHop j)ᴴ) *ᵥ superpose s (fun k ↦ some (f k)) = 0 := by
    simp only [conjTranspose_pairHop, sum_moveMatrix_mulVec_superpose]
    exact superpose_eq_zero h2
  have e3 : (∑ j : Fin 6, matterZ j) *ᵥ superpose s (fun k ↦ some (f k)) =
      (-2 : ℂ) • superpose s fun k ↦ some (f k) := by
    have h4 : ∑ j : Fin 6, matterZ j =
        diagonal fun b : Config 6 ↦ ((∑ j, (if b.2 j then 1 else -1 : ℤ) : ℤ) : ℂ) := by
      ext b b'
      rw [Matrix.sum_apply]
      by_cases h : b = b'
      · subst h
        simp [matterZ]
      · simp [matterZ, h]
    rw [h4]
    exact diagonal_mulVec_superpose fun k ↦ by rw [h3]; norm_num
  have e4 : ∀ j : Fin 6, linkZ j ^ 2 = (1 / 4 : ℂ) • (1 : Matrix (Config 6) (Config 6) ℂ) :=
    fun j ↦ by
      rw [linkZ, pow_two, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
      congr 1
      funext b
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> norm_num
  have e5 : hamiltonian 6 J a μ g =
      ((-J / (2 * a * spinNorm) : ℝ) : ℂ) • (∑ j : Fin 6, pairHop j + ∑ j : Fin 6, (pairHop j)ᴴ) +
        ((μ / 2 : ℝ) : ℂ) • ∑ j : Fin 6, matterZ j +
        ((3 / 4 * (g ^ 2 * a) : ℝ) : ℂ) • (1 : Matrix (Config 6) (Config 6) ℂ) := by
    rw [hamiltonian, sum_add_distrib, sum_add_distrib, ← smul_sum, ← smul_sum, sum_add_distrib]
    congr 1
    simp only [e4, smul_smul, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    push_cast
    ring
  rw [e5, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e1, e2, e3,
    one_mulVec, smul_smul, add_zero, smul_zero, zero_add, ← add_smul, resonantEnergy]
  congr 1
  push_cast
  ring

/-- **The gauge-invariant state is an eigenvector of `H₀` for all parameters.** -/
theorem hamiltonian_mulVec_physVec (J a μ g : ℝ) :
    hamiltonian 6 J a μ g *ᵥ physVec = (resonantEnergy a μ g : ℂ) • physVec :=
  hamiltonian_mulVec hop_phys hopBack_phys (by decide +kernel) J a μ g

/-- **The charged state is an eigenvector of `H₀` with the same energy**, for all parameters. -/
theorem hamiltonian_mulVec_chargedVec (J a μ g : ℝ) :
    hamiltonian 6 J a μ g *ᵥ chargedVec = (resonantEnergy a μ g : ℂ) • chargedVec :=
  hamiltonian_mulVec hop_charged hopBack_charged (by decide +kernel) J a μ g

/-- The gauge-invariant state satisfies Gauss's law. -/
theorem gaussOp_mulVec_physVec (j : Fin 6) : gaussOp j *ᵥ physVec = 0 := by
  rw [gaussOp_eq, physVec, diagonal_mulVec_superpose (z := 0) fun k ↦ by
    rw [charge_physConfig, Int.cast_zero, mul_zero], zero_smul]

/-- The charged state is an eigenvector of `G_3` with the eigenvalue `-1`. -/
theorem gaussOp_mulVec_chargedVec : gaussOp (3 : Fin 6) *ᵥ chargedVec = (-1 : ℂ) • chargedVec := by
  rw [gaussOp_eq, chargedVec, diagonal_mulVec_superpose fun k ↦ by
    rw [charge_chargedConfig]
    norm_num]

/-! ### The second-order matrix element -/

/-- The number of ways to get from the configuration of `x` and of `y` to one configuration, with
signs. -/
private def pathCount (f g : Fin 6 → Config 6 → Option (Config 6)) : ℤ :=
  ∑ p : Fin 6 × Fin 3, ∑ p' : Fin 6 × Fin 6,
    if (some (chargedConfig p.2)).bind (f p.1) = (some (physConfig p'.2)).bind (g p'.1) ∧
      ((some (chargedConfig p.2)).bind (f p.1)).isSome then chargedSign p.2 * physSign p'.2 else 0

private theorem star_sum_mulVec_dotProduct (f g : Fin 6 → Config 6 → Option (Config 6)) :
    star ((∑ j, moveMatrix (f j)) *ᵥ chargedVec) ⬝ᵥ ((∑ j, moveMatrix (g j)) *ᵥ physVec) =
      (pathCount f g : ℂ) := by
  rw [chargedVec, physVec, sum_moveMatrix_mulVec_superpose, sum_moveMatrix_mulVec_superpose,
    star_superpose_dotProduct]
  rfl

private theorem errorRaise_split : errorRaise 6 = ∑ j : Fin 6, moveMatrix (pairMove j true) +
    ((1 / spinNorm : ℝ) : ℂ) • ∑ j : Fin 6, moveMatrix (setLink j true) := by
  rw [errorRaise, sum_add_distrib, ← smul_sum]
  simp only [matterMove_mul_matterMove, linkMove]

private theorem errorLower_split :
    (errorRaise 6)ᴴ = ∑ j : Fin 6, moveMatrix (pairMove j false) +
      ((1 / spinNorm : ℝ) : ℂ) • ∑ j : Fin 6, moveMatrix (setLink j false) := by
  rw [conjTranspose_errorRaise, sum_add_distrib, ← smul_sum]
  simp only [matterMove_mul_matterMove, linkMove]

private theorem pathCount_pair_pair : ∀ v v' : Bool,
    pathCount (fun j ↦ pairMove j v) (fun j ↦ pairMove j v') =
      if v = v' then (if v then 1 else -1) else 0 := by
  decide +kernel

private theorem pathCount_link_link : ∀ v v' : Bool,
    pathCount (fun j ↦ setLink j v) (fun j ↦ setLink j v') = if v = v' then -1 else 0 := by
  decide +kernel

private theorem pathCount_pair_link : ∀ v v' : Bool,
    pathCount (fun j ↦ pairMove j v) (fun j ↦ setLink j v') = 0 := by
  decide +kernel

private theorem pathCount_link_pair : ∀ v v' : Bool,
    pathCount (fun j ↦ setLink j v) (fun j ↦ pairMove j v') = 0 := by
  decide +kernel

private theorem star_split_dotProduct (v v' : Bool) (κ : ℝ) :
    star ((∑ j : Fin 6, moveMatrix (pairMove j v) +
        (κ : ℂ) • ∑ j : Fin 6, moveMatrix (setLink j v)) *ᵥ chargedVec) ⬝ᵥ
      ((∑ j : Fin 6, moveMatrix (pairMove j v') +
        (κ : ℂ) • ∑ j : Fin 6, moveMatrix (setLink j v')) *ᵥ physVec) =
      if v = v' then (if v then 1 else -1) - (κ : ℂ) ^ 2 else 0 := by
  simp only [add_mulVec, smul_mulVec, star_add, star_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, star_sum_mulVec_dotProduct, pathCount_pair_pair,
    pathCount_link_link, pathCount_pair_link, pathCount_link_pair, RCLike.star_def,
    Complex.conj_ofReal, smul_eq_mul]
  cases v <;> cases v' <;> simp <;> ring

/-- The operator of second order, divided by `λ²`. -/
def secondOrder : Matrix (Config 6) (Config 6) ℂ :=
  errorTerm 6 * levelPrimitive (fun b ↦ -(totalCharge b : ℝ)) (errorTerm 6)

theorem levelPart_errorTerm (L : ℕ) [NeZero L] :
    levelPart (fun b : Config L ↦ -(totalCharge b : ℝ)) (errorTerm L) = 0 := by
  sorry

/-- **The resonant matrix element of second order is `λ² / V`.** The correlated hop
`σ⁺_j σᶻ_{j+1} σ⁻_{j+2}`, which arises from the pair creations on two links with a common site,
moves a particle by two sites without the electric field. -/
theorem star_chargedVec_dotProduct_secondOrder :
    star chargedVec ⬝ᵥ secondOrder *ᵥ physVec = 1 := by
  sorry

end QuantumLink

end LGT

end
