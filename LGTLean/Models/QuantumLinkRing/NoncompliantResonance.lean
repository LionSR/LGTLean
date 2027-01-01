/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkRing.Defs
import LGTLean.Net.Leakage.ResonanceOrder

/-!
# The noncompliant sequence does not protect the gauge symmetry beyond times of order `V`

Van Damme, Lang, Hauke and Halimeh, arXiv:2104.07040v1, protect the gauge symmetry of a quantum link
model by `V Σ_j c_j G_j`. For compliant sequences `c_j` it is protected for times exponential in
`V`. For the noncompliant sequence `c_j = (-1)^{j+1}` they find numerically a violation of the order
`λ² / V²` for all times, state that no proof of a renormalized gauge theory up to exponential times
exists (`dynamics.tex`, Section `sec:lin`), and write that "gauge breakings to high order could
become resonant and thus spoil the gauge symmetry at fractionally large times" (Section
`sec:timescale`).

This file proves that they do, for the Hamiltonian `H₀` and the error `H₁` of the source, with link
spin `1/2`, on the ring with six sites:

* The protection is a uniform field, `Σ_j c_j G_j = -Σ_j q_j` (`LGT.QuantumLinkRing.protection_eq`),
  and every error term changes it by `± 2`. There is no resonance of first order.
* In second order the pair creations on two links with a common site do not commute, and their
  commutator `σ⁺_j σᶻ_{j+1} σ⁻_{j+2}` moves a particle by two sites without the electric field. It
  has the strength `λ² / V` and violates Gauss's law at two sites
  (`LGT.QuantumLinkRing.not_commute_effectiveOrder_one`).
* This process is resonant: there are a state `ψ` that satisfies Gauss's law and a state `φ` with
  the charges `q_3 = 1`, `q_5 = -1` that are eigenvectors of `H₀` with one energy, for all values of
  `J`, `a`, `μ` and `g`. In both, the assisted pair creation and annihilation interfere
  destructively.
* Hence the violation starting from `ψ` is at least a constant `c` at the time `s V / λ²`, where `c`
  and `s` depend on nothing (`LGT.QuantumLinkRing.exists_le_gaugeViolation`), and one of six product
  states that satisfy Gauss's law has this property too, for each `V` and `t`
  (`LGT.QuantumLinkRing.exists_config_le_gaugeViolation`). No bound that tends to zero holds up to
  times `T(V)` with `T(V) / V → ∞` (`LGT.QuantumLinkRing.not_protected`).

The theorem does not contradict the numerics of the source, which starts from one product state,
without particles and with alternating links. This state is not covered here.
`LGTLean.Models.QuantumLinkRing.NoncompliantProtection` shows that the power of `V` is optimal.

**Scope restriction (link spin 1/2):** the source has an arbitrary link spin `S`. See
`docs/paper-gaps/vlhh21_noncompliant_sequence.tex`.

## Main definitions

* `LGT.QuantumLinkRing.resonantState` — the initial state.
* `LGT.QuantumLinkRing.IsGaugeInvariant` — Gauss's law for a state.

## Main results

* `LGT.QuantumLinkRing.hamiltonian_mulVec_physVec`,
  `LGT.QuantumLinkRing.hamiltonian_mulVec_chargedVec`.
* `LGT.QuantumLinkRing.star_chargedVec_dotProduct_secondOrder`,
  `LGT.QuantumLinkRing.not_commute_effectiveOrder_one`.
* `LGT.QuantumLinkRing.exists_le_gaugeViolation`,
  `LGT.QuantumLinkRing.exists_config_le_gaugeViolation`, `LGT.QuantumLinkRing.not_protected`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLinkRing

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

private theorem hop_phys : ∀ p : Fin 6 × Fin 6,
    ((some (physConfig p.2)).bind (hopMove p.1)).isSome →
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
    obtain ⟨m, hm⟩ : ∃ m : Config 6 → ℤ, m = fun b ↦ ∑ j, (if b.2 j then 1 else -1 : ℤ) := ⟨_, rfl⟩
    have h3' : ∀ k, ((m (f k) : ℤ) : ℂ) = -2 := fun k ↦ by
      have h5 : m (f k) = -2 := (congrFun hm (f k)).trans (h3 k)
      exact (congrArg (Int.cast : ℤ → ℂ) h5).trans (by norm_num)
    have h4 : ∑ j : Fin 6, matterZ j = diagonal fun b : Config 6 ↦ (m b : ℂ) := by
      rw [hm]
      ext b b'
      rw [Matrix.sum_apply]
      by_cases h : b = b'
      · subst h
        simp [matterZ]
      · simp [matterZ, h]
    rw [h4]
    exact diagonal_mulVec_superpose h3'
  have e5 : hamiltonian 6 J a μ g =
      ((-J / (2 * a * spinNorm) : ℝ) : ℂ) • (∑ j : Fin 6, pairHop j + ∑ j : Fin 6, (pairHop j)ᴴ) +
        ((μ / 2 : ℝ) : ℂ) • ∑ j : Fin 6, matterZ j +
        ((3 / 4 * (g ^ 2 * a) : ℝ) : ℂ) • (1 : Matrix (Config 6) (Config 6) ℂ) := by
    have e6 : ∑ j : Fin 6, ((g ^ 2 * a / 2 : ℝ) : ℂ) • linkZ j ^ 2 =
        ((3 / 4 * (g ^ 2 * a) : ℝ) : ℂ) • (1 : Matrix (Config 6) (Config 6) ℂ) := by
      rw [sum_congr rfl fun j _ ↦ by rw [linkZ_sq j, smul_smul], sum_const, card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      exact congrArg (· • (1 : Matrix (Config 6) (Config 6) ℂ)) (by push_cast; ring)
    simp only [hamiltonian, hamiltonianTerm]
    rw [sum_add_distrib, sum_add_distrib, ← smul_sum, ← smul_sum, sum_add_distrib, e6]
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
  rw [gaussOp_eq, chargedVec, diagonal_mulVec_superpose (z := -1) fun k ↦ by
    rw [charge_chargedConfig]
    norm_num [show ((3 : Fin 6) : ℕ) = 3 from rfl]]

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
  simp only [errorRaise, raiseLocal]
  rw [sum_add_distrib, ← smul_sum]
  simp only [matterMove_mul_matterMove, linkMove]

private theorem errorLower_split :
    (errorRaise 6)ᴴ = ∑ j : Fin 6, moveMatrix (pairMove j false) +
      ((1 / spinNorm : ℝ) : ℂ) • ∑ j : Fin 6, moveMatrix (setLink j false) := by
  simp only [conjTranspose_errorRaise, conjTranspose_raiseLocal]
  rw [sum_add_distrib, ← smul_sum]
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

/-- **The resonant matrix element of second order**, `1` in units of `λ² / V`: the pair creations on
two links with a common site do not commute, and their commutator `σ⁺_j σᶻ_{j+1} σ⁻_{j+2}` moves a
particle by two sites and leaves the electric field as it is. -/
theorem star_chargedVec_dotProduct_secondOrder :
    star chargedVec ⬝ᵥ secondOrder *ᵥ physVec = 1 := by
  rw [secondOrder, levelPrimitive_errorTerm, ← mulVec_mulVec,
    star_dotProduct_mulVec_of_isHermitian (isHermitian_errorTerm 6), errorTerm_eq, sub_mulVec,
    smul_mulVec, smul_mulVec, errorLower_split, errorRaise_split, add_mulVec (_ + _) (_ + _),
    star_add, add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, star_split_dotProduct, star_split_dotProduct,
    star_split_dotProduct, star_split_dotProduct]
  simp
  ring

/-! ### The violation -/

/-- A vector satisfies Gauss's law, `G_j ψ = 0` for all `j`. -/
def IsGaugeInvariant {L : ℕ} [NeZero L] (ψ : Config L → ℂ) : Prop := ∀ j, gaussOp j *ᵥ ψ = 0

private theorem protection_mulVec {κ : Type*} [Fintype κ] {s : κ → ℤ} {f : κ → Config 6}
    (h : ∀ k, totalCharge (f k) = 0) :
    (diagonalReal fun b : Config 6 ↦ -(totalCharge b : ℝ)) *ᵥ superpose s (fun k ↦ some (f k)) =
      ((0 : ℝ) : ℂ) • superpose s fun k ↦ some (f k) :=
  diagonal_mulVec_superpose fun k ↦ by simp [h]

private theorem star_chargedVec_dotProduct_physVec : star chargedVec ⬝ᵥ physVec = 0 := by
  rw [chargedVec, physVec, star_superpose_dotProduct, Int.cast_eq_zero]
  decide +kernel

private theorem norm_sq_toLp (v : Config 6 → ℂ) {r : ℝ} (h : star v ⬝ᵥ v = r) :
    ‖toLp 2 v‖ ^ 2 = r := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

private theorem norm_chargedVec_sq : ‖toLp 2 chargedVec‖ ^ 2 = 3 := by
  refine norm_sq_toLp _ ?_
  rw [chargedVec, star_superpose_dotProduct]
  have h : (∑ k, ∑ l, if some (chargedConfig k) = some (chargedConfig l) ∧
      (some (chargedConfig k)).isSome then chargedSign k * chargedSign l else 0 : ℤ) = 3 := by
    decide +kernel
  rw [h]
  norm_num

private theorem norm_physVec_sq : ‖toLp 2 physVec‖ ^ 2 = 6 := by
  refine norm_sq_toLp _ ?_
  rw [physVec, star_superpose_dotProduct]
  have h : (∑ k, ∑ l, if some (physConfig k) = some (physConfig l) ∧
      (some (physConfig k)).isSome then physSign k * physSign l else 0 : ℤ) = 6 := by
    decide +kernel
  rw [h]
  norm_num

/-- **The first resonant order is the second order of perturbation theory.** The effective generator
of the order `V⁰` is `H₀`, and that of the order `V⁻¹` does not commute with the generator `G_3` of
Gauss's law. -/
theorem not_commute_effectiveOrder_one {J a μ g lam : ℝ} (hlam : lam ≠ 0) :
    effectiveOrder (fun b ↦ -(totalCharge b : ℝ))
        (hamiltonian 6 J a μ g + (lam : ℂ) • errorTerm 6) 0 = hamiltonian 6 J a μ g ∧
      ¬Commute (effectiveOrder (fun b ↦ -(totalCharge b : ℝ))
        (hamiltonian 6 J a μ g + (lam : ℂ) • errorTerm 6) 1) (gaussOp (3 : Fin 6)) := by
  set n : Config 6 → ℝ := fun b ↦ -(totalCharge b : ℝ) with hn
  set H₀ := hamiltonian 6 J a μ g
  have hcomm : Commute (diagonalReal n) H₀ := by
    have h := commute_protection_hamiltonian (L := 6) J a μ g
    rwa [protection_eq] at h
  have h0 : levelPrimitive n H₀ = 0 := by
    ext x y
    rw [levelPrimitive, of_apply]
    by_cases hxy : n x = n y
    · simp [hxy]
    · rw [commute_diagonalReal_iff.mp hcomm x y hxy, zero_div]
      rfl
  refine ⟨?_, fun hc ↦ ?_⟩
  · rw [effectiveOrder_zero, levelPart_add, levelPart_smul, levelPart_errorTerm, smul_zero,
      add_zero, levelPart_of_commute hcomm]
  have hD : effectiveOrder n (H₀ + (lam : ℂ) • errorTerm 6) 1 =
      ((lam ^ 2 : ℝ) : ℂ) • levelPart n secondOrder := by
    rw [effectiveOrder_one, levelPrimitive_add, h0, zero_add, levelPrimitive_smul, add_mul,
      levelPart_add, mul_smul_comm, levelPart_smul, levelPart_mul_left hcomm,
      levelPart_levelPrimitive, mul_zero, smul_zero, zero_add, smul_mul_smul_comm, levelPart_smul,
      secondOrder]
    push_cast
    rw [pow_two]
  -- the matrix element between the two gauge sectors
  have h1 : star chargedVec ⬝ᵥ levelPart n secondOrder *ᵥ physVec = 1 := by
    have h2 := star_dotProduct_commutator_mulVec (isHermitian_diagonalReal n)
      (protection_mulVec (s := physSign) fun k ↦ sum_eq_zero fun j _ ↦ charge_physConfig k j)
      (protection_mulVec (s := chargedSign) totalCharge_chargedConfig)
      (levelPrimitive n secondOrder)
    rw [diagonalReal_mul_levelPrimitive, sub_mulVec, dotProduct_sub, sub_eq_zero] at h2
    exact h2.trans star_chargedVec_dotProduct_secondOrder
  have h2 : star chargedVec ⬝ᵥ (gaussOp (3 : Fin 6) *
      effectiveOrder n (H₀ + (lam : ℂ) • errorTerm 6) 1) *ᵥ physVec = 0 := by
    rw [← hc.eq, ← mulVec_mulVec, gaussOp_mulVec_physVec, mulVec_zero, dotProduct_zero]
  rw [← mulVec_mulVec, star_dotProduct_mulVec_of_isHermitian (isHermitian_gaussOp 3),
    gaussOp_mulVec_chargedVec, star_smul, smul_dotProduct, hD, smul_mulVec, dotProduct_smul, h1]
    at h2
  simp [hlam] at h2

/-- **The transition into the other gauge sector.** There is an absolute constant `s > 0` such that
for all parameters with `λ ≠ 0`, for all large `V` and all times between `s V / (2 λ²)` and
`s V / λ²`, the amplitude `⟨φ, e^{-itH} ψ⟩` is at least `s / 8`. -/
theorem exists_le_norm_amplitude : ∃ s : ℝ, 0 < s ∧ ∀ J a μ g lam : ℝ, lam ≠ 0 →
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      ∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
        s / 8 ≤ ‖star chargedVec ⬝ᵥ
          exp ((-t) • (Complex.I • faultyHamiltonian 6 J a μ g lam V)) *ᵥ physVec‖ := by
  set K := ‖toLp 2 (secondOrder *ᵥ chargedVec)‖ * ‖toLp 2 (secondOrder *ᵥ physVec)‖ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 / (2 * (K + 1)), by positivity, fun J a μ g lam hlam ↦ ?_⟩
  set s := 1 / (2 * (K + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsK : s * K ≤ 1 / 2 := by
    rw [hs, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hl2 : 0 < lam ^ 2 := by positivity
  have hE : ((lam : ℂ) • errorTerm 6).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_errorTerm 6).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hcomm := commute_protection_hamiltonian (L := 6) J a μ g
  rw [protection_eq] at hcomm
  obtain ⟨C, hC, h⟩ := exists_le_norm_transition (isHermitian_hamiltonian J a μ g) hcomm hE
    (by rw [levelPart_smul, levelPart_errorTerm, smul_zero]) (hamiltonian_mulVec_physVec J a μ g)
    (hamiltonian_mulVec_chargedVec J a μ g)
    (protection_mulVec fun k ↦ sum_eq_zero fun j _ ↦ charge_physConfig k j)
    (protection_mulVec totalCharge_chargedConfig) star_chargedVec_dotProduct_physVec
  have hW : ((lam : ℂ) • errorTerm 6) * levelPrimitive (fun b ↦ -(totalCharge b : ℝ))
      ((lam : ℂ) • errorTerm 6) = ((lam ^ 2 : ℝ) : ℂ) • secondOrder := by
    rw [levelPrimitive_smul, smul_mul_smul_comm, secondOrder]
    push_cast
    rw [pow_two]
  rw [hW] at h
  simp only [smul_mulVec, dotProduct_smul, star_chargedVec_dotProduct_secondOrder, toLp_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hl2.le, smul_eq_mul, mul_one] at h
  refine ⟨max 1 (8 * C * (1 + s / lam ^ 2) / s), le_max_left _ _, fun V hV t ht ↦ ?_⟩
  have hV1 : 1 ≤ V := (le_max_left _ _).trans hV
  have hV0 : 0 < V := one_pos.trans_le hV1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have h1 := h V hV1 t
  rw [abs_of_nonneg ht0] at h1
  set x := t / V * lam ^ 2 with hx
  have hx1 : s / 2 ≤ x := by
    have h2 := ht.1
    rw [hx, div_mul_eq_mul_div, le_div_iff₀ hV0]
    rw [div_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have hx2 : x ≤ s := by
    have h2 := ht.2
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hV0]
    rwa [le_div_iff₀ hl2] at h2
  have h3 : C * (1 / V + t / V ^ 2) ≤ s / 8 := by
    have h4 : 1 / V + t / V ^ 2 = (1 + x / lam ^ 2) / V := by
      rw [hx]
      field_simp
    have h5 : 8 * C * (1 + s / lam ^ 2) / s ≤ V := (le_max_right _ _).trans hV
    rw [div_le_iff₀ hs0] at h5
    rw [h4, mul_div_assoc', div_le_iff₀ hV0]
    have h6 : C * (1 + x / lam ^ 2) ≤ C * (1 + s / lam ^ 2) := by gcongr
    linarith
  have h7 : (t / V) ^ 2 * (lam ^ 2 * ‖toLp 2 (secondOrder *ᵥ chargedVec)‖ *
      (lam ^ 2 * ‖toLp 2 (secondOrder *ᵥ physVec)‖)) = x * (x * K) := by
    rw [hx, hK]
    ring
  rw [h7] at h1
  have h8 : x * (x * K) ≤ x * (1 / 2) := by
    have : x * K ≤ s * K := by gcongr
    exact mul_le_mul_of_nonneg_left (this.trans hsK) (by linarith)
  have h9 : hamiltonian 6 J a μ g + (lam : ℂ) • errorTerm 6 +
      V • diagonalReal (fun b : Config 6 ↦ -(totalCharge b : ℝ)) =
        faultyHamiltonian 6 J a μ g lam V := by
    rw [faultyHamiltonian, protection_eq]
  rw [h9] at h1
  linarith

private theorem le_of_amplitude (J a μ g lam V t : ℝ) (ψ : Config 6 → ℂ) :
    ‖star chargedVec ⬝ᵥ exp ((-t) • (Complex.I • faultyHamiltonian 6 J a μ g lam V)) *ᵥ ψ‖ ^ 2 ≤
      18 * gaugeViolation (faultyHamiltonian 6 J a μ g lam V) ψ t := by
  have h := le_gaugeViolation (isHermitian_faultyHamiltonian J a μ g lam V) ψ
    gaussOp_mulVec_chargedVec t
  rw [norm_chargedVec_sq, norm_neg, norm_one, one_pow, one_mul] at h
  push_cast at h
  linarith

/-- The normalized gauge-invariant initial state. -/
def resonantState : Config 6 → ℂ := ((1 / √6 : ℝ) : ℂ) • physVec

theorem isGaugeInvariant_resonantState : IsGaugeInvariant resonantState := fun j ↦ by
  rw [resonantState, mulVec_smul, gaussOp_mulVec_physVec, smul_zero]

theorem norm_resonantState : ‖toLp 2 resonantState‖ = 1 := by
  have h : ‖toLp 2 physVec‖ = √6 := by
    rw [← norm_physVec_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [resonantState, toLp_smul, norm_smul, h, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (by positivity)]

/-- **The noncompliant sequence protects the gauge symmetry of the quantum link model at most for
times of order `V / λ²`.** Let `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j` be the faulty gauge theory of
arXiv:2104.07040v1 with its own Hamiltonian `H₀` and its own local error `H₁`, for link spin `1/2`
on the ring with six sites. There are absolute constants `s, c > 0` such that for all values of `J`,
`a`, `μ`, `g` and all `λ ≠ 0` there is a `V₀` such that for all `V ≥ V₀` the state
`resonantState`, which is normalized, satisfies Gauss's law and does not depend on any parameter,
has a gauge violation of at least `c` at all times between `s V / (2 λ²)` and `s V / λ²`, and the
mean violation `ε(t)` of `eq:violation` is at least `c / 2` at `t = s V / λ²`.

The source leaves the lifetime of the gauge symmetry open (Section `sec:lin` and the summary,
Section `sec:timescale`). -/
theorem exists_le_gaugeViolation : ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ ∀ J a μ g lam : ℝ, lam ≠ 0 →
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      (∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
        c ≤ gaugeViolation (faultyHamiltonian 6 J a μ g lam V) resonantState t) ∧
      c / 2 ≤ meanGaugeViolation (faultyHamiltonian 6 J a μ g lam V) resonantState
        (s * V / lam ^ 2) := by
  obtain ⟨s, hs, h⟩ := exists_le_norm_amplitude
  refine ⟨s, (s / 8) ^ 2 / 108, hs, by positivity, fun J a μ g lam hlam ↦ ?_⟩
  obtain ⟨V₀, hV₀, h1⟩ := h J a μ g lam hlam
  refine ⟨V₀, hV₀, fun V hV ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
  have h2 : ∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
      (s / 8) ^ 2 / 108 ≤ gaugeViolation (faultyHamiltonian 6 J a μ g lam V) resonantState t :=
    fun t ht ↦ by
    have h3 := le_of_amplitude J a μ g lam V t resonantState
    rw [resonantState, mulVec_smul, dotProduct_smul, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h3
    have h4 := pow_le_pow_left₀ (by positivity) (h1 V hV t ht) 2
    rw [resonantState]
    linarith
  exact ⟨h2, half_le_mean (continuous_gaugeViolation _)
    (gaugeViolation_nonneg (isHermitian_faultyHamiltonian J a μ g lam V) _) (by positivity) h2⟩

/-- **The violation starts from product states too.** With absolute constants `s, c > 0`, for all
parameters with `λ ≠ 0`, all `V ≥ V₀` and all times between `s V / (2 λ²)` and `s V / λ²`, one of
the six configurations `physConfig i`, which satisfy Gauss's law, has a gauge violation of at least
`c`. -/
theorem exists_config_le_gaugeViolation : ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ ∀ J a μ g lam : ℝ, lam ≠ 0 →
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
      ∃ i, c ≤
        gaugeViolation (faultyHamiltonian 6 J a μ g lam V) (ket (some (physConfig i))) t := by
  obtain ⟨s, hs, h⟩ := exists_le_norm_amplitude
  refine ⟨s, (s / 48) ^ 2 / 18, hs, by positivity, fun J a μ g lam hlam ↦ ?_⟩
  obtain ⟨V₀, hV₀, h1⟩ := h J a μ g lam hlam
  refine ⟨V₀, hV₀, fun V hV t ht ↦ ?_⟩
  set U := exp ((-t) • (Complex.I • faultyHamiltonian 6 J a μ g lam V)) with hU
  obtain ⟨i, hi⟩ : ∃ i, s / 48 ≤ ‖star chargedVec ⬝ᵥ U *ᵥ ket (some (physConfig i))‖ := by
    by_contra! hlt
    have h2 := h1 V hV t ht
    have h3 : star chargedVec ⬝ᵥ U *ᵥ physVec =
        ∑ i, (physSign i : ℂ) * (star chargedVec ⬝ᵥ U *ᵥ ket (some (physConfig i))) := by
      rw [physVec, superpose, mulVec_sum, dotProduct_sum]
      exact sum_congr rfl fun i _ ↦ by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h4 : ∀ i, ‖(physSign i : ℂ)‖ = 1 := by
      intro i
      fin_cases i <;> simp [physSign]
    rw [← hU, h3] at h2
    have h5 : ‖∑ i, (physSign i : ℂ) * (star chargedVec ⬝ᵥ U *ᵥ ket (some (physConfig i)))‖ <
        ∑ _i : Fin 6, s / 48 := by
      refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ ?_)
      rw [norm_mul, h4, one_mul]
      exact hlt i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    push_cast at h5
    linarith
  refine ⟨i, ?_⟩
  have h2 := le_of_amplitude J a μ g lam V t (ket (some (physConfig i)))
  have h3 := pow_le_pow_left₀ (by positivity) hi 2
  linarith

/-- The configurations of the last theorem satisfy Gauss's law. -/
theorem isGaugeInvariant_physConfig (i : Fin 6) : IsGaugeInvariant (ket (some (physConfig i))) :=
  fun j ↦ by
  have h := diagonal_mulVec_superpose (d := fun b : Config 6 ↦ ((-1) ^ (j : ℕ) * charge j b : ℂ))
    (a := fun _ : Unit ↦ 1) (f := fun _ ↦ physConfig i) (z := 0) fun _ ↦ by
      rw [charge_physConfig, Int.cast_zero, mul_zero]
  simpa [superpose, gaussOp_eq] using h

/-- **There is no bound for longer times.** If `T(V) / V → ∞`, for example `T(V) = e^{κ V}`, then no
function `δ(V) → 0` bounds the gauge violation, or its mean over the time, for the times up to
`T(V)`. -/
theorem not_protected {J a μ g lam : ℝ} (hlam : lam ≠ 0) {T δ : ℝ → ℝ}
    (hT : Filter.Tendsto (fun V ↦ T V / V) Filter.atTop Filter.atTop)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    (¬∀ᶠ V in Filter.atTop, ∀ t ∈ Set.Icc 0 (T V),
      gaugeViolation (faultyHamiltonian 6 J a μ g lam V) resonantState t ≤ δ V) ∧
    ¬∀ᶠ V in Filter.atTop, ∀ t ∈ Set.Icc 0 (T V),
      meanGaugeViolation (faultyHamiltonian 6 J a μ g lam V) resonantState t ≤ δ V := by
  obtain ⟨s, c, hs, hc, h⟩ := exists_le_gaugeViolation
  obtain ⟨V₀, hV₀, h1⟩ := h J a μ g lam hlam
  have h2 : ∀ᶠ V in Filter.atTop, V₀ ≤ V ∧ s / lam ^ 2 ≤ T V / V ∧ δ V < c / 2 :=
    (Filter.eventually_ge_atTop V₀).and ((hT.eventually_ge_atTop _).and
      (hδ.eventually_lt_const (half_pos hc)))
  have h3 : ∀ V, V₀ ≤ V → s / lam ^ 2 ≤ T V / V → s * V / lam ^ 2 ∈ Set.Icc 0 (T V) :=
    fun V hV hV' ↦ by
    have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
    refine ⟨by positivity, ?_⟩
    rw [le_div_iff₀ hV0] at hV'
    calc _ = s / lam ^ 2 * V := by ring
      _ ≤ _ := hV'
  constructor
  · intro h4
    obtain ⟨V, ⟨hV, hV', hV''⟩, h5⟩ := (h2.and h4).exists
    have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
    have h6 : 0 < s * V / lam ^ 2 := by positivity
    linarith [h5 _ (h3 V hV hV'), (h1 V hV).1 _ ⟨by linarith, le_rfl⟩]
  · intro h4
    obtain ⟨V, ⟨hV, hV', hV''⟩, h5⟩ := (h2.and h4).exists
    linarith [h5 _ (h3 V hV hV'), (h1 V hV).2]

end QuantumLinkRing

end LGT

end
