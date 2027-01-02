/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingSimonLieb
import LGTLean.Net.SignedIsing
import Mathlib.Algebra.CharP.Two
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Sums over spins as sums over chains modulo two

Spins `σ_v = ±1` with the weight `Π_e (1 + t_e σ_{S_e})` for any finite sets `S_e`. A chain is a
function `f` from the couplings to `ℤ/2`, with the weight `Π_{f_e = 1} t_e` and the boundary
`∂f = Σ_e f_e 1_{S_e}`.

* `Σ_σ χ_α(σ) Π_e (1 + t_e σ_{S_e}) = 2^{|V|} Σ_{∂f = α} Π_{f_e = 1} t_e`
  (`LGT.Ising.sum_chi_mul_coupledWeight`), `χ_α` the product of the spins with `α_v = 1`.
* Reversed signs lower the partition function (`LGT.Ising.sum_signed_coupledWeight_le`).
* The weight of one element of a chain is a coupling of the dual spins, with the coupling
  `(1 - t)/(1 + t)` (`LGT.Ising.chainWeight_eq`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The indicator function of a set modulo two. -/
def indicatorTwo (A : Finset V) (v : V) : ZMod 2 := if v ∈ A then 1 else 0

omit [Fintype V] in
theorem indicatorTwo_symmDiff (A B : Finset V) :
    indicatorTwo (symmDiff A B) = indicatorTwo A + indicatorTwo B := by
  funext v
  simp only [indicatorTwo, Pi.add_apply, mem_symmDiff]
  by_cases h : v ∈ A <;> by_cases h' : v ∈ B <;> simp [h, h', CharTwo.add_self_eq_zero]

omit [Fintype V] in
theorem indicatorTwo_singleton (v : V) : indicatorTwo {v} = Pi.single v 1 := by
  funext w
  simp only [indicatorTwo, mem_singleton, Pi.single_apply]

theorem chi_indicatorTwo (A : Finset V) (σ : V → ℤˣ) : chi (indicatorTwo A) σ = spin A σ := by
  rw [chi, spin, ← prod_filter_mul_prod_filter_not univ fun v ↦ v ∈ A]
  rw [prod_congr rfl (g := fun v ↦ ((σ v : ℤ) : ℝ)) fun v hv ↦ by
      simp [indicatorTwo, (mem_filter.1 hv).2],
    prod_eq_one (s := univ.filter fun v ↦ ¬ v ∈ A) fun v hv ↦ by
      simp [indicatorTwo, (mem_filter.1 hv).2], mul_one]
  exact prod_congr (by ext v; simp) fun _ _ ↦ rfl

/-- The weight of a chain in one coupling. -/
def chainWeight (t : ℝ) (a : ZMod 2) : ℝ := if a = 0 then 1 else t

theorem chainWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (a : ZMod 2) : 0 ≤ chainWeight t a := by
  unfold chainWeight
  split_ifs
  exacts [zero_le_one, ht]

/-- The sign `(-1)^a`. -/
def signTwo (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1

theorem signTwo_add (a b : ZMod 2) : signTwo (a + b) = signTwo a * signTwo b := by
  revert a b
  decide

theorem signTwo_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signTwo (∑ i ∈ s, f i) = ∏ i ∈ s, signTwo (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, signTwo_add, ih]

/-- **The dual coupling.** -/
theorem chainWeight_eq {t : ℝ} (ht : 0 ≤ t) (a : ZMod 2) :
    chainWeight t a = (1 + t) / 2 * (1 + (1 - t) / (1 + t) * sgnR (signTwo a)) := by
  have h : 1 + t ≠ 0 := by positivity
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl
  · simp only [chainWeight, signTwo, sgnR, ite_true, Units.val_one, Int.cast_one]
    field_simp
    ring
  · simp only [chainWeight, signTwo, sgnR, one_ne_zero, ite_false, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]
    field_simp
    ring

/-- The boundary of a chain. -/
def chainBoundary (S : E → Finset V) (f : E → ZMod 2) : V → ZMod 2 :=
  ∑ e, f e • indicatorTwo (S e)

/-- The sum over the chains with a given boundary. -/
def chainSum (S : E → Finset V) (t : E → ℝ) (α : V → ZMod 2) : ℝ :=
  ∑ f with chainBoundary S f = α, ∏ e, chainWeight (t e) (f e)

variable (S : E → Finset V) (t : E → ℝ)

omit [Fintype E] [DecidableEq E] in
theorem chi_sum_smul (s : Finset E) (f : E → ZMod 2) (σ : V → ℤˣ) :
    chi (∑ e ∈ s, f e • indicatorTwo (S e)) σ =
      ∏ e ∈ s, if f e = 0 then 1 else spin (S e) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert e s he ih =>
    rw [sum_insert he, prod_insert he, chi_add, ih]
    congr 1
    rcases Hypercube.zmod_two_eq_zero_or_one (f e) with h | h
    · simp [h, chi]
    · rw [h, one_smul, chi_indicatorTwo, ite_eq_right one_ne_zero]

/-- **The expansion in chains.** -/
theorem sum_chi_mul_coupledWeight (α : V → ZMod 2) :
    ∑ σ, chi α σ * coupledWeight S t σ = Fintype.card (V → ℤˣ) * chainSum S t α := by
  have h1 : ∀ σ, chi α σ * coupledWeight S t σ =
      ∑ f : E → ZMod 2, (∏ e, chainWeight (t e) (f e)) * chi (α + chainBoundary S f) σ :=
    fun σ ↦ by
      have h2 : ∀ e, 1 + t e * spin (S e) σ =
          ∑ a : ZMod 2, chainWeight (t e) a * if a = 0 then 1 else spin (S e) σ := fun e ↦ by
        have h3 : (univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [h3, sum_pair (by decide)]
        simp [chainWeight]
      rw [coupledWeight, prod_congr rfl fun e _ ↦ h2 e, prod_univ_sum, Fintype.piFinset_univ,
        mul_sum]
      refine sum_congr rfl fun f _ ↦ ?_
      rw [prod_mul_distrib, chi_add, chainBoundary, chi_sum_smul]
      ring
  simp only [h1]
  rw [sum_comm]
  simp only [← mul_sum, sum_chi]
  have h2 : ∀ f, α + chainBoundary S f = 0 ↔ chainBoundary S f = α := fun f ↦ by
    have h0 : ∀ β : V → ZMod 2, β + β = 0 := fun β ↦ funext fun v ↦ CharTwo.add_self_eq_zero _
    constructor
    · intro h
      calc _ = (α + α) + chainBoundary S f := by rw [h0, zero_add]
        _ = α := by rw [add_assoc, h, add_zero]
    · rintro h
      rw [h, h0]
  simp only [h2, mul_ite, mul_zero]
  rw [← sum_filter, chainSum, mul_sum]
  exact sum_congr rfl fun f _ ↦ mul_comm _ _

theorem sum_coupledWeight_eq_chainSum :
    ∑ σ, coupledWeight S t σ = Fintype.card (V → ℤˣ) * chainSum S t 0 := by
  rw [← sum_chi_mul_coupledWeight]
  exact sum_congr rfl fun σ _ ↦ by simp [chi]

variable {S t}

/-- **Reversed signs lower the partition function.** -/
theorem sum_signed_coupledWeight_le (ht : ∀ e, 0 ≤ t e) (J : E → ℤˣ) :
    ∑ σ, coupledWeight S (fun e ↦ sgnR (J e) * t e) σ ≤ ∑ σ, coupledWeight S t σ := by
  rw [sum_coupledWeight_eq_chainSum, sum_coupledWeight_eq_chainSum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun f _ ↦ ?_) (Nat.cast_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  refine prod_le_prod₀ (fun e _ ↦ abs_nonneg _) fun e _ ↦ ?_
  unfold chainWeight
  split_ifs
  · rw [abs_one]
  · change |sgnR (J e) * t e| ≤ t e
    rcases sgnR_eq (J e) with h | h <;> rw [h] <;> simp [abs_of_nonneg (ht e)]

end LGT.Ising

end
