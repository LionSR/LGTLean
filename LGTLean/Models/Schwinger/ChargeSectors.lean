/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaussLaw
import LGTLean.Models.Schwinger.Source
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The lowest energies of the charge sectors of the lattice Schwinger model

arXiv:2409.13510 studies the lattice Schwinger model on an open chain of `N` sites, with
Hamiltonian (`main.tex`, lines 124–132, at `θ = 0`)

`J Σ_{j ≤ N-2} L_j² + (w/2) Σ_j (X_j X_{j+1} + Y_j Y_{j+1}) + (m/2) Σ_j (-1)^j Z_j`,
`L_j = ½ Σ_{i ≤ j} (Z_i + (-1)^i)`, `J = g² a / 2`, `w = 1 / (2 a)`,

and the charge `Q = ½ Σ_j Z_j`. For even `N = L + 1` this is the effective Hamiltonian
`LGT.Schwinger.effectiveHamiltonian` with the background charges and mass coefficients of
`LGT.Schwinger.bccjBackground` and `LGT.Schwinger.bccjMass`: `L_j` is the flux
(`LGT.Schwinger.flux_bccjBackground`), `½ (X_j X_{j+1} + Y_j Y_{j+1})` exchanges the occupations
of two neighbouring sites when they differ, and `½ Σ_j (-1)^j Z_j = Σ_j (-1)^j N_j` because
`Σ_j (-1)^j = 0`.

Let `E^{(q)}` be the lowest energy of the sector of charge `q`. The source conjectures (lines
375–379) that at `μ = θ = 0`

`E^{(q)} < E^{(q+1)}` for `q ≥ 0` and `E^{(q)} < E^{(q-1)}` for `q ≤ 0`.

This file refutes `E^{(0)} < E^{(-1)}` for some negative masses, on two sites with an exact
criterion and on every even number of sites at strong coupling. The last site has no link to its
right, so a charge there has no electric energy. The refutation on ten sites at the lattice
spacing of the source is in `LGTLean/Models/Schwinger/ChargeSectorsTenSites.lean`. The half
`q ≥ 0` of the conjecture is proved for every mass in
`LGTLean/Models/Schwinger/ChargeSectorOrdering.lean`.

## Main definitions

* `LGT.Schwinger.staggeredHamiltonian` — the Hamiltonian above.
* `LGT.Schwinger.chargeEnergy` — the lowest energy of a charge sector, the infimum of the
  Rayleigh quotient.

## Main results

* `LGT.Schwinger.le_chargeEnergy`, `LGT.Schwinger.chargeEnergy_le` — bounds from a positive
  vector.
* `LGT.Schwinger.chargeEnergy_zero_lt_neg_one_iff` — on two sites with `w > 0`, the inequality
  `E^{(0)} < E^{(-1)}` holds if and only if `m² + J m + w² > 0`.
* `LGT.Schwinger.chargeEnergy_neg_one_lt_zero` — on `N` sites, `N` even, `E^{(-1)} < E^{(0)}`
  if `w (N - 1) < -m ≤ J / 2`.
-/

noncomputable section

namespace LGT

namespace Schwinger

open HardCoreBoson FluxMatter

variable {L : ℕ}

/-- The Hamiltonian of arXiv:2409.13510, lines 124–132, at `θ = 0`, on `L + 1` sites, `L` odd. -/
def staggeredHamiltonian (L : ℕ) (J w m : ℝ) : Module.End ℝ ((Fin (L + 1) → Bool) →₀ ℝ) :=
  effectiveHamiltonian (1 : ℤ) (bccjBackground 0) w (fun l ↦ J * (l : ℝ) ^ 2) (bccjMass m)

/-- The charge `Q` of a configuration; for an even number of sites it is `½ Σ_j Z_j`. -/
def totalCharge (s : Fin (L + 1) → Bool) : ℤ :=
  ∑ k, charge (bccjBackground 0) s k

/-- **The lowest energy `E^{(q)}` of the sector of charge `q`**: the infimum of `⟨ψ, H ψ⟩` over
the normalized real states of charge `q`. The matrix of `H` is real and symmetric, so this is its
lowest eigenvalue in the sector. -/
def chargeEnergy (L : ℕ) (J w m : ℝ) (q : ℤ) : ℝ :=
  sInf {E | ∃ ψ : (Fin (L + 1) → Bool) →₀ ℝ, (∀ s, totalCharge s ≠ q → ψ s = 0) ∧
    ∑ s, ψ s ^ 2 = 1 ∧ E = ∑ s, ψ s * staggeredHamiltonian L J w m ψ s}

/-- The electric and mass energy of a configuration. -/
def diagEnergy (J m : ℝ) (s : Fin (L + 1) → Bool) : ℝ :=
  ∑ e, J * (flux (bccjBackground 0) s e : ℝ) ^ 2 + ∑ v, bccjMass m v * if s v then 1 else 0

/-- Exchange of the occupations at the two ends of the link `e`. -/
def exchange (e : Fin L) (s : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  s ∘ Equiv.swap (Fin.castSucc e) (Fin.succ e)

/-- The sum over the links whose ends have different occupations of the value of `φ` at the
configuration with the two occupations exchanged. -/
def hopSum (φ : (Fin (L + 1) → Bool) → ℝ) (s : Fin (L + 1) → Bool) : ℝ :=
  ∑ e, if s (Fin.castSucc e) ≠ s (Fin.succ e) then φ (exchange e s) else 0

theorem exchange_castSucc (e : Fin L) (s : Fin (L + 1) → Bool) :
    exchange e s (Fin.castSucc e) = s (Fin.succ e) := by
  simp [exchange]

theorem exchange_succ (e : Fin L) (s : Fin (L + 1) → Bool) :
    exchange e s (Fin.succ e) = s (Fin.castSucc e) := by
  simp [exchange]

theorem exchange_exchange (e : Fin L) (s : Fin (L + 1) → Bool) :
    exchange e (exchange e s) = s := by
  funext v
  simp [exchange]

theorem hopCfg_eq_iff {x y : Fin (L + 1)} (hxy : x ≠ y) (s t : Fin (L + 1) → Bool)
    (hy : t y = true) (hx : t x = false) :
    hopCfg x y t = s ↔ s x = true ∧ s y = false ∧ t = s ∘ Equiv.swap x y := by
  constructor
  · rintro rfl
    refine ⟨by simp [hopCfg], by simp [hopCfg, hxy.symm], ?_⟩
    funext v
    by_cases h1 : v = x
    · subst h1; simp [hopCfg, hxy.symm, hx]
    · by_cases h2 : v = y
      · subst h2; simp [hopCfg, hy]
      · simp [hopCfg, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  · rintro ⟨h1, h2, h3⟩
    funext v
    by_cases h : v = x
    · subst h; simp [hopCfg, h1]
    · by_cases h' : v = y
      · subst h'; simp [hopCfg, h, h2]
      · simp [hopCfg, h3, h, h', Equiv.swap_apply_of_ne_of_ne h h']

theorem hopEff_apply {x y : Fin (L + 1)} (hxy : x ≠ y) (ψ : (Fin (L + 1) → Bool) →₀ ℝ)
    (s : Fin (L + 1) → Bool) :
    hopEff ℝ x y ψ s = if s x = true ∧ s y = false then ψ (s ∘ Equiv.swap x y) else 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single t a =>
    rw [hopEff, Module.End.mul_apply, diagEnd_single, shiftEnd_single, Finsupp.single_apply,
      Finsupp.single_apply]
    rcases hy : t y with _ | _
    · simp only [hopAmp, hy, Bool.false_eq_true, ite_false, zero_mul, ite_self]
      split_ifs with h1 h2
      · rw [← h2] at hy
        simp [h1.1] at hy
      · rfl
      · rfl
    · rcases hx : t x with _ | _
      · have h := hopCfg_eq_iff hxy s t hy hx
        simp only [hopAmp, hy, hx, Bool.false_eq_true, ite_false, ite_true, one_mul]
        by_cases h1 : hopCfg x y t = s
        · obtain ⟨a1, a2, a3⟩ := h.mp h1
          rw [ite_eq_left h1.symm, ite_eq_left ⟨a1, a2⟩, ite_eq_left a3.symm]
        · rw [ite_eq_right (Ne.symm h1)]
          split_ifs with h2 h3
          · exact absurd (h.mpr ⟨h2.1, h2.2, h3.symm⟩) h1
          · rfl
          · rfl
      · simp only [hopAmp, hy, hx, ite_true, mul_zero, zero_mul, ite_self]
        split_ifs with h1 h2
        · rw [← h2] at hx
          simp [h1.2] at hx
        · rfl
        · rfl

/-- The Hamiltonian in the basis of configurations. -/
theorem staggeredHamiltonian_apply (J w m : ℝ) (ψ : (Fin (L + 1) → Bool) →₀ ℝ)
    (s : Fin (L + 1) → Bool) :
    staggeredHamiltonian L J w m ψ s = diagEnergy J m s * ψ s + w * hopSum ψ s := by
  have hflux : ∀ e, fluxIn (1 : ℤ) (bccjBackground 0) s e = flux (bccjBackground 0) s e := by
    intro e
    simp [fluxIn]
  simp only [staggeredHamiltonian, effectiveHamiltonian, LinearMap.add_apply, Finsupp.add_apply,
    diagEnd_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, hflux, diagEnergy, hopSum]
  rw [← add_assoc, ← add_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : Fin.castSucc e ≠ Fin.succ e := Fin.castSucc_lt_succ.ne
  rw [hopEff_apply hne, hopEff_apply hne.symm, Equiv.swap_comm (Fin.succ e)]
  simp only [exchange]
  rcases s (Fin.castSucc e) with _ | _ <;> rcases s (Fin.succ e) with _ | _ <;> simp

/-! ### Bounds from a positive vector -/

/-- Reindexing of a sum over configurations and links by the exchange. -/
theorem sum_exchange (e : Fin L) (g : (Fin (L + 1) → Bool) → ℝ) :
    ∑ s, (if s (Fin.castSucc e) ≠ s (Fin.succ e) then g (exchange e s) else 0) =
      ∑ s, if s (Fin.castSucc e) ≠ s (Fin.succ e) then g s else 0 := by
  have h : Function.Involutive (exchange e) := exchange_exchange e
  rw [← Equiv.sum_comp h.toPerm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Function.Involutive.coe_toPerm, exchange_castSucc, exchange_succ, exchange_exchange,
    ne_comm]

/-- The charge is unchanged by an exchange. -/
theorem totalCharge_exchange (e : Fin L) (s : Fin (L + 1) → Bool) :
    totalCharge (exchange e s) = totalCharge s := by
  simp only [totalCharge, charge, chargeOf, Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.swap (Fin.castSucc e) (Fin.succ e))
    (fun k ↦ if s k = true then (1 : ℤ) else 0)

/-- **Lower bound.** If `v` is positive on the sector of charge `q` and
`D(s) v(s) - |w| Σ_{s'} v(s') ≥ λ v(s)` there, the sum over the configurations `s'` reached from
`s` by one hop, then `λ ≤ E^{(q)}`. -/
theorem le_chargeEnergy {J w m l : ℝ} {q : ℤ} (v : (Fin (L + 1) → Bool) → ℝ)
    (hq : ∃ s : Fin (L + 1) → Bool, totalCharge s = q)
    (hv : ∀ s, totalCharge s = q → 0 < v s)
    (h : ∀ s, totalCharge s = q → l * v s ≤ diagEnergy J m s * v s - |w| * hopSum v s) :
    l ≤ chargeEnergy L J w m q := by
  obtain ⟨s₀, hs₀⟩ := hq
  refine le_csInf ⟨_, Finsupp.single s₀ 1, ?_, ?_, rfl⟩ ?_
  · intro s hs
    rw [Finsupp.single_apply, ite_eq_right]
    rintro rfl
    exact hs hs₀
  · simp [Finsupp.single_apply]
  rintro E ⟨ψ, hψ, hn, rfl⟩
  -- the elementary inequality on each link
  have key : ∀ s, ∀ e : Fin L, s (Fin.castSucc e) ≠ s (Fin.succ e) →
      -(|w| * (ψ s ^ 2 * (v (exchange e s) / v s) +
        ψ (exchange e s) ^ 2 * (v s / v (exchange e s))) / 2) ≤
        w * (ψ s * ψ (exchange e s)) := by
    intro s e _
    by_cases hs : totalCharge s = q
    · have h1 := hv s hs
      have h2 := hv (exchange e s) (by rw [totalCharge_exchange, hs])
      have h3 : 2 * |ψ s * ψ (exchange e s)| ≤ ψ s ^ 2 * (v (exchange e s) / v s) +
          ψ (exchange e s) ^ 2 * (v s / v (exchange e s)) := by
        have h4 : ψ s ^ 2 * (v (exchange e s) / v s) +
            ψ (exchange e s) ^ 2 * (v s / v (exchange e s)) - 2 * |ψ s * ψ (exchange e s)| =
            (|ψ s| * v (exchange e s) - |ψ (exchange e s)| * v s) ^ 2 /
              (v s * v (exchange e s)) := by
          rw [abs_mul, ← sq_abs (ψ s), ← sq_abs (ψ (exchange e s))]
          field_simp
          ring
        have h5 : 0 ≤ (|ψ s| * v (exchange e s) - |ψ (exchange e s)| * v s) ^ 2 /
              (v s * v (exchange e s)) := by positivity
        linarith
      have h6 : -(|w| * |ψ s * ψ (exchange e s)|) ≤ w * (ψ s * ψ (exchange e s)) := by
        rw [← abs_mul]
        exact neg_abs_le _
      nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg w)]
    · rw [hψ s hs, hψ (exchange e s) (by rwa [totalCharge_exchange])]
      simp
  have hhop : -(|w| * ∑ s, ψ s ^ 2 / v s * hopSum v s) ≤ ∑ s, ψ s * (w * hopSum ψ s) := by
    have e1 : ∑ s, ψ s * (w * hopSum ψ s) = ∑ e : Fin L, ∑ s : Fin (L + 1) → Bool,
        if s (Fin.castSucc e) ≠ s (Fin.succ e) then w * (ψ s * ψ (exchange e s)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hopSum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs
      · ring
      · simp
    have e2 : |w| * ∑ s, ψ s ^ 2 / v s * hopSum v s =
        ∑ e : Fin L, ∑ s : Fin (L + 1) → Bool, if s (Fin.castSucc e) ≠ s (Fin.succ e) then
          |w| * (ψ s ^ 2 * (v (exchange e s) / v s)) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hopSum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs
      · ring
      · simp
    rw [e1, e2, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have e3 := sum_exchange e fun s ↦ |w| * (ψ s ^ 2 * (v (exchange e s) / v s))
    simp only [exchange_exchange] at e3
    have e4 : -∑ s : Fin (L + 1) → Bool, (if s (Fin.castSucc e) ≠ s (Fin.succ e) then
          |w| * (ψ s ^ 2 * (v (exchange e s) / v s)) else 0) =
        ∑ s : Fin (L + 1) → Bool, if s (Fin.castSucc e) ≠ s (Fin.succ e) then
          -(|w| * (ψ s ^ 2 * (v (exchange e s) / v s) +
            ψ (exchange e s) ^ 2 * (v s / v (exchange e s))) / 2) else 0 := by
      have e5 : ∀ A B : ℝ, A = B → -B = -(A + B) / 2 := by
        intro A B hAB
        rw [hAB]
        ring
      rw [e5 _ _ e3, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, div_eq_mul_inv,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    rw [e4]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs with hs
    · exact key s e hs
    · exact le_rfl
  have hsum : ∑ s, ψ s * staggeredHamiltonian L J w m ψ s =
      ∑ s, diagEnergy J m s * ψ s ^ 2 + ∑ s, ψ s * (w * hopSum ψ s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [staggeredHamiltonian_apply]
    ring
  have hdiag : l * ∑ s, ψ s ^ 2 + |w| * ∑ s, ψ s ^ 2 / v s * hopSum v s ≤
      ∑ s, diagEnergy J m s * ψ s ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hs : totalCharge s = q
    · have h1 := hv s hs
      have h2 : 0 ≤ ψ s ^ 2 / v s := by positivity
      have h3 := mul_le_mul_of_nonneg_left (h s hs) h2
      have h4 : ψ s ^ 2 / v s * v s = ψ s ^ 2 := div_mul_cancel₀ _ h1.ne'
      have h5 : ψ s ^ 2 / v s * (l * v s) = l * ψ s ^ 2 := by rw [mul_left_comm, h4]
      have h6 : ψ s ^ 2 / v s * (diagEnergy J m s * v s - |w| * hopSum v s) =
          diagEnergy J m s * ψ s ^ 2 - |w| * (ψ s ^ 2 / v s * hopSum v s) := by
        rw [mul_sub, mul_left_comm, h4]
        ring
      rw [h5, h6] at h3
      linarith
    · simp [hψ s hs]
  rw [hn, mul_one] at hdiag
  rw [hsum]
  linarith

/-- The energies of the normalized states of a sector are bounded below. -/
theorem bddBelow_energies (L : ℕ) (J w m : ℝ) (q : ℤ) :
    BddBelow {E | ∃ ψ : (Fin (L + 1) → Bool) →₀ ℝ, (∀ s, totalCharge s ≠ q → ψ s = 0) ∧
      ∑ s, ψ s ^ 2 = 1 ∧ E = ∑ s, ψ s * staggeredHamiltonian L J w m ψ s} := by
  refine ⟨-∑ s : Fin (L + 1) → Bool, (|diagEnergy J m s| + |w| * L), ?_⟩
  rintro E ⟨ψ, -, hn, rfl⟩
  have hle : ∀ s, |ψ s| ≤ 1 := by
    intro s
    have h1 : ψ s ^ 2 ≤ 1 := hn ▸ Finset.single_le_sum (f := fun s ↦ ψ s ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have h1 : |hopSum ψ s| ≤ L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _e : Fin L, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs
          · exact hle _
          · simp
      _ = L := by simp
  have h2 : |ψ s * staggeredHamiltonian L J w m ψ s| ≤ |diagEnergy J m s| + |w| * L := by
    rw [abs_mul, staggeredHamiltonian_apply]
    calc |ψ s| * |diagEnergy J m s * ψ s + w * hopSum ψ s|
        ≤ 1 * (|diagEnergy J m s| * |ψ s| + |w| * |hopSum ψ s|) := by
          refine mul_le_mul (hle s) ((abs_add_le _ _).trans ?_) (abs_nonneg _) zero_le_one
          rw [abs_mul, abs_mul]
      _ ≤ |diagEnergy J m s| + |w| * L := by
          rw [one_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hle s))
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  exact (abs_le.mp h2).1

/-- The sign `Π_{v occupied} (-1)^v`, which changes under every hop. -/
def hopSign (s : Fin (L + 1) → Bool) : ℝ :=
  ∏ v, if s v then (-1) ^ (v : ℕ) else 1

theorem hopSign_sq (s : Fin (L + 1) → Bool) : hopSign s ^ 2 = 1 := by
  rw [hopSign, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  split_ifs
  · rw [← pow_mul, mul_comm, pow_mul]
    simp
  · simp

theorem hopSign_exchange (e : Fin L) (s : Fin (L + 1) → Bool)
    (h : s (Fin.castSucc e) ≠ s (Fin.succ e)) : hopSign (exchange e s) = -hopSign s := by
  have hne : Fin.succ e ≠ Fin.castSucc e := Fin.castSucc_lt_succ.ne'
  have h1 : ∀ t : Fin (L + 1) → Bool, hopSign t =
      (if t (Fin.castSucc e) then (-1) ^ (e : ℕ) else 1) *
        ((if t (Fin.succ e) then (-1) ^ ((e : ℕ) + 1) else 1) *
          ∏ v ∈ (Finset.univ.erase (Fin.castSucc e)).erase (Fin.succ e),
            if t v then (-1 : ℝ) ^ (v : ℕ) else 1) := by
    intro t
    rw [hopSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.castSucc e)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    simp only [Fin.val_castSucc, Fin.val_succ]
  have h2 : ∏ v ∈ (Finset.univ.erase (Fin.castSucc e)).erase (Fin.succ e),
      (if exchange e s v then (-1 : ℝ) ^ (v : ℕ) else 1) =
      ∏ v ∈ (Finset.univ.erase (Fin.castSucc e)).erase (Fin.succ e),
        if s v then (-1 : ℝ) ^ (v : ℕ) else 1 := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
    rw [exchange, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hv.2 hv.1]
  rw [h1 (exchange e s), h1 s, h2, exchange_castSucc, exchange_succ]
  rcases h3 : s (Fin.castSucc e) with _ | _ <;> rcases h4 : s (Fin.succ e) with _ | _
  · simp [h3, h4] at h
  · simp [pow_succ]
  · simp [pow_succ]
  · simp [h3, h4] at h

/-- **Upper bound.** If `u ≥ 0` vanishes outside the sector of charge `q`, is not zero, and
`D(s) u(s) - w Σ_{s'} u(s') ≤ λ u(s)` in the sector, the sum over the configurations `s'` reached
from `s` by one hop, then `E^{(q)} ≤ λ`. The trial state is `u` with the signs `hopSign`. -/
theorem chargeEnergy_le {J w m l : ℝ} {q : ℤ} (u : (Fin (L + 1) → Bool) → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hq : ∀ s, totalCharge s ≠ q → u s = 0) (h0 : ∃ s, u s ≠ 0)
    (h : ∀ s, totalCharge s = q → diagEnergy J m s * u s - w * hopSum u s ≤ l * u s) :
    chargeEnergy L J w m q ≤ l := by
  set n := ∑ s, u s ^ 2 with hn
  have hnpos : 0 < n := by
    obtain ⟨s, hs⟩ := h0
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (f := fun s ↦ u s ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s))
  have hr : (√n)⁻¹ ^ 2 = n⁻¹ := by rw [inv_pow, Real.sq_sqrt hnpos.le]
  let ψ : (Fin (L + 1) → Bool) →₀ ℝ :=
    Finsupp.equivFunOnFinite.symm fun s ↦ (√n)⁻¹ * (hopSign s * u s)
  have hψ : ∀ s, ψ s = (√n)⁻¹ * (hopSign s * u s) := fun s ↦ rfl
  have hhop : ∀ s, hopSum ψ s = -((√n)⁻¹ * hopSign s * hopSum u s) := by
    intro s
    rw [hopSum, hopSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hs
    · rw [hψ, hopSign_exchange e s hs]
      ring
    · simp
  refine (csInf_le (bddBelow_energies L J w m q) ⟨ψ, ?_, ?_, rfl⟩).trans ?_
  · intro s hs
    rw [hψ, hq s hs]
    simp
  · simp only [hψ, mul_pow, hopSign_sq, one_mul, hr]
    rw [← Finset.mul_sum, ← hn, inv_mul_cancel₀ hnpos.ne']
  · have h1 : ∀ s, ψ s * staggeredHamiltonian L J w m ψ s ≤ n⁻¹ * (l * u s ^ 2) := by
      intro s
      have h2 : ψ s * staggeredHamiltonian L J w m ψ s =
          ((√n)⁻¹ ^ 2 * hopSign s ^ 2) * (u s * (diagEnergy J m s * u s - w * hopSum u s)) := by
        rw [staggeredHamiltonian_apply, hhop, hψ]
        ring
      rw [h2, hopSign_sq, hr, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnpos.le)
      by_cases hs : totalCharge s = q
      · nlinarith [mul_le_mul_of_nonneg_left (h s hs) (hu s)]
      · simp [hq s hs]
    refine (Finset.sum_le_sum fun s _ ↦ h1 s).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hn, mul_comm l, ← mul_assoc,
      inv_mul_cancel₀ hnpos.ne', one_mul]

/-! ### Two sites -/

theorem forall_two_sites {P : (Fin (1 + 1) → Bool) → Prop} (h : ∀ a b, P ![a, b]) (s) : P s := by
  have : s = ![s 0, s 1] := by
    funext v
    fin_cases v <;> rfl
  rw [this]
  exact h _ _

theorem totalCharge_two_sites (a b : Bool) :
    totalCharge (![a, b] : Fin (1 + 1) → Bool) =
      (if a then 1 else 0) + (if b then 1 else 0) - 1 := by
  cases a <;> cases b <;> rfl

theorem diagEnergy_two_sites (J m : ℝ) (a b : Bool) :
    diagEnergy J m (![a, b] : Fin (1 + 1) → Bool) =
      (if a then J + m else 0) - if b then m else 0 := by
  have h : flux (bccjBackground 0) (![a, b] : Fin (1 + 1) → Bool) 0 = if a then 1 else 0 := by
    rw [flux_of_val_eq_zero _ _ _ rfl]
    cases a <;> rfl
  simp only [diagEnergy, bccjMass, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, h]
  cases a <;> cases b <;> simp

theorem hopSum_two_sites (φ : (Fin (1 + 1) → Bool) → ℝ) (a b : Bool) :
    hopSum φ ![a, b] = if a ≠ b then φ ![b, a] else 0 := by
  have h : exchange (0 : Fin 1) (![a, b] : Fin (1 + 1) → Bool) = ![b, a] := by
    funext v
    fin_cases v <;> simp [exchange]
  simp only [hopSum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h]
  rfl

/-- On two sites the lowest energy of the sector of charge `0` is
`J / 2 - √((J / 2 + m)² + w²)`. -/
theorem chargeEnergy_two_sites_zero {J w m : ℝ} (hw : 0 < w) :
    chargeEnergy 1 J w m 0 = J / 2 - √((J / 2 + m) ^ 2 + w ^ 2) := by
  set S := √((J / 2 + m) ^ 2 + w ^ 2) with hS
  have hS2 : S ^ 2 = (J / 2 + m) ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < J / 2 + m + S := by
    have h1 : |J / 2 + m| < S := by
      rw [hS, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [neg_abs_le (J / 2 + m)]
  let v : (Fin (1 + 1) → Bool) → ℝ := fun s ↦
    if s 0 = s 1 then 0 else if s 0 then w else J / 2 + m + S
  have key : ∀ s : Fin (1 + 1) → Bool, totalCharge s = 0 →
      0 < v s ∧ diagEnergy J m s * v s - w * hopSum v s = (J / 2 - S) * v s := by
    refine forall_two_sites fun a b ↦ ?_
    rw [totalCharge_two_sites, diagEnergy_two_sites, hopSum_two_sites]
    cases a <;> cases b <;> simp [v, hr, hw] <;> nlinarith
  have hz : ∀ s : Fin (1 + 1) → Bool, totalCharge s ≠ 0 → v s = 0 := by
    refine forall_two_sites fun a b ↦ ?_
    rw [totalCharge_two_sites]
    cases a <;> cases b <;> simp [v]
  have hex : totalCharge (![true, false] : Fin (1 + 1) → Bool) = 0 := by
    rw [totalCharge_two_sites]
    simp
  refine le_antisymm (chargeEnergy_le v ?_ hz ⟨_, (key _ hex).1.ne'⟩
    fun s hs ↦ (key s hs).2.le) (le_chargeEnergy v ⟨_, hex⟩ (fun s hs ↦ (key s hs).1)
      fun s hs ↦ ?_)
  · intro s
    by_cases hs : totalCharge s = 0
    · exact (key s hs).1.le
    · exact (hz s hs).ge
  · rw [abs_of_pos hw, (key s hs).2]

/-- On two sites the sector of charge `-1` consists of one state, of energy zero. -/
theorem chargeEnergy_two_sites_neg_one {J w m : ℝ} : chargeEnergy 1 J w m (-1) = 0 := by
  let v : (Fin (1 + 1) → Bool) → ℝ := fun s ↦ if s 0 || s 1 then 0 else 1
  have key : ∀ s : Fin (1 + 1) → Bool, totalCharge s = -1 →
      0 < v s ∧ diagEnergy J m s = 0 ∧ hopSum v s = 0 := by
    refine forall_two_sites fun a b ↦ ?_
    rw [totalCharge_two_sites, diagEnergy_two_sites, hopSum_two_sites]
    cases a <;> cases b <;> simp [v]
  have hz : ∀ s : Fin (1 + 1) → Bool, totalCharge s ≠ -1 → v s = 0 := by
    refine forall_two_sites fun a b ↦ ?_
    rw [totalCharge_two_sites]
    cases a <;> cases b <;> simp [v]
  have hex : totalCharge (![false, false] : Fin (1 + 1) → Bool) = -1 := by
    rw [totalCharge_two_sites]
    simp
  refine le_antisymm (chargeEnergy_le v ?_ hz ⟨_, (key _ hex).1.ne'⟩
    fun s hs ↦ ?_) (le_chargeEnergy v ⟨_, hex⟩ (fun s hs ↦ (key s hs).1) fun s hs ↦ ?_)
  · intro s
    by_cases hs : totalCharge s = -1
    · exact (key s hs).1.le
    · exact (hz s hs).ge
  · simp [(key s hs).2.1, (key s hs).2.2]
  · simp [(key s hs).2.1, (key s hs).2.2]

/-- **The conjectured inequality on two sites**: for `w > 0`, `E^{(0)} < E^{(-1)}` holds if and
only if `m² + J m + w² > 0`. -/
theorem chargeEnergy_zero_lt_neg_one_iff {J w m : ℝ} (hJ : 0 ≤ J) (hw : 0 < w) :
    chargeEnergy 1 J w m 0 < chargeEnergy 1 J w m (-1) ↔ 0 < m ^ 2 + J * m + w ^ 2 := by
  rw [chargeEnergy_two_sites_zero hw, chargeEnergy_two_sites_neg_one, sub_neg,
    Real.lt_sqrt (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **On two sites the conjecture of arXiv:2409.13510 fails for some mass if and only if
`J ≥ 2 w`**, that is `g a ≥ √2`. -/
theorem exists_not_chargeEnergy_lt_iff {J w : ℝ} (hJ : 0 ≤ J) (hw : 0 < w) :
    (∃ m, ¬ chargeEnergy 1 J w m 0 < chargeEnergy 1 J w m (-1)) ↔ 2 * w ≤ J := by
  simp only [chargeEnergy_zero_lt_neg_one_iff hJ hw, not_lt]
  constructor
  · rintro ⟨m, hm⟩
    nlinarith [sq_nonneg (m + J / 2)]
  · intro h
    exact ⟨-(J / 2), by nlinarith⟩

/-! ### Every even number of sites, at strong coupling -/

/-- The total size of integer charges with sum zero is at most twice the sum of the squares of
their partial sums. -/
theorem sum_abs_le_sum_sq (n : ℕ) (a : ℕ → ℤ) (h : ∑ k ∈ Finset.range (n + 1), a k = 0) :
    ∑ k ∈ Finset.range (n + 1), |a k| ≤
      2 * ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range (j + 1), a k) ^ 2 := by
  set P : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range j, a k with hP
  have h1 : ∀ k, |a k| ≤ P (k + 1) ^ 2 + P k ^ 2 := by
    intro k
    have h2 : a k = P (k + 1) - P k := by simp [hP, Finset.sum_range_succ]
    have h3 : ∀ x : ℤ, |x| ≤ x ^ 2 := fun x ↦ by
      rw [← sq_abs]
      exact Int.le_self_sq _
    rw [h2]
    exact (abs_sub _ _).trans (add_le_add (h3 _) (h3 _))
  have h4 : ∑ k ∈ Finset.range (n + 1), P (k + 1) ^ 2 = ∑ j ∈ Finset.range n, P (j + 1) ^ 2 := by
    rw [Finset.sum_range_succ]
    have : P (n + 1) = 0 := h
    simp [this]
  have h5 : ∑ k ∈ Finset.range (n + 1), P k ^ 2 = ∑ j ∈ Finset.range n, P (j + 1) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp [hP]
  calc _ ≤ ∑ k ∈ Finset.range (n + 1), (P (k + 1) ^ 2 + P k ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ h1 k
    _ = _ := by rw [Finset.sum_add_distrib, h4, h5, two_mul]

/-- The mass energy of a configuration on `2 k + 2` sites in terms of the charges. -/
theorem sum_bccjMass (k : ℕ) (m : ℝ) (s : Fin (2 * k + 1 + 1) → Bool) :
    ∑ v, bccjMass m v * (if s v then 1 else 0) =
      m * ∑ v, |(charge (bccjBackground 0) s v : ℝ)| - m * (k + 1) := by
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n), ((i % 2 : ℕ) : ℝ) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, show 2 * n % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega]
      simp
  have h2 : ∑ v : Fin (2 * k + 1 + 1), (((v : ℕ) % 2 : ℕ) : ℝ) = k + 1 := by
    rw [Fin.sum_univ_eq_sum_range fun i ↦ ((i % 2 : ℕ) : ℝ),
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h1]
    simp
  rw [← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [bccjMass, charge, chargeOf, bccjBackground]
  rcases Nat.even_or_odd (v : ℕ) with h | h
  · rw [h.neg_one_pow, Nat.even_iff.mp h]
    cases s v <;> simp
  · rw [h.neg_one_pow, Nat.odd_iff.mp h]
    cases s v <;> simp

/-- The charges of a neutral configuration cost electric energy. -/
theorem sum_abs_charge_le (s : Fin (L + 1) → Bool) (h : totalCharge s = 0) :
    ∑ v, |charge (bccjBackground 0) s v| ≤ 2 * ∑ e, flux (bccjBackground 0) s e ^ 2 := by
  set a : ℕ → ℤ := fun k ↦
    if hk : k < L + 1 then charge (bccjBackground 0) s ⟨k, hk⟩ else 0 with ha
  have h1 : ∀ v : Fin (L + 1), a v = charge (bccjBackground 0) s v := by
    intro v
    simp only [ha, v.isLt, dite_true]
  have h2 : ∀ n (e : Fin L), (e : ℕ) = n →
      flux (bccjBackground 0) s e = ∑ k ∈ Finset.range (n + 1), a k := by
    intro n
    induction n with
    | zero =>
      intro e he
      rw [flux_of_val_eq_zero _ _ _ he, ← h1]
      simp [he]
    | succ n ih =>
      intro e he
      rw [flux_of_val_eq_succ _ _ e ⟨n, by omega⟩ he, ih _ rfl, Finset.sum_range_succ _ (n + 1),
        ← h1]
      simp [he]
  have h3 : ∑ k ∈ Finset.range (L + 1), a k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range, ← h]
    exact Finset.sum_congr rfl fun v _ ↦ h1 v
  have h4 := sum_abs_le_sum_sq L a h3
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ |a k|), ← Fin.sum_univ_eq_sum_range
    (fun j ↦ (∑ k ∈ Finset.range (j + 1), a k) ^ 2)] at h4
  simpa only [h1, ← h2 _ _ rfl] using h4

/-- **The conjecture of arXiv:2409.13510 fails on every even number of sites.** On `N = 2 k + 2`
sites, if `w (N - 1) < -m ≤ J / 2` then `E^{(-1)} < E^{(0)}`. -/
theorem chargeEnergy_neg_one_lt_zero (k : ℕ) {J w m : ℝ} (hw : 0 ≤ w)
    (h1 : w * (2 * k + 1) < -m) (h2 : -m ≤ J / 2) :
    chargeEnergy (2 * k + 1) J w m (-1) < chargeEnergy (2 * k + 1) J w m 0 := by
  have hm : 0 < -m := lt_of_le_of_lt (by positivity) h1
  -- the state with no electric field and the last site empty
  let s₁ : Fin (2 * k + 1 + 1) → Bool := fun v ↦ decide ((v : ℕ) % 2 = 1 ∧ (v : ℕ) ≠ 2 * k + 1)
  have hc : ∀ v, charge (bccjBackground 0) s₁ v = if v = Fin.last _ then -1 else 0 := by
    intro v
    simp only [charge, chargeOf, bccjBackground, s₁, Fin.ext_iff, Fin.val_last]
    by_cases hv : (v : ℕ) = 2 * k + 1
    · simp [hv]
    · rcases Nat.mod_two_eq_zero_or_one (v : ℕ) with h | h <;> simp [hv, h]
  have hf : ∀ e, flux (bccjBackground 0) s₁ e = 0 := by
    intro e
    unfold flux
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have h : v ≠ Fin.last _ := by
      rintro rfl
      exact absurd (Finset.mem_Iic.mp hv) (not_le.mpr (Fin.castSucc_lt_last e))
    rw [hc, ite_eq_right_iff]
    exact fun h' ↦ absurd h' h
  have hd : diagEnergy J m s₁ = -m * k := by
    rw [diagEnergy, sum_bccjMass]
    simp [hf, hc, apply_ite]
    ring
  have hq : totalCharge s₁ = -1 := by
    simp [totalCharge, hc]
  have hup : chargeEnergy (2 * k + 1) J w m (-1) ≤ -m * k := by
    refine chargeEnergy_le (fun s ↦ if s = s₁ then 1 else 0) (fun s ↦ by positivity) ?_
      ⟨s₁, by simp⟩ ?_
    · intro s hs
      rw [ite_eq_right]
      rintro rfl
      exact hs hq
    · intro s _
      have h3 : 0 ≤ hopSum (fun s ↦ if s = s₁ then (1 : ℝ) else 0) s :=
        Finset.sum_nonneg fun e _ ↦ by positivity
      have h4 := mul_nonneg hw h3
      by_cases hs : s = s₁
      · subst hs
        simp only [ite_true, mul_one, hd]
        linarith
      · simp only [hs, ite_false, mul_zero]
        linarith
  have hlow : -m * (k + 1) - w * (2 * k + 1) ≤ chargeEnergy (2 * k + 1) J w m 0 := by
    refine le_chargeEnergy (fun _ ↦ 1)
      ⟨fun v ↦ decide ((v : ℕ) % 2 = 1), Finset.sum_eq_zero fun v _ ↦ ?_⟩
      (fun _ _ ↦ one_pos) fun s hs ↦ ?_
    · simp only [charge, chargeOf, bccjBackground]
      rcases Nat.mod_two_eq_zero_or_one (v : ℕ) with h | h <;> simp [h]
    · have h3 : hopSum (fun _ ↦ (1 : ℝ)) s ≤ 2 * k + 1 := by
        calc _ ≤ ∑ _e : Fin (2 * k + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              split_ifs <;> norm_num
          _ = _ := by simp
      have h4 : ∑ v, |(charge (bccjBackground 0) s v : ℝ)| ≤
          2 * ∑ e, (flux (bccjBackground 0) s e : ℝ) ^ 2 := by
        exact_mod_cast sum_abs_charge_le s hs
      have h5 : 0 ≤ ∑ e, (flux (bccjBackground 0) s e : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [diagEnergy, sum_bccjMass, ← Finset.mul_sum, abs_of_nonneg hw]
      nlinarith [mul_le_mul_of_nonneg_left h3 hw, mul_le_mul_of_nonneg_left h4 hm.le,
        mul_le_mul_of_nonneg_right h2 h5]
  nlinarith

end Schwinger

end LGT

end
