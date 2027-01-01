/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxTail
import LGTLean.Reduction.EnergyDensityShift

/-!
# `U(1)` gauge theory with fermions: the energy density of the truncated theory

For the Kogut–Susskind Hamiltonian of `U(1)` gauge theory with one fermionic mode on every vertex of
an arbitrary finite lattice (`LGT.FluxMatter.hopData`),

`H = (g²/2) Σ_e l_e² + Σ_v m_v n_v - (1/(2g²)) Σ_p (U_p + U_p†) +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

let every link lie in at most `n` plaquettes, each passing it at most once, and let `|t_e| ≤ κ`. Let
`E₀` be the ground state energy and `E₀(M)` that of the theory with the fluxes `|l_e| ≤ M`. For
`8 (n + 2 κ g²) ≤ g⁴ (L + 1)²`

`E₀ ≤ E₀(L + w) ≤ E₀ + |E| (4 (n + 2κg²)/g²) (8 (n + 2κg²) / (g⁴ (L + 1)²))^w`

(`LGT.FluxMatter.groundEnergy_sub_le`), so that `E₀(M) ≤ E₀ + |E| ε` as soon as

`M ≥ √(8 e (n + 2κg²))/g² + log(1 + 4 (n + 2κg²)/(g² ε))`

(`LGT.FluxMatter.groundEnergy_le_of_register`). **The number of levels needed for a given accuracy
of the energy density depends neither on the size of the lattice nor on the masses.** The fermions
are not truncated and their Jordan–Wigner strings play no role: resetting the flux of a link does
not touch the occupations.

The ground state energies are those on the space of all states of the matter and the links, the
least over all static charges (`LGTLean/Reduction/EnergyDensity.lean`).

Source of the Hamiltonian: arXiv:1503.02312, lines 450–530 and 1960–2010. The bound is the library's
own.

## Main results

* `LGT.FluxMatter.groundEnergy_sub_le`, `LGT.FluxMatter.groundEnergy_le_of_register` — **the number
  of levels for a given energy density does not depend on the volume**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxMatter

open Finset FluxTail

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
/-- The translations of the fluxes of single links, with the occupations fixed. -/
theorem isShiftSystem : IsShiftSystem (fun (e : E) (c : (V → Bool) × (E → ℤ)) ↦ c.2 e)
    fun e s ↦ (Equiv.refl _).prodCongr (Equiv.addRight (Pi.single e s)) where
  value e s c := isShiftSystem_links.value e s c.2
  value_of_ne e e' s c he := isShiftSystem_links.value_of_ne e e' s c.2 he
  neg e s c := Prod.ext rfl (isShiftSystem_links.neg e s c.2)

variable [Fintype V] [LinearOrder V] [Fintype E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ} {t : E → ℂ}

/-- **The links whose flux a term changes.** -/
def fluxSupport (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ E → Finset E :=
  Sum.elim (fun p ↦ univ.filter fun e ↦ (plaq p).2.flow e ≠ 0) fun e ↦ {e}

theorem sum_fluxSupport_le (hg : g ≠ 0) {n : ℕ}
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ∀ e, ‖t e‖ ≤ κ) (e : E) :
    ∑ k with e ∈ fluxSupport plaq k, 2 * |(hopData Λ plaq g m t).bound k| ≤
      (n + 2 * κ * g ^ 2) / g ^ 2 := by
  have h1 : (univ.filter fun k ↦ e ∈ fluxSupport plaq k) =
      (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).disjSum {e} := by
    ext k
    cases k <;> simp [fluxSupport, eq_comm]
  rw [h1, sum_disjSum, sum_singleton]
  simp only [hopData, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul, abs_norm]
  have h2 : ((univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) ≤ n := by exact_mod_cast hn e
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ (n : ℝ) * (2 * ((g ^ 2)⁻¹ / 2)) + 2 * κ :=
        add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
          (mul_le_mul_of_nonneg_left (hκ e) zero_le_two)
    _ = _ := by field_simp

/-- **The truncation error of the energy density of `U(1)` gauge theory with fermions does not
depend on the volume.** Let every link lie in at most `n` plaquettes, each passing it at most once,
let `|t_e| ≤ κ` and `8 (n + 2κg²) ≤ g⁴ (L + 1)²`. The ground state energy with the fluxes
`|l_e| ≤ L + w` exceeds that without truncation by at most
`|E| (4 (n + 2κg²)/g²) (8 (n + 2κg²) / (g⁴ (L + 1)²))^w`. -/
theorem groundEnergy_sub_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hv : 0 < n + 2 * κ * g ^ 2) {L w : ℕ}
    (hL : 8 * (n + 2 * κ * g ^ 2) ≤ g ^ 4 * (L + 1) ^ 2) :
    (hopData Λ plaq g m t).groundEnergy Set.univ ≤
        (hopData Λ plaq g m t).groundEnergy {c | ∀ e, (c.2 e).natAbs ≤ L + w} ∧
      (hopData Λ plaq g m t).groundEnergy {c | ∀ e, (c.2 e).natAbs ≤ L + w} ≤
        (hopData Λ plaq g m t).groundEnergy Set.univ + Fintype.card E *
          (4 * (n + 2 * κ * g ^ 2) / g ^ 2 *
            (8 * (n + 2 * κ * g ^ 2) / (g ^ 4 * (L + 1) ^ 2)) ^ w) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have h := HopData.groundEnergy_sub_le (𝓗 := hopData Λ plaq g m t) (S := fluxSupport plaq)
    (isShiftSystem (V := V) (E := E)) (n := Int.natAbs) Int.natAbs_zero (d₀ := -∑ v, |m v|)
    (fun k e c ↦ ?_) (fun k e c he ↦ ?_) (fun k e s c _ ↦ ?_) (fun k e s c _ ↦ ?_) (fun c ↦ ?_)
    (L := L) (w := w) (G := g ^ 2 / 2 * (L + 1) ^ 2) (v := (n + 2 * κ * g ^ 2) / g ^ 2)
    (by positivity) (fun e c hc ↦ ?_) (sum_fluxSupport_le hg hn hκ) ?_
    ⟨(fun _ ↦ false, 0), fun e ↦ by simp⟩
  · rwa [show 4 * ((n + 2 * κ * g ^ 2) / g ^ 2) = 4 * (n + 2 * κ * g ^ 2) / g ^ 2 by ring,
      show 4 * (n + 2 * κ * g ^ 2) / g ^ 2 / (g ^ 2 / 2 * (L + 1) ^ 2) =
        8 * (n + 2 * κ * g ^ 2) / (g ^ 4 * (L + 1) ^ 2) by field_simp; ring] at h
  · have h1 : |((hopData Λ plaq g m t).perm k c).2 e - c.2 e| ≤ 1 := by
      cases k with
      | inl p =>
        change |c.2 e + (plaq p).2.flow e - c.2 e| ≤ 1
        rw [add_sub_cancel_left]
        exact hflow p e
      | inr e' =>
        change |c.2 e + (Pi.single e' _ : E → ℤ) e - c.2 e| ≤ 1
        rw [add_sub_cancel_left]
        by_cases he : e = e'
        · subst he
          rw [Pi.single_eq_same]
          exact abs_occNum_sub_le _ _ _
        · rw [Pi.single_eq_of_ne he]
          simp
    have h2 := abs_le.1 h1
    omega
  · cases k with
    | inl p =>
      have hp : (plaq p).2.flow e = 0 := by simpa [fluxSupport] using he
      change c.2 e + (plaq p).2.flow e = c.2 e
      rw [hp, add_zero]
    | inr e' =>
      have hne : e ≠ e' := by simpa [fluxSupport] using he
      change c.2 e + (Pi.single e' _ : E → ℤ) e = c.2 e
      rw [Pi.single_eq_of_ne hne, add_zero]
  · cases k with
    | inl p => exact Prod.ext rfl (add_right_comm _ _ _)
    | inr e' => exact Prod.ext rfl (add_right_comm _ _ _)
  · cases k <;> rfl
  · change -∑ v, |m v| ≤ g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * if c.1 v then 1 else 0
    have h1 : -∑ v, |m v| ≤ ∑ v, m v * if c.1 v then 1 else 0 := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun v _ ↦ ?_
      split_ifs
      · rw [mul_one]
        exact neg_abs_le _
      · rw [mul_zero]
        exact neg_nonpos.2 (abs_nonneg _)
    have h2 : 0 ≤ g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 := by positivity
    linarith
  · have h1 : ((L : ℝ) + 1) ^ 2 ≤ (c.2 e : ℝ) ^ 2 := by
      rw [← sq_abs (c.2 e : ℝ)]
      have h2 : ((L + 1 : ℕ) : ℤ) ≤ |c.2 e| := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hc
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) 2
    change g ^ 2 / 2 * ∑ e', (((c.2 + Pi.single e (-c.2 e) : E → ℤ) e' : ℤ) : ℝ) ^ 2 +
        ∑ v, m v * (if c.1 v then 1 else 0) + _ ≤
      g ^ 2 / 2 * ∑ e', (c.2 e' : ℝ) ^ 2 + ∑ v, m v * if c.1 v then 1 else 0
    have h3 : ∑ e', (((c.2 + Pi.single e (-c.2 e) : E → ℤ) e' : ℤ) : ℝ) ^ 2 + ((L : ℝ) + 1) ^ 2 ≤
        ∑ e', (c.2 e' : ℝ) ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ e),
        ← add_sum_erase _ (fun e' ↦ (c.2 e' : ℝ) ^ 2) (mem_univ e),
        sum_congr rfl fun e' he' ↦ show (((c.2 + Pi.single e (-c.2 e) : E → ℤ) e' : ℤ) : ℝ) ^ 2 =
          (c.2 e' : ℝ) ^ 2 by
            rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase he'), add_zero]]
      simp only [Pi.add_apply, Pi.single_eq_same, add_neg_cancel, Int.cast_zero]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ g ^ 2 / 2)
    rw [mul_add] at h4
    linarith
  · rw [mul_div_assoc', div_le_iff₀ hg2]
    nlinarith

/-- **The number of levels for a given accuracy of the energy density depends neither on the volume
nor on the masses**: `E₀(M) ≤ E₀ + |E| ε` as soon as
`M ≥ √(8 e (n + 2κg²))/g² + log(1 + 4 (n + 2κg²)/(g² ε))`. -/
theorem groundEnergy_le_of_register (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hv : 0 < n + 2 * κ * g ^ 2) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(8 * Real.exp 1 * (n + 2 * κ * g ^ 2)) / g ^ 2 +
      Real.log (1 + 4 * (n + 2 * κ * g ^ 2) / (g ^ 2 * ε)) ≤ M) :
    (hopData Λ plaq g m t).groundEnergy {c | ∀ e, (c.2 e).natAbs ≤ M} ≤
      (hopData Λ plaq g m t).groundEnergy Set.univ + Fintype.card E * ε := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hR2 : g ^ 4 * (√(8 * Real.exp 1 * (n + 2 * κ * g ^ 2)) / g ^ 2) ^ 2 =
      8 * Real.exp 1 * (n + 2 * κ * g ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨L, w, rfl, hL, hw⟩ := exists_split (R := √(8 * Real.exp 1 * (n + 2 * κ * g ^ 2)) / g ^ 2)
    (κ := 4 * (n + 2 * κ * g ^ 2) / g ^ 2) (ε := ε) (by positivity) (by positivity) hε
    (by rwa [div_div])
  have h1 : 8 * Real.exp 1 * (n + 2 * κ * g ^ 2) ≤ g ^ 4 * (L + 1) ^ 2 := by
    rw [← hR2]
    gcongr
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : 8 * (n + 2 * κ * g ^ 2) ≤ g ^ 4 * (L + 1) ^ 2 := by nlinarith
  refine (groundEnergy_sub_le hg hflow hn hκ hv h2).2.trans ?_
  gcongr
  refine hw _ (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith

end FluxMatter

end LGT
