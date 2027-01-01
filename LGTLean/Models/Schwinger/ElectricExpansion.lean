/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.FlavourSpin
import LGTLean.Models.Schwinger.Source

/-!
# The electric energy of the Schwinger model in terms of the spins

On the open chain with one flavour the Gauss law gives the flux
`L_n = ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)` on the link to the right of the site `n`. This file treats
two passages in which the electric energy `Σ_n L_n²` is written out.

* **The expansion of the square.** `Σ_{k ≤ n} (-1)^k` is `1` for even and `0` for odd `n`, so
  `Σ_n L_n² = ¼ Σ_n ((n + 1) + 2 Σ_{l < k ≤ n} σᶻ_k σᶻ_l) + ¼ Σ_{n even} (1 + 2 Σ_{k ≤ n} σᶻ_k)`.
* **The boundary value.** The Gauss law at the first site is `L_0 = q_0`, with vanishing field to
  the left of the chain. If instead `L_0 = 0` is prescribed, the recursion
  `L_{n+1} - L_n = q_{n+1}` gives `L_n - q_0`: the charge of the first site is missing on every
  link, and no constant boundary field repairs this.

**Local fix (prefactor of the linear terms):** in arXiv:1505.00279, lines 730–736, the last sum
of `H_z` is printed without the factor `¼`. The printed operator differs from the electric energy
by `¾ Σ_{n even} (1 + 2 Σ_{k ≤ n} σᶻ_k)`, which is not zero on any chain with a link
(`LGT.Schwinger.printed_electricEnergy_ne`). See
`docs/paper-gaps/bccjs15_electric_expansion.tex`.

**Local fix (boundary value of the flux):** arXiv:1412.0596, lines 137–139, prescribes `L(0) = 0`
for the link to the right of the site `0`; the value `0` belongs to the field to the left of the
chain. See `docs/paper-gaps/sbccj14_boundary_flux.tex`.

## Main results

* `LGT.Schwinger.sum_spinFlux_sq` — the expansion of the electric energy.
* `LGT.Schwinger.printed_electricEnergy_ne` — the printed expansion is a different operator.
* `LGT.Schwinger.eq_gaussFlux_sub_of_zero` — the fluxes with `L_0 = 0`.
* `LGT.Schwinger.gaussLaw_first_iff_of_zero` — they obey the Gauss law at the first site exactly
  when this site has no charge.
* `LGT.Schwinger.exists_flux_ne_zero` — no constant boundary field gives `L_0 = 0` in all
  configurations.
-/

open Finset

noncomputable section

namespace LGT

namespace Schwinger

variable {L : ℕ}

/-! ### The expansion of the square -/

/-- The square of a sum of signs: every pair occurs twice. -/
theorem sq_sum_eq_card_add {ι R : Type*} [LinearOrder ι] [CommRing R] (s : Finset ι) (σ : ι → R)
    (hσ : ∀ i ∈ s, σ i * σ i = 1) :
    (∑ i ∈ s, σ i) ^ 2 = (s.card : R) + 2 * ∑ k ∈ s, ∑ l ∈ s with l < k, σ k * σ l := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
    have h1 : ({l ∈ insert a s | l < a} : Finset ι) = s := by
      ext l
      simp only [mem_filter, mem_insert]
      exact ⟨fun h ↦ h.1.resolve_left h.2.ne, fun h ↦ ⟨Or.inr h, ha l h⟩⟩
    have h2 : ∀ k ∈ s, ({l ∈ insert a s | l < k} : Finset ι) = {l ∈ s | l < k} := fun k hk ↦ by
      ext l
      simp only [mem_filter, mem_insert]
      exact ⟨fun h ↦ ⟨h.1.resolve_left fun e ↦ (ha k hk).not_gt (e ▸ h.2), h.2⟩,
        fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
    have h3 : ∑ k ∈ s, ∑ l ∈ insert a s with l < k, σ k * σ l =
        ∑ k ∈ s, ∑ l ∈ s with l < k, σ k * σ l := sum_congr rfl fun k hk ↦ by rw [h2 k hk]
    rw [sum_insert hna, sum_insert hna, h1, card_insert_of_notMem hna, h3, ← mul_sum, add_sq,
      ih fun i hi ↦ hσ i (mem_insert_of_mem hi), sq, hσ a (mem_insert_self a s)]
    push_cast
    ring

/-- The sum of the staggering signs up to the site `n` is `1` for even and `0` for odd `n`. -/
theorem sum_Iic_neg_one_pow {R : Type*} [CommRing R] (e : Fin L) :
    ∑ k ∈ Iic (Fin.castSucc e), (-1 : R) ^ (k : ℕ) = if Even (e : ℕ) then 1 else 0 := by
  have h : ∑ k ∈ Iic (Fin.castSucc e), (-1 : R) ^ (k : ℕ) =
      ∑ k ∈ range ((e : ℕ) + 1), (-1 : R) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (sum_nbij' (fun i : Fin ((e : ℕ) + 1) ↦ (⟨i, by omega⟩ : Fin (L + 1)))
      (fun k ↦ Fin.ofNat _ (k : ℕ)) ?_ ?_ ?_ ?_ ?_).symm
    · intro i _
      simp only [mem_Iic, Fin.le_def, Fin.val_castSucc]
      omega
    · simp
    · intro i _
      ext
      simp
    · intro k hk
      simp only [mem_Iic, Fin.le_def, Fin.val_castSucc] at hk
      ext
      simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
    · intro i _
      rfl
  rw [h, neg_one_geom_sum]
  by_cases he : Even (e : ℕ) <;> simp [he, Nat.even_add_one]

/-- The operator `σᶻ` of the site `k` of the chain with one flavour. -/
abbrev siteZ (k : Fin (L + 1)) : Module.End ℂ ((Fin (L + 1) → Finset Unit) →₀ ℂ) :=
  spinZ (toLex (k, ()))

/-- The terms of the second order in the spins, for the link `n`:
`(n + 1) + 2 Σ_{l < k ≤ n} σᶻ_k σᶻ_l`. Source: arXiv:1505.00279, line 734. -/
def pairTerm (e : Fin L) : Module.End ℂ ((Fin (L + 1) → Finset Unit) →₀ ℂ) :=
  ((e : ℂ) + 1) • 1 + (2 : ℂ) • ∑ k ∈ Iic (Fin.castSucc e), ∑ l ∈ Iio k, siteZ k * siteZ l

/-- The terms of the first order in the spins, for the link `n`: `1 + 2 Σ_{k ≤ n} σᶻ_k`. Source:
arXiv:1505.00279, line 735. -/
def linearTerm (e : Fin L) : Module.End ℂ ((Fin (L + 1) → Finset Unit) →₀ ℂ) :=
  1 + (2 : ℂ) • ∑ k ∈ Iic (Fin.castSucc e), siteZ k

theorem linearTerm_single (e : Fin L) (s : Fin (L + 1) → Finset Unit) :
    linearTerm e (Finsupp.single s 1) =
      (1 + 2 * ∑ k ∈ Iic (Fin.castSucc e), spinValue s (toLex (k, ()))) •
        Finsupp.single s 1 := by
  simp only [linearTerm, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
    LinearMap.sum_apply, siteZ, spinZ, diagEnd_single, mul_one, add_smul, one_smul, mul_smul,
    sum_smul, Finsupp.smul_single, smul_eq_mul]

/-- **The electric energy on one link in terms of the spins**: the linear terms occur on the links
after an even site only, with the same factor `¼` as the others. -/
theorem spinFlux_sq (e : Fin L) :
    spinFlux Unit (staggeredBackground Unit) e ^ 2 =
      (1 / 4 : ℂ) • pairTerm e + if Even (e : ℕ) then (1 / 4 : ℂ) • linearTerm e else 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  set σ : Fin (L + 1) → ℂ := fun k ↦ spinValue s (toLex (k, ())) with hσd
  have hσ : ∀ k, σ k * σ k = 1 := fun k ↦ by
    simp only [hσd, spinValue]
    split_ifs <;> norm_num
  set M := ∑ k ∈ Iic (Fin.castSucc e), σ k with hM
  have hflux : spinFlux Unit (staggeredBackground Unit) e (Finsupp.single s 1) =
      (1 / 2 * ((if Even (e : ℕ) then 1 else 0) + M)) • Finsupp.single s 1 := by
    rw [spinFlux_staggeredBackground, sum_Iic_neg_one_pow]
    simp only [univ_unique, sum_singleton, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.sum_apply, spinZ, diagEnd_single, mul_one,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_finsetSum, ← Finsupp.single_add,
      Fintype.card_unit, Nat.cast_one]
    congr 1
    rw [hM]
    ring
  have hpair : pairTerm e (Finsupp.single s 1) = (M ^ 2) • Finsupp.single s 1 := by
    have h := sq_sum_eq_card_add (Iic (Fin.castSucc e)) σ fun i _ ↦ hσ i
    have hI : ∀ k ∈ Iic (Fin.castSucc e),
        ({l ∈ Iic (Fin.castSucc e) | l < k} : Finset _) = Iio k := fun k hk ↦ by
      ext l
      simp only [mem_filter, mem_Iic, mem_Iio] at hk ⊢
      exact ⟨And.right, fun h ↦ ⟨h.le.trans hk, h⟩⟩
    rw [hM, h, sum_congr rfl fun k hk ↦ by rw [hI k hk], Fin.card_Iic]
    simp only [pairTerm, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.sum_apply, siteZ, spinZ, diagEnd_mul, diagEnd_single, mul_one, Pi.mul_apply,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_finsetSum, ← Finsupp.single_add,
      Fin.val_castSucc, Nat.cast_add, Nat.cast_one, hσd]
  have hlin := linearTerm_single e s
  rw [← hσd] at hlin
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pow_two, mul_apply_eq_comp, hflux,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, hpair, smul_smul]
  split_ifs with h
  · rw [LinearMap.smul_apply, hlin, smul_smul, ← add_smul]
    congr 1
    rw [hM]
    ring
  · rw [LinearMap.zero_apply, add_zero]
    congr 1
    ring

/-- **The electric energy of the Schwinger model in terms of the spins**, with the factor `¼` in
front of both sums, on a chain of any length. Source: arXiv:1505.00279, lines 730–736, where the
second factor is missing. -/
theorem sum_spinFlux_sq :
    ∑ e : Fin L, spinFlux Unit (staggeredBackground Unit) e ^ 2 =
      (1 / 4 : ℂ) • ∑ e : Fin L, pairTerm e +
        (1 / 4 : ℂ) • ∑ e ∈ {e : Fin L | Even (e : ℕ)}, linearTerm e := by
  rw [sum_congr rfl fun e _ ↦ spinFlux_sq e, sum_add_distrib, smul_sum, smul_sum, sum_filter]

/-- The printed expansion minus the electric energy is `¾ Σ_{n even} (1 + 2 Σ_{k ≤ n} σᶻ_k)`. -/
theorem printed_electricEnergy_sub :
    ((1 / 4 : ℂ) • ∑ e : Fin L, pairTerm e + ∑ e ∈ {e : Fin L | Even (e : ℕ)}, linearTerm e) -
        ∑ e : Fin L, spinFlux Unit (staggeredBackground Unit) e ^ 2 =
      (3 / 4 : ℂ) • ∑ e ∈ {e : Fin L | Even (e : ℕ)}, linearTerm e := by
  rw [sum_spinFlux_sq]
  module

/-- **The expansion printed in arXiv:1505.00279, lines 730–736, is not the electric energy**, on
any chain with at least one link: the two differ in the configuration with all spins up. -/
theorem printed_electricEnergy_ne (hL : 0 < L) :
    (1 / 4 : ℂ) • ∑ e : Fin L, pairTerm e + ∑ e ∈ {e : Fin L | Even (e : ℕ)}, linearTerm e ≠
      ∑ e : Fin L, spinFlux Unit (staggeredBackground Unit) e ^ 2 := by
  intro h
  have h0 := printed_electricEnergy_sub (L := L)
  rw [h, sub_self] at h0
  have h1 := LinearMap.congr_fun h0 (Finsupp.single (fun _ ↦ univ) 1)
  have hv : ∀ k : Fin (L + 1), spinValue (fun _ : Fin (L + 1) ↦ (univ : Finset Unit))
      (toLex (k, ())) = 1 := fun k ↦ by simp [spinValue, Occupied]
  rw [LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    sum_congr rfl fun e _ ↦ linearTerm_single e _, ← sum_smul, smul_smul, eq_comm,
    smul_eq_zero_iff_left (by simp)] at h1
  simp only [hv, sum_const, Fin.card_Iic, Fin.val_castSucc, nsmul_eq_mul, mul_one] at h1
  have h2 : (0 : ℝ) < ∑ e ∈ {e : Fin L | Even (e : ℕ)}, (1 + 2 * (((e : ℕ) + 1 : ℕ) : ℝ)) :=
    sum_pos (fun e _ ↦ by positivity) ⟨⟨0, hL⟩, by simp⟩
  have h3 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
  exact h2.ne' (by exact_mod_cast h3)

/-! ### The boundary value of the flux -/

/-- Fluxes that obey the Gauss law at the interior sites and vanish on the first link are those of
the Gauss law minus the charge of the first site. Source: arXiv:1412.0596, lines 137–139. -/
theorem eq_gaussFlux_sub_of_zero (Q : Fin (L + 1) → ℤ) (l : Fin L → ℤ)
    (hstep : ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 → l e = l e' + Q (Fin.castSucc e))
    (hzero : ∀ e : Fin L, (e : ℕ) = 0 → l e = 0) (e : Fin L) :
    l e = gaussFlux Q e - Q 0 := by
  have h := congrFun (eq_gaussFlux_of_gaussLaw Q (fun e ↦ l e + Q 0) (fun e he ↦ ?_)
    fun e e' he ↦ ?_) e
  · omega
  · have h0 : Fin.castSucc e = 0 := Fin.ext he
    rw [hzero e he, h0, zero_add]
  · rw [hstep e e' he]
    ring

/-- **With the value `0` on the first link the Gauss law holds at the first site only if this site
has no charge.** With the staggered background the first site is even, so it must be empty. -/
theorem gaussLaw_first_iff_of_zero (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ)
    (hzero : ∀ e : Fin L, (e : ℕ) = 0 → l e = 0) (e : Fin L) (he : (e : ℕ) = 0) :
    l e = charge (bccjBackground 0) occ (Fin.castSucc e) ↔ occ (Fin.castSucc e) = false := by
  have h0 : Fin.castSucc e = 0 := Fin.ext he
  rw [hzero e he, h0]
  cases h : occ 0 <;> simp [charge, HardCoreBoson.chargeOf, bccjBackground, h]

/-- **No boundary field gives the value `0` on the first link in every configuration.** The
prescription `L(0) = 0` is therefore not a choice of the background field. -/
theorem exists_flux_ne_zero (ℓ : ℤ) (e : Fin L) (he : (e : ℕ) = 0) :
    ∃ occ : Fin (L + 1) → Bool, flux (bccjBackground ℓ) occ e ≠ 0 := by
  by_contra! h
  have h0 : Fin.castSucc e = 0 := Fin.ext he
  have h1 := h fun _ ↦ true
  have h2 := h fun _ ↦ false
  rw [flux, gaussFlux_of_val_eq_zero _ e he, h0] at h1 h2
  simp only [charge, HardCoreBoson.chargeOf, bccjBackground] at h1 h2
  simp at h1 h2
  omega

end Schwinger

end LGT

end
