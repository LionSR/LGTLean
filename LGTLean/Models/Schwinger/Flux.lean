/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.HardCoreBoson
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# The flux determined by the Gauss law on an open chain

On an open chain the Gauss law `l_n - l_{n-1} = Q_n` determines the flux on every link from the
charges of the sites: the flux on the link `n` is the sum of the charges of the sites `0, …, n`.
A boundary electric field is part of the charge of the first site. The charges are arbitrary
integers (`LGT.Schwinger.gaussFlux`), so the statements hold for matter with any number of
species; the hard-core bosons of the one-flavour model, with charge the occupation minus a
background charge, are the case `LGT.Schwinger.flux`.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 277–285: with the Gauss law
`L_n - L_{n-1} = ½(σᶻ_n + (-1)^n)`, the electric field is `L_n = ℓ + ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)`.

## Main definitions

* `LGT.Schwinger.gaussFlux` — the flux on a link determined by the charges of the sites.
* `LGT.Schwinger.charge` — the charge of a site in a configuration of occupations.
* `LGT.Schwinger.flux` — the flux determined by a configuration of occupations.

## Main results

* `LGT.Schwinger.gaussFlux_of_val_eq_zero`, `LGT.Schwinger.gaussFlux_of_val_eq_succ`,
  `LGT.Schwinger.eq_gaussFlux_of_gaussLaw` — it is the only solution of the Gauss law.
* `LGT.Schwinger.gaussFlux_hopForward`, `LGT.Schwinger.gaussFlux_hopBackward` — moving a unit of
  charge across the link `e` changes the flux on `e` by one unit and no other flux.
* `LGT.Schwinger.flux_hopForward`, `LGT.Schwinger.flux_hopBackward` — the same for a hop of a
  hard-core boson.
-/

namespace LGT

namespace Schwinger

open HardCoreBoson

variable {L : ℕ}

/-! ### The flux of arbitrary charges -/

/-- The flux on the link `e` determined by the Gauss law from the charges `Q` of the sites: the
sum of the charges of the sites up to the source of `e`.
Source: arXiv:1305.3765v2, lines 279–285. -/
def gaussFlux (Q : Fin (L + 1) → ℤ) (e : Fin L) : ℤ :=
  ∑ k ∈ Finset.Iic (Fin.castSucc e), Q k

/-- The flux on the first link is the charge of the first site. -/
theorem gaussFlux_of_val_eq_zero (Q : Fin (L + 1) → ℤ) (e : Fin L) (h : (e : ℕ) = 0) :
    gaussFlux Q e = Q (Fin.castSucc e) := by
  have hI : Finset.Iic (Fin.castSucc e) = {Fin.castSucc e} := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_castSucc]
    omega
  rw [gaussFlux, hI, Finset.sum_singleton]

/-- **The Gauss law**: the flux on a link is the flux on the previous link plus the charge of the
site between them. -/
theorem gaussFlux_of_val_eq_succ (Q : Fin (L + 1) → ℤ) (e e' : Fin L)
    (h : (e : ℕ) = (e' : ℕ) + 1) :
    gaussFlux Q e = gaussFlux Q e' + Q (Fin.castSucc e) := by
  have hI : Finset.Iic (Fin.castSucc e) =
      insert (Fin.castSucc e) (Finset.Iic (Fin.castSucc e')) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc]
    omega
  have hnot : Fin.castSucc e ∉ Finset.Iic (Fin.castSucc e') := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc]
    omega
  rw [gaussFlux, hI, Finset.sum_insert hnot, gaussFlux, add_comm]

/-- Fluxes that satisfy the Gauss law at the first site and at every interior site are the fluxes
determined by the charges. -/
theorem eq_gaussFlux_of_gaussLaw (Q : Fin (L + 1) → ℤ) (l : Fin L → ℤ)
    (hfirst : ∀ e : Fin L, (e : ℕ) = 0 → l e = Q (Fin.castSucc e))
    (hstep : ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 → l e = l e' + Q (Fin.castSucc e)) :
    l = gaussFlux Q := by
  have key : ∀ n (e : Fin L), (e : ℕ) = n → l e = gaussFlux Q e := by
    intro n
    induction n with
    | zero => exact fun e he ↦ by rw [hfirst e he, gaussFlux_of_val_eq_zero Q e he]
    | succ n ih =>
      intro e he
      have hn : n < L := by omega
      rw [hstep e ⟨n, hn⟩ he, ih ⟨n, hn⟩ rfl, gaussFlux_of_val_eq_succ Q e ⟨n, hn⟩ he]
  exact funext fun e ↦ key _ e rfl

/-- A unit of charge at the site `v` contributes one unit to the flux on every link at or
after `v`. -/
theorem gaussFlux_single (v : Fin (L + 1)) (e : Fin L) :
    gaussFlux (Pi.single v 1) e = if v ≤ Fin.castSucc e then 1 else 0 := by
  simp [gaussFlux, Pi.single_apply]

theorem gaussFlux_add_sub (Q Q₁ Q₂ : Fin (L + 1) → ℤ) (e : Fin L) :
    gaussFlux (Q + Q₁ - Q₂) e = gaussFlux Q e + gaussFlux Q₁ e - gaussFlux Q₂ e := by
  simp [gaussFlux, Finset.sum_add_distrib]

/-- **Moving a unit of charge from the target of the link `e` to its source** raises the flux on
`e` by one and changes no other flux. -/
theorem gaussFlux_hopForward (Q : Fin (L + 1) → ℤ) (e : Fin L) :
    gaussFlux (Q + Pi.single (Fin.castSucc e) 1 - Pi.single (Fin.succ e) 1) =
      Function.update (gaussFlux Q) e (gaussFlux Q e + 1) := by
  funext e'
  rw [gaussFlux_add_sub, gaussFlux_single, gaussFlux_single]
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · have hne' : (e' : ℕ) ≠ e := Fin.val_ne_of_ne he
    simp only [Function.update_of_ne he, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- **Moving a unit of charge from the source of the link `e` to its target** lowers the flux on
`e` by one and changes no other flux. -/
theorem gaussFlux_hopBackward (Q : Fin (L + 1) → ℤ) (e : Fin L) :
    gaussFlux (Q + Pi.single (Fin.succ e) 1 - Pi.single (Fin.castSucc e) 1) =
      Function.update (gaussFlux Q) e (gaussFlux Q e - 1) := by
  funext e'
  rw [gaussFlux_add_sub, gaussFlux_single, gaussFlux_single]
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · have hne' : (e' : ℕ) ≠ e := Fin.val_ne_of_ne he
    simp only [Function.update_of_ne he, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-! ### Hard-core bosons -/

variable (bg : Fin (L + 1) → ℤ)

/-- The charge of the site `k` in the configuration `occ`: its occupation minus its background
charge. -/
def charge (occ : Fin (L + 1) → Bool) (k : Fin (L + 1)) : ℤ :=
  chargeOf (bg k) (occ k)

/-- The flux on the link `e` determined by the Gauss law: the sum of the charges of the sites up
to the source of `e`. Source: arXiv:1305.3765v2, lines 279–285. -/
def flux (occ : Fin (L + 1) → Bool) : Fin L → ℤ :=
  gaussFlux (charge bg occ)

/-- A particle that moves from the site `y` to the empty site `x` carries a unit of charge. -/
theorem charge_hop (occ : Fin (L + 1) → Bool) {x y : Fin (L + 1)} (hxy : x ≠ y)
    (h1 : occ y = true) (h0 : occ x = false) :
    charge bg (Function.update (Function.update occ y false) x true) =
      charge bg occ + Pi.single x 1 - Pi.single y 1 := by
  funext k
  simp only [charge, Pi.sub_apply, Pi.add_apply]
  rcases eq_or_ne k x with rfl | hkx
  · rw [Function.update_self, h0, Pi.single_eq_same, Pi.single_eq_of_ne hxy]
    simp only [chargeOf, Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [Function.update_of_ne hkx, Pi.single_eq_of_ne hkx]
    rcases eq_or_ne k y with rfl | hky
    · rw [Function.update_self, h1, Pi.single_eq_same]
      simp only [chargeOf, Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [Function.update_of_ne hky, Pi.single_eq_of_ne hky]
      omega

/-- Moving a particle from the target of the link `e` to its source raises the flux on `e` by
one and changes no other flux. -/
theorem flux_hopForward (occ : Fin (L + 1) → Bool) (e : Fin L) (h1 : occ (Fin.succ e) = true)
    (h0 : occ (Fin.castSucc e) = false) :
    flux bg (Function.update (Function.update occ (Fin.succ e) false) (Fin.castSucc e) true) =
      Function.update (flux bg occ) e (flux bg occ e + 1) := by
  rw [flux, charge_hop bg occ Fin.castSucc_lt_succ.ne h1 h0, gaussFlux_hopForward, flux]

/-- Moving a particle from the source of the link `e` to its target lowers the flux on `e` by
one and changes no other flux. -/
theorem flux_hopBackward (occ : Fin (L + 1) → Bool) (e : Fin L)
    (h1 : occ (Fin.castSucc e) = true) (h0 : occ (Fin.succ e) = false) :
    flux bg (Function.update (Function.update occ (Fin.castSucc e) false) (Fin.succ e) true) =
      Function.update (flux bg occ) e (flux bg occ e - 1) := by
  rw [flux, charge_hop bg occ Fin.castSucc_lt_succ.ne' h1 h0, gaussFlux_hopBackward, flux]

end Schwinger

end LGT
