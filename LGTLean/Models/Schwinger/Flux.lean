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
occupations of the sites: the flux on the link `n` is the sum of the charges of the sites
`0, …, n`. A boundary electric field is part of the background charge of the first site.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 277–285: with the Gauss law
`L_n - L_{n-1} = ½(σᶻ_n + (-1)^n)`, the electric field is `L_n = ℓ + ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)`.

## Main definitions

* `LGT.Schwinger.charge` — the charge of a site in a configuration of occupations.
* `LGT.Schwinger.flux` — the flux on a link determined by the Gauss law.

## Main results

* `LGT.Schwinger.flux_update` — the change of the flux when one occupation changes.
* `LGT.Schwinger.flux_hopForward`, `LGT.Schwinger.flux_hopBackward` — moving a particle across
  the link `e` changes the flux on `e` by one unit and no other flux.
-/

namespace LGT

namespace Schwinger

open HardCoreBoson

variable {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The charge of the site `k` in the configuration `occ`: its occupation minus its background
charge. -/
def charge (occ : Fin (L + 1) → Bool) (k : Fin (L + 1)) : ℤ :=
  chargeOf (bg k) (occ k)

/-- The flux on the link `e` determined by the Gauss law: the sum of the charges of the sites up
to the source of `e`. Source: arXiv:1305.3765v2, lines 279–285. -/
def flux (occ : Fin (L + 1) → Bool) (e : Fin L) : ℤ :=
  ∑ k ∈ Finset.Iic (Fin.castSucc e), charge bg occ k

theorem chargeOf_true_sub_false (s : ℤ) : chargeOf s true - chargeOf s false = 1 := by
  simp [chargeOf]

theorem chargeOf_false_sub_true (s : ℤ) : chargeOf s false - chargeOf s true = -1 := by
  simp only [chargeOf, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Changing the occupation of the site `v` changes the flux on the links at or after `v` by the
change of the charge of `v`. -/
theorem flux_update (occ : Fin (L + 1) → Bool) (v : Fin (L + 1)) (b : Bool) (e : Fin L) :
    flux bg (Function.update occ v b) e =
      flux bg occ e +
        if v ≤ Fin.castSucc e then chargeOf (bg v) b - chargeOf (bg v) (occ v) else 0 := by
  unfold flux charge
  split_ifs with hv
  · have hmem : v ∈ Finset.Iic (Fin.castSucc e) := Finset.mem_Iic.mpr hv
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun k ↦ chargeOf (bg k) (occ k))
      hmem, Function.update_self]
    have : ∑ k ∈ (Finset.Iic (Fin.castSucc e)).erase v,
        chargeOf (bg k) (Function.update occ v b k) =
        ∑ k ∈ (Finset.Iic (Fin.castSucc e)).erase v, chargeOf (bg k) (occ k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [this]
    ring
  · rw [add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkv : k ≠ v := fun h ↦ hv (h ▸ Finset.mem_Iic.mp hk)
    rw [Function.update_of_ne hkv]

/-- Moving a particle from the target of the link `e` to its source raises the flux on `e` by
one and changes no other flux. -/
theorem flux_hopForward (occ : Fin (L + 1) → Bool) (e : Fin L) (h1 : occ (Fin.succ e) = true)
    (h0 : occ (Fin.castSucc e) = false) :
    flux bg (Function.update (Function.update occ (Fin.succ e) false) (Fin.castSucc e) true) =
      Function.update (flux bg occ) e (flux bg occ e + 1) := by
  funext e'
  have hne : Fin.castSucc e ≠ Fin.succ e := (Fin.castSucc_lt_succ).ne
  rw [flux_update, flux_update, Function.update_of_ne hne, h1, h0]
  rw [chargeOf_true_sub_false, chargeOf_false_sub_true]
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · have hne' : (e' : ℕ) ≠ e := Fin.val_ne_of_ne he
    simp only [Function.update_of_ne he, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- Moving a particle from the source of the link `e` to its target lowers the flux on `e` by
one and changes no other flux. -/
theorem flux_hopBackward (occ : Fin (L + 1) → Bool) (e : Fin L)
    (h1 : occ (Fin.castSucc e) = true) (h0 : occ (Fin.succ e) = false) :
    flux bg (Function.update (Function.update occ (Fin.castSucc e) false) (Fin.succ e) true) =
      Function.update (flux bg occ) e (flux bg occ e - 1) := by
  funext e'
  have hne : Fin.succ e ≠ Fin.castSucc e := (Fin.castSucc_lt_succ).ne'
  rw [flux_update, flux_update, Function.update_of_ne hne, h1, h0]
  rw [chargeOf_true_sub_false, chargeOf_false_sub_true]
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · have hne' : (e' : ℕ) ≠ e := Fin.val_ne_of_ne he
    simp only [Function.update_of_ne he, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

end Schwinger

end LGT
