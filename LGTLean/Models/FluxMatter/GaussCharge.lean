/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The occupation that the Gauss law determines from the fluxes

For integer flux and matter of charge `occ v - s v` at the vertex `v`, the Gauss law at `v`
reads `occ v - s v = (flux leaving v) - (flux entering v)`. It determines the occupation of
every vertex from the fluxes: `occ v` is the Gauss charge
`G(v) = Σ_{src e = v} l e - Σ_{dst e = v} l e + s v`.

Source: Zohar and Cirac, arXiv:1905.00652v2, lines 119–148 and 299–326: the divergence
`D(x) = Σ_i (E(x, i) - E(x - e_i, i))`, `G = D + s` (`Gdef`) and the Gauss law `G |ψ⟩ = n |ψ⟩`
(`GaussG`).

## Main definitions

* `LGT.FluxMatter.gaussCharge` — the Gauss charge of a vertex in a configuration of fluxes.

## Main results

* `LGT.FluxMatter.gaussCharge_update` — changing the flux on a link by `k` changes the Gauss
  charge by `k` at its source and by `-k` at its target.
-/

namespace LGT

namespace FluxMatter

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

/-- The Gauss charge of the vertex `v` in the configuration `l` of fluxes: the flux leaving `v`
minus the flux entering it, plus the background charge. The Gauss law says that it is the
occupation of `v`. Source: arXiv:1905.00652v2, `Gdef`. -/
def gaussCharge (l : E → ℤ) (v : V) : ℤ :=
  ∑ e, (if Λ.src e = v then l e else 0) - ∑ e, (if Λ.dst e = v then l e else 0) + s v

theorem sum_ite_update [DecidableEq E] (P : E → Prop) [DecidablePred P] (l : E → ℤ) (e : E)
    (k : ℤ) :
    ∑ e', (if P e' then Function.update l e (l e + k) e' else 0) =
      ∑ e', (if P e' then l e' else 0) + if P e then k else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase _ (fun e' ↦ if P e' then l e' else 0) (Finset.mem_univ e),
    Function.update_self]
  have h : ∑ e' ∈ Finset.univ.erase e, (if P e' then Function.update l e (l e + k) e' else 0) =
      ∑ e' ∈ Finset.univ.erase e, (if P e' then l e' else 0) :=
    Finset.sum_congr rfl fun e' he' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [h]
  split_ifs <;> ring

/-- Changing the flux on the link `e` by `k` changes the Gauss charge by `k` at the source of
`e` and by `-k` at its target. -/
theorem gaussCharge_update [DecidableEq E] (l : E → ℤ) (e : E) (k : ℤ) (v : V) :
    gaussCharge Λ s (Function.update l e (l e + k)) v =
      gaussCharge Λ s l v + (if Λ.src e = v then k else 0) - if Λ.dst e = v then k else 0 := by
  simp only [gaussCharge, sum_ite_update]
  ring

end FluxMatter

end LGT
