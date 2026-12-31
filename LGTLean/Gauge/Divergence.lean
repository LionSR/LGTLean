/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel

/-!
# The divergence of a flux

A flux on the links of a lattice with values in an additive commutative group `X` is a function
`l : E → X`; its divergence at a vertex is the flux leaving the vertex minus the flux entering it.
For `X = ℤ` and the flux basis of a `U(1)` theory it is the electric part of the Gauss law; for
`X = ZMod N` it is the exponent of the `ℤ_N` Gauss law `G_n = Π_{l+} P†_{l+} Π_{l-} P_{l-}`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 749–752 (`div_n L`
in the Abelian Gauss law) and lines 871–884 (the `ℤ_N` Gauss law).

## Main definitions

* `LGT.Lattice.divergence` — the flux leaving a vertex minus the flux entering it.
* `LGT.Lattice.divergenceFinsupp` — the same for a flux on finitely many links of a lattice that
  may be infinite.

## Main results

* `LGT.Lattice.divergence_add`, `LGT.Lattice.divergence_sub` — the divergence is additive.
* `LGT.Lattice.divergence_sum`, `LGT.Lattice.divergence_zsmul` — the divergence is linear.
* `LGT.Lattice.divergence_zsmul_right` — the divergence of `e ↦ k e • a` is `div k • a`.
* `LGT.Lattice.divergence_single` — the divergence of a flux on one link.
* `LGT.Lattice.Path.divergence_flow` — the divergence of the flow of a path is one at its start
  and minus one at its end.
* `LGT.Lattice.sum_zsmul_divergence` — summation by parts: `Σ_v φ v • div_v l` is the sum of
  `l e` against the change of `φ` along the links.
-/

namespace LGT

/-- The occupation number of a vertex or link as an integer. -/
def FluxMatter.occNum {V : Type*} (occ : V → Bool) (v : V) : ℤ :=
  if occ v then 1 else 0

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E) [DecidableEq V] [Fintype E] {X : Type*}
  [AddCommGroup X]

/-- **The divergence of a flux** at a vertex: the flux leaving it minus the flux entering it. In
the flux basis it is the electric part of the Gauss law, `div_n L` of arXiv:1503.02312v2,
lines 749–752. -/
def divergence (l : E → X) (v : V) : X :=
  (∑ e, if Λ.src e = v then l e else 0) - ∑ e, if Λ.dst e = v then l e else 0

variable {Λ}

theorem sum_ite_add (P : E → Prop) [DecidablePred P] (l k : E → X) :
    (∑ e, if P e then (l + k) e else 0) =
      (∑ e, if P e then l e else 0) + ∑ e, if P e then k e else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

theorem sum_ite_neg (P : E → Prop) [DecidablePred P] (l : E → X) :
    (∑ e, if P e then (-l) e else 0) = -∑ e, if P e then l e else 0 := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- The divergence is additive. -/
theorem divergence_add (l k : E → X) (v : V) :
    Λ.divergence (l + k) v = Λ.divergence l v + Λ.divergence k v := by
  simp only [divergence, sum_ite_add]
  abel

theorem divergence_neg (l : E → X) (v : V) : Λ.divergence (-l) v = -Λ.divergence l v := by
  simp only [divergence, sum_ite_neg]
  abel

theorem divergence_sub (l k : E → X) (v : V) :
    Λ.divergence (l - k) v = Λ.divergence l v - Λ.divergence k v := by
  rw [sub_eq_add_neg, divergence_add, divergence_neg, sub_eq_add_neg]

@[simp]
theorem divergence_zero (v : V) : Λ.divergence (0 : E → X) v = 0 := by
  simp [divergence]

/-- The divergence of a finite sum of fluxes is the sum of the divergences. -/
theorem divergence_sum {ι : Type*} (s : Finset ι) (l : ι → E → X) (v : V) :
    Λ.divergence (∑ i ∈ s, l i) v = ∑ i ∈ s, Λ.divergence (l i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, divergence_add, ih, Finset.sum_insert hi]

/-- The divergence commutes with integer multiples. -/
theorem divergence_zsmul (n : ℤ) (l : E → X) (v : V) :
    Λ.divergence (n • l) v = n • Λ.divergence l v := by
  simp only [divergence, smul_sub, Finset.smul_sum, smul_ite, smul_zero, Pi.smul_apply]

/-- The divergence of the flux `e ↦ k e • a`, an integer flux times a fixed element of `X`. -/
theorem divergence_zsmul_right (k : E → ℤ) (a : X) (v : V) :
    Λ.divergence (fun e ↦ k e • a) v = Λ.divergence k v • a := by
  simp only [divergence, sub_smul, Finset.sum_smul, ite_smul, zero_smul]

/-- The divergence of a flux `a` on one link: `a` at its source, minus `a` at its target. -/
theorem divergence_single [DecidableEq E] (e : E) (a : X) (v : V) :
    Λ.divergence (Pi.single e a) v =
      (if Λ.src e = v then a else 0) - if Λ.dst e = v then a else 0 := by
  rw [divergence, Finset.sum_eq_single e (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, ite_self])
    (by simp), Finset.sum_eq_single e (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, ite_self])
    (by simp), Pi.single_eq_same]

/-- The divergence of the flow of a path: one at its start, minus one at its end. -/
theorem Path.divergence_flow [DecidableEq E] {x y : V} (p : Λ.Path x y) (v : V) :
    Λ.divergence p.flow v = (if x = v then 1 else 0) - if y = v then 1 else 0 :=
  p.div_flow v

/-- The flow of a closed path has no divergence. -/
theorem Path.divergence_flow_loop [DecidableEq E] {x : V} (p : Λ.Path x x) (v : V) :
    Λ.divergence p.flow v = 0 :=
  p.div_flow_loop v

/-- **Summation by parts**: `Σ_v φ v • div_v l = Σ_e (φ (src e) - φ (dst e)) • l e`, the sum over a
finite set of vertices that contains the ends of all links. -/
theorem sum_mem_zsmul_divergence (l : E → X) (φ : V → ℤ) (s : Finset V)
    (hs : ∀ e, Λ.src e ∈ s ∧ Λ.dst e ∈ s) :
    ∑ v ∈ s, φ v • Λ.divergence l v = ∑ e, (φ (Λ.src e) - φ (Λ.dst e)) • l e := by
  simp only [divergence, smul_sub, Finset.smul_sum, smul_ite, smul_zero, Finset.sum_sub_distrib,
    sub_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e ↦ if Λ.dst e = v then φ v • l e else 0)]
  simp [Finset.sum_ite_eq, hs]

/-- **Summation by parts** over all vertices. -/
theorem sum_zsmul_divergence [Fintype V] (l : E → X) (φ : V → ℤ) :
    ∑ v, φ v • Λ.divergence l v = ∑ e, (φ (Λ.src e) - φ (Λ.dst e)) • l e :=
  sum_mem_zsmul_divergence l φ _ fun _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- The divergences of a flux sum to zero over all vertices. -/
theorem sum_divergence [Fintype V] (l : E → X) : ∑ v, Λ.divergence l v = 0 := by
  have h := sum_zsmul_divergence (Λ := Λ) l fun _ ↦ 1
  simp only [one_smul, sub_self, zero_smul, Finset.sum_const_zero] at h
  exact h

/-! ### Fluxes on finitely many links -/

section Finsupp

omit [Fintype E]

variable (Λ) in
/-- **The divergence at a vertex of a flux on finitely many links** of a lattice that may be
infinite: the flux leaving the vertex minus the flux entering it. On a finite lattice it is
`LGT.Lattice.divergence` (`LGT.Lattice.divergenceFinsupp_eq_divergence`). -/
noncomputable def divergenceFinsupp (v : V) : (E →₀ X) →+ X :=
  Finsupp.liftAddHom fun e ↦
    (if Λ.src e = v then AddMonoidHom.id X else 0) - if Λ.dst e = v then AddMonoidHom.id X else 0

@[simp]
theorem divergenceFinsupp_single (v : V) (e : E) (m : X) :
    Λ.divergenceFinsupp v (Finsupp.single e m) =
      (if Λ.src e = v then m else 0) - if Λ.dst e = v then m else 0 := by
  rw [divergenceFinsupp, Finsupp.liftAddHom_apply_single, AddMonoidHom.sub_apply]
  split_ifs <;> rfl

theorem divergenceFinsupp_apply (v : V) (l : E →₀ X) :
    Λ.divergenceFinsupp v l =
      l.sum fun e m ↦ (if Λ.src e = v then m else 0) - if Λ.dst e = v then m else 0 := by
  conv_lhs => rw [← l.sum_single, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ divergenceFinsupp_single v e _

theorem divergenceFinsupp_eq_divergence [Fintype E] (v : V) (l : E →₀ X) :
    Λ.divergenceFinsupp v l = Λ.divergence l v := by
  rw [divergenceFinsupp_apply, Finsupp.sum_fintype _ _ (by simp), divergence,
    ← Finset.sum_sub_distrib]

end Finsupp

end Lattice

end LGT
