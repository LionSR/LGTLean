/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.Defs
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Bond projectors of fermionic projected entangled pair states

The source projects the virtual modes of a link onto a maximally entangled state with the
unnormalized projector `ω = V Ω V†`, where `Ω` is the projector onto the empty state of the link
and `V = exp(B_{kl} c†_k c†_l)`, and asks for the invariance under conjugation

`Dout_e(g) Din_e(g) ω (Dout_e(g) Din_e(g))⁻¹ = ω` (`translink`).

The covariance of the state in a background field needs `ω Dout_e(g) Din_e(g) = ω`. For an
operator of the form `V Ω W` with `Ω V Ω = Ω` this follows from `translink`: the transformation `R`
fixes the empty state, `Ω R = Ω`, so that `Ω ω = Ω W` gives `Ω W R = Ω ω R = Ω R ω = Ω ω = Ω W`,
and `ω R = V Ω W R = ω`. No determinant or phase appears because the transformation of the modes
is the second quantization of a matrix, which fixes the vacuum.

`Ω V Ω = Ω` holds for `V = e^q` with a nilpotent `q` that has a creation operator of the link to
the left of every term, as for `q = Σ B_{kl} c†_k c†_l`
(`LGT.FermionFock.emptyProj_mul_exp`).

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, `translink`, lines 131–140; Zohar, Wahl,
Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `Hdef`, `Vdef`, `projectors` and Statement 2
(lines 290–312, 363–393).

## Main definitions

* `LGT.FermionicPEPS.bondProjector` — `ω = V Ω W` on the virtual modes of a link.

## Main results

* `LGT.FermionicPEPS.bondProjector_mul_linkAct` — `translink` implies
  `ω Dout_e(g) Din_e(g) = ω`.
* `LGT.FermionicPEPS.ofBondProjectors` — the fermionic projected entangled pair state of bond
  projectors satisfying `translink`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`Ω e^q = Ω`** for a nilpotent `q` with `Ω q = 0`. -/
theorem emptyProj_mul_exp {S : Set n} {q : Module.End ℂ (Fock n)} (hq : IsNilpotent q)
    (h : emptyProj S * q = 0) : emptyProj S * IsNilpotent.exp q = emptyProj S := by
  obtain ⟨k, hk⟩ := hq
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk), Finset.sum_range_succ',
    mul_add, Finset.mul_sum, Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]

omit [Fintype n] in
/-- The exponential of an even operator of `S` is an even operator of `S`. -/
theorem exp_mem_evenModeAlgebra {S : Set n} {q : Module.End ℂ (Fock n)}
    (hq : q ∈ evenModeAlgebra S) : IsNilpotent.exp q ∈ evenModeAlgebra S := by
  rw [IsNilpotent.exp]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  exact Subalgebra.smul_mem _ (pow_mem hq i) _

/-- An operator `ω = V Ω W` with `Ω V Ω = Ω` that commutes with an operator `R` fixing the empty
state, `Ω R = R Ω = Ω`, absorbs `R`. -/
theorem mul_eq_self_of_commute {A : Type*} [Ring A] {Ω V W R : A} (hV : Ω * V * Ω = Ω)
    (hR : Ω * R = Ω) (h : Commute R (V * Ω * W)) : V * Ω * W * R = V * Ω * W := by
  have h1 : Ω * (V * Ω * W) = Ω * W := by
    rw [← mul_assoc, ← mul_assoc, hV]
  have h2 : Ω * W * R = Ω * W := by
    rw [← h1, mul_assoc, ← h.eq, ← mul_assoc, hR]
  rw [mul_assoc V, mul_assoc V, h2]

end FermionFock

open FermionFock

namespace FermionicPEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]

/-- **The bond projector `ω(e) = X Ω(e) Y`** on the virtual modes of the link `e`, with `Ω(e)`
the projector onto the empty state of the link; in the source `Y = X†`. Source:
arXiv:1710.11013, lines 131–134. -/
def bondProjector (e : E) (X Y : Module.End ℂ (Fock (Mode n r s))) :
    Module.End ℂ (Fock (Mode n r s)) :=
  X * emptyProj (linkModes e) * Y

theorem bondProjector_mem {e : E} {X Y : Module.End ℂ (Fock (Mode n r s))}
    (hX : X ∈ evenModeAlgebra (linkModes e)) (hY : Y ∈ evenModeAlgebra (linkModes e)) :
    bondProjector e X Y ∈ evenModeAlgebra (linkModes e) :=
  mul_mem (mul_mem hX (emptyProj_mem_evenModeAlgebra _)) hY

variable (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) (Din : ∀ e, G →* Matrix (s e) (s e) ℂ)

/-- The transformation of the virtual modes of a link fixes its empty state. -/
theorem emptyProj_mul_linkAct (e : E) (g : G) :
    emptyProj (linkModes e) * linkAct (n := n) Dout Din e g = emptyProj (linkModes e) := by
  refine emptyProj_mul_secondQ (isOneOn_localMatrix (fun _ _ _ ↦ rfl) ?_ ?_)
  all_goals
    intro e' i h
    have he : e' ≠ e := fun h' ↦ h (congrArg some h')
    simp [he]

theorem linkAct_mul_linkAct (e : E) (g h : G) :
    linkAct (n := n) Dout Din e g * linkAct Dout Din e h = linkAct Dout Din e (g * h) := by
  rw [linkAct, linkAct, linkAct, map_mul (Dout e), map_mul (Din e), ← map_mul modeAct]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact mul_one _
  · exact (Pi.mulSingle_mul (f := fun e ↦ Matrix (r e) (r e) ℂ) e _ _).symm
  · exact (Pi.mulSingle_mul (f := fun e ↦ Matrix (s e) (s e) ℂ) e _ _).symm

theorem linkAct_one (e : E) : linkAct (n := n) Dout Din e 1 = 1 := by
  simp only [linkAct, map_one, Pi.mulSingle_one]
  exact map_one modeAct

/-- **`translink` implies `ω(e) Dout_e(g) Din_e(g) = ω(e)`**, for a bond projector with
`Ω X Ω = Ω`: the projector annihilates the non-singlets of the link. Source:
arXiv:1710.11013, `translink`, lines 134–140. -/
theorem bondProjector_mul_linkAct {e : E} {X Y : Module.End ℂ (Fock (Mode n r s))}
    (hX : emptyProj (linkModes e) * X * emptyProj (linkModes e) = emptyProj (linkModes e))
    {g : G} (h : linkAct Dout Din e g * bondProjector e X Y * linkAct Dout Din e g⁻¹ =
      bondProjector e X Y) :
    bondProjector e X Y * linkAct Dout Din e g = bondProjector e X Y := by
  refine mul_eq_self_of_commute hX (emptyProj_mul_linkAct Dout Din e g) ?_
  change _ * bondProjector e X Y = bondProjector e X Y * _
  conv_rhs => rw [← h]
  rw [mul_assoc _ _ (linkAct Dout Din e g), linkAct_mul_linkAct, inv_mul_cancel, linkAct_one,
    mul_one]

variable {Dout Din}

/-- **The fermionic projected entangled pair state of bond projectors** `ω(e) = X_e Ω(e) Y_e`
satisfying the symmetry condition `translink` of the source, and of even invariant vertex
operators. Source: arXiv:1710.11013, lines 116–145. -/
def ofBondProjectors {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
    (A : V → Module.End ℂ (Fock (Mode n r s)))
    (hA : ∀ x, A x ∈ evenModeAlgebra (vertexModes Λ x))
    (transver : ∀ x g,
      virtualGauge Λ Dm Dout Din x g * A x * virtualGauge Λ Dm Dout Din x g⁻¹ = A x)
    (X Y : E → Module.End ℂ (Fock (Mode n r s)))
    (hXm : ∀ e, X e ∈ evenModeAlgebra (linkModes e))
    (hYm : ∀ e, Y e ∈ evenModeAlgebra (linkModes e))
    (hX : ∀ e, emptyProj (linkModes e) * X e * emptyProj (linkModes e) =
      emptyProj (linkModes e))
    (translink : ∀ e g, linkAct Dout Din e g * bondProjector e (X e) (Y e) *
      linkAct Dout Din e g⁻¹ = bondProjector e (X e) (Y e)) :
    FermionicPEPS Λ Dm Dout Din where
  A := A
  A_mem := hA
  A_invariant x g := by
    change _ * A x = A x * _
    conv_rhs => rw [← transver x g]
    rw [mul_assoc _ _ (virtualGauge Λ Dm Dout Din x g), virtualGauge_mul_virtualGauge,
      inv_mul_cancel, virtualGauge_one, mul_one]
  ω e := bondProjector e (X e) (Y e)
  ω_mem e := bondProjector_mem (hXm e) (hYm e)
  ω_mul_linkAct e g := bondProjector_mul_linkAct Dout Din (hX e) (translink e g)

end FermionicPEPS

end LGT

end
