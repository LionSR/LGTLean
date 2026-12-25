/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.PlaquetteCoefficient
import LGTLean.Gauge.Lattices.SquareTorusSeparation
import LGTLean.Realization.SmallCouplingLoops

/-!
# The plaquette expectation value of the pure gauge `SU(2)` state is `z⁴/2`

For the state of arXiv:1607.08115 with `t = x = 0` on the torus `L × L`, `L ≥ 3`, with a staggering
of the vertices, that is, with `L` even, the first correction to the vacuum is
`(z⁴/4) Σ_P tr 𝒢(P)` (`LGT.PlaquetteExpansion.exists_norm_projectedState_sub_le`). The traces of the
plaquettes are orthonormal for the Haar measure, and so

`⟨W_P⟩ = ⟨ψ|W_P|ψ⟩ / ⟨ψ|ψ⟩ = z⁴/2 + O(z⁵)`

for every plaquette and real `z` (`LGT.PlaquetteExpansion.expect_wilsonLoop_isBigO`). This is the
value of the source, `⟨W(P)⟩ ≈ z⁴/2`, lines 1577–1583; the source obtains it from an expansion
around one plaquette. For complex `z` the value is `Re(z⁴)/2`.

## Main results

* `LGT.PlaquetteExpansion.expect_wilsonLoop_isBigO` — the expansion of the plaquette.
-/

open Matrix MeasureTheory Asymptotics Topology ManyBody.FibreL2
open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace PlaquetteExpansion

open FermionFock FermionicPEPS FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps
  SquareTorus
open scoped FermionFock

/-! ### The character of the doublet -/

theorem doublet_eq_wignerHom : doublet = wignerHom 1 :=
  MonoidHom.ext fun g ↦ (wigner_spinHalf g.val).symm

/-- The commutant of the doublet consists of the scalars. -/
theorem mem_range_scalar_of_forall_doublet (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ g, doublet g * X = X * doublet g) : X ∈ Set.range (scalar (Fin 2)) := by
  rw [doublet_eq_wignerHom] at h
  exact mem_range_scalar_of_forall_wignerHom 1 X h

theorem exists_doublet_ne_one : ∃ g, doublet g ≠ 1 := by
  refine ⟨⟨-1, mem_specialUnitaryGroup_iff.mpr ⟨by simp [mem_unitaryGroup_iff], by
    rw [det_neg, det_one]; norm_num⟩⟩,
    fun h ↦ ?_⟩
  have h1 := congrFun (congrFun h 0) 0
  norm_num [doublet] at h1

/-- The character of the doublet is real. -/
theorem conj_trace_doublet (g : SU2) : conj (doublet g).trace = (doublet g).trace := by
  have h := doublet_mem_unitaryGroup g
  rw [mem_unitaryGroup_iff] at h
  exact (trace_conjTranspose _).symm.trans
    (trace_inv (A := doublet g) (B := (doublet g)ᴴ) g.property.2 h)

/-- The character of the doublet is normalized: `∫ (tr g)² dg = 1`. -/
theorem integral_trace_doublet_mul_self :
    ∫ g, (doublet g).trace * (doublet g).trace ∂haarSU2 = 1 := by
  have hi : ∀ i j, Integrable (fun g ↦ doublet g i i * star (doublet g j j)) haarSU2 := fun i j ↦
    ((continuous_doublet.matrix_elem _ _).mul
      (continuous_doublet.matrix_elem _ _).star).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h : ∀ g, (doublet g).trace * (doublet g).trace =
      ∑ i, ∑ j, doublet g i i * star (doublet g j j) := fun g ↦ by
    conv_lhs => enter [2]; rw [← conj_trace_doublet g]
    simp only [Matrix.trace, map_sum, Finset.sum_mul_sum, diag_apply, starRingEnd_apply]
  simp only [h]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp only [integral_finsetSum _ fun j _ ↦ hi _ j,
    CompactGroup.integral_mul_star_self_of_forall_commute continuous_doublet
      doublet_mem_unitaryGroup mem_range_scalar_of_forall_doublet]
  simp

variable {L : ℕ} [NeZero L] {even : ZMod L × ZMod L → Prop} [DecidablePred even]

/-- **The plaquette expectation value at small `z`**: for `t = x = 0`,
`⟨W_P⟩ = Re(z⁴)/2 + O(|z|⁵)` for every plaquette of the torus, in particular `z⁴/2 + O(z⁵)` for real
`z`. Source: arXiv:1607.08115, lines 1572–1583. -/
theorem expect_wilsonLoop_isBigO
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (hL : 3 ≤ L)
    (η : ℂ) (x : ZMod L × ZMod L) :
    (fun z : ℂ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop
            (squarePlaquette x))
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState) -
      ((z ^ 4).re / 2 : ℝ)) =O[𝓝 0] fun z ↦ ‖z‖ ^ 5 := by
  obtain ⟨C, hC⟩ := exists_norm_projectedState_sub_le hbip hL η
  have hone : ‖(1 : Fock (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))‖ = 1 := by
    have h := coe_norm_sq_eq_fockInner (1 : Fock (Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))
    rw [fockInner_one_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)
  have main := CompactGroup.isBigO_integral_trace_holonomy_density haarSU2 continuous_doublet
    doublet_mem_unitaryGroup mem_range_scalar_of_forall_doublet exists_doublet_ne_one
    (fun x : ZMod L × ZMod L ↦ squarePlaquette x)
    (fun x ↦ ⟨_, count_linkList_squarePlaquette (by lia) x⟩)
    (fun _ _ h ↦ exists_separating_link_squarePlaquette hL h)
    (ψ := fun z ↦ (torusState hbip η 0 0 z).projectedState)
    (fun z ↦ ((torusState hbip η 0 0 z).memLp_projectedState haarSU2
      (fun _ ↦ continuous_stagger_doublet _) 2).aestronglyMeasurable) hone
    (c := 1 / 8) (k := 4) (by norm_num) (C := C)
    (fun z hz g ↦ by
      refine le_of_eq_of_le ?_ (hC g z hz)
      simp only [conj_trace_doublet, ← two_mul, ← Finset.mul_sum]
      congr 4
      ring) x
  refine main.congr_left fun z ↦ ?_
  rw [CompactGroup.expect_wilsonLoop, integral_trace_doublet_mul_self]
  congr 1
  have h : (1 / 8 * z ^ 4 : ℂ).re = 1 / 8 * (z ^ 4).re := by
    rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [h]
  push_cast
  ring

end PlaquetteExpansion

end LGT

end
