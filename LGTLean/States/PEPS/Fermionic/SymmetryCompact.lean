/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLatticeSymmetry
import LGTLean.States.PEPS.Fermionic.GaugedCompact
import LGTLean.States.PEPS.Fermionic.Symmetry

/-!
# Symmetries of the gauged states for a compact gauge group

For a symmetry `(φ, α, W)` of fermionic projected entangled pair states
(`LGT.FermionicPEPS.IsSymmetry`) with `α` an automorphism of the compact gauge group, the operator
`(S Ψ)(φ𝒢) = Λ(W) Ψ(𝒢)` on `L²(G^E; Λ)` carries the gauged state of `T` to a multiple of that of
`T'` (`LGT.FermionicPEPS.IsSymmetry.latticeOp_gaugedStateL2`), and the physical part of `S` carries
the states with the virtual modes projected out to each other
(`LGT.FermionicPEPS.IsSymmetry.latticeOp_projectedState`). For unitary `W` the probability density
of the gauge field is carried along (`LGT.FermionicPEPS.IsSymmetry.density_mapConfig`).

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 1312–1350 and
1472–1505.
-/

open Matrix MeasureTheory ManyBody.FibreL2
open scoped ENNReal

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock
open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {Λ Λ' : Lattice V E} {Dm Dm' : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout Dout' : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din Din' : ∀ e, G →* Matrix (s e) (s e) ℂ}
  (φ : Λ.Iso Λ') (α : G ≃ₜ* G)

/-- **The operator of a lattice symmetry** on the fermions and the gauge field:
`(S Ψ)(φ𝒢) = Λ(W) Ψ(𝒢)`. Source: arXiv:1507.08837, lines 1312–1350. -/
def latticeOp (W : Matrix (Mode n r s) (Mode n r s) ℂ) :
    Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ]
      Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) :=
  constOp _ (LinearMap.toContinuousLinearMap (secondQ W)) *
    CompactGroup.configOp μ φ α (Fock (Mode n r s))

theorem latticeOp_toLp (W : Matrix (Mode n r s) (Mode n r s) ℂ)
    {ψ : (E → G) → Fock (Mode n r s)} (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    latticeOp μ φ α W (hψ.toLp ψ) =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ secondQ W (ψ ((φ.configEquiv α.toMulEquiv).symm g)) := by
  filter_upwards [coeFn_constOp (LinearMap.toContinuousLinearMap (secondQ W))
    (CompactGroup.configOp μ φ α (Fock (Mode n r s)) (hψ.toLp ψ)),
    CompactGroup.configOp_toLp μ φ α hψ] with g h1 h2
  exact h1.trans (congrArg (secondQ W) h2)

/-- Families related by `Λ(W) ψ(𝒢) = c ψ'(φ𝒢)` are carried to each other. -/
private theorem latticeOp_eq_smul {W : Matrix (Mode n r s) (Mode n r s) ℂ}
    {ψ ψ' : (E → G) → Fock (Mode n r s)} (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ))
    (hψ' : MemLp ψ' 2 (Measure.pi fun _ : E ↦ μ)) {c : ℂ}
    (h : ∀ g, secondQ W (ψ g) = c • ψ' (φ.mapConfig α.toMulEquiv g)) :
    latticeOp μ φ α W (hψ.toLp ψ) = c • hψ'.toLp ψ' := by
  refine Lp.ext ?_
  filter_upwards [latticeOp_toLp μ φ α W hψ, Lp.coeFn_smul c (hψ'.toLp ψ'), hψ'.coeFn_toLp]
    with g h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, h]
  exact congrArg (c • ψ' ·) ((φ.configEquiv α.toMulEquiv).apply_symm_apply g)

variable {T : FermionicPEPS Λ Dm Dout Din} {T' : FermionicPEPS Λ' Dm' Dout' Din'}
  {W : Matrix (Mode n r s) (Mode n r s) ℂ} {a : V → ℂ} {b : E → ℂ} {φ α}

namespace IsSymmetry

/-- **A symmetry carries the gauged states to each other**: `S |Ψ⟩ = ∏_x a(x) ∏_e b(e) |Ψ'⟩`.
Source: arXiv:1507.08837, lines 1472–1505. -/
theorem latticeOp_gaugedStateL2 (hW : IsSymmetry φ (α.toMulEquiv : G →* G) T T' W a b)
    (hDout : ∀ e, Continuous (Dout e)) (hDout' : ∀ e, Continuous (Dout' e)) :
    latticeOp μ φ α W (T.gaugedStateL2 μ hDout) =
      ((∏ e, b e) * ∏ x, a x) • T'.gaugedStateL2 μ hDout' :=
  latticeOp_eq_smul μ φ α _ _ hW.secondQ_backgroundState

/-- **A symmetry carries the gauged states with the virtual modes projected out to each other**, by
its part on the physical modes and the gauge field. Source: arXiv:1507.08837, lines 1472–1505. -/
theorem latticeOp_projectedState {P : Matrix (Σ x, n x) (Σ x, n x) ℂ}
    {Q : Matrix ((Σ e, r e) ⊕ (Σ e, s e)) ((Σ e, r e) ⊕ (Σ e, s e)) ℂ}
    (hW : IsSymmetry φ (α.toMulEquiv : G →* G) T T' (fromBlocks P 0 0 Q) a b)
    (hDout : ∀ e, Continuous (Dout e)) (hDout' : ∀ e, Continuous (Dout' e)) :
    latticeOp μ φ α (fromBlocks P 0 0 1)
        ((T.memLp_projectedState μ hDout 2).toLp T.projectedState) =
      ((∏ e, b e) * ∏ x, a x) • (T'.memLp_projectedState μ hDout' 2).toLp T'.projectedState :=
  latticeOp_eq_smul μ φ α _ _ hW.secondQ_projectedState

/-- **The probability density of the gauge field is carried along** by a unitary change of modes:
`p'(φ𝒢) = p(𝒢)`. -/
theorem density_mapConfig (hW : IsSymmetry φ (α.toMulEquiv : G →* G) T T' W a b)
    (hU : Wᴴ * W = 1) (ha : ∀ x, a x ≠ 0) (hb : ∀ e, b e ≠ 0) (g : E → G) :
    density (Measure.pi fun _ : E ↦ μ) T'.backgroundState (φ.mapConfig α.toMulEquiv g) =
      density (Measure.pi fun _ : E ↦ μ) T.backgroundState g := by
  set c : ℂ := (∏ e, b e) * ∏ x, a x with hc
  have hc0 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hb e)
      (Finset.prod_ne_zero_iff.mpr fun x _ ↦ ha x)))
  have h : ∀ g, ‖T.backgroundState g‖ ^ 2 =
      ‖c‖ ^ 2 * ‖T'.backgroundState (φ.mapConfig α.toMulEquiv g)‖ ^ 2 := fun g ↦ by
    rw [← mul_pow, ← norm_smul, ← hW.secondQ_backgroundState,
      norm_apply_eq_of_fockInner fun u v ↦ fockInner_secondQ_secondQ hU u v]
  have hint : ∫ g, ‖T'.backgroundState (φ.mapConfig α.toMulEquiv g)‖ ^ 2
      ∂(Measure.pi fun _ : E ↦ μ) = ∫ g, ‖T'.backgroundState g‖ ^ 2 ∂Measure.pi fun _ : E ↦ μ :=
    CompactGroup.integral_mapConfig μ φ α fun g ↦ ‖T'.backgroundState g‖ ^ 2
  rw [density, density, h, ← hint]
  simp only [h, integral_const_mul]
  exact (mul_div_mul_left _ _ hc0).symm

end IsSymmetry

end FermionicPEPS

end LGT

end
