/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Models.YangMills.LoopPairsSU2

/-!
# The permutations of the axes of the torus

A permutation `σ` of the directions permutes the points `x ↦ x ∘ σ⁻¹`, the links
(`LGT.YangMills.axisLinks`) and the plaquettes (`LGT.YangMills.axisPlaquettes`) of the hypercubic
torus with equal periods. A plaquette goes to the image, or to the image with the opposite
orientation if `σ` changes the order of its two directions. For `SU(2)` the trace of a loop does not
depend on the orientation, so the permutation maps `tr U_p` to `tr U_{σ p}`
(`LGT.YangMills.IsLinkBasis.relabelL2_axisLinks_loopOperator`) and commutes with the Hamiltonian, if
all plaquettes have the same coupling (`LGT.YangMills.IsLinkBasis.relabelL2_axisLinks_energy`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {L D : ℕ}

/-- The permutation of the points of the torus. -/
def axisSites (L : ℕ) (σ : Equiv.Perm (Fin D)) : Equiv.Perm (Fin D → ZMod L) :=
  Equiv.arrowCongr σ (Equiv.refl _)

/-- The permutation of the links of the torus. -/
def axisLinks (L : ℕ) (σ : Equiv.Perm (Fin D)) : Equiv.Perm ((Fin D → ZMod L) × Fin D) :=
  Equiv.prodCongr (axisSites L σ) σ

/-- The image of a pair of directions, in the increasing order. -/
def axisPair (σ : Equiv.Perm (Fin D)) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    {μν : Fin D × Fin D // μν.1 < μν.2} :=
  if h : σ q.val.1 < σ q.val.2 then ⟨(σ q.val.1, σ q.val.2), h⟩ else
    ⟨(σ q.val.2, σ q.val.1),
      lt_of_le_of_ne (not_lt.1 h) fun h' ↦ q.property.ne (σ.injective h').symm⟩

theorem axisPair_symm (σ : Equiv.Perm (Fin D)) (q : {μν : Fin D × Fin D // μν.1 < μν.2}) :
    axisPair σ⁻¹ (axisPair σ q) = q := by
  obtain ⟨⟨μ, ν⟩, h⟩ := q
  dsimp only at h
  by_cases h1 : σ μ < σ ν
  · simp [axisPair, h1, h]
  · simp [axisPair, h1, h, h.not_gt]

/-- The permutation of the pairs of directions. -/
def axisDirections (σ : Equiv.Perm (Fin D)) :
    Equiv.Perm {μν : Fin D × Fin D // μν.1 < μν.2} where
  toFun := axisPair σ
  invFun := axisPair σ⁻¹
  left_inv := axisPair_symm σ
  right_inv q := by simpa using axisPair_symm σ⁻¹ q

/-- The permutation of the plaquettes of the torus. -/
def axisPlaquettes (L : ℕ) (σ : Equiv.Perm (Fin D)) : Equiv.Perm (PlaquetteIndex L D) :=
  Equiv.prodCongr (axisSites L σ) (axisDirections σ)

theorem axisSites_add (σ : Equiv.Perm (Fin D)) (x y : Fin D → ZMod L) :
    axisSites L σ (x + y) = axisSites L σ x + axisSites L σ y := rfl

theorem axisSites_single (σ : Equiv.Perm (Fin D)) (μ : Fin D) :
    axisSites L σ (Pi.single μ 1) = Pi.single (σ μ) 1 := by
  funext ν
  change (Pi.single μ 1 : Fin D → ZMod L) (σ.symm ν) = _
  by_cases h : ν = σ μ
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' ↦ h (by rw [← h', σ.apply_symm_apply])]

theorem src_axisLinks (σ : Equiv.Perm (Fin D)) (e : (Fin D → ZMod L) × Fin D) :
    (hypercubicTorus L D).src (axisLinks L σ e) =
      axisSites L σ ((hypercubicTorus L D).src e) := rfl

theorem dst_axisLinks (σ : Equiv.Perm (Fin D)) (e : (Fin D → ZMod L) × Fin D) :
    (hypercubicTorus L D).dst (axisLinks L σ e) =
      axisSites L σ ((hypercubicTorus L D).dst e) := by
  change axisSites L σ e.1 + Pi.single (σ e.2) 1 = axisSites L σ (e.1 + Pi.single e.2 1)
  rw [axisSites_add, axisSites_single]

/-- The steps of the image of a plaquette, up to the orientation. -/
theorem steps_axisPlaquettes (σ : Equiv.Perm (Fin D)) (p : PlaquetteIndex L D) :
    (hypercubicSquares L D p).2.steps.map (Prod.map (axisLinks L σ) id) =
        (hypercubicSquares L D (axisPlaquettes L σ p)).2.steps ∨
      (hypercubicSquares L D p).2.steps.map (Prod.map (axisLinks L σ) id) =
        reverseSteps (hypercubicSquares L D (axisPlaquettes L σ p)).2.steps := by
  obtain ⟨x, ⟨μ, ν⟩, h⟩ := p
  dsimp only at h
  have h1 : (axisPlaquettes L σ (x, ⟨(μ, ν), h⟩)) = (axisSites L σ x, axisPair σ ⟨(μ, ν), h⟩) := rfl
  have h2 : ∀ y κ, axisLinks L σ (y, κ) = (axisSites L σ y, σ κ) := fun _ _ ↦ rfl
  by_cases h3 : σ μ < σ ν
  · left
    simp [h1, h2, axisPair, h3, hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps,
      axisSites_add, axisSites_single]
  · right
    simp [h1, h2, axisPair, h3, hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps,
      axisSites_add, axisSites_single, reverseSteps]

section Operators

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)

/-- **The permutations of the axes map `tr U_p` to `tr U_{σ p}`** for `SU(2)`. -/
theorem IsLinkBasis.relabelL2_axisLinks_loopOperator (σ : Equiv.Perm (Fin D))
    (p : PlaquetteIndex L D) (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    relabelL2 (axisLinks L σ) (hb.loopOperator (hypercubicSquares L D p).2.steps ψ) =
      hb.loopOperator (hypercubicSquares L D (axisPlaquettes L σ p)).2.steps
        (relabelL2 (axisLinks L σ) ψ) := by
  have h1 := DFunLike.congr_fun (hb.relabelL2_loopOperator (axisLinks L σ)
    (hypercubicSquares L D p).2.steps) ψ
  have h2 : hb.loopOperator ((hypercubicSquares L D p).2.steps.map
      (Prod.map (axisLinks L σ) id)) =
        hb.loopOperator (hypercubicSquares L D (axisPlaquettes L σ p)).2.steps := by
    rcases steps_axisPlaquettes σ p with h | h
    · rw [h]
    · rw [h, hb.loopOperator_reverse_two]
  rw [h2] at h1
  exact h1

/-- **The permutations of the axes commute with the Hamiltonian.** -/
theorem IsLinkBasis.relabelL2_axisLinks_energy [NeZero L] {β : ℂ} {a : ℝ}
    (σ : Equiv.Perm (Fin D)) (ψ z : ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (hz : ∀ x, z x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * ψ x + (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) ψ x)
    (x : (Fin D → ZMod L) × Fin D → κ) :
    relabelL2 (axisLinks L σ) z x =
      ((∑ e, a * ev (x e) : ℝ) : ℂ) * relabelL2 (axisLinks L σ) ψ x +
        (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
          (relabelL2 (axisLinks L σ) ψ) x := by
  have h1 : relabelL2 (axisLinks L σ) ((∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) ψ) =
        (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
          (relabelL2 (axisLinks L σ) ψ) := by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum, ← Equiv.sum_comp (axisPlaquettes L σ)
      fun p : PlaquetteIndex L D ↦ hb.magneticOperator β (hypercubicSquares L D p).2.steps
        (relabelL2 (axisLinks L σ) ψ)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [magneticOperator, hb.loopOperator_reverse_two, _root_.add_apply,
      _root_.smul_apply, map_add, map_smul, hb.relabelL2_axisLinks_loopOperator]
  rw [← h1, relabelL2_apply, relabelL2_apply, relabelL2_apply, hz]
  congr 3
  exact Equiv.sum_comp (axisLinks L σ) fun e ↦ a * ev (x e)

end Operators

end YangMills

end LGT

end
