/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMinimumThree
import LGTLean.Models.YangMills.OrientationFlip
import LGTLean.Reduction.BandInvolution

/-!
# The covariant SU(3) glueball matrix through second order

For uniform coefficient `-x` the first order matrix is `-x` times reversal of the
orientation. Charge conjugation preserves the exact matrix, and simultaneous reversal
preserves the second order calculation. The commutator in the change of basis is odd
under reversal. This gives the quadratic expansion with an error of order `x³/a²`
decaying exponentially with the separation, in the basis used to define momentum.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

omit [NeZero L] in
/-- Reversal of both orientations preserves the common-edge correction. -/
theorem sharedCorrection_flipLoop [Fact (1 < L)] (i j : PlaquetteIndex L D × Bool) :
    sharedCorrection (flipLoop i) (flipLoop j) = sharedCorrection i j := by
  rw [sharedCorrection_eq_sum, sharedCorrection_eq_sum, show (flipLoop i).1 = i.1 from rfl,
    show (flipLoop j).1 = j.1 from rfl]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [squareDirection_flipLoop (Finset.mem_inter.1 he).1,
    squareDirection_flipLoop (Finset.mem_inter.1 he).2]
  simp

/-- Symmetry of the explicit quadratic matrix at real constant coupling. -/
theorem glueballMatrixThree_flipLoop (hL : 3 ≤ L) (a x : ℝ) (i j : PlaquetteIndex L D × Bool) :
    glueballMatrixThree a (fun _ ↦ -(x : ℂ)) (flipLoop i) (flipLoop j) =
      glueballMatrixThree a (fun _ ↦ -(x : ℂ)) i j := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hi : Function.Involutive (flipLoop (P := PlaquetteIndex L D)) := flipLoop_flipLoop
  rw [glueballMatrixThree_const_neg hL, glueballMatrixThree_const_neg hL,
    sharedCorrection_flipLoop]
  simp only [hi.injective.eq_iff]
  rfl

theorem fundamentalCasimir_three : fundamentalCasimir (Fin 3) = 4 / 3 := by
  norm_num [fundamentalCasimir]

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin 3))}
    {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- Charge conjugation reverses the orientation of every plaquette. -/
theorem IsLinkBasis.IsCovariantBand.reverse_matrix_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (i j : (Fin D → ZMod L) × Directions D × Bool) :
    t (reverseOrientation L D i) (reverseOrientation L D j) = t i j := by
  exact h.flip hT specialUnitaryHom_injective continuous_specialUnitaryConj
    surjective_specialUnitaryConj isDualHom_specialUnitaryConj (by simp) i j

/-- **Second order hopping for SU(3) in the covariant basis.** The estimate
retains the decay in the separation of the two plaquettes, including when
the first order splits the band. -/
theorem IsLinkBasis.IsCovariantBand.hopping_three_bound (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (i j : (Fin D → ZMod L) × Directions D × Bool) :
    ‖t i j - (if i = j then ((E 0 + a * (16 / 3) : ℝ) : ℂ) else 0) -
        glueballMatrixThree a (fun _ ↦ -(x : ℂ)) ((i.1, i.2.1), i.2.2)
          ((j.1, j.2.1), j.2.2)‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  classical
  have hc : 4 * fundamentalCasimir (Fin 3) = 16 / 3 := by
    rw [fundamentalCasimir_three]
    norm_num
  have hc' : 0 < fundamentalCasimir (Fin 3) := by linarith
  have hc'' : 4 * a * fundamentalCasimir (Fin 3) = a * (16 / 3) := by
    rw [mul_comm (4 : ℝ), mul_assoc, hc]
  let u := reverseOrientation L D
  let A := Matrix.of fun r s ↦ if u r = s then -(x : ℂ) else 0
  let f : (Fin D → ZMod L) × Directions D × Bool ≃ PlaquetteIndex L D × Bool :=
    (Equiv.prodAssoc _ _ _).symm
  obtain ⟨V, hV⟩ := h.second_order_commutator A (fun r s ↦ by
    rw [hb.firstForm_three (by omega) (fun _ ↦ -(x : ℂ)) (r.1, r.2.1) (s.1, s.2.1)
      r.2.2 s.2.2]
    obtain ⟨z, p, r⟩ := r
    obtain ⟨z', q, s⟩ := s
    cases r <;> cases s <;> simp [A, u, reverseOrientation])
  let D₀ := fun r s ↦ t r s - (if r = s then ((E 0 + a * (16 / 3) : ℝ) : ℂ) else 0) -
    glueballMatrixThree a (fun _ ↦ -(x : ℂ)) (f r) (f s)
  let B₀ := fun r s : (Fin D → ZMod L) × Directions D × Bool ↦
    K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist r.1 s.1 / 4))
  refine norm_le_of_commutator_involution (D := D₀) (B := B₀) (A := A) (V := V)
    (c := -(x : ℂ)) (reverseOrientation_involutive (L := L) (D := D)) (fun _ _ ↦ rfl)
    (fun r s ↦ ?_) (fun _ _ ↦ rfl) (fun r s ↦ ?_) i j
  · have hf : ∀ r, f (reverseOrientation L D r) = flipLoop (f r) := fun _ ↦ rfl
    simp only [D₀, h.reverse_matrix_three hT, (reverseOrientation L D).injective.eq_iff,
      hf, glueballMatrixThree_flipLoop (by omega : 3 ≤ L)]
  · have h1 := hV r s
    rw [hc'', hc] at h1
    have h2 := hb.secondForm_three hT hc' (by omega) (fun _ ↦ -(x : ℂ)) (f r) (f s) ha
    dsimp only [D₀, B₀, glueballMatrixThree, Matrix.of_apply]
    rw [← h2]
    by_cases hrs : r = s
    · simp only [ite_eq_left hrs] at h1 ⊢
      exact h1
    · simp only [ite_eq_right hrs] at h1 ⊢
      exact h1

/-- The physical negative coefficient, with the perturbation bound set to `x`. -/
theorem IsLinkBasis.IsCovariantBand.hopping_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (i j : (Fin D → ZMod L) × Directions D × Bool) :
    ‖t i j - (if i = j then ((E 0 + a * (16 / 3) : ℝ) : ℂ) else 0) -
        glueballMatrixThree a (fun _ ↦ -(x : ℂ)) ((i.1, i.2.1), i.2.2)
          ((j.1, j.2.1), j.2.2)‖ ≤
      K * (x ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  exact h.hopping_three_bound hT hL ha i j

/-- Both signs of the real coefficient, with an independent perturbation bound. -/
theorem IsLinkBasis.IsCovariantBand.hopping_three_real {β : ℝ}
   (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (β : ℂ)) a θ K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (i j : (Fin D → ZMod L) × Directions D × Bool) :
    ‖t i j - (if i = j then ((E 0 + 16 / 3 * a : ℝ) : ℂ) else 0) -
        glueballMatrixThree a (fun _ ↦ (β : ℂ)) ((i.1, i.2.1), i.2.2)
          ((j.1, j.2.1), j.2.2)‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  have h' : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -((-β : ℝ) : ℂ)) a θ K g Ψ E Φ t lam :=
    by simpa only [Complex.ofReal_neg, neg_neg] using h
  simpa only [Complex.ofReal_neg, neg_neg, mul_comm a (16 / 3)] using
    h'.hopping_three_bound hT hL ha i j

end LGT.YangMills
