/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballChargeShift
import LGTLean.Examples.GlueballRestForm
import LGTLean.Models.YangMills.FieldConjugation
import LGTLean.Reduction.ParityStates

/-!
# Comparing physical energies separately for each charge parity

For a uniform real magnetic coefficient on the torus, each predicted
level through second order has a corresponding state of the same
charge parity in the first physical band. The error is cubic in the
magnetic coefficient and uniform in the period. In particular no
assumption about the distance between the two predicted spectra is
needed.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}
    {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable {U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

theorem IsLinkBasis.IsCovariantBand.hopping_charge (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) (i j : (Fin D → ZMod L) × Directions D × Bool) :
    ‖t i j - (if i = j then ((E 0 + 4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ) else 0) -
        orientedCorrection N a (fun _ ↦ -(x : ℂ)) ((i.1, i.2.1), i.2.2)
          ((j.1, j.2.1), j.2.2)‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  by_cases hn : N = 3
  · subst N
    rw [orientedCorrection, ite_eq_left rfl]
    have hc : 4 * a * fundamentalCasimir (Fin 3) = a * (16 / 3) := by
      norm_num [fundamentalCasimir]
      ring
    rw [hc]
    exact h.hopping_three hT hL ha i j
  · rw [orientedCorrection, ite_eq_right hn]
    exact h.hopping_oriented hT (by omega) hL ha i j

/-- Uniform error in every absolute row sum, before compression to
either charge sector. -/
theorem IsLinkBasis.IsCovariantBand.sum_hopping_charge (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K)
    (i : PlaquetteIndex L D × Bool) :
    let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
      Equiv.prodAssoc _ _ _
    ∑ j, ‖(t.submatrix f f) i j -
        (if i = j then ((E 0 + 4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ) else 0) -
        orientedCorrection N a (fun _ ↦ -(x : ℂ)) i j‖ ≤
      K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro f
  refine le_trans (b := ∑ j, K * (θ ^ 3 / a ^ 2) *
      Real.exp (-((hypercubicNeighbours L D).dist (f i).1 (f j).1 / 4))) ?_ ?_
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := h.hopping_charge hT hN hL ha (f i) (f j)
    simp only [f.injective.eq_iff] at hj
    exact hj
  · rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (sum_exp_dist_plaquette_le (Q := Directions D × Bool) (f i).1)
    rw [← f.sum_comp]
    refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.2 ?_
    ring_nf
    exact le_rfl

/-- **Physical eigenstates with the predicted charge and energy.**
The enumeration within each charge sector counts all eigenvalues
with multiplicity. -/
theorem IsLinkBasis.IsCovariantBand.charge_matching (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K)
    (hC : IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U)
    (hU : ∀ i, U (Φ i) = Φ (reverseOrientation L D i)) :
    ∃ (V : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (τ : PlaquetteIndex L D × Bool → ℝ), Orthonormal ℂ V ∧
      Submodule.span ℂ (Set.range V) = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i y, ((∑ e, a * ev (y e) : ℝ) : ℂ) * V i y + (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (-(x : ℂ)) (hypercubicSquares L D p).2.steps) (V i) y =
          τ i * V i y) ∧
      (∀ i, U (V i) = (bandSign i.2 : ℂ) • V i) ∧
      ∀ i, |τ i - (E 0 + 4 * a * fundamentalCasimir (Fin N)) -
        chargeShifts (by omega : 3 ≤ L) N D a x i.2 i.1| ≤
          K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  classical
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  have hL' : 3 ≤ L := by omega
  let A := orientedCorrection (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))
  have hA (r : Bool) : (parityMatrix A r).IsHermitian :=
    isHermitian_parityMatrix (isHermitian_orientedCorrection _ _ _)
      (orientedCorrection_flip hL' N a x) r
  have hs := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  let η := K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool))
  obtain ⟨V, τ, hV, hspan, hτ, hc, he⟩ := exists_matching_parity_states (Φ := Φ ∘ f)
    (t := t.submatrix f f) (d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ e, a * ev (y e))
    (B := ∑ p : PlaquetteIndex L D,
      hb.magneticOperator (-(x : ℂ)) (hypercubicSquares L D p).2.steps) (C := U)
    (h.basis_orthonormal.comp f f.injective)
    (fun j y ↦ (h.basis_eigen (f j) y).trans (f.sum_comp fun i ↦ t i (f j) * Φ i y).symm)
    (h.isHermitian.submatrix f) (fun p s q s' ↦
      h.reverse_matrix_oriented hT (p.1, p.2, s) (q.1, q.2, s'))
    (hC.inner continuous_specialUnitaryConj surjective_specialUnitaryConj)
    (z := 1) (by simp) (fun p s ↦ (hU (f (p, s))).trans (one_smul ℂ _).symm)
    hA (e := fun i ↦ chargeShifts hL' N D a x i.2 i.1)
    (fun r ↦ by simpa [chargeShifts] using (hA r).charpoly_eq)
    (η := η) (by unfold η; positivity)
    (sum_norm_parityMatrix_sub_le (h.sum_hopping_charge hT hN hL ha hθ hK))
  rw [f.surjective.range_comp] at hspan
  exact ⟨V, τ, hV, hspan, hτ, fun i ↦ (hc i.1 i.2).trans (by rw [mul_one]), he⟩

end LGT.YangMills
