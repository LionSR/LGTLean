/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballChargeMatching
import LGTLean.Models.YangMills.GlueballTorusMass
import LGTLean.Models.YangMills.TorusParityMinima
import LGTLean.Reduction.BandSubspaceMinimum

/-!
# Charge thresholds of the physical Hamiltonian

The charge-resolved comparison of the first band suffices for both
variational problems. The argument allows arbitrary physical states
in the operator domain. The two thresholds are attained by states of
the band even if the two spectra overlap.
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

/-- **Physical thresholds with a common cubic error bound.** The assumptions
on the remaining spectrum are the same as for the unrestricted mass. -/
theorem IsLinkBasis.IsCovariantBand.charge_minima (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hθ : 0 < θ) (hK : 0 < K)
    (hg : 0 < g) (hsm : K * (θ / a) * (4 * fundamentalCasimir (Fin N) + g) ≤ g / 2)
    (hsmall : 4 * (K * θ) ≤ bandGap a (fundamentalCasimir (Fin N)) g)
    (hC : IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U)
    (hU : ∀ i, U (Φ i) = Φ (reverseOrientation L D i)) :
    ∃ (r : Bool → ℝ) (φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
      hb.HasTorusChargeMinima L D a (-(x : ℂ)) (E 0) (Ψ 0) U r φ ∧
      ∀ s, |r s - 4 * a * fundamentalCasimir (Fin N) - parityThreshold N D a x s| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (PlaquetteIndex L D) := ⟨(0, q)⟩
  obtain ⟨V, τ, hV, hspan, hτ, hUV, he⟩ := h.charge_matching hT hN hL ha hθ hK hC hU
  have hm (s : Bool) : ∃ p, ∀ j, τ (p, s) ≤ τ (j, s) := by
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (fun j ↦ τ (j, s))
      Finset.univ_nonempty
    exact ⟨p, fun j ↦ hp j (Finset.mem_univ _)⟩
  choose p hp using hm
  let i := fun s ↦ (p s, s)
  let B := ∑ p : PlaquetteIndex L D, hb.magneticOperator (-(x : ℂ))
    (hypercubicSquares L D p).2.steps
  have hB : IsSelfAdjoint B := isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hwin := fun k hk ↦ h.window ha fundamentalCasimir_pos hg hsm hsmall (k := k) hk
  refine ⟨fun s ↦ τ (i s) - E 0, fun s ↦ V (i s), fun s ↦ ?_, fun s ↦ ?_⟩
  · have hs : ∀ j : PlaquetteIndex L D × Bool, (bandSign j.2 : ℂ) =
        (bandSign (i s).2 : ℂ) → τ (i s) ≤ τ j := by
      rintro ⟨j, r⟩ hj
      have hr : r = s := by
        cases r <;> cases s <;> first | rfl | norm_num [i, bandSign] at hj
      subst r
      exact hp s j
    obtain ⟨hm, ho, ht, hc⟩ := h.isolatedOnLinks.isLeast_eigenspace hB hV hspan hτ hwin
      (hC.inner continuous_specialUnitaryConj surjective_specialUnitaryConj) hUV (i s) hs
    have hv := hτ (i s)
    refine ⟨sub_pos.2 ht, hm, hV.norm_eq_one _, ho, hUV _, by simpa using hv, hc, fun hle ↦ ?_⟩
    have hlo (j : PlaquetteIndex L D × Bool) : τ (i s) ≤ τ j := by
      obtain ⟨j, r⟩ := j
      by_cases hr : r = s
      · subst r
        exact hp s j
      have hr' : r = !s := by cases r <;> cases s <;> simp at hr ⊢
      subst r
      exact (show τ (i s) ≤ τ (i (!s)) by linarith only [hle]).trans (hp _ j)
    obtain ⟨-, -, -, hmin⟩ := h.isolatedOnLinks.isLeast_subspace hB hV hspan hτ hwin (i s)
      (G := ⊤) (Submodule.mem_top) (fun j hj ↦ (hj.not_ge (hlo j)).elim)
    rw [inf_top_eq] at hmin
    exact ⟨h.mem_invariantLinks 0, hm, h.orthonormal.norm_eq_one _, hV.norm_eq_one _,
      ho, h.eigen 0, by simpa using hv, hmin⟩
  · have hc := isLeast_chargeShifts hN hD (by omega : 3 ≤ L) ha x s
    obtain ⟨j, hj⟩ := hc.1
    have h₁ := hc.2 (Set.mem_range_self (p s))
    have h₂ := (abs_le.1 (he (i s))).1
    have h₃ := (abs_le.1 (he (j, s))).2
    rw [hj] at h₃
    dsimp only [i] at h₂ ⊢
    exact abs_le.2 ⟨by linarith only [h₁, h₂], by linarith only [hp s j, h₃]⟩

end LGT.YangMills
