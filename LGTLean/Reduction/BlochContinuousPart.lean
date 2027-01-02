/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AnalyticEigenvalue
import LGTLean.Net.AnalyticLevelMeasure
import LGTLean.Reduction.BlochLevels
import LGTLean.Reduction.BlochMeasure
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Absolute continuity away from flat Bloch energies

A flat energy is present at every momentum. There are finitely many.
For a matrix holomorphic on a strip, each ordered Bloch level gives
an absolutely continuous measure on the complement of this finite
set, including at crossings.

This is the finite matrix counterpart of the distinction between
flat components and absolutely continuous spectrum in Kuchment,
arXiv:1510.00971, Theorem 6.10 and Corollary 6.11. The result here
concerns the measures of Bloch levels. We use the equation given by
the characteristic polynomial directly, without a piecewise analytic
parametrisation of its roots.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
  {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- Joint real analyticity in the parameter on an affine momentum
line and the energy variable, including at repeated roots. -/
theorem analyticAt_bloch_charpoly
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (q k : Fin D → ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun u : ℝ × ℝ ↦
      (M fun i ↦ (↑((q + u.1 • k) i) : ℂ)).charpoly.eval (u.2 : ℂ)) p := by
  let L := fun (t : ℂ) i ↦ (q i : ℂ) + t * k i
  let A := fun (v : Fin D → ℂ) i j ↦ M v i j
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hu : L (p.1 : ℂ) ∈ momentumStrip (1 / 16) := by
    simpa [L] using ofReal_mem_momentumStrip (q + p.1 • k)
  have he : DifferentiableOn ℂ A (momentumStrip (1 / 16)) :=
    differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ hM i j
  have ha : AnalyticAt ℂ (A ∘ L) (p.1 : ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hL.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_momentumStrip _).mem_nhds hu)] with t ht
    exact (he.differentiableAt ((isOpen_momentumStrip _).mem_nhds ht)).comp t (hL t)
  let B := fun u : ℝ × ℝ ↦ (A (L u.1), (u.2 : ℂ))
  have hb : AnalyticAt ℝ B p := by
    have hc : AnalyticAt ℝ (A ∘ L) (p.1 : ℂ) := ha.restrictScalars
    have hf : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (u.1 : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp (f := Prod.fst) analyticAt_fst
    have hg : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (u.2 : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp (f := Prod.snd) analyticAt_snd
    exact (hc.comp (f := fun u : ℝ × ℝ ↦ (u.1 : ℂ)) hf).prod hg
  have hh : AnalyticAt ℝ
      (fun a : (Q → Q → ℂ) × ℂ ↦ (Matrix.of a.1).charpoly.eval a.2) (B p) :=
    contDiff_eval_charpoly.contDiffAt.analyticAt.restrictScalars
  simpa [Function.comp_def, B, L, A] using! hh.comp hb

/-- A real energy present at every momentum. The index of this
energy in an ordered list can change at a crossing. -/
def flatEnergies (A : (Fin D → ℝ) → Matrix Q Q ℂ) : Set ℝ :=
  {z | ∀ k, (z : ℂ) ∈ spectrum ℂ (A k)}

/-- Even allowing crossings, only finitely many energies can be flat. -/
theorem IsOrderedBlochSpectrum.finite_flatEnergies
    {A : (Fin D → ℝ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (h : IsOrderedBlochSpectrum A E) : (flatEnergies A).Finite := by
  refine (finite_range (E 0)).subset fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := (h.mem_iff 0 z).1 (hz 0)
  exact ⟨i, Complex.ofReal_injective hi⟩

/-- A measurable energy in the spectrum of the matrix gives an
absolutely continuous momentum measure on every Borel set of
energies disjoint from the flat energies. -/
theorem absolutelyContinuous_blochLevelMeasure
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    {F : (Fin D → ℝ) → ℝ} (hf : Measurable F)
    (hr : ∀ k, (F k : ℂ) ∈ spectrum ℂ (M fun i ↦ k i))
    {B : Set ℝ} (hb : MeasurableSet B)
    (hn : ∀ z ∈ B, ∃ q : Fin D → ℝ, (z : ℂ) ∉ spectrum ℂ (M fun i ↦ q i)) :
    (blochLevelMeasure F).restrict B ≪ volume := by
  refine absolutelyContinuous_analytic_level
    (P := fun k : Fin D → ℝ ↦ fun z : ℝ ↦ (M fun i ↦ k i).charpoly.eval (z : ℂ))
    (analyticAt_bloch_charpoly hM) hf
    (fun k ↦ Matrix.mem_spectrum_iff_isRoot_charpoly.1 (hr k)) _ hb ?_
  intro z hz
  obtain ⟨q, hq⟩ := hn z hz
  exact ⟨q, fun he ↦ hq (Matrix.mem_spectrum_iff_isRoot_charpoly.2 he)⟩

/-- **Absolute continuity of the ordered Bloch levels off the flat
energies.** This statement allows repeated eigenvalues and does
not require the given matrix to be Hermitian. -/
theorem IsOrderedBlochSpectrum.absolutelyContinuous_compl_flat
    {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (h : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) E)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (i : Fin (Fintype.card Q)) :
    (blochLevelMeasure (fun k ↦ E k i)).restrict
      (flatEnergies (fun k : Fin D → ℝ ↦ M fun j ↦ k j))ᶜ ≪ volume := by
  refine absolutelyContinuous_blochLevelMeasure hM
    ((continuous_apply i).comp h.continuous).measurable
    (fun k ↦ (h.mem_iff k _).2 ⟨i, rfl⟩) h.finite_flatEnergies.measurableSet.compl ?_
  exact fun _ hz ↦ not_forall.1 hz

end LGT
