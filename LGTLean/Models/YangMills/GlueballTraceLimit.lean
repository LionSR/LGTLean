/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballInfiniteMatrix

/-!
# The change in the sum of energies in the thermodynamic limit

At two different momenta the limiting matrices can require different
changes of basis on every torus. Taking traces removes both changes of
basis. Subtracting the traces then eliminates the ground energy before
passing to the limit.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- **Trace dispersion as a limit of physical trace differences.** For
any family of bands with periods tending to infinity the momenta can
be chosen from the respective reciprocal lattices. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_trace_sub
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {I : Type*} {l : Filter I} {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (k : Fin D → ℝ) :
    ∃ k' : I → Fin D → ℝ, (∀ i, IsTorusMomentum (P i) (fun ν ↦ k' i ν)) ∧
      Tendsto k' l (𝓝 k) ∧ Tendsto (fun i ↦
        (blochMatrix (t i) fun ν ↦ k' i ν).trace.re - (blochMatrix (t i) 0).trace.re) l
        (𝓝 ((M fun ν ↦ k ν).trace.re - (M 0).trace.re)) := by
  obtain ⟨k', A, hk, hk', hA, ht⟩ := hM.exists_tendsto hP h5 h k
  have he : (fun ν ↦ ((0 : Fin D → ℝ) ν : ℂ)) = 0 := by ext; simp
  obtain ⟨B, hB, hz⟩ := hM.exists_tendsto_of_momenta hP h5 h (k' := fun _ ↦ 0)
    (fun i ↦ by rw [he]; exact isTorusMomentum_zero (P i))
    (tendsto_const_nhds (x := (0 : Fin D → ℝ)))
  rw [he] at hz
  have hc : Continuous (fun X : Matrix Q Q ℂ ↦ X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  refine ⟨k', hk, hk', ((hc.continuousAt.tendsto.comp ht).sub
    (hc.continuousAt.tendsto.comp hz)).congr' (Eventually.of_forall fun i ↦ ?_)⟩
  simp only [Function.comp_apply]
  rw [trace_mul_cycle, mul_nonsing_inv _ (hA i), one_mul, trace_mul_cycle,
    mul_nonsing_inv _ (hB i), one_mul, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re,
    sub_sub_sub_cancel_right]

end LGT.YangMills
