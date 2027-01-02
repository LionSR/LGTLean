/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballInfiniteMatrix

/-!
# The sum of the glueball energies at a momentum as a limit from tori

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`.

In infinite volume the glueball has the matrix `M(k)` (`IsLinkBasis.IsInfiniteBlochMatrix`): it is
holomorphic in a strip, `2π`-periodic, and, up to similarity, the limit of `t(k) - E_0` on large
tori. Its eigenvalues at real `k`, with multiplicity, are `F k 0 ≥ F k 1 ≥ …`
(`IsOrderedBlochSpectrum`).

For bands on tori of periods tending to infinity and every real `k` there are momenta `k_i` of the
tori with `k_i → k` and

  `tr t(k_i) - tr t(0) → tr M(k) - tr M(0)`.

The matrices converge only after changes of basis that depend on the torus and on the momentum. The
trace does not depend on the basis, and the difference of two traces does not contain the vacuum
energy.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_trace_sub`: the limit above.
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
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- For periods `P_i → ∞`, `P_i ≥ 5`, and every real `k` there are momenta `k_i → k` of the tori
such that `Re tr t_i(k_i) - Re tr t_i(0)` converges to `Re tr M(k) - Re tr M(0)`. -/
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
