/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballRepresentative
import LGTLean.Reduction.RelativeMatching
import LGTLean.Reduction.BlochDifferenceLimit
import LGTLean.Models.YangMills.PlaquetteSymmetry

/-!
# Comparison of the infinite-volume glueball matrix with a model matrix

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

Let `S(k)` be a continuous model matrix. Suppose that on every torus of period `L ≥ 5` there is a
band whose matrix `t` is invariant under the point group and orientation reversal, such that at the
momenta of the torus `R(k) = t(k) - E_0 - S(k)` has entries at most `ε`, its differences between two
momenta are controlled by a constant `B` (`ControlsDifference`), the constant vector is an
eigenvector of `t(0) - E_0` with an eigenvalue `m₀`, and
`|⟨v, (t(k) - E_0 - m₀) v⟩ - ⟨v, (S(k) - r) v⟩| ≤ η ⟨v, (S(k) - r) v⟩`. Then the three estimates
hold at all real momenta, with one number `m` for `m₀`, for a matrix `N(k)` in place of `t(k) - E_0`
that is analytic, covariant under the point group, Hermitian at real `k`, and has there the
characteristic polynomial of `M(k)` (`IsBlochRepresentative M N`).

The bound relative to the rest energy gives the energies near `k = 0` with a small relative error.
Since it is a bound on quadratic forms, no choice of eigenvectors is needed at crossings. The number
`m` is the same for all momenta because one limit of the hopping amplitudes is taken, at every
displacement.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_relative`: the statement above.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.RepFunctions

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
  {hb : IsLinkBasis μ hD hU T b
    (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- **Comparison with a model matrix relative to the rest energy.** Suppose that every torus of
period `L ≥ 5` has a band whose matrix `t` is invariant under the point group and orientation
reversal and satisfies, at the momenta of the torus: `t(k) - E_0 - S(k)` has entries at most `ε`;
its differences between two momenta are bounded with the constant `B`; the constant vector is an
eigenvector of `t(0) - E_0`, with an eigenvalue `m₀`; and the forms of `t(k) - E_0 - m₀` and
`S(k) - r` differ by at most `η` times the latter. Then there are a number `m` and a Hermitian
analytic representative `N` of `M`, covariant under the point group, such that for all real momenta
the differences of `N - S` are controlled by `B`, and `N(k)` is `δ`-close to `S(k)`, where
`δ ≥ |Q| ε`, and close relative to the energies `m` and `r` with the constant `η`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_relative [Nonempty Q]
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {ρ : Equiv.Perm (Fin D) → Equiv.Perm Q} {τ : Fin D → Equiv.Perm Q} {rev : Equiv.Perm Q}
    {S : (Fin D → ℝ) → Matrix Q Q ℂ} (hS : Continuous S) {r η ε δ B : ℝ}
    (hε : 0 ≤ ε) (hδ : Fintype.card Q * ε ≤ δ)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
        IsSymmetricHopping dir ρ τ rev t ∧
        (∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ q q',
          ‖(blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1 - S k) q q'‖ ≤ ε) ∧
        (∀ x y : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ x μ) → IsTorusMomentum L (fun μ ↦ y μ) →
          ControlsDifference (fun k ↦ blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1 - S k) B x y) ∧
        ∃ m₀ : ℝ, (blochMatrix t (fun _ ↦ 0) - (E 0 : ℂ) • 1) *ᵥ (fun _ ↦ 1) =
            (m₀ : ℂ) • (fun _ ↦ 1) ∧
          ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ v : Q → ℂ,
            |(formRe (blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1) v - m₀ * normSqSum v) -
              (formRe (S k) v - r * normSqSum v)| ≤ η * (formRe (S k) v - r * normSqSum v)) :
    ∃ (m : ℝ) (N : (Fin D → ℂ) → Matrix Q Q ℂ), IsBlochRepresentative M N ∧
      IsSymmetricSymbol dir ρ τ rev N ∧
      (∀ x y, ControlsDifference (fun k ↦ N (fun μ ↦ k μ) - S k) B x y) ∧
      ∀ k : Fin D → ℝ, IsFormComparison (N fun μ ↦ k μ) (S k) m r δ η := by
  classical
  choose m Ψ E Φ t lam h hsym h1 hdiff e he h2 using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP := tendsto_add_atTop_nat 5
  have h0 : ∀ i : ℕ, IsTorusMomentum (i + 5) fun μ ↦ (((0 : Fin D → ℝ) μ : ℝ) : ℂ) :=
    fun _ ↦ ⟨1, by simp⟩
  obtain ⟨U, s, hU, -, hR, hlim, -⟩ := hM.exists_representative hP (fun i ↦ by omega) h
  have hN₀ := hlim (k := 0) (k' := fun _ ↦ 0) h0 tendsto_const_nhds
  let N₀ := kernelSymbol s (fun μ ↦ (((0 : Fin D → ℝ) μ : ℝ) : ℂ))
  let q : Q := Classical.arbitrary _
  let f (A : Matrix Q Q ℂ) := ((A *ᵥ fun _ ↦ 1) q).re
  have hf : Continuous f := by unfold f; fun_prop
  have he' : Tendsto e U (𝓝 (f N₀)) := by
    refine ((hf.tendsto _).comp hN₀).congr fun i ↦ ?_
    have hzero : (fun μ ↦ (((0 : Fin D → ℝ) μ : ℝ) : ℂ)) = fun _ : Fin D ↦ (0 : ℂ) := by
      funext μ
      simp
    simp only [Function.comp_apply, f, hzero, he, Pi.smul_apply, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  refine ⟨f N₀, kernelSymbol s, hR,
    isSymmetricSymbol_of_limit hlim (hP.mono_left hU) (fun i ↦ (h i).shift_matrix) hsym,
    hlim.controls_difference (hP.mono_left hU) hS hdiff, fun k ↦ ?_⟩
  obtain ⟨k', hk', hk''⟩ := exists_tendsto_isTorusMomentum (hP.mono_left hU) k
  have hN := hlim hk' hk''
  have hNS (i j : Q) : ‖(kernelSymbol s (fun μ ↦ k μ) - S k) i j‖ ≤ ε := by
    have ht := hN.sub ((hS.tendsto k).comp hk'')
    exact le_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j).norm
      (.of_forall fun l ↦ h1 l _ (hk' l) i j)
  refine ⟨⟨ε, hε, hδ, hNS⟩, fun v ↦ ?_⟩
  have hform : Continuous (fun A : Matrix Q Q ℂ ↦ formRe A v) := by
    unfold formRe
    fun_prop
  have h3 := ((hform.tendsto _).comp hN).sub (he'.mul_const (normSqSum v))
  have h4 := (((hform.comp hS).tendsto k).comp hk'').sub_const
    (r * normSqSum v)
  exact le_of_tendsto_of_tendsto' (h3.sub h4).abs (h4.const_mul η) fun i ↦ h2 i _ (hk' i) v

end LGT.YangMills

end
