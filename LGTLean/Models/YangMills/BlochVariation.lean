/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballInfiniteMatrix
import LGTLean.Reduction.BlochSpeed

/-!
# A modulus of continuity for the one-glueball energies in infinite volume

Setting: lattice gauge theory with a compact gauge group at strong coupling, with coupling `β` of
all plaquettes. On the torus of period `L` the Hamiltonian between the one-glueball states of
momentum `k` is a matrix `ε_L(k)` with rows indexed by a finite set `Q` (`blochMatrix t k`, for a
band in the sense of `IsLinkBasis.IsCovariantBand`). For `L → ∞` these matrices converge, up to
similarity and after the subtraction of the vacuum energy, to a matrix `M(k)`
(`IsLinkBasis.IsInfiniteBlochMatrix`), whose eigenvalues at real `k` are real. Let
`F_1(k) ≥ F_2(k) ≥ …` be these eigenvalues, repeated by multiplicity (`IsOrderedBlochSpectrum`).

If on every torus with `L ≥ 5` there is a band whose matrices satisfy
`|ε_L(k) - ε_L(k')| ≤ ω(k, k')` entry by entry, for the momenta `k`, `k'` of this torus and a
continuous function `ω ≥ 0`, then `|F_i(k) - F_i(k')| ≤ |Q| ω(k, k')` for all real momenta.

*Idea of the proof.* The similarities may differ at `k` and `k'`, so `M(k) - M(k')` itself is not
controlled. Instead one passes to a common subsequence along which the two Hermitian matrices
`ε_L(k_L)` and `ε_L(k'_L)` converge. The limits have the characteristic polynomials of `M(k)` and
`M(k')` and still satisfy the bound on the entries, and the ordered eigenvalues of Hermitian
matrices differ by at most the norm of the difference.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.abs_sub_le_of_modulus`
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

/-- **A bound on the matrices of the tori gives a bound on the energies in infinite volume.** Let
`ω ≥ 0` be continuous, and let every torus of period `L ≥ 5` have a one-glueball band whose
matrices satisfy `|ε_L(k)_{ij} - ε_L(k')_{ij}| ≤ ω(k, k')` at its momenta. Then the ordered
eigenvalues `F_i` of the infinite-volume matrix satisfy `|F_i(k) - F_i(k')| ≤ |Q| ω(k, k')` for
all `k, k' ∈ ℝ^D`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.abs_sub_le_of_modulus
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    {ω : (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    (hc : Continuous (Function.uncurry ω)) (hn : ∀ k k', 0 ≤ ω k k')
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
        ∀ k k' : Fin D → ℝ, IsTorusMomentum L (fun ν ↦ k ν) →
          IsTorusMomentum L (fun ν ↦ k' ν) → ∀ i j,
          ‖blochMatrix t (fun ν ↦ k ν) i j - blochMatrix t (fun ν ↦ k' ν) i j‖ ≤ ω k k')
    (k k' : Fin D → ℝ) (i : Fin (Fintype.card Q)) :
    |F k i - F k' i| ≤ Fintype.card Q * ω k k' := by
  choose m Ψ E Φ t lam h ht using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP := tendsto_add_atTop_nat 5
  obtain ⟨p, hp, hp'⟩ := exists_tendsto_isTorusMomentum hP k
  obtain ⟨r, hr, hr'⟩ := exists_tendsto_isTorusMomentum hP k'
  obtain ⟨U, A, hU, htA, hA, ha, -⟩ := hM.exists_tendsto_isHermitian_of_approx hP
    (fun n ↦ by omega) h hp hp' (S := fun _ ↦ ((4 * a * c : ℝ) : ℂ) • 1)
    continuous_const (ε := K * θ * distanceSum D (1 / 4 / 2))
    (fun n ↦ (h n).norm_blochMatrix_sub_first_le (by omega) (p n))
  obtain ⟨V, B, hV, htB, hB, hb', -⟩ := hM.exists_tendsto_isHermitian_of_approx
    (hP.mono_left hU) (fun n ↦ by omega) h hr (hr'.mono_left hU)
    (S := fun _ ↦ ((4 * a * c : ℝ) : ℂ) • 1) continuous_const
    (ε := K * θ * distanceSum D (1 / 4 / 2))
    (fun n ↦ (h n).norm_blochMatrix_sub_first_le (by omega) (r n))
  refine hF.abs_sub_le_of_hermitian hA ha hB hb' (hn k k') (fun j j' ↦ ?_) i
  have hw : Tendsto (fun n ↦ ω (p n) (r n)) V (𝓝 (ω k k')) :=
    ((hc.tendsto (k, k')).comp (hp'.prodMk_nhds hr')).mono_left (hV.trans hU)
  have hv := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((htA.mono_left hV).sub htB) j) j'
  rw [← Matrix.sub_apply]
  refine le_of_tendsto_of_tendsto' hv.norm hw fun n ↦ ?_
  simpa only [Matrix.sub_apply, sub_sub_sub_cancel_right] using ht n (p n) (r n) (hp n) (hr n) j j'

end LGT.YangMills
