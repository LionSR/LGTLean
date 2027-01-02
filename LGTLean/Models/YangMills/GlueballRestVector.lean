/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballTorusMass
import LGTLean.Models.YangMills.GlueballPlaneWaves
import LGTLean.Reduction.BlochRestVector
import LGTLean.Net.RayleighBounds

/-!
# A state at rest that attains the mass on a torus

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`.

For amplitudes `v` on `Q`, `restVector Φ v = ∑_{x,q} v_q Φ_{x,q}` is the state of momentum zero with
these amplitudes. For signs `s_i = ±1`, `signedMatrix s A` is the matrix `s_i s_j A_ij`, and
`HasRayleighBounds A l u δ` says that `Re ⟨v, A v⟩ ≥ l ‖v‖² + δ ∑_{i,j} |v_i - v_j|²` for every
vector `v` and `Re ⟨1, A 1⟩ ≤ u |Q|` for the constant vector.

Let the signs `s` be an eigenvector of `t(0)` with the eigenvalue `e`, and let `s_i s_j t_ij(k)`
have Rayleigh bounds with the lower bound `e + f(k)`, `f ≥ 0`, and the same `δ ≥ 0` at all momenta
of the torus. If `a, c, g > 0`, `Q` is nonempty, `K (θ / a) (4 c + g) ≤ g / 2` and
`4 K θ ≤ a min (4 c, g / 2)`, then `e - E_0 > 0` is the least energy above the vacuum in the whole
gauge-invariant space orthogonal to the vacuum.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.restVector_mem`: states at rest are gauge invariant and
  orthogonal to the vacuum.
* `LGT.YangMills.IsLinkBasis.IsCovariantBand.isLeast_of_signed_rest`: the identification of the
  mass.
-/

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
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The states `∑_{x,q} v_q Φ_{x,q}` at rest are gauge invariant and orthogonal to the vacuum. -/
theorem IsLinkBasis.IsCovariantBand.restVector_mem
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) (v : Q → ℂ) :
    restVector Φ v ∈ invariantLinks b (hypercubicTorus L D) ∧
      ⟪Ψ 0, restVector Φ v⟫_ℂ = 0 := by
  have hw := restVector_mem_span Φ v
  rw [h.span_eq] at hw
  refine ⟨Submodule.span_le.2 ?_ hw, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact h.mem_invariantLinks j.succ
  · generalize restVector Φ v = w at hw ⊢
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact h.orthonormal.2 (Fin.succ_ne_zero j).symm
    | zero => exact inner_zero_right _
    | add w z _ _ hw hz => rw [inner_add_right, hw, hz, add_zero]
    | smul z w _ hw => rw [inner_smul_right, hw, mul_zero]

/-- If the vacuum is invariant under translations, then so are the states `∑_{x,q} v_q Φ_{x,q}` at
rest. -/
theorem IsLinkBasis.IsCovariantBand.restVector_shift
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t (fun _ ↦ 1))
    (v : Q → ℂ) (w : Fin D → ZMod L) :
    relabelL2 (torusLinkShift w) (restVector Φ v) = restVector Φ v := by
  have hh := map_restVector (U := relabelL2 (torusLinkShift w)) (Φ := Φ) (v := v)
    ((Equiv.addRight w).prodCongr (Equiv.refl Q))
    (fun i ↦ by
      have hi := h.shift_basis w i.1 i.2
      rw [one_smul] at hi
      exact hi)
    (z := 1) (fun _ ↦ (one_mul _).symm)
  rwa [one_smul] at hh

/-- **The mass from an eigenvector at rest.** Let the signs `s` form an eigenvector of `t(0)` with
the eigenvalue `e`, and let the matrices `s_i s_j t_ij(k)` have Rayleigh bounds with the lower bound
`e + f(k)`, `f ≥ 0`, at every momentum of the torus. Under the smallness conditions on `K θ` of the
module docstring, `e - E_0` is positive and is the least energy above `E_0` of the normalized
gauge-invariant vectors orthogonal to the vacuum. -/
theorem IsLinkBasis.IsCovariantBand.isLeast_of_signed_rest [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsmall : 4 * (K * θ) ≤ bandGap a c g)
    {s : Q → ℝ} (hs : ∀ i, s i * s i = 1) {e δ : ℝ} (hδ : 0 ≤ δ)
    (he : signedMatrix s (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1))
    {f u : (Fin D → ℝ) → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hbound : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ)) (e + f k) (u k) δ) :
    0 < e - E 0 ∧ IsLeast (PatternGap.IsIsolatedBand.excitationEnergies
      (invariantLinks b (hypercubicTorus L D)) (fun y ↦ ∑ i, a * ev (y i))
      (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (Ψ 0) (E 0)) (e - E 0) := by
  classical
  let v : Q → ℂ := fun i ↦ s i
  have hv : v ≠ 0 := by
    intro hv
    let i := Classical.arbitrary Q
    have hz : s i = 0 := Complex.ofReal_eq_zero.1 (congrFun hv i)
    simpa [hz] using hs i
  have hw := restVector_mem_span Φ v
  rw [h.span_eq] at hw
  have hw' := energy_restVector h.basis_eigen h.shift_matrix (mulVec_of_signedMatrix hs he)
  obtain ⟨i, hi⟩ := energy_mem_range_of_mem_span
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
    (restVector_ne_zero h.basis_orthonormal hv) hw' (fun j ↦ h.eigen (Fin.succ j)) hw
  change E i.succ = e at hi
  obtain ⟨k, hk, _, hm, hleast⟩ := h.exists_mass ha hc hg hsm hsmall
  have hmin : IsLeast (Set.range fun j : Fin m ↦ E j.succ - E 0) (e - E 0) := by
    refine ⟨⟨i, congrArg (· - E 0) hi⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, k, hk, hspec⟩ := h.exists_mem_spectrum j
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← charpoly_signedMatrix hs,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hspec
    have hle := (hbound k ⟨χ, hk⟩).le_re hδ hspec
    rw [Complex.ofReal_re] at hle
    exact sub_le_sub ((le_add_of_nonneg_right (hf k)).trans hle) le_rfl
  rw [hmin.unique hm]
  exact ⟨sub_pos.2 (h.window ha hc hg hsm hsmall hk).1, hleast⟩

end LGT.YangMills
