/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballRestVector
import LGTLean.Models.YangMills.GlueballSeparation

/-!
# The state of least energy on a torus is unique

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`.

For signs `s_i = ±1`, `signedMatrix s A` is the matrix `s_i s_j A_ij`, and
`HasRayleighBounds A l u δ` says that `Re ⟨v, A v⟩ ≥ l ‖v‖² + δ ∑_{i,j} |v_i - v_j|²` for every
vector `v` and `Re ⟨1, A 1⟩ ≤ u |Q|` for the constant vector. Let the signs `s` be an eigenvector of
`t(0)` with the eigenvalue `e`, and let at every momentum of the torus, for a `δ > 0`, the lower
bound be `e + δ ∑_μ (1 - cos k_μ)` (`momentumWeight`), with the variance term `δ`. If `L ≥ 2` and
`e` lies below the energy of the states outside the band, then every eigenvector `φ` that attains
the mass `e - E_0` is a multiple of `∑_{x,q} s_q Φ_{x,q}` (`restVector`), the sum of all translates.

*Proof.* The gap above the band shows that `φ` lies in the band. Its component orthogonal to the
state at rest would be an eigenvector of energy `e`, but the Rayleigh bounds exclude such an energy
there.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.eq_smul_restVector`: the uniqueness.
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
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]
  {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- **Uniqueness of the lightest state.** Under the hypotheses of the module docstring every state
`φ` that attains the mass `e - E_0` on the torus is a nonzero multiple of the state at rest
`∑_{x,q} s_q Φ_{x,q}`. -/
theorem IsLinkBasis.IsCovariantBand.eq_smul_restVector [Nonempty Q]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hL : 2 ≤ L) {s : Q → ℝ} (hs : ∀ i, s i * s i = 1)
    {e δ A : ℝ} (hδ : 0 < δ)
    (he : signedMatrix s (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1))
    (hform : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
        (e + δ * momentumWeight k) (e + A * momentumWeight k) δ)
    (hγ : e < E 0 + (1 - K * (θ / a)) * (a * (4 * c + g)))
    {φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hp : hb.IsTorusMassPair L D a β (e - E 0) (E 0) (Ψ 0) φ) :
    ∃ z : ℂ, z ≠ 0 ∧ φ = z • restVector Φ (fun i ↦ (s i : ℂ)) := by
  classical
  obtain ⟨-, hmem, -, hn, ho, -, heφ, -⟩ := hp
  rw [add_sub_cancel] at heφ
  let d := fun y : (Fin D → ZMod L) × Fin D → κ ↦ ∑ i, a * ev (y i)
  let V := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps
  have hT : IsSelfAdjoint V := isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hf : φ ∈ Submodule.span ℂ (Set.range Φ) := by
    have hc := (eq_sum_of_gap (d := d) hT h.mem_invariantLinks h.orthonormal h.eigen h.gap
      hγ hmem heφ).2
    rw [h.span_eq]
    rw [hc, Fin.sum_univ_succ, ho, zero_smul, zero_add]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  let v : Q → ℂ := fun i ↦ s i
  have hv : v ≠ 0 := by
    intro hz
    let i := Classical.arbitrary Q
    have hi : s i = 0 := Complex.ofReal_eq_zero.mp (congrFun hz i)
    simpa [hi] using hs i
  let W := restVector Φ v
  have hW : W ≠ 0 := restVector_ne_zero h.basis_orthonormal hv
  have hWe := energy_restVector (d := d) (T := V) h.basis_eigen h.shift_matrix
    (mulVec_of_signedMatrix hs he)
  let z := ⟪W, φ⟫_ℂ / ⟪W, W⟫_ℂ
  have hφ : φ = z • W := by
    let w := φ - z • W
    have hw : w ∈ Submodule.span ℂ (Set.range Φ) :=
      Submodule.sub_mem _ hf (Submodule.smul_mem _ _ (restVector_mem_span _ _))
    have hw' : ∀ x, (d x : ℂ) * w x + V w x = e * w x := by
      intro x
      change ∀ x, (d x : ℂ) * W x + V W x = e * W x at hWe
      change ∀ x, (d x : ℂ) * φ x + V φ x = e * φ x at heφ
      simp only [w, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination heφ x - z * hWe x
    have hwo : ⟪W, w⟫_ℂ = 0 := by
      rw [show w = φ - z • W from rfl, inner_sub_right, inner_smul_right,
        div_mul_cancel₀ _ (mt inner_self_eq_zero.mp hW), sub_self]
    apply sub_eq_zero.mp
    by_contra hne
    have hi := (bloch_eigenvalue_separation hT h.basis_orthonormal h.basis_eigen h.isHermitian
      h.shift_matrix hs hδ.le (u := fun k ↦ e + A * momentumWeight k) hform hw hne hw').1 hwo
    exact (lt_add_of_pos_right e (mul_pos hδ (firstMomentumWeight_pos hL))).not_ge hi
  refine ⟨z, fun hz ↦ ?_, hφ⟩
  simp [hφ, hz] at hn

end LGT.YangMills
