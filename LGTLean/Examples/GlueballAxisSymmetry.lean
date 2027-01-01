/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballHopping
import LGTLean.Models.YangMills.AxisPermutation
import LGTLean.Models.YangMills.AxisReflection
import LGTLean.Models.YangMills.GlueballPlaneWaves

/-!
# The permutations of the axes on the glueballs of `SU(2)`

On the torus with equal periods the permutations `σ` of the axes multiply the ground state by phases
and preserve the band of one glueball, since they commute with the Hamiltonian
(`LGT.YangMills.IsLinkBasis.IsGlueballBand.exists_axis_phase`). So they map the projections `g_p` of
the created states `tr U_p Ψ_0` to each other, up to the phase
(`LGT.YangMills.IsLinkBasis.IsCreatedFrame.map_created`), and the matrix `N` of the
Hamiltonian in the plane waves `∑_x g_{(x, q)}` with the momentum zero is invariant,
`N_{σ q, σ q'} = N_{q, q'}` (`LGT.YangMills.frame_axis`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c}
  {D : ℕ} {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ} {ζ : ℂ}
  {g' y : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

omit [μ.IsMulLeftInvariant] in
/-- **A symmetry of the Hamiltonian on the ground state and on the band.** It multiplies the ground
state by a phase and preserves the band. -/
theorem IsLinkBasis.IsGlueballBand.exists_symmetry_phase
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (ha : 0 < a) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    {S : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hS : IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) S) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ S (Ψ 0) = z • Ψ 0 ∧
      IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
        hb.magneticOperator β (hypercubicSquares L D p).2.steps)
        (Submodule.span ℂ (Set.range Φ)) S := by
  have h1 : 4 * (K * θ) ≤ a * (g / 2) :=
    hsm'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  have h2 : 4 * (K * θ) ≤ a * (4 * c) :=
    hsm'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
  have h3 : a * (4 * c + g / 2) ≤ (1 - K * (θ / a)) * (a * (4 * c + g)) := by
    have h5 := mul_le_mul_of_nonneg_left hsm ha.le
    linarith
  have h4 : 0 < a * g := mul_pos ha hg
  have h7 : 0 < a * (4 * c) := by
    rw [h.four_mul_casimir]
    positivity
  have hE0 : ∀ k, k ≠ 0 → E k ≠ E 0 := fun k hk h5 ↦ by
    have h6 := (abs_le.1 (h.energy k hk)).1
    rw [h5] at h6
    linarith
  have hEγ : ∀ k, E k < E 0 + (1 - K * (θ / a)) * (a * (4 * c + g)) := fun k ↦ by
    by_cases hk : k = 0
    · rw [hk]
      linarith
    · have h6 := (abs_le.1 (h.energy k hk)).2
      linarith
  have hTs : IsSelfAdjoint (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) :=
    isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  rw [h.span_eq]
  exact hS.exists_phase hTs h.mem_invariantLinks h.orthonormal h.eigen h.gap hE0 hEγ

/-- **The permutations of the axes on the ground state and on the band.** -/
theorem IsLinkBasis.IsGlueballBand.exists_axis_phase
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (ha : 0 < a) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g) :
    ∃ ω : Equiv.Perm (Fin D) → ℂ, (∀ σ, ‖ω σ‖ = 1) ∧
      (∀ σ, relabelL2 (axisLinks L σ) (Ψ 0) = ω σ • Ψ 0) ∧
      ∀ σ, IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
        hb.magneticOperator β (hypercubicSquares L D p).2.steps)
        (Submodule.span ℂ (Set.range Φ)) (relabelL2 (axisLinks L σ)) := by
  choose ω h1 h2 h3 using fun σ : Equiv.Perm (Fin D) ↦ h.exists_symmetry_phase ha hg hsm hsm'
    (S := relabelL2 (axisLinks L σ)) ⟨inner_relabelL2 _, fun w hw ↦
      relabelL2_mem_invariantLinks hb (axisLinks L σ) (σ := axisSites L σ) (src_axisLinks σ)
        (dst_axisLinks σ) hw, hb.relabelL2_axisLinks_energy σ⟩
  exact ⟨ω, h1, h2, h3⟩

omit [μ.IsMulLeftInvariant] in
/-- **A symmetry that permutes the operators `tr U_p` permutes the projections `g_p`**, up to the
phase of the ground state, and also the vectors `y_p = (H - E_0 - 4 a c) g_p`. -/
theorem IsLinkBasis.IsCreatedFrame.map_created
    (hc : hb.IsCreatedFrame id (fun _ ↦ false) β a θ K Ψ E Φ ζ g' y)
    {S : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hS : IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (Submodule.span ℂ (Set.range Φ)) S) {z : ℂ} (hz : S (Ψ 0) = z • Ψ 0)
    {p p' : PlaquetteIndex L D} (hp : ∀ w, S (hb.loopOperator (hypercubicSquares L D p).2.steps w) =
      hb.loopOperator (hypercubicSquares L D p').2.steps (S w)) :
    S (g' p) = z • g' p' ∧ S (y p) = z • y p' := by
  set W := Submodule.span ℂ (Set.range Φ) with hW
  have h1 : S (g' p) = z • g' p' := by
    set v := z • g' p' - S (g' p) with hv
    have hvW : v ∈ W := Submodule.sub_mem _ (Submodule.smul_mem _ _ (hc.mem_span _))
      (hS.mem _ (hc.mem_span p))
    -- the isometry maps the band onto itself
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ W, S u = v := by
      have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Φ)
      let A : W →ₗ[ℂ] W := (S : _ →ₗ[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ).restrict hS.mem
      have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu ↦ by
        have h2 : S u = 0 := congrArg Subtype.val hu
        have h3 := hS.inner u u
        rw [h2, inner_zero_left] at h3
        exact Subtype.ext (inner_self_eq_zero.1 h3.symm)
      obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hA) ⟨v, hvW⟩
      exact ⟨u, u.property, congrArg Subtype.val hu⟩
    have h2 : ⟪v, hb.loopOperator (orientedSteps p' false) (Ψ 0) - g' p'⟫_ℂ = 0 := by
      simpa only [id, Prod.mk.eta] using hc.inner_sub_eq_zero p' v hvW
    have h3 : ⟪u, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0 := by
      simpa only [id, Prod.mk.eta] using hc.inner_sub_eq_zero p u hu
    rw [← hS.inner, huv, map_sub] at h3
    have h4 : S (hb.loopOperator (orientedSteps p false) (Ψ 0)) =
        z • hb.loopOperator (orientedSteps p' false) (Ψ 0) := by
      have h5 := hp (Ψ 0)
      rw [hz, map_smul] at h5
      exact h5
    rw [h4] at h3
    have h5 : ⟪v, v⟫_ℂ = 0 := by
      have h6 : v = (z • hb.loopOperator (orientedSteps p' false) (Ψ 0) - S (g' p)) -
          z • (hb.loopOperator (orientedSteps p' false) (Ψ 0) - g' p') := by
        rw [hv, smul_sub]
        abel
      refine (congrArg (fun w ↦ ⟪v, w⟫_ℂ) h6).trans ?_
      rw [inner_sub_right, inner_smul_right, h3, h2, mul_zero, sub_zero]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 h5)).symm
  refine ⟨h1, ?_⟩
  have h2 : ∀ p x, (y p + ((E 0 + 4 * a * c : ℝ) : ℂ) • g' p) x =
      ((∑ e, a * ev (x e) : ℝ) : ℂ) * g' p x + (∑ p : PlaquetteIndex L D,
        hb.magneticOperator β (hypercubicSquares L D p).2.steps) (g' p) x := fun p x ↦ by
    change y p x + ((E 0 + 4 * a * c : ℝ) : ℂ) * g' p x = _
    rw [hc.energy, sub_add_cancel]
  have h3 := hS.energy (g' p) _ (h2 p)
  have h4 : S (y p + ((E 0 + 4 * a * c : ℝ) : ℂ) • g' p) =
      z • (y p' + ((E 0 + 4 * a * c : ℝ) : ℂ) • g' p') := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [h3 x, h1, map_smul]
    change _ * (z * _) + z * _ = z * _
    rw [h2]
    ring
  rw [map_add, map_smul, h1, smul_add, smul_comm z] at h4
  exact add_right_cancel h4

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- **The matrix of the Hamiltonian at rest is invariant under the permutations of the axes.** -/
theorem frame_axis {B : ℝ}
    (hbd : ∀ φ : PlaquetteIndex L D → ℂ, 1 / 8 * ∑ p, ‖φ p‖ ^ 2 ≤ ‖∑ p, φ p • g' p‖ ^ 2 ∧
      ‖∑ p, φ p • g' p‖ ^ 2 ≤ B * ∑ p, ‖φ p‖ ^ 2) {σ : Equiv.Perm (Fin D)} {z : ℂ} (hz : z ≠ 0)
    (h1 : ∀ p, relabelL2 (axisLinks L σ) (g' p) = z • g' (axisPlaquettes L σ p))
    (h2 : ∀ p, relabelL2 (axisLinks L σ) (y p) = z • y (axisPlaquettes L σ p))
    {N : Matrix (Plane D) (Plane D) ℂ}
    (hN : ∀ q', ∑ x, y (x, q') = ∑ q, N q q' • ∑ x, g' (x, q)) (q q' : Plane D) :
    N (axisDirections σ q) (axisDirections σ q') = N q q' := by
  have h3 : ∀ f : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
      (∀ p, relabelL2 (axisLinks L σ) (f p) = z • f (axisPlaquettes L σ p)) → ∀ q,
        relabelL2 (axisLinks L σ) (∑ x, f (x, q)) = z • ∑ x, f (x, axisDirections σ q) := by
    intro f hf q
    rw [map_sum, ← Equiv.sum_comp (axisSites L σ) fun x ↦ f (x, axisDirections σ q),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hf (x, q)
  have h4 := congrArg (relabelL2 (axisLinks L σ)) (hN q')
  rw [h3 y h2, map_sum, hN, Finset.smul_sum] at h4
  simp_rw [map_smul, h3 g' h1, smul_comm _ z] at h4
  rw [← Finset.smul_sum, ← Finset.smul_sum] at h4
  have h5 := smul_right_injective _ hz h4
  rw [← Equiv.sum_comp (axisDirections σ), ← sub_eq_zero, ← Finset.sum_sub_distrib] at h5
  simp_rw [← sub_smul] at h5
  rw [← Equiv.sum_comp (axisDirections σ).symm] at h5
  simp_rw [Equiv.apply_symm_apply] at h5
  have h6 := eq_zero_of_sum_planeWave hbd 1 (fun q ↦ N q (axisDirections σ q') -
    N ((axisDirections σ).symm q) q') (by simpa using h5)
  have h7 := congrFun h6 (axisDirections σ q)
  simp only [Equiv.symm_apply_apply] at h7
  exact sub_eq_zero.1 h7

end YangMills

end LGT

end
