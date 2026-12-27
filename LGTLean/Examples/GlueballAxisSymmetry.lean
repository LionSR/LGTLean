/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballPlaneWaves
import LGTLean.Models.YangMills.AxisPermutation

/-!
# The permutations of the axes on the glueballs of `SU(2)`

On the torus with equal periods the permutations `σ` of the axes multiply the ground state by phases
and preserve the band of one glueball, since they commute with the Hamiltonian
(`LGT.YangMills.IsLinkBasis.IsGlueballBand.exists_axis_phase`). So they map the projections `g_p` of
the created states `tr U_p Ψ_0` to each other, up to the phase
(`LGT.YangMills.IsLinkBasis.IsCreatedFrame.relabelL2_created`), and the matrix `N` of the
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
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {D : ℕ} {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ} {ζ : ℂ}
  {g' y : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

/-- **The permutations of the axes on the ground state and on the band.** -/
theorem IsLinkBasis.IsGlueballBand.exists_axis_phase
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (ha : 0 < a) (hg : 0 < g)
    (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g) :
    ∃ ω : Equiv.Perm (Fin D) → ℂ, (∀ σ, ‖ω σ‖ = 1) ∧
      (∀ σ, relabelL2 (axisLinks L σ) (Ψ 0) = ω σ • Ψ 0) ∧
      ∀ σ, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
        relabelL2 (axisLinks L σ) w ∈ Submodule.span ℂ (Set.range Φ) := by
  have h1 : 4 * (K * θ) ≤ a * (g / 2) :=
    hsm'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  have h2 : 4 * (K * θ) ≤ a * 3 :=
    hsm'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
  have h3 : a * (3 + g / 2) ≤ (1 - K * (θ / a)) * (a * (3 + g)) := by
    have h5 := mul_le_mul_of_nonneg_left hsm ha.le
    linarith
  have h4 : 0 < a * g := mul_pos ha hg
  have hE0 : ∀ k, k ≠ 0 → E k ≠ E 0 := fun k hk h5 ↦ by
    have h6 := (abs_le.1 (h.energy k hk)).1
    rw [h5] at h6
    linarith
  have hEγ : ∀ k, E k < E 0 + (1 - K * (θ / a)) * (a * (3 + g)) := fun k ↦ by
    by_cases hk : k = 0
    · rw [hk]
      linarith
    · have h6 := (abs_le.1 (h.energy k hk)).2
      linarith
  have hTs : IsSelfAdjoint (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) :=
    isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hS := fun σ : Equiv.Perm (Fin D) ↦ hb.relabelL2_axisLinks_energy (L := L) (β := β) (a := a) σ
  have hF : ∀ (σ : Equiv.Perm (Fin D)), ∀ w ∈ invariantLinks b (hypercubicTorus L D),
      relabelL2 (axisLinks L σ) w ∈ invariantLinks b (hypercubicTorus L D) := fun σ w hw ↦
    relabelL2_mem_invariantLinks hb (axisLinks L σ) (σ := axisSites L σ) (src_axisLinks σ)
      (dst_axisLinks σ) hw
  have hE := h.eigen
  have hgap := h.gap
  dsimp only at hE hgap
  generalize (∑ p : PlaquetteIndex L D,
    hb.magneticOperator β (hypercubicSquares L D p).2.steps) = B at hTs hS hE hgap
  obtain ⟨ω, hω, h6, h7⟩ := exists_phase_of_gap
    (d := fun x : (Fin D → ZMod L) × Fin D → κ ↦ ∑ e, a * ev (x e)) hTs h.mem_invariantLinks
    h.orthonormal hE hgap hE0 hEγ
    (S := fun σ : Equiv.Perm (Fin D) ↦ relabelL2 (κ := κ) (axisLinks L σ))
    (fun σ w ↦ norm_relabelL2 _ _) hF hS
  exact ⟨ω, hω, h6, fun σ w hw ↦ by
    rw [h.span_eq] at hw ⊢
    exact h7 σ w hw⟩

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] [NeZero L] in
theorem relabelL2_axisLinks_inv (σ : Equiv.Perm (Fin D))
    (w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    relabelL2 (axisLinks L σ) (relabelL2 (axisLinks L σ⁻¹) w) = w := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [relabelL2_apply, relabelL2_apply]
  refine congrArg (fun x ↦ w x) (funext fun e ↦ ?_)
  change x (axisLinks L σ (axisLinks L σ⁻¹ e)) = x e
  congr 1
  refine Prod.ext (funext fun ν ↦ ?_) ?_
  · change e.1 (σ⁻¹.symm (σ.symm ν)) = e.1 ν
    exact congrArg e.1 (σ.apply_symm_apply ν)
  · exact σ.apply_symm_apply e.2

omit [μ.IsMulLeftInvariant] in
/-- **The permutations of the axes map the projections `g_p` to each other**, and also the vectors
`y_p = (H - E_0 - 3 a) g_p`. -/
theorem IsLinkBasis.IsCreatedFrame.relabelL2_created
    (hc : hb.IsCreatedFrame β a θ K Ψ E Φ ζ g' y) {ω : Equiv.Perm (Fin D) → ℂ}
    (hω : ∀ σ, relabelL2 (axisLinks L σ) (Ψ 0) = ω σ • Ψ 0)
    (hW : ∀ σ, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      relabelL2 (axisLinks L σ) w ∈ Submodule.span ℂ (Set.range Φ))
    (σ : Equiv.Perm (Fin D)) (p : PlaquetteIndex L D) :
    relabelL2 (axisLinks L σ) (g' p) = ω σ • g' (axisPlaquettes L σ p) ∧
      relabelL2 (axisLinks L σ) (y p) = ω σ • y (axisPlaquettes L σ p) := by
  have h1 : relabelL2 (axisLinks L σ) (g' p) = ω σ • g' (axisPlaquettes L σ p) := by
    set v := ω σ • g' (axisPlaquettes L σ p) - relabelL2 (axisLinks L σ) (g' p) with hv
    have hvW : v ∈ Submodule.span ℂ (Set.range Φ) := Submodule.sub_mem _
      (Submodule.smul_mem _ _ (hc.mem_span _)) (hW σ _ (hc.mem_span p))
    have h2 := hc.inner_sub_eq_zero (axisPlaquettes L σ p) v hvW
    have h3 := hc.inner_sub_eq_zero p _ (hW σ⁻¹ v hvW)
    rw [← inner_relabelL2 (axisLinks L σ), relabelL2_axisLinks_inv, map_sub] at h3
    have h4 : relabelL2 (axisLinks L σ) (hb.loopOperator (orientedSteps p false) (Ψ 0)) =
        ω σ • hb.loopOperator (orientedSteps (axisPlaquettes L σ p) false) (Ψ 0) := by
      have h5 := hb.relabelL2_axisLinks_loopOperator σ p (Ψ 0)
      rw [hω, map_smul] at h5
      exact h5
    rw [h4] at h3
    have h5 : ⟪v, v⟫_ℂ = 0 := by
      have h6 : v = (ω σ • hb.loopOperator (orientedSteps (axisPlaquettes L σ p) false) (Ψ 0) -
          relabelL2 (axisLinks L σ) (g' p)) - ω σ • (hb.loopOperator
            (orientedSteps (axisPlaquettes L σ p) false) (Ψ 0) - g' (axisPlaquettes L σ p)) := by
        rw [hv, smul_sub]
        abel
      refine (congrArg (fun w ↦ ⟪v, w⟫_ℂ) h6).trans ?_
      rw [inner_sub_right, inner_smul_right, h3, h2, mul_zero, sub_zero]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 h5)).symm
  refine ⟨h1, ?_⟩
  have h2 : ∀ p x, (y p + ((E 0 + 3 * a : ℝ) : ℂ) • g' p) x =
      ((∑ e, a * ev (x e) : ℝ) : ℂ) * g' p x + (∑ p : PlaquetteIndex L D,
        hb.magneticOperator β (hypercubicSquares L D p).2.steps) (g' p) x := fun p x ↦ by
    change y p x + ((E 0 + 3 * a : ℝ) : ℂ) * g' p x = _
    rw [hc.energy, sub_add_cancel]
  have h3 := hb.relabelL2_axisLinks_energy (β := β) (a := a) σ (g' p) _ (h2 p)
  have h4 : relabelL2 (axisLinks L σ) (y p + ((E 0 + 3 * a : ℝ) : ℂ) • g' p) =
      ω σ • (y (axisPlaquettes L σ p) + ((E 0 + 3 * a : ℝ) : ℂ) • g' (axisPlaquettes L σ p)) := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [h3 x, h1, map_smul]
    change _ * (ω σ * _) + ω σ * _ = ω σ * _
    rw [h2]
    ring
  rw [map_add, map_smul, h1, smul_add, smul_comm (ω σ)] at h4
  exact add_right_cancel h4

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- **The matrix of the Hamiltonian at rest is invariant under the permutations of the axes.** -/
theorem frame_axis {B : ℝ}
    (hbd : ∀ φ : PlaquetteIndex L D → ℂ, 1 / 8 * ∑ p, ‖φ p‖ ^ 2 ≤ ‖∑ p, φ p • g' p‖ ^ 2 ∧
      ‖∑ p, φ p • g' p‖ ^ 2 ≤ B * ∑ p, ‖φ p‖ ^ 2) {σ : Equiv.Perm (Fin D)} {z : ℂ} (hz : z ≠ 0)
    (h1 : ∀ p, relabelL2 (axisLinks L σ) (g' p) = z • g' (axisPlaquettes L σ p))
    (h2 : ∀ p, relabelL2 (axisLinks L σ) (y p) = z • y (axisPlaquettes L σ p))
    {N : Matrix (Directions D) (Directions D) ℂ}
    (hN : ∀ q', ∑ x, y (x, q') = ∑ q, N q q' • ∑ x, g' (x, q)) (q q' : Directions D) :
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
