/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PureGenerator
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Models.YangMills.VacuumGaugeInvariance
import LGTLean.Reduction.BandCovariance

/-!
# The ground state among all states is the lowest gauge-invariant one

At strong coupling, `160 e N (d - 1) |β| ≤ ρ c a` with `ρ < 1`, the ground state `Ω` of the pure
gauge theory on a finite lattice among all square-summable functions of the links is gauge invariant
(`LGT.YangMills.IsLinkBasis.linkFunctions_mem_invariantLinks`). So it is, up to a phase, the first
one of the gauge-invariant eigenvectors `Ψ_0, …, Ψ_m` with a gap above them, with the same energy
(`LGT.YangMills.IsLinkBasis.exists_phase_groundVector`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
  {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ} (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
  (hlen : ∀ p, (plaq p).2.length ≤ 4)
  (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
  (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)

include hb hs hlen hcard hΩ

/-- **The ground state among all states is gauge invariant.** -/
theorem IsLinkBasis.linkFunctions_mem_invariantLinks [DecidableEq ι] [μ.IsMulLeftInvariant]
    (hT : IsColourBasis T) : linkFunctions o V E Ω ∈ invariantLinks b Λ := by
  classical
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  refine mem_invariantLinks.2 fun g ↦ ?_
  let w : E → Module.End ℂ (Space D) := fun e ↦
    ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (Space D))
  have hw : ∀ e f f', basisInner b (w e f) (w e f') = basisInner b f f' := fun e f f' ↦ by
    rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_leftRight μ hD hU,
      ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      one_apply_eq_self]
  have h1 := hb.vacuumState_gauge_eq_one (η := Function.Embedding.refl E) (w := w) hw
    (B := Finset.univ) (g := g) (fun _ ↦ rfl) (fun t _ ↦ .inl ⟨t, rfl⟩)
    (fun e he ↦ absurd (Finset.mem_univ _) he) hT hs.gap_pos hs.pos hs.lt_one
    (hs.isStrongCoupling hlen hcard) hΩ
  -- the two forms of the gauge transformation agree
  have h2 : (productIsometry Finset.univ hw).toContinuousLinearMap = linksGaugeL2 b Λ g :=
    ext_ketL2_apply fun x y ↦ by
      rw [linksGaugeL2_ketL2 hb]
      change productIsometry Finset.univ hw (ketL2 y) x = _
      rw [productIsometry_ketL2_apply, ite_eq_left fun t ht ↦ absurd (Finset.mem_univ t) ht]
      rfl
  have h3 : ⟪linkFunctions o V E Ω, linksGaugeL2 b Λ g (linkFunctions o V E Ω)⟫_ℂ = 1 := by
    rw [← h2]
    exact h1
  have h4 : ‖linkFunctions o V E Ω‖ = 1 := (LinearIsometry.norm_map _ _).trans hΩ.norm_eq_one
  have h5 : ‖linksGaugeL2 b Λ g (linkFunctions o V E Ω)‖ = 1 := by
    rw [← h2]
    exact (LinearIsometry.norm_map _ _).trans h4
  exact ((inner_eq_one_iff_of_norm_eq_one h4 h5).1 h3).symm

/-- **The ground state is the first one of the gauge-invariant eigenvectors**, up to a phase, if
there is a gap above them and the first eigenvalue is smaller than the others. -/
theorem IsLinkBasis.exists_phase_groundVector [DecidableEq ι] [μ.IsMulLeftInvariant]
    (hT : IsColourBasis T) {m : ℕ} {Ψ : Fin (m + 1) → ConfigL2 E κ} {E' : Fin (m + 1) → ℝ} {γ : ℝ}
    (hΨF : ∀ i, Ψ i ∈ invariantLinks b Λ) (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * Ψ i x +
      (∑ p, hb.magneticOperator β (plaq p).2.steps) (Ψ i) x = E' i * Ψ i x)
    (hγ : ∀ w ∈ invariantLinks b Λ, ∀ z : ConfigL2 E κ, (∀ x, z x =
      ((∑ e, a * ev (x e) : ℝ) : ℂ) * w x +
        (∑ p, hb.magneticOperator β (plaq p).2.steps) w x) → (∀ i, ⟪Ψ i, w⟫_ℂ = 0) →
          γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) (h0 : ∀ i, i ≠ 0 → E' 0 < E' i) (hEγ : E' 0 < γ) :
    E₀ = E' 0 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ linkFunctions o V E Ω = z • Ψ 0 := by
  classical
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) (fun _ ↦ β) plaq hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  obtain ⟨U, hUH, -⟩ := hH.existsUnique_isGeneratedBy
  have hTs : IsSelfAdjoint (∑ p, hb.magneticOperator β (plaq p).2.steps) :=
    isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hΩF := hb.linkFunctions_mem_invariantLinks hs hlen hcard hΩ hT
  -- the ground state is an eigenvector
  have h1 : (Ω, (E₀ : ℂ) • Ω) ∈ U.generator.graph := by
    have h2 := UnitaryFlow.mem_generator_graph_of_rotate E₀ (hΩ.mem_generator_graph hUH)
    rwa [zero_add] at h2
  have h2 : ∀ x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * linkFunctions o V E Ω x +
      (∑ p, hb.magneticOperator β (plaq p).2.steps) (linkFunctions o V E Ω) x =
        E₀ * linkFunctions o V E Ω x := fun x ↦ by
    have h3 := (hb.mem_generator_graph_iff plaq (fun _ ↦ β) hUH).1 h1 x
    rw [map_smul] at h3
    exact h3.symm
  -- its energy is the lowest one
  have hsurj : ∃ Φ : ℓ²((V → Unit) × (E → κ), ℂ), linkFunctions o V E Φ = Ψ 0 := by
    let e : ((V → Unit) × (E → κ)) ≃ (E → κ) := Equiv.uniqueProd (E → κ) (V → Unit)
    refine ⟨embedL2 e.symm.toEmbedding (Ψ 0), lp.ext (funext fun k ↦ ?_)⟩
    have h3 := linkFunctions_apply o (embedL2 e.symm.toEmbedding (Ψ 0)) (default, k)
    exact h3.trans (embedL2_apply_map e.symm.toEmbedding (Ψ 0) k)
  obtain ⟨Φ, hΦ⟩ := hsurj
  have hΦ1 : ‖Φ‖ = 1 := by
    rw [← (linkFunctions o V E).norm_map, hΦ]
    exact hΨ.1 0
  have h3 : (Φ, (E' 0 : ℂ) • Φ) ∈ U.generator.graph := by
    refine (hb.mem_generator_graph_iff plaq (fun _ ↦ β) hUH).2 fun k ↦ ?_
    rw [map_smul, hΦ]
    exact (hE 0 k).symm
  have hle : E₀ ≤ E' 0 := by
    obtain ⟨δ, χ, Es, -, hδ0, hχ, hEs, hgap⟩ :=
      hb.exists_gap_above_cutoff_groundVectors hs hlen hcard hΩ
    have h4 := hΩ.gap_le_generator hH hUH hχ hEs hδ0 hgap
      (UnitaryFlow.mem_generator_graph_rotate E₀ h3)
    have h5 : ‖⟪Ω, Φ⟫_ℂ‖ ^ 2 ≤ 1 := by
      have h6 := norm_inner_le_norm (𝕜 := ℂ) Ω Φ
      rw [hΩ.norm_eq_one, hΦ1, one_mul] at h6
      exact pow_le_one₀ (norm_nonneg _) h6
    rw [← sub_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hΦ1, ← Complex.ofReal_sub] at h4
    have h7 : (((E' 0 - E₀ : ℝ) : ℂ) * (RCLike.ofReal (1 : ℝ) : ℂ) ^ 2).re = E' 0 - E₀ := by simp
    rw [h7] at h4
    nlinarith
  have hΩ1 : ‖linkFunctions o V E Ω‖ = 1 := (LinearIsometry.norm_map _ _).trans hΩ.norm_eq_one
  have heq : E₀ = E' 0 := by
    obtain ⟨h4, h5⟩ := eq_sum_of_gap (d := fun x : E → κ ↦ ∑ e, a * ev (x e)) hTs hΨF hΨ hE hγ
      (hle.trans_lt hEγ) hΩF h2
    by_contra hne
    have h6 : ∀ i, E' i ≠ E₀ := fun i ↦ by
      by_cases hi : i = 0
      · rw [hi]
        exact Ne.symm hne
      · exact (hle.trans_lt (h0 i hi)).ne'
    have h7 : linkFunctions o V E Ω = 0 := by
      rw [h5]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [h4 i (h6 i), zero_smul]
    rw [h7, norm_zero] at hΩ1
    exact zero_ne_one hΩ1
  refine ⟨heq, ⟪Ψ 0, linkFunctions o V E Ω⟫_ℂ, ?_, ?_⟩
  all_goals
    have h4 := eq_smul_of_gap (d := fun x : E → κ ↦ ∑ e, a * ev (x e)) hTs hΨF hΨ hE hγ
      (fun i hi ↦ (h0 i hi).ne') hEγ hΩF (by rw [← heq]; exact h2)
  · rw [h4, norm_smul, hΨ.1 0, mul_one] at hΩ1
    exact hΩ1
  · exact h4

end YangMills

end LGT

end
