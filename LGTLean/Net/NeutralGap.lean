/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GappedLimitState
import LGTLean.Net.InvariantSector

/-!
# A gap for the observables of an invariant subspace

Let `ω` be a state of the infinite system that is invariant under the dynamics, and `S` a space of
quasi-local operators that contains `1`, such that the closure of the vectors `X Ω`, `X ∈ S`, is
preserved by the dynamics (`ManyBody.gnsSector`). *A gap of `ω` for the observables in `S`*
(`ManyBody.IsGappedStateOn`) is a gap of the Hamiltonian restricted to this subspace. An example are
the operators that commute with a set of conserved quantities: then the subspace contains the states
in which these have the same values as in `ω`.

`ManyBody.ConvergesLocally.isGappedStateOn`: if `ω` is a limit of eigenvectors `ψ_i` of finite
systems, `F_i` are subspaces preserved by their Hamiltonians that contain `ψ_i` and, for large `i`,
`X ψ_i` for `X ∈ S`, and all vectors in `F_i` orthogonal to `ψ_i` have an energy of at least `Δ`
above that of `ψ_i`, then `ω` has the gap `Δ` for the observables in `S`.

If `S` consists of all local operators the subspace is the whole Hilbert space, and the gap is that
of `ManyBody.IsGappedState`; for this case, with several levels, see
`ManyBody.ConvergesLocally.exists_gapped_limitState`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Set Topology LGT
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

/-! ### The sector of a space of observables -/

section Abstract

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ω : A →ₚ[ℂ] ℂ}

/-- **A gap for the observables in `S`**: the closure of the vectors `X Ω`, `X ∈ S`, is preserved by
the unitary group `e^{-itH}` of the dynamics, and the restriction of `H` to it has `0` as a simple
eigenvalue and the rest of its spectrum in `[Δ, ∞)`. -/
def IsStateFlow.HasGapOn {τ : ℝ → A →ₗ[ℂ] A} (h : IsStateFlow ω τ) (S : Submodule ℂ A) (Δ : ℝ) :
    Prop :=
  ∃ hS : h.unitaryFlow.Preserves (gnsSector ω S),
    IsGappedOperator (UnitaryFlow.restrict hS).generator 0 Δ

/-- The vectors of the closure of `S` are in the sector of `S`. -/
theorem gnsVector_mem_gnsSector_of_mem_closure {S : Submodule ℂ A} {X : A}
    (hX : X ∈ closure (S : Set A)) : gnsVector ω X ∈ gnsSector ω S :=
  map_mem_closure (continuous_gnsVector ω) hX fun Y hY ↦ ⟨Y, hY, rfl⟩

/-- The sector is preserved if the dynamics maps `S` to the closure of `S`. -/
theorem IsStateFlow.preserves_gnsSector_of_closure {τ : ℝ → A →ₗ[ℂ] A} (h : IsStateFlow ω τ)
    {S : Submodule ℂ A} (hS : ∀ t, ∀ X ∈ S, τ t X ∈ closure (S : Set A)) :
    h.unitaryFlow.Preserves (gnsSector ω S) := fun t x hx ↦ by
  have h1 : MapsTo (h.unitaryFlow t) (S.map (gnsVector ω) : Set ω.GNS) (gnsSector ω S) := by
    rintro _ ⟨X, hX, rfl⟩
    rw [h.unitaryFlow_gnsVector]
    exact gnsVector_mem_gnsSector_of_mem_closure (hS _ X hX)
  have h2 := map_mem_closure (h.unitaryFlow t).continuous hx h1
  have h3 : IsClosed (gnsSector ω S : Set ω.GNS) := Submodule.isClosed_topologicalClosure _
  rwa [h3.closure_eq] at h2

/-- The gap for the observables in `S` in a limit of vacua. -/
theorem IsVacuumLimit.hasGapOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {I : Type*} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E} {N : I → UnitaryFlow E}
    (h : IsVacuumLimit l π ω τ Ω N) {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
    (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)
    (h1 : (1, 0) ∈ δ) {Δ : ℝ} (hΔ : 0 < Δ) {S : Submodule ℂ A} (hS1 : 1 ∈ S)
    (hSτ : ∀ t, ∀ X ∈ S, τ t X ∈ closure (S : Set A))
    (hgap : ∀ Δ' < Δ, ∀ X ∈ S, ∀ᶠ i in l,
      ((N i).gapIntegral Δ' (π X (Ω i) - ⟪Ω i, π X (Ω i)⟫_ℂ • Ω i)).im ≤ 0) :
    (h.isStateFlow hδ hOC).HasGapOn S Δ := by
  have hpres := (h.isStateFlow hδ hOC).preserves_gnsSector_of_closure hSτ
  exact ⟨hpres, .of_forall_lt hΔ fun Δ' hΔ0 hΔ' ↦ h.isGappedOperator_gnsSector hδ hOC h1 hΔ0 hS1
    hpres fun X hX ↦ ⟨fun i ↦ π X (Ω i), by simp, hgap Δ' hΔ' X hX⟩⟩

end Abstract

/-- **The quadratic form on an invariant subspace of finite dimension**: if every eigenvalue with an
eigenvector in the subspace is at least `e`, then `⟨x, H x⟩ ≥ e ‖x‖²` on the subspace. -/
theorem mul_sq_le_form_of_eigenvalues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {K : Submodule ℂ E}
    [FiniteDimensional ℂ K] (hHK : ∀ y ∈ K, H y ∈ K) {e : ℝ}
    (he : ∀ y ∈ K, y ≠ 0 → ∀ m : ℝ, H y = (m : ℂ) • y → e ≤ m) {x : E} (hx : x ∈ K) :
    e * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  set T : K →ₗ[ℂ] K := (H : E →ₗ[ℂ] E).restrict hHK with hT
  have hsym : (H : E →ₗ[ℂ] E).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH
  have hTs : T.IsSymmetric := fun y z ↦ hsym y z
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hne : Nontrivial K := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  -- the lowest value of the quadratic form is an eigenvalue
  have h1 := hTs.hasEigenvalue_iInf_of_finiteDimensional
  set m : ℝ := ⨅ y : {y : K // y ≠ 0}, RCLike.re ⟪T y, y⟫_ℂ / ‖(y : K)‖ ^ 2 with hm
  obtain ⟨y, hy⟩ := h1.exists_hasEigenvector
  have h2 : e ≤ m := he y y.property (fun h0 ↦ hy.2 (Subtype.ext h0)) m
    (congrArg Subtype.val hy.apply_eq_smul)
  have hb : BddBelow (Set.range fun y : {y : K // y ≠ 0} ↦
      RCLike.re ⟪T y, y⟫_ℂ / ‖(y : K)‖ ^ 2) := by
    refine ⟨-‖H‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy0 : 0 < ‖(y : K)‖ := norm_pos_iff.2 y.property
    dsimp only
    rw [le_div_iff₀ (by positivity)]
    have h3 : ‖⟪T y, (y : K)⟫_ℂ‖ ≤ ‖H‖ * ‖(y : K)‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
    have h4 := (abs_le.1 (RCLike.abs_re_le_norm ⟪T y, (y : K)⟫_ℂ)).1
    linarith
  have h3 : m ≤ RCLike.re ⟪T ⟨x, hx⟩, (⟨x, hx⟩ : K)⟫_ℂ / ‖(⟨x, hx⟩ : K)‖ ^ 2 :=
    ciInf_le hb (⟨⟨x, hx⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩ : {y : K // y ≠ 0})
  have hx1 : 0 < ‖(⟨x, hx⟩ : K)‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0 : 0 < ‖x‖) 2
  rw [le_div_iff₀ hx1] at h3
  have h4 : RCLike.re ⟪T ⟨x, hx⟩, (⟨x, hx⟩ : K)⟫_ℂ = (⟪x, H x⟫_ℂ).re := by
    change (⟪H x, x⟫_ℂ).re = _
    rw [← inner_conj_symm, Complex.conj_re]
  rw [h4] at h3
  exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h3

/-! ### Limits of finite systems -/

variable {𝔼 κ : Type*} {I : Type*} {l : Filter I} [DecidableEq 𝔼]
  {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ}
  {χ K : ℝ} {Λ : I → Finset 𝔼} {Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-- **A state of the infinite system with a gap for the observables in `S`**: a state `ω` that is
invariant under the dynamics, such that the dynamics is implemented in the Hilbert space of `ω` by a
strongly continuous unitary group `e^{-itH}`, the self-adjoint operator `H` extends
`O Ω ↦ [H, O] Ω`, the closure of the vectors `X Ω`, `X ∈ S`, is preserved, and the restriction of
`H` to it has `0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`. -/
structure IsGappedStateOn (hΦ : IsDecayingPotential Φ) (ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ)
    (S : Submodule ℂ (quasiLocalStarAlgebra 𝔼 κ)) (Δ : ℝ) : Prop where
  /-- The state is normalized. -/
  map_one : ω 1 = 1
  /-- The state is invariant. -/
  invariant : ∀ t X, ω (hΦ.starDynamics (fun _ _ ↦ 0) t X) = ω X
  /-- The vectors `O Ω` are dense, and `O Ω ↦ [H, O] Ω` is symmetric. -/
  symmetric : IsSymmetricRelation ω (localCommutators Φ)
  /-- The generator of the dynamics, and the gap. -/
  exists_flow : ∃ h : IsStateFlow ω
      fun t ↦ (hΦ.starDynamics (fun _ _ ↦ 0) t).toAlgHom.toLinearMap,
    gnsHamiltonian ω (localCommutators Φ) ≤ h.unitaryFlow.generator ∧ h.HasGapOn S Δ

/-- **A conserved quantity is fixed by the dynamics.** -/
theorem ConvergesLocally.starDynamics_eq_self [l.NeBot] (h : ConvergesLocally l Φ' Λ Φ ρ s q χ K)
    {X : quasiLocalStarAlgebra 𝔼 κ} (hX : (X, 0) ∈ localCommutators Φ) (t : ℝ) :
    h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X = X := by
  refine Subtype.ext (tendsto_nhds_unique (h.tendsto_conj (fun _ _ ↦ 0) t X)
    (tendsto_const_nhds.congr' ?_))
  filter_upwards [h.eventually_commutator_eq hX] with i hi
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : Potential.totalOn (Λ i) (Φ' i) * X.val = X.val * Potential.totalOn (Λ i) (Φ' i) :=
    sub_eq_zero.1 hi
  have h2 := UnitaryFlow.apply_comm_of_mem_graph (A := X.val)
    (V := onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)) fun x y hxy ↦ by
      rw [mem_generator_graph_onSiteFlow_zero_iff] at hxy ⊢
      rw [hxy, ← mul_apply_eq_comp, ← h1, mul_apply_eq_comp]
  rw [UnitaryFlow.conj_apply, h2]
  rw [UnitaryFlow.neg_apply_apply]

/-- **The gap of a limit state for the observables in an invariant space**, from a gap of the finite
systems on subspaces. -/
theorem ConvergesLocally.isGappedStateOn [l.NeBot] [l.IsCountablyGenerated]
    (h : ConvergesLocally l Φ' Λ Φ ρ s q χ K) {Δ : ℝ} (hΔ : 0 < Δ)
    {F : I → Submodule ℂ (ConfigL2 𝔼 κ)} [∀ i, CompleteSpace (F i)]
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i) {ψ : I → ConfigL2 𝔼 κ}
    (hψF : ∀ i, ψ i ∈ F i) (hψ1 : ∀ i, ‖ψ i‖ = 1) {e : I → ℝ}
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hgap : ∀ Δ' < Δ, ∀ᶠ i in l, ∀ x ∈ F i, ⟪ψ i, x⟫_ℂ = 0 →
      (e i + Δ') * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    {ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ} (hω1 : ω 1 = 1)
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X)))
    {S : Submodule ℂ (quasiLocalStarAlgebra 𝔼 κ)} (hS1 : 1 ∈ S)
    (hSF : ∀ X ∈ S, ∀ᶠ i in l, X.val (ψ i) ∈ F i)
    (hSτ : ∀ t, ∀ X ∈ S, h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X ∈
      closure (S : Set (quasiLocalStarAlgebra 𝔼 κ))) :
    IsGappedStateOn h.limit.isDecayingPotential ω S Δ := by
  have hgraph := fun i {x y : ConfigL2 𝔼 κ} ↦ mem_generator_graph_rotate_onSiteFlow_zero_iff
    (h.finite i).star_eq (Λ i) (e i) (x := x) (y := y)
  have hvac := h.isVacuumLimit hψe hψ1 hω
  have hOC := fun p hp ↦ h.eventually_mem_generator_graph hψe (p := p) hp
  have hδ := h.isSymmetricRelation hψe hω
  refine ⟨hω1, hvac.apply_eq, hδ, hvac.isStateFlow hδ hOC, hvac.gnsHamiltonian_le hδ hOC,
    hvac.hasGapOn hδ hOC one_zero_mem_localCommutators hΔ hS1 hSτ fun Δ' hΔ' X hX ↦ ?_⟩
  filter_upwards [hgap Δ' hΔ', hSF X hX] with i hi hXi
  refine UnitaryFlow.im_nonpos_of_gap_of_levels (ν := Empty) (hψ1 i) (hvac.fixed i)
    (F := F i) (fun t x hx ↦ ?_) (hψF i) (Ψ := fun k ↦ k.elim) (c := fun k ↦ k.elim)
    (fun k ↦ k.elim) (fun k ↦ k.elim) (fun x y hxy hxF _ ↦ ?_) hXi fun k ↦ k.elim
  · exact (F i).smul_mem _ (preserves_onSiteFlow_zero (h.finite i).star_eq (Λ i) (hF i) t x hx)
  · rw [(hgraph i).1 hxy]
    refine form_gap_of_orthogonal (Potential.isSelfAdjoint_totalOn (h.finite i).star_eq (Λ i))
      (hψ1 i) (hψe i) (hi _ (sub_mem hxF ((F i).smul_mem _ (hψF i))) ?_)
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]
    simp

end ManyBody

end
