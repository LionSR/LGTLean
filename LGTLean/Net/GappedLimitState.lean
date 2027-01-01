/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConvergentPotentials
import LGTLean.Net.LocalCore
import LGTLean.Net.SeveralVacua

/-!
# Locally indistinguishable levels with a uniform gap have one gapped limit state

Finite systems on larger and larger regions, with a Hamiltonian of finite range that may have its
own terms at the boundary, converge locally to an infinite system
(`ManyBody.ConvergesLocally`). Suppose that every finite system has finitely many orthonormal
eigenvectors `ψ_{i,k}`, the low levels, and a gap `Δ` above their span, uniform in the size, and
that the low levels are **locally indistinguishable** in the limit:

  `⟨ψ_{i,k}, X ψ_{i,k'}⟩ → z(X) δ_{k k'}` for every local operator `X`.

Then (`ManyBody.ConvergesLocally.exists_gapped_limitState`) there is one state `ω` of the C*-algebra
of the quasi-local operators to which all low levels converge, and in its Hilbert space the
Hamiltonian `H O Ω = [H, O] Ω` has a self-adjoint extension, the generator of the dynamics of the
infinite system, which has **`0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`**.

The number of the low levels of the finite systems is not visible in `ω`: this is what separates
levels that are degenerate because of a topological order from those of a broken symmetry, for which
a local operator distinguishes the levels and the limit states are several. The statement does not
say that `ω` is the only ground state of the dynamics of the infinite system: states with a single
charge that cannot be created by a local operator are not among the limits of the low levels.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} {I : Type*} {l : Filter I}

/-- A state of a C*-algebra is a contraction. -/
theorem norm_apply_le_of_map_one {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ω : A →ₚ[ℂ] ℂ} (h1 : ω 1 = 1) (X : A) : ‖ω X‖ ≤ ‖X‖ := by
  have hω := norm_gnsVector_one ω h1
  have h2 : ω X = ⟪gnsVector ω 1, ω.gnsStarAlgHom X (gnsVector ω 1)⟫_ℂ := by
    rw [gnsStarAlgHom_gnsVector, inner_gnsVector, star_one, one_mul, mul_one]
  rw [h2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hω, one_mul]
  have h3 := ContinuousLinearMap.le_opNorm (ω.gnsStarAlgHom X) (gnsVector ω 1)
  rw [hω, mul_one] at h3
  exact h3.trans (NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom X)

/-! ### Limits of matrix elements of local operators -/

/-- A quasi-local operator is approximated by local operators. -/
theorem exists_local_near (X : quasiLocalStarAlgebra 𝔼 κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S₀ : Finset 𝔼) (Y : quasiLocalStarAlgebra 𝔼 κ), Y.val ∈ (configNet 𝔼 κ).region S₀ ∧
      ‖X - Y‖ < ε := by
  have h1 := X.property
  rw [mem_quasiLocalStarAlgebra, ← SetLike.mem_coe, LocalNet.coe_quasiLocal,
    Metric.mem_closure_iff] at h1
  obtain ⟨Y, hY, hXY⟩ := h1 ε hε
  obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 hY
  exact ⟨S₀, ⟨Y, LocalNet.region_le_quasiLocal _ S₀ hS₀⟩, hS₀, by rwa [dist_eq_norm] at hXY⟩

private theorem norm_inner_sub_le {u v : ConfigL2 𝔼 κ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (X Y : quasiLocalStarAlgebra 𝔼 κ) : ‖⟪u, X.val v⟫_ℂ - ⟪u, Y.val v⟫_ℂ‖ ≤ ‖X - Y‖ := by
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hu, one_mul]
  have h1 := (X.val - Y.val).le_opNorm v
  rwa [hv, mul_one] at h1

/-- Matrix elements that converge for the local operators converge for the quasi-local ones. -/
theorem exists_tendsto_inner_of_local [l.NeBot] {u v : I → ConfigL2 𝔼 κ} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ S₀, ∀ X : quasiLocalStarAlgebra 𝔼 κ, X.val ∈ (configNet 𝔼 κ).region S₀ →
      ∃ z : ℂ, Tendsto (fun i ↦ ⟪u i, X.val (v i)⟫_ℂ) l (𝓝 z)) (X : quasiLocalStarAlgebra 𝔼 κ) :
    ∃ z : ℂ, Tendsto (fun i ↦ ⟪u i, X.val (v i)⟫_ℂ) l (𝓝 z) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X (ε := ε / 4) (by positivity)
  obtain ⟨z, hz⟩ := h S₀ Y hY
  refine ⟨Metric.ball z (ε / 2), ?_, fun a ha b hb ↦ ?_⟩
  · refine mem_map.2 ?_
    filter_upwards [Metric.tendsto_nhds.1 hz (ε / 4) (by positivity)] with i hi
    have h1 := norm_inner_sub_le (hu i) (hv i) X Y
    rw [← dist_eq_norm] at h1
    have h2 := dist_triangle (⟪u i, X.val (v i)⟫_ℂ) (⟪u i, Y.val (v i)⟫_ℂ) z
    change dist ⟪u i, X.val (v i)⟫_ℂ z < ε / 2
    linarith
  · have h1 := dist_triangle_right a b z
    rw [Metric.mem_ball] at ha hb
    linarith

/-- Matrix elements that tend to zero for the local operators do so for the quasi-local ones. -/
theorem tendsto_inner_zero_of_local {u v : I → ConfigL2 𝔼 κ} (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ S₀, ∀ X : quasiLocalStarAlgebra 𝔼 κ, X.val ∈ (configNet 𝔼 κ).region S₀ →
      Tendsto (fun i ↦ ⟪u i, X.val (v i)⟫_ℂ) l (𝓝 0)) (X : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun i ↦ ⟪u i, X.val (v i)⟫_ℂ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X (ε := ε / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (h S₀ Y hY) (ε / 2) (by positivity)] with i hi
  have h1 := norm_inner_sub_le (hu i) (hv i) X Y
  rw [← dist_eq_norm] at h1
  have h2 := dist_triangle (⟪u i, X.val (v i)⟫_ℂ) (⟪u i, Y.val (v i)⟫_ℂ) 0
  linarith

/-- **The limit state**: if the expectation values of the local operators in the unit vectors `u_i`
converge, there is a state of the C*-algebra of the quasi-local operators that is their limit. -/
theorem exists_limitState [l.NeBot] {u : I → ConfigL2 𝔼 κ} (hu : ∀ i, ‖u i‖ = 1)
    (h : ∀ S₀, ∀ X : quasiLocalStarAlgebra 𝔼 κ, X.val ∈ (configNet 𝔼 κ).region S₀ →
      ∃ z : ℂ, Tendsto (fun i ↦ ⟪u i, X.val (u i)⟫_ℂ) l (𝓝 z)) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ, ω 1 = 1 ∧
      ∀ X, Tendsto (fun i ↦ ⟪u i, X.val (u i)⟫_ℂ) l (𝓝 (ω X)) := by
  choose ω hω using exists_tendsto_inner_of_local hu hu h
  let φ : quasiLocalStarAlgebra 𝔼 κ →ₗ[ℂ] ℂ :=
    { toFun := ω
      map_add' := fun X Y ↦ tendsto_nhds_unique (hω (X + Y)) (((hω X).add (hω Y)).congr fun i ↦ by
        rw [← inner_add_right]; rfl)
      map_smul' := fun c X ↦ tendsto_nhds_unique (hω (c • X)) (((hω X).const_mul c).congr fun i ↦ by
        rw [← inner_smul_right]; rfl) }
  refine ⟨PositiveLinearMap.mk₀ φ fun X hX ↦ ?_, ?_, hω⟩
  · obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hX
    refine ge_of_tendsto (hω _) (Eventually.of_forall fun i ↦ ?_)
    change 0 ≤ ⟪u i, (star Y.val * Y.val) (u i)⟫_ℂ
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have h1 := Complex.zero_le_real.2 (sq_nonneg ‖Y.val (u i)‖)
    rwa [Complex.ofReal_pow] at h1
  · refine tendsto_nhds_unique (hω 1) (tendsto_const_nhds.congr fun i ↦ ?_)
    change (1 : ℂ) = ⟪u i, u i⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp

/-! ### The unitary group of a bounded Hamiltonian -/

section Bounded

variable {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hΦs : star Φ = Φ) (Λ : Finset 𝔼)

/-- Without on-site energies the generator is the bounded Hamiltonian. -/
theorem mem_generator_graph_onSiteFlow_zero_iff {x y : ConfigL2 𝔼 κ} :
    (x, y) ∈ (onSiteFlow (fun _ _ ↦ 0) hΦs Λ).generator.graph ↔
      y = Potential.totalOn Λ Φ x := by
  have h1 : (x, Potential.totalOn Λ Φ x) ∈
      (onSiteFlow (fun _ _ ↦ 0) hΦs Λ).generator.graph := by
    rw [UnitaryFlow.mem_graph_generator]
    have h2 : (x, 0) ∈
        (diagonalFlow fun k : 𝔼 → κ ↦ ∑ x ∈ Λ, (fun _ _ ↦ (0 : ℝ)) x (k x)).generatorGraph :=
      mem_generatorGraph_diagonalFlow_iff.2 fun k ↦ by simp
    have h3 := UnitaryFlow.mem_generatorGraph_perturb (isSymmetric_totalOn hΦs Λ) h2
    rwa [zero_sub, ← neg_smul] at h3
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h1⟩
  exact LinearPMap.mem_graph_snd_inj _ h h1 rfl

/-- An eigenvector of the Hamiltonian evolves by a phase. -/
theorem onSiteFlow_zero_apply_of_eigenvector {x : ConfigL2 𝔼 κ} {e : ℝ}
    (hx : Potential.totalOn Λ Φ x = (e : ℂ) • x) (t : ℝ) :
    onSiteFlow (fun _ _ ↦ 0) hΦs Λ t x = Complex.exp (((-(e * t) : ℝ) : ℂ) * Complex.I) • x := by
  have h1 := UnitaryFlow.mem_generator_graph_rotate e
    ((mem_generator_graph_onSiteFlow_zero_iff hΦs Λ).2 hx.symm)
  rw [sub_self, UnitaryFlow.mem_generator_graph_zero_iff] at h1
  have h2 := h1 t
  rw [UnitaryFlow.rotate_apply] at h2
  conv_rhs => rw [← h2, smul_smul, ← Complex.exp_add]
  have h3 : ((-(e * t) : ℝ) : ℂ) * Complex.I + ((e * t : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h3, Complex.exp_zero, one_smul]

/-- A subspace that the Hamiltonian preserves is preserved by the evolution. -/
theorem preserves_onSiteFlow_zero {F : Submodule ℂ (ConfigL2 𝔼 κ)} [F.HasOrthogonalProjection]
    (hF : ∀ x ∈ F, Potential.totalOn Λ Φ x ∈ F) :
    (onSiteFlow (fun _ _ ↦ 0) hΦs Λ).Preserves F := by
  refine UnitaryFlow.Preserves.perturb _ (fun t x hx ↦ ?_) hF
  convert hx using 1
  refine lp.ext (funext fun k ↦ ?_)
  rw [diagonalFlow_apply]
  simp

end Bounded

/-! ### The gapped limit state -/

variable [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ}
  {χ K : ℝ} {Λ : I → Finset 𝔼} {Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {ν : Type*} [Finite ν]

/-- A gap larger than every number below `Δ` is at least `Δ`. -/
theorem IsGappedOperator.of_forall_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →ₗ.[ℂ] E} {e Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ Δ', 0 < Δ' → Δ' < Δ → IsGappedOperator A e Δ') : IsGappedOperator A e Δ := by
  have h1 := h (Δ / 2) (by positivity) (by linarith)
  refine ⟨h1.isSelfAdjoint, h1.mem_spectrumSet, h1.exists_ground, hΔ, fun z hz hze ↦ ?_⟩
  obtain ⟨t, rfl, -⟩ := h1.exists_le z hz hze
  refine ⟨t, rfl, le_of_forall_lt fun x hx ↦ ?_⟩
  obtain ⟨Δ', h2, h3⟩ := exists_between (max_lt hΔ (sub_left_lt_of_lt_add hx) : max 0 (x - e) < Δ)
  obtain ⟨t', ht', h4⟩ := (h Δ' ((le_max_left _ _).trans_lt h2) h3).exists_le _ hz hze
  rw [Complex.ofReal_injective ht']
  linarith [(le_max_right 0 (x - e)).trans_lt h2]

/-- **A gapped state of the infinite system** with the potential `Φ`: a state `ω` that is invariant
under the dynamics, such that the dynamics is implemented in the Hilbert space of `ω` by a strongly
continuous unitary group `e^{-itH}`, the self-adjoint operator `H` extends `O Ω ↦ [H, O] Ω`, and `H`
has `0` as a simple eigenvalue and the rest of its spectrum in `[Δ, ∞)`. In particular `ω` is a
ground state. -/
structure IsGappedState (hΦ : IsDecayingPotential Φ) (ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ)
    (Δ : ℝ) : Prop where
  /-- The state is normalized. -/
  map_one : ω 1 = 1
  /-- The state is invariant. -/
  invariant : ∀ t X, ω (hΦ.starDynamics (fun _ _ ↦ 0) t X) = ω X
  /-- The vectors `O Ω` are dense, and `O Ω ↦ [H, O] Ω` is symmetric. -/
  symmetric : IsSymmetricRelation ω (localCommutators Φ)
  /-- The generator of the dynamics. -/
  exists_flow : ∃ h : IsStateFlow ω
      fun t ↦ (hΦ.starDynamics (fun _ _ ↦ 0) t).toAlgHom.toLinearMap,
    gnsHamiltonian ω (localCommutators Φ) ≤ h.unitaryFlow.generator ∧
      IsGappedOperator h.unitaryFlow.generator 0 Δ

omit [DecidableEq 𝔼] in
/-- The vectors of the local operators are dense in the Hilbert space of a state. -/
theorem dense_gnsVector_local (ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ) :
    Dense (gnsVector ω '' {X | ∃ S₀, X.val ∈ (configNet 𝔼 κ).region S₀}) := by
  have h1 : Dense {X : quasiLocalStarAlgebra 𝔼 κ | ∃ S₀, X.val ∈ (configNet 𝔼 κ).region S₀} :=
    fun X ↦ Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hε
      exact ⟨Y, ⟨S₀, hY⟩, by rwa [dist_eq_norm]⟩
  exact (denseRange_gnsVector ω).dense_image (continuous_gnsVector ω) h1

/-! ### Limits of eigenvectors -/

section Eigenvectors

omit [DecidableEq 𝔼] in
/-- The generator of the evolution with the energy `e` subtracted. -/
theorem mem_generator_graph_rotate_onSiteFlow_zero_iff (hΦs : star Φ = Φ) (Λ : Finset 𝔼) (e : ℝ)
    {x y : ConfigL2 𝔼 κ} : (x, y) ∈ ((onSiteFlow (fun _ _ ↦ 0) hΦs Λ).rotate e).generator.graph ↔
      y = Potential.totalOn Λ Φ x - (e : ℂ) • x := by
  have h1 := UnitaryFlow.mem_generator_graph_rotate e
    ((mem_generator_graph_onSiteFlow_zero_iff hΦs Λ (x := x)).2 rfl)
  exact ⟨fun h2 ↦ LinearPMap.mem_graph_snd_inj _ h2 h1 rfl, fun h2 ↦ h2 ▸ h1⟩

variable (h : ConvergesLocally l Φ' Λ Φ ρ s q χ K) {ψ : I → ConfigL2 𝔼 κ} {e : I → ℝ}
  (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
include h hψe

/-- **A limit of eigenvectors is a limit of vacua**: eigenvectors of finite systems that converge
locally, of any energies, with convergent local expectations. -/
theorem ConvergesLocally.isVacuumLimit (hψ1 : ∀ i, ‖ψ i‖ = 1)
    {ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X))) :
    IsVacuumLimit l (quasiLocalStarAlgebra 𝔼 κ).subtype ω
      (h.limit.isDecayingPotential.starDynamics fun _ _ ↦ 0) ψ
        fun i ↦ (onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i) where
  norm_eq_one := hψ1
  fixed i := UnitaryFlow.mem_generator_graph_zero_iff.1
    ((mem_generator_graph_rotate_onSiteFlow_zero_iff _ _ _).2 (by rw [hψe, sub_self]))
  tendsto_state := hω
  tendsto_flow t X := by
    simp only [UnitaryFlow.conj_rotate]
    exact h.tendsto_conj _ t X
  zero X := Subtype.ext (congrArg (fun Y ↦ Y.val)
    (h.limit.isDecayingPotential.dynamics_zero _ ⟨X.val, X.property⟩))
  add s t X := Subtype.ext (congrArg (fun Y ↦ Y.val)
    (h.limit.isDecayingPotential.dynamics_add _ s t ⟨X.val, X.property⟩))

/-- `(H - e) O ψ = [H, O] ψ` for an eigenvector `ψ`, eventually. -/
theorem ConvergesLocally.eventually_mem_generator_graph [l.NeBot]
    {p : quasiLocalStarAlgebra 𝔼 κ × quasiLocalStarAlgebra 𝔼 κ} (hp : p ∈ localCommutators Φ) :
    ∀ᶠ i in l, ((quasiLocalStarAlgebra 𝔼 κ).subtype p.1 (ψ i),
      (quasiLocalStarAlgebra 𝔼 κ).subtype p.2 (ψ i)) ∈
        ((onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i)).generator.graph := by
  filter_upwards [h.eventually_commutator_eq hp] with i hi
  refine (mem_generator_graph_rotate_onSiteFlow_zero_iff _ _ _).2 ?_
  change p.2.val (ψ i) = Potential.totalOn (Λ i) (Φ' i) (p.1.val (ψ i)) - (e i : ℂ) • p.1.val (ψ i)
  rw [← hi, _root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hψe, map_smul]

/-- The commutator with the Hamiltonian is symmetric in a limit of eigenvectors. -/
theorem ConvergesLocally.isSymmetricRelation [l.NeBot] {ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X))) :
    IsSymmetricRelation ω (localCommutators Φ) where
  symm p hp p' hp' := by
    refine tendsto_nhds_unique (hω _) ((hω _).congr' ?_)
    filter_upwards [h.eventually_mem_generator_graph hψe hp,
      h.eventually_mem_generator_graph hψe hp'] with i hi hi'
    have h1 := UnitaryFlow.inner_comm_of_mem_graph hi' hi
    change ⟪_, (star p.2.val * p'.1.val) _⟫_ℂ = ⟪_, (star p.1.val * p'.2.val) _⟫_ℂ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    exact h1
  dense := by
    refine (dense_gnsVector_local ω).mono ?_
    rintro _ ⟨X, ⟨S₀, hX⟩, rfl⟩
    obtain ⟨C, hC⟩ := h.limit.exists_mem_localCommutators hX
    exact ⟨(X, C), hC, rfl⟩

end Eigenvectors

/-- **The gap as a bound for the quadratic form.** Let `ψ` be a unit eigenvector of `H` with the
eigenvalue `e`, and let the energy of the part of `x` orthogonal to `ψ` be at least `e + Δ`. Then
`Δ (‖x‖² - |⟨ψ, x⟩|²) ≤ Re ⟨x, (H - e) x⟩`. -/
theorem form_gap_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {ψ : E} (hψ : ‖ψ‖ = 1) {e Δ : ℝ}
    (hψe : H ψ = (e : ℂ) • ψ) {x : E} (hx : (e + Δ) * ‖x - ⟪ψ, x⟫_ℂ • ψ‖ ^ 2 ≤
      (⟪x - ⟪ψ, x⟫_ℂ • ψ, H (x - ⟪ψ, x⟫_ℂ • ψ)⟫_ℂ).re) :
    Δ * (‖x‖ ^ 2 - ‖⟪ψ, x⟫_ℂ‖ ^ 2) ≤ (⟪x, H x - (e : ℂ) • x⟫_ℂ).re := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  set a := ⟪ψ, x⟫_ℂ with ha
  set w := x - a • ψ with hw
  have hw0 : ⟪ψ, w⟫_ℂ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp [ha]
  have hxw : x = w + a • ψ := by rw [hw, sub_add_cancel]
  have hsa : ⟪ψ, H w⟫_ℂ = 0 := by
    have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH ψ w
    change ⟪H ψ, w⟫_ℂ = ⟪ψ, H w⟫_ℂ at h2
    rw [← h2, hψe, inner_smul_left, hw0, mul_zero]
  have hw0' : ⟪w, ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, hw0, map_zero]
  have hn : ‖x‖ ^ 2 = ‖w‖ ^ 2 + ‖a‖ ^ 2 := by
    rw [hxw, @norm_add_sq ℂ, inner_smul_right, hw0', norm_smul, hψ]
    simp
  have hq : ⟪x, H x⟫_ℂ = ⟪w, H w⟫_ℂ + (e * ‖a‖ ^ 2 : ℝ) := by
    rw [hxw, map_add, map_smul, hψe, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, hsa, inner_smul_right, inner_smul_right, hw0',
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    have h3 : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    push_cast at h3 ⊢
    linear_combination (e : ℂ) * h3
  rw [hq]
  have h4 : ((e : ℂ) * ((‖x‖ : ℂ) ^ 2)).re = e * ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  change Δ * _ ≤ (⟪w, H w⟫_ℂ + _ - (e : ℂ) * ((‖x‖ : ℂ) ^ 2)).re
  rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, h4, hn]
  linarith

/-- **Locally indistinguishable levels with a uniform gap have one gapped limit state.** Let finite
systems converge locally to an infinite system, and let `ψ_{i,k}`, `k ∈ ν`, be orthonormal
eigenvectors of the finite system `i`. Suppose that

* the finite systems have the gap `Δ` in the limit, that is, every `Δ' < Δ` eventually, above the
  energy of each `ψ_{i,k}`, on the vectors orthogonal to all of them, in a preserved subspace `F_i`
  that contains the vectors `X ψ_{i,k}` for local `X` eventually (the space of the states of the
  finite system);
* no local operator distinguishes the levels or connects them in the limit:
  `⟨ψ_{i,k}, X ψ_{i,k'}⟩ → z(X) δ_{k k'}`.

Then all levels have the same limit `ω`, and `ω` is a state of the infinite system with the
gap `Δ`. -/
theorem ConvergesLocally.exists_gapped_limitState [l.NeBot] [l.IsCountablyGenerated] [Nonempty ν]
    (h : ConvergesLocally l Φ' Λ Φ ρ s q χ K) {Δ : ℝ} (hΔ : 0 < Δ)
    {F : I → Submodule ℂ (ConfigL2 𝔼 κ)} [∀ i, CompleteSpace (F i)]
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i) {ψ : I → ν → ConfigL2 𝔼 κ}
    (hψF : ∀ i k, ψ i k ∈ F i) (hψ : ∀ i, Orthonormal ℂ (ψ i)) {e : I → ν → ℝ}
    (hψe : ∀ i k, Potential.totalOn (Λ i) (Φ' i) (ψ i k) = (e i k : ℂ) • ψ i k)
    (hgap : ∀ Δ' < Δ, ∀ᶠ i in l, ∀ x ∈ F i, (∀ k, ⟪ψ i k, x⟫_ℂ = 0) → ∀ k,
      (e i k + Δ') * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    (hloc : ∀ S₀, ∀ᶠ i in l, ∀ X ∈ (configNet 𝔼 κ).region S₀, ∀ k, X (ψ i k) ∈ F i)
    (hind : ∀ S₀, ∀ X ∈ (configNet 𝔼 κ).region S₀, ∃ z : ℂ, ∀ k k',
      Tendsto (fun i ↦ ⟪ψ i k, X (ψ i k')⟫_ℂ) l (𝓝 (open Classical in if k = k' then z else 0))) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ,
      (∀ X k k', Tendsto (fun i ↦ ⟪ψ i k, X.val (ψ i k')⟫_ℂ) l
        (𝓝 (open Classical in if k = k' then ω X else 0))) ∧
      IsGappedState h.limit.isDecayingPotential ω Δ := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty ν›
  have hψ1 : ∀ i k, ‖ψ i k‖ = 1 := fun i ↦ (hψ i).1
  obtain ⟨ω, hω1, hω⟩ := exists_limitState (l := l) (u := fun i ↦ ψ i k₀) (fun i ↦ hψ1 i k₀)
    fun S₀ X hX ↦ by
      obtain ⟨z, hz⟩ := hind S₀ X.val hX
      exact ⟨z, by simpa using hz k₀ k₀⟩
  have hall : ∀ X k k', Tendsto (fun i ↦ ⟪ψ i k, X.val (ψ i k')⟫_ℂ) l
      (𝓝 (if k = k' then ω X else 0)) := fun X k k' ↦ by
    split_ifs with hk
    · subst hk
      -- the difference to the first level tends to zero
      obtain ⟨z, hz⟩ := exists_tendsto_inner_of_local (l := l) (u := fun i ↦ ψ i k)
        (v := fun i ↦ ψ i k) (fun i ↦ hψ1 i k) (fun i ↦ hψ1 i k) (fun S₀ X hX ↦ by
          obtain ⟨z, hz⟩ := hind S₀ X.val hX
          exact ⟨z, by simpa using hz k k⟩) X
      have h1 : z = ω X := by
        refine eq_of_forall_dist_le fun ε hε ↦ ?_
        obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X (ε := ε / 2) (by positivity)
        obtain ⟨w, hw⟩ := hind S₀ Y.val hY
        have h2 : ∀ (j : ν) (z : ℂ), Tendsto (fun i ↦ ⟪ψ i j, X.val (ψ i j)⟫_ℂ) l (𝓝 z) →
            dist z w ≤ ε / 2 := fun j z hz ↦ by
          have h3 := hw j j
          rw [ite_eq_left rfl] at h3
          refine le_of_tendsto (hz.dist h3) (Eventually.of_forall fun i ↦ ?_)
          rw [dist_eq_norm]
          exact (norm_inner_sub_le (hψ1 i j) (hψ1 i j) X Y).trans hXY.le
        have h4 := dist_triangle_right z (ω X) w
        linarith [h2 k z hz, h2 k₀ _ (hω X)]
      rwa [← h1]
    · exact tendsto_inner_zero_of_local (fun i ↦ hψ1 i k) (fun i ↦ hψ1 i k') (fun S₀ X hX ↦ by
        obtain ⟨z, hz⟩ := hind S₀ X.val hX
        simpa [hk] using hz k k') X
  refine ⟨ω, hall, ?_⟩
  have hgraph := fun i {x y : ConfigL2 𝔼 κ} ↦ mem_generator_graph_rotate_onSiteFlow_zero_iff
    (h.finite i).star_eq (Λ i) (e i k₀) (x := x) (y := y)
  have hvac := h.isVacuumLimit (fun i ↦ hψe i k₀) (fun i ↦ hψ1 i k₀) hω
  have hOC := fun p hp ↦ h.eventually_mem_generator_graph (fun i ↦ hψe i k₀) (p := p) hp
  have hδ := h.isSymmetricRelation (fun i ↦ hψe i k₀) hω
  refine ⟨hω1, hvac.apply_eq, hδ, hvac.isStateFlow hδ hOC, hvac.gnsHamiltonian_le hδ hOC, ?_⟩
  refine .of_forall_lt hΔ fun Δ' hΔ0 hΔ' ↦ ?_
  refine hvac.isGappedOperator_of_levels hδ hOC one_zero_mem_localCommutators hΔ0
    (dense_gnsVector_local ω) (F := F) (fun i t x hx ↦ ?_) (ν := {k // k ≠ k₀})
    (Ψ := fun i k ↦ ψ i k) (fun i k ↦ hψF i k) (fun i ↦ (hψ i).comp _ Subtype.val_injective)
    (fun i k ↦ (hψ i).2 k.property)
    (c := fun i k t ↦ Complex.exp ((e i k₀ * t : ℝ) * Complex.I) *
      Complex.exp (((-(e i k * t) : ℝ) : ℂ) * Complex.I)) (fun i k t ↦ ?_) ?_ (fun i ↦ hψF i k₀)
    (fun X ⟨S₀, hX⟩ ↦ (hloc S₀).mono fun i hi ↦ hi X.val hX k₀)
    fun X _ k ↦ ?_
  · exact (F i).smul_mem _ (preserves_onSiteFlow_zero (h.finite i).star_eq (Λ i) (hF i) t x hx)
  · rw [UnitaryFlow.rotate_apply,
      onSiteFlow_zero_apply_of_eigenvector (h.finite i).star_eq (Λ i) (hψe i k), smul_smul]
  · filter_upwards [hgap Δ' hΔ'] with i hi x y hxy hxF hx
    rw [(hgraph i).1 hxy]
    refine form_gap_of_orthogonal (Potential.isSelfAdjoint_totalOn (h.finite i).star_eq (Λ i))
      (hψ1 i k₀) (hψe i k₀) (hi _ (sub_mem hxF ((F i).smul_mem _ (hψF i k₀))) (fun k ↦ ?_) k₀)
    by_cases hk : k = k₀
    · rw [hk, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]
      simp
    · rw [inner_sub_right, inner_smul_right, (hψ i).2 hk, hx ⟨k, hk⟩, mul_zero, sub_zero]
  · have h1 := hall X k k₀
    rwa [ite_eq_right k.property] at h1

end ManyBody

end
