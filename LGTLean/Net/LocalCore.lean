/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GNSFlow
import LGTLean.Net.GeneratorClosure
import LGTLean.Net.GroundVectorCommutator
import LGTLean.Net.OnSiteDynamics
import LGTLean.Net.ProductFormula.MomentGrowth

/-!
# Invariant cores and local commutators with unbounded on-site energies

**Cores.** Let `V t = e^{-itA}` be a strongly continuous unitary group and `S` a part of the graph
of its generator `A` with a dense domain. If `V t` maps `S` into the closure of `S`, then `A` is the
closure of `S` (`ManyBody.UnitaryFlow.generator_graph_eq_closure`): the domain of `S` is a core. For
the Hamiltonian `O Ω ↦ [H, O] Ω` of a state this is
`ManyBody.IsStateFlow.closure_gnsHamiltonian`.

**Commutators.** The pair `(O, C)` is a *flow commutator* of `V` if `O` maps the domain of `A` into
itself and `C = -i [A, O]` there (`ManyBody.UnitaryFlow.IsFlowCommutator`). It is evolved to
`(τ_t(O), τ_t(C))` (`ManyBody.UnitaryFlow.IsFlowCommutator.conj`) and changes by `-i [B, O]` with a
bounded perturbation `B` of `A` (`ManyBody.UnitaryFlow.IsFlowCommutator.perturb`). For a real
function `g` of the configuration it is the condition `K(x, y) = (g(x) - g(y)) O(x, y)` on the
matrix elements (`ManyBody.isFlowCommutator_diagonalFlow_iff`).

**Boundary terms.** For a decaying potential the commutator of a local observable, evolved in the
region `Λ`, with the terms that leave `Λ` tends to zero in the norm
(`ManyBody.IsDecayingPotential.tendsto_boundary_commutator`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter MeasureTheory Topology LGT LGT.PeriodicAverage
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

/-! ### Invariant cores -/

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : UnitaryFlow E}

theorem isClosed_generator_graph [CompleteSpace E] :
    IsClosed (V.generator.graph : Set (E × E)) := by
  have h : (V.generator.graph : Set (E × E)) =
      (fun p : E × E ↦ (p.1, -Complex.I • p.2)) ⁻¹' V.generatorGraph :=
    Set.ext fun p ↦ V.mem_graph_generator
  rw [h]
  exact V.isClosed_generatorGraph.preimage (by fun_prop)

/-- **An invariant core.** A part `S` of the graph of the generator with a dense domain, whose
closure contains the evolved pairs, has the graph of the generator as its closure. -/
theorem generator_graph_eq_closure [CompleteSpace E] {S : Submodule ℂ (E × E)}
    (hS : S ≤ V.generator.graph) (hd : Dense (Prod.fst '' (S : Set (E × E))))
    (hinv : ∀ p ∈ S, ∀ t, (V t p.1, V t p.2) ∈ S.topologicalClosure) :
    S.topologicalClosure = V.generator.graph := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ hS isClosed_generator_graph) ?_
  have h1z : 0 < (1 : ℂ).re := by norm_num
  -- the resolvent maps the domain of `S` into that of the closure
  have h1 : ∀ p ∈ S, (V.laplace 1 p.1, V.laplace 1 p.2) ∈ S.topologicalClosure := fun p hp ↦ by
    have h2 := (integrableOn_laplace (V := V) h1z p.1 0)
    have h3 := (integrableOn_laplace (V := V) h1z p.2 0)
    have h4 : (V.laplace 1 p.1, V.laplace 1 p.2) =
        ∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-(1 * t)) • V t p.1,
          Complex.exp (-(1 * t)) • V t p.2) := (integral_pair h2 h3).symm
    rw [h4]
    have h5 : IntegrableOn (fun t : ℝ ↦ ((Complex.exp (-(1 * t)) • V t p.1,
        Complex.exp (-(1 * t)) • V t p.2) : E × E)) (Set.Ioi 0) := h2.prodMk h3
    have : IsClosed (S.topologicalClosure : Set (E × E)) := S.isClosed_topologicalClosure
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (S.topologicalClosure.mkQL.integral_comp_comm h5).symm.trans
      (integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_))
    exact (Submodule.Quotient.mk_eq_zero _).2 (S.topologicalClosure.smul_mem _ (hinv p hp t))
  -- for a vector `x` of the domain take the resolvent of an approximation of `(1 + iA) x`
  rintro ⟨x, y⟩ hxy
  set w := (1 : ℂ) • x + Complex.I • y with hw
  have hx : V.laplace 1 w = x := laplace_apply_of_mem_graph h1z hxy
  have hc : Continuous fun u : E ↦ (V.laplace 1 u, Complex.I • ((1 : ℂ) • V.laplace 1 u - u)) := by
    have := V.continuous_laplace h1z
    fun_prop
  have h6 : ∀ u ∈ Prod.fst '' (S : Set (E × E)),
      (V.laplace 1 u, Complex.I • ((1 : ℂ) • V.laplace 1 u - u)) ∈ S.topologicalClosure := by
    rintro _ ⟨p, hp, rfl⟩
    have h7 := h1 p hp
    have h8 : V.laplace 1 p.2 = Complex.I • ((1 : ℂ) • V.laplace 1 p.1 - p.1) :=
      V.generator.mem_graph_snd_inj
        (Submodule.topologicalClosure_minimal _ hS isClosed_generator_graph h7)
        (laplace_mem_graph h1z p.1) rfl
    rwa [h8] at h7
  have h9 : (V.laplace 1 w, Complex.I • ((1 : ℂ) • V.laplace 1 w - w)) ∈ S.topologicalClosure :=
    (S.isClosed_topologicalClosure.preimage hc).closure_subset_iff.2 h6 (hd w)
  rw [hx, hw, one_smul, sub_add_cancel_left, smul_neg, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul, neg_neg] at h9
  exact h9

/-! ### Commutators with the generator -/

/-- **`C` is the commutator `-i [A, O]`** with the generator `A` of the group: `O` maps the graph of
`-iA` into itself, up to `C`. -/
def IsFlowCommutator (V : UnitaryFlow E) (O C : E →L[ℂ] E) : Prop :=
  ∀ p ∈ V.generatorGraph, (O p.1, O p.2 + C p.1) ∈ V.generatorGraph

/-- The commutator of the evolved observable is the evolved commutator. -/
theorem IsFlowCommutator.conj {O C : E →L[ℂ] E} (h : V.IsFlowCommutator O C) (t : ℝ) :
    V.IsFlowCommutator (V.conj t O) (V.conj t C) := fun p hp ↦ by
  have h1 := V.apply_mem_generatorGraph (h _ (V.apply_mem_generatorGraph hp t)) (-t)
  rw [map_add] at h1
  exact h1

/-- A bounded perturbation `B` of the generator adds `-i [B, O]` to the commutator. -/
theorem IsFlowCommutator.perturb [CompleteSpace E] {O C B : E →L[ℂ] E}
    (hB : (B : E →ₗ[ℂ] E).IsSymmetric) (h : V.IsFlowCommutator O C) :
    (V.perturb B hB).IsFlowCommutator O (C - Complex.I • (B * O - O * B)) := fun p hp ↦ by
  have h1 := mem_generatorGraph_perturb hB (h _ (mem_generatorGraph_of_perturb hB hp))
  convert h1 using 2
  simp only [_root_.sub_apply, _root_.smul_apply, map_add, map_smul,
    mul_apply_eq_comp]
  module

theorem IsFlowCommutator.of_perturb [CompleteSpace E] {O C B : E →L[ℂ] E}
    (hB : (B : E →ₗ[ℂ] E).IsSymmetric) (h : (V.perturb B hB).IsFlowCommutator O C) :
    V.IsFlowCommutator O (C + Complex.I • (B * O - O * B)) := fun p hp ↦ by
  have h1 := mem_generatorGraph_of_perturb hB (h _ (mem_generatorGraph_perturb hB hp))
  convert h1 using 2
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, map_sub, map_smul,
    mul_apply_eq_comp]
  module

end UnitaryFlow

section Diagonal

variable {I : Type*} {g : I → ℝ}

/-- **The domain of a diagonal operator.** -/
theorem mem_generatorGraph_diagonalFlow_iff {f v : ℓ²(I, ℂ)} :
    (f, v) ∈ (diagonalFlow g).generatorGraph ↔ ∀ k, v k = -Complex.I * (g k * f k) := by
  refine ⟨snd_apply_of_mem_generatorGraph, fun h ↦ ?_⟩
  have h1 := UnitaryFlow.laplace_mem_generatorGraph (V := diagonalFlow g) (z := 1) (by norm_num)
    (f - v)
  set x := (diagonalFlow g).laplace 1 (f - v) with hx
  have h2 : x = f := lp.ext (funext fun k ↦ by
    have h3 : x k - (f k - v k) = -Complex.I * (g k * x k) := by
      have h4 := snd_apply_of_mem_generatorGraph h1 k
      rw [one_smul] at h4
      exact h4
    have h5 : (1 + g k * Complex.I) * (x k - f k) = 0 := by
      rw [h k] at h3
      linear_combination h3
    refine sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left fun h6 ↦ ?_)
    simpa using congrArg Complex.re h6)
  rw [h2, one_smul, sub_sub_cancel] at h1
  exact h1

/-- **The commutator with a diagonal operator**: `(O, -iK)` is a flow commutator of the function `g`
exactly for `K(x, y) = (g(x) - g(y)) O(x, y)`. -/
theorem isFlowCommutator_diagonalFlow_iff {O K : ℓ²(I, ℂ) →L[ℂ] ℓ²(I, ℂ)} :
    (diagonalFlow g).IsFlowCommutator O (-Complex.I • K) ↔
      ∀ x y, K (ketL2 y) x = ((g x - g y : ℝ) : ℂ) * O (ketL2 y) x := by
  classical
  have h1 : ∀ y, (ketL2 y, (-Complex.I * g y) • ketL2 y) ∈ (diagonalFlow g).generatorGraph :=
    fun y ↦ mem_generatorGraph_diagonalFlow_iff.2 fun k ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, smul_eq_mul]
      split_ifs with h
      · rw [h, mul_assoc]
      · simp
  have h2 : ∀ x y, (O ((-Complex.I * g y) • ketL2 y) + (-Complex.I • K) (ketL2 y)) x =
      -Complex.I * g y * O (ketL2 y) x - Complex.I * K (ketL2 y) x := fun x y ↦ by
    rw [map_smul, _root_.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  constructor
  · intro h x y
    have h3 := mem_generatorGraph_diagonalFlow_iff.1 (h _ (h1 y)) x
    dsimp only at h3
    rw [h2] at h3
    have h4 : Complex.I * K (ketL2 y) x =
        Complex.I * (((g x - g y : ℝ) : ℂ) * O (ketL2 y) x) := by
      push_cast
      linear_combination -h3
    exact mul_left_cancel₀ Complex.I_ne_zero h4
  · intro h
    let b := Finsupp.basisSingleOne (R := ℂ) (ι := I)
    let D := diagonalEnd b fun k ↦ (g k : ℂ)
    have hD : ∀ k, D (b k) = (g k : ℂ) • b k := fun k ↦ diagonalEnd_basis _ k
    have h3 : (diagonalFlow g).generatorGraph ≤
        (LinearMap.range ((toL2 b).prod (-Complex.I • toL2 b ∘ₗ D))).topologicalClosure :=
      fun p hp ↦ by
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
        refine map_mem_closure continuous_subtype_val
          ((isInvariantCore_diagonalFlow hD).denseRange_toGraph ⟨p, hp⟩) ?_
        rintro _ ⟨m, rfl⟩
        exact ⟨m, rfl⟩
    let L : ℓ²(I, ℂ) × ℓ²(I, ℂ) →L[ℂ] ℓ²(I, ℂ) × ℓ²(I, ℂ) :=
      (O ∘L .fst ℂ _ _).prod (O ∘L .snd ℂ _ _ + (-Complex.I • K) ∘L .fst ℂ _ _)
    have h4 : (diagonalFlow g).generatorGraph ≤
        (diagonalFlow g).generatorGraph.comap L.toLinearMap := by
      refine h3.trans (Submodule.topologicalClosure_minimal _ ?_
        ((diagonalFlow g).isClosed_generatorGraph.preimage L.continuous))
      rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      have h5 : ((toL2 b).prod (-Complex.I • toL2 b ∘ₗ D)) (b y) =
          (ketL2 y, (-Complex.I * g y) • ketL2 y) := by
        refine Prod.ext (toL2_basis_eq_ketL2 y) ?_
        change -Complex.I • toL2 b (D (b y)) = _
        rw [hD, map_smul, toL2_basis_eq_ketL2, smul_smul]
      rw [h5]
      refine mem_generatorGraph_diagonalFlow_iff.2 fun x ↦ (h2 x y).trans ?_
      rw [h]
      change _ = -Complex.I * (g x * O (ketL2 y) x)
      push_cast
      ring
    exact fun p hp ↦ h4 hp

end Diagonal

/-! ### The terms at the boundary of a region -/

section Boundary

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  (E : 𝔼 → κ → ℝ)

omit [DecidableEq 𝔼] in
theorem conj_onSiteFlow_mem_region (hΦs : star Φ = Φ) (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ)
    {S₀ Λ : Finset 𝔼} (hSΛ : S₀ ⊆ Λ) {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region S₀) (t : ℝ) :
    (onSiteFlow E hΦs Λ).conj t X ∈ (configNet 𝔼 κ).region Λ :=
  mul_mem (mul_mem (onSiteFlow_mem E hΦs hΦ Λ _) ((configNet 𝔼 κ).mono hSΛ hX))
    (onSiteFlow_mem E hΦs hΦ Λ _)

/-- **The Lieb–Robinson bound for unbounded on-site energies**: the commutator of the evolved
observable with an operator on the region `Z`. -/
theorem norm_commutator_conj_onSiteFlow_le (hΦs : star Φ = Φ)
    (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ) {Λ : Finset 𝔼} {ω : 𝔼 → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {J : ℝ} (hωJ : ∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x)
    {S₀ : Finset 𝔼} (hS : ∀ x ∈ S₀, 1 ≤ ω x) {X Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region S₀) {Z : Finset 𝔼} (hY : Y ∈ (configNet 𝔼 κ).region Z)
    (t : ℝ) :
    ‖Y * (onSiteFlow E hΦs Λ).conj t X - (onSiteFlow E hΦs Λ).conj t X * Y‖ ≤
      2 * ‖Y‖ * ‖X‖ * (Real.exp (2 * J * |t|) * ∑ x ∈ Z, ω x) := by
  have h0 : 0 ≤ ∑ x ∈ Z, ω x := Finset.sum_nonneg fun x _ ↦ hω x
  have h1 := UnitaryFlow.tendsto_conj (tendsto_onSiteFlow_clip E hΦs Λ) t X
  refine norm_sub_le_of_tendsto (l := atTop) (by positivity)
    (X := fun R : ℕ ↦ Y * (UnitaryFlow.ofBounded _ (isSelfAdjoint_clipped E hΦs R Λ)).conj t X)
    (Y := fun R : ℕ ↦ (UnitaryFlow.ofBounded _ (isSelfAdjoint_clipped E hΦs R Λ)).conj t X * Y)
    (fun x ↦ (Y.continuous.tendsto _).comp (h1 x)) (fun x ↦ h1 (Y x)) fun R ↦ ?_
  rw [UnitaryFlow.conj_ofBounded]
  exact norm_lie_flow_onSite_le hΦ hΦs hω hωJ hS hX (clippedEnergy_mem E R)
    (isSelfAdjoint_clippedEnergy E R) hY t

/-- **The terms that leave the region `Λ` do not contribute in the limit** to the commutator with a
local observable evolved in `Λ`. -/
theorem IsDecayingPotential.tendsto_boundary_commutator (h : IsDecayingPotential Φ) {S₀ : Finset 𝔼}
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region S₀) (t : ℝ)
    {F : Finset 𝔼 → Finset 𝔼} (hF : ∀ Λ, Λ ⊆ F Λ) :
    Tendsto (fun Λ ↦ (Potential.totalOn (F Λ) Φ - Potential.totalOn Λ Φ) *
      (onSiteFlow E h.star_eq Λ).conj t X - (onSiteFlow E h.star_eq Λ).conj t X *
        (Potential.totalOn (F Λ) Φ - Potential.totalOn Λ Φ)) atTop (𝓝 0) := by
  obtain ⟨ω, J, hω, hJ, hS, hωJ, hsum⟩ := h.exists_weight S₀
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  set M := 2 * ‖X‖ * Real.exp (2 * J * |t|) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨G, hG⟩ := summable_iff_vanishing_norm.1 hsum (ε / (M + 1)) (by positivity)
  refine ⟨G.sup id, fun Λ hΛ ↦ ?_⟩
  rw [dist_zero_right]
  have h1 : Potential.totalOn (F Λ) Φ - Potential.totalOn Λ Φ =
      ∑ Z ∈ (F Λ).powerset \ Λ.powerset, Φ Z := by
    rw [Potential.totalOn, Potential.totalOn, ← Finset.sum_sdiff (Finset.powerset_mono.2 (hF Λ)),
      add_sub_cancel_right]
  rw [h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h2 := hG ((F Λ).powerset \ Λ.powerset) (by
    refine Finset.disjoint_left.2 fun Z hZ hZG ↦ (Finset.mem_sdiff.1 hZ).2 ?_
    exact Finset.mem_powerset.2 ((Finset.le_sup (f := id) hZG).trans hΛ))
  set q := ∑ Z ∈ (F Λ).powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x with hq
  have hq0 : 0 ≤ q :=
    Finset.sum_nonneg fun Z _ ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun x _ ↦ hω x)
  rw [Real.norm_of_nonneg hq0, lt_div_iff₀ (by positivity)] at h2
  calc _ ≤ ∑ Z ∈ (F Λ).powerset \ Λ.powerset, M * (‖Φ Z‖ * ∑ x ∈ Z, ω x) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ ↦ ?_)
        refine (norm_commutator_conj_onSiteFlow_le E h.star_eq h.isLocal hω (hωJ Λ) hS hX
          (h.isLocal Z) t).trans (le_of_eq ?_)
        rw [hM]
        ring
    _ = q * M := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ q * (M + 1) := by gcongr; linarith
    _ < ε := h2

end Boundary

/-! ### The Hamiltonian of a state -/

theorem continuous_gnsVector {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) : Continuous (gnsVector ω) := by
  have h : ∀ X, ω.gnsStarAlgHom X (gnsVector ω 1) = gnsVector ω X := fun X ↦ by
    rw [gnsStarAlgHom_gnsVector, mul_one]
  exact AddMonoidHomClass.continuous_of_bound (gnsVector ω) ‖gnsVector ω 1‖ fun X ↦ by
    rw [← h X, mul_comm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by gcongr; exact NonUnitalStarAlgHom.norm_apply_le ω.gnsStarAlgHom X)

/-- **The local Hamiltonian is essentially self-adjoint**: if the closure of the operator
`O Ω ↦ C Ω`, `(O, C) ∈ δ`, contains the evolved pairs `(τ_t(O) Ω, τ_t(C) Ω)`, then it is the
self-adjoint generator of the dynamics. -/
theorem IsStateFlow.closure_gnsHamiltonian {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ω : A →ₚ[ℂ] ℂ} {τ : ℝ → A →ₗ[ℂ] A} (h : IsStateFlow ω τ)
    {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
    (hle : gnsHamiltonian ω δ ≤ h.unitaryFlow.generator)
    (hinv : ∀ p ∈ δ, ∀ t, (gnsVector ω (τ t p.1), gnsVector ω (τ t p.2)) ∈
      (gnsGraph ω δ).topologicalClosure) :
    (gnsHamiltonian ω δ).IsClosable ∧
      (gnsHamiltonian ω δ).closure = h.unitaryFlow.generator := by
  have h1 : (gnsHamiltonian ω δ).graph.topologicalClosure = h.unitaryFlow.generator.graph := by
    refine UnitaryFlow.generator_graph_eq_closure (LinearPMap.le_graph_of_le hle) ?_ ?_
    · rw [hδ.graph_eq]
      refine hδ.dense.mono ?_
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rw [hδ.graph_eq]
      rintro _ ⟨p, hp, rfl⟩ t
      have h2 := hinv p hp (-t)
      rw [← h.unitaryFlow_gnsVector, ← h.unitaryFlow_gnsVector] at h2
      exact h2
  have h2 : (gnsHamiltonian ω δ).IsClosable := ⟨_, h1⟩
  exact ⟨h2, LinearPMap.eq_of_eq_graph (h2.graph_closure_eq_closure_graph.symm.trans h1)⟩

end ManyBody

end
