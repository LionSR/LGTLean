/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.Leakage.StrongLimit
import LGTLean.Net.Leakage.LocalObservable
import LGTLean.Net.Leakage.Window
import LGTLean.Net.LocalSchriefferWolff.InfiniteDynamics
import LGTLean.Net.OnSiteFlowComparison
import LGTLean.Net.ProductFormula.GeneratorGraph
import LGTLean.Net.QuasiLocalPropagator

/-!
# The dynamics of an infinite system with unbounded on-site energies

Let `𝔼` be a set of sites of any size, each with the states `κ`, which may be infinitely many. In a
finite region `Λ` let

  `H_Λ = Σ_{x ∈ Λ} E_x + Σ_{Z ⊆ Λ} Φ_Z`

on `ℓ²(𝔼 → κ)`, where `E_x` is a real function of the state of the site `x`, without a bound, and
`Φ` is a bounded self-adjoint local potential. The unitary group `e^{-itH_Λ}` is
`ManyBody.onSiteFlow`. If `Φ` is a *decaying potential* (`ManyBody.IsDecayingPotential`), then for
every quasi-local operator `X`

  `τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}`

exists in the norm (`ManyBody.IsDecayingPotential.tendsto_dynamics`), and `τ_t` is a group of
isometric automorphisms of the quasi-local algebra (`ManyBody.IsDecayingPotential.dynamics`). The
on-site energies do not enter the hypothesis. In general `t ↦ τ_t(X)` is not continuous in the norm,
because of the on-site energies.

**The hypothesis.** For every finite region `S₀` there are a weight `ω ≥ 0` on the sites with
`ω ≥ 1` on `S₀` and a constant `J` with `Σ_{Z ∋ x} ‖Φ_Z‖ Σ_{y ∈ Z} ω(y) ≤ J ω(x)`, and
`Σ_Z ‖Φ_Z‖ Σ_{x ∈ Z} ω(x)` converges. On a lattice, with terms of bounded range and norm, any weight
that decays exponentially with the distance from `S₀` will do.

**Method.** With the energies `E_x` clipped to `[-R, R]` the Hamiltonians are bounded, and
`ManyBody.norm_flow_onSite_sub_flow_onSite_le` bounds the difference of the evolutions in two
regions, uniformly in `R`. For `R → ∞` the unitary groups converge strongly
(`ManyBody.tendsto_onSiteFlow_clip`), and the bound is preserved
(`ManyBody.norm_onSite_heisenberg_sub_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT LGT.PeriodicAverage
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

/-! ### The Heisenberg picture of a unitary group -/

namespace UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : UnitaryFlow E)

/-- The bounded operator `V t`. -/
def toCLM (t : ℝ) : E →L[ℂ] E := (V t).toContinuousLinearMap

@[simp]
theorem toCLM_apply (t : ℝ) (x : E) : V.toCLM t x = V t x := rfl

/-- **The Heisenberg picture** of the unitary group `V t = e^{-itH}`: the evolved observable
`e^{itH} X e^{-itH}`. -/
def heisenberg (t : ℝ) (X : E →L[ℂ] E) : E →L[ℂ] E := V.toCLM (-t) * X * V.toCLM t

theorem heisenberg_apply (t : ℝ) (X : E →L[ℂ] E) (x : E) :
    V.heisenberg t X x = V (-t) (X (V t x)) := rfl

theorem toCLM_mul (s t : ℝ) : V.toCLM s * V.toCLM t = V.toCLM (s + t) :=
  ContinuousLinearMap.ext fun x ↦ (V.map_add s t x).symm

theorem toCLM_zero : V.toCLM 0 = 1 := ContinuousLinearMap.ext V.map_zero

variable [CompleteSpace E]

theorem star_toCLM (t : ℝ) : star (V.toCLM t) = V.toCLM (-t) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪V (-t) x, y⟫_ℂ = ⟪x, V t y⟫_ℂ
  rw [V.inner_apply_left, neg_neg]

theorem toCLM_mem_unitary (t : ℝ) : V.toCLM t ∈ unitary (E →L[ℂ] E) := by
  rw [Unitary.mem_iff, star_toCLM, toCLM_mul, toCLM_mul, neg_add_cancel, add_neg_cancel, toCLM_zero]
  exact ⟨rfl, rfl⟩

omit [CompleteSpace E] in
/-- **A unitary group is determined by a generator defined on the whole space.** -/
theorem eq_of_forall_mem {U : UnitaryFlow E} {B : E → E}
    (hU : ∀ x, (x, B x) ∈ U.generatorGraph) (hV : ∀ x, (x, B x) ∈ V.generatorGraph) : U = V := by
  refine UnitaryFlow.ext fun t x ↦ ?_
  have h1 : ∀ s, HasDerivAt (fun s ↦ V (-1 * s) (U s x)) 0 s := fun s ↦ by
    have h2 := hasDerivAt_apply_comp (V := V) (hasDerivAt_of_apply_mem (hU (U s x)))
      (hV (U s x)) (-1)
    simpa using h2
  have h2 := is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt) (fun s ↦ (h1 s).deriv) t 0
  simp only [neg_one_mul, neg_zero, UnitaryFlow.map_zero] at h2
  rw [← V.apply_neg_apply t (U t x), h2]

theorem ofBounded_heisenberg {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) (X : E →L[ℂ] E) :
    (ofBounded H hH).heisenberg t X = flow H t X := by
  have h1 : ∀ s : ℝ, (ofBounded H hH).toCLM s =
      NormedSpace.exp ((-s) • (Complex.I • H)) := fun s ↦ by
    refine ContinuousLinearMap.ext fun x ↦ (ofBounded_apply' H hH s x).trans ?_
    rw [neg_smul, neg_smul, smul_neg]
  rw [heisenberg, h1, h1, neg_neg, flow]

end UnitaryFlow

/-- A bounded limit: if `X_n x → X x` and `Y_n x → Y x` for every `x` and `‖X_n - Y_n‖ ≤ C`, then
`‖X - Y‖ ≤ C`. -/
theorem norm_sub_le_of_tendsto {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter I} [l.NeBot] {X Y : I → E →L[ℂ] E} {X₀ Y₀ : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ x, Tendsto (fun i ↦ X i x) l (𝓝 (X₀ x)))
    (hY : ∀ x, Tendsto (fun i ↦ Y i x) l (𝓝 (Y₀ x))) (h : ∀ i, ‖X i - Y i‖ ≤ C) : ‖X₀ - Y₀‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    le_of_tendsto (((hX x).sub (hY x)).norm) (Eventually.of_forall fun i ↦
      (X i - Y i).le_of_opNorm_le (h i) x)

/-- The Heisenberg pictures of strongly convergent unitary groups converge strongly. -/
theorem UnitaryFlow.tendsto_heisenberg {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter I} {V : I → UnitaryFlow E} {V₀ : UnitaryFlow E}
    (h : ∀ t x, Tendsto (fun i ↦ V i t x) l (𝓝 (V₀ t x))) (t : ℝ) (X : E →L[ℂ] E) (x : E) :
    Tendsto (fun i ↦ (V i).heisenberg t X x) l (𝓝 (V₀.heisenberg t X x)) := by
  have h1 : Tendsto (fun i ↦ V i (-t) (X (V i t x) - X (V₀ t x))) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ((V i (-t)).norm_map _).le) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.1 ((X.continuous.tendsto _).comp (h t x))
  have h2 := h1.add (h (-t) (X (V₀ t x)))
  rw [zero_add] at h2
  refine h2.congr fun i ↦ ?_
  rw [map_sub, sub_add_cancel]
  rfl

/-! ### The evolution in a finite region -/

variable {𝔼 κ : Type*}

/-- A bounded diagonal operator generates the group of phases. -/
theorem mem_generatorGraph_diagonalFlow {I : Type*} {g : I → ℝ} {C : ℝ} (hg : ∀ k, |g k| ≤ C)
    (x : ℓ²(I, ℂ)) :
    (x, -Complex.I • diagonalL2 (fun k ↦ (g k : ℂ)) x) ∈ (diagonalFlow g).generatorGraph := by
  have hg' : ∀ k, ‖(g k : ℂ)‖ ≤ C := fun k ↦ by simpa using hg k
  have hC : ∀ [Nonempty I], 0 ≤ C := fun {hI} ↦ (abs_nonneg _).trans (hg hI.some)
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := I)
  refine (denseRange_toL2 b).induction_on (p := fun x ↦
    (x, -Complex.I • diagonalL2 (fun k ↦ (g k : ℂ)) x) ∈ (diagonalFlow g).generatorGraph) x ?_ ?_
  · exact (UnitaryFlow.isClosed_generatorGraph _).preimage (by fun_prop :
      Continuous fun x : ℓ²(I, ℂ) ↦ (x, -Complex.I • diagonalL2 (fun k ↦ (g k : ℂ)) x))
  · intro m
    have h1 := isGeneratedBy_diagonalFlow (b := b) (ω := g)
      (D := diagonalEnd b fun k ↦ (g k : ℂ)) (fun k ↦ diagonalEnd_basis _ k) m
    have h2 : diagonalL2 (fun k ↦ (g k : ℂ)) (toL2 b m) =
        toL2 b (diagonalEnd b (fun k ↦ (g k : ℂ)) m) := by
      rcases isEmpty_or_nonempty I with hI | hI
      · exact lp.ext (funext fun k ↦ (IsEmpty.false k).elim)
      · exact extendL2_toL2 (isL2Bounded_diagonalEnd hC hg') m
    rw [h2]
    exact h1

variable (E : 𝔼 → κ → ℝ) {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hΦs : star Φ = Φ)

theorem isSymmetric_totalOn (hΦs : star Φ = Φ) (Λ : Finset 𝔼) :
    ((Potential.totalOn Λ Φ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
      ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (Potential.isSelfAdjoint_totalOn hΦs Λ)

/-- **The unitary group `e^{-itH_Λ}`** of `H_Λ = Σ_{x ∈ Λ} E_x + Φ_Λ`, for on-site energies `E_x`
without a bound. -/
def onSiteFlow (Λ : Finset 𝔼) : UnitaryFlow (ConfigL2 𝔼 κ) :=
  (diagonalFlow fun k ↦ ∑ x ∈ Λ, E x (k x)).perturb (Potential.totalOn Λ Φ)
    (isSymmetric_totalOn hΦs Λ)

/-- The energy of the site `x`, clipped to `[-R, R]`, as a bounded operator. -/
def clippedEnergy (R : ℕ) (x : 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  diagonalL2 fun k ↦ (clip R (E x (k x)) : ℂ)

theorem norm_clip_le (R : ℕ) (r : ℝ) : ‖(clip R r : ℂ)‖ ≤ R := by
  simpa using abs_clip_le R r

theorem clippedEnergy_mem (R : ℕ) (x : 𝔼) :
    clippedEnergy E R x ∈ (configNet 𝔼 κ).region {x} := by
  classical
  have h1 : ∀ x' y' : 𝔼 → κ, clippedEnergy E R x (ketL2 y') x' =
      clip R (E x (x' x)) * if x' = y' then 1 else 0 := fun x' y' ↦ by
    rw [clippedEnergy, diagonalL2_apply (fun k ↦ norm_clip_le R _), ketL2_apply]
  rw [mem_configNet_region_iff]
  refine ⟨fun x' y' ⟨e, _, h⟩ ↦ ?_, fun x₁ y₁ x₂ y₂ hx hy hxy hxy' ↦ ?_⟩
  · rw [h1, ite_eq_right fun h' ↦ h (congrFun h' e), mul_zero]
  · have h2 : x₁ = y₁ ↔ x₂ = y₂ := by
      constructor <;> intro h <;> refine funext fun e ↦ ?_
      · by_cases he : e ∈ ({x} : Finset 𝔼)
        · rw [← hx e he, ← hy e he, h]
        · exact hxy' e he
      · by_cases he : e ∈ ({x} : Finset 𝔼)
        · rw [hx e he, hy e he, h]
        · exact hxy e he
    simp only [h1, h2, hx x (Finset.mem_singleton_self x)]

theorem isSelfAdjoint_diagonalL2_ofReal {I : Type*} {g : I → ℝ} {C : ℝ} (hg : ∀ k, |g k| ≤ C) :
    IsSelfAdjoint (diagonalL2 fun k ↦ (g k : ℂ)) := by
  have hg' : ∀ k, ‖(g k : ℂ)‖ ≤ C := fun k ↦ by simpa using hg k
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagonalL2 _ x, y⟫_ℂ = ⟪x, diagonalL2 _ y⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [diagonalL2_apply hg', diagonalL2_apply hg']
  simp only [RCLike.inner_apply, map_mul]
  rw [show (starRingEnd ℂ) (g k : ℂ) = g k from Complex.conj_ofReal _]
  ring

theorem isSelfAdjoint_clippedEnergy (R : ℕ) (x : 𝔼) : IsSelfAdjoint (clippedEnergy E R x) :=
  isSelfAdjoint_diagonalL2_ofReal fun k ↦ abs_clip_le R (E x (k x))

/-- The bounded Hamiltonian with the clipped energies. -/
theorem isSelfAdjoint_clipped (hΦs : star Φ = Φ) (R : ℕ) (Λ : Finset 𝔼) :
    IsSelfAdjoint (∑ x ∈ Λ, clippedEnergy E R x + Potential.totalOn Λ Φ) :=
  (isSelfAdjoint_sum _ fun x _ ↦ isSelfAdjoint_clippedEnergy E R x).add
    (Potential.isSelfAdjoint_totalOn hΦs Λ)

/-- With clipped energies the unitary group is the exponential of a bounded operator. -/
theorem perturb_clip_eq_ofBounded (R : ℕ) (Λ : Finset 𝔼) :
    (diagonalFlow fun k ↦ ∑ x ∈ Λ, clip R (E x (k x))).perturb (Potential.totalOn Λ Φ)
      (isSymmetric_totalOn hΦs Λ) = .ofBounded _ (isSelfAdjoint_clipped E hΦs R Λ) := by
  have hb : ∀ k : 𝔼 → κ, |∑ x ∈ Λ, clip R (E x (k x))| ≤ ∑ _x ∈ Λ, (R : ℝ) := fun k ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ abs_clip_le R _)
  have h1 : ∑ x ∈ Λ, clippedEnergy E R x =
      diagonalL2 fun k ↦ ((∑ x ∈ Λ, clip R (E x (k x)) : ℝ) : ℂ) := by
    refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun k ↦ ?_)
    rw [diagonalL2_apply (C := ∑ _x ∈ Λ, (R : ℝ)) fun k ↦ by
      rw [Complex.norm_real]
      exact hb k]
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ diagonalL2_apply (fun k ↦ norm_clip_le R _) f k
  refine UnitaryFlow.eq_of_forall_mem _
    (B := fun f ↦ -Complex.I • (∑ x ∈ Λ, clippedEnergy E R x + Potential.totalOn Λ Φ) f)
    (fun f ↦ ?_) fun f ↦ ?_
  · have h2 := UnitaryFlow.mem_generatorGraph_perturb (isSymmetric_totalOn hΦs Λ)
      (mem_generatorGraph_diagonalFlow hb f)
    rw [h1, _root_.add_apply, smul_add, neg_smul Complex.I (Potential.totalOn Λ Φ f),
      ← sub_eq_add_neg]
    exact h2
  · exact UnitaryFlow.hasDerivAt_ofBounded _ _ f

/-- **The clipping can be removed**: the unitary groups with the clipped energies converge
strongly. -/
theorem tendsto_onSiteFlow_clip (Λ : Finset 𝔼) (t : ℝ) (f : ConfigL2 𝔼 κ) :
    Tendsto (fun R : ℕ ↦ UnitaryFlow.ofBounded _ (isSelfAdjoint_clipped E hΦs R Λ) t f) atTop
      (𝓝 (onSiteFlow E hΦs Λ t f)) := by
  have h1 : ∀ t f, Tendsto (fun R : ℕ ↦
      diagonalFlow (fun k : 𝔼 → κ ↦ ∑ x ∈ Λ, clip R (E x (k x))) t f) atTop
      (𝓝 (diagonalFlow (fun k : 𝔼 → κ ↦ ∑ x ∈ Λ, E x (k x)) t f)) :=
    tendsto_diagonalFlow_clip Λ fun x (k : 𝔼 → κ) ↦ E x (k x)
  refine (UnitaryFlow.tendsto_perturb (isSymmetric_totalOn hΦs Λ) h1 t f).congr fun R ↦ ?_
  rw [perturb_clip_eq_ofBounded E hΦs]

theorem isClosed_configNet_region (Λ : Finset 𝔼) :
    IsClosed ((configNet 𝔼 κ).region Λ : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) := by
  rw [configNet, Subalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

/-- Strong limits of operators on the sites of `Λ` are operators on the sites of `Λ`. -/
theorem mem_configNet_region_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {Λ : Finset 𝔼}
    {X : I → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {X₀ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ f, Tendsto (fun i ↦ X i f) l (𝓝 (X₀ f))) (hX : ∀ i, X i ∈ (configNet 𝔼 κ).region Λ) :
    X₀ ∈ (configNet 𝔼 κ).region Λ := by
  refine Subalgebra.mem_centralizer_iff ℂ |>.2 fun T hT ↦ ContinuousLinearMap.ext fun f ↦ ?_
  refine tendsto_nhds_unique (((T.continuous.tendsto _).comp (h f)).congr fun i ↦ ?_) (h (T f))
  exact DFunLike.congr_fun ((Subalgebra.mem_centralizer_iff ℂ).1 (hX i) T hT) f

variable (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ)
include hΦ

/-- The unitary group of the region `Λ` acts on the sites of `Λ`. -/
theorem onSiteFlow_mem (Λ : Finset 𝔼) (t : ℝ) :
    (onSiteFlow E hΦs Λ).toCLM t ∈ (configNet 𝔼 κ).region Λ := by
  refine mem_configNet_region_of_tendsto (tendsto_onSiteFlow_clip E hΦs Λ t) (X := fun R ↦
    (UnitaryFlow.ofBounded _ (isSelfAdjoint_clipped E hΦs R Λ)).toCLM t) fun R ↦ ?_
  have h1 : ∑ x ∈ Λ, clippedEnergy E R x + Potential.totalOn Λ Φ ∈ (configNet 𝔼 κ).region Λ :=
    add_mem (sum_mem fun x hx ↦ (configNet 𝔼 κ).mono (Finset.singleton_subset_iff.2 hx)
      (clippedEnergy_mem E R x)) (hΦ.totalOn_mem Λ)
  have h2 : (UnitaryFlow.ofBounded _ (isSelfAdjoint_clipped E hΦs R Λ)).toCLM t =
      NormedSpace.exp ((-Complex.I * t) •
        (∑ x ∈ Λ, clippedEnergy E R x + Potential.totalOn Λ Φ)) := rfl
  rw [h2]
  refine (isClosed_configNet_region Λ).mem_of_tendsto
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) _) (Eventually.of_forall fun s ↦
      sum_mem fun m _ ↦ ?_)
  rw [NormedSpace.expSeries_apply_eq]
  exact Subalgebra.smul_mem _ (pow_mem (Subalgebra.smul_mem _ h1 _) m) _

theorem onSiteFlow_heisenberg_mem (Λ : Finset 𝔼) (t : ℝ) {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).quasiLocal) :
    (onSiteFlow E hΦs Λ).heisenberg t X ∈ (configNet 𝔼 κ).quasiLocal :=
  have h := fun t ↦ LocalNet.region_le_quasiLocal _ _ (onSiteFlow_mem E hΦs hΦ Λ t)
  mul_mem (mul_mem (h _) hX) (h _)

variable {Λ Λ' : Finset 𝔼} {ω : 𝔼 → ℝ} (hω : ∀ x, 0 ≤ ω x) {J : ℝ} (hJ : 0 ≤ J) [DecidableEq 𝔼]
  (hωJ : ∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x) {S₀ : Finset 𝔼}
  (hS : ∀ x ∈ S₀, 1 ≤ ω x) {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  (hX : X ∈ (configNet 𝔼 κ).region S₀)
include hω hJ hωJ hS hX

/-- **The evolutions in two regions, for unbounded on-site energies.** For an observable `X` in
`S₀ ⊆ Λ ⊆ Λ'` the difference of the evolutions at the time `t` is at most
`|t| · 2 ‖X‖ e^{2 J |t|} Σ_{Z ⊆ Λ', Z ⊄ Λ} ‖Φ_Z‖ Σ_{x ∈ Z} ω(x)`. -/
theorem norm_onSite_heisenberg_sub_le (hSΛ : S₀ ⊆ Λ) (hΛ : Λ ⊆ Λ') (t : ℝ) :
    ‖(onSiteFlow E hΦs Λ').heisenberg t X - (onSiteFlow E hΦs Λ).heisenberg t X‖ ≤
      |t| * (2 * ‖X‖ * (Real.exp (2 * J * |t|) *
        ∑ Z ∈ Λ'.powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x)) := by
  have h0 : 0 ≤ ∑ Z ∈ Λ'.powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x :=
    Finset.sum_nonneg fun Z _ ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun x _ ↦ hω x)
  refine norm_sub_le_of_tendsto (l := atTop) (by positivity)
    (UnitaryFlow.tendsto_heisenberg (tendsto_onSiteFlow_clip E hΦs Λ') t X)
    (UnitaryFlow.tendsto_heisenberg (tendsto_onSiteFlow_clip E hΦs Λ) t X) fun R ↦ ?_
  rw [UnitaryFlow.ofBounded_heisenberg, UnitaryFlow.ofBounded_heisenberg]
  exact norm_flow_onSite_sub_flow_onSite_le hΦ hΦs hω hJ hωJ hS hX (clippedEnergy_mem E R)
    (isSelfAdjoint_clippedEnergy E R) hSΛ hΛ t

omit hΦ hω hJ hωJ hS hX

/-! ### The infinite system -/

/-- **A decaying potential**: self-adjoint and local, and for every finite region `S₀` there are a
weight `ω ≥ 0`, `ω ≥ 1` on `S₀`, and a constant `J` with
`Σ_{Z ∋ x, Z ⊆ Λ} ‖Φ_Z‖ Σ_{y ∈ Z} ω(y) ≤ J ω(x)` for every finite region `Λ`, and
`Σ_Z ‖Φ_Z‖ Σ_{x ∈ Z} ω(x) < ∞`. -/
structure IsDecayingPotential (Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop where
  /-- The terms are self-adjoint. -/
  star_eq : star Φ = Φ
  /-- The terms are local. -/
  isLocal : Potential.IsLocal (configNet 𝔼 κ) Φ
  /-- The weights. -/
  exists_weight : ∀ S₀ : Finset 𝔼, ∃ (ω : 𝔼 → ℝ) (J : ℝ), (∀ x, 0 ≤ ω x) ∧ 0 ≤ J ∧
    (∀ x ∈ S₀, 1 ≤ ω x) ∧
    (∀ (Λ : Finset 𝔼) (x : 𝔼), ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x) ∧
    Summable fun Z ↦ ‖Φ Z‖ * ∑ x ∈ Z, ω x

namespace IsDecayingPotential

variable (h : IsDecayingPotential Φ)

/-- **The evolutions of a local observable converge in the norm.** -/
theorem exists_tendsto_heisenberg (hX : X ∈ (configNet 𝔼 κ).region S₀) (t : ℝ) :
    ∃ Y, Tendsto (fun Λ ↦ (onSiteFlow E h.star_eq Λ).heisenberg t X) atTop (𝓝 Y) := by
  obtain ⟨ω, J, hω, hJ, hS, hωJ, hsum⟩ := h.exists_weight S₀
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  set M := |t| * (2 * ‖X‖ * Real.exp (2 * J * |t|)) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.1 hsum (ε / (M + 1)) (by positivity)
  refine ⟨S₀ ∪ F.sup id, fun Λ' hΛ' ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_onSite_heisenberg_sub_le E h.star_eq h.isLocal hω hJ (hωJ _) hS hX
    Finset.subset_union_left hΛ' t).trans_lt ?_
  have h1 := hF (Λ'.powerset \ (S₀ ∪ F.sup id).powerset) (by
    refine Finset.disjoint_left.2 fun Z hZ hZF ↦ (Finset.mem_sdiff.1 hZ).2 ?_
    exact Finset.mem_powerset.2 ((Finset.le_sup (f := id) hZF).trans Finset.subset_union_right))
  set q := ∑ Z ∈ Λ'.powerset \ (S₀ ∪ F.sup id).powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x with hq
  have hq0 : 0 ≤ q :=
    Finset.sum_nonneg fun Z _ ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun x _ ↦ hω x)
  rw [Real.norm_of_nonneg hq0, lt_div_iff₀ (by positivity)] at h1
  calc |t| * (2 * ‖X‖ * (Real.exp (2 * J * |t|) * q)) = q * M := by rw [hM]; ring
    _ ≤ q * (M + 1) := by gcongr; linarith
    _ < ε := h1

private theorem conj_eq (Λ : Finset 𝔼) (s t : ℝ) (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    (onSiteFlow E h.star_eq Λ).toCLM (-s) * star ((onSiteFlow E h.star_eq Λ).toCLM (-t)) * X *
      star ((onSiteFlow E h.star_eq Λ).toCLM (-s) * star ((onSiteFlow E h.star_eq Λ).toCLM (-t))) =
      (onSiteFlow E h.star_eq Λ).heisenberg (s - t) X := by
  rw [UnitaryFlow.star_toCLM, UnitaryFlow.toCLM_mul, UnitaryFlow.star_toCLM, UnitaryFlow.heisenberg]
  congr 2 <;> [congr 1; skip] <;> ring

/-- **The evolutions in finite regions have a limit in infinite volume.** -/
theorem hasPropagator : HasPropagator (configNet 𝔼 κ)
    fun Λ t ↦ (onSiteFlow E h.star_eq Λ).toCLM (-t) := by
  refine ⟨fun Λ t ↦ UnitaryFlow.toCLM_mem_unitary _ _, fun s t ↦ ?_⟩
  refine .of_dense (fun Λ ↦ mul_mem (UnitaryFlow.toCLM_mem_unitary _ _)
    (Unitary.star_mem (UnitaryFlow.toCLM_mem_unitary _ _))) (configNet 𝔼 κ).isClosed_quasiLocal
    (fun Λ X hX ↦ ?_) (configNet 𝔼 κ).coe_quasiLocal.subset fun X hX ↦ ?_
  · rw [h.conj_eq]
    exact onSiteFlow_heisenberg_mem E h.star_eq h.isLocal Λ _ hX
  · obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 hX
    simp only [h.conj_eq]
    exact h.exists_tendsto_heisenberg E hS₀ _

/-- **The dynamics of the infinite system**: the automorphism
`τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}` of the quasi-local algebra, for unbounded on-site
energies. -/
def dynamics (t : ℝ) : (configNet 𝔼 κ).quasiLocal ≃ₐ[ℂ] (configNet 𝔼 κ).quasiLocal :=
  (h.hasPropagator E).propagator t 0

/-- **The dynamics is the limit in the norm of the evolutions in the finite regions.** -/
theorem tendsto_dynamics (t : ℝ) (X : (configNet 𝔼 κ).quasiLocal) :
    Tendsto (fun Λ ↦ (onSiteFlow E h.star_eq Λ).heisenberg t (X : ConfigL2 𝔼 κ →L[ℂ] _)) atTop
      (𝓝 (h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) := by
  have h1 := (h.hasPropagator E).tendsto_propagator t 0 X
  simp only [h.conj_eq, sub_zero] at h1
  exact h1

theorem dynamics_zero (X : (configNet 𝔼 κ).quasiLocal) : h.dynamics E 0 X = X :=
  (h.hasPropagator E).propagator_self 0 X

/-- **The group law** `τ_{s+t} = τ_s ∘ τ_t`. -/
theorem dynamics_add (s t : ℝ) (X : (configNet 𝔼 κ).quasiLocal) :
    h.dynamics E (s + t) X = h.dynamics E s (h.dynamics E t X) := by
  have h1 : (h.hasPropagator E).propagator s 0 (h.dynamics E t X) =
      (h.hasPropagator E).propagator (s + t) t (h.dynamics E t X) := by
    refine Subtype.ext (((h.hasPropagator E).propagator_eq ?_))
    have h2 := (h.hasPropagator E).tendsto_propagator (s + t) t (h.dynamics E t X)
    simpa only [h.conj_eq, sub_zero, add_sub_cancel_right] using h2
  refine Eq.trans ?_ h1.symm
  exact ((h.hasPropagator E).propagator_propagator (s + t) t 0 X).symm

theorem norm_dynamics (t : ℝ) (X : (configNet 𝔼 κ).quasiLocal) :
    ‖(h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ =
      ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ :=
  (h.hasPropagator E).norm_propagator t 0 X

/-- The dynamics commutes with the adjoint. -/
theorem dynamics_star (t : ℝ) {X X' : (configNet 𝔼 κ).quasiLocal}
    (hX : (X' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = star (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) :
    (h.dynamics E t X' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) =
      star (h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  (h.hasPropagator E).propagator_star t 0 hX

end IsDecayingPotential

end ManyBody

end
