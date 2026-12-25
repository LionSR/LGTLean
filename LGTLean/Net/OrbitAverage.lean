/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.MinMaxProjection
import LGTLean.Net.OperatorFlow
import LGTLean.Net.SymmetricBasis
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The average of a representation with finite orbits

Let a compact group act on a complex vector space `M`, possibly of infinite dimension, such that
every orbit has finite rank with continuous coefficients, `A(g) y = Σ_k c_k(g) z_k`
(`ManyBody.HasContinuousOrbits`). The mean of the operators over the group is then an operator on
`M`, without a completion (`ManyBody.HasContinuousOrbits.average`): it is the only operator `P` with
`φ(P y) = ∫ φ(A(g) y) dg` for all linear functionals `φ`.

For a representation and an invariant probability measure `P` is a projection onto the fixed vectors
(`apply_average`, `average_mul_self`, `average_eq_self_iff`), it commutes with every operator that
commutes with the representation (`commute_average`), and it is symmetric if the representation is
unitary (`isAdjoint_average`).

The file also contains the inner product space of an orthonormal basis (`ManyBody.basisCore`) and
the decomposition of a vector into eigenvectors of a symmetric operator
(`ManyBody.exists_sum_eigenvectors`).

The file mentions no gauge theory; it belongs in QICLean once `ManyBody.basisInner` is there.

## Main definitions

* `ManyBody.HasContinuousOrbits`, `ManyBody.HasContinuousOrbits.average`.
* `ManyBody.basisCore`.
-/

open MeasureTheory Module
open scoped TensorProduct

noncomputable section

namespace ManyBody

variable {G M N : Type*} [TopologicalSpace G] [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [Module ℂ N]

/-- The orbits `g ↦ A(g) y` have finite rank and continuous coefficients. -/
def HasContinuousOrbits (A : G → Module.End ℂ M) : Prop :=
  ∀ y, ∃ (κ : Type) (_ : Fintype κ) (c : κ → C(G, ℂ)) (z : κ → M), ∀ g, A g y = ∑ k, c k g • z k

namespace HasContinuousOrbits

variable {A B : G → Module.End ℂ M}

theorem one : HasContinuousOrbits (fun _ : G ↦ (1 : Module.End ℂ M)) := fun y ↦
  ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ y, fun g ↦ by simp⟩

/-- It suffices to consider a spanning set. -/
theorem of_span {s : Set M} (hs : Submodule.span ℂ s = ⊤)
    (h : ∀ y ∈ s, ∃ (κ : Type) (_ : Fintype κ) (c : κ → C(G, ℂ)) (z : κ → M),
      ∀ g, A g y = ∑ k, c k g • z k) : HasContinuousOrbits A := by
  intro y
  have hy : y ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨Empty, inferInstance, fun k ↦ k.elim, fun k ↦ k.elim, fun g ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨κ, _, c, z, hx⟩ := hx
    obtain ⟨κ', _, c', z', hy⟩ := hy
    exact ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim z z', fun g ↦ by simp [hx, hy]⟩
  | smul r x _ hx =>
    obtain ⟨κ, _, c, z, hx⟩ := hx
    exact ⟨κ, inferInstance, c, fun k ↦ r • z k, fun g ↦ by
      simp [hx, Finset.smul_sum, smul_comm r]⟩

theorem mul (hA : HasContinuousOrbits A) (hB : HasContinuousOrbits B) :
    HasContinuousOrbits fun g ↦ A g * B g := fun y ↦ by
  obtain ⟨κ, _, c, z, h⟩ := hB y
  choose κ' _ c' z' h' using fun k ↦ hA (z k)
  refine ⟨Σ k, κ' k, inferInstance, fun p ↦ c p.1 * c' p.1 p.2, fun p ↦ z' p.1 p.2, fun g ↦ ?_⟩
  rw [mul_apply_eq_comp, h, map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, h', Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _

theorem noncommProd {ι : Type*} (s : Finset ι) {A : ι → G → Module.End ℂ M}
    (hA : ∀ i, HasContinuousOrbits (A i))
    (comm : ∀ g, (s : Set ι).Pairwise fun i j ↦ Commute (A i g) (A j g)) :
    HasContinuousOrbits fun g ↦ s.noncommProd (fun i ↦ A i g) (comm g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    exact (hA i).mul (ih fun g ↦ (comm g).mono (by simp))

theorem siteEnd {S : Type*} [DecidableEq S] {M : S → Type*} [∀ s, AddCommGroup (M s)]
    [∀ s, Module ℂ (M s)] {s : S} {A : G → Module.End ℂ (M s)} (hA : HasContinuousOrbits A) :
    HasContinuousOrbits fun g ↦ ManyBody.siteEnd s (A g) := by
  refine of_span (PiTensorProduct.span_tprod_eq_top) ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨κ, _, c, z, h⟩ := hA (v s)
  refine ⟨κ, inferInstance, c, fun k ↦ PiTensorProduct.tprod ℂ (Function.update v s (z k)),
    fun g ↦ ?_⟩
  rw [siteEnd_tprod, h]
  have h1 := map_sum ((PiTensorProduct.tprod ℂ).toLinearMap v s) (fun k ↦ c k g • z k) Finset.univ
  simpa only [MultilinearMap.toLinearMap_apply, map_smul] using h1

theorem lTensor (hA : HasContinuousOrbits A) :
    HasContinuousOrbits fun g ↦ (A g).lTensor N := by
  refine of_span (TensorProduct.span_tmul_eq_top ℂ N M) ?_
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨κ, _, c, z, h⟩ := hA y
  exact ⟨κ, inferInstance, c, fun k ↦ x ⊗ₜ z k, fun g ↦ by
    simp [h, TensorProduct.tmul_sum]⟩

/-- Every linear functional of an orbit is continuous. -/
theorem continuous_dual (hA : HasContinuousOrbits A) (φ : M →ₗ[ℂ] ℂ) (y : M) :
    Continuous fun g ↦ φ (A g y) := by
  obtain ⟨κ, _, c, z, h⟩ := hA y
  simp only [h, map_sum, map_smul]
  exact continuous_finsetSum _ fun k _ ↦ (c k).continuous.smul continuous_const

/-- The orbits are continuous for every norm. -/
theorem continuous_apply {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {A : G → Module.End ℂ M} (hA : HasContinuousOrbits A) (y : M) : Continuous fun g ↦ A g y := by
  obtain ⟨κ, _, c, z, h⟩ := hA y
  simp only [h]
  exact continuous_finsetSum _ fun k _ ↦ (c k).continuous.smul continuous_const

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

theorem exists_average (hA : HasContinuousOrbits A) (y : M) :
    ∃ x, ∀ φ : M →ₗ[ℂ] ℂ, φ x = ∫ g, φ (A g y) ∂μ := by
  obtain ⟨κ, _, c, z, h⟩ := hA y
  refine ⟨∑ k, (∫ g, c k g ∂μ) • z k, fun φ ↦ ?_⟩
  simp only [h, map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum _ fun k _ ↦ ((c k).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mul_const _]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm

/-- **The mean of the operators `A(g)`.** -/
def average (hA : HasContinuousOrbits A) : Module.End ℂ M where
  toFun y := (hA.exists_average μ y).choose
  map_add' x y := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun φ ↦ ?_) |> sub_eq_zero.1
    rw [map_sub, map_add, (hA.exists_average μ _).choose_spec, (hA.exists_average μ _).choose_spec,
      (hA.exists_average μ _).choose_spec, sub_eq_zero, ← integral_add
        ((hA.continuous_dual φ x).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hA.continuous_dual φ y).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    simp only [map_add]
  map_smul' r y := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun φ ↦ ?_) |> sub_eq_zero.1
    rw [map_sub, RingHom.id_apply, map_smul, (hA.exists_average μ _).choose_spec,
      (hA.exists_average μ _).choose_spec, sub_eq_zero, smul_eq_mul, ← integral_const_mul]
    simp only [map_smul, smul_eq_mul]

theorem dual_average (hA : HasContinuousOrbits A) (φ : M →ₗ[ℂ] ℂ) (y : M) :
    φ (hA.average μ y) = ∫ g, φ (A g y) ∂μ :=
  (hA.exists_average μ y).choose_spec φ

/-- Two vectors with the same values of all functionals agree. -/
theorem _root_.ManyBody.eq_of_forall_dual {x y : M} (h : ∀ φ : M →ₗ[ℂ] ℂ, φ x = φ y) : x = y :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ by
    rw [map_sub, h, sub_self])

/-- **The mean commutes with every operator that commutes with all `A(g)`.** -/
theorem commute_average (hA : HasContinuousOrbits A) {X : Module.End ℂ M}
    (h : ∀ g, Commute X (A g)) : Commute X (hA.average μ) :=
  LinearMap.ext fun y ↦ eq_of_forall_dual fun φ ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, dual_average]
    refine (hA.dual_average μ (φ ∘ₗ X) y).trans (integral_congr_ae (.of_forall fun g ↦ ?_))
    exact congrArg φ (LinearMap.congr_fun (h g).eq y)

section Rep

variable [Group G] {L : G →* Module.End ℂ M} (hL : HasContinuousOrbits L)

theorem apply_average [IsTopologicalGroup G] [μ.IsMulLeftInvariant] (g : G) (y : M) :
    L g (hL.average μ y) = hL.average μ y :=
  eq_of_forall_dual fun φ ↦ by
    refine (hL.dual_average μ (φ ∘ₗ L g) y).trans ?_
    rw [dual_average, ← integral_mul_left_eq_self (fun h ↦ φ (L h y)) g]
    simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp]

/-- **The mean fixes exactly the fixed vectors of the representation.** -/
theorem average_eq_self_iff [IsTopologicalGroup G] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {y : M} : hL.average μ y = y ↔ ∀ g, L g y = y := by
  refine ⟨fun h g ↦ by rw [← h, apply_average], fun h ↦ eq_of_forall_dual fun φ ↦ ?_⟩
  rw [dual_average]
  simp [h]

theorem average_mul_self [IsTopologicalGroup G] [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    hL.average μ * hL.average μ = hL.average μ :=
  LinearMap.ext fun y ↦ (hL.average_eq_self_iff μ).2 fun g ↦ hL.apply_average μ g y

/-- **The mean of a unitary representation is symmetric.** -/
theorem isAdjoint_average [IsTopologicalGroup G] [μ.IsInvInvariant] {κ : Type*}
    {b : Module.Basis κ ℂ M} (h : ∀ g, IsAdjoint b (L g) (L g⁻¹)) :
    IsAdjoint b (hL.average μ) (hL.average μ) := fun x y ↦ by
  rw [← star_basisInner, dual_average, dual_average, ← integral_inv_eq_self]
  refine integral_conj.symm.trans (integral_congr_ae (.of_forall fun g ↦ ?_))
  change star (basisInner b y (L g⁻¹ x)) = _
  rw [star_basisInner, h, inv_inv]

end Rep

end HasContinuousOrbits

/-- The adjoint of a product of commuting operators. -/
theorem isAdjoint_noncommProd {κ ι : Type*} {b : Module.Basis κ ℂ M} (s : Finset ι)
    {A A' : ι → Module.End ℂ M} (h : ∀ i, IsAdjoint b (A i) (A' i))
    (hc : (s : Set ι).Pairwise fun i j ↦ Commute (A i) (A j))
    (hc' : (s : Set ι).Pairwise fun i j ↦ Commute (A' i) (A' j)) :
    IsAdjoint b (s.noncommProd A hc) (s.noncommProd A' hc') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .one
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem' _ _ _ _ hi]
    exact (h i).mul (ih _ _)

/-- An operator that commutes with a flow commutes with its generator. -/
theorem IsFlowGenerator.commute_of_commute {A : ℝ → Module.End ℂ M} {a Y : Module.End ℂ M} {c : ℂ}
    (hA : IsFlowGenerator A (c • a)) (hc : c ≠ 0) (h0 : A 0 = 1) (hY : ∀ t, Commute Y (A t)) :
    Commute a Y := by
  refine LinearMap.ext fun x ↦ ?_
  have h1 := (hA x).map Y
  have h2 : (fun t ↦ Y (A t x)) = fun t ↦ A t (Y x) := funext fun t ↦
    LinearMap.congr_fun (hY t).eq x
  rw [h2] at h1
  have h3 := congrFun (h1.unique (hA (Y x))) 0
  simp only [h0, one_apply_eq_self, LinearMap.smul_apply, map_smul] at h3
  exact (smul_right_injective _ hc h3).symm

/-! ### The inner product space of an orthonormal basis -/

section Core

variable {κ : Type*} (b : Module.Basis κ ℂ M)

/-- The inner product for which `b` is orthonormal. -/
@[instance_reducible]
def basisCore : InnerProductSpace.Core ℂ M where
  inner x y := basisInner b x y
  conj_inner_symm x y := star_basisInner y x
  re_inner_nonneg x := re_basisInner_self_nonneg x
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite x h := (basisInner_self_eq_zero_iff b).1 h

variable {b}

/-- **A vector is a finite sum of eigenvectors of a symmetric operator** that preserves
finite-dimensional spaces containing any given vector. -/
theorem exists_sum_eigenvectors {T : Module.End ℂ M} (hT : IsAdjoint b T T)
    (hfin : ∀ f, ∃ W : Submodule ℂ M, FiniteDimensional ℂ W ∧ f ∈ W ∧ ∀ g ∈ W, T g ∈ W) (y : M) :
    ∃ (s : Finset ℝ) (z : ℝ → M), y = ∑ q ∈ s, z q ∧ ∀ q, T (z q) = (q : ℂ) • z q := by
  classical
  let core := basisCore b
  let _ : NormedAddCommGroup M := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ M := InnerProductSpace.ofCore core.toCore
  have hsym : T.IsSymmetric := fun x y ↦ hT x y
  have hy : y ∈ ⨆ r, Module.End.eigenspace T r := by
    rw [iSup_eigenspace_eq_top hsym hfin]
    exact Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem r x hx =>
    by_cases h0 : x = 0
    · exact ⟨∅, fun _ ↦ 0, by simp [h0], fun q ↦ by simp⟩
    have hr : ((r.re : ℝ) : ℂ) = r := by
      have := hsym.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, h0⟩)
      exact Complex.conj_eq_iff_re.1 this
    refine ⟨{r.re}, fun q ↦ if q = r.re then x else 0, by simp, fun q ↦ ?_⟩
    dsimp only
    split_ifs with h
    · rw [h, hr]
      exact Module.End.mem_eigenspace_iff.1 hx
    · simp
  | zero => exact ⟨∅, fun _ ↦ 0, by simp, fun q ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, z, h1, h2⟩ := hx
    obtain ⟨s', z', h1', h2'⟩ := hy
    refine ⟨s ∪ s', fun q ↦ (if q ∈ s then z q else 0) + if q ∈ s' then z' q else 0, ?_, fun q ↦ ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, ← h1, ← h1']
    · dsimp only
      rw [map_add, smul_add]
      split_ifs <;> simp [h2, h2']

end Core

end ManyBody
