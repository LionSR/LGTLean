/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ConfigurationValue
import LGTLean.Realization.RepresentativeFunctionsHaar
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the representative functions of a faithful representation

Let `D` be a continuous unitary matrix representation of a compact group `G`. The representative
functions of `D` are the polynomials in the entries of `D(g)` and their complex conjugates. If `D`
is injective, they separate the points of `G`, and by the theorem of Stone and Weierstrass they are
dense

* in the continuous functions on `G`, with the uniform norm
  (`LGT.RepFunctions.denseRange_toContinuousMap`), and in `L²(G, μ)` for every finite measure `μ`
  (`LGT.RepFunctions.denseRange_toLp`);
* on a finite set `E` of links, in the continuous functions on `G^E`
  (`LGT.RepFunctions.denseRange_linkContinuousMap`).

Conversely, if `G` is Hausdorff and the representative functions of `D` are dense in the continuous
functions, then `D` is injective (`LGT.RepFunctions.denseRange_toContinuousMap_iff`).

A compact group with a continuous injective matrix representation is Hausdorff and second countable
(`LGT.RepFunctions.t2Space`, `LGT.RepFunctions.secondCountableTopology`), so no such hypothesis
occurs. The density in `L²(G)` of the coefficients of all irreducible representations, without a
matrix representation that generates them, is in `LGTLean/Realization/CompactPeterWeyl.lean`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ}

/-! ### The topology of a compact matrix group -/

/-- A group with a continuous injective matrix representation is Hausdorff. -/
theorem t2Space (hD : Continuous D) (hinj : Function.Injective D) : T2Space G :=
  T2Space.of_injective_continuous hinj hD

variable [CompactSpace G]

theorem isEmbedding (hD : Continuous D) (hinj : Function.Injective D) : Topology.IsEmbedding D :=
  (hD.isClosedEmbedding hinj).isEmbedding

/-- A compact group with a continuous injective matrix representation is second countable. -/
theorem secondCountableTopology (hD : Continuous D) (hinj : Function.Injective D) :
    SecondCountableTopology G := by
  have : SecondCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  exact (isEmbedding hD hinj).secondCountableTopology

/-- A compact group with a continuous injective matrix representation is metrizable. -/
theorem metrizableSpace (hD : Continuous D) (hinj : Function.Injective D) :
    TopologicalSpace.MetrizableSpace G := by
  have : TopologicalSpace.MetrizableSpace (Matrix n n ℂ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (n → n → ℂ))
  exact (isEmbedding hD hinj).metrizableSpace

variable [IsTopologicalGroup G]

/-! ### One link -/

omit [CompactSpace G] in
/-- The representative functions of a continuous representation, as continuous functions. -/
def toContinuousMap (hD : Continuous D) : Space D →ₗ[ℂ] C(G, ℂ) where
  toFun f := ⟨f.val, continuous hD f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace G] in
@[simp]
theorem toContinuousMap_apply (hD : Continuous D) (f : Space D) (g : G) :
    toContinuousMap hD f g = f.val g := rfl

/-- **The representative functions of a faithful representation are dense in the continuous
functions**, for a continuous unitary matrix representation of a compact group. -/
theorem denseRange_toContinuousMap (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) : DenseRange (toContinuousMap hD) := by
  let A : StarSubalgebra ℂ C(G, ℂ) :=
    { carrier := Set.range (toContinuousMap hD)
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f * f', rfl⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f + f', rfl⟩
      algebraMap_mem' := fun r ↦ ⟨algebraMap ℂ _ r, rfl⟩
      star_mem' := by
        rintro _ ⟨f, rfl⟩
        exact ⟨conj hU f, rfl⟩ }
  have hA : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      fun g h hgh ↦ by
        obtain ⟨a, b, hab⟩ : ∃ a b, D g a b ≠ D h a b := by
          by_contra! h'
          exact hgh (hinj (Matrix.ext h'))
        exact ⟨_, ⟨_, ⟨coeff D a b, rfl⟩, rfl⟩, hab⟩
  change Dense (A : Set C(G, ℂ))
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, hA, StarSubalgebra.coe_top]

/-- **Density characterizes the faithful representations** of a compact Hausdorff group. -/
theorem denseRange_toContinuousMap_iff [T2Space G] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) :
    DenseRange (toContinuousMap hD) ↔ Function.Injective D := by
  refine ⟨fun h ↦ (injective_iff_map_eq_one D).2 fun g hg ↦ ?_, denseRange_toContinuousMap hD hU⟩
  by_contra hne
  -- a representative function has the same value at `g` and at `1`
  have h1 : ∀ F : C(G, ℂ), F g = F 1 := fun F ↦ by
    refine h.induction_on (p := fun F : C(G, ℂ) ↦ F g = F 1) F
      (isClosed_eq (continuous_eval_const g)
        (continuous_eval_const 1)) fun f ↦ ?_
    have hinv : D g⁻¹ = 1 := by
      have h2 := map_mul D g g⁻¹
      rwa [mul_inv_cancel, map_one, hg, Matrix.one_mul, eq_comm] at h2
    induction f using induction with
    | coeff a b => simp [hg]
    | coeffInv a b => simp [coeffInv_apply, inv_one, hinv]
    | algebraMap r => rfl
    | add f f' hf hf' =>
      rw [map_add]
      exact congrArg₂ (· + ·) hf hf'
    | mul f f' hf hf' => exact congrArg₂ (· * ·) hf hf'
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := g))
    (isClosed_singleton (x := (1 : G))) (Set.disjoint_singleton.2 hne)
  have h2 := h1 ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk, hf0 (Set.mem_singleton g), hf1 (Set.mem_singleton (1 : G)),
    Pi.zero_apply, Pi.one_apply] at h2
  norm_num at h2

/-- **The representative functions of a faithful representation are dense in `L²(G, μ)`**, for every
finite measure `μ` on the compact group. -/
theorem denseRange_toLp [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D) :
    DenseRange fun f : Space D ↦ ContinuousMap.toLp 2 μ ℂ (toContinuousMap hD f) := by
  have := metrizableSpace hD hinj
  exact (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.ofNat_ne_top).comp
    (denseRange_toContinuousMap hD hU hinj) (ContinuousMap.toLp 2 μ ℂ).continuous

/-! ### Several links -/

variable {E : Type*} [Fintype E]

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- The complex conjugate of a regular function is regular, for a unitary representation. -/
theorem IsRegular.star (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {F : (E → G) → ℂ}
    (hF : IsRegular D F) : IsRegular D fun u ↦ Star.star (F u) := by
  obtain ⟨x, hx⟩ := hF
  simp only [← hx]
  clear hx F
  induction x with
  | add x y hx hy => simpa only [map_add, star_add] using hx.add hy
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have h := (IsRegular.prod Finset.univ fun e _ ↦
        IsRegular.apply (D := D) (E := E) e (conj hU (f e))).bilin
          (IsRegular.const (Star.star (r * m))) (LinearMap.mul ℂ ℂ)
      refine (congrArg (IsRegular D) (funext fun u ↦ ?_)).mp h
      simp only [LinearMap.mul_apply', conj_apply, value_tmul, map_smul, linkEval_tprod,
        smul_eq_mul, star_mul', star_prod]
      ring
    | add l l' hl hl' => simpa only [TensorProduct.tmul_add, map_add, star_add] using hl.add hl'

omit [CompactSpace G] in
theorem continuous_linkEval (hD : Continuous D) (l : ⨂[ℂ] _ : E, Space D) :
    Continuous fun u : E → G ↦ linkEval u l := by
  induction l using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, linkEval_tprod]
    exact (continuous_finsetProd _ fun e _ ↦
      (continuous hD (f e)).comp (continuous_apply e)).const_smul r
  | add l l' hl hl' => simpa only [map_add] using hl.fun_add hl'

omit [CompactSpace G] in
/-- The algebraic wave functions of the links as continuous functions of the configuration. -/
def linkContinuousMap (hD : Continuous D) : (⨂[ℂ] _ : E, Space D) →ₗ[ℂ] C(E → G, ℂ) where
  toFun l := ⟨fun u ↦ linkEval u l, continuous_linkEval hD l⟩
  map_add' l l' := ContinuousMap.ext fun u ↦ (linkEval u).map_add l l'
  map_smul' r l := ContinuousMap.ext fun u ↦ (linkEval u).map_smul r l

omit [CompactSpace G] in
@[simp]
theorem linkContinuousMap_apply (hD : Continuous D) (l : ⨂[ℂ] _ : E, Space D) (u : E → G) :
    linkContinuousMap hD l u = linkEval u l := rfl

omit [CompactSpace G] in
/-- A continuous function is the function of an algebraic wave function of the links exactly when it
is regular. -/
theorem mem_range_linkContinuousMap_iff (hD : Continuous D) (F : C(E → G, ℂ)) :
    F ∈ Set.range (linkContinuousMap (D := D) hD) ↔ IsRegular D F := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, fun u ↦ by simp⟩
  · rintro ⟨x, hx⟩
    refine ⟨TensorProduct.lid ℂ _ x, ContinuousMap.ext fun u ↦ (?_ : linkEval u _ = _)⟩
    rw [← hx]
    have : linkEval u ∘ₗ (TensorProduct.lid ℂ (⨂[ℂ] _ : E, Space D)).toLinearMap = value u :=
      TensorProduct.ext' fun m l ↦ by simp [mul_comm]
    exact LinearMap.congr_fun this x

/-- **The algebraic wave functions of the links are dense in the continuous functions of the
configurations** of group elements, for a faithful continuous unitary matrix representation of a
compact group. -/
theorem denseRange_linkContinuousMap (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) : DenseRange (linkContinuousMap (E := E) hD) := by
  let A : StarSubalgebra ℂ C(E → G, ℂ) :=
    { carrier := {F | IsRegular D F}
      mul_mem' := fun hF hF' ↦ hF.bilin hF' (LinearMap.mul ℂ ℂ)
      add_mem' := fun hF hF' ↦ hF.add hF'
      algebraMap_mem' := fun r ↦ .const r
      star_mem' := fun hF ↦ hF.star hU }
  have hA : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      fun u v huv ↦ by
        obtain ⟨e, he⟩ := Function.ne_iff.1 huv
        obtain ⟨a, b, hab⟩ : ∃ a b, D (u e) a b ≠ D (v e) a b := by
          by_contra! h'
          exact he (hinj (Matrix.ext h'))
        exact ⟨_, ⟨⟨fun u ↦ D (u e) a b, (hD.comp (continuous_apply e)).matrix_elem a b⟩,
          IsRegular.apply e (coeff D a b), rfl⟩, hab⟩
  have h1 : Set.range (linkContinuousMap (E := E) (D := D) hD) = (A : Set C(E → G, ℂ)) :=
    Set.ext (mem_range_linkContinuousMap_iff hD)
  rw [DenseRange, h1, dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, hA,
    StarSubalgebra.coe_top]

end RepFunctions

end LGT

end
