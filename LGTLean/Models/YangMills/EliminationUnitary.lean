/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeReduction
import LGTLean.Models.YangMills.HaarValue
import LGTLean.Realization.RepresentativeFunctionsCutoff
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The elimination of the gauge field is unitary

For a compact gauge group and matter whose gauge transformations are unitary in the orthonormal
bases of the matter, the transformations of `LGTLean.Models.YangMills.GaugeRemoval` and
`LGTLean.Models.YangMills.GaugeReduction` preserve the inner product of `L²(G^E)`:

* `Θ`, which rotates the matter by the parallel transports along a spanning tree, is an isometry
  of the space of states onto itself (`LGT.YangMills.latticeInner_removal`), for every finite
  measure on the group;
* for the invariant probability measure, `W`, from the states of the matter and of the links
  outside the tree to the states of the lattice, is an isometry
  (`LGT.YangMills.latticeInner_embed`): the holonomies of the loops of the tree are independent and
  uniformly distributed
  (`LGT.YangMills.measurePreserving_loops`). In particular the physical space is isometric to the
  invariant states of the matter and of these links
  (`LGT.YangMills.latticeInner_physicalEquiv`), and on a tree to the states of the matter without
  total charge (`LGT.YangMills.latticeInner_removal_symm_constant`).

The statements are about the representative functions; an isometry with dense range extends to a
unitary map of the completions.

Source: arXiv:1805.05190, section "Decoupling the gauge degrees of freedom", lines 227–241, where
`Θ` is called unitary, for the open chain.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace ManyBody

variable {V : Type*} [Finite V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] {κM : V → Type*} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}

/-- The tensor products of adjoint operators are adjoint, for the product basis. -/
theorem IsAdjointPair.piTensorMap {A A' : ∀ v, Module.End ℂ (MM v)}
    (h : ∀ v, IsAdjointPair (bM v) (A v) (A' v)) :
    IsAdjointPair (Basis.piTensorProduct bM) (PiTensorProduct.map A) (PiTensorProduct.map A') := by
  have := Fintype.ofFinite V
  refine isAdjointPair_iff.2 fun k l ↦ ?_
  rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply,
    Basis.piTensorProduct_repr_tprod_apply, star_prod]
  exact Finset.prod_congr rfl fun v _ ↦ isAdjointPair_iff.1 (h v) _ _

end ManyBody

namespace LGT

namespace YangMills

open RepFunctions

/-! ### The holonomies of the loops -/

section Loops

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {V E : Type*} [Fintype E]
  {Λ : Lattice V E} (T : Λ.SpanningTree)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype E] in
theorem continuous_holonomy : ∀ {x y : V} (p : Λ.Path x y),
    Continuous fun u : E → G ↦ p.holonomy u
  | _, _, .nil _ => continuous_const
  | _, _, .forward e p => (continuous_apply e).mul (continuous_holonomy p)
  | _, _, .backward e p => (continuous_apply e).inv.mul (continuous_holonomy p)

/-- **The holonomies of the loops of a spanning tree are independent and uniformly distributed**:
the map from the configurations of the links to the holonomies of the loops sends the product of
the invariant probability measures to the product of the invariant probability measures. -/
theorem measurePreserving_loops (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] :
    MeasurePreserving (fun u : E → G ↦ T.loops u) (Measure.pi fun _ : E ↦ μ)
      (Measure.pi fun _ : T.Cotree ↦ μ) := by
  classical
  -- the configurations as pairs of a configuration of the tree and one of the other links
  let p : E → Prop := fun e ↦ e ∈ T.links
  let glue : ({e // p e} → G) → E → G := fun t e ↦ if h : p e then t ⟨e, h⟩ else 1
  let g : ({e // p e} → G) → ({e // ¬p e} → G) → {e // ¬p e} → G := fun t c f ↦
    T.transport (glue t) (Λ.src f.1) * c f * (T.transport (glue t) (Λ.dst f.1))⁻¹
  have hglue : Continuous glue := continuous_pi fun e ↦ by
    by_cases h : p e
    · simpa only [glue, h, dite_true] using continuous_apply (⟨e, h⟩ : {e // p e})
    · simpa only [glue, h, dite_false] using continuous_const
  have htr : ∀ v, Continuous fun t ↦ T.transport (glue t) v := fun v ↦
    (continuous_holonomy (T.path v)).comp hglue
  have hg : Continuous (Function.uncurry g) := continuous_pi fun f ↦
    (((htr _).comp continuous_fst).mul ((continuous_apply f).comp continuous_snd)).mul
      ((htr _).comp continuous_fst).inv
  have h1 : MeasurePreserving (fun x : ({e // p e} → G) × ({e // ¬p e} → G) ↦ (x.1, g x.1 x.2))
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ))
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) := by
    refine (MeasurePreserving.id _).skew_product hg.measurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    exact (measurePreserving_pi _ _ fun f : {e // ¬p e} ↦
      (measurePreserving_mul_right μ (T.transport (glue t) (Λ.dst f.1))⁻¹).comp
        (measurePreserving_mul_left μ (T.transport (glue t) (Λ.src f.1)))).map_eq
  have h2 := (measurePreserving_snd.comp h1).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : E ↦ μ) p)
  have h3 : (fun u : E → G ↦ T.loops u) = (Prod.snd ∘ fun x : ({e // p e} → G) ×
      ({e // ¬p e} → G) ↦ (x.1, g x.1 x.2)) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ G) p := by
    funext u f
    change T.transport u _ * _ * (T.transport u _)⁻¹ = T.transport (glue _) _ * _ * _⁻¹
    have h4 : ∀ v, T.transport u v = T.transport (glue fun e ↦ u e.1) v := fun v ↦
      T.transport_congr (fun e he ↦ by simp [glue, p, he]) v
    rw [h4, h4]
    rfl
  rw [h3]
  exact h2

end Loops

/-! ### The isometries -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [Fintype V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] {κM : V → Type*} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  (hM : ∀ v g, IsAdjointPair (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))

include hM in
/-- The gauge transformations of the matter preserve the inner product. -/
theorem basisInner_gauge_gauge (h : V → G) (x y : ⨂[ℂ] v, MM v) :
    basisInner (Basis.piTensorProduct bM)
        (((matterSystem matter).gauge h : Module.End ℂ _) x)
        (((matterSystem matter).gauge h : Module.End ℂ _) y) =
      basisInner (Basis.piTensorProduct bM) x y := by
  have h1 : IsAdjointPair (Basis.piTensorProduct bM)
      ((matterSystem matter).gauge h : Module.End ℂ _)
      ((matterSystem matter).gauge h⁻¹ : Module.End ℂ _) := by
    rw [coe_gauge_matterSystem, coe_gauge_matterSystem]
    exact .piTensorMap fun v ↦ hM v (h v)
  rw [h1, ← Module.End.mul_apply, map_inv, Units.inv_mul, Module.End.one_apply]

variable [Fintype E] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [∀ v, Fintype (κM v)] {Λ : Lattice V E}
  (T : Λ.SpanningTree) (hρ : ∀ v, IsRegularRep D (matter v).representation) (hD : Continuous D)

include hM hD in
/-- **The transformation `Θ` that removes the gauge field along a spanning tree is unitary**:
`⟨Θ ψ, Θ φ⟩ = ⟨ψ, φ⟩` in `L²(G^E)`, for unitary matter. The measure on the group is arbitrary.
Source: arXiv:1805.05190, `thetamod`, line 227, on an open chain. -/
theorem latticeInner_removal (μ : Measure G) [IsFiniteMeasure μ]
    (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ (removal T hρ ψ) (removal T hρ φ) = latticeInner bM μ ψ φ := by
  simp only [latticeInner_eq_integral bM μ hD, value_removal, basisInner_gauge_gauge hM]

include hM hD in
theorem latticeInner_removal_symm (μ : Measure G) [IsFiniteMeasure μ]
    (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ ((removal T hρ).symm ψ) ((removal T hρ).symm φ) = latticeInner bM μ ψ φ := by
  rw [← latticeInner_removal hM T hρ hD μ, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

variable (μ : Measure G) [IsProbabilityMeasure μ]

include hM hD in
/-- **The map `W` from the states of the matter and of the links outside the tree is an
isometry**, for unitary matter and the invariant probability measure of the group:
`⟨W χ, W χ'⟩ = ⟨χ, χ'⟩`. -/
theorem latticeInner_embed [SecondCountableTopology G] [μ.IsMulLeftInvariant]
    (χ χ' : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : T.Cotree, Space D)) :
    latticeInner bM μ (embed T hρ χ) (embed T hρ χ') = latticeInner bM μ χ χ' := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  simp only [latticeInner_eq_integral bM μ hD, value_embed, basisInner_gauge_gauge hM]
  have h := measurePreserving_loops T μ
  rw [← h.map_eq, integral_map h.aemeasurable]
  simp only [basisInner_eq_sum _ (Finset.subset_univ _)]
  exact (Finset.measurable_sum _ fun m _ ↦
    (continuous_star.measurable.comp
      (measurable_component hD ((Basis.piTensorProduct bM).coord m) χ)).mul
      (measurable_component hD ((Basis.piTensorProduct bM).coord m) χ')).aestronglyMeasurable

include hM hD in
/-- **The physical space is isometric to the invariant states of the matter and of the links
outside the tree.** -/
theorem latticeInner_physicalEquiv [DecidableEq E] [SecondCountableTopology G]
    [μ.IsMulLeftInvariant] (ψ φ : (system Λ matter).physical) :
    latticeInner bM μ (physicalEquiv T hρ ψ).1 (physicalEquiv T hρ φ).1 =
      latticeInner bM μ ψ.1 φ.1 := by
  rw [← latticeInner_embed hM T hρ hD μ, ← coe_physicalEquiv_symm, ← coe_physicalEquiv_symm,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

include hM hD in
/-- **On a tree the physical states are isometric to the states of the matter**: the map
`m ↦ Θ⁻¹(m ⊗ 1)` preserves the inner product. -/
theorem latticeInner_removal_symm_constant (m m' : ⨂[ℂ] v, MM v) :
    latticeInner bM μ ((removal T hρ).symm (constant m)) ((removal T hρ).symm (constant m')) =
      basisInner (Basis.piTensorProduct bM) m m' := by
  rw [latticeInner_removal_symm hM T hρ hD, latticeInner_eq_integral bM μ hD]
  simp

end YangMills

end LGT

end
