/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Gauge.TensorSystem

/-!
# Changing the matter spaces by operators of the vertices

Let two gauge systems on the same lattice have the same links and the matter spaces `M_v` and
`M'_v`. Maps `s_v : M_v → M'_v` for all vertices give the map `⨂_v s_v ⊗ 1` of the states
(`LGT.GaugeSystem.siteMap`). If every `s_v` intertwines the gauge action, so does this map
(`LGT.GaugeSystem.gauge_comp_siteMap`), and it intertwines all operators of the links.

For fermions the maps `s_v` may be odd, as for a map that annihilates a fermion and leaves its
colour to a static charge. An odd map at `v` changes the sign of the Jordan–Wigner string at `v`,
and with it that of the hopping terms that pass over `v` in the order of the vertices. The remedy is
the usual one: every odd map is accompanied by the string of the vertices below it. As the string is
a product of operators of the vertices, the dressed map is still of the form `⨂_v s_v ⊗ 1`
(`LGT.GaugeSystem.dressedSite`). It intertwines the hopping terms between vertices at which the
maps commute with the fermions, with no sign, whatever the maps at the other vertices are
(`LGT.GaugeSystem.fermionHopping_comp_dressedSiteMap`).

The file is used for the screening of static charges by dynamical fermions
(`LGTLean/Models/YangMills/Screening.lean`).
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

/-- A sign as a scalar. -/
abbrev signScalar (𝕜 : Type*) [CommRing 𝕜] (u : ℤˣ) : 𝕜 :=
  ((u : ℤ) : 𝕜)

/-- The operator `τ` for the sign `-1` and the identity for the sign `1`. -/
def signString {A : Type*} [One A] (τ : A) (u : ℤˣ) : A :=
  if u = 1 then 1 else τ

section Sign

variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] {τ a : A}

theorem mul_signString_of_anticomm (h : τ * a = -(a * τ)) (u : ℤˣ) :
    a * signString τ u = signScalar 𝕜 u • (signString τ u * a) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signString, signScalar]
  · simp [signString, signScalar, h]

theorem mul_signString_of_commute (h : Commute τ a) (u : ℤˣ) :
    a * signString τ u = signString τ u * a := by
  unfold signString
  split_ifs
  · simp
  · exact h.eq.symm

theorem signScalar_mul_self (u : ℤˣ) : signScalar 𝕜 u * signScalar 𝕜 u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signScalar]

end Sign

section Sum

variable {𝕜 M N P I : Type*} [CommRing 𝕜] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
  [Module 𝕜 N] [AddCommGroup P] [Module 𝕜 P]

theorem linearMap_sum_comp (t : Finset I) (f : I → N →ₗ[𝕜] P) (g : M →ₗ[𝕜] N) :
    (∑ i ∈ t, f i) ∘ₗ g = ∑ i ∈ t, f i ∘ₗ g :=
  map_sum (LinearMap.lcomp 𝕜 P g) f t

theorem linearMap_comp_sum (t : Finset I) (f : N →ₗ[𝕜] P) (g : I → M →ₗ[𝕜] N) :
    f ∘ₗ ∑ i ∈ t, g i = ∑ i ∈ t, f ∘ₗ g i :=
  map_sum (LinearMap.llcomp 𝕜 M N P f) g t

end Sum

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {D : G →* Matrix n n 𝕜} {ML : E → Type*} {MM MM' : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module 𝕜 (MM v)] [∀ v, AddCommGroup (MM' v)] [∀ v, Module 𝕜 (MM' v)]

/-- The map `⨂_v s_v ⊗ 1` of the states of the matter and of the links. -/
def siteMap (ML : E → Type*) [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
    (s : ∀ v, MM v →ₗ[𝕜] MM' v) :
    (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e) →ₗ[𝕜] (⨂[𝕜] v, MM' v) ⊗[𝕜] (⨂[𝕜] e, ML e) :=
  (PiTensorProduct.map s).rTensor _

theorem siteMap_tprod (s : ∀ v, MM v →ₗ[𝕜] MM' v) (m : ∀ v, MM v) (l : ∀ e, ML e) :
    siteMap ML s (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 (fun v ↦ s v (m v)) ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l := by
  rw [siteMap, LinearMap.rTensor_tmul, PiTensorProduct.map_tprod]

/-- Two linear maps of the states that agree on products are equal. -/
theorem ext_tprod {N : Type*} [AddCommGroup N] [Module 𝕜 N]
    {f g : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e) →ₗ[𝕜] N}
    (h : ∀ m l, f (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      g (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l)) : f = g :=
  TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun m ↦
    PiTensorProduct.ext (MultilinearMap.ext fun l ↦ h m l)))

variable [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e))) (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))
  (matter' : ∀ v, Matter D (Module.End 𝕜 (MM' v))) (s : ∀ v, MM v →ₗ[𝕜] MM' v)

/-- The operators of the links are intertwined. -/
theorem linkEmb_comp_siteMap (e : E) (K : Module.End 𝕜 (ML e)) :
    (tensor Λ link matter').linkEmb e K ∘ₗ siteMap ML s =
      siteMap ML s ∘ₗ (tensor Λ link matter).linkEmb e K :=
  ext_tprod fun m l ↦ by
    simp only [LinearMap.comp_apply, siteMap_tprod, tensor_linkEmb_tprod]

variable {s}

/-- If `A' s_v = c s_v A`, the operators `A'` and `A` of the vertex `v` are intertwined up to the
scalar `c`. -/
theorem matterEmb_comp_siteMap {v : V} {A : Module.End 𝕜 (MM v)} {A' : Module.End 𝕜 (MM' v)}
    {c : 𝕜} (h : A' ∘ₗ s v = c • (s v ∘ₗ A)) :
    (tensor Λ link matter').matterEmb v A' ∘ₗ siteMap ML s =
      c • (siteMap ML s ∘ₗ (tensor Λ link matter).matterEmb v A) :=
  ext_tprod fun m l ↦ by
    have h1 : (fun w ↦ s w (Function.update m v (A (m v)) w)) =
        Function.update (fun w ↦ s w (m w)) v (s v (A (m v))) := by
      funext w
      rcases eq_or_ne w v with rfl | hw
      · simp
      · simp [hw]
    have h2 : A' (s v (m v)) = c • s v (A (m v)) := LinearMap.congr_fun h (m v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, siteMap_tprod, tensor_matterEmb_tprod,
      h1, h2, MultilinearMap.map_update_smul, TensorProduct.smul_tmul', RingHom.id_apply]

variable (s) in
/-- The Wilson lines are intertwined. -/
theorem wilsonLine_comp_siteMap : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    (tensor Λ link matter').wilsonLine p i j ∘ₗ siteMap ML s =
      siteMap ML s ∘ₗ (tensor Λ link matter).wilsonLine p i j
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, wilsonLine_nil, Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · rfl
    · rw [LinearMap.zero_comp, LinearMap.comp_zero]
  | _, _, .forward e p, i, j => by
    simp only [wilsonLine_forward, Matrix.mul_apply, linearMap_sum_comp, linearMap_comp_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, wilsonLine_comp_siteMap p,
      ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ _) (linkEmb_comp_siteMap Λ link matter matter' s e _)
  | _, _, .backward e p, i, j => by
    simp only [wilsonLine_backward, Matrix.mul_apply, linearMap_sum_comp, linearMap_comp_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, wilsonLine_comp_siteMap p,
      ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ _) (linkEmb_comp_siteMap Λ link matter matter' s e _)

variable (s) in
/-- The Wilson loops are intertwined. -/
theorem wilsonLoop_comp_siteMap {x : V} (p : Λ.Path x x) :
    (tensor Λ link matter').wilsonLoop p ∘ₗ siteMap ML s =
      siteMap ML s ∘ₗ (tensor Λ link matter).wilsonLoop p := by
  simp only [wilsonLoop, Matrix.trace, Matrix.diag_apply, linearMap_sum_comp, linearMap_comp_sum,
    wilsonLine_comp_siteMap Λ link matter matter' s p]

variable {matter matter'} in
/-- If the maps of the vertices intertwine the gauge action, the map of the states intertwines the
gauge transformations. -/
theorem gauge_comp_siteMap [Fintype V] [Fintype E] {g : V → G}
    (h : ∀ v, ((matter' v).charge (g v) : Module.End 𝕜 (MM' v)) ∘ₗ s v =
      s v ∘ₗ ((matter v).charge (g v) : Module.End 𝕜 (MM v))) :
    ((tensor Λ link matter').gauge g : Module.End 𝕜 _) ∘ₗ siteMap ML s =
      siteMap ML s ∘ₗ ((tensor Λ link matter).gauge g : Module.End 𝕜 _) :=
  ext_tprod fun m l ↦ by
    simp only [LinearMap.comp_apply, siteMap_tprod, tensor_gauge_tprod]
    congr 2
    funext v
    exact LinearMap.congr_fun (h v) (m v)

variable {τ : ∀ v, Module.End 𝕜 (MM v)} {τ' : ∀ v, Module.End 𝕜 (MM' v)} {σ : V → ℤˣ}

/-- The strings are intertwined up to the product of the signs of the maps. -/
theorem jwStringOn_comp_siteMap (h : ∀ v, τ' v ∘ₗ s v = signScalar 𝕜 (σ v) • (s v ∘ₗ τ v))
    (t : Finset V) : (tensor Λ link matter').jwStringOn τ' t ∘ₗ siteMap ML s =
      signScalar 𝕜 (∏ v ∈ t, σ v) •
        (siteMap ML s ∘ₗ (tensor Λ link matter).jwStringOn τ t) := by
  induction t using Finset.induction_on with
  | empty => simp [jwStringOn_empty, signScalar, Module.End.one_eq_id]
  | insert a t ha ih =>
    rw [Finset.insert_eq, jwStringOn_union _ _ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_union _ _ (Finset.disjoint_singleton_left.mpr ha), jwStringOn_singleton,
      jwStringOn_singleton, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      ih, LinearMap.comp_smul, ← LinearMap.comp_assoc,
      matterEmb_comp_siteMap Λ link matter matter' (h a), LinearMap.smul_comp, smul_smul,
      LinearMap.comp_assoc, ← Finset.insert_eq, Finset.prod_insert ha, mul_comm (σ a)]
    simp [signScalar]

end GaugeSystem

/-! ### The dressed maps -/

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {D : G →* Matrix n n 𝕜} {ML : E → Type*} {MM MM' : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module 𝕜 (MM v)] [∀ v, AddCommGroup (MM' v)] [∀ v, Module 𝕜 (MM' v)]
  [LinearOrder V] [Fintype V] [DecidableEq E] (Λ : Lattice V E)
  (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e))) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  {matter' : ∀ v, Matter D (Module.End 𝕜 (MM' v))}

/-- The map of the vertex `v` followed on its right by the string of the odd maps at the vertices
above `v`. -/
def dressedSite (τ : ∀ v, Module.End 𝕜 (MM v)) (σ : V → ℤˣ) (s : ∀ v, MM v →ₗ[𝕜] MM' v) (v : V) :
    MM v →ₗ[𝕜] MM' v :=
  s v ∘ₗ signString (τ v) (∏ l with v < l, σ l)

variable {τ : ∀ v, Module.End 𝕜 (MM v)} {τ' : ∀ v, Module.End 𝕜 (MM' v)} {σ : V → ℤˣ}
  {s : ∀ v, MM v →ₗ[𝕜] MM' v}

/-- The dressing does not change the sign of the string. -/
theorem string_comp_dressedSite {v : V} (h : τ' v ∘ₗ s v = signScalar 𝕜 (σ v) • (s v ∘ₗ τ v)) :
    τ' v ∘ₗ dressedSite τ σ s v = signScalar 𝕜 (σ v) • (dressedSite τ σ s v ∘ₗ τ v) := by
  have h1 := mul_signString_of_commute (Commute.refl (τ v)) (∏ l with v < l, σ l)
  rw [dressedSite, ← LinearMap.comp_assoc, h, LinearMap.smul_comp, LinearMap.comp_assoc,
    LinearMap.comp_assoc]
  exact congrArg (fun x ↦ signScalar 𝕜 (σ v) • (s v ∘ₗ x)) h1

/-- An operator that commutes with the string and is intertwined by `s_v` is intertwined by the
dressed map. -/
theorem comp_dressedSite {v : V} {A : Module.End 𝕜 (MM v)} {A' : Module.End 𝕜 (MM' v)}
    (hA : Commute (τ v) A) (h : A' ∘ₗ s v = s v ∘ₗ A) :
    A' ∘ₗ dressedSite τ σ s v = dressedSite τ σ s v ∘ₗ A := by
  have h1 := mul_signString_of_commute hA (∏ l with v < l, σ l)
  rw [dressedSite, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, LinearMap.comp_assoc]
  exact congrArg (fun x ↦ s v ∘ₗ x) h1

/-- **The fermion operators of a vertex are intertwined up to the total sign**, if the map of this
vertex commutes with them. The sign does not depend on the vertex. -/
theorem jwString_mul_matterEmb_comp_siteMap
    (h : ∀ v, τ' v ∘ₗ s v = signScalar 𝕜 (σ v) • (s v ∘ₗ τ v)) {v : V} (hv : σ v = 1)
    {A : Module.End 𝕜 (MM v)} {A' : Module.End 𝕜 (MM' v)} (hA : τ v * A = -(A * τ v))
    (hs : A' ∘ₗ s v = s v ∘ₗ A) :
    ((tensor Λ link matter').jwString τ' v * (tensor Λ link matter').matterEmb v A') ∘ₗ
        siteMap ML (dressedSite τ σ s) = signScalar 𝕜 (∏ l, σ l) •
      (siteMap ML (dressedSite τ σ s) ∘ₗ
        ((tensor Λ link matter).jwString τ v * (tensor Λ link matter).matterEmb v A)) := by
  have h1 : A' ∘ₗ dressedSite τ σ s v =
      signScalar 𝕜 (∏ l with v < l, σ l) • (dressedSite τ σ s v ∘ₗ A) := by
    have h2 := mul_signString_of_anticomm (𝕜 := 𝕜) hA (∏ l with v < l, σ l)
    rw [dressedSite, ← LinearMap.comp_assoc, hs, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← LinearMap.comp_smul]
    exact congrArg (fun x ↦ s v ∘ₗ x) h2
  have h3 : ∏ l, σ l = (∏ l with v < l, σ l) * ∏ l with l < v, σ l := by
    rw [← Finset.prod_union (Finset.disjoint_filter.2 fun _ _ h h' ↦ lt_asymm h h')]
    refine (Finset.prod_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hl
    rw [le_antisymm hl.1 hl.2, hv]
  have h4 := jwStringOn_comp_siteMap Λ link matter matter'
    (fun v ↦ string_comp_dressedSite (σ := σ) (h v)) (Finset.univ.filter (· < v))
  have h5 := matterEmb_comp_siteMap Λ link matter matter' h1
  rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h5, LinearMap.comp_smul,
    ← LinearMap.comp_assoc, jwString, h4, LinearMap.smul_comp, smul_smul, h3, jwString,
    LinearMap.comp_assoc]
  simp [signScalar, Module.End.mul_eq_comp]

/-- **The hopping terms are intertwined, without a sign**, by the dressed map, if the maps at the
two ends commute with the fermions. Any maps with definite signs are allowed at the other vertices,
also at those over which the hop passes in the order of the vertices. -/
theorem fermionHopping_comp_dressedSiteMap
    (h : ∀ v, τ' v ∘ₗ s v = signScalar 𝕜 (σ v) • (s v ∘ₗ τ v)) {x y : V} (hx : σ x = 1)
    (hy : σ y = 1) (hxA : ∀ a, τ x * (matter x).ψdag a = -((matter x).ψdag a * τ x))
    (hyA : ∀ a, τ y * (matter y).ψ a = -((matter y).ψ a * τ y))
    (hxs : ∀ a, (matter' x).ψdag a ∘ₗ s x = s x ∘ₗ (matter x).ψdag a)
    (hys : ∀ a, (matter' y).ψ a ∘ₗ s y = s y ∘ₗ (matter y).ψ a) (p : Λ.Path x y) :
    (tensor Λ link matter').fermionHopping τ' p ∘ₗ siteMap ML (dressedSite τ σ s) =
      siteMap ML (dressedSite τ σ s) ∘ₗ (tensor Λ link matter).fermionHopping τ p := by
  have h1 := fun a ↦ jwString_mul_matterEmb_comp_siteMap Λ link (matter := matter)
    (matter' := matter') h hx (hxA a) (hxs a)
  have h2 := fun a ↦ jwString_mul_matterEmb_comp_siteMap Λ link (matter := matter)
    (matter' := matter') h hy (hyA a) (hys a)
  simp only [fermionHopping, dotProduct, mulVec, linearMap_sum_comp, linearMap_comp_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h3 := h1 a
  have h4 := h2 b
  have h5 := wilsonLine_comp_siteMap Λ link matter matter' (dressedSite τ σ s) p a b
  change _ = signScalar 𝕜 (∏ l, σ l) • (_ ∘ₗ (tensor Λ link matter).jwCreation τ x a) at h3
  change _ = signScalar 𝕜 (∏ l, σ l) • (_ ∘ₗ (tensor Λ link matter).jwAnnihilation τ y b) at h4
  change (tensor Λ link matter').jwCreation τ' x a ∘ₗ _ = _ at h3
  change (tensor Λ link matter').jwAnnihilation τ' y b ∘ₗ _ = _ at h4
  simp only [Module.End.mul_eq_comp]
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, h4, LinearMap.comp_smul, LinearMap.comp_smul,
    ← LinearMap.comp_assoc _ _ ((tensor Λ link matter').wilsonLine p a b), h5,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ ((tensor Λ link matter').jwCreation τ' x a),
    h3, LinearMap.smul_comp, smul_smul, signScalar_mul_self, one_smul, LinearMap.comp_assoc]

end GaugeSystem

end LGT

end
