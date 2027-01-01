/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SystemPair
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Net.BasisL2
import LGTLean.Reduction.LocalTail

/-!
# The tensor product and the sites of a gauge theory with matter

The library has two models of a lattice gauge theory with matter on a finite lattice. In the first
one (`LGT.YangMills.system`) the states are in the tensor product of the matter spaces of the
vertices and of the spaces of representative functions of the links. In the second one
(`LGT.YangMills.MatterSites.siteSystem`) links and vertices are sites with the same space, one
factor of which is idle, and the states are the square-summable functions of the configurations.

`LGT.YangMills.MatterSites.modelMap` maps the first model to the second one, with the idle factors
in fixed states. It intertwines the operators of the links and of the vertices, the gauge
transformations, the Wilson loops and the hopping terms with the strings of any order of the
vertices (`LGT.YangMills.MatterSites.modelMap_linkEmb`, `LGT.YangMills.MatterSites.modelMap_gauge`,
`LGT.YangMills.MatterSites.modelMap_fermionHopping`). It preserves the inner product
(`LGT.YangMills.MatterSites.inner_modelL2`) and the energies
(`LGT.YangMills.MatterSites.energyForm_modelL2`).
-/

open Matrix ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Map

variable {κ m : Type*} {N Mm : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*}

/-- **The configuration of the sites** of a state of the tensor product: the idle factors of the
links are in the state `μ₀` and those of the vertices in the state `o`. -/
def modelConfig (o : κ) (μ₀ : m) (q : (V → m) × (E → κ)) : E ⊕ V → κ × m :=
  Sum.elim (fun e ↦ (q.2 e, μ₀)) fun v ↦ (o, q.1 v)

theorem modelConfig_injective (o : κ) (μ₀ : m) :
    Function.Injective (modelConfig (V := V) (E := E) o μ₀) := fun _ _ h ↦
  Prod.ext (funext fun v ↦ congrArg Prod.snd (congrFun h (.inr v)))
    (funext fun e ↦ congrArg Prod.fst (congrFun h (.inl e)))

variable [Finite V] [Finite E] (b : Module.Basis κ ℂ N) (bm : Module.Basis m ℂ Mm)
  (o : κ) (μ₀ : m)

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-- **The map from the tensor product** of the matter and the links to the functions of the
configurations of the sites. -/
def modelMap : ((⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) →ₗ[ℂ] ((E ⊕ V → κ × m) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (modelConfig o μ₀) ∘ₗ
    (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b).repr.toLinearMap

theorem modelMap_basis (q : (V → m) × (E → κ)) :
    modelMap b bm o μ₀ (productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q) =
      𝐁 (modelConfig o μ₀ q) := by
  rw [modelMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
    configBasisL2_apply]
  exact Finsupp.mapDomain_single

variable [DecidableEq V] [DecidableEq E]

/-- The vector `w` on the link `e` of a product state. -/
private theorem modelMap_update_link (q : (V → m) × (E → κ)) (e : E) (w : N) :
    modelMap b bm o μ₀ (PiTensorProduct.tprod ℂ (fun v ↦ bm (q.1 v)) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (Function.update (fun e ↦ b (q.2 e)) e w)) =
        placeSite (b.tensorProduct bm) (.inl e) (modelConfig o μ₀ q) (w ⊗ₜ[ℂ] bm μ₀) := by
  let f : N →ₗ[ℂ] ((E ⊕ V → κ × m) →₀ ℂ) := modelMap b bm o μ₀ ∘ₗ TensorProduct.mk ℂ _ _
    (PiTensorProduct.tprod ℂ fun v ↦ bm (q.1 v)) ∘ₗ
      (PiTensorProduct.tprod ℂ).toLinearMap (fun e ↦ b (q.2 e)) e
  let g : N →ₗ[ℂ] ((E ⊕ V → κ × m) →₀ ℂ) := LinearMap.comp (M₂ := N ⊗[ℂ] Mm)
    (placeSite (b.tensorProduct bm) (.inl e) (modelConfig o μ₀ q))
      ((TensorProduct.mk ℂ (N) Mm).flip (bm μ₀))
  suffices h : f = g from LinearMap.congr_fun h w
  refine b.ext fun k ↦ ?_
  have h2 := modelMap_basis b bm o μ₀ (q.1, Function.update q.2 e k)
  rw [productBasis_apply] at h2
  have h3 : (fun e' ↦ b (Function.update q.2 e k e')) =
      Function.update (fun e' ↦ b (q.2 e')) e (b k) := funext fun e' ↦ by
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  rw [h3] at h2
  refine h2.trans ?_
  change _ = placeSite (b.tensorProduct bm) (.inl e) (modelConfig o μ₀ q) (b k ⊗ₜ[ℂ] bm μ₀)
  rw [← Module.Basis.tensorProduct_apply, placeSite_basis]
  congr 1
  funext s
  rcases s with e' | v
  · by_cases h : e' = e
    · subst h; simp [modelConfig]
    · simp [modelConfig, h]
  · simp [modelConfig]

/-- The vector `w` at the vertex `v` of a product state. -/
private theorem modelMap_update_vertex (q : (V → m) × (E → κ)) (v : V) (w : Mm) :
    modelMap b bm o μ₀ (PiTensorProduct.tprod ℂ (Function.update (fun v ↦ bm (q.1 v)) v w) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (fun e ↦ b (q.2 e))) =
        placeSite (b.tensorProduct bm) (.inr v) (modelConfig o μ₀ q) (b o ⊗ₜ[ℂ] w) := by
  let f : Mm →ₗ[ℂ] ((E ⊕ V → κ × m) →₀ ℂ) := modelMap b bm o μ₀ ∘ₗ (TensorProduct.mk ℂ _ _).flip
    (PiTensorProduct.tprod ℂ fun e ↦ b (q.2 e)) ∘ₗ
      (PiTensorProduct.tprod ℂ).toLinearMap (fun v ↦ bm (q.1 v)) v
  let g : Mm →ₗ[ℂ] ((E ⊕ V → κ × m) →₀ ℂ) := LinearMap.comp (M₂ := N ⊗[ℂ] Mm)
    (placeSite (b.tensorProduct bm) (.inr v) (modelConfig o μ₀ q))
      (TensorProduct.mk ℂ (N) Mm (b o))
  suffices h : f = g from LinearMap.congr_fun h w
  refine bm.ext fun k ↦ ?_
  have h2 := modelMap_basis b bm o μ₀ (Function.update q.1 v k, q.2)
  rw [productBasis_apply] at h2
  have h3 : (fun v' ↦ bm (Function.update q.1 v k v')) =
      Function.update (fun v' ↦ bm (q.1 v')) v (bm k) := funext fun v' ↦ by
    by_cases h : v' = v
    · subst h; simp
    · simp [h]
  rw [h3] at h2
  refine h2.trans ?_
  change _ = placeSite (b.tensorProduct bm) (.inr v) (modelConfig o μ₀ q) (b o ⊗ₜ[ℂ] bm k)
  rw [← Module.Basis.tensorProduct_apply, placeSite_basis]
  congr 1
  funext s
  rcases s with e | v'
  · simp [modelConfig]
  · by_cases h : v' = v
    · subst h; simp [modelConfig]
    · simp [modelConfig, h]

theorem modelMap_siteEnd_link (e : E) (A : Module.End ℂ N)
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    modelMap b bm o μ₀ ((siteEnd e A).lTensor _ x) =
      siteAction (b.tensorProduct bm) (.inl e) (A.rTensor Mm) (modelMap b bm o μ₀ x) := by
  have h : ∀ q, modelMap b bm o μ₀ ((siteEnd e A).lTensor (⨂[ℂ] _ : V, Mm)
      (productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q)) =
        siteAction (b.tensorProduct bm) (.inl e) (A.rTensor Mm)
          (modelMap b bm o μ₀ (productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q)) := fun q ↦ by
    rw [modelMap_basis, siteAction_basis, productBasis_apply, LinearMap.lTensor_tmul, siteEnd_tprod,
      modelMap_update_link]
    congr 1
    change _ = A.rTensor Mm (b.tensorProduct bm (q.2 e, μ₀))
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul]
  have h' : modelMap b bm o μ₀ ∘ₗ (siteEnd e A).lTensor (⨂[ℂ] _ : V, Mm) =
      siteAction (b.tensorProduct bm) (.inl e) (A.rTensor Mm) ∘ₗ modelMap b bm o μ₀ := by
    refine Module.Basis.ext (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b) fun q ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact h q
  have h'' := LinearMap.congr_fun h' x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply] at h''

theorem modelMap_siteEnd_vertex (v : V) (A : Module.End ℂ Mm)
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    modelMap b bm o μ₀ ((siteEnd v A).rTensor _ x) =
      siteAction (b.tensorProduct bm) (.inr v) (A.lTensor N) (modelMap b bm o μ₀ x) := by
  have h : ∀ q, modelMap b bm o μ₀ ((siteEnd v A).rTensor (⨂[ℂ] _ : E, N)
      (productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q)) =
        siteAction (b.tensorProduct bm) (.inr v) (A.lTensor N)
          (modelMap b bm o μ₀ (productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q)) := fun q ↦ by
    rw [modelMap_basis, siteAction_basis, productBasis_apply, LinearMap.rTensor_tmul, siteEnd_tprod,
      modelMap_update_vertex]
    congr 1
    change _ = A.lTensor N (b.tensorProduct bm (o, q.1 v))
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul]
  have h' : modelMap b bm o μ₀ ∘ₗ (siteEnd v A).rTensor (⨂[ℂ] _ : E, N) =
      siteAction (b.tensorProduct bm) (.inr v) (A.lTensor N) ∘ₗ modelMap b bm o μ₀ := by
    refine Module.Basis.ext (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b) fun q ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact h q
  have h'' := LinearMap.congr_fun h' x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply] at h''

omit [DecidableEq V] [DecidableEq E]

/-- The square-summable function of a vector of the tensor product. -/
def modelL2 : ((⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) →ₗ[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  toL2 𝐁 ∘ₗ modelMap b bm o μ₀

theorem modelL2_apply_modelConfig (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N))
    (q : (V → m) × (E → κ)) : modelL2 b bm o μ₀ x (modelConfig o μ₀ q) =
      (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b).repr x q :=
  Finsupp.mapDomain_apply_of_injective (modelConfig_injective o μ₀) _ q

theorem modelL2_apply_of_notMem (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N))
    {k : E ⊕ V → κ × m} (hk : k ∉ Set.range (modelConfig (V := V) (E := E) o μ₀)) :
    modelL2 b bm o μ₀ x k = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hk

/-- **The inner products correspond.** -/
theorem inner_modelL2 (x y : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    ⟪modelL2 b bm o μ₀ x, modelL2 b bm o μ₀ y⟫_ℂ =
      basisInner (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b) x y := by
  rw [← inner_toL2, lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← (modelConfig_injective (V := V) (E := E) o μ₀).tsum_eq fun k hk ↦ ?_]
  · refine tsum_congr fun q ↦ ?_
    rw [modelL2_apply_modelConfig, modelL2_apply_modelConfig]
    rfl
  · by_contra h
    refine hk ?_
    change ⟪modelL2 b bm o μ₀ x k, _⟫_ℂ = 0
    rw [modelL2_apply_of_notMem b bm o μ₀ x h, inner_zero_left]

theorem norm_modelL2_sq (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    ‖modelL2 b bm o μ₀ x‖ ^ 2 =
      (basisInner (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b) x x).re := by
  rw [← inner_modelL2 b bm o μ₀, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The energies correspond**, for a diagonal operator `H₀` and a bounded operator `T` that
corresponds to `S`. -/
theorem energyForm_modelL2 {d : (E ⊕ V → κ × m) → ℝ}
    {H₀ S : Module.End ℂ ((⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N))}
    (hH₀ : ∀ q, H₀ (productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q) =
      (d (modelConfig o μ₀ q) : ℂ) • productBasis (fun _ : V ↦ bm) (fun _ : E ↦ b) q)
    {T : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hT : ∀ x, T (modelL2 b bm o μ₀ x) = modelL2 b bm o μ₀ (S x))
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    energyForm d T (modelL2 b bm o μ₀ x) =
      (basisInner (productBasis (fun _ : V ↦ bm) fun _ : E ↦ b) x ((H₀ + S) x)).re := by
  set B := productBasis (fun _ : V ↦ bm) fun _ : E ↦ b with hB
  have h1 : ∀ q, B.repr (H₀ x) q = d (modelConfig o μ₀ q) * B.repr x q := fun q ↦ by
    have h2 : Finsupp.lapply q ∘ₗ B.repr.toLinearMap ∘ₗ H₀ =
        (d (modelConfig o μ₀ q) : ℂ) • (Finsupp.lapply q ∘ₗ B.repr.toLinearMap) := by
      classical
      refine B.ext fun q' ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, hH₀,
        map_smul, Module.Basis.repr_self, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · simp
    exact LinearMap.congr_fun h2 x
  have h3 : ∑' k, d k * ‖modelL2 b bm o μ₀ x k‖ ^ 2 = (basisInner B x (H₀ x)).re := by
    rw [← (modelConfig_injective (V := V) (E := E) o μ₀).tsum_eq fun k hk ↦ ?_]
    · rw [basisInner_eq_sum B subset_rfl, Complex.re_sum, tsum_eq_sum (s := (B.repr x).support)]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [modelL2_apply_modelConfig, h1, ← hB, mul_left_comm, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      · intro q hq
        rw [modelL2_apply_modelConfig, ← hB, Finsupp.notMem_support_iff.1 hq]
        simp
    · by_contra h
      refine hk ?_
      change d k * ‖modelL2 b bm o μ₀ x k‖ ^ 2 = 0
      rw [modelL2_apply_of_notMem b bm o μ₀ x h]
      simp
  rw [energyForm, h3, hT, inner_modelL2, LinearMap.add_apply, map_add, Complex.add_re]

end Map

section System

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (o : κ) (μ₀ : m)

variable (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))

/-- **The operators of a link correspond.** -/
theorem modelMap_linkEmb (e : E) (A : Module.End ℂ (Space D))
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    modelMap b bm o μ₀ ((system Λ matter).linkEmb e A x) =
      (siteSystem b bm Λ matter).linkEmb e A (modelMap b bm o μ₀ x) :=
  modelMap_siteEnd_link b bm o μ₀ e A x

/-- **The operators of a vertex correspond.** -/
theorem modelMap_matterEmb (v : V) (A : Module.End ℂ Mm)
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    modelMap b bm o μ₀ ((system Λ matter).matterEmb v A x) =
      (siteSystem b bm Λ matter).matterEmb v A (modelMap b bm o μ₀ x) :=
  modelMap_siteEnd_vertex b bm o μ₀ v A x

local notation "𝐓" => (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)

/-- The pairs of operators that the map from the tensor product intertwines. -/
def modelPairs : Subalgebra ℂ (Module.End ℂ 𝐓 × Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) where
  carrier := {A | ∀ x, modelMap b bm o μ₀ (A.1 x) = A.2 (modelMap b bm o μ₀ x)}
  mul_mem' {A A'} hA hA' x := (hA (A'.1 x)).trans (congrArg A.2 (hA' x))
  add_mem' hA hA' x := (map_add _ _ _).trans (congrArg₂ (· + ·) (hA x) (hA' x))
  algebraMap_mem' r x := map_smul (modelMap b bm o μ₀) r x

/-- **The gauge transformations correspond.** -/
theorem modelMap_gauge (g : V → G) (x : 𝐓) :
    modelMap b bm o μ₀ (((system Λ matter).gauge g).val x) =
      ((siteSystem b bm Λ matter).gauge g).val (modelMap b bm o μ₀ x) :=
  gauge_mem_of_pair (S := system Λ matter) (S' := siteSystem b bm Λ matter)
    (R := modelPairs (D := D) b bm o μ₀) (modelMap_linkEmb b bm o μ₀ Λ matter)
    (modelMap_matterEmb b bm o μ₀ Λ matter) rfl rfl g x

/-- **The Wilson loops correspond.** -/
theorem modelMap_wilsonLoop {v : V} (p : Λ.Path v v) (x : 𝐓) :
    modelMap b bm o μ₀ ((system Λ matter).wilsonLoop p x) =
      (siteSystem b bm Λ matter).wilsonLoop p (modelMap b bm o μ₀ x) :=
  wilsonLoop_mem_of_pair (S := system Λ matter) (S' := siteSystem b bm Λ matter)
    (R := modelPairs (D := D) b bm o μ₀) (modelMap_linkEmb b bm o μ₀ Λ matter)
    (modelMap_matterEmb b bm o μ₀ Λ matter) rfl rfl p x

/-- **The hopping terms correspond**, with the strings of any order of the vertices. -/
theorem modelMap_fermionHopping (r : V ↪ ℕ) (τ : V → Module.End ℂ Mm) {v w : V} (p : Λ.Path v w)
    (x : 𝐓) : letI := rankOrder r
    modelMap b bm o μ₀ ((system Λ matter).fermionHopping τ p x) =
      (siteSystem b bm Λ matter).fermionHopping τ p (modelMap b bm o μ₀ x) :=
  letI := rankOrder r
  fermionHopping_mem_of_pair (S := system Λ matter) (S' := siteSystem b bm Λ matter)
    (R := modelPairs (D := D) b bm o μ₀) (modelMap_linkEmb b bm o μ₀ Λ matter)
    (modelMap_matterEmb b bm o μ₀ Λ matter) rfl rfl τ p x

end System

end MatterSites

end YangMills

end LGT

end
