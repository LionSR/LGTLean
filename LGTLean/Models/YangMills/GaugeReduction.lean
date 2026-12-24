/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeRemoval

/-!
# The gauge-invariant states and Hamiltonians after the removal of the gauge field

After the removal of the gauge field along a spanning tree `T` with the root `r`
(`LGT.YangMills.removal`), the gauge field that remains is that of the lattice with the tree
contracted, the *bouquet* of the links outside the tree, all of them loops at the root; its states
are functions of the holonomies `ℓ_f(u)` of these loops. For a tree there are none.

* `W χ = Θ⁻¹(χ ∘ ℓ)` (`LGT.YangMills.embed`) is an injective map from the states of the matter and
  of the bouquet onto the states that are invariant under the gauge transformations trivial at the
  root (`LGT.YangMills.forall_gauge_eq_iff`). This is the theory with a free boundary field at the
  root, where no Gauss law is imposed there.
* A gauge transformation with the value `g` at the root becomes the constant gauge transformation
  `g` of the matter and of the bouquet (`LGT.YangMills.gauge_embed`). So the gauge-invariant states
  are the states of the matter and of the bouquet that are invariant under the constant
  transformations (`LGT.YangMills.physicalEquiv`). On a tree, in particular on a chain with free
  ends and no boundary field, one condition remains: the total charge vanishes. A boundary field
  `R_0` with values in a representation is a static charge at the root in this library, and it
  enters the total charge.
* When every link belongs to the tree, `W` is the map `m ↦ Θ⁻¹(m ⊗ 1)` on the states of the matter
  (`LGT.YangMills.physicalEquivOfTree`, `LGT.YangMills.existsUnique_matter_operator`).
* Every operator `H` that commutes with the gauge transformations satisfies `H W = W H_red`, with
  an operator `H_red` of the matter and of the bouquet (`LGT.YangMills.reduced`,
  `LGT.YangMills.apply_embed`). For the hopping terms and the Wilson loops, `H_red` has the same
  form with the path in the contracted lattice (`LGT.YangMills.contract_embed`,
  `LGT.YangMills.wilsonLoop_embed`).

The group, the matter and the lattice are as in `LGTLean.Models.YangMills.GaugeRemoval`.

Source: arXiv:1805.05190, section "Decoupling the gauge degrees of freedom", lines 227–241, and
appendix `app:Elim`, for the open chain.

## Main definitions

* `LGT.YangMills.embed` — the map `W`.
* `LGT.YangMills.globalInvariants` — the states invariant under the constant transformations.
* `LGT.YangMills.matterInvariants` — the states of the matter without total charge.
* `LGT.YangMills.reduced` — the operator of the matter and of the bouquet.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

section Values

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] {Λ : Lattice V E}
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- **The states invariant under the constant gauge transformations.** For the matter with the
bouquet of a tree without loops these are the states of the matter without total charge. -/
def globalInvariants (Λ : Lattice V E) :
    Submodule 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  sector ((system Λ matter).gauge.comp (Pi.constMonoidHom V G)) 1

variable {matter} in
theorem mem_globalInvariants_iff (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    χ ∈ globalInvariants matter Λ ↔
      ∀ g : G, ((system Λ matter).gauge fun _ ↦ g : Module.End 𝕜 _) χ = χ :=
  mem_sector_one_iff _ χ

end Values

section Removal

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation)

/-! ### The states invariant under the transformations trivial at the root -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
/-- A regular function of the loops is a regular function of the links. -/
theorem isRegular_value_loops (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    IsRegular D fun u : E → G ↦ value (T.loops u) χ := by
  classical exact
  IsRegular.pullback (fun f k ↦ HasLinkDeriv.isRegular fun e ↦
    hasLinkDeriv_loopHolonomy (T := T) e 0 f.val k) χ

/-- A state of the matter and of the bouquet as a function of the links, through the loops. -/
def pullbackLoops : ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) →ₗ[𝕜]
    ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  ofFunctions (LinearMap.pi fun u ↦ value (T.loops u)) fun χ ↦ isRegular_value_loops T χ

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
@[simp]
theorem value_pullbackLoops (u : E → G)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    value u (pullbackLoops T χ) = value (T.loops u) χ :=
  value_ofFunctions _ _ _ _

/-- **The map `W` from the matter and the bouquet to the gauge theory**: the value of `W χ` at the
configuration `u` is `χ(ℓ(u))`, rotated back by the parallel transports. -/
def embed : ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) →ₗ[𝕜]
    ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  (removal T hρ).symm.toLinearMap ∘ₗ pullbackLoops T

omit [DecidableEq E] in
@[simp]
theorem value_embed (u : E → G) (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    value u (embed T hρ χ) =
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (value (T.loops u) χ) :=
  (value_removal_symm T hρ u _).trans (congrArg _ (value_pullbackLoops T u χ))

omit [DecidableEq E] in
/-- `Θ` sends `W χ` to the function `χ ∘ ℓ` of the loops. -/
theorem removal_embed (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    removal T hρ (embed T hρ χ) = pullbackLoops T χ :=
  (removal T hρ).apply_symm_apply _

/-- The restriction of a state to the configurations that are `1` on the tree. -/
def restrict : ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) →ₗ[𝕜]
    ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :=
  ofFunctions (LinearMap.pi fun c ↦ value (T.extend c)) fun ψ ↦
    IsRegular.pullback (fun e f ↦ by
      by_cases he : e ∈ T.links
      · simpa only [T.extend_of_mem _ he] using IsRegular.const (f.val 1)
      · exact (IsRegular.apply (E := T.Cotree) ⟨e, he⟩ f).elim fun y hy ↦
          ⟨y, fun c ↦ (hy c).trans (congrArg f.val (T.extend_cotree c ⟨e, he⟩).symm)⟩) ψ

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
@[simp]
theorem value_restrict (c : T.Cotree → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value c (restrict T ψ) = value (T.extend c) ψ :=
  value_ofFunctions _ _ _ _

omit [DecidableEq E] in
@[simp]
theorem restrict_embed (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    restrict T (embed T hρ χ) = χ :=
  value_ext fun c ↦ by
    rw [value_restrict, value_embed, T.transport_extend, T.loops_extend, inv_one, map_one,
      Units.val_one, one_apply_eq_self]

omit [DecidableEq E] in
/-- **The map `W` is injective.** -/
theorem embed_injective : Function.Injective (embed T hρ) :=
  Function.LeftInverse.injective (restrict_embed T hρ)

/-- **A gauge transformation acts on the states `W χ` by its value at the root**, through the
constant gauge transformation of the matter and the bouquet. -/
theorem gauge_embed (h : V → G) (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    ((system Λ matter).gauge h : Module.End 𝕜 _) (embed T hρ χ) =
      embed T hρ (((system T.bouquet matter).gauge fun _ ↦ h T.root : Module.End 𝕜 _) χ) := by
  refine value_ext fun u ↦ ?_
  rw [value_gauge, value_embed, value_embed, value_gauge, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, T.loops_gauge]
  congr 3
  funext v
  simp only [Pi.mul_apply, Pi.inv_apply, T.transport_gauge]
  group

/-- An invariant state is determined by its values at the configurations that are `1` on the
tree. -/
theorem embed_restrict {ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)}
    (hψ : ∀ h : V → G, h T.root = 1 → ((system Λ matter).gauge h : Module.End 𝕜 _) ψ = ψ) :
    embed T hρ (restrict T ψ) = ψ := by
  refine value_ext fun u ↦ ?_
  have h1 := congrArg (value u) (hψ (T.transport u)⁻¹
    (by rw [Pi.inv_apply, T.transport_root, inv_one]))
  rwa [value_gauge, T.gauge_transport_inv, ← value_restrict, ← value_embed T hρ] at h1

/-- **The states of the theory without a Gauss law at the root**: a state is invariant under the
gauge transformations that are trivial at the root exactly when it is `W χ`, for a state `χ` of the
matter and of the bouquet. No condition on `χ` remains.
Source: arXiv:1805.05190, lines 227–236, the chain with a boundary field. -/
theorem forall_gauge_eq_iff (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    (∀ h : V → G, h T.root = 1 → ((system Λ matter).gauge h : Module.End 𝕜 _) ψ = ψ) ↔
      ∃ χ, embed T hρ χ = ψ := by
  refine ⟨fun h ↦ ⟨_, embed_restrict T hρ h⟩, ?_⟩
  rintro ⟨χ, rfl⟩ h hh
  rw [gauge_embed, hh, show (fun _ : V ↦ (1 : G)) = 1 from rfl, map_one, Units.val_one,
    one_apply_eq_self]

/-- The state `W χ` is gauge invariant exactly when `χ` is invariant under the constant
transformations. -/
theorem embed_mem_physical_iff (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    embed T hρ χ ∈ (system Λ matter).physical ↔ χ ∈ globalInvariants matter T.bouquet := by
  rw [GaugeSystem.mem_physical_iff, mem_globalInvariants_iff]
  refine ⟨fun h g ↦ embed_injective T hρ ?_, fun h g ↦ by rw [gauge_embed, h]⟩
  rw [← h fun _ ↦ g, gauge_embed]

/-- **The physical space is the space of the states of the matter and of the bouquet that are
invariant under the constant gauge transformations**: `χ` corresponds to `W χ`, and a
gauge-invariant state to its restriction to the configurations that are `1` on the tree.
Source: arXiv:1805.05190, lines 227–241, for the chain. -/
def physicalEquiv : (system Λ matter).physical ≃ₗ[𝕜] globalInvariants matter T.bouquet where
  toFun ψ := ⟨restrict T ψ.val, (embed_mem_physical_iff T hρ _).1 (by
    rw [embed_restrict T hρ fun g _ ↦ (GaugeSystem.mem_physical_iff _ _).1 ψ.property g]
    exact ψ.property)⟩
  map_add' ψ φ := Subtype.ext (map_add _ _ _)
  map_smul' c ψ := Subtype.ext (map_smul _ _ _)
  invFun χ := ⟨embed T hρ χ.val, (embed_mem_physical_iff T hρ _).2 χ.property⟩
  left_inv ψ := Subtype.ext (embed_restrict T hρ
    fun g _ ↦ (GaugeSystem.mem_physical_iff _ _).1 ψ.property g)
  right_inv χ := Subtype.ext (restrict_embed T hρ χ.val)

@[simp]
theorem coe_physicalEquiv_symm (χ : globalInvariants matter T.bouquet) :
    ((physicalEquiv T hρ).symm χ).val = embed T hρ χ.val :=
  rfl

/-! ### The reduced operators -/

/-- **The operator of the matter and of the bouquet** that an operator `H` of the gauge theory
becomes on the invariant states. -/
def reduced : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) →ₗ[𝕜]
    Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) where
  toFun H := restrict T ∘ₗ H ∘ₗ embed T hρ
  map_add' H H' := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c H := by rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

omit [DecidableEq E] in
/-- An operator `K` with `H W = W K` is the reduced operator of `H`. -/
theorem reduced_eq_of {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    {K : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D))}
    (h : ∀ χ, H (embed T hρ χ) = embed T hρ (K χ)) : reduced T hρ H = K :=
  LinearMap.ext fun χ ↦ (congrArg (restrict T) (h χ)).trans (restrict_embed T hρ _)

/-- **A gauge-invariant Hamiltonian acts on the matter and the bouquet alone**: an operator `H` that
commutes with the gauge transformations trivial at the root satisfies `H W = W H_red`.
Source: arXiv:1805.05190, `H` and `He`, lines 236–241, for the chain. -/
theorem apply_embed {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    (hH : ∀ h : V → G, h T.root = 1 → Commute ((system Λ matter).gauge h : Module.End 𝕜 _) H)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    H (embed T hρ χ) = embed T hρ (reduced T hρ H χ) :=
  (embed_restrict T hρ fun h hh ↦ by
    rw [← mul_apply_eq_comp, (hH h hh).eq, mul_apply_eq_comp,
      (forall_gauge_eq_iff T hρ _).2 ⟨χ, rfl⟩ h hh]).symm

/-- The reduced operator of a gauge-invariant operator commutes with the constant
transformations. -/
theorem commute_gauge_reduced {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    (hH : ∀ h : V → G, Commute ((system Λ matter).gauge h : Module.End 𝕜 _) H) (g : G) :
    Commute ((system T.bouquet matter).gauge fun _ ↦ g : Module.End 𝕜 _) (reduced T hρ H) := by
  refine LinearMap.ext fun χ ↦ embed_injective T hρ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← apply_embed T hρ fun h _ ↦ hH h]
  have h1 := gauge_embed T hρ (fun _ ↦ g) (reduced T hρ H χ)
  have h2 := gauge_embed T hρ (fun _ ↦ g) χ
  rw [← h1, ← h2, ← apply_embed T hρ fun h _ ↦ hH h, ← mul_apply_eq_comp, (hH _).eq,
    mul_apply_eq_comp]

/-- **An invariant operator of the matter is its own reduced operator.** -/
theorem matterEmb_embed {v : V} {K : Module.End 𝕜 (MM v)} (hK : K ∈ (matter v).invariants)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    (system Λ matter).matterEmb v K (embed T hρ χ) =
      embed T hρ ((system T.bouquet matter).matterEmb v K χ) := by
  refine value_ext fun u ↦ ?_
  have h1 := ((matterSystem matter).conj_gauge_matterEmb_of_mem_invariants (T.transport u)⁻¹ v hK)
  rw [value_embed]
  refine (value_rTensor u (siteEnd v K) _).trans (Eq.trans ?_
    (congrArg _ (value_rTensor (T.loops u) (siteEnd v K) χ).symm))
  rw [value_embed, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
  refine LinearMap.congr_fun ?_ _
  have h2 := congrArg (· * ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _)) h1
  simp only [conjAlgEquiv_apply, Units.inv_mul_cancel_right] at h2
  exact h2.symm

/-- **The reduced Wilson loop** is the Wilson loop of the path in the contracted lattice. -/
theorem wilsonLoop_embed {x : V} (p : Λ.Path x x)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    (system Λ matter).wilsonLoop p (embed T hρ χ) =
      embed T hρ ((system T.bouquet matter).wilsonLoop (T.collapse p) χ) := by
  refine value_ext fun u ↦ ?_
  rw [value_wilsonLoop, value_embed, value_embed, value_wilsonLoop, map_smul, T.holonomy_eq u p,
    map_mul, Matrix.trace_mul_comm, ← map_mul, mul_inv_cancel_left]

/-- **The reduced contraction** is the contraction along the path in the contracted lattice. -/
theorem contract_embed {x y : V} (p : Λ.Path x y) {c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hc : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ c =
      c ᵥ* liftMatrix _ (D (g x)))
    (hd : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ d =
      liftMatrix _ (D (g y)⁻¹) *ᵥ d)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    contract matter Λ c d p (embed T hρ χ) =
      embed T hρ (contract matter T.bouquet c d (T.collapse p) χ) := by
  refine value_ext fun u ↦ ?_
  have h1 := conj_gauge_dotProduct matter hc hd (T.transport u)⁻¹
    ((T.collapse p).holonomy (T.loops u))
  rw [value_contract, value_embed, value_embed, value_contract, T.holonomy_eq u p]
  simp only [Pi.inv_apply, inv_inv] at h1
  rw [← h1, ← mul_apply_eq_comp, ← mul_apply_eq_comp, conjAlgEquiv_apply,
    Units.inv_mul_cancel_right]

/-! ### A tree without further links -/

variable (matter) in
/-- **The states of the matter without total charge**: the states invariant under the constant gauge
transformations. -/
def matterInvariants : Submodule 𝕜 (⨂[𝕜] v, MM v) :=
  sector ((matterSystem matter).gauge.comp (Pi.constMonoidHom V G)) 1

omit [DecidableEq E] in
/-- On a tree `W` sends a state of the matter to `Θ⁻¹(m ⊗ 1)`. -/
theorem embed_constant (m : ⨂[𝕜] v, MM v) :
    embed T hρ (constant m) = (removal T hρ).symm (constant m) := by
  refine value_ext fun u ↦ ?_
  rw [value_embed, value_removal_symm, value_constant, value_constant]

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
/-- When every link belongs to the tree, a state of the matter and of the bouquet is a state of the
matter. -/
theorem eq_constant_of_tree (hT : ∀ e, e ∈ T.links)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    χ = constant (value (1 : T.Cotree → G) χ) :=
  value_ext fun c ↦ by
    have := T.isEmpty_cotree hT
    rw [value_constant, Subsingleton.elim c 1]

omit [DecidableEq E] in
/-- The state `Θ⁻¹(m ⊗ 1)` has the value `m` at the configuration `1`. -/
theorem value_one_removal_symm_constant (m : ⨂[𝕜] v, MM v) :
    value (1 : E → G) ((removal T hρ).symm (constant m)) = m := by
  have h : T.transport (1 : E → G) = 1 := funext fun v ↦ T.transport_eq_one (fun _ _ ↦ rfl) v
  rw [value_removal_symm, value_constant, h, inv_one, map_one, Units.val_one, one_apply_eq_self]

/-- **On a tree the invariant states of the theory without a Gauss law at the root are the states of
the matter**: a state is invariant under the gauge transformations trivial at the root exactly when
it is `Θ⁻¹(m ⊗ 1)`, for a state `m` of the matter. -/
theorem forall_gauge_eq_iff_of_tree (hT : ∀ e, e ∈ T.links)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    (∀ h : V → G, h T.root = 1 → ((system Λ matter).gauge h : Module.End 𝕜 _) ψ = ψ) ↔
      ∃ m, (removal T hρ).symm (constant m) = ψ := by
  rw [forall_gauge_eq_iff T hρ]
  refine ⟨fun ⟨χ, h⟩ ↦ ⟨value 1 χ, ?_⟩, fun ⟨m, h⟩ ↦ ⟨constant m, by rw [embed_constant, h]⟩⟩
  rw [← embed_constant, ← eq_constant_of_tree T hT, h]

/-- A gauge transformation acts on `Θ⁻¹(m ⊗ 1)` by the constant transformation of the matter with
its value at the root. -/
theorem gauge_removal_symm_constant (h : V → G) (m : ⨂[𝕜] v, MM v) :
    ((system Λ matter).gauge h : Module.End 𝕜 _) ((removal T hρ).symm (constant m)) =
      (removal T hρ).symm (constant
        (((matterSystem matter).gauge fun _ ↦ h T.root : Module.End 𝕜 _) m)) := by
  rw [← embed_constant, ← embed_constant, gauge_embed]
  refine congrArg _ (value_ext fun c ↦ ?_)
  rw [value_gauge, value_constant, value_constant]

/-- **The physical space on a tree is the space of the states of the matter without total charge**:
`m` corresponds to `Θ⁻¹(m ⊗ 1)`, and a gauge-invariant state to its value at the configuration `1`.
Source: arXiv:1805.05190, lines 227–241, for the chain. -/
def physicalEquivOfTree (hT : ∀ e, e ∈ T.links) :
    (system Λ matter).physical ≃ₗ[𝕜] matterInvariants matter where
  toFun ψ := ⟨value 1 ψ.val, (mem_sector_one_iff _ _).2 fun g ↦ by
    have h1 := (GaugeSystem.mem_physical_iff _ _).1 ψ.property fun _ ↦ g
    obtain ⟨m, hm⟩ := (forall_gauge_eq_iff_of_tree T hρ hT ψ.val).1
      fun h _ ↦ (GaugeSystem.mem_physical_iff _ _).1 ψ.property h
    rw [← hm, gauge_removal_symm_constant] at h1
    have h2 := congrArg (value 1) h1
    rw [value_one_removal_symm_constant, value_one_removal_symm_constant] at h2
    rw [← hm, value_one_removal_symm_constant]
    exact h2⟩
  map_add' ψ φ := Subtype.ext (map_add _ _ _)
  map_smul' c ψ := Subtype.ext (map_smul _ _ _)
  invFun m := ⟨(removal T hρ).symm (constant m.val), (GaugeSystem.mem_physical_iff _ _).2 fun h ↦ by
    rw [gauge_removal_symm_constant]
    exact congrArg (fun x ↦ (removal T hρ).symm (constant x))
      ((mem_sector_one_iff _ _).1 m.property (h T.root))⟩
  left_inv ψ := by
    obtain ⟨m, hm⟩ := (forall_gauge_eq_iff_of_tree T hρ hT ψ.val).1
      fun h _ ↦ (GaugeSystem.mem_physical_iff _ _).1 ψ.property h
    refine Subtype.ext ?_
    change (removal T hρ).symm (constant (value 1 ψ.val)) = ψ.val
    rw [← hm, value_one_removal_symm_constant]
  right_inv m := Subtype.ext (value_one_removal_symm_constant T hρ m.val)

@[simp]
theorem coe_physicalEquivOfTree_symm (hT : ∀ e, e ∈ T.links) (m : matterInvariants matter) :
    ((physicalEquivOfTree T hρ hT).symm m).val = (removal T hρ).symm (constant m.val) :=
  rfl

/-- **On a tree a gauge-invariant Hamiltonian acts on the matter alone**: for an operator `H` that
commutes with the gauge transformations trivial at the root there is a unique operator `K` of the
matter with `H Θ⁻¹(m ⊗ 1) = Θ⁻¹(K m ⊗ 1)`.
Source: arXiv:1805.05190, `H` and `He`, lines 236–241, for the chain. -/
theorem existsUnique_matter_operator (hT : ∀ e, e ∈ T.links)
    {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    (hH : ∀ h : V → G, h T.root = 1 → Commute ((system Λ matter).gauge h : Module.End 𝕜 _) H) :
    ∃! K : Module.End 𝕜 (⨂[𝕜] v, MM v), ∀ m,
      H ((removal T hρ).symm (constant m)) = (removal T hρ).symm (constant (K m)) := by
  refine ⟨value 1 ∘ₗ H ∘ₗ (removal T hρ).symm.toLinearMap ∘ₗ constant, fun m ↦ ?_,
    fun K hK ↦ LinearMap.ext fun m ↦ ?_⟩
  · obtain ⟨m', hm'⟩ := (forall_gauge_eq_iff_of_tree T hρ hT
      (H ((removal T hρ).symm (constant m)))).1 fun h hh ↦ by
        rw [← mul_apply_eq_comp, (hH h hh).eq, mul_apply_eq_comp,
          (forall_gauge_eq_iff_of_tree T hρ hT _).2 ⟨m, rfl⟩ h hh]
    change _ = (removal T hρ).symm (constant (value 1 (H ((removal T hρ).symm (constant m)))))
    rw [← hm', value_one_removal_symm_constant]
  · refine (value_one_removal_symm_constant T hρ (K m)).symm.trans ?_
    rw [← hK m]
    rfl

end Removal

section Fermions

variable {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation) (τ : ∀ v, Module.End 𝕜 (MM v))

/-- **The reduced fermionic hopping term** keeps the holonomy of the path in the contracted
lattice. -/
theorem fermionHopping_embed (hτ : ∀ v, τ v ∈ (matter v).invariants) {x y : V} (p : Λ.Path x y)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    (system Λ matter).fermionHopping τ p (embed T hρ χ) =
      embed T hρ (contract matter T.bouquet ((matterSystem matter).jwCreation τ x)
        ((matterSystem matter).jwAnnihilation τ y) (T.collapse p) χ) := by
  rw [fermionHopping_eq_contract]
  exact contract_embed T hρ p (fun g ↦ (matterSystem matter).conj_gauge_jwCreation hτ g x)
    (fun g ↦ (matterSystem matter).conj_gauge_jwAnnihilation hτ g y) χ

end Fermions

end YangMills

end LGT

end
