/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeReduction
import LGTLean.Realization.RepresentativeFunctionsCasimir

/-!
# The electric energy after the removal of the gauge field

On the states `W χ` of `LGTLean.Models.YangMills.GaugeReduction`, with `χ` a state of the matter and
of the bouquet of the links outside a spanning tree, the electric field of a link `e` is expressed
by the charges that the flux through `e` feeds. Let `flow_v(e)` be the number of times that the path
of the tree from the root to `v` follows `e`, counted with sign, and let `Q_v` be the charges of the
matter at `v`, of any representation. The charge of the link is

`J_e(Y) = Σ_v flow_v(e) Q_v(Y)
  + Σ_c [(flow_{src c}(e) + δ_{ec}) E^L_c(Y) + flow_{dst c}(e) E^R_c(Y)]`,

the sum over `c` running over the links outside the tree (`LGT.YangMills.linkCharge`). For a link of
the tree this is the total charge, with the flux that leaves and enters through the other links, of
the vertices beyond `e`; for a link outside the tree it is its own electric field. Then

* `E^L_{e,X} (W χ)` has the value `ρ(g(u))⁻¹ (J_e(Z(u)) χ)(ℓ(u))` at the configuration `u`, with
  `Z(u) = g_{src e} X g_{src e}⁻¹` (`LGT.YangMills.value_electric_embed`);
* `E_e² (W χ) = W (Σ_a J_e(T_a)² χ)` for the quadratic Casimir operator
  (`LGT.YangMills.casimir_embed`): the group elements disappear, because `Z` is constant along the
  derivative and the Casimir form is invariant.

On a tree only the charges of the matter remain, `E_e² ↦ Σ_a (Σ_v flow_v(e) Q_v(T_a))²`
(`LGT.YangMills.casimir_removal_symm_constant`).

No compactness and no particular group is needed, only normalized generators `T_a` of the Lie
algebra of the matrix group (`LGT.RepFunctions.IsColourBasis`).

Source: arXiv:1805.05190, `Ltransf` (lines 641–643), `H` and `He` (lines 231–243 and appendix
`app:Elim`), for `SU(N)` on the open chain.

## Main definitions

* `LGT.YangMills.linkCharge` — the charge `J_e`.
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
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation)
  {Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)}
  (hQ : ∀ v, IsCharge (matter v).representation (Q v))

/-- The part of the charge of the link `e` on the link `c` outside the tree:
`(flow_{src c}(e) + δ_{ec}) E^L(Y) + flow_{dst c}(e) E^R(Y)`. -/
def loopCharge (e : E) (c : T.Cotree) : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (Space D) :=
  (((T.path (Λ.src c.val)).flow e + if c.val = e then 1 else 0 : ℤ) : 𝕜) • leftGenₗ D +
    ((T.path (Λ.dst c.val)).flow e : 𝕜) • rightGenₗ D

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem loopCharge_apply (e : E) (c : T.Cotree) (Y : lieAlgebra D) :
    loopCharge T e c Y =
      (((T.path (Λ.src c.val)).flow e + if c.val = e then 1 else 0 : ℤ) : 𝕜) • leftGen D Y +
        ((T.path (Λ.dst c.val)).flow e : 𝕜) • rightGen D Y :=
  rfl

variable (matter Q) in
/-- **The charge of a link**: the charges of the matter and the electric fields of the loops that
are fed through `e`, counted with the sign of the flow. -/
def linkCharge (e : E) : lieAlgebra D →ₗ[𝕜]
    Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :=
  ∑ v, ((T.path v).flow e : 𝕜) • ((system T.bouquet matter).matterEmb v).toLinearMap ∘ₗ Q v +
    ∑ c, ((system T.bouquet matter).linkEmb c).toLinearMap ∘ₗ loopCharge T e c

theorem linkCharge_apply (e : E) (Y : lieAlgebra D) :
    linkCharge T matter Q e Y =
      ∑ v, ((T.path v).flow e : 𝕜) • (system T.bouquet matter).matterEmb v (Q v Y) +
        ∑ c, (system T.bouquet matter).linkEmb c (loopCharge T e c Y) := by
  simp only [linkCharge, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

omit [Fintype V] in
/-- The derivative of a function of the loops. -/
theorem hasLinkDeriv_value_loops (e : E) (X : lieAlgebra D)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    HasLinkDeriv e X (fun u : E → G ↦ value (T.loops u) χ) fun u ↦
      value (T.loops u) ((∑ c, (system T.bouquet matter).linkEmb c
        (loopCharge T e c (Ad D (T.transport u (Λ.src e)) X))) χ) := by
  refine (HasLinkDeriv.pullback (κ := T.loops) (A := fun c u ↦
    loopCharge T e c (Ad D (T.transport u (Λ.src e)) X)) (fun c f ↦
      (hasLinkDeriv_loopHolonomy (T := T) e X c.val f).congr (fun u ↦ rfl) fun u ↦ ?_) χ).congr
        (fun u ↦ rfl) fun u ↦ ?_
  · rw [loopCharge_apply, ← Int.cast_smul_eq_zsmul 𝕜, ← Int.cast_smul_eq_zsmul 𝕜]
    rfl
  · rw [LinearMap.sum_apply]
    rfl

include hQ in
/-- The derivative of the rotation of the matter by the parallel transports. -/
theorem hasOpDeriv_gauge_transport (e : E) (X : lieAlgebra D) :
    HasOpDeriv e X
      (fun u : E → G ↦ ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _)) fun u ↦
        -(∑ v, siteEnd v
          (((T.path v).flow e : 𝕜) • Q v (Ad D (T.transport u (Λ.src e)) X))) *
            ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _) := by
  refine (HasOpDeriv.piTensorMap (K := fun v u ↦ (matter v).representation (T.transport u v))
    (J := fun v u ↦ ((T.path v).flow e : 𝕜) • Q v (Ad D (T.transport u (Λ.src e)) X))
    fun v ↦ ((hQ v).hasOpDeriv (T := T) e X v).congr (fun _ ↦ rfl) fun u ↦ by
      rw [Int.cast_smul_eq_zsmul]).congr (fun u ↦ ?_) fun u ↦ ?_
  · rw [coe_gauge_matterSystem]
    rfl
  · rw [coe_gauge_matterSystem]
    rfl

include hQ in
/-- **The electric field on the states `W χ`**, as a derivative. -/
theorem hasLinkDeriv_value_embed (e : E) (X : lieAlgebra D)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    HasLinkDeriv e X (fun u : E → G ↦ value u (embed T hρ χ)) fun u ↦
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (value (T.loops u)
        (linkCharge T matter Q e (Ad D (T.transport u (Λ.src e)) X) χ)) := by
  obtain ⟨F', hF'⟩ := (IsRegular.of_value (embed T hρ χ)).exists_hasLinkDeriv e X
  refine hF'.congr (fun u ↦ rfl) fun u ↦ ?_
  have hK : ∀ u : E → G, ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _)
      (value u (embed T hρ χ)) = value (T.loops u) χ := fun u ↦ by
    rw [value_embed, ← mul_apply_eq_comp, map_inv, Units.mul_inv, one_apply_eq_self]
  have h1 := (((hasOpDeriv_gauge_transport T hQ e X).apply hF').congr hK fun _ ↦ rfl).unique
    (hasLinkDeriv_value_loops T (matter := matter) e X χ) u
  rw [mul_apply_eq_comp, hK] at h1
  have h2 : ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _) (F' u) =
      value (T.loops u) (linkCharge T matter Q e (Ad D (T.transport u (Λ.src e)) X) χ) := by
    have h3 : value (T.loops u) ((∑ v, ((T.path v).flow e : 𝕜) •
        (system T.bouquet matter).matterEmb v (Q v (Ad D (T.transport u (Λ.src e)) X))) χ) =
          (∑ v, siteEnd v (((T.path v).flow e : 𝕜) • Q v (Ad D (T.transport u (Λ.src e)) X)))
            (value (T.loops u) χ) := by
      rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [← map_smul, value_matterEmb]
    rw [linkCharge_apply, LinearMap.add_apply, map_add, ← h1, h3, LinearMap.neg_apply]
    abel
  rw [← h2, ← mul_apply_eq_comp, map_inv, Units.inv_mul, one_apply_eq_self]

include hQ in
/-- **The electric field on the states `W χ`**: at the configuration `u`,
`(E^L_{e,X} W χ)(u) = ρ(g(u))⁻¹ (J_e(g_{src e} X g_{src e}⁻¹) χ)(ℓ(u))`.
Source: arXiv:1805.05190, `Ltransf`, lines 641–643. -/
theorem value_electric_embed (e : E) (X : lieAlgebra D)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) (u : E → G) :
    value u ((system Λ matter).linkEmb e (leftGen D X) (embed T hρ χ)) =
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (value (T.loops u)
        (linkCharge T matter Q e (Ad D (T.transport u (Λ.src e)) X) χ)) :=
  (hasLinkDeriv_value_embed T hρ hQ e X χ).value_linkGen (fun _ ↦ rfl) u

section Casimir

variable [CharZero 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → lieAlgebra D}
  (ht : IsColourBasis t)

omit [Fintype ι] in
include hQ ht in
/-- The square of an electric field on the states `W χ`: the transported generator
`g_{src e} X g_{src e}⁻¹` is constant along the derivative. -/
theorem value_electric_sq_embed [Finite ι] (e : E) (X : lieAlgebra D)
    (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) (u : E → G) :
    value u ((system Λ matter).linkEmb e (leftGen D X * leftGen D X) (embed T hρ χ)) =
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (value (T.loops u)
        ((linkCharge T matter Q e (Ad D (T.transport u (Λ.src e)) X) *
          linkCharge T matter Q e (Ad D (T.transport u (Λ.src e)) X)) χ)) := by
  cases nonempty_fintype ι
  -- the coordinates of the transported generator
  let z : ι → (E → G) → 𝕜 := fun a u ↦
    2 * ((Ad D (T.transport u (Λ.src e)) X).val * (t a).val).trace
  have hz : ∀ a, HasLinkDeriv e X (z a) fun _ ↦ 0 := fun a ↦
    ((hasLinkDeriv_Ad_transport (T := T) e X).map
      ((2 : 𝕜) • Matrix.traceLinearMap n 𝕜 𝕜 ∘ₗ LinearMap.mulRight 𝕜 (t a).val)).congr
        (fun u ↦ rfl) fun u ↦ map_zero _
  have hsum : ∀ (u : E → G) (χ' : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)),
      linkCharge T matter Q e (Ad D (T.transport u (Λ.src e)) X) χ' =
        ∑ a, z a u • linkCharge T matter Q e (t a) χ' := fun u χ' ↦ by
    conv_lhs => rw [ht.eq_sum (Ad D (T.transport u (Λ.src e)) X)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have h1 : ∀ u, value u ((system Λ matter).linkEmb e (leftGen D X) (embed T hρ χ)) =
      ∑ a, z a u • value u (embed T hρ (linkCharge T matter Q e (t a) χ)) := fun u ↦ by
    rw [value_electric_embed T hρ hQ, hsum]
    simp only [map_sum, map_smul, value_embed]
  have h2 := HasLinkDeriv.sum Finset.univ fun a _ ↦ (hz a).bilin
    (hasLinkDeriv_value_embed T hρ hQ e X (linkCharge T matter Q e (t a) χ))
    (LinearMap.lsmul 𝕜 (⨂[𝕜] v, MM v))
  rw [map_mul, mul_apply_eq_comp]
  refine (h2.value_linkGen h1 u).trans ?_
  rw [mul_apply_eq_comp, hsum u χ]
  simp only [map_zero, LinearMap.zero_apply, add_zero, LinearMap.lsmul_apply, map_sum, map_smul]

include hQ ht in
/-- **The electric energy of a link on the states `W χ`**: `E_e² W χ = W (Σ_a J_e(T_a)² χ)`, for
every link of the lattice and any normalized generators `T_a`.
Source: arXiv:1805.05190, `H`, lines 231–237, for the open chain. -/
theorem casimir_embed (e : E) (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    (system Λ matter).linkEmb e (casimir t) (embed T hρ χ) =
      embed T hρ ((∑ a, linkCharge T matter Q e (t a) * linkCharge T matter Q e (t a)) χ) := by
  refine value_ext fun u ↦ ?_
  have h1 := ht.sum_bilin_eq
    (M := Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)))
    (ht.Ad (T.transport u (Λ.src e)))
    ((LinearMap.mul 𝕜 (Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)))).compl₁₂
      (linkCharge T matter Q e) (linkCharge T matter Q e))
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at h1
  rw [value_embed, ← h1]
  simp only [casimir, map_sum, LinearMap.sum_apply, value_electric_sq_embed T hρ hQ ht]

omit [CharZero 𝕜] in
/-- When every link belongs to the tree, the charge of a link is that of the matter beyond it. -/
theorem linkCharge_constant (hT : ∀ e, e ∈ T.links) (e : E) (Y : lieAlgebra D)
    (m : ⨂[𝕜] v, MM v) :
    linkCharge T matter Q e Y (constant m) =
      constant ((∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v Y)) m) := by
  have := T.isEmpty_cotree hT
  refine value_ext fun u ↦ ?_
  rw [linkCharge_apply, Finset.univ_eq_empty (α := T.Cotree), Finset.sum_empty, add_zero,
    value_constant]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, value_matterEmb,
    value_constant]

include hQ ht in
/-- **The electric energy of a link on a tree**: on the states `Θ⁻¹(m ⊗ 1)` it is the quadratic
Casimir operator of the total charge of the vertices beyond the link,
`E_e² ↦ Σ_a (Σ_v flow_v(e) Q_v(T_a))²`. Source: arXiv:1805.05190, `H`, lines 231–237, for the
open chain. -/
theorem casimir_removal_symm_constant (hT : ∀ e, e ∈ T.links) (e : E) (m : ⨂[𝕜] v, MM v) :
    (system Λ matter).linkEmb e (casimir t) ((removal T hρ).symm (constant m)) =
      (removal T hρ).symm (constant ((∑ a, (∑ v, ((T.path v).flow e : 𝕜) •
        siteEnd v (Q v (t a))) * ∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))) m)) := by
  rw [← embed_constant, casimir_embed T hρ hQ ht, ← embed_constant]
  refine congrArg _ ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, linkCharge_constant T hT,
      linkCharge_constant T hT]

end Casimir

/-! ### The total charge -/

include hQ in
/-- **The states without total charge**: on a state of the matter that is invariant under the
constant gauge transformations, the total charge `Σ_v Q_v(Y)` vanishes. -/
theorem sum_charge_apply_eq_zero {m : ⨂[𝕜] v, MM v}
    (hm : m ∈ matterInvariants matter) (Y : lieAlgebra D) :
    (∑ v, siteEnd v (Q v Y)) m = 0 := by
  have h1 : ∀ v, HasOpDeriv () Y (fun u : Unit → G ↦ (matter v).representation (u ()))
      fun u ↦ -(Q v Y) * (matter v).representation (u ()) := fun v x ↦ by
    obtain ⟨y, hy, hy'⟩ := hQ v x
    refine (hasLinkDeriv_siteValue () Y y).congr (fun u ↦ hy _) fun u ↦ ?_
    rw [hy']
    rfl
  have h2 := (HasOpDeriv.piTensorMap (K := fun v u ↦ (matter v).representation (u ()))
    (J := fun v _ ↦ Q v Y) h1) m
  have h3 : ∀ u : Unit → G,
      PiTensorProduct.map (fun v ↦ (matter v).representation (u ())) m = m := fun u ↦ by
    have h4 := (mem_sector_one_iff _ _).1 hm (u ())
    rwa [MonoidHom.comp_apply, coe_gauge_matterSystem] at h4
  have h5 := (h2.congr h3 fun _ ↦ rfl).unique (HasLinkDeriv.const () Y m) 1
  rw [mul_apply_eq_comp, h3, LinearMap.neg_apply, neg_eq_zero] at h5
  exact h5

end YangMills

end LGT

end
