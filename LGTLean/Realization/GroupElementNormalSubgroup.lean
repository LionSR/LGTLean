/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterMap
import LGTLean.Realization.GroupElementGauging

/-!
# Gauging a normal subgroup and the residual symmetry

Let a finite group `G` act on the matter at every vertex of a finite lattice, with the global
symmetry `U(g) = ⊗_v u_v(g)`, and let `N` be a normal subgroup of `G`. Gauging only `N` puts the
group-element link `ℂ[N]` on every link and restricts the gauge action of the matter to `N`
(`LGT.Matter.comap`); the gauging map is `𝒢_N ψ = P_N (ψ ⊗ ⊗_e |1⟩_e)`, the gauging map
`LGT.GroupElement.gaugingMap` of the restricted matter. Garre-Rubio and Kull define the operators

`Û_g = ⊗_v u_v(g) ⊗ ⊗_e (|n⟩ ↦ |g n g⁻¹⟩)`,

the global symmetry on the matter together with the conjugation by `g` on every link, which maps
`ℂ[N]` to itself because `N` is normal, and show that they leave a symmetry of the quotient
`G/N` on the gauged states. This file proves:

* `Û_g Û_h = Û_{gh}` (`eq:Uhatgrouprop`), since `Û` is a representation of `G`;
* `Û_g 𝒢_N = 𝒢_N U_g` (`eq:UhatGNprop`), on every finite lattice;
* `Û_g ∏_v û^{[v]}_{n_v} 𝒢_N = 𝒢_N U_{g'}` for every `g'` in the coset `g N` and every gauge
  transformation `n : V → N`: on the gauged states, `Û_g` depends only on the coset of `g`.

The proof of `eq:UhatGNprop` is the source's argument in the explicit form of the gauging map
(`LGT.GroupElement.gaugingMap_eq_sum`): `U_g` moves the matter part of the gauge transformation
`k : V → N` to that of `g k g⁻¹`, the conjugation moves the link configuration `k(src e) k(dst e)⁻¹`
to that of `g k g⁻¹`, and `k ↦ g k g⁻¹` permutes the gauge transformations.

**On-site symmetry.** The source proves `eq:Uhatgrouprop` and
`eq:UhatGNprop` (lines 1015–1083, proofs in the appendix at lines 1919–2094) for a non-anomalous
symmetry by matrix product operators, which is
`LGTLean.States.MPOGauging.ResidualSymmetry`; this file treats an on-site symmetry
`U(g) = ⊗_v u_v(g)`, the case stated without proof in the background section (lines 397–407) and
reached by the source's reduction to on-site symmetries (lines 1085–1116, the matrix product
operator tensor `u_g ⊗ |g⟩⟨g|` of bond dimension one per group element and `|v⟩ = |e⟩`). The
lattice is any finite lattice, not only the chain. Recorded in
`docs/paper-gaps/gk22_onsite_scope.tex`.

## Conventions

The library transforms a link by the left translation at its source and the right translation at
its target (`docs/plan.md`, section 2.4). On `ℂ[N]` the conjugation `|n⟩ ↦ |g n g⁻¹⟩` is the left
translation by `g` composed with the right translation by `g`, the source's `R_g L_g` (line 397);
for `g ∉ N` the two translations do not map `ℂ[N]` to itself, only their product does.

Source: Garre-Rubio and Kull, arXiv:2209.07355v2: the on-site statement, lines 397–407; the
operators `Û_g` (`eq:defUhat`) and the relations `eq:Uhatgrouprop` and `eq:UhatGNprop`,
lines 1015–1083.

## Main definitions

* `LGT.GroupElement.conjNormalRep` — the conjugation `|n⟩ ↦ |g n g⁻¹⟩` on `ℂ[N]`.
* `LGT.GroupElement.linkConj` — the conjugation on every link.
* `LGT.GroupElement.residualAction` — the operators `Û_g`.

## Main results

* `LGT.GroupElement.residualAction_mul` — `Û_g Û_h = Û_{gh}` (`eq:Uhatgrouprop`).
* `LGT.GroupElement.residualAction_gaugingMap` — `Û_g 𝒢_N = 𝒢_N U_g` (`eq:UhatGNprop`).
* `LGT.GroupElement.gaugingMap_globalAction_of_mem` — `𝒢_N U_n = 𝒢_N` for `n ∈ N`.
* `LGT.GroupElement.residualAction_gauge_gaugingMap` — `Û_g ∏_v û^{[v]}_{n_v} 𝒢_N = 𝒢_N U_{g'}`
  for `g' ∈ g N`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

variable (𝕜) in
/-- **The conjugation on the link space of a normal subgroup**, `|n⟩ ↦ |g n g⁻¹⟩` on `ℂ[N]`, a
representation of the whole group `G`. Source: arXiv:2209.07355v2, line 397 (`R_g L_g`, the
automorphism `n ↦ g n g⁻¹` of `N`). -/
def conjNormalRep : Representation 𝕜 G (N →₀ 𝕜) where
  toFun g := shiftEnd 𝕜 (MulAut.conjNormal g)
  map_one' := by
    rw [map_one, MulAut.coe_one]
    exact shiftEnd_id
  map_mul' g h := by
    rw [map_mul, MulAut.coe_mul, ← shiftEnd_mul]

theorem conjNormalRep_single (g : G) (x : N) (c : 𝕜) :
    conjNormalRep 𝕜 N g (Finsupp.single x c) = Finsupp.single (MulAut.conjNormal g x) c :=
  shiftEnd_single _ _ _

variable {E : Type*}

variable (𝕜 E) in
/-- The conjugation `|n⟩ ↦ |g n g⁻¹⟩` on every link. -/
def linkConj : Representation 𝕜 G (⨂[𝕜] _ : E, (N →₀ 𝕜)) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi fun _ : E ↦ conjNormalRep 𝕜 N)

/-- The conjugation on every link moves a link configuration `c` to `g c g⁻¹`. -/
theorem linkConj_basisVec (g : G) (c : E → N) :
    linkConj 𝕜 N E g (basisVec 𝕜 c) = basisVec 𝕜 fun e ↦ MulAut.conjNormal g (c e) := by
  change PiTensorProduct.map (fun _ ↦ conjNormalRep 𝕜 N g) (basisVec 𝕜 c) = _
  rw [basisVec, PiTensorProduct.map_tprod]
  simp only [conjNormalRep_single]
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V : Type*}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

variable (E) in
/-- **The residual symmetry** `Û_g = ⊗_v u_v(g) ⊗ ⊗_e (|n⟩ ↦ |g n g⁻¹⟩)` on the matter and the
links of the theory in which `N` is gauged. Source: arXiv:2209.07355v2, line 397 and
`eq:defUhat`, lines 1036–1071. -/
def residualAction :
    Representation 𝕜 G ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (N →₀ 𝕜))) :=
  (globalAction matter).tprod (linkConj 𝕜 N E)

theorem residualAction_tmul (g : G) (φ : ⨂[𝕜] v, MM v) (χ : ⨂[𝕜] _ : E, (N →₀ 𝕜)) :
    residualAction N E matter g (φ ⊗ₜ χ) = globalAction matter g φ ⊗ₜ linkConj 𝕜 N E g χ :=
  rfl

/-- **The residual symmetry is a representation**, `Û_g Û_h = Û_{gh}`.
Source: arXiv:2209.07355v2, `eq:Uhatgrouprop`, lines 1073–1075. -/
theorem residualAction_mul (g h : G) :
    residualAction N E matter g * residualAction N E matter h =
      residualAction N E matter (g * h) :=
  (map_mul _ g h).symm

omit [N.Normal] in
/-- The matter part of a gauge transformation of the restricted matter is that of the inclusion. -/
theorem matterGauge_comap (k : V → N) :
    matterGauge (fun v ↦ Matter.comap (Subgroup.subtype N) (matter v)) k =
      matterGauge matter fun v ↦ (k v : G) :=
  rfl

omit [N.Normal] in
/-- The global symmetry of the restricted matter is that of the inclusion. -/
theorem globalAction_comap (x : N) :
    globalAction (fun v ↦ Matter.comap (Subgroup.subtype N) (matter v)) x =
      globalAction matter (x : G) :=
  rfl

/-- The global symmetry moves the matter part of a gauge transformation `k` to that of
`g k g⁻¹`. -/
theorem globalAction_mul_matterGauge (g : G) (k : V → G) :
    globalAction matter g * matterGauge matter k =
      matterGauge matter (fun v ↦ g * k v * g⁻¹) * globalAction matter g := by
  rw [globalAction_apply, ← map_mul, ← map_mul]
  congr 1
  funext v
  simp

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E) [Fintype N]
  [Invertible (Fintype.card N : 𝕜)]

/-- The gauging map `𝒢_N` of the normal subgroup `N`. -/
local notation "𝒢_N" => gaugingMap (fun v ↦ Matter.comap (Subgroup.subtype N) (matter v)) Λ

/-- **The residual symmetry intertwines the partial gauging map with the global symmetry**,
`Û_g 𝒢_N = 𝒢_N U_g`, on every finite lattice.
Source: arXiv:2209.07355v2, lines 397–401 and `eq:UhatGNprop`, lines 1077–1079 (proof at
lines 1919–2094), with the **Scope restriction (on-site symmetry)** of the module docstring. -/
theorem residualAction_gaugingMap (g : G) (φ : ⨂[𝕜] v, MM v) :
    residualAction N E matter g (𝒢_N φ) = 𝒢_N (globalAction matter g φ) := by
  rw [gaugingMap_eq_sum, gaugingMap_eq_sum, map_smul, map_sum]
  congr 1
  simp only [residualAction_tmul, linkConj_basisVec, matterGauge_comap, ← Module.End.mul_apply,
    globalAction_mul_matterGauge]
  let c : (V → N) ≃ (V → N) := Equiv.piCongrRight fun _ ↦ (MulAut.conjNormal g).toEquiv
  refine Fintype.sum_equiv c _ _ fun k ↦ ?_
  have hk : (fun v ↦ ((c k v : N) : G)) = fun v ↦ g * k v * g⁻¹ := by
    funext v
    exact MulAut.conjNormal_apply g (k v)
  have hl : (fun e ↦ MulAut.conjNormal g (gaugeAct (Λ := Λ) k 1 e)) =
      gaugeAct (Λ := Λ) (c k) 1 := by
    funext e
    simp [gaugeAct, c]
  rw [hk, hl]

/-- **The residual symmetry intertwines the partial gauging map with the global symmetry**, as
an equation of linear maps. Source: arXiv:2209.07355v2, `eq:UhatGNprop`, lines 1077–1079. -/
theorem residualAction_comp_gaugingMap (g : G) :
    residualAction N E matter g ∘ₗ 𝒢_N = 𝒢_N ∘ₗ globalAction matter g :=
  LinearMap.ext (residualAction_gaugingMap N matter Λ g)

omit [N.Normal] in
/-- **The partial gauging map absorbs the symmetry of the gauged subgroup**, `𝒢_N U_n = 𝒢_N`
for `n ∈ N`. Source: arXiv:2209.07355v2, line 1080 (`𝒢_N = 𝒢_N U_n`). -/
theorem gaugingMap_globalAction_of_mem {x : G} (hx : x ∈ N) (φ : ⨂[𝕜] v, MM v) :
    𝒢_N (globalAction matter x φ) = 𝒢_N φ :=
  gaugingMap_globalAction (fun v ↦ Matter.comap (Subgroup.subtype N) (matter v)) Λ ⟨x, hx⟩ φ

/-- **The partial gauging map sees only the coset of the global symmetry**: if `g⁻¹ g' ∈ N`
then `𝒢_N U_{g'} = 𝒢_N U_g`. Source: arXiv:2209.07355v2, lines 1080–1083. -/
theorem gaugingMap_globalAction_eq_of_mem {g g' : G} (hg : g⁻¹ * g' ∈ N) (φ : ⨂[𝕜] v, MM v) :
    𝒢_N (globalAction matter g' φ) = 𝒢_N (globalAction matter g φ) := by
  have hm : g' * g⁻¹ ∈ N := by
    simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hg g
  rw [← inv_mul_cancel_right g' g, map_mul, Module.End.mul_apply,
    gaugingMap_globalAction_of_mem N matter Λ hm]

/-- The gauge system with the links `ℂ[N]` and the restricted matter. -/
local notation "𝒮_N" => GaugeSystem.tensor (ML := fun _ : E ↦ N →₀ 𝕜) Λ
  (fun _ ↦ gaugeLink (D.comp (Subgroup.subtype N)))
  (fun v ↦ Matter.comap (Subgroup.subtype N) (matter v))

/-- **The residual symmetry of the partially gauged state is a symmetry of the quotient**
`G/N`: for every gauge transformation `n : V → N`, the product `∏_v û^{[v]}_{n_v}` of the local
gauge transformations, and every `g'` in the coset `g N`,
`Û_g ∏_v û^{[v]}_{n_v} 𝒢_N = 𝒢_N U_{g'}`. Source: arXiv:2209.07355v2, lines 1080–1083, the
display after `eq:UhatGNprop`, and its on-site form `eq:remLocSymmOnsite`, lines 402–407. -/
theorem residualAction_gauge_gaugingMap {g g' : G} (hg : g⁻¹ * g' ∈ N) (k : V → N)
    (φ : ⨂[𝕜] v, MM v) :
    residualAction N E matter g (((𝒮_N).gauge k).val (𝒢_N φ)) =
      𝒢_N (globalAction matter g' φ) := by
  have hφ := ((𝒮_N).mem_physical_iff _).mp
    (gaugingMap_mem_physical (fun v ↦ Matter.comap (Subgroup.subtype N) (matter v)) Λ φ) k
  rw [hφ, residualAction_gaugingMap, gaugingMap_globalAction_eq_of_mem N matter Λ hg]

/-- **The residual symmetry on the partially gauged states depends only on the coset**: if
`g⁻¹ g' ∈ N` then `Û_{g'} 𝒢_N = Û_g 𝒢_N`. Source: arXiv:2209.07355v2, lines 1080–1083. -/
theorem residualAction_gaugingMap_eq_of_mem {g g' : G} (hg : g⁻¹ * g' ∈ N)
    (φ : ⨂[𝕜] v, MM v) :
    residualAction N E matter g' (𝒢_N φ) = residualAction N E matter g (𝒢_N φ) := by
  rw [residualAction_gaugingMap, residualAction_gaugingMap,
    gaugingMap_globalAction_eq_of_mem N matter Λ hg]

end GroupElement

end LGT

end
