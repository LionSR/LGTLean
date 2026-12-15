/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauging
import LGTLean.Rep.GaugeTwirl

/-!
# Gauging operators with group-element links

Let `G` be a finite group whose order is invertible in the scalars, with the group-element link
`ℂ[G]` on every link of a finite lattice and matter spaces `M_v` with gauge actions `u_v` at the
vertices, as for the gauging map `LGT.GroupElement.gaugingMap`. For a finite set `Γ` of vertices,
the **gauged operator** of a matter operator `O` is

`𝒢_Γ[O] = 𝒫_Γ[O ⊗ ⊗_{e ∈ Γ} |1⟩⟨1|_e]`,

with `𝒫_Γ` the twirl over the gauge transformations supported in `Γ`
(`LGT.GaugeSystem.gaugeTwirl`) and `e ∈ Γ` the links with both ends in `Γ`. This file proves:

* the action on `ψ ⊗ ⊗_e |1⟩_e`: an average over the transformations `k : Γ → G` that agree at
  the two ends of every link of `Γ`; for `Γ` connected through its own links, the conjugation
  average `|G|^{-|Γ|} Σ_g U_Γ(g) O U_Γ(g)⁻¹` of `O` under `U_Γ(g) = ⊗_{v ∈ Γ} u_v(g)`;
* the intertwining `G O = |G|^{|Γ|-1} 𝒢_Γ[O] G` for an operator `O` of the matter of `Γ`
  symmetric under `U_Γ`;
* the inverse on symmetric operators: projecting the links onto `|1⟩` gives back
  `|G|^{1-|Γ|} O`, so `𝒢_Γ` is injective on the operators symmetric under `U_Γ`.

## Normalization and connectedness

With the orthonormal basis `{|g⟩}` and the normalized counting measure, the source's identities
`𝒢_Γ[O] ⊗|1⟩ = ⊗|1⟩ ⊗ ∫dg U_Γ(g) O U_Γ(g)†`, `G O = 𝒢_Γ[O] G` and
`tr_g[𝒢_Γ[O] ⊗|1⟩⟨1|] = O` all hold up to the factor `|G|^{|Γ|-1}`, and only for a region `Γ`
connected through its own links: on a disconnected region the average is over one group element
for every component. This is the **Local fix (normalization and connectedness)** of
`docs/paper-gaps/hvscv15_gauging_normalization.tex`, carried by the theorems of this file that
take the connectedness hypothesis `hs`.

The partial trace of the source, `tr_g[X (1 ⊗ ⊗_{e ∈ Γ} |1⟩⟨1|_e)]`, is the compression
`J† X J` of `X` along `J ψ = ψ ⊗ ⊗_e |1⟩_e` when `X` acts as the identity on the links outside
`Γ` (as `𝒢_Γ[O]` does), since `1 ⊗ |1⟩⟨1| = J J†`. The library's tensor products carry no trace,
so the inverse is stated for `J† X J` (`LGT.GroupElement.ungauge`).

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2, lines 118–137:
the twirl and the gauged operator (lines 119–127), its action on `⊗_e |1⟩_e` (lines 128–131),
`G O ψ = 𝒢_Γ[O] G ψ` for symmetric `O` (line 133), and the partial-trace inverse
(lines 133–137). Orientation as in `LGT.GroupElement.gaugingMap_eq_sum`.

**Scope restriction (finite gauge group):** the source allows a finite or compact group; only
finite groups are treated. Recorded in `docs/paper-gaps/hvscv15_gauging_normalization.tex`.

## Main definitions

* `LGT.GroupElement.internalLinks` — the links with both ends in `Γ`.
* `LGT.GroupElement.vacuumProj` — `⊗_{e ∈ t} |1⟩⟨1|_e`, the identity on the other links.
* `LGT.GroupElement.regionAction` — `U_Γ(g) = ⊗_{v ∈ Γ} u_v(g)`.
* `LGT.GroupElement.operatorGauging` — the gauged operator `𝒢_Γ[O]`.

## Main results

* `LGT.GroupElement.operatorGauging_tmul_vacuum` — the action of `𝒢_Γ[O]` on
  `ψ ⊗ ⊗_e |1⟩_e`, on every region.
* `LGT.GroupElement.operatorGauging_tmul_vacuum_of_connected`,
  `LGT.GroupElement.operatorGauging_tmul_vacuum_of_commute` — the conjugation average, and `O`
  itself for symmetric `O`, on a connected region.
* `LGT.GroupElement.commute_gauge_operatorGauging` — `𝒢_Γ[O]` is gauge invariant.
* `LGT.GroupElement.gaugingMap_apply_eq_operatorGauging` — `G O = |G|^{|Γ|-1} 𝒢_Γ[O] G`.
* `LGT.GroupElement.ungauge_operatorGauging_tmul_vacuum`,
  `LGT.GroupElement.injOn_operatorGauging` — the inverse on symmetric operators.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- **The action of the gauge group on the matter of a region**,
`U_Γ(g) = ⊗_{v ∈ Γ} u_v(g)`, the identity on the other vertices.
Source: arXiv:1407.1025v2, line 131. -/
def regionAction (s : Finset V) : Representation 𝕜 G (⨂[𝕜] v, MM v) :=
  (matterGauge matter).comp ((GaugeSystem.extendGauge G s).comp (Pi.constMonoidHom s G))

theorem regionAction_apply (s : Finset V) (g : G) :
    regionAction matter s g = matterGauge matter (GaugeSystem.extendGauge G s fun _ ↦ g) :=
  rfl

/-- Over all the vertices the action of the region is the global symmetry. -/
theorem regionAction_univ [Fintype V] : regionAction matter Finset.univ = globalAction matter := by
  refine MonoidHom.ext fun g ↦ ?_
  rw [regionAction_apply, globalAction_apply]
  congr 1
  funext v
  exact GaugeSystem.extendGauge_apply_of_mem _ (Finset.mem_univ v)

variable [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The links with both ends in `s`. -/
def internalLinks [Fintype E] (s : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ Λ.src e ∈ s ∧ Λ.dst e ∈ s

omit [DecidableEq E] in
theorem mem_internalLinks [Fintype E] {s : Finset V} {e : E} :
    e ∈ internalLinks Λ s ↔ Λ.src e ∈ s ∧ Λ.dst e ∈ s := by
  simp [internalLinks]

variable (𝕜) [DecidableEq G] in
/-- `⊗_{e ∈ t} |1⟩⟨1|_e`: the projection of the links of `t` onto `|1⟩`, the identity on the
other links. -/
def vacuumProj (t : Finset E) : Module.End 𝕜 (⨂[𝕜] _ : E, (G →₀ 𝕜)) :=
  PiTensorProduct.map fun e ↦
    if e ∈ t then diagEnd (Pi.single (1 : G) (1 : 𝕜)) else LinearMap.id

omit [DecidableEq V] in
theorem vacuumProj_basisVec [DecidableEq G] (t : Finset E) (l : E → G) :
    vacuumProj 𝕜 t (basisVec 𝕜 l) = if ∀ e ∈ t, l e = 1 then basisVec 𝕜 l else 0 := by
  rw [vacuumProj, basisVec, PiTensorProduct.map_tprod]
  split_ifs with h
  · congr 1
    funext e
    by_cases he : e ∈ t
    · simp [he, h e he]
    · simp [he]
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    refine MultilinearMap.map_coord_zero _ e ?_
    simp [he, hne]

variable [Fintype V] [Fintype E]

/-- The gauge system with group-element links and the matter `matter`. -/
local notation "𝒮" => GaugeSystem.tensor (ML := fun _ : E ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D)
  matter

/-- A gauge transformation acting on `φ ⊗ |l⟩` for a configuration `l` of group elements. -/
theorem gauge_tmul_basisVec (k : V → G) (φ : ⨂[𝕜] v, MM v) (l : E → G) :
    ((𝒮).gauge k).val (φ ⊗ₜ basisVec 𝕜 l) =
      matterGauge matter k φ ⊗ₜ basisVec 𝕜 (gaugeAct (Λ := Λ) k l) := by
  rw [basisVec, gauge_tmul_tprod, basisVec]
  congr 2
  funext e
  rw [leftRight_single]
  rfl

/-- A matter operator commuting with the transformations that are the identity on `s`, tensored
with the projection of the links of `s` onto `|1⟩`, commutes with those transformations. -/
theorem commute_gauge_map_vacuumProj [DecidableEq G] {s : Finset V}
    {O : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (matterGauge matter k) O) {k : V → G}
    (hk : ∀ v ∈ s, k v = 1) :
    Commute ((𝒮).gauge k : Module.End 𝕜 _)
      (TensorProduct.map O (vacuumProj 𝕜 (G := G) (internalLinks Λ s))) := by
  change _ * _ = _ * _
  refine TensorProduct.ext' fun φ χ ↦ ?_
  induction χ using PiTensorProduct.induction_on with
  | smul_tprod r l =>
    simp only [TensorProduct.tmul_smul, map_smul, Module.End.mul_apply, TensorProduct.map_tmul,
      vacuumProj, PiTensorProduct.map_tprod, gauge_tmul_tprod]
    congr 2
    · exact congrArg (· φ) (hO k hk).eq
    · congr 1
      funext e
      by_cases he : e ∈ internalLinks Λ s
      · obtain ⟨hsrc, hdst⟩ := (mem_internalLinks Λ).mp he
        rw [hk _ hsrc, hk _ hdst]
        simp
      · simp [he]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

variable [Fintype G] [Invertible (Fintype.card G : 𝕜)] [DecidableEq G]

/-- **The gauged operator** `𝒢_s[O] = 𝒫_s[O ⊗ ⊗_{e ∈ s} |1⟩⟨1|_e]` of a matter operator `O`, with
`𝒫_s` the twirl over the gauge transformations supported in `s` and `e ∈ s` the links with both
ends in `s`. Source: arXiv:1407.1025v2, line 127. -/
def operatorGauging (s : Finset V) (O : Module.End 𝕜 (⨂[𝕜] v, MM v)) :
    Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :=
  (𝒮).gaugeTwirl s (TensorProduct.map O (vacuumProj 𝕜 (G := G) (internalLinks Λ s)))

/-- **The gauged operator is gauge invariant**, for a matter operator commuting with the
transformations that are the identity on `s` (an operator of the matter of `s`).
Source: arXiv:1407.1025v2, lines 125 and 131. -/
theorem commute_gauge_operatorGauging {s : Finset V} {O : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (matterGauge matter k) O) (k : V → G) :
    Commute ((𝒮).gauge k : Module.End 𝕜 _) (operatorGauging matter Λ s O) :=
  (𝒮).commute_gauge_gaugeTwirl (fun _ hk ↦ commute_gauge_map_vacuumProj matter Λ hO hk) k

/-- **The gauged operator on `φ ⊗ ⊗_e |1⟩_e`**, on every region: the average over the
transformations `k` supported in `s` that agree at the two ends of every link of `s` of the
conjugates `u(k) O u(k)⁻¹`. Source: arXiv:1407.1025v2, lines 128–131. -/
theorem operatorGauging_tmul_vacuum (s : Finset V) (O : Module.End 𝕜 (⨂[𝕜] v, MM v))
    (φ : ⨂[𝕜] v, MM v) :
    operatorGauging matter Λ s O (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) =
      ⅟(Fintype.card G : 𝕜) ^ s.card • ∑ k : s → G,
        if ∀ e ∈ internalLinks Λ s, GaugeSystem.extendGauge G s k (Λ.src e) =
            GaugeSystem.extendGauge G s k (Λ.dst e) then
          matterGauge matter (GaugeSystem.extendGauge G s k)
              (O (matterGauge matter (GaugeSystem.extendGauge G s k)⁻¹ φ)) ⊗ₜ
            basisVec 𝕜 (1 : E → G)
        else 0 := by
  rw [operatorGauging, GaugeSystem.gaugeTwirl_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set K := GaugeSystem.extendGauge G s k
  rw [conjAlgEquiv_apply, Module.End.mul_apply, Module.End.mul_apply, ← map_inv,
    gauge_tmul_vacuum, TensorProduct.map_tmul, vacuumProj_basisVec]
  have hiff : (∀ e ∈ internalLinks Λ s, gaugeAct (Λ := Λ) K⁻¹ 1 e = 1) ↔
      ∀ e ∈ internalLinks Λ s, K (Λ.src e) = K (Λ.dst e) := by
    refine forall₂_congr fun e _ ↦ ?_
    simp [gaugeAct, inv_mul_eq_one]
  split_ifs with h1 h2 h2
  · rw [gauge_tmul_basisVec, gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [TensorProduct.tmul_zero, map_zero]

omit [Group G] [Fintype V] [Fintype G] [Invertible (Fintype.card G : 𝕜)] [DecidableEq G] in
/-- A gauge transformation agreeing at the two ends of every link of `s` takes one value along
every path through the links of `s`. -/
theorem eq_of_path_of_internal {s : Finset V} {K : V → G}
    (hK : ∀ e ∈ internalLinks Λ s, K (Λ.src e) = K (Λ.dst e)) :
    ∀ {x y : V} (p : Λ.Path x y), (∀ e ∈ p.links, Λ.src e ∈ s ∧ Λ.dst e ∈ s) → K x = K y
  | _, _, .nil _, _ => rfl
  | _, _, .forward e p, hp => by
    have he := hp e (Finset.mem_insert_self _ _)
    rw [hK e ((mem_internalLinks Λ).mpr he),
      eq_of_path_of_internal hK p fun e' he' ↦ hp e' (Finset.mem_insert_of_mem he')]
  | _, _, .backward e p, hp => by
    have he := hp e (Finset.mem_insert_self _ _)
    rw [← hK e ((mem_internalLinks Λ).mpr he),
      eq_of_path_of_internal hK p fun e' he' ↦ hp e' (Finset.mem_insert_of_mem he')]

/-- **The gauged operator on `φ ⊗ ⊗_e |1⟩_e`, for a connected region**: the conjugation
average `|G|^{-|s|} Σ_g U_s(g) O U_s(g)⁻¹ φ ⊗ ⊗_e |1⟩_e`.
Source: arXiv:1407.1025v2, lines 128–131.

**Local fix (normalization and connectedness):** the source states
`𝒢_Γ[O] ⊗|1⟩ = ⊗|1⟩ ⊗ ∫dg U_Γ(g) O U_Γ(g)†` with no hypothesis on `Γ`; with the orthonormal
group-element basis the factor is `|G|^{1-|Γ|}` (`|G|^{-|Γ|} Σ_g = |G|^{1-|Γ|} ∫ dg`), and the
region must be connected through its own links. Documented in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`. -/
theorem operatorGauging_tmul_vacuum_of_connected {s : Finset V} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ p : Λ.Path x y, ∀ e ∈ p.links, Λ.src e ∈ s ∧ Λ.dst e ∈ s)
    (O : Module.End 𝕜 (⨂[𝕜] v, MM v)) (φ : ⨂[𝕜] v, MM v) :
    operatorGauging matter Λ s O (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) =
      ⅟(Fintype.card G : 𝕜) ^ s.card • ∑ g : G,
        regionAction matter s g (O (regionAction matter s g⁻¹ φ)) ⊗ₜ basisVec 𝕜 (1 : E → G) := by
  rw [operatorGauging_tmul_vacuum]
  congr 1
  rw [← Finset.sum_filter]
  have := hne.to_subtype
  have hfilter : Finset.univ.filter (fun k : s → G ↦ ∀ e ∈ internalLinks Λ s,
      GaugeSystem.extendGauge G s k (Λ.src e) = GaugeSystem.extendGauge G s k (Λ.dst e)) =
      Finset.univ.map ⟨Function.const s, Function.const_injective⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hk
      obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨k ⟨x₀, hx₀⟩, funext fun i ↦ ?_⟩
      obtain ⟨p, hp⟩ := hs x₀ hx₀ i i.2
      have := eq_of_path_of_internal Λ (K := GaugeSystem.extendGauge G s k) hk p hp
      rw [GaugeSystem.extendGauge_apply_of_mem _ hx₀,
        GaugeSystem.extendGauge_apply_of_mem _ i.2] at this
      exact this
    · rintro ⟨g, rfl⟩ e he
      obtain ⟨hsrc, hdst⟩ := (mem_internalLinks Λ).mp he
      rw [GaugeSystem.extendGauge_apply_of_mem _ hsrc, GaugeSystem.extendGauge_apply_of_mem _ hdst]
      rfl
  rw [hfilter, Finset.sum_map]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, regionAction, MonoidHom.comp_apply, map_inv]
  rfl

/-- **The gauged operator of a symmetric operator on `φ ⊗ ⊗_e |1⟩_e`**: on a connected region,
`𝒢_s[O] (φ ⊗ ⊗_e |1⟩_e) = |G|^{1-|s|} O φ ⊗ ⊗_e |1⟩_e` when `O` commutes with `U_s`.
Source: arXiv:1407.1025v2, lines 128–133; carries the **Local fix** of
`LGT.GroupElement.operatorGauging_tmul_vacuum_of_connected`
(`docs/paper-gaps/hvscv15_gauging_normalization.tex`). -/
theorem operatorGauging_tmul_vacuum_of_commute {s : Finset V} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ p : Λ.Path x y, ∀ e ∈ p.links, Λ.src e ∈ s ∧ Λ.dst e ∈ s)
    {O : Module.End 𝕜 (⨂[𝕜] v, MM v)} (hsym : ∀ g, Commute (regionAction matter s g) O)
    (φ : ⨂[𝕜] v, MM v) :
    operatorGauging matter Λ s O (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) =
      ⅟(Fintype.card G : 𝕜) ^ (s.card - 1) • (O φ ⊗ₜ basisVec 𝕜 (1 : E → G)) := by
  rw [operatorGauging_tmul_vacuum_of_connected matter Λ hne hs]
  have hterm : ∀ g : G, regionAction matter s g (O (regionAction matter s g⁻¹ φ)) = O φ := by
    intro g
    rw [← Module.End.mul_apply, (hsym g).eq, Module.End.mul_apply,
      ← Module.End.mul_apply (regionAction matter s g), ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨_, (Nat.sub_add_cancel hne.card_pos).symm⟩
  rw [hm, Nat.add_sub_cancel, pow_succ, mul_assoc, invOf_mul_self, mul_one]

/-- **Gauging intertwines a symmetric operator with its gauged operator**: on a region connected
through its own links, for a matter operator `O` of the region (commuting with the
transformations that are the identity on `s`) symmetric under `U_s`,
`G (O φ) = |G|^{|s|-1} 𝒢_s[O] (G φ)`. Source: arXiv:1407.1025v2, line 133; carries the
**Local fix** of `LGT.GroupElement.operatorGauging_tmul_vacuum_of_connected`
(`docs/paper-gaps/hvscv15_gauging_normalization.tex`): the source has no factor. -/
theorem gaugingMap_apply_eq_operatorGauging {s : Finset V} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ p : Λ.Path x y, ∀ e ∈ p.links, Λ.src e ∈ s ∧ Λ.dst e ∈ s)
    {O : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (matterGauge matter k) O)
    (hsym : ∀ g, Commute (regionAction matter s g) O) (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ (O φ) =
      (Fintype.card G : 𝕜) ^ (s.card - 1) • operatorGauging matter Λ s O (gaugingMap matter Λ φ) :=
  gaugingMap_apply_of_commute matter Λ (X := (Fintype.card G : 𝕜) ^ (s.card - 1) •
      operatorGauging matter Λ s O)
    (fun k ↦ (commute_gauge_operatorGauging matter Λ hO k).smul_right _)
    (fun φ ↦ by
      rw [LinearMap.smul_apply, operatorGauging_tmul_vacuum_of_commute matter Λ hne hs hsym,
        smul_smul, ← mul_pow, mul_invOf_self, one_pow, one_smul]) φ

/-- **Gauging a symmetric operator on a connected lattice**: for `O` commuting with the global
symmetry, `G (O φ) = |G|^{|V|-1} 𝒢_Λ[O] (G φ)`. Source: arXiv:1407.1025v2, line 133 with
`Γ = Λ`; carries the **Local fix** of
`LGT.GroupElement.operatorGauging_tmul_vacuum_of_connected`. -/
theorem gaugingMap_apply_eq_operatorGauging_univ [Nonempty V]
    (hΛ : ∀ x y : V, Nonempty (Λ.Path x y)) {O : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hsym : ∀ g, Commute (globalAction matter g) O) (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ (O φ) = (Fintype.card G : 𝕜) ^ (Fintype.card V - 1) •
      operatorGauging matter Λ Finset.univ O (gaugingMap matter Λ φ) := by
  rw [← Finset.card_univ]
  refine gaugingMap_apply_eq_operatorGauging matter Λ Finset.univ_nonempty
    (fun x _ y _ ↦ ⟨(hΛ x y).some, fun e _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
    (fun k hk ↦ ?_) (fun g ↦ by rw [regionAction_univ]; exact hsym g) φ
  rw [show k = 1 from funext fun v ↦ hk v (Finset.mem_univ v), map_one]
  exact Commute.one_left O

/-- **Ungauging the gauged operator**: projecting the links of `𝒢_s[O] (φ ⊗ ⊗_e |1⟩_e)` onto
`|1⟩` gives `|G|^{1-|s|} O φ` for `O` symmetric under `U_s`, on a connected region. This is the
partial-trace inverse `tr_g[𝒢_Γ[O] ⊗_{e ∈ Γ} |1⟩⟨1|_e] = O` of the source in the form `J† 𝒢_Γ[O] J`
(see the module docstring). Source: arXiv:1407.1025v2, lines 133–137; carries the **Local fix** of
`LGT.GroupElement.operatorGauging_tmul_vacuum_of_connected`
(`docs/paper-gaps/hvscv15_gauging_normalization.tex`). -/
theorem ungauge_operatorGauging_tmul_vacuum {s : Finset V} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ p : Λ.Path x y, ∀ e ∈ p.links, Λ.src e ∈ s ∧ Λ.dst e ∈ s)
    {O : Module.End 𝕜 (⨂[𝕜] v, MM v)} (hsym : ∀ g, Commute (regionAction matter s g) O)
    (φ : ⨂[𝕜] v, MM v) :
    ungauge (operatorGauging matter Λ s O (φ ⊗ₜ basisVec 𝕜 (1 : E → G))) =
      ⅟(Fintype.card G : 𝕜) ^ (s.card - 1) • O φ := by
  rw [operatorGauging_tmul_vacuum_of_commute matter Λ hne hs hsym, map_smul,
    ungauge_tmul_basisVec]
  simp

/-- **The gauged operator determines a symmetric operator**: on a region connected through its
own links, `𝒢_s` is injective on the matter operators symmetric under `U_s`.
Source: arXiv:1407.1025v2, lines 133–137 ("`𝒢_Γ` is invertible onto the space of symmetric
operators"). -/
theorem injOn_operatorGauging {s : Finset V} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ p : Λ.Path x y, ∀ e ∈ p.links, Λ.src e ∈ s ∧ Λ.dst e ∈ s) :
    Set.InjOn (operatorGauging matter Λ s)
      {O | ∀ g, Commute (regionAction matter s g) O} := by
  intro O hO O' hO' h
  refine LinearMap.ext fun φ ↦ ?_
  have := congrArg (fun X ↦ ungauge (X (φ ⊗ₜ basisVec 𝕜 (1 : E → G)))) h
  simp only [ungauge_operatorGauging_tmul_vacuum matter Λ hne hs hO,
    ungauge_operatorGauging_tmul_vacuum matter Λ hne hs hO'] at this
  exact ((isUnit_of_invertible _).pow _).smul_left_cancel.mp this

end GroupElement

end LGT

end
