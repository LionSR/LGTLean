/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.GaussProjector
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# The twirl of an operator over the gauge transformations of a region

For a gauge system with a finite gauge group `G` whose order is invertible in the scalars and a
finite set `Γ` of vertices, the **twirl** of an observable `O` over `Γ` is the average of its
conjugates by the gauge transformations supported in `Γ`,

`𝒫_Γ[O] = |G|^{-|Γ|} Σ_{k : Γ → G} Θ_k O Θ_k⁻¹`,

with `Θ_k` the transformation equal to `k` on `Γ` and to the identity elsewhere. If `O` commutes
with the transformations that are the identity on `Γ` (as the operators of the vertices of `Γ`
and of the links with both ends in `Γ` do), then `𝒫_Γ[O]` commutes with every gauge
transformation, hence with every local projector `P_v` and with `P`; and `𝒫_Γ[1] = 1`.

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2, lines 118–125:
the definition of `𝒫_Γ` on the operators of the region `Γ` (lines 119–124), "`𝒫_Γ[O] P_v =
P_v 𝒫_Γ[O]` for any `v ∈ Λ`" and "`𝒫_Γ[1] = 1`" (line 125). The source restricts `O` to the
operators of the vertices of `Γ` and of the links with both ends in `Γ`; here it is any
observable commuting with the transformations that are the identity on `Γ`, which those
operators do (`LGT.GaugeSystem.commute_gauge_matterEmb_of_mem`,
`LGT.GaugeSystem.commute_gauge_linkEmb_of_mem`). The source's transformation on the links of `Γ`
(`L_e(g_{v_{e-}}) R_e(g_{v_{e+}})`) is that of the library with every link reversed, as for the
local projectors (`LGT.GaugeSystem.gaussProjector`).

**Scope restriction (finite gauge group):** the source allows a finite or compact group; only a
finite group, with the normalized counting measure as Haar measure, is treated here. Recorded in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`.

## Main definitions

* `LGT.GaugeSystem.extendGauge` — the transformation equal to `k` on `Γ` and to `1` elsewhere.
* `LGT.GaugeSystem.gaugeTwirl` — the twirl `𝒫_Γ`.

## Main results

* `LGT.GaugeSystem.gaugeTwirl_one` — `𝒫_Γ[1] = 1`.
* `LGT.GaugeSystem.commute_gauge_gaugeTwirl` — `𝒫_Γ[O]` is gauge invariant.
* `LGT.GaugeSystem.commute_gaussProjector_gaugeTwirl`,
  `LGT.GaugeSystem.commute_gaugeProjector_gaugeTwirl` — `[𝒫_Γ[O], P_v] = 0` and `[𝒫_Γ[O], P] = 0`.
* `LGT.GaugeSystem.gaugeTwirl_eq_self`, `LGT.GaugeSystem.gaugeTwirl_gaugeTwirl` — the twirl fixes
  gauge-invariant observables and is idempotent.
* `LGT.GaugeSystem.commute_gauge_iff_mem_span_gaugeTwirl` — **the gauge-invariant observables are
  spanned by the twirls over all the vertices of any spanning family**; with the matrix units of
  a product basis this describes the gauge-invariant operators of a finite group with matter
  (`LGTLean/Realization/GroupElementInvariantOperators.lean`).
-/

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜}
  {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]

variable (G) in
/-- The gauge transformation equal to `k` on the vertices of `s` and to the identity elsewhere. -/
noncomputable def extendGauge (s : Finset V) : (s → G) →* (V → G) :=
  Function.ExtendByOne.hom G ((↑) : s → V)

theorem extendGauge_apply_of_mem {s : Finset V} (k : s → G) {v : V} (hv : v ∈ s) :
    extendGauge G s k v = k ⟨v, hv⟩ :=
  Subtype.val_injective.extend_apply k 1 ⟨v, hv⟩

theorem extendGauge_apply_of_notMem {s : Finset V} (k : s → G) {v : V} (hv : v ∉ s) :
    extendGauge G s k v = 1 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hv (ha ▸ a.property)

variable [Fintype V] [Fintype E] {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜)

/-- An operator of a vertex of `s` commutes with the transformations that are the identity
on `s`. -/
theorem commute_gauge_matterEmb_of_mem {s : Finset V} {v : V} (hv : v ∈ s) (a : AM v)
    {k : V → G} (hk : ∀ w ∈ s, k w = 1) : Commute (S.gauge k : 𝒜) (S.matterEmb v a) := by
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  rw [conj_gauge_matterEmb, matterAct_apply, hk v hv, map_one, conjAlgEquiv_one]
  rfl

/-- An operator of a link with both ends in `s` commutes with the transformations that are the
identity on `s`. -/
theorem commute_gauge_linkEmb_of_mem {s : Finset V} {e : E} (hsrc : Λ.src e ∈ s)
    (hdst : Λ.dst e ∈ s) (a : AL e) {k : V → G} (hk : ∀ w ∈ s, k w = 1) :
    Commute (S.gauge k : 𝒜) (S.linkEmb e a) := by
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  rw [conj_gauge_linkEmb, linkAct_apply, hk _ hsrc, hk _ hdst]
  change S.linkEmb e (conjAlgEquiv 𝕜 ((S.link e).leftRight 1) a) = _
  rw [map_one, conjAlgEquiv_one]
  rfl

variable [DecidableEq V] [Fintype G] [Invertible (Fintype.card G : 𝕜)]

/-- **The twirl over the region `s`**, `𝒫_s[O] = |G|^{-|s|} Σ_{k : s → G} Θ_k O Θ_k⁻¹`, the
average of the conjugates of `O` by the gauge transformations supported in `s`.
Source: arXiv:1407.1025v2, lines 119–124. -/
noncomputable def gaugeTwirl (s : Finset V) : 𝒜 →ₗ[𝕜] 𝒜 :=
  ⅟(Fintype.card G : 𝕜) ^ s.card •
    ∑ k : s → G, (conjAlgEquiv 𝕜 (S.gauge (extendGauge G s k))).toLinearMap

theorem gaugeTwirl_apply (s : Finset V) (O : 𝒜) :
    S.gaugeTwirl s O = ⅟(Fintype.card G : 𝕜) ^ s.card •
      ∑ k : s → G, conjAlgEquiv 𝕜 (S.gauge (extendGauge G s k)) O := by
  rw [gaugeTwirl, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

/-- The twirl fixes every observable fixed by the transformations supported in `s`. -/
theorem gaugeTwirl_eq_self {s : Finset V} {O : 𝒜}
    (hO : ∀ k : s → G, Commute (S.gauge (extendGauge G s k) : 𝒜) O) : S.gaugeTwirl s O = O := by
  rw [gaugeTwirl_apply, Finset.sum_congr rfl fun k _ ↦ conjAlgEquiv_apply_of_commute (hO k),
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, Nat.cast_pow, ← mul_pow, invOf_mul_self, one_pow,
    one_smul]

/-- **The twirl of the identity is the identity**, `𝒫_s[1] = 1`.
Source: arXiv:1407.1025v2, line 125. -/
theorem gaugeTwirl_one (s : Finset V) : S.gaugeTwirl s 1 = 1 :=
  S.gaugeTwirl_eq_self fun _ ↦ Commute.one_right _

/-- **The twirl is invariant under every gauge transformation**, provided `O` commutes with the
transformations that are the identity on `s`. -/
theorem conj_gauge_gaugeTwirl {s : Finset V} {O : 𝒜}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (S.gauge k : 𝒜) O) (k₀ : V → G) :
    conjAlgEquiv 𝕜 (S.gauge k₀) (S.gaugeTwirl s O) = S.gaugeTwirl s O := by
  set r : s → G := fun i ↦ k₀ i
  set k' : V → G := (extendGauge G s r)⁻¹ * k₀
  have hk' : ∀ v ∈ s, k' v = 1 := fun v hv ↦ by
    simp [k', extendGauge_apply_of_mem _ hv, r]
  have key : ∀ k : s → G, k₀ * extendGauge G s k = extendGauge G s (r * k) * k' := by
    intro k
    funext v
    by_cases hv : v ∈ s
    · simp [k', r, extendGauge_apply_of_mem _ hv]
    · simp [k', extendGauge_apply_of_notMem _ hv]
  rw [gaugeTwirl_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun k ↦ ?_
  rw [← conjAlgEquiv_mul, ← map_mul, key, map_mul, conjAlgEquiv_mul,
    conjAlgEquiv_apply_of_commute (hO k' hk')]
  rfl

/-- **The twirl is gauge invariant**: `𝒫_s[O]` commutes with every gauge transformation,
provided `O` commutes with the transformations that are the identity on `s`. -/
theorem commute_gauge_gaugeTwirl {s : Finset V} {O : 𝒜}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (S.gauge k : 𝒜) O) (k : V → G) :
    Commute (S.gauge k : 𝒜) (S.gaugeTwirl s O) :=
  commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) (S.conj_gauge_gaugeTwirl hO k)

/-- **The twirl commutes with the local projectors**, `𝒫_s[O] P_v = P_v 𝒫_s[O]` for every
vertex `v`. Source: arXiv:1407.1025v2, line 125. -/
theorem commute_gaussProjector_gaugeTwirl {s : Finset V} {O : 𝒜}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (S.gauge k : 𝒜) O) (v : V) :
    Commute (S.gaussProjector v) (S.gaugeTwirl s O) :=
  (Commute.sum_left _ _ _ fun _ _ ↦ S.commute_gauge_gaugeTwirl hO _).smul_left _

/-- **The twirl commutes with the projector onto the gauge-invariant subspace.** -/
theorem commute_gaugeProjector_gaugeTwirl {s : Finset V} {O : 𝒜}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (S.gauge k : 𝒜) O) :
    Commute S.gaugeProjector (S.gaugeTwirl s O) :=
  S.commute_gaugeProjector_of_forall (S.commute_gauge_gaugeTwirl hO)

/-- Over all the vertices the twirl is gauge invariant with no condition on `O`. -/
theorem commute_gauge_gaugeTwirl_univ (O : 𝒜) (k : V → G) :
    Commute (S.gauge k : 𝒜) (S.gaugeTwirl Finset.univ O) :=
  S.commute_gauge_gaugeTwirl (fun k' hk' ↦ by
    rw [show k' = 1 from funext fun v ↦ hk' v (Finset.mem_univ v), map_one, Units.val_one]
    exact Commute.one_left O) k

/-- **An observable is gauge invariant exactly when the twirl over all the vertices fixes it.** -/
theorem commute_gauge_iff_gaugeTwirl_univ_eq (O : 𝒜) :
    (∀ k : V → G, Commute (S.gauge k : 𝒜) O) ↔ S.gaugeTwirl Finset.univ O = O := by
  refine ⟨fun hO ↦ S.gaugeTwirl_eq_self fun _ ↦ hO _, fun h k ↦ ?_⟩
  rw [← h]
  exact S.commute_gauge_gaugeTwirl_univ O k

/-- **The gauge-invariant observables are spanned by the twirls of a spanning family**: if the
observables `b i` span `𝒜`, an observable commutes with every gauge transformation exactly when
it is a linear combination of the twirls `𝒫[b i]` over all the vertices. -/
theorem commute_gauge_iff_mem_span_gaugeTwirl {ι : Type*} {b : ι → 𝒜}
    (hb : Submodule.span 𝕜 (Set.range b) = ⊤) (O : 𝒜) :
    (∀ k : V → G, Commute (S.gauge k : 𝒜) O) ↔
      O ∈ Submodule.span 𝕜 (Set.range fun i ↦ S.gaugeTwirl Finset.univ (b i)) := by
  constructor
  · intro hO
    have h : S.gaugeTwirl Finset.univ O ∈
        (Submodule.span 𝕜 (Set.range b)).map (S.gaugeTwirl Finset.univ) :=
      Submodule.mem_map_of_mem (hb ▸ Submodule.mem_top)
    rwa [Submodule.map_span, ← Set.range_comp,
      (S.commute_gauge_iff_gaugeTwirl_univ_eq O).mp hO] at h
  · intro hO k
    induction hO using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact S.commute_gauge_gaugeTwirl_univ _ k
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul a x _ hx => exact hx.smul_right a

/-- **The twirl is idempotent** on observables commuting with the transformations that are the
identity on `s`. -/
theorem gaugeTwirl_gaugeTwirl {s : Finset V} {O : 𝒜}
    (hO : ∀ k : V → G, (∀ v ∈ s, k v = 1) → Commute (S.gauge k : 𝒜) O) :
    S.gaugeTwirl s (S.gaugeTwirl s O) = S.gaugeTwirl s O :=
  S.gaugeTwirl_eq_self fun _ ↦ S.commute_gauge_gaugeTwirl hO _

end GaugeSystem

end LGT
