/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FarRegionCounterexample
import LGTLean.States.PEPS.Transport

/-!
# `thm:1` at the source of a link fails when the far region contains links at the source

Theorem `thm:1` of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac
(arXiv:2410.18947, lines 853–870) has a second half: if a link `e₀` has invertible
neighbourhoods (`def:inj-nbhd`, lines 836–852) and the state is invariant under the gauge
transformation at the source of `e₀`, then that transformation of `e₀` moves onto the virtual
leg of `e₀` at the source, `R_e(g) B_e = B_e V_{e^o}(g)`. The proof (lines 872–876) removes
from the far region `Rt`, the injective region around the target, every link at the source
"without loss of generality". This file is the mirror image of
`LGTLean.Examples.PEPS.FarRegionCounterexample`: with such a link in `Rt` the source half of
`thm:1`, and `eq:13` of `thm:2` (lines 955–971) at a vertex whose links all leave it, are
false, for injective (hence left and right injective, `def:lri`, lines 201–229) link tensors as
in the proof (lines 945–950).

## The example

The lattice `LGT.PEPS.FarRegion.lat` has two vertices `0` and `1` joined by two links `0` and `1`
from `0` to `1`. Exchanging the two vertices and reversing both links is an isomorphism of this
lattice onto itself (`LGT.PEPS.FarRegion.Source.mirror`). The example here is that of
`LGT.PEPS.FarRegion` pulled back along it (`LGTLean.States.PEPS.Transport`):

* the vertex tensor at `0` records its two labels on the matter, and the vertex tensor at `1`
  puts the matter in `(0, 0)` and asks the two labels to be equal;
* the link tensors are the transposed matrix units `B(i, j) = |j⟩⟨i|`;
* the matter at `0` and each link at its source transform by `σ(g) ⊗ σ(g)`, with
  `σ(a, b) = X^a Z^b`; nothing transforms at the vertex `1`.

The state `Ψ(s₀, s₁, k₀, k₁) = [s₁ = (0, 0)] [s₀ = (k₀.1, k₁.1)] [k₀.2 = k₁.2]` is that of
`LGT.PEPS.FarRegion` with the two vertices exchanged. Every property of that example transports:
the state is nonzero and gauge invariant, the link `0` has invertible neighbourhoods `Ro = {0}`
and `Rt = {1, link 1}`, and the far region `Rt` contains the link `1` at the source of the link
`0`. The failure of `thm:1` at the target of the link `0` there becomes its failure at the source
here (`LGT.Lattice.Iso.exists_linkTensor_mul_pull_iff`), and the failure of `eq:13` at the
vertex `1` there becomes its failure at the vertex `0` here
(`LGT.Lattice.Iso.exists_gaugeAction_pull_iff`).

## Deviations from the source

**Corrected (false-source, far region):** the source claims `thm:1` and `thm:2` for every
invertible neighbourhood (lines 836–876 and 955–971). The corrected statements are
`LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` and
`LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`, which assume that the far regions contain
no link at the transformed end. See `docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

## Main results

* `LGT.PEPS.FarRegion.Source.gauge_invariant`, `LGT.PEPS.FarRegion.Source.gpeps_ne_zero` — the
  state is nonzero and gauge invariant.
* `LGT.PEPS.FarRegion.Source.isInjectiveRegion_near`,
  `LGT.PEPS.FarRegion.Source.isInjectiveRegion_far` — the invertible neighbourhoods.
* `LGT.PEPS.FarRegion.Source.not_forall_exists_linkTensor_mul` — `thm:1` at the source of a link
  without the far-region hypothesis is false.
* `LGT.PEPS.FarRegion.Source.not_forall_exists_gaugeAction` — `eq:13` of `thm:2` at a vertex
  whose links leave it is false without the far-region hypothesis.
-/

open TNLean.Network.DependentBondNetwork Matrix

namespace LGT

namespace PEPS

namespace FarRegion

namespace Source

/-! ### The mirrored example -/

/-- The isomorphism of `lat` onto itself that exchanges the two vertices and reverses both
links. It turns the target of a link into its source (arXiv:2410.18947, `thm:1`, lines
853–870, whose two halves it exchanges). -/
def mirror : lat.Iso lat where
  vertex := Equiv.swap 0 1
  link := Equiv.refl _
  rev _ := true
  src_link _ := rfl
  dst_link _ := rfl

/-- The vertex tensors of the mirror example (arXiv:2410.18947, `thm:1`, lines 853–870): those
of `LGT.PEPS.FarRegion` pulled back along `mirror`. At `0` the matter records the two labels;
at `1` the two labels are equal and the matter is in `(0, 0)`. -/
def vtx : (v : Fin 2) → LocalConfig lat.src lat.dst bond v → pair v → ℂ :=
  mirror.pullVertexTensor FarRegion.vtx

/-- The link tensors of the mirror example, the transposed matrix units `B(i, j) = |j⟩⟨i|`
(arXiv:2410.18947, `eq:27`, lines 795–805, with the two ends of each link exchanged). -/
def lnk : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ :=
  mirror.pullLinkTensor FarRegion.lnk

/-- The matter transforms at the vertex `0` only, by `σ(g) ⊗ σ(g)` (the operators `U_v` of
arXiv:2410.18947, lines 325–333). -/
def matterRep (v : Fin 2) : G →* Matrix (pair v) (pair v) ℂ :=
  FarRegion.matterRep (mirror.vertex v)

/-- The transformation of a link at its source is `σ(g) ⊗ σ(g)` (the paper's `R_e`,
arXiv:2410.18947, lines 325–333): that of `LGT.PEPS.FarRegion` at the target. -/
def srcRep : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ :=
  mirror.pullSrcRep FarRegion.srcRep FarRegion.dstRep

/-- The transformation of a link at its target is trivial (the paper's `L_e`, arXiv:2410.18947,
lines 325–333): that of `LGT.PEPS.FarRegion` at the source. -/
def dstRep : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ :=
  mirror.pullDstRep FarRegion.srcRep FarRegion.dstRep

/-! ### The state -/

/-- **The state is gauge invariant** under every gauge transformation (arXiv:2410.18947,
`thm:1`, lines 853–870, whose hypothesis is invariance at one vertex), by transport of
`LGT.PEPS.FarRegion.gauge_invariant`. -/
theorem gauge_invariant (k : Fin 2 → G) :
    gaugeOp lat matterRep srcRep dstRep k (gpeps lat bond vtx lnk) = gpeps lat bond vtx lnk :=
  mirror.gaugeOp_pull_of_forall FarRegion.vtx FarRegion.lnk FarRegion.matterRep FarRegion.srcRep
    FarRegion.dstRep (fun _ _ _ _ ↦ by simp [FarRegion.srcRep]) FarRegion.gauge_invariant k

/-- **The state is nonzero** (the nonzero state of arXiv:2410.18947, `thm:1`; see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`), by transport of
`LGT.PEPS.FarRegion.gpeps_ne_zero`. -/
theorem gpeps_ne_zero : gpeps lat bond vtx lnk ≠ 0 :=
  (mirror.gpeps_pull_ne_zero_iff FarRegion.vtx FarRegion.lnk).2 FarRegion.gpeps_ne_zero

/-! ### Injective regions -/

/-- The region `{0}` of the source vertex, the near region of `def:inj-nbhd`
(arXiv:2410.18947, lines 836–852). -/
abbrev nearRegion : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0}

/-- The far region `{1, f}` of `def:inj-nbhd` (arXiv:2410.18947, lines 836–852): the target
vertex with the link `f`, whose source is the transformed vertex `0`. -/
abbrev farRegion (f : Fin 2) : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr f}

/-- The region of the source vertex is injective (arXiv:2410.18947, `def:inj-nbhd`, lines
836–852), by transport of `LGT.PEPS.FarRegion.isInjectiveRegion_near`. -/
theorem isInjectiveRegion_near : IsInjectiveRegion lat bond vtx lnk nearRegion := by
  have h := mirror.isInjectiveRegion_pull FarRegion.isInjectiveRegion_near
  rwa [show mirror.pullRegion FarRegion.nearRegion = nearRegion by decide] at h

/-- The far region is injective (arXiv:2410.18947, `def:inj-nbhd`, lines 836–852), although the
target vertex alone is not, by transport of `LGT.PEPS.FarRegion.isInjectiveRegion_far`. -/
theorem isInjectiveRegion_far (f : Fin 2) :
    IsInjectiveRegion lat bond vtx lnk (farRegion f) := by
  have hR : ∀ f, mirror.pullRegion (FarRegion.farRegion f) = farRegion f := by decide
  have h := mirror.isInjectiveRegion_pull (FarRegion.isInjectiveRegion_far f)
  rwa [hR] at h

/-- The link tensors are left and right injective (arXiv:2410.18947, `def:lri`, lines
201–229). -/
theorem lnk_isLeftInjective_isRightInjective (e : Fin 2) :
    IsLeftInjective (lnk e) ∧ IsRightInjective (lnk e) :=
  mirror.isLeftInjective_pullLinkTensor
    ⟨FarRegion.lnk_isLeftInjective e, FarRegion.lnk_isRightInjective e⟩

/-! ### Failure of `thm:1` at the source and of `eq:13` -/

/-- **`thm:1` fails at the source of the link `0`** (arXiv:2410.18947, `thm:1`, lines
853–870). The transformation `X ⊗ X` of the link `0` at its source does not move to its virtual
leg at the source: by transport, this is `LGT.PEPS.FarRegion.not_exists_mul_lnk`. -/
theorem not_exists_lnk_mul :
    ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℂ, ∀ t, ∑ t', srcRep 0 gX t t' • lnk 0 t' = lnk 0 t * W :=
  fun h ↦ not_exists_mul_lnk
    ((mirror.exists_linkTensor_mul_pull_iff FarRegion.srcRep FarRegion.dstRep FarRegion.lnk
      (e := 0) rfl gX).1 h)

/-- **`eq:13` fails at the vertex `0` for every choice of representations** (arXiv:2410.18947,
`eq:13`, lines 447–486, the conclusion of `thm:2`, lines 955–971). By transport, with the
contragredient representations on the reversed links, it is the failure at the vertex `1` of
`LGT.PEPS.FarRegion`, `LGT.PEPS.FarRegion.not_exists_vertexRelation`. -/
theorem not_exists_vertexRelation :
    ¬ ∃ ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ, ∀ g η s,
      ∑ s', matterRep 0 g s s' * vtx 0 η s' =
        ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g 0 η η' *
          vtx 0 η' s :=
  fun h ↦ FarRegion.not_exists_vertexRelation
    ((mirror.exists_gaugeAction_pull_iff FarRegion.vtx 0 (FarRegion.matterRep 1)).1 h)

/-! ### The source statements are false -/

/-- **`thm:1` at the source of a link is false when the far region contains a link at the
source.** The statement of `LGT.PEPS.exists_linkTensor_mul_of_gaugeOp_eq_of_lri` without its
hypothesis that the far region `Rt` contains no link at the source of `e₀` fails: here `e₀ = 0`,
`Ro = {0}`, `Rt = {1, 1'}` with the link `1'` at the source of `e₀`, every hypothesis of
`def:inj-nbhd` holds, the link tensors are injective (hence left and right injective), and the
state is nonzero and gauge invariant. Source: arXiv:2410.18947, `thm:1` (lines 853–870), the
relation `R_e(g) B_e = B_e V_{e^o}(g)`, with `def:inj-nbhd` (lines 836–852) and the left and
right injective links of lines 945–950. -/
theorem not_forall_exists_linkTensor_mul :
    ¬ ∀ (A : (v : Fin 2) → LocalConfig lat.src lat.dst bond v → pair v → ℂ)
      (B : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ)
      (Q : (v : Fin 2) → G →* Matrix (pair v) (pair v) ℂ)
      (Lk Rk : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ) (e₀ : Fin 2)
      (Ro Rt : Finset (Fin 2 ⊕ Fin 2)),
      Disjoint Ro Rt → Sum.inr e₀ ∉ Ro → Sum.inr e₀ ∉ Rt →
      Sum.inl (lat.src e₀) ∈ Ro → Sum.inl (lat.dst e₀) ∈ Rt →
      (∀ e, (lat.src e = lat.src e₀ ∨ lat.dst e = lat.src e₀) →
        IsLeftInjective (B e) ∧ IsRightInjective (B e)) →
      IsInjectiveRegion lat bond A B Ro → IsInjectiveRegion lat bond A B Rt →
      gpeps lat bond A B ≠ 0 → ∀ g : G,
      gaugeOp lat Q Lk Rk (Pi.mulSingle (lat.src e₀) g) (gpeps lat bond A B) =
        gpeps lat bond A B →
      ∃ W : Matrix (bond e₀) (bond e₀) ℂ, ∀ t, ∑ t', Lk e₀ g t t' • B e₀ t' = B e₀ t * W :=
  fun h ↦ not_exists_lnk_mul (h vtx lnk matterRep srcRep dstRep 0 nearRegion (farRegion 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun e _ ↦ lnk_isLeftInjective_isRightInjective e) isInjectiveRegion_near
    (isInjectiveRegion_far 1) gpeps_ne_zero gX (gauge_invariant _))

/-- **`thm:2` is false at a vertex whose links leave it, when the far regions contain links at
the vertex.** The vertex relation `eq:13` of
`LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`, without its hypotheses that the far
regions contain no link at `v₀`, fails for every choice of representations on the virtual legs:
here `v₀ = 0`, both links start at `v₀`, the far region of each is the target vertex with the
other link, and all the other hypotheses hold. Source: arXiv:2410.18947, `thm:2` (lines
955–971), `eq:13`, with `def:inj-nbhd` (lines 836–852). -/
theorem not_forall_exists_gaugeAction :
    ¬ ∀ (A : (v : Fin 2) → LocalConfig lat.src lat.dst bond v → pair v → ℂ)
      (B : (e : Fin 2) → pair e → Matrix (bond e) (bond e) ℂ)
      (Q : (v : Fin 2) → G →* Matrix (pair v) (pair v) ℂ)
      (Lk Rk : (e : Fin 2) → G →* Matrix (pair e) (pair e) ℂ) (v₀ : Fin 2)
      (Rt Ro : Fin 2 → Finset (Fin 2 ⊕ Fin 2)),
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Disjoint (Rt e) (Ro e)) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inr e ∉ Rt e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inr e ∉ Ro e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inl (lat.dst e) ∈ Rt e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → Sum.inl (lat.src e) ∈ Ro e) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → IsInjectiveRegion lat bond A B (Rt e)) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) → IsInjectiveRegion lat bond A B (Ro e)) →
      (∀ e, (lat.src e = v₀ ∨ lat.dst e = v₀) →
        IsLeftInjective (B e) ∧ IsRightInjective (B e)) →
      gpeps lat bond A B ≠ 0 →
      (∀ g : G, gaugeOp lat Q Lk Rk (Pi.mulSingle v₀ g) (gpeps lat bond A B) =
        gpeps lat bond A B) →
      ∃ ρt ρo : (e : Fin 2) → G →* Matrix (bond e) (bond e) ℂ, ∀ g η s,
        ∑ s', Q v₀ g s s' * A v₀ η s' =
          ∑ η', gaugeAction lat bond (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v₀ η η' *
            A v₀ η' s :=
  fun h ↦ not_exists_vertexRelation (h vtx lnk matterRep srcRep dstRep 0
    (fun e ↦ farRegion (e + 1)) (fun _ ↦ nearRegion) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun e _ ↦ isInjectiveRegion_far (e + 1))
    (fun _ _ ↦ isInjectiveRegion_near)
    (fun e _ ↦ lnk_isLeftInjective_isRightInjective e) gpeps_ne_zero
    (fun _ ↦ gauge_invariant _))

end Source

end FarRegion

end PEPS

end LGT
