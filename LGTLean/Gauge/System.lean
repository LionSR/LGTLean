/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Gauge.Link
import LGTLean.Gauge.Matter

/-!
# Gauge systems and the action of the gauge group

A gauge system on a lattice is an algebra `𝒜` of observables containing a copy of a link
algebra for every link and of a matter algebra for every vertex, the copies commuting with one
another, with the structure of a gauge link on each link algebra and of a matter site on each
matter algebra.

The gauge group is the group of functions from the vertices to `G`. The transformation `g` acts
on a link by the left translation by its value at the source and the right translation by its
value at the target, and on the matter at a vertex by its value there. It is implemented by a
unit of `𝒜`, the product of these commuting units, and `g ↦ gauge g` is a homomorphism by
construction.

Source: Zohar and Burrello, arXiv:1409.3085v2, `gaugetr`, lines 356–362: the transformation at
a vertex is the product of the left transformations on the outgoing links, the right
transformations on the incoming links and the matter transformation.

## Main definitions

* `LGT.GaugeSystem` — a gauge system on a lattice in an algebra of observables.
* `LGT.GaugeSystem.gauge` — the gauge group acting by units of the algebra of observables.
* `LGT.GaugeSystem.U`, `LGT.GaugeSystem.Urev` — the link variable of a link and its inverse, as
  matrices of observables.

## Main results

* `LGT.GaugeSystem.conj_gauge_linkEmb`, `LGT.GaugeSystem.conj_gauge_matterEmb` — a gauge
  transformation acts on the operators of a link, or of a vertex, through the transformations
  of that link, or of that vertex.
* `LGT.GaugeSystem.conj_gauge_U` — `U ↦ D(g(src))⁻¹ U D(g(dst))` (arXiv:1409.3085v2, line 362).
* `LGT.GaugeSystem.conj_gauge_linkEmb_of_mem_invariants`,
  `LGT.GaugeSystem.conj_gauge_matterEmb_of_mem_invariants` — electric and mass terms are gauge
  invariant.
-/

open Matrix

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*}

/-- A gauge system on the lattice `Λ` in the algebra `𝒜` of observables: an embedded link
algebra `AL e` for every link and matter algebra `AM v` for every vertex, pairwise commuting,
with the structure of a gauge link on each `AL e` and of a matter site on each `AM v`. -/
structure GaugeSystem (Λ : Lattice V E) (D : G →* Matrix n n 𝕜) (AL : E → Type*)
    (AM : V → Type*) (𝒜 : Type*) [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
    [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] where
  /-- The operators of the link `e` as observables. -/
  linkEmb : ∀ e, AL e →ₐ[𝕜] 𝒜
  /-- The matter operators of the vertex `v` as observables. -/
  matterEmb : ∀ v, AM v →ₐ[𝕜] 𝒜
  /-- The gauge-link structure of every link. -/
  link : ∀ e, GaugeLink D (AL e)
  /-- The matter structure of every vertex. -/
  matter : ∀ v, Matter D (AM v)
  /-- Operators of different links commute. -/
  link_commute : ∀ ⦃e e' : E⦄, e ≠ e' → ∀ a b, Commute (linkEmb e a) (linkEmb e' b)
  /-- Matter operators of different vertices commute. -/
  matter_commute : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (matterEmb v a) (matterEmb v' b)
  /-- Link operators commute with matter operators. -/
  link_matter_commute : ∀ e v a b, Commute (linkEmb e a) (matterEmb v b)

namespace GaugeSystem

variable {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- The link variable of the link `e`, a matrix of observables. -/
def U (e : E) : Matrix n n 𝒜 :=
  (S.linkEmb e).mapMatrix (S.link e).U

/-- The inverse link variable of the link `e`. -/
def Urev (e : E) : Matrix n n 𝒜 :=
  (S.linkEmb e).mapMatrix (S.link e).Urev

@[simp]
theorem U_mul_Urev (e : E) (h : (S.link e).IsInvertible) : S.U e * S.Urev e = 1 := by
  rw [U, Urev, ← map_mul, h.1, map_one]

@[simp]
theorem Urev_mul_U (e : E) (h : (S.link e).IsInvertible) : S.Urev e * S.U e = 1 := by
  rw [U, Urev, ← map_mul, h.2, map_one]

/-- The gauge transformation `g` on the link `e`: the left translation by the value of `g` at
the source and the right translation by its value at the target. -/
def linkAct (e : E) : (V → G) →* (AL e)ˣ :=
  (S.link e).leftRight.comp
    ((Pi.evalMonoidHom (fun _ : V ↦ G) (Λ.src e)).prod (Pi.evalMonoidHom (fun _ : V ↦ G) (Λ.dst e)))

@[simp]
theorem linkAct_apply (e : E) (g : V → G) :
    S.linkAct e g = (S.link e).leftRight (g (Λ.src e), g (Λ.dst e)) :=
  rfl

/-- The gauge transformation `g` on the matter at the vertex `v`. -/
def matterAct (v : V) : (V → G) →* (AM v)ˣ :=
  (S.matter v).charge.comp (Pi.evalMonoidHom (fun _ : V ↦ G) v)

@[simp]
theorem matterAct_apply (v : V) (g : V → G) : S.matterAct v g = (S.matter v).charge (g v) :=
  rfl

/-- The units of a link algebra as observables. -/
def linkUnitHom (e : E) : (AL e)ˣ →* 𝒜 :=
  (S.linkEmb e : AL e →* 𝒜).comp (Units.coeHom (AL e))

/-- The units of a matter algebra as observables. -/
def matterUnitHom (v : V) : (AM v)ˣ →* 𝒜 :=
  (S.matterEmb v : AM v →* 𝒜).comp (Units.coeHom (AM v))

@[simp]
theorem linkUnitHom_apply (e : E) (u : (AL e)ˣ) : S.linkUnitHom e u = S.linkEmb e u :=
  rfl

@[simp]
theorem matterUnitHom_apply (v : V) (u : (AM v)ˣ) : S.matterUnitHom v u = S.matterEmb v u :=
  rfl

theorem linkUnitHom_pairwise :
    Pairwise fun e e' ↦ ∀ x y, Commute (S.linkUnitHom e x) (S.linkUnitHom e' y) :=
  fun _ _ h _ _ ↦ S.link_commute h _ _

theorem matterUnitHom_pairwise :
    Pairwise fun v v' ↦ ∀ x y, Commute (S.matterUnitHom v x) (S.matterUnitHom v' y) :=
  fun _ _ h _ _ ↦ S.matter_commute h _ _

section Links

variable [Fintype E]

/-- The part of a gauge transformation acting on the links. -/
def gaugeLinks : (V → G) →* 𝒜 :=
  (MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise).comp (MonoidHom.pi S.linkAct)

theorem commute_matterEmb_gaugeLinks (g : V → G) (v : V) (a : AM v) :
    Commute (S.matterEmb v a) (S.gaugeLinks g) :=
  MonoidHom.commute_noncommPiCoprod_apply S.linkUnitHom (hcomm := S.linkUnitHom_pairwise) _ _
    fun e ↦ (S.link_matter_commute e v _ a).symm

theorem gaugeLinks_mul_linkEmb (g : V → G) (e : E) (a : AL e) :
    S.gaugeLinks g * S.linkEmb e a =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a) * S.gaugeLinks g := by
  classical
  set y : ∀ e, (AL e)ˣ := MonoidHom.pi S.linkAct g with hy
  have hsplit : y = Pi.mulSingle e (y e) * Function.update y e 1 := by
    funext e'
    by_cases h : e' = e
    · subst h
      simp
    · simp [h]
  have hR : ∀ b : AL e, Commute (S.linkEmb e b)
      (MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise (Function.update y e 1)) :=
    fun b ↦ MonoidHom.commute_noncommPiCoprod_apply S.linkUnitHom _ _ fun e' ↦ by
      by_cases h : e' = e
      · subst h
        simp
      · simpa [h] using S.link_commute (Ne.symm h) b _
  have hg : S.gaugeLinks g = S.linkEmb e (y e) *
      MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise (Function.update y e 1) := by
    change MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise y = _
    conv_lhs => rw [hsplit]
    rw [map_mul, MonoidHom.noncommPiCoprod_mulSingle, linkUnitHom_apply]
  have hye : y e = S.linkAct e g := rfl
  rw [hg, mul_assoc, ← (hR a).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hye,
    conjAlgEquiv_apply]
  simp [mul_assoc]

end Links

section MatterPart

variable [Fintype V]

/-- The part of a gauge transformation acting on the matter. -/
def gaugeMatter : (V → G) →* 𝒜 :=
  (MonoidHom.noncommPiCoprod S.matterUnitHom S.matterUnitHom_pairwise).comp
    (MonoidHom.pi S.matterAct)

theorem commute_linkEmb_gaugeMatter (g : V → G) (e : E) (a : AL e) :
    Commute (S.linkEmb e a) (S.gaugeMatter g) :=
  MonoidHom.commute_noncommPiCoprod_apply S.matterUnitHom (hcomm := S.matterUnitHom_pairwise) _ _
    fun v ↦ S.link_matter_commute e v a _

theorem gaugeMatter_mul_matterEmb (g : V → G) (v : V) (a : AM v) :
    S.gaugeMatter g * S.matterEmb v a =
      S.matterEmb v (conjAlgEquiv 𝕜 (S.matterAct v g) a) * S.gaugeMatter g := by
  classical
  set y : ∀ v, (AM v)ˣ := MonoidHom.pi S.matterAct g with hy
  have hsplit : y = Pi.mulSingle v (y v) * Function.update y v 1 := by
    funext v'
    by_cases h : v' = v
    · subst h
      simp
    · simp [h]
  have hR : ∀ b : AM v, Commute (S.matterEmb v b)
      (MonoidHom.noncommPiCoprod S.matterUnitHom S.matterUnitHom_pairwise
        (Function.update y v 1)) :=
    fun b ↦ MonoidHom.commute_noncommPiCoprod_apply S.matterUnitHom _ _ fun v' ↦ by
      by_cases h : v' = v
      · subst h
        simp
      · simpa [h] using S.matter_commute (Ne.symm h) b _
  have hg : S.gaugeMatter g = S.matterEmb v (y v) *
      MonoidHom.noncommPiCoprod S.matterUnitHom S.matterUnitHom_pairwise
        (Function.update y v 1) := by
    change MonoidHom.noncommPiCoprod S.matterUnitHom S.matterUnitHom_pairwise y = _
    conv_lhs => rw [hsplit]
    rw [map_mul, MonoidHom.noncommPiCoprod_mulSingle, matterUnitHom_apply]
  have hyv : y v = S.matterAct v g := rfl
  rw [hg, mul_assoc, ← (hR a).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hyv,
    conjAlgEquiv_apply]
  simp [mul_assoc]

end MatterPart

section Unit

/-! ### Units acting on the links as a gauge transformation

On a finite lattice these are the gauge transformations `LGT.GaugeSystem.gauge`. On an infinite
lattice the product over all links does not exist in the algebra of observables, but there may be
units that act on every link algebra as a gauge transformation does
(`LGT.GaugeSystem.tensorGauge`). -/

variable {w : 𝒜ˣ} {g : V → G}

theorem mapMatrix_conj_linkEmb
    (hw : ∀ e a, conjAlgEquiv 𝕜 w (S.linkEmb e a) =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a)) (e : E) (M : Matrix n n (AL e)) :
    (conjAlgEquiv 𝕜 w).mapMatrix ((S.linkEmb e).mapMatrix M) =
      (S.linkEmb e).mapMatrix ((conjAlgEquiv 𝕜 (S.linkAct e g)).mapMatrix M) := by
  ext i j
  exact hw e (M i j)

/-- A unit acting on the links as the gauge transformation `g` sends `U` to
`D(g(src))⁻¹ U D(g(dst))`. -/
theorem conj_U
    (hw : ∀ e a, conjAlgEquiv 𝕜 w (S.linkEmb e a) =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a)) (e : E) :
    (conjAlgEquiv 𝕜 w).mapMatrix (S.U e) =
      liftMatrix 𝒜 (D (g (Λ.src e))⁻¹) * S.U e * liftMatrix 𝒜 (D (g (Λ.dst e))) := by
  rw [U, S.mapMatrix_conj_linkEmb hw, linkAct_apply, (S.link e).leftRight_U, map_mul, map_mul,
    mapMatrix_liftMatrix, mapMatrix_liftMatrix]

/-- A unit acting on the links as the gauge transformation `g` sends `U⁻¹` to
`D(g(dst))⁻¹ U⁻¹ D(g(src))`. -/
theorem conj_Urev
    (hw : ∀ e a, conjAlgEquiv 𝕜 w (S.linkEmb e a) =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a)) (e : E) :
    (conjAlgEquiv 𝕜 w).mapMatrix (S.Urev e) =
      liftMatrix 𝒜 (D (g (Λ.dst e))⁻¹) * S.Urev e * liftMatrix 𝒜 (D (g (Λ.src e))) := by
  rw [Urev, S.mapMatrix_conj_linkEmb hw, linkAct_apply, (S.link e).leftRight_Urev, map_mul,
    map_mul, mapMatrix_liftMatrix, mapMatrix_liftMatrix]

end Unit

section Gauge

variable [Fintype V] [Fintype E]

theorem commute_gaugeLinks_gaugeMatter (g h : V → G) :
    Commute (S.gaugeLinks g) (S.gaugeMatter h) :=
  MonoidHom.commute_noncommPiCoprod_apply S.matterUnitHom (hcomm := S.matterUnitHom_pairwise) _ _
    fun v ↦ (S.commute_matterEmb_gaugeLinks g v _).symm

/-- A gauge transformation as an observable. -/
def gaugeHom : (V → G) →* 𝒜 :=
  (S.gaugeLinks.noncommCoprod S.gaugeMatter S.commute_gaugeLinks_gaugeMatter).comp
    ((MonoidHom.id (V → G)).prod (MonoidHom.id (V → G)))

/-- The gauge group `V → G` acting by units of the algebra of observables: the transformation
`g` is the product of the left translations by `g (src e)` and the right translations by
`g (dst e)` on the links `e` and of the matter transformations by `g v` at the vertices `v`.
Source: arXiv:1409.3085v2, `gaugetr`, lines 356–358. -/
def gauge : (V → G) →* 𝒜ˣ :=
  S.gaugeHom.toHomUnits

theorem coe_gauge (g : V → G) : (S.gauge g : 𝒜) = S.gaugeLinks g * S.gaugeMatter g :=
  rfl

/-- A gauge transformation acts on the operators of a link through the left translation at its
source and the right translation at its target. -/
theorem conj_gauge_linkEmb (g : V → G) (e : E) (a : AL e) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.linkEmb e a) =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a) := by
  refine conjAlgEquiv_eq_of_mul_eq ?_
  rw [coe_gauge, mul_assoc, ← (S.commute_linkEmb_gaugeMatter g e a).eq, ← mul_assoc,
    gaugeLinks_mul_linkEmb, mul_assoc]

/-- A gauge transformation acts on the matter operators of a vertex through the matter
transformation at that vertex. -/
theorem conj_gauge_matterEmb (g : V → G) (v : V) (a : AM v) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.matterEmb v a) =
      S.matterEmb v (conjAlgEquiv 𝕜 (S.matterAct v g) a) := by
  refine conjAlgEquiv_eq_of_mul_eq ?_
  rw [coe_gauge, mul_assoc, gaugeMatter_mul_matterEmb, ← mul_assoc,
    ← (S.commute_matterEmb_gaugeLinks g v _).eq, mul_assoc]

/-- An operator of a link that commutes with the translations of that link is gauge invariant:
electric terms are gauge invariant. Source: arXiv:1409.3085v2, line 407. -/
theorem conj_gauge_linkEmb_of_mem_invariants (g : V → G) (e : E) {a : AL e}
    (ha : a ∈ (S.link e).invariants) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.linkEmb e a) = S.linkEmb e a := by
  rw [conj_gauge_linkEmb, linkAct_apply,
    conjAlgEquiv_apply_of_commute ((S.link e).commute_leftRight_of_mem_invariants ha _)]

/-- A matter operator that commutes with the gauge action at its vertex is gauge invariant: mass
terms are gauge invariant. -/
theorem conj_gauge_matterEmb_of_mem_invariants (g : V → G) (v : V) {a : AM v}
    (ha : a ∈ (S.matter v).invariants) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.matterEmb v a) = S.matterEmb v a := by
  rw [conj_gauge_matterEmb, matterAct_apply,
    conjAlgEquiv_apply_of_commute ((S.matter v).mem_invariants_iff.mp ha _)]

/-- Under the gauge transformation `g`, `U ↦ D(g(src))⁻¹ U D(g(dst))`.
Source: arXiv:1409.3085v2, line 362. -/
theorem conj_gauge_U (g : V → G) (e : E) :
    (conjAlgEquiv 𝕜 (S.gauge g)).mapMatrix (S.U e) =
      liftMatrix 𝒜 (D (g (Λ.src e))⁻¹) * S.U e * liftMatrix 𝒜 (D (g (Λ.dst e))) :=
  S.conj_U (S.conj_gauge_linkEmb g) e

/-- Under the gauge transformation `g`, `U⁻¹ ↦ D(g(dst))⁻¹ U⁻¹ D(g(src))`. -/
theorem conj_gauge_Urev (g : V → G) (e : E) :
    (conjAlgEquiv 𝕜 (S.gauge g)).mapMatrix (S.Urev e) =
      liftMatrix 𝒜 (D (g (Λ.dst e))⁻¹) * S.Urev e * liftMatrix 𝒜 (D (g (Λ.src e))) :=
  S.conj_Urev (S.conj_gauge_linkEmb g) e

end Gauge

end GaugeSystem

end LGT
