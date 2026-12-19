/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonLine

/-!
# Transporting a gauge system along an algebra homomorphism

The defining properties of a gauge system are commutation relations between the embedded link
and matter operators, which every algebra homomorphism preserves. So a gauge system in `𝒜` and an
algebra homomorphism `φ : 𝒜 → 𝒜'` give a gauge system in `𝒜'`, with the same link and matter
structures and the embeddings composed with `φ`. Its link variables and Wilson lines are the
images under `φ` of those of the original system.

The main use is the passage from operators on a tensor product of finite-dimensional spaces to
their matrices in a product basis, `LinearMap.toMatrixAlgEquiv`, where the matrix exponential and
the operator norm are available.

## Main definitions

* `LGT.GaugeSystem.map` — the gauge system transported along an algebra homomorphism.

## Main results

* `LGT.GaugeSystem.map_U`, `LGT.GaugeSystem.map_Urev`, `LGT.GaugeSystem.map_wilsonLine` — the
  link variables and Wilson lines of the transported system are the images of the original
  ones.
* `LGT.GaugeSystem.coe_map_gauge` — so are its gauge transformations.
-/

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 𝒜' : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] [Ring 𝒜'] [Algebra 𝕜 𝒜']
  (S : GaugeSystem Λ D AL AM 𝒜) (φ : 𝒜 →ₐ[𝕜] 𝒜')

/-- **A gauge system transported along an algebra homomorphism** `φ`: the same link and matter
structures, with the embeddings followed by `φ`. -/
def map : GaugeSystem Λ D AL AM 𝒜' where
  linkEmb e := φ.comp (S.linkEmb e)
  matterEmb v := φ.comp (S.matterEmb v)
  link := S.link
  matter := S.matter
  link_commute _ _ h a b := (S.link_commute h a b).map φ
  matter_commute _ _ h a b := (S.matter_commute h a b).map φ
  link_matter_commute e v a b := (S.link_matter_commute e v a b).map φ

@[simp]
theorem map_linkEmb (e : E) (a : AL e) : (S.map φ).linkEmb e a = φ (S.linkEmb e a) :=
  rfl

@[simp]
theorem map_matterEmb (v : V) (a : AM v) : (S.map φ).matterEmb v a = φ (S.matterEmb v a) :=
  rfl

@[simp]
theorem map_link (e : E) : (S.map φ).link e = S.link e :=
  rfl

@[simp]
theorem map_matter (v : V) : (S.map φ).matter v = S.matter v :=
  rfl

theorem map_U (e : E) : (S.map φ).U e = φ.mapMatrix (S.U e) :=
  rfl

theorem map_Urev (e : E) : (S.map φ).Urev e = φ.mapMatrix (S.Urev e) :=
  rfl

/-- The Wilson lines of the transported system are the images of the original ones. -/
theorem map_wilsonLine : ∀ {x y : V} (p : Λ.Path x y),
    (S.map φ).wilsonLine p = φ.mapMatrix (S.wilsonLine p)
  | _, _, .nil _ => by simp [wilsonLine_nil]
  | _, _, .forward e p => by rw [wilsonLine_forward, wilsonLine_forward, map_mul, map_U,
      map_wilsonLine p]
  | _, _, .backward e p => by rw [wilsonLine_backward, wilsonLine_backward, map_mul, map_Urev,
      map_wilsonLine p]

section Gauge

/-- The link part of a gauge transformation of the transported system is the image of that of
the original system. -/
theorem map_gaugeLinks [Fintype E] (g : V → G) : (S.map φ).gaugeLinks g = φ (S.gaugeLinks g) :=
  (DFunLike.congr_fun (MonoidHom.comp_noncommPiCoprod (ϕ := S.linkUnitHom)
    (hcomm := S.linkUnitHom_pairwise) (f := (φ : 𝒜 →* 𝒜')) (S.map φ).linkUnitHom_pairwise)
    (MonoidHom.pi S.linkAct g)).symm

/-- The matter part of a gauge transformation of the transported system is the image of that of
the original system. -/
theorem map_gaugeMatter [Fintype V] (g : V → G) :
    (S.map φ).gaugeMatter g = φ (S.gaugeMatter g) :=
  (DFunLike.congr_fun (MonoidHom.comp_noncommPiCoprod (ϕ := S.matterUnitHom)
    (hcomm := S.matterUnitHom_pairwise) (f := (φ : 𝒜 →* 𝒜')) (S.map φ).matterUnitHom_pairwise)
    (MonoidHom.pi S.matterAct g)).symm

/-- **The gauge transformations of the transported system are the images of the original
ones.** -/
theorem coe_map_gauge [Fintype V] [Fintype E] (g : V → G) :
    ((S.map φ).gauge g : 𝒜') = φ (S.gauge g) := by
  rw [coe_gauge, coe_gauge, map_mul, map_gaugeLinks, map_gaugeMatter]

end Gauge

end GaugeSystem

end LGT
