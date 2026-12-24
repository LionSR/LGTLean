/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeIso
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Gauge-field configurations under isomorphisms of lattices

An isomorphism `φ` of lattices and a homomorphism `α` of gauge groups carry a configuration `g` of
group elements on the links to the configuration with the value `α (g e)` on the image of the link
`e`, and `α (g e)⁻¹` where the isomorphism reverses the orientation of `e`. Gauge transformations
are carried along with the vertices. For a rotation or a translation of a lattice `α` is the
identity; for the charge conjugation of `U(1)` it is the inversion.

## Main definitions

* `LGT.Lattice.Iso.mapConfig` — the image of a configuration.
* `LGT.Lattice.Iso.configEquiv` — the same as a bijection, for an isomorphism of groups.

## Main results

* `LGT.Lattice.Iso.mapConfig_gauge` — the image of a gauge-transformed configuration.
-/

namespace LGT

namespace Lattice

namespace Iso

variable {V E V' E' : Type*} {Λ : Lattice V E} {Λ' : Lattice V' E'} (φ : Λ.Iso Λ')
  {G G' : Type*} [Group G] [Group G']

/-- **The image of a configuration** under an isomorphism of lattices and a homomorphism of gauge
groups: `α (g e)` on the image of the link `e`, inverted where the orientation is reversed. -/
def mapConfig (α : G →* G') (g : E → G) : E' → G' :=
  fun e' ↦ if φ.rev (φ.link.symm e') then (α (g (φ.link.symm e')))⁻¹ else α (g (φ.link.symm e'))

theorem mapConfig_link (α : G →* G') (g : E → G) (e : E) :
    φ.mapConfig α g (φ.link e) = if φ.rev e then (α (g e))⁻¹ else α (g e) := by
  rw [mapConfig, Equiv.symm_apply_apply]

@[simp]
theorem mapConfig_one (α : G →* G') : φ.mapConfig α 1 = 1 := by
  funext e'
  simp [mapConfig]

/-- **The image of a gauge-transformed configuration** is the image transformed by the image of the
gauge transformation. -/
theorem mapConfig_gauge (α : G →* G') (k : V → G) (g : E → G) :
    φ.mapConfig α (fun e ↦ k (Λ.src e) * g e * (k (Λ.dst e))⁻¹) =
      fun e' ↦ α (k (φ.vertex.symm (Λ'.src e'))) * φ.mapConfig α g e' *
        (α (k (φ.vertex.symm (Λ'.dst e'))))⁻¹ := by
  funext e'
  obtain ⟨e, rfl⟩ := φ.link.surjective e'
  rw [mapConfig_link, mapConfig_link, φ.src_link, φ.dst_link, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  cases φ.rev e <;> simp [mul_assoc]

/-- **The bijection of the configurations** given by an isomorphism of lattices and an isomorphism
of gauge groups. -/
@[simps! apply]
def configEquiv (α : G ≃* G') : (E → G) ≃ (E' → G') where
  toFun := φ.mapConfig α
  invFun g' e := if φ.rev e then (α.symm (g' (φ.link e)))⁻¹ else α.symm (g' (φ.link e))
  left_inv g := by
    funext e
    beta_reduce
    rw [mapConfig_link]
    cases h : φ.rev e <;> simp
  right_inv g' := by
    funext e'
    obtain ⟨e, rfl⟩ := φ.link.surjective e'
    rw [mapConfig_link]
    cases h : φ.rev e <;> simp [h]

theorem configEquiv_symm_apply (α : G ≃* G') (g' : E' → G') (e : E) :
    (φ.configEquiv α).symm g' e =
      if φ.rev e then (α.symm (g' (φ.link e)))⁻¹ else α.symm (g' (φ.link e)) :=
  rfl

end Iso

end Lattice

end LGT
