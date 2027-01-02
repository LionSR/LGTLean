/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirLift
import LGTLean.Models.SU3Vertex.LoopSectors

/-!
# A sector as the sum of the kernel of the seventh Casimir operator and the image of `T_B† T_A†`

Let `C_T = (T_A T_B)† T_A T_B` be the seventh Casimir operator of a trivalent `SU(3)` vertex.
Consider a sector of dimension `n + 2`; its label is `Q.weight (n + 1) t s`, where the `LoopChain`
`Q` records the numbers of links that remain after removing all complete circuits, `n + 1` is the
number of complete circuits and `t` the number of unpaired determinants of species `s`.

The map `Q.lift s n t`, given by `T_B† T_A†` on the combinations of the `n + 1` kets of the chain
with one circuit less, followed by the exchange of the species if `s = true`, is injective with
values in this sector. Let `z ≠ 0` be a vector of the sector with `C_T z = 0`. Since
`T_A T_B z = 0`, the image of the map is orthogonal to `z`, and by dimension

  `(c, v) ↦ c z + Q.lift s n t v`

is a linear isomorphism of `ℂ × ℂ^(n+1)` with the sector.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.splitEquiv`: this isomorphism.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.zero_mode`: a vector `z` exists.
* `LGT.SU3Vertex.LoopChart.LoopChain.lift_orthogonal`: the image of `T_B† T_A†` is orthogonal to the
  kernel of `C_T`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The sector contains a nonzero vector annihilated by the seventh Casimir operator. -/
theorem zero_mode :
    ∃ z ∈ sector (Q.weight (n + 1) t s), z ≠ 0 ∧ seventhCasimir z = 0 := by
  apply exists_seventhCasimir_eq_zero
  intro he
  have hh := Q.dimension (n + 1) t s
  rw [he, finrank_bot] at hh
  omega

variable {Q s n t} {z : Fock}

/-- The image of the map `lift` is orthogonal to the vectors `z` of the sector with `C_T z = 0`. -/
theorem lift_orthogonal (hz : z ∈ sector (Q.weight (n + 1) t s))
    (he : seventhCasimir z = 0) (v : Fin (n + 1) → ℂ) : ⟪Q.lift s n t v, z⟫_ℂ = 0 := by
  have hh := sector_le_harmonic _ hz
  rw [lift_create, inner_tripleCreate true hh,
    inner_tripleCreate false (tripleAnnihilate_mem_harmonic true hh),
    (seventhCasimir_eq_zero_iff hh).mp he, inner_zero_right]

/-- The linear map `(c, v) ↦ c z + Q.lift s n t v` to the sector, for a vector `z` of the sector. -/
def supplement (hz : z ∈ sector (Q.weight (n + 1) t s)) :
    ℂ × (Fin (n + 1) → ℂ) →ₗ[ℂ] sector (Q.weight (n + 1) t s) where
  toFun w := ⟨w.1 • z + Q.lift s n t w.2,
    add_mem (Submodule.smul_mem _ _ hz) (Q.lift_mem _ _ _ _)⟩
  map_add' a b := by
    apply Subtype.ext
    change (a.1 + b.1) • z + Q.lift s n t (a.2 + b.2) = _
    rw [add_smul, map_add, add_add_add_comm]
    rfl
  map_smul' c a := by
    apply Subtype.ext
    change (c * a.1) • z + Q.lift s n t (c • a.2) = c • (a.1 • z + Q.lift s n t a.2)
    rw [mul_smul, map_smul, smul_add]

theorem supplement_apply (hz : z ∈ sector (Q.weight (n + 1) t s))
    (w : ℂ × (Fin (n + 1) → ℂ)) :
    (supplement hz w : Fock) = w.1 • z + Q.lift s n t w.2 := rfl

/-- The map `(c, v) ↦ c z + Q.lift s n t v` is bijective if `z ≠ 0` and `C_T z = 0`. -/
theorem supplement_bijective (hz : z ∈ sector (Q.weight (n + 1) t s))
    (hn : z ≠ 0) (he : seventhCasimir z = 0) :
    Function.Bijective (supplement hz) := by
  have hi : Function.Injective (supplement hz) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, v⟩ h
    have hu : c • z + Q.lift s n t v = 0 := congrArg Subtype.val h
    have hp := congrArg (fun a ↦ ⟪a, z⟫_ℂ) hu
    simp only [inner_add_left, inner_smul_left, lift_orthogonal hz he, add_zero,
      inner_zero_left] at hp
    have hc : c = 0 := by
      simpa using (mul_eq_zero.mp hp).resolve_right (mt inner_self_eq_zero.mp hn)
    rw [hc, zero_smul, zero_add] at hu
    have hv := Q.lift_injective s n t (hu.trans (map_zero _).symm)
    rw [hc, hv]
    rfl
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin, Q.dimension, add_comm]

/-- The isomorphism `(c, v) ↦ c z + Q.lift s n t v` of `ℂ × ℂ^(n+1)` with the sector, for `z ≠ 0`
with `C_T z = 0`. -/
def splitEquiv (hz : z ∈ sector (Q.weight (n + 1) t s))
    (hn : z ≠ 0) (he : seventhCasimir z = 0) :
    (ℂ × (Fin (n + 1) → ℂ)) ≃ₗ[ℂ] sector (Q.weight (n + 1) t s) :=
  LinearEquiv.ofBijective _ (supplement_bijective hz hn he)

end LoopChain

end LGT.SU3Vertex.LoopChart

end
