/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDoubleSurface
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Example: the quantum double of `D₃` on the surface of genus two

The magnetic limit of the pure `D₃` gauge theory on the one-vertex cellulation of the closed
orientable surface of genus two, the octagon with its sides identified in the pattern
`a₁ b₁ a₁⁻¹ b₁⁻¹ a₂ b₂ a₂⁻¹ b₂⁻¹`. By
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface` the dimension of its gauge-invariant
ground space is the number of quadruples `(a₁, b₁, a₂, b₂)` in `D₃` with
`⁅a₁, b₁⁆ ⁅a₂, b₂⁆ = 1` up to simultaneous conjugation.

There are `486` such quadruples, the number of homomorphisms from the fundamental group of the
surface to `D₃`, in agreement with Frobenius' formula `|G| Σ_χ (|G| / χ(1))^{2g - 2}`,
`6 (6² + 6² + 3²) = 486`, over the three irreducible characters of `D₃`. They fall into `116`
classes, by Burnside's lemma `(486 + 3 · 16 + 2 · 81) / 6`: the identity fixes every quadruple,
a reflection fixes the `2⁴ = 16` quadruples in its centralizer `ℤ₂`, and a rotation the `3⁴ = 81`
quadruples in its centralizer `ℤ₃`. Both counts are decided here by evaluation.

Sources: Zohar and Burrello, arXiv:1409.3085v2, lines 603–605 (the ground state of the magnetic
Hamiltonian of a finite group is that of Kitaev's quantum double) and lines 645–678 (the group
`D₃`). The degeneracy on a surface of genus two is not stated in the source (Kitaev, Ann. Phys.
303 (2003) 2); here it is computed.

## Main results

* `LGT.D3.card_hom_surfaceGroup_two` — there are `486` homomorphisms from the fundamental group of
  the surface of genus two to `D₃`.
* `LGT.D3.card_surfaceRepClass_two` — they fall into `116` classes up to conjugation.
* `LGT.D3.finrank_quantumDoubleGroundSpace_surface_two` — the gauge-invariant ground space of the
  `D₃` quantum double on the surface of genus two has dimension `116`.
-/

namespace LGT

namespace D3

open QuantumDouble
open scoped commutatorElement

private theorem card_surfaceTuples_conj_eq (k : DihedralGroup 3) :
    Fintype.card {x : Fin 2 → DihedralGroup 3 × DihedralGroup 3 //
      surfaceRelator x = 1 ∧ conjTuple k x = x} =
      ∑ c : DihedralGroup 3,
        Fintype.card {p : DihedralGroup 3 × DihedralGroup 3 //
          ⁅p.1, p.2⁆ = c ∧ k * p.1 * k⁻¹ = p.1 ∧ k * p.2 * k⁻¹ = p.2} *
        Fintype.card {p : DihedralGroup 3 × DihedralGroup 3 //
          ⁅p.1, p.2⁆ = c⁻¹ ∧ k * p.1 * k⁻¹ = p.1 ∧ k * p.2 * k⁻¹ = p.2} := by
  classical
  let e : {x : Fin 2 → DihedralGroup 3 × DihedralGroup 3 //
      surfaceRelator x = 1 ∧ conjTuple k x = x} ≃
      Σ c : DihedralGroup 3,
        {p : DihedralGroup 3 × DihedralGroup 3 //
          ⁅p.1, p.2⁆ = c ∧ k * p.1 * k⁻¹ = p.1 ∧ k * p.2 * k⁻¹ = p.2} ×
        {p : DihedralGroup 3 × DihedralGroup 3 //
          ⁅p.1, p.2⁆ = c⁻¹ ∧ k * p.1 * k⁻¹ = p.1 ∧ k * p.2 * k⁻¹ = p.2} :=
    { toFun x :=
        ⟨⁅(x.val 0).1, (x.val 0).2⁆,
          ⟨x.val 0, rfl, by
            have h0 := congrFun x.property.2 0
            simpa [conjTuple, Prod.ext_iff] using h0⟩,
          ⟨x.val 1, by
            have hr : ⁅(x.val 0).1, (x.val 0).2⁆ * ⁅(x.val 1).1, (x.val 1).2⁆ = 1 := by
              simpa [surfaceRelator, List.ofFn_succ] using x.property.1
            exact eq_inv_of_mul_eq_one_right hr, by
            have h1 := congrFun x.property.2 1
            simpa [conjTuple, Prod.ext_iff] using h1⟩⟩
      invFun y :=
        ⟨Fin.cons y.2.1.val (Fin.cons y.2.2.val finZeroElim),
          by
            simp [surfaceRelator, List.ofFn_succ, y.2.1.property.1, y.2.2.property.1],
          by
            funext i
            fin_cases i
            · simp [conjTuple, y.2.1.property.2.1, y.2.1.property.2.2]
            · simp [conjTuple, y.2.2.property.2.1, y.2.2.property.2.2]⟩
      left_inv x := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      right_inv y := by
        rcases y with ⟨c, ⟨p, hp⟩, ⟨q, hq⟩⟩
        have hc : ⁅p.1, p.2⁆ = c := hp.1
        subst hc
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ Fintype.card_prod _ _

/-- `D₃` has `486` quadruples `(a₁, b₁, a₂, b₂)` with `⁅a₁, b₁⁆ ⁅a₂, b₂⁆ = 1`. -/
theorem card_surfaceTuples_two :
    Nat.card {x : Fin 2 → DihedralGroup 3 × DihedralGroup 3 // surfaceRelator x = 1} = 486 := by
  rw [Nat.card_eq_fintype_card]
  have h1 : Fintype.card {x : Fin 2 → DihedralGroup 3 × DihedralGroup 3 // surfaceRelator x = 1} =
      Fintype.card {x : Fin 2 → DihedralGroup 3 × DihedralGroup 3 //
        surfaceRelator x = 1 ∧ conjTuple (1 : DihedralGroup 3) x = x} :=
    Fintype.card_congr
      { toFun x := ⟨x.val, x.property, conjTuple_one x.val⟩
        invFun x := ⟨x.val, x.property.1⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  rw [h1, card_surfaceTuples_conj_eq]
  decide

/-- **There are `486` homomorphisms from the fundamental group of the surface of genus two to
`D₃`.** -/
theorem card_hom_surfaceGroup_two : Nat.card (SurfaceGroup 2 →* DihedralGroup 3) = 486 := by
  rw [← Nat.card_congr (surfaceTupleEquivHom (DihedralGroup 3) 2), card_surfaceTuples_two]

/-- **`D₃` has `116` quadruples with `⁅a₁, b₁⁆ ⁅a₂, b₂⁆ = 1` up to simultaneous conjugation**, the
homomorphisms from the fundamental group of the surface of genus two to `D₃` up to conjugation: by
Burnside's lemma (`LGT.QuantumDouble.card_surfaceRepClass_mul_card`), six times their number is
the number `696 = 486 + 3 · 16 + 2 · 81` of pairs of an element and a quadruple it commutes with,
factored through the commutator value of the first pair. -/
theorem card_surfaceRepClass_two : Nat.card (SurfaceRepClass (DihedralGroup 3) 2) = 116 := by
  have h : ∑ k : DihedralGroup 3, Fintype.card {x : Fin 2 → DihedralGroup 3 × DihedralGroup 3 //
      surfaceRelator x = 1 ∧ conjTuple k x = x} = 116 * Fintype.card (DihedralGroup 3) := by
    simp_rw [card_surfaceTuples_conj_eq]
    decide
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos
    ((card_surfaceRepClass_mul_card (DihedralGroup 3) 2).trans h)

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜]

/-- **The ground space of the `D₃` quantum double on the surface of genus two has dimension
`116`**, on the one-vertex cellulation by the octagon. Source: arXiv:1409.3085v2, lines 603–605,
for the identification with the quantum double; the degeneracy is computed here. -/
theorem finrank_quantumDoubleGroundSpace_surface_two :
    Module.finrank 𝕜 (GroupElement.quantumDoubleGroundSpace 𝕜 (DihedralGroup 3)
      (surfacePolygon 2) (surfacePlaquettes 2)) = 116 := by
  rw [finrank_quantumDoubleGroundSpace_surface, card_surfaceRepClass_two]

/-- On the surface of genus two, `D₃` has `116` homomorphisms from the fundamental group up to
conjugation: the dimension is `|Hom(π₁(Σ₂), D₃) / D₃|`. -/
theorem card_homConjClass_surfaceGroup_two :
    Nat.card (HomConjClass (DihedralGroup 3) (SurfaceGroup 2)) = 116 := by
  rw [← Nat.card_congr (surfaceRepClassEquivHomConjClass (DihedralGroup 3) 2),
    card_surfaceRepClass_two]

end D3

end LGT
