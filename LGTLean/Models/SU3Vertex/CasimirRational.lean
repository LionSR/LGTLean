/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirKrylov
import LGTLean.Models.SU3Vertex.RationalOverlaps

/-!
# Exact rational arithmetic for the seventh Casimir

The annihilation operators, like the creation operators, preserve the rational
form. This gives rational coordinates in any basis of rational polynomials,
including a nonorthogonal block Krylov basis.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

theorem annihilate_mem_ratPoly (s : Bool) (I c : Fin 3) {p : Fock} (hp : p ∈ ratPoly) :
    annihilate s I c p ∈ ratPoly := by
  simp only [annihilate, trace, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.sum_apply, Derivation.coeFn_coe]
  refine sub_mem (pderiv_mem_ratPoly _ hp) (mul_mem (X_mem_ratPoly _) (sum_mem fun i _ ↦ ?_))
  exact pderiv_mem_ratPoly _ (pderiv_mem_ratPoly _ (legScale_mem_ratPoly I 1 hp))

theorem tripleAnnihilate_mem_ratPoly (s : Bool) {p : Fock} (hp : p ∈ ratPoly) :
    tripleAnnihilate s p ∈ ratPoly := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine sum_mem fun τ _ ↦ ?_
  rw [smul_eq_C_mul, map_intCast]
  exact mul_mem (intCast_mem _ _) (annihilate_mem_ratPoly _ _ _ (annihilate_mem_ratPoly _ _ _
    (annihilate_mem_ratPoly _ _ _ hp)))

theorem seventhCasimir_mem_ratPoly {p : Fock} (hp : p ∈ ratPoly) :
    seventhCasimir p ∈ ratPoly := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  exact tripleCreate_mem_ratPoly true (tripleCreate_mem_ratPoly false
    (tripleAnnihilate_mem_ratPoly false (tripleAnnihilate_mem_ratPoly true hp)))

theorem casimirKrylov_mem_ratPoly (s : Bool) (t a b c d e f i : ℕ) :
    casimirKrylov s t a b c d e f i ∈ ratPoly :=
  pow_apply_mem_ratPoly (fun _ ↦ seventhCasimir_mem_ratPoly) _ (ket_mem_ratPoly _ _ _)

theorem exists_rat_coordinates {n : ℕ} {b : Fin n → Fock} (hi : LinearIndependent ℂ b)
    (hb : ∀ i, b i ∈ ratPoly) {p : Fock} (hp : p ∈ ratPoly)
    (h : p ∈ Submodule.span ℂ (Set.range b)) : ∃ c : Fin n → ℚ, p = ∑ i, (c i : ℂ) • b i := by
  choose v hv using fun i ↦ exists_rat_inner (hb i) hp
  obtain ⟨c, hc⟩ := exists_rat_combination hi (fun i j ↦ exists_rat_inner (hb i) (hb j)) v
  let y := p - ∑ i, (c i : ℂ) • b i
  have hy : y ∈ Submodule.span ℂ (Set.range b) :=
    Submodule.sub_mem _ h (sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  suffices hh : ∀ z ∈ Submodule.span ℂ (Set.range b), ⟪z, y⟫_ℂ = 0 from
    ⟨c, sub_eq_zero.mp (inner_self_eq_zero.mp (hh y hy))⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    unfold y
    rw [inner_sub_right, hv, hc, sub_self]
  | zero => exact inner_zero_left _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul r _ _ hz => rw [inner_smul_left, hz, mul_zero]

end LGT.SU3Vertex

end
