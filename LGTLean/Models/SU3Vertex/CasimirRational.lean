/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirKrylov
import LGTLean.Models.SU3Vertex.RationalOverlaps

/-!
# The seventh Casimir operator preserves rational coefficients

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. The subring `ratPoly` consists of the polynomials with rational coefficients.
It contains the naive kets, because the irreducible creation operators preserve it. This file proves
the same for the irreducible annihilation operators, hence for the seventh Casimir operator
`C_T = (T_A T_B)† T_A T_B`, and deduces that the vectors `C_T ^ (i / 4) ψ_{i % 4}` obtained from the
first four kets `ψ_j` of a sector (`casimirKrylov`) have rational coefficients.

A polynomial with rational coefficients in the span of linearly independent polynomials with
rational coefficients has rational coordinates, without an assumption of orthogonality: the
coordinates solve a linear system with rational overlaps. So the matrix of `C_T` in the basis
`casimirKrylov` is rational.

## Main results

* `LGT.SU3Vertex.seventhCasimir_mem_ratPoly`: `C_T` preserves the polynomials with rational
  coefficients.
* `LGT.SU3Vertex.exists_rat_coordinates`: rational coordinates.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The irreducible annihilation operators preserve the polynomials with rational coefficients. -/
theorem annihilate_mem_ratPoly (s : Bool) (I c : Fin 3) {p : Fock} (hp : p ∈ ratPoly) :
    annihilate s I c p ∈ ratPoly := by
  simp only [annihilate, trace, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.sum_apply, Derivation.coeFn_coe]
  refine sub_mem (pderiv_mem_ratPoly _ hp) (mul_mem (X_mem_ratPoly _) (sum_mem fun i _ ↦ ?_))
  exact pderiv_mem_ratPoly _ (pderiv_mem_ratPoly _ (legScale_mem_ratPoly I 1 hp))

/-- The determinants `T_A`, `T_B` preserve the polynomials with rational coefficients. -/
theorem tripleAnnihilate_mem_ratPoly (s : Bool) {p : Fock} (hp : p ∈ ratPoly) :
    tripleAnnihilate s p ∈ ratPoly := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine sum_mem fun τ _ ↦ ?_
  rw [smul_eq_C_mul, map_intCast]
  exact mul_mem (intCast_mem _ _) (annihilate_mem_ratPoly _ _ _ (annihilate_mem_ratPoly _ _ _
    (annihilate_mem_ratPoly _ _ _ hp)))

/-- The seventh Casimir operator preserves the polynomials with rational coefficients. -/
theorem seventhCasimir_mem_ratPoly {p : Fock} (hp : p ∈ ratPoly) :
    seventhCasimir p ∈ ratPoly := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  exact tripleCreate_mem_ratPoly true (tripleCreate_mem_ratPoly false
    (tripleAnnihilate_mem_ratPoly false (tripleAnnihilate_mem_ratPoly true hp)))

/-- The powers of the seventh Casimir operator applied to naive kets have rational coefficients. -/
theorem casimirKrylov_mem_ratPoly (s : Bool) (t a b c d e f i : ℕ) :
    casimirKrylov s t a b c d e f i ∈ ratPoly :=
  pow_apply_mem_ratPoly (fun _ ↦ seventhCasimir_mem_ratPoly) _ (ket_mem_ratPoly _ _ _)

/-- A polynomial with rational coefficients in the span of linearly independent polynomials with
rational coefficients is a combination of them with rational coefficients. -/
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
