/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsFourier
import LGTLean.Realization.SU2Characters
import LGTLean.Realization.SU2RegularRep

/-!
# The electric energy of the irreducible representations of `SU(2)`

The irreducible representations of `SU(2)` are the Wigner matrices `D^{J/2}`, `J = 0, 1, 2, …`
(`LGT.SU2Irreps.wignerFamily`). Their characters are the polynomials `S_J(tr g)` in the trace of the
defining representation (`LGT.RepFunctions.trace_wigner`), for which the electric energy is known
(`LGT.RepFunctions.casimir_spinCharacter`). Therefore the quadratic Casimir operator has the value
`j (j + 1) = J (J + 2) / 4` on the whole representation of spin `j = J / 2`
(`LGT.RepFunctions.casimir_mul_leftAverage_wignerFamily`).

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, line 559, for the values
`j (j + 1)`, without proof.
-/

open Matrix MeasureTheory Polynomial

noncomputable section

namespace LGT

namespace RepFunctions

open CompactGroup SU2Irreps

/-- `Σ_{a ≤ k} v^{k-a} w^a = S_k(v + w)` for `v w = 1`. -/
theorem sum_pow_mul_pow_eq_chebyshev {v w : ℂ} (h : v * w = 1) (k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), v ^ (k - a) * w ^ a = (Chebyshev.S ℂ k).eval (v + w) := by
  have h1 : ∀ k, ∑ a ∈ Finset.range (k + 2), v ^ (k + 1 - a) * w ^ a =
      v * ∑ a ∈ Finset.range (k + 1), v ^ (k - a) * w ^ a + w ^ (k + 1) := fun k ↦ by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)), pow_succ]
    ring
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Finset.sum_range_succ]
  | more k h2 h3 =>
    rw [h1, h3]
    rw [h1, h2] at h3
    have h4 : (Chebyshev.S ℂ ((k + 2 : ℕ) : ℤ)).eval (v + w) =
        (v + w) * (Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).eval (v + w) -
          (Chebyshev.S ℂ (k : ℤ)).eval (v + w) := by
      push_cast
      rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
    rw [h4, pow_succ]
    linear_combination w * h3 - (Chebyshev.S ℂ (k : ℤ)).eval (v + w) * h

/-- **The character of spin `J / 2` is `S_J(tr g)`.** -/
theorem trace_wigner (J : ℕ) (g : SU2) :
    (wigner J g).trace = (spinCharacter J).val g := by
  obtain ⟨V, θ, hV, hV', hg⟩ := exists_eq_conj_diagonal_exp g.property.1
  have hdet : g.val.det = 1 := g.property.2
  have h1 : ∀ A B C : Matrix (Fin 2) (Fin 2) ℂ, C * A = 1 →
      (wigner J (A * B * C)).trace = (wigner J B).trace := fun A B C h ↦ by
    rw [wigner_mul, trace_mul_comm, ← wigner_mul, ← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [spinCharacter_apply]
  change (wigner J g.val).trace = (Chebyshev.S ℂ J).eval g.val.trace
  rw [hg, det_conj_diagonal hV', Fin.prod_univ_two] at hdet
  rw [hg, h1 _ _ _ hV, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal,
    Fin.sum_univ_two, ← sum_pow_mul_pow_eq_chebyshev hdet, Matrix.trace,
    Finset.sum_range fun a ↦ Complex.exp (θ 0 * Complex.I) ^ (J - a) *
      Complex.exp (θ 1 * Complex.I) ^ a]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [diag_apply, wigner_diagonal]; simp

-- Use the subtype measurable space in which `SU2Irreps.haarSU2` is defined.
attribute [local instance high] Subtype.instMeasurableSpace

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))}

/-- **The electric energy of the representation of spin `j = J / 2` is `j (j + 1)`.** -/
theorem casimir_mul_leftAverage_wignerFamily (hT : IsColourBasis T) (J : ℕ) :
    casimir T * leftAverage haarSU2 continuous_specialUnitaryHom (isotypicCoeff wignerFamily J) =
      ((J * (J + 2) / 4 : ℝ) : ℂ) •
        leftAverage haarSU2 continuous_specialUnitaryHom (isotypicCoeff wignerFamily J) := by
  have hU : ∀ g, specialUnitaryHom (Fin 2) g ∈ unitaryGroup (Fin 2) ℂ := fun g ↦ g.property.1
  have hinj : Function.Injective (specialUnitaryHom (Fin 2)) := Subtype.val_injective
  choose F hF using fun a : Fin (J + 1) ↦ exists_val_eq_star_rep haarSU2
    continuous_specialUnitaryHom wignerFamily hU hinj J a a
  have h1 : spinCharacter J = ∑ a, F a := ext fun g ↦ by
    have h2 : (spinCharacter J).val g⁻¹ = (spinCharacter J).val g := by
      rw [spinCharacter_apply, spinCharacter_apply, trace_specialUnitaryHom_inv]
    rw [← h2, ← trace_wigner, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦
      (map_inv_apply_eq_star (wignerHom J) (wignerHom_mem_unitaryGroup J g) a a).trans (hF a g).symm
  refine casimir_mul_leftAverage_of_apply _ _ _ hU hinj hT (f := spinCharacter J) (fun h ↦ ?_) ?_
    (casimir_spinCharacter hT J)
  · have h2 := congrArg (fun f ↦ f.val 1) h
    simp only [← trace_wigner] at h2
    change (wigner J 1).trace = 0 at h2
    rw [wigner_one, trace_one, Fintype.card_fin] at h2
    exact Nat.cast_ne_zero.2 J.succ_ne_zero h2
  · rw [h1, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      leftAverage_isotypicCoeff_of_val_eq _ _ wignerFamily (hF a)

end RepFunctions

end LGT

end
