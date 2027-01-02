/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.FallingPowers

/-!
# The numerator of the two annihilators has degree twelve in the exponents

## Setting

For seven exponents `u : Fin 7 → ℕ` let `m(u)` (`bareKet s u`) be the product of powers of the
pairings `N_{01}, N_{12}, N_{20}, N_{10}, N_{21}, N_{02}` and of the determinant of species `s`, in
the Fock space of the trivalent `SU(3)` vertex. The polynomial `ketNumerator s u` is `T_A T_B m(u)`
with the denominators cleared. Each of the six annihilators in it is a derivative times a number of
degree one in `u`, minus a boson times the operator `trace I`, which has two derivatives.

Let `E = evalChain s r` be the evaluation at the point at which the bosons of species `s` form the
identity matrix, `N_{01}` has the value `r`, the other pairings of different legs have the value
one, and the traces `N_{II}` vanish.

## Main results

`HasJet E v d x` says that `E (∂_l x(u)) = v(u) P_l(u)` with polynomials `P_l` with rational
coefficients of degree at most `d + |l|`, for all lists `l` of variables.

* `LGT.SU3Vertex.jet_bareKet`: `HasJet E v 0 m` with `v(u) = r^{u₀}`, for rational `r ≠ 0`.
* `LGT.SU3Vertex.HasJet.removeDet`: a determinant of three annihilators adds at most six to `d`,
  two for each.
* `LGT.SU3Vertex.jet_ketNumerator`: `HasJet E v 12 (ketNumerator s)`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {s : Bool} {r : ℚ}

/-- The pairings `N_{IJ}` have rational coefficients. -/
theorem pair_mem_ratPoly (I J : Fin 3) : pair false I J ∈ ratPoly :=
  sum_mem fun _ _ ↦ mul_mem (X_mem_ratPoly _) (X_mem_ratPoly _)

/-- The determinants of the bosons of one species have rational coefficients. -/
theorem triple_mem_ratPoly (s : Bool) : triple s ∈ ratPoly := by
  refine sum_mem fun _ _ ↦ ?_
  rw [smul_eq_C_mul, map_intCast]
  exact mul_mem (intCast_mem _ _) (mul_mem (X_mem_ratPoly _)
    (mul_mem (X_mem_ratPoly _) (X_mem_ratPoly _)))

/-- For rational `r ≠ 0`, the value of `∂_l m(u)` at the point is `r^{u₀}` times a polynomial in
`u` with rational coefficients of degree at most `|l|`. -/
theorem jet_bareKet (s : Bool) (hr : r ≠ 0) :
    HasJet (evalChain s r) (fun u ↦ (r : ℂ) ^ u 0) 0 (bareKet s) := by
  have hp (I J : Fin 3) (h : I ≠ J) : evalChain s r (pair false I J) ≠ 0 := by
    rw [evalChain_pair, ite_eq_right h]
    split <;> simp [hr]
  have ht : evalChain s r (triple s) = 1 := by
    rw [triple_eq]
    cases s <;> simp [evalChain]
  have hT := jet_power (triple_mem_ratPoly s)
    (show evalChain s r (triple s) ≠ 0 by rw [ht]; exact one_ne_zero) 6
  have h (I J : Fin 3) (h : I ≠ J) (i : Fin 7) :=
    jet_power (pair_mem_ratPoly I J) (hp I J h) i
  have h0 := (h 0 1 (by decide) 0).mul ((h 1 2 (by decide) 1).mul
    ((h 2 0 (by decide) 2).mul ((h 1 0 (by decide) 3).mul ((h 2 1 (by decide) 4).mul
      ((h 0 2 (by decide) 5).mul hT)))))
  have he : bareKet s = fun u ↦
      pair false 0 1 ^ u 0 * (pair false 1 2 ^ u 1 * (pair false 2 0 ^ u 2 *
        (pair false 1 0 ^ u 3 * (pair false 2 1 ^ u 4 * (pair false 0 2 ^ u 5 *
          triple s ^ u 6))))) := by
    funext u
    simp [bareKet, ketProduct, links, quanta]
  rw [he]
  simpa [evalChain_pair, ht] using h0

/-- A fixed polynomial with rational coefficients has the property `HasJet` with degree zero and
factor one. -/
theorem jet_constant {p : Fock} (hp : p ∈ ratPoly) (s : Bool) (r : ℚ) :
    HasJet (evalChain s r) (fun _ ↦ 1) 0 (fun _ ↦ p) := by
  intro l
  have hn : differentiate l p ∈ ratPoly := by
    induction l generalizing p with
    | nil => exact hp
    | cons m l ih => exact ih (pderiv_mem_ratPoly m hp)
  obtain ⟨t, ht⟩ := evalChain_rat s r hn
  simp only [ht]
  exact (HasParam.constant t).mono (Nat.zero_le _)

namespace HasJet

variable {x : KetPowers → Fock} {v : KetPowers → ℂ} {d : ℕ}

/-- The operator `trace I`, a sum of second derivatives, adds two to the degree. -/
theorem trace (hx : HasJet (evalChain s r) v d x) (I : Fin 3) :
    HasJet (evalChain s r) v (d + 2) (fun u ↦ SU3Vertex.trace I (x u)) := by
  simp only [SU3Vertex.trace, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  exact HasJet.sum _ fun c ↦ (hx.deriv (true, I, c)).deriv (false, I, c)

/-- An annihilator with cleared denominator `z(u)`, of degree one in `u`, adds two to the
degree. -/
theorem remove (hx : HasJet (evalChain s r) v d x) (b : Bool) (I c : Fin 3)
    {z : KetPowers → ℂ} (hz : HasParam (fun _ ↦ 1) 1 z) :
    HasJet (evalChain s r) v (d + 2) (fun u ↦ removeBoson b I c (z u) (x u)) := by
  have h := (hx.deriv (b, I, c)).smul hz
  rw [show 1 + (d + 1) = d + 2 by omega] at h
  have ht := (jet_constant (X_mem_ratPoly (!b, I, c)) s r).mul (hx.trace I)
  simp only [one_mul, zero_add] at ht
  exact h.sub ht

/-- A determinant of three annihilators with cleared denominators of degree one in `u` adds six to
the degree. -/
theorem removeDet (hx : HasJet (evalChain s r) v d x) (b : Bool)
    {z : KetPowers → Fin 3 → ℂ} (hz : ∀ I, HasParam (fun _ ↦ 1) 1 (fun u ↦ z u I)) :
    HasJet (evalChain s r) v (d + 6) (fun u ↦ removeTriple b (z u) (x u)) := by
  unfold removeTriple
  refine HasJet.sum _ fun τ ↦ ?_
  have ht := ((hx.remove b 2 (τ 2) (hz 2)).remove b 1 (τ 1) (hz 1)).remove b 0 (τ 0) (hz 0)
  simpa only [Rat.cast_intCast] using ht.scale ((Equiv.Perm.sign τ : ℤ) : ℚ)

end HasJet

/-- **Degree twelve.** For rational `r ≠ 0`, the value of `∂_l (ketNumerator s u)` at the point is
`r^{u₀}` times a polynomial in `u` with rational coefficients of degree at most `12 + |l|`. -/
theorem jet_ketNumerator (s : Bool) (hr : r ≠ 0) :
    HasJet (evalChain s r) (fun u ↦ (r : ℂ) ^ u 0) 12 (ketNumerator s) := by
  have h := (jet_bareKet s hr).removeDet true
    (z := fun u I ↦ legSize u I + 1) HasParam.leg_succ
  exact h.removeDet false (z := fun u I ↦ legSize u I) HasParam.leg

end LGT.SU3Vertex

end
