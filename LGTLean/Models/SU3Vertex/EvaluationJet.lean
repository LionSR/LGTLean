/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.Parametric

/-!
# Derivatives at a point as polynomials in the ket exponents

## Setting

Products of pairings and of a power of a determinant in the Fock space of the trivalent `SU(3)`
vertex have seven exponents `u : Fin 7 → ℕ` (`KetPowers`). Let `E` be the evaluation of polynomials
of the Fock space at a point, and let `x(u)` be a family of such polynomials. `HasParam v d f` says
that `f(u) = v(u) P(u)` for one polynomial `P` with rational coefficients of degree at most `d`.

## Main definitions

* `LGT.SU3Vertex.differentiate`: the partial derivatives along a list of variables.
* `LGT.SU3Vertex.HasJet`: `HasJet E v d x` says that for every list `l` of variables the value
  `E (∂_l x(u))` satisfies `HasParam v (d + |l|)`: each derivative adds at most one to the degree
  in `u`.

## Main results

* `LGT.SU3Vertex.HasJet.mul`: if `x` and `y` have this property for `(v, d)` and `(w, e)`, then
  `x y` has it for `(v w, d + e)`. The proof is an induction on the list with the Leibniz rule.
* `HasJet.deriv`, `HasJet.smul`, `HasJet.sum`: a derivative adds one to the degree, a scalar
  polynomial in `u` of degree `e` adds `e`, and sums preserve the property.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The composition of the partial derivatives along a list of variables, the first one applied
first. -/
def differentiate : List Mode → Module.End ℂ Fock
  | [] => LinearMap.id
  | m :: l => differentiate l ∘ₗ (pderiv m).toLinearMap

@[simp]
theorem differentiate_nil (p : Fock) : differentiate [] p = p := rfl

theorem differentiate_cons (m : Mode) (l : List Mode) (p : Fock) :
    differentiate (m :: l) p = differentiate l (pderiv m p) := rfl

/-- For every list `l` of variables, the value `E (∂_l x(u))` is `v(u)` times one polynomial in `u`
with rational coefficients of total degree at most `d + |l|`. -/
def HasJet (E : Fock →ₐ[ℂ] ℂ) (v : KetPowers → ℂ) (d : ℕ) (x : KetPowers → Fock) : Prop :=
  ∀ l : List Mode, HasParam v (d + l.length) fun u ↦ E (differentiate l (x u))

namespace HasJet

variable {E : Fock →ₐ[ℂ] ℂ} {v w a : KetPowers → ℂ} {d e : ℕ} {x y : KetPowers → Fock}

/-- The values themselves, without derivatives. -/
theorem value (hx : HasJet E v d x) : HasParam v d (fun u ↦ E (x u)) := by
  simpa using hx []

/-- A partial derivative adds at most one to the degree. -/
theorem deriv (hx : HasJet E v d x) (m : Mode) :
    HasJet E v (d + 1) (fun u ↦ pderiv m (x u)) := by
  intro l
  simpa only [differentiate_cons, List.length_cons, Nat.add_right_comm d 1,
    Nat.add_assoc] using hx (m :: l)

theorem sub (hx : HasJet E v d x) (hy : HasJet E v d y) :
    HasJet E v d (fun u ↦ x u - y u) := by
  intro l
  simp only [map_sub]
  exact (hx l).sub (hy l)

/-- A scalar factor that is a polynomial in `u` of degree at most `e` adds at most `e` to the
degree. -/
theorem smul (hx : HasJet E v d x) (ha : HasParam (fun _ ↦ 1) e a) :
    HasJet E v (e + d) (fun u ↦ a u • x u) := by
  intro l
  simpa only [map_smul, smul_eq_mul, one_mul, add_assoc] using ha.mul (hx l)

theorem scale (hx : HasJet E v d x) (a : ℚ) :
    HasJet E v d (fun u ↦ (a : ℂ) • x u) := by
  simpa using hx.smul (HasParam.constant a)

theorem sum {ι : Type*} (S : Finset ι) {f : ι → KetPowers → Fock}
    (hf : ∀ i, HasJet E v d (f i)) : HasJet E v d (fun u ↦ ∑ i ∈ S, f i u) := by
  intro l
  simp only [map_sum]
  exact HasParam.sum S (fun i ↦ hf i l)

/-- **Products.** If `x` has the property for `(v, d)` and `y` for `(w, e)`, then `x y` has it for
`(v w, d + e)`. -/
theorem mul (hx : HasJet E v d x) (hy : HasJet E w e y) :
    HasJet E (fun u ↦ v u * w u) (d + e) (fun u ↦ x u * y u) := by
  intro l
  induction l generalizing x y d e with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, differentiate_nil, map_mul]
    exact hx.value.mul hy.value
  | cons m l ih =>
    simp only [differentiate_cons, Derivation.leibniz, smul_eq_mul, map_add, List.length_cons]
    have h1 := ih hx (hy.deriv m)
    have h2 := ih (hx.deriv m) hy
    rw [show d + (e + 1) + l.length = d + e + (l.length + 1) by omega] at h1
    rw [show d + 1 + e + l.length = d + e + (l.length + 1) by omega] at h2
    simp_rw [mul_comm (y _) (pderiv m _)]
    exact h1.add h2

end HasJet

end LGT.SU3Vertex

end
