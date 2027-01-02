/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ClearNumber
import LGTLean.Net.Krylov.TopCoefficient

/-!
# Polynomial dependence on the power of a determinant

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. Let `T` be the determinant of the nine variables of the species `s`
(`triple s`).

Operators of the vertex applied to `T ^ t * a` give polynomials whose coefficients depend
polynomially on `t`. This file records the degree and the leading coefficient of such a family. The
statement `TriplePower s j d x a` for a sequence `x : ℕ → Fock` says that

  `T ^ j * x t = T ^ t * p t` for all `t`,

where `p t` is a polynomial in `t` of degree at most `d` with coefficient `a` in degree `d`
(`HasTopVector ℂ d p a`). The factor `T ^ j` allows for the powers of `T` removed by `j`
differentiations, so that the statement is valid also for `t < j`.

The start is `x t = T ^ t * a` with `j = d = 0`. The rules for sums, scalars and products are proved
here. An algebra homomorphism to `ℂ` that maps `T` to one turns a family into a polynomial in `t`
with leading coefficient the value of `a` (`TriplePower.value`).

## Main definitions

* `LGT.SU3Vertex.TriplePower`.

## Main results

* `LGT.SU3Vertex.TriplePower.value`: the leading coefficient after an evaluation with `T = 1`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- The sequence `x` has the form `T ^ j * x t = T ^ t * p t`, with `T` the determinant of species
`s` and `p t` polynomial in `t` of degree at most `d` with coefficient `a` in degree `d`. -/
def TriplePower (s : Bool) (j d : ℕ) (x : ℕ → Fock) (a : Fock) : Prop :=
  ∃ p : ℕ → Fock, HasTopVector ℂ d p a ∧
    ∀ t, triple s ^ j * x t = triple s ^ t * p t

namespace TriplePower

variable {s : Bool} {j d : ℕ} {x y : ℕ → Fock} {a b : Fock}

/-- The sequence `T ^ t * a` has `j = 0`, degree zero and leading coefficient `a`. -/
theorem start (s : Bool) (a : Fock) :
    TriplePower s 0 0 (fun t ↦ triple s ^ t * a) a :=
  ⟨fun _ ↦ a, HasTopVector.const _, fun _ ↦ by rw [pow_zero, one_mul]⟩

/-- An algebra homomorphism to `ℂ` with value one at `T` maps the sequence to a polynomial in `t` of
degree at most `d`, whose coefficient in degree `d` is the value of `a`. -/
theorem value (hx : TriplePower s j d x a) (E : Fock →ₐ[ℂ] ℂ) (hE : E (triple s) = 1) :
    HasTopCoeff d (fun t ↦ E (x t)) (E a) := by
  obtain ⟨p, hp, he⟩ := hx
  have hh : (fun t ↦ E (x t)) = fun t ↦ E (p t) := by
    funext t
    simpa [hE] using congrArg E (he t)
  rw [hh]
  exact hp E.toLinearMap

/-- A bound `d` on the degree may be raised to `d + 1`, with the coefficient zero in degree `d + 1`.
-/
theorem raise (hx : TriplePower s j d x a) : TriplePower s j (d + 1) x 0 := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨p, hp.raise (Nat.lt_succ_self _), he⟩

theorem sub (hx : TriplePower s j d x a) (hy : TriplePower s j d y b) :
    TriplePower s j d (fun t ↦ x t - y t) (a - b) := by
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨q, hq, hf⟩ := hy
  exact ⟨_, hp.sub hq, fun t ↦ by simp only [mul_sub, he, hf]⟩

theorem smul (hx : TriplePower s j d x a) (c : ℂ) :
    TriplePower s j d (fun t ↦ c • x t) (c • a) := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.map (c • LinearMap.id),
    fun t ↦ by simp only [LinearMap.smul_apply, LinearMap.id_apply, mul_smul_comm, he]⟩

theorem mul (hx : TriplePower s j d x a) (q : Fock) :
    TriplePower s j d (fun t ↦ q * x t) (q * a) := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.map (LinearMap.mulLeft ℂ q), fun t ↦ by
    simp only [LinearMap.mulLeft_apply, mul_left_comm _ q, he]⟩

/-- The exponent `j` may be raised by one, which multiplies the leading coefficient by `T`. -/
theorem clear (hx : TriplePower s j d x a) : TriplePower s (j + 1) d x (triple s * a) := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.map (LinearMap.mulLeft ℂ (triple s)), fun t ↦ by
    simp only [LinearMap.mulLeft_apply, pow_succ', mul_assoc, he]
    ac_rfl⟩

/-- Multiplication by the scalar `t + c` raises the degree by one and keeps the leading coefficient.
-/
theorem affine (hx : TriplePower s j d x a) (c : ℂ) :
    TriplePower s j (d + 1) (fun t ↦ ((t : ℂ) + c) • x t) a := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.affine c, fun t ↦ by simp only [mul_smul_comm, he]⟩

/-- A finite sum of sequences with the same exponent and degree bound has the sum of the leading
coefficients as its leading coefficient. -/
theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℕ → Fock} {g : ι → Fock}
    (h : ∀ i, TriplePower s j d (f i) (g i)) :
    TriplePower s j d (fun t ↦ ∑ i ∈ S, f i t) (∑ i ∈ S, g i) := by
  unfold TriplePower at h
  choose p hp he using h
  exact ⟨_, HasTopVector.sum S hp, fun t ↦ by simp only [Finset.mul_sum, he]⟩

end TriplePower

end LGT.SU3Vertex

end
