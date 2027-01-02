/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TripleDifferentiation

/-!
# The leading term of the annihilation operators at a large power of a determinant

The Fock space `Fock` of a trivalent `SU(3)` vertex is the ring of complex polynomials in the
creation operators `X (s, I, c)` of species `s` (`false` for the triplet bosons `a`, `true` for the
antitriplet bosons `b`), leg `I : Fin 3` and colour `c : Fin 3`. The annihilation operators are the
partial derivatives. Let `T` be the determinant of the nine variables of the species `s`
(`triple s`). The operator `removeBoson b I c z = z ∂_{(b, I, c)} - X (!b, I, c) * trace I`, with
`trace I = ∑_c ∂_{a_c(I)} ∂_{b_c(I)}`, is the irreducible annihilation operator of species `b` with
its denominator `z` cleared, and `removeTriple b z` is the determinant of these operators for the
three legs.

Apply these operators to a sequence of polynomials of the form `T ^ t * p t`, where `p t` is a
polynomial in `t` with leading coefficient `a`, and let the denominators be `z = t + const`. The
precise form of the sequences is `TriplePower s j d x a`: `T ^ j * x t = T ^ t * p t` with `p` of
degree at most `d` and coefficient `a` in degree `d`. Each operator of the species `b = s` raises
the degree by two, one from the denominator and one from the derivative of `T ^ t`. Each operator of
the other species raises it by one. So the product of the two determinants raises the degree by
`3 * 2 + 3 * 1 = 9`.

## Main definitions

* `LGT.SU3Vertex.topRemove`, `LGT.SU3Vertex.topTriple`: the action of an annihilation operator and
  of a determinant on the leading coefficient.

## Main results

* `LGT.SU3Vertex.TriplePower.double`: the leading coefficient of the product of the two
  determinants.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- The action on the leading coefficient, for large `t`, of the annihilation operator of species
`b` with denominator cleared, on `T ^ t * p` with `T` the determinant of species `s`: multiplication
by `∂_{(s, I, c)} T` if `b = s`, and otherwise `T ∂_{(!s, I, c)} - X (s, I, c) * cofactorTrace s I`.
-/
def topRemove (s b : Bool) (I c : Fin 3) (p : Fock) : Fock :=
  if b = s then pderiv (s, I, c) (triple s) * p
  else triple s * pderiv (!s, I, c) p - X (s, I, c) * cofactorTrace s I p

/-- The number of powers of `t` gained by one annihilation operator of species `b` with denominator
cleared: two if `b = s`, and one otherwise. -/
def removeCost (s b : Bool) : ℕ := if b = s then 2 else 1

/-- The action on the leading coefficient of the determinant of annihilation operators of species
`b`: the determinant over the colours of the operators `topRemove s b`. -/
def topTriple (s b : Bool) (p : Fock) : Fock :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
    topRemove s b 0 (τ 0) (topRemove s b 1 (τ 1) (topRemove s b 2 (τ 2) p))

namespace TriplePower

variable {s : Bool} {j d : ℕ} {x : ℕ → Fock} {a : Fock}

/-- The annihilation operator of species `b` with denominator `t + z` raises the degree in `t` by
`removeCost s b` and acts on the leading coefficient as `topRemove s b I c`. -/
theorem remove (hx : TriplePower s j d x a) (b : Bool) (I c : Fin 3) (z : ℂ) :
    TriplePower s (j + 1) (d + removeCost s b)
      (fun t ↦ removeBoson b I c (t + z) (x t)) (topRemove s b I c a) := by
  by_cases h : b = s
  · subst b
    have he := ((hx.active I c).affine z).sub (((hx.trace I).mul (X (!s, I, c))).raise)
    rw [sub_zero] at he
    simpa only [removeCost, topRemove, removeBoson, ↓reduceIte] using he
  · have hb : b = !s := by cases b <;> cases s <;> simp_all
    subst b
    have he := ((hx.other I c).clear.affine z).sub ((hx.trace I).mul (X (s, I, c)))
    simpa only [removeCost, topRemove, removeBoson, h, ↓reduceIte, Bool.not_not] using he

/-- The determinant of annihilation operators of species `b` with denominators `t + z I` raises the
degree in `t` by `3 * removeCost s b` and acts on the leading coefficient as `topTriple s b`. -/
theorem determinant (hx : TriplePower s j d x a) (b : Bool) (z : Fin 3 → ℂ) :
    TriplePower s (j + 3) (d + 3 * removeCost s b)
      (fun t ↦ removeTriple b (fun I ↦ t + z I) (x t)) (topTriple s b a) := by
  unfold removeTriple topTriple
  apply TriplePower.sum
  intro τ
  rw [show d + 3 * removeCost s b = d + removeCost s b + removeCost s b + removeCost s b
    by omega]
  exact ((((hx.remove b 2 (τ 2) (z 2)).remove b 1 (τ 1) (z 1)).remove
    b 0 (τ 0) (z 0))).smul _

/-- The product of the two determinants of annihilation operators, with denominators cleared, raises
the degree in `t` by nine and acts on the leading coefficient as
`topTriple s false ∘ topTriple s true`. -/
theorem double (hx : TriplePower s j d x a) (z w : Fin 3 → ℂ) :
    TriplePower s (j + 6) (d + 9)
      (fun t ↦ removeTriple false (fun I ↦ t + z I)
        (removeTriple true (fun I ↦ t + w I) (x t)))
      (topTriple s false (topTriple s true a)) := by
  have he := (hx.determinant true w).determinant false z
  rw [show d + 3 * removeCost s true + 3 * removeCost s false = d + 9 from
    by cases s <;> rfl] at he
  exact he

end TriplePower

end LGT.SU3Vertex

end
