/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.TripleDifferentiation

/-!
# Leading annihilations at large triple power

For the species of the unpaired triple the differentiation and the number
factor each contribute one degree. For the opposite species the number and
trace terms contribute at the same order. Thus the two determinants together
cost nine degrees, independently of which determinant acts first.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- Top coefficient of a denominator-cleared annihilation on species `b`. -/
def topRemove (s b : Bool) (I c : Fin 3) (p : Fock) : Fock :=
  if b = s then pderiv (s, I, c) (triple s) * p
  else triple s * pderiv (!s, I, c) p - X (s, I, c) * cofactorTrace s I p

/-- Degree cost per annihilation. -/
def removeCost (s b : Bool) : ℕ := if b = s then 2 else 1

/-- Top coefficient of a single determinant. -/
def topTriple (s b : Bool) (p : Fock) : Fock :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
    topRemove s b 0 (τ 0) (topRemove s b 1 (τ 1) (topRemove s b 2 (τ 2) p))

namespace TriplePower

variable {s : Bool} {j d : ℕ} {x : ℕ → Fock} {a : Fock}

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
