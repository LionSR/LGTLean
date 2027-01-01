/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.SectorInvariance

/-!
# Reverse cycles and degree loss at an SU(3) vertex

We study `C_T` of arXiv:2407.19181v2, Eq. (67). Filter the polynomial space by
powers of the ideal of the three links in the reverse cycle. A derivative can
remove one link. The correction in an irreducible annihilation can remove two.
The number denominators preserve the filtration. The annihilation also respects
the trace ideal, so we can work directly on the unprojected loop monomials.

This gives a bound on the bandwidth without expanding a harmonic projection or
a Gram matrix.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- Commuting an arbitrary oscillator through the inverse number operator. -/
theorem legScale_X_mul_general (I : Fin 3) (n : ℕ) (s : Bool) (J c : Fin 3) (p : Fock) :
    legScale I n (X (s, J, c) * p) =
      X (s, J, c) * legScale I (n + if J = I then 1 else 0) p := by
  by_cases he : J = I
  · subst J
    rw [ite_eq_left rfl, legScale_X_mul]
  rw [ite_eq_right he, add_zero]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial α c =>
    rw [X, monomial_mul_monomial, legScale_monomial, legScale_monomial, mul_smul_comm,
      monomial_mul_monomial, legNumber_add, legNumber_single, ite_eq_right he, zero_add]

theorem legScale_pair_mul_general (I : Fin 3) (n : ℕ) (J K : Fin 3) (p : Fock) :
    legScale I n (pair false J K * p) =
      pair false J K * legScale I ((n + if J = I then 1 else 0) + if K = I then 1 else 0) p := by
  simp only [pair, Finset.sum_mul, map_sum, mul_assoc, legScale_X_mul_general]

/-- Irreducible annihilations pass to the quotient by the trace ideal. The factor
`P + Q + 3` from commuting the trace cancels the shifted number denominator. -/
theorem annihilate_mem_traceIdeal (s : Bool) (I c : Fin 3) {p : Fock} (hp : p ∈ traceIdeal) :
    annihilate s I c p ∈ traceIdeal := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  refine sum_mem fun J _ ↦ ?_
  rw [mul_comm]
  change pderiv (s, I, c) (pair false J J * q J) -
      X (!s, I, c) * trace I (legScale I 1 (pair false J J * q J)) ∈ traceIdeal
  rw [trace_legScale, ite_eq_left rfl, trace_pair_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hd : pderiv (s, I, c) (pair false J J) =
      if J = I then X (!s, J, c) else 0 := by
    cases s
    · exact pderiv_pair false J J I c
    · exact pderiv_not_pair false J J I c
  rw [hd, map_add, legScale_pair_mul_general]
  have h1 := pair_mul_mem J (pderiv (s, I, c) (q J))
  have h2 := Ideal.mul_mem_left traceIdeal (X (!s, I, c)) (pair_mul_mem J
    (legScale I ((1 + 2 + if J = I then 1 else 0) + if J = I then 1 else 0) (trace I (q J))))
  split_ifs with h
  · subst J
    rw [legScale_number I (by decide)]
    rw [ite_eq_left (show I = I from rfl)] at h2
    convert sub_mem h1 h2 using 1
    ring
  · rw [map_zero, add_zero, mul_zero, add_zero]
    rw [ite_eq_right h] at h2
    exact sub_mem h1 h2

/-- The links `10, 21, 02` in cyclic order. -/
def reverseLink (i : Fin 3) : Fock := pair false (i + 1) i

/-- Terms with at least one reverse link. -/
def reverseIdeal : Ideal Fock := Ideal.span (Set.range reverseLink)

theorem reverseLink_mem (i : Fin 3) : reverseLink i ∈ reverseIdeal :=
  Ideal.subset_span ⟨i, rfl⟩

/-- Terms with at least `k` reverse links, modulo the three traces. -/
def reverseDegree (k : ℕ) : Ideal Fock := traceIdeal ⊔ reverseIdeal ^ k

theorem traceIdeal_le_reverseDegree (k : ℕ) : traceIdeal ≤ reverseDegree k := le_sup_left

theorem reverseIdeal_pow_le (k : ℕ) : reverseIdeal ^ k ≤ reverseDegree k := le_sup_right

theorem reverseDegree_anti : Antitone reverseDegree :=
  fun _ _ h ↦ sup_le_sup_left (Ideal.pow_le_pow_right h) traceIdeal

theorem legScale_mem_reverseIdeal_pow (I : Fin 3) (n k : ℕ) {p : Fock}
    (hp : p ∈ reverseIdeal ^ k) : legScale I n p ∈ reverseIdeal ^ k := by
  induction k generalizing p n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hp ⊢
    refine Submodule.mul_induction_on hp (fun x hx y hy ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    rw [Finset.sum_mul, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [mul_comm (q i), mul_assoc, reverseLink, legScale_pair_mul_general]
    exact Ideal.mul_mem_mul (reverseLink_mem i) (ih _ (Ideal.mul_mem_left _ _ hy))

/-- A derivative loses at most one factor of an ideal. -/
theorem pderiv_mem_ideal_pow {J : Ideal Fock} (m : Mode) {p : Fock} {k : ℕ}
    (hp : p ∈ J ^ (k + 1)) : pderiv m p ∈ J ^ k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hp
    refine Submodule.mul_induction_on hp (fun x hx y hy ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (by rw [pow_succ']; exact Ideal.mul_mem_mul hx (ih hy))
      (by rw [mul_comm]; exact Ideal.mul_mem_left _ _ hy)

/-- Each irreducible annihilation loses at most two reverse links. -/
theorem annihilate_mem_reverseDegree (s : Bool) (I c : Fin 3) {k : ℕ} {p : Fock}
    (hp : p ∈ reverseDegree (k + 2)) : annihilate s I c p ∈ reverseDegree k := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add]
  refine add_mem (traceIdeal_le_reverseDegree _ (annihilate_mem_traceIdeal _ _ _ hx))
    (reverseIdeal_pow_le _ ?_)
  change pderiv (s, I, c) y - X (!s, I, c) * trace I (legScale I 1 y) ∈ _
  rw [trace_apply]
  exact sub_mem (Ideal.pow_le_pow_right (Nat.le_succ k) (pderiv_mem_ideal_pow _ hy))
    (Ideal.mul_mem_left _ _ (sum_mem fun _ _ ↦ pderiv_mem_ideal_pow _
      (pderiv_mem_ideal_pow _ (legScale_mem_reverseIdeal_pow _ _ _ hy))))

end LGT.SU3Vertex

end
