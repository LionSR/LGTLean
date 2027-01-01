/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.Parametric

/-!
# Dependence of Fock derivatives on the ket powers

An evaluated derivative of order `k` costs at most `k` extra degrees in the
labels. A Leibniz induction proves closure under multiplication without a
sum over partitions of the derivative list.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- Differentiate in the given order. -/
def differentiate : List Mode → Module.End ℂ Fock
  | [] => LinearMap.id
  | m :: l => differentiate l ∘ₗ (pderiv m).toLinearMap

@[simp]
theorem differentiate_nil (p : Fock) : differentiate [] p = p := rfl

theorem differentiate_cons (m : Mode) (l : List Mode) (p : Fock) :
    differentiate (m :: l) p = differentiate l (pderiv m p) := rfl

/-- After a fixed evaluation, every derivative is the common factor times
a polynomial in the labels of degree at most `d` plus the derivative order. -/
def HasJet (E : Fock →ₐ[ℂ] ℂ) (v : KetPowers → ℂ) (d : ℕ) (x : KetPowers → Fock) : Prop :=
  ∀ l : List Mode, HasParam v (d + l.length) fun u ↦ E (differentiate l (x u))

namespace HasJet

variable {E : Fock →ₐ[ℂ] ℂ} {v w a : KetPowers → ℂ} {d e : ℕ} {x y : KetPowers → Fock}

theorem value (hx : HasJet E v d x) : HasParam v d (fun u ↦ E (x u)) := by
  simpa using hx []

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
