/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ClearNumber
import LGTLean.Net.Krylov.TopCoefficient

/-!
# Leading dependence on the number of unpaired triples

Write `H` for the triple and `t` for its exponent. Clear `j` copies after
differentiation by keeping the polynomial identity `H^j x(t) = H^t p(t)`.
This makes the formulas valid even at the small exponents `t < j`. Only a
derivative of the active species can raise the degree in `t`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- A polynomial curve after clearing a fixed number of triple factors. -/
def TriplePower (s : Bool) (j d : ℕ) (x : ℕ → Fock) (a : Fock) : Prop :=
  ∃ p : ℕ → Fock, HasTopVector ℂ d p a ∧
    ∀ t, triple s ^ j * x t = triple s ^ t * p t

namespace TriplePower

variable {s : Bool} {j d : ℕ} {x y : ℕ → Fock} {a b : Fock}

theorem start (s : Bool) (a : Fock) :
    TriplePower s 0 0 (fun t ↦ triple s ^ t * a) a :=
  ⟨fun _ ↦ a, HasTopVector.const _, fun _ ↦ by rw [pow_zero, one_mul]⟩

theorem value (hx : TriplePower s j d x a) (E : Fock →ₐ[ℂ] ℂ) (hE : E (triple s) = 1) :
    HasTopCoeff d (fun t ↦ E (x t)) (E a) := by
  obtain ⟨p, hp, he⟩ := hx
  have hh : (fun t ↦ E (x t)) = fun t ↦ E (p t) := by
    funext t
    simpa [hE] using congrArg E (he t)
  rw [hh]
  exact hp E.toLinearMap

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

theorem clear (hx : TriplePower s j d x a) : TriplePower s (j + 1) d x (triple s * a) := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.map (LinearMap.mulLeft ℂ (triple s)), fun t ↦ by
    simp only [LinearMap.mulLeft_apply, pow_succ', mul_assoc, he]
    ac_rfl⟩

theorem affine (hx : TriplePower s j d x a) (c : ℂ) :
    TriplePower s j (d + 1) (fun t ↦ ((t : ℂ) + c) • x t) a := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.affine c, fun t ↦ by simp only [mul_smul_comm, he]⟩

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℕ → Fock} {g : ι → Fock}
    (h : ∀ i, TriplePower s j d (f i) (g i)) :
    TriplePower s j d (fun t ↦ ∑ i ∈ S, f i t) (∑ i ∈ S, g i) := by
  unfold TriplePower at h
  choose p hp he using h
  exact ⟨_, HasTopVector.sum S hp, fun t ↦ by simp only [Finset.mul_sum, he]⟩

end TriplePower

end LGT.SU3Vertex

end
