/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Replication

/-!
# Recovering an evaluation at large weights from one at reduced weights

Let `P` be a polynomial with natural coefficients, of total degree at most `d` and with
`P (1, …, 1) < 2^h`, and put `q = 2^(h+1)`. Let `w i` be weights whose weighted degrees
`∑ i, x i * w i` are smaller than `2^k l` for monomials of total degree at most `d`, and distinct
modulo the period `l > 0` (`periodCheck`). Then the value of `P` at `(q^(w i))_i` is obtained from
its value at the smaller numbers `q^(w i % l)`, as follows.

* Reduce modulo `q^l - 1`. The digits of the result are the coefficients, at places reduced modulo
  `l`.
* Repeat this block of `l` digits `2^k` times.
* Keep the digits at the places that are weighted degrees of monomials, by conjunction with the
  mask `slots`.

These steps use shifts, additions and one bitwise conjunction on the large number.

## Main definitions

* `ManyBody.PolynomialCertificate.repack`: the composition of the three steps.

## Main results

* `ManyBody.PolynomialCertificate.repack_eval`: it gives the value of `P` at `(q^(w i))_i`.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d l h q : ℕ} {w : Fin n → ℕ} {P M : MvPolynomial (Fin n) ℕ}
  {x : Fin n →₀ ℕ} {f : (Fin n → ℕ) → ℕ}

variable {k : ℕ}

/-- The reduction of `z` modulo `2^((h+1) l) - 1`, repeated `2^k` times and restricted to the
groups of `h + 1` bits that belong to weighted degrees of monomials of total degree at most `d`. -/
def repack (w : Fin n → ℕ) (d l k h z : ℕ) : ℕ :=
  let q := h + 1
  spread (z % (2 ^ (l * q) - 1)) (l * q) k &&& slots q (List.ofFn w) d

/-- If the weighted degrees of monomials of total degree at most `d` are smaller than `2^k l` and
distinct modulo `l`, and `P` has total degree at most `d` and `P (1, …, 1) < 2^h`, then `repack`
recovers the value of `P` at `(2^((h+1) w i))_i` from that at the reduced weights. -/
theorem repack_eval (hl : 0 < l) (hs : periodCheck w d l = true)
    (hw : ∀ x, (∑ i, x i) ≤ d → loc w x < 2 ^ k * l)
    (hp : P.totalDegree ≤ d) (he : eval (fun _ ↦ 1) P < 2 ^ h) :
    repack w d l k h (eval (point (reduced w l) (2 ^ (h + 1))) P) =
      eval (point w (2 ^ (h + 1))) P := by
  let f := fun x ↦ loc w x % l
  have h₁ := separates_period hl hs
  have h₂ : Separates w d := fun _ _ hx hy h ↦ h₁ _ _ hx hy (by rw [h])
  have hb (g : (Fin n → ℕ) → ℕ) (i : ℕ) : bucket g P i < 2 ^ (h + 1) :=
    ((bucket_le g P i).trans_lt he).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [repack, Nat.mul_comm l (h + 1), pow_mul, pack_fold hl hp he, spread_pack,
    eval_pack hp hw]
  apply pack_mask (Nat.succ_pos _) (fun i _ ↦ hb f (i % l)) (fun i _ ↦ hb (loc w) i)
  intro i _ b hu
  by_cases hc : (slots (h + 1) (List.ofFn w) d).testBit ((h + 1) * i + b) = true
  · obtain ⟨x', hx', rfl⟩ := (slots_iff hu _ _ _).mp hc
    let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm x'
    have hm : (m : Fin n → ℕ) = x' := Finsupp.equivFunOnFinite.apply_symm_apply _
    have ht : (∑ i, m i) ≤ d := by simpa only [hm] using hx'
    rw [hc, Bool.and_true, ← hm]
    exact congrArg (fun u ↦ Nat.testBit u b) ((bucket_at h₁ hp ht).trans
      (bucket_at h₂ hp ht).symm)
  · have h₀ : bucket (loc w) P i = 0 :=
      bucket_zero hp fun _ hx he ↦ hc ((slots_iff hu _ _ _).mpr ⟨_, hx, he⟩)
    simp only [Bool.eq_false_iff.mpr hc, Bool.and_false, h₀, Nat.zero_testBit]

end ManyBody.PolynomialCertificate

end
