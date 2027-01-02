/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Replication

/-!
# Exact reconstruction on a large grid

A factor of small degree is evaluated at the weights reduced modulo
a shorter period. Reconstruct the evaluation at the full weights by
replicating the small word and masking. Only the final products
need the large grid.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d l h q : ℕ} {w : Fin n → ℕ} {P M : MvPolynomial (Fin n) ℕ}
  {x : Fin n →₀ ℕ} {f : (Fin n → ℕ) → ℕ}

variable {k : ℕ}

/-- `l` denotes the period, `2^k` the replication count, and `h` the
number of payload bits. -/
def repack (w : Fin n → ℕ) (d l k h z : ℕ) : ℕ :=
  let q := h + 1
  spread (z % (2 ^ (l * q) - 1)) (l * q) k &&& slots q (List.ofFn w) d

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
