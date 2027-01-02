/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Periodic

/-!
# Evaluating a polynomial on a periodic grid

Reduce a small polynomial modulo `q^l - 1`, where `q` is the slot
radix and `l` the period. An unused high bit prevents carrying
and rules out the noncanonical all-ones residue.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d l h q : ℕ} {w : Fin n → ℕ} {P M : MvPolynomial (Fin n) ℕ}
  {x : Fin n →₀ ℕ} {f : (Fin n → ℕ) → ℕ}

theorem pack_half {F : ℕ → ℕ} (hl : 0 < l) (hd : ∀ i < l, F i < 2 ^ h) :
    pack (2 ^ (h + 1)) l F < (2 ^ (h + 1)) ^ l - 1 := by
  have hb (i) (hi : i < l) : (F + F) i < 2 ^ (h + 1) := by
    rw [Pi.add_apply, pow_succ]
    have := hd i hi
    omega
  have he := pack_lt hb
  rw [pack_add] at he
  have : 1 < ((2 : ℕ) ^ (h + 1)) ^ l :=
    one_lt_pow₀ (Nat.one_lt_two_pow (by omega)) hl.ne'
  omega

theorem pow_period (hq : 0 < q) (l i : ℕ) :
    q ^ i ≡ q ^ (i % l) [MOD q ^ l - 1] := by
  have hp : q ^ l ≡ 1 [MOD q ^ l - 1] := Nat.modEq_sub (Nat.pow_pos hq)
  calc
    q ^ i = q ^ (i % l) * (q ^ l) ^ (i / l) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ q ^ (i % l) * 1 ^ (i / l) [MOD q ^ l - 1] := (hp.pow _).mul_left _
    _ = q ^ (i % l) := by simp

theorem pack_fold (hl : 0 < l) (hp : P.totalDegree ≤ d)
    (he : eval (fun _ ↦ 1) P < 2 ^ h) (w : Fin n → ℕ) :
    eval (point (reduced w l) (2 ^ (h + 1))) P % ((2 ^ (h + 1)) ^ l - 1) =
      pack (2 ^ (h + 1)) l (bucket (fun x ↦ loc w x % l) P) := by
  let q := 2 ^ (h + 1)
  let g := fun x ↦ loc w x % l
  have hq : 0 < q := Nat.two_pow_pos _
  have hb : pack q l (bucket g P) < q ^ l - 1 :=
    pack_half hl (fun i _ ↦ (bucket_le _ _ i).trans_lt he)
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hb)
  rw [eval_point, pack_bucket hp (show ∀ x, (∑ i, x i) ≤ d → g x < l from
    fun _ _ ↦ Nat.mod_lt _ hl)]
  apply sum_modEq
  intro m _
  have hn := pow_period hq l (loc (reduced w l) m)
  rw [loc_mod] at hn
  exact hn.mul_left _

end ManyBody.PolynomialCertificate

end
