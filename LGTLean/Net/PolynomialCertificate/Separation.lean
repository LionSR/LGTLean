/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Slots

/-!
# Certified separating weights for monomials

A new variable splits the old set of exponents from a translated
set of lower total degree. Testing disjointness at each such split
certifies the proposed additive code. No enumeration of exponent
vectors in the proof term is needed.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d : ℕ} {w : Fin n → ℕ}

/-- Disjointness at all splits for the first variable. -/
def clearStep (a : ℕ) (ws : List ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => clearStep a ws d &&
    ((slots 1 ws (d + 1) &&& (slots 1 (a :: ws) d <<< a)) == 0)

/-- Test injectivity of the monomial numbering. -/
def clear : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: ws, d => clear ws d && clearStep a ws d

/-- The semantic property certified by `clear`. -/
def Separates (w : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ x y : Fin n → ℕ, (∑ i, x i) ≤ d → (∑ i, y i) ≤ d → loc w x = loc w y → x = y

theorem Separates.mono {e : ℕ} (hc : Separates w d) (he : e ≤ d) :
    Separates w e :=
  fun _ _ hx hy ↦ hc _ _ (hx.trans he) (hy.trans he)

theorem slots_bit (w : Fin n → ℕ) {x : Fin n → ℕ} (hx : (∑ i, x i) ≤ d) :
    (slots 1 (List.ofFn w) d).testBit (loc w x) = true := by
  simpa only [one_mul, add_zero] using
    (slots_iff (by decide : 0 < 1) w d (loc w x)).mpr ⟨x, hx, rfl⟩

theorem no_common_bit {u v i : ℕ} (h : u &&& v = 0)
    (hu : u.testBit i = true) (hv : v.testBit i = true) : False := by
  have := congrArg (fun z ↦ Nat.testBit z i) h
  simp [Nat.testBit_and, hu, hv] at this

theorem loc_cons {a e : ℕ} {x : Fin n → ℕ} :
    loc (Fin.cons a w) (Fin.cons e x) = e * a + loc w x := by
  simp [loc, Fin.sum_univ_succ]

private theorem clear_zero_succ {a e : ℕ} {x y : Fin n → ℕ}
    (hc : slots 1 (List.ofFn w) (d + 1) &&& (slots 1 (a :: List.ofFn w) d <<< a) = 0)
    (hx : (∑ i, x i) ≤ d + 1) (hy : e + (∑ i, y i) ≤ d)
    (he : loc w x = (e + 1) * a + loc w y) : False := by
  apply no_common_bit hc (slots_bit w hx)
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, he, Nat.succ_mul]
  refine ⟨by omega, ?_⟩
  have hb := slots_bit (Fin.cons a w) (x := Fin.cons e y) (d := d) (by
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hy)
  rw [List.ofFn_succ, Fin.cons_zero, loc_cons] at hb
  simp only [Fin.cons_succ] at hb
  rwa [show e * a + a + loc w y - a = e * a + loc w y by omega]

private theorem clear_cons {a : ℕ} (hc : Separates w d)
    (ha : clearStep a (List.ofFn w) d = true) : Separates (Fin.cons a w) d := by
  induction d with
  | zero =>
    intro x y hx hy _
    ext i
    have hx' := single_le_sum (s := univ) (f := x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hy' := single_le_sum (s := univ) (f := y) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    omega
  | succ d ih =>
    rw [clearStep, Bool.and_eq_true, beq_iff_eq] at ha
    have hu := ih (hc.mono (Nat.le_succ _)) ha.1
    intro x y
    obtain ⟨e, x, rfl⟩ : ∃ e, ∃ x' : Fin n → ℕ, x = Fin.cons e x' :=
      ⟨_, _, (Fin.cons_self_tail x).symm⟩
    obtain ⟨f, y, rfl⟩ : ∃ f, ∃ y' : Fin n → ℕ, y = Fin.cons f y' :=
      ⟨_, _, (Fin.cons_self_tail y).symm⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, loc_cons]
    intro hx hy he
    cases e <;> cases f
    · simp only [zero_mul, zero_add] at he
      rw [hc x y (by omega) (by omega) he]
    · rw [zero_mul, zero_add] at he
      exact (clear_zero_succ ha.2 (by omega) (by omega) he).elim
    · rw [zero_mul, zero_add] at he
      exact (clear_zero_succ ha.2 (by omega) (by omega) he.symm).elim
    · rename_i e f
      rw [Nat.succ_mul, Nat.succ_mul] at he
      have hb := hu (Fin.cons e x) (Fin.cons f y)
        (by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega)
        (by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega)
        (by rw [loc_cons, loc_cons]; omega)
      have ha' : e = f := congrFun hb 0
      have hh : x = y := funext fun i ↦ congrFun hb i.succ
      rw [ha', hh]

theorem separates_of_clear (h : clear (List.ofFn w) d = true) : Separates w d := by
  induction n with
  | zero => exact fun _ _ _ _ _ ↦ Subsingleton.elim _ _
  | succ n ih =>
    rw [List.ofFn_succ, clear, Bool.and_eq_true] at h
    rw [← Fin.cons_self_tail w]
    exact clear_cons (ih h.1) h.2

end ManyBody.PolynomialCertificate

end
