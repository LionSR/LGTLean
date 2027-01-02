/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Taste
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Products of anticommuting involutions

For anticommuting involutions `e₁, …, e_d` of an algebra, the ordered products
`mon e S = ∏_{i ∈ S} eᵢ`, `S ∈ (ℤ/2)ᵈ`, multiply with the signs of the matrices `taste S`
(`mon_mul_mon`). They are linearly independent as soon as a trace vanishes on the products other
than `1`; this is automatic for `d` even, and for `d` odd it is a condition on the product of all
the `eᵢ` only (`linearIndependent_mon`).

The statements mention no gauge theory; they belong in QICLean once their interface is settled.
-/

open Finset

namespace LGT.StaggeredOnsager

variable {d : ℕ} {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Anticommuting involutions. -/
structure IsClifford (e : Fin d → A) : Prop where
  mul_self : ∀ i, e i * e i = 1
  anticomm : ∀ i j, i ≠ j → e i * e j = -(e j * e i)

/-- The ordered product of the `eᵢ` over the `i` with `Sᵢ = 1`. -/
def mon : {d : ℕ} → (Fin d → A) → Parity d → A
  | 0, _, _ => 1
  | _ + 1, e, S => (if S 0 = 0 then 1 else e 0) * mon (fun i ↦ e i.succ) fun i ↦ S i.succ

@[simp] lemma mon_zero (e : Fin d → A) : mon e 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have := ih fun i ↦ e i.succ
    rw [mon, show (fun i : Fin d ↦ (0 : Parity (d + 1)) i.succ) = 0 from rfl, this]
    simp

lemma twist_succ (S r : Parity (d + 1)) :
    twist S r = S 0 * ∑ l : Fin d, r l.succ + twist (fun i ↦ S i.succ) fun i ↦ r i.succ := by
  simp [twist, Fin.sum_univ_succ, mul_sum]

lemma IsClifford.tail {e : Fin (d + 1) → A} (h : IsClifford e) :
    IsClifford fun i ↦ e i.succ :=
  ⟨fun _ ↦ h.mul_self _, fun _ _ hij ↦ h.anticomm _ _ fun h' ↦ hij (Fin.succ_injective _ h')⟩

/-- An element anticommuting with every `eᵢ` passes a product with the sign of its length. -/
lemma mon_mul_of_anticomm {e : Fin d → A} {x : A} (hx : ∀ i, e i * x = -(x * e i))
    (S : Parity d) : mon e S * x = sgn 𝕜 (∑ i, S i) • (x * mon e S) := by
  induction d with
  | zero => simp [mon]
  | succ d ih =>
    rw [mon, mul_assoc, ih fun i ↦ hx _, Fin.sum_univ_succ, sgn_add, mul_smul_comm, ← mul_assoc]
    rcases Hypercube.zmod_two_eq_zero_or_one (S 0) with h | h
    · simp [h]
    · simp [h, hx, mul_assoc]

/-- The products multiply like the matrices `taste S`. -/
lemma mon_mul_mon {e : Fin d → A} (h : IsClifford e) (S T : Parity d) :
    mon e S * mon e T = sgn 𝕜 (twist T S) • mon e (S + T) := by
  induction d with
  | zero => simp [mon, twist]
  | succ d ih =>
    have hx := mon_mul_of_anticomm (𝕜 := 𝕜) (e := fun i ↦ e i.succ) (x := e 0)
      (fun i ↦ h.anticomm _ _ (Fin.succ_ne_zero i)) fun i ↦ S i.succ
    have ih' := ih h.tail (fun i ↦ S i.succ) fun i ↦ T i.succ
    have hadd : (fun i : Fin d ↦ (S + T) i.succ) = (fun i ↦ S i.succ) + fun i ↦ T i.succ := rfl
    rw [mon, mon, mon, twist_succ, sgn_add, hadd, mul_smul, ← mul_smul_comm, ← ih', Pi.add_apply]
    rcases Hypercube.zmod_two_eq_zero_or_one (T 0) with hT | hT
    · simp [hT, mul_assoc]
    · simp only [hT, one_ne_zero, ite_false, one_mul]
      rw [mul_assoc, ← mul_assoc (mon _ _) (e 0), hx, smul_mul_assoc, mul_smul_comm]
      congr 1
      rcases Hypercube.zmod_two_eq_zero_or_one (S 0) with hS | hS
      · simp [hS, mul_assoc]
      · simp only [hS, one_ne_zero, ite_false, CharTwo.add_self_eq_zero, ite_true, one_mul]
        rw [← mul_assoc, ← mul_assoc, h.mul_self, one_mul]

lemma star_mon [StarRing A] {e : Fin d → A} (h : IsClifford e) (hs : ∀ i, star (e i) = e i)
    (S : Parity d) : star (mon e S) = sgn 𝕜 (twist S S) • mon e S := by
  induction d with
  | zero => simp [mon, twist]
  | succ d ih =>
    have hx := mon_mul_of_anticomm (𝕜 := 𝕜) (e := fun i ↦ e i.succ) (x := e 0)
      (fun i ↦ h.anticomm _ _ (Fin.succ_ne_zero i)) fun i ↦ S i.succ
    rw [mon, star_mul, ih h.tail fun i ↦ hs _, twist_succ, sgn_add, mul_comm, mul_smul,
      smul_mul_assoc]
    rcases Hypercube.zmod_two_eq_zero_or_one (S 0) with hS | hS
    · simp [hS]
    · simp [hS, hs, hx]

/-- The product over a single `i`. -/
lemma mon_single (e : Fin d → A) (i : Fin d) : mon e (Pi.single i 1) = e i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · have : (fun j : Fin d ↦ (Pi.single 0 1 : Parity (d + 1)) j.succ) = 0 := by
        ext j; simp
      rw [mon, this, mon_zero]; simp
    · have : (fun j : Fin d ↦ (Pi.single i.succ 1 : Parity (d + 1)) j.succ) = Pi.single i 1 := by
        ext j; simp [Pi.single_apply]
      rw [mon, this, ih]; simp

lemma mon_neg (e : Fin d → A) (S : Parity d) :
    mon (fun i ↦ -e i) S = sgn 𝕜 (∑ i, S i) • mon e S := by
  induction d with
  | zero => simp [mon]
  | succ d ih =>
    rw [mon, mon, ih, Fin.sum_univ_succ, sgn_add]
    rcases Hypercube.zmod_two_eq_zero_or_one (S 0) with h | h <;> simp [h]

lemma map_mon {B : Type*} [Ring B] (φ : A →+* B) (e : Fin d → A) (S : Parity d) :
    φ (mon e S) = mon (fun i ↦ φ (e i)) S := by
  induction d with
  | zero => simp [mon]
  | succ d ih => rw [mon, mon, map_mul, ih]; split_ifs <;> simp

lemma twist_single_add (S : Parity d) (i : Fin d) :
    twist S (Pi.single i 1) + twist (Pi.single i 1) S = ∑ j, S j + S i := by
  have h1 : twist S (Pi.single i 1) = ∑ j, if j < i then S j else 0 := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_eq_single i] <;> simp +contextual
  have h2 : twist (Pi.single i 1) S = ∑ j, if i < j then S j else 0 := by
    unfold twist
    rw [sum_eq_single i] <;> simp +contextual
  have h3 : S i = ∑ j, if j = i then S j else 0 := by simp
  rw [h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [h, h.ne', h.not_gt]

/-- A product other than `1` and the product of all `eᵢ`, `d` odd, anticommutes with some `eᵢ`. -/
lemma exists_anticomm {e : Fin d → A} (h : IsClifford e) {S : Parity d} (hS : S ≠ 0)
    (hS' : Even d ∨ S ≠ 1) : ∃ i, mon e S * e i = -(e i * mon e S) := by
  by_contra! hc
  have key (i : Fin d) : S i = ∑ j, S j := by
    by_contra hne
    refine hc i ?_
    have h1 := mon_mul_mon (𝕜 := ℤ) h S (Pi.single i 1)
    have h2 := mon_mul_mon (𝕜 := ℤ) h (Pi.single i 1) S
    have ht : twist (Pi.single i 1) S = twist S (Pi.single i 1) + 1 := by
      have h3 : ∑ j, S j + S i = 1 := by
        rcases Hypercube.zmod_two_eq_zero_or_one (∑ j, S j) with a | a <;> rcases
          Hypercube.zmod_two_eq_zero_or_one (S i) with b | b <;>
          simp_all
      rw [← twist_single_add] at h3
      generalize twist S (Pi.single i 1) = a at h3 ⊢
      generalize twist (Pi.single i 1) S = b at h3 ⊢
      rw [← h3, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [mon_single] at h1 h2
    rw [h1, h2, ht, sgn_add, add_comm S]
    simp
  rcases Hypercube.zmod_two_eq_zero_or_one (∑ j, S j) with a | a
  · exact hS (funext fun i ↦ by rw [key i, a]; rfl)
  · have hS1 : S = 1 := funext fun i ↦ by rw [key i, a]; rfl
    rcases hS' with hd | hd
    · rw [hS1] at a
      simp only [Pi.one_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at a
      rw [(ZMod.natCast_eq_zero_iff_even).2 hd] at a
      exact zero_ne_one a
    · exact hd hS1

/-- The products are linearly independent if there is a trace which vanishes on the product of
all the `eᵢ` when `d` is odd. -/
theorem linearIndependent_mon {e : Fin d → A} (h : IsClifford e) (h2 : IsUnit (2 : 𝕜))
    (τ : A →ₗ[𝕜] 𝕜) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h1 : IsUnit (τ 1))
    (hodd : Even d ∨ τ (mon e 1) = 0) : LinearIndependent 𝕜 (mon e) := by
  have hz (S : Parity d) (hS : S ≠ 0) : τ (mon e S) = 0 := by
    by_cases hS' : Even d ∨ S ≠ 1
    · obtain ⟨i, hi⟩ := exists_anticomm h hS hS'
      have h3 : τ (mon e S) = -τ (mon e S) := by
        conv_lhs => rw [← mul_one (mon e S), ← h.mul_self i, ← mul_assoc, hi, neg_mul, map_neg, hτ,
          ← mul_assoc, h.mul_self, one_mul]
      have h4 : 2 * τ (mon e S) = 0 := by rw [two_mul]; nth_rw 1 [h3]; simp
      exact (h2.mul_right_eq_zero).1 h4
    · push Not at hS'
      rw [hS'.2]
      exact hodd.resolve_left (Nat.not_even_iff_odd.2 (by simpa using hS'.1))
  refine Fintype.linearIndependent_iff.2 fun c hc S ↦ ?_
  have h3 := congrArg (fun x ↦ τ (x * mon e S)) hc
  simp only [sum_mul, map_sum, smul_mul_assoc, mon_mul_mon (𝕜 := 𝕜) h, map_smul, zero_mul,
    map_zero] at h3
  rw [sum_eq_single S] at h3
  · rw [parity_add_self, mon_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h3
    have h4 := (h1.mul_left_eq_zero).1 h3
    calc c S = c S * sgn 𝕜 (twist S S) * sgn 𝕜 (twist S S) := by
          rw [mul_assoc, sgn_mul_self, mul_one]
      _ = 0 := by rw [h4, zero_mul]
  · intro T _ hT
    rw [hz (T + S), smul_zero, smul_zero]
    exact fun h' ↦ hT (by simpa using (eq_add_iff 0 T S).2 (by rw [h']) )
  · simp

end LGT.StaggeredOnsager
