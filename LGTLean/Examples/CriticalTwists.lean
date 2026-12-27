/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryCriticalTorus
import LGTLean.Net.TorusTwistComparison

/-!
# Twisted heat traces in the critical window

The full set of `q³` space-time twists reduces to two heat traces, the untwisted one
and any one nontrivial twist, up to an error exponentially small relative to the
untwisted one. This statement concerns the actual traces of finite-dimensional
operators. It holds at the transition as well as in a range of couplings on either
side. It leaves the normalization of the two traces open.
-/

open Filter Finset Matrix
open scoped Matrix.Norms.Operator Topology

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields TwistedPotts PottsTrace

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The full untwisted spin trace, with the scalar part of the Hamiltonian removed. -/
def spinTrace (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b : ℝ) : ℝ :=
  (NormedSpace.exp ((L : ℝ) • pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b)).trace

/-- Gauge-invariant heat trace with the same scalar part removed. -/
def physicalTrace (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b : ℝ) : ℝ :=
  ((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ *
    ((∑ k, gaugeMatrix (G := G) (L := L) k) *
      NormedSpace.exp ((L : ℝ) • groupMatrix G L a b)).trace

theorem twistedTrace_one (a b : ℝ) :
    twistedTrace L (1 : Fin 2 → Dual G) 1 a b = spinTrace G L a b := by
  have h : shiftOperator (fun _ ↦ 1) (fun _ : Fin 2 → ZMod L ↦ (1 : Dual G)) = 1 := by
    ext x y
    simp [shiftOperator, Matrix.one_apply,
      show (fun _ : Fin 2 → ZMod L ↦ (1 : Dual G)) = 1 from rfl]
  rw [twistedTrace, h, one_mul, spinTrace]

/-- One spatial sector and one time translation. -/
abbrev Twist (G : Type*) [CommGroup G] := (Dual G × Dual G) × Dual G

/-- Exact duality including the normalization of the projection onto invariant spins. -/
theorem physicalTrace_eq_sum (a b : ℝ) :
    Fintype.card G * physicalTrace G L a b =
      ∑ z : Twist G, twistedTrace L (spaceTwists z.1) z.2 a b := by
  have h := trace_gaugeSum_mul_exp (G := G) (L := L) a b L
  rw [pow_add, pow_one, two_mul (L ^ 2), pow_add] at h
  simp only [globalSum, Matrix.sum_mul, trace_sum] at h
  rw [Fintype.sum_prod_type, physicalTrace, Matrix.sum_mul, trace_sum]
  unfold twistedTrace
  have key : ∀ {p q x y : ℝ}, 0 < p → p * q * x = p * p * y → q * (p⁻¹ * x) = y := by
    intro p q x y hp hxy
    field_simp
    exact mul_left_cancel₀ hp.ne' (by linarith only [hxy])
  exact key (by positivity) h


/-- A trace comparison for every pair of nontrivial twists. -/
def TwistsAgree (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b ε : ℝ) : Prop :=
  ∀ (γ γ' : Fin 2 → Dual G) (k k' : Dual G), (γ ≠ 1 ∨ k ≠ 1) → (γ' ≠ 1 ∨ k' ≠ 1) →
    |twistedTrace L γ k a b - twistedTrace L γ' k' a b| ≤ ε * spinTrace G L a b

private theorem abs_sum_sub {ι : Type*} [Fintype ι] [One ι] {f : ι → ℝ} {D ε : ℝ}
    (h : ∀ i, i ≠ 1 → |f i - D| ≤ ε) :
    |∑ i, f i - (f 1 + ((Fintype.card ι : ℝ) - 1) * D)| ≤
      ((Fintype.card ι : ℝ) - 1) * ε := by
  classical
  let s := (univ : Finset ι).erase 1
  have hc : (#s : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [show s = _ from rfl, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [← hc, ← add_sum_erase _ f (mem_univ 1), add_sub_add_left_eq_sub,
    ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ε
    (fun i hi ↦ h i (mem_erase.mp hi).1)).trans_eq (nsmul_eq_mul _ _))

/-- The coefficient of the nontrivial trace is `q³ - 1` before division by `q`. -/
theorem TwistsAgree.physical {a b ε : ℝ} (H : TwistsAgree G L a b ε)
    {γ : Fin 2 → Dual G} {k : Dual G} (h : γ ≠ 1 ∨ k ≠ 1) :
    |Fintype.card G * physicalTrace G L a b -
      (spinTrace G L a b + ((Fintype.card G : ℝ) ^ 3 - 1) * twistedTrace L γ k a b)| ≤
        ((Fintype.card G : ℝ) ^ 3 - 1) * (ε * spinTrace G L a b) := by
  let f := fun z : Twist G ↦ twistedTrace L (spaceTwists z.1) z.2 a b
  have h1 : f 1 = spinTrace G L a b := by
    have hu : spaceTwists (1 : Dual G × Dual G) = 1 := by
      funext i; fin_cases i <;> simp [spaceTwists]
    simp only [f, Prod.fst_one, Prod.snd_one, hu, twistedTrace_one]
  have hc : (Fintype.card (Twist G) : ℝ) = (Fintype.card G : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_dual, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [physicalTrace_eq_sum, ← hc]
  conv_lhs => rhs; rhs; lhs; rw [← h1]
  refine abs_sum_sub (f := f) fun z hz ↦ H _ _ _ _ ?_ h
  by_contra! h0
  have h2 : z.1.2 = 1 := by simpa [spaceTwists] using congrFun h0.1 0
  have h3 : z.1.1 = 1 := by simpa [spaceTwists] using congrFun h0.1 1
  exact hz (Prod.ext (Prod.ext h3 h2) h0.2)


/-- The probability and trace conclusions for a cubic torus of slabs. -/
def Separated (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (a b : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ],
    (∀ᶠ r : ℕ in atTop, ∀ [NeZero r], SpaceTime.prob (Dual G) (Fintype.card G) a b r
      (Mixed (ℓ := ℓ) (r := r) (2 * ℓ / 32)) ≤ Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64)) ∧
    TwistsAgree G (2 * ℓ) a b (Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64))

/-- The same estimates hold for each fixed slab length `p ≥ 1` at large group order. -/
theorem separated_of_large {p : ℝ} (hp : 1 ≤ p)
    (hG : IsLargeOrderFor (Fintype.card G) p) {a b : ℝ}
    (ha : a = p * (4 * Real.log (Fintype.card G))) (hb : a < b) :
    Separated G a b := by
  have ha0 : 0 < a := by
    obtain ⟨t, ht, hq, -⟩ := hG
    have hlg : 0 < Real.log (Fintype.card G) :=
      Real.log_pos (by rw [← hq]; exact one_lt_pow₀ ht (by norm_num))
    rw [ha]
    exact mul_pos (zero_lt_one.trans_le hp) (by positivity)
  filter_upwards [eventually_mixed_le_for hp hG ha hb,
    tendsto_two_mul.eventually (eventually_mixedBound_le (Fintype.card G)),
    eventually_ge_atTop 16] with ℓ hℓ hm hsize inst
  let K := 2 * ℓ / 32
  have hK : 1 ≤ K := by unfold K; omega
  have hprob : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], SpaceTime.prob (Dual G)
      (Fintype.card G) a b r (Mixed (ℓ := ℓ) (r := r) K) ≤
        Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64) := by
    filter_upwards [hℓ] with r hr inst'
    exact (hr K hK (by unfold K; omega)).trans hm
  refine ⟨hprob, fun γ γ' k k' h h' ↦ ?_⟩
  refine abs_twistedTrace_sub_le h h' ha0 (ha0.trans hb)
    (n := 4 * (K + 1) + 4) (m := 4 * (K + 1)) (by unfold K; omega) (by unfold K; omega) ?_
  rw [card_dual]
  exact hprob

end LGT.AbelianPotts

end
