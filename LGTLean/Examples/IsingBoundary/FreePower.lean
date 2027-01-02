/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreeStep

/-!
# Comparing a free-end pair with transfer-matrix amplitudes

The comparison is at fixed temporal mesh. The terminal wave function
needs only nonnegative spin amplitudes. In particular we may choose
the quantum ground vector itself.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides signEquiv pairCharge)

private theorem open_power {Y : Type*} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℝ)
    (n : ℕ) (g f : Y → ℝ) :
    ∑ y, g y * ((A ^ (n + 1) *ᵥ f) y) =
      ∑ u : Fin (n + 1) → Y, ∑ z, g (u 0) *
        ((∏ j : Fin n, A (u j.castSucc) (u j.succ)) * A (u (Fin.last n)) z) * f z := by
  have he (x y) : (A ^ (n + 1)) x y = ∑ u : Fin (n + 1) → Y, if u 0 = x then
      (∏ i : Fin n, A (u i.castSucc) (u i.succ)) * A (u (Fin.last n)) y else 0 := by
    simpa only [List.map_const', List.prod_replicate, List.length_range] using
      prod_range_apply n (fun _ ↦ A) x y
  simp only [mulVec, dotProduct, he, sum_mul, mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_eq_single (u 0)]
  · rw [ite_eq_left rfl, mul_assoc]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_mul, mul_zero]
  · exact fun h ↦ False.elim (h (mem_univ _))

variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕁" => (Fin 2 → ZMod L) → ZMod 2

theorem amplitude_steps (a b : ℝ) (m n : ℕ) (f : 𝕌 → ℝ) (z : 𝕁) :
    amplitude (stepMatrix L a b m ^ (n + 1) *ᵥ f) z =
    stepFactor L (a / (m + 1)) ^ (n + 1) *
      ∑ σ, chi z (σ ∘ (fun p ↦ pt L (n + 1) p 0)) *
        tailWeight (stepTime b m) f (σ ∘ (fun p ↦ pt L (n + 1) p (Fin.last n))) *
        weight (bsrc _) (bdst _)
          (slabCoupling L (n + 1) (stepTime b m) (Real.tanh (a / (m + 1)))) σ := by
  rw [amplitude_apply, open_power _ n (fun U ↦ chi z (signEquiv ∘ U)), mul_sum]
  refine Fintype.sum_equiv ((Equiv.piComm fun _ _ ↦ Multiplicative (ZMod 2)).trans (pathSpins n))
    _ _ fun u ↦ ?_
  change _ = _ * (chi z (signEquiv ∘ u 0) *
      tailWeight (stepTime b m) f (signEquiv ∘ u (Fin.last n)) *
      weight (bsrc _) (bdst _)
        (slabCoupling L (n + 1) (stepTime b m) (Real.tanh (a / (m + 1))))
        (pathSpins n fun p j ↦ u j p))
  rw [tailWeight, mul_sum, sum_mul, mul_sum]
  exact sum_congr rfl fun U _ ↦ by rw [open_steps]; ring

theorem free_end_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (m : ℕ) {N : ℕ} [NeZero N]
    {f : 𝕌 → ℝ} (hf : ∀ u, 0 ≤ amplitude f u) (p : 𝕍) :
    faceResponse L N (stepTime b m) (Real.tanh (a / (m + 1))) 0 p *
      amplitude (stepMatrix L a b m ^ N *ᵥ f) 0 ≤
        amplitude (stepMatrix L a b m ^ N *ᵥ f) (pairCharge 0 p) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hc := tail_monotone (N := n + 1) (stepTime_pos b m).le (stepTime_lt_one hb m)
    (tanh_nonneg (by positivity : 0 ≤ a / (m + 1 : ℝ))) (Real.tanh_lt_one _) hf p
    (Fin.last n : ZMod (n + 1))
  rw [amplitude_steps, amplitude_steps, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (stepFactor_pos _).le _)
  simpa only [chi_zero, one_mul, pairCharge, chi_add, chi_single, spin, prod_singleton,
    Function.comp_apply] using hc

end LGT.Ising.Boundary
