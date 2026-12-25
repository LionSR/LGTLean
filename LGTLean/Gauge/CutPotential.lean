/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The potential of a sequence of cuts

Let `r : V → ℕ` change by at most one along every link of a finite lattice, for instance the
distance to a vertex, and let at most `A k` links join the levels `k` and `k + 1`. The function

`h(v) = Σ_{k < min(r v, R)} 1 / A_k`

has the Dirichlet energy `Σ_e (h(src e) - h(dst e))² ≤ Σ_{k < R} 1 / A_k`
(`LGT.Lattice.sum_sq_cutPotential_le`). By Thomson's principle the electrostatic energy of a unit
charge at the level `0` and the opposite charge at a level `≥ R` is then at least
`½ Σ_{k < R} 1 / A_k`. This is the inequality of Nash-Williams for the effective resistance. The
sum grows like `R` if the cuts have bounded size and like `log R` if `A_k` is proportional to `k`.

*Source.* C. St. J. A. Nash-Williams, *Random walk and electric currents in networks*, Proc.
Cambridge Philos. Soc. 55 (1959) 181; here only the elementary bound on the energy of `h` is used.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E) (r : V → ℕ) (A : ℕ → ℝ) (R : ℕ)

/-- **The potential of a sequence of cuts** of sizes `A k`, constant from the level `R` on. -/
noncomputable def cutPotential (v : V) : ℝ :=
  ∑ k ∈ Finset.range (min (r v) R), (A k)⁻¹

theorem cutPotential_of_eq_zero {v : V} (h : r v = 0) : cutPotential r A R v = 0 := by
  simp [cutPotential, h]

theorem cutPotential_of_le {v : V} (h : R ≤ r v) :
    cutPotential r A R v = ∑ k ∈ Finset.range R, (A k)⁻¹ := by
  rw [cutPotential, min_eq_right h]

/-- The links between the levels `k` and `k + 1`. -/
def levelCut [Fintype E] (k : ℕ) : Finset E :=
  {e | min (r (Λ.src e)) (r (Λ.dst e)) = k ∧ max (r (Λ.src e)) (r (Λ.dst e)) = k + 1}

variable {r A R} {Λ}

/-- **The Dirichlet energy of the potential of a sequence of cuts.** -/
theorem sum_sq_cutPotential_le [Fintype E]
    (hr : ∀ e, r (Λ.src e) ≤ r (Λ.dst e) + 1 ∧ r (Λ.dst e) ≤ r (Λ.src e) + 1)
    (hA : ∀ k < R, 0 < A k) (hcard : ∀ k < R, ((Λ.levelCut r k).card : ℝ) ≤ A k) :
    ∑ e, (cutPotential r A R (Λ.src e) - cutPotential r A R (Λ.dst e)) ^ 2 ≤
      ∑ k ∈ Finset.range R, (A k)⁻¹ := by
  classical
  have step : ∀ {a b : ℕ}, b = a + 1 →
      ((∑ k ∈ Finset.range (min a R), (A k)⁻¹) - ∑ k ∈ Finset.range (min b R), (A k)⁻¹) ^ 2 =
        if a < R then ((A a)⁻¹) ^ 2 else 0 := by
    rintro a _ rfl
    split_ifs with h
    · rw [min_eq_left h.le, min_eq_left h, Finset.sum_range_succ]
      ring
    · rw [min_eq_right (not_lt.1 h), min_eq_right (by omega), sub_self, zero_pow two_ne_zero]
  have hterm : ∀ e, (cutPotential r A R (Λ.src e) - cutPotential r A R (Λ.dst e)) ^ 2 =
      ∑ k ∈ Finset.range R, if e ∈ Λ.levelCut r k then ((A k)⁻¹) ^ 2 else 0 := fun e ↦ by
    have hmem : ∀ k, e ∈ Λ.levelCut r k ↔ min (r (Λ.src e)) (r (Λ.dst e)) = k ∧
        max (r (Λ.src e)) (r (Λ.dst e)) = k + 1 := fun k ↦ by simp [levelCut]
    obtain ⟨h1, h2⟩ := hr e
    rw [cutPotential, cutPotential]
    rcases lt_trichotomy (r (Λ.src e)) (r (Λ.dst e)) with h | h | h
    · have h4 : r (Λ.dst e) = r (Λ.src e) + 1 := by omega
      have h3 : ∀ k, e ∈ Λ.levelCut r k ↔ r (Λ.src e) = k := fun k ↦ by
        rw [hmem, min_eq_left h.le, max_eq_right h.le, h4, Nat.add_right_cancel_iff, and_self]
      simp only [step h4, h3, Finset.sum_ite_eq, Finset.mem_range]
    · have h3 : ∀ k, e ∈ Λ.levelCut r k ↔ False := fun k ↦ by
        rw [hmem, h, min_self, max_self]
        exact iff_false_intro fun h5 ↦ by omega
      simp [h3, h]
    · have h4 : r (Λ.src e) = r (Λ.dst e) + 1 := by omega
      have h3 : ∀ k, e ∈ Λ.levelCut r k ↔ r (Λ.dst e) = k := fun k ↦ by
        rw [hmem, min_eq_right h.le, max_eq_left h.le, h4, Nat.add_right_cancel_iff, and_self]
      rw [← neg_sq, neg_sub]
      simp only [step h4, h3, Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h0 := hA k hk'
  calc _ ≤ A k * ((A k)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right (hcard k hk') (by positivity)
    _ = _ := by field_simp

end Lattice

end LGT
