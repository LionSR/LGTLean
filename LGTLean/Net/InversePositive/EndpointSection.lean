/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.ShootingPair

/-!
# Nonnegative solutions with one vanishing boundary value

Let `A`, `B` be five-diagonal Z-matrices with the hypotheses `ShootingPair A B w v p q T`: positive
column sums, entries `-v j p j`, `-v j q j` at distance one and `-v j v (j-1)` at distance two above
the diagonal in column `j`, and an energy estimate with the constant `T²` after rescaling by `w`.
Let `0 ≤ σ ≤ T²`. Suppose that the coefficients exclude a first zero of a solution of

  `A u + σ z = 0`,  `B z + σ u = 0`   at the sites before `k`,  `u i = z i = 0` for `i > k`

(`Excludes`, in both orders of the equations). Then there is a nonnegative solution for the boundary
values `u 0 = 1` and `z 0 = b`, `0 ≤ b ≤ 1`, if `StartBound A p q σ 1 b` holds, which for `b < 1`
means `σ² ≤ p 2 * q 1 * A 0 0`. For `b > 0` this is the theorem `positive_shoot`; the case `b = 0`
follows by letting the boundary value tend to zero.

## Main results

* `ManyBody.InversePositive.ShootingPair.nonneg_section`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T a b : ℝ}

private theorem Section.sub {u z : Fin (n + 1) → ℝ}
    (h : Section A k σ a x y) (h' : Section A k σ a u z) :
    Section A k σ 0 (x - u) (y - z) where
  initial := by rw [Pi.sub_apply, h.initial, h'.initial, sub_self]
  after i hi := by rw [Pi.sub_apply, h.after i hi, h'.after i hi, sub_self]
  equation i hi := by
    rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    linarith only [h.equation i hi, h'.equation i hi]

/-- For boundary values `1` and `b ∈ [0, 1]` satisfying `StartBound`, the coupled equations on the
sites up to `k` have a nonnegative solution, if `0 ≤ σ ≤ T²` and the coefficients exclude first
zeros. -/
theorem ShootingPair.nonneg_section (h : ShootingPair A B w v p q T)
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (hA : Excludes A B v p q k σ) (hB : Excludes B A v q p k σ)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hd : StartBound A p q σ 1 b) :
    ∃ u z, Section A k σ 1 u z ∧ Section B k σ b z u ∧ 0 ≤ u ∧ 0 ≤ z := by
  have hp (r : ℝ) (hr' : r ∈ Set.Ioc (0 : ℝ) 1) (hl : b ≤ r) :=
    positive_shoot h.weight h.pos h.first h.second h.left h.right hs hr hA hB
      one_pos hr'.1 (hd.imp (fun ha ↦ ha.trans hl) id) (Or.inl hr'.2)
  rcases hb.1.eq_or_lt with he | ht
  · subst b
    let M := LinearMap.toMatrix' (sectionMap A B k σ)
    have hu : IsUnit M.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro x y hxy
      simp only [M, LinearMap.toMatrix'_mulVec] at hxy
      exact sub_eq_zero.mp (sectionMap_zero (k := k) h.weight h.pos h.first h.second hs hr _
        (by rw [map_sub, hxy, sub_self]))
    let F (r : ℝ) := M⁻¹ *ᵥ seed n 1 r
    have hf (r) : sectionMap A B k σ (F r) = seed n 1 r := by
      rw [← LinearMap.toMatrix'_mulVec]
      change M *ᵥ M⁻¹ *ᵥ seed n 1 r = _
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hu, one_mulVec]
    have hc : Continuous F := by
      refine continuous_const.matrix_mulVec (continuous_pi fun p ↦ ?_)
      simp only [seed]
      split_ifs <;> first | exact continuous_const | exact continuous_id
    have hn (i) : 0 ≤ F 0 i := by
      have hh : Set.Ioc (0 : ℝ) 1 ⊆ {r | 0 ≤ F r i} := by
        intro r hr'
        obtain ⟨u, z, hu, hz, hn, hn'⟩ := hp r hr' hr'.1.le
        obtain ⟨h₁, h₂⟩ := section_zero h.weight h.pos h.first h.second hs hr
          (hu.sub (sectionMap_component (hf r) false)) (hz.sub (sectionMap_component (hf r) true))
        rw [sub_eq_zero.mp h₁] at hn
        rw [sub_eq_zero.mp h₂] at hn'
        rcases i with ⟨_ | _, i⟩
        · exact hn i
        · exact hn' i
      have hh' := closure_minimal hh (isClosed_le continuous_const (continuous_pi_iff.mp hc i))
      rw [closure_Ioc zero_ne_one] at hh'
      exact hh' hb
    exact ⟨_, _, sectionMap_component (hf 0) false, sectionMap_component (hf 0) true,
      fun i ↦ hn (false, i), fun i ↦ hn (true, i)⟩
  exact hp b ⟨ht, hb.2⟩ le_rfl

end ManyBody.InversePositive

end
