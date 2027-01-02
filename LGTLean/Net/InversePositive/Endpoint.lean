/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.OneSample
import LGTLean.Net.InversePositive.ColumnEstimate

/-!
# A single coordinate distinguishes all eigenvectors

The column test controls the squared coupling by the product of
two independent bounds. This makes the first jump test valid even
with zero boundary value in the second equation. The sampling
functional is now independent of the spectral parameter.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T : ℝ}

/-- Product norm bound with arbitrary column estimates for the factors. -/
def ColumnLimit (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : ℝ) : Prop :=
  ∀ a b : ℝ, (∀ j, ∑ i, |A i j| ≤ a) → (∀ j, ∑ i, |B i j| ≤ b) → r ≤ a * b

theorem columnLimit_of_eigen (hx : x ≠ 0) (he : (A * B) *ᵥ x = r • x) :
    ColumnLimit A B r := by
  intro a b ha hb
  have h₁ : Columns A 1 1 a := by simpa [Columns] using ha
  have h₂ : Columns B 1 1 b := by simpa [Columns] using hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < ∑ j, |x j| := sum_pos' (fun _ _ ↦ abs_nonneg _)
    ⟨i, mem_univ _, abs_pos.mpr hi⟩
  have hn : 0 ≤ a := le_trans (sum_nonneg fun _ _ ↦ abs_nonneg _) (ha i)
  have hu := (h₁.bound one_pos (B *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (h₂.bound one_pos x) hn)
  rw [mulVec_mulVec, he] at hu
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, one_mul, ← mul_sum] at hu
  apply (le_abs_self r).trans
  apply le_of_mul_le_mul_right _ hp
  rwa [mul_assoc]

theorem complex_column_limit {u : Fin (n + 1) → ℂ} (hu : u ≠ 0)
    (he : (A * B).map Complex.ofRealHom *ᵥ u = (r : ℂ) • u) :
    ColumnLimit A B r := by
  obtain ⟨h₁, h₂⟩ := split_eigen he
  by_cases h : (fun i ↦ (u i).re) = 0
  · apply columnLimit_of_eigen _ h₂
    intro h'
    exact hu (funext fun i ↦ Complex.ext (congrFun h i) (congrFun h' i))
  exact columnLimit_of_eigen h h₁

theorem ShootingPair.endpoint (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ)
    (hd : StartBound A p q σ 1 0)
    (he : (A * B) *ᵥ y = σ ^ 2 • y) (hy : y 0 = 0) : y = 0 := by
  by_cases hx : (B *ᵥ y) 0 = 0
  · exact scaled_boundary h.weight h.first h.second (sq_nonneg _)
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hs.le hr _) hy hx he
  let a := (B *ᵥ y) 0
  refine (h.no_pair hs hr hA hB ⟨le_rfl, zero_le_one⟩ hd
    (x := a⁻¹ • (B *ᵥ y)) (y := (-σ * a⁻¹) • y) ?_ ?_ ?_ ?_).elim
  · exact inv_mul_cancel₀ hx
  · simp [hy]
  · intro i
    rw [mulVec_smul, mulVec_mulVec, he, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring
  · intro i
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

theorem ShootingPair.complex_endpoint (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ)
    (hd : StartBound A p q σ 1 0) {u : Fin (n + 1) → ℂ}
    (he : (A * B).map Complex.ofRealHom *ᵥ u = (↑(σ ^ 2) : ℂ) • u) (hu : u 0 = 0) :
    u = 0 := by
  obtain ⟨h₁, h₂⟩ := split_eigen he
  have hr' := h.endpoint hs hr hA hB hd h₁ (by simp [hu])
  have hi' := h.endpoint hs hr hA hB hd h₂ (by simp [hu])
  exact funext fun i ↦ Complex.ext (congrFun hr' i) (congrFun hi' i)

end ManyBody.InversePositive

end
