/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.Jacobi
import LGTLean.Net.Krylov.MonotoneDiagonal
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Signs of the two eigenvectors of a decreasing tridiagonal matrix

Suppose the subdiagonal is positive, the superdiagonal negative and the
diagonal strictly decreasing. For a real eigenvalue all entries of a
nonzero right eigenvector have
the same sign. The left eigenvector alternates in sign. We give both
statements in finite matrix coordinates for the missing-label problem
of arXiv:2407.19181v2, lines 687–691.
-/

open Matrix

noncomputable section

namespace ManyBody.ThreeTerm

variable {n : ℕ} {l d r : ℕ → ℝ} {μ : ℝ} {v : Fin (n + 1) → ℝ}

theorem tri_same_sign (hl : ∀ i < n, 0 < l i) (hr : ∀ i < n, r i < 0)
    (hd : ∀ i < n, d (i + 1) < d i) (he : tri n l d r *ᵥ v = μ • v)
    (hne : v ≠ 0) (i j : Fin (n + 1)) : 0 < v i * v j := by
  let L := fun i ↦ if 0 < i then l (i - 1) else 0
  let R := fun i ↦ if i < n then -r i else 0
  let u := fun i ↦ if h : i ≤ n then v ⟨i, by omega⟩ else 0
  have hu (i : Fin (n + 1)) : u i = v i := dite_eq_left (by omega)
  have hc : Decreasing n L R d := by
    refine ⟨by simp [L], by simp [R], ?_, ?_, hd⟩
    · intro k hk
      simpa [L] using hl k hk
    · intro k hk
      simpa [R, hk] using hr k hk
  have eqn : EigenRow n L R d μ (fun k ↦ u k) := by
    intro k hk
    have e := congrFun he (⟨k, by omega⟩ : Fin (n + 1))
    rw [tri_mulVec, Pi.smul_apply, smul_eq_mul] at e
    have e' : R k * u (k + 1) = (d k - μ) * u k + L k * u (k - 1) := by
      simp only [u, L, R, dite_eq_left hk, dite_eq_left (show k - 1 ≤ n by omega),
        show k + 1 ≤ n ↔ k < n from Iff.rfl]
      split_ifs at e ⊢ <;> first | omega | linear_combination -e
    simpa only [Complex.ofReal_mul, Complex.ofReal_add] using congrArg Complex.ofReal e'
  have hn := first_ne_zero (fun k hk ↦ (hr k hk).ne) he hne
  have positive (k : Fin (n + 1)) : ∃ c : ℝ, 0 < c ∧ v k = c * v 0 := by
    obtain ⟨c, h, hh⟩ := hc.aligned eqn (Nat.le_of_lt_succ k.isLt)
    rw [hu k, show u 0 = v 0 from hu 0] at hh
    exact ⟨c, h, Complex.ofReal_injective (by rw [hh, Complex.ofReal_mul])⟩
  obtain ⟨a, ha, ea⟩ := positive i
  obtain ⟨b, hb, eb⟩ := positive j
  rw [ea, eb, mul_mul_mul_comm]
  exact mul_pos (mul_pos ha hb) (mul_self_pos.mpr hn)

theorem tri_alternate (n : ℕ) (l d r : ℕ → ℝ) :
    tri n (-l) d (-r) * diagonal (fun i ↦ (-1 : ℝ) ^ i.val) =
      diagonal (fun i ↦ (-1 : ℝ) ^ i.val) * tri n l d r := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [tri, of_apply, Pi.neg_apply]
  by_cases h : i = j
  · subst j
    simp [mul_comm]
  simp only [ite_eq_right h]
  split_ifs with h₁ h₂ h₂
  · omega
  · rw [h₁, pow_succ]
    ring
  · rw [h₂, pow_succ]
    ring
  · ring

theorem tri_left_sign (hl : ∀ i < n, 0 < l i) (hr : ∀ i < n, r i < 0)
    (hd : ∀ i < n, d (i + 1) < d i) (he : (tri n l d r)ᵀ *ᵥ v = μ • v)
    (hne : v ≠ 0) (i j : Fin (n + 1)) :
    0 < ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ j.val * v j) := by
  let S := diagonal (fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val)
  rw [tri_transpose] at he
  have hs : tri n (-r) d (-l) *ᵥ S *ᵥ v = μ • (S *ᵥ v) := by
    rw [mulVec_mulVec, show tri n (-r) d (-l) * S = S * tri n r d l from
      tri_alternate n r d l, ← mulVec_mulVec, he, mulVec_smul]
  have hn : S *ᵥ v ≠ 0 := by
    intro hz
    apply hne
    funext k
    simpa [S, mulVec_diagonal] using congrFun hz k
  simpa only [S, mulVec_diagonal] using
    tri_same_sign (fun k hk ↦ neg_pos.mpr (hr k hk))
      (fun k hk ↦ neg_neg_of_pos (hl k hk)) hd hs hn i j

end ManyBody.ThreeTerm
