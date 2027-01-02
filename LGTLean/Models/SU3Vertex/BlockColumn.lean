/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopMatrix
import LGTLean.Models.SU3Vertex.BlockAction

/-!
# The two five-diagonal matrices act on the signed ket basis

The four boundary checks are exact. For example the two-step term
vanishes on the first two columns, including chains of length zero.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

theorem short_first {R : Type*} [CommRing R] (s : Bool) (t : ℕ)
    {x : Fin 3 → ℕ} (hx : ∃ i, x i = 0) (y : Fin 3 → ℕ) {j : ℕ} (hj : j < 1) :
    (firstEntry s (rise x j) y t : R) = 0 := by
  obtain ⟨i, hi⟩ := hx
  rw [show j = 0 by omega, rise_zero, firstEntry, volume_zero x hi, mul_zero]

theorem short_second {R : Type*} [CommRing R] {x : Fin 3 → ℕ} (hx : ∃ i, x i = 0)
    {j : ℕ} (hj : j < 2) : (secondSize (rise x j) : R) = 0 := by
  obtain ⟨i, hi⟩ := hx
  have he : (rise x j - 1) i = 0 := by
    change x i + j - 1 = 0
    omega
  rw [secondSize, volume_zero _ he, mul_zero]

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem column_eq (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), (Q.mat s n t i j : ℂ) • alt ℂ (Q.state n (height s t)) i.val =
      (-1 : ℂ) ^ j.val • fiveKets s (rise Q.x j.val) (rise Q.y (n - j.val)) t := by
  let x := rise Q.x j.val
  let y := rise Q.y (n - j.val)
  let v := Q.state n (height s t)
  let w := fun a b ↦ ket (triangle a b) false (height s t)
  have hb (h : j.val < 1) : (firstEntry s x y t : ℂ) = 0 := short_first s t Q.hx y h
  have hc (h : j.val < 2) : (secondSize x : ℂ) = 0 := short_second Q.hx h
  have ha (h : n < j.val + 1) : (firstEntry s y x t : ℂ) = 0 :=
    short_first s t Q.hy x (by omega : n - j.val < 1)
  have he (h : n < j.val + 2) : (secondSize y : ℂ) = 0 :=
    short_second Q.hy (by omega : n - j.val < 2)
  have h₁ : (firstEntry s x y t : ℂ) • v (j.val - 1) =
      (firstEntry s x y t : ℂ) • w (x - 1) (y + 1) := by
    by_cases h : j.val < 1
    · rw [hb h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.x (by omega : 0 < j.val), ← rise_succ,
      show n - (j.val - 1) = n - j.val + 1 by omega]
  have h₂ : (secondSize x : ℂ) • v (j.val - 2) =
      (secondSize x : ℂ) • w (x - 1 - 1) (y + 1 + 1) := by
    by_cases h : j.val < 2
    · rw [hc h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.x (by omega : 0 < j.val), rise_pred Q.x (by omega : 0 < j.val - 1),
      ← rise_succ, ← rise_succ, Nat.sub_sub, show n - (j.val - 2) = n - j.val + 1 + 1 by omega]
  have h₃ : (firstEntry s y x t : ℂ) • v (j.val + 1) =
      (firstEntry s y x t : ℂ) • w (x + 1) (y - 1) := by
    by_cases h : n < j.val + 1
    · rw [ha h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.y (by omega : 0 < n - j.val), ← rise_succ, Nat.sub_sub]
  have h₄ : (secondSize y : ℂ) • v (j.val + 2) =
      (secondSize y : ℂ) • w (x + 1 + 1) (y - 1 - 1) := by
    by_cases h : n < j.val + 2
    · rw [he h, zero_smul, zero_smul]
    dsimp only [v, state, w, x, y]
    rw [rise_pred Q.y (by omega : 0 < n - j.val), rise_pred Q.y (by omega : 0 < n - j.val - 1),
      ← rise_succ, ← rise_succ, Nat.sub_sub, Nat.sub_sub]
  refine (fiveBand_column v j (center s x y t : ℂ) _ _ _ _ hb hc ha he).trans ?_
  rw [h₁, h₂, h₃, h₄]
  rfl

theorem column_action (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), (Q.mat s n t i j : ℂ) • alt ℂ (Q.state n (height s t)) i.val =
      (Q.scale s n t : ℂ) • block s (alt ℂ (Q.state n (height s t)) j.val) := by
  rw [column_eq, scale_eq Q s n t (Nat.le_of_lt_succ j.isLt), ← block_action, alt, map_smul,
    smul_comm]
  rfl

end LoopChain

end LGT.SU3Vertex.LoopChart

end
