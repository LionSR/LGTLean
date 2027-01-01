/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Transfer
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Full recurrence in overlap coordinates

The recurrence matrix is similar to the restriction of the original operator
to the invariant subspace. The basis of iterates need not be orthogonal.
-/

open Matrix Polynomial Finset
open scoped InnerProductSpace
noncomputable section

namespace ManyBody.Krylov

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] {W : Submodule ℂ H} {T : H →ₗ[ℂ] H} {b : ι → H} {x : κ → H}
  {a : ι → κ} {j : ι → ℕ} {m : κ → ℕ} {c : κ → ι → ℂ}

namespace IsShiftBasis

variable (h : IsShiftBasis W T b x a j m c)

def chainEquiv : ι ≃ Σ r, Fin (m r) :=
  Equiv.ofBijective (fun i ↦ ⟨a i, j i, h.bound i⟩) (by
    constructor
    · intro i k hik
      have ha : a i = a k := congrArg Sigma.fst hik
      have hj : j i = j k := congrArg (fun p : Σ r, Fin (m r) ↦ p.snd.val) hik
      apply h.independent.injective
      rw [← h.entry, ← h.entry, ha, hj]
    · rintro ⟨r, l, hl⟩
      obtain ⟨i, rfl, rfl⟩ := h.onto r l hl
      exact ⟨i, rfl⟩)

include h in
theorem sum_length [Fintype κ] : ∑ r, m r = Fintype.card ι := by
  simpa [Fintype.card_sigma] using (Fintype.card_congr h.chainEquiv).symm

def next (i : ι) (hi : j i + 1 < m (a i)) : ι :=
  (h.onto (a i) (j i + 1) hi).choose

theorem next_spec (i : ι) (hi : j i + 1 < m (a i)) :
    a (h.next i hi) = a i ∧ j (h.next i hi) = j i + 1 :=
  (h.onto (a i) (j i + 1) hi).choose_spec

variable [DecidableEq ι] [DecidableEq κ] [Fintype κ]

def shift : Matrix ι ι ℂ :=
  Matrix.of fun i k ↦ if hi : j i + 1 < m (a i) then
    (if h.next i hi = k then 1 else 0) else 0

/-- The end of each chain injects one terminal row into the recurrence. -/
def ends (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) : Matrix ι κ ℂ :=
  Matrix.of fun i r ↦ if j i + 1 < m (a i) then 0 else if a i = r then 1 else 0

/-- Representation of the original operator in overlap coordinates. -/
def recurrence : Matrix ι ι ℂ :=
  h.shift + ends a j m * Matrix.of fun r i ↦ star (c r i)

theorem recurrence_apply (i k : ι) :
    h.recurrence i k = if hi : j i + 1 < m (a i) then
      if h.next i hi = k then 1 else 0 else star (c (a i) k) := by
  by_cases hi : j i + 1 < m (a i) <;>
    simp [recurrence, shift, ends, Matrix.mul_apply, hi, ite_mul]

theorem recurrence_mulVec (u : ι → ℂ) (i : ι) :
    (h.recurrence *ᵥ u) i = if hi : j i + 1 < m (a i) then u (h.next i hi)
      else ∑ k, star (c (a i) k) * u k := by
  by_cases hi : j i + 1 < m (a i) <;>
    simp [Matrix.mulVec, dotProduct, h.recurrence_apply, hi, ite_mul]

theorem recurrence_seedMap {y : H} (hy : y ∈ W) :
    h.recurrence *ᵥ seedMap b y = seedMap b (T y) := by
  ext i : 1
  rw [h.recurrence_mulVec, seedMap_apply, ← h.symmetric _ (h.mem i) _ hy,
    ← h.entry i, ← mul_apply_eq_comp, ← pow_succ']
  split
  next hi =>
    obtain ⟨ha, hj⟩ := h.next_spec i hi
    rw [seedMap_apply, ← h.entry, ha, hj]
  next hi =>
    rw [show j i + 1 = m (a i) from le_antisymm (h.bound i) (le_of_not_gt hi),
      h.terminal, sum_inner]
    simp only [inner_smul_left, seedMap_apply, Complex.star_def]

def coords : W ≃ₗ[ℂ] (ι → ℂ) :=
  LinearEquiv.ofBijective ((seedMap b).comp W.subtype) (by
    constructor
    · intro y z he
      refine Subtype.ext (sub_eq_zero.mp (h.ext_zero (W.sub_mem y.property z.property) fun i ↦ ?_))
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (congrFun he i)
    · intro v
      obtain ⟨y, hy, he⟩ := h.exists_overlaps v
      exact ⟨⟨y, hy⟩, funext he⟩)

theorem recurrence_charpoly [FiniteDimensional ℂ W] :
    h.recurrence.charpoly = (T.restrict h.invariant).charpoly := by
  have he : h.recurrence.mulVecLin = h.coords.conj (T.restrict h.invariant) := by
    apply LinearMap.ext
    intro v
    obtain ⟨y, rfl⟩ := h.coords.surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact h.recurrence_seedMap y.property
  rw [← Matrix.charpoly_mulVecLin, he, LinearEquiv.charpoly_conj]

end IsShiftBasis

end ManyBody.Krylov

end
