/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Transfer
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The matrix of an operator in overlap coordinates

Let `T` be symmetric on `W`, and let `W` have a basis of iterates `b i = T ^ (j i) (x (a i))` of
starting vectors, with chains of lengths `m r` and with `c r i` the coefficients of
`T ^ (m r) (x r)` (`IsShiftBasis`). Describe `y ∈ W` by its overlaps `⟪b i, y⟫`. In these
coordinates `T` is the matrix `recurrence`: if `b i` is not the last vector of its chain, row `i`
has a single entry one, at the next basis vector of the chain; if it is the last one, row `i` is
`conj (c (a i) k)`. Thus

  `recurrence = shift + ends * conj c`.

The basis need not be orthogonal. Since the coordinates give an isomorphism `W ≃ ℂ^ι`, the matrix
has the characteristic polynomial of the restriction of `T` to `W`.

## Main definitions

* `ManyBody.Krylov.IsShiftBasis.recurrence`: the matrix of `T` in overlap coordinates.
* `ManyBody.Krylov.IsShiftBasis.coords`: the isomorphism `W ≃ₗ[ℂ] (ι → ℂ)` given by the overlaps.

## Main results

* `ManyBody.Krylov.IsShiftBasis.recurrence_seedMap`: `recurrence` applied to the overlaps of `y`
  gives those of `T y`.
* `ManyBody.Krylov.IsShiftBasis.recurrence_charpoly`: equality of characteristic polynomials.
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

/-- The basis labels are the pairs `(r, l)` with `l < m r`. -/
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
/-- The lengths of the chains add up to the number of basis vectors. -/
theorem sum_length [Fintype κ] : ∑ r, m r = Fintype.card ι := by
  simpa [Fintype.card_sigma] using (Fintype.card_congr h.chainEquiv).symm

/-- The label of the basis vector following `b i` in its chain, when `b i` is not the last one. -/
def next (i : ι) (hi : j i + 1 < m (a i)) : ι :=
  (h.onto (a i) (j i + 1) hi).choose

/-- The label `next i` has the same chain as `i` and the exponent larger by one. -/
theorem next_spec (i : ι) (hi : j i + 1 < m (a i)) :
    a (h.next i hi) = a i ∧ j (h.next i hi) = j i + 1 :=
  (h.onto (a i) (j i + 1) hi).choose_spec

variable [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The matrix with entry one at `(i, next i)`, when `b i` is not the last vector of its chain, and
zero elsewhere. -/
def shift : Matrix ι ι ℂ :=
  Matrix.of fun i k ↦ if hi : j i + 1 < m (a i) then
    (if h.next i hi = k then 1 else 0) else 0

/-- The matrix with entry one at `(i, r)` when `b i` is the last vector of chain `r`, and zero
elsewhere. -/
def ends (a : ι → κ) (j : ι → ℕ) (m : κ → ℕ) : Matrix ι κ ℂ :=
  Matrix.of fun i r ↦ if j i + 1 < m (a i) then 0 else if a i = r then 1 else 0

/-- The matrix of `T` on `W` in the coordinates `y ↦ (⟪b i, y⟫)_i`. -/
def recurrence : Matrix ι ι ℂ :=
  h.shift + ends a j m * Matrix.of fun r i ↦ star (c r i)

/-- The entries of the matrix of `T` in overlap coordinates. -/
theorem recurrence_apply (i k : ι) :
    h.recurrence i k = if hi : j i + 1 < m (a i) then
      if h.next i hi = k then 1 else 0 else star (c (a i) k) := by
  by_cases hi : j i + 1 < m (a i) <;>
    simp [recurrence, shift, ends, Matrix.mul_apply, hi, ite_mul]

/-- The action of the matrix of `T` in overlap coordinates on a vector. -/
theorem recurrence_mulVec (u : ι → ℂ) (i : ι) :
    (h.recurrence *ᵥ u) i = if hi : j i + 1 < m (a i) then u (h.next i hi)
      else ∑ k, star (c (a i) k) * u k := by
  by_cases hi : j i + 1 < m (a i) <;>
    simp [Matrix.mulVec, dotProduct, h.recurrence_apply, hi, ite_mul]

/-- For `y ∈ W`, the matrix `recurrence` maps the overlaps of `y` with the basis to those of
`T y`. -/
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

/-- The linear isomorphism `y ↦ (⟪b i, y⟫)_i` from `W` to `ℂ^ι`. -/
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

/-- The matrix of `T` in overlap coordinates has the characteristic polynomial of the restriction
of `T` to `W`. -/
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
