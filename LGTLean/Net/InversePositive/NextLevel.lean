/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Deflation

/-!
# The second smallest eigenvalue from the reduced matrix

`IsNext A l r x` says that `r` is the smallest real eigenvalue of `A` larger than `l`, and that its
eigenspace is spanned by `x`.

Let `l` be the smallest positive eigenvalue of a matrix `M` on `n + 1` sites, with positive
eigenvector `v`, and let `N` be the `n × n` matrix of the action of `M / l` on the differences of
the ratios `x / v`. Suppose that one is not an eigenvalue of `N` (`Deflation M l v N`). Then the
eigenvalues of `N` correspond to those of `M` other than `l`, divided by `l`. In particular, if `r`
is the smallest positive eigenvalue of `N`, with a one-dimensional eigenspace and a positive
eigenvector `y` (`IsBottom N r y`), then `r l` is the next eigenvalue of `M` after `l`, with a
one-dimensional eigenspace, and the ratios `x i / v i` of its eigenvector are strictly increasing in
`i`.

## Main definitions

* `ManyBody.InversePositive.IsNext`.

## Main results

* `ManyBody.InversePositive.Deflation.second`: the second eigenvalue of `M`.
* `ManyBody.InversePositive.Deflation.next_level`: consecutive eigenvalues of `N` give consecutive
  eigenvalues of `M`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

/-- The number `r` is the smallest real eigenvalue of `A` larger than `l`, and its eigenspace is
spanned by `x`. -/
structure IsNext {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (l r : ℝ) (x : ι → ℝ) : Prop where
  /-- The eigenvalue is larger than `l`. -/
  lt : l < r
  /-- The eigenvector is nonzero. -/
  nonzero : x ≠ 0
  /-- The eigenvalue equation. -/
  eigen : A *ᵥ x = r • x
  /-- There is no real eigenvalue strictly between `l` and `r`. -/
  least : ∀ t : ℝ, l < t → ∀ w : ι → ℝ, w ≠ 0 → A *ᵥ w = t • w → r ≤ t
  /-- The eigenspace is one-dimensional. -/
  simple : ∀ w : ι → ℝ, A *ᵥ w = r • w → ∃ a : ℝ, w = a • x

variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {N : Matrix (Fin n) (Fin n) ℝ} {v x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
  {l r : ℝ}

namespace Deflation

/-- A positive eigenvalue `r` of `N` is larger than one, so that `l < r l`. -/
theorem lt (h : Deflation M l v N) (hr : 0 < r) (hy : y ≠ 0) (he : N *ᵥ y = r • y) :
    l < r * l := by
  obtain ⟨z, hz, he'⟩ := h.lift hy he
  have hn : z ≠ 0 := fun e ↦ hy (by rw [← hz, e, map_zero])
  refine lt_of_le_of_ne (h.bottom.least _ (mul_pos hr h.bottom.pos) z hn he') fun e ↦ ?_
  apply h.separate _ hy
  have h₁ : r = 1 := mul_right_cancel₀ h.bottom.pos.ne' (by rw [one_mul, e.symm])
  rw [he, h₁, one_smul]

/-- If `r` is the smallest eigenvalue of `N` larger than `u ≥ 0`, with a one-dimensional
eigenspace, then `r l` is the smallest eigenvalue of `M` larger than `max l (u l)`, again with a
one-dimensional eigenspace. -/
theorem next_level (h : Deflation M l v N) {u : ℝ} (hu : 0 ≤ u)
    (hy : IsNext N u r y) :
    ∃ x, project v x = y ∧ IsNext M (max l (u * l)) (r * l) x := by
  obtain ⟨z, hz, he⟩ := h.lift hy.nonzero hy.eigen
  have hr := h.lt (hu.trans_lt hy.lt) hy.nonzero hy.eigen
  have hl := h.bottom.pos
  refine ⟨z, hz, max_lt hr (mul_lt_mul_of_pos_right hy.lt hl), fun e ↦ hy.nonzero
    (by rw [← hz, e, map_zero]), he, ?_, ?_⟩
  · intro t ht w hw he'
    apply (le_div_iff₀ hl).mp
    obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
    exact hy.least _ ((lt_div_iff₀ hl).mpr ht₂) _ (fun e ↦ hw (h.injective ht₁.ne' he' e))
      (h.map he')
  · intro w hw
    have he' := h.map hw
    rw [mul_div_cancel_right₀ _ hl.ne'] at he'
    obtain ⟨a, ha⟩ := hy.simple _ he'
    refine ⟨a, sub_eq_zero.mp (h.injective hr.ne' ?_ ?_)⟩
    · rw [mulVec_sub, mulVec_smul, hw, he, smul_sub, smul_comm a]
    · rw [map_sub, map_smul, hz, ha, sub_self]

/-- If `r` is the smallest positive eigenvalue of `N`, with positive eigenvector `y`, then `r l` is
the next eigenvalue of `M` after `l`. Its eigenspace is spanned by a vector `x` with
`project v x = y`, whose ratios `x i / v i` strictly increase. -/
theorem second [Nonempty (Fin n)] (h : Deflation M l v N) (hy : IsBottom N r y) :
    ∃ x, project v x = y ∧ IsNext M l (r * l) x ∧ StrictMono (x / v) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have hn : y ≠ 0 := fun e ↦ (hy.strict i).ne' (congrFun e i)
  have hs : IsNext N 0 r y := ⟨hy.pos, hn, hy.eigen, hy.least, hy.simple⟩
  obtain ⟨z, hz, hz'⟩ := h.next_level le_rfl hs
  rw [zero_mul, max_eq_left h.bottom.pos.le] at hz'
  refine ⟨z, hz, hz', Fin.strictMono_iff_lt_succ.mpr ?_⟩
  intro j
  exact sub_pos.mp ((hy.strict j).trans_eq (congrFun hz j).symm)

end Deflation

end ManyBody.InversePositive

end
