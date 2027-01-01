/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.Balance
import LGTLean.Net.CommutingPencil.Cauchy
import LGTLean.Net.CommutingPencil.Reciprocals

/-!
# Strict total positivity along the positive eigenvector branch

Suppose `[X,T²] = [F,T]` with `X,F` diagonal. Take strictly decreasing entries
of `X` and positive off-diagonal entries of `T`. Select any finite ordered list
of parameters `a` and corresponding positive eigenvectors of `T - a X`.

We compare two eigenvectors at the extreme indices and then use the Cauchy
formula for all the minors. There is no normalization condition. In particular
one can undo the diagonal symmetrization from the balance theorem.

This is a sufficient criterion for the strict total positivity problem in
`docs/conjectures/seventh_casimir.md` (motivation, arXiv:2407.19181v2,
lines 883–885). It leaves the verification for the physical matrices separate.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.CommutingPencil

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {T : Matrix ι ι ℝ} {x f z : ι → ℝ} {a b : ℝ}
variable {w : ι → ℝ} {a' b' : ℝ} {l r : ι}

omit [Fintype ι] in
theorem bracket_pos (hp : ∀ i j, i ≠ j → 0 < T i j) (hx : StrictAnti x)
    {i j : ι} (h : i < j) : 0 < bracket T x i j :=
  div_pos (sub_pos.mpr (hx h)) (hp i j h.ne)

omit [Fintype ι] in
theorem bracket_nonneg (hp : ∀ i j, i ≠ j → 0 < T i j) (hx : StrictAnti x)
    {i j : ι} (h : i ≤ j) : 0 ≤ bracket T x i j := by
  rcases h.eq_or_lt with rfl | h
  · simp
  exact (bracket_pos hp hx h).le

omit [LinearOrder ι] in
private theorem mode_identity (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hz : IsPositiveMode T x a b z) (l i r : ι) :
    bracket T x l r * z l * z r =
      bracket T x i r * z i * z r + bracket T x l i * z l * z i := by
  have he := hq.reciprocal hT hp hz l i r
  have hl := (hz.1 l).ne'
  have hi := (hz.1 i).ne'
  have hr := (hz.1 r).ne'
  field_simp at he
  linear_combination he

omit [LinearOrder ι] in
private theorem mode_compare (hp : ∀ i j, i ≠ j → 0 < T i j)
    (hz : IsPositiveMode T x a b z) (hw : IsPositiveMode T x a' b' w)
    (i : ι) (h : ∀ k, z i * w k ≤ w i * z k) :
    a' * x i + b' ≤ a * x i + b := by
  have he : z i * ∑ k, T i k * w k ≤ w i * ∑ k, T i k * z k := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hik : i = k
    · subst k
      exact le_of_eq (by ring)
    rw [mul_left_comm, mul_left_comm (w i)]
    exact mul_le_mul_of_nonneg_left (h k) (hp i k hik).le
  rw [hz.2 i, hw.2 i] at he
  apply le_of_mul_le_mul_right _ (mul_pos (hz.1 i) (hw.1 i))
  linear_combination he

/-- Increasing the parameter strictly increases the ratio of the last entry to
the first. Any reversed order at the endpoints would persist throughout the
interval by the common plane formula, contradicting the two eigenvalue equations. -/
theorem IsQuadratic.endpoints (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hx : StrictAnti x)
    (hl : ∀ i, l ≤ i) (hr : ∀ i, i ≤ r) (hlr : l < r)
    (hz : IsPositiveMode T x a b z) (hw : IsPositiveMode T x a' b' w)
    (ha : a < a') : z r * w l < z l * w r := by
  by_contra! h
  have hs := sub_nonpos.mpr h
  have hp' := bracket_pos hp hx hlr
  have H (i : ι) := mode_identity hq hT hp hz l i r
  have H' (i : ι) := mode_identity hq hT hp hw l i r
  have ho : a' * x l + b' ≤ a * x l + b := by
    apply mode_compare hp hz hw
    intro i
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp' (hz.1 r)) (hw.1 r))
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (bracket_nonneg hp hx (hl i)) (hz.1 i).le) (hw.1 i).le) hs
    linear_combination hh + w i * w r * H i - z i * z r * H' i
  have he : a * x r + b ≤ a' * x r + b' := by
    apply mode_compare hp hw hz
    intro i
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp' (hz.1 l)) (hw.1 l))
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (bracket_nonneg hp hx (hr i)) (hz.1 i).le) (hw.1 i).le) hs
    linear_combination hh + z i * z l * H' i - w i * w l * H i
  have ht := mul_pos (sub_pos.mpr ha) (sub_pos.mpr (hx hlr))
  linarith

variable {κ : Type*} [PartialOrder κ] {Z : Matrix ι κ ℝ} {u v : κ → ℝ}

omit [Fintype ι] in
private theorem of_trivial_rows [Subsingleton ι] (hZ : ∀ i j, 0 < Z i j) :
    Z.IsStrictlyTotallyPos := by
  intro k rows cols hi _
  match k with
  | 0 => simp
  | 1 => simpa only [det_unique, submatrix_apply] using hZ (rows default) (cols default)
  | n + 2 =>
    have h := hi (Fin.succ_pos (0 : Fin (n + 1)))
    exact (h.ne (Subsingleton.elim _ _)).elim

/-- In a symmetric pencil, the columns of positive modes in increasing parameter
order form a strictly totally positive rectangular matrix. -/
theorem IsQuadratic.strictlyTotallyPos_of_symm (hq : IsQuadratic T x f) (hT : T.IsSymm)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hx : StrictAnti x) (hu : StrictMono u)
    (hZ : ∀ j, IsPositiveMode T x (u j) (v j) (fun i => Z i j)) :
    Z.IsStrictlyTotallyPos := by
  cases subsingleton_or_nontrivial ι with
  | inl h => exact of_trivial_rows fun i j => (hZ j).1 i
  | inr h =>
    cases isEmpty_or_nonempty κ with
    | inl h =>
      intro k rows cols _ _
      let _ : IsEmpty (Fin k) := Function.isEmpty cols
      rw [det_isEmpty]
      exact zero_lt_one
    | inr h =>
      obtain ⟨j₀⟩ := h
      obtain ⟨l, hl⟩ := Finite.exists_min (id : ι → ι)
      obtain ⟨r, hr⟩ := Finite.exists_max (id : ι → ι)
      have hlr : l < r := by
        refine lt_of_le_of_ne (hl r) ?_
        rintro rfl
        obtain ⟨i, hi⟩ := exists_ne l
        exact hi (le_antisymm (hr i) (hl i))
      have hp' := bracket_pos hp hx hlr
      let R (i : ι) := bracket T x i r
      let S (i : ι) := bracket T x l i
      let U (j : κ) := (Z l j)⁻¹
      let V (j : κ) := (Z r j)⁻¹
      have hd (i : ι) (j : κ) : R i * U j + S i * V j = bracket T x l r / Z i j := by
        simpa only [R, S, U, V, div_eq_mul_inv] using (hq.reciprocal hT hp (hZ j) l i r).symm
      have hd' (i : ι) (j : κ) : 0 < R i * U j + S i * V j :=
        (hd i j).symm ▸ div_pos hp' ((hZ j).1 i)
      have hR (i j : ι) (h : i < j) : 0 < R i * S j - S i * R j := by
        unfold R S
        rw [hq.plucker hT hp (hZ j₀) l i j r]
        exact mul_pos hp' (bracket_pos hp hx h)
      have hU (i j : κ) (h : i < j) : 0 < V i * U j - U i * V j := by
        have hlt := hq.endpoints hT hp hx hl hr hlr (hZ i) (hZ j) (hu h)
        unfold U V
        rw [sub_pos, ← mul_inv, ← mul_inv]
        exact (inv_lt_inv₀ (mul_pos ((hZ i).1 l) ((hZ j).1 r))
          (mul_pos ((hZ i).1 r) ((hZ j).1 l))).mpr hlt
      have H := (isStrictlyTotallyPos_homogeneousCauchy hd' hR hU).scale_rows
        (d := fun _ => bracket T x l r) (fun _ => hp')
      convert H using 1
      ext i j
      simp only [Matrix.of_apply, hd, inv_div]
      field_simp

/-- Strict total positivity for any real matrix satisfying the quadratic
commutator, with positive off-diagonal entries. No symmetry assumption or
normalization of the columns is required. -/
theorem IsQuadratic.strictlyTotallyPos (hq : IsQuadratic T x f)
    (hp : ∀ i j, i ≠ j → 0 < T i j) (hx : StrictAnti x) (hu : StrictMono u)
    (hZ : ∀ j, IsPositiveMode T x (u j) (v j) (fun i => Z i j)) :
    Z.IsStrictlyTotallyPos := by
  obtain ⟨d, hd, hs⟩ := hq.symmetrize hx.injective hp
  have h := (hq.conj_diagonal hd).strictlyTotallyPos_of_symm
    (Z := Matrix.of fun i j => d i * Z i j) (v := v) hs (rescale_pos hp hd) hx hu
    (fun j => (hZ j).conj_diagonal hd)
  have he := h.scale_rows (d := fun i => (d i)⁻¹) (fun i => inv_pos.mpr (hd i))
  convert he using 1
  ext i j
  simp only [Matrix.of_apply, inv_mul_cancel_left₀ (hd i).ne']

end ManyBody.CommutingPencil
