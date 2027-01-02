/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourForm

/-!
# The quadratic form of neighbouring plaquettes with labels

On the torus `(ℤ_L)^D` a plaquette is a pair `(z, q)` of a vertex `z` and a pair of directions
`q = (μ, ν)`, `μ < ν`. Two different plaquettes are neighbours if they have a common link
(`LGT.IsNeighbour`). Let `R` be a finite set of labels, for example the internal states of a
plaquette, let `v` have an entry `v_{(q, i)}` for each `q` and each label `i : R`, and let `χ` be a
complex function on the torus. This file defines

  `Q(v) = ∑ |v_{(q, i)} - χ(z) v_{(q', j)}|²`,

the sum over all `z`, `q`, `q'`, `i`, `j` such that `(z, q)` and `(0, q')` are equal or neighbours
(`LGT.internalNeighbourForm`), and reduces estimates for it to the form `P(w)` without labels, in
which `(z, q)` and `(0, q')` are neighbours (`LGT.neighbourForm`). If `χ(0) = 1`, `s ≥ 0`, `C ≥ 1`
and

  `s ∑ |w_q|² + ∑_{q, q'} |w_q - w_{q'}|² ≤ C P(w)` for all `w`,

then the same inequality holds for `v` and `Q(v)` with the constant `(n + n²) C`, where `n` is the
number of pairs `(q, i)`.

*Proof.* If one label is chosen for each `q`, then `P` of the resulting vector is at most `Q(v)`.
Any two entries `v_{(q, i)}`, `v_{(q', j)}` with `q ≠ q'` occur together in such a choice, and
differences with `q = q'` are terms of `Q(v)` at `z = 0`.

## Main definitions

* `LGT.internalNeighbourForm` — the quadratic form `Q`.

## Main results

* `LGT.neighbourForm_le_internal` — the choice of one label for each pair of directions.
* `LGT.sum_le_internalNeighbourForm` — the comparison with the form without labels.
-/

open Finset

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] {R : Type*} [Fintype R]

open Classical in
/-- The sum of `|v_{(q, i)} - χ(z) v_{(q', j)}|²` over the displacements `z`, the pairs of
directions `q`, `q'` and the labels `i`, `j` such that the plaquettes `(z, q)` and `(0, q')` are
equal or have a common link. -/
def internalNeighbourForm (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) : ℝ :=
  ∑ z, ∑ i, ∑ j, if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then
    ‖v i - χ z * v j‖ ^ 2 else 0

theorem internalNeighbourForm_nonneg (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) :
    0 ≤ internalNeighbourForm χ v := by
  unfold internalNeighbourForm
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

/-- For any choice `f q` of a label for each pair of directions `q`, the form without labels of the
vector `v_{(q, f q)}` is at most the form with labels of `v`. -/
theorem neighbourForm_le_internal (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ)
    (f : {μν : Fin D × Fin D // μν.1 < μν.2} → R) :
    neighbourForm χ (fun q ↦ v (q, f q)) ≤ internalNeighbourForm χ v := by
  classical
  let e := fun q ↦ (q, f q)
  have he : Function.Injective e := fun _ _ h ↦ congrArg Prod.fst h
  rw [neighbourForm, internalNeighbourForm]
  refine sum_le_sum fun z _ ↦ sum_le_sum_of_injOn e he.injOn (subset_univ _)
    (fun q _ ↦ ?_) fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  refine sum_le_sum_of_injOn e he.injOn (subset_univ _) (fun q' _ ↦ ?_) fun _ _ _ ↦ by
    split_ifs <;> positivity
  dsimp only [e]
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (.inr h)).elim
  · positivity
  · exact le_rfl

/-- If `χ(0) = 1`, the squared difference of two entries with the same pair of directions is at
most the form with labels. -/
theorem le_internalNeighbourForm {χ : (Fin D → ZMod L) → ℂ} (h0 : χ 0 = 1)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) (i j) (h : i.1 = j.1) :
    ‖v i - v j‖ ^ 2 ≤ internalNeighbourForm χ v := by
  classical
  let f := fun (z : Fin D → ZMod L) (i j : {μν : Fin D × Fin D // μν.1 < μν.2} × R) ↦
    if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then ‖v i - χ z * v j‖ ^ 2 else 0
  have hp : ∀ z i j, 0 ≤ f z i j := fun z i j ↦ by dsimp [f]; split_ifs <;> positivity
  calc _ = f 0 i j := by simp [f, h0, h]
    _ ≤ ∑ j', f 0 i j' := single_le_sum (fun j' _ ↦ hp 0 i j') (mem_univ _)
    _ ≤ ∑ i', ∑ j', f 0 i' j' := single_le_sum
      (fun i' _ ↦ sum_nonneg fun j' _ ↦ hp 0 i' j') (mem_univ _)
    _ ≤ ∑ z, ∑ i', ∑ j', f z i' j' := single_le_sum
      (fun z _ ↦ sum_nonneg fun i' _ ↦ sum_nonneg fun j' _ ↦ hp z i' j') (mem_univ _)
    _ = _ := by unfold internalNeighbourForm; rfl

/-- Let `χ(0) = 1`, `s ≥ 0` and `C ≥ 1`. If `s ∑ |w_q|² + ∑ |w_q - w_{q'}|²` is at most `C` times
the form without labels for all `w`, then the same inequality holds for vectors with labels and the
form with labels, with the constant `(m + m²) C`, `m` the number of entries. -/
theorem sum_le_internalNeighbourForm {χ : (Fin D → ZMod L) → ℂ} (h0 : χ 0 = 1)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 1 ≤ C)
    (h : ∀ w : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ,
      s * ∑ q, ‖w q‖ ^ 2 + ∑ q, ∑ q', ‖w q - w q'‖ ^ 2 ≤ C * neighbourForm χ w)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) :
    let m : ℝ := Fintype.card ({μν : Fin D × Fin D // μν.1 < μν.2} × R)
    s * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
      (m + m ^ 2) * C * internalNeighbourForm χ v := by
  classical
  intro m
  have hc : 0 ≤ C := by linarith
  set P := internalNeighbourForm χ v with hP
  have h1 : ∀ f : {μν : Fin D × Fin D // μν.1 < μν.2} → R,
      s * ∑ q, ‖v (q, f q)‖ ^ 2 + ∑ q, ∑ q', ‖v (q, f q) - v (q', f q')‖ ^ 2 ≤ C * P :=
    fun f ↦ (h _).trans (mul_le_mul_of_nonneg_left (neighbourForm_le_internal χ v f) hc)
  have h2 : ∀ i, s * ‖v i‖ ^ 2 ≤ C * P := fun ⟨q, r⟩ ↦ by
    refine le_trans ?_ (h1 fun _ ↦ r)
    exact (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun q' ↦ ‖v (q', r)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ q)) hs).trans
      (le_add_of_nonneg_right (by positivity))
  have h3 : ∀ i j, ‖v i - v j‖ ^ 2 ≤ C * P := fun ⟨q, r⟩ ⟨q', r'⟩ ↦ by
    by_cases hq : q = q'
    · exact (le_internalNeighbourForm h0 v _ _ hq).trans
        (le_mul_of_one_le_left (internalNeighbourForm_nonneg χ v) hC)
    let f := fun u ↦ if u = q then r else r'
    have h4 : v (q, r) = v (q, f q) := by simp [f]
    have h5 : v (q', r') = v (q', f q') := by simp [f, Ne.symm hq]
    rw [h4, h5]
    refine le_trans ?_ (h1 f)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc _ ≤ ∑ t, ‖v (q, f q) - v (t, f t)‖ ^ 2 :=
          single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ q')
      _ ≤ _ := single_le_sum (f := fun u ↦ ∑ t, ‖v (u, f u) - v (t, f t)‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ q)
  rw [Finset.mul_sum]
  refine (add_le_add (sum_le_sum fun i _ ↦ h2 i)
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h3 i j)).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, m]
  ring

end LGT
