/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicDistanceSum
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The quadratic form of the plaquettes with a common link

For numbers `v_q`, one for each pair of directions, and phases `χ(z)`, `z` a point of the torus, let
`P` be the sum of `|v_q - χ(z) v_{q'}|²` over the plaquettes `(z, q) ≠ (0, q')` with a common link.
If `χ(e_μ)` has the real part `cos k_μ`, then

`∑_μ (1 - cos k_μ) ∑_q |v_q|² + ∑_{q, q'} |v_q - v_{q'}|² ≤ (17 D n + 4 n²) P`,

`n` the number of the pairs of directions (`LGT.sum_le_neighbourForm`). The constant is not
optimized.

*Proof.* The plaquettes `(e_μ, q)` and `(0, q)` have a common link if `μ` belongs to `q`, and so
have `(0, q)` and `(0, q')` if `q` and `q'` have a common direction. Any two pairs of directions are
connected by a third one that has a direction in common with both.
-/

open Finset

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]

/-- The plaquette `(z, q)` is different from `(0, q')` and has a link in common with it. -/
def IsNeighbour (z : Fin D → ZMod L) (q q' : {μν : Fin D × Fin D // μν.1 < μν.2}) : Prop :=
  (z, q) ≠ (0, q') ∧ ¬Disjoint (hypercubicSquares L D (z, q)).2.links
    (hypercubicSquares L D (0, q')).2.links

open Classical in
/-- **The quadratic form of the neighbouring plaquettes** with the phases `χ`. -/
def neighbourForm (χ : (Fin D → ZMod L) → ℂ) (v : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ) : ℝ :=
  ∑ z, ∑ q, ∑ q', if IsNeighbour z q q' then ‖v q - χ z * v q'‖ ^ 2 else 0

omit [Fact (1 < L)] in
theorem le_neighbourForm (χ : (Fin D → ZMod L) → ℂ) (v : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ)
    {z : Fin D → ZMod L} {q q' : {μν : Fin D × Fin D // μν.1 < μν.2}} (h : IsNeighbour z q q') :
    ‖v q - χ z * v q'‖ ^ 2 ≤ neighbourForm χ v := by
  classical
  have h0 : ∀ z q q', 0 ≤ if IsNeighbour z q q' then ‖v q - χ z * v q'‖ ^ 2 else 0 :=
    fun z q q' ↦ by split_ifs <;> positivity
  have h1 := single_le_sum (f := fun q' ↦ if IsNeighbour z q q' then ‖v q - χ z * v q'‖ ^ 2 else 0)
    (fun q' _ ↦ h0 z q q') (mem_univ q')
  have h2 := single_le_sum (f := fun q ↦ ∑ q', if IsNeighbour z q q' then
    ‖v q - χ z * v q'‖ ^ 2 else 0) (fun q _ ↦ sum_nonneg fun q' _ ↦ h0 z q q') (mem_univ q)
  have h3 := single_le_sum (f := fun z ↦ ∑ q, ∑ q', if IsNeighbour z q q' then
    ‖v q - χ z * v q'‖ ^ 2 else 0)
    (fun z _ ↦ sum_nonneg fun q _ ↦ sum_nonneg fun q' _ ↦ h0 z q q') (mem_univ z)
  rw [ite_eq_left h] at h1
  exact h1.trans (h2.trans h3)

omit [Fact (1 < L)] in
theorem neighbourForm_nonneg (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ) : 0 ≤ neighbourForm χ v := by
  classical
  exact sum_nonneg fun z _ ↦ sum_nonneg fun q _ ↦ sum_nonneg fun q' _ ↦ by
    split_ifs <;> positivity

/-- Two plaquettes with a common link have at most the distance two. -/
theorem IsNeighbour.dist_le {z : Fin D → ZMod L} {q q' : {μν : Fin D × Fin D // μν.1 < μν.2}}
    (h : IsNeighbour z q q') : (hypercubicNeighbours L D).dist 0 z ≤ 2 := by
  obtain ⟨⟨w, κ⟩, h1, h2⟩ := Finset.not_disjoint_iff.1 h.2
  have h3 : ∀ {x : Fin D → ZMod L} {q : {μν : Fin D × Fin D // μν.1 < μν.2}},
      (w, κ) ∈ (hypercubicSquares L D (x, q)).2.links → (hypercubicNeighbours L D).dist x w ≤ 1 :=
    fun {x q} hx ↦ by
      have h4 : ∀ μ, (hypercubicNeighbours L D).dist x (x + Pi.single μ 1) ≤ 1 := fun μ ↦
        (SimpleGraph.dist_eq_one_iff_adj.2 (hypercubicNeighbours_adj_single x μ)).le
      rcases mem_links_hypercubicSquares_iff.1 hx with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
      · simp
      · exact h4 _
      · simp
      · exact h4 _
  have h4 : (hypercubicNeighbours L D).Connected := ⟨reachable_hypercubicNeighbours⟩
  have h5 := h4.dist_triangle (u := 0) (v := w) (w := z)
  have h6 := h3 h1
  rw [SimpleGraph.dist_comm] at h6
  exact h5.trans (add_le_add (h3 h2) h6)

omit [NeZero L] in
/-- The translation by a direction of the plaquette. -/
theorem isNeighbour_single {q : {μν : Fin D × Fin D // μν.1 < μν.2}} {μ : Fin D}
    (hμ : μ = q.val.1 ∨ μ = q.val.2) : IsNeighbour (Pi.single μ 1 : Fin D → ZMod L) q q := by
  have h0 : (Pi.single μ 1 : Fin D → ZMod L) ≠ 0 := fun h ↦ by
    have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨fun h ↦ h0 (congrArg Prod.fst h), (not_disjoint_links_hypercubicSquares_iff h0 q).2
    ⟨μ, hμ, .inl (zero_add _).symm⟩⟩

omit [NeZero L] in
/-- Two plaquettes at the same point with a common direction. -/
theorem isNeighbour_zero {q q' : {μν : Fin D × Fin D // μν.1 < μν.2}} (hq : q ≠ q') {μ : Fin D}
    (hμ : μ = q.val.1 ∨ μ = q.val.2) (hμ' : μ = q'.val.1 ∨ μ = q'.val.2) :
    IsNeighbour (0 : Fin D → ZMod L) q q' := by
  refine ⟨fun h ↦ hq (congrArg Prod.snd h), not_disjoint_iff.2 ⟨(0, μ), ?_, ?_⟩⟩
  · rw [mem_links_hypercubicSquares_iff]
    tauto
  · rw [mem_links_hypercubicSquares_iff]
    tauto

theorem exists_directions_containing {μ ν : Fin D} (h : μ ≠ ν) :
    ∃ q : {μν : Fin D × Fin D // μν.1 < μν.2}, (μ = q.val.1 ∨ μ = q.val.2) ∧
      (ν = q.val.1 ∨ ν = q.val.2) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨⟨(μ, ν), h1⟩, .inl rfl, .inr rfl⟩
  · exact ⟨⟨(ν, μ), h1⟩, .inr rfl, .inl rfl⟩

private theorem norm_sq_sub_le (x y z : ℂ) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

/-- **The lower bound of the quadratic form.** -/
theorem sum_le_neighbourForm {χ : (Fin D → ZMod L) → ℂ} (h0 : χ 0 = 1) {k : Fin D → ℝ}
    (hχ : ∀ z, ‖χ z‖ = 1) (hk : ∀ μ, (χ (Pi.single μ 1)).re = Real.cos (k μ))
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * ∑ q, ‖v q‖ ^ 2 + ∑ q, ∑ q', ‖v q - v q'‖ ^ 2 ≤
      (17 * D * Fintype.card {μν : Fin D × Fin D // μν.1 < μν.2} +
        4 * (Fintype.card {μν : Fin D × Fin D // μν.1 < μν.2} : ℝ) ^ 2) * neighbourForm χ v := by
  set P := neighbourForm χ v with hP
  have hP0 : 0 ≤ P := neighbourForm_nonneg χ v
  -- pairs with a common direction
  have h1 : ∀ {q q' : {μν : Fin D × Fin D // μν.1 < μν.2}} {μ : Fin D},
      (μ = q.val.1 ∨ μ = q.val.2) → (μ = q'.val.1 ∨ μ = q'.val.2) → ‖v q - v q'‖ ^ 2 ≤ P :=
    fun {q q' μ} hμ hμ' ↦ by
      by_cases hq : q = q'
      · rw [hq, sub_self, norm_zero, zero_pow two_ne_zero]
        exact hP0
      · have h2 := le_neighbourForm χ v (isNeighbour_zero (L := L) hq hμ hμ')
        rwa [h0, one_mul] at h2
  have h2 : ∀ q q', ‖v q - v q'‖ ^ 2 ≤ 4 * P := fun q q' ↦ by
    by_cases h3 : q.val.1 = q'.val.1
    · exact (h1 (.inl rfl) (.inl h3)).trans (by linarith)
    · obtain ⟨r, hr, hr'⟩ := exists_directions_containing h3
      have h4 := norm_sq_sub_le (v q) (v r) (v q')
      have h5 := h1 (q := q) (q' := r) (.inl rfl) hr
      have h6 := h1 (q := r) (q' := q') hr' (.inl rfl)
      linarith
  have hs : ∀ μ, 0 ≤ 1 - Real.cos (k μ) ∧ 1 - Real.cos (k μ) ≤ 2 := fun μ ↦
    ⟨sub_nonneg.2 (Real.cos_le_one _), by linarith [Real.neg_one_le_cos (k μ)]⟩
  have h3 : ∀ {q : {μν : Fin D × Fin D // μν.1 < μν.2}} {μ : Fin D},
      (μ = q.val.1 ∨ μ = q.val.2) → 2 * (1 - Real.cos (k μ)) * ‖v q‖ ^ 2 ≤ P := fun {q μ} hμ ↦ by
    have h4 := le_neighbourForm χ v (isNeighbour_single (L := L) hμ)
    have h5 : ‖1 - χ (Pi.single μ 1)‖ ^ 2 = 2 * (1 - Real.cos (k μ)) := by
      have h6 := hχ (Pi.single μ 1)
      have h7 : ‖χ (Pi.single μ 1)‖ ^ 2 = 1 := by rw [h6, one_pow]
      rw [← hk, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at *
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      nlinarith
    rwa [show v q - χ (Pi.single μ 1) * v q = (1 - χ (Pi.single μ 1)) * v q by ring, norm_mul,
      mul_pow, h5] at h4
  have h4 : ∀ μ q, (1 - Real.cos (k μ)) * ‖v q‖ ^ 2 ≤ 17 * P := fun μ q ↦ by
    obtain ⟨r, hr⟩ : ∃ r : {μν : Fin D × Fin D // μν.1 < μν.2}, μ = r.val.1 ∨ μ = r.val.2 := by
      by_cases h5 : μ = q.val.1
      · exact ⟨q, .inl h5⟩
      · obtain ⟨r, hr, -⟩ := exists_directions_containing h5
        exact ⟨r, hr⟩
    obtain ⟨h5, h6⟩ := hs μ
    have h7 := norm_sq_sub_le (v q) (v r) 0
    rw [sub_zero, sub_zero] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 h5
    have h9 := h3 hr
    have h10 := mul_le_mul h6 (h2 q r) (sq_nonneg _) zero_le_two
    linarith
  have h5 : (∑ μ, (1 - Real.cos (k μ))) * ∑ q, ‖v q‖ ^ 2 ≤
      17 * D * Fintype.card {μν : Fin D × Fin D // μν.1 < μν.2} * P := by
    rw [sum_mul_sum]
    refine (sum_le_sum fun μ _ ↦ sum_le_sum fun q _ ↦ h4 μ q).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h6 : ∑ q, ∑ q', ‖v q - v q'‖ ^ 2 ≤
      4 * (Fintype.card {μν : Fin D × Fin D // μν.1 < μν.2} : ℝ) ^ 2 * P := by
    refine (sum_le_sum fun q _ ↦ sum_le_sum fun q' _ ↦ h2 q q').trans (le_of_eq ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  linarith

end LGT

end
