/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicInternal
import LGTLean.Gauge.Lattices.HypercubicNeighbourSpectrum

/-!
# Poincaré comparison independent of the number of internal states

Between adjacent plaquettes the complete set of couplings gives the
difference of the sums, plus half the spread of each fibre. Reversing the
bond exchanges the two spread contributions. Each fibre occurs at both
ends `8 D - 12` times and the equal-plaquette terms pay for one further
copy. This gives an exact orthogonal splitting and the scalar comparison
constant `D/4` for *every* finite label space, including the empty one.
-/

open ManyBody Finset

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] {R : Type*} [Fintype R]

omit [NeZero L] in
private theorem neighbour_reverse (hL : 3 ≤ L) {z : Fin D → ZMod L} {q p : PairIndex (Fin D)}
    (h : IsNeighbour z q p) : IsNeighbour (-z) p q := by
  have : Fact (1 < L) := ⟨by omega⟩
  have move (w x : Fin D → ZMod L) (μ : Fin D) (r : PairIndex (Fin D)) :
      (-z + w, μ) ∈ (hypercubicSquares L D (-z + x, r)).2.links ↔
        (w, μ) ∈ (hypercubicSquares L D (x, r)).2.links := by
    simp only [mem_links_hypercubicSquares_iff, add_assoc, add_right_inj]
  obtain ⟨⟨w, μ⟩, hq, hp⟩ := not_disjoint_iff.mp h.2
  refine ⟨fun he ↦ h.1 ?_, not_disjoint_iff.mpr ⟨(-z + w, μ), ?_, ?_⟩⟩
  · obtain ⟨hz, rfl⟩ := Prod.mk.inj he
    simp [neg_eq_zero.mp hz]
  · exact (congrArg (fun x ↦ (-z + w, μ) ∈ (hypercubicSquares L D (x, p)).2.links)
      (add_zero (-z))).mp ((move w 0 μ p).mpr hp)
  · exact (congrArg (fun x ↦ (-z + w, μ) ∈ (hypercubicSquares L D (x, q)).2.links)
      (neg_add_cancel z)).mp ((move w z μ q).mpr hq)

open Classical in
private theorem sum_neighbour_spread (hL : 3 ≤ L) (b : PairIndex (Fin D) → ℝ) :
    ∑ z : Fin D → ZMod L, ∑ q, ∑ p, ((if IsNeighbour z q p then b p / 2 else 0) +
        (if (z, q) = (0, p) then b p / 2 else 0)) =
      (4 * (D : ℝ) - 11 / 2) * ∑ p, b p := by
  have hr (p : PairIndex (Fin D)) :
      ∑ z : Fin D → ZMod L, ∑ q, ((if IsNeighbour z q p then b p / 2 else 0) +
        (if (z, q) = (0, p) then b p / 2 else 0)) = (4 * (D : ℝ) - 11 / 2) * b p := by
    rw [← Fintype.sum_prod_type' (fun z q ↦ (if IsNeighbour z q p then b p / 2 else 0) +
      (if (z, q) = (0, p) then b p / 2 else 0)), sum_add_distrib, sum_ite_eq',
      ite_eq_left (mem_univ _), ← sum_filter, sum_const, nsmul_eq_mul]
    have : Fact (1 < L) := ⟨by omega⟩
    have he : #(univ.filter (fun r : (Fin D → ZMod L) × PairIndex (Fin D) ↦
        IsNeighbour r.1 r.2 p)) + 12 = 8 * D := by
      convert card_common_link_all hL (0, p) using 3
      refine filter_congr (fun r _ ↦ ?_)
      exact and_congr Iff.rfl (not_congr (disjoint_comm
        (a := (hypercubicSquares L D r).2.links)
        (b := (hypercubicSquares L D (0, p)).2.links)))
    have he' := congrArg (fun n : ℕ ↦ (n : ℝ)) he
    push_cast at he'
    linear_combination b p / 2 * he'
  rw [mul_sum]
  simp_rw [← hr]
  rw [sum_comm (s := (univ : Finset (PairIndex (Fin D)))) (t := (univ : Finset (Fin D → ZMod L)))]
  exact sum_congr rfl fun _ _ ↦ sum_comm

open Classical in
private theorem sum_neighbour_spread_left (hL : 3 ≤ L) (b : PairIndex (Fin D) → ℝ) :
    ∑ z : Fin D → ZMod L, ∑ q, ∑ p, ((if IsNeighbour z q p then b q / 2 else 0) +
        (if (z, q) = (0, p) then b q / 2 else 0)) =
      (4 * (D : ℝ) - 11 / 2) * ∑ q, b q := by
  rw [← sum_neighbour_spread hL b]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun z ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  have he : IsNeighbour z q p ↔ IsNeighbour (-z) p q :=
    ⟨neighbour_reverse hL, fun h ↦ by simpa using neighbour_reverse hL h⟩
  simp only [Equiv.neg_apply, he, Prod.mk.injEq, neg_eq_zero, eq_comm (a := p)]

open Classical in
/-- Splitting at each pair of fibres works even at period two, where
some plaquettes share two links. -/
theorem internalNeighbourForm_spread {χ : (Fin D → ZMod L) → ℂ}
    (hχ : ∀ z, ‖χ z‖ = 1) (h0 : χ 0 = 1) (v : PairIndex (Fin D) × R → ℂ) :
    let b := fun p ↦ spreadSq fun i ↦ v (p, i)
    internalNeighbourForm χ v = neighbourForm χ (fun q ↦ ∑ i, v (q, i)) +
      ((∑ z : Fin D → ZMod L, ∑ q, ∑ p, ((if IsNeighbour z q p then b p / 2 else 0) +
          (if (z, q) = (0, p) then b p / 2 else 0))) +
       ∑ z : Fin D → ZMod L, ∑ q, ∑ p, ((if IsNeighbour z q p then b q / 2 else 0) +
          (if (z, q) = (0, p) then b q / 2 else 0))) := by
  intro b
  rw [neighbourForm, internalNeighbourForm]
  simp_rw [Fintype.sum_prod_type]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib, sum_comm (s := (univ : Finset R))]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases he : (z, q) = (0, p)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp [IsNeighbour, h0, b, spreadSq]
  by_cases hn : IsNeighbour z q p
  · simp only [hn, he, or_true, ite_true, ite_false, add_zero]
    rw [sum_norm_sub_phase_sq (fun i ↦ v (q, i)) (fun i ↦ v (p, i)) (hχ z)]
    unfold b
    ring
  simp [he, hn]

/-- The scalar field and the fluctuations within each fibre decouple
exactly. This identity holds even for an empty fibre. -/
theorem internalNeighbourForm_eq (hL : 3 ≤ L) {χ : (Fin D → ZMod L) → ℂ}
    (hχ : ∀ z, ‖χ z‖ = 1) (h0 : χ 0 = 1) (v : PairIndex (Fin D) × R → ℂ) :
    internalNeighbourForm χ v = neighbourForm χ (fun q ↦ ∑ i, v (q, i)) +
      (8 * (D : ℝ) - 11) * ∑ q, spreadSq (fun i ↦ v (q, i)) := by
  rw [internalNeighbourForm_spread hχ h0 v, sum_neighbour_spread hL,
    sum_neighbour_spread_left hL]
  ring

private theorem phase_and_size_le (hD : 2 ≤ D) (k : Fin D → ℝ) :
    (∑ μ, (1 - Real.cos (k μ))) / 4 + Fintype.card (PairIndex (Fin D)) ≤
      (D : ℝ) / 4 * (8 * D - 11) := by
  have hc := two_mul_card_pairIndex_real (by omega : 1 ≤ D)
  have hs : ∑ μ, (1 - Real.cos (k μ)) ≤ D * (2 : ℝ) := by
    simpa using sum_le_sum (s := univ) fun μ _ ↦
      (show 1 - Real.cos (k μ) ≤ 2 by linarith [Real.neg_one_le_cos (k μ)])
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  nlinarith

/-- For torus characters the comparison costs at most `D/4`,
regardless of the cardinality of `R`. -/
theorem sum_le_internalNeighbourForm_character [Fact (1 < L)] (hL : 3 ≤ L)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : PairIndex (Fin D) × R → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
      ((D : ℝ) / 4) * internalNeighbourForm (fun z ↦ χ (-z)) v := by
  rcases isEmpty_or_nonempty (PairIndex (Fin D)) with h | ⟨⟨⟨i, j⟩, hij⟩⟩
  · simp [internalNeighbourForm]
  have hD : 2 ≤ D := by change i < j at hij; omega
  cases isEmpty_or_nonempty R
  · simp [internalNeighbourForm]
  let s := ∑ μ, (1 - Real.cos (k μ))
  have hs : 0 ≤ s := sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  let C := (D : ℝ) / 4
  let w := fun q ↦ ∑ i, v (q, i)
  let b := ∑ q, spreadSq fun i ↦ v (q, i)
  have hb : 0 ≤ b := sum_nonneg fun _ _ ↦ spreadSq_nonneg _
  have hn : normSqSum v ≤ normSqSum w + b / 4 := by
    have he : (Fintype.card R : ℝ) * normSqSum v = normSqSum w + b / 2 := normSqSum_prod v
    rcases subsingleton_or_nontrivial R with h | h
    · have h₁ : Fintype.card R = 1 := Fintype.card_eq_one_iff.mpr
        ⟨Classical.arbitrary R, fun _ ↦ Subsingleton.elim _ _⟩
      have h₀ : b = 0 := sum_eq_zero fun _ _ ↦ sum_eq_zero fun i _ ↦
        sum_eq_zero fun j _ ↦ by rw [Subsingleton.elim i j]; simp
      simpa [h₁, h₀] using he.le
    · have h₂ : (2 : ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.one_lt_card
      linarith only [he, mul_le_mul_of_nonneg_right h₂ (normSqSum_nonneg v), normSqSum_nonneg w]
  have hw := sum_le_neighbourForm_character hL hk w
  change s * normSqSum v + spreadSq v ≤ C * _
  rw [spreadSq_prod, internalNeighbourForm_eq hL (fun _ ↦ AddChar.norm_apply _ _) (by simp)]
  change s * normSqSum w + spreadSq w ≤ C * _ at hw
  change s * normSqSum v + (spreadSq w + Fintype.card (PairIndex (Fin D)) * b) ≤
    C * (neighbourForm _ w + _ * b)
  unfold C at hw ⊢
  linarith only [hw, mul_le_mul_of_nonneg_left hn hs,
    mul_le_mul_of_nonneg_right (phase_and_size_le hD k) hb]

/-- Lift a scalar trial field to any nonempty finite fibre, preserving
both its full pair variation and its neighbour form. -/
theorem exists_internalNeighbourForm_lift [Nonempty R] (hL : 3 ≤ L)
    {χ : (Fin D → ZMod L) → ℂ} (hχ : ∀ z, ‖χ z‖ = 1) (h0 : χ 0 = 1)
    (w : PairIndex (Fin D) → ℂ) :
    ∃ v : PairIndex (Fin D) × R → ℂ, spreadSq v = spreadSq w ∧
      internalNeighbourForm χ v = neighbourForm χ w := by
  let v : PairIndex (Fin D) × R → ℂ := fun p ↦ w p.1 / (Fintype.card R : ℂ)
  have hw : (fun q ↦ ∑ i, v (q, i)) = w := by
    funext q
    have hn : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [v, mul_div_cancel₀ _ hn]
  have hb : (∑ q, spreadSq (fun i ↦ v (q, i))) = 0 := by simp [v, spreadSq]
  exact ⟨v, by rw [spreadSq_prod, hw, hb, mul_zero, add_zero],
    by rw [internalNeighbourForm_eq hL hχ h0, hw, hb, mul_zero, add_zero]⟩

/-- For every nonempty finite fibre, the optimal zero-momentum constant
is unchanged. Constant-on-fibre modes still attain it. -/
theorem internalNeighbourForm_one_optimal [Fact (1 < L)] [Nonempty R]
    (hL : 3 ≤ L) (hD : 3 ≤ D) :
    IsLeast {C : ℝ | ∀ v : PairIndex (Fin D) × R → ℂ,
      spreadSq v ≤ C * internalNeighbourForm (fun _ : Fin D → ZMod L ↦ 1) v} ((D - 1) / 8) := by
  have hopt := neighbourForm_one_optimal hL hD
  have hf := internalNeighbourForm_eq hL (D := D) (R := R) (χ := fun _ ↦ 1) (by simp) rfl
  refine ⟨fun v ↦ ?_, fun C hC ↦ hopt.2 (fun w ↦ ?_)⟩
  · have hc := two_mul_card_pairIndex_real (by omega : 1 ≤ D)
    have ha : (Fintype.card (PairIndex (Fin D)) : ℝ) ≤ ((D - 1) / 8) * (8 * D - 11) := by
      have hd : 3 ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    rw [spreadSq_prod, hf, mul_add, ← mul_assoc]
    exact add_le_add (hopt.1 _) (mul_le_mul_of_nonneg_right ha
      (sum_nonneg fun _ _ ↦ spreadSq_nonneg _))
  · obtain ⟨v, hs, he⟩ := exists_internalNeighbourForm_lift (R := R) (χ := fun _ ↦ 1)
      hL (by simp) rfl w
    rw [← hs, ← he]
    exact hC v

end LGT

end
