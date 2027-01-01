/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LadderExcess

/-!
# The effect of fixed spins and the probability to be joined to them

The Ising model on a finite graph in random clusters. Let `X(χ)` be the effect on the mean of `χ` of
the spins `+1` on a set `B` (`LGT.Ising.excess`), and `θ_x` the mean of `σ_x` with these spins, the
probability that `x` is joined to `B`. Then `X(σ_x σ_y) ≤ θ_x` for all `x` and `y`
(`LGT.Ising.excess_pair_le`), also if the correlation is compared with that of the model without the
vertices of `B` (`LGT.Ising.clusterMean_pair_le`). For every set `S ∋ x` that does not meet `B`

`θ_x ≤ Σ_e t_e ⟨σ_x σ_{u_e}⟩_S θ_{v_e}` (`LGT.Ising.plusMean_le_sum_leaving`),

the sum over the links `e` that leave `S` from `u_e` to `v_e`, the inequality of Simon and Lieb with
fixed spins. So a finite criterion for the decay of the correlations also gives the decay of the
effect of fixed spins.

*Proof.* The clusters that are not joined to `B` are those of a free model on a smaller set of
vertices, whose correlations are at most those of the free model on all vertices. For the second
statement add links with the coupling one between the vertices of `B` and use
`LGT.Ising.simon_lieb`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {a : E → ℝ}

/-- The correlations increase with the couplings of the random clusters. -/
theorem clusterMean_pair_mono {a a' : E → ℝ} (ha : ∀ e, 0 ≤ a e) (haa : ∀ e, a e ≤ a' e)
    (x y : V) : clusterMean src dst a ⊤ (at' x * at' y) ≤
      clusterMean src dst a' ⊤ (at' x * at' y) := by
  have key : ∀ a : E → ℝ, (∀ e, 0 ≤ a e) → clusterMean src dst a ⊤ (at' x * at' y) =
      mean src dst (fun e ↦ a e / (2 + a e)) fun σ ↦ spin {x} σ * spin {y} σ := fun a ha ↦ by
    refine (mean_pair_eq_clusterMean (fun e ↦ ?_) (fun e ↦ ?_) x y).symm
    · rw [div_lt_one (by linarith [ha e])]
      linarith
    · have h1 : 2 + a e ≠ 0 := by linarith [ha e]
      field_simp
      ring
  have ha' : ∀ e, 0 ≤ a' e := fun e ↦ (ha e).trans (haa e)
  rw [key a ha, key a' ha']
  refine mean_mono (fun e ↦ div_nonneg (ha e) (by linarith [ha e])) (fun e ↦ ?_) (fun e ↦ ?_)
    ((isPositive_spin _).mul (isPositive_spin _))
  · rw [div_le_div_iff₀ (by linarith [ha e]) (by linarith [ha' e])]
    linarith [haa e]
  · rw [div_lt_one (by linarith [ha' e])]
    linarith

/-- If `x` is not joined to `B` but its spin is that of `y` for all compatible configurations, the
links between vertices that are not joined to `B` are enough for that. -/
theorem trivOn_pair_le {B : Finset V} (ω : Finset E) (x y : V) :
    trivOn (at' x * at' y) (comp (equalEnds src dst) (plus B) ω) ≤
      trivOn (at' x) (comp (equalEnds src dst) (plus B) ω) +
        (1 - trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) *
          trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤
            (ω ∩ insideLinks src dst (unforced src dst B ω))) := by
  classical
  set S := unforced src dst B ω with hS
  rw [trivOn_at' x ω]
  by_cases hx : x ∈ S
  swap
  · rw [ite_eq_right hx]
    linarith [trivOn_le_one (at' x * at' y) (comp (equalEnds src dst) (plus B) ω)]
  rw [ite_eq_left hx, sub_zero, one_mul, zero_add]
  by_cases h : ∀ σ ∈ comp (equalEnds src dst) (plus B) ω, (at' x * at' y) σ = 1
  swap
  · rw [show trivOn (at' x * at' y) (comp (equalEnds src dst) (plus B) ω) = 0 from ite_eq_right h]
    exact trivOn_nonneg _ _
  have hy : y ∈ S := by
    by_contra hy
    obtain ⟨σ, hσ, h1⟩ := mem_unforced.1 hx
    have h2 := h σ hσ
    change σ x * σ y = 1 at h2
    rw [eq_one_of_notMem hy hσ, mul_one] at h2
    exact h1 h2
  have h3 : ∀ τ ∈ comp (equalEnds src dst) ⊤ (ω ∩ insideLinks src dst S),
      (at' x * at' y) τ = 1 := fun τ hτ ↦ by
    have h4 := h (fun v ↦ if v ∈ S then τ v else 1) (mem_comp.2 ⟨fun b hb ↦
      ite_eq_right fun hbS ↦ disjoint_left.1 (disjoint_unforced ω) hbS hb, fun e he ↦ by
        rw [mem_equalEnds]
        have h5 := unforced_ends (src := src) (dst := dst) (B := B) he
        by_cases h6 : src e ∈ S
        · rw [ite_eq_left h6, ite_eq_left (h5.1 h6)]
          exact (mem_comp.1 hτ).2 e (mem_inter.2 ⟨he, mem_insideLinks.2 ⟨h6, h5.1 h6⟩⟩)
        · rw [ite_eq_right h6, ite_eq_right (mt h5.2 h6)]⟩)
    change (if x ∈ S then τ x else 1) * (if y ∈ S then τ y else 1) = 1 at h4
    rwa [ite_eq_left hx, ite_eq_left hy] at h4
  rw [show trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤ (ω ∩ insideLinks src dst S)) = 1
    from ite_eq_left h3]
  exact trivOn_le_one _ _

/-- **Fixed spins against free ones.** The correlation with the spins `+1` on `B` exceeds that of
the model on the other vertices only, without any link to `B`, by at most the probability that one
of the two vertices is joined to `B`. -/
theorem clusterMean_pair_le (ha : ∀ e, 0 ≤ a e) (B : Finset V) (x y : V) :
    clusterMean src dst a (plus B) (at' x * at' y) ≤ clusterMean src dst a (plus B) (at' x) +
      clusterMean src dst (inner src dst Bᶜ a) ⊤ (at' x * at' y) := by
  classical
  set w := RandomCluster.weight (equalEnds src dst) a (plus B) with hw
  have hw0 : ∀ ω, 0 ≤ w ω := RandomCluster.weight_nonneg ha _
  have hZ : 0 < ∑ ω, w ω := RandomCluster.sum_weight_pos ha _
  set f := clusterMean src dst (inner src dst Bᶜ a) ⊤ (at' x * at' y) with hf
  have h1 : ∑ ω, (1 - trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) *
      trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤
        (ω ∩ insideLinks src dst (unforced src dst B ω))) * w ω ≤ f * ∑ ω, w ω := by
    rw [← sum_fiberwise univ (unforced src dst B), ← sum_fiberwise univ (unforced src dst B)
      (fun ω ↦ w ω), mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    by_cases hSB : Disjoint S B
    swap
    · have h3 : (univ.filter fun ω ↦ unforced src dst B ω = S) = ∅ :=
        filter_eq_empty_iff.2 fun ω _ h ↦ hSB (h ▸ disjoint_unforced ω)
      rw [h3, sum_empty, sum_empty, mul_zero]
    have h2 : ∑ ω with unforced src dst B ω = S,
        (1 - trivOn (at' x) (comp (equalEnds src dst) (plus B) ω)) *
          trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤
            (ω ∩ insideLinks src dst (unforced src dst B ω))) * w ω ≤
        ∑ ω with unforced src dst B ω = S, trivOn (at' x * at' y) (comp (equalEnds src dst) ⊤
          (ω ∩ insideLinks src dst S)) * w ω := sum_le_sum fun ω hω ↦ by
      rw [(mem_filter.1 hω).2]
      refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (trivOn_nonneg _ _) ?_) (hw0 ω)
      linarith [trivOn_nonneg (at' x) (comp (equalEnds src dst) (plus B) ω)]
    refine h2.trans ?_
    rw [hw, sum_unforced_trivOn ha hSB]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun ω _ ↦ hw0 ω)
    have hin : ∀ e, Inside src dst S e → Inside src dst Bᶜ e := fun e he ↦
      ⟨mem_compl.2 (disjoint_left.1 hSB he.1), mem_compl.2 (disjoint_left.1 hSB he.2)⟩
    refine clusterMean_pair_mono (fun e ↦ ?_) (fun e ↦ ?_) x y
    · unfold inner
      split_ifs
      exacts [ha e, le_rfl]
    · unfold inner
      by_cases h4 : Inside src dst S e
      · rw [ite_eq_left h4, ite_eq_left (hin e h4)]
      · rw [ite_eq_right h4]
        split_ifs
        exacts [ha e, le_rfl]
  have h2 : ∑ ω, trivOn (at' x * at' y) (comp (equalEnds src dst) (plus B) ω) * w ω ≤
      ∑ ω, trivOn (at' x) (comp (equalEnds src dst) (plus B) ω) * w ω + f * ∑ ω, w ω := by
    refine le_trans ?_ (add_le_add le_rfl h1)
    rw [← sum_add_distrib]
    refine sum_le_sum fun ω _ ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (trivOn_pair_le ω x y) (hw0 ω)
  rw [clusterMean, clusterMean, div_le_iff₀ hZ, add_mul, div_mul_cancel₀ _ hZ.ne']
  exact h2

/-- **The effect of fixed spins on a correlation** is at most the probability that one of the two
vertices is joined to them. -/
theorem excess_pair_le (ha : ∀ e, 0 ≤ a e) (B : Finset V) (x y : V) :
    excess src dst a (plus B) ⊤ (at' x * at' y) ≤ clusterMean src dst a (plus B) (at' x) := by
  classical
  have h1 := clusterMean_pair_le (src := src) (dst := dst) ha B x y
  have h2 : clusterMean src dst (inner src dst Bᶜ a) ⊤ (at' x * at' y) ≤
      clusterMean src dst a ⊤ (at' x * at' y) := by
    refine clusterMean_pair_mono (fun e ↦ ?_) (fun e ↦ ?_) x y <;> unfold inner <;> split_ifs
    exacts [ha e, le_rfl, le_rfl, ha e]
  rw [excess]
  linarith

/-! ### The inequality of Simon and Lieb with fixed spins -/

variable {t : E → ℝ}

open scoped Classical in
/-- The mean of the spin at `x` with the spins `+1` on `B`, with the couplings `t`. -/
def plusMean (src dst : E → V) (t : E → ℝ) (B : Finset V) (x : V) : ℝ :=
  (∑ σ with σ ∈ plus B, ((σ x : ℤ) : ℝ) * Ising.weight src dst t σ) /
    ∑ σ with σ ∈ plus B, Ising.weight src dst t σ

/-- With links of the coupling one from `b₀` to the vertices of `B` the correlation of `x` and `b₀`
is the mean of `σ_x` with fixed spins. -/
theorem mean_glued (B : Finset V) {b₀ : V} (hb₀ : b₀ ∈ B) (x : V) :
    mean (Sum.elim src fun _ : B ↦ b₀) (Sum.elim dst fun b : B ↦ (b : V))
      (Sum.elim t fun _ ↦ 1) (fun σ ↦ spin {x} σ * spin {b₀} σ) = plusMean src dst t B x := by
  classical
  have hw : ∀ σ : V → ℤˣ, Ising.weight (Sum.elim src fun _ : B ↦ b₀)
      (Sum.elim dst fun b : B ↦ (b : V)) (Sum.elim t fun _ ↦ 1) σ =
        2 ^ Fintype.card B * if ∀ b ∈ B, σ b = σ b₀ then Ising.weight src dst t σ else 0 :=
    fun σ ↦ by
      rw [weight_apply, Fintype.prod_sum_type]
      have h1 : ∀ b : B, 1 + (Sum.elim t (fun _ ↦ (1 : ℝ)) (.inr b) : ℝ) *
          bond (Sum.elim src fun _ : B ↦ b₀) (Sum.elim dst fun b : B ↦ (b : V)) (.inr b) σ =
            if σ b = σ b₀ then 2 else 0 := fun b ↦ by
        rw [bond_apply]
        simp only [Sum.elim_inr]
        rcases Int.units_eq_one_or (σ b) with h | h <;>
          rcases Int.units_eq_one_or (σ b₀) with h' | h' <;> rw [h, h'] <;> norm_num
      have h2 : ∏ e : E, (1 + (Sum.elim t (fun _ : B ↦ (1 : ℝ)) (.inl e) : ℝ) *
          bond (Sum.elim src fun _ : B ↦ b₀) (Sum.elim dst fun b : B ↦ (b : V)) (.inl e) σ) =
            Ising.weight src dst t σ := by
        rw [weight_apply]
        exact prod_congr rfl fun e _ ↦ by rw [bond_apply, bond_apply]; rfl
      rw [prod_congr rfl fun b _ ↦ h1 b, h2]
      split_ifs with h
      · rw [prod_congr rfl fun (b : B) _ ↦ ite_eq_left (h b b.property), prod_const, card_univ,
          mul_comm]
      · push Not at h
        obtain ⟨b, hb, h⟩ := h
        rw [prod_eq_zero (mem_univ (⟨b, hb⟩ : B)) (ite_eq_right h), mul_zero, mul_zero]
  -- the two values of the common spin
  have hneg : ∀ σ : V → ℤˣ, Ising.weight src dst t (-σ) = Ising.weight src dst t σ := fun σ ↦ by
    rw [weight_apply, weight_apply]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [bond_apply, bond_apply]
    simp
  have hsum : ∀ g : (V → ℤˣ) → ℝ, (∀ σ, g (-σ) = g σ) →
      ∑ σ, g σ * (if ∀ b ∈ B, σ b = σ b₀ then Ising.weight src dst t σ else 0) =
        2 * ∑ σ with σ ∈ plus B, g σ * Ising.weight src dst t σ := fun g hg ↦ by
    have h1 : ∀ σ : V → ℤˣ, g σ * (if ∀ b ∈ B, σ b = σ b₀ then Ising.weight src dst t σ else 0) =
        (if σ ∈ plus B then g σ * Ising.weight src dst t σ else 0) +
          if -σ ∈ plus B then g (-σ) * Ising.weight src dst t (-σ) else 0 := fun σ ↦ by
      rw [hg, hneg]
      by_cases h : ∀ b ∈ B, σ b = σ b₀
      · rw [ite_eq_left h]
        rcases Int.units_eq_one_or (σ b₀) with h2 | h2
        · have h3 : σ ∈ plus B := fun b hb ↦ (h b hb).trans h2
          have h4 : -σ ∉ plus B := fun h5 ↦ by
            have h6 := h5 b₀ hb₀
            rw [Pi.neg_apply, h2] at h6
            exact absurd h6 (by decide)
          rw [ite_eq_left h3, ite_eq_right h4, add_zero]
        · have h3 : -σ ∈ plus B := fun b hb ↦ by rw [Pi.neg_apply, h b hb, h2, neg_neg]
          have h4 : σ ∉ plus B := fun h5 ↦ by
            have h6 := h5 b₀ hb₀
            rw [h2] at h6
            exact absurd h6 (by decide)
          rw [ite_eq_left h3, ite_eq_right h4, zero_add]
      · have h3 : σ ∉ plus B := fun h5 ↦ h fun b hb ↦ (h5 b hb).trans (h5 b₀ hb₀).symm
        have h4 : -σ ∉ plus B := fun h5 ↦ h fun b hb ↦
          neg_injective ((h5 b hb).trans (h5 b₀ hb₀).symm)
        rw [ite_eq_right h, ite_eq_right h3, ite_eq_right h4, mul_zero, add_zero]
    have h2 : ∑ σ : V → ℤˣ, (if -σ ∈ plus B then g (-σ) * Ising.weight src dst t (-σ) else 0) =
        ∑ σ, if σ ∈ plus B then g σ * Ising.weight src dst t σ else 0 :=
      Equiv.sum_comp (Equiv.neg (V → ℤˣ)) fun σ ↦
        if σ ∈ plus B then g σ * Ising.weight src dst t σ else 0
    rw [sum_congr rfl fun σ _ ↦ h1 σ, sum_add_distrib, h2, ← sum_filter, two_mul]
  have hP : (2 : ℝ) ^ Fintype.card B * 2 ≠ 0 := by positivity
  have h1 := hsum (fun σ ↦ spin {x} σ * spin {b₀} σ) fun σ ↦ by simp [spin]
  have h2 := hsum (fun _ ↦ 1) fun _ ↦ rfl
  simp only [one_mul] at h2
  have h3 : ∑ σ with σ ∈ plus B, spin {x} σ * spin {b₀} σ * Ising.weight src dst t σ =
      ∑ σ with σ ∈ plus B, ((σ x : ℤ) : ℝ) * Ising.weight src dst t σ :=
    sum_congr rfl fun σ hσ ↦ by
      simp only [spin, prod_singleton]
      rw [(mem_filter.1 hσ).2 b₀ hb₀]
      simp
  rw [mean_eq, plusMean]
  simp only [hw, mul_left_comm _ ((2 : ℝ) ^ Fintype.card B), ← mul_sum]
  rw [h1, h2, h3, ← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ hP]

theorem plusMean_mem_Icc (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) {B : Finset V} {b₀ : V}
    (hb₀ : b₀ ∈ B) (x : V) : plusMean src dst t B x ∈ Set.Icc 0 1 := by
  rw [← mean_glued B hb₀ x]
  have h0 : ∀ e : E ⊕ B, 0 ≤ Sum.elim t (fun _ ↦ (1 : ℝ)) e := by
    rintro (e | b)
    exacts [ht e, zero_le_one]
  have h1 : ∀ e : E ⊕ B, Sum.elim t (fun _ ↦ (1 : ℝ)) e ≤ 1 := by
    rintro (e | b)
    exacts [ht1 e, le_rfl]
  refine ⟨mean_nonneg h0 h1 ((isPositive_spin _).mul (isPositive_spin _)), ?_⟩
  refine (div_le_one (sum_weight_pos h0 h1)).2 (sum_le_sum fun σ _ ↦ ?_)
  refine mul_le_of_le_one_left (weight_nonneg h0 h1 σ) ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_spin, abs_spin, one_mul]

/-- **The inequality of Simon and Lieb with fixed spins.** -/
theorem plusMean_le_sum_leaving (ht : ∀ e, 0 ≤ t e) {B S : Finset V} (hSB : Disjoint S B) {b₀ : V}
    (hb₀ : b₀ ∈ B) {x : V} (hx : x ∈ S) :
    plusMean src dst t B x ≤ ∑ e ∈ leaving src dst S, t e *
      (mean src dst (inner src dst S t) (fun σ ↦ spin {x} σ * spin {inEnd src dst S e} σ) *
        plusMean src dst t B (outEnd src dst S e)) := by
  classical
  set src' : E ⊕ B → V := Sum.elim src fun _ ↦ b₀ with hsrc
  set dst' : E ⊕ B → V := Sum.elim dst fun b ↦ (b : V) with hdst
  set t' : E ⊕ B → ℝ := Sum.elim t fun _ ↦ 1 with ht'
  have h0 : ∀ e, 0 ≤ t' e := by
    rintro (e | b)
    exacts [ht e, zero_le_one]
  have hb₀S : b₀ ∉ S := fun h ↦ disjoint_left.1 hSB h hb₀
  have h1 := simon_lieb (src := src') (dst := dst') h0 hx hb₀S
  rw [mean_glued B hb₀ x] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : leaving src' dst' S = (leaving src dst S).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext e
    rcases e with e | b
    · simp [leaving, hsrc, hdst]
    · have h3 : (b : V) ∉ S := fun h ↦ disjoint_left.1 hSB h b.property
      simp [leaving, hsrc, hdst, hb₀S, h3]
  rw [h2, sum_map]
  refine sum_congr rfl fun e _ ↦ ?_
  have h3 : inEnd src' dst' S (.inl e) = inEnd src dst S e := rfl
  have h4 : outEnd src' dst' S (.inl e) = outEnd src dst S e := rfl
  have h5 : ∀ σ : V → ℤˣ, Ising.weight src' dst' (inner src' dst' S t') σ =
      Ising.weight src dst (inner src dst S t) σ := fun σ ↦ by
    rw [weight_apply, weight_apply, Fintype.prod_sum_type]
    have h6 : ∏ b : B, (1 + inner src' dst' S t' (.inr b) * bond src' dst' (.inr b) σ) = 1 :=
      prod_eq_one fun b _ ↦ by
        have h7 : inner src' dst' S t' (.inr b) = 0 := ite_eq_right fun h ↦ hb₀S h.1
        rw [h7, zero_mul, add_zero]
    rw [h6, mul_one]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [bond_apply, bond_apply]
    rfl
  change t e * (mean src' dst' (inner src' dst' S t') (fun σ ↦ spin {x} σ *
    spin {inEnd src' dst' S (.inl e)} σ) * mean src' dst' t' fun σ ↦
      spin {outEnd src' dst' S (.inl e)} σ * spin {b₀} σ) = _
  rw [h3, h4, mean_glued B hb₀, mean_eq, mean_eq]
  simp only [h5]

end LGT.Ising

end
