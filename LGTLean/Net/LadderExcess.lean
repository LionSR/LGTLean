/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingWiredFree

/-!
# The effect of a boundary across many weak links

The Ising model on a finite graph in random clusters, with the spins in a subgroup `D` of the
configurations, and `X(χ) = ⟨χ⟩_{D'} - ⟨χ⟩_D ≥ 0` for `D' ≤ D` and a product `χ` of spins
(`LGT.Ising.excess`). `LGT.Ising.excess_le` bounds `X(χ β_e)`, `β_e` the product of the spins at
the ends of a link `e`, by `X(χ)/t_e + X(β_e)`. This is of no use if `t_e` is small. Here the same
is done with many links at once.

* **Removing links** (`LGT.Ising.sum_excess_removed_le`). Let `W` be a set of links with the
  coupling `t`. Then `t Σ_{e ∈ W} X(χ β_e)` is at most the sum of `t^{|I|} X(χ β_I)` over `I ⊆ W`
  with an even number of links plus that of `t^{|I|} X(β_I)` over `I` with an odd number,
  `β_I = Π_{e ∈ I} β_e`.
* **A ladder** (`LGT.Ising.excess_ladder_le`). If the links of `W` are parallel, that is, any two of
  them differ by a product of links in a set `G` with couplings close to one, then for `e₀ ∈ W`
  `|W| t X(χ β_{e₀}) ≤ q^{2|G|} (1 + t)^{|W|} (X(χ) + X(β_{e₀}) + 3 Σ_{f ∈ G} X(β_f))`,
  `q ≥ 1/t_f` for `f ∈ G`, if `|W| t ≤ 1`.

In a system with a discretized time the rungs of a ladder in a time interval of order one have
`|W| t` of order one and `q^{|G|}` bounded, uniformly in the time step.

*Proof.* Without the links in `W` the weight has the additional factor `Π_{e ∈ W} (1 - t β_e)`, up
to a constant, and `X ≥ 0` holds for this model too.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {D D' : Subgroup (V → ℤˣ)} {a : E → ℝ}

/-- The product of the bonds in a set of links. -/
def bondProd (src dst : E → V) (I : Finset E) : (V → ℤˣ) →* ℤˣ := ∏ e ∈ I, bondHom src dst e

theorem bondHom_mul_self (e : E) : bondHom src dst e * bondHom src dst e = 1 :=
  MonoidHom.ext fun _ ↦ Int.units_mul_self _

theorem bondProd_insert {I : Finset E} {e : E} (he : e ∉ I) :
    bondProd src dst (insert e I) = bondProd src dst I * bondHom src dst e := by
  rw [bondProd, prod_insert he, mul_comm]
  rfl

theorem bondProd_mul (I J : Finset E) :
    bondProd src dst I * bondProd src dst J = bondProd src dst (symmDiff I J) := by
  have h1 : ∀ I : Finset E, bondProd src dst I = ∏ e, if e ∈ I then bondHom src dst e else 1 :=
    fun I ↦ by rw [prod_ite_mem, univ_inter]; rfl
  rw [h1, h1, h1, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases h2 : e ∈ I <;> by_cases h3 : e ∈ J <;> simp [h2, h3, mem_symmDiff, bondHom_mul_self]

open scoped Classical in
/-- The sum over the spins with the weight of the model. -/
def spinSum (src dst : E → V) (a : E → ℝ) (D : Subgroup (V → ℤˣ)) (f : (V → ℤˣ) → ℝ) : ℝ :=
  ∑ σ with σ ∈ D, f σ * ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then 1 else 0)

theorem trivOn_one (H : Subgroup (V → ℤˣ)) : trivOn (1 : (V → ℤˣ) →* ℤˣ) H = 1 :=
  ite_eq_left fun _ _ ↦ rfl

theorem spinSum_one : spinSum src dst a D (fun _ ↦ 1) =
    ∑ ω, RandomCluster.weight (equalEnds src dst) a D ω := by
  have h1 := sum_character_mul_prod src dst a 1 D
  simp only [trivOn_one, one_mul, MonoidHom.one_apply, Units.val_one, Int.cast_one] at h1
  simp only [spinSum, one_mul]
  exact h1

theorem clusterMean_eq_spinSum (χ : (V → ℤˣ) →* ℤˣ) : clusterMean src dst a D χ =
    spinSum src dst a D (fun σ ↦ ((χ σ : ℤ) : ℝ)) / spinSum src dst a D fun _ ↦ 1 := by
  rw [spinSum_one, clusterMean, ← sum_character_mul_prod]
  rfl

theorem spinSum_one_pos (ha : ∀ e, 0 ≤ a e) : 0 < spinSum src dst a D fun _ ↦ 1 := by
  rw [spinSum_one]
  exact RandomCluster.sum_weight_pos ha D

theorem clusterMean_one (ha : ∀ e, 0 ≤ a e) : clusterMean src dst a D 1 = 1 := by
  rw [clusterMean_eq_spinSum]
  simp only [MonoidHom.one_apply, Units.val_one, Int.cast_one]
  exact div_self (spinSum_one_pos ha).ne'

theorem clusterMean_mem_Icc (ha : ∀ e, 0 ≤ a e) (χ : (V → ℤˣ) →* ℤˣ) :
    0 ≤ clusterMean src dst a D χ ∧ clusterMean src dst a D χ ≤ 1 := by
  have hw := RandomCluster.weight_nonneg (K := equalEnds src dst) ha D
  have hZ := RandomCluster.sum_weight_pos (K := equalEnds src dst) ha D
  exact ⟨div_nonneg (sum_nonneg fun ω _ ↦ mul_nonneg (trivOn_nonneg _ _) (hw ω)) hZ.le,
    (div_le_one hZ).2 (sum_le_sum fun ω _ ↦ mul_le_of_le_one_left (hw ω) (trivOn_le_one _ _))⟩

/-- The mean with the additional factor of the removed links. -/
def removedMean (src dst : E → V) (a : E → ℝ) (W : Finset E) (t : ℝ) (D : Subgroup (V → ℤˣ))
    (χ : (V → ℤˣ) →* ℤˣ) : ℝ :=
  ∑ I ∈ W.powerset, (-t) ^ #I * clusterMean src dst a D (χ * bondProd src dst I)

open scoped Classical in
/-- **The model without the links in `W`.** -/
theorem removedMean_eq (ha : ∀ e, 0 ≤ a e) {W : Finset E} {t : ℝ}
    (hW : ∀ e ∈ W, a e * (1 - t) = 2 * t) (χ : (V → ℤˣ) →* ℤˣ) :
    removedMean src dst a W t D χ * spinSum src dst a D (fun _ ↦ 1) =
      (1 + t) ^ #W * spinSum src dst (fun e ↦ if e ∈ W then 0 else a e) D
        fun σ ↦ ((χ σ : ℤ) : ℝ) := by
  have hZ := spinSum_one_pos (src := src) (dst := dst) (D := D) ha
  have h1 : ∀ I, clusterMean src dst a D (χ * bondProd src dst I) *
      spinSum src dst a D (fun _ ↦ 1) =
        spinSum src dst a D fun σ ↦ (((χ * bondProd src dst I) σ : ℤ) : ℝ) := fun I ↦ by
    rw [clusterMean_eq_spinSum, div_mul_cancel₀ _ hZ.ne']
  rw [removedMean, sum_mul]
  simp only [mul_assoc, h1]
  simp only [spinSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  -- one configuration
  have h2 : ∀ I : Finset E, (((χ * bondProd src dst I) σ : ℤ) : ℝ) =
      ((χ σ : ℤ) : ℝ) * ∏ e ∈ I, ((bondHom src dst e σ : ℤ) : ℝ) := fun I ↦ by
    rw [MonoidHom.mul_apply, bondProd, MonoidHom.finsetProd_apply, Units.val_mul, Units.coe_prod]
    push_cast
    rfl
  have h3 : ∀ e ∈ W, (1 + a e * if σ ∈ equalEnds src dst e then 1 else 0) *
      (1 + -t * ((bondHom src dst e σ : ℤ) : ℝ)) = 1 + t := fun e he ↦ by
    have h4 := hW e he
    have h5 : ((bondHom src dst e σ : ℤ) : ℝ) = if σ ∈ equalEnds src dst e then 1 else -1 := by
      rw [equalEnds_eq_ker, MonoidHom.mem_ker]
      rcases Int.units_eq_one_or (bondHom src dst e σ) with h | h
      · simp [h]
      · rw [h, ite_eq_right (by decide)]
        norm_num
    rw [h5]
    split_ifs
    · linear_combination h4
    · ring
  have h4 : ∑ I ∈ W.powerset, (-t) ^ #I * ∏ e ∈ I, ((bondHom src dst e σ : ℤ) : ℝ) =
      ∏ e ∈ W, (1 + -t * ((bondHom src dst e σ : ℤ) : ℝ)) := by
    rw [prod_one_add]
    exact sum_congr rfl fun I _ ↦ by rw [prod_mul_distrib, prod_const]
  have h5 : ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) =
      (∏ e ∈ W, (1 + a e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0)) *
        ∏ e, (1 + (if e ∈ W then 0 else a e) * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) := by
    rw [← prod_filter_mul_prod_filter_not univ fun e ↦ e ∈ W,
      ← prod_filter_mul_prod_filter_not univ (fun e ↦ e ∈ W)
        (f := fun e ↦ 1 + (if e ∈ W then 0 else a e) *
          if σ ∈ equalEnds src dst e then (1 : ℝ) else 0)]
    have h6 : (univ.filter fun e ↦ e ∈ W) = W := by ext; simp
    rw [h6, prod_congr rfl (g := fun _ ↦ (1 : ℝ)) (s₁ := W) (s₂ := W)
      (f := fun e ↦ 1 + (if e ∈ W then 0 else a e) *
        if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) fun e he ↦ by
          rw [ite_eq_left he, zero_mul, add_zero], prod_const_one, one_mul]
    congr 1
    exact prod_congr rfl fun e he ↦ by rw [ite_eq_right (mem_filter.1 he).2]
  simp only [h2]
  set R := ∏ e, (1 + (if e ∈ W then 0 else a e) *
    if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) with hR
  calc _ = ((χ σ : ℤ) : ℝ) * (∑ I ∈ W.powerset, (-t) ^ #I *
        ∏ e ∈ I, ((bondHom src dst e σ : ℤ) : ℝ)) *
          ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun I _ ↦ by ring
    _ = ((χ σ : ℤ) : ℝ) * (∏ e ∈ W, (1 + a e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) *
          (1 + -t * ((bondHom src dst e σ : ℤ) : ℝ))) * R := by
        rw [h4, h5, prod_mul_distrib]
        ring
    _ = _ := by
        rw [prod_congr rfl h3, prod_const]
        ring

/-- **Removing links.** -/
theorem sum_excess_removed_le (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) {W : Finset E} {t : ℝ}
    (ht : 0 ≤ t) (hW : ∀ e ∈ W, a e * (1 - t) = 2 * t) (χ : (V → ℤˣ) →* ℤˣ) :
    t * ∑ e ∈ W, excess src dst a D' D (χ * bondHom src dst e) ≤
      ∑ I ∈ W.powerset with Even #I, t ^ #I * excess src dst a D' D (χ * bondProd src dst I) +
        ∑ I ∈ W.powerset with ¬ Even #I, t ^ #I * excess src dst a D' D (bondProd src dst I) := by
  classical
  set a' : E → ℝ := fun e ↦ if e ∈ W then 0 else a e with ha'
  have ha'0 : ∀ e, 0 ≤ a' e := fun e ↦ by
    simp only [ha']
    split_ifs
    exacts [le_rfl, ha e]
  set M : Subgroup (V → ℤˣ) → ((V → ℤˣ) →* ℤˣ) → ℝ := fun D ↦ removedMean src dst a W t D with hM
  have hMe : ∀ D χ, M D χ * spinSum src dst a D (fun _ ↦ 1) = (1 + t) ^ #W *
      spinSum src dst a' D fun σ ↦ ((χ σ : ℤ) : ℝ) := fun D χ ↦ removedMean_eq ha hW χ
  have hone : ∀ D : Subgroup (V → ℤˣ), spinSum src dst a' D
      (fun σ ↦ (((1 : (V → ℤˣ) →* ℤˣ) σ : ℤ) : ℝ)) = spinSum src dst a' D fun _ ↦ 1 := fun D ↦ by
    simp
  have hc : 0 < (1 + t) ^ #W := pow_pos (by linarith) _
  have hM1 : ∀ D, 0 < M D 1 := fun D ↦ by
    have h1 := hMe D 1
    rw [hone] at h1
    have h2 := mul_pos hc (spinSum_one_pos (src := src) (dst := dst) (D := D) ha'0)
    rw [← h1] at h2
    exact pos_of_mul_pos_left h2 (spinSum_one_pos ha).le
  have hratio : ∀ D χ, clusterMean src dst a' D χ = M D χ / M D 1 := fun D χ ↦ by
    have h1 := hMe D χ
    have h2 := hMe D 1
    rw [hone] at h2
    have h3 := spinSum_one_pos (src := src) (dst := dst) (D := D) ha
    have h4 := spinSum_one_pos (src := src) (dst := dst) (D := D) ha'0
    rw [clusterMean_eq_spinSum, div_eq_div_iff h4.ne' (hM1 D).ne']
    refine mul_right_cancel₀ (mul_pos hc h3).ne' ?_
    linear_combination (spinSum src dst a' D fun σ ↦ ((χ σ : ℤ) : ℝ)) * (1 + t) ^ #W * h2 -
      (1 + t) ^ #W * (spinSum src dst a' D fun _ ↦ 1) * h1
  -- the model without the links
  have h1 := excess_nonneg (src := src) (dst := dst) ha'0 hD χ
  have h2 := (clusterMean_mem_Icc (src := src) (dst := dst) (D := D) ha'0 χ)
  rw [excess, hratio D', sub_nonneg] at h1
  set ρ := clusterMean src dst a' D χ with hρ
  have h3 : M D χ = ρ * M D 1 := by
    rw [hρ, hratio D, div_mul_cancel₀ _ (hM1 D).ne']
  rw [le_div_iff₀ (hM1 D')] at h1
  -- the differences
  set X := excess src dst a D' D with hX
  have hX0 : ∀ χ, 0 ≤ X χ := fun χ ↦ excess_nonneg ha hD χ
  have hdiff : ∀ χ, M D' χ - M D χ =
      ∑ I ∈ W.powerset with Even #I, t ^ #I * X (χ * bondProd src dst I) -
        ∑ I ∈ W.powerset with ¬ Even #I, t ^ #I * X (χ * bondProd src dst I) := fun χ ↦ by
    have h4 : M D' χ - M D χ = ∑ I ∈ W.powerset, (-t) ^ #I * X (χ * bondProd src dst I) := by
      simp only [hM, removedMean]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun I _ ↦ by rw [hX, excess]; ring
    rw [h4, ← sum_filter_add_sum_filter_not _ fun I ↦ Even #I, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun I hI ↦ by rw [(mem_filter.1 hI).2.neg_pow]
    · refine sum_congr rfl fun I hI ↦ ?_
      rw [(Nat.not_even_iff_odd.1 (mem_filter.1 hI).2).neg_pow]
      ring
  have h4 := hdiff χ
  have h5 := hdiff 1
  simp only [one_mul] at h5
  have hpos : ∀ p : Finset E → Prop, ∀ [DecidablePred p], ∀ χ : (V → ℤˣ) →* ℤˣ,
      0 ≤ ∑ I ∈ W.powerset with p I, t ^ #I * X (χ * bondProd src dst I) := fun p _ χ ↦
    sum_nonneg fun I _ ↦ mul_nonneg (pow_nonneg ht _) (hX0 _)
  have h6 := hpos (fun I ↦ Even #I) 1
  have h7 := hpos (fun I ↦ ¬ Even #I) 1
  simp only [one_mul] at h6 h7
  -- the links one by one
  have h8 : t * ∑ e ∈ W, X (χ * bondHom src dst e) ≤
      ∑ I ∈ W.powerset with ¬ Even #I, t ^ #I * X (χ * bondProd src dst I) := by
    have h9 : t * ∑ e ∈ W, X (χ * bondHom src dst e) = ∑ I ∈ W.image fun e ↦ ({e} : Finset E),
        t ^ #I * X (χ * bondProd src dst I) := by
      rw [sum_image fun e _ e' _ h ↦ singleton_injective h, mul_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [card_singleton, pow_one, bondProd, prod_singleton]
    rw [h9]
    refine sum_le_sum_of_subset_of_nonneg (fun I hI ↦ ?_) fun I _ _ ↦
      mul_nonneg (pow_nonneg ht _) (hX0 _)
    obtain ⟨e, he, rfl⟩ := mem_image.1 hI
    exact mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 he), by simp⟩
  have h10 : ρ * (M D' 1 - M D 1) ≤ M D' χ - M D χ := by
    rw [h3, mul_sub]
    linarith
  rw [h5, h4] at h10
  nlinarith [mul_nonneg h2.1 h6, mul_le_of_le_one_left h7 h2.2]

/-- **The effect spreads along strong links.** -/
theorem excess_bondProd_le (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) {q : ℝ} (hq : 1 ≤ q) {G : Finset E}
    (hG : ∀ f ∈ G, 0 < a f ∧ (2 + a f) / a f ≤ q) (χ : (V → ℤˣ) →* ℤˣ) :
    ∀ F ⊆ G, excess src dst a D' D (χ * bondProd src dst F) ≤
      q ^ #F * (excess src dst a D' D χ + ∑ f ∈ F, excess src dst a D' D (bondHom src dst f)) := by
  intro F
  have hX0 : ∀ χ, 0 ≤ excess src dst a D' D χ := fun χ ↦ excess_nonneg ha hD χ
  induction F using Finset.induction_on with
  | empty =>
    intro _
    rw [bondProd, prod_empty, mul_one, card_empty, pow_zero, one_mul, sum_empty, add_zero]
  | insert e F he ih =>
    intro hF
    obtain ⟨h1, h2⟩ := hG e (hF (mem_insert_self e F))
    have h3 := ih ((subset_insert e F).trans hF)
    have h4 := excess_le (src := src) (dst := dst) e ha h1 hD (χ * bondProd src dst F)
    rw [bondProd_insert he, ← mul_assoc, card_insert_of_notMem he, sum_insert he, pow_succ']
    set S := ∑ f ∈ F, excess src dst a D' D (bondHom src dst f)
    have hS : 0 ≤ S := sum_nonneg fun f _ ↦ hX0 _
    have h5 : (2 + a e) / a e * excess src dst a D' D (χ * bondProd src dst F) ≤
        q * (q ^ #F * (excess src dst a D' D χ + S)) :=
      mul_le_mul h2 h3 (hX0 _) (by linarith)
    have h6 : excess src dst a D' D (bondHom src dst e) ≤
        q * q ^ #F * excess src dst a D' D (bondHom src dst e) :=
      le_mul_of_one_le_left (hX0 _) (one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hq))
    linarith

/-- The products of parallel links. -/
theorem exists_bondProd_eq {W G : Finset E} {e₀ : E}
    (hpar : ∀ e ∈ W, ∃ F ⊆ G, bondHom src dst e = bondHom src dst e₀ * bondProd src dst F) :
    ∀ I ⊆ W, ∃ F ⊆ G, bondProd src dst I =
      (if Even #I then 1 else bondHom src dst e₀) * bondProd src dst F := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, empty_subset _, by simp [bondProd]⟩
  | insert e I he ih =>
    intro hI
    obtain ⟨F, hF, h1⟩ := ih ((subset_insert e I).trans hI)
    obtain ⟨F', hF', h2⟩ := hpar e (hI (mem_insert_self e I))
    refine ⟨symmDiff F F', symmDiff_le_sup.trans (union_subset hF hF'), ?_⟩
    rw [bondProd_insert he, h1, h2, ← bondProd_mul, card_insert_of_notMem he]
    have h3 := bondHom_mul_self (src := src) (dst := dst) e₀
    by_cases h : Even #I
    · rw [ite_eq_left h, ite_eq_right (by rw [Nat.not_even_iff_odd]; exact h.add_one)]
      simp only [one_mul]
      ac_rfl
    · rw [ite_eq_right h, ite_eq_left (Nat.not_even_iff_odd.1 h).add_one, one_mul]
      calc _ = (bondHom src dst e₀ * bondHom src dst e₀) *
            (bondProd src dst F * bondProd src dst F') := by ac_rfl
        _ = _ := by rw [h3, one_mul]

/-- **The effect spreads across the rungs of a ladder.** -/
theorem excess_ladder_le (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) {W G : Finset E} {t q : ℝ}
    (ht : 0 ≤ t) (hW : ∀ e ∈ W, a e * (1 - t) = 2 * t) (hWt : #W * t ≤ 1) (hq : 1 ≤ q)
    (hG : ∀ f ∈ G, 0 < a f ∧ (2 + a f) / a f ≤ q) {e₀ : E}
    (hpar : ∀ e ∈ W, ∃ F ⊆ G, bondHom src dst e = bondHom src dst e₀ * bondProd src dst F)
    (χ : (V → ℤˣ) →* ℤˣ) :
    #W * t * excess src dst a D' D (χ * bondHom src dst e₀) ≤
      (q ^ #G) ^ 2 * (1 + t) ^ #W * (excess src dst a D' D χ +
        excess src dst a D' D (bondHom src dst e₀) +
          3 * ∑ f ∈ G, excess src dst a D' D (bondHom src dst f)) := by
  classical
  set X := excess src dst a D' D with hX
  have hX0 : ∀ χ, 0 ≤ X χ := fun χ ↦ excess_nonneg ha hD χ
  set S := ∑ f ∈ G, X (bondHom src dst f) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun f _ ↦ hX0 _
  set Q := q ^ #G with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hq
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  have hmove : ∀ χ, ∀ F ⊆ G, X (χ * bondProd src dst F) ≤ Q * (X χ + S) := fun χ F hF ↦ by
    refine (excess_bondProd_le ha hD hq hG χ F hF).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ hq (card_le_card hF)) (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg hF fun f _ _ ↦ hX0 _)) ?_ hQ0
    exact add_nonneg (hX0 _) (sum_nonneg fun f _ ↦ hX0 _)
  -- the sum over the sets of rungs
  have hpow : ∑ I ∈ W.powerset, t ^ #I = (1 + t) ^ #W := by
    rw [← prod_const, prod_one_add]
    exact sum_congr rfl fun I _ ↦ by rw [prod_const]
  have h1 := sum_excess_removed_le (src := src) (dst := dst) ha hD ht hW χ
  have h2 : ∑ I ∈ W.powerset with Even #I, t ^ #I * X (χ * bondProd src dst I) +
      ∑ I ∈ W.powerset with ¬ Even #I, t ^ #I * X (bondProd src dst I) ≤
        (1 + t) ^ #W * (Q * (X χ + X (bondHom src dst e₀) + S)) := by
    rw [← hpow, sum_mul, ← sum_filter_add_sum_filter_not W.powerset fun I ↦ Even #I]
    refine add_le_add (sum_le_sum fun I hI ↦ ?_) (sum_le_sum fun I hI ↦ ?_)
    · obtain ⟨hIW, hIe⟩ := mem_filter.1 hI
      obtain ⟨F, hF, h3⟩ := exists_bondProd_eq hpar I (mem_powerset.1 hIW)
      rw [ite_eq_left hIe, one_mul] at h3
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
      rw [h3]
      exact (hmove χ F hF).trans (mul_le_mul_of_nonneg_left
        (by linarith [hX0 (bondHom src dst e₀)]) hQ0)
    · obtain ⟨hIW, hIe⟩ := mem_filter.1 hI
      obtain ⟨F, hF, h3⟩ := exists_bondProd_eq hpar I (mem_powerset.1 hIW)
      rw [ite_eq_right hIe] at h3
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
      rw [h3]
      exact (hmove _ F hF).trans (mul_le_mul_of_nonneg_left (by linarith [hX0 χ]) hQ0)
  -- one rung for all
  have h3 : ∀ e ∈ W, X (χ * bondHom src dst e₀) ≤ Q * (X (χ * bondHom src dst e) + S) :=
    fun e he ↦ by
      obtain ⟨F, hF, h4⟩ := hpar e he
      have h5 : χ * bondHom src dst e₀ = χ * bondHom src dst e * bondProd src dst F := by
        have h6 : bondProd src dst F * bondProd src dst F = 1 := by
          rw [bondProd_mul, symmDiff_self]
          simp [bondProd]
        rw [h4, mul_assoc, mul_assoc, h6, mul_one]
      rw [h5]
      exact hmove _ F hF
  have h4 : #W * X (χ * bondHom src dst e₀) ≤
      Q * (∑ e ∈ W, X (χ * bondHom src dst e) + #W * S) := by
    have h5 := sum_le_sum h3
    rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h5
    exact h5
  have h5 := mul_le_mul_of_nonneg_left h4 ht
  have h6 := mul_le_mul_of_nonneg_left (h1.trans h2) hQ0
  have hP : 1 ≤ (1 + t) ^ #W := one_le_pow₀ (by linarith)
  have h7 : t * (Q * (#W * S)) ≤ Q * S := by
    have := mul_le_mul_of_nonneg_right hWt (mul_nonneg hQ0 hS0)
    linarith
  have h8 : Q * S ≤ Q * ((1 + t) ^ #W * (Q * S)) := by
    refine mul_le_mul_of_nonneg_left ?_ hQ0
    exact le_mul_of_one_le_left (mul_nonneg hQ0 hS0) hP |>.trans' (le_mul_of_one_le_left hS0 hQ1)
  have h9 : 0 ≤ Q ^ 2 * (1 + t) ^ #W * S := by positivity
  nlinarith

end LGT.Ising

end
