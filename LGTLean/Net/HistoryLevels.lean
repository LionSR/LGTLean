/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CopyLevels
import LGTLean.Net.HistorySum
import LGTLean.Net.SurfaceRule

/-!
# At most `n` low levels, from the weight of the chains of bad cells

Let `M` be the sum of the operators of the single events with nonnegative rates
(`LGT.EventHistory.Rates.matrix`), and let it be symmetric with a positive eigenvector `Ω` for the
eigenvalue `l`. Consider `n + 1` independent copies of the histories, divided into slabs of the
length `τ`, with cells of two kinds as in `LGTLean/Net/SurfaceRule.lean`. Of these kinds at most `n`
are allowed for good cells (`LGT.EventHistory.FewKinds`): both for three copies, or one for two.

* `LGT.EventHistory.sum_copies_eq`: the sum over families of histories, as a sum over the values at
  the beginning and at the end.
* `LGT.EventHistory.ChainBound`: **the estimate that is needed**: with `M₀ + 2` slabs the weight of
  the families in which cells that are not good join the first slab with one of the last two is at
  most `C e^{(n+1)tl} e^{-gt}`, `t = (M₀ + 2) τ`, for arbitrarily large `M₀` and all short steps.
  `C` may depend on everything but `t`.
* `LGT.EventHistory.StuckBound`, `LGT.EventHistory.card_levels_le_of_stuckBound`: the same for the
  rule with many layers (`LGT.EventHistory.surfaceRule`), for the weight of the families for which
  the rule makes no choice.
* `LGT.EventHistory.card_levels_le_of_chainBound`: **then at most `n` eigenvalues of `M` are larger
  than `l - g/n`.**

The bound is a hypothesis here. It is the place where the lattice and the couplings enter.
-/

open Finset Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.EventHistory

open Surface CopyLevels GroundStateLevels

variable {P E V C G K : Type*} [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K]
  [DecidableEq E] [DecidableEq V] [DecidableEq C] [DecidableEq G]
  {𝓛 : Lines E V G K} {sat : C → (E → G) → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The sum over families of histories** with functions of all values at the beginning and at the
end. -/
theorem sum_copies_eq (w : StepFactors E V C G K) (n : ℕ) (F₀ F₁ : (ι → E → G) → ℝ) :
    ∑ x : ι → History E V C G K n, (∏ a, weight 𝓛 sat (w.toFactors n) (x a)) *
      (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e n) =
    ∑ g : ι → E → G, ∑ g' : ι → E → G,
      (∏ a, (w.matrix 𝓛 sat ^ n) (g a) (g' a)) * (F₀ g * F₁ g') := by
  have h1 : ∀ g g' : E → G, (w.matrix 𝓛 sat ^ n) g g' = ∑ h : History E V C G K n,
      weight 𝓛 sat (w.toFactors n) h * ((if h.start = g then 1 else 0) *
        if (fun e ↦ val 𝓛 h e n) = g' then 1 else 0) := fun g g' ↦ by
    have h2 := sum_weight_eq (𝓛 := 𝓛) (sat := sat) w (fun x ↦ if x = g then 1 else 0) n
      fun x ↦ if x = g' then 1 else 0
    rw [h2, w.iterate_op]
    simp [mulVec, dotProduct]
  have h3 : ∀ g g' : ι → E → G, ∏ a, (w.matrix 𝓛 sat ^ n) (g a) (g' a) =
      ∑ x : ι → History E V C G K n, (∏ a, weight 𝓛 sat (w.toFactors n) (x a)) *
        ((if (fun a ↦ (x a).start) = g then 1 else 0) *
          if (fun a e ↦ val 𝓛 (x a) e n) = g' then 1 else 0) := fun g g' ↦ by
    simp only [h1]
    have h4 := sum_prod_piFinset (univ : Finset (History E V C G K n)) fun (a : ι) h ↦
      weight 𝓛 sat (w.toFactors n) h * ((if h.start = g a then 1 else 0) *
        if (fun e ↦ val 𝓛 h e n) = g' a then 1 else 0)
    rw [Fintype.piFinset_univ] at h4
    rw [← h4]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_boole, prod_boole]
    simp only [mem_univ, true_imp_iff, funext_iff]
  simp only [h3, sum_mul]
  refine Eq.symm (((sum_congr rfl fun g _ ↦ sum_comm).trans sum_comm).trans
    (sum_congr rfl fun x _ ↦ ?_))
  simp only [mul_assoc, ← mul_sum]
  congr 1
  rw [sum_eq_single (fun a ↦ (x a).start) (fun g _ hg ↦ by simp [hg.symm]) (by simp),
    sum_eq_single (fun a e ↦ val 𝓛 (x a) e n) (fun g _ hg ↦ by simp [hg.symm]) (by simp)]
  simp

variable {near : P → P → Prop} {supp : C → Set E} (Γ : Geometry near 𝓛 supp) (o : G)
  (neutral : V → Option K → Prop) (ok : Bool → Prop) (n : ℕ)

/-- **There are at most `n` allowed kinds**: of `n + 1` copies two have the same kind. -/
def FewKinds : Prop := ∀ f : Fin (n + 1) → Bool, (∀ a, ok (f a)) → ∃ i j, i ≠ j ∧ f i = f j

/-- Both kinds are allowed, for three copies. -/
theorem fewKinds_two : FewKinds (fun _ ↦ True) 2 := fun f _ ↦
  Fintype.exists_ne_map_eq_of_card_lt f (by simp)

/-- One kind is allowed, for two copies. -/
theorem fewKinds_one (κ : Bool) : FewKinds (fun κ' ↦ κ' = κ) 1 := fun f hf ↦
  ⟨0, 1, by decide, (hf 0).trans (hf 1).symm⟩

open scoped Classical in
/-- **The weight of the bad families** of `n + 1` histories with `M₀ + 2` slabs of `2 K₀` steps:
cells that are not good join the first slab with one of the last two. -/
def badWeight (sat : C → (E → G) → Prop) (w : StepFactors E V C G K) (M₀ K₀ : ℕ) : ℝ :=
  ∑ x : Fin (n + 1) → History E V C G K (steps (M₀ + 1) K₀) with ∃ c : P × Fin (M₀ + 1 + 1),
    M₀ ≤ c.2 ∧ Below near (IsGoodCell Γ o neutral ok x) c,
      ∏ a, weight 𝓛 sat (w.toFactors _) (x a)

/-- **The estimate that is needed for the chains of bad cells**, for slabs of the length `τ`. -/
def ChainBound (sat : C → (E → G) → Prop) (ρ : Rates E V C G K) (τ l g : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∃ᶠ M₀ : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    badWeight Γ o neutral ok n sat (ρ.factors (((m : ℝ) + 1)⁻¹ * (τ / 2))) M₀ (m + 1) ≤
      C₀ * (Real.exp ((M₀ + 2) * τ * l) ^ (n + 1) * Real.exp (-(g * ((M₀ + 2) * τ))))

open scoped Classical in
/-- **The weight of the families without a choice** for the layers `k < k₀`, of `n + 1` histories
with `M₀ + 2` slabs of `2 K₀` steps. -/
def stuckWeight (sat : C → (E → G) → Prop) (w : StepFactors E V C G K) (k₀ M₀ K₀ : ℕ) : ℝ :=
  ∑ x : Fin (n + 1) → History E V C G K (steps (M₀ + 1) K₀) with IsStuck Γ o neutral ok k₀ x,
    ∏ a, weight 𝓛 sat (w.toFactors _) (x a)

/-- **The estimate that is needed if `k₀ M₀` layers are used**, for slabs of the length `τ`. -/
def StuckBound (k₀ : ℕ → ℕ) (sat : C → (E → G) → Prop) (ρ : Rates E V C G K) (τ l g : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∃ᶠ M₀ : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    stuckWeight Γ o neutral ok n sat (ρ.factors (((m : ℝ) + 1)⁻¹ * (τ / 2))) (k₀ M₀) M₀ (m + 1) ≤
      C₀ * (Real.exp ((M₀ + 2) * τ * l) ^ (n + 1) * Real.exp (-(g * ((M₀ + 2) * τ))))

variable {Γ o neutral ok n} {ρ : Rates E V C G K}

/-- The weights are nonnegative, if the rates are. -/
theorem weight_factors_nonneg (h1 : ∀ v k, 0 ≤ ρ.turn v k) (h2 : ∀ e y, 0 ≤ ρ.new e y)
    (h3 : ∀ c, 0 ≤ ρ.mark c) {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (h : History E V C G K m) :
    0 ≤ weight 𝓛 sat ((ρ.factors δ).toFactors m) h := by
  have t : ∀ v o, 0 ≤ (ρ.factors δ).turn v o := fun v o ↦ by
    cases o
    exacts [zero_le_one, mul_nonneg hδ (h1 _ _)]
  have u : ∀ e o, 0 ≤ (ρ.factors δ).new e o := fun e o ↦ by
    cases o
    exacts [zero_le_one, mul_nonneg hδ (h2 _ _)]
  have m : ∀ c b, 0 ≤ (ρ.factors δ).mark c b := fun c b ↦ by
    cases b
    exacts [zero_le_one, mul_nonneg hδ (h3 _)]
  unfold weight
  split_ifs
  · refine mul_nonneg (mul_nonneg (prod_nonneg fun _ _ ↦ zero_le_one) (prod_nonneg fun v _ ↦
      prod_nonneg fun T _ ↦ t _ _)) (mul_nonneg (prod_nonneg fun e _ ↦ prod_nonneg fun T _ ↦ u _ _)
        (prod_nonneg fun c _ ↦ prod_nonneg fun T _ ↦ m _ _))
  · exact le_rfl

/-- The limit of short steps for functions of all copies. -/
theorem tendsto_sum_copies [Nonempty G] (ρ : Rates E V C G K)
    (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id) (τ : ℝ) (M₀ : ℕ) (F₀ F₁ : (ι → E → G) → ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ x : ι → History E V C G K (steps (M₀ + 1) (m + 1)),
      (∏ a, weight 𝓛 sat ((ρ.factors (((m : ℝ) + 1)⁻¹ * (τ / 2))).toFactors _) (x a)) *
        (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e (steps (M₀ + 1) (m + 1)))) atTop
      (𝓝 (∑ g : ι → E → G, ∑ g' : ι → E → G,
        (∏ a, NormedSpace.exp (((M₀ + 2) * τ) • ρ.matrix 𝓛 sat) (g a) (g' a)) *
          (F₀ g * F₁ g'))) := by
  have h1 := ρ.tendsto_matrix_pow (sat := sat) hid (τ / 2) (2 * (M₀ + 2))
  have h2 : ((2 * (M₀ + 2) : ℕ) : ℝ) * (τ / 2) = (M₀ + 2) * τ := by push_cast; ring
  rw [h2] at h1
  have h3 : ∀ m : ℕ, steps (M₀ + 1) (m + 1) = 2 * (M₀ + 2) * (m + 1) := fun m ↦ by
    unfold steps
    ring
  have h4 : ∀ m : ℕ, (∑ x : ι → History E V C G K (steps (M₀ + 1) (m + 1)),
      (∏ a, weight 𝓛 sat ((ρ.factors (((m : ℝ) + 1)⁻¹ * (τ / 2))).toFactors _) (x a)) *
        (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e (steps (M₀ + 1) (m + 1)))) =
      ∑ g : ι → E → G, ∑ g' : ι → E → G,
        (∏ a, ((ρ.factors (((m : ℝ) + 1)⁻¹ * (τ / 2))).matrix 𝓛 sat ^ (2 * (M₀ + 2) * (m + 1)))
          (g a) (g' a)) * (F₀ g * F₁ g') := fun m ↦ by rw [sum_copies_eq, h3]
  simp only [h4]
  refine tendsto_finsetSum _ fun g _ ↦ tendsto_finsetSum _ fun g' _ ↦ ?_
  refine (tendsto_finsetProd _ fun a _ ↦ ?_).mul_const _
  exact ((continuous_id.matrix_elem (g a) (g' a)).tendsto
    (NormedSpace.exp (((M₀ + 2) * τ) • ρ.matrix 𝓛 sat))).comp h1

/-- **At most `n` low levels, from the weight of the families without a choice.** -/
theorem card_levels_le_of_stuckBound [Nonempty G] (hn : 0 < n) {k₀ : ℕ → ℕ}
    (h1 : ∀ v k, 0 ≤ ρ.turn v k) (h2 : ∀ e y, 0 ≤ ρ.new e y)
    (h3 : ∀ c, 0 ≤ ρ.mark c) (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id)
    (hs : ∀ p q, near p q → near q p)
    (hmove : ∀ e r, (∀ v ∈ 𝓛.ends e, neutral v (r v)) → 𝓛.move e r o = o)
    (hsat : ∀ c g g', (∀ e ∈ supp c, g e = g' e) → sat c g → sat c g')
    (hM : (ρ.matrix 𝓛 sat).IsHermitian) {Ω : (E → G) → ℝ} (hΩ : ∀ x, 0 < Ω x) {l g τ : ℝ}
    (hl : ρ.matrix 𝓛 sat *ᵥ Ω = l • Ω) (hg : 0 < g) (hτ : 0 < τ)
    (hb : StuckBound Γ o neutral ok n k₀ sat ρ τ l g) :
    #{i | l - g / n < hM.eigenvalues i} ≤ n := by
  have key := card_levels_le_of_antisymmetric hM hΩ hg hl hn
  refine key fun F hF ↦ ?_
  obtain ⟨C₀, hC⟩ := hb
  let F₀ : (Fin (n + 1) → E → G) → ℝ := fun g ↦ (∏ a, Ω (g a)) * F g
  have hF₀ : ∀ i j, i ≠ j → ∀ g, F₀ (g ∘ Equiv.swap i j) = -F₀ g := fun i j hij g ↦ by
    have : ∏ a, Ω ((g ∘ Equiv.swap i j) a) = ∏ a, Ω (g a) :=
      Equiv.prod_comp (Equiv.swap i j) fun a ↦ Ω (g a)
    simp only [F₀, this, hF i j hij, mul_neg]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p : (Fin (n + 1) → E → G) × (Fin (n + 1) → E → G),
      |F₀ p.1 * F₀ p.2| ≤ B :=
    ⟨∑ p : (Fin (n + 1) → E → G) × (Fin (n + 1) → E → G), |F₀ p.1 * F₀ p.2|, fun p ↦
      single_le_sum (f := fun p : (Fin (n + 1) → E → G) × (Fin (n + 1) → E → G) ↦ |F₀ p.1 * F₀ p.2|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ p)⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary _))
  have ht : Tendsto (fun M₀ : ℕ ↦ ((M₀ : ℝ) + 2) * τ) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hτ
  refine ⟨B * C₀, ht.frequently (hC.mono fun M₀ hM₀ ↦ ?_)⟩
  set t := ((M₀ : ℝ) + 2) * τ with ht0
  have h4 := tendsto_sum_copies (sat := sat) ρ hid τ M₀ F₀ F₀
  have h5 := le_of_tendsto h4 (hM₀.mono fun m hm ↦ ((le_abs_self _).trans
    (abs_sum_surface_le (Γ := Γ) (neutral := neutral) (ok := ok) (k₀ M₀) (Nat.succ_pos m) hs hmove
      hsat (weight_factors_nonneg h1 h2 h3 (by positivity)) hF₀ fun g g' ↦ hB (g, g'))).trans
        (mul_le_mul_of_nonneg_left hm hB0))
  have h6 : ∀ x y : Fin (n + 1) → E → G, (∏ i, twoTime (ρ.matrix 𝓛 sat) Ω l t (x i) (y i)) *
      (F x * F y) = Real.exp (-(t * l)) ^ (n + 1) *
        ((∏ a, NormedSpace.exp (t • ρ.matrix 𝓛 sat) (x a) (y a)) * (F₀ x * F₀ y)) := fun x y ↦ by
    simp only [twoTime, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, F₀]
    ring
  simp only [h6, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  have h7 : Real.exp (-(t * l)) ^ (n + 1) * Real.exp (t * l) ^ (n + 1) = 1 := by
    rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  linear_combination (B * C₀ * Real.exp (-(g * t))) * h7

/-- **For one layer the chains of bad cells are enough**, if there are at most `n` allowed kinds. -/
theorem ChainBound.stuckBound (hn : 0 < n) (hok : FewKinds ok n) (h1 : ∀ v k, 0 ≤ ρ.turn v k)
    (h2 : ∀ e y, 0 ≤ ρ.new e y) (h3 : ∀ c, 0 ≤ ρ.mark c) (hr : ∀ p, near p p)
    (hs : ∀ p q, near p q → near q p) (hP : ∀ p q, Relation.ReflTransGen near p q) {l g τ : ℝ}
    (hτ : 0 < τ) (hb : ChainBound Γ o neutral ok n sat ρ τ l g) :
    StuckBound Γ o neutral ok n (fun _ ↦ 1) sat ρ τ l g := by
  classical
  obtain ⟨C₀, hC⟩ := hb
  refine ⟨C₀, hC.mono fun M₀ hM₀ ↦ hM₀.mono fun m hm ↦ le_trans ?_ hm⟩
  unfold badWeight stuckWeight
  refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ prod_nonneg fun a _ ↦
    weight_factors_nonneg h1 h2 h3 (by positivity) (x a)
  exact mem_filter.2 ⟨mem_univ _,
    (mem_filter.1 hx).2.exists_below (by simp; omega) hok hr hs hP⟩

/-- **At most `n` low levels, from the weight of the chains of bad cells.** -/
theorem card_levels_le_of_chainBound [Nonempty G] (hn : 0 < n) (hok : FewKinds ok n)
    (h1 : ∀ v k, 0 ≤ ρ.turn v k) (h2 : ∀ e y, 0 ≤ ρ.new e y) (hr : ∀ p, near p p)
    (hP : ∀ p q, Relation.ReflTransGen near p q)
    (h3 : ∀ c, 0 ≤ ρ.mark c) (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id)
    (hs : ∀ p q, near p q → near q p)
    (hmove : ∀ e r, (∀ v ∈ 𝓛.ends e, neutral v (r v)) → 𝓛.move e r o = o)
    (hsat : ∀ c g g', (∀ e ∈ supp c, g e = g' e) → sat c g → sat c g')
    (hM : (ρ.matrix 𝓛 sat).IsHermitian) {Ω : (E → G) → ℝ} (hΩ : ∀ x, 0 < Ω x) {l g τ : ℝ}
    (hl : ρ.matrix 𝓛 sat *ᵥ Ω = l • Ω) (hg : 0 < g) (hτ : 0 < τ)
    (hb : ChainBound Γ o neutral ok n sat ρ τ l g) :
    #{i | l - g / n < hM.eigenvalues i} ≤ n :=
  card_levels_le_of_stuckBound hn h1 h2 h3 hid hs hmove hsat hM hΩ hl hg hτ
    (hb.stuckBound hn hok h1 h2 h3 hr hs hP hτ)

end LGT.EventHistory

end
