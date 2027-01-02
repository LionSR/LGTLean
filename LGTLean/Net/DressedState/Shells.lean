/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DressedState.Pieces
import LGTLean.Net.SpectralFlow.Locality

/-!
# The evolution of an operator on a ball, one shell after the other

Let `H` be a self-adjoint sum of terms, and let `K_{x,R}` be the sum of its terms on the ball of
radius `R` around `x`. For an operator `X` on the ball of radius `r ≤ R` the evolutions of `X` with
`K_{x,R+1}` and with `K_{x,R}` differ little (`ManyBody.DressedState.HasShells`): for every `k` at
most by `c_k ‖X‖ (1 + r) ^ m (1 + |t|) ^ k / (1 + R - r) ^ k`.

* `ManyBody.DressedState.hasShells_of_range_one`: this holds at all times `t` for a sum of bounded
  terms on the balls of radius one;
* `ManyBody.DressedState.IsLocSum.hasShells`: it holds for `|t| ≤ 1` for every local sum, whose
  terms decay only faster than every power of the radius.

The constants do not depend on the number of the sites.

*Proof.* Duhamel's formula and the propagation bound `ManyBody.SpectralFlow.HasTail.flow` for the
weights `e^{-(|x - y| - r)}` and `(1 + |x - y| - r) ^ (-Q)`. In the first case the difference is at
most `C e^{v |t| - (R - r) / 2}` and at most `2 ‖X‖`; the better of the two bounds is a power.
-/

open Filter Finset LGT.PeriodicAverage

noncomputable section

namespace ManyBody.DressedState

open SpectralFlow

variable {V A : Type*} [Fintype V] [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {D : ℝ} {m : ℕ}
  {g : Geometry V D m} {β : ℕ → ℝ} {H X : A}

/-- **The evolution with `H` can be computed shell after shell** at the times in `I`, with the
constants `c`. -/
def HasShells (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (I : Set ℝ) (c : ℕ → ℝ) (H : A) : Prop :=
  ∃ K : V → ℕ → A, (∀ x R, IsSelfAdjoint (K x R)) ∧ (∀ x R, K x R ∈ 𝔄.region (g.ball x R)) ∧
    (∀ x, ∀ᶠ R in atTop, K x R = H) ∧
    ∀ (x : V) (r R k : ℕ) (t : ℝ) (X : A), t ∈ I → r ≤ R → X ∈ 𝔄.region (g.ball x r) →
      ‖flow (K x (R + 1)) t X - flow (K x R) t X‖ ≤
        ‖X‖ * c k * (1 + r) ^ m * (1 + |t|) ^ k * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹

/-! ### Sums outside of a ball -/

/-- **A sum of a power of the distance outside of a ball.** -/
theorem sum_notMem_ball_le (g : Geometry V D m) (hD : 0 ≤ D) (x : V) {r R : ℕ} (hr : r ≤ R)
    (k : ℕ) : ∑ z with R < g.dist x z, ((1 + ((g.dist x z - r : ℕ) : ℝ)) ^ (k + m + 2))⁻¹ ≤
      2 * D * (1 + r) ^ m * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹ := by
  classical
  obtain ⟨N, hN⟩ := g.exists_radius
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : ∀ z ∈ univ.filter (fun z ↦ R < g.dist x z), g.dist x z - r ∈ range (N + 1) := by
    intro z _
    have h2 : z ∈ g.ball x N := by rw [hN]; exact mem_univ z
    rw [g.mem_ball] at h2
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to h1]
  have h3 : ∀ i ∈ range (N + 1),
      ∑ z ∈ (univ.filter fun z ↦ R < g.dist x z) with g.dist x z - r = i,
        ((1 + ((g.dist x z - r : ℕ) : ℝ)) ^ (k + m + 2))⁻¹ ≤
      D * (1 + r) ^ m * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹ * ((1 + (i : ℝ)) ^ 2)⁻¹ := by
    intro i _
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    set F := (univ.filter fun z ↦ R < g.dist x z).filter fun z ↦ g.dist x z - r = i with hF
    rcases F.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
    · rw [h, sum_empty]
      positivity
    have hi : R - r ≤ i := by
      obtain ⟨h4, h5⟩ := mem_filter.1 hz₀
      have h6 := (mem_filter.1 h4).2
      omega
    have h4 : (#F : ℝ) ≤ D * (1 + ((r + i : ℕ) : ℝ)) ^ m := by
      refine (Nat.cast_le.2 (card_le_card fun z hz ↦ ?_)).trans (g.card_ball x (r + i))
      rw [g.mem_ball]
      have := (mem_filter.1 hz).2
      omega
    refine (sum_le_of_card_le h4 (C := ((1 + (i : ℝ)) ^ (k + m + 2))⁻¹) (by positivity)
      fun z hz ↦ by rw [(mem_filter.1 hz).2]).trans ?_
    have h5 : (1 + ((r + i : ℕ) : ℝ)) ^ m ≤ (1 + (r : ℝ)) ^ m * (1 + (i : ℝ)) ^ m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      push_cast
      nlinarith [mul_nonneg hr0 hi0]
    have h6 : ((1 + (i : ℝ)) ^ k)⁻¹ ≤ ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹ := by gcongr
    calc _ ≤ D * ((1 + (r : ℝ)) ^ m * (1 + (i : ℝ)) ^ m) * ((1 + (i : ℝ)) ^ (k + m + 2))⁻¹ := by
          gcongr
      _ = D * (1 + (r : ℝ)) ^ m * ((1 + (i : ℝ)) ^ k)⁻¹ * ((1 + (i : ℝ)) ^ 2)⁻¹ := by
          simp only [pow_add]
          field_simp
      _ ≤ _ := by gcongr
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)).trans_eq ?_
  ring

/-! ### One shell -/

section Shell

variable [DecidableEq V] {ι : Type*} [Fintype ι] {S : ι → Finset V} {T : ι → A} {ω : V → ℝ} {J : ℝ}

/-- The terms on a ball. -/
def cut (g : Geometry V D m) (S : ι → Finset V) (T : ι → A) (x : V) (R : ℕ) : A :=
  ∑ i with S i ⊆ g.ball x R, T i

theorem cut_selfAdjoint (hT : ∀ i, IsSelfAdjoint (T i)) (x : V) (R : ℕ) :
    IsSelfAdjoint (cut g S T x R) := isSelfAdjoint_sum _ fun i _ ↦ hT i

theorem cut_mem (hS : ∀ i, T i ∈ 𝔄.region (S i)) (x : V) (R : ℕ) :
    cut g S T x R ∈ 𝔄.region (g.ball x R) :=
  sum_mem fun i hi ↦ 𝔄.mem_region_of_subset (mem_filter.1 hi).2 (hS i)

theorem cut_eventually (g : Geometry V D m) (S : ι → Finset V) (T : ι → A) (x : V) :
    ∀ᶠ R in atTop, cut g S T x R = ∑ i, T i := by
  obtain ⟨N, hN⟩ := g.exists_radius
  filter_upwards [eventually_ge_atTop N] with R hR
  have h1 : g.ball x R = univ := eq_univ_of_forall fun y ↦ g.ball_mono x hR (by
    rw [hN]
    exact mem_univ y)
  simp [cut, h1]

/-- **The difference of two evolutions with one more shell.** -/
theorem norm_flow_cut_sub_le (hT : ∀ i, IsSelfAdjoint (T i)) (hS : ∀ i, T i ∈ 𝔄.region (S i))
    (hω : ∀ z, 0 ≤ ω z) (hJ : 0 ≤ J) (hs : HasStrength ω J S T) {x : V} {r : ℕ}
    (h1 : ∀ z ∈ g.ball x r, 1 ≤ ω z) (hX : X ∈ 𝔄.region (g.ball x r)) (R : ℕ) (t : ℝ) :
    ‖flow (cut g S T x (R + 1)) t X - flow (cut g S T x R) t X‖ ≤
      |t| * (Real.exp (2 * J * |t|) * (2 * ‖X‖) * (J * ∑ z with R < g.dist x z, ω z)) := by
  refine norm_flow_sub_flow_le (cut_selfAdjoint hT x _) (cut_selfAdjoint hT x _) X fun s hst ↦ ?_
  have hst' : |s| ≤ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [Set.uIcc_of_le ht] at hst
      rw [abs_of_nonneg hst.1, abs_of_nonneg ht]
      exact hst.2
    · rw [Set.uIcc_of_ge ht] at hst
      rw [abs_of_nonpos hst.2, abs_of_nonpos ht]
      exact neg_le_neg hst.1
  let F := fun i ↦ if S i ⊆ g.ball x R then T i else 0
  have h2 : cut g S T x R = ∑ i, F i := by rw [cut, sum_filter]
  have h3 : HasTail 𝔄 ω (Real.exp (2 * J * |s|) * (2 * ‖X‖)) (flow (cut g S T x R) s X) := by
    rw [h2]
    refine (hasTail_of_mem hω h1 hX).flow (S := S) (by positivity) hω (fun z ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) s
    · refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun y _ ↦ hω y)).trans
        (hs z)
      simp only [F]
      split_ifs
      exacts [le_rfl, norm_zero.trans_le (norm_nonneg _)]
    · simp only [F]
      split_ifs
      exacts [hT i, IsSelfAdjoint.zero _]
    · simp only [F]
      split_ifs
      exacts [hS i, zero_mem _]
  have h4 : cut g S T x (R + 1) - cut g S T x R =
      ∑ i with S i ⊆ g.ball x (R + 1) ∧ ¬ S i ⊆ g.ball x R, T i := by
    rw [cut, cut, sub_eq_iff_eq_add, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h5 : S i ⊆ g.ball x R
    · simp [h5, h5.trans (g.ball_mono x (Nat.le_succ R))]
    · simp [h5]
  have h5 := hs.region hω (univ.filter fun z ↦ R < g.dist x z)
  rw [h4, sum_lie']
  calc _ ≤ ∑ i with S i ⊆ g.ball x (R + 1) ∧ ¬ S i ⊆ g.ball x R,
        Real.exp (2 * J * |t|) * (2 * ‖X‖) * (‖T i‖ * ∑ y ∈ S i, ω y) := by
        refine norm_sum_le_of_le _ fun i _ ↦ (h3 _ _ (hS i)).trans ?_
        rw [mul_assoc (Real.exp (2 * J * |s|) * (2 * ‖X‖))]
        have h6 : 0 ≤ ∑ y ∈ S i, ω y := sum_nonneg fun y _ ↦ hω y
        gcongr
    _ ≤ ∑ i with ¬ Disjoint (S i) (univ.filter fun z ↦ R < g.dist x z),
        Real.exp (2 * J * |t|) * (2 * ‖X‖) * (‖T i‖ * ∑ y ∈ S i, ω y) := by
        refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦
          mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (sum_nonneg fun y _ ↦ hω y))
        obtain ⟨z, hz, hz'⟩ := Finset.not_subset.1 (mem_filter.1 hi).2.2
        exact mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2
          ⟨z, hz, mem_filter.2 ⟨mem_univ _, by rwa [g.mem_ball, not_le] at hz'⟩⟩⟩
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr

end Shell

/-! ### Terms of range one -/

/-- The constants for the terms of range one. -/
def rangeOneConst (D : ℝ) (m : ℕ) (M : ℝ) (k : ℕ) : ℝ :=
  8 * strength D m M 1 1 1 * D * Real.stretchedPolynomialBound (1 / 2) 1 (m + 2) *
      Real.stretchedPolynomialBound (1 / 4) 1 k +
    2 * (1 + 4 * speed D m M) ^ k

theorem rangeOneConst_nonneg (hD : 0 ≤ D) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    0 ≤ rangeOneConst D m M k := by
  have h1 := strength_nonneg D m hM 1 1 1
  have h2 := Real.stretchedPolynomialBound_nonneg (1 / 2) 1 (m + 2)
  have h3 := Real.stretchedPolynomialBound_nonneg (1 / 4) 1 k
  have h4 := speed_pos D m hM
  unfold rangeOneConst
  positivity

/-- The exponential weights outside of a ball. -/
theorem sum_weight_notMem_ball_le (g : Geometry V D m) (hD : 0 ≤ D) (x : V) {r R : ℕ}
    (hr : r ≤ R) : ∑ z with R < g.dist x z, weight (fun z ↦ g.dist x z - r) 1 1 z ≤
      Real.exp (-(1 / 2 * ((R - r : ℕ) : ℝ))) *
        (Real.stretchedPolynomialBound (1 / 2) 1 (m + 2) * (2 * D * (1 + r) ^ m)) := by
  have hC := Real.stretchedPolynomialBound_nonneg (1 / 2) 1 (m + 2)
  have h1 := sum_notMem_ball_le g hD x hr 0
  rw [pow_zero, inv_one, mul_one] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC)
    (Real.exp_pos _).le)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have hz' := (mem_filter.1 hz).2
  set i := g.dist x z - r with hi
  have h2 := Real.one_add_pow_mul_exp_neg_rpow_le (by norm_num : (0 : ℝ) < 1 / 2)
    zero_lt_one (m + 2) (Nat.cast_nonneg (α := ℝ) i)
  rw [Real.rpow_one, add_comm (i : ℝ)] at h2
  have h3 : Real.exp (-(1 / 2 * (i : ℝ))) ≤ Real.stretchedPolynomialBound (1 / 2) 1 (m + 2) *
      ((1 + (i : ℝ)) ^ (0 + m + 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), zero_add, mul_comm]
    exact h2
  have h4 : Real.exp (-(1 / 2 * (i : ℝ))) ≤ Real.exp (-(1 / 2 * ((R - r : ℕ) : ℝ))) := by
    have h5 : ((R - r : ℕ) : ℝ) ≤ i := Nat.cast_le.2 (by omega)
    rw [Real.exp_le_exp]
    linarith
  have h5 : weight (fun z ↦ g.dist x z - r) 1 1 z =
      Real.exp (-(1 / 2 * (i : ℝ))) * Real.exp (-(1 / 2 * (i : ℝ))) := by
    rw [weight, ← Real.exp_add, Real.rpow_one]
    congr 1
    ring
  rw [h5]
  gcongr

/-- **The better of two bounds is a power.** -/
private theorem min_le_power {b P v C t : ℝ} {k i : ℕ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (hv : 0 ≤ v) (h1 : b ≤ 2) (h2 : b ≤ C * P * Real.exp (v * |t| - 1 / 2 * i)) :
    b ≤ (C * Real.stretchedPolynomialBound (1 / 4) 1 k + 2 * (1 + 4 * v) ^ k) * P *
      (1 + |t|) ^ k * ((1 + (i : ℝ)) ^ k)⁻¹ := by
  have hS := Real.stretchedPolynomialBound_nonneg (1 / 4) 1 k
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have ht := abs_nonneg t
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (v * |t|) (1 / 4 * i) with h | h
  · have h3 := Real.one_add_pow_mul_exp_neg_rpow_le (by norm_num : (0 : ℝ) < 1 / 4)
      zero_lt_one k hi
    rw [Real.rpow_one, add_comm (i : ℝ)] at h3
    have h4 : Real.exp (v * |t| - 1 / 2 * i) ≤ Real.exp (-(1 / 4 * (i : ℝ))) := by
      rw [Real.exp_le_exp]
      linarith
    have h5 : (1 : ℝ) ≤ (1 + |t|) ^ k := one_le_pow₀ (by linarith)
    calc _ ≤ C * P * Real.exp (-(1 / 4 * (i : ℝ))) * (1 + (i : ℝ)) ^ k := by
          gcongr
          exact h2.trans (by gcongr)
      _ = C * P * ((1 + (i : ℝ)) ^ k * Real.exp (-(1 / 4 * (i : ℝ)))) := by ring
      _ ≤ C * P * Real.stretchedPolynomialBound (1 / 4) 1 k := by gcongr
      _ = (C * Real.stretchedPolynomialBound (1 / 4) 1 k + 0) * P * 1 := by ring
      _ ≤ _ := by
          gcongr
          positivity
  · have h3 : 1 + (i : ℝ) ≤ (1 + 4 * v) * (1 + |t|) := by nlinarith
    calc _ ≤ 2 * ((1 + 4 * v) * (1 + |t|)) ^ k := by gcongr
      _ = (0 + 2 * (1 + 4 * v) ^ k) * 1 * (1 + |t|) ^ k := by rw [mul_pow]; ring
      _ ≤ _ := by
          gcongr
          positivity

/-- **Terms of range one**, at all times. -/
theorem hasShells_of_range_one (hD : 0 ≤ D) {M : ℝ} (hM : 0 ≤ M) {T : V → A}
    (h : IsLocal 𝔄 g M T) :
    HasShells 𝔄 g Set.univ (rangeOneConst D m M) (∑ x, T x) := by
  classical
  refine ⟨cut g (fun x ↦ g.ball x 1) T, cut_selfAdjoint h.selfAdjoint, cut_mem h.mem,
    cut_eventually g _ T, fun x r R k t X _ hr hX ↦ ?_⟩
  have hJ := strength_nonneg D m hM 1 1 1
  have hst := (g.isDistance_sub x r).hasStrength hD zero_le_one zero_le_one le_rfl hM 1 h.norm_le
  set J := strength D m M 1 1 1 with hJdef
  have hS := Real.stretchedPolynomialBound_nonneg (1 / 2) 1 (m + 2)
  set C := Real.stretchedPolynomialBound (1 / 2) 1 (m + 2) with hCdef
  have hP : (1 : ℝ) ≤ (1 + (r : ℝ)) ^ m := one_le_pow₀ (by simp)
  have h1 := norm_flow_cut_sub_le (g := g) h.selfAdjoint h.mem (weight_nonneg _ 1 1) hJ hst
    (x := x) (r := r) (fun z hz ↦ by
      simp [weight, Nat.sub_eq_zero_of_le (g.mem_ball.1 hz)]) hX R t
  set N := ‖flow (cut g (fun x ↦ g.ball x 1) T x (R + 1)) t X -
    flow (cut g (fun x ↦ g.ball x 1) T x R) t X‖ with hN
  have h2 : N ≤ 2 * ‖X‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (norm_flow_le X t (cut_selfAdjoint h.selfAdjoint ..))
      (norm_flow_le X t (cut_selfAdjoint h.selfAdjoint ..))
  have h3 := sum_weight_notMem_ball_le g hD x hr
  have hv := speed_pos D m hM
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at h2
    rw [← h0]
    simpa using h2
  have h4 : N / ‖X‖ ≤ 4 * J * D * C * 2 * (1 + (r : ℝ)) ^ m *
      Real.exp (speed D m M * |t| - 1 / 2 * ((R - r : ℕ) : ℝ)) := by
    rw [div_le_iff₀ h0]
    refine h1.trans ?_
    have h5 : |t| ≤ Real.exp |t| := (le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)
    have h6 : speed D m M * |t| - 1 / 2 * ((R - r : ℕ) : ℝ) =
        |t| + 2 * J * |t| + -(1 / 2 * ((R - r : ℕ) : ℝ)) := by rw [speed]; ring
    have h7 : 0 ≤ ∑ z with R < g.dist x z, weight (fun z ↦ g.dist x z - r) 1 1 z :=
      sum_nonneg fun z _ ↦ weight_nonneg ..
    rw [h6, Real.exp_add, Real.exp_add]
    calc _ ≤ Real.exp |t| * (Real.exp (2 * J * |t|) * (2 * ‖X‖) *
          (J * (Real.exp (-(1 / 2 * ((R - r : ℕ) : ℝ))) * (C * (2 * D * (1 + r) ^ m))))) := by
          gcongr
      _ = (4 * J * D * C * (1 + (r : ℝ)) ^ m * (Real.exp |t| * Real.exp (2 * J * |t|) *
          Real.exp (-(1 / 2 * ((R - r : ℕ) : ℝ))))) * ‖X‖ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ h0.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_mul_of_one_le_right (by positivity) one_le_two
  have h5 := min_le_power (k := k) hP (by positivity) hv.le
    ((div_le_iff₀ h0).2 h2) h4
  rw [div_le_iff₀ h0] at h5
  refine h5.trans_eq ?_
  rw [rangeOneConst]
  ring

/-! ### Local sums -/

/-- The strength of a local sum in the weight with the power `Q`. -/
def sumStrength (D : ℝ) (m : ℕ) (β : ℕ → ℝ) (Q : ℕ) : ℝ :=
  2 ^ (Q + 1) * D ^ 2 * β (2 * m + Q + 2)

/-- The constants for a local sum. -/
def sumConst (D : ℝ) (m : ℕ) (β : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * D * sumStrength D m β (k + m + 2) * Real.exp (2 * sumStrength D m β (k + m + 2))

/-- The power weights. -/
private theorem power_weight_le (g : Geometry V D m) (x : V) (r q Q : ℕ) {z w : V}
    (h : g.dist w z ≤ 2 * q) : ((1 + ((g.dist x w - r : ℕ) : ℝ)) ^ Q)⁻¹ ≤
      2 ^ Q * (1 + (q : ℝ)) ^ Q * ((1 + ((g.dist x z - r : ℕ) : ℝ)) ^ Q)⁻¹ := by
  have h1 : g.dist x z - r ≤ (g.dist x w - r) + 2 * q := by
    have := g.triangle x w z
    omega
  have h2 : ((g.dist x z - r : ℕ) : ℝ) ≤ ((g.dist x w - r : ℕ) : ℝ) + 2 * q := by
    exact_mod_cast h1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hw : (0 : ℝ) ≤ ((g.dist x w - r : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
    ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ Q
  nlinarith [mul_nonneg hw hq]

/-- **A local sum has a bounded strength in every power weight.** -/
private theorem hasStrength_power [DecidableEq V] (hD : 0 ≤ D) {Y : V → ℕ → A}
    (hY : ∀ x, IsPieces 𝔄 g x β (Y x)) (n : ℕ) (x : V) (r Q : ℕ) :
    HasStrength (fun z ↦ ((1 + ((g.dist x z - r : ℕ) : ℝ)) ^ Q)⁻¹) (sumStrength D m β Q)
      (fun p : V × Fin n ↦ g.ball p.1 p.2) fun p ↦ Y p.1 p.2 := by
  intro z
  have hβ := (hY x).nonneg (2 * m + Q + 2)
  set ω := ((1 + ((g.dist x z - r : ℕ) : ℝ)) ^ Q)⁻¹ with hω
  have hω0 : 0 ≤ ω := by positivity
  rw [sum_filter, Fintype.sum_prod_type_right]
  have h1 : ∀ q : Fin n, (∑ y, if z ∈ g.ball y q then ‖Y y q‖ * ∑ w ∈ g.ball y q,
      ((1 + ((g.dist x w - r : ℕ) : ℝ)) ^ Q)⁻¹ else 0) ≤
        2 ^ Q * D ^ 2 * β (2 * m + Q + 2) * ω * ((1 + ((q : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro q
    rw [← sum_filter]
    have h2 : (#(univ.filter fun y ↦ z ∈ g.ball y q) : ℝ) ≤ D * (1 + ((q : ℕ) : ℝ)) ^ m := by
      refine le_trans (le_of_eq ?_) (g.card_ball z q)
      congr 2
      ext y
      simp [g.symm y z]
    refine (sum_le_of_card_le h2 (C := β (2 * m + Q + 2) *
      ((1 + ((q : ℕ) : ℝ)) ^ (2 * m + Q + 2))⁻¹ * (D * (1 + ((q : ℕ) : ℝ)) ^ m *
        (2 ^ Q * (1 + ((q : ℕ) : ℝ)) ^ Q * ω))) (by positivity) fun y hy ↦ ?_).trans_eq ?_
    · refine mul_le_mul ((hY y).norm_le_inv _ _) (sum_le_of_card_le (g.card_ball y q)
        (by positivity) fun w hw ↦ power_weight_le g x r q Q ?_)
          (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have h3 := g.triangle w y z
      have h4 := g.mem_ball.1 (mem_filter.1 hy).2
      have h5 := g.mem_ball.1 hw
      rw [g.symm w y] at h3
      omega
    · rw [show 2 * m + Q + 2 = m + m + Q + 2 by ring]
      simp only [pow_add]
      field_simp
  refine (sum_le_sum fun q _ ↦ h1 q).trans ?_
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ ((1 + (q : ℝ)) ^ 2)⁻¹) n]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le n) (by positivity)).trans_eq ?_
  rw [sumStrength, pow_succ]
  ring

/-- **Local sums**, at times of at most one. -/
theorem IsLocSum.hasShells (hD : 0 ≤ D) (h : IsLocSum 𝔄 g β H) :
    HasShells 𝔄 g (Set.Icc (-1) 1) (sumConst D m β) H := by
  classical
  obtain ⟨Y, hY, h1⟩ := h
  obtain ⟨n, hn⟩ := h1.exists
  let T : V × Fin n → A := fun p ↦ Y p.1 p.2
  let S : V × Fin n → Finset V := fun p ↦ g.ball p.1 p.2
  have hT : ∀ p, IsSelfAdjoint (T p) := fun p ↦ (hY p.1).selfAdjoint p.2
  have hS : ∀ p, T p ∈ 𝔄.region (S p) := fun p ↦ (hY p.1).mem p.2
  have hH : ∑ p, T p = H := by
    rw [hn, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ ↦ Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ Y x q) n
  refine ⟨cut g S T, cut_selfAdjoint hT, cut_mem hS, fun x ↦ hH ▸ cut_eventually g S T x,
    fun x r R k t X ht hr hX ↦ ?_⟩
  have hβ := (hY x).nonneg (2 * m + (k + m + 2) + 2)
  have hJ : 0 ≤ sumStrength D m β (k + m + 2) := by
    unfold sumStrength
    positivity
  have h2 := norm_flow_cut_sub_le (g := g) hT hS (fun z ↦ by positivity) hJ
    (hasStrength_power hD hY n x r (k + m + 2)) (x := x) (r := r) (fun z hz ↦ by
      simp [Nat.sub_eq_zero_of_le (g.mem_ball.1 hz)]) hX R t
  have h3 := sum_notMem_ball_le g hD x hr k
  have h4 : |t| ≤ 1 := abs_le.2 ht
  have h5 : (1 : ℝ) ≤ (1 + |t|) ^ k := one_le_pow₀ (by linarith [abs_nonneg t])
  set J := sumStrength D m β (k + m + 2) with hJd
  refine h2.trans ?_
  calc _ ≤ 1 * (Real.exp (2 * J * 1) * (2 * ‖X‖) *
        (J * (2 * D * (1 + r) ^ m * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹))) := by gcongr
    _ = ‖X‖ * sumConst D m β k * (1 + r) ^ m * 1 * ((1 + ((R - r : ℕ) : ℝ)) ^ k)⁻¹ := by
        rw [sumConst, mul_one]
        ring
    _ ≤ _ := by
        have : 0 ≤ sumConst D m β k := by rw [sumConst]; positivity
        gcongr

end ManyBody.DressedState

end
