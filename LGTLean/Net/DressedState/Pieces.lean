/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Geometry
import Mathlib.Analysis.PSeries

/-!
# Sums of operators on balls that decay faster than every power of the radius

Let `V` be a finite set of sites with a distance whose balls have at most `D (1 + r) ^ m` sites. A
self-adjoint operator is *localized at* the site `x` with the bounds `β` if it is a sum of
self-adjoint operators `Y_r` on the balls of radius `r` around `x`, `r = 0, 1, 2, …`, with
`‖Y_r‖ (1 + r) ^ k ≤ β_k` for every `k` (`ManyBody.DressedState.IsLocAt`). A *local sum* is a sum
over all sites `x` of such operators with common bounds (`ManyBody.DressedState.IsLocSum`). The
bounds do not depend on the number of the sites.

* `ManyBody.DressedState.IsLocSum.lie`: **the commutator of two local sums is a local sum**, with
  bounds that do not depend on the number of the sites.
* `ManyBody.DressedState.IsLocSum.norm_lie_le`: the commutator of a local sum with an operator
  localized at one site has a bounded norm.
-/

open Filter Finset

noncomputable section

namespace ManyBody.DressedState

open SpectralFlow

/-- The inverse squares. -/
theorem sum_inv_sq_le (n : ℕ) : ∑ q ∈ range n, ((1 + (q : ℝ)) ^ 2)⁻¹ ≤ 2 := by
  have h1 := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
  have h2 : ∑ q ∈ range n, ((1 + (q : ℝ)) ^ 2)⁻¹ = ∑ i ∈ Ioo 0 (n + 1), ((i : ℝ) ^ 2)⁻¹ := by
    refine sum_bij (fun q _ ↦ q + 1) (fun q hq ↦ ?_) (fun a _ b _ h ↦ by omega) (fun b hb ↦ ?_)
      fun q _ ↦ by push_cast; rw [add_comm]
    · simp only [mem_range] at hq
      simp only [mem_Ioo]
      omega
    · simp only [mem_Ioo] at hb
      exact ⟨b - 1, by simp only [mem_range]; omega, by omega⟩
  rw [h2]
  simpa using h1

variable {V A : Type*} [Fintype V] [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {D : ℝ} {m : ℕ}
  {g : Geometry V D m} {x : V} {β γ : ℕ → ℝ} {X Y : A}

/-- Self-adjoint operators on the balls around `x` that decay faster than every power. -/
structure IsPieces (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (x : V) (β : ℕ → ℝ) (Y : ℕ → A) :
    Prop where
  selfAdjoint : ∀ r, IsSelfAdjoint (Y r)
  mem : ∀ r, Y r ∈ 𝔄.region (g.ball x r)
  norm_le : ∀ k r, ‖Y r‖ * (1 + r) ^ k ≤ β k

/-- **An operator localized at the site `x`** with the bounds `β`. -/
def IsLocAt (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (x : V) (β : ℕ → ℝ) (X : A) : Prop :=
  ∃ Y : ℕ → A, IsPieces 𝔄 g x β Y ∧ ∀ᶠ n in atTop, X = ∑ r ∈ range n, Y r

/-- **A sum of operators localized at all sites**, with common bounds `β`. -/
def IsLocSum (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (β : ℕ → ℝ) (X : A) : Prop :=
  ∃ Y : V → ℕ → A, (∀ x, IsPieces 𝔄 g x β (Y x)) ∧ ∀ᶠ n in atTop, X = ∑ x, ∑ r ∈ range n, Y x r

theorem IsPieces.nonneg {Y : ℕ → A} (h : IsPieces 𝔄 g x β Y) (k : ℕ) : 0 ≤ β k :=
  le_trans (by positivity) (h.norm_le k 0)

theorem IsPieces.norm_le_inv {Y : ℕ → A} (h : IsPieces 𝔄 g x β Y) (k r : ℕ) :
    ‖Y r‖ ≤ β k * ((1 + (r : ℝ)) ^ k)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h.norm_le k r

theorem IsPieces.mono {Y : ℕ → A} (h : IsPieces 𝔄 g x β Y) (hβ : ∀ k, β k ≤ γ k) :
    IsPieces 𝔄 g x γ Y :=
  ⟨h.selfAdjoint, h.mem, fun k r ↦ (h.norm_le k r).trans (hβ k)⟩

theorem IsPieces.smul {Y : ℕ → A} (h : IsPieces 𝔄 g x β Y) {c : ℝ} (hc : |c| ≤ 1) :
    IsPieces 𝔄 g x β fun r ↦ c • Y r where
  selfAdjoint r := (IsSelfAdjoint.all c).smul (h.selfAdjoint r)
  mem r := by
    rw [← Complex.coe_smul]
    exact Subalgebra.smul_mem _ (h.mem r) _
  norm_le k r := by
    refine le_trans ?_ (h.norm_le k r)
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem IsPieces.add {Y Z : ℕ → A} (h : IsPieces 𝔄 g x β Y) (h' : IsPieces 𝔄 g x γ Z) :
    IsPieces 𝔄 g x (fun k ↦ β k + γ k) fun r ↦ Y r + Z r where
  selfAdjoint r := (h.selfAdjoint r).add (h'.selfAdjoint r)
  mem r := add_mem (h.mem r) (h'.mem r)
  norm_le k r := by
    refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) ?_
    rw [add_mul]
    exact add_le_add (h.norm_le k r) (h'.norm_le k r)

/-- An operator on a ball. -/
theorem isLocAt_of_mem {r : ℕ} (hX : IsSelfAdjoint X) (hm : X ∈ 𝔄.region (g.ball x r)) :
    IsLocAt 𝔄 g x (fun k ↦ ‖X‖ * (1 + r) ^ k) X := by
  refine ⟨fun q ↦ if q = r then X else 0, ⟨fun q ↦ ?_, fun q ↦ ?_, fun k q ↦ ?_⟩, ?_⟩
  · split_ifs
    exacts [hX, IsSelfAdjoint.zero _]
  · split_ifs with h
    · rw [h]
      exact hm
    · exact zero_mem _
  · split_ifs with h
    · rw [h]
    · rw [norm_zero, zero_mul]
      positivity
  · filter_upwards [eventually_gt_atTop r] with n hn
    rw [sum_ite_eq' (range n) r fun _ ↦ X, ite_eq_left (mem_range.2 hn)]

theorem IsLocSum.nonneg [Nonempty V] (h : IsLocSum 𝔄 g β X) (k : ℕ) : 0 ≤ β k := by
  obtain ⟨Y, hY, -⟩ := h
  exact (hY (Classical.arbitrary V)).nonneg k

theorem IsLocSum.mono (h : IsLocSum 𝔄 g β X) (hβ : ∀ k, β k ≤ γ k) : IsLocSum 𝔄 g γ X := by
  obtain ⟨Y, hY, h1⟩ := h
  exact ⟨Y, fun x ↦ (hY x).mono hβ, h1⟩

theorem IsLocSum.selfAdjoint (h : IsLocSum 𝔄 g β X) : IsSelfAdjoint X := by
  obtain ⟨Y, hY, h1⟩ := h
  obtain ⟨n, hn⟩ := h1.exists
  rw [hn]
  exact isSelfAdjoint_sum _ fun x _ ↦ isSelfAdjoint_sum _ fun r _ ↦ (hY x).selfAdjoint r

theorem IsLocSum.smul (h : IsLocSum 𝔄 g β X) {c : ℝ} (hc : |c| ≤ 1) :
    IsLocSum 𝔄 g β (c • X) := by
  obtain ⟨Y, hY, h1⟩ := h
  refine ⟨fun x r ↦ c • Y x r, fun x ↦ (hY x).smul hc, h1.mono fun n hn ↦ ?_⟩
  rw [hn]
  simp only [smul_sum]

theorem IsLocSum.neg (h : IsLocSum 𝔄 g β X) : IsLocSum 𝔄 g β (-X) := by
  have h1 := h.smul (c := -1) (by simp)
  rwa [neg_one_smul] at h1

theorem IsLocSum.add (h : IsLocSum 𝔄 g β X) (h' : IsLocSum 𝔄 g γ Y) :
    IsLocSum 𝔄 g (fun k ↦ β k + γ k) (X + Y) := by
  obtain ⟨Z, hZ, h1⟩ := h
  obtain ⟨W, hW, h2⟩ := h'
  refine ⟨fun x r ↦ Z x r + W x r, fun x ↦ (hZ x).add (hW x), ?_⟩
  filter_upwards [h1, h2] with n h3 h4
  rw [h3, h4, ← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ sum_add_distrib.symm

/-- A sum of one term on each ball of radius one. -/
theorem isLocSum_of_range_one {T : V → A} {M : ℝ} (hT : ∀ x, IsSelfAdjoint (T x))
    (hm : ∀ x, T x ∈ 𝔄.region (g.ball x 1)) (hM : ∀ x, ‖T x‖ ≤ M) :
    IsLocSum 𝔄 g (fun k ↦ M * 2 ^ k) (∑ x, T x) := by
  choose Y hY h1 using fun x ↦ isLocAt_of_mem (hT x) (hm x)
  refine ⟨Y, fun x ↦ (hY x).mono fun k ↦ ?_, ?_⟩
  · have h2 : (1 + ((1 : ℕ) : ℝ)) = 2 := by norm_num
    rw [h2]
    gcongr
    exact hM x
  · filter_upwards [eventually_all.2 h1] with n hn
    exact sum_congr rfl fun x _ ↦ hn x

/-! ### Commutators -/

theorem isSelfAdjoint_I_smul_lie (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (Complex.I • ⁅X, Y⁆) := by
  rw [IsSelfAdjoint, star_smul, Ring.lie_def, star_sub, star_mul, star_mul, hX.star_eq, hY.star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem sum_lie' {ι : Type*} (s : Finset ι) (f : ι → A) (Y : A) :
    ⁅∑ i ∈ s, f i, Y⁆ = ∑ i ∈ s, ⁅f i, Y⁆ := by
  simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib]

theorem lie_sum' {ι : Type*} (s : Finset ι) (f : ι → A) (X : A) :
    ⁅X, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅X, f i⁆ := by
  simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib]

theorem lie_eq_zero_of_dist {x y : V} {r q : ℕ} (hX : X ∈ 𝔄.region (g.ball x r))
    (hY : Y ∈ 𝔄.region (g.ball y q)) (h : ¬ g.dist x y ≤ r + q) : ⁅X, Y⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  refine 𝔄.commute_of_disjoint (Finset.disjoint_left.2 fun z hz hz' ↦ h ?_) hX hY
  rw [g.mem_ball] at hz hz'
  have h1 := g.triangle x z y
  rw [g.symm z y] at h1
  omega

/-- **The commutator of a local sum with an operator localized at a site.** -/
theorem IsLocSum.norm_lie_le (hD : 0 ≤ D) (hX : IsLocSum 𝔄 g β X) {x₀ : V}
    (hY : IsLocAt 𝔄 g x₀ γ Y) : ‖⁅X, Y⁆‖ ≤ 8 * D * β (m + 2) * γ (m + 2) := by
  classical
  obtain ⟨Z, hZ, h1⟩ := hX
  obtain ⟨W, hW, h2⟩ := hY
  obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
  have hβ := (hZ x₀).nonneg (m + 2)
  have hγ := hW.nonneg (m + 2)
  have h3 : ⁅X, Y⁆ = ∑ r ∈ range n, ∑ q ∈ range n, ∑ x with g.dist x₀ x ≤ r + q,
      ⁅Z x r, W q⁆ := by
    rw [hn, hn', sum_lie']
    simp only [sum_lie']
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [lie_sum']
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · rfl
    · exact lie_eq_zero_of_dist ((hZ x).mem r) (hW.mem q) (by rwa [g.symm])
  have h4 : ∀ r q : ℕ, ‖∑ x with g.dist x₀ x ≤ r + q, ⁅Z x r, W q⁆‖ ≤
      2 * D * β (m + 2) * γ (m + 2) * (((1 + (r : ℝ)) ^ 2)⁻¹ * ((1 + (q : ℝ)) ^ 2)⁻¹) := by
    intro r q
    refine (norm_sum_le _ _).trans ((sum_le_of_card_le (g.growth x₀ (r + q)) (C := 2 *
      (β (m + 2) * ((1 + (r : ℝ)) ^ (m + 2))⁻¹) * (γ (m + 2) * ((1 + (q : ℝ)) ^ (m + 2))⁻¹))
      (by positivity) fun x _ ↦ ?_).trans ?_)
    · refine (ManyBody.norm_lie_le _ _).trans ?_
      have h5 := (hZ x).norm_le_inv (m + 2) r
      have h6 := hW.norm_le_inv (m + 2) q
      gcongr
    · have h5 : (1 + ((r + q : ℕ) : ℝ)) ^ m ≤ (1 + (r : ℝ)) ^ m * (1 + (q : ℝ)) ^ m := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) q,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) q)]
      calc _ ≤ D * ((1 + (r : ℝ)) ^ m * (1 + (q : ℝ)) ^ m) * (2 *
            (β (m + 2) * ((1 + (r : ℝ)) ^ (m + 2))⁻¹) *
              (γ (m + 2) * ((1 + (q : ℝ)) ^ (m + 2))⁻¹)) := by gcongr
        _ = _ := by
          rw [pow_add, pow_add]
          field_simp
  have h5 := sum_inv_sq_le n
  have h6 : 0 ≤ ∑ q ∈ range n, ((1 + (q : ℝ)) ^ 2)⁻¹ := sum_nonneg fun _ _ ↦ by positivity
  rw [h3]
  refine (norm_sum_le_of_le _ fun r _ ↦ norm_sum_le_of_le _ fun q _ ↦ h4 r q).trans ?_
  simp only [← mul_sum, ← sum_mul]
  calc _ ≤ 2 * D * β (m + 2) * γ (m + 2) * (2 * 2) := by gcongr
    _ = _ := by ring

/-- The size of a term of the commutator. -/
private theorem norm_sum_lie_le (hD : 0 ≤ D) {Z W : V → ℕ → A} (hZ : ∀ x, IsPieces 𝔄 g x β (Z x))
    (hW : ∀ x, IsPieces 𝔄 g x γ (W x)) (x : V) (k r q : ℕ) :
    ‖∑ y with g.dist x y ≤ r + q, Complex.I • ⁅Z x r, W y q⁆‖ * (1 + ((r + 2 * q : ℕ) : ℝ)) ^ k ≤
      2 ^ (k + 1) * D * β (k + m + 2) * γ (k + m + 2) * ((1 + (q : ℝ)) ^ 2)⁻¹ := by
  have hβ := (hZ x).nonneg (k + m + 2)
  have hγ := (hW x).nonneg (k + m + 2)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : ‖∑ y with g.dist x y ≤ r + q, Complex.I • ⁅Z x r, W y q⁆‖ ≤
      D * (1 + ((r + q : ℕ) : ℝ)) ^ m * (2 * (β (k + m + 2) * ((1 + (r : ℝ)) ^ (k + m + 2))⁻¹) *
        (γ (k + m + 2) * ((1 + (q : ℝ)) ^ (k + m + 2))⁻¹)) := by
    refine (norm_sum_le _ _).trans (sum_le_of_card_le (g.growth x (r + q)) (by positivity)
      fun y _ ↦ ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (ManyBody.norm_lie_le _ _).trans ?_
    have h5 := (hZ x).norm_le_inv (k + m + 2) r
    have h6 := (hW y).norm_le_inv (k + m + 2) q
    gcongr
  have h2 : (1 + ((r + q : ℕ) : ℝ)) ^ m ≤ (1 + (r : ℝ)) ^ m * (1 + (q : ℝ)) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    push_cast
    nlinarith [mul_nonneg hr hq]
  have h3 : (1 + ((r + 2 * q : ℕ) : ℝ)) ^ k ≤ 2 ^ k * ((1 + (r : ℝ)) ^ k * (1 + (q : ℝ)) ^ k) := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    push_cast
    nlinarith [mul_nonneg hr hq]
  have h4 : ((1 + (r : ℝ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  calc _ ≤ D * ((1 + (r : ℝ)) ^ m * (1 + (q : ℝ)) ^ m) * (2 *
        (β (k + m + 2) * ((1 + (r : ℝ)) ^ (k + m + 2))⁻¹) *
        (γ (k + m + 2) * ((1 + (q : ℝ)) ^ (k + m + 2))⁻¹)) *
          (2 ^ k * ((1 + (r : ℝ)) ^ k * (1 + (q : ℝ)) ^ k)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 2 ^ (k + 1) * D * β (k + m + 2) * γ (k + m + 2) * ((1 + (q : ℝ)) ^ 2)⁻¹ *
          ((1 + (r : ℝ)) ^ 2)⁻¹ := by
        simp only [pow_add]
        field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h4

/-- **The commutator of two local sums is a local sum.** The bounds do not depend on the number of
the sites. -/
theorem IsLocSum.lie (hD : 0 ≤ D) (hX : IsLocSum 𝔄 g β X) (hY : IsLocSum 𝔄 g γ Y) :
    IsLocSum 𝔄 g (fun k ↦ 2 ^ (k + 2) * D * β (k + m + 2) * γ (k + m + 2))
      (Complex.I • ⁅X, Y⁆) := by
  classical
  obtain ⟨Z, hZ, h1⟩ := hX
  obtain ⟨W, hW, h2⟩ := hY
  obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
  let t : V → ℕ → ℕ → A := fun x r q ↦
    ∑ y with g.dist x y ≤ r + q, Complex.I • ⁅Z x r, W y q⁆
  have ht : ∀ x r q, t x r q ∈ 𝔄.region (g.ball x (r + 2 * q)) := fun x r q ↦ by
    refine sum_mem fun y hy ↦ Subalgebra.smul_mem _ ?_ _
    have h3 : Z x r ∈ 𝔄.region (g.ball x (r + 2 * q)) :=
      𝔄.mem_region_of_subset (g.ball_mono x (by omega)) ((hZ x).mem r)
    have h4 : W y q ∈ 𝔄.region (g.ball x (r + 2 * q)) := by
      refine 𝔄.mem_region_of_subset (subset_trans (g.ball_subset (x := x) (r := r + q)
        (g.mem_ball.2 (mem_filter.1 hy).2) q) (g.ball_mono x (by omega))) ((hW y).mem q)
    rw [Ring.lie_def]
    exact sub_mem (mul_mem h3 h4) (mul_mem h4 h3)
  refine ⟨fun x R ↦ ∑ q ∈ range n, ∑ r ∈ range n, if r + 2 * q = R then t x r q else 0,
    fun x ↦ ⟨fun R ↦ ?_, fun R ↦ ?_, fun k R ↦ ?_⟩, ?_⟩
  · refine isSelfAdjoint_sum _ fun q _ ↦ isSelfAdjoint_sum _ fun r _ ↦ ?_
    split_ifs
    · exact isSelfAdjoint_sum _ fun y _ ↦
        isSelfAdjoint_I_smul_lie ((hZ x).selfAdjoint r) ((hW y).selfAdjoint q)
    · exact IsSelfAdjoint.zero _
  · refine sum_mem fun q _ ↦ sum_mem fun r _ ↦ ?_
    split_ifs with h
    · exact h ▸ ht x r q
    · exact zero_mem _
  · have hβ := (hZ x).nonneg (k + m + 2)
    have hγ := (hW x).nonneg (k + m + 2)
    set B := 2 ^ (k + 1) * D * β (k + m + 2) * γ (k + m + 2) with hB
    have h3 : ∀ q ∈ range n, ‖∑ r ∈ range n, if r + 2 * q = R then t x r q else 0‖ *
        (1 + (R : ℝ)) ^ k ≤ B * ((1 + (q : ℝ)) ^ 2)⁻¹ := fun q _ ↦ by
      by_cases hr : ∃ r ∈ range n, r + 2 * q = R
      · obtain ⟨r, hr, h4⟩ := hr
        rw [sum_eq_single r (fun r' _ h5 ↦ ite_eq_right (by omega)) fun h5 ↦ absurd hr h5,
          ite_eq_left h4, ← h4]
        exact norm_sum_lie_le hD hZ hW x k r q
      · rw [sum_eq_zero fun r h4 ↦ ite_eq_right fun h5 ↦ hr ⟨r, h4, h5⟩, norm_zero, zero_mul]
        positivity
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le n) (by positivity)).trans_eq ?_
    rw [hB]
    ring
  · filter_upwards [eventually_ge_atTop (3 * n)] with N hN
    rw [hn, hn', sum_lie', smul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_lie', smul_sum]
    have h3 : ∀ q ∈ range n, ∑ R ∈ range N, ∑ r ∈ range n, (if r + 2 * q = R then t x r q else 0) =
        ∑ r ∈ range n, t x r q := fun q hq ↦ by
      rw [sum_comm]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [sum_ite_eq, ite_eq_left]
      simp only [mem_range] at hq hr ⊢
      omega
    rw [sum_comm (s := range N), sum_congr rfl h3,
      sum_comm (s := range n) (t := range n)]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [lie_sum', smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [t, sum_filter]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [lie_eq_zero_of_dist ((hZ x).mem r) ((hW y).mem q) h, smul_zero]

end ManyBody.DressedState

end
