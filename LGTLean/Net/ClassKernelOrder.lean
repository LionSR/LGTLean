/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteKernelOrder

/-!
# Order of the loop kernel of a finite group at small times

Let `K_s` be the loop kernel of a class function `c` on a finite group `G`, `c(g) ≤ 0` for `g ≠ 1`
(`LGT.ClassHeat.loop`). On the torus `(ℤ/L)^D`, `D ≥ 2`, `4 ∣ L`, let `W` be a reflection positive
weight with `c₁^{L^D} Π K_s ≤ W ≤ c₂^{L^D} Π K_s`, `c₂ ≤ (9/8) c₁`. For small `s` and large `L`, for
all vertices `x` and `y`, `g_x` and `g_y` are the **same central element** up to a probability `ε`
(`LGT.ClassHeat.exists_loop_order`).

*Proof.* `K_0(x, y)` is the order of the centralizer if `x` and `y` are conjugate and zero
otherwise, so there are no walls between different conjugacy classes. A class with `a ≥ 2` elements
has the weight `a (|G|/a)^D / |G| ≤ |G|^{D-1} / 2` per vertex and a central element `|G|^{D-1}`. This
is where `D ≥ 2` is needed. So the noncentral classes are excluded by
`LGT.IsLinkKernel.sum_mem_le`, although their weight per vertex can be as large as one half of that
of a central element.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset Function Filter
open scoped Topology

noncomputable section

namespace LGT

namespace ClassHeat

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G → ℝ}

/-- The conjugacy class of `a`. -/
def conjClass (a : G) : Finset G := univ.image fun u ↦ u * a * u⁻¹

omit [Fintype G] [DecidableEq G] in
theorem conj_inj_iff {u v a : G} : u * a * u⁻¹ = v * a * v⁻¹ ↔ v⁻¹ * u * a = a * (v⁻¹ * u) := by
  constructor
  · intro h
    have h1 : v⁻¹ * (u * a * u⁻¹) * u = v⁻¹ * (v * a * v⁻¹) * u := by rw [h]
    calc v⁻¹ * u * a = v⁻¹ * (u * a * u⁻¹) * u := by group
      _ = _ := by rw [h1]; group
  · intro h
    calc u * a * u⁻¹ = v * (v⁻¹ * u * a) * u⁻¹ := by group
      _ = _ := by rw [h]; group

theorem mem_conjClass {a x : G} : x ∈ conjClass a ↔ ∃ u, u * a * u⁻¹ = x := by
  simp [conjClass]

theorem self_mem_conjClass (a : G) : a ∈ conjClass a := mem_conjClass.2 ⟨1, by group⟩

/-- The loop kernel at `s = 0` vanishes between different classes. -/
theorem loop_zero_eq_zero {a x y : G} (hx : x ∈ conjClass a) (hy : y ∉ conjClass a) :
    loop c 0 x y = 0 := by
  rw [loop_zero, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro u _ hu
  obtain ⟨v, rfl⟩ := mem_conjClass.1 hx
  refine hy (mem_conjClass.2 ⟨u⁻¹ * v, ?_⟩)
  calc u⁻¹ * v * a * (u⁻¹ * v)⁻¹ = u⁻¹ * (v * a * v⁻¹ * u) := by group
    _ = y := by rw [hu]; group

theorem loop_conj (hc : IsReal c) (s : ℝ) (x y v : G) :
    loop c s x (v * y * v⁻¹) = loop c s x y := by
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u ↦ ?_
  congr 1
  simp only [Equiv.coe_mulRight]
  group

/-- **The loop kernel at `s = 0` inside a class** is `|G| / |class|`. -/
theorem card_mul_loop_zero (hc : IsReal c) {a x y : G} (hx : x ∈ conjClass a)
    (hy : y ∈ conjClass a) : #(conjClass a) * loop c 0 x y = Fintype.card G := by
  have h1 : ∀ z ∈ conjClass a, loop c 0 x z = loop c 0 x y := fun z hz ↦ by
    obtain ⟨u, rfl⟩ := mem_conjClass.1 hy
    obtain ⟨v, rfl⟩ := mem_conjClass.1 hz
    rw [loop_conj hc, loop_conj hc]
  rw [← sum_loop hc (s := 0) x, ← sum_subset (subset_univ (conjClass a)) fun z _ hz ↦
    loop_zero_eq_zero hx hz, sum_congr rfl h1, sum_const, nsmul_eq_mul]

theorem loop_zero_one : loop c 0 (1 : G) 1 = Fintype.card G := by
  rw [loop_zero]
  simp

/-- The class of a noncentral element has at least two elements. -/
theorem two_le_card_conjClass {a : G} (ha : a ∉ Subgroup.center G) : 2 ≤ #(conjClass a) := by
  rw [Subgroup.mem_center_iff] at ha
  push Not at ha
  obtain ⟨u, hu⟩ := ha
  refine one_lt_card.2 ⟨a, self_mem_conjClass a, u * a * u⁻¹, mem_conjClass.2 ⟨u, rfl⟩, fun h ↦ ?_⟩
  exact hu (mul_inv_eq_iff_eq_mul.1 h.symm)

/-- The loop kernel at small times is close to the one at zero. -/
theorem exists_loop_close (hc : IsReal c) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 ≤ s → s ≤ s₀ →
      (∀ a : G, ∀ x ∈ conjClass a, ∀ y ∉ conjClass a, loop c s x y ≤ η) ∧
      (∀ a : G, ∀ x ∈ conjClass a, ∀ y ∈ conjClass a,
        loop c s x y ≤ (1 + τ) * (Fintype.card G / #(conjClass a))) ∧
      (1 - τ) * Fintype.card G ≤ loop c s (1 : G) 1 := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hC : ∀ a : G, (0 : ℝ) < #(conjClass a) := fun a ↦
    Nat.cast_pos.2 (card_pos.2 ⟨a, self_mem_conjClass a⟩)
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a x y : G, x ∈ conjClass a → y ∉ conjClass a →
      loop c s x y ≤ η := by
    refine Filter.eventually_all.2 fun a ↦ Filter.eventually_all.2 fun x ↦
      Filter.eventually_all.2 fun y ↦ ?_
    by_cases hx : x ∈ conjClass a
    · by_cases hy : y ∈ conjClass a
      · exact .of_forall fun s _ h ↦ (h hy).elim
      · have h2 := (continuous_loop c x y).tendsto 0
        rw [loop_zero_eq_zero hx hy] at h2
        exact (h2.eventually (ge_mem_nhds hη)).mono fun s hs _ _ ↦ hs
    · exact .of_forall fun s h ↦ (hx h).elim
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a x y : G, x ∈ conjClass a → y ∈ conjClass a →
      loop c s x y ≤ (1 + τ) * (Fintype.card G / #(conjClass a)) := by
    refine Filter.eventually_all.2 fun a ↦ Filter.eventually_all.2 fun x ↦
      Filter.eventually_all.2 fun y ↦ ?_
    by_cases hx : x ∈ conjClass a
    · by_cases hy : y ∈ conjClass a
      · have h2 := (continuous_loop c x y).tendsto 0
        have h3 : loop c 0 x y = Fintype.card G / #(conjClass a) := by
          rw [eq_div_iff (hC a).ne', mul_comm, card_mul_loop_zero hc hx hy]
        rw [h3] at h2
        have h4 : (Fintype.card G / #(conjClass a) : ℝ) <
            (1 + τ) * (Fintype.card G / #(conjClass a)) := by
          have := div_pos hG (hC a)
          nlinarith
        exact (h2.eventually (ge_mem_nhds h4)).mono fun s hs _ _ ↦ hs
      · exact .of_forall fun s _ h ↦ (hy h).elim
    · exact .of_forall fun s h ↦ (hx h).elim
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), (1 - τ) * Fintype.card G ≤ loop c s (1 : G) 1 := by
    have h4 := (continuous_loop c (1 : G) 1).tendsto 0
    rw [loop_zero_one] at h4
    exact h4.eventually (le_mem_nhds (by nlinarith))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨δ / 2, half_pos hδ, fun s hs0 hs ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := h (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)
  exact ⟨fun a x hx y hy ↦ h4 a x y hx hy, fun a x hx y hy ↦ h5 a x y hx hy, h6⟩

variable [MeasurableSpace G] [MeasurableSingletonClass G]

/-- **Order at small times.** Let `c` be a class function on a finite group `G` with `c(g) ≤ 0` for
`g ≠ 1`, and let `D ≥ 2`, `ε > 0`. There are `s₀ > 0` and `L₀` such that for `0 ≤ s ≤ s₀`, `L ≥ L₀`,
`4 ∣ L`, every reflection positive weight `W` on the torus `(ℤ/L)^D` that lies between
`c₁^{L^D} Π K_s` and `c₂^{L^D} Π K_s`, `0 < c₂ ≤ (9/8) c₁`, and all vertices `x`, `y`, the
probability that `g_x` and `g_y` are not the same central element is at most `ε`. -/
theorem exists_loop_order (hc : IsReal c) (hneg : ∀ g, g ≠ 1 → c g ≤ 0) {D : ℕ} (hD : 2 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ s, 0 ≤ s → s ≤ s₀ → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {W : ((Fin D → ZMod L) → G) → ℝ},
        IsReflectedLaw (ProbabilityTheory.uniformOn (Set.univ : Set G)) W →
        ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 ≤ c₂ → c₂ ≤ 9 / 8 * c₁ →
        (∀ g, c₁ ^ L ^ D * kernelWeight (loop c s) torusSrc torusDst g ≤ W g) →
        (∀ g, W g ≤ c₂ ^ L ^ D * kernelWeight (loop c s) torusSrc torusDst g) →
        ∀ {col : (Fin D → ZMod L) → Bool}, (∀ x i, col (x + Pi.single i 1) = !col x) →
        ∀ x y : Fin D → ZMod L, 0 < ∑ g, W g ∧
          ∑ g, W g * (if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1) ≤ ε * ∑ g, W g := by
  classical
  set q : ℝ := ((Fintype.card G : ℕ) : ℝ) with hq
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have hq0 : 0 < q := by linarith
  -- the constants
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (q ^ (2 * D) / (1 / (8 * q)))
    (by norm_num : (1 : ℝ) < 9 / 8)
  obtain ⟨τ, hτ0, hτ1, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ (1 + τ) ^ D ≤ 9 / 8 * (1 - τ) ^ D := by
    have h1 : Continuous fun τ : ℝ ↦ 9 / 8 * (1 - τ) ^ D - (1 + τ) ^ D := by fun_prop
    have h2 := h1.tendsto 0
    simp only [sub_zero, add_zero, one_pow, mul_one] at h2
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1
      (h2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 9 / 8 - 1)))
    refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, ?_⟩
    have h4 := h3 (y := min (δ / 2) (1 / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith))
    linarith
  set B : ℝ := 128 * Real.exp 1 * D + 2 with hB
  have hB0 : 0 < B := by positivity
  set ε₁ : ℝ := ε / (4 * q * (m + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set r : ℝ := min (1 / (16 * Real.exp 1)) (ε₁ / B) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 16 * Real.exp 1 * r ≤ 1 := by
    calc _ ≤ 16 * Real.exp 1 * (1 / (16 * Real.exp 1)) := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp
  have hrB : B * r ≤ ε₁ := by
    calc _ ≤ B * (ε₁ / B) := by gcongr; exact min_le_right _ _
      _ = ε₁ := by field_simp
  have hr2 : r ≤ 1 := by
    have := Real.add_one_le_exp 1
    nlinarith
  set θ : ℝ := r ^ 2 / 2 ^ (2 * D + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    exact (pow_le_one₀ hr0.le hr2).trans (one_le_pow₀ (by norm_num))
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (4 * q) by positivity)
    (by norm_num : (9 / 10 : ℝ) < 1)
  obtain ⟨s₀, hs₀, hclose⟩ := exists_loop_close hc hτ0
    (show 0 < θ ^ 2 ^ (D + 1) * q by positivity)
  refine ⟨s₀, hs₀, max L₁ (Fintype.card G), fun s hs hss L _ hL h4 W hW c₁ c₂ hc₁ hc₂ hc₁₂ hW₁ hW₂
    col hcol x y ↦ ?_⟩
  obtain ⟨hA, hC, h1⟩ := hclose s hs hss
  have hK := isLinkKernel_loop hc hneg hs
  have hKM : ∀ a b, loop c s a b ≤ q := loop_le hc hneg hs
  have hk0 : 0 < (1 - τ) * q := mul_pos (by linarith) hq0
  have hML : q ≤ 2 ^ L := by
    have h2 : Fintype.card G ≤ 2 ^ L :=
      ((le_max_right _ _).trans hL).trans Nat.lt_two_pow_self.le
    rw [hq]
    exact_mod_cast h2
  have hqD : q ^ D = q * q ^ (D - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hrineq : c₂ * (2 ^ (D + 1) * θ * q ^ (D - 1)) ≤
      r ^ 2 * (c₁ * ((Fintype.card G : ℝ)⁻¹ * ((1 - τ) * q) ^ D)) := by
    have h2 : (1 / 2 : ℝ) ^ D ≤ (1 - τ) ^ D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) D
    have h3 : (Fintype.card G : ℝ)⁻¹ * ((1 - τ) * q) ^ D = (1 - τ) ^ D * q ^ (D - 1) := by
      rw [mul_pow, hqD, ← hq]
      field_simp
    have h5 : (2 : ℝ) ^ (D + 1) * θ = r ^ 2 * (1 / 2) ^ D * (1 / 2) := by
      have h6 : (2 : ℝ) ^ (2 * D + 2) = 2 ^ (D + 1) * (2 ^ D * 2) := by ring
      rw [hθ, h6, one_div, inv_pow]
      field_simp
    rw [h3, h5]
    have h6 : 0 ≤ r ^ 2 * (1 / 2) ^ D * q ^ (D - 1) := by positivity
    calc _ = c₂ * (1 / 2) * (r ^ 2 * (1 / 2) ^ D * q ^ (D - 1)) := by ring
      _ ≤ c₁ * (r ^ 2 * (1 / 2) ^ D * q ^ (D - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) h6
      _ = r ^ 2 * c₁ * q ^ (D - 1) * (1 / 2) ^ D := by ring
      _ ≤ r ^ 2 * c₁ * q ^ (D - 1) * (1 - τ) ^ D :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  -- no walls
  have hmix : ∀ (a : G) (x y : Fin D → ZMod L), 0 < ∑ g, W g ∧
      ∑ g, W g * (if g x ∈ conjClass a ↔ g y ∈ conjClass a then 0 else 1) ≤
        ε₁ * ∑ g, W g := fun a x y ↦ by
    obtain ⟨h2, h3⟩ := hW.sum_mixed_le hK hc₁ hc₂ hW₁ hW₂ h4 hD hcol hq1 hKM hθ0.le hθ1
      (A := conjClass a) (hA a) hk0 h1 hML hr0.le hr1 hrineq x y
    exact ⟨h2, h3.trans (mul_le_mul_of_nonneg_right hrB h2.le)⟩
  have hZ := (hmix 1 x y).1
  have hW0 : ∀ g, 0 ≤ W g := hW.nonneg
  -- the noncentral classes
  have hmem : ∀ a ∉ Subgroup.center G, ∑ g, W g * (if g x ∈ conjClass a then 1 else 0) ≤
      (m * ε₁ + ε / (4 * q)) * ∑ g, W g := fun a ha ↦ by
    set n : ℝ := (#(conjClass a) : ℝ) with hn
    have hn2 : 2 ≤ n := by
      rw [hn]
      exact_mod_cast two_le_card_conjClass ha
    have hnq : n ≤ q := Nat.cast_le.2 (card_le_univ (conjClass a))
    have hn0 : 0 < n := by linarith
    have hk₀ : 1 ≤ (1 + τ) * (q / n) := by
      have h2 : 1 ≤ q / n := (one_le_div hn0).2 hnq
      nlinarith
    have hfew : c₂ * (9 / 8 * ((1 + τ) * (q / n)) ^ D *
        (#(conjClass a) + 1 / (8 * q) * Fintype.card G)) ≤
          9 / 10 * (c₁ * ((1 - τ) * q) ^ D) := by
      have h2 : (#(conjClass a) : ℝ) + 1 / (8 * q) * Fintype.card G ≤ 9 / 8 * n := by
        have h3 : 1 / (8 * q) * (Fintype.card G : ℝ) = 1 / 8 := by rw [← hq]; field_simp
        rw [h3, ← hn]
        linarith
      have h3 : (q / n) ^ D * n ≤ q ^ D / 2 := by
        have h5 : n ^ D = n * n ^ (D - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h6 : 2 ≤ n ^ (D - 1) := hn2.trans (le_self_pow₀ (by linarith) (by omega))
        rw [div_pow, h5, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ q ^ D * n)]
      have h5 : 0 ≤ 9 / 8 * ((1 + τ) * (q / n)) ^ D :=
        mul_nonneg (by norm_num) (pow_nonneg (by linarith) D)
      calc _ ≤ 9 / 8 * c₁ * (9 / 8 * ((1 + τ) * (q / n)) ^ D * (9 / 8 * n)) :=
            mul_le_mul hc₁₂ (mul_le_mul_of_nonneg_left h2 h5)
              (mul_nonneg h5 (by positivity)) (by positivity)
        _ = (9 / 8) ^ 3 * c₁ * (1 + τ) ^ D * ((q / n) ^ D * n) := by rw [mul_pow]; ring
        _ ≤ (9 / 8) ^ 3 * c₁ * (9 / 8 * (1 - τ) ^ D) * (q ^ D / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ (by positivity)) h3 (by positivity)
              (mul_nonneg (by positivity)
                (mul_nonneg (by norm_num) (pow_nonneg (by linarith) D)))
        _ = ((9 / 8) ^ 4 / 2) * (c₁ * ((1 - τ) * q) ^ D) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg hc₁.le (pow_nonneg hk0.le D))
    have h2 := hK.sum_mem_le hc₁ hc₂ hW₁ hW₂ (C := conjClass a) hk₀ hq1 hKM (hC a)
      (by norm_num : (1 : ℝ) ≤ 9 / 8) (by positivity : 0 < 1 / (8 * q)) hm.le
      (by norm_num : (0 : ℝ) ≤ 9 / 10) hk0 h1 hfew x fun y ↦ (hmix a x y).2
    refine h2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hZ.le)
    have h5 : L₁ ≤ L ^ D := ((le_max_left _ _).trans hL).trans (Nat.le_self_pow (by omega) L)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h5).trans hL₁.le
  refine ⟨hZ, ?_⟩
  -- the union bound
  have hpt : ∀ g : (Fin D → ZMod L) → G,
      W g * (if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1) ≤
        ∑ a : G, (W g * (if g x ∈ conjClass a ↔ g y ∈ conjClass a then 0 else 1) +
          if a ∈ Subgroup.center G then 0 else W g * (if g x ∈ conjClass a then 1 else 0)) :=
    fun g ↦ by
      have h0 : ∀ a : G, 0 ≤ W g * (if g x ∈ conjClass a ↔ g y ∈ conjClass a then 0 else 1) +
          if a ∈ Subgroup.center G then 0 else W g * (if g x ∈ conjClass a then 1 else 0) :=
        fun a ↦ add_nonneg (mul_nonneg (hW0 g) (by split_ifs <;> simp)) (by
          split_ifs
          exacts [le_rfl, by simpa using hW0 g, by simp])
      split_ifs with h
      · rw [mul_zero]
        exact sum_nonneg fun a _ ↦ h0 a
      · refine le_trans ?_ (single_le_sum (fun a _ ↦ h0 a) (mem_univ (g x)))
        by_cases hx : g x ∈ Subgroup.center G
        · have h2 : g y ∉ conjClass (g x) := fun hy ↦ by
            obtain ⟨u, hu⟩ := mem_conjClass.1 hy
            refine h ⟨?_, hx⟩
            rw [← hu, Subgroup.mem_center_iff.1 hx u]
            group
          simp [self_mem_conjClass, h2, hx]
        · simp only [hx, self_mem_conjClass, ite_true, ite_false]
          have h2 : 0 ≤ W g * (if (True ↔ g y ∈ conjClass (g x)) then (0 : ℝ) else 1) :=
            mul_nonneg (hW0 g) (by split_ifs <;> simp)
          linarith
  refine (sum_le_sum fun g _ ↦ hpt g).trans ?_
  rw [sum_comm]
  have h2 : ∀ a : G, ∑ g, (W g * (if g x ∈ conjClass a ↔ g y ∈ conjClass a then 0 else 1) +
      if a ∈ Subgroup.center G then 0 else W g * (if g x ∈ conjClass a then 1 else 0)) ≤
        (ε / q) * ∑ g, W g := fun a ↦ by
    rw [sum_add_distrib]
    have h3 : ∑ g, (if a ∈ Subgroup.center G then 0 else
        W g * (if g x ∈ conjClass a then (1 : ℝ) else 0)) ≤
          (m * ε₁ + ε / (4 * q)) * ∑ g, W g := by
      split_ifs with ha
      · rw [sum_const_zero]
        positivity
      · exact hmem a ha
    refine (add_le_add (hmix a x y).2 h3).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    have h5 : ε₁ + m * ε₁ = ε / (4 * q) := by
      rw [hε₁]
      field_simp
      ring
    have h6 : ε / q = 4 * (ε / (4 * q)) := by field_simp
    have h7 : 0 < ε / (4 * q) := by positivity
    linarith
  refine (sum_le_sum fun a _ ↦ h2 a).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ← hq]
  field_simp

end ClassHeat

end LGT

end
