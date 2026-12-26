/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.KernelTorusOrder

/-!
# Order of spins with finitely many values on the torus

Let `W` be a reflection positive weight of the configurations `g : (ℤ/L)^D → X`, `X` finite,
`4 ∣ L`, `D ≥ 2`, with `c₁^{L^D} Π K ≤ W ≤ c₂^{L^D} Π K` for a kernel `K`
(`LGT.IsReflectedLaw`, `LGT.IsLinkKernel`).

* **No walls** (`LGT.IsReflectedLaw.sum_mixed_le`): if `K(x, y)` is small for `x ∈ A`, `y ∉ A`, the
  probability of `g_x ∈ A`, `g_y ∉ A` is small, for all vertices `x`, `y` and uniformly in `L`.
  This is `LGT.IsReflectedLaw.law_order` for the symbol "in `A` or not"; there is no third symbol.
* **Phases with too small a weight** (`LGT.IsLinkKernel.sum_mem_le`): if `K ≤ k₀` on `C`, and the
  weight per vertex `|C| k₀^D` is smaller than the one of a single value `p` with `K(p, p) ≥ k`,
  then the probability of `g_x ∈ C` is small for large `L`. The vertices outside `C` are either a
  positive fraction, which is excluded by the first statement, or few, which is excluded by the
  volume.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset Function

noncomputable section

namespace LGT

/-! ### Sums over the configurations -/

section Sum

variable {V X : Type*} [Fintype V] [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X]

instance [Nonempty X] : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set X)) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem uniform_real_singleton (x : X) :
    (ProbabilityTheory.uniformOn (Set.univ : Set X)).real {x} = (Fintype.card X : ℝ)⁻¹ := by
  rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  simp

/-- The mean over the configurations of independent uniform spins. -/
theorem integral_pi_uniform [Nonempty X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [DecidableEq V] (f : (V → X) → F) :
    ∫ g, f g ∂Measure.pi (fun _ : V ↦ ProbabilityTheory.uniformOn (Set.univ : Set X)) =
      ((Fintype.card X : ℝ)⁻¹ ^ Fintype.card V) • ∑ g, f g := by
  rw [integral_fintype (Integrable.of_finite), Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  have h1 := fun v ↦ uniform_real_singleton (g v)
  simp only [measureReal_def] at h1
  simp only [h1, Finset.prod_const, Finset.card_univ]

end Sum

variable {D L : ℕ} [NeZero L] {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  {K κ : X → X → ℝ} {W : ((Fin D → ZMod L) → X) → ℝ}
  (hW : IsReflectedLaw (ProbabilityTheory.uniformOn (Set.univ : Set X)) W)
  (hK : IsLinkKernel (ProbabilityTheory.uniformOn (Set.univ : Set X)) K κ)

/-- The symbol "in `A` or not". -/
def twoSymbol (A : Finset X) (x : X) : Fin 3 := if x ∈ A then 0 else 2

omit [Nonempty X] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem isBadPair_twoSymbol_iff (A : Finset X) (x y : X) :
    IsBadPair (N := 2) (twoSymbol A x) (Fin.rev (twoSymbol A y)) ↔ ¬(x ∈ A ↔ y ∈ A) := by
  unfold twoSymbol
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ite_true, ite_false] <;>
    unfold IsBadPair <;> decide

include hW hK in
/-- **No walls between a set of values and its complement.** Let `K(x, y) ≤ θ^{2^{D+1}} M` for
`x ∈ A`, `y ∉ A`, let `K ≤ M` and `K(p, p) ≥ k`. For all vertices `x`, `y`, the probability that
exactly one of `g_x` and `g_y` is in `A` is at most `(128 e D + 2) r`. -/
theorem IsReflectedLaw.sum_mixed_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hW₁ : ∀ g, c₁ ^ L ^ D * kernelWeight K torusSrc torusDst g ≤ W g)
    (hW₂ : ∀ g, W g ≤ c₂ ^ L ^ D * kernelWeight K torusSrc torusDst g) (hL : 4 ∣ L) (hD : 2 ≤ D)
    {c : (Fin D → ZMod L) → Bool} (hc : ∀ x i, c (x + Pi.single i 1) = !c x) {M θ k r : ℝ}
    (hM : 1 ≤ M) (hKM : ∀ x y, K x y ≤ M) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {A : Finset X}
    (hbad : ∀ x ∈ A, ∀ y ∉ A, K x y ≤ θ ^ 2 ^ (D + 1) * M) {p : X} (hk0 : 0 < k)
    (hk : k ≤ K p p) (hML : M ≤ 2 ^ L) (hr0 : 0 ≤ r) (hr1 : 16 * Real.exp 1 * r ≤ 1)
    (hr : c₂ * (2 ^ (D + 1) * θ * M ^ (D - 1)) ≤
      r ^ 2 * (c₁ * ((Fintype.card X : ℝ)⁻¹ * k ^ D))) (x y : Fin D → ZMod L) :
    0 < ∑ g, W g ∧
    ∑ g, W g * (if g x ∈ A ↔ g y ∈ A then 0 else 1) ≤
      (128 * Real.exp 1 * D + 2) * r * ∑ g, W g := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨h1, h2⟩ := hW.law_order hK (σ := twoSymbol A) .of_discrete c hc₁ hc₂ hW₁ hW₂ hL hD hc hM
    hKM hθ0 hθ1 (fun a b hab ↦ by
      rw [isBadPair_twoSymbol_iff] at hab
      by_cases ha : a ∈ A
      · exact hbad a ha b fun hb ↦ hab ⟨fun _ ↦ hb, fun _ ↦ ha⟩
      · rw [hK.symm]
        exact hbad b (by_contra fun hb ↦ hab ⟨fun h ↦ (ha h).elim, fun h ↦ (hb h).elim⟩) a ha)
    (S := {p}) (measurableSet_singleton p) hX (uniform_real_singleton p).ge hk0
    (fun a ha b hb ↦ by rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]; exact hk)
    hML hr0 hr1 hr x y
  have hc0 : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ ^ Fintype.card (Fin D → ZMod L) := by positivity
  rw [integral_pi_uniform, smul_eq_mul] at h1
  have hZ : 0 < ∑ g, W g := (mul_pos_iff_of_pos_left hc0).1 h1
  refine ⟨hZ, ?_⟩
  rw [integral_pi_uniform, integral_pi_uniform, smul_eq_mul, smul_eq_mul, mul_inv,
    mul_mul_mul_comm, inv_mul_cancel₀ hc0.ne', one_mul, inv_mul_eq_div, le_div_iff₀ hZ] at h2
  have h3 : ∀ g : (Fin D → ZMod L) → X, W g * ((1 - ((twoSymbol A (g x) : ℕ) : ℝ)) *
      (1 - ((twoSymbol A (g y) : ℕ) : ℝ))) =
        W g - 2 * (W g * (if g x ∈ A ↔ g y ∈ A then 0 else 1)) := fun g ↦ by
    unfold twoSymbol
    by_cases hx : g x ∈ A <;> by_cases hy : g y ∈ A <;>
      simp only [hx, hy, ite_true, ite_false] <;> norm_num <;> ring
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  linarith

omit hW hK in
/-- The links with an end in a set of vertices. -/
theorem card_links_meeting_le (T : Finset (Fin D → ZMod L)) :
    #{e : (Fin D → ZMod L) × Fin D | torusSrc e ∈ T ∨ torusDst e ∈ T} ≤ 2 * D * #T := by
  classical
  have h1 : (univ.filter fun e : (Fin D → ZMod L) × Fin D ↦ torusSrc e ∈ T ∨ torusDst e ∈ T) ⊆
      (T ×ˢ univ) ∪ (T ×ˢ univ).image fun e ↦ (e.1 - Pi.single e.2 1, e.2) := fun e he ↦ by
    simp only [mem_filter, mem_univ, true_and] at he
    rcases he with h | h
    · exact mem_union_left _ (mem_product.2 ⟨h, mem_univ _⟩)
    · refine mem_union_right _ (mem_image.2 ⟨(torusDst e, e.2), mem_product.2 ⟨h, mem_univ _⟩, ?_⟩)
      simp [torusDst]
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h2 : #(T ×ˢ (univ : Finset (Fin D))) = #T * D := by simp [card_product]
  have h3 := card_image_le (s := T ×ˢ (univ : Finset (Fin D)))
    (f := fun e ↦ ((e.1 - Pi.single e.2 1 : Fin D → ZMod L), e.2))
  rw [h2] at h3
  rw [h2]
  nlinarith

omit [Nonempty X] [MeasurableSingletonClass X] in
include hK in
/-- **The weight of the configurations with few values outside `C`.** -/
theorem IsLinkKernel.sum_few_le {C : Finset X} {k₀ M ρ y : ℝ} (hk₀ : 1 ≤ k₀) (hM : 1 ≤ M)
    (hKM : ∀ a b, K a b ≤ M) (hKC : ∀ a ∈ C, ∀ b ∈ C, K a b ≤ k₀) (hρ : 1 ≤ ρ) (hy : 0 < y)
    {m : ℕ} (hm : M ^ (2 * D) / y ≤ ρ ^ m) :
    ∑ g : (Fin D → ZMod L) → X, (if m * #{v | g v ∉ C} ≤ L ^ D then
        kernelWeight K torusSrc torusDst g else 0) ≤
      (ρ * k₀ ^ D * (#C + y * Fintype.card X)) ^ L ^ D := by
  classical
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have h1 : ∀ g : (Fin D → ZMod L) → X, (if m * #{v | g v ∉ C} ≤ L ^ D then
      kernelWeight K torusSrc torusDst g else 0) ≤
        (ρ * k₀ ^ D) ^ L ^ D * ∏ v, (if g v ∈ C then 1 else y) := fun g ↦ by
    have hprod : 0 ≤ ∏ v, (if g v ∈ C then 1 else y) :=
      prod_nonneg fun v _ ↦ by split_ifs <;> linarith
    split_ifs with h
    swap
    · positivity
    set T := (univ.filter fun v ↦ g v ∉ C) with hT
    set Q := (univ.filter fun e : (Fin D → ZMod L) × Fin D ↦ torusSrc e ∈ T ∨ torusDst e ∈ T)
      with hQ
    have h2 : kernelWeight K torusSrc torusDst g ≤ ∏ e, k₀ * (if e ∈ Q then M else 1) := by
      refine prod_le_prod₀ (fun e _ ↦ hK.nonneg _ _) fun e _ ↦ ?_
      split_ifs with he
      · exact (hKM _ _).trans (le_mul_of_one_le_left (by linarith) hk₀)
      · rw [mul_one]
        simp only [hQ, hT, mem_filter, mem_univ, true_and, not_or, not_not] at he
        exact hKC _ he.1 _ he.2
    have h3 : ∏ e : (Fin D → ZMod L) × Fin D, k₀ * (if e ∈ Q then M else 1) =
        (k₀ ^ D) ^ L ^ D * M ^ #Q := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, hcard, Fintype.card_fin,
        prod_ite_mem, univ_inter, prod_const, ← pow_mul, mul_comm D]
    have h4 : ∏ v, (if g v ∈ C then 1 else y) = y ^ #T := by
      rw [← prod_filter_mul_prod_filter_not univ fun v ↦ g v ∈ C]
      rw [prod_congr rfl fun v hv ↦ ite_eq_left (mem_filter.1 hv).2, prod_const_one, one_mul,
        prod_congr rfl fun v hv ↦ ite_eq_right (mem_filter.1 hv).2, prod_const]
    have h5 : M ^ #Q ≤ ρ ^ L ^ D * y ^ #T := by
      calc M ^ #Q ≤ M ^ (2 * D * #T) := pow_le_pow_right₀ hM (card_links_meeting_le T)
        _ = (M ^ (2 * D) / y) ^ #T * y ^ #T := by
            rw [← mul_pow, div_mul_cancel₀ _ hy.ne', pow_mul]
        _ ≤ (ρ ^ m) ^ #T * y ^ #T := by gcongr
        _ = ρ ^ (m * #T) * y ^ #T := by rw [pow_mul]
        _ ≤ ρ ^ L ^ D * y ^ #T := by gcongr
    rw [h4]
    calc _ ≤ _ := h2.trans h3.le
      _ ≤ (k₀ ^ D) ^ L ^ D * (ρ ^ L ^ D * y ^ #T) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  refine (Finset.sum_le_sum fun g _ ↦ h1 g).trans ?_
  rw [← Finset.mul_sum, mul_pow (ρ * k₀ ^ D)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∑ g : (Fin D → ZMod L) → X, ∏ v, (if g v ∈ C then (1 : ℝ) else y) =
      ∏ _v : Fin D → ZMod L, ∑ a : X, (if a ∈ C then (1 : ℝ) else y) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2, prod_const, card_univ, hcard]
  refine pow_le_pow_left₀ (sum_nonneg fun a _ ↦ by split_ifs <;> linarith) ?_ _
  calc ∑ a : X, (if a ∈ C then (1 : ℝ) else y) ≤ ∑ a : X, ((if a ∈ C then (1 : ℝ) else 0) + y) :=
        sum_le_sum fun a _ ↦ by split_ifs <;> linarith
    _ = _ := by simp [sum_add_distrib, mul_comm]

include hK in
/-- **A phase with too small a weight has a small probability.** Let the probability that exactly
one of `g_x` and `g_y` is in `C` be at most `ε`, for all `y`. Let `K ≤ k₀` on `C` and
`K(p, p) ≥ k`, and let `c₂ ρ k₀^D (|C| + y |X|) ≤ ν c₁ k^D`. Then `g_x ∈ C` has a probability of at
most `m ε + ν^{L^D}`. -/
theorem IsLinkKernel.sum_mem_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hW₁ : ∀ g, c₁ ^ L ^ D * kernelWeight K torusSrc torusDst g ≤ W g)
    (hW₂ : ∀ g, W g ≤ c₂ ^ L ^ D * kernelWeight K torusSrc torusDst g)
    {C : Finset X} {k k₀ M ρ y ν ε : ℝ} (hk₀ : 1 ≤ k₀) (hM : 1 ≤ M)
    (hKM : ∀ a b, K a b ≤ M) (hKC : ∀ a ∈ C, ∀ b ∈ C, K a b ≤ k₀) (hρ : 1 ≤ ρ) (hy : 0 < y)
    {m : ℕ} (hm : M ^ (2 * D) / y ≤ ρ ^ m) (hν : 0 ≤ ν) {p : X} (hk0 : 0 < k) (hk : k ≤ K p p)
    (hfew : c₂ * (ρ * k₀ ^ D * (#C + y * Fintype.card X)) ≤ ν * (c₁ * k ^ D))
    (x : Fin D → ZMod L)
    (hmix : ∀ y, ∑ g, W g * (if g x ∈ C ↔ g y ∈ C then 0 else 1) ≤ ε * ∑ g, W g) :
    ∑ g, W g * (if g x ∈ C then 1 else 0) ≤ (m * ε + ν ^ L ^ D) * ∑ g, W g := by
  classical
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have hV : (0 : ℝ) < (L ^ D : ℕ) := by
    have := NeZero.pos L
    positivity
  have hW0 : ∀ g, 0 ≤ W g := fun g ↦
    le_trans (mul_nonneg (by positivity) (hK.kernelWeight_nonneg _ _ g)) (hW₁ g)
  -- the partition function
  have hZ : (c₁ * k ^ D) ^ L ^ D ≤ ∑ g, W g := by
    refine le_trans ?_ (single_le_sum (fun g _ ↦ hW0 g) (mem_univ fun _ ↦ p))
    refine le_trans ?_ (hW₁ fun _ ↦ p)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [kernelWeight, prod_const, card_univ, Fintype.card_prod, hcard, Fintype.card_fin, ← pow_mul,
      mul_comm D]
    exact pow_le_pow_left₀ hk0.le hk _
  -- the two cases
  have h1 : ∀ g, W g * (if g x ∈ C then 1 else 0) ≤
      (m / (L ^ D : ℕ) : ℝ) * ∑ y, W g * (if g x ∈ C ↔ g y ∈ C then 0 else 1) +
        c₂ ^ L ^ D * (if m * #{v | g v ∉ C} ≤ L ^ D then
          kernelWeight K torusSrc torusDst g else 0) := fun g ↦ by
    have h2 : 0 ≤ (m / (L ^ D : ℕ) : ℝ) *
        ∑ y, W g * (if g x ∈ C ↔ g y ∈ C then 0 else 1) :=
      mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ mul_nonneg (hW0 g) (by split_ifs <;> simp))
    have hkw := hK.kernelWeight_nonneg (V := Fin D → ZMod L) torusSrc torusDst g
    by_cases hx : g x ∈ C
    swap
    · rw [ite_eq_right hx, mul_zero]
      split_ifs <;> positivity
    rw [ite_eq_left hx, mul_one]
    split_ifs with h
    · linarith [hW₂ g]
    · have h3 : ∑ y, W g * (if g x ∈ C ↔ g y ∈ C then (0 : ℝ) else 1) =
          W g * #{v | g v ∉ C} := by
        rw [← mul_sum]
        congr 1
        simp only [hx, true_iff]
        rw [card_filter]
        push_cast
        exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp_all
      have h4 : ((L ^ D : ℕ) : ℝ) ≤ m * #{v | g v ∉ C} := by exact_mod_cast (not_le.1 h).le
      rw [h3, mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ hV]
      nlinarith [hW0 g]
  refine (sum_le_sum fun g _ ↦ h1 g).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, add_mul]
  refine add_le_add ?_ ?_
  · have h2 : ∑ y, ∑ g, W g * (if g x ∈ C ↔ g y ∈ C then (0 : ℝ) else 1) ≤
        (L ^ D : ℕ) * (ε * ∑ g, W g) := by
      refine (sum_le_sum fun y _ ↦ hmix y).trans (le_of_eq ?_)
      rw [sum_const, card_univ, hcard, nsmul_eq_mul]
    calc _ ≤ (m / (L ^ D : ℕ) : ℝ) * ((L ^ D : ℕ) * (ε * ∑ g, W g)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  · calc _ ≤ c₂ ^ L ^ D * (ρ * k₀ ^ D * (#C + y * Fintype.card X)) ^ L ^ D :=
          mul_le_mul_of_nonneg_left (hK.sum_few_le hk₀ hM hKM hKC hρ hy hm) (by positivity)
      _ = (c₂ * (ρ * k₀ ^ D * (#C + y * Fintype.card X))) ^ L ^ D := (mul_pow _ _ _).symm
      _ ≤ (ν * (c₁ * k ^ D)) ^ L ^ D := pow_le_pow_left₀ (by positivity) hfew _
      _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hZ (by positivity)

end LGT

end
