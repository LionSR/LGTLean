/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SmallClusters

/-!
# Two charges cost a bounded energy where the clusters decay

The quantum Potts model with spins in a finite abelian group on the torus `(ℤ/M)²`, with twists `c`
of the bonds in space whose flux (`LGT.SpaceTime.squareFlux`) is trivial at all squares but `x` and
`y`.

* `LGT.SpaceTime.HasDecay.exists_charge_bound`: **if the random clusters decay
  (`LGT.SpaceTime.HasDecay`), the largest eigenvalue with the twists is at least the largest one
  without them minus a constant `C`**, for all `M` from some size on, all `x`, `y` and `c`.

*Proof.* `LGT.SpaceTime.exp_neg_le_mean_fitsTwist` with `ℓ p` the smallest of `|p - x| - 1`,
`|p - y| - 1` and `M/8`. The costs of the conditions are of the order of `e^{-c |p - x|}`,
`e^{-c |p - y|}` or `e^{-c M/8}`, and their sum over the sites `p` is bounded.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {M : ℕ} [NeZero M]

/-! ### Sums of exponentials over the torus -/

theorem sum_pow_natAbs_le {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    ∑ a : ZMod M, y ^ a.valMinAbs.natAbs ≤ 2 / (1 - y) := by
  have h1 : ∑ a : ZMod M, y ^ a.valMinAbs.natAbs =
      ∑ x ∈ univ.image fun a : ZMod M ↦ (a.valMinAbs.natAbs, decide (0 ≤ a.valMinAbs)),
        y ^ x.1 := by
    rw [sum_image]
    intro a _ b _ h
    have h2 : a.valMinAbs.natAbs = b.valMinAbs.natAbs := congrArg Prod.fst h
    have h3 : (0 ≤ a.valMinAbs) ↔ 0 ≤ b.valMinAbs := by
      simpa using congrArg Prod.snd h
    refine ZMod.injective_valMinAbs ?_
    omega
  have h2 : (univ.image fun a : ZMod M ↦ (a.valMinAbs.natAbs, decide (0 ≤ a.valMinAbs))) ⊆
      range (M + 1) ×ˢ univ := fun x hx ↦ by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    have := ZMod.natAbs_valMinAbs_le a
    exact mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_univ _⟩
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun x _ _ ↦ pow_nonneg hy _).trans ?_
  rw [sum_product]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, ← mul_sum]
  have h3 : ∑ i ∈ range (M + 1), y ^ i ≤ 1 / (1 - y) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg hy (M + 1)]
  calc _ ≤ (2 : ℕ) * (1 / (1 - y)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by push_cast; ring

/-- The sum over the sites of an exponential of the distance. -/
theorem sum_exp_siteDist_le {c : ℝ} (hc : 0 < c) (x : Fin 2 → ZMod M) :
    ∑ p, Real.exp (-(c * siteDist p x)) ≤ (2 / (1 - Real.exp (-(c / 2)))) ^ 2 := by
  set y := Real.exp (-(c / 2)) with hy
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : ∀ p, Real.exp (-(c * siteDist p x)) ≤ ∏ i, y ^ (p i - x i).valMinAbs.natAbs :=
      fun p ↦ by
    rw [Fin.prod_univ_two, hy, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : ∀ i, (((p i - x i).valMinAbs.natAbs : ℕ) : ℝ) ≤ siteDist p x := fun i ↦
      Nat.cast_le.2 (le_sup (f := fun i ↦ (p i - x i).valMinAbs.natAbs) (mem_univ i))
    nlinarith [h2 0, h2 1]
  refine (sum_le_sum fun p _ ↦ h1 p).trans ?_
  have h2 := (prod_univ_sum (fun _ : Fin 2 ↦ (univ : Finset (ZMod M)))
    fun i a ↦ y ^ (a - x i).valMinAbs.natAbs).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2, Fin.prod_univ_two, sq]
  have h3 : ∀ i, ∑ a : ZMod M, y ^ (a - x i).valMinAbs.natAbs ≤ 2 / (1 - y) := fun i ↦ by
    refine le_trans (le_of_eq ?_) (sum_pow_natAbs_le (M := M) hy0 hy1)
    exact Fintype.sum_equiv (Equiv.subRight (x i)) _ _ fun _ ↦ rfl
  exact mul_le_mul (h3 0) (h3 1) (sum_nonneg fun a _ ↦ pow_nonneg hy0 _)
    (div_nonneg two_pos.le (by linarith))

/-! ### The charges -/

theorem siteDist_comm {d : ℕ} (p q : Fin d → ZMod M) : siteDist p q = siteDist q p := by
  simp only [siteDist, natAbs_valMinAbs_sub_comm (p _) (q _)]

variable {K : Type*} [CommGroup K]

/-- Twists are flat where the flux is trivial. -/
theorem flatAt_of_squareFlux {c : (Fin 2 → ZMod M) × Fin 2 → K} {p : Fin 2 → ZMod M}
    (h : squareFlux c p = 1) : FlatAt c p := fun i j ↦ by
  have h1 := div_eq_one.1 h
  fin_cases i <;> fin_cases j
  exacts [rfl, h1, h1.symm, rfl]

variable [Fintype K] [DecidableEq K]

/-- **Two charges cost a bounded energy where the clusters decay.** See the module docstring. -/
theorem HasDecay.exists_charge_bound {α β c₀ : ℝ} (H : HasDecay K 2 α β c₀) (hc : 0 < c₀)
    (hα : 0 < α) (hβ : 0 < β) : ∃ (C : ℝ) (L₀ : ℕ), ∀ (M : ℕ) [NeZero M], L₀ ≤ M →
      ∀ (c : (Fin 2 → ZMod M) × Fin 2 → K) (x y : Fin 2 → ZMod M),
        (∀ p, p ≠ x → p ≠ y → squareFlux c p = 1) → ∀ i, ∃ j,
          (isHermitian_pottsMatrix (M := M) (1 : Fin 2 → K) α β).eigenvalues i - C ≤
            (isHermitian_linkMatrix c α β).eigenvalues j := by
  classical
  -- far from the charges the costs are small
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      Real.exp β * Real.exp (-(c₀ * (n - 1 : ℕ))) ≤ 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp β * Real.exp (-(c₀ * (n : ℝ)))) atTop
        (nhds (Real.exp β * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul _
    rw [mul_zero] at h1
    obtain ⟨n₀, h⟩ := eventually_atTop.1
      (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨n₀, fun n hn ↦ h (n - 1) (by omega)⟩
  set S : ℝ := (2 / (1 - Real.exp (-(c₀ / 2)))) ^ 2 with hS
  set A : ℝ := 2 * Real.exp β * Real.exp (2 * c₀) + 4 * α * Real.exp (c₀ * (n₀ + 1)) with hA
  have hA0 : 0 < A := by positivity
  set A' : ℝ := 2 * Real.exp β * Real.exp (2 * c₀) with hA'
  have hA'0 : 0 < A' := by positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    (eventually_mul_pow_le (b := 0) (b' := c₀ / 8) (by positivity) A' 2)
  refine ⟨A * S + A * S + 1, max L₁ (8 * n₀ + 24), fun M _ hM c x y hxy i ↦ ?_⟩
  have hM1 : L₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : 8 * n₀ + 24 ≤ M := (le_max_right _ _).trans hM
  -- the radii and the costs
  let ℓ : (Fin 2 → ZMod M) → ℕ := fun p ↦ min (min (siteDist p x) (siteDist p y) - 1) (M / 8)
  let w : (Fin 2 → ZMod M) → ℝ := fun p ↦ A * Real.exp (-(c₀ * siteDist p x)) +
    A * Real.exp (-(c₀ * siteDist p y)) + A' * Real.exp (-(c₀ / 8 * M))
  have hW : ∑ p, w p ≤ A * S + A * S + 1 := by
    simp only [w, sum_add_distrib, ← mul_sum]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sum_exp_siteDist_le hc x) hA0.le)
      (mul_le_mul_of_nonneg_left (sum_exp_siteDist_le hc y) hA0.le)) ?_
    have h1 := hL₁ M hM1
    rw [zero_mul, neg_zero, Real.exp_zero] at h1
    rw [sum_const, card_univ, card_space, nsmul_eq_mul]
    push_cast
    linarith
  have hexp : ∀ a b : ℝ, 0 ≤ A * Real.exp a ∧ 0 ≤ A' * Real.exp b := fun a b ↦
    ⟨by positivity, by positivity⟩
  have hAA : A' ≤ A := by
    rw [hA]
    exact le_add_of_nonneg_right (by positivity)
  -- near the charges
  have hnear : ∀ p, ℓ p ≤ n₀ → 2 * α * (2 : ℕ) ≤ w p := fun p hp ↦ by
    have h1 : siteDist p x ≤ n₀ + 1 ∨ siteDist p y ≤ n₀ + 1 := by
      simp only [ℓ] at hp
      omega
    have key : ∀ z, siteDist p z ≤ n₀ + 1 →
        2 * α * (2 : ℕ) ≤ A * Real.exp (-(c₀ * siteDist p z)) := fun z hz ↦ by
      have h2 : (siteDist p z : ℝ) ≤ n₀ + 1 := by exact_mod_cast hz
      have h3 : 4 * α * Real.exp (c₀ * (n₀ + 1)) ≤ A := by
        rw [hA]
        exact le_add_of_nonneg_left hA'0.le
      have h4 : Real.exp (-(c₀ * (n₀ + 1))) ≤ Real.exp (-(c₀ * siteDist p z)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 hc.le))
      calc 2 * α * (2 : ℕ) = 4 * α * Real.exp (c₀ * (n₀ + 1)) * Real.exp (-(c₀ * (n₀ + 1))) := by
            rw [mul_assoc (4 * α), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
            push_cast
            ring
        _ ≤ _ := mul_le_mul h3 h4 (Real.exp_pos _).le hA0.le
    obtain ⟨h5, h5'⟩ := hexp (-(c₀ * siteDist p x)) (-(c₀ / 8 * M))
    obtain ⟨h6, -⟩ := hexp (-(c₀ * siteDist p y)) (-(c₀ / 8 * M))
    simp only [w]
    rcases h1 with h1 | h1
    · exact (key x h1).trans ((le_add_of_nonneg_right h6).trans (le_add_of_nonneg_right h5'))
    · exact (key y h1).trans ((le_add_of_nonneg_left h5).trans (le_add_of_nonneg_right h5'))
  -- far from the charges
  have hfarw : ∀ p, n₀ < ℓ p → 2 * (Real.exp β * Real.exp (-(c₀ * (ℓ p - 1 : ℕ)))) ≤ w p :=
    fun p hp ↦ by
      have key : ∀ a : ℝ, a ≤ (ℓ p - 1 : ℕ) + 2 →
          2 * (Real.exp β * Real.exp (-(c₀ * (ℓ p - 1 : ℕ)))) ≤ A' * Real.exp (-(c₀ * a)) :=
        fun a ha ↦ by
          rw [hA', mul_assoc, mul_assoc, ← Real.exp_add (2 * c₀)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (Real.exp_pos β).le) two_pos.le
          nlinarith
      obtain ⟨h5, h5'⟩ := hexp (-(c₀ * siteDist p x)) (-(c₀ / 8 * M))
      obtain ⟨h6, -⟩ := hexp (-(c₀ * siteDist p y)) (-(c₀ / 8 * M))
      have hle : ∀ b : ℝ, A' * Real.exp b ≤ A * Real.exp b := fun b ↦
        mul_le_mul_of_nonneg_right hAA (Real.exp_pos b).le
      have h1 : siteDist p x ≤ ℓ p - 1 + 2 ∨ siteDist p y ≤ ℓ p - 1 + 2 ∨
          M ≤ 8 * (ℓ p - 1 + 2) := by
        simp only [ℓ] at hp ⊢
        omega
      simp only [w]
      rcases h1 with h1 | h1 | h1
      · linarith [key _ (by exact_mod_cast h1 : (siteDist p x : ℝ) ≤ (ℓ p - 1 : ℕ) + 2),
          hle (-(c₀ * siteDist p x))]
      · linarith [key _ (by exact_mod_cast h1 : (siteDist p y : ℝ) ≤ (ℓ p - 1 : ℕ) + 2),
          hle (-(c₀ * siteDist p y))]
      · have h2 : (M : ℝ) ≤ 8 * ((ℓ p - 1 : ℕ) + 2) := by exact_mod_cast h1
        have h3 := key (M / 8) (by linarith)
        rw [show c₀ * ((M : ℝ) / 8) = c₀ / 8 * M by ring] at h3
        linarith
  have hℓM : ∀ p, ℓ p ≤ M / 8 := fun p ↦ min_le_right _ _
  refine exists_eigenvalue_ge_of_prob hβ ?_ i
  filter_upwards [eventually_ge_atTop M] with k hk _
  refine (H.and_eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * α))).mono
    fun m hm ↦ ?_
  obtain ⟨hm, hmα⟩ := hm
  have h1 := exp_neg_le_mean_fitsTwist (k := k) (r := m + 1) hα hβ (by push_cast; linarith)
    (c := c) (ℓ := ℓ) (n₀ := n₀) (w := w) (fun p ↦ by have := hℓM p; omega)
    (fun p hp q hq ↦ flatAt_of_squareFlux (hxy q ?_ ?_)) hnear (fun p hp t ↦ ?_) hW
  · push_cast at h1
    exact h1
  · rintro rfl
    simp only [ℓ] at hp hq
    omega
  · rintro rfl
    simp only [ℓ] at hp hq
    omega
  · -- the decay
    have hlarge : IsLarge M (k * (m + 1)) ((m : ℝ) + 1) (2 * (ℓ p - 1) : ℕ) := by
      have h2 := hℓM p
      have h3 : 4 * (ℓ p - 1) + 4 ≤ M := by omega
      have h3' : (4 * (ℓ p - 1 : ℕ) + 4 : ℝ) ≤ M := by exact_mod_cast h3
      have h4 : (M : ℝ) ≤ k := Nat.cast_le.2 hk
      have h5 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      constructor
      · push_cast; linarith
      · push_cast; nlinarith
    have h2 := hm (ℓ p - 1) M (k * (m + 1)) hlarge (p, t)
    have h3 : Real.exp β * radiusProb K ends (dist ((m : ℝ) + 1))
        (odds (Fintype.card K) α β ((m : ℝ) + 1)) (ℓ p - 1) ((p, t) : Vertex 2 M (k * (m + 1))) ≤
          Real.exp β * Real.exp (-(c₀ * (ℓ p - 1 : ℕ))) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos β).le
    push_cast
    refine h3.trans ?_
    set z := Real.exp β * Real.exp (-(c₀ * (ℓ p - 1 : ℕ))) with hz
    have hz0 : 0 < z := by positivity
    have hz1 : z ≤ 1 / 2 := hn₀ (ℓ p) hp
    have h4 : Real.exp (-w p) ≤ Real.exp (-(2 * z)) := Real.exp_le_exp.2 (neg_le_neg (hfarw p hp))
    have h5 : Real.exp (-(2 * z)) ≤ 1 - z := by
      have h6 := Real.add_one_le_exp (2 * z)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ h6
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith

end LGT.SpaceTime

end
