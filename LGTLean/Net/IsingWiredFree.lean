/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingRandomCluster
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Placeholder
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {src dst : E → V} {D D' : Subgroup (V → ℤˣ)} {a : E → ℝ}

/-- The effect of smaller sets of configurations on a mean, `⟨χ⟩_{D'} - ⟨χ⟩_D`. -/
def excess (src dst : E → V) (a : E → ℝ) (D' D : Subgroup (V → ℤˣ)) (χ : (V → ℤˣ) →* ℤˣ) : ℝ :=
  clusterMean src dst a D' χ - clusterMean src dst a D χ

/-- The mean of a function of the subgroups of compatible configurations. -/
def groupMean (src dst : E → V) (a : E → ℝ) (D : Subgroup (V → ℤˣ))
    (F : Subgroup (V → ℤˣ) → ℝ) (e : E) : ℝ :=
  (∑ ω, F (comp (equalEnds src dst) D (ω.erase e)) *
    RandomCluster.weight (equalEnds src dst) a D ω) /
      ∑ ω, RandomCluster.weight (equalEnds src dst) a D ω

/-- Functions that increase when the subgroup gets smaller have a larger mean for `D' ≤ D`. -/
theorem groupMean_mono (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) {F : Subgroup (V → ℤˣ) → ℝ}
    (hF : ∀ H H', H' ≤ H → F H ≤ F H') {r : ℝ} (hr : ∀ H, 0 ≤ F H + r) (e : E) :
    groupMean src dst a D F e ≤ groupMean src dst a D' F e := by
  set K := equalEnds src dst with hK
  have hZ := RandomCluster.sum_weight_pos (K := K) ha D
  have hZ' := RandomCluster.sum_weight_pos (K := K) ha D'
  have hm : ∀ {ω ω' : Finset E}, ω ⊆ ω' → ω.erase e ⊆ ω'.erase e := fun h ↦ erase_subset_erase e h
  have h1 := sum_mul_weight_mul_le (K := K) ha hD
    (f := fun ω ↦ F (comp K D (ω.erase e)) + r) (fun ω ↦ hr _)
    fun ω ω' h ↦ by simpa using hF _ _ (comp_mono (K := K) (le_refl D) (hm h))
  have h2 : ∑ ω, F (comp K D (ω.erase e)) * RandomCluster.weight K a D' ω ≤
      ∑ ω, F (comp K D' (ω.erase e)) * RandomCluster.weight K a D' ω := sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_right (hF _ _ (comp_mono hD subset_rfl)) (RandomCluster.weight_nonneg ha D' ω)
  simp only [add_mul, sum_add_distrib, ← mul_sum] at h1
  rw [groupMean, groupMean, div_le_div_iff₀ hZ hZ']
  have h3 := mul_le_mul_of_nonneg_right h2 hZ.le
  nlinarith

/-! ### One link -/

section Link

variable (src dst) (a) (e : E)

/-- The part of the configurations with equal spins at the ends of `e`. -/
def ratio (H : Subgroup (V → ℤˣ)) : ℝ := (1 + trivOn (bondHom src dst e) H) / 2

/-- The conditional mean of `trivOn χ` given the links other than `e`. -/
def condMean (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : ℝ :=
  (trivOn χ H + a e * ratio src dst e H * trivOn χ (H ⊓ equalEnds src dst e)) /
    (1 + a e * ratio src dst e H)

variable {src dst a}

theorem equalEnds_eq_ker : equalEnds src dst e = (bondHom src dst e).ker := by
  ext σ
  rw [mem_equalEnds, MonoidHom.mem_ker]
  change _ ↔ σ (src e) * σ (dst e) = 1
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]

theorem ratio_pos (H : Subgroup (V → ℤˣ)) : 0 < ratio src dst e H := by
  have := trivOn_nonneg (bondHom src dst e) H
  unfold ratio
  positivity

/-- The number of configurations with equal spins at the ends of `e`. -/
theorem card_inf_equalEnds (H : Subgroup (V → ℤˣ)) :
    (Nat.card (H ⊓ equalEnds src dst e : Subgroup (V → ℤˣ)) : ℝ) =
      ratio src dst e H * Nat.card H := by
  classical
  have h1 := sum_character (bondHom src dst e) H
  have hcard : ∀ H : Subgroup (V → ℤˣ), (Nat.card H : ℝ) = #{σ | σ ∈ H} := fun H ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : ∀ σ : V → ℤˣ, ((bondHom src dst e σ : ℤ) : ℝ) =
      2 * (if σ ∈ equalEnds src dst e then 1 else 0) - 1 := fun σ ↦ by
    rw [equalEnds_eq_ker, MonoidHom.mem_ker]
    rcases Int.units_eq_one_or (bondHom src dst e σ) with h | h <;> rw [h] <;> norm_num
  simp only [h2, sum_sub_distrib, ← mul_sum] at h1
  rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    filter_filter] at h1
  have h3 : (Nat.card (H ⊓ equalEnds src dst e : Subgroup (V → ℤˣ)) : ℝ) =
      #{σ | σ ∈ H ∧ σ ∈ equalEnds src dst e} := by
    rw [hcard]
    norm_cast
    exact congrArg card (filter_congr fun σ _ ↦ Subgroup.mem_inf)
  rw [← hcard, ← h3] at h1
  rw [ratio]
  linarith

theorem clusterMean_eq_groupMean (ha : ∀ e, 0 ≤ a e) (χ : (V → ℤˣ) →* ℤˣ) :
    clusterMean src dst a D χ = groupMean src dst a D (condMean src dst a e χ) e := by
  set K := equalEnds src dst with hK
  rw [clusterMean, groupMean]
  congr 1
  rw [sum_mul_weight_eq (K := K) (a := a) e D fun ω ↦ trivOn χ (comp K D ω),
    sum_mul_weight_eq (K := K) (a := a) e D fun ω ↦ condMean src dst a e χ (comp K D (ω.erase e)),
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases he : e ∈ ω
  · have h0 : ∏ i ∈ ω, Function.update a e 0 i = 0 := prod_eq_zero he (Function.update_self ..)
    simp only [RandomCluster.weight, h0, zero_mul, mul_zero]
  · set H := comp K D ω with hH
    have h1 : (insert e ω).erase e = ω := erase_insert he
    have h2 : comp K (D ⊓ K e) ω = H ⊓ K e := by
      ext σ
      simp only [hH, mem_comp, Subgroup.mem_inf]
      tauto
    have hr := ratio_pos (src := src) (dst := dst) e H
    have hpos : (1 + a e * ratio src dst e H) ≠ 0 := by
      have := mul_nonneg (ha e) hr.le
      positivity
    rw [erase_eq_of_notMem he, h1, comp_insert, h2, RandomCluster.weight, RandomCluster.weight, h2, ← hH, hK,
      card_inf_equalEnds, condMean]
    field_simp

/-- The values of a character on the configurations with equal spins at the ends of `e`. -/
theorem trivOn_inf (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) :
    (∀ σ ∈ H ⊓ equalEnds src dst e, χ σ = 1) ↔
      (∀ σ ∈ H, χ σ = 1) ∨ ∀ σ ∈ H, (χ * bondHom src dst e) σ = 1 := by
  constructor
  · intro h
    by_contra! hno
    obtain ⟨⟨σ, hσ, h1⟩, τ, hτ, h2⟩ := hno
    have hmem : ∀ ρ ∈ H, bondHom src dst e ρ = 1 → χ ρ = 1 := fun ρ hρ h3 ↦
      h ρ (Subgroup.mem_inf.2 ⟨hρ, by rw [equalEnds_eq_ker]; exact h3⟩)
    have neg : ∀ u : ℤˣ, u ≠ 1 → u = -1 := fun u hu ↦ (Int.units_eq_one_or u).resolve_left hu
    have h3 : χ σ = -1 := neg _ h1
    have h4 : bondHom src dst e σ = -1 := neg _ fun h5 ↦ h1 (hmem σ hσ h5)
    rw [MonoidHom.mul_apply] at h2
    rcases Int.units_eq_one_or (bondHom src dst e τ) with h5 | h5
    · rw [hmem τ hτ h5, h5] at h2
      exact h2 (one_mul 1)
    · have h6 : χ τ = 1 := by
        by_contra h7
        rw [neg _ h7, h5] at h2
        exact h2 (by decide)
      have h7 := hmem (σ * τ) (H.mul_mem hσ hτ) (by rw [map_mul, h4, h5]; decide)
      rw [map_mul, h3, h6] at h7
      exact absurd h7 (by decide)
  · rintro (h | h) σ hσ
    · exact h σ (Subgroup.mem_inf.1 hσ).1
    · obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hσ
      have h3 := h σ h1
      rw [equalEnds_eq_ker, MonoidHom.mem_ker] at h2
      rwa [MonoidHom.mul_apply, h2, mul_one] at h3

/-- **The effect of the boundary spreads along a link**: with `b` and `c` the ends of `e`,
`X(x, c) ≤ (2 + a_e)/a_e X(x, b) + X(b, c)`, `X(x, y) = ⟨σ_x σ_y⟩_{D'} - ⟨σ_x σ_y⟩_D`,
`D' ≤ D`. -/
theorem excess_le (ha : ∀ e, 0 ≤ a e) (hae : 0 < a e) (hD : D' ≤ D) (χ : (V → ℤˣ) →* ℤˣ) :
    excess src dst a D' D (χ * bondHom src dst e) ≤
      (2 + a e) / a e * excess src dst a D' D χ + excess src dst a D' D (bondHom src dst e) := by
  classical
  set β := bondHom src dst e with hβ
  set c := (2 + a e) / a e with hc
  set F : Subgroup (V → ℤˣ) → ℝ := fun H ↦ c * condMean src dst a e χ H +
    condMean src dst a e β H - condMean src dst a e (χ * β) H with hF
  have hlin : ∀ D, groupMean src dst a D F e = c * clusterMean src dst a D χ +
      clusterMean src dst a D β - clusterMean src dst a D (χ * β) := fun D ↦ by
    rw [clusterMean_eq_groupMean e ha, clusterMean_eq_groupMean e ha β,
      clusterMean_eq_groupMean e ha (χ * β)]
    simp only [groupMean]
    rw [← mul_div_assoc, ← add_div, ← sub_div, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun ω _ ↦ by rw [hF]; ring
  have hββ : ∀ σ : V → ℤˣ, β σ * β σ = 1 := fun σ ↦ Int.units_mul_self _
  -- the values of `F`
  have hval : ∀ H, F H = if ∀ σ ∈ H, β σ = 1 then
        (if ∀ σ ∈ H, χ σ = 1 then c else 1)
      else (if ∀ σ ∈ H, χ σ = 1 then c else
        if ∀ σ ∈ H, (χ * β) σ = 1 then a e / (2 + a e) else a e / (2 + a e)) := by
    intro H
    have hβH : trivOn β (H ⊓ equalEnds src dst e) = 1 := by
      refine ite_eq_left fun σ hσ ↦ ?_
      have h1 := (Subgroup.mem_inf.1 hσ).2
      rwa [equalEnds_eq_ker, MonoidHom.mem_ker] at h1
    have h1 : trivOn χ (H ⊓ equalEnds src dst e) =
        if (∀ σ ∈ H, χ σ = 1) ∨ ∀ σ ∈ H, (χ * β) σ = 1 then 1 else 0 := by
      by_cases h : (∀ σ ∈ H, χ σ = 1) ∨ ∀ σ ∈ H, (χ * β) σ = 1
      · rw [ite_eq_left h]
        exact ite_eq_left ((trivOn_inf e χ H).2 h)
      · rw [ite_eq_right h]
        exact ite_eq_right (mt (trivOn_inf e χ H).1 h)
    have h2 : trivOn (χ * β) (H ⊓ equalEnds src dst e) =
        if (∀ σ ∈ H, χ σ = 1) ∨ ∀ σ ∈ H, (χ * β) σ = 1 then 1 else 0 := by
      have h3 : χ * β * β = χ := MonoidHom.ext fun σ ↦ by
        simp only [MonoidHom.mul_apply, mul_assoc, hββ, mul_one]
      have h4 := trivOn_inf (src := src) (dst := dst) e (χ * β) H
      rw [← hβ, h3, or_comm] at h4
      by_cases h : (∀ σ ∈ H, χ σ = 1) ∨ ∀ σ ∈ H, (χ * β) σ = 1
      · rw [ite_eq_left h]
        exact ite_eq_left (h4.2 h)
      · rw [ite_eq_right h]
        exact ite_eq_right (mt h4.1 h)
    simp only [hF, condMean, ratio, hβH, h1, h2, ← hβ]
    unfold trivOn
    have h5 : 0 < 2 + a e := by linarith
    have h6 : 1 + a e * ((1 + 1) / 2) ≠ 0 := by linarith
    have h7 : 1 + a e * ((1 + 0) / 2) ≠ 0 := by linarith
    by_cases hb : ∀ σ ∈ H, β σ = 1 <;> by_cases hx : ∀ σ ∈ H, χ σ = 1 <;>
      by_cases hy : ∀ σ ∈ H, (χ * β) σ = 1
    · simp only [ite_eq_left hb, ite_eq_left hx, ite_eq_left hy, ite_eq_left (Or.inl hx)]
      rw [hc]; field_simp; ring
    · exact (hy fun σ hσ ↦ by rw [MonoidHom.mul_apply, hb σ hσ, hx σ hσ, one_mul]).elim
    · exact (hx fun σ hσ ↦ by
        have h6 := hy σ hσ
        rwa [MonoidHom.mul_apply, hb σ hσ, mul_one] at h6).elim
    · simp only [ite_eq_left hb, ite_eq_right hx, ite_eq_right hy, ite_eq_right (not_or.2 ⟨hx, hy⟩)]
      rw [hc]; field_simp; ring
    · exact (hb fun σ hσ ↦ by
        have h6 := hy σ hσ
        rwa [MonoidHom.mul_apply, hx σ hσ, one_mul] at h6).elim
    · simp only [ite_eq_right hb, ite_eq_left hx, ite_eq_right hy, ite_eq_left (Or.inl hx)]
      rw [hc]; field_simp; ring
    · simp only [ite_eq_right hb, ite_eq_right hx, ite_eq_left hy, ite_eq_left (Or.inr hy)]
      rw [hc]; field_simp; ring
    · simp only [ite_eq_right hb, ite_eq_right hx, ite_eq_right hy,
        ite_eq_right (not_or.2 ⟨hx, hy⟩)]
      rw [hc]; field_simp; ring
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ hae]
    linarith
  have hq1 : a e / (2 + a e) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hq0 : 0 ≤ a e / (2 + a e) := div_nonneg hae.le (by linarith)
  have hmono : ∀ H H', H' ≤ H → F H ≤ F H' := by
    intro H H' h
    rw [hval, hval]
    have hb : (∀ σ ∈ H, β σ = 1) → ∀ σ ∈ H', β σ = 1 := fun h1 σ hσ ↦ h1 σ (h hσ)
    have hx : (∀ σ ∈ H, χ σ = 1) → ∀ σ ∈ H', χ σ = 1 := fun h1 σ hσ ↦ h1 σ (h hσ)
    split_ifs <;> first | exact le_rfl | linarith | tauto
  have h1 := groupMean_mono (src := src) (dst := dst) ha hD hmono (r := 0) (fun H ↦ by
    rw [hval]
    split_ifs <;> linarith) e
  rw [hlin, hlin] at h1
  simp only [excess]
  linarith

end Link

/-- The excess is not negative. -/
theorem excess_nonneg (ha : ∀ e, 0 ≤ a e) (hD : D' ≤ D) (χ : (V → ℤˣ) →* ℤˣ) :
    0 ≤ excess src dst a D' D χ := by
  set K := equalEnds src dst with hK
  have hZ := RandomCluster.sum_weight_pos (K := K) ha D
  have hZ' := RandomCluster.sum_weight_pos (K := K) ha D'
  have h1 := sum_mul_weight_mul_le (K := K) ha hD (f := fun ω ↦ trivOn χ (comp K D ω))
    (fun ω ↦ trivOn_nonneg _ _) fun ω ω' h ↦ trivOn_anti χ (comp_mono (le_refl D) h)
  have h2 : ∑ ω, trivOn χ (comp K D ω) * RandomCluster.weight K a D' ω ≤
      ∑ ω, trivOn χ (comp K D' ω) * RandomCluster.weight K a D' ω := sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_right (trivOn_anti χ (comp_mono hD subset_rfl)) (RandomCluster.weight_nonneg ha D' ω)
  rw [excess, sub_nonneg, clusterMean, clusterMean, div_le_div_iff₀ hZ hZ']
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hZ.le)

/-- **Positive association**: `⟨χ⟩ ⟨χ'⟩ ≤ ⟨χ χ'⟩` for the spins in a subgroup. -/
theorem clusterMean_mul_le (ha : ∀ e, 0 ≤ a e) (χ χ' : (V → ℤˣ) →* ℤˣ) :
    clusterMean src dst a D χ * clusterMean src dst a D χ' ≤
      clusterMean src dst a D (χ * χ') := by
  set K := equalEnds src dst with hK
  have hZ := RandomCluster.sum_weight_pos (K := K) ha D
  have h1 := fkg (μ := RandomCluster.weight K a D) (f := fun ω ↦ trivOn χ (comp K D ω))
    (g := fun ω ↦ trivOn χ' (comp K D ω)) (fun ω ↦ RandomCluster.weight_nonneg ha D ω)
    (fun ω ↦ trivOn_nonneg _ _) (fun ω ↦ trivOn_nonneg _ _)
    (fun ω ω' h ↦ trivOn_anti χ (comp_mono (le_refl D) h))
    (fun ω ω' h ↦ trivOn_anti χ' (comp_mono (le_refl D) h))
    fun ω ω' ↦ weight_mul_weight_le ha le_rfl ω ω'
  have h2 : ∑ ω, RandomCluster.weight K a D ω * (trivOn χ (comp K D ω) * trivOn χ' (comp K D ω)) ≤
      ∑ ω, trivOn (χ * χ') (comp K D ω) * RandomCluster.weight K a D ω := by
    refine sum_le_sum fun ω _ ↦ ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (RandomCluster.weight_nonneg ha D ω)
    unfold trivOn
    split_ifs with h3 h4 h5 <;> try norm_num
    exact (h5 fun σ hσ ↦ by rw [MonoidHom.mul_apply, h3 σ hσ, h4 σ hσ, one_mul]).elim
  simp only [mul_comm (RandomCluster.weight K a D _) (trivOn _ _)] at h1
  rw [clusterMean, clusterMean, clusterMean, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have h3 := mul_le_mul_of_nonneg_left h2 hZ.le
  nlinarith [mul_le_mul_of_nonneg_right (h1.trans h3) hZ.le]

end LGT.Ising

end
