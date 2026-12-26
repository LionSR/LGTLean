/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingRandomCluster
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The effect of a boundary on the correlations of the Ising model

The random-cluster form of the Ising model (`LGTLean/Net/IsingRandomCluster.lean`), for spins in a
subgroup `D` of the configurations. For `D' ≤ D` let `X(x, y) = ⟨σ_x σ_y⟩_{D'} - ⟨σ_x σ_y⟩_D ≥ 0`
(`LGT.Ising.excess`, `LGT.Ising.excess_nonneg`).

* **The effect spreads along a link** `e` from `b` to `c`:
  `X(x, c) ≤ (2 + a_e)/a_e X(x, b) + X(b, c)` (`LGT.Ising.excess_le`). So the correlations at any
  fixed distance are close to each other if those of neighbours are.
* **At some coupling the effect is small.** Let `D'` be the configurations with the spin `+1` on `B`
  and `D` all configurations. In every interval `(s₁, s₂)` there is a coupling at which the sum of
  `X` over all links is at most of the order of `|B|` and of the number of links that touch `B`
  (`LGT.Ising.exists_sum_excess_le`).
* Positive association, `⟨χ⟩ ⟨χ'⟩ ≤ ⟨χ χ'⟩`, for the spins in a subgroup
  (`LGT.Ising.clusterMean_mul_le`).

*Proof.* For the first statement, the conditional means given all links but `e` depend on the
partition of `x, b, c` by the other links only, and the combination
`(2 + a)/a · 1{x ~ b} + 1{b ~ c} - 1{x ~ c}` of them increases when this partition gets coarser. For
the second one, the sum of `X` over the links is `2 (1 + s)` times the derivative of the difference
of the logarithms of the two partition functions, which is bounded by the size of the boundary, and
the mean value theorem applies.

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
    mul_le_mul_of_nonneg_right (hF _ _ (comp_mono hD subset_rfl))
      (RandomCluster.weight_nonneg ha D' ω)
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
    rw [erase_eq_of_notMem he, h1, comp_insert, h2, RandomCluster.weight,
      RandomCluster.weight, h2, ← hH, hK,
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
    mul_le_mul_of_nonneg_right (trivOn_anti χ (comp_mono hD subset_rfl))
      (RandomCluster.weight_nonneg ha D' ω)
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
    split_ifs with h3 h4 h5 <;> norm_num
    exact (h5 fun σ hσ ↦ by rw [MonoidHom.mul_apply, h3 σ hσ, h4 σ hσ, one_mul]).elim
  simp only [mul_comm (RandomCluster.weight K a D _) (trivOn _ _)] at h1
  rw [clusterMean, clusterMean, clusterMean, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have h3 := mul_le_mul_of_nonneg_left h2 hZ.le
  nlinarith [mul_le_mul_of_nonneg_right (h1.trans h3) hZ.le]

/-! ### The free energies with and without the boundary -/

section FreeEnergy

variable (src dst)

open scoped Classical in
/-- The number of links with equal spins. -/
def equalCount (σ : V → ℤˣ) : ℕ := #{e | σ ∈ equalEnds src dst e}

open scoped Classical in
/-- The partition function of the spins in `D`. -/
def partition (D : Subgroup (V → ℤˣ)) (s : ℝ) : ℝ :=
  ∑ σ with σ ∈ D, (1 + s) ^ equalCount src dst σ

open scoped Classical in
/-- The links with an end in `B`. -/
def touching (B : Finset V) : Finset E := univ.filter fun e ↦ src e ∈ B ∨ dst e ∈ B

variable {src dst}

open scoped Classical in
theorem prod_equalEnds (s : ℝ) (σ : V → ℤˣ) :
    ∏ e, (1 + s * if σ ∈ equalEnds src dst e then 1 else 0) =
      (1 + s) ^ equalCount src dst σ := by
  rw [equalCount, ← prod_const, prod_filter]
  refine prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

open scoped Classical in
theorem sum_character_mul_pow (s : ℝ) (χ : (V → ℤˣ) →* ℤˣ) (D : Subgroup (V → ℤˣ)) :
    ∑ σ with σ ∈ D, ((χ σ : ℤ) : ℝ) * (1 + s) ^ equalCount src dst σ =
      ∑ ω, trivOn χ (comp (equalEnds src dst) D ω) *
        RandomCluster.weight (equalEnds src dst) (fun _ ↦ s) D ω := by
  rw [← sum_character_mul_prod]
  exact sum_congr rfl fun σ _ ↦ by rw [prod_equalEnds]

theorem partition_eq (s : ℝ) (D : Subgroup (V → ℤˣ)) : partition src dst D s =
    ∑ ω, RandomCluster.weight (equalEnds src dst) (fun _ ↦ s) D ω := by
  classical
  have h1 := sum_character_mul_pow (src := src) (dst := dst) s 1 D
  have h3 : ∀ H, trivOn (1 : (V → ℤˣ) →* ℤˣ) H = 1 := fun H ↦ ite_eq_left fun _ _ ↦ rfl
  simp only [h3, one_mul, MonoidHom.one_apply, Units.val_one, Int.cast_one] at h1
  exact h1

theorem partition_pos {s : ℝ} (hs : 0 ≤ s) (D : Subgroup (V → ℤˣ)) :
    0 < partition src dst D s := by
  rw [partition_eq]
  exact RandomCluster.sum_weight_pos (fun _ ↦ hs) D

/-- The derivative of the logarithm of the partition function. -/
theorem hasDerivAt_log_partition {s : ℝ} (hs : 0 ≤ s) (D : Subgroup (V → ℤˣ)) :
    HasDerivAt (fun s ↦ Real.log (partition src dst D s))
      ((∑ e : E, (1 + clusterMean src dst (fun _ ↦ s) D (bondHom src dst e))) /
        (2 * (1 + s))) s := by
  classical
  have hP := partition_pos (src := src) (dst := dst) hs D
  have h1s : (1 + s) ≠ 0 := by linarith
  have h1 : HasDerivAt (partition src dst D) (∑ σ with σ ∈ D, (equalCount src dst σ : ℝ) *
      (1 + s) ^ (equalCount src dst σ - 1)) s := by
    have h2 := HasDerivAt.fun_sum (u := univ.filter fun σ : V → ℤˣ ↦ σ ∈ D) (x := s)
      (A := fun σ s ↦ (1 + s) ^ equalCount src dst σ) fun σ _ ↦
        ((hasDerivAt_id s).const_add 1).pow (equalCount src dst σ)
    simp only [mul_one, id] at h2
    exact h2
  convert h1.log hP.ne' using 1
  have h2 : ∀ e, clusterMean src dst (fun _ ↦ s) D (bondHom src dst e) =
      (∑ σ with σ ∈ D, ((bondHom src dst e σ : ℤ) : ℝ) * (1 + s) ^ equalCount src dst σ) /
        partition src dst D s := fun e ↦ by
    rw [clusterMean, ← sum_character_mul_pow, partition_eq]
  have h3 : ∀ σ : V → ℤˣ, ∑ e : E, (1 + ((bondHom src dst e σ : ℤ) : ℝ)) =
      2 * equalCount src dst σ := fun σ ↦ by
    have h4 : ∀ e, 1 + ((bondHom src dst e σ : ℤ) : ℝ) =
        2 * if σ ∈ equalEnds src dst e then 1 else 0 := fun e ↦ by
      rw [equalEnds_eq_ker, MonoidHom.mem_ker]
      rcases Int.units_eq_one_or (bondHom src dst e σ) with h | h <;> rw [h] <;> norm_num
    simp only [h4]
    rw [← mul_sum, sum_boole, equalCount]
  have h5 : ∑ e : E, (1 + clusterMean src dst (fun _ ↦ s) D (bondHom src dst e)) =
      (∑ σ with σ ∈ D, 2 * equalCount src dst σ * (1 + s) ^ equalCount src dst σ) /
        partition src dst D s := by
    simp only [h2]
    have h6 : ∀ e : E, 1 + (∑ σ with σ ∈ D, ((bondHom src dst e σ : ℤ) : ℝ) *
        (1 + s) ^ equalCount src dst σ) / partition src dst D s =
          (∑ σ with σ ∈ D, (1 + ((bondHom src dst e σ : ℤ) : ℝ)) *
            (1 + s) ^ equalCount src dst σ) / partition src dst D s := fun e ↦ by
      rw [eq_div_iff hP.ne', add_mul, div_mul_cancel₀ _ hP.ne', one_mul]
      simp only [add_mul, one_mul, sum_add_distrib]
      rfl
    simp only [h6]
    rw [← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← sum_mul, h3]
  rw [h5, div_div, div_eq_div_iff (by positivity) hP.ne', sum_mul, sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  rcases Nat.eq_zero_or_pos (equalCount src dst σ) with h | h
  · simp [h]
  · have h6 : (1 + s) ^ equalCount src dst σ = (1 + s) * (1 + s) ^ (equalCount src dst σ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h]
    rw [h6]
    ring

theorem partition_plus_le {s : ℝ} (hs : 0 ≤ s) (B : Finset V) :
    partition src dst (plus B) s ≤ partition src dst ⊤ s := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (fun σ _ ↦ by simp) fun σ _ _ ↦ by positivity

theorem partition_top_le {s : ℝ} (hs : 0 ≤ s) (B : Finset V) :
    partition src dst ⊤ s ≤ 2 ^ #B * (1 + s) ^ #(touching src dst B) *
      partition src dst (plus B) s := by
  classical
  set ρ : (V → ℤˣ) → V → ℤˣ := fun σ v ↦ if v ∈ B then 1 else σ v with hρ
  have hρB : ∀ σ, ρ σ ∈ plus B := fun σ b hb ↦ ite_eq_left hb
  have h1 : ∀ σ, (1 + s) ^ equalCount src dst σ ≤
      (1 + s) ^ #(touching src dst B) * (1 + s) ^ equalCount src dst (ρ σ) := fun σ ↦ by
    rw [← pow_add]
    refine pow_le_pow_right₀ (by linarith) ?_
    refine (card_le_card fun e he ↦ ?_).trans (card_union_le _ _)
    by_cases h : e ∈ touching src dst B
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h2 : ¬(src e ∈ B ∨ dst e ∈ B) := fun h3 ↦ h (mem_filter.2 ⟨mem_univ _, h3⟩)
      rw [not_or] at h2
      change (if src e ∈ B then 1 else σ (src e)) = if dst e ∈ B then 1 else σ (dst e)
      rw [ite_eq_right h2.1, ite_eq_right h2.2]
      exact (mem_filter.1 he).2
  have h2 : ∀ τ ∈ univ.filter (fun σ : V → ℤˣ ↦ σ ∈ plus B), #{σ | ρ σ = τ} ≤ 2 ^ #B := by
    intro τ _
    have h3 : #{σ | ρ σ = τ} ≤ #(univ : Finset (B → ℤˣ)) := by
      refine card_le_card_of_injOn (fun σ b ↦ σ b.val) (fun _ _ ↦ mem_univ _) ?_
      intro σ hσ σ' hσ' h
      have e1 := (mem_filter.1 hσ).2
      have e2 := (mem_filter.1 hσ').2
      funext v
      by_cases hv : v ∈ B
      · exact congrFun h ⟨v, hv⟩
      · have e3 := congrFun (e1.trans e2.symm) v
        simpa only [hρ, ite_eq_right hv] using e3
    refine h3.trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_coe]
    rfl
  calc partition src dst ⊤ s = ∑ σ, (1 + s) ^ equalCount src dst σ := by
        rw [partition]
        exact sum_congr (by ext σ; simp) fun _ _ ↦ rfl
    _ ≤ ∑ σ, (1 + s) ^ #(touching src dst B) * (1 + s) ^ equalCount src dst (ρ σ) :=
      sum_le_sum fun σ _ ↦ h1 σ
    _ = (1 + s) ^ #(touching src dst B) * ∑ τ with τ ∈ plus B,
          #{σ | ρ σ = τ} * (1 + s) ^ equalCount src dst τ := by
        rw [← mul_sum]
        congr 1
        rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.filter fun σ : V → ℤˣ ↦ σ ∈ plus B)
          (g := ρ) fun σ _ ↦ mem_filter.2 ⟨mem_univ _, hρB σ⟩]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
    _ ≤ (1 + s) ^ #(touching src dst B) * ∑ τ with τ ∈ plus B,
          2 ^ #B * (1 + s) ^ equalCount src dst τ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun τ hτ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast h2 τ hτ
    _ = _ := by
        rw [← mul_sum, partition]
        ring

/-- **At some coupling between two given ones the boundary has a small effect on the energy**: the
sum over all links of the changes of the correlations is at most of the order of the size of the
boundary. -/
theorem exists_sum_excess_le (B : Finset V) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    ∃ s ∈ Set.Ioo s₁ s₂, ∑ e : E, excess src dst (fun _ ↦ s) (plus B) ⊤ (bondHom src dst e) ≤
      2 * (1 + s₂) / (s₂ - s₁) *
        (#B * Real.log 2 + #(touching src dst B) * Real.log (1 + s₂)) := by
  set g : ℝ → ℝ := fun s ↦ Real.log (partition src dst (plus B) s) -
    Real.log (partition src dst ⊤ s) with hg
  set g' : ℝ → ℝ := fun s ↦ (∑ e : E, excess src dst (fun _ ↦ s) (plus B) ⊤ (bondHom src dst e)) /
    (2 * (1 + s)) with hg'
  have hd : ∀ s, 0 ≤ s → HasDerivAt g (g' s) s := fun s h ↦ by
    have h1 := (hasDerivAt_log_partition (src := src) (dst := dst) h (plus B)).sub
      (hasDerivAt_log_partition (src := src) (dst := dst) h ⊤)
    have h2 : g' s = (∑ e : E, (1 + clusterMean src dst (fun _ ↦ s) (plus B)
        (bondHom src dst e))) / (2 * (1 + s)) -
          (∑ e : E, (1 + clusterMean src dst (fun _ ↦ s) ⊤ (bondHom src dst e))) /
            (2 * (1 + s)) := by
      rw [← sub_div, ← sum_sub_distrib]
      refine congrArg (· / (2 * (1 + s))) (sum_congr rfl fun e _ ↦ ?_)
      rw [excess]
      ring
    rw [h2]
    exact h1
  obtain ⟨s, hsI, h1⟩ := exists_hasDerivAt_eq_slope g g' hs
    (fun s h ↦ (hd s (hs₁.le.trans h.1)).continuousAt.continuousWithinAt)
    fun s h ↦ hd s (hs₁.le.trans h.1.le)
  refine ⟨s, hsI, ?_⟩
  have hs0 : 0 < s := hs₁.trans hsI.1
  have hs20 : 0 < s₂ := hs₁.trans hs
  have hup : ∀ s, 0 ≤ s → g s ≤ 0 := fun s h ↦ sub_nonpos.2
    (Real.log_le_log (partition_pos h _) (partition_plus_le h B))
  set Λ := #B * Real.log 2 + #(touching src dst B) * Real.log (1 + s₂) with hΛ
  have hlow : -Λ ≤ g s₁ := by
    have h2 := Real.log_le_log (partition_pos (src := src) (dst := dst) hs₁.le ⊤)
      (partition_top_le (src := src) (dst := dst) hs₁.le B)
    have h3 : (0 : ℝ) < 1 + s₁ := by linarith
    rw [Real.log_mul (by positivity) (partition_pos hs₁.le _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
    have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log h3 (by linarith : 1 + s₁ ≤ 1 + s₂))
      (Nat.cast_nonneg #(touching src dst B) : (0 : ℝ) ≤ _)
    rw [hg, hΛ]
    dsimp only
    linarith
  have h2 : g' s ≤ Λ / (s₂ - s₁) := by
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [hup s₂ hs20.le]) (sub_pos.2 hs).le
  have hΛ0 : 0 ≤ Λ := by
    have h3 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + s₂)
    have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  rw [hg'] at h2
  dsimp only at h2
  rw [div_le_iff₀ (by positivity)] at h2
  refine h2.trans ?_
  have h3 : 0 ≤ Λ / (s₂ - s₁) := div_nonneg hΛ0 (sub_pos.2 hs).le
  calc _ ≤ Λ / (s₂ - s₁) * (2 * (1 + s₂)) :=
        mul_le_mul_of_nonneg_left (by linarith [hsI.2]) h3
    _ = _ := by ring

end FreeEnergy

end LGT.Ising

end
