/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStage
import LGTLean.Reduction.VacuumPair

/-!
# The generator of the block-diagonalization above a vacuum and a false vacuum

Let `a` be a vacuum and `q` a false vacuum (`LGT.PatternGap.IsVacuumPair`). The Hamiltonian is

`H₀ + ∑_X (V_X + d_X P_X) + ∑_X (K_X + K_X^*)`,

where the `V_X` vanish on the low configurations inside `X`, the numbers `d_X`, `|d_X| ≤ μ r_X`, are
the differences of the energies of `a` and `q` due to the interaction, `P_X` is the projection on
`q` inside `X`, and the `K_X` create energy from the low configurations.

`LGT.PatternGap.IsVacuumSpace.exists_generator`: there are local operators `S_X`, of the size of the
`K_X`, such that the terms of first order in `K` and `S`, that is
`[S, V + d P] + [S, H₀] + K + K^*`, are a sum of local operators `Q_Z` that vanish on the low
configurations inside `Z`. The exponential weight is not lowered in the solution.

*Proof.* The creators from `a` and those from `q` are found from two separate linear equations
(`LGT.PatternGap.exists_linear_solutionAt`).

* From `a`: the terms `d_X P_X` are bounded by the energy, since `q` has the energy `μ |X|` in `X`.
* From `q`, for small sets only: `d_X P_X` is replaced by `d_X (P_X - 1)`, which vanishes on `q`. A
  configuration that differs from `q` inside `X` has there an excess of at least `θ μ`
  (`LGT.PatternGap.IsVacuumPair.le_excess_of_ne`), so that `|d_X| ≤ μ r_X` is bounded by the
  excess.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J θ μ : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop}
  {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k r d : Finset 𝔼 → ℝ} {c A u ρ : ℝ}
  {ω : B → ℝ}

/-- The interaction with the differences `d_X` on the false vacuum. -/
def withShift (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (q : 𝔼 → κ)
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d : Finset 𝔼 → ℝ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  V X + (d X : ℂ) • vacCut h I q X

omit [Fintype 𝔼] [Fintype B] in
theorem vacCut_mul_labelCut (p : 𝔼 → κ) (X : Finset 𝔼) (l : B → ℝ)
    [Decidable (l = energyLabel h I X p)] :
    vacCut h I p X * labelCut (energyLabel h I X) l =
      if l = energyLabel h I X p then labelCut (energyLabel h I X) l else 0 := by
  split_ifs with hl
  · subst hl; exact labelCut_mul_self _
  · exact labelCut_mul_of_ne (Ne.symm hl)

omit [Fintype 𝔼] in
/-- **The interaction with the differences is bounded by the energy.** -/
theorem hasColumn_withShift (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {X : Finset 𝔼} (hS : X ∈ 𝒮) (hX : X.Nonempty) {τ δ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : HasEnergyColumn h I J X T τ)
    (hTL : T * lowCut h I Λ X = 0) (hδ : |δ| ≤ μ * ε) (hμ : 0 ≤ μ) (hδ0 : ¬Sm X → δ = 0) :
    HasColumn (energyLabel h I X) 1 (T + (δ : ℂ) • vacCut h I q X)
      fun l ↦ (τ / θ + ε / θ) * weightedEnergy ω l + 0 := by
  classical
  have h1 : 1 ≤ (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hzero : ∀ l : B → ℝ, 0 ≤ (τ / θ + ε / θ) * weightedEnergy ω l + 0 := fun l ↦ by
    have := weightedEnergy_nonneg (ω := ω) l
    positivity
  intro l F
  by_cases hl : ∃ x, energyLabel h I X x = l
  swap
  · -- a label that does not occur
    have h2 : labelCut (energyLabel h I X) l = 0 :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [labelCut_apply, ite_eq_right fun h3 ↦ hl ⟨x, h3⟩]; rfl)
    simp only [h2, mul_zero, norm_zero, Finset.sum_const_zero]
    exact hzero l
  obtain ⟨x, rfl⟩ := hl
  set l := energyLabel h I X x with hldef
  by_cases hlow : l ∈ Λ X
  · -- a low configuration
    have hT0 : T * labelCut (energyLabel h I X) l = 0 := by
      have h3 := congrArg star (lowCut_mul_labelCut (h := h) (I := I) (X := X) (Λ := Λ) l)
      have h4 : star (labelCut (energyLabel h I X) l) = labelCut (energyLabel h I X) l :=
        (isSelfAdjoint_cut _).star_eq
      rw [star_mul, h4, IsVacuumPair.star_lowCut, ite_eq_left hlow, h4] at h3
      rw [← h3, ← mul_assoc, hTL, zero_mul]
    have h5 : ∀ k', (1 : (B → ℝ) → ℝ) k' * ‖labelCut (energyLabel h I X) k' *
        (T + (δ : ℂ) • vacCut h I q X) * labelCut (energyLabel h I X) l‖ ≤
          if k' = l then (if l = energyLabel h I X q then |δ| else 0) else 0 := fun k' ↦ by
      rw [Pi.one_apply, one_mul, mul_assoc, add_mul, hT0, zero_add, smul_mul_assoc,
        vacCut_mul_labelCut, mul_smul_comm, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      by_cases h6 : l = energyLabel h I X q
      · rw [ite_eq_left h6, ite_eq_left h6]
        by_cases h7 : k' = l
        · rw [ite_eq_left h7, h7, labelCut_mul_self]
          exact mul_le_of_le_one_right (abs_nonneg _) (norm_labelCut_le _)
        · rw [ite_eq_right h7, labelCut_mul_of_ne h7, norm_zero, mul_zero]
      · rw [ite_eq_right h6, ite_eq_right h6, mul_zero, norm_zero, mul_zero, ite_self]
    refine (Finset.sum_le_sum fun k' _ ↦ h5 k').trans ?_
    rw [Finset.sum_ite_eq']
    have h8 : (if l = energyLabel h I X q then |δ| else 0) ≤
        (τ / θ + ε / θ) * weightedEnergy ω l + 0 := by
      split_ifs with h6
      · have h9 : θ * μ ≤ weightedEnergy ω l := by
          rw [h6]
          exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hμ h1) hθ.le).trans
            (hp.mass X hS)
        calc |δ| ≤ μ * ε := hδ
          _ = θ * μ * (ε / θ) := by field_simp
          _ ≤ weightedEnergy ω l * (ε / θ) := mul_le_mul_of_nonneg_right h9 (by positivity)
          _ ≤ _ := by
            nlinarith [mul_nonneg (div_nonneg hτ hθ.le) (weightedEnergy_nonneg (ω := ω) l)]
      · exact hzero l
    by_cases h9 : l ∈ F
    · rw [ite_eq_left h9]; exact h8
    · rw [ite_eq_right h9]; exact hzero l
  · -- an excited configuration
    have hE := hp.gap X x hlow
    have hEω := labelEnergy_le_weightedEnergy hp.one_le l
    have hE0 : 0 < weightedEnergy ω l := (mul_pos hθ hJ).trans_le hE
    have h3 : HasColumn (energyLabel h I X) 1 (T + (δ : ℂ) • vacCut h I q X)
        fun l ↦ τ * max (labelEnergy l) J + ‖(δ : ℂ)‖ *
          if l = energyLabel h I X q then 1 else 0 := by
      refine HasColumn.add hT (HasColumn.smul (fun l F ↦ ?_) _) fun _ ↦ zero_le_one
      refine (Finset.sum_le_sum (g := fun k' ↦ if k' = l then
        (if l = energyLabel h I X q then (1 : ℝ) else 0) else 0) fun k' _ ↦ ?_).trans ?_
      · rw [Pi.one_apply, one_mul, mul_assoc, vacCut_mul_labelCut]
        by_cases h7 : k' = l
        · rw [ite_eq_left h7]
          split_ifs
          · rw [h7, labelCut_mul_self]; exact norm_labelCut_le _
          · rw [mul_zero, norm_zero]
        · rw [ite_eq_right h7]
          split_ifs
          · rw [labelCut_mul_of_ne h7, norm_zero]
          · rw [mul_zero, norm_zero]
      · rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num
    refine (h3 l F).trans ?_
    have h4 : τ * max (labelEnergy l) J ≤ τ / θ * weightedEnergy ω l := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hτ
      · rw [le_div_iff₀ hθ]; nlinarith
      · rw [le_div_iff₀ hθ]; linarith
    have h5 : ‖(δ : ℂ)‖ * (if l = energyLabel h I X q then 1 else 0) ≤
        ε / θ * weightedEnergy ω l := by
      split_ifs with h6
      · -- `q` is not low, so the set is not small
        have h7 : ¬Sm X := fun h8 ↦ hlow (hp.mem_q h8 h6)
        rw [hδ0 h7, Complex.ofReal_zero, norm_zero, zero_mul]
        positivity
      · rw [mul_zero]; positivity
    linarith

omit [Fintype 𝔼] in
/-- **The interaction seen from the false vacuum**, on a small set. -/
theorem hasColumn_withShift_small (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J)
    {X : Finset 𝔼} (hX : Sm X) {τ δ : ℝ} (hτ : 0 ≤ τ)
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : HasEnergyColumn h I J X T τ)
    (hTL : T * lowCut h I Λ X = 0) :
    HasColumn (energyLabel h I X) 1 (T + (δ : ℂ) • vacCut h I q X - (δ : ℂ) • 1)
      fun l ↦ 2 * τ * excess ω h I q X l + |δ| := by
  classical
  have hzero : ∀ l : B → ℝ, 0 ≤ 2 * τ * excess ω h I q X l + |δ| := fun l ↦ by
    have := excess_nonneg (ω := ω) (h := h) (I := I) (p := q) (X := X) l
    positivity
  intro l F
  by_cases hl : ∃ x, energyLabel h I X x = l
  swap
  · have h2 : labelCut (energyLabel h I X) l = 0 :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [labelCut_apply, ite_eq_right fun h3 ↦ hl ⟨x, h3⟩]; rfl)
    simp only [h2, mul_zero, norm_zero, Finset.sum_const_zero]
    exact hzero l
  obtain ⟨x, rfl⟩ := hl
  set l := energyLabel h I X x with hldef
  -- the part of `T`
  have h1 : ∑ k' ∈ F, ‖labelCut (energyLabel h I X) k' * T * labelCut (energyLabel h I X) l‖ ≤
      2 * τ * excess ω h I q X l := by
    by_cases hlow : l ∈ Λ X
    · have hT0 : T * labelCut (energyLabel h I X) l = 0 := by
        have h3 := congrArg star (lowCut_mul_labelCut (h := h) (I := I) (X := X) (Λ := Λ) l)
        have h4 : star (labelCut (energyLabel h I X) l) = labelCut (energyLabel h I X) l :=
          (isSelfAdjoint_cut _).star_eq
        rw [star_mul, h4, IsVacuumPair.star_lowCut, ite_eq_left hlow, h4] at h3
        rw [← h3, ← mul_assoc, hTL, zero_mul]
      simp only [mul_assoc, hT0, mul_zero, norm_zero, Finset.sum_const_zero]
      have := excess_nonneg (ω := ω) (h := h) (I := I) (p := q) (X := X) l
      positivity
    · have h2 := hT l F
      simp only [Pi.one_apply, one_mul] at h2
      refine h2.trans ?_
      have h3 := hp.gap_small X x hX hlow
      have h4 := hp.cap_small X hX (energyLabel h I X x)
      calc τ * max (labelEnergy l) J ≤ τ * (2 * excess ω h I q X l) :=
            mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hτ
        _ = _ := by ring
  -- the part of the difference
  have h2 : ∀ k', ‖labelCut (energyLabel h I X) k' * ((δ : ℂ) • vacCut h I q X - (δ : ℂ) • 1) *
      labelCut (energyLabel h I X) l‖ ≤ if k' = l then |δ| else 0 := fun k' ↦ by
    have h3 : labelCut (energyLabel h I X) k' * ((δ : ℂ) • vacCut h I q X - (δ : ℂ) • 1) *
        labelCut (energyLabel h I X) l = (if l = energyLabel h I X q then 0 else -(δ : ℂ)) •
          (labelCut (energyLabel h I X) k' * labelCut (energyLabel h I X) l) := by
      rw [mul_assoc, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, vacCut_mul_labelCut]
      split_ifs
      · rw [sub_self, mul_zero, zero_smul]
      · rw [smul_zero, zero_sub, mul_neg, mul_smul_comm, neg_smul]
    rw [h3, norm_smul]
    have h4 : ‖if l = energyLabel h I X q then (0 : ℂ) else -(δ : ℂ)‖ ≤ |δ| := by
      split_ifs
      · rw [norm_zero]; exact abs_nonneg _
      · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    by_cases h5 : k' = l
    · rw [ite_eq_left h5, h5, labelCut_mul_self]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_labelCut_le _)).trans h4
    · rw [ite_eq_right h5, labelCut_mul_of_ne h5, norm_zero, mul_zero]
  calc ∑ k' ∈ F, (1 : (B → ℝ) → ℝ) k' * ‖labelCut (energyLabel h I X) k' *
        (T + (δ : ℂ) • vacCut h I q X - (δ : ℂ) • 1) * labelCut (energyLabel h I X) l‖
      ≤ ∑ k' ∈ F, (‖labelCut (energyLabel h I X) k' * T * labelCut (energyLabel h I X) l‖ +
          if k' = l then |δ| else 0) := by
        refine Finset.sum_le_sum fun k' _ ↦ ?_
        rw [Pi.one_apply, one_mul, add_sub_assoc, mul_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (h2 k'))
    _ ≤ 2 * τ * excess ω h I q X l + |δ| := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        refine add_le_add h1 ?_
        split_ifs
        exacts [le_rfl, abs_nonneg _]

omit [Fintype 𝔼] in
/-- **The interaction seen from the false vacuum is bounded by the excess**, on a small set. -/
theorem hasColumn_fromShift (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hμ : 0 ≤ μ) {X : Finset 𝔼} (hS : X ∈ 𝒮) (hne : X.Nonempty) (hX : Sm X)
    {τ δ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : HasEnergyColumn h I J X T τ)
    (hTL : T * lowCut h I Λ X = 0) (hδ : |δ| ≤ μ * ε) :
    HasColumn (energyLabel h I X) 1 (T + (δ : ℂ) • vacCut h I q X - (δ : ℂ) • 1)
      fun l ↦ (2 * τ + ε / θ) * excess ω h I q X l + 0 := by
  classical
  have hzero : ∀ l : B → ℝ, 0 ≤ (2 * τ + ε / θ) * excess ω h I q X l + 0 := fun l ↦ by
    have := excess_nonneg (ω := ω) (h := h) (I := I) (p := q) (X := X) l
    positivity
  intro l F
  by_cases hl : ∃ x, energyLabel h I X x = l
  swap
  · have h2 : labelCut (energyLabel h I X) l = 0 :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [labelCut_apply, ite_eq_right fun h3 ↦ hl ⟨x, h3⟩]; rfl)
    simp only [h2, mul_zero, norm_zero, Finset.sum_const_zero]
    exact hzero l
  obtain ⟨x, rfl⟩ := hl
  by_cases hq : energyLabel h I X x = energyLabel h I X q
  · -- the operator vanishes on `q`
    have h1 : (T + (δ : ℂ) • vacCut h I q X - (δ : ℂ) • 1) * vacCut h I q X = 0 := by
      have h2 : T * vacCut h I q X = 0 := by
        rw [← hp.lowCut_mul_vacCut_small hX, ← mul_assoc, hTL, zero_mul]
      rw [sub_mul, add_mul, h2, smul_mul_assoc, vacCut_mul_self, smul_mul_assoc, one_mul, zero_add,
        sub_self]
    have h3 : labelCut (energyLabel h I X) (energyLabel h I X x) = vacCut h I q X := by
      rw [hq]; rfl
    simp only [h3, mul_assoc, h1, mul_zero, norm_zero, Finset.sum_const_zero]
    exact hzero _
  · refine (hasColumn_withShift_small (δ := δ) hp hJ hX hτ hT hTL _ F).trans ?_
    have h1 := hp.le_excess_of_ne hθ.le hθ1 hμ hS hne hX hq
    have h2 : |δ| ≤ ε / θ * excess ω h I q X (energyLabel h I X x) := by
      calc |δ| ≤ μ * ε := hδ
        _ = ε / θ * (θ * μ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

omit [Fintype 𝔼] in
/-- The solution of the linear equation, multiplied by the change of the energy. -/
theorem change_mul_apply {p : 𝔼 → κ} {X : Finset 𝔼} {O M : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hJ : 0 < J) (hO : O = invChange ω h I p X J hJ * M) (hM : lowCut h I Λ X * M = 0)
    (hΛ : ∀ x, energyLabel h I X x ∉ Λ X → J ≤ excess ω h I p X (energyLabel h I X x))
    (hch : ∀ ψ x, M ψ x ≠ 0 → energyLabel h I X x ∉ Λ X →
      excess ω h I p X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X p)))
    (x y : 𝔼 → κ) : M (ketL2 y) x = (weightedEnergy ω (energyLabel h I X x) -
      weightedEnergy ω (energyLabel h I X p) : ℝ) * O (ketL2 y) x := by
  have h1 : O (ketL2 y) x = ((max (weightedEnergy ω (energyLabel h I X x) -
      weightedEnergy ω (energyLabel h I X p)) (J / 2))⁻¹ : ℝ) * M (ketL2 y) x := by rw [hO]; rfl
  rw [h1]
  by_cases h0 : M (ketL2 y) x = 0
  · rw [h0, mul_zero, mul_zero]
  have hx : energyLabel h I X x ∉ Λ X := fun hx ↦ h0 (by
    have h2 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) hM
    change lowCut h I Λ X (M (ketL2 y)) x = 0 at h2
    rwa [lowCut_apply_of_mem hx] at h2)
  have h2 := hΛ x hx
  have h3 := hch _ x h0 hx
  set D := weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X p)
  have h4 : J / 2 ≤ D := by linarith
  have h5 : (D : ℂ) ≠ 0 := by exact_mod_cast ((half_pos hJ).trans_le h4).ne'
  rw [max_eq_left h4]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ h5, one_mul]

/-! ### The generator -/

open Classical in
/-- The part of a family of operators that acts on the false vacuum inside small sets. -/
def smallPart (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (q : 𝔼 → κ) (Sm : Finset 𝔼 → Prop)
    (K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  if Sm X then K X * vacCut h I q X else 0

/-- The interaction seen from the false vacuum: it vanishes on `q`. -/
def fromShift (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (q : 𝔼 → κ)
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d : Finset 𝔼 → ℝ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  withShift h I q V d X - (d X : ℂ) • 1

/-- **The creators from the two vacua**: the solutions `O^a`, `O^q` of the two linear equations. -/
structure IsCreatorPair (ω : B → ℝ) (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J θ : ℝ) (a q : 𝔼 → κ)
    (Sm : Finset 𝔼 → Prop) (Λ : Finset 𝔼 → Set (B → ℝ))
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d : Finset 𝔼 → ℝ)
    (hJ : 0 < J) (hθJ : 0 < θ * J) (c n : ℝ)
    (Oa Oq : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ta tq : Finset 𝔼 → B → ℝ) : Prop where
  mem_a : ∀ X, Oa X ∈ 𝒞 X
  mem_q : ∀ X, Oq X ∈ 𝒞 X
  creator_a : ∀ X, IsCreatorAt ω h I a X (Oa X) (ta X)
  creator_q : ∀ X, IsCreatorAt ω h I q X (Oq X) (tq X)
  low_a : ∀ X, lowCut h I Λ X * Oa X = 0
  low_q : ∀ X, lowCut h I Λ X * Oq X = 0
  small_q : ∀ X, ¬Sm X → Oq X = 0
  weight_a : ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, ta X b ≤ n
  weight_q : ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, tq X b ≤ n
  eq_a : ∀ Z, Oa Z = invChange ω h I a Z (θ * J) hθJ *
    (K Z * vacCut h I a Z - linearTermAt h I a (fun _ ↦ True) (withShift h I q V d) Oa Z)
  eq_q : ∀ Z, Oq Z = invChange ω h I q Z J hJ *
    (smallPart h I q Sm K Z - linearTermAt h I q Sm (fromShift h I q V d) Oq Z)

/-- The generator of the two creators. -/
def pairGenerator (Oa Oq : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (Oa X - star (Oa X)) + (Oq X - star (Oq X))

/-- The terms of the two linear equations. -/
def pairTerms (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (a q : 𝔼 → κ) (Sm : Finset 𝔼 → Prop)
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d : Finset 𝔼 → ℝ)
    (Oa Oq : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  linearTermAt h I a (fun _ ↦ True) (withShift h I q V d) Oa X +
    linearTermAt h I q Sm (fromShift h I q V d) Oq X

open Classical in
/-- **The generator.** Let `V_X` vanish on the low configurations, `|d_X| ≤ μ r_X`, and let `K_X`
create energy from the low configurations. If `V` is small compared with `θ` and `r` is small, there
are anti-self-adjoint local operators `S_X`, of size `24 u / θ` if `K` has the size `u`, and local
operators `L_Z` of size `2 u`, such that

* `[S, H₀] = -∑_X (M_X + M_X^*)` with `M_X = K_X - L_X`;
* `[S, V + d P]_Z + L_Z + L_Z^*` vanishes on the low configurations inside `Z`.

`S` is made of the creators `O^a` and `O^q`, and `L` of the terms of their equations. -/
theorem IsVacuumSpace.exists_generator (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀)
    (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 ≤ μ)
    (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) (hVL : ∀ X, V X * lowCut h I Λ X = 0)
    (hr : ∀ X, 0 ≤ r X) (hd : ∀ X, |d X| ≤ μ * r X) (hd0 : ∀ X, ¬Sm X → d X = 0)
    (hde : d ∅ = 0)
    (hdm : ∀ X, (d X : ℂ) • 1 ∈ 𝒞 X) (hvw : HasWeight c v A)
    (hvw' : HasWeight c (fun X ↦ X.card * v X) A) (hrw : HasWeight c r ρ)
    (hrw' : HasWeight c (fun X ↦ X.card * r X) ρ) (hA0 : 0 ≤ A) (hA : A ≤ θ / 32) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ θ / 32) (hK : ∀ X, K X ∈ 𝒞 X) (hKL : ∀ X, K X * lowCut h I Λ X = K X)
    (hLK : ∀ X, lowCut h I Λ X * K X = 0) (hk0 : ∀ X, 0 ≤ k X)
    (hk : ∀ X, HasColumn (energyLabel h I X) 1 (K X) fun _ ↦ k X * J) (hkw : HasWeight c k u)
    (hu : 0 ≤ u) :
    ∃ (S L Oa Oq : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (o l : Finset 𝔼 → ℝ)
      (ta tq : Finset 𝔼 → B → ℝ),
      IsCreatorPair ω h I J θ a q Sm Λ 𝒞 V K d hJ (mul_pos hθ hJ) c (4 * (u * J)) Oa Oq ta tq ∧
      S = pairGenerator Oa Oq ∧ L = pairTerms h I a q Sm V d Oa Oq ∧
      (∀ X, S X ∈ 𝒞 X) ∧ (∀ X, star (S X) = -S X) ∧ (∀ X, 0 ≤ o X) ∧
      (∀ X, HasRaise h I J X (S X) (o X)) ∧ HasWeight c o (24 * u / θ) ∧
      (∀ X, L X ∈ 𝒞 X) ∧ (∀ X, L X * lowCut h I Λ X = L X) ∧ (∀ X, 0 ≤ l X) ∧
      (∀ X, HasColumn (energyLabel h I X) 1 (L X) fun _ ↦ l X * J) ∧ HasWeight c l (2 * u) ∧
      HasEnergyCommutator (fun x ↦ ∑ b, ω b * h b x) (∑ X, S X)
        (∑ X, -(K X - L X + star (K X - L X))) ∧
      ∀ Z, (commFamily S (withShift h I q V d) Z + (L Z + star (L Z))) * lowCut h I Λ Z = 0 := by
  have hθJ : 0 < θ * J := mul_pos hθ hJ
  have hnpos := hp.nonneg
  let W := withShift h I q V d
  have hdP : ∀ X, (d X : ℂ) • vacCut h I q X ∈ 𝒞 X := fun X ↦ by
    have h1 := h𝒞.vacCut_mul_mem q (hdm X)
    rwa [mul_smul_comm, mul_one] at h1
  have hWm : ∀ X, W X ∈ 𝒞 X := fun X ↦ Submodule.add_mem _ (hV.mem X) (hdP X)
  -- the empty set does not contribute
  have hlow0 : lowCut h I Λ ∅ = 1 := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    refine lowCut_apply_of_mem (hp.mem_a ∅ ?_) ψ
    funext b
    have h1 : ¬I b ⊆ ∅ := fun h0 ↦ Finset.not_nonempty_empty ((hI b).mono h0)
    rw [energyLabel, energyLabel, ite_eq_right h1, ite_eq_right h1]
  have hK0 : K ∅ = 0 := by have h1 := hLK ∅; rwa [hlow0, one_mul] at h1
  have hV0 : V ∅ = 0 := by have h1 := hVL ∅; rwa [hlow0, mul_one] at h1
  -- the diagonal terms do not lead to low configurations
  have hLV : ∀ X, lowCut h I Λ X * V X = 0 := fun X ↦ by
    have h1 := congrArg star (hVL X)
    rwa [star_mul, IsVacuumPair.star_lowCut, (hVs X).star_eq, star_zero] at h1
  have hcomm : ∀ (p : 𝔼 → κ) (X Z : Finset 𝔼),
      lowCut h I Λ Z * vacCut h I p X = vacCut h I p X * lowCut h I Λ Z := fun p X Z ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change lowCut h I Λ Z (labelCut _ _ ψ) x = labelCut _ _ (lowCut h I Λ Z ψ) x
    by_cases hx : energyLabel h I Z x ∈ Λ Z
    · rw [lowCut_apply_of_mem hx, labelCut_apply, labelCut_apply, lowCut_apply_of_mem hx]
    · rw [lowCut_apply_of_notMem hx, labelCut_apply, lowCut_apply_of_notMem hx, ite_self]
  -- the sets that are not in the class do not contribute
  have hdS : ∀ X ∉ 𝒮, d X = 0 := fun X hX ↦ h𝒞.eq_zero_of_notMem hX (hdm X)
  have hWS : ∀ X ∉ 𝒮, W X = 0 := fun X hX ↦ h𝒞.eq_zero X hX _ (hWm X)
  have hΛW : ∀ X Y (e : ℂ), (X ∩ Y).Nonempty → (Y ∉ 𝒮 → e = 0) →
      ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, lowCut h I Λ X * T = 0 →
        lowCut h I Λ (X ∪ Y) * ((W Y - e • 1) * T) = 0 := fun X Y e hXY he T hT ↦ by
    by_cases hX : X ∈ 𝒮
    swap
    · rw [hp.lowCut_of_notMem hX, one_mul] at hT
      rw [hT, mul_zero, mul_zero]
    by_cases hY : Y ∈ 𝒮
    swap
    · rw [hWS Y hY, he hY, zero_smul, sub_zero, zero_mul, mul_zero]
    have hU := h𝒞.union_mem X hX Y hY hXY
    have h1 := hp.lowCut_mul_eq_zero hU (Finset.subset_union_right (s₁ := X)) (hLV Y)
    have h2 := hp.lowCut_mul_eq_zero hU (Finset.subset_union_left (s₂ := Y)) hT
    change lowCut h I Λ (X ∪ Y) * ((V Y + (d Y : ℂ) • vacCut h I q Y - e • 1) * T) = 0
    rw [sub_mul, add_mul, mul_sub, mul_add, ← mul_assoc, h1, zero_mul, zero_add, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc, hcomm, mul_assoc, h2, mul_zero, smul_zero, smul_mul_assoc,
      one_mul, mul_smul_comm, h2, smul_zero, sub_zero]
  -- the creators from the two vacua
  have hinvm : ∀ (p : 𝔼 → κ) (J' : ℝ) (hJ' : 0 < J') Z, ∀ T ∈ 𝒞 Z,
      invChange ω h I p Z J' hJ' * T ∈ 𝒞 Z := fun p J' hJ' Z T hT ↦
    h𝒞.diagonal_mul Z T hT _ (fun l ↦ ((max (weightedEnergy ω l -
      weightedEnergy ω (energyLabel h I Z p))
      (J' / 2))⁻¹ : ℝ)) fun ψ x ↦ invChange_apply hJ' ψ x
  -- the equation for the vacuum
  have hWe : W ∅ = 0 := by
    change V ∅ + (d ∅ : ℂ) • _ = 0
    rw [hV0, hde, Complex.ofReal_zero, zero_smul, add_zero]
  have hv0 := hV.nonneg
  have hva0 : ∀ Y, 0 ≤ v Y / θ + r Y / θ := fun Y ↦
    add_nonneg (div_nonneg (hv0 Y) hθ.le) (div_nonneg (hr Y) hθ.le)
  have hρ1 : ρ ≤ 1 / 32 := hρ.trans (by linarith)
  have hρθ : ρ / θ ≤ 1 / 32 := by rw [div_le_iff₀ hθ]; linarith
  have hρθ0 : 0 ≤ ρ / θ := div_nonneg hρ0 hθ.le
  have hAθ : A / θ ≤ 1 / 32 := by rw [div_le_iff₀ hθ]; linarith
  have hAθ0 : 0 ≤ A / θ := div_nonneg hA0 hθ.le
  have hwa : HasWeight c (fun Y ↦ v Y / θ + r Y / θ) (A / θ + ρ / θ) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw.const_mul (r := θ⁻¹) (by positivity)).add
        (hrw.const_mul (r := θ⁻¹) (by positivity))) e).trans (le_of_eq ?_))
    · ring
    · ring
  have hwa' : HasWeight c (fun Y ↦ Y.card * (v Y / θ + r Y / θ)) (A / θ + ρ / θ) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw'.const_mul (r := θ⁻¹) (by positivity)).add
        (hrw'.const_mul (r := θ⁻¹) (by positivity))) e).trans (le_of_eq ?_))
    · ring
    · ring
  have huJ : 0 ≤ u * J := mul_nonneg hu hJ.le
  have hkJ : ∀ e, ∑ Z with e ∈ Z, Real.exp (c * Z.card) * (k Z * J) ≤ u * J := fun e ↦ by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hkw e) hJ.le)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ ↦ by ring
  have hKP : ∀ (p : 𝔼 → κ) X, lowCut h I Λ X * (K X * vacCut h I p X) = 0 := fun p X ↦ by
    rw [← mul_assoc, hLK, zero_mul]
  have hKPm : ∀ (p : 𝔼 → κ) X, K X * vacCut h I p X ∈ 𝒞 X := fun p X ↦
    h𝒞.mul_vacCut_mem p (hK X)
  have hea : ∀ X l, excess ω h I a X l = weightedEnergy ω l := hp.excess_eq
  have hEa : ∀ X, weightedEnergy ω (energyLabel h I X a) = 0 := fun X ↦ by
    rw [hp.label_zero]; simp [weightedEnergy]
  have hgapa : ∀ X x, energyLabel h I X x ∉ Λ X →
      θ * J ≤ excess ω h I a X (energyLabel h I X x) := fun X x hx ↦ by
    rw [hea]; exact hp.gap X x hx
  have hcha : ∀ X, ∀ A ∈ 𝒞 X, A * vacCut h I a X = A → ∀ ψ x, A ψ x ≠ 0 →
      energyLabel h I X x ∉ Λ X → excess ω h I a X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) -
          weightedEnergy ω (energyLabel h I X a)) := fun X _ _ _ _ x _ _ ↦ by
    rw [hea, hEa]
    linarith [weightedEnergy_nonneg (ω := ω) (energyLabel h I X x)]
  have hWcol : ∀ Y, HasColumn (energyLabel h I Y) 1 (W Y)
      fun l ↦ (v Y / θ + r Y / θ) * excess ω h I a Y l + 0 := fun Y ↦ by
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · rw [hWe]
      refine HasColumn.zero fun l ↦ ?_
      have := excess_nonneg (ω := ω) (h := h) (I := I) (p := a) (X := ∅) l
      have := hva0 ∅
      positivity
    · by_cases hYS : Y ∈ 𝒮
      swap
      · rw [hWS Y hYS]
        refine HasColumn.zero fun l ↦ ?_
        have := excess_nonneg (ω := ω) (h := h) (I := I) (p := a) (X := Y) l
        have := hva0 Y
        positivity
      simp only [hea]
      exact hasColumn_withShift hp hJ hθ hθ1 hYS hY (hv0 Y) (hr Y) (hV.column Y) (hVL Y) (hd Y) hμ
        (hd0 Y)
  obtain ⟨Oa, ta, hOam, hOac, hLOa, hOaw, hOae, hOal⟩ := exists_linear_solutionAt (h := h) (I := I)
    (p := a) (Sm := fun _ ↦ True) (Λ := Λ) (V := W) (K := fun X ↦ K X * vacCut h I a X)
    (v := fun Y ↦ v Y / θ + r Y / θ) (w := fun _ ↦ 0) (k := fun X ↦ k X * J) (a := A / θ + ρ / θ)
    (a' := A / θ + ρ / θ) (n := u * J) (W := 0) (q := 0) (w₁ := 0) hc hθJ hI (fun _ _ _ _ ↦ trivial)
    hgapa (fun Y ↦ h𝒞.admissible Y _ (hWm Y)) hva0 (fun _ ↦ le_rfl) (fun Y _ ↦ hWcol Y)
    (fun X Y hXY _ T hT ↦ by simpa using hΛW X Y 0 hXY (fun _ ↦ rfl) T hT) hwa hwa' (by positivity)
    (fun e ↦ by simp) le_rfl (fun X _ ↦ by simp) (fun e ↦ by simp) (by linarith) 𝒞 hcha
    h𝒞.isClosed
    h𝒞.admissible (hinvm a _ hθJ)
    (fun X Y hXY T hT ↦ h𝒞.mul_vacCut_mem a (by
      rw [Finset.union_comm]
      exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hWm Y) _ hT))
    (hKPm a) (fun X ↦ by rw [mul_assoc, vacCut_mul_self]) (hKP a)
    (fun X ↦ hasColumn_mul_vacCut (p := a) (hk X)) hkJ huJ
  -- the equation for the false vacuum
  let W' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun Y ↦ W Y - (d Y : ℂ) • 1
  let Λ' : Finset 𝔼 → Set (B → ℝ) := fun X ↦ if Sm X then Λ X else Set.univ
  have hΛs : ∀ X, Sm X → lowCut h I Λ' X = lowCut h I Λ X := fun X hX ↦ by
    have h1 : Λ' X = Λ X := ite_eq_left hX
    rw [lowCut, lowCut, h1]
  have hΛn : ∀ X, ¬Sm X → lowCut h I Λ' X = 1 := fun X hX ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    refine lowCut_apply_of_mem ?_ ψ
    change _ ∈ (if Sm X then Λ X else Set.univ)
    rw [ite_eq_right hX]; trivial
  have hΛ'mem : ∀ X x, energyLabel h I X x ∉ Λ' X → Sm X ∧ energyLabel h I X x ∉ Λ X :=
    fun X x hx ↦ by
    change _ ∉ (if Sm X then Λ X else Set.univ) at hx
    by_cases hX : Sm X
    · rw [ite_eq_left hX] at hx; exact ⟨hX, hx⟩
    · rw [ite_eq_right hX] at hx; exact absurd (Set.mem_univ _) hx
  let Kq : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    if Sm X then K X * vacCut h I q X else 0
  have hW'm : ∀ X, W' X ∈ 𝒞 X := fun X ↦ Submodule.sub_mem _ (hWm X) (hdm X)
  have hchq : ∀ X, ∀ A ∈ 𝒞 X, A * vacCut h I q X = A → ∀ ψ x, A ψ x ≠ 0 →
      energyLabel h I X x ∉ Λ' X → excess ω h I q X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) -
          weightedEnergy ω (energyLabel h I X q)) := fun X A hA hAq ψ x hψ hx ↦
    h𝒞.change X (hΛ'mem X x hx).1 A hA hAq ψ x hψ fun h0 ↦ (hΛ'mem X x hx).2 (hp.mem_a X h0)
  have hvq0 : ∀ Y, 0 ≤ 2 * v Y + r Y / θ := fun Y ↦
    add_nonneg (mul_nonneg zero_le_two (hv0 Y)) (div_nonneg (hr Y) hθ.le)
  have hW'col : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (W' Y)
      fun l ↦ (2 * v Y + r Y / θ) * excess ω h I q Y l + 0 := fun Y hY ↦ by
    by_cases h0 : Y ∈ 𝒮 ∧ Y.Nonempty
    · exact hasColumn_fromShift hp hJ hθ hθ1 hμ h0.1 h0.2 hY (hv0 Y) (hr Y) (hV.column Y) (hVL Y)
        (hd Y)
    · have h1 : W' Y = 0 := by
        change W Y - (d Y : ℂ) • 1 = 0
        by_cases h2 : Y ∈ 𝒮
        · rw [Finset.not_nonempty_iff_eq_empty.1 fun h3 ↦ h0 ⟨h2, h3⟩, hWe, hde,
            Complex.ofReal_zero, zero_smul, sub_zero]
        · rw [hWS Y h2, hdS Y h2, Complex.ofReal_zero, zero_smul, sub_zero]
      rw [h1]
      refine HasColumn.zero fun l ↦ ?_
      have := excess_nonneg (ω := ω) (h := h) (I := I) (p := q) (X := Y) l
      have := hvq0 Y
      positivity
  have hvqw : HasWeight c (fun Y ↦ 2 * v Y + r Y / θ) (2 * A + ρ / θ) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw.const_mul (r := 2) zero_le_two).add
        (hrw.const_mul (r := θ⁻¹) (by positivity))) e).trans (le_of_eq ?_))
    · ring
    · ring
  have hvqw' : HasWeight c (fun Y ↦ Y.card * (2 * v Y + r Y / θ)) (2 * A + ρ / θ) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw'.const_mul (r := 2) zero_le_two).add
        (hrw'.const_mul (r := θ⁻¹) (by positivity))) e).trans (le_of_eq ?_))
    · ring
    · ring
  obtain ⟨Oq, tq, hOqm, hOqc, hLOq, hOqw, hOqe, hOql⟩ := exists_linear_solutionAt (h := h) (I := I)
    (p := q) (Sm := Sm) (Λ := Λ') (V := W') (K := Kq)
    (v := fun Y ↦ 2 * v Y + r Y / θ) (w := fun _ ↦ 0) (k := fun X ↦ k X * J)
    (a := 2 * A + ρ / θ) (a' := 2 * A + ρ / θ) (n := u * J) (W := 0) (q := 0) (w₁ := 0) hc hJ hI
    hp.small_mono (fun X x hx ↦ hp.gap_small X x (hΛ'mem X x hx).1 (hΛ'mem X x hx).2)
    (fun Y ↦ h𝒞.admissible Y _ (hW'm Y)) hvq0 (fun _ ↦ le_rfl) hW'col
    (fun X Y hne hXY T hT ↦ by
      have h1 := hp.small_mono X _ (Finset.subset_union_left (s₂ := Y)) hXY
      rw [hΛs _ hXY]
      rw [hΛs _ h1] at hT
      exact hΛW X Y _ hne (fun hY ↦ by rw [hdS Y hY, Complex.ofReal_zero]) T hT)
    hvqw hvqw' (by positivity) (fun e ↦ by simp) le_rfl (fun X _ ↦ by simp) (fun e ↦ by simp)
    (by linarith) 𝒞 hchq h𝒞.isClosed
    h𝒞.admissible (hinvm q _ hJ)
    (fun X Y hXY T hT ↦ h𝒞.mul_vacCut_mem q (by
      rw [Finset.union_comm]
      exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hW'm Y) _ hT))
    (fun X ↦ by
      change (if Sm X then K X * vacCut h I q X else 0) ∈ _
      split_ifs
      exacts [hKPm q X, Submodule.zero_mem _])
    (fun X ↦ by
      change (if Sm X then K X * vacCut h I q X else 0) * _ = if Sm X then _ else 0
      split_ifs
      · rw [mul_assoc, vacCut_mul_self]
      · exact zero_mul _)
    (fun X ↦ by
      change _ * (if Sm X then K X * vacCut h I q X else 0) = 0
      split_ifs with hX
      · rw [hΛs X hX]; exact hKP q X
      · exact mul_zero _)
    (fun X ↦ by
      change HasColumn _ 1 (if Sm X then K X * vacCut h I q X else 0) _
      split_ifs
      · exact hasColumn_mul_vacCut (p := q) (hk X)
      · exact HasColumn.zero fun _ ↦ mul_nonneg (hk0 X) hJ.le) hkJ huJ
  have hOq0 : ∀ X, ¬Sm X → Oq X = 0 := fun X hX ↦ by
    have h1 := hLOq X
    rwa [hΛn X hX, one_mul] at h1
  have hLOq' : ∀ X, lowCut h I Λ X * Oq X = 0 := fun X ↦ by
    by_cases hX : Sm X
    · rw [← hΛs X hX]; exact hLOq X
    · rw [hOq0 X hX, mul_zero]
  -- the terms of the equations
  let La := linearTermAt h I a (fun _ ↦ True) W Oa
  let Lq := linearTermAt h I q Sm W' Oq
  have hLqs : ∀ Z, ¬Sm Z → Lq Z = 0 := fun Z hZ ↦
    Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ hZ h0.2.2
  have hLe : La ∅ = 0 ∧ Lq ∅ = 0 := by
    constructor <;> refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦
      ite_eq_right fun h0 ↦ ?_
    all_goals
      have h1 := h0.2.1.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
      rw [h0.1] at h1
      exact Finset.not_nonempty_empty h1
  have hLaP : ∀ Z, La Z * vacCut h I a Z = La Z := linearTermAt_mul_vacCut W Oa
  have hLqP : ∀ Z, Lq Z * vacCut h I q Z = Lq Z := linearTermAt_mul_vacCut W' Oq
  have hLLa : ∀ Z, lowCut h I Λ Z * La Z = 0 :=
    lowCut_mul_linearTermAt (fun X Y hXY _ T hT ↦ by
      simpa using hΛW X Y 0 hXY (fun _ ↦ rfl) T hT) hLOa
  have hLLq : ∀ Z, lowCut h I Λ Z * Lq Z = 0 :=
    lowCut_mul_linearTermAt (fun X Y hXY _ T hT ↦ hΛW X Y _ hXY
      (fun hY ↦ by rw [hdS Y hY, Complex.ofReal_zero]) T hT) hLOq'
  -- the sizes
  have hta : ∀ X b, 0 ≤ ta X b := fun X b ↦ (hOac X).nonneg b
  have htq : ∀ X b, 0 ≤ tq X b := fun X b ↦ (hOqc X).nonneg b
  let za := linearSizeAt I (fun _ ↦ True) (θ * J) (fun Y ↦ v Y / θ + r Y / θ) (fun _ ↦ 0) ta
  let zq := linearSizeAt I Sm J (fun Y ↦ 2 * v Y + r Y / θ) (fun _ ↦ 0) tq
  have hLac : ∀ Z, HasColumn (energyLabel h I Z) 1 (La Z) fun _ ↦ za Z :=
    hasColumn_linearTermAt hθJ (fun Y ↦ h𝒞.admissible Y _ (hWm Y)) hva0 (fun _ ↦ le_rfl)
      (fun _ _ _ _ ↦ trivial) (fun Y _ ↦ hWcol Y) hgapa hOac hLOa
  have hLqc : ∀ Z, HasColumn (energyLabel h I Z) 1 (Lq Z) fun _ ↦ zq Z :=
    hasColumn_linearTermAt hJ (fun Y ↦ h𝒞.admissible Y _ (hW'm Y)) hvq0 (fun _ ↦ le_rfl)
      hp.small_mono hW'col
      (fun X x hx ↦ hp.gap_small X x (hΛ'mem X x hx).1 (hΛ'mem X x hx).2) hOqc hLOq
  have hza0 : ∀ Z, 0 ≤ za Z := fun Z ↦ (hLac Z).nonneg 0
  have hzq0 : ∀ Z, 0 ≤ zq Z := fun Z ↦ (hLqc Z).nonneg 0
  have hzaw : HasWeight c za (u * J) := fun e ↦ by
    refine (sum_linearSizeAt_le hc hθJ hI hva0 (fun _ ↦ le_rfl) hta hwa hwa' hOaw (by positivity)
      (by positivity) le_rfl (W := 0) (w₁ := 0) (fun e ↦ by simp) (fun X _ ↦ by simp)
      (fun e ↦ by simp) (fun _ _ _ _ ↦ trivial) e).trans ?_
    have h1 : A / θ + ρ / θ + (A / θ + ρ / θ) + 0 + 0 ≤ 1 / 4 := by linarith
    calc _ ≤ 1 / 4 * (4 * (u * J)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = u * J := by ring
  have hzqw : HasWeight c zq (u * J) := fun e ↦ by
    refine (sum_linearSizeAt_le hc hJ hI hvq0 (fun _ ↦ le_rfl) htq hvqw hvqw' hOqw (by positivity)
      (by positivity) le_rfl (W := 0) (w₁ := 0) (fun e ↦ by simp) (fun X _ ↦ by simp)
      (fun e ↦ by simp) hp.small_mono e).trans ?_
    have h1 : 2 * A + ρ / θ + (2 * A + ρ / θ) + 0 + 0 ≤ 1 / 4 := by linarith
    calc _ ≤ 1 / 4 * (4 * (u * J)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = u * J := by ring
  have hsa0 : ∀ X, 0 ≤ ∑ b, ta X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ hta X b
  have hsq0 : ∀ X, 0 ≤ ∑ b, tq X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ htq X b
  let oa : Finset 𝔼 → ℝ := fun X ↦ 3 * ((∑ b, ta X b) / (θ * J))
  let oq : Finset 𝔼 → ℝ := fun X ↦ 3 * ((∑ b, tq X b) / J)
  have hoa0 : ∀ X, 0 ≤ oa X := fun X ↦ by have := hsa0 X; positivity
  have hoq0 : ∀ X, 0 ≤ oq X := fun X ↦ by have := hsq0 X; positivity
  have hθJJ : θ * J ≤ J := by nlinarith
  have hRa : ∀ X, HasRaise h I J X (Oa X - star (Oa X)) (oa X) := fun X ↦ by
    have h1 := (hOac X).hasRaise (hLOa X) hθJ (hgapa X) fun x ↦ by
      rw [hea]; linarith [labelEnergy_le_weightedEnergy hp.one_le (energyLabel h I X x)]
    exact ⟨h1.column, h1.energy.mono fun l ↦
      mul_le_mul_of_nonneg_left (max_le_max le_rfl hθJJ) (hoa0 X)⟩
  have hRq : ∀ X, HasRaise h I J X (Oq X - star (Oq X)) (oq X) := fun X ↦ by
    by_cases hX : Sm X
    · exact (hOqc X).hasRaise (hLOq' X) hJ (fun x hx ↦ hp.gap_small X x hX hx) fun x ↦
        hp.cap_small X hX _
    · rw [hOq0 X hX, star_zero, sub_zero]
      exact ⟨HasColumn.zero fun _ ↦ hoq0 X, HasColumn.zero fun l ↦
        mul_nonneg (hoq0 X) (hJ.le.trans (le_max_right _ _))⟩
  -- the operators
  let S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    (Oa X - star (Oa X)) + (Oq X - star (Oq X))
  let L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦ La X + Lq X
  have hlinm : ∀ (p : 𝔼 → κ) (Sm' : Finset 𝔼 → Prop) (T O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ]
      ConfigL2 𝔼 κ), (∀ X, T X ∈ 𝒞 X) → (∀ X, O X ∈ 𝒞 X) → ∀ Z,
        linearTermAt h I p Sm' T O Z ∈ 𝒞 Z := fun p Sm' T O hT hO Z ↦ by
    refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
    split_ifs with h1
    · obtain ⟨rfl, h2, -⟩ := h1
      refine h𝒞.mul_vacCut_mem p ?_
      rw [Finset.union_comm]
      exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hT Y) _ (hO X)
    · exact Submodule.zero_mem _
  -- products with the projections on the vacua
  have hPlow : ∀ (p : 𝔼 → κ) (X : Finset 𝔼), (p = a ∨ p = q ∧ Sm X) →
      lowCut h I Λ X * vacCut h I p X = vacCut h I p X := by
    rintro p X (rfl | ⟨rfl, hX⟩)
    exacts [hp.lowCut_mul_vacCut, hp.lowCut_mul_vacCut_small hX]
  have hstarO : ∀ (X : Finset 𝔼) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), lowCut h I Λ X * O = 0 →
      star O * lowCut h I Λ X = 0 := fun X O hO ↦ by
    have h1 := congrArg star hO
    rwa [star_mul, IsVacuumPair.star_lowCut, star_zero] at h1
  refine ⟨S, L, Oa, Oq, fun X ↦ oa X + oq X, fun X ↦ (za X + zq X) / J, ta, tq,
    ⟨hOam, hOqm, hOac, hOqc, hLOa, hLOq', hOq0, hOaw, hOqw, hOae, hOqe⟩, rfl, rfl,
    fun X ↦ ?_, fun X ↦ ?_,
    fun X ↦ add_nonneg (hoa0 X) (hoq0 X), fun X ↦ ⟨?_, ?_⟩, fun e ↦ ?_, fun X ↦
      Submodule.add_mem _ (hlinm a _ W Oa hWm hOam X) (hlinm q _ W' Oq hW'm hOqm X), fun X ↦ ?_,
    fun X ↦ div_nonneg (add_nonneg (hza0 X) (hzq0 X)) hJ.le, fun X ↦ ?_, fun e ↦ ?_, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.sub_mem _ (hOam X) (h𝒞.star_mem X _ (hOam X)))
      (Submodule.sub_mem _ (hOqm X) (h𝒞.star_mem X _ (hOqm X)))
  · simp only [S, star_add, star_sub, star_star]
    abel
  · exact HasColumn.add (hRa X).column (hRq X).column fun _ ↦ zero_le_one
  · exact (HasColumn.add (hRa X).energy (hRq X).energy labelEnergy_nonneg).mono
      fun l ↦ le_of_eq (add_mul _ _ _).symm
  · -- the size of the generator
    have h1 : ∑ X with e ∈ X, Real.exp (c * X.card) * (oa X + oq X) =
        3 / (θ * J) * ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, ta X b +
          3 / J * ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, tq X b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      simp only [oa, oq]
      ring
    rw [h1]
    have h2 : 3 / (θ * J) * (4 * (u * J)) = 12 * u / θ := by field_simp; ring
    have h3 : 3 / J * (4 * (u * J)) = 12 * u := by field_simp; ring
    have h4 : 12 * u ≤ 12 * u / θ := by rw [le_div_iff₀ hθ]; nlinarith
    have h5 : 24 * u / θ = 12 * u / θ + 12 * u / θ := by ring
    rw [h5]
    refine add_le_add ?_ ?_
    · rw [← h2]; exact mul_le_mul_of_nonneg_left (hOaw e) (by positivity)
    · refine le_trans ?_ h4
      rw [← h3]; exact mul_le_mul_of_nonneg_left (hOqw e) (by positivity)
  · -- the initial configurations of the terms
    rcases X.eq_empty_or_nonempty with rfl | hX
    · rw [hlow0, mul_one]
    · have h1 : La X * lowCut h I Λ X = La X := by
        have h2 := congrArg star (hPlow a X (.inl rfl))
        rw [star_mul, star_vacCut, IsVacuumPair.star_lowCut] at h2
        rw [← hLaP X, mul_assoc, h2]
      have h3 : Lq X * lowCut h I Λ X = Lq X := by
        by_cases hS : Sm X
        · have h2 := congrArg star (hPlow q X (.inr ⟨rfl, hS⟩))
          rw [star_mul, star_vacCut, IsVacuumPair.star_lowCut] at h2
          rw [← hLqP X, mul_assoc, h2]
        · rw [hLqs X hS, zero_mul]
      rw [add_mul, h1, h3]
  · refine (HasColumn.add (hLac X) (hLqc X) fun _ ↦ zero_le_one).mono fun _ ↦ le_of_eq ?_
    field_simp
  · have h1 : ∑ X with e ∈ X, Real.exp (c * X.card) * ((za X + zq X) / J) =
        J⁻¹ * (∑ X with e ∈ X, Real.exp (c * X.card) * za X +
          ∑ X with e ∈ X, Real.exp (c * X.card) * zq X) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by ring
    rw [h1]
    calc _ ≤ J⁻¹ * (u * J + u * J) :=
          mul_le_mul_of_nonneg_left (add_le_add (hzaw e) (hzqw e)) (by positivity)
      _ = 2 * u := by field_simp; ring
  · -- the commutator with the energy
    have hω0 : ∀ b, 0 ≤ ω b := fun b ↦ zero_le_one.trans (hp.one_le b)
    refine HasEnergyCommutator.sum _ fun X _ ↦ ?_
    have h1 : HasEnergyCommutator (fun x ↦ ∑ b, ω b * h b x) (Oa X - star (Oa X))
        (-(K X * vacCut h I a X - La X + star (K X * vacCut h I a X - La X))) :=
      hasEnergyCommutator_creatorAt (h𝒞.admissible X _ (hOam X)) (hOac X).mul_vac hnpos hω0
        (change_mul_apply hθJ (hOae X) (hOal X) (hgapa X) (hcha X _
          (Submodule.sub_mem _ (hKPm a X) (hlinm a _ W Oa hWm hOam X))
          (by rw [sub_mul, mul_assoc, vacCut_mul_self, hLaP])))
    have h2 : HasEnergyCommutator (fun x ↦ ∑ b, ω b * h b x) (Oq X - star (Oq X))
        (-(Kq X - Lq X + star (Kq X - Lq X))) :=
      hasEnergyCommutator_creatorAt (h𝒞.admissible X _ (hOqm X)) (hOqc X).mul_vac hnpos hω0
        (change_mul_apply hJ (hOqe X) (hOql X)
          (fun x hx ↦ hp.gap_small X x (hΛ'mem X x hx).1 (hΛ'mem X x hx).2)
          (hchq X _ (Submodule.sub_mem _ (by
            change (if Sm X then K X * vacCut h I q X else 0) ∈ _
            split_ifs
            exacts [hKPm q X, Submodule.zero_mem _]) (hlinm q _ W' Oq hW'm hOqm X)) (by
              rw [sub_mul, hLqP]
              congr 1
              change (if Sm X then K X * vacCut h I q X else 0) * _ = if Sm X then _ else 0
              split_ifs
              · rw [mul_assoc, vacCut_mul_self]
              · exact zero_mul _)))
    have h3 : K X = K X * vacCut h I a X + Kq X := by
      rcases X.eq_empty_or_nonempty with rfl | hX
      · change K ∅ = K ∅ * _ + if Sm ∅ then K ∅ * _ else 0
        rw [hK0]; simp
      · by_cases hXS : X ∈ 𝒮
        swap
        · have h0 : K X = 0 := h𝒞.eq_zero X hXS _ (hK X)
          change _ = _ + if Sm X then K X * vacCut h I q X else 0
          rw [h0, zero_mul, zero_mul, ite_self, add_zero]
        conv_lhs => rw [← hKL X, hp.lowCut_eq hXS hX, mul_add]
        change _ = _ + if Sm X then K X * vacCut h I q X else 0
        split_ifs
        · rfl
        · rw [mul_zero]
    have h4 : -(K X - L X + star (K X - L X)) =
        -(K X * vacCut h I a X - La X + star (K X * vacCut h I a X - La X)) +
          -(Kq X - Lq X + star (Kq X - Lq X)) := by
      conv_lhs => rw [h3]
      simp only [L, star_sub, star_add]
      abel
    rw [h4]
    exact h1.add h2
  · -- the terms of first order
    intro Z
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · have h1 : commFamily S W ∅ = 0 := by
        refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
        have h2 := h0.2.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
        rw [h0.1] at h2
        exact Finset.not_nonempty_empty h2
      change (commFamily S W ∅ + (La ∅ + Lq ∅ + star (La ∅ + Lq ∅))) * _ = 0
      rw [h1, hLe.1, hLe.2]
      simp
    by_cases hZS : Z ∈ 𝒮
    swap
    · -- a set that is not in the class
      have hSm' : ∀ X, S X ∈ 𝒞 X := fun X ↦
        Submodule.add_mem _ (Submodule.sub_mem _ (hOam X) (h𝒞.star_mem X _ (hOam X)))
          (Submodule.sub_mem _ (hOqm X) (h𝒞.star_mem X _ (hOqm X)))
      have h1 : L Z = 0 := h𝒞.eq_zero Z hZS _
        (Submodule.add_mem _ (hlinm a _ W Oa hWm hOam Z) (hlinm q _ W' Oq hW'm hOqm Z))
      have h2 : commFamily S W Z = 0 := by
        refine h𝒞.eq_zero Z hZS _ (Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_)
        split_ifs with hXY
        · obtain ⟨rfl, hXY⟩ := hXY
          refine Submodule.sub_mem _ (h𝒞.mul_mem X Y hXY _ (hSm' X) _ (hWm Y)) ?_
          rw [Finset.union_comm]
          exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hWm Y) _ (hSm' X)
        · exact Submodule.zero_mem _
      change (commFamily S W Z + (L Z + star (L Z))) * _ = 0
      rw [h1, h2, star_zero, add_zero, add_zero, zero_mul]
    -- the terms on one of the vacua
    have hWP : ∀ Y ⊆ Z, Y.Nonempty → W Y * vacCut h I a Z = 0 := fun Y hYZ hY ↦ by
      by_cases hYS : Y ∈ 𝒮
      swap
      · rw [hWS Y hYS, zero_mul]
      rw [← vacCut_mul_vacCut hYZ, ← mul_assoc]
      have h1 : W Y * vacCut h I a Y = 0 := by
        change (V Y + (d Y : ℂ) • vacCut h I q Y) * _ = 0
        rw [add_mul, ← hPlow a Y (.inl rfl), ← mul_assoc, hVL, zero_mul, zero_add,
          hPlow a Y (.inl rfl), smul_mul_assoc, hp.vacCut_mul_vacCut_ne' hYS hY, smul_zero]
      rw [h1, zero_mul]
    have hWQ : ∀ Y ⊆ Z, Sm Z → W Y * vacCut h I q Z = (d Y : ℂ) • vacCut h I q Z :=
      fun Y hYZ hS ↦ by
      have hY := hp.small_mono Y Z hYZ hS
      have h1 : W Y * vacCut h I q Y = (d Y : ℂ) • vacCut h I q Y := by
        change (V Y + (d Y : ℂ) • vacCut h I q Y) * _ = _
        have h2 : V Y * vacCut h I q Y = 0 := by
          rw [← hPlow q Y (.inr ⟨rfl, hY⟩), ← mul_assoc, hVL, zero_mul]
        rw [add_mul, h2, zero_add, smul_mul_assoc, vacCut_mul_self]
      rw [← vacCut_mul_vacCut hYZ, ← mul_assoc, h1, smul_mul_assoc]
    have hSP : ∀ X ⊆ Z, X.Nonempty → S X * vacCut h I a Z = Oa X * vacCut h I a Z :=
      fun X hXZ hX ↦ by
      rw [← vacCut_mul_vacCut hXZ, ← mul_assoc, ← mul_assoc]
      congr 1
      have h1 : star (Oa X) * vacCut h I a X = 0 := by
        rw [← hPlow a X (.inl rfl), ← mul_assoc, hstarO X _ (hLOa X), zero_mul]
      have h2 : star (Oq X) * vacCut h I a X = 0 := by
        rw [← hPlow a X (.inl rfl), ← mul_assoc, hstarO X _ (hLOq' X), zero_mul]
      have h3 : Oq X * vacCut h I a X = 0 := by
        by_cases hXS : X ∈ 𝒮
        · rw [← (hOqc X).mul_vac, mul_assoc, hp.vacCut_mul_vacCut_ne' hXS hX, mul_zero]
        · rw [h𝒞.eq_zero X hXS _ (hOqm X), zero_mul]
      change (Oa X - star (Oa X) + (Oq X - star (Oq X))) * _ = _
      rw [add_mul, sub_mul, sub_mul, h1, h2, h3, sub_zero, sub_zero, add_zero]
    have hSQ : ∀ X ⊆ Z, X.Nonempty → Sm Z → S X * vacCut h I q Z = Oq X * vacCut h I q Z :=
      fun X hXZ hX hS ↦ by
      have hXs := hp.small_mono X Z hXZ hS
      rw [← vacCut_mul_vacCut hXZ, ← mul_assoc, ← mul_assoc]
      congr 1
      have h1 : star (Oa X) * vacCut h I q X = 0 := by
        rw [← hPlow q X (.inr ⟨rfl, hXs⟩), ← mul_assoc, hstarO X _ (hLOa X), zero_mul]
      have h2 : star (Oq X) * vacCut h I q X = 0 := by
        rw [← hPlow q X (.inr ⟨rfl, hXs⟩), ← mul_assoc, hstarO X _ (hLOq' X), zero_mul]
      have h3 : Oa X * vacCut h I q X = 0 := by
        by_cases hXS : X ∈ 𝒮
        · rw [← (hOac X).mul_vac, mul_assoc, hp.vacCut_mul_vacCut_ne hXS hX, mul_zero]
        · rw [h𝒞.eq_zero X hXS _ (hOam X), zero_mul]
      change (Oa X - star (Oa X) + (Oq X - star (Oq X))) * _ = _
      rw [add_mul, sub_mul, sub_mul, h1, h2, h3, sub_zero, sub_zero, zero_add]
    have hca : commFamily S W Z * vacCut h I a Z = -La Z := by
      simp only [commFamily, La, linearTermAt]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
      · have hXZ : X ⊆ Z := hXY.1 ▸ Finset.subset_union_left
        have hYZ : Y ⊆ Z := hXY.1 ▸ Finset.subset_union_right
        rw [ite_eq_left hXY, ite_eq_left ⟨hXY.1, hXY.2, trivial⟩, sub_mul, mul_assoc,
          hWP Y hYZ (hXY.2.mono Finset.inter_subset_right), mul_zero, zero_sub, mul_assoc,
          hSP X hXZ (hXY.2.mono Finset.inter_subset_left), mul_assoc]
      · rw [ite_eq_right hXY, ite_eq_right fun h0 ↦ hXY ⟨h0.1, h0.2.1⟩, zero_mul, neg_zero]
    have hstarL : ∀ (p : 𝔼 → κ) (M : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), (p = a ∨ p = q ∧ Sm Z) →
        lowCut h I Λ Z * M = 0 → star M * vacCut h I p Z = 0 := fun p M hpZ hM ↦ by
      rw [← hPlow p Z hpZ, ← mul_assoc, hstarO Z _ hM, zero_mul]
    have hPa : (commFamily S W Z + (L Z + star (L Z))) * vacCut h I a Z = 0 := by
      have h1 : Lq Z * vacCut h I a Z = 0 := by
        rw [← hLqP Z, mul_assoc, hp.vacCut_mul_vacCut_ne' hZS hZ, mul_zero]
      rw [add_mul, add_mul, hca, hstarL a _ (.inl rfl) (by
        change _ * (La Z + Lq Z) = 0
        rw [mul_add, hLLa, hLLq, add_zero])]
      change -La Z + ((La Z + Lq Z) * _ + 0) = 0
      rw [add_mul, hLaP, h1, add_zero, add_zero, neg_add_cancel]
    rw [hp.lowCut_eq hZS hZ, mul_add]
    refine (congrArg₂ (· + ·) hPa ?_).trans (add_zero 0)
    by_cases hS : Sm Z
    swap
    · rw [ite_eq_right hS, mul_zero]
    rw [ite_eq_left hS]
    have hcq : commFamily S W Z * vacCut h I q Z = -Lq Z := by
      simp only [commFamily, Lq, linearTermAt]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
      · have hXZ : X ⊆ Z := hXY.1 ▸ Finset.subset_union_left
        have hYZ : Y ⊆ Z := hXY.1 ▸ Finset.subset_union_right
        have h1 := hSQ X hXZ (hXY.2.mono Finset.inter_subset_left) hS
        rw [ite_eq_left hXY, ite_eq_left ⟨hXY.1, hXY.2, hS⟩, sub_mul, mul_assoc,
          hWQ Y hYZ hS, mul_smul_comm, h1, mul_assoc, h1]
        change _ = -((W Y - (d Y : ℂ) • 1) * Oq X * _)
        rw [sub_mul, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_assoc]
        abel
      · rw [ite_eq_right hXY, ite_eq_right fun h0 ↦ hXY ⟨h0.1, h0.2.1⟩, zero_mul, neg_zero]
    have h1 : La Z * vacCut h I q Z = 0 := by
      rw [← hLaP Z, mul_assoc, hp.vacCut_mul_vacCut_ne hZS hZ, mul_zero]
    change (commFamily S W Z + (L Z + star (L Z))) * _ = 0
    rw [add_mul, add_mul, hcq, hstarL q _ (.inr ⟨rfl, hS⟩) (by
      change _ * (La Z + Lq Z) = 0
      rw [mul_add, hLLa, hLLq, add_zero])]
    change -Lq Z + ((La Z + Lq Z) * _ + 0) = 0
    rw [add_mul, hLqP, h1, zero_add, add_zero, neg_add_cancel]
end PatternGap

end LGT

end
