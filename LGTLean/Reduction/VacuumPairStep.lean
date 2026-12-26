/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumStage

/-!
# The steps of the block-diagonalization above a vacuum and a false vacuum

* `LGT.PatternGap.exists_stage`: a sum of local operators, almost invariant under the exchange of
  the vacuum and the false vacuum, is a constant, a stage (`LGT.PatternGap.IsPairStage`) and a
  remainder of operators on at least `n₀` sites. There is no remainder if all sets with at least
  `n₀` sites are large, that is, if the false vacuum has a high energy inside them.
* `LGT.PatternGap.IsPairStage.exists_next`: one step.
* `LGT.PatternGap.IsPairStage.exists_iterate`: finitely many steps.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J θ μ : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop}
  {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : Finset 𝔼 → (B → ℝ) → B → ℝ}
  {V K T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {d v r k τ : Finset 𝔼 → ℝ} {c A u δ : ℝ}

/-! ### Parts -/

omit [Fintype 𝔼] in
/-- The columns of the low configurations. -/
theorem IsVacuumPair.hasColumn_mul_lowCut (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J)
    {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {t : ℝ} (ht : 0 ≤ t)
    (hT0 : X ∉ 𝒮 → T = 0)     (hT : HasEnergyColumn h I J X T t) :
    HasColumn (energyLabel h I X) 1 (T * lowCut h I Λ X) fun _ ↦ t * J := by
  classical
  by_cases hS : X ∈ 𝒮
  swap
  · rw [hT0 hS, zero_mul]; exact HasColumn.zero fun _ ↦ mul_nonneg ht hJ.le
  intro l F
  have h2 : lowCut h I Λ X * labelCut (energyLabel h I X) l =
      if l ∈ Λ X then labelCut (energyLabel h I X) l else 0 := by
    have h3 := congrArg star (lowCut_mul_labelCut (h := h) (I := I) (X := X) (Λ := Λ) l)
    have h4 : star (labelCut (energyLabel h I X) l) = labelCut (energyLabel h I X) l :=
      (isSelfAdjoint_cut _).star_eq
    rw [star_mul, h4, IsVacuumPair.star_lowCut] at h3
    rw [h3]
    split_ifs
    · exact h4
    · exact star_zero _
  simp only [mul_assoc, h2]
  by_cases hl : l ∈ Λ X
  · simp only [ite_eq_left hl]
    have h1 := hT l F
    simp only [mul_assoc] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (max_le ?_ le_rfl) ht)
    rcases (hp.mem_iff X hS l).1 hl with rfl | ⟨hX, rfl⟩
    · rw [hp.label_zero, labelEnergy_zero]; exact hJ.le
    · have := hp.cap_small X q hX
      rwa [excess_self, zero_add] at this
  · simp only [ite_eq_right hl, mul_zero, norm_zero, Finset.sum_const_zero]
    positivity

omit [Fintype 𝔼] in
/-- The part of an operator between excited configurations. -/
theorem hasEnergyColumn_excited {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {t : ℝ}
    (hT : HasEnergyColumn h I J X T t) :
    HasEnergyColumn h I J X ((1 - lowCut h I Λ X) * T * (1 - lowCut h I Λ X)) t := by
  classical
  have h1 := hasColumn_sub_lowCut_mul (Λ := Λ) (fun _ ↦ zero_le_one) hT
  intro l F
  refine le_trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le_one) (h1 l F)
  have h2 : (1 - lowCut h I Λ X) * labelCut (energyLabel h I X) l =
      if l ∈ Λ X then 0 else labelCut (energyLabel h I X) l := by
    have h3 := congrArg star (lowCut_mul_labelCut (h := h) (I := I) (X := X) (Λ := Λ) l)
    have h4 : star (labelCut (energyLabel h I X) l) = labelCut (energyLabel h I X) l :=
      (isSelfAdjoint_cut _).star_eq
    rw [star_mul, h4, IsVacuumPair.star_lowCut] at h3
    rw [sub_mul, one_mul, h3]
    split_ifs
    · rw [h4, sub_self]
    · rw [star_zero, sub_zero]
  rw [mul_assoc, mul_assoc _ (1 - lowCut h I Λ X), h2, ← mul_assoc]
  split_ifs
  · rw [mul_zero, norm_zero]; exact norm_nonneg _
  · exact le_rfl

/-- **A stage from a sum of local operators.** `V` and `d` are the interaction and the differences
of an earlier stage, and `T` are further operators. -/
theorem exists_stage (h𝒞 : IsVacuumSpace h I a q 𝒮 Sm 𝒞 n₀)
    (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) (hC : IsExchange h I μ a q Sm 𝒞 C f) (hJ : 0 < J)
    (hμ : 0 ≤ μ) (hn₀ : 0 < n₀) (hc : 0 ≤ c) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) (hVL : ∀ X, V X * lowCut h I Λ X = 0)
    (hVg : ∀ X, Sm X → HasEnergyColumn h I J X (V X - conj C (V X)) (μ / J * v X))
    (hr0 : ∀ X, 0 ≤ r X) (hd : ∀ X, |d X| ≤ μ * r X) (hdl : ∀ X, ¬Sm X → d X = 0)
    (hde : d ∅ = 0) (hdm : ∀ X, (d X : ℂ) • 1 ∈ 𝒞 X) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTe : T ∅ = 0)
    (hTg : ∀ X, Sm X → HasEnergyColumn h I J X (T X - conj C (T X)) (μ / J * τ X))
    (hvw : HasWeight c (fun X ↦ (1 + X.card) * (v X + 2 * τ X)) A)
    (hrw : HasWeight c (fun X ↦ (1 + X.card) * (r X + τ X)) A) (hτw : HasWeight c τ u) :
    ∃ (E : ℝ) (R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d' : Finset 𝔼 → ℝ),
      IsPairStage h I J μ Sm Λ 𝒞 C c A u V' K' d' (fun X ↦ v X + 2 * τ X) (fun X ↦ r X + τ X) τ ∧
      ∑ X, withShift h I q V d X + ∑ X, T X =
        (E : ℂ) • 1 + R + (∑ X, withShift h I q V' d' X + ∑ X, (K' X + star (K' X))) ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-(c * n₀)) * (2 * u))) ∧
      ((∀ X : Finset 𝔼, n₀ ≤ X.card → ¬Sm X) → R = 0) := by
  classical
  have hτ0 := hT.nonneg
  have hCC := hC.star_mul_self
  have hmJ : μ / J * J = μ := by field_simp
  have hm0 : 0 ≤ μ / J := div_nonneg hμ hJ.le
  let L := lowCut h I Λ
  -- the parts of the operators
  have hparts : ∀ X, ∃ (e d₁ : ℝ) (R N : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      T X = (e : ℂ) • 1 + (d₁ : ℂ) • vacCut h I q X + R + ((1 - L X) * T X * L X +
        star ((1 - L X) * T X * L X)) + N ∧ |d₁| ≤ μ * τ X ∧ (¬Sm X → d₁ = 0) ∧
      (X = ∅ → d₁ = 0) ∧ (d₁ : ℂ) • 1 ∈ 𝒞 X ∧ (X.card < n₀ → R = 0) ∧ (¬Sm X → R = 0) ∧
      ‖R‖ ≤ 2 * τ X * J ∧ N ∈ 𝒞 X ∧ IsSelfAdjoint N ∧ N * L X = 0 ∧
      HasEnergyColumn h I J X N (2 * τ X) ∧
      (Sm X → HasEnergyColumn h I J X (N - conj C N) (μ / J * τ X)) := by
    intro X
    by_cases h00 : T X = 0
    · refine ⟨0, 0, 0, 0, by rw [h00]; simp, by
        rw [abs_zero]; exact mul_nonneg hμ (hτ0 _), fun _ ↦ rfl, fun _ ↦ rfl, by
        rw [Complex.ofReal_zero, zero_smul]; exact Submodule.zero_mem _, fun _ ↦ rfl, fun _ ↦ rfl,
        by rw [norm_zero]; have := hτ0 X; positivity, Submodule.zero_mem _, .zero _, zero_mul _,
        HasColumn.zero fun l ↦ mul_nonneg (mul_nonneg zero_le_two (hτ0 _))
          (hJ.le.trans (le_max_right _ _)), fun _ ↦ ?_⟩
      rw [conj_zero, sub_zero]
      exact HasColumn.zero fun l ↦ mul_nonneg (mul_nonneg hm0 (hτ0 _))
        (hJ.le.trans (le_max_right _ _))
    have hX : X.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 ↦ h00 (by rw [h0, hTe])
    have hXS : X ∈ 𝒮 := by_contra fun h0 ↦ h00 (h𝒞.eq_zero X h0 _ (hT.mem X))
    obtain ⟨e, d₁, R, N, h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      h𝒞.exists_parts hp hJ hXS hX (hT.mem X) (hTs X) (hτ0 X) (hT.column X)
    refine ⟨e, d₁, R, N, h1, ?_, h4, fun h0 ↦ absurd h0 hX.ne_empty, h6, h7, h13, h8, h9, h10, h11,
      h12, fun hS ↦ ?_⟩
    · -- the difference of the constants
      by_cases hS : Sm X
      swap
      · rw [h4 hS, abs_zero]; exact mul_nonneg hμ (hτ0 X)
      have hq : labelEnergy (energyLabel h I X q) ≤ J := by
        have := hp.cap_small X q hS
        rwa [excess_self, zero_add] at this
      have h15 := norm_vacCut_mul_le (q := q) (p := q) (mul_nonneg hm0 (hτ0 X)) (hTg X hS) hq
      have h16 : vacCut h I q X * (T X - conj C (T X)) * vacCut h I q X =
          (d₁ : ℂ) • vacCut h I q X := by
        have h17 : vacCut h I q X * conj C (T X) * vacCut h I q X = (e : ℂ) • vacCut h I q X := by
          rw [← hC.conj_vacCut hS, ← conj_mul hCC, ← conj_mul hCC, h2, conj_smul]
        rw [mul_sub, sub_mul, h3 hS, h17]
        push_cast
        rw [add_smul, add_sub_cancel_left]
      rw [h16, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h15
      calc |d₁| ≤ |d₁| * ‖vacCut h I q X‖ :=
            le_mul_of_one_le_right (abs_nonneg _) (IsVacuumSpace.one_le_norm_vacCut q X)
        _ ≤ μ / J * τ X * J := h15
        _ = μ * τ X := by field_simp
    · -- the exchange of the vacua
      have h15 : conj C (1 - L X) = 1 - L X := by
        rw [conj_sub, hC.conj_one, hC.conj_lowCut hp hS hX]
      have h16 : N - conj C N = (1 - L X) * (T X - conj C (T X)) * (1 - L X) := by
        have h17 : conj C N = (1 - L X) * (conj C (T X) - (e : ℂ) • 1) * (1 - L X) := by
          rw [h14]
          change conj C ((1 - L X) * _ * (1 - L X)) = _
          rw [conj_mul hCC, conj_mul hCC, h15, conj_sub, conj_smul, hC.conj_one]
        rw [h17, h14]
        change (1 - L X) * _ * (1 - L X) - _ = _
        rw [← sub_mul, ← mul_sub, sub_sub_sub_cancel_right]
      rw [h16]
      exact hasEnergyColumn_excited (hTg X hS)
  choose e d₁ R N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 using hparts
  let K' := fun X ↦ (1 - L X) * T X * L X
  have hLL : ∀ X, L X * L X = L X := fun X ↦ IsVacuumPair.lowCut_mul_self
  have hK'm : ∀ X, K' X ∈ 𝒞 X := fun X ↦ by
    have h14 : (1 - L X) * T X ∈ 𝒞 X := by
      rw [sub_mul, one_mul]
      exact Submodule.sub_mem _ (hT.mem X) (h𝒞.lowCut_mul_mem (hT.mem X))
    exact h𝒞.mul_lowCut_mem h14
  have hstage : IsPairStage h I J μ Sm Λ 𝒞 C c A u (fun X ↦ V X + N X) K' (fun X ↦ d X + d₁ X)
      (fun X ↦ v X + 2 * τ X) (fun X ↦ r X + τ X) τ :=
    { bounded := ⟨fun X ↦ Submodule.add_mem _ (hV.mem X) (h9 X), fun X ↦
        add_nonneg (hV.nonneg X) (mul_nonneg zero_le_two (hτ0 X)), fun X ↦
          (HasColumn.add (hV.column X) (h12 X) fun _ ↦ zero_le_one).mono
            fun l ↦ le_of_eq (add_mul _ _ _).symm⟩
      isSelfAdjoint := fun X ↦ (hVs X).add (h10 X)
      mul_low := fun X ↦ by
        rw [add_mul, hVL]
        exact (zero_add _).trans (h11 X)
      weight := hvw
      shift_nonneg := fun X ↦ add_nonneg (hr0 X) (hτ0 X)
      shift_le := fun X ↦ (abs_add_le _ _).trans
        ((add_le_add (hd X) (h2 X)).trans (le_of_eq (mul_add _ _ _).symm))
      shift_large := fun X hX ↦ by rw [hdl X hX, h3 X hX, add_zero]
      shift_empty := by rw [hde, h4 ∅ rfl, add_zero]
      shift_mem := fun X ↦ by
        push_cast
        rw [add_smul]
        exact Submodule.add_mem _ (hdm X) (h5 X)
      shift_weight := hrw
      creator_mem := hK'm
      creator_mul := fun X ↦ by
        change (1 - L X) * T X * L X * L X = _
        rw [mul_assoc, hLL]
      mul_creator := fun X ↦ by
        change L X * ((1 - L X) * T X * L X) = 0
        rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hLL, sub_self, zero_mul, zero_mul]
      creator_nonneg := hτ0
      creator_column := fun X ↦ by
        have h14 := hasColumn_sub_lowCut_mul (Λ := Λ) (fun _ ↦ zero_le_one)
          (hp.hasColumn_mul_lowCut hJ (hτ0 X)
            (fun h0 ↦ h𝒞.eq_zero X h0 _ (hT.mem X)) (hT.column X))
        rwa [← mul_assoc] at h14
      creator_weight := hτw
      graded := fun X hX ↦ by
        have h14 : V X + N X - conj C (V X + N X) =
            (V X - conj C (V X)) + (N X - conj C (N X)) := by
          rw [conj_add]; abel
        rw [h14]
        refine (HasColumn.add (hVg X hX) (h13 X hX) fun _ ↦ zero_le_one).mono fun l ↦ ?_
        rw [← add_mul, ← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hτ0 X]) hm0)
          (hJ.le.trans (le_max_right _ _))
      creator_graded := fun X hX ↦ by
        have h14 : K' X - conj C (K' X) = (1 - L X) * ((T X - conj C (T X)) * L X) := by
          rcases X.eq_empty_or_nonempty with rfl | hne
          · have h15 : K' ∅ = 0 := by change _ * T ∅ * _ = 0; rw [hTe]; simp
            rw [h15, hTe, conj_zero, sub_zero, zero_mul, mul_zero]
          · have h15 : conj C (L X) = L X := hC.conj_lowCut hp hX hne
            change (1 - L X) * T X * L X - conj C ((1 - L X) * T X * L X) = _
            rw [conj_mul hCC, conj_mul hCC, conj_sub, hC.conj_one, h15]
            noncomm_ring
        rw [h14]
        exact (hasColumn_sub_lowCut_mul (Λ := Λ) (fun _ ↦ zero_le_one) (hp.hasColumn_mul_lowCut hJ
          (mul_nonneg hm0 (hτ0 X)) (fun h0 ↦ by
            rw [h𝒞.eq_zero X h0 _ (hT.mem X), conj_zero, sub_zero]) (hTg X hX))).mono
              fun _ ↦ le_of_eq (mul_assoc _ _ _) }
  refine ⟨∑ X, e X, ∑ X, R X, _, K', _, hstage, ?_, ?_, fun hlarge ↦ ?_⟩
  · have h14 : ∑ X, T X = ∑ X, ((e X : ℂ) • 1 + (d₁ X : ℂ) • vacCut h I q X + R X +
        (K' X + star (K' X)) + N X) := Finset.sum_congr rfl fun X _ ↦ h1 X
    have h15 : ∑ X, withShift h I q (fun X ↦ V X + N X) (fun X ↦ d X + d₁ X) X =
        ∑ X, withShift h I q V d X + ∑ X, N X + ∑ X, (d₁ X : ℂ) • vacCut h I q X := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      simp only [withShift]
      push_cast
      rw [add_smul]
      abel
    rw [h14, h15]
    simp only [Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_smul]
    abel
  · exact norm_sum_le_of_large hc hJ.le hn₀ (fun X ↦ mul_nonneg zero_le_two (hτ0 X)) h6 h8
      (hτw.const_mul zero_le_two)
  · refine Finset.sum_eq_zero fun X _ ↦ ?_
    by_cases hX : X.card < n₀
    · exact h6 X hX
    · exact h7 X (hlarge X (not_lt.1 hX))

/-! ### The steps -/

/-- **One step.** With `x = u / (θ δ²)` the creators of size `u` are replaced by creators of the
size `3.6 · 10⁸ x²`. -/
theorem IsPairStage.exists_next (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (h𝒞 : IsVacuumSpace h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ)
    (hC : IsExchange h I μ a q Sm 𝒞 C f) (hJ : 0 < J) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 < μ)
    (hI : ∀ b, (I b).Nonempty) (hn₀ : 0 < n₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 4 * δ ≤ c)
    (hA0 : 0 ≤ A) (hA : A ≤ θ / 32) (hu0 : 0 ≤ u) (hu : 80000 * (u / (θ * δ ^ 2)) ≤ 1) :
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d' v' r' k' : Finset 𝔼 → ℝ),
      IsPairStage h I J μ Sm Λ 𝒞 C (c - 4 * δ) (A + 27000 * (u / (θ * δ ^ 2)) / δ)
        (360000000 * (u / (θ * δ ^ 2)) ^ 2) V' K' d' v' r' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-((c - 4 * δ) * n₀)) *
        (2 * (360000000 * (u / (θ * δ ^ 2)) ^ 2)))) ∧
      ((∀ X : Finset 𝔼, n₀ ≤ X.card → ¬Sm X) → R = 0) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U
        (∑ X, withShift h I q V d X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, withShift h I q V' d' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 4 * δ) (1600 * (u / (θ * δ ^ 2))) U ∧
      ∀ ρ, 4 * δ ≤ ρ → ρ ≤ c →
        IsNormLocal 𝒞 ρ (ρ - 4 * δ) (1600 * (u / (θ * δ ^ 2))) (star U) := by
  obtain ⟨U, Q, T, g, τ, hQ, hQs, hQL, hQg, hgw, hT, hTs, hTe, hTg, hτw, hU, hF, hUQ⟩ :=
    hs.exists_conjugation h𝒞 hp hC hJ hθ hθ1 hμ hI hδ hδ1 hc hA0 hA hu0 hu
  set x := u / (θ * δ ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hv0 := hs.bounded.nonneg
  have hg0 := hQ.nonneg
  have hτ0 := hT.nonneg
  have hx2 : 360000000 * x ^ 2 ≤ 4500 * x := by nlinarith
  have hx3 : 0 ≤ x / δ := by positivity
  have hτw' := hτw.mono hτ0 (by linarith : c - 4 * δ ≤ c - 3 * δ) le_rfl
  have hmono : ∀ {w : Finset 𝔼 → ℝ}, (∀ X, 0 ≤ w X) →
      HasWeight c (fun X ↦ (1 + X.card) * w X) A →
        HasWeight (c - 4 * δ) (fun X ↦ (1 + X.card) * w X) A := fun hw h1 ↦
    h1.mono (fun X ↦ mul_nonneg (by positivity) (hw X)) (by linarith) le_rfl
  obtain ⟨E, R, V', K', d', hst, hsum, hR, hR0⟩ := exists_stage (V := fun X ↦ V X + Q X) (d := d)
    (v := fun X ↦ v X + g X) (r := r) (T := T) (τ := τ) (c := c - 4 * δ)
    (A := A + 27000 * x / δ) (u := 360000000 * x ^ 2) h𝒞 hp hC hJ hμ.le hn₀ (by linarith)
    (hs.bounded.add hQ) (fun X ↦ (hs.isSelfAdjoint X).add (hQs X))
    (fun X ↦ by rw [add_mul, hs.mul_low, hQL, add_zero])
    (fun X hX ↦ by
      have h1 : V X + Q X - conj C (V X + Q X) =
          (V X - conj C (V X)) + (Q X - conj C (Q X)) := by rw [conj_add]; abel
      rw [h1]
      exact (HasColumn.add (hs.graded X hX) (hQg X hX) fun _ ↦ zero_le_one).mono fun l ↦
        le_of_eq (by ring))
    hs.shift_nonneg hs.shift_le hs.shift_large hs.shift_empty hs.shift_mem hT hTs hTe hTg
    (fun e ↦ by
      have h1 := ((hgw.add (hτw.const_mul (r := 2) zero_le_two)).one_add_card_mul
        (fun X ↦ add_nonneg (hg0 X) (mul_nonneg zero_le_two (hτ0 X))) hδ hδ1 (by positivity))
      rw [show c - 3 * δ - δ = c - 4 * δ by ring] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
        ((((hmono hv0 hs.weight).add h1) e).trans (add_le_add le_rfl ?_))
      · ring
      · calc 2 / δ * (4100 * x + 2 * (360000000 * x ^ 2)) ≤ 2 / δ * (13100 * x) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 26200 * (x / δ) := by ring
          _ ≤ 27000 * (x / δ) := by linarith
          _ = _ := by ring)
    (fun e ↦ by
      have h1 := hτw.one_add_card_mul hτ0 hδ hδ1 (by positivity)
      rw [show c - 3 * δ - δ = c - 4 * δ by ring] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
        ((((hmono hs.shift_nonneg hs.shift_weight).add h1) e).trans (add_le_add le_rfl ?_))
      · ring
      · calc 2 / δ * (360000000 * x ^ 2) ≤ 2 / δ * (4500 * x) :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = 9000 * (x / δ) := by ring
          _ ≤ 27000 * (x / δ) := by linarith
          _ = _ := by ring) hτw'
  refine ⟨U, R, E, V', K', d', _, _, _, hst, hR, hR0, ?_, hF, hUQ⟩
  have h1 : ∑ X, withShift h I q V d X + ∑ X, Q X =
      ∑ X, withShift h I q (fun X ↦ V X + Q X) d X := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    simp only [withShift]
    abel
  rwa [h1, hsum] at hU

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] in
theorem norm_unitary_conj_le {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ‖U * T * star U‖ ≤ ‖T‖ := by
  have h1 := norm_le_one_of_mem_unitary hU
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  calc ‖U * T‖ * ‖U‖ ≤ ‖U * T‖ := mul_le_of_le_one_right (norm_nonneg _) h1
    _ ≤ ‖U‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) h1

/-- The sizes of the steps. -/
private theorem step_sizes {θ δ u p : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hu0 : 0 ≤ u) (hu : 12000000000 * u ≤ θ ^ 2 * δ ^ 4) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    80000 * (u * p ^ 5 / (θ * (δ * p) ^ 2)) ≤ 1 ∧
    360000000 * (u * p ^ 5 / (θ * (δ * p) ^ 2)) ^ 2 ≤ u * p ^ 5 / 32 ∧
    27000 * (u * p ^ 5 / (θ * (δ * p) ^ 2)) / (δ * p) ≤ 27000 * (u / (θ * δ ^ 3)) * p ^ 2 ∧
    1600 * (u * p ^ 5 / (θ * (δ * p) ^ 2)) ≤ 1600 * (u / (θ * δ ^ 2)) * p ∧
    1600 * (u / (θ * δ ^ 2)) ≤ 1 / 100 := by
  have hx : u * p ^ 5 / (θ * (δ * p) ^ 2) = u / (θ * δ ^ 2) * p ^ 3 := by field_simp
  have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp1
  have h4 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  have h2 : θ ^ 2 ≤ θ := by nlinarith
  have h1 : u / (θ * δ ^ 2) ≤ 1 / 12000000000 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : θ ^ 2 * δ ^ 4 ≤ θ * δ ^ 2 := mul_le_mul h2 h4 (by positivity) hθ.le
    linarith
  have h5 : 0 ≤ u / (θ * δ ^ 2) := by positivity
  rw [hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hp3 h5]
  · have h6 : (u / (θ * δ ^ 2) * p ^ 3) ^ 2 = u * (u / (θ ^ 2 * δ ^ 4)) * p ^ 6 := by
      field_simp
    have h7 : u / (θ ^ 2 * δ ^ 4) ≤ 1 / 12000000000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h8 : p ^ 6 ≤ p ^ 5 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
    rw [h6]
    calc 360000000 * (u * (u / (θ ^ 2 * δ ^ 4)) * p ^ 6)
        ≤ 360000000 * (u * (1 / 12000000000) * p ^ 5) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hu0 (pow_nonneg hp0.le 5)]
  · refine le_of_eq ?_
    field_simp
  · have h6 : p ^ 3 ≤ p := by
      calc p ^ 3 = p ^ 2 * p := by ring
        _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
        _ = p := one_mul p
    nlinarith [mul_le_mul_of_nonneg_left h6 h5]
  · linarith

private theorem step_remainder {θ δ u p c' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u) (hu : 12000000000 * u ≤ θ ^ 2 * δ ^ 4) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hJ : 0 ≤ J) (N : ℕ) : J * (N * (Real.exp (-((c' + 8 * δ * (p / 2)) * n₀)) *
      (2 * (360000000 * (u * p ^ 5 / (θ * (δ * p) ^ 2)) ^ 2)))) ≤
        J * (N * Real.exp (-(c' * n₀))) * (p / 2) := by
  have z2 := (step_sizes hθ hθ1 hδ hδ1 hu0 hu hp0 hp1).2.1
  have h1 : Real.exp (-((c' + 8 * δ * (p / 2)) * n₀)) ≤ Real.exp (-(c' * n₀)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
    nlinarith
  have h2 : 2 * (360000000 * (u * p ^ 5 / (θ * (δ * p) ^ 2)) ^ 2) ≤ p / 2 := by
    have h3 : p ^ 5 ≤ p := by
      calc p ^ 5 = p ^ 4 * p := by ring
        _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1) hp0.le
        _ = p := one_mul p
    have h4 : u ≤ 1 := by
      have h5 : θ ^ 2 * δ ^ 4 ≤ 1 := mul_le_one₀ (pow_le_one₀ hθ.le hθ1) (by positivity)
        (pow_le_one₀ hδ.le hδ1)
      linarith
    have h6 := mul_le_mul h4 h3 (by positivity) zero_le_one
    linarith
  calc _ ≤ J * (N * (Real.exp (-(c' * n₀)) * (p / 2))) := by gcongr
    _ = _ := by ring

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] in
/-- The composition of two transformations with constants and remainders. -/
theorem _root_.LGT.IsEquivalent.trans_const {w : (𝔼 → κ) → ℝ}
    {U U₁ R R₁ A A' A'' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {E E₁ : ℝ}
    (hU : IsEquivalent w U A ((E : ℂ) • 1 + R + A'))
    (hU₁ : IsEquivalent w U₁ A' ((E₁ : ℂ) • 1 + R₁ + A'')) :
    IsEquivalent w (U₁ * U) A
      (((E + E₁ : ℝ) : ℂ) • 1 + (U₁ * R * star U₁ + R₁) + A'') := by
  have h1 := hU.trans (hU₁.add ((E : ℂ) • 1 + R))
  have h2 : U₁ * ((E : ℂ) • 1 + R) * star U₁ = (E : ℂ) • 1 + U₁ * R * star U₁ := by
    rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      (Unitary.mem_iff.1 hU₁.mem_unitary).2]
  rw [h2] at h1
  refine cast (congrArg _ ?_) h1
  push_cast
  rw [add_smul]
  abel

private theorem step_quasi {x y p : ℝ} (hx : 0 ≤ x) (hx1 : 1600 * x ≤ 1 / 100) (hy : 0 ≤ y)
    (hyx : y ≤ 1600 * x * p) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    4000 * x * (1 - p) + y * (1 + 4000 * x * (1 - p)) ≤ 4000 * x * (1 - p / 2) := by
  have h0 : 0 ≤ 4000 * x * (1 - p) := mul_nonneg (by positivity) (by linarith)
  have h1 : 4000 * x * (1 - p) ≤ 1 / 4 := by nlinarith
  have h3 : 0 ≤ x * p := by positivity
  calc _ ≤ 4000 * x * (1 - p) + 1600 * x * p * (5 / 4) :=
        add_le_add le_rfl (mul_le_mul hyx (by linarith) (by linarith) (by positivity))
    _ ≤ _ := by nlinarith

/-- The inverse of one more step is quasi-local in the norm. -/
private theorem step_norm {U U₁ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c' δ p X y r : ℝ} (hδ : 0 < δ)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hN₁ : ∀ ρ, 4 * (δ * p) ≤ ρ → ρ ≤ c' + 8 * δ * p →
      IsNormLocal 𝒞 ρ (ρ - 4 * (δ * p)) y (star U₁))
    (hN : ∀ ρ, 8 * δ * (1 - p) ≤ ρ → ρ ≤ c' + 8 * δ * p →
      IsNormLocal 𝒞 ρ (ρ - 8 * δ * (1 - p)) X (star U))
    (hy : 0 ≤ y) (hX : 0 ≤ X) (hr : X + y * (1 + X) ≤ r) (ρ : ℝ)
    (hρ : 8 * δ * (1 - p / 2) ≤ ρ) (hρc : ρ ≤ c' + 8 * δ * (p / 2)) :
    IsNormLocal 𝒞 ρ (ρ - 8 * δ * (1 - p / 2)) r (star (U₁ * U)) := by
  have hδp : 0 < δ * p := mul_pos hδ hp0
  have h3 : 0 ≤ δ * (1 - p) := mul_nonneg hδ.le (by linarith)
  have h1 := hN₁ ρ (by linarith) (by linarith)
  have h2 := hN (ρ - 4 * (δ * p)) (by linarith) (by linarith)
  rw [star_mul]
  exact (IsQuasiLocal.mul h2 h1 (by linarith) (by linarith) hy).mono (by linarith)
    (le_trans (le_of_eq (by ring)) hr)

/-- **Finitely many steps.** -/
theorem IsPairStage.exists_iterate (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (h𝒞 : IsVacuumSpace h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ)
    (hC : IsExchange h I μ a q Sm 𝒞 C f) (hJ : 0 < J) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 < μ)
    (hI : ∀ b, (I b).Nonempty) (hn₀ : 0 < n₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {c' : ℝ} (hc' : 0 ≤ c')
    (hc : c' + 8 * δ ≤ c) (hA0 : 0 ≤ A) (hu0 : 0 ≤ u) (hu : 12000000000 * u ≤ θ ^ 2 * δ ^ 4)
    (hA : A + 36000 * (u / (θ * δ ^ 3)) ≤ θ / 32) (n : ℕ) :
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d' v' r' k' : Finset 𝔼 → ℝ),
      IsPairStage h I J μ Sm Λ 𝒞 C (c' + 8 * δ * (1 / 2) ^ n)
        (A + 36000 * (u / (θ * δ ^ 3)) * (1 - (1 / 2) ^ (2 * n))) (u * (1 / 32) ^ n)
          V' K' d' v' r' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * Real.exp (-(c' * n₀))) * (1 - (1 / 2) ^ n) ∧
      ((∀ X : Finset 𝔼, n₀ ≤ X.card → ¬Sm X) → R = 0) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U
        (∑ X, withShift h I q V d X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, withShift h I q V' d' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 (c' + 8 * δ) (c' + 8 * δ * (1 / 2) ^ n)
        (4000 * (u / (θ * δ ^ 2)) * (1 - (1 / 2) ^ n)) U ∧
      ∀ ρ, 8 * δ * (1 - (1 / 2) ^ n) ≤ ρ → ρ ≤ c' + 8 * δ * (1 / 2) ^ n →
        IsNormLocal 𝒞 ρ (ρ - 8 * δ * (1 - (1 / 2) ^ n))
          (4000 * (u / (θ * δ ^ 2)) * (1 - (1 / 2) ^ n)) (star U) := by
  have hmonoStage : ∀ {c₁ c₂ A₁ A₂ u₁ u₂ : ℝ} {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {d v r k : Finset 𝔼 → ℝ}, IsPairStage h I J μ Sm Λ 𝒞 C c₁ A₁ u₁ V K d v r k → c₂ ≤ c₁ →
        A₁ ≤ A₂ → u₁ ≤ u₂ → IsPairStage h I J μ Sm Λ 𝒞 C c₂ A₂ u₂ V K d v r k :=
    fun hs hc hA hu ↦
    { hs with
      weight := hs.weight.mono (fun X ↦ mul_nonneg (by positivity) (hs.bounded.nonneg X)) hc hA
      shift_weight := hs.shift_weight.mono
        (fun X ↦ mul_nonneg (by positivity) (hs.shift_nonneg X)) hc hA
      creator_weight := hs.creator_weight.mono hs.creator_nonneg hc hu }
  induction n with
  | zero =>
    refine ⟨1, 0, 0, V, K, d, v, r, k, hmonoStage hs (by simpa using hc) (by simp) (by simp),
      by simp, fun _ ↦ rfl, ?_, fun F _ _ ψ hψ ↦ hψ, isQuasiLocal_one hJ (by simp),
      fun ρ _ _ ↦ by rw [star_one]; exact isQuasiLocal_one one_pos (by simp)⟩
    simpa using IsEquivalent.refl
  | succ n ih =>
    obtain ⟨U, R, E, V', K', d', v', r', k', hs', hR, hR0, hU, hF, hQ, hN⟩ := ih
    set p : ℝ := (1 / 2) ^ n with hpdef
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h32 : (1 / 32 : ℝ) ^ n = p ^ 5 := by
      rw [hpdef, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hp2n : (1 / 2 : ℝ) ^ (2 * n) = p ^ 2 := by rw [hpdef, ← pow_mul, mul_comm]
    obtain ⟨z1, z2, z3, z4, z5⟩ := step_sizes hθ hθ1 hδ hδ1 hu0 hu hp0 hp1
    have hY0 : 0 ≤ u / (θ * δ ^ 3) := by positivity
    have hx0 : 0 ≤ u / (θ * δ ^ 2) := by positivity
    have hδp : 0 < δ * p := mul_pos hδ hp0
    rw [h32, hp2n] at hs'
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
    obtain ⟨U₁, R₁, E₁, V₁, K₁, d₁, v₁, r₁, k₁, hs₁, hR₁, hR₁0, hU₁, hF₁, hQ₁, hN₁⟩ :=
      hs'.exists_next (δ := δ * p) h𝒞 hp hC hJ hθ hθ1 hμ hI hn₀ hδp (by nlinarith) (by nlinarith)
        (add_nonneg hA0 (mul_nonneg (by positivity) (by linarith)))
        (le_trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
          (by linarith [sq_nonneg p]))) hA) (by positivity) z1
    have hhalf : (1 / 2 : ℝ) ^ (n + 1) = p / 2 := by rw [pow_succ]; ring
    have h322 : (1 / 32 : ℝ) ^ (n + 1) = p ^ 5 / 32 := by rw [pow_succ, h32]; ring
    have hhalf2 : (1 / 2 : ℝ) ^ (2 * (n + 1)) = p ^ 2 / 4 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, hp2n]; ring
    have hc3 : c' + 8 * δ * p - 4 * (δ * p) = c' + 8 * δ * (p / 2) := by ring
    rw [hc3] at hs₁ hR₁ hQ₁
    have hstage := hmonoStage hs₁ (c₂ := c' + 8 * δ * (1 / 2) ^ (n + 1))
      (A₂ := A + 36000 * (u / (θ * δ ^ 3)) * (1 - (1 / 2) ^ (2 * (n + 1))))
      (u₂ := u * (1 / 32) ^ (n + 1)) (by rw [hhalf]) (by rw [hhalf2]; linarith)
      (by rw [h322]; linarith)
    set P : ℝ := J * (Fintype.card 𝔼 * Real.exp (-(c' * n₀))) with hP
    have hR₁' : ‖R₁‖ ≤ P * (p / 2) :=
      hR₁.trans (step_remainder hθ hθ1 hδ hδ1 hu0 hu hp0 hp1 hJ.le _)
    have hU₁n := norm_unitary_conj_le hU₁.mem_unitary
    refine ⟨U₁ * U, U₁ * R * star U₁ + R₁, E + E₁, V₁, K₁, d₁, v₁, r₁, k₁, hstage, ?_, fun h0 ↦ by
      rw [hR0 h0, hR₁0 h0, mul_zero, zero_mul, add_zero], ?_,
      fun F hFc hF' ψ hψ ↦ hF₁ F hFc hF' _ (hF F hFc hF' ψ hψ), ?_, fun ρ hρ hρc ↦ ?_⟩
    · refine (norm_add_le _ _).trans ((add_le_add ((hU₁n R).trans hR) hR₁').trans (le_of_eq ?_))
      rw [hhalf]; ring
    · exact hU.trans_const hU₁
    · have h0 : 0 ≤ 4000 * (u / (θ * δ ^ 2)) * (1 - p) := mul_nonneg (by positivity) (by linarith)
      refine (hQ₁.mul hQ (by nlinarith) (by nlinarith) h0).mono (by rw [hhalf]) ?_
      rw [hhalf]
      exact step_quasi hx0 z5 (by positivity) z4 hp0 hp1
    · rw [hhalf] at hρ hρc ⊢
      exact step_norm hδ hp0 hp1 hN₁ hN (by positivity) (mul_nonneg (by positivity) (by linarith))
        (step_quasi hx0 z5 (by positivity) z4 hp0 hp1) ρ hρ hρc

end PatternGap

end LGT

end
