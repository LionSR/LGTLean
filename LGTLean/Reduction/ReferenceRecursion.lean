/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FalseVacuumTerms
import LGTLean.Reduction.ReferenceState

/-!
# A reference state is almost an eigenvector

Let `Ω` be a reference state for the energies `∑_b ω_b h_b` (`LGT.PatternGap.IsReference`), and let
`H = ∑_b ω_b h_b + ∑_X V_X` with small local terms. This file removes the creators from `Ω` on the
small sets by a sequence of unitary operators.

`LGT.PatternGap.exists_referenceState`: **there is a quasi-local unitary operator `U` such that
`Φ = U* Ω` is an exact eigenvector of `H` up to local terms on sets that are not small**, and these
are exponentially small in the number of the sites of the largest small sets. By
`LGT.PatternGap.norm_inner_localDynamics_sub_le` the means of local observables in `Φ` change
slowly.
`Ω` need not have the least energy: it is enough that every change on a small set costs energy.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {q : 𝔼 → κ} {J : ℝ} {Sm : Finset 𝔼 → Prop} {ω : B → ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Ω : ConfigL2 𝔼 κ}
  {V K T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k τ : Finset 𝔼 → ℝ} {c A u δ : ℝ}

/-- **A stage above a reference state**: operators `V_X` that vanish on `q` for the small sets, and
creators `K_X` from `q` on small sets. -/
structure IsReferenceStage (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ) (q : 𝔼 → κ)
    (Sm : Finset 𝔼 → Prop) (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (c A u : ℝ) (V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v k : Finset 𝔼 → ℝ) :
    Prop where
  bounded : IsBoundedFamily h I J 𝒞 V v
  isSelfAdjoint : ∀ X, IsSelfAdjoint (V X)
  mul_vac : ∀ X, Sm X → V X * vacCut h I q X = 0
  weight : HasWeight c (fun X ↦ (1 + X.card) * v X) A
  creator_mem : ∀ X, K X ∈ 𝒞 X
  creator_large : ∀ X, ¬Sm X → K X = 0
  creator_mul : ∀ X, K X * vacCut h I q X = K X
  mul_creator : ∀ X, vacCut h I q X * K X = 0
  creator_nonneg : ∀ X, 0 ≤ k X
  creator_column : ∀ X, HasColumn (energyLabel h I X) 1 (K X) fun _ ↦ k X * J
  creator_weight : HasWeight c k u

theorem IsReferenceStage.mono {c' A' u' : ℝ} (hs : IsReferenceStage h I J q Sm 𝒞 c A u V K v k)
    (hc : c' ≤ c) (hA : A ≤ A') (hu : u ≤ u') : IsReferenceStage h I J q Sm 𝒞 c' A' u' V K v k :=
  { hs with
    weight := hs.weight.mono (fun X ↦ mul_nonneg (by positivity) (hs.bounded.nonneg X)) hc hA
    creator_weight := hs.creator_weight.mono hs.creator_nonneg hc hu }

open Classical in
/-- **A stage from a sum of local operators.** -/
theorem IsReference.exists_stage (hR : IsReference ω h I J q Sm 𝒞 Q Ω) (hJ : 0 < J)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X))
    (hVP : ∀ X, Sm X → V X * vacCut h I q X = 0) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hvw : HasWeight c (fun X ↦ (1 + X.card) * (v X + 2 * τ X)) A)
    (hτw : HasWeight c τ u) :
    ∃ (E : ℝ) (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      IsReferenceStage h I J q Sm 𝒞 c A u V' K' (fun X ↦ v X + 2 * τ X) τ ∧
      ∑ X, V X + ∑ X, T X = (E : ℂ) • Q + (∑ X, V' X + ∑ X, (K' X + star (K' X))) := by
  have hτ0 := hT.nonneg
  choose e N h1 h2 h3 h4 h5 using fun X ↦
    hR.exists_parts hJ (hT.mem X) (hTs X) (hτ0 X) (hT.column X)
  let K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    if Sm X then refCreator h I q X (T X) else 0
  have hPP : ∀ X, vacCut h I q X * vacCut h I q X = vacCut h I q X := fun X ↦ vacCut_mul_self
  refine ⟨∑ X, e X, fun X ↦ V X + N X, K',
    { bounded := hV.add ⟨h2, fun X ↦ mul_nonneg zero_le_two (hτ0 X), h5⟩
      isSelfAdjoint := fun X ↦ (hVs X).add (h3 X)
      mul_vac := fun X hX ↦ by rw [add_mul, hVP X hX, h4 X hX, add_zero]
      weight := hvw
      creator_mem := fun X ↦ ?_
      creator_large := fun X hX ↦ ite_eq_right hX
      creator_mul := fun X ↦ ?_
      mul_creator := fun X ↦ ?_
      creator_nonneg := hτ0
      creator_column := fun X ↦ ?_
      creator_weight := hτw }, ?_⟩
  · change (if Sm X then _ else 0) ∈ _
    split_ifs
    exacts [hR.refCreator_mem (hT.mem X), Submodule.zero_mem _]
  · change (if Sm X then _ else 0) * _ = if Sm X then _ else 0
    split_ifs
    · rw [refCreator, mul_assoc, hPP]
    · exact zero_mul _
  · change _ * (if Sm X then _ else 0) = 0
    split_ifs
    · rw [refCreator, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hPP, sub_self, zero_mul, zero_mul]
    · exact mul_zero _
  · change HasColumn _ 1 (if Sm X then _ else 0) _
    split_ifs with hX
    · have h6 := hasColumn_vacPart (Λ := refLow h I q Sm) (p := q) (hτ0 X) (hT.column X)
        (hR.cap X hX)
      rwa [lowCut_refLow hX] at h6
    · exact HasColumn.zero fun _ ↦ mul_nonneg (hτ0 X) hJ.le
  · have h6 : ∑ X, T X = ∑ X, ((e X : ℂ) • Q + (K' X + star (K' X)) + N X) :=
      Finset.sum_congr rfl fun X _ ↦ h1 X
    rw [h6]
    simp only [Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_smul]
    abel

private theorem step_weight {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx1 : 10000000 * x ≤ 1) :
    2 / δ * (192 * (x * δ ^ 2) / δ + 2 * (201600 * (x * δ ^ 2) ^ 2 / δ ^ 2)) ≤ 400 * x := by
  have h1 : 2 / δ * (192 * (x * δ ^ 2) / δ + 2 * (201600 * (x * δ ^ 2) ^ 2 / δ ^ 2)) =
      384 * x + 806400 * (x * (x * δ)) := by field_simp; ring
  have h2 : x * δ ≤ 1 / 10000000 := by
    calc x * δ ≤ x * 1 := mul_le_mul_of_nonneg_left hδ1 hx
      _ ≤ _ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hx
  rw [h1]
  linarith

/-- **One step.** With `x = u / δ²` the creators of size `u` are replaced by creators of the size
`2.016 · 10⁵ (u / δ)²`. -/
theorem IsReferenceStage.exists_next (hs : IsReferenceStage h I J q Sm 𝒞 c A u V K v k)
    (hR : IsReference ω h I J q Sm 𝒞 Q Ω) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hc : 3 * δ ≤ c) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 16) (hu0 : 0 ≤ u)
    (hu : 10000000 * u ≤ δ ^ 2) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      IsReferenceStage h I J q Sm 𝒞 (c - 3 * δ) (A + 400 * (u / δ ^ 2)) (201600 * (u / δ) ^ 2)
        V' K' v' k' ∧
      IsEquivalent (fun x ↦ ∑ b, ω b * h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • Q + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧ Commute Q U ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 3 * δ) (800 * (u / δ)) U ∧
      ∀ ρ, 3 * δ ≤ ρ → ρ ≤ c → IsNormLocal 𝒞 ρ (ρ - 3 * δ) (800 * (u / δ)) (star U) := by
  classical
  have hv0 := hs.bounded.nonneg
  have hk0 := hs.creator_nonneg
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have huδ : 10000000 * u ≤ δ := hu.trans hδ2
  have hvw : HasWeight c v A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hv0 X)]
  have hvw' : HasWeight c (fun X ↦ X.card * v X) A := hs.weight.of_le fun X ↦ by nlinarith [hv0 X]
  obtain ⟨S, L, o, l, hSm, hSs, ho0, hSo, how, hLm, hLP, hl0, hLc, hlw, hG, hQL⟩ :=
    hR.exists_generator hJ hI (by linarith) hs.bounded hs.isSelfAdjoint hs.mul_vac hvw hvw' hA0 hA
      hs.creator_mem hs.creator_large hs.creator_mul hs.mul_creator hs.creator_column
      hs.creator_weight hu0
  -- the pairs of creators
  have hpair : ∀ (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (y : Finset 𝔼 → ℝ),
      (∀ X, T X ∈ 𝒞 X) → (∀ X, 0 ≤ y X) → (∀ X, T X * vacCut h I q X = T X) →
      (∀ X, HasColumn (energyLabel h I X) 1 (T X) fun _ ↦ y X * J) →
        IsBoundedFamily h I J 𝒞 (fun X ↦ T X + star (T X)) fun X ↦ 2 * y X := by
    intro T y hTm hy hTP hTc
    refine ⟨fun X ↦ Submodule.add_mem _ (hTm X) (hR.star_mem X _ (hTm X)), fun X ↦
      mul_nonneg zero_le_two (hy X), fun X ↦ ?_⟩
    have h1 := hasColumn_starAt (g := 1) (hTP X) (mul_nonneg (hy X) hJ.le) zero_le_one (hTc X)
    refine HasColumn.toEnergy hJ.le (mul_nonneg zero_le_two (hy X))
      ((HasColumn.add (hTc X) h1 fun _ ↦ zero_le_one).mono fun _ ↦ le_of_eq ?_)
    rw [Pi.one_apply]; ring
  have hKb := hpair K k hs.creator_mem hk0 hs.creator_mul hs.creator_column
  have hLb := hpair L l hLm hl0 hLP hLc
  obtain ⟨T₁, T₂, τ, g, hQb, hQs, hgw, hTb, hTs, hτw, -, -, hU, hinv⟩ :=
    PatternGap.exists_conjugation (W := V) (K := K) (L := L) (S := S) (o := o) (k := k) (l := l)
      (s := 12 * u) (δ := δ) hR.toIsLocalSpace hJ hs.bounded hs.isSelfAdjoint hvw hA0
      (by linarith) hKb hk0 (hs.creator_weight.mono hk0 le_rfl (by linarith)) hLb hl0
      (hlw.mono hl0 le_rfl (by linarith)) hSm hSs ho0 hSo how (by positivity) hG hδ hδ1
      (by linarith) (by linarith)
  have hg0 := hQb.nonneg
  have hτ0 := hTb.nonneg
  have hc1 : c - δ - δ = c - 2 * δ := by ring
  have hτw' : HasWeight (c - 3 * δ) τ (201600 * (u / δ) ^ 2) :=
    hτw.mono hτ0 (by linarith) (le_of_eq (by ring))
  obtain ⟨E, V', K', hst, hsum⟩ := hR.exists_stage (V := fun X ↦ V X + firstOrder S V L X)
    (v := fun X ↦ v X + g X) (T := fun X ↦ T₁ X + T₂ X) (τ := τ) (c := c - 3 * δ)
    (A := A + 400 * (u / δ ^ 2)) (u := 201600 * (u / δ) ^ 2) hJ (hs.bounded.add hQb)
    (fun X ↦ (hs.isSelfAdjoint X).add (hQs X))
    (fun X hX ↦ by
      rw [add_mul, hs.mul_vac X hX, zero_add]
      exact hQL X hX) hTb hTs (fun e ↦ by
      have h1 := (((hgw.mono hg0 (by linarith : c - 2 * δ ≤ c - δ) le_rfl).add
        (hτw.const_mul (r := 2) zero_le_two)).one_add_card_mul
          (fun X ↦ add_nonneg (hg0 X) (mul_nonneg zero_le_two (hτ0 X))) hδ hδ1 (by positivity))
      rw [show c - 2 * δ - δ = c - 3 * δ by ring] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
        ((((hs.weight.mono (fun X ↦ mul_nonneg (by positivity) (hv0 X))
          (by linarith : c - 3 * δ ≤ c) le_rfl).add h1) e).trans (add_le_add le_rfl ?_))
      · ring
      · have h2 := step_weight (x := u / δ ^ 2) (δ := δ) (by positivity) hδ hδ1 (by
          rw [mul_div_assoc', div_le_one (by positivity)]; exact hu)
        rw [div_mul_cancel₀ u (by positivity : δ ^ 2 ≠ 0)] at h2
        refine le_trans (le_of_eq ?_) h2
        ring) hτw'
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hud : 0 ≤ u / δ := by positivity
  have hud1 : 10000000 * (u / δ) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hδ]; exact huδ
  have h12 : 12 * Real.exp 1 * (12 * u) / δ ≤ 1 / 2 := by
    calc _ = Real.exp 1 * (144 * (u / δ)) := by ring
      _ ≤ 2.72 * (144 * (u / δ)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith
  have h24 : 24 * Real.exp 1 * (12 * u) / δ ≤ 800 * (u / δ) := by
    calc _ = Real.exp 1 * (288 * (u / δ)) := by ring
      _ ≤ 2.72 * (288 * (u / δ)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith
  refine ⟨exp (∑ X, S X), E, V', K', _, _, hst, ?_, ?_, hinv,
    (isQuasiLocal_exp hR.toIsLocalSpace hJ hSm hSs ho0 hSo (by linarith : δ ≤ c) hδ how
      (by positivity) h12).mono (by linarith) h24, fun ρ hρ hρc ↦
    isNormLocal_star_exp hR.toIsLocalSpace hSm hSs ho0 hSo (by linarith) hρc hδ how (by positivity)
      h12 (by linarith) h24⟩
  · rw [← hsum]
    refine cast (congrArg _ ?_) hU
    simp only [Finset.sum_add_distrib]
  · refine Commute.exp_right (Finset.sum_induction _ (Commute Q) (fun _ _ ↦ Commute.add_right)
      (Commute.zero_right Q) fun X _ ↦ ?_)
    exact (hR.unit_mul X _ (hSm X)).trans (hR.mul_unit X _ (hSm X)).symm

private theorem ref_sizes {δ u p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu : 10000000 * u ≤ δ ^ 2) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    10000000 * (u * p ^ 5) ≤ (δ * p) ^ 2 ∧
    201600 * (u * p ^ 5 / (δ * p)) ^ 2 ≤ u * p ^ 5 / 32 ∧
    400 * (u * p ^ 5 / (δ * p) ^ 2) ≤ 400 * (u / δ ^ 2) * p ^ 2 ∧
    800 * (u * p ^ 5 / (δ * p)) ≤ 800 * (u / δ) * p ∧ 10000000 * (u / δ) ≤ 1 := by
  have hx : u / δ ^ 2 ≤ 1 / 10000000 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hx0 : 0 ≤ u / δ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : p ^ 5 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
    calc 10000000 * (u * p ^ 5) = 10000000 * u * p ^ 5 := by ring
      _ ≤ δ ^ 2 * p ^ 2 := mul_le_mul hu h1 (by positivity) (by positivity)
      _ = _ := by ring
  · have h1 : 201600 * (u * p ^ 5 / (δ * p)) ^ 2 = 201600 * (u * (u / δ ^ 2) * p ^ 8) := by
      field_simp
    have h2 : p ^ 8 ≤ p ^ 5 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
    rw [h1]
    calc _ ≤ 201600 * (u * (1 / 10000000) * p ^ 5) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hu0 (pow_nonneg hp0.le 5)]
  · have h1 : u * p ^ 5 / (δ * p) ^ 2 = u / δ ^ 2 * p ^ 3 := by field_simp
    have h2 : p ^ 3 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
    rw [h1, mul_assoc]
    gcongr
  · have h1 : u * p ^ 5 / (δ * p) = u / δ * p ^ 4 := by field_simp
    have h2 : p ^ 4 ≤ p := by simpa using pow_le_pow_of_le_one hp0.le hp1 (by norm_num : 1 ≤ 4)
    rw [h1, mul_assoc]
    gcongr
  · rw [mul_div_assoc', div_le_one hδ]
    nlinarith

private theorem ref_quasi {x y p : ℝ} (hx : 0 ≤ x) (hx1 : 10000000 * x ≤ 1) (hy : 0 ≤ y)
    (hyx : y ≤ 800 * x * p) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    2000 * x * (1 - p) + y * (1 + 2000 * x * (1 - p)) ≤ 2000 * x * (1 - p / 2) := by
  have h0 : 0 ≤ 2000 * x * (1 - p) := mul_nonneg (by positivity) (by linarith)
  have h1 : 2000 * x * (1 - p) ≤ 1 / 4 := by nlinarith
  have h3 : 0 ≤ x * p := by positivity
  calc _ ≤ 2000 * x * (1 - p) + 800 * x * p * (5 / 4) :=
        add_le_add le_rfl (mul_le_mul hyx (by linarith) (by linarith) (by positivity))
    _ ≤ _ := by nlinarith

private theorem ref_norm {U U₁ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c' δ p X y r : ℝ} (hδ : 0 < δ)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hN₁ : ∀ ρ, 3 * (δ * p) ≤ ρ → ρ ≤ c' + 6 * δ * p →
      IsNormLocal 𝒞 ρ (ρ - 3 * (δ * p)) y (star U₁))
    (hN : ∀ ρ, 6 * δ * (1 - p) ≤ ρ → ρ ≤ c' + 6 * δ * p →
      IsNormLocal 𝒞 ρ (ρ - 6 * δ * (1 - p)) X (star U))
    (hy : 0 ≤ y) (hX : 0 ≤ X) (hr : X + y * (1 + X) ≤ r) (ρ : ℝ)
    (hρ : 6 * δ * (1 - p / 2) ≤ ρ) (hρc : ρ ≤ c' + 6 * δ * (p / 2)) :
    IsNormLocal 𝒞 ρ (ρ - 6 * δ * (1 - p / 2)) r (star (U₁ * U)) := by
  have hδp : 0 < δ * p := mul_pos hδ hp0
  have h3 : 0 ≤ δ * (1 - p) := mul_nonneg hδ.le (by linarith)
  have h1 := hN₁ ρ (by linarith) (by linarith)
  have h2 := hN (ρ - 3 * (δ * p)) (by linarith) (by linarith)
  rw [star_mul]
  exact (IsQuasiLocal.mul h2 h1 (by linarith) (by linarith) hy).mono (by linarith)
    (le_trans (le_of_eq (by ring)) hr)

/-- **Finitely many steps.** -/
theorem IsReferenceStage.exists_iterate (hs : IsReferenceStage h I J q Sm 𝒞 c A u V K v k)
    (hR : IsReference ω h I J q Sm 𝒞 Q Ω) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {c' : ℝ} (hc' : 0 ≤ c') (hc : c' + 6 * δ ≤ c) (hA0 : 0 ≤ A) (hu0 : 0 ≤ u)
    (hu : 10000000 * u ≤ δ ^ 2) (hA : A + 600 * (u / δ ^ 2) ≤ 1 / 16) (n : ℕ) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      IsReferenceStage h I J q Sm 𝒞 (c' + 6 * δ * (1 / 2) ^ n)
        (A + 600 * (u / δ ^ 2) * (1 - (1 / 2) ^ (2 * n))) (u * (1 / 32) ^ n) V' K' v' k' ∧
      IsEquivalent (fun x ↦ ∑ b, ω b * h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • Q + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧ Commute Q U ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 (c' + 6 * δ) (c' + 6 * δ * (1 / 2) ^ n)
        (2000 * (u / δ) * (1 - (1 / 2) ^ n)) U ∧
      ∀ ρ, 6 * δ * (1 - (1 / 2) ^ n) ≤ ρ → ρ ≤ c' + 6 * δ * (1 / 2) ^ n →
        IsNormLocal 𝒞 ρ (ρ - 6 * δ * (1 - (1 / 2) ^ n)) (2000 * (u / δ) * (1 - (1 / 2) ^ n))
          (star U) := by
  induction n with
  | zero =>
    refine ⟨1, 0, V, K, v, k, hs.mono (by simpa using hc) (by simp) (by simp), ?_,
      Commute.one_right Q, fun F _ _ ψ hψ ↦ hψ, isQuasiLocal_one hJ (by simp),
      fun ρ _ _ ↦ by rw [star_one]; exact isQuasiLocal_one one_pos (by simp)⟩
    simpa using IsEquivalent.refl
  | succ n ih =>
    obtain ⟨U, E, V', K', v', k', hs', hU, hQU, hF, hQ, hN⟩ := ih
    set p : ℝ := (1 / 2) ^ n with hpdef
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h32 : (1 / 32 : ℝ) ^ n = p ^ 5 := by
      rw [hpdef, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hp2n : (1 / 2 : ℝ) ^ (2 * n) = p ^ 2 := by rw [hpdef, ← pow_mul, mul_comm]
    obtain ⟨z1, z2, z3, z4, z5⟩ := ref_sizes hδ hδ1 hu0 hu hp0 hp1
    have hY0 : 0 ≤ u / δ ^ 2 := by positivity
    have hx0 : 0 ≤ u / δ := by positivity
    have hδp : 0 < δ * p := mul_pos hδ hp0
    rw [h32, hp2n] at hs'
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
    obtain ⟨U₁, E₁, V₁, K₁, v₁, k₁, hs₁, hU₁, hQU₁, hF₁, hQ₁, hN₁⟩ :=
      hs'.exists_next (δ := δ * p) hR hJ hI hδp (by nlinarith) (by nlinarith)
        (add_nonneg hA0 (mul_nonneg (by positivity) (by linarith)))
        (le_trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
          (by linarith [sq_nonneg p]))) hA) (by positivity) z1
    have hhalf : (1 / 2 : ℝ) ^ (n + 1) = p / 2 := by rw [pow_succ]; ring
    have h322 : (1 / 32 : ℝ) ^ (n + 1) = p ^ 5 / 32 := by rw [pow_succ, h32]; ring
    have hhalf2 : (1 / 2 : ℝ) ^ (2 * (n + 1)) = p ^ 2 / 4 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, hp2n]; ring
    have hc3 : c' + 6 * δ * p - 3 * (δ * p) = c' + 6 * δ * (p / 2) := by ring
    rw [hc3] at hs₁ hQ₁
    have hstage := hs₁.mono (c' := c' + 6 * δ * (1 / 2) ^ (n + 1))
      (A' := A + 600 * (u / δ ^ 2) * (1 - (1 / 2) ^ (2 * (n + 1))))
      (u' := u * (1 / 32) ^ (n + 1)) (by rw [hhalf]) (by
        rw [hhalf2]
        have := mul_nonneg hY0 (sq_nonneg p)
        linarith) (by rw [h322]; linarith)
    refine ⟨U₁ * U, E + E₁, V₁, K₁, v₁, k₁, hstage, ?_, hQU₁.mul_right hQU,
      fun F hFc hF' ψ hψ ↦ hF₁ F hFc hF' _ (hF F hFc hF' ψ hψ), ?_, fun ρ hρ hρc ↦ ?_⟩
    · have h1 := hU.trans (hU₁.add ((E : ℂ) • Q))
      have h2 : U₁ * ((E : ℂ) • Q) * star U₁ = (E : ℂ) • Q := by
        rw [mul_smul_comm, smul_mul_assoc, ← hQU₁.eq, mul_assoc,
          (Unitary.mem_iff.1 hU₁.mem_unitary).2, mul_one]
      rw [h2] at h1
      refine cast (congrArg _ ?_) h1
      push_cast
      rw [add_smul]
      abel
    · have h0 : 0 ≤ 2000 * (u / δ) * (1 - p) := mul_nonneg (by positivity) (by linarith)
      refine (hQ₁.mul hQ (by nlinarith) (by nlinarith) h0).mono (by rw [hhalf]) ?_
      rw [hhalf]
      exact ref_quasi hx0 z5 (by positivity) z4 hp0 hp1
    · rw [hhalf] at hρ hρc ⊢
      exact ref_norm hδ hp0 hp1 hN₁ hN (by positivity) (mul_nonneg (by positivity) (by linarith))
        (ref_quasi hx0 z5 (by positivity) z4 hp0 hp1) ρ hρ hρc

/-- The norm of the sum of the creators. -/
theorem IsReferenceStage.norm_creators_le (hs : IsReferenceStage h I J q Sm 𝒞 c A u V K v k)
    (hJ : 0 ≤ J) (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c) :
    ‖∑ X, (K X + star (K X))‖ ≤ 2 * J * (Fintype.card 𝔼 * u) := by
  have hk0 := hs.creator_nonneg
  have h0 : K ∅ = 0 := by
    have h1 : vacCut h I q ∅ = 1 := by
      classical
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
      rw [vacCut, labelCut_apply, ite_eq_left]
      · rfl
      · funext b
        have h1 : ¬I b ⊆ ∅ := fun h0 ↦ Finset.not_nonempty_empty ((hI b).mono h0)
        rw [energyLabel, energyLabel, ite_eq_right h1, ite_eq_right h1]
    have h2 := hs.mul_creator ∅
    rwa [h1, one_mul] at h2
  have hn : ∀ X, ‖K X + star (K X)‖ ≤ 2 * (k X * J) := fun X ↦ by
    have h1 : ‖K X‖ ≤ k X * J := by
      have h2 := HasColumn.norm_mul_labelCut_le (hs.creator_column X) (energyLabel h I X q)
      rwa [show K X * labelCut (energyLabel h I X) (energyLabel h I X q) = K X from
        hs.creator_mul X] at h2
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    linarith
  have h1 : ∀ X, ‖K X + star (K X)‖ ≤ ∑ e ∈ X, 2 * J * (Real.exp (c * X.card) * k X) := fun X ↦ by
    have hterm0 : ∀ e ∈ X, 0 ≤ 2 * J * (Real.exp (c * X.card) * k X) := fun _ _ ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hk0 X))
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · rw [h0, star_zero, add_zero, norm_zero, Finset.sum_empty]
    · refine le_trans ?_ (Finset.single_le_sum hterm0 he)
      have h3 : k X ≤ Real.exp (c * X.card) * k X :=
        le_mul_of_one_le_left (hk0 X) (Real.one_le_exp (by positivity))
      calc _ ≤ 2 * (k X * J) := hn X
        _ = 2 * J * k X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_)
  have h3 : ∑ X, ∑ e ∈ X, 2 * J * (Real.exp (c * X.card) * k X) =
      2 * J * ∑ e, ∑ X with e ∈ X, Real.exp (c * X.card) * k X := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e ↦ Finset.univ.filter fun X ↦ e ∈ X)
      fun X e ↦ by simp]
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hs.creator_weight e).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

/-- **The terms on large sets.** There are self-adjoint operators `G_X ∈ 𝒞_X`, which vanish on the
small sets and act on `Ω` like the interaction of the stage. -/
theorem IsReferenceStage.exists_terms (hs : IsReferenceStage h I J q Sm 𝒞 c A u V K v k)
    (hR : IsReference ω h I J q Sm 𝒞 Q Ω) :
    ∃ G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      (∀ X, G X ∈ 𝒞 X) ∧ (∀ X, IsSelfAdjoint (G X)) ∧ (∀ X, Sm X → G X = 0) ∧
      (∀ X, ‖G X‖ ≤ 3 * (v X * max (labelEnergy (energyLabel h I X q)) J)) ∧
      (∑ X, V X) Ω = (∑ X, G X) Ω := by
  classical
  let P : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := vacCut h I q
  have hPs : ∀ X, star (P X) = P X := fun X ↦ star_vacCut
  have hPq : ∀ X, P X Ω = Ω := hR.vacCut_state
  have hP1 : ∀ X, ‖P X‖ ≤ 1 := fun X ↦ norm_labelCut_le _
  let G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    if Sm X then 0 else V X * P X + P X * V X - P X * V X * P X
  have hw : ∀ X, 0 ≤ v X * max (labelEnergy (energyLabel h I X q)) J := fun X ↦
    mul_nonneg (hs.bounded.nonneg X) (le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine ⟨G, fun X ↦ ?_, fun X ↦ ?_, fun X hX ↦ ite_eq_left hX, fun X ↦ ?_, ?_⟩
  · by_cases hX : Sm X
    · rw [show G X = 0 from ite_eq_left hX]; exact Submodule.zero_mem _
    · rw [show G X = _ from ite_eq_right hX]
      have h1 := hs.bounded.mem X
      exact Submodule.sub_mem _ (Submodule.add_mem _ (hR.mul_vacCut_mem h1)
        (hR.vacCut_mul_mem h1)) (hR.mul_vacCut_mem (hR.vacCut_mul_mem h1))
  · by_cases hX : Sm X
    · rw [show G X = 0 from ite_eq_left hX]; exact .zero _
    · rw [show G X = _ from ite_eq_right hX, IsSelfAdjoint]
      simp only [star_sub, star_add, star_mul, hPs, (hs.isSelfAdjoint X).star_eq, mul_assoc]
      abel
  · by_cases hX : Sm X
    · rw [show G X = 0 from ite_eq_left hX, norm_zero]
      exact mul_nonneg (by norm_num) (hw X)
    · rw [show G X = _ from ite_eq_right hX]
      have h1 : ‖V X * P X‖ ≤ v X * max (labelEnergy (energyLabel h I X q)) J :=
        HasColumn.norm_mul_labelCut_le (hs.bounded.column X) _
      have h2 : ‖P X * V X‖ = ‖V X * P X‖ := by
        rw [← norm_star, star_mul, hPs, (hs.isSelfAdjoint X).star_eq]
      have h3 : ‖P X * V X * P X‖ ≤ ‖V X * P X‖ := by
        rw [mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP1 X))
      refine (norm_sub_le _ _).trans ?_
      have h4 := norm_add_le (V X * P X) (P X * V X)
      linarith
  · rw [_root_.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hX : Sm X
    · have h3 := DFunLike.congr_fun (hs.mul_vac X hX) Ω
      change V X (P X Ω) = 0 at h3
      rw [hPq] at h3
      rw [h3, show G X = 0 from ite_eq_left hX]; rfl
    · rw [show G X = _ from ite_eq_right hX]
      change _ = V X (P X Ω) + P X (V X Ω) - P X (V X (P X Ω))
      rw [hPq, add_sub_cancel_right]

/-- **A reference state is an eigenvector up to exponentially small local terms.** For every `κ₀ >
0` there are `a₀ > 0` and `C₀ ≥ 0` with the following property. Let `Ω` be a reference state
(`LGT.PatternGap.IsReference`), and let `V_X ∈ 𝒞_X` be self-adjoint with the bounds `v_X` relative
to the energy, `∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ α ≤ a₀` for every site `e`. Let `∑ h_b` on `q` inside
`X` be at most `J |X|`, let all sets with fewer than `n` sites be small, and let `η > 0`. Then for
`H = ∑_b ω_b h_b + ∑_X V_X` there are a unitary operator `U`, a number `E`, self-adjoint operators
`G_X ∈ 𝒞_X` and an operator `W` with `‖W‖ ≤ η` such that `Φ = U* Ω` satisfies `H Φ = E Φ + U* (∑_X
G_X + W) U Φ`, and

`∑_{X ∋ e} e^{3 κ₀ |X| / 8} ‖G_X‖ ≤ C₀ α J e^{-κ₀ n / 8}`

for every site `e`. `U` is quasi-local relative to the energies, and `U*` is quasi-local in the
norm at the rates between `κ₀ / 4` and `κ₀ / 2`. -/
theorem exists_referenceState {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C₀ : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {ω : B → ℝ} {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {q : 𝔼 → κ} {J : ℝ}
      {n : ℕ} {Sm : Finset 𝔼 → Prop}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Ω : ConfigL2 𝔼 κ}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {α η : ℝ},
      0 < J → (∀ b, (I b).Nonempty) → IsReference ω h I J q Sm 𝒞 Q Ω →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v α → 0 ≤ α → α ≤ a₀ → 0 < η →
      (∀ X, labelEnergy (energyLabel h I X q) ≤ J * X.card) →
      (∀ X : Finset 𝔼, X.card < n → Sm X) →
      ∃ (U W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
        (G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ X, G X ∈ 𝒞 X) ∧ (∀ X, IsSelfAdjoint (G X)) ∧
        HasWeight (3 * κ₀ / 8) (fun X ↦ ‖G X‖) (C₀ * α * J * Real.exp (-(κ₀ / 8 * n))) ∧ ‖W‖ ≤ η ∧
        (∀ x, (∑ b, ω b * h b x : ℝ) * star U Ω x + (∑ X, V X) (star U Ω) x =
          E * star U Ω x + (star U * (∑ X, G X + W) * U) (star U Ω) x) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C₀ * α) U ∧
        ∀ ρ, κ₀ / 4 ≤ ρ → ρ ≤ κ₀ / 2 → IsNormLocal 𝒞 ρ (ρ - κ₀ / 4) (C₀ * α) (star U) := by
  -- the constants
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmκ : m ≤ κ₀ := min_le_left _ _
  set δ : ℝ := m / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hδκ : 32 * δ ≤ κ₀ := by rw [hδ]; linarith
  set b₀ : ℝ := 4 / δ + 600 / δ ^ 2 with hb₀
  have hb0 : 0 < b₀ := by positivity
  set C₀ : ℝ := 3 * b₀ + 2000 / δ with hC₀
  refine ⟨min (δ ^ 2 / 10000000) (1 / (16 * b₀)), C₀, lt_min (by positivity) (by positivity),
    by positivity, ?_⟩
  intro 𝔼 κ B _ _ _ ω h I q J n Sm 𝒞 Q Ω V v α η hJ hI hR hV hVs hw hα0 hα hη hqJ hn
  classical
  have hv0 := hV.nonneg
  have hα1 : 10000000 * α ≤ δ ^ 2 := by
    have h1 := hα.trans (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith
  have hαb : 4 * α / δ + 600 * (α / δ ^ 2) = b₀ * α := by rw [hb₀]; ring
  have hα2 : 4 * α / δ + 600 * (α / δ ^ 2) ≤ 1 / 16 := by
    have h1 := hα.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hαb]; linarith
  have hC1 : 2000 * (α / δ) ≤ C₀ * α := by
    have h1 : C₀ * α = 3 * b₀ * α + 2000 * (α / δ) := by rw [hC₀]; ring
    rw [h1]
    linarith [show 0 ≤ 3 * b₀ * α by positivity]
  -- the first stage
  obtain ⟨E₀, V₀, K₀, hst, hsum⟩ := hR.exists_stage
    (V := fun _ ↦ (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (v := fun _ ↦ 0) (T := V) (τ := v)
    (c := κ₀ - δ) (A := 4 * α / δ) (u := α) hJ (isBoundedFamily_zero hJ) (fun _ ↦ .zero _)
    (fun _ _ ↦ zero_mul _) hV hVs (fun e ↦ by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
        ((((hw.one_add_card_mul hv0 hδ0 hδ1 hα0).const_mul (r := 2) zero_le_two) e).trans
          (le_of_eq (by ring)))
      ring) (hw.mono hv0 (by linarith) le_rfl)
  rw [Finset.sum_const_zero, zero_add] at hsum
  -- the number of steps
  have hlim : Tendsto (fun n : ℕ ↦ 2 * J * (Fintype.card 𝔼 * (α * (1 / 32 : ℝ) ^ n))) atTop
      (𝓝 (2 * J * (Fintype.card 𝔼 * (α * 0)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul α).const_mul
      _).const_mul _
  rw [mul_zero, mul_zero, mul_zero] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually_le_const hη).exists
  obtain ⟨U, E, V', K', v', k', hs', hU, hQU, hF, hQ, hNl⟩ :=
    hst.exists_iterate hR hJ hI hδ0 hδ1 (c' := κ₀ / 2) (by positivity) (by linarith)
      (by positivity) hα0 hα1 hα2 N
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  have hp1 : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hW := (hs'.norm_creators_le hJ.le hI (by positivity)).trans hN
  obtain ⟨G, hG, hGs, hG0, hGn, hGq⟩ := hs'.exists_terms hR
  have hv0' := hs'.bounded.nonneg
  have hUu := Unitary.mem_iff.1 hU.mem_unitary
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun hUu.2
  have hUV : IsEquivalent (fun x ↦ ∑ b, ω b * h b x) U (∑ X, V X)
      (((E₀ + E : ℝ) : ℂ) • Q + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) := by
    have h1 := hU.add ((E₀ : ℂ) • Q)
    rw [← hsum] at h1
    refine cast (congrArg _ ?_) h1
    have h2 : U * ((E₀ : ℂ) • Q) * star U = (E₀ : ℂ) • Q := by
      rw [mul_smul_comm, smul_mul_assoc, ← hQU.eq, mul_assoc, hUu.2, mul_one]
    rw [h2]
    push_cast
    rw [add_smul]
    abel
  refine ⟨U, ∑ X, (K' X + star (K' X)), E₀ + E + ∑ b, ω b * h b q, G, hU.mem_unitary, hF, hG, hGs,
    ?_, hW, fun x ↦ ?_, ?_, fun ρ hρ hρc ↦ ?_⟩
  · -- the weight
    have hA : 4 * α / δ + 600 * (α / δ ^ 2) * (1 - (1 / 2) ^ (2 * N)) ≤ b₀ * α := by
      rw [← hαb]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ (2 * N) by positivity]))
    have h1 : HasWeight (κ₀ / 2) (fun X ↦ 3 * J * ((1 + X.card) * v' X)) (3 * J * (b₀ * α)) :=
      (hs'.weight.mono (fun X ↦ mul_nonneg (by positivity) (hv0' X))
        (by linarith [show 0 ≤ 6 * δ * (1 / 2) ^ N by positivity]) hA).const_mul (by positivity)
    have h2 := sum_norm_le_of_large (c' := 3 * κ₀ / 8) (by linarith) (fun X hX ↦ hG0 X (hn X hX))
      (fun X ↦ (hGn X).trans (by
        have h3 : max (labelEnergy (energyLabel h I X q)) J ≤ J * (1 + X.card) :=
          max_le ((hqJ X).trans (by nlinarith)) (by
            have : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
            nlinarith)
        have h4 := mul_le_mul_of_nonneg_left h3 (hv0' X)
        calc _ ≤ 3 * (v' X * (J * (1 + X.card))) := by linarith
          _ = 3 * J * ((1 + X.card) * v' X) := by ring)) h1
    refine h2.mono (fun X ↦ norm_nonneg _) le_rfl ?_
    rw [show κ₀ / 2 - 3 * κ₀ / 8 = κ₀ / 8 by ring, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h5 : 0 ≤ 2000 / δ * (α * J) := by positivity
    calc 3 * J * (b₀ * α) = 3 * b₀ * (α * J) := by ring
      _ ≤ 3 * b₀ * (α * J) + 2000 / δ * (α * J) := by linarith
      _ = C₀ * α * J := by rw [hC₀]; ring
  · -- the eigenvalue equation
    have h1 := hUV.star_apply (χ := Ω) (ξ := ((∑ b, ω b * h b q : ℝ) : ℂ) • Ω) (fun y ↦ by
      change ((∑ b, ω b * h b q : ℝ) : ℂ) * Ω y = _
      by_cases hy : Ω y = 0
      · rw [hy, mul_zero, mul_zero]
      · simp only [hR.state y hy]) x
    rw [h1]
    set W := ∑ X, (K' X + star (K' X)) with hWdef
    have h2 : (((E₀ + E : ℝ) : ℂ) • Q + (∑ X, V' X + W)) Ω =
        ((E₀ + E : ℝ) : ℂ) • Ω + (∑ X, G X + W) Ω := by
      change ((E₀ + E : ℝ) : ℂ) • Q Ω + ((∑ X, V' X) Ω + W Ω) = _ + ((∑ X, G X) Ω + W Ω)
      rw [hR.unit_state, hGq]
    have h4 : (star U * (∑ X, G X + W) * U) (star U Ω) = star U ((∑ X, G X + W) Ω) := by
      change star U ((∑ X, G X + W) (U (star U Ω))) = _
      rw [hU1]
    rw [h2, h4]
    simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  · refine (hQ.mono_left (by linarith)).mono
      (by linarith [show 0 ≤ 6 * δ * (1 / 2) ^ N by positivity]) (le_trans ?_ hC1)
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · have h2 : 0 ≤ δ * (1 / 2) ^ N := by positivity
    refine (hNl ρ (by linarith) (by linarith)).mono (by linarith) (le_trans ?_ hC1)
    exact mul_le_of_le_one_right (by positivity) (by linarith)

end PatternGap

end LGT

end
