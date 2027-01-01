/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxStep
import LGTLean.Reduction.PatternGap

/-!
# A fixed number of local Schrieffer–Wolff steps above a degenerate low space

Let `H = H₀ + ∑_X T_X` with local self-adjoint terms of size `a` relative to the energies
`h_b ∈ {0} ∪ [J, ∞)`, with `P_X T_X P_X = 0` for the projections `P_X` onto the states without
energy inside `X`. After `m + 1` steps of `LGTLean/Reduction/FluxStep.lean`, with a loss `2 δ` of
the exponential weight in each (`LGT.PatternGap.exists_flux_steps`), a unitary operator transforms
`H` to `H₀ + ∑_X T'_X` with

* `T'` of size `7 a`;
* the part of `T'` that creates energy of size `r^(m + 1) a`, where `r = 1100 a / δ`;
* `P_X T'_X P_X = ½ P_X [S, K + K^*]_X P_X + L_X` with the generator `S` and the creators `K` of the
  first step, that is, the second order of perturbation theory, and `‖L_X‖ ≤ ℓ_X J` with `ℓ` of size
  `3 r² a`.

The unitary operator is quasi-local (`LGT.PatternGap.IsQuasiLocalAbove`) with the size `r`, and
`‖U A - A U‖ ≤ 8 a |X₀| ‖A‖` for bounded local observables `A` on `X₀`.

The bounds are uniform in the number of sites. The number of steps is fixed; nothing is said about
its limit.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {S T V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k : Finset 𝔼 → ℝ} {c a u δ : ℝ}

/-! ### Parts of the new terms -/

section Parts

omit [Fintype 𝔼] [Fintype B] in
/-- The states without energy inside a set have none inside its subsets. -/
theorem patternCut_mul_patternCut {X Z : Finset 𝔼} (hXZ : X ⊆ Z) :
    patternCut h I X * patternCut h I Z = patternCut h I Z := by
  have h1 := patternCut_mul_of_admissible_zero (h := h) (I := I)
    (W := 1 - patternCut h I X) (Y := X) (by rw [mul_sub, mul_one, patternCut_mul_self,
      sub_self]) hXZ
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  have h2 := congrArg star h1
  rw [star_mul, star_patternCut, star_patternCut] at h2
  exact h2.symm

omit [Fintype B] in
/-- **The commutators with terms that vanish on the states without energy** have no elements between
such states. -/
theorem patternPart_commFamily (hV : ∀ X, V X * patternCut h I X = 0)
    (hV' : ∀ X, patternCut h I X * V X = 0) (Z : Finset 𝔼) :
    patternPart h I Z (commFamily S V Z) = 0 := by
  rw [patternPart, commFamily, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  split_ifs with hXY
  · have hYZ : Y ⊆ Z := hXY.1 ▸ Finset.subset_union_right
    have h1 : V Y * patternCut h I Z = 0 := by
      rw [← patternCut_mul_patternCut hYZ, ← mul_assoc, hV, zero_mul]
    have h2 := patternCut_mul_of_admissible_zero (hV' Y) hYZ
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc (S X), h1, mul_zero, mul_zero, ← mul_assoc, h2,
      zero_mul, zero_mul, sub_zero]
  · rw [mul_zero, zero_mul]

omit [Fintype 𝔼] [Fintype B] in
theorem patternPart_add (X : Finset 𝔼) (A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    patternPart h I X (A + A') = patternPart h I X A + patternPart h I X A' := by
  rw [patternPart, mul_add, add_mul]; rfl

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPart_add (X : Finset 𝔼) (A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    creatorPart h I X (A + A') = creatorPart h I X A + creatorPart h I X A' := by
  simp only [creatorPart, mul_add, add_mul]
  abel

omit [Fintype 𝔼] [Fintype B] in
theorem diagonalPair_eq {X : Finset 𝔼} (hT : IsSelfAdjoint (T X)) :
    diagonalPair h I T X = patternPart h I X (T X) + excitedPart h I X (T X) := by
  have h1 := parts_add (h := h) (I := I) (X := X) hT
  rw [diagonalPair, creatorPair, sub_eq_iff_eq_add]
  conv_lhs => rw [← h1]
  abel

omit [Fintype 𝔼] [Fintype B] in
theorem patternCut_mul_excitedPart {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : IsSelfAdjoint A) : patternCut h I X * excitedPart h I X A = 0 := by
  have h1 := congrArg star (excitedPart_mul_patternCut (h := h) (I := I) (X := X) (T := A))
  rwa [star_mul, star_patternCut, (isSelfAdjoint_excitedPart hA).star_eq, star_zero] at h1

omit [Fintype 𝔼] [Fintype B] in
theorem patternPart_diagonalPair {X : Finset 𝔼} (hT : IsSelfAdjoint (T X)) :
    patternPart h I X (diagonalPair h I T X) = patternPart h I X (T X) := by
  rw [diagonalPair_eq hT, patternPart_add]
  have h1 : patternPart h I X (excitedPart h I X (T X)) = 0 := by
    rw [patternPart, mul_assoc, excitedPart_mul_patternCut, mul_zero]
  have h2 : patternPart h I X (patternPart h I X (T X)) = patternPart h I X (T X) := by
    simp only [patternPart, mul_assoc, patternCut_mul_self]
    rw [← mul_assoc (patternCut h I X) (patternCut h I X), patternCut_mul_self]
  rw [h1, h2, add_zero]

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPart_diagonalPair {X : Finset 𝔼} (hT : IsSelfAdjoint (T X)) :
    creatorPart h I X (diagonalPair h I T X) = 0 := by
  rw [diagonalPair_eq hT, creatorPart_add]
  have h1 : creatorPart h I X (excitedPart h I X (T X)) = 0 := by
    rw [creatorPart, mul_assoc, excitedPart_mul_patternCut, mul_zero, sub_zero]
  have h2 : creatorPart h I X (patternPart h I X (T X)) = 0 := by
    simp only [creatorPart, patternPart, mul_assoc, patternCut_mul_self]
    rw [← mul_assoc (patternCut h I X) (patternCut h I X), patternCut_mul_self, sub_self]
  rw [h1, h2, add_zero]

end Parts

/-! ### Stages -/

/-- **A stage**: self-adjoint terms `T_X` of size `a`, whose creators have the size `u`. -/
structure IsFluxStage (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c a u : ℝ)
    (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ k : Finset 𝔼 → ℝ) : Prop where
  bounded : IsBoundedFamily h I J 𝒞 T τ
  isSelfAdjoint : ∀ X, IsSelfAdjoint (T X)
  creator_nonneg : ∀ X, 0 ≤ k X
  creator_column : ∀ X, HasColumn (energyLabel h I X) 1 (creatorPart h I X (T X)) fun _ ↦ k X * J
  weight : HasWeight c τ a
  creator_weight : HasWeight c k u

theorem IsFluxStage.mono {c' a' u' : ℝ} (hs : IsFluxStage h I J 𝒞 c a u T τ k) (hc : c' ≤ c)
    (ha : a ≤ a') (hu : u ≤ u') : IsFluxStage h I J 𝒞 c' a' u' T τ k :=
  { hs with
    weight := hs.weight.mono hs.bounded.nonneg hc ha
    creator_weight := hs.creator_weight.mono hs.creator_nonneg hc hu }

/-- The terms that one step adds. -/
def fluxTerms (I : B → Finset 𝔼) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (T Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T) X +
    (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X + Q X

/-- **One step for a stage.** The new terms are the old ones without the creators, and terms of size
`150 (u / δ) a`. The last statement gives the terms `Q` of higher order as a series of iterated
commutators. -/
theorem IsFluxStage.exists_next (hs : IsFluxStage h I J 𝒞 c a u T τ k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hδ : 0 < δ)
    (hc : 2 * δ ≤ c) (hu0 : 0 ≤ u) (hua : u ≤ a) (hu : u ≤ δ / 400) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (q α : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 Q q ∧ HasWeight (c - 2 * δ) q (16000 * (u / δ) ^ 2 * a) ∧
      IsBoundedFamily h I J 𝒞 (fluxTerms I hJ hh T Q) α ∧
      HasWeight (c - 2 * δ) α (150 * (u / δ) * a) ∧
      IsFluxStage h I J 𝒞 (c - 2 * δ) (a + 2 * u + 150 * (u / δ) * a) (150 * (u / δ) * a)
        (fun X ↦ diagonalPair h I T X + fluxTerms I hJ hh T Q X) (fun X ↦ τ X + 2 * k X + α X) α ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X)
        (∑ X, (diagonalPair h I T X + fluxTerms I hJ hh T Q X)) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove h I J 𝒞 c (c - 2 * δ) (132 * (u / δ)) U ∧ IsNearlyLocal 𝒞 (4 * u) U ∧
      HasConjBound 𝒞 c (2 * u) U ∧ HasLocalInverse 𝒞 c (2 * δ) (132 * (u / δ)) U ∧
      ∀ X, HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ : ℂ) •
          (commFamily (fluxGenerator I hJ hh T))^[n + 1]
            (commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T)) X +
        ((((n + 2).factorial : ℝ)⁻¹ - ((n + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
          (commFamily (fluxGenerator I hJ hh T))^[n + 1]
            (commFamily (fluxGenerator I hJ hh T) (creatorPair h I T)) X) (Q X) := by
  obtain ⟨U, Q, q, hQ, hQs, hQw, hU, hF, hUQ, hUN, hUC₁, hUC₂, hser⟩ :=
    exists_flux_step h𝒞 hJ hh hs.bounded
    hs.isSelfAdjoint hs.creator_nonneg hs.creator_column hs.weight hs.creator_weight hδ hc hu0
    hua hu
  have ha0 : 0 ≤ a := hu0.trans hua
  have hS := star_fluxGenerator (I := I) (T := T) hJ hh
  have hSm := fluxGenerator_mem h𝒞 hJ hh hs.bounded.mem
  have hSo : ∀ X, HasRaise h I J X (fluxGenerator I hJ hh T X) (2 * k X) := fun X ↦
    hasRaise_fluxGenerator h𝒞 hJ hh hs.bounded.mem (hs.creator_column X)
  have hk0 := hs.creator_nonneg
  have ho0 : ∀ X, 0 ≤ 2 * k X := fun X ↦ mul_nonneg zero_le_two (hk0 X)
  have hKs : ∀ X, IsSelfAdjoint (creatorPair h I T X) := fun X ↦ IsSelfAdjoint.add_star_self _
  have hRs : ∀ X, IsSelfAdjoint (diagonalPair h I T X) := fun X ↦ (hs.isSelfAdjoint X).sub (hKs X)
  have hKb : IsBoundedFamily h I J 𝒞 (creatorPair h I T) fun X ↦ 2 * k X :=
    ⟨creatorPair_mem h𝒞 hs.bounded.mem, ho0, fun X ↦ by
      have h1 := hasColumn_star (creatorPart_mul_patternCut (h := h) (I := I) (X := X) (T := T X))
        (mul_nonneg (hk0 X) hJ.le) (g := 1) zero_le_one (hs.creator_column X)
      refine (HasColumn.add (hs.creator_column X) h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
      rw [Pi.one_apply, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hk0 X)]⟩
  have hRb : IsBoundedFamily h I J 𝒞 (diagonalPair h I T) fun X ↦ τ X + 2 * k X :=
    ⟨fun X ↦ Submodule.sub_mem _ (hs.bounded.mem X) (hKb.mem X),
      fun X ↦ add_nonneg (hs.bounded.nonneg X) (ho0 X), fun X ↦ by
        have h1 := HasColumn.add (hs.bounded.column X) (HasColumn.smul (hKb.column X) (-1))
          fun _ ↦ zero_le_one
        rw [neg_one_smul, ← sub_eq_add_neg] at h1
        exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring)⟩
  have how : HasWeight c (fun X ↦ 2 * k X) (2 * u) := hs.creator_weight.const_mul zero_le_two
  have hRw : HasWeight c (fun X ↦ τ X + 2 * k X) (3 * a) := fun e ↦
    ((hs.weight.add how) e).trans (by linarith)
  have hCR := hRb.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo
  have hCK := hKb.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo
  have hCRw := (hasWeight_commSize (c := c) (by linarith) hδ ho0 hRb.nonneg how hRw
    (by positivity) (by positivity)).const_mul (r := 6) (by norm_num)
  have hCKw := (hasWeight_commSize (c := c) (by linarith) hδ ho0 ho0 how how (by positivity)
    (by positivity)).const_mul (r := 6) (by norm_num)
  let α : Finset 𝔼 → ℝ := fun X ↦
    6 * commSize (fun X ↦ 2 * k X) (fun X ↦ τ X + 2 * k X) X +
      2⁻¹ * (6 * commSize (fun X ↦ 2 * k X) (fun X ↦ 2 * k X) X) + q X
  have hAb : IsBoundedFamily h I J 𝒞 (fluxTerms I hJ hh T Q) α :=
    ⟨fun X ↦ Submodule.add_mem _ (Submodule.add_mem _ (hCR.mem X)
        (Submodule.smul_mem _ _ (hCK.mem X))) (hQ.mem X),
      fun X ↦ add_nonneg (add_nonneg (hCR.nonneg X) (mul_nonneg (by norm_num) (hCK.nonneg X)))
        (hQ.nonneg X), fun X ↦
          (HasColumn.add (HasColumn.add (hCR.column X) ((hCK.column X).smul (2⁻¹ : ℂ))
            fun _ ↦ zero_le_one) (hQ.column X) fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq (by
              have h1 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by rw [norm_inv, Complex.norm_ofNat]
              rw [h1]; simp only [α]; ring)⟩
  have hAs : ∀ X, IsSelfAdjoint (fluxTerms I hJ hh T Q X) := fun X ↦
    ((isSelfAdjoint_commFamily hS hRs X).add (IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
      (isSelfAdjoint_commFamily hS hKs X))).add (hQs X)
  have hαw : HasWeight (c - 2 * δ) α (150 * (u / δ) * a) := fun e ↦ by
    have h1 := (((hCRw.mono hCR.nonneg (by linarith : c - 2 * δ ≤ c - δ) le_rfl).add
      ((hCKw.mono hCK.nonneg (by linarith : c - 2 * δ ≤ c - δ) le_rfl).const_mul
        (r := 2⁻¹) (by norm_num))).add hQw) e
    refine h1.trans ?_
    have hy : 0 ≤ u / δ := by positivity
    have hy1 : u / δ ≤ 1 / 400 := by rw [div_le_iff₀ hδ]; linarith
    have h2 : 6 * (2 * (2 * u) * (3 * a) / δ) + 2⁻¹ * (6 * (2 * (2 * u) * (2 * u) / δ)) +
        16000 * (u / δ) ^ 2 * a = (u / δ) * (72 * a + 24 * u + 16000 * (u / δ) * a) := by ring
    rw [h2, show 150 * (u / δ) * a = u / δ * (150 * a) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hy
    nlinarith [mul_le_mul_of_nonneg_right hy1 ha0]
  refine ⟨U, Q, q, α, hQ, hQw, hAb, hαw,
    ⟨⟨fun X ↦ Submodule.add_mem _ (hRb.mem X) (hAb.mem X),
      fun X ↦ add_nonneg (hRb.nonneg X) (hAb.nonneg X), fun X ↦
        (HasColumn.add (hRb.column X) (hAb.column X) fun _ ↦ zero_le_one).mono
          fun l ↦ le_of_eq (by ring)⟩,
      fun X ↦ (hRs X).add (hAs X), hAb.nonneg, fun X ↦ ?_, fun e ↦ ?_, hαw⟩, ?_, hF, hUQ,
    hUN, hUC₁, hUC₂, hser⟩
  · rw [creatorPart_add, creatorPart_diagonalPair (hs.isSelfAdjoint X), zero_add]
    exact hasColumn_creatorPart hJ.le (hAb.column X)
  · have h1 := ((((hs.weight.add how).mono hRb.nonneg (by linarith : c - 2 * δ ≤ c) le_rfl).add
      hαw) e)
    exact h1
  · refine cast (congrArg _ (Finset.sum_congr rfl fun X _ ↦ ?_)) hU
    rw [fluxTerms, add_assoc, add_assoc, add_assoc]

/-- **A property of the families that the operations of a step preserve**, such as the invariance
under a symmetry of the energies: linear combinations, convergent series, the creators, the
generator and the commutators. -/
structure IsStepStable (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (𝓕 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop) : Prop where
  add : ∀ {V V'}, 𝓕 V → 𝓕 V' → 𝓕 fun X ↦ V X + V' X
  smul : ∀ (z : ℂ) {V}, 𝓕 V → 𝓕 fun X ↦ z • V X
  hasSum : ∀ {V : ℕ → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Q}, (∀ m, 𝓕 (V m)) →
    (∀ X, HasSum (fun m ↦ V m X) (Q X)) → 𝓕 Q
  creatorPair : ∀ {V}, 𝓕 V → 𝓕 (creatorPair h I V)
  fluxGenerator : ∀ {V}, 𝓕 V → 𝓕 (fluxGenerator I hJ hh V)
  commFamily : ∀ {S V}, 𝓕 S → 𝓕 V → 𝓕 (commFamily S V)

/-- **The new terms of a step have the property**, if they are given by the series of
`LGT.PatternGap.IsFluxStage.exists_next`. -/
theorem IsStepStable.next {hJ : 0 < J} {hh : ∀ b x, h b x = 0 ∨ J ≤ h b x}
    {𝓕 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop} (h𝓕 : IsStepStable h I hJ hh 𝓕)
    (hT : 𝓕 T) {Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hQ : ∀ X, HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ : ℂ) •
          (PatternGap.commFamily (PatternGap.fluxGenerator I hJ hh T))^[n + 1]
            (PatternGap.commFamily (PatternGap.fluxGenerator I hJ hh T) (diagonalPair h I T)) X +
        ((((n + 2).factorial : ℝ)⁻¹ - ((n + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
          (PatternGap.commFamily (PatternGap.fluxGenerator I hJ hh T))^[n + 1]
            (PatternGap.commFamily (PatternGap.fluxGenerator I hJ hh T)
              (PatternGap.creatorPair h I T)) X) (Q X)) :
    𝓕 fun X ↦ diagonalPair h I T X + fluxTerms I hJ hh T Q X := by
  have hS := h𝓕.fluxGenerator hT
  have hK := h𝓕.creatorPair hT
  have hR : 𝓕 (diagonalPair h I T) := by
    have h1 := h𝓕.add hT (h𝓕.smul (-1) hK)
    refine cast (congrArg 𝓕 (funext fun X ↦ ?_)) h1
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  have hit : ∀ {V}, 𝓕 V → ∀ m : ℕ,
      𝓕 ((PatternGap.commFamily (PatternGap.fluxGenerator I hJ hh T))^[m] V) := fun {V} hV m ↦ by
    induction m with
    | zero => exact hV
    | succ m ih => rw [Function.iterate_succ_apply']; exact h𝓕.commFamily hS ih
  have hQ' : 𝓕 Q := h𝓕.hasSum (fun m ↦ h𝓕.add (h𝓕.smul _ (hit (h𝓕.commFamily hS hR) (m + 1)))
    (h𝓕.smul _ (hit (h𝓕.commFamily hS hK) (m + 1)))) hQ
  exact h𝓕.add hR (h𝓕.add (h𝓕.add (h𝓕.commFamily hS hR)
    (h𝓕.smul _ (h𝓕.commFamily hS hK))) hQ')

/-! ### The steps -/

/-- **A fixed number of local Schrieffer–Wolff steps above a degenerate low space.** -/
theorem exists_flux_steps (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTP : ∀ X, patternPart h I X (T X) = 0)
    (hτw : HasWeight c τ a) (ha0 : 0 ≤ a) (hδ : 0 < δ) (ha : 1100 * a / δ ≤ 1 / 2) (m : ℕ)
    (hc : 2 * (m + 1) * δ ≤ c) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (T' L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ' k ℓ : Finset 𝔼 → ℝ),
      IsFluxStage h I J 𝒞 (c - 2 * (m + 1) * δ) (7 * a) ((1100 * a / δ) ^ (m + 1) * a) T' τ' k ∧
      (∀ X, patternPart h I X (T' X) = patternPart h I X ((2⁻¹ : ℂ) •
        commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X) + L X) ∧
      (∀ X, 0 ≤ ℓ X) ∧ (∀ X, ‖L X‖ ≤ ℓ X * J) ∧
      HasWeight (c - 2 * (m + 1) * δ) ℓ (3 * (1100 * a / δ) ^ 2 * a) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X) (∑ X, T' X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove h I J 𝒞 c (c - 2 * (m + 1) * δ) (1100 * a / δ) U ∧
      IsNearlyLocal 𝒞 (8 * a) U ∧ HasConjBound 𝒞 (c - 2 * (m + 1) * δ) (4 * a) U ∧
      HasLocalInverse 𝒞 (c - 2 * (m + 1) * δ) (2 * (m + 1) * δ) (1100 * a / δ) U := by
  set r := 1100 * a / δ with hr
  have hr0 : 0 ≤ r := by positivity
  have hra : 1100 * a = r * δ := by rw [hr]; field_simp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- a stronger statement for the induction
  have key : ∀ j : ℕ, j ≤ m → ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (T' L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ' k ℓ : Finset 𝔼 → ℝ),
      IsFluxStage h I J 𝒞 (c - 2 * (j + 1) * δ) (7 * a - 6 * (r ^ (j + 1) * a)) (r ^ (j + 1) * a)
        T' τ' k ∧
      (∀ X, patternPart h I X (T' X) = patternPart h I X ((2⁻¹ : ℂ) •
        commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X) + L X) ∧
      (∀ X, 0 ≤ ℓ X) ∧ (∀ X, ‖L X‖ ≤ ℓ X * J) ∧
      HasWeight (c - 2 * (j + 1) * δ) ℓ (3 * r ^ 2 * a - 2 * (r ^ (j + 2) * a)) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X) (∑ X, T' X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove h I J 𝒞 c (c - 2 * (j + 1) * δ) (r - r ^ (j + 2)) U ∧
      IsNearlyLocal 𝒞 (8 * a - 8 * (r ^ (j + 1) * a)) U ∧
      HasConjBound 𝒞 (c - 2 * (j + 1) * δ) (4 * a - 4 * (r ^ (j + 1) * a)) U ∧
      HasLocalInverse 𝒞 (c - 2 * (j + 1) * δ) (2 * (j + 1) * δ) (r - r ^ (j + 2)) U := by
    intro j
    induction j with
    | zero =>
      intro _
      have hs : IsFluxStage h I J 𝒞 c a a T τ τ :=
        ⟨hT, hTs, hT.nonneg, fun X ↦ hasColumn_creatorPart hJ.le (hT.column X), hτw, hτw⟩
      obtain ⟨U, Q, q, α, hQ, hQw, -, -, hs', hU, hF, hUQ, hUN, hUC, hUI, -⟩ :=
        hs.exists_next h𝒞 hJ hh hδ (by nlinarith) ha0 le_rfl (by nlinarith)
      have hq : a / δ = r / 1100 := by rw [hr]; ring
      have hsize : 132 * (a / δ) ≤ r - r ^ (0 + 2) := by
        have h1 : r ^ (0 + 2) = r * r := by ring
        have h2 : r * r ≤ 1 / 2 * r := mul_le_mul_of_nonneg_right ha hr0
        rw [hq, h1]
        linarith
      refine ⟨U, _, fun X ↦ patternPart h I X (Q X), _, α, q, hs'.mono
        (by push_cast; linarith) ?_ ?_, fun X ↦ ?_, hQ.nonneg,
          fun X ↦ norm_patternPart_le hJ.le (hQ.column X), hQw.mono hQ.nonneg
            (by push_cast; linarith) ?_, hU, hF, hUQ.mono (by push_cast; linarith) hsize,
          hUN.mono ?_, hUC.mono (by push_cast; linarith) ?_,
          hUI.mono (by push_cast; linarith) (by push_cast; linarith) hsize⟩
      · rw [hq]; nlinarith [mul_nonneg hr0 ha0, mul_le_mul_of_nonneg_right ha ha0]
      · rw [hq]; nlinarith [mul_nonneg hr0 ha0]
      · have h1 : ∀ X, diagonalPair h I T X = excitedPart h I X (T X) := fun X ↦ by
          rw [diagonalPair_eq (hTs X), hTP, zero_add]
        have h2 : patternPart h I X
            (commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T) X) = 0 :=
          patternPart_commFamily (fun Y ↦ by rw [h1, excitedPart_mul_patternCut])
            (fun Y ↦ by rw [h1, patternCut_mul_excitedPart (hTs Y)]) X
        rw [patternPart_add, patternPart_diagonalPair (hTs X), hTP, zero_add, fluxTerms,
          patternPart_add, patternPart_add, h2, zero_add]
      · rw [hq]; nlinarith [mul_nonneg (sq_nonneg r) ha0]
      · have h1 := mul_le_mul_of_nonneg_right ha ha0
        rw [zero_add, pow_one]
        linarith
      · have h1 := mul_le_mul_of_nonneg_right ha ha0
        rw [zero_add, pow_one]
        linarith
    | succ j ih =>
      intro hj
      obtain ⟨U, T₁, L, τ₁, k, ℓ, hs, hL, hℓ0, hLn, hℓw, hU, hF, hUQ, hUN, hUC, hUI⟩ :=
        ih (Nat.le_of_succ_le hj)
      have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      set v := r ^ (j + 1) * a with hv
      have hv0 : 0 ≤ v := by positivity
      have hva : v ≤ a / 2 := by
        rw [hv, pow_succ]
        have h1 : r ^ j ≤ 1 := pow_le_one₀ hr0 (by linarith)
        have h2 : r ^ j * r ≤ 1 / 2 := by nlinarith [pow_nonneg hr0 j]
        nlinarith
      have hs₁ : IsFluxStage h I J 𝒞 (c - 2 * (j + 1) * δ) (7 * a) v T₁ τ₁ k :=
        hs.mono le_rfl (by linarith) le_rfl
      obtain ⟨U', Q, q, α, -, -, hAb, hαw, hs', hU', hF', hUQ', hUN', hUC', hUI', -⟩ :=
        hs₁.exists_next h𝒞 hJ hh hδ (by nlinarith) hv0 (by linarith) (by nlinarith)
      have hq : 150 * (v / δ) * (7 * a) = 1050 / 1100 * (r * v) := by
        rw [hr]; ring
      have hrv : r ^ (j + 1 + 1) * a = r * v := by rw [hv]; ring
      have hrv' : r ^ (j + 1 + 2) * a = r * (r * v) := by rw [hv]; ring
      have hrv'' : r ^ (j + 2) * a = r * v := by rw [hv]; ring
      have hrv0 : 0 ≤ r * v := mul_nonneg hr0 hv0
      have hrv1 : r * v ≤ v / 2 := by nlinarith
      have hrv2 : r * (r * v) ≤ r * v / 2 := by nlinarith
      rw [hq] at hαw hs'
      have hsize : r - r ^ (j + 2) + 132 * (v / δ) * (1 + (r - r ^ (j + 2))) ≤
          r - r ^ (j + 1 + 2) := by
        have h1 : 132 * (v / δ) = 132 / 1100 * r ^ (j + 2) := by
          have h2 : a / δ = r / 1100 := by rw [hr]; ring
          rw [hv, mul_div_assoc, h2]; ring
        have h2 : 0 ≤ r ^ (j + 2) := by positivity
        have h3 : r ^ (j + 1 + 2) ≤ r ^ (j + 2) / 2 := by
          rw [show j + 1 + 2 = j + 2 + 1 by ring, pow_succ]
          nlinarith
        rw [h1]
        nlinarith
      -- the size of the terms before this step
      have hw := hs.weight
      refine ⟨U' * U, _, fun X ↦ L X + patternPart h I X (fluxTerms I hJ hh T₁ Q X), _, α,
        fun X ↦ ℓ X + α X,
        ⟨hs'.bounded, hs'.isSelfAdjoint, hs'.creator_nonneg, hs'.creator_column, fun e ↦ ?_,
          hs'.creator_weight.mono hs'.creator_nonneg (by push_cast; linarith) ?_⟩,
        fun X ↦ ?_, fun X ↦ add_nonneg (hℓ0 X) (hAb.nonneg X), fun X ↦ ?_, fun e ↦ ?_,
        hU.trans hU', fun F hFc hF₀ ψ hψ ↦ hF' F hFc hF₀ _ (hF F hFc hF₀ ψ hψ),
        (hUQ'.mul hUQ (by nlinarith) (by linarith) ?_).mono (by push_cast; linarith) hsize,
        (hUN'.mul hUN (norm_le_one_of_mem_unitary hU.mem_unitary)
          (norm_le_one_of_mem_unitary hU'.mem_unitary)).mono ?_,
        (hUC'.mul hUC).mono (by push_cast; linarith) ?_,
        (hUI'.mul hUI le_rfl (by positivity) (by positivity) (by positivity)).mono
          (by push_cast; linarith) (by push_cast; linarith) hsize⟩
      · have h1 := (((hw.add (hs.creator_weight.const_mul (r := 2) zero_le_two)).mono
          (fun X ↦ add_nonneg (hs.bounded.nonneg X) (mul_nonneg zero_le_two (hs.creator_nonneg X)))
          (by linarith : c - 2 * (j + 1) * δ - 2 * δ ≤ c - 2 * (j + 1) * δ) le_rfl).add hαw) e
        rw [show c - 2 * ((j + 1 : ℕ) + 1) * δ = c - 2 * (j + 1) * δ - 2 * δ by push_cast; ring]
        refine h1.trans ?_
        rw [hrv]
        nlinarith
      · rw [hrv]; nlinarith
      · rw [patternPart_add, patternPart_diagonalPair (hs.isSelfAdjoint X), hL X, add_assoc]
      · refine (norm_add_le _ _).trans ?_
        rw [add_mul]
        exact add_le_add (hLn X) (norm_patternPart_le hJ.le (hAb.column X))
      · have h1 := ((hℓw.mono hℓ0
          (by linarith : c - 2 * (j + 1) * δ - 2 * δ ≤ c - 2 * (j + 1) * δ) le_rfl).add hαw) e
        rw [show c - 2 * ((j + 1 : ℕ) + 1) * δ = c - 2 * (j + 1) * δ - 2 * δ by push_cast; ring]
        refine h1.trans ?_
        rw [hrv', hrv'']
        nlinarith
      · -- the sizes for the local observables
        exact sub_nonneg.2 (pow_le_of_le_one hr0 (by linarith) (by omega))
      · rw [hrv]
        linarith
      · rw [hrv]
        linarith
  obtain ⟨U, T', L, τ', k, ℓ, hs, hL, hℓ0, hLn, hℓw, hU, hF, hUQ, hUN, hUC, hUI⟩ := key m le_rfl
  have h1 : 0 ≤ r ^ (m + 1) * a := by positivity
  have h2 : 0 ≤ r ^ (m + 2) * a := by positivity
  exact ⟨U, T', L, τ', k, ℓ, hs.mono le_rfl (by linarith) le_rfl, hL, hℓ0, hLn,
    hℓw.mono hℓ0 le_rfl (by linarith), hU, hF,
    hUQ.mono le_rfl (sub_le_self _ (by positivity)), hUN.mono (by linarith),
    hUC.mono le_rfl (by linarith), hUI.mono le_rfl le_rfl (sub_le_self _ (by positivity))⟩

end PatternGap

end LGT

end
