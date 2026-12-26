/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveSymmetry

/-!
# The recursion above patterns for invariant families

One step of the block-diagonalization above patterns (`LGT.PatternGap.IsStage.exists_step`) gives
new terms on every set `X` of sites. In `LGT.PatternGap.IsStage.exists_next` they are split into a
constant, creators and a term that vanishes on the patterns, each on the same set `X`. This is
possible only if the new terms have the same value on all patterns
(`LGT.PatternGap.IsPatternSpace.scalar`). If the patterns are different locally, the values
are different, and one has to move them to other sets, which may need a symmetry that relates the
terms to each other.

* `LGT.PatternGap.HasSplitting` is the statement that the terms with a property `ℱ` can be split
  after such a rearrangement, with sizes larger by a constant factor `C_s`, and that the new terms
  have the property.
* The property used is the invariance `W T_X W^* = T_{π X}` under a symmetry `W` of the energies.
  The solution of the linear equation of a step is a series whose terms are functions of the terms
  of the stage that commute with the symmetry, so it is invariant
  (`LGT.PatternGap.IsEnergySymmetry.conj_solution`), and so are the new terms.
* `LGT.PatternGap.HasSplitting.hasStepRule`: with a splitting the recursion works
  (`LGT.PatternGap.HasStepRule`), and `LGT.PatternGap.exists_transform_of_splitting` gives the
  transformation of the interaction.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum NormedSpace
open scoped lp InnerProductSpace NNReal Topology

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T V K O S : OpFamily 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u δ : ℝ}
  {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B} {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-! ### Invariant families -/

omit [Fintype 𝔼] [Fintype B] [DecidableEq 𝔼] in
/-- A sum of invariant families is invariant. -/
theorem conjFamily_hasSum {T : ℕ → OpFamily 𝔼 κ} {O : OpFamily 𝔼 κ}
    (hT : ∀ X, HasSum (fun j ↦ T j X) (O X)) (hi : ∀ j, conjFamily π W (T j) = T j) :
    conjFamily π W O = O := funext fun X ↦ by
  refine ((((hT (X.map π.symm.toEmbedding)).mul_left W).mul_right (star W)).congr_fun
    fun j ↦ ?_).unique (hT X)
  exact (congrFun (hi j) X).symm

omit [Fintype 𝔼] [Fintype B] [DecidableEq 𝔼] in
theorem conjFamily_complex_smul (z : ℂ) (T : OpFamily 𝔼 κ) :
    conjFamily π W (z • T) = z • conjFamily π W T := funext fun X ↦ by
  change W * (z • _) * star W = z • (W * _ * star W)
  rw [mul_smul_comm, smul_mul_assoc]

omit [Fintype 𝔼] [Fintype B] [DecidableEq 𝔼] in
theorem conjFamily_sub (T V : OpFamily 𝔼 κ) :
    conjFamily π W (T - V) = conjFamily π W T - conjFamily π W V := funext fun X ↦ by
  change W * (_ - _) * star W = _
  rw [mul_sub, sub_mul]; rfl

namespace IsEnergySymmetry

variable (hW : IsEnergySymmetry h I π σ W)

include hW

omit [Fintype 𝔼] [Fintype B] in
theorem conjFamily_star (T : OpFamily 𝔼 κ) :
    conjFamily π W (star T) = star (conjFamily π W T) := funext fun _ ↦ (hW.star_conj _).symm

omit [Fintype B] in
theorem linearTerm_conjFamily (V O : OpFamily 𝔼 κ) :
    linearTerm h I (conjFamily π W V) (conjFamily π W O) = conjFamily π W (linearTerm h I V O) :=
  funext fun Z ↦ by
    change _ = W * linearTerm h I V O _ * star W
    have hbij : Function.Bijective fun X : Finset 𝔼 ↦ X.map π.symm.toEmbedding :=
      ⟨fun X Y hXY ↦ by
        have h1 := congrArg (fun X ↦ X.map π.toEmbedding) hXY
        simpa only [map_perm_symm] using h1, fun X ↦ ⟨X.map π.toEmbedding, map_symm_perm π X⟩⟩
    simp only [linearTerm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bijective _ hbij (by simp) fun X _ ↦
      Finset.sum_bijective _ hbij (by simp) fun Y _ ↦ ?_
    have h1 : X ∪ Y = Z ↔
        X.map π.symm.toEmbedding ∪ Y.map π.symm.toEmbedding = Z.map π.symm.toEmbedding := by
      rw [← Finset.map_union, hbij.1.eq_iff (a := X ∪ Y) (b := Z)]
    simp only [h1]
    split_ifs
    · rw [hW.conj_mul, hW.conj_mul, hW.patternCut_conj]; rfl
    · rw [mul_zero, zero_mul]

theorem conj_solutionTerm (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hV : conjFamily π W V = V) (hK : conjFamily π W K = K) (j : ℕ) :
    conjFamily π W (solutionTerm (I := I) hJ hh V K j) = solutionTerm (I := I) hJ hh V K j := by
  induction j with
  | zero =>
    funext Z
    change W * (invEnergy h I _ J hJ hh * K _) * star W = invEnergy h I Z J hJ hh * K Z
    rw [hW.conj_mul, hW.invEnergy_conj]
    exact congrArg _ (congrFun hK Z)
  | succ j ih =>
    funext Z
    change W * -(invEnergy h I _ J hJ hh * linearTerm h I V (solutionTerm hJ hh V K j) _) *
      star W = -(invEnergy h I Z J hJ hh * linearTerm h I V (solutionTerm hJ hh V K j) Z)
    rw [mul_neg, neg_mul, hW.conj_mul, hW.invEnergy_conj]
    have h1 := hW.linearTerm_conjFamily V (solutionTerm (I := I) hJ hh V K j)
    rw [hV, ih] at h1
    exact congrArg (fun A ↦ -(invEnergy h I Z J hJ hh * A)) (congrFun h1 Z).symm

/-- **The solution of the linear equation has the symmetries of the equation.** -/
theorem conj_solution (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hV : conjFamily π W V = V) (hK : conjFamily π W K = K)
    (hO : ∀ Z, HasSum (fun j ↦ solutionTerm (I := I) hJ hh V K j Z) (O Z)) :
    conjFamily π W O = O :=
  conjFamily_hasSum hO (hW.conj_solutionTerm hJ hh hV hK)

omit [Fintype 𝔼] [Fintype B] in
theorem conj_stepGenerator (hO : conjFamily π W O = O) :
    conjFamily π W (stepGenerator O) = stepGenerator O := by
  change conjFamily π W (O - star O) = O - star O
  rw [conjFamily_sub, hW.conjFamily_star, hO]

omit [Fintype B] in
theorem conj_commFamily (hS : conjFamily π W S = S) (hV : conjFamily π W V = V) :
    conjFamily π W (commFamily S V) = commFamily S V := by
  have h1 := hW.commMap_conjFamily S V
  rw [hS, hV] at h1
  exact h1.symm

omit [Fintype B] in
theorem conj_iterate (hS : conjFamily π W S = S) (hV : conjFamily π W V = V) (n : ℕ) :
    conjFamily π W ((commFamily S)^[n] V) = (commFamily S)^[n] V := by
  induction n with
  | zero => exact hV
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hW.conj_commFamily hS ih

omit [Fintype B] in
theorem conj_stepFirst (hV : conjFamily π W V = V) (hO : conjFamily π W O = O) :
    conjFamily π W (stepFirst h I V O) = stepFirst h I V O := by
  have h1 := hW.linearTerm_conjFamily V O
  rw [hV, hO] at h1
  change conjFamily π W (commFamily (stepGenerator O) V +
    (linearTerm h I V O + star (linearTerm h I V O))) = commFamily (stepGenerator O) V +
    (linearTerm h I V O + star (linearTerm h I V O))
  rw [conjFamily_add, conjFamily_add, hW.conjFamily_star, ← h1,
    hW.conj_commFamily (hW.conj_stepGenerator hO) hV]

omit [Fintype 𝔼] [Fintype B] in
theorem conj_creatorPart (hT : conjFamily π W T = T) :
    conjFamily π W (fun X ↦ creatorPart h I X (T X)) = fun X ↦ creatorPart h I X (T X) :=
  funext fun X ↦ by
    change W * creatorPart h I _ (T _) * star W = _
    rw [← hW.creatorPart_conj]
    exact congrArg _ (congrFun hT X)

/-- **The invariance under a symmetry of the energies is preserved by the steps**, so that the
effective stage of `LGT.PatternGap.exists_effective_stage` is invariant if the interaction is. -/
theorem isStepStable (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    IsStepStable h I hJ hh fun T ↦ conjFamily π W T = T where
  add {V V'} hV hV' := by
    change conjFamily π W (V + V') = V + V'
    rw [conjFamily_add, hV, hV']
  smul z {V} hV := by
    change conjFamily π W (z • V) = z • V
    rw [conjFamily_complex_smul, hV]
  hasSum hV hQ := conjFamily_hasSum hQ hV
  creatorPair {V} hV := by
    have h1 := hW.creatorMap_conjFamily V
    rw [hV] at h1
    exact h1.symm
  fluxGenerator {V} hV := by
    have h1 := hW.generatorMap_conjFamily hJ hh V
    rw [hV] at h1
    exact h1.symm
  commFamily hS hV := hW.conj_commFamily hS hV

end IsEnergySymmetry

/-! ### Splittings -/

/-- **A splitting** of the families of local operators with the property `ℱ`: up to a constant and
an operator that is exponentially small in `n₀`, the sum of the family is the sum of the creators
and their adjoints and of a family `N` that vanishes on the patterns and has the property. The
sizes of `N` are larger by the factor `C_s`. -/
def HasSplitting (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ) (Cs c₀ : ℝ)
    (ℱ : OpFamily 𝔼 κ → Prop) : Prop :=
  ∀ {T : OpFamily 𝔼 κ} {τ : Finset 𝔼 → ℝ} {c θ : ℝ}, IsBoundedFamily h I J 𝒞 T τ →
    (∀ X, IsSelfAdjoint (T X)) → ℱ T → 0 ≤ c → c ≤ c₀ → HasWeight c τ θ →
    ∃ (e : ℝ) (R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (N : OpFamily 𝔼 κ) (n : Finset 𝔼 → ℝ),
      ∑ X, T X = (e : ℂ) • 1 + R +
        (∑ X, N X + ∑ X, (creatorPart h I X (T X) + star (creatorPart h I X (T X)))) ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-(c * n₀)) * θ)) ∧ ℱ N ∧
      IsBoundedFamily h I J 𝒞 N n ∧ (∀ X, IsSelfAdjoint (N X)) ∧
      (∀ X, N X * patternCut h I X = 0) ∧ HasWeight c n (Cs * θ)

/-- **The recursion works with a splitting of the invariant families.** The local spaces need not
satisfy the condition on the values on the patterns, which is empty for `n₀ = 0`. -/
theorem HasSplitting.hasStepRule {Cs c₀ : ℝ}
    (hsp : HasSplitting h I J 𝒞 n₀ Cs c₀ fun T ↦ conjFamily π W T = T)
    (hW : IsEnergySymmetry h I π σ W) (h𝒞 : IsPatternSpace h I 𝒞 0) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty) (hCs : 1 ≤ Cs) :
    HasStepRule h I J 𝒞 n₀ Cs c₀ fun V K ↦ conjFamily π W V = V ∧ conjFamily π W K = K := by
  rintro V K v k c A u δ hs ⟨hVi, hKi⟩ hδ hδ1 hc hc₀ hA0 hA hu0 hCu
  have hu : u ≤ δ / 300 := (le_mul_of_one_le_left hu0 hCs).trans hCu
  have hv0 := hs.bounded.nonneg
  obtain ⟨O, t, hOm, hOc, hPO, hOw, hOe, hOp, hOs⟩ :=
    hs.exists_solution h𝒞 hJ hh hI (by linarith) hA0 hA hu0
  have hOi := hW.conj_solution hJ hh hVi hKi hOs
  obtain ⟨T₁, T₂, q, τ, hQb, hQs, hQP, hqw', hTb, hTs, hτw, hT₁, hT₂, hequiv, hinvar, hquasi,
    hnear⟩ := hs.exists_step h𝒞 hJ hh hI hδ hδ1 hc hA0 hA hu0 hu hOm hOc hPO hOw hOe hOp
  have hSi := hW.conj_stepGenerator hOi
  have hQi := hW.conj_stepFirst hVi hOi
  have hKK : conjFamily π W (K + star K) = K + star K := by
    rw [IsEnergySymmetry.conjFamily_add, hW.conjFamily_star, hKi]
  have hT₁i : conjFamily π W T₁ = T₁ := conjFamily_hasSum
    (T := fun n ↦ ((((n + 1 + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      (commFamily (stepGenerator O))^[n + 1] (stepFirst h I V O - (K + star K))) hT₁ fun n ↦ by
    rw [conjFamily_complex_smul, hW.conj_iterate hSi (by rw [conjFamily_sub, hQi, hKK])]
  have hT₂i : conjFamily π W T₂ = T₂ := conjFamily_hasSum
    (T := fun n ↦ ((((n + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      (commFamily (stepGenerator O))^[n + 1] (K + star K)) hT₂ fun n ↦ by
    rw [conjFamily_complex_smul, hW.conj_iterate hSi hKK]
  have hTi : conjFamily π W (fun X ↦ T₁ X + T₂ X) = fun X ↦ T₁ X + T₂ X := by
    change conjFamily π W (T₁ + T₂) = T₁ + T₂
    rw [IsEnergySymmetry.conjFamily_add, hT₁i, hT₂i]
  obtain ⟨e, R, N, n, hTe, hRn, hNi, hNb, hNs, hNP, hNw⟩ :=
    hsp hTb hTs hTi (by linarith) (by linarith) hτw
  have hq0 := hQb.nonneg
  have hqw := hqw'.mono hq0 le_rfl (first_size hA hu0 hδ)
  have hτ0 := hTb.nonneg
  have hn0 := hNb.nonneg
  set θ := 4800 * u ^ 2 / δ ^ 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  refine ⟨exp (∑ X, stepGenerator O X), R, e, V + stepFirst h I V O + N,
    fun Z ↦ creatorPart h I Z (T₁ Z + T₂ Z), fun Z ↦ v Z + (q Z + n Z), τ, ⟨?_, ?_⟩, ?_, ?_, ?_,
    hinvar, hquasi, hnear, fun Z ↦ q Z + n Z, ?_, ?_⟩
  · rw [IsEnergySymmetry.conjFamily_add, IsEnergySymmetry.conjFamily_add, hVi, hQi, hNi]
  · exact hW.conj_creatorPart hTi
  · exact
    { bounded :=
        { mem := fun Z ↦ Submodule.add_mem _ (Submodule.add_mem _ (hs.bounded.mem Z) (hQb.mem Z))
            (hNb.mem Z)
          nonneg := fun Z ↦ add_nonneg (hv0 Z) (add_nonneg (hq0 Z) (hn0 Z))
          column := fun Z ↦ (HasColumn.add (HasColumn.add (hs.bounded.column Z) (hQb.column Z)
            fun _ ↦ zero_le_one) (hNb.column Z) fun _ ↦ zero_le_one).mono
              fun l ↦ le_of_eq (by ring) }
      isSelfAdjoint := fun Z ↦ ((hs.isSelfAdjoint Z).add (hQs Z)).add (hNs Z)
      mul_pattern := fun Z ↦ by
        change (V Z + stepFirst h I V O Z + N Z) * _ = 0
        rw [add_mul, add_mul, hs.mul_pattern, hQP, hNP, add_zero, add_zero]
      weight := by
        have h1 := hs.weight.mono (c' := c - 3 * δ) (fun X ↦ mul_nonneg (by positivity) (hv0 X))
          (by linarith) le_rfl
        have h2 : HasWeight (c - δ - δ) (fun Z ↦ q Z + n Z) (14 * u / δ + Cs * θ) :=
          (hqw.mono hq0 (by linarith) le_rfl).add hNw
        have h3 := h2.one_add_card_mul (fun Z ↦ add_nonneg (hq0 Z) (hn0 Z)) hδ hδ1 (by positivity)
        rw [show c - δ - δ - δ = c - 3 * δ by ring] at h3
        refine fun e' ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun Z _ ↦ ?_))
          (((h1.add h3) e').trans (add_le_add le_rfl ?_))
        · ring
        · have h4 : Cs * θ ≤ 16 * (u / δ) := by
            have h5 : Cs * θ = 4800 * (u / δ) * (Cs * u / δ) := by rw [hθ]; ring
            have h6 : Cs * u / δ ≤ 1 / 300 := by rw [div_le_iff₀ hδ]; linarith
            rw [h5]
            nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4800 * (u / δ))]
          have h7 : 100 * u / δ ^ 2 = 2 / δ * (50 * (u / δ)) := by ring
          rw [h7]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h8 : 14 * u / δ = 14 * (u / δ) := by ring
          have h9 : 0 ≤ u / δ := by positivity
          rw [h8]; linarith
      creator_mem := fun Z ↦ h𝒞.creatorPart_mem (hTb.mem Z)
      creator_mul := fun Z ↦ creatorPart_mul_patternCut
      mul_creator := fun Z ↦ patternCut_mul_creatorPart
      creator_nonneg := hτ0
      creator_column := fun Z ↦ hasColumn_creatorPart hJ.le (hTb.column Z)
      creator_weight := hτw.mono hτ0 (by linarith) le_rfl }
  · refine hRn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hθ0) (by positivity)) hJ.le)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n₀)
  · convert hequiv using 1
    rw [hTe]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    abel
  · have h1 : (fun X ↦ (V + stepFirst h I V O + N) X - V X) = fun X ↦ stepFirst h I V O X + N X :=
      funext fun X ↦ by
        change V X + stepFirst h I V O X + N X - V X = _
        abel
    rw [h1]
    exact ⟨fun Z ↦ Submodule.add_mem _ (hQb.mem Z) (hNb.mem Z),
      fun Z ↦ add_nonneg (hq0 Z) (hn0 Z), fun Z ↦ (HasColumn.add (hQb.column Z) (hNb.column Z)
        fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq (by ring)⟩
  · refine fun e' ↦ (((hqw'.mono hq0 (by linarith) le_rfl).add
      (hNw.mono hn0 (by linarith) le_rfl)) e').trans (add_le_add le_rfl ?_)
    have h1 : 0 ≤ Cs * θ := by positivity
    linarith

/-- **The transformation from a splitting.** Let `W` be a symmetry of the energies, let the
self-adjoint interaction `V` with `W V_X W^* = V_{π X}` have the size `a ≤ a₀` with the rate `κ₀`,
and let the invariant families have a splitting with the constant `C_s`. Then there is a
transformation as in `LGT.PatternGap.exists_transform_two_sided`, with the error
`η = 3 J |𝔼| e^{-κ₀ n₀ / 2}` and the size `C a`; `a₀` and `C` depend on `κ₀` and `C_s` only. -/
theorem exists_transform_of_splitting {κ₀ : ℝ} (hκ : 0 < κ₀) {Cs : ℝ} (hCs : 1 ≤ Cs) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B} {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {V : OpFamily 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 0 → IsEnergySymmetry h I π σ W →
      HasSplitting h I J 𝒞 n₀ Cs κ₀ (fun T ↦ conjFamily π W T = T) →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) → conjFamily π W V = V →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        IsTransform h I J 𝒞 V κ₀ (3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) (C * a)
          U E := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_of_rule hκ hCs
  refine ⟨min a₀ 1, C, lt_min ha₀ one_pos, hC,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC).trans hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 π σ W V v a hJ hn₀ hh hI h𝒞 hW hsp hV hVs hVi hw ha0 ha
  classical
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  obtain ⟨e, R, N, n, hVe, hRn, hNi, hNb, hNs, hNP, hNw⟩ := hsp hV hVs hVi hκ.le le_rfl hw
  have hstage : IsStage h I J 𝒞 (κ₀ - m / 4) (Cs * (16 / m * a)) a N
      (fun X ↦ creatorPart h I X (V X)) n v :=
    { bounded := hNb
      isSelfAdjoint := hNs
      mul_pattern := hNP
      weight := by
        have h1 := hNw.one_add_card_mul (δ := m / 4) hNb.nonneg (by positivity) (by linarith)
          (by positivity)
        refine fun e' ↦ (h1 e').trans ?_
        have h2 : 2 / (m / 4) * (Cs * a) = 8 * (Cs * a / m) := by field_simp; ring
        have h3 : Cs * (16 / m * a) = 16 * (Cs * a / m) := by ring
        have h4 : 0 ≤ Cs * a / m := by positivity
        rw [h2, h3]
        linarith
      creator_mem := fun X ↦ h𝒞.creatorPart_mem (hV.mem X)
      creator_mul := fun X ↦ creatorPart_mul_patternCut
      mul_creator := fun X ↦ patternCut_mul_creatorPart
      creator_nonneg := hV.nonneg
      creator_column := fun X ↦ hasColumn_creatorPart hJ.le (hV.column X)
      creator_weight := hw.mono hV.nonneg (by linarith) le_rfl }
  have hexp : Real.exp (-(κ₀ * n₀)) * a ≤ Real.exp (-(κ₀ / 2 * n₀)) := by
    calc Real.exp (-(κ₀ * n₀)) * a ≤ Real.exp (-(κ₀ * n₀)) * 1 :=
          mul_le_mul_of_nonneg_left (ha.trans (min_le_right _ _)) (Real.exp_pos _).le
      _ ≤ Real.exp (-(κ₀ / 2 * n₀)) := by
        rw [mul_one]
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith)
          (Nat.cast_nonneg _)))
  obtain ⟨U, E, hU, hF, hlow, hform, hQ, hN, -⟩ := H (V := V) hJ hn₀ hh hI
    (hsp.hasStepRule hW h𝒞 hJ hh hI hCs)
    (isSelfAdjoint_sum _ fun X _ ↦ hVs X) ha0 (ha.trans (min_le_left _ _))
    ⟨e, R, N, _, n, v, hVe, hRn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
      (Nat.cast_nonneg _)) hJ.le), hstage, hNi, hW.conj_creatorPart hVi⟩
  exact ⟨U, E, hU, hF, hlow, hform, hQ, hN⟩

end PatternGap

end LGT

end
