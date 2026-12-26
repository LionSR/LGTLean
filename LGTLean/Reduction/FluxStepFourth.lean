/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxSteps

/-!
# One local Schrieffer–Wolff step with the orders up to the fourth explicit

As in `LGTLean/Reduction/FluxStep.lean`, let `H = H₀ + ∑_X T_X` with local self-adjoint terms above
a degenerate low space, `K` the creators of energy with their adjoints, `R` the other terms, and `S`
the generator, `[S, H₀] = -K`. The conjugated operator is `H₀` plus the sum over `X` of

`(R + [S, R] + ½ [S, K] + ½ ad_S² R + ⅓ ad_S² K + ⅙ ad_S³ R + ⅛ ad_S³ K + Q)_X`

(`LGT.PatternGap.exists_flux_step_fourth`). The commutators are families of local operators. If the
terms have the size `a` and the creators the size `u`, `Q` has the size `4 · 10⁷ (u / δ)⁴ a` for a
loss `3 δ` of the exponential weight. So for creators and terms of the order `θ` all terms up to the
order `θ⁴` are explicit, and the rest is of the order `θ⁵`, uniformly in the number of sites. The
operator `H₀` may be unbounded.

This is one step. The creators that remain are of the second order; a second step gives the full
effective operator to the fourth order (`LGTLean/Reduction/FluxTwoSteps.lean`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k : Finset 𝔼 → ℝ} {c a u δ : ℝ}

/-- The terms of one step from the order two to the order four, for the generator `S`, the creators
`K` and the other terms `R`. -/
def stepTerms (S R K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  commFamily S R X + (2⁻¹ : ℂ) • commFamily S K X +
    ((2⁻¹ : ℂ) • (commFamily S)^[2] R X + (3⁻¹ : ℂ) • (commFamily S)^[2] K X) +
      ((6⁻¹ : ℂ) • (commFamily S)^[3] R X + (8⁻¹ : ℂ) • (commFamily S)^[3] K X)

/-- The tail of the series of iterated commutators of one family, from the fourth commutator on. -/
theorem exists_commutator_tail {S V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {o v : Finset 𝔼 → ℝ} {b : ℝ} (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hSm : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X) (ho0 : ∀ X, 0 ≤ o X)
    (hSo : ∀ X, HasRaise h I J X (S X) (o X)) (how : HasWeight c o (2 * u)) (hu0 : 0 ≤ u)
    (hδ : 0 < δ) (hc : 3 * δ ≤ c) (hsmall : 12 * Real.exp 1 * (2 * u) / δ ≤ 1 / 2)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X)) (hVw : HasWeight c v b)
    (hb : 0 ≤ b) {z : ℕ → ℝ} (hz : ∀ n, |z n| ≤ (n.factorial : ℝ)⁻¹) :
    ∃ (W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (w : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 W w ∧ (∀ X, IsSelfAdjoint (W X)) ∧
      (∀ X, HasSum (fun n ↦ (z (n + 1) : ℂ) • (commFamily S)^[n + 3] (commFamily S V) X) (W X)) ∧
      HasWeight (c - 3 * δ) w (24 * Real.exp 1 * (2 * u) / δ * ((12 * (2 * u) * 2 / δ) ^ 2 *
        (6 * (2 * (2 * u) * b / δ)))) := by
  have h1 := hV.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo
  have h1w := (hasWeight_commSize (by linarith : 0 ≤ c - δ) hδ ho0 hV.nonneg how hVw
    (by positivity) hb).const_mul (r := 6) (by norm_num)
  obtain ⟨w₂, h2, -, h2w⟩ := h1.exists_iterate h𝒞.toIsLocalSpace hJ hSm ho0 hSo (c := c - δ)
    (δ := δ) (by linarith) hδ (how.mono ho0 (by linarith) le_rfl) h1w (by positivity)
    (by positivity) 2
  obtain ⟨W, w, hW, hWs, -, hWw⟩ := h2.exists_adjoint_series h𝒞.toIsLocalSpace hJ hSm ho0 hSo
    (c := c - δ - δ) (δ := δ) (by linarith) hδ (how.mono ho0 (by linarith) le_rfl) h2w
    (by positivity) (by positivity) hsmall (z := fun n ↦ (z n : ℂ)) fun n ↦ by
      rw [Complex.norm_real]
      exact hz n
  have hs2 : ∀ X, IsSelfAdjoint ((commFamily S)^[2] (commFamily S V) X) :=
    isSelfAdjoint_iterate hSs (isSelfAdjoint_commFamily hSs hVs) 2
  refine ⟨W, w, hW, fun X ↦ isSelfAdjoint_of_hasSum hSs hs2 X (hWs X), fun X ↦ ?_, ?_⟩
  · refine (hWs X).congr_fun fun n ↦ ?_
    rw [← Function.iterate_add_apply]
  · rw [show c - 3 * δ = c - δ - δ - δ by ring]
    refine hWw.mono hW.nonneg le_rfl (le_of_eq ?_)
    push_cast
    ring

/-- The first two terms of the series of the remainder split off. -/
theorem eq_add_tail {S R K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {X : Finset 𝔼}
    {Q W₁ W₂ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hQ : HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ : ℂ) •
        (commFamily S)^[n + 1] (commFamily S R) X +
      ((((n + 2).factorial : ℝ)⁻¹ - ((n + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
        (commFamily S)^[n + 1] (commFamily S K) X) Q)
    (h₁ : HasSum (fun n : ℕ ↦ ((((n + 1 + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      (commFamily S)^[n + 3] (commFamily S R) X) W₁)
    (h₂ : HasSum (fun n : ℕ ↦ ((((n + 1 + 3).factorial : ℝ)⁻¹ - ((n + 1 + 4).factorial : ℝ)⁻¹ : ℝ) :
      ℂ) • (commFamily S)^[n + 3] (commFamily S K) X) W₂) :
    Q = ((2⁻¹ : ℂ) • (commFamily S)^[2] R X + (3⁻¹ : ℂ) • (commFamily S)^[2] K X) +
      ((6⁻¹ : ℂ) • (commFamily S)^[3] R X + (8⁻¹ : ℂ) • (commFamily S)^[3] K X) + (W₁ + W₂) := by
  have h3 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ : ℂ) •
        (commFamily S)^[n + 1] (commFamily S R) X +
      ((((n + 2).factorial : ℝ)⁻¹ - ((n + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
        (commFamily S)^[n + 1] (commFamily S K) X) 2).1 ((h₁.add h₂).congr_fun fun n ↦ by
          push_cast
          rfl)
  rw [hQ.unique h3, Finset.sum_range_succ, Finset.sum_range_one, add_comm (W₁ + W₂)]
  have h4 : ∀ V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      (commFamily S)^[0 + 1] (commFamily S V) = (commFamily S)^[2] V := fun V ↦ rfl
  have h5 : ∀ V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      (commFamily S)^[1 + 1] (commFamily S V) = (commFamily S)^[3] V := fun V ↦ rfl
  simp only [h4, h5]
  norm_num [Nat.factorial]

/-- **The remainder of one step after the fourth order.** The terms `Q` of higher order of
`LGT.PatternGap.exists_flux_step` are the terms of the orders three and four, and a family of the
size `4 · 10⁷ (u / δ)⁴ a`. -/
theorem exists_remainder_fourth (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hk0 : ∀ X, 0 ≤ k X)
    (hk : ∀ X, HasColumn (energyLabel h I X) 1 (creatorPart h I X (T X)) fun _ ↦ k X * J)
    (hτw : HasWeight c τ a) (hkw : HasWeight c k u) (hδ : 0 < δ) (hc : 3 * δ ≤ c) (hu0 : 0 ≤ u)
    (hua : u ≤ a) (hu : u ≤ δ / 400) {Q₀ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hser : ∀ X, HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ : ℂ) •
          (commFamily (fluxGenerator I hJ hh T))^[n + 1]
            (commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T)) X +
        ((((n + 2).factorial : ℝ)⁻¹ - ((n + 3).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
          (commFamily (fluxGenerator I hJ hh T))^[n + 1]
            (commFamily (fluxGenerator I hJ hh T) (creatorPair h I T)) X) (Q₀ X)) :
    ∃ (Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (q : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 Q q ∧ (∀ X, IsSelfAdjoint (Q X)) ∧
      HasWeight (c - 3 * δ) q (4 * 10 ^ 7 * (u / δ) ^ 4 * a) ∧
      ∀ X, fluxTerms I hJ hh T Q₀ X =
        stepTerms (fluxGenerator I hJ hh T) (diagonalPair h I T) (creatorPair h I T) X + Q X := by
  classical
  have ha0 : 0 ≤ a := hu0.trans hua
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  set S := fluxGenerator I hJ hh T
  set K := creatorPair h I T
  set R := diagonalPair h I T
  let o : Finset 𝔼 → ℝ := fun X ↦ 2 * k X
  have ho0 : ∀ X, 0 ≤ o X := fun X ↦ mul_nonneg zero_le_two (hk0 X)
  have hSm : ∀ X, S X ∈ 𝒞 X := fluxGenerator_mem h𝒞 hJ hh hT.mem
  have hSs : ∀ X, star (S X) = -S X := star_fluxGenerator hJ hh
  have hSo : ∀ X, HasRaise h I J X (S X) (o X) := fun X ↦
    hasRaise_fluxGenerator h𝒞 hJ hh hT.mem (hk X)
  have how : HasWeight c o (2 * u) := hkw.const_mul zero_le_two
  have hKb : IsBoundedFamily h I J 𝒞 K o :=
    ⟨creatorPair_mem h𝒞 hT.mem, ho0, fun X ↦ by
      have h1 := hasColumn_star (creatorPart_mul_patternCut (h := h) (I := I) (X := X) (T := T X))
        (mul_nonneg (hk0 X) hJ.le) (g := 1) zero_le_one (hk X)
      refine (HasColumn.add (hk X) h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
      rw [Pi.one_apply, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hk0 X)]⟩
  have hRb : IsBoundedFamily h I J 𝒞 R fun X ↦ τ X + o X :=
    ⟨fun X ↦ Submodule.sub_mem _ (hT.mem X) (hKb.mem X), fun X ↦ add_nonneg (hT.nonneg X) (ho0 X),
      fun X ↦ by
        have h1 := HasColumn.add (hT.column X) (HasColumn.smul (hKb.column X) (-1))
          fun _ ↦ zero_le_one
        rw [neg_one_smul, ← sub_eq_add_neg] at h1
        exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring)⟩
  have hKs : ∀ X, IsSelfAdjoint (K X) := fun X ↦ IsSelfAdjoint.add_star_self _
  have hRs : ∀ X, IsSelfAdjoint (R X) := fun X ↦ (hTs X).sub (hKs X)
  have hRw : HasWeight c (fun X ↦ τ X + o X) (3 * a) := fun e ↦
    ((hτw.add how) e).trans (by linarith)
  have hsmall : 12 * Real.exp 1 * (2 * u) / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right he hu0]
  have hfac : ∀ n m : ℕ, n ≤ m → (m.factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := fun n m hnm ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le hnm)
  obtain ⟨W₁, w₁, hW₁, hW₁a, hW₁s, hW₁w⟩ :=
    exists_commutator_tail h𝒞 hJ hSm hSs ho0 hSo how hu0 hδ hc hsmall hRb hRs hRw (by positivity)
    (z := fun n ↦ ((n + 3).factorial : ℝ)⁻¹) fun n ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact hfac _ _ (by omega)
  obtain ⟨W₂, w₂, hW₂, hW₂a, hW₂s, hW₂w⟩ :=
    exists_commutator_tail h𝒞 hJ hSm hSs ho0 hSo how hu0 hδ hc hsmall hKb hKs how (by positivity)
    (z := fun n ↦ ((n + 3).factorial : ℝ)⁻¹ - ((n + 4).factorial : ℝ)⁻¹) fun n ↦ by
      have h1 := hfac (n + 3) (n + 4) (by omega)
      have h2 : (0 : ℝ) ≤ ((n + 4).factorial : ℝ)⁻¹ := by positivity
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      exact (sub_le_self _ h2).trans (hfac _ _ (by omega))
  have hsplit := fun X ↦ eq_add_tail (hser X) (hW₁s X) (hW₂s X)
  refine ⟨fun X ↦ W₁ X + W₂ X, fun X ↦ w₁ X + w₂ X,
    ⟨fun X ↦ Submodule.add_mem _ (hW₁.mem X) (hW₂.mem X),
      fun X ↦ add_nonneg (hW₁.nonneg X) (hW₂.nonneg X), fun X ↦
        (HasColumn.add (hW₁.column X) (hW₂.column X) fun _ ↦ zero_le_one).mono
          fun l ↦ le_of_eq (by ring)⟩,
    fun X ↦ (hW₁a X).add (hW₂a X), fun e ↦ ?_, fun X ↦ ?_⟩
  · refine ((hW₁w.add hW₂w) e).trans ?_
    have h1 : 24 * Real.exp 1 * (2 * u) / δ * ((12 * (2 * u) * 2 / δ) ^ 2 *
          (6 * (2 * (2 * u) * (3 * a) / δ))) +
        24 * Real.exp 1 * (2 * u) / δ * ((12 * (2 * u) * 2 / δ) ^ 2 *
          (6 * (2 * (2 * u) * (2 * u) / δ))) =
        Real.exp 1 * ((u / δ) ^ 4 * (7962624 * a + 5308416 * u)) := by
      field_simp
      ring
    rw [h1]
    have h2 : 0 ≤ (u / δ) ^ 4 := by positivity
    calc _ ≤ 2.72 * ((u / δ) ^ 4 * (7962624 * a + 5308416 * a)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h2 ha0]
  · rw [fluxTerms, hsplit X, stepTerms]
    simp only [add_assoc]
    rfl

/-- **One local Schrieffer–Wolff step with the orders up to the fourth explicit.** The remainder is
of the fifth order in the size of the terms. -/
theorem exists_flux_step_fourth (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hk0 : ∀ X, 0 ≤ k X)
    (hk : ∀ X, HasColumn (energyLabel h I X) 1 (creatorPart h I X (T X)) fun _ ↦ k X * J)
    (hτw : HasWeight c τ a) (hkw : HasWeight c k u) (hδ : 0 < δ) (hc : 3 * δ ≤ c) (hu0 : 0 ≤ u)
    (hua : u ≤ a) (hu : u ≤ δ / 400) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (q : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 Q q ∧ (∀ X, IsSelfAdjoint (Q X)) ∧
      HasWeight (c - 3 * δ) q (4 * 10 ^ 7 * (u / δ) ^ 4 * a) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X)
        (∑ X, (diagonalPair h I T X +
          stepTerms (fluxGenerator I hJ hh T) (diagonalPair h I T) (creatorPair h I T) X + Q X)) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) := by
  obtain ⟨U, Q₀, q₀, -, -, -, hU, hF, -, -, -, -, hser⟩ :=
    exists_flux_step h𝒞 hJ hh hT hTs hk0 hk hτw hkw hδ (by linarith) hu0 hua hu
  obtain ⟨Q, q, hQ, hQs, hQw, hQ₀⟩ :=
    exists_remainder_fourth h𝒞 hJ hh hT hTs hk0 hk hτw hkw hδ hc hu0 hua hu hser
  refine ⟨U, Q, q, hQ, hQs, hQw, ?_, hF⟩
  refine cast (congrArg _ (Finset.sum_congr rfl fun X _ ↦ ?_)) hU
  refine Eq.trans ?_ (add_assoc _ _ _).symm
  rw [← hQ₀ X, fluxTerms]
  simp only [add_assoc]

end PatternGap

end LGT

end
