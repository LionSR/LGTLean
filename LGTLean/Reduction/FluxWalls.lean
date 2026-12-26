/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColumnReach
import LGTLean.Reduction.FluxConversion
import LGTLean.Reduction.FluxSecondOrder

/-!
# From the flux to the walls: the two steps together

Let `h¹_b` be energies that are zero or at least `J₁`, and let `t_i` be terms that create one energy
`ε_i` each (`LGT.PatternGap.IsCreatorFamily`). Let the second order

`-∑_{i : s_i = X} ε_i⁻¹ P_X t_i² P_X = D_X P_X`

be a diagonal operator. Two local Schrieffer–Wolff steps transform `∑_b h¹_b + ∑_i t_i` to
`∑_b h¹_b + ∑_X D_X + ∑_X V_X`, and `V_X` is small relative to energies `h²_b ≥ h¹_b` with a much
smaller unit `J₂` (`LGT.PatternGap.exists_wall_form`): if the terms have the size `a` relative to
`J₁`, then `V` has the size

`7 a + 5 r² a J₁/J₂ + d/J₁`, `r = 1100 a/δ`,

relative to `J₂`. For `a ∼ x` and `J₂/J₁ ∼ x²` this is of order `x`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [Fintype ι]
  {h₁ h₂ : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J₁ J₂ : ℝ} {M n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {s : ι → Finset 𝔼} {ε : ι → ℝ}
  {τ d : Finset 𝔼 → ℝ} {D : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c a δ d₁ : ℝ}

omit [Fintype 𝔼] [Fintype B] in
/-- A diagonal operator commutes with the projection onto the states without energy. -/
theorem commute_patternCut_of_diagonal {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {g : (𝔼 → κ) → ℂ} (hA : ∀ ψ x, A ψ x = g x * ψ x) : Commute A (patternCut h₁ I X) := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change A (patternCut h₁ I X ψ) x = patternCut h₁ I X (A ψ) x
  rw [hA, patternCut, labelCut_apply, labelCut_apply, hA, mul_ite, mul_zero]

omit [Fintype 𝔼] [Fintype B] in
/-- The column bound of a bounded diagonal operator that is a function of the energies. -/
theorem hasColumn_of_diagonal {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {g : (𝔼 → κ) → ℂ} (hA : ∀ ψ x, A ψ x = g x * ψ x) {r : ℝ} (hr : ‖A‖ ≤ r) :
    HasColumn (energyLabel h₁ I X) 1 A fun _ ↦ r := by
  classical
  have h1 := hasColumn_of_reach (ℓ := energyLabel h₁ I X) (M := 1) hr fun l ↦
    ⟨{l}, (Finset.card_singleton l).le, fun x y hy hxy ↦ by
      rw [hA, ketL2_apply] at hxy
      have h2 : x = y := by
        by_contra h2
        exact hxy (by rw [ite_eq_right h2, mul_zero])
      rw [h2, hy]
      exact Finset.mem_singleton_self l⟩
  simpa using h1

/-- **From the flux to the walls.** -/
theorem exists_wall_form (h𝒞 : IsPatternSpace h₁ I 𝒞 n₀) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hh : ∀ b x, h₁ b x = 0 ∨ J₁ ≤ h₁ b x) (ht : IsCreatorFamily h₁ I s t ε)
    (htb : IsBoundedFamily h₁ I J₁ 𝒞 (termFamily s t) τ) (hτ : HasWeight c τ a) (ha0 : 0 ≤ a)
    (hr : IsWallRefinement h₁ h₂ I M) (hM : 0 < M) {g : Finset 𝔼 → (𝔼 → κ) → ℝ}
    (hDg : ∀ X ψ x, D X ψ x = (g X x : ℂ) * ψ x) (hD : ∀ X, D X ∈ 𝒞 X)
    (hD2 : ∀ X, -∑ i with s i = X, ((ε i)⁻¹ : ℂ) •
        (patternCut h₁ I X * (t i * t i) * patternCut h₁ I X) = D X * patternCut h₁ I X)
    (hd0 : ∀ X, 0 ≤ d X) (hd : ∀ X, ‖D X‖ ≤ d X) (hdw : HasWeight c d d₁)
    (hδ : 0 < δ) (ha : 1100 * a / δ ≤ 1 / 2) (hc : 4 * δ ≤ c) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (v : Finset 𝔼 → ℝ), IsBoundedFamily h₂ I J₂ 𝒞 V v ∧ (∀ X, IsSelfAdjoint (V X)) ∧
      HasWeight (c - 4 * δ - 2 * Real.log M) v
        (7 * a + 5 * ((1100 * a / δ) ^ 2 * a) * J₁ / J₂ + d₁ / J₁) ∧
      IsEquivalent (fun x ↦ ∑ b, h₁ b x) U (∑ i, t i) (∑ X, V X + ∑ X, D X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove h₁ I J₁ 𝒞 c (c - 4 * δ) (1100 * a / δ) U ∧ IsNearlyLocal 𝒞 (8 * a) U ∧
      HasConjBound 𝒞 (c - 4 * δ) (4 * a) U ∧
      HasLocalInverse 𝒞 (c - 4 * δ) (4 * δ) (1100 * a / δ) U := by
  obtain ⟨U, T', L, τ', k, ℓ, hs, hP, hℓ0, hL, hℓw, hU, hF, hql, hnl, hcb, hli⟩ :=
    exists_flux_steps h𝒞 hJ₁ hh htb ht.isSelfAdjoint_termFamily ht.patternPart_termFamily hτ ha0 hδ
      ha 1 (by push_cast; linarith)
  have hDs : ∀ X, IsSelfAdjoint (D X) := fun X ↦ by
    refine ext_ketL2_apply fun x y ↦ ?_
    rw [star_ketL2_apply, hDg, hDg, ketL2_apply, ketL2_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have hconv := hs.convert (D := D) (d := d) hr hJ₁ hJ₂ hh hD
    (fun X ↦ commute_patternCut_of_diagonal (hDg X)) hd0
    (fun X ↦ hasColumn_of_diagonal (hDg X) (hd X))
    (fun X ↦ by rw [hP X, ht.patternPart_commFamily_termFamily, hD2]) hℓ0 hL
  have hc' : c - 2 * ((1 : ℕ) + 1) * δ = c - 4 * δ := by push_cast; ring
  rw [hc'] at hs hℓw hql hcb
  have hc'' : 2 * (((1 : ℕ) : ℝ) + 1) * δ = 4 * δ := by push_cast; ring
  rw [hc', hc''] at hli
  have hw := hasWeight_convertedSize hM hJ₁ hJ₂ hs.weight hs.creator_weight hℓw
    (hdw.mono hd0 (by linarith : c - 4 * δ ≤ c) le_rfl)
  refine ⟨U, fun X ↦ T' X - D X, _, hconv, fun X ↦ (hs.isSelfAdjoint X).sub (hDs X), ?_, ?_, hF,
    hql, hnl, hcb, hli⟩
  · refine hw.mono hconv.nonneg le_rfl (le_of_eq ?_)
    ring
  · rw [Finset.sum_sub_distrib, sub_add_cancel, ← sum_termFamily (s := s) (t := t)]
    exact hU

end PatternGap

end LGT

end
