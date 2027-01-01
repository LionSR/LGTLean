/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyColumn

/-!
# Column bounds from the number of labels that an operator reaches

If a bounded operator `V` maps the states with a given label to at most `M` labels, then the sum of
the norms of its blocks over the final labels is at most `M ‖V‖` (`LGT.hasColumn_of_reach`). For the
labels by the values of energies inside a set, it suffices to count the values of every energy
(`LGT.PatternGap.hasColumn_energyLabel_of_reach`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

variable {𝔼 κ : Type*} {V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {t : ℝ}

/-- **The column bound of an operator that reaches at most `M` labels from a given one.** -/
theorem hasColumn_of_reach {L : Type*} {ℓ : (𝔼 → κ) → L} (ht : ‖V‖ ≤ t) {M : ℕ}
    (h : ∀ l, ∃ S : Finset L, S.card ≤ M ∧ ∀ x y, ℓ y = l → V (ketL2 y) x ≠ 0 → ℓ x ∈ S) :
    HasColumn ℓ 1 V fun _ ↦ M * t := by
  classical
  intro l F
  obtain ⟨S, hS, hV⟩ := h l
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have h1 : ∀ l', ‖labelCut ℓ l' * V * labelCut ℓ l‖ ≤ if l' ∈ S then t else 0 := fun l' ↦ by
    split_ifs with hl'
    · calc _ ≤ ‖labelCut ℓ l'‖ * ‖V‖ * ‖labelCut ℓ l‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * t * 1 := by
            gcongr
            exacts [norm_labelCut_le _, norm_labelCut_le _]
        _ = t := by ring
    · rw [norm_le_zero_iff]
      by_contra hne
      obtain ⟨x, y, hx, hy, hxy⟩ := PatternGap.exists_of_labelCut_ne_zero hne
      exact hl' (hx ▸ hV x y hy hxy)
  calc _ ≤ ∑ l' ∈ F, if l' ∈ S then t else 0 := Finset.sum_le_sum fun l' _ ↦ by
        simpa using h1 l'
    _ = (F ∩ S).card * t := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * t := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hS) ht0

namespace PatternGap

variable {B : Type*} [Fintype B] [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X : Finset 𝔼}

/-- **The column bound for the energies inside a set**, if every energy inside `X` reaches at most
`m` values, and there are at most `q` energies inside `X`. -/
theorem hasColumn_energyLabel_of_reach (ht : ‖V‖ ≤ t) {m q : ℕ} (hm : 1 ≤ m)
    (hq : Nat.card {b // I b ⊆ X} ≤ q)
    (hV : ∀ l, ∃ S : B → Finset ℝ, (∀ b, (S b).card ≤ m) ∧ ∀ x y, energyLabel h I X y = l →
      V (ketL2 y) x ≠ 0 → ∀ b, I b ⊆ X → h b x ∈ S b) :
    HasColumn (energyLabel h I X) 1 V fun _ ↦ (m : ℝ) ^ q * t := by
  classical
  have h1 := hasColumn_of_reach (ℓ := energyLabel h I X) (M := m ^ q) ht fun l ↦ by
    obtain ⟨S, hS, hl⟩ := hV l
    refine ⟨Fintype.piFinset fun b ↦ if I b ⊆ X then S b else {0}, ?_, fun x y hy hxy ↦ ?_⟩
    · rw [Fintype.card_piFinset]
      calc ∏ b, (if I b ⊆ X then S b else {0}).card ≤ ∏ b, if I b ⊆ X then m else 1 :=
            Finset.prod_le_prod fun b _ ↦ by
              split_ifs
              exacts [hS b, le_of_eq (Finset.card_singleton _)]
        _ = m ^ Nat.card {b // I b ⊆ X} := by
            rw [← Finset.prod_filter, Finset.prod_const, Nat.card_eq_fintype_card,
              Fintype.card_subtype]
        _ ≤ m ^ q := Nat.pow_le_pow_right hm hq
    · rw [Fintype.mem_piFinset]
      intro b
      rw [energyLabel]
      split_ifs with hb
      exacts [hl x y hy hxy b hb, Finset.mem_singleton_self _]
  simpa using h1

/-- A column bound by a constant is one relative to the energy. -/
theorem hasEnergyColumn_of_const {J v : ℝ} (hJ : 0 < J) (hv : 0 ≤ v)
    (hV : HasColumn (energyLabel h I X) 1 V fun _ ↦ v) : HasEnergyColumn h I J X V (v / J) :=
  hV.mono fun l ↦ by
    calc v = v / J * J := (div_mul_cancel₀ v hJ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hv hJ.le)

end PatternGap

end LGT

end
