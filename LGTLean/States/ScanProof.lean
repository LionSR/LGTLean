/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ScanRough
import LGTLean.States.ScanSharp

/-!
# The proof of the scan of a collar

`LGT.AreaLawInterface.scanStatement` proves `LGT.AreaLawInterface.ScanStatement`, the statement
(Scan*) of `docs/conjectures/area_law_scan.md`, for a unit vector and a finite family of local terms
on sites of different dimensions.

For a fixed sequence of labels, the parts (a) and (b) of the conclusion hold for all large numbers
of replicas at *one* charge of the scan (`LGT.AreaLawInterface.eventually_exists_rough`), and part
(c) holds for all large numbers of replicas at *every* charge
(`LGT.AreaLawInterface.exists_sharp_scanOf`). One number of replicas serves for both, and gives the
number `δ` and the tree of the conclusion. The transport bound for one round is
`exists_finiteFamilyTransportBound` of TNLean.

The hypotheses of the statement are those of `LGT.AreaLawInterface.ScanInputs` and
`LGT.AreaLawInterface.LocalTerms`. In particular the gap `g` of the sum of the terms and the bound
`b_sh` of the entropies of the shells are hypotheses.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the number is that recorded
  in TNLean.
-/

open Matrix ManyBody TensorPower.ReplicaTransport Filter
open TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan TNLean.PEPS.AreaLaw.Scan.CollarScan
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- **The scan of a collar** for a vector and a family of local terms on sites of different
dimensions: `ScanStatement` holds. -/
theorem scanStatement : ScanStatement := by
  classical
  intro F P g C_T B₀ b hg hC_T hB₀
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  obtain ⟨C₁, k₁, N₁, hC₁, h1⟩ := exists_scanThresholds F C_T P Cent eent Cen een B₀ b
  obtain ⟨C₂, k₂, N₂, hC₂, h2⟩ := exists_sharp_scanOf F hg hB₀ b
  refine ⟨min ct (1 / 2), C₁ + C₂ + 1, max k₁ k₂, max N₁ N₂, lt_min hct (by norm_num), by positivity,
    ?_⟩
  intro n hn Λ q Ψ A T hT r₀ μ₀ κ κ' _ _ _ e t lam₀ b_sh E hin hr₀ hμ₀ hlam0 hlam₀ W p₀ p₁ η hW
    hsmall hp₀ hp₀₁ hp₁ hη
  have hq : ∀ v, NeZero (q v) := neZero_of_norm_eq_one hin.norm_eq_one
  have hE : NeZero E.card := ⟨fun h ↦ by
    have h3 := hin.mass_pos
    rw [Finset.card_eq_zero.1 h, Matrix.IsHermitian.spectralRestrictionMass, Finset.sum_empty] at h3
    exact lt_irrefl _ h3⟩
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨hq₀, hlog₀⟩ := one_le_floor_exp hlam0
  obtain ⟨hsc, hc1, hc2⟩ := h1 n ((le_max_left _ _).trans hn) r₀ μ₀ ⌊Real.exp lam₀⌋₊
    hin.one_le_radius hin.one_le_count hq₀ hr₀ hμ₀ (hlog₀.trans hlam₀)
  have hlog := hsc.one_le_log
  set c := (C₁ + C₂ + 1) * Real.log n ^ max k₁ k₂ with hc
  have hc₁ : C₁ * Real.log n ^ k₁ ≤ c :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hlog (le_max_left _ _)) (by positivity)
      (by positivity)
  have hc₂ : C₂ * Real.log n ^ k₂ ≤ c :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hlog (le_max_right _ _)) (by positivity)
      (by positivity)
  -- the weight per band
  have hK : (0 : ℝ) < F.K n := Nat.cast_pos.2 (by have := hsc.eight_le_K; omega)
  have ha : 0 ≤ W / (F.K n : ℝ) := by positivity
  have hhalf : W / (F.K n : ℝ) ≤ 1 / 2 := by
    refine le_trans ?_ (hsmall.trans (min_le_right _ _))
    exact le_mul_of_one_le_right ha (le_add_of_nonneg_right (by positivity))
  have hct' : W / (F.K n : ℝ) * transportLogDimBound ⌊Real.exp lam₀⌋₊ r₀ ≤ ct := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) (hsmall.trans (min_le_left _ _))
    unfold transportLogDimBound
    push_cast
    gcongr
  -- the scan
  have hm : 0 < (scanOf hT A t.anchor F n r₀ μ₀).m := by
    have := hsc.four_mul_le
    have := hsc.one_le_D
    change 0 < F.m n
    omega
  have hM := scanOf_M_pos hT A t.anchor F n r₀ μ₀ hin.one_le_count
    (lt_of_lt_of_le two_pos hsc.two_le) hsc.one_le_D
  obtain ⟨ell, hell, heig⟩ := exists_isLabelSequence t hin.norm_eq_one _ E hin.mass_pos
  have hrough := eventually_exists_rough hT t hg hC_T hlam0 E hin hsc htransport hW0 hhalf hct'
    (hc1.trans hc₁) (hc2.trans hc₁) hm hM hell heig hp₀ hp₀₁ hp₁ hη
  by_cases hs : 10 * (W / ((scanOf hT A t.anchor F n r₀ μ₀).K : ℝ)) ≤
      min 1 (1 / (32 * √((1 + 1 / g) * (c * ((scanOf hT A t.anchor F n r₀ μ₀).n : ℝ) *
        (scanOf hT A t.anchor F n r₀ μ₀).D))))
  · have hsharp := h2 n ((le_max_right _ _).trans hn) Λ q Ψ A T hT r₀ μ₀ κ κ' e t C_T lam₀ b_sh E
      hin hr₀ hμ₀ hlam0 hlam₀ hm hM ell hell c W η hc₂ hW0 hη hs
    obtain ⟨j, ⟨s, p, -, hδ, ha, hb⟩, hj⟩ := (hrough.and hsharp).exists
    exact ⟨_, chargeTree _ hm hM s p, hδ, ha, fun hW4 _ ↦ hb hW4, fun _ ↦ (hj s p).2⟩
  · obtain ⟨j, s, p, -, hδ, ha, hb⟩ := hrough.exists
    exact ⟨_, chargeTree _ hm hM s p, hδ, ha, fun hW4 _ ↦ hb hW4, fun h ↦ absurd h hs⟩

end AreaLawInterface

end LGT

end
