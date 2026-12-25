/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropyLower
import LGTLean.Net.KernelOperator
import LGTLean.Reduction.ThermalAreaLaw
import LGTLean.Reduction.ThermalState

/-!
# The entropy of sites with a bounded mean energy

Let `w ≥ 0` be a function on `X` with `∑_x e^{-w(x)} ≤ Z`, and let `ρ` be a density operator on
`ℓ²(X)`. Then `S(ρ) ≤ tr(ρ w) + log Z` (`LGT.entanglementEntropy_le_of_energy`). For a set `F` of
sites with energies `w_i ≥ 0` and `∑_x e^{-w_i(x)} ≤ z` this gives
`S(ρ_F) ≤ ∑_{i ∈ F} tr(ρ w_i) + |F| log z` (`LGT.siteEntropy_le_of_energy`).

*Proof.* The entropy is at most that of the probabilities `q_x = ⟨x|ρ|x⟩`, and
`-q_x log q_x ≤ q_x w(x) + q_x log Z + e^{-w(x)} / Z - q_x`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-- **The entropy is at most the mean energy and the logarithm of the partition function.** -/
theorem entanglementEntropy_le_of_energy {X Q : Type*} {χ : Q → ℓ²(X, ℂ)}
    (hχ : HasSum (fun q ↦ ‖χ q‖ ^ 2) 1) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : Summable fun x ↦ Real.exp (-w x)) {Z : ℝ} (hZ : ∑' x, Real.exp (-w x) ≤ Z)
    (hZ1 : 1 ≤ Z) :
    SiteEntropy.entanglementEntropy (fun x q ↦ χ q x) ≤
      ∑' x, ENNReal.ofReal (w x) * ∑' q, ENNReal.ofReal (‖χ q x‖ ^ 2) +
        ENNReal.ofReal (Real.log Z) := by
  obtain ⟨ι, u, p, hu⟩ := exists_isEigenfamily hχ.summable
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ1
  set q : X → ℝ := fun x ↦ (⟪ketL2 x, densityOperator χ (ketL2 x)⟫_ℂ).re with hq
  have hqs : ∀ x, HasSum (fun i ↦ ‖χ i x‖ ^ 2) (q x) := fun x ↦
    (hasSum_sq_norm_inner hχ.summable (ketL2 x)).congr_fun fun i ↦ by rw [inner_ketL2]
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ (hqs x).nonneg fun _ ↦ sq_nonneg _
  have hqE : ∀ x, ∑' i, ENNReal.ofReal (‖χ i x‖ ^ 2) = ENNReal.ofReal (q x) := fun x ↦ by
    rw [← (hqs x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hqs x).summable]
  have hqT : ∑' x, ENNReal.ofReal (q x) = 1 := by
    simp only [← hqE]
    rw [tsum_comm]
    simp only [← ofReal_norm_sq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hχ.summable, hχ.tsum_eq,
      ENNReal.ofReal_one]
  have hqsum : Summable q := by
    have h1 := ENNReal.summable_toReal (hqT ▸ ENNReal.one_ne_top)
    exact h1.congr fun x ↦ ENNReal.toReal_ofReal (hq0 x)
  have hq1 : HasSum q 1 := by
    have h1 := hqsum.hasSum
    rw [← ENNReal.ofReal_tsum_of_nonneg hq0 hqsum, ENNReal.ofReal_eq_one] at hqT
    rwa [hqT] at h1
  rw [hu.entanglementEntropy_eq hχ]
  refine (hu.tsum_negMulLog_le hχ orthonormal_ketL2
    (fun x ↦ hasSum_sq_norm_inner hχ.summable (ketL2 x)) hq1).trans ?_
  simp only [hqE]
  by_cases htop : ∑' x, ENNReal.ofReal (w x) * ENNReal.ofReal (q x) = ⊤
  · rw [htop, top_add]
    exact le_top
  have hwq : Summable fun x ↦ w x * q x := by
    refine (ENNReal.summable_toReal htop).congr fun x ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw x), ENNReal.toReal_ofReal (hq0 x)]
  have hpt : ∀ x, Real.negMulLog (q x) ≤
      Real.exp (-w x) / Z - q x + (w x * q x + q x * Real.log Z) := fun x ↦ by
    rcases (hq0 x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [Real.negMulLog_zero, sub_zero, mul_zero, zero_mul, add_zero]
      positivity
    · refine (Real.negMulLog_le_sub_sub h0 (div_pos (Real.exp_pos (-w x)) hZ0)).trans_eq ?_
      rw [Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
      ring
  have hq1' : ∀ x, q x ≤ 1 := fun x ↦ by
    simpa using sum_le_hasSum {x} (fun i _ ↦ hq0 i) hq1
  have hη0 : ∀ x, 0 ≤ Real.negMulLog (q x) := fun x ↦ Real.negMulLog_nonneg (hq0 x) (hq1' x)
  have hr := ((hs.div_const Z).sub hqsum).add (hwq.add (hqsum.mul_right (Real.log Z)))
  have hηs : Summable fun x ↦ Real.negMulLog (q x) := hr.of_nonneg_of_le hη0 hpt
  have h1 : ∑' x, Real.negMulLog (q x) ≤ ∑' x, w x * q x + Real.log Z := by
    refine (hηs.tsum_le_tsum hpt hr).trans ?_
    rw [((hs.div_const Z).sub hqsum).tsum_add (hwq.add (hqsum.mul_right (Real.log Z))),
      (hs.div_const Z).tsum_sub hqsum, hwq.tsum_add (hqsum.mul_right (Real.log Z)),
      tsum_div_const, tsum_mul_right, hq1.tsum_eq]
    have h2 := (div_le_one hZ0).2 hZ
    linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg hη0 hηs]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_add (tsum_nonneg fun x ↦ mul_nonneg (hw x) (hq0 x)) (Real.log_nonneg hZ1),
    ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hw x) (hq0 x)) hwq]
  refine add_le_add (le_of_eq (tsum_congr fun x ↦ ?_)) le_rfl
  rw [ENNReal.ofReal_mul (hw x)]

/-- The same for the marginal of a mixture on one part. -/
theorem marginalEntropy_le_of_energy {X Y Z' η : Type*} (e : Z' ≃ Y × X) {ψ : η → ℓ²(Z', ℂ)}
    {p : η → ℝ} (hp : ∀ k, 0 ≤ p k) (hψ : ∀ k, ‖ψ k‖ = 1) (hp1 : HasSum p 1) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hs : Summable fun x ↦ Real.exp (-w x)) {Z : ℝ}
    (hZ : ∑' x, Real.exp (-w x) ≤ Z) (hZ1 : 1 ≤ Z) :
    marginalEntropy e ψ p ≤
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun z ↦ w (e z).2) (ψ k) +
        ENNReal.ofReal (Real.log Z) := by
  rw [← tsum_potential_marginalFamily e hp hw]
  exact entanglementEntropy_le_of_energy (hasSum_norm_sq_marginalFamily e hp hψ hp1) hw hs hZ hZ1

/-- The same for a part that consists of finitely many sites. -/
theorem marginalEntropy_le_of_site_energy {I κ Y Z' η : Type*} [Fintype I] (e : Z' ≃ Y × (I → κ))
    {ψ : η → ℓ²(Z', ℂ)} {p : η → ℝ} (hp : ∀ k, 0 ≤ p k) (hψ : ∀ k, ‖ψ k‖ = 1) (hp1 : HasSum p 1)
    {w : I → κ → ℝ} (hw : ∀ i x, 0 ≤ w i x) {z : ℝ} (hz : 1 ≤ z)
    (hs : ∀ i, Summable fun x ↦ Real.exp (-(1 * w i x)))
    (hwz : ∀ i, ∑' x, Real.exp (-(1 * w i x)) ≤ z) :
    marginalEntropy e ψ p ≤
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun x ↦ ∑ i, w i ((e x).2 i)) (ψ k) +
        ENNReal.ofReal (Fintype.card I * Real.log z) := by
  have hZ : ∏ i, ∑' x, Real.exp (-(1 * w i x)) ≤ z ^ Fintype.card I := by
    refine (Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ hwz i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ]
  have h0 : Summable fun x : I → κ ↦ Real.exp (-∑ i, w i (x i)) :=
    (summable_exp_neg_sum hs).congr fun x ↦ by rw [one_mul]
  have h2 : ∑' x : I → κ, Real.exp (-∑ i, w i (x i)) ≤ z ^ Fintype.card I := by
    refine le_trans (le_of_eq (tsum_congr fun x ↦ ?_)) ((tsum_exp_neg_sum_le hs).trans hZ)
    rw [one_mul]
  rw [← Real.log_pow]
  exact marginalEntropy_le_of_energy e hp hψ hp1 (w := fun x : I → κ ↦ ∑ i, w i (x i))
    (fun x ↦ Finset.sum_nonneg fun i _ ↦ hw i (x i)) h0 h2 (one_le_pow₀ hz)

/-- The energy of a set of sites is the sum of those of the sites. -/
theorem potentialEnergy_sum {E Z : Type*} {w : E → Z → ℝ} (hw : ∀ i x, 0 ≤ w i x) (F : Finset E)
    (φ : ℓ²(Z, ℂ)) : potentialEnergy (fun x ↦ ∑ i ∈ F, w i x) φ =
      ∑ i ∈ F, potentialEnergy (w i) φ := by
  simp only [potentialEnergy]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw _ _) (sq_nonneg _),
    ← Finset.sum_mul]

/-- **The entropy of a set of sites is at most their mean energy and a constant for every site.** -/
theorem siteEntropy_le_of_energy {E κ η : Type*} [Fintype E] [DecidableEq E]
    {ψ : η → ConfigL2 E κ} {p : η → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hψ : ∀ k, ‖ψ k‖ = 1) (hp1 : HasSum p 1) {w : E → κ → ℝ} (hw : ∀ i x, 0 ≤ w i x) {z : ℝ}
    (hz : 1 ≤ z) (F : Finset E) (hs : ∀ i ∈ F, Summable fun x ↦ Real.exp (-(1 * w i x)))
    (hwz : ∀ i ∈ F, ∑' x, Real.exp (-(1 * w i x)) ≤ z) :
    siteEntropy ψ p F ≤
      ∑ i ∈ F, ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun x : E → κ ↦ w i (x i)) (ψ k) +
        ENNReal.ofReal (F.card * Real.log z) := by
  have h1 := marginalEntropy_le_of_site_energy (configSplit κ F) hp hψ hp1
    (w := fun i ↦ w i.val) (fun i ↦ hw i.val) hz (fun i ↦ hs i.val i.property)
    fun i ↦ hwz i.val i.property
  have h3 : (fun x : E → κ ↦ ∑ i, w i.val ((configSplit κ F x).2 i)) =
      fun x ↦ ∑ i ∈ F, w i (x i) :=
    funext fun x ↦ (Finset.sum_subtype F (fun _ ↦ Iff.rfl) fun i ↦ w i (x i)).symm
  have h4 : ∀ k, potentialEnergy (fun x : E → κ ↦ ∑ i ∈ F, w i (x i)) (ψ k) =
      ∑ i ∈ F, potentialEnergy (fun x : E → κ ↦ w i (x i)) (ψ k) := fun k ↦
    potentialEnergy_sum (w := fun i (x : E → κ) ↦ w i (x i)) (fun i x ↦ hw i (x i)) F (ψ k)
  rw [h3, Fintype.card_of_subtype F fun _ ↦ Iff.rfl] at h1
  simp only [h4, Finset.mul_sum] at h1
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable] at h1
  exact h1

end LGT

end
