/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ScanSharp

/-!
# The scan of a collar from its rough half

The conclusion of the scan (`LGT.AreaLawInterface.ScanConclusion`) has three parts for one number
`δ` and one tree. Part (c) holds at every charge of the scan
(`LGT.AreaLawInterface.exists_sharp_scanOf`). Parts (a) and (b) hold at one selected charge. For a
large number of replicas both statements hold, and the selected charge has all three properties.

**What is a hypothesis.** The parts (a) and (b) at a selected charge are the definition
`LGT.AreaLawInterface.RoughScanStatement`. **It is not proved in this file**, so that
`LGT.AreaLawInterface.scanStatement_of_rough` is an implication and not a proof of `ScanStatement`.

## Main definitions and results

* `LGT.AreaLawInterface.RoughAt` — the parts (a) and (b) for a number `δ`.
* `LGT.AreaLawInterface.RoughScanStatement` — the parts (a) and (b) at one charge, for all large
  numbers of replicas.
* `LGT.AreaLawInterface.scanStatement_of_rough` — **`ScanStatement` from `RoughScanStatement`**,
  with the larger of the two coefficients and of the two thresholds.
-/

open Matrix ManyBody Filter TensorPower TensorPower.ReplicaTransport
open TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- **The parts (a) and (b) of `ScanConclusion`** for the number `δ`, with the coefficient `c` in
place of `C (log n)^k`. -/
def RoughAt {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v)))
    {κ : Type} [Fintype κ] [LinearOrder κ] (S : CollarScan ↥Λ κ) (X : Finset ↥Λ)
    (E : Finset (RegionConfig (fun v ↦ Fin (q v)) X)) (ell P c e g lam₀ b_sh W p₀ p₁ η δ : ℝ) :
    Prop :=
  let n : ℝ := S.n
  let D : ℝ := S.D
  let a := W / (S.K : ℝ)
  let logd := Real.log E.card
  let z := (regionState_isHermitian (X := fun v ↦ Fin (q v)) X Ψ).spectralRestrictionMass E
  let logz := Real.log z
  let budget := b_sh / z + (1 + 3 * n * D * lam₀)
  let Q := 2 * (S.C₁ + 1) / (W * (n * S.m) * (p₁ - p₀)) *
    (2 * logd - logz + W * budget + 2 * n * S.m * (c * W * a ^ (1 / 4 : ℝ)))
  let Sent := selectedEntropy Ψ X E
  g * δ ≤ e + c * W ^ 2 * n ^ ell * D ^ 2 * (Q ^ (1 / 8 : ℝ) + n ^ (-P) + p₁) + η ∧
    (W = 4 → 8 ≤ S.K → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      4 * Sent - 6 * (τ * logd + Real.binEntropy τ / a) - 6 * (δ / τ) * Sent ≤
        2 * logd - logz + 4 * budget + η)

/-- **The rough half of the scan**, a statement and not a theorem of this file: under the hypotheses
of `ScanStatement`, for every sequence of labels with the properties of `exists_isLabelSequence` and
every coefficient `c ≥ C (log n)^k`, for all large numbers `j` of replicas there are a stage `s` and
`p ∈ [p₀, p₁]` at which `δ ≥ 0`, (a) and (b) hold for the excess `δ` of the energy. -/
def RoughScanStatement : Prop :=
  ∀ (F : ScannerExponents) (P g C_T B₀ : ℝ) (b : ℕ), 0 < g → 0 ≤ C_T → 0 ≤ B₀ →
  ∃ (ct C : ℝ) (k N : ℕ), 0 < ct ∧ 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
  ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) [∀ v, NeZero (q v)]
    (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ)
    (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) (r₀ μ₀ : ℕ) (κ κ' : Type) [Fintype κ] [LinearOrder κ]
    [Fintype κ'] (e : ℝ)
    (t : LocalTerms Ψ (A.filter fun x ↦ x.val ∈ ambientDilation T (F.L n)) r₀ κ κ' e g)
    (lam₀ b_sh : ℝ) (E : Finset (RegionConfig (fun v ↦ Fin (q v)) (A.filter fun x ↦ x.val ∈ T)))
    [NeZero E.card],
    ScanInputs Ψ A T n (F.L n) r₀ μ₀ t C_T lam₀ b_sh E →
    (r₀ : ℝ) ≤ B₀ * Real.log n ^ b → (μ₀ : ℝ) ≤ B₀ * Real.log n ^ b → 0 ≤ lam₀ →
    lam₀ ≤ B₀ * Real.log n ^ b →
    let S := scanOf hT A t.anchor F n r₀ μ₀
    let X := A.filter fun x ↦ x.val ∈ T
    ∀ (hm : 0 < S.m) (hM : 0 < S.M) (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))),
      IsLabelSequence Ψ X E ell →
      (∀ j : ℕ, 0 < j → replicaVector Ψ E.card ell j ≠ 0 ∧
        replicaVector Ψ E.card ell j ∈ symmetricSubspace j
          (fun v ↦ Fin (SiteDimensions.augmentedDims q (fun _ ↦ E.card) v)) ∧
        (t.energy E.card).replicaEnergy j *ᵥ replicaVector Ψ E.card ell j =
          (e : ℂ) • replicaVector Ψ E.card ell j) →
    ∀ c W p₀ p₁ η : ℝ, C * Real.log n ^ k ≤ c → 1 ≤ W →
      W / (F.K n : ℝ) * (1 + (2 * r₀ + 1) ^ 2 * lam₀) ≤ ct →
      0 < p₀ → p₀ < p₁ → p₁ < 1 → 0 < η →
      ∀ᶠ j : ℕ in atTop, ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
        0 ≤ chargeExcess S hm hM t E.card ell W j s p ∧
          RoughAt Ψ S X E F.ell P c e g lam₀ b_sh W p₀ p₁ η
            (chargeExcess S hm hM t E.card ell W j s p)

/-- **`ScanStatement` follows from its rough half.** The coefficient is `C (log n)^k` with
`C = max C_a C_c`, `k = max k_a k_c`, and the threshold is the largest of those of the
two halves and of the scales. -/
theorem scanStatement_of_rough (h : RoughScanStatement) : ScanStatement := by
  intro F P g C_T B₀ b hg hC_T hB₀
  obtain ⟨ct, C₁, k₁, N₁, hct, hC₁, hrough⟩ := h F P g C_T B₀ b hg hC_T hB₀
  obtain ⟨C₂, k₂, N₂, hC₂, hsharp⟩ := exists_sharp_scanOf F hg hB₀ b
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (eventually_scanOf_scales F B₀ b)
  refine ⟨ct, max C₁ C₂, max k₁ k₂, max N₁ (max N₂ N₃), hct, hC₁.trans (le_max_left _ _), ?_⟩
  intro n hn Λ q Ψ A T hT r₀ μ₀ κ κ' _ _ _ e t lam₀ b_sh E hin hr₀ hμ₀ hlam0 hlam₀ W p₀ p₁ η hW
    hsmall hp₀ hp hp₁ hη
  simp only [max_le_iff] at hn
  obtain ⟨hF, hlog, -⟩ := hN₃ n hn.2.2
  have hq (v) : NeZero (q v) := neZero_of_norm_eq_one hin.norm_eq_one v
  have hd : NeZero E.card :=
    card_ne_zero_of_mass_pos (β := fun v ↦ Fin (q v)) (Ψ := Ψ) hin.mass_pos
  have hm : 0 < (scanOf hT A t.anchor F n r₀ μ₀).m := hF.one_le_m
  have hM : 0 < (scanOf hT A t.anchor F n r₀ μ₀).M :=
    scanOf_M_pos hT A t.anchor F n r₀ μ₀ hin.one_le_count (by have := hF.two_le_n; omega)
      hF.one_le_D
  have hc {C' : ℝ} {k' : ℕ} (hC : C' ≤ max C₁ C₂) (hk : k' ≤ max k₁ k₂) :
      C' * Real.log n ^ k' ≤ max C₁ C₂ * Real.log n ^ max k₁ k₂ :=
    mul_le_mul hC (pow_le_pow_right₀ hlog hk) (by positivity) (hC₁.trans (le_max_left _ _))
  obtain ⟨ell, hell, hvec⟩ := exists_isLabelSequence t hin.norm_eq_one _ E hin.mass_pos
  have h1 := hrough n hn.1 Λ q Ψ A T hT r₀ μ₀ κ κ' e t lam₀ b_sh E hin hr₀ hμ₀ hlam0 hlam₀ hm hM ell
    hell hvec _ W p₀ p₁ η (hc (le_max_left _ _) (le_max_left _ _)) hW hsmall hp₀ hp hp₁ hη
  have h2 := hsharp n hn.2.1 Λ q Ψ A T hT r₀ μ₀ κ κ' e t C_T lam₀ b_sh E hin hr₀ hμ₀ hlam0 hlam₀ hm
    hM ell hell _ W η (hc (le_max_right _ _) (le_max_right _ _)) (zero_lt_one.trans_le hW) hη
  by_cases ha : 10 * (W / ((scanOf hT A t.anchor F n r₀ μ₀).K : ℝ)) ≤
      min 1 (1 / (32 * √((1 + 1 / g) * (max C₁ C₂ * Real.log n ^ max k₁ k₂ * (n : ℝ) *
        (scanOf hT A t.anchor F n r₀ μ₀).D))))
  · obtain ⟨j, ⟨s, p, -, hδ, hr⟩, hs⟩ := (h1.and (h2 ha)).exists
    exact ⟨_, chargeTree _ hm hM s p, hδ, hr.1, hr.2, fun _ ↦ (hs s p).2⟩
  · obtain ⟨j, s, p, -, hδ, hr⟩ := h1.exists
    exact ⟨_, chargeTree _ hm hM s p, hδ, hr.1, hr.2, fun h ↦ absurd h ha⟩

end AreaLawInterface

end LGT

end
