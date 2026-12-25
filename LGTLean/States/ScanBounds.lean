/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.AreaLawScan
import LGTLean.States.PowerScales
import LGTLean.States.ScanEntropies
import LGTLean.States.ScanStatement

/-!
# The two uses of the scan, from one statement

The proof of the area law uses the scan of a collar twice, in the bootstrap and in the collar bound.
Here both uses are derived from one statement, `LGT.AreaLawInterface.ScanStatement`, for a vector
with a family of local terms whose data near the region are at most powers of `log n`
(`LGT.AreaLawInterface.ScanTerms`). The sites have arbitrary numbers of states.

**`ScanStatement` is a hypothesis of the main results and is not proved.** What is proved here is
that its numbers suffice: the losses by powers of `log n` are absorbed by the margins of the
exponents at large scales.

*The first use.* The weight is `4` and the exponents are those of the bootstrap in TNLean. The
energy bound gives `δ ≤ n^(-ν/2)`, and the comparison (b) with `τ = n^(-ν/4)` gives the entropy of
the target.

*The second use.* The weight is `n^(1/20000)` and the exponents are the final ones of TNLean. The
energy bound gives `δ ≤ n^(-1/2000)`, and the comparison (c) with `τ = n^(-1/4000)` gives the mutual
information of the target and of the complement of the collar.

## Main results

* `LGT.AreaLawInterface.exists_scan_at_scale` — the choice of the interval and of the eigenvectors,
  and the bound of the energy.
* `LGT.AreaLawInterface.exists_regionEntropy_target_le` — **the first use**.
* `LGT.AreaLawInterface.exists_regionMutualInformation_collar_le` — **the second use**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the numbers are those
  recorded in TNLean.
-/

open Filter ManyBody Matrix TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

/-! ### The typical eigenvectors -/

section Typical

variable {V : Type} [Fintype V] [DecidableEq V] {β : V → Type} [∀ v, Fintype (β v)]
  [∀ v, DecidableEq (β v)]

/-- The typical eigenvectors of the state on `X`, for the width `n^{3/5}`. -/
def typicalLabels (Ψ : EuclideanSpace ℂ (∀ v, β v)) (X : Finset V) (n : ℕ) :
    Finset (RegionConfig β X) :=
  Entropy.typicalSet (regionState_isHermitian X Ψ).eigenvalues (regionEntropy Ψ X)
    ((n : ℝ) ^ (3 / 5 : ℝ))

/-- The weight of the typical eigenvectors. -/
def typicalWeight (Ψ : EuclideanSpace ℂ (∀ v, β v)) (X : Finset V) (n : ℕ) : ℝ :=
  (regionState_isHermitian X Ψ).spectralRestrictionMass (typicalLabels Ψ X n)

/-- The typical eigenvectors have at least half of the weight, and the logarithm of their number is
close to the entropy. -/
theorem typical_bounds {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1) {X : Finset V} {n : ℕ}
    (htail : Entropy.surprisalTail (regionState_isHermitian X Ψ).eigenvalues (regionEntropy Ψ X)
      ((n : ℝ) ^ (3 / 5 : ℝ)) ≤ 1 / 2) :
    1 / 2 ≤ typicalWeight Ψ X n ∧ typicalWeight Ψ X n ≤ 1 ∧
      -Real.log 2 ≤ Real.log (typicalWeight Ψ X n) ∧ Real.log (typicalWeight Ψ X n) ≤ 0 ∧
      Real.log (typicalLabels Ψ X n).card ≤
        regionEntropy Ψ X + (n : ℝ) ^ (3 / 5 : ℝ) + Real.log 2 := by
  obtain ⟨hz, -, hz1, -⟩ := PosSemidef.typicalSet_normalizedSpectralRestriction_bounds
    (regionState_posSemidef X Ψ) ((n : ℝ) ^ (3 / 5 : ℝ)) (1 / 2)
    (trace_regionState_eq_one hΨ (D := X)) htail one_half_lt_one
  have hz : 1 / 2 ≤ typicalWeight Ψ X n := le_trans (by norm_num) hz
  have hz0 : 0 < typicalWeight Ψ X n := by linarith
  have hz1 : typicalWeight Ψ X n ≤ 1 := hz1
  have h1 : -Real.log 2 ≤ Real.log (typicalWeight Ψ X n) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by linarith)
  obtain ⟨hcard, -⟩ := abs_selectedEntropy_sub_le hΨ X (typicalLabels Ψ X n)
    ((n : ℝ) ^ (3 / 5 : ℝ)) hz0 fun i hi ↦ Entropy.exp_le_of_mem_typicalSet hi
  rw [← typicalWeight] at hcard
  refine ⟨hz, hz1, h1, Real.log_nonpos hz0.le hz1, ?_⟩
  linarith [(abs_le.1 hcard).2]

/-- `LGT.AreaLawInterface.regionEntropy_le_of_rough` for the typical eigenvectors. -/
theorem regionEntropy_le_of_rough_typical {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1)
    (X : Finset V) (n : ℕ) (hz : 1 / 2 ≤ typicalWeight Ψ X n) {τ δ a budget η : ℝ} (hτ : 0 < τ)
    (hδ : 0 ≤ δ) (hsmall : 6 * (τ + δ / τ) ≤ 1)
    (h : 4 * selectedEntropy Ψ X (typicalLabels Ψ X n) -
        6 * (τ * Real.log (typicalLabels Ψ X n).card + Real.binEntropy τ / a) -
          6 * (δ / τ) * selectedEntropy Ψ X (typicalLabels Ψ X n) ≤
      2 * Real.log (typicalLabels Ψ X n).card - Real.log (typicalWeight Ψ X n) + 4 * budget + η) :
    regionEntropy Ψ X ≤ 7 * ((n : ℝ) ^ (3 / 5 : ℝ) - Real.log (typicalWeight Ψ X n)) -
      Real.log (typicalWeight Ψ X n) + 4 * budget + 6 * (Real.binEntropy τ / a) + η :=
  regionEntropy_le_of_rough hΨ (lt_of_lt_of_le one_half_pos hz)
    (fun _ hi ↦ Entropy.exp_le_of_mem_typicalSet hi) (by positivity) hτ hδ hsmall h

end Typical

section TypicalCollar

variable {Λ T : Finset (ℤ × ℤ)} {β : ↥Λ → Type} [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
  {κ : Type} [Fintype κ] [LinearOrder κ]

/-- `LGT.AreaLawInterface.two_mutualInformation_le_of_sharp` for the typical eigenvectors, with the
bounds of the entropies of the partitions. -/
theorem two_mutualInformation_le_of_sharp_typical (hT : T.Nonempty) (S : CollarScan ↥Λ κ)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) (hK : 0 < S.K) (hn : 0 < S.n)
    (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m) (L : ℕ)
    (hL : 8 * S.K * S.m ≤ L) (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    {Ψ : EuclideanSpace ℂ (∀ v, β v)} (hΨ : ‖Ψ‖ = 1) {b_sh lam : ℝ} (hb0 : 0 ≤ b_sh)
    (hlam0 : 0 ≤ lam) (hlam : ∀ x ∈ S.truncationSet L, regionEntropy Ψ {x} ≤ lam)
    (hsh : ∀ j ≤ L, regionEntropy Ψ (target S.A (ambientDilation T j \ T)) ≤ b_sh)
    (n : ℕ) (hz : 1 / 2 ≤ typicalWeight Ψ (target S.A T) n)
    (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) {W τ δ fixed η : ℝ} (hW : 0 < W)
    (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (h : 2 * selectedEntropy Ψ (target S.A T) (typicalLabels Ψ (target S.A T) n) +
        treeMean S _ tree (preGap Ψ S _) - treeMean S _ tree (postGap Ψ S _) ≤
      2 * (2 * Real.log (typicalLabels Ψ (target S.A T) n).card -
          Real.log (typicalWeight Ψ (target S.A T) n)) / W +
        τ * treeMean S _ tree (preGap Ψ S _) +
          2 * τ * Real.log (typicalLabels Ψ (target S.A T) n).card + fixed +
          δ / τ * max 0 (2 * selectedEntropy Ψ (target S.A T) (typicalLabels Ψ (target S.A T) n) +
            maxGap Ψ S (S.n * S.m)) + η) :
    2 * regionMutualInformation Ψ (target S.A T) (S.truncationSet L)ᶜ ≤
      sharpInformationBound (regionEntropy Ψ (target S.A T))
        ((n : ℝ) ^ (3 / 5 : ℝ) - Real.log (typicalWeight Ψ (target S.A T) n))
        (2 * regionEntropy Ψ (target S.A T) + 2 * b_sh + 6 * S.n * S.D * lam)
        (Real.log (typicalWeight Ψ (target S.A T) n)) W τ δ fixed 0 + η := by
  have hsh' : ∀ i : Fin (L + 1),
      regionEntropy Ψ (positiveDepthPrefix S.A S.depth (i.val : ℤ)) ≤ b_sh := fun i ↦ by
    rw [hdepth, positiveDepthPrefix_ambientDepth hT]
    exact hsh i.val (Nat.le_of_lt_succ i.isLt)
  have hS := regionEntropy_nonneg hΨ (target S.A T)
  exact two_mutualInformation_le_of_sharp hT S hdepth hK L hL hΨ
    (w := (n : ℝ) ^ (3 / 5 : ℝ)) (by positivity) (lt_of_lt_of_le one_half_pos hz)
    (fun _ hi ↦ Entropy.exp_le_of_mem_typicalSet hi)
    (b := 2 * regionEntropy Ψ (target S.A T) + 2 * b_sh + 6 * S.n * S.D * lam) (by positivity)
    (fun j g ↦ preGap_bounds hT S hgraph hdepth hn hr hDpos hD L hL hrows hΨ hlam0 hlam hsh' j g)
    tree hW hτ hδ h

end TypicalCollar

/-! ### The terms -/

/-- **The terms of the scan at the scale `n`** for a vector `Ψ`, a set `A` and a region `T`, with
the collar of width `L`: local terms with a gap `g` whose radius, whose number at a site and whose
dimensions near the region are at most `B₀ (log n)^b`, with a small energy, and such that the
spectrum of the state on the target is concentrated. -/
structure ScanTerms {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v)))
    (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) (n L : ℕ) (g B₀ : ℝ) (b : ℕ) where
  /-- The radius of the terms. -/
  r₀ : ℕ
  /-- The number of the terms at a site. -/
  μ₀ : ℕ
  /-- The labels of the terms near the region. -/
  κ : Type
  /-- The labels of the other terms. -/
  κ' : Type
  [fintype : Fintype κ]
  [fintype' : Fintype κ']
  /-- The energy. -/
  e : ℝ
  /-- The bound of the logarithms of the dimensions. -/
  lam₀ : ℝ
  /-- The terms. -/
  terms : LocalTerms Ψ (target A (ambientDilation T L)) r₀ κ κ' e g
  one_le_radius : 1 ≤ r₀
  one_le_count : 1 ≤ μ₀
  radius_le : (r₀ : ℝ) ≤ B₀ * Real.log n ^ b
  count_le' : (μ₀ : ℝ) ≤ B₀ * Real.log n ^ b
  lam_nonneg : 0 ≤ lam₀
  lam_le : lam₀ ≤ B₀ * Real.log n ^ b
  count_le : ∀ x, (Finset.univ.filter fun i ↦ terms.anchor i = x).card ≤ μ₀
  log_dim_le : ∀ v, (∃ y ∈ target A (ambientDilation T L),
    (planeDomainGraph Λ).edist v y ≤ (2 * r₀ : ℕ)) → Real.log (q v) ≤ lam₀
  energy_le : e ≤ (n : ℝ) ^ (-1 : ℝ)
  tail_le : Entropy.surprisalTail (regionState_isHermitian (X := fun v ↦ Fin (q v)) (target A T)
    Ψ).eigenvalues (regionEntropy (X := fun v ↦ Fin (q v)) Ψ (target A T))
      ((n : ℝ) ^ (3 / 5 : ℝ)) ≤ 1 / 2

attribute [instance] ScanTerms.fintype ScanTerms.fintype'

/-- The budget of the comparisons of the scan. -/
def scanBudgetAt (F : ScannerExponents) (n : ℕ) (b_sh z lam₀ : ℝ) : ℝ :=
  b_sh / z + (1 + 3 * n * F.D n * lam₀)

/-- The bound of the entropies of the shells for the largest exponent. -/
theorem shell_bound_le {c η e : ℝ} (hc : 0 ≤ c) (hη : η ≤ e) (he : 0 ≤ e) {n L : ℕ} (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hLn : L ≤ n) :
    c * ((n : ℝ) * (L : ℝ) ^ η + n) ≤ 2 * c * (n : ℝ) ^ (1 + e) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have b1 : (L : ℝ) ^ η ≤ (n : ℝ) ^ e :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) hη).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hLn) he)
  have b2 : (1 : ℝ) ≤ (n : ℝ) ^ e := Real.one_le_rpow hnR he
  rw [Real.rpow_add (by linarith), Real.rpow_one]
  have b3 : (n : ℝ) * (L : ℝ) ^ η + n ≤ 2 * (n * (n : ℝ) ^ e) := by nlinarith
  calc _ ≤ c * (2 * (n * (n : ℝ) ^ e)) := mul_le_mul_of_nonneg_left b3 hc
    _ = _ := by ring

theorem scanner_L_le (F : ScannerExponents) {n : ℕ} (hn : 1 ≤ n) : F.L n ≤ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (F.L n : ℝ) ≤ n := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (n : ℝ) ^ (1 - F.ell) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by linarith [F.ell_pos])
      _ = n := Real.rpow_one _
  exact_mod_cast this

/-- The budget of the comparisons, for a weight of at least one half. -/
theorem scanBudgetAt_bounds (F : ScannerExponents) {n : ℕ} {b_sh z lam₀ : ℝ} (hb : 0 ≤ b_sh)
    (hz : 1 / 2 ≤ z) (hlam : 0 ≤ lam₀) :
    0 ≤ scanBudgetAt F n b_sh z lam₀ ∧
      scanBudgetAt F n b_sh z lam₀ ≤ 2 * b_sh + (1 + 3 * (n * F.D n * lam₀)) := by
  have hz0 : 0 < z := by linarith
  have h1 : b_sh / z ≤ 2 * b_sh := by
    rw [div_le_iff₀ hz0]
    nlinarith
  unfold scanBudgetAt
  refine ⟨by positivity, ?_⟩
  linarith

/-- The hypotheses of the scan, from its input and from the terms at the scale `n`. -/
theorem ScanTerms.scanInputs {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ}
    {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΨ : ‖Ψ‖ = 1) {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)}
    {n L : ℕ} {η c g B₀ : ℝ} {b : ℕ} (hin : ScanInput (X := fun v ↦ Fin (q v)) Ψ A T n L η c)
    (d : ScanTerms Ψ A T n L g B₀ b) (hr : 5 * d.r₀ ≤ L)
    (hz : 0 < typicalWeight (β := fun v ↦ Fin (q v)) Ψ (target A T) n) :
    ScanInputs Ψ A T n L d.r₀ d.μ₀ d.terms 9 d.lam₀ (c * ((n : ℝ) * (L : ℝ) ^ η + n))
      (typicalLabels (β := fun v ↦ Fin (q v)) Ψ (target A T) n) := by
  classical
  refine ⟨hΨ, by exact_mod_cast hin.card_le, hin.layer_card_le, fun x hx y hy ↦ ?_,
    d.one_le_radius, d.one_le_count, d.count_le, d.log_dim_le, hin.entropy_shell_le, hz⟩
  have := hin.clear x hx y hy
  omega

/-- The bounds of `LGT.AreaLawInterface.typical_bounds` for the vector of the scan. -/
theorem ScanTerms.typical_bounds {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ}
    {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΨ : ‖Ψ‖ = 1) {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)}
    {n L : ℕ} {g B₀ : ℝ} {b : ℕ} (d : ScanTerms Ψ A T n L g B₀ b) :
    let X := target A T
    let z := typicalWeight (β := fun v ↦ Fin (q v)) Ψ X n
    1 / 2 ≤ z ∧ z ≤ 1 ∧ -Real.log 2 ≤ Real.log z ∧ Real.log z ≤ 0 ∧
      Real.log (typicalLabels (β := fun v ↦ Fin (q v)) Ψ X n).card ≤
        regionEntropy (X := fun v ↦ Fin (q v)) Ψ X + (n : ℝ) ^ (3 / 5 : ℝ) + Real.log 2 := by
  have h1 := d.tail_le
  have h2 := AreaLawInterface.typical_bounds (β := fun v ↦ Fin (q v)) hΨ (X := target A T) (n := n)
  exact h2 h1

/-- **The scan at large scales**, from the statement of the scan. The interval is
`[n^(-ν), 2 n^(-ν)]`, the error is `1/n` and the selected eigenvectors are the typical ones. The
energy bound gives `δ ≤ n^(-ζ)`, and the two comparisons are those of the statement. -/
theorem exists_scan_at_scale (hS : ScanStatement) (F : ScannerExponents) {g P e ω ζ x B₀ : ℝ}
    (b : ℕ) (hg : 0 < g) (hB₀ : 0 ≤ B₀) {W : ℕ → ℝ} (hW : PowLog ω W) (hW1 : ∀ n, 1 ≤ n → 1 ≤ W n)
    (hω : 0 ≤ ω) (hωK : ω < 1 - F.ell - F.mu) (he : F.kappa ≤ e)
    (hx1 : F.nu + e - F.mu + ω ≤ -x) (hx2 : F.nu + ω + (ω - (1 - F.ell - F.mu)) / 4 ≤ -x)
    (h1 : 2 * ω + F.ell + 2 * F.kappa - x / 8 < -ζ) (h2 : 2 * ω + F.ell + 2 * F.kappa - P < -ζ)
    (h3 : 2 * ω + F.ell + 2 * F.kappa - F.nu < -ζ) (h4 : ζ < 1) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ c : ℝ, 0 ≤ c → ∀ᶠ n : ℕ in atTop,
      ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ)
        (T : Finset (ℤ × ℤ)) (η : ℝ), η ≤ e → ‖Ψ‖ = 1 →
        ScanInput (X := fun v ↦ Fin (q v)) Ψ A T n (F.L n) η c →
        ∀ d : ScanTerms Ψ A T n (F.L n) g B₀ b,
        let X := target A T
        let E := typicalLabels (β := fun v ↦ Fin (q v)) Ψ X n
        let z := typicalWeight (β := fun v ↦ Fin (q v)) Ψ X n
        let a := W n / (F.K n : ℝ)
        let budget := scanBudgetAt F n (c * ((n : ℝ) * (F.L n : ℝ) ^ η + n)) z d.lam₀
        1 / 2 ≤ z ∧ z ≤ 1 ∧ ∃ (hT : T.Nonempty) (_ : LinearOrder d.κ) (δ : ℝ)
          (tree : MeanTree (terminalFamily (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).K
            (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).m
            (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).M (n * F.m n))),
          let S := scanOf hT A d.terms.anchor F n d.r₀ d.μ₀
          0 ≤ δ ∧ δ ≤ (n : ℝ) ^ (-ζ) ∧
          (W n = 4 → 8 ≤ F.K n → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            4 * selectedEntropy Ψ X E - 6 * (τ * Real.log E.card + Real.binEntropy τ / a) -
                6 * (δ / τ) * selectedEntropy Ψ X E ≤
              2 * Real.log E.card - Real.log z + 4 * budget + (n : ℝ) ^ (-1 : ℝ)) ∧
          (10 * a ≤ min 1 (1 / (32 * √((1 + 1 / g) * (C * Real.log n ^ k * n * F.D n)))) →
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            2 * selectedEntropy Ψ X E + treeMean S _ tree (preGap Ψ S _) -
                treeMean S _ tree (postGap Ψ S _) ≤
              2 * (2 * Real.log E.card - Real.log z) / W n + τ * treeMean S _ tree (preGap Ψ S _) +
                2 * τ * Real.log E.card + (3 + 1 / a) * Real.binEntropy τ +
                37 * (512 * Real.exp 1 / g * (C * Real.log n ^ k * n * F.D n)) * a -
                Real.log z / a +
                δ / τ * max 0 (2 * selectedEntropy Ψ X E + maxGap Ψ S (n * F.m n)) +
                (n : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨ct, C, k, N, hct, hC, H⟩ := hS F P g 9 B₀ b hg (by norm_num) hB₀
  refine ⟨C, k, hC, fun c hc ↦ ?_⟩
  -- the bounds of the data
  let Λ₀ : ℕ → ℝ := fun n ↦ B₀ * Real.log n ^ b
  have hΛ₀ : PowLog 0 Λ₀ := (PowLog.log_pow b).const_mul B₀
  let U : ℕ → ℝ := fun n ↦
    2 * c * (n : ℝ) ^ (1 + e) + (2 * (n : ℝ) ^ (3 / 5 : ℝ) + 3 * Real.log 2)
  let V : ℕ → ℝ := fun n ↦ 4 * c * (n : ℝ) ^ (1 + e) + (1 + 3 * (n * F.D n * Λ₀ n))
  have he0 : 0 < e := F.kappa_pos.trans_le he
  have hU : PowLog (1 + e) U := by
    refine ((PowLog.self (1 + e)).const_mul (2 * c)).add (PowLog.add
      (((PowLog.self (3 / 5)).const_mul 2).of_le (by linarith))
        ((PowLog.const _).of_le (by linarith)))
  have hV : PowLog (1 + e) V := by
    refine ((PowLog.self (1 + e)).const_mul (4 * c)).add (PowLog.add
      ((PowLog.const _).of_le (by linarith)) ?_)
    exact (((PowLog.natCast.mul (PowLog.scanner_D F)).mul hΛ₀).const_mul 3).of_le (by linarith)
  have hsmall : PowLog (ω + -(1 - F.ell - F.mu) + 0) fun n ↦
      W n * (F.K n : ℝ)⁻¹ * (1 + (2 * Λ₀ n + 1) ^ 2 * Λ₀ n) := by
    have a1 : PowLog 0 fun n ↦ (2 * Λ₀ n + 1) ^ 2 * Λ₀ n :=
      ((((hΛ₀.const_mul 2).add (PowLog.const 1)).pow 2).mul hΛ₀).of_le (by simp)
    exact (hW.mul (PowLog.inv_scanner_K F)).mul ((PowLog.const 1).add a1)
  obtain ⟨y, hy1, hy0⟩ := exists_between (by linarith : ω + -(1 - F.ell - F.mu) + 0 < 0)
  have hell := F.ell_lt_one
  filter_upwards [eventually_scanEnergy_le F k hg hC.le hW hU hV (hΛ₀.const_mul 3) hω hx1 hx2 h1 h2
      h3 h4, eventually_ge_atTop (max N 2), hsmall.eventually_le hy1,
    PowLog.eventually_le_rpow ct⁻¹ (neg_pos.2 hy0),
    PowLog.eventually_le_rpow 2 (by linarith : 0 < 1 - F.ell),
    (hΛ₀.const_mul 10).eventually_le (by linarith : 0 < 1 - F.ell),
    PowLog.eventually_le_rpow 3 F.nu_pos] with n hE hn hs hs' hL2 hr hν
      Λ q Ψ A T η hη hΨ hin d X E z a budget
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hz, hz1, hlogz', hlogz, hcard⟩ := d.typical_bounds hΨ
  have hz0 : 0 < z := by linarith
  refine ⟨hz, hz1, ?_⟩
  have hlogd : 0 ≤ Real.log E.card := Real.log_natCast_nonneg _
  -- the bounds of the entropies
  have hS1 : regionEntropy (X := fun v ↦ Fin (q v)) Ψ X ≤ c * (n : ℝ) ^ (1 + e) :=
    hin.entropy_target_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by linarith)) hc)
  have hL1 : (n : ℝ) ^ (1 - F.ell) / 2 ≤ F.L n := PowLog.half_rpow_le_floor hL2
  have hL1' : 1 ≤ F.L n := by
    have : (1 : ℝ) ≤ F.L n := by linarith
    exact_mod_cast this
  have hbsh := shell_bound_le hc hη he0.le (by omega : 1 ≤ n) hL1' (scanner_L_le F (by omega))
  have hlam0 := d.lam_nonneg
  obtain ⟨hbudget0, hbudget⟩ := scanBudgetAt_bounds F (n := n)
    (by positivity : 0 ≤ c * ((n : ℝ) * (F.L n : ℝ) ^ η + n)) hz hlam0
  have hbudget' : budget ≤ V n := by
    have b2 : (n : ℝ) * F.D n * d.lam₀ ≤ n * F.D n * Λ₀ n :=
      mul_le_mul_of_nonneg_left d.lam_le (by positivity)
    refine hbudget.trans ?_
    simp only [V]
    linarith
  have hu : 2 * Real.log E.card - Real.log z ≤ U n := by
    simp only [U]
    linarith
  -- the application of the statement
  have hT : T.Nonempty := by
    obtain ⟨y, hy⟩ := hin.nonempty
    exact ⟨y.val, (Finset.mem_filter.1 hy).2⟩
  let ord : LinearOrder d.κ :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hr5 : 5 * d.r₀ ≤ F.L n := by
    have b1 : (10 : ℝ) * d.r₀ ≤ (n : ℝ) ^ (1 - F.ell) :=
      (mul_le_mul_of_nonneg_left d.radius_le (by norm_num)).trans ((le_abs_self _).trans hr)
    have b2 : ((5 * d.r₀ : ℕ) : ℝ) ≤ F.L n := by push_cast; linarith
    exact_mod_cast b2
  have hinp := d.scanInputs hΨ hin hr5 hz0
  have hnu : 0 < (n : ℝ) ^ (-F.nu) := by positivity
  have hnu' : 2 * (n : ℝ) ^ (-F.nu) < 1 := by
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hct' : W n / (F.K n : ℝ) * (1 + (2 * d.r₀ + 1) ^ 2 * d.lam₀) ≤ ct := by
    have b0 := hW1 n (by omega)
    calc _ ≤ W n * (F.K n : ℝ)⁻¹ * (1 + (2 * Λ₀ n + 1) ^ 2 * Λ₀ n) := by
          rw [div_eq_mul_inv]
          have := d.radius_le
          have := d.lam_le
          gcongr
      _ ≤ (n : ℝ) ^ y := (le_abs_self _).trans hs
      _ ≤ ct := by
          rw [Real.rpow_neg hn0.le] at hs'
          exact (inv_le_inv₀ hct (by positivity)).1 hs'
  obtain ⟨δ, tree, hδ0, henergy, hrough, hsharp⟩ := H n ((le_max_left _ _).trans hn) Λ q Ψ A T hT
    d.r₀ d.μ₀ d.κ d.κ' d.e d.terms d.lam₀ _ E hinp d.radius_le d.count_le' hlam0 d.lam_le (W n)
    ((n : ℝ) ^ (-F.nu)) (2 * (n : ℝ) ^ (-F.nu)) ((n : ℝ) ^ (-1 : ℝ)) (hW1 n (by omega)) hct' hnu
    (by linarith) hnu' (by positivity)
  refine ⟨hT, ord, δ, tree, hδ0, ?_, hrough, hsharp⟩
  exact hE d.e δ _ (2 * Real.log E.card - Real.log z) budget (3 * d.μ₀) (hW1 n (by omega))
    (by positivity) (mul_le_mul_of_nonneg_left d.count_le' (by norm_num)) (by linarith) hu hbudget0
    hbudget' d.energy_le le_rfl henergy

/-! ### The first use -/

/-- **The bound of the entropy of the target from the statement of the scan.** For `2 · 10⁻⁶ < e₀`
and all bounds `B₀ (log n)^b` of the data there are `a` and `N` such that every vector with the
input of the scan and with terms as in `LGT.AreaLawInterface.ScanTerms` satisfies
`S(T) ≤ a (1 + c) n^(1 + (1 - ℓ) η)` for `n ≥ N(c)`. **The statement of the scan is a
hypothesis.** -/
theorem exists_regionEntropy_target_le (hS : ScanStatement) {e₀ g B₀ : ℝ} (b : ℕ)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀1 : e₀ < 1) (hg : 0 < g) (hB₀ : 0 ≤ B₀) :
    ∃ N : ℝ → ℕ, ∀ c : ℝ, 0 ≤ c → ∀ n : ℕ, N c ≤ n →
      ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ)
        (T : Finset (ℤ × ℤ)) (η : ℝ), (Exponents.boxError : ℝ) < η → η ≤ e₀ → ‖Ψ‖ = 1 →
        ScanInput (X := fun v ↦ Fin (q v)) Ψ A T n
          ⌊(n : ℝ) ^ (1 - BootstrapParameters.ell e₀)⌋₊ η c →
        ScanTerms Ψ A T n ⌊(n : ℝ) ^ (1 - BootstrapParameters.ell e₀)⌋₊ g B₀ b →
        regionEntropy (X := fun v ↦ Fin (q v)) Ψ (target A T) ≤
          38 * (1 + c) * (n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * η) := by
  have hbox := boxError_pos
  have he0 : 0 < e₀ := hbox.trans he₀
  set F := BootstrapParameters.scannerExponents e₀ he0 he₀1 with hF
  obtain ⟨hg0, hg0', hell, hell1, hκ⟩ := BootstrapParameters.parameter_bounds he0 he₀1
  have eκ : F.kappa ≤ BootstrapParameters.ell e₀ := min_le_left _ _
  have eκ' : F.kappa ≤ (Exponents.boxError : ℝ) / 4 := min_le_right _ _
  have eℓ : F.ell = BootstrapParameters.nu e₀ / 100 := rfl
  have eν : F.nu = BootstrapParameters.nu e₀ := rfl
  have eg : BootstrapParameters.g0 e₀ = 1000 * BootstrapParameters.nu e₀ := by
    unfold BootstrapParameters.nu; ring
  have eμ : F.mu = 1 - 1000 * BootstrapParameters.nu e₀ := by
    rw [← eg]; rfl
  have ee : e₀ = 1 - 2000 * BootstrapParameters.nu e₀ := by
    have : BootstrapParameters.g0 e₀ = (1 - e₀) / 2 := rfl
    linarith
  have eℓ' : BootstrapParameters.ell e₀ = BootstrapParameters.nu e₀ / 100 := rfl
  set ν := BootstrapParameters.nu e₀ with hν
  have hν0 : 0 < ν := by linarith
  obtain ⟨C, k, -, H⟩ := exists_scan_at_scale hS F (P := 100) (e := e₀) (ω := 0) (ζ := ν / 2)
    (x := 100 * ν) (W := fun _ ↦ 4) b hg hB₀ (PowLog.const 4) (fun _ _ ↦ by norm_num) le_rfl
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  let Λ₀ : ℕ → ℝ := fun n ↦ B₀ * Real.log n ^ b
  have hDΛ : PowLog (F.kappa + 0) fun n ↦ F.D n * Λ₀ n :=
    (PowLog.scanner_D F).mul ((PowLog.log_pow b).const_mul B₀)
  have hκ2 : F.kappa + 0 < (1 - BootstrapParameters.ell e₀) * Exponents.boxError := by
    nlinarith
  have hall (c : ℝ) (hc : 0 ≤ c) := eventually_atTop.1 ((H c hc).and
    ((hDΛ.eventually_le hκ2).and ((PowLog.eventually_le_rpow 12 (by linarith : 0 < ν / 4)).and
      ((PowLog.eventually_le_rpow 256 (by linarith : 0 < 1 - F.ell - F.mu)).and
        ((PowLog.eventually_scanner_K_ge F).and (eventually_ge_atTop 1))))))
  choose! N hN using hall
  refine ⟨N, fun c hc n hn Λ q Ψ A T η hη hηe hΨ hin d ↦ ?_⟩
  obtain ⟨hscan, hD, h12, h256, hK, hn1⟩ := hN c hc n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hz, hz1, hT, ord, δ, tree, hδ0, hδ, hrough, -⟩ := hscan Λ q Ψ A T η hηe hΨ hin d
  set τ := (n : ℝ) ^ (-(ν / 4)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ12 : 12 * τ ≤ 1 := by
    rw [hτ, Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h12
  have hδτ : δ / τ ≤ τ := by
    rw [div_le_iff₀ hτ0, hτ, ← Real.rpow_add hn0]
    refine hδ.trans (le_of_eq ?_)
    congr 1
    ring
  have hK8 : 8 ≤ F.K n := by
    have : (8 : ℝ) ≤ F.K n := by linarith
    exact_mod_cast this
  have h1 := hrough rfl hK8 τ hτ0 (by linarith)
  obtain ⟨-, -, hlogz, -, -⟩ := d.typical_bounds hΨ
  have h2 := regionEntropy_le_of_rough_typical (β := fun v ↦ Fin (q v)) hΨ (target A T) n hz hτ0
    hδ0 (by linarith) h1
  -- all terms are at most multiples of `n^(1 + (1 - ℓ) η)`
  set θ := (1 - BootstrapParameters.ell e₀) * η with hθ
  have hθbox : (1 - BootstrapParameters.ell e₀) * Exponents.boxError ≤ θ :=
    mul_le_mul_of_nonneg_left hη.le (by linarith)
  have hθ0 : 0 ≤ θ := mul_nonneg (by linarith) (by linarith)
  set Y := (n : ℝ) ^ (1 + θ) with hY
  have hYn : Y = n * (n : ℝ) ^ θ := by rw [hY, Real.rpow_add hn0, Real.rpow_one]
  have hθ1 : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow hnR hθ0
  have hnY : (n : ℝ) ≤ Y := by rw [hYn]; exact le_mul_of_one_le_right hn0.le hθ1
  have b1 : (n : ℝ) ^ (3 / 5 : ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have b2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have b3 : (n : ℝ) ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
  have b4 : (F.L n : ℝ) ^ η ≤ (n : ℝ) ^ θ := by
    rw [hθ, Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by linarith)
  have b5 : c * ((n : ℝ) * (F.L n : ℝ) ^ η + n) ≤ 2 * (c * Y) := by
    have : (n : ℝ) * (F.L n : ℝ) ^ η ≤ Y := by
      rw [hYn]; exact mul_le_mul_of_nonneg_left b4 hn0.le
    nlinarith
  have b6 : (n : ℝ) * F.D n * d.lam₀ ≤ Y := by
    rw [hYn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    calc (F.D n : ℝ) * d.lam₀ ≤ F.D n * Λ₀ n :=
          mul_le_mul_of_nonneg_left d.lam_le (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) ^ ((1 - BootstrapParameters.ell e₀) * Exponents.boxError) :=
          (le_abs_self _).trans hD
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR hθbox
  obtain ⟨-, b7⟩ := scanBudgetAt_bounds F (n := n)
    (by positivity : 0 ≤ c * ((n : ℝ) * (F.L n : ℝ) ^ η + n)) hz d.lam_nonneg
  have b8 : Real.binEntropy τ / (4 / (F.K n : ℝ)) ≤ n := by
    have hK0 : (0 : ℝ) < F.K n := by exact_mod_cast (by omega : 0 < F.K n)
    have hKn : (F.K n : ℝ) ≤ n := by
      exact_mod_cast (Nat.div_le_self _ _).trans (scanner_L_le F hn1)
    have b9 := Real.binEntropy_le_log_two (p := τ)
    rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith
  have hcY : 0 ≤ c * Y := by positivity
  linarith

/-! ### The second use -/

private theorem final_exponents :
    finalSharpScannerExponents.ell = 1 / 100000 ∧ finalSharpScannerExponents.kappa = 1 / 1000000 ∧
      finalSharpScannerExponents.mu = 1 / 4 ∧ finalSharpScannerExponents.nu = 1 / 1000 := by
  norm_num [finalSharpScannerExponents, Exponents.scannerEll, Exponents.scannerKappa,
    Exponents.scannerMu, Exponents.scannerNu]

private theorem scanner_K : PowLog (3 / 4 - 1 / 100000)
    fun n ↦ (finalSharpScannerExponents.K n : ℝ) := by
  obtain ⟨e1, -, e3, -⟩ := final_exponents
  set F := finalSharpScannerExponents
  refine (((PowLog.self (1 - F.ell)).mul (PowLog.inv_scanner_m F)).of_le
    (by rw [e1, e3]; norm_num)).mono (Eventually.of_forall fun n ↦ ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  have h1 : (F.K n : ℝ) ≤ (F.L n : ℝ) / ((8 * F.m n : ℕ) : ℝ) := Nat.cast_div_le
  have hL : (F.L n : ℝ) ≤ (n : ℝ) ^ (1 - F.ell) := Nat.floor_le (by positivity)
  rcases Nat.eq_zero_or_pos (F.m n) with h0 | h0
  · rw [h0] at h1 ⊢
    simpa using h1
  · refine h1.trans (div_le_div₀ (by positivity) hL (by exact_mod_cast h0) ?_)
    push_cast
    linarith [(Nat.cast_nonneg (F.m n) : (0 : ℝ) ≤ F.m n)]

/-- The weight `n^(1/20000)` of the second use. -/
def sharpWeight (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 20000 : ℝ)

/-- The condition on the weight in the comparison (c) holds at large scales. -/
theorem eventually_sharpWeight_small {C : ℝ} (hC : 0 < C) (k : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, 10 * (sharpWeight n / (finalSharpScannerExponents.K n : ℝ)) ≤
      min 1 (1 / (32 * √((1 + 1 / g) *
        (C * Real.log n ^ k * n * finalSharpScannerExponents.D n)))) := by
  obtain ⟨e1, e2, e3, -⟩ := final_exponents
  set F := finalSharpScannerExponents
  have ha : PowLog (-7 / 10) fun n ↦ 10 * (sharpWeight n * (F.K n : ℝ)⁻¹) :=
    (((PowLog.self (1 / 20000)).mul (PowLog.inv_scanner_K F)).of_le
      (by rw [e1, e3]; norm_num)).const_mul 10
  have hB : PowLog (51 / 100) fun n ↦
      32 * ((1 + 1 / g) * (C * Real.log n ^ k * n * F.D n)) ^ (1 / 2 : ℝ) := by
    refine PowLog.const_mul 32 (((((((PowLog.log_pow k).const_mul C).mul
      PowLog.natCast).mul (PowLog.scanner_D F)).const_mul (1 + 1 / g)).rpow
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_le (by rw [e2]; norm_num))
  filter_upwards [ha.eventually_le (by norm_num : (-7 / 10 : ℝ) < 0),
    (ha.mul hB).eventually_le (by norm_num : (-7 / 10 + 51 / 100 : ℝ) < 0),
    eventually_ge_atTop 2] with n h1 h2 hn
  rw [Real.rpow_zero] at h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD0 : (0 : ℝ) < F.D n := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_eq_mul_inv]
  refine le_min ((le_abs_self _).trans h1) ?_
  rw [Real.sqrt_eq_rpow, le_div_iff₀ (by positivity)]
  exact (le_abs_self _).trans h2

/-- **The error of the second use** is at most `n^(1 - ε)`, `ε = 10⁻⁵`, at large scales. -/
theorem eventually_sharpInformationBound_le (C g c B₀ : ℝ) (k b : ℕ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ S lam δ logz : ℝ, 0 ≤ S →
      S ≤ c * (n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) → 0 ≤ lam → lam ≤ B₀ * Real.log n ^ b →
      0 ≤ δ → δ ≤ (n : ℝ) ^ (-(1 / 2000) : ℝ) → -Real.log 2 ≤ logz → logz ≤ 0 →
      let F := finalSharpScannerExponents
      let a := sharpWeight n / (F.K n : ℝ)
      let τ := (n : ℝ) ^ (-(1 / 4000) : ℝ)
      sharpInformationBound S ((n : ℝ) ^ (3 / 5 : ℝ) - logz)
        (2 * S + 2 * (c * ((n : ℝ) * (F.L n : ℝ) ^ (Exponents.boxError : ℝ) + n)) +
          6 * n * F.D n * lam) logz (sharpWeight n) τ δ
        ((3 + 1 / a) * Real.binEntropy τ +
          37 * (512 * Real.exp 1 / g * (C * Real.log n ^ k * n * F.D n)) * a - logz / a) 0 +
        (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  obtain ⟨e1, e2, e3, -⟩ := final_exponents
  have e5 : (Exponents.boxError : ℝ) = 1 / 500000 := by norm_num [Exponents.boxError]
  have e6 : (Exponents.amplificationEpsilon : ℝ) = 1 / 100000 := by
    norm_num [Exponents.amplificationEpsilon]
  rw [e5, e6]
  set F := finalSharpScannerExponents with hF
  let y : ℝ := 1 - 1 / 50000
  let Y : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 + 1 / 500000 : ℝ)
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 / 5 : ℝ)
  let Λ₀ : ℕ → ℝ := fun n ↦ B₀ * Real.log n ^ b
  let V : ℕ → ℝ := fun n ↦ (8 * c) * Y n + (2 * w n + (2 + 6 * (n * F.D n * Λ₀ n)))
  let G : ℕ → ℝ := fun n ↦ (4 * c * Y n + (4 * w n + 6)) * (n : ℝ) ^ (-(1 / 20000) : ℝ) +
    (2 * (n : ℝ) ^ (-(1 / 4000) : ℝ) * V n + ((3 + 2 * (F.K n : ℝ)) +
      ((37 * (512 * Real.exp 1 / g)) * ((C * Real.log n ^ k * n * F.D n) *
        ((n : ℝ) ^ (1 / 20000 : ℝ) * (F.K n : ℝ)⁻¹)) + (2 * w n + 3))))
  have hY : PowLog (1 + 1 / 500000) Y := PowLog.self _
  have hw : PowLog (3 / 5) w := PowLog.self _
  have hV : PowLog (1 + 1 / 500000) V :=
    (hY.const_mul (8 * c)).add (((hw.const_mul 2).of_le (by norm_num)).add
      (((PowLog.const 2).of_le (by norm_num)).add
        ((((PowLog.natCast.mul (PowLog.scanner_D F)).mul
          ((PowLog.log_pow b).const_mul B₀)).const_mul 6).of_le (by rw [e2]; norm_num))))
  have hG : PowLog y G := by
    have a1 := ((hY.const_mul (4 * c)).add (((hw.const_mul 4).add
      ((PowLog.const 6).of_le (by norm_num))).of_le (by norm_num))).mul
        (PowLog.self (-(1 / 20000)))
    have a2 := ((PowLog.self (-(1 / 4000))).const_mul 2).mul hV
    have a3 := ((PowLog.const 3).of_le (by norm_num)).add (scanner_K.const_mul 2)
    have a4 := ((((((PowLog.log_pow k).const_mul C).mul PowLog.natCast).mul
      (PowLog.scanner_D F)).mul ((PowLog.self (1 / 20000)).mul
        (PowLog.inv_scanner_K F))).const_mul (37 * (512 * Real.exp 1 / g)))
    have a5 := (hw.const_mul 2).add ((PowLog.const 3).of_le (by norm_num))
    refine (a1.of_le ?_).add ((a2.of_le ?_).add ((a3.of_le ?_).add ((a4.of_le ?_).add
      (a5.of_le ?_)))) <;> simp only [y] <;> try rw [e1, e2, e3]
    all_goals norm_num
  filter_upwards [hG.eventually_le (by simp only [y]; norm_num : y < 1 - 1 / 100000),
    eventually_ge_atTop 2, PowLog.eventually_scanner_K_ge F] with
    n hn hn2 hK S lam δ logz hS0 hS hl0 hl hδ0 hδ hz1 hz2
  refine le_trans ?_ ((le_abs_self _).trans hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hK0 : (0 : ℝ) < F.K n := lt_of_lt_of_le (by positivity) hK
  have hlog := Real.log_natCast_nonneg n
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hW1 : 1 ≤ sharpWeight n := Real.one_le_rpow hnR (by norm_num)
  have hW0 : 0 < sharpWeight n := by linarith
  have hw0 : 0 ≤ w n := by positivity
  have hY0 : 0 ≤ Y n := by positivity
  -- the entropies of the shells
  have hL2 := scanner_L_le F (n := n) (by omega)
  have hL1 : 1 ≤ F.L n := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hnR (by rw [e1]; norm_num))
  have hbsh := shell_bound_le hc (le_refl (1 / 500000 : ℝ)) (by norm_num) (by omega) hL1 hL2
  have hbsh0 : 0 ≤ c * ((n : ℝ) * (F.L n : ℝ) ^ (1 / 500000 : ℝ) + n) := by positivity
  have hDl : (n : ℝ) * F.D n * lam ≤ n * F.D n * Λ₀ n :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have hDl0 : 0 ≤ (n : ℝ) * F.D n * lam := by positivity
  set τ := (n : ℝ) ^ (-(1 / 4000) : ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hδτ : δ / τ ≤ τ := by
    rw [div_le_iff₀ hτ0, hτ, ← Real.rpow_add hn0]
    refine hδ.trans (le_of_eq ?_)
    norm_num
  have hh1 := Real.binEntropy_le_log_two (p := τ)
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
  have hh0 := Real.binEntropy_nonneg hτ0.le hτ1
  have ha1 : 1 / (sharpWeight n / (F.K n : ℝ)) ≤ F.K n := by
    rw [one_div_div]
    exact div_le_self hK0.le hW1
  have ha0 : 0 ≤ 1 / (sharpWeight n / (F.K n : ℝ)) := by positivity
  have hinv : (n : ℝ) ^ (-(1 / 20000) : ℝ) = (sharpWeight n)⁻¹ := Real.rpow_neg hn0.le _
  have hn1 : (n : ℝ) ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
  -- the four terms
  have t1 : (4 * S + 4 * (w n - logz) - 2 * logz) / sharpWeight n ≤
      (4 * c * Y n + (4 * w n + 6)) * (n : ℝ) ^ (-(1 / 20000) : ℝ) := by
    rw [hinv, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hW0.le
    simp only [Y] at *
    linarith
  have t2 : (τ + δ / τ) * (2 * (S + (w n - logz)) + (2 * S + 2 * (c * ((n : ℝ) *
      (F.L n : ℝ) ^ (1 / 500000 : ℝ) + n)) + 6 * n * F.D n * lam)) ≤ 2 * τ * V n := by
    refine mul_le_mul (by linarith) ?_ ?_ (by positivity)
    · simp only [V, Y] at *
      linarith
    · linarith
  have t3 : (3 + 1 / (sharpWeight n / (F.K n : ℝ))) * Real.binEntropy τ -
      logz / (sharpWeight n / (F.K n : ℝ)) ≤ 3 + 2 * (F.K n : ℝ) := by
    rw [div_eq_mul_one_div logz]
    nlinarith
  have t4 : 37 * (512 * Real.exp 1 / g * (C * Real.log n ^ k * n * F.D n)) *
      (sharpWeight n / (F.K n : ℝ)) = (37 * (512 * Real.exp 1 / g)) *
        ((C * Real.log n ^ k * n * F.D n) * ((n : ℝ) ^ (1 / 20000 : ℝ) * (F.K n : ℝ)⁻¹)) := by
    rw [sharpWeight, div_eq_mul_inv ((n : ℝ) ^ _)]
    ring
  simp only [sharpInformationBound, G]
  simp only [w] at t1 t2 hw0 ⊢
  linarith

theorem eventually_final_scales {B₀ : ℝ} (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, B₀ * Real.log n ^ b ≤ (finalSharpScannerExponents.D n : ℝ) ∧
      1 ≤ finalSharpScannerExponents.D n ∧
      4 * finalSharpScannerExponents.D n ≤ finalSharpScannerExponents.m n ∧
      0 < finalSharpScannerExponents.K n ∧ 1 ≤ n := by
  obtain ⟨e1, e2, e3, -⟩ := final_exponents
  set F := finalSharpScannerExponents
  filter_upwards [((PowLog.log_pow b).const_mul B₀).eventually_le F.kappa_pos,
    (((PowLog.scanner_D F).const_mul 4).mul (PowLog.inv_scanner_m F)).eventually_le
      (by rw [e2, e3]; norm_num : F.kappa + -F.mu < 0),
    PowLog.eventually_le_rpow 2 (PowLog.mu_pos F), PowLog.eventually_scanner_K_ge F,
    eventually_ge_atTop 1] with n h1 h2 h3 h4 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (0 : ℝ) < F.m n := lt_of_lt_of_le (by linarith) (PowLog.half_rpow_le_floor h3)
  refine ⟨((le_abs_self _).trans h1).trans (Nat.le_ceil _), Nat.ceil_pos.2 (by positivity), ?_,
    ?_, hn⟩
  · rw [Real.rpow_zero] at h2
    have := (le_abs_self _).trans h2
    rw [← div_eq_mul_inv, div_le_one hm] at this
    exact_mod_cast this
  · have : (0 : ℝ) < F.K n := lt_of_lt_of_le (by positivity) h4
    exact_mod_cast this

private theorem regroup {x a b c d e f g h : ℝ} (hx : x ≤ a + b + c + d + e - f + g + h) :
    x ≤ a + b + c + (d + e - f) + g + h := by linarith

/-- The entropy of a site is at most the logarithm of the number of its states. -/
theorem regionEntropy_singleton_le_log {V : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
    {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΨ : ‖Ψ‖ = 1) (x : V) :
    regionEntropy (X := fun v ↦ Fin (q v)) Ψ {x} ≤ Real.log (q x) := by
  have h := regionEntropy_le_log_card (fun v ↦ Fin (q v)) hΨ {x}
  have h1 : Fintype.card (RegionConfig (fun v ↦ Fin (q v)) {x}) = q x := by
    simp only [RegionConfig, Fintype.card_pi, Fintype.card_fin]
    exact Finset.prod_coe_sort {x} (fun v ↦ q v) |>.trans (Finset.prod_singleton _ _)
  rwa [h1] at h

/-- **The mutual information from the comparison (c)** at the scale `n`, for the scan of
`LGT.AreaLawInterface.exists_scan_at_scale`. -/
theorem ScanTerms.two_mutualInformation_le (F : ScannerExponents) {Λ : Finset (ℤ × ℤ)}
    {q : ↥Λ → ℕ} {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΨ : ‖Ψ‖ = 1) {A : Finset ↥Λ}
    {T : Finset (ℤ × ℤ)} {n : ℕ} {η₀ c g B₀ : ℝ} {b : ℕ} (hc : 0 ≤ c)
    (hin : ScanInput (X := fun v ↦ Fin (q v)) Ψ A T n (F.L n) η₀ c)
    (d : ScanTerms Ψ A T n (F.L n) g B₀ b) (hT : T.Nonempty) [LinearOrder d.κ] (hn : 0 < n)
    (hrD : d.r₀ ≤ F.D n) (hD1 : 1 ≤ F.D n) (hDm : 4 * F.D n ≤ F.m n) (hK : 0 < F.K n)
    (hz : 1 / 2 ≤ typicalWeight (β := fun v ↦ Fin (q v)) Ψ (target A T) n)
    (tree : MeanTree (terminalFamily (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).K
      (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).m
      (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).M (n * F.m n)))
    {W τ δ fixed η : ℝ} (hW : 0 < W) (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (h : let S := scanOf hT A d.terms.anchor F n d.r₀ d.μ₀
      let X := target A T
      let E := typicalLabels (β := fun v ↦ Fin (q v)) Ψ X n
      2 * selectedEntropy Ψ X E + treeMean S _ tree (preGap Ψ S _) -
          treeMean S _ tree (postGap Ψ S _) ≤
        2 * (2 * Real.log E.card - Real.log (typicalWeight (β := fun v ↦ Fin (q v)) Ψ X n)) / W +
          τ * treeMean S _ tree (preGap Ψ S _) + 2 * τ * Real.log E.card + fixed +
          δ / τ * max 0 (2 * selectedEntropy Ψ X E + maxGap Ψ S (n * F.m n)) + η) :
    2 * regionMutualInformation (β := fun v ↦ Fin (q v)) Ψ (target A T)
        (target A (ambientDilation T (F.L n)))ᶜ ≤
      sharpInformationBound (regionEntropy (X := fun v ↦ Fin (q v)) Ψ (target A T))
        ((n : ℝ) ^ (3 / 5 : ℝ) -
          Real.log (typicalWeight (β := fun v ↦ Fin (q v)) Ψ (target A T) n))
        (2 * regionEntropy (X := fun v ↦ Fin (q v)) Ψ (target A T) +
          2 * (c * ((n : ℝ) * (F.L n : ℝ) ^ η₀ + n)) + 6 * n * F.D n * d.lam₀)
        (Real.log (typicalWeight (β := fun v ↦ Fin (q v)) Ψ (target A T) n)) W τ δ fixed 0 +
          η := by
  have hcollar : (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀).truncationSet (F.L n) =
      target A (ambientDilation T (F.L n)) := by
    ext x
    simp only [scanOf, CollarScan.truncationSet, target, Finset.mem_filter,
      ambientDepth_le_iff_mem_ambientDilation]
  have h2 := two_mutualInformation_le_of_sharp_typical (β := fun v ↦ Fin (q v)) hT
    (scanOf hT A d.terms.anchor F n d.r₀ d.μ₀) rfl rfl hK hn hrD hD1 hDm (F.L n)
    (by
      change 8 * (F.L n / (8 * F.m n)) * F.m n ≤ F.L n
      calc _ = 8 * F.m n * (F.L n / (8 * F.m n)) := by ring
        _ ≤ _ := Nat.mul_div_le _ _)
    hin.layer_card_le hΨ (by positivity) d.lam_nonneg
    (fun x hx ↦ (regionEntropy_singleton_le_log hΨ x).trans
      (d.log_dim_le x ⟨x, hcollar ▸ hx, by simp⟩)) hin.entropy_shell_le n hz tree hW hτ hδ h
  rwa [hcollar] at h2

/-- **The bound of the mutual information from the statement of the scan.** For all bounds
`B₀ (log n)^b` of the data there is `N` such that every vector with the input of the scan and with
terms as in `LGT.AreaLawInterface.ScanTerms`, for collars of the width `⌊n^(1 - ε)⌋`, satisfies
`I(T : complement of the collar) ≤ n^(1 - ε)` for `n ≥ N(c)`. **The statement of the scan is a
hypothesis.** -/
theorem exists_regionMutualInformation_collar_le (hS : ScanStatement) {g B₀ : ℝ} (b : ℕ)
    (hg : 0 < g) (hB₀ : 0 ≤ B₀) :
    ∃ N : ℝ → ℕ, ∀ c : ℝ, 0 ≤ c → ∀ n : ℕ, N c ≤ n →
      ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ)
        (T : Finset (ℤ × ℤ)), ‖Ψ‖ = 1 →
        ScanInput (X := fun v ↦ Fin (q v)) Ψ A T n (width n) (Exponents.boxError : ℝ) c →
        ScanTerms Ψ A T n (width n) g B₀ b →
        regionMutualInformation (β := fun v ↦ Fin (q v)) Ψ (target A T) (collar A T n)ᶜ ≤
          (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  obtain ⟨e1, e2, e3, e4⟩ := final_exponents
  have e5 : (Exponents.boxError : ℝ) = 1 / 500000 := by norm_num [Exponents.boxError]
  obtain ⟨C, k, hC, H⟩ := exists_scan_at_scale hS finalSharpScannerExponents (P := 1)
    (e := (Exponents.boxError : ℝ)) (ω := 1 / 20000) (ζ := 1 / 2000) (x := 18 / 100)
    (W := sharpWeight) b hg hB₀ (PowLog.self _)
    (fun n hn ↦ Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)) (by norm_num)
    (by rw [e1, e3]; norm_num) (by rw [e2, e5]; norm_num) (by rw [e3, e4, e5]; norm_num)
    (by rw [e1, e3, e4]; norm_num) (by rw [e1, e2]; norm_num) (by rw [e1, e2]; norm_num)
    (by rw [e1, e2, e4]; norm_num) (by norm_num)
  have hall (c : ℝ) (hc : 0 ≤ c) := eventually_atTop.1 ((H c hc).and
    ((eventually_sharpWeight_small hC k hg).and
      ((eventually_sharpInformationBound_le C g c B₀ k b hc).and
        ((eventually_final_scales (B₀ := B₀) b).and
          (PowLog.eventually_le_rpow 2 (by norm_num : (0 : ℝ) < 1 / 4000))))))
  choose! N hN using hall
  refine ⟨N, fun c hc n hn Λ q Ψ A T hΨ hin d ↦ ?_⟩
  obtain ⟨hscan, hsmall, herr, ⟨hrD, hD1, hDm, hK, hn1⟩, h2n⟩ := hN c hc n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hw : width n = finalSharpScannerExponents.L n := by
    rw [width, ScannerExponents.L, e1]
    norm_num [Exponents.amplificationEpsilon]
  rw [hw] at hin d
  obtain ⟨hz, hz1, hT, ord, δ, tree, hδ0, hδ, -, hsharp⟩ := hscan Λ q Ψ A T _ le_rfl hΨ hin d
  obtain ⟨-, -, hlogz, hlogz', -⟩ := d.typical_bounds hΨ
  let τ := (n : ℝ) ^ (-(1 / 4000) : ℝ)
  have hτ0 : 0 < τ := by positivity
  have hτ2 : τ ≤ 1 / 2 := by
    simp only [τ]
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    exact (inv_anti₀ two_pos h2n).trans_eq (one_div 2).symm
  have h1 := hsharp hsmall τ hτ0 hτ2
  have h2 := d.two_mutualInformation_le finalSharpScannerExponents hΨ hc hin hT hn1
    (by exact_mod_cast d.radius_le.trans hrD) hD1 hDm hK hz tree
    (W := sharpWeight n) (by unfold sharpWeight; positivity) hτ0 hδ0 (regroup h1)
  have h3 := herr (regionEntropy (X := fun v ↦ Fin (q v)) Ψ (target A T)) d.lam₀ δ
    (Real.log (typicalWeight (β := fun v ↦ Fin (q v)) Ψ (target A T) n))
    (regionEntropy_nonneg (X := fun v ↦ Fin (q v)) hΨ _) hin.entropy_target_le d.lam_nonneg
    d.lam_le hδ0 hδ hlogz hlogz'
  have h4 : 0 ≤ (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by positivity
  have h6 : collar A T n = target A (ambientDilation T (finalSharpScannerExponents.L n)) := by
    rw [collar, hw, target]
  rw [h6]
  have h5 := h2.trans h3
  linarith

end AreaLawInterface

end LGT
