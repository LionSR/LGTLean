/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.PolynomialApproximation
import LGTLean.States.PlanarAreaLaw
import LGTLean.States.UniformCutoff

/-!
# The bounds on the ground state with one cutoff for all links

Let `Ω` be an invariant ground state, with a gap `Δ` on the functions that are invariant under a
local symmetry and with exponential tails (`LGT.LocalCutoff.IsPlanarGroundState`), of a planar
Hamiltonian (`LGT.LocalCutoff.IsPlanarHamiltonian`) whose terms are sums of at most `N` products, on
links in a finite connected region of extension less than `n`. A unit vector `Φ` on finitely many
states of the links whose entropies are within `n^{-200}` of those of `Ω` satisfies
`LGT.ProductTerms.StateBounds`: bounds of the site entropies, the area law, and the collar and
amplification bounds for the set of all sites. **The constants do not depend on `n`, on the region
or on the number of states** (`LGT.LocalCutoff.exists_stateBounds`). The ground state of the
Hamiltonian with one cutoff `⌈log n⌉` for all links is such a vector
(`LGT.LocalCutoff.exists_uniform_cutoff`).

*Proof.* The bounds hold for the normalized restriction of `Ω` to a large box, by the theorems for
planar Hamiltonians without a cutoff. The entropies of `Φ` differ from those of this vector by less
than one, which changes the constants only, and the bound `m^{-100}` of the amplification, at the
scales `m < n²` at which it is not empty, by at most `n^{-200} ≤ m^{-100}`.

**The gap is a hypothesis.** The statements mention no gauge theory.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.AreaLawInterface LGT.ProductTerms
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-- **The bounds of the ground state without a cutoff, for a vector with a cutoff.** For all bounds
`D`, `J`, `N`, `m` and every `Δ > 0` there are constants with the following property. Let `Ω` be an
invariant ground state, with a gap `Δ` on the functions that are invariant under a local symmetry
and with the tails `e^{-p M}`, `M ≥ m`, `p = D.tailPower`, of a planar Hamiltonian with the bounds
`D`, on links with positions in a finite connected region `Λ` of extension less than `n`, and let
every term be a sum of at most `N` products of contractions of the links with coefficients of at
most `J`. Let `Φ` be a unit vector on finite sets `s` of states of the links, within `1/2` of `Ω`,
such that the entropies and the mutual informations of the links of `Φ` and of the normalized
restriction of `Ω` to every box that contains `s` differ by at most `n^{-200}`. Then `Φ`, as a
vector on the sites of `Λ`, satisfies `LGT.ProductTerms.StateBounds` with these constants. **The gap
is a hypothesis.** -/
theorem exists_stateBounds (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (m : ℕ) : ∃ (σ C_A C₁ C₂ : ℝ) (D₀ N₁ N₂ : ℕ), 0 ≤ σ ∧ 0 ≤ C_A ∧ 1 ≤ D₀ ∧
      ∀ {𝔼 κ : Type*} {P : Type} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
        {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
        {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
        {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
        Nonempty 𝔼 → (planeDomainGraph Λ).Preconnected → (∀ p, (S p).Nonempty) →
        IsPlanarHamiltonian D pos T S f u o → (∀ p, HasSiteProducts (S p) (T p) J N) →
        IsPlanarGroundState D pos T f u 𝒰 Sg D.tailPower m Ω E₀ Δ →
        ∀ n : ℕ, extent Λ < n → ∀ (s : 𝔼 → Finset κ) (Φ : EuclideanSpace ℂ (Config fun e ↦ s e)),
          ‖Φ‖ = 1 → ‖Ω - boxIncl (boxConfig s) Φ‖ ≤ 1 / 2 →
          (∀ (B : Finset 𝔼) (s' : 𝔼 → Finset κ), (∀ e, s e ⊆ s' e) →
            |regionEntropy (boxState Ω s') B - regionEntropy Φ B| ≤ ((n : ℝ) ^ 200)⁻¹ ∧
            ∀ J : Finset 𝔼, Disjoint B J →
              |regionMutualInformation (boxState Ω s') B J - regionMutualInformation Φ B J| ≤
                ((n : ℝ) ^ 200)⁻¹) →
          StateBounds σ C_A D₀ 24 C₁ C₂ N₁ N₂ (groupVector pos Φ) := by
  classical
  obtain ⟨C₀, e₀, hC₀, h0, h1, HI⟩ := exists_configEntropy_le_rpow_of_groundState D J N hΔ m
  obtain ⟨CA, hCA, HA⟩ := exists_configEntropy_le_of_groundState D J N hΔ m
  obtain ⟨-, -, hℓ, hℓ1, -⟩ := Scan.BootstrapParameters.parameter_bounds h0 h1
  obtain ⟨M₁, H₁⟩ := exists_roughScanBound D hΔ m h0 h1
  obtain ⟨M₂, H₂⟩ := exists_sharpScanBound D hΔ m
  obtain ⟨M₃, H₃⟩ := exists_amplification D hΔ m 4
  have h4C : 0 ≤ 4 * C₀ := by positivity
  obtain ⟨Cb, hCb, hboot⟩ := exists_safeBoxBound h4C h4C h0 h1 hℓ hℓ1 (sub_pos.2 hℓ1)
    (sub_lt_self 1 hℓ) (by norm_num : (0 : ℝ) ≤ 77) M₁
  have hD₀ : 1 ≤ 2 * D.R + 11 := by omega
  refine ⟨4 * C₀ + 1, 4 * CA + 1, 3, 2, 2 * D.R + 11, max (M₂ (Cb * coverConstant)) 1, max M₃ 1,
    by positivity, by positivity, hD₀, ?_⟩
  intro 𝔼 κ P _ _ _ _ Λ pos T S f u o W _ 𝒰 Sg Ω E₀ hne hΛ hS h hprod hΩ n hn s Φ hΦ hd hclose
  have hΩ1 := hΩ.ground.norm_eq_one
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hle1 : ((n : ℝ) ^ 200)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hnR)
  -- the large box
  set s' : 𝔼 → Finset κ := fun e ↦ s e ∪ states f (sufficientHeight Λ) with hs'
  have hss' : ∀ e, s e ⊆ s' e := fun e ↦ Finset.subset_union_left
  have hsuff : ∀ e, states f (sufficientHeight Λ) ⊆ s' e := fun e ↦ Finset.subset_union_right
  have hcut : ‖cut (Set.range (boxConfig s'))ᶜ Ω‖ ≤ 1 / 2 :=
    ((norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_boxConfig_mono hss')) Ω).trans
      (norm_cut_compl_le_norm_sub Ω Φ)).trans hd
  set Ψ := groupVector pos (boxState Ω s') with hΨ
  have hunit : ‖Ψ‖ = 1 := (norm_groupVector _).trans (norm_boxState hΩ1 hcut)
  have hunit' : ‖groupVector pos Φ‖ = 1 := (norm_groupVector _).trans hΦ
  have hS' (A : Finset ↥Λ) : regionEntropy (groupVector pos Φ) A ≤
      regionEntropy Ψ A + ((n : ℝ) ^ 200)⁻¹ := by
    rw [regionEntropy_groupVector, hΨ, regionEntropy_groupVector]
    linarith [(abs_le.1 (hclose (sitesOver pos A) s' hss').1).1]
  have hI' {A B : Finset ↥Λ} (hAB : Disjoint A B) :
      |regionMutualInformation Ψ A B - regionMutualInformation (groupVector pos Φ) A B| ≤
        ((n : ℝ) ^ 200)⁻¹ := by
    rw [hΨ, regionMutualInformation_groupVector, regionMutualInformation_groupVector]
    exact (hclose (sitesOver pos A) s' hss').2 _ (sitesOver_disjoint hAB)
  -- the bounds for the restriction of `Ω`
  have hbox (A : Finset ↥Λ) : SafeBoxBound Ψ A (2 * D.R + 11) e₀ (4 * C₀) := fun Q hQ ↦ by
    rw [hΨ, regionEntropy_groupVector, mul_assoc]
    exact regionEntropy_boxState_le hΩ1 hcut (by positivity) (HI h hΩ hprod A Q hQ)
  have hsite (x : ↥Λ) : regionEntropy Ψ {x} ≤ 4 * C₀ := by
    let Q : IntRect := ⟨x.val.1, x.val.1, x.val.2, x.val.2, le_rfl, le_rfl⟩
    have hx : rectRegion Finset.univ Q = {x} := by
      ext v
      simp only [mem_rectRegion, Finset.mem_univ, true_and, IntRect.mem_toFinset,
        Finset.mem_singleton, Q]
      constructor
      · rintro h
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · rintro rfl
        omega
    have h2 := hbox Finset.univ Q fun e he ↦ by simp [edgeBoundary] at he
    have h3 : (Q.size : ℝ) = 1 := by simp [Q, IntRect.size]
    rwa [hx, h3, Real.one_rpow, mul_one] at h2
  have hcol : CollarBound Ψ Finset.univ ((2 * D.R + 11 : ℕ) : ℝ) 24 2 (M₂ (Cb * coverConstant)) :=
    collarBound_of_sharpScanBound hunit hD₀ le_rfl hCb
      (hboot Λ _ Ψ hunit hsite _ _ hD₀ (hbox _)
        (H₁ hne hΛ hS h hΩ s' hsuff hcut _))
      (H₂ hne hΛ hS h hΩ s' hsuff hcut _)
  have hamp : Amplification Ψ Finset.univ 4 1 M₃ :=
    H₃ hne hΛ hS h hΩ s' hsuff hcut _
  -- the powers of the scale
  have hpow1 {m : ℕ} (hm : 1 ≤ m) :
      (1 : ℝ) ≤ (m : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hm) (by norm_num [Exponents.amplificationEpsilon])
  have hdisj (T' : Finset (ℤ × ℤ)) (m : ℕ) :
      Disjoint (target (Finset.univ : Finset ↥Λ) T') (collar Finset.univ T' m)ᶜ := by
    refine Finset.disjoint_left.2 fun x hx hxc ↦ Finset.mem_compl.1 hxc ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h2, mem_ambientDilation_iff.2
      ⟨x.val, h3, by omega, by omega, by omega, by omega⟩⟩
  refine ⟨fun x ↦ ?_, fun A ↦ ?_, ?_, ?_⟩
  · linarith [hS' {x}, hsite x]
  · rcases Nat.eq_zero_or_pos (edgeBoundary (planeDomainGraph Λ) A).card with hb | hb
    · rw [hb, Nat.cast_zero, mul_zero]
      rcases eq_empty_or_eq_univ_of_edgeBoundary hΛ (Finset.card_eq_zero.1 hb) with rfl | rfl
      · exact (regionEntropy_empty _ _ hunit').le
      · exact (regionEntropy_univ _ _ hunit').le
    · have hbR : (1 : ℝ) ≤ (edgeBoundary (planeDomainGraph Λ) A).card := by exact_mod_cast hb
      have h2 : regionEntropy Ψ A ≤ 4 * (CA * (edgeBoundary (planeDomainGraph Λ) A).card) := by
        rw [hΨ, regionEntropy_groupVector]
        exact regionEntropy_boxState_le hΩ1 hcut (by positivity) (HA hΛ h hprod hΩ A)
      linarith only [hS' A, hle1, h2, hbR]
  · intro m s₀ hm T' hsep hw hTne hclear
    have hm1 := hpow1 ((le_max_right _ _).trans hm)
    have h2 := hcol m s₀ ((le_max_left _ _).trans hm) T' hsep hw hTne hclear
    have h3 := (abs_le.1 (hI' (hdisj T'.points m))).1
    linarith
  · intro m hm T' hdiam hTne hclear hcard h2 h3 h4 hinfo
    have hm0 : 1 ≤ m := (le_max_right _ _).trans hm
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hm1 := hpow1 hm0
    rcases le_or_gt ((extent Λ + 1) ^ 2) m with hbig | hsmall
    · -- nothing is far from the collar
      refine ⟨0, by rw [Nat.cast_zero]; positivity, fun Y _ B hB ↦ ?_⟩
      have huniv := collar_eq_univ_of_le hΛ hbig hTne hclear
      rw [huniv] at hB
      have hB0 : B = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
        exact Finset.disjoint_left.1 hB hx (subset_graphNeighborhood (Finset.mem_univ x))
      subst hB0
      have h5 : regionMutualInformation (groupVector pos Φ) Y ∅ = 0 := by
        rw [regionMutualInformation, Finset.union_empty, regionEntropy_empty _ _ hunit']
        ring
      rw [h5]
      positivity
    · obtain ⟨r, hr, hout⟩ := hamp m ((le_max_left _ _).trans hm) T' hdiam hTne hclear hcard h2 h3
        h4 (by linarith [(abs_le.1 (hI' (hdisj T' m))).2])
      refine ⟨r, hr.trans (mul_le_mul_of_nonneg_right one_le_two (by positivity)),
        fun Y hY B hB ↦ ?_⟩
      have h5 := hout Y hY B hB
      have hYB : Disjoint Y B := by
        refine Finset.disjoint_left.2 fun x hx hxB ↦ ?_
        have h6 : x ∈ collar (Finset.univ : Finset ↥Λ) T' m := by
          by_contra h7
          exact Finset.disjoint_left.1 (hdisj T' m) (hY hx) (Finset.mem_compl.2 h7)
        exact Finset.disjoint_left.1 hB hxB (subset_graphNeighborhood h6)
      have h6 := (abs_le.1 (hI' hYB)).1
      have h7 : ((n : ℝ) ^ 200)⁻¹ ≤ ((m : ℝ) ^ 100)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have h8 : m ≤ n ^ 2 := hsmall.le.trans (Nat.pow_le_pow_left hn 2)
        calc (m : ℝ) ^ 100 ≤ ((n : ℝ) ^ 2) ^ 100 := by gcongr; exact_mod_cast h8
          _ = _ := by rw [← pow_mul]
      linarith

end LocalCutoff

end LGT

end
