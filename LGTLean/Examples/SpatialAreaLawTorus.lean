/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticTransition
import LGTLean.Examples.SpatialAreaLaw
import LGTLean.Gauge.Lattices.TorusRectangleArea

/-!
# Free static charges and an area law of the spatial Wilson loops for `SU(N)`, on the torus

The pure `SU(N)` theory, `N ≥ 2`, `H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, on the torus
`(ℤ/L)^d`, without a cutoff of the links.

* **The area law** (`LGT.YangMills.exists_spatial_areaLaw`). For `0 < q ≤ 1` there is `ε₀ > 0` such
  that for `|β| / T ≤ ε₀`, **every** `a / T > 0`, `β` of either sign, every `L ≥ 2` and every
  rectangle with the sides `R, S ≤ L`, `2 R S ≤ L²`,

  `|⟨W_{R × S}⟩_T| ≤ N 4^{R + S} q^{R S}`

  in the Gibbs state on the gauge-invariant states.
* **Together with deconfinement** (`LGT.YangMills.exists_deconfinement_and_areaLaw`). For `d ≥ 2`,
  `a / T ≤ s₀` and `0 ≤ -β / T ≤ s₀`, for `L ≥ L₀(a / T)`, `4 ∣ L`, the partition function with a
  static quark and a static antiquark is at least `N² (1 - ε)` times the one without, at every
  distance, and the area law holds for the same system.

So for `SU(N)` an area law of the spatial Wilson loops does not imply confinement of static charges
at positive temperature. For finite groups see `LGTLean/Examples/ThermalWilsonLoopsTorus.lean`.

That spatial Wilson loops can have an area law in the deconfined phase of a lattice gauge theory at
high temperature is known: C. Borgs, Nucl. Phys. B 261, 455 (1985), by the excerpt of its abstract
that was seen; for continuous time and discrete groups see the abstract of C. Borgs, Commun. Math.
Phys. 116, 309 (1988). Neither paper was read, and the proof here is not taken from them.

**Scope.** `|β| / T` is small. The lattice spacing is fixed, and there is no statement on the
continuum limit.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.QuantumDouble
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

variable {n : Type*} [Fintype n] [LinearOrder n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
    o c₀) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

include hT in
/-- **The area law of the spatial Wilson loops for `SU(N)`**, `N ≥ 2`, on `(ℤ/L)^d`. For every
`0 < q ≤ 1` there is `ε₀ > 0` such that for `H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, at
every temperature `τ > 0` with `|β| ≤ ε₀ τ`, for every `L ≥ 2` and every rectangle with the sides
`R, S ≤ L`, `2 R S ≤ L²`,

`|Σ_i e^{-ω_i/τ} ⟨φ_i, W φ_i⟩| ≤ N 2^{2 (R + S)} q^{R S} Σ_i e^{-ω_i/τ}`,

with an orthonormal basis `φ_i` of the gauge-invariant states, of eigenvectors of `H` with the
eigenvalues `ω_i`. Both sums converge. The ratio `a/τ` and the sign of `β` are arbitrary. -/
theorem exists_spatial_areaLaw [Nontrivial n] (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {a β τ : ℝ}, 0 < a → 0 < τ → |β| ≤ ε₀ * τ → ∀ (L : ℕ) [NeZero L], 1 < L →
      ∀ {I : Type*} {φ : I → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {ω : I → ℝ},
        IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
          (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
            (fun _ ↦ (β : ℂ)) φ ω →
        ∀ (x : Fin d → ZMod L) {i j : Fin d}, i ≠ j → ∀ {R S : ℕ}, R ≤ L → S ≤ L →
          2 * (R * S) ≤ L ^ 2 →
          (Summable fun k ↦ Real.exp (-(τ⁻¹ * ω k))) ∧
          (Summable fun k ↦ (Real.exp (-(τ⁻¹ * ω k)) : ℂ) *
            ⟪φ k, loopObservable hb (torusRectangle x i j R S) (φ k)⟫_ℂ) ∧
          ‖∑' k, (Real.exp (-(τ⁻¹ * ω k)) : ℂ) *
              ⟪φ k, loopObservable hb (torusRectangle x i j R S) (φ k)⟫_ℂ‖ ≤
            Fintype.card n * 2 ^ (2 * (R + S)) * q ^ (R * S) *
              ∑' k, Real.exp (-(τ⁻¹ * ω k)) := by
  obtain ⟨z₀, -, ζ, hζ1, -, hz₀⟩ := exists_mem_center_specialUnitaryGroup n
  -- the order of the central element
  have hpow : ζ ^ Fintype.card n = 1 := by
    have h1 : (specialUnitaryHom n z₀).det = 1 := (mem_specialUnitaryGroup_iff.1 z₀.2).2
    rwa [hz₀, det_smul, det_one, mul_one] at h1
  have hm0 : 0 < orderOf ζ :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Fintype.card_pos, hpow⟩)
  have hm1 : orderOf ζ ≠ 1 := fun h ↦ hζ1 (orderOf_eq_one_iff.1 h)
  obtain ⟨ε₀, hε₀, h⟩ := exists_norm_thermal_wilsonLoop_le hb hT Subtype.val_injective hm0.ne'
    (IsPrimitiveRoot.orderOf ζ) hz₀ (2 * (d - 1)) 4 hq0 hq1
  refine ⟨ε₀, hε₀, fun {a β τ} ha hτ hβ L _ hL {I φ ω} hφ x {i j} hij {R S} hR hS hRS ↦ ?_⟩
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨h1, h2, h3⟩ := h (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d)
    (fun e ↦ card_filter_mem_links_hypercubicSquares_le e)
    (fun p ↦ (card_links_hypercubicSquares p).le) (fun _ ↦ ha) (inv_pos.2 hτ) (fun _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ hτ, mul_comm]
      exact hβ) hφ (torusRectangle x i j R S) (A := R * S)
    fun j' hj' ↦ le_card_of_boundary_torusRectangle (by omega) hij x hR hS hRS j' hj'
  refine ⟨h1, h2, h3.trans ?_⟩
  have h4 : (2 : ℝ) ^ (torusRectangle x i j R S).links.card ≤ 2 ^ (2 * (R + S)) :=
    pow_le_pow_right₀ one_le_two (card_links_torusRectangle_le x i j R S)
  have h5 : 0 ≤ ∑' k, Real.exp (-(τ⁻¹ * ω k)) := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  gcongr

include hT hTh in
/-- **At high temperature the static quarks of `SU(N)` are free and the spatial Wilson loops have an
area law.** Let `N ≥ 2`, `d ≥ 2`, `ε > 0` and `0 < q ≤ 1`. There is `s₀ > 0` such that for every
`0 < s ≤ s₀` there is `L₀` with the following property. Let
`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `β ≤ 0`, on `(ℤ/L)^d`, `L ≥ L₀`, `4 ∣ L`, without a cutoff
of the links, at the temperature `τ > 0` with `a/τ = s` and `|β|/τ ≤ s₀`. Let `ω₀_i` be the energies
in an orthonormal basis `φ₀_i` of the gauge-invariant states, and `Z = Σ_i e^{-ω₀_i/τ}`. Then

* `Σ_j e^{-ω_j/τ} ≥ N² (1 - ε) Z` and `Z > 0`, for the energies `ω_j` of the gauge-invariant states
  with a static quark at `x` and a static antiquark at `y`, for ALL `x ≠ y`;
* `|Σ_i e^{-ω₀_i/τ} ⟨φ₀_i, W φ₀_i⟩| ≤ N 2^{2 (R + S)} q^{R S} Z` for the Wilson loop of every
  rectangle with the sides `R, S ≤ L`, `2 R S ≤ L²`. -/
theorem exists_deconfinement_and_areaLaw [Nontrivial n] (hc : 0 ≤ c₀) {d : ℕ} (hd : 2 ≤ d)
    {ε q : ℝ} (hε : 0 < ε) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {a β τ : ℝ}, 0 < τ → τ⁻¹ * a = s → β ≤ 0 → τ⁻¹ * |β| ≤ s₀ →
      ∀ {J₀ : Type*} {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {ω₀ : J₀ → ℝ},
        IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
          (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
            (fun _ ↦ (β : ℂ)) φ₀ ω₀ →
        (∀ {J : Type*} {x y : Fin d → ZMod L}
          {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {ω : J → ℝ}, x ≠ y →
          IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
            (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev (hypercubicSquares L d)
              (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ ω →
          (Summable fun j ↦ Real.exp (-(τ⁻¹ * ω j))) ∧ 0 < ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
            (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ≤
              ∑' j, Real.exp (-(τ⁻¹ * ω j))) ∧
        ∀ (x : Fin d → ZMod L) {i j : Fin d}, i ≠ j → ∀ {R S : ℕ}, R ≤ L → S ≤ L →
          2 * (R * S) ≤ L ^ 2 →
          (Summable fun k ↦ Real.exp (-(τ⁻¹ * ω₀ k))) ∧
          (Summable fun k ↦ (Real.exp (-(τ⁻¹ * ω₀ k)) : ℂ) *
            ⟪φ₀ k, loopObservable hb (torusRectangle x i j R S) (φ₀ k)⟫_ℂ) ∧
          ‖∑' k, (Real.exp (-(τ⁻¹ * ω₀ k)) : ℂ) *
              ⟪φ₀ k, loopObservable hb (torusRectangle x i j R S) (φ₀ k)⟫_ℂ‖ ≤
            Fintype.card n * 2 ^ (2 * (R + S)) * q ^ (R * S) *
              ∑' k, Real.exp (-(τ⁻¹ * ω₀ k)) := by
  obtain ⟨s₁, hs₁, hdec⟩ := exists_magnetic_deconfinement hb hc hT hTh hd hε 1
  obtain ⟨ε₀, hε₀, harea⟩ := exists_spatial_areaLaw hb hT d hq0 hq1
  refine ⟨min s₁ (min 1 ε₀), by positivity, fun s hs0 hs ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := hdec s hs0 (hs.trans (min_le_left _ _))
  refine ⟨max L₀ 2, fun L _ hL h4 {a β τ} hτ hsa hβ hβs {J₀ φ₀ ω₀} hφ₀ ↦ ⟨?_, ?_⟩⟩
  · intro J x y φ ω hxy hφ
    have hτ' : 0 < τ⁻¹ := inv_pos.2 hτ
    have ha : 0 < a := pos_of_mul_pos_right (hsa ▸ hs0) hτ'.le
    obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
      (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) hτ'
    obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
    obtain ⟨h1, h2⟩ := hL₀ L ((le_max_left _ _).trans hL) h4 hth ha hβ hτ' hsa
      (hβs.trans ((min_le_right _ _).trans (min_le_left _ _))) x y
    have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
    have := hφ.nonempty_quarkPair hb hxy l
    have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
    have h5 := (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2
    rw [h3.tsum_eq, h5.tsum_eq]
    exact ⟨h5.summable, h1, h2⟩
  · have ha : 0 < a := pos_of_mul_pos_right (hsa ▸ hs0) (inv_pos.2 hτ).le
    exact harea ha hτ (by
      have h1 := hβs.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [inv_mul_le_iff₀ hτ, mul_comm] at h1) L ((le_max_right _ _).trans hL) hφ₀

end YangMills

end LGT

end
