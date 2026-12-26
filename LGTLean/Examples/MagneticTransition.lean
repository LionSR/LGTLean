/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticDeconfinementTrace
import LGTLean.Examples.MagneticStringTension
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.ThermalDisorderTorus

/-!
# Confinement and deconfinement of the Kogut–Susskind Hamiltonian of `SU(N)`, for the same couplings

The pure `SU(N)` theory, `N ≥ 2`, on the torus `(ℤ/L)^d`, `d ≥ 2`, without a cutoff of the links,
with the electric and the magnetic term,

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`, `|β| ≤ x₀ a`.

Let `ω'_i` be the energies of the gauge-invariant states and `ω_j` those with a static quark at `x`
and a static antiquark at `y ≠ x`, and `F(x, y) = -T log (Σ_j e^{-ω_j / T} / Σ_i e^{-ω'_i / T})`.
With positive constants that depend on `N` and `d` (`LGT.YangMills.exists_magnetic_transition`,
`LGT.YangMills.exists_magnetic_string_tension`):

* for **every** `0 < T ≤ a/y₀` and every `L ≥ 2`, `F(x, y) ≥ a (σ |x-y| - c)`: **linear
  confinement**, with a string tension `σ a > 0` that depends neither on the temperature nor on `L`;
* for the lowest energies, `E_{xy} - E₀ ≥ a (σ |x-y| - c)`;
* for `T ≥ a/s₀` and all `L ≥ L₀(T)`, `4 ∣ L`, `F(x, y) ≤ -T log (N²/2)` at every distance: **no
  confinement**.

`s₀ < y₀`, so the second temperatures are higher. The first two statements hold for both signs of
`β`. The theorems state inequalities between the sums; they hold for all families of eigenvectors,
which exist (`LGT.YangMills.IsLinkBasis.exists_isInvariantEigenbasis`).

*Proof.* `LGTLean/Examples/MagneticStringTension.lean` and
`LGTLean/Examples/MagneticDeconfinement.lean`.

**Scope.** The magnetic term is small compared with the electric term. The theorem is about two
ranges of temperature: nothing is proved between them, on the number of transitions or their order.
The lattice spacing is fixed, and there is no statement on the continuum limit, in which
`|β|/a → ∞`.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.QuantumDouble
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

/-- At most `12 d²` plaquettes of the torus have a given vertex. -/
theorem card_filter_plaquettes_torus_le {L d : ℕ} [NeZero L] [Fact (1 < L)] (v : Fin d → ZMod L) :
    (Finset.univ.filter fun p ↦ v ∈ (hypercubicSquares L d p).2.links.biUnion fun e ↦
      {(hypercubicTorus L d).src e, (hypercubicTorus L d).dst e}).card ≤ 12 * d ^ 2 := by
  classical
  refine le_trans ?_ (card_filter_fermionSites_torus_le (L := L) (D := d) v)
  refine Finset.card_le_card_of_injOn (fun p ↦ .inl p) (fun p hp ↦ ?_)
    fun _ _ _ _ h ↦ Sum.inl_injective h
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  rw [biUnion_fermionSites_inl]
  exact (Finset.mem_filter.1 hp).2

variable {n : Type*} [Fintype n] [LinearOrder n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
    o c₀) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

include hT in
/-- **Linear confinement at every low temperature for `SU(N)` with the magnetic term**, in time
slices: `|Z_{xy}| ≤ (C e^{-|x-y|})^{m+1} Z` for `(m + 1) β₁ ≤ β₀`, if `β₁ a ≥ y₀` and
`β₁ |β| ≤ ε₀`. -/
theorem exists_magnetic_confinement [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ C ε₀ y₀ : ℝ, 1 ≤ C ∧ 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 1 < L →
      ∀ {η : Type*} {a β β₀ : ℝ} {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ}
        {z : ℝ}, IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
          (fun _ ↦ (β : ℂ)) β₀ ψ lam p z →
        ∀ (β₁ : ℝ) (m : ℕ), 0 < β₁ → (m + 1) * β₁ ≤ β₀ → y₀ ≤ β₁ * a → β₁ * |β| ≤ ε₀ →
          0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
            ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          ∀ x y : Fin d → ZMod L, ‖staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y‖ ≤
            (C * Real.exp (-(latticeDist y x : ℝ))) ^ (m + 1) *
              (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
                ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re := by
  obtain ⟨z₀, -, ω, hω, -, hz₀⟩ := exists_mem_center_specialUnitaryGroup n
  obtain ⟨C, ε₀, y₀, hC, hε₀, hy₀, h⟩ := exists_norm_staticPartition_pow_le hb hT
    Subtype.val_injective hc ⟨z₀, ω, hω, hz₀⟩ (12 * d ^ 2 + 2 * d)
  refine ⟨C, ε₀, y₀, hC, hε₀, hy₀, fun L _ hL η a β β₀ ψ lam p z hth β₁ m hβ₁ hm ha hβ ↦ ?_⟩
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨h1, h2⟩ := h (fun v ↦ by
      refine le_trans ?_ (Nat.le_add_left (2 * d) (12 * d ^ 2))
      convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    (fun v ↦ (card_filter_plaquettes_torus_le v).trans (Nat.le_add_right _ _))
    (fun p ↦ Finset.card_pos.1 (by rw [card_links_hypercubicSquares]; norm_num))
    (fun p ↦ (MatterSites.hypercubicSquares_nodup p).2.le) hth β₁ m hβ₁ hm (fun _ ↦ ha)
    fun _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ
  exact ⟨h1, fun x y ↦ h2 x y (latticeDist y) (latticeDist_self y) (latticeDist_link y)⟩

include hb hT in
/-- **Linear confinement at every low temperature, for the energies.** For `|β| ≤ x₀ a`, every
`τ > 0` and `m` with `(m + 1) y₀ τ ≤ a`, and every `L ≥ 2`: `Z_{xy} ≤ (C e^{-|x-y|})^{m+1} Z`, where
`Z = Σ_i e^{-ω₀_i/τ}` is the sum over the gauge-invariant states and `Z_{xy} = Σ_j e^{-ω_j/τ}` that
over the states with a static quark at `x` and a static antiquark at `y ≠ x`. The sign of `β` is
arbitrary. -/
theorem exists_magnetic_confinement_energies [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ C x₀ y₀ : ℝ, 1 ≤ C ∧ 0 < x₀ ∧ 0 < y₀ ∧ ∀ {a β : ℝ}, 0 < a → |β| ≤ x₀ * a →
      ∀ (τ : ℝ) (m : ℕ), 0 < τ → (m + 1) * (y₀ * τ) ≤ a → ∀ (L : ℕ) [NeZero L], 1 < L →
        ∀ {J₀ J : Type*} {x y : Fin d → ZMod L}
          {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {ω₀ : J₀ → ℝ} {ω : J → ℝ}, x ≠ y →
          IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
            (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
              (fun _ ↦ (β : ℂ)) φ₀ ω₀ →
          IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
            (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev (hypercubicSquares L d)
              (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ ω →
          (Summable fun i ↦ Real.exp (-(τ⁻¹ * ω₀ i))) ∧
            (Summable fun j ↦ Real.exp (-(τ⁻¹ * ω j))) ∧
            0 < ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧ 0 < ∑' j, Real.exp (-(τ⁻¹ * ω j)) ∧
            ∑' j, Real.exp (-(τ⁻¹ * ω j)) ≤ (C * Real.exp (-(latticeDist y x : ℝ))) ^ (m + 1) *
              ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) := by
  obtain ⟨C, ε₀, y₀, hC, hε₀, hy₀, hconf⟩ := exists_magnetic_confinement hb hT hc d
  refine ⟨C, ε₀ / y₀, y₀, hC, by positivity, hy₀, fun {a β} ha hβa τ m hτ0 hτ L _ hL J₀ J x y φ₀ φ
    ω₀ ω hxy hφ₀ hφ ↦ ?_⟩
  have hτ' : 0 < τ⁻¹ := inv_pos.2 hτ0
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
    (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) hτ'
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  obtain ⟨h1, h2⟩ := hconf L hL hth (y₀ / a) m (by positivity) (by
      rw [← mul_div_assoc, div_le_iff₀ ha, le_inv_mul_iff₀ hτ0]
      linarith) (div_mul_cancel₀ _ ha.ne').ge (by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      rw [div_mul_eq_mul_div, le_div_iff₀ hy₀] at hβa
      linarith)
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
  have := hφ.nonempty_quarkPair hb hxy l
  have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
  have h5 := pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)
  rw [h3.tsum_eq, h5.2.2.tsum_eq]
  exact ⟨h3.summable, h5.2.2.summable, h1, h5.1, (Complex.re_le_norm _).trans (h2 x y)⟩

include hb hT in
/-- **A string tension that does not depend on the temperature.** Let `N ≥ 2`. There are positive
`σ`, `x₀`, `y₀` and `c ≥ 0`, which depend on `N` and `d`, such that for

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `|β| ≤ x₀ a`,

on the torus `(ℤ/L)^d` for every `L ≥ 2`, without a cutoff of the links, and `x ≠ y`:

1. `F(x, y) = -τ log (Σ_j e^{-ω_j/τ} / Σ_i e^{-ω₀_i/τ}) ≥ a (σ |x-y| - c)` for all `0 < τ ≤ a/y₀`;
2. `E_{xy} - E₀ ≥ a (σ |x-y| - c)` for the lowest energies with and without the charges. -/
theorem exists_magnetic_string_tension [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ σ c x₀ y₀ : ℝ, 0 < σ ∧ 0 ≤ c ∧ 0 < x₀ ∧ 0 < y₀ ∧ ∀ {a β : ℝ}, 0 < a → |β| ≤ x₀ * a →
      ∀ (L : ℕ) [NeZero L], 1 < L →
        ∀ {J₀ J : Type*} {x y : Fin d → ZMod L}
          {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {ω₀ : J₀ → ℝ} {ω : J → ℝ}, x ≠ y →
          IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
            (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
              (fun _ ↦ (β : ℂ)) φ₀ ω₀ →
          IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
            (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev (hypercubicSquares L d)
              (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ ω →
          (∀ τ, 0 < τ → τ ≤ a / y₀ → a * (σ * latticeDist y x - c) ≤
            -τ * Real.log ((∑' j, Real.exp (-(τ⁻¹ * ω j))) / ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)))) ∧
          ∀ E₀ E : ℝ, IsLeast (Set.range ω₀) E₀ → IsLeast (Set.range ω) E →
            a * (σ * latticeDist y x - c) ≤ E - E₀ := by
  obtain ⟨C, x₀, y₀, hC, hx₀, hy₀, hconf⟩ := exists_magnetic_confinement_energies hb hT hc d
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  refine ⟨1 / (2 * y₀), Real.log C / y₀, x₀, y₀, by positivity, by positivity, hx₀, hy₀,
    fun {a β} ha hβa L _ hL J₀ J x y φ₀ φ ω₀ ω hxy hφ₀ hφ ↦ ?_⟩
  set ℓ : ℝ := (latticeDist y x : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have key : ∀ τ, 0 < τ → τ ≤ a / y₀ → a * (1 / (2 * y₀) * ℓ - Real.log C / y₀) ≤
      -τ * Real.log ((∑' j, Real.exp (-(τ⁻¹ * ω j))) / ∑' i, Real.exp (-(τ⁻¹ * ω₀ i))) := by
    intro τ hτ0 hτ
    -- the number of time slices
    set r : ℝ := a / (y₀ * τ) with hr
    have hr1 : 1 ≤ r := by
      rw [hr, one_le_div (by positivity)]
      rw [le_div_iff₀ hy₀] at hτ
      linarith
    obtain ⟨m, hm⟩ : ∃ m, ⌊r⌋₊ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 hr1).ne'
    have h1 : ((m : ℝ) + 1) ≤ r := by
      have h2 := Nat.floor_le (zero_le_one.trans hr1)
      rw [hm] at h2
      exact_mod_cast h2
    have h2 : r ≤ 2 * ((m : ℝ) + 1) := by
      have h3 := Nat.lt_floor_add_one r
      rw [hm] at h3
      push_cast at h3
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hrτ : r * τ = a / y₀ := by
      rw [hr]
      field_simp
    obtain ⟨-, -, hZ, hZxy, hle⟩ := hconf ha hβa τ m hτ0 (by
      rw [hr, le_div_iff₀ (by positivity)] at h1
      exact h1) L hL hxy hφ₀ hφ
    have h4 : Real.log ((∑' j, Real.exp (-(τ⁻¹ * ω j))) / ∑' i, Real.exp (-(τ⁻¹ * ω₀ i))) ≤
        (m + 1) * (Real.log C - ℓ) := by
      have hC0 : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
      have h5 := Real.log_le_log (div_pos hZxy hZ) ((div_le_iff₀ hZ).2 hle)
      rw [Real.log_pow, Real.log_mul hC0 (Real.exp_pos _).ne', Real.log_exp] at h5
      push_cast at h5
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hτ0.le
    have h6 : a / y₀ ≤ 2 * (τ * (m + 1)) := by
      rw [← hrτ]
      nlinarith
    have h7 : τ * (m + 1) ≤ a / y₀ := by
      rw [← hrτ]
      nlinarith
    have h8 : a * (1 / (2 * y₀) * ℓ - Real.log C / y₀) =
        a / y₀ / 2 * ℓ - a / y₀ * Real.log C := by
      field_simp
    rw [h8]
    nlinarith [mul_le_mul_of_nonneg_right h6 hℓ0, mul_le_mul_of_nonneg_right h7 hlogC]
  refine ⟨key, fun E₀ E hE₀ hE ↦ ?_⟩
  -- the limit of low temperatures
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
    (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) one_pos
  refine ge_of_tendsto (hth.tendsto_staticFreeEnergy hT hc (fun _ ↦ ha) hxy l hφ₀ hφ hE₀ hE) ?_
  filter_upwards [Filter.eventually_ge_atTop (y₀ / a)] with β₁ hβ₁
  have hβ0 : 0 < β₁ := lt_of_lt_of_le (by positivity) hβ₁
  obtain ⟨p', z', h'⟩ := hth.exists_of_pos hT hc (fun _ ↦ ha) hβ0
  have h1 := key β₁⁻¹ (inv_pos.2 hβ0) (by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hβ₁)
  rw [inv_inv] at h1
  rw [h'.staticFreeEnergy_eq hxy l hφ₀ hφ]
  simpa only [one_div] using h1

include hb hT hTh in
/-- **Confinement and deconfinement for the Kogut–Susskind Hamiltonian of `SU(N)` with its magnetic
term.** Let `N ≥ 2` and `d ≥ 2`. There are positive constants with `s₀ < y₀`, which depend on `N`
and `d`, such that the following holds for

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`, `|β| ≤ x₀ a`,

on the torus `(ℤ/L)^d`, without a cutoff of the links. Let `ω₀ i` be the energies in an orthonormal
basis of the gauge-invariant states, `ω j` those with a static quark at `x` and a static antiquark
at `y ≠ x`, `Z = Σ_i e^{-ω₀_i/τ} > 0` and `Z_{xy} = Σ_j e^{-ω_j/τ}`.

1. For all `0 < τ ≤ a/y₀` and every `L ≥ 2`: `Z_{xy} ≤ C e^{-|x-y|} Z` for all `x ≠ y`, and more
   precisely `Z_{xy} ≤ (C e^{-|x-y|})^{m+1} Z` if `(m + 1) y₀ τ ≤ a`.
2. For `τ ≥ a/s₀` and all `L ≥ L₀(τ)` with `4 ∣ L`: `Z_{xy} ≥ (N²/2) Z` for all `x ≠ y`. -/
theorem exists_magnetic_transition [Nontrivial n] (hc : 0 < c₀) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C x₀ y₀ s₀ : ℝ, 1 ≤ C ∧ 0 < x₀ ∧ 0 < s₀ ∧ s₀ < y₀ ∧
      ∀ {a β : ℝ}, 0 < a → β ≤ 0 → |β| ≤ x₀ * a →
      (∀ (τ : ℝ) (m : ℕ), 0 < τ → (m + 1) * (y₀ * τ) ≤ a → ∀ (L : ℕ) [NeZero L], 1 < L →
        ∀ {J₀ J : Type*} {x y : Fin d → ZMod L}
          {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {ω₀ : J₀ → ℝ} {ω : J → ℝ}, x ≠ y →
          IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
            (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
              (fun _ ↦ (β : ℂ)) φ₀ ω₀ →
          IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
            (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev (hypercubicSquares L d)
              (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ ω →
          (Summable fun i ↦ Real.exp (-(τ⁻¹ * ω₀ i))) ∧
            (Summable fun j ↦ Real.exp (-(τ⁻¹ * ω j))) ∧
            0 < ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
            ∑' j, Real.exp (-(τ⁻¹ * ω j)) ≤
              (C * Real.exp (-(latticeDist y x : ℝ))) ^ (m + 1) *
                ∑' i, Real.exp (-(τ⁻¹ * ω₀ i))) ∧
      ∀ τ, a / s₀ ≤ τ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
        ∀ {J₀ J : Type*} {x y : Fin d → ZMod L}
          {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
          {ω₀ : J₀ → ℝ} {ω : J → ℝ}, x ≠ y →
          IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
            (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
              (fun _ ↦ (β : ℂ)) φ₀ ω₀ →
          IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
            (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev (hypercubicSquares L d)
              (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ ω →
          (Summable fun i ↦ Real.exp (-(τ⁻¹ * ω₀ i))) ∧
            (Summable fun j ↦ Real.exp (-(τ⁻¹ * ω j))) ∧
            0 < ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
            (Fintype.card n : ℝ) ^ 2 / 2 * ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ≤
              ∑' j, Real.exp (-(τ⁻¹ * ω j)) := by
  obtain ⟨C, x₀, y₀, hC, hx₀0, hy₀, hconf⟩ := exists_magnetic_confinement_energies hb hT hc d
  obtain ⟨s₁, hs₁, hdec⟩ := exists_magnetic_deconfinement hb hc.le hT hTh hd
    (ε := 1 / 2) (by norm_num) 1
  set s₀ := min s₁ (min (y₀ / 2) x₀⁻¹) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hsy : s₀ ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsx : s₀ ≤ x₀⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, x₀, y₀, s₀, hC, hx₀0, hs₀0, by linarith, fun {a β} ha hβ hβa ↦ ⟨?_, ?_⟩⟩
  · intro τ m hτ0 hτ L _ hL J₀ J x y φ₀ φ ω₀ ω hxy hφ₀ hφ
    obtain ⟨h1, h2, h3, -, h4⟩ := hconf ha hβa τ m hτ0 hτ L hL hxy hφ₀ hφ
    exact ⟨h1, h2, h3, h4⟩
  · intro τ hτ
    have hτ0 : 0 < τ := (div_pos ha hs₀0).trans_le hτ
    have hτ' : 0 < τ⁻¹ := inv_pos.2 hτ0
    have hs : τ⁻¹ * a ≤ s₀ := by
      rw [div_le_iff₀ hs₀0] at hτ
      rw [inv_mul_le_iff₀ hτ0]
      exact hτ
    obtain ⟨L₀, hL₀⟩ := hdec (τ⁻¹ * a) (mul_pos hτ' ha) (hs.trans (min_le_left _ _))
    refine ⟨L₀, fun L _ hL h4 J₀ J x y φ₀ φ ω₀ ω hxy hφ₀ hφ ↦ ?_⟩
    obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
      (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) hτ'
    obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
    obtain ⟨h1, h2⟩ := hL₀ L hL h4 hth ha hβ hτ' rfl (by
      calc _ ≤ τ⁻¹ * (x₀ * a) := mul_le_mul_of_nonneg_left hβa hτ'.le
        _ = x₀ * (τ⁻¹ * a) := by ring
        _ ≤ x₀ * x₀⁻¹ := mul_le_mul_of_nonneg_left (hs.trans hsx) hx₀0.le
        _ = 1 := mul_inv_cancel₀ hx₀0.ne') x y
    have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
    have := hφ.nonempty_quarkPair hb hxy l
    have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
    have h5 := (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2
    rw [h3.tsum_eq, h5.tsum_eq]
    refine ⟨h3.summable, h5.summable, h1, le_trans (le_of_eq ?_) h2⟩
    ring

end YangMills

end LGT

end
