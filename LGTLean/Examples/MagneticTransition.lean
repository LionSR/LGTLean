/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MagneticConfinement
import LGTLean.Examples.MagneticDeconfinementTrace
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.ThermalDisorderTorus

/-!
# Confinement and deconfinement of the Kogut–Susskind Hamiltonian of `SU(N)`, for the same couplings

The pure `SU(N)` theory, `N ≥ 2`, on the torus `(ℤ/L)^d`, `d ≥ 2`, without a cutoff of the links,
with the electric and the magnetic term,

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`, `|β| ≤ x₀ a`.

Let `ω'_i` be the energies of the gauge-invariant states and `ω_j` those with a static quark at `x`
and a static antiquark at `y ≠ x`, and `F(x, y) = -T log (Σ_j e^{-ω_j / T} / Σ_i e^{-ω'_i / T})`.
With positive constants that depend on `N` and `d` (`LGT.YangMills.exists_magnetic_transition`):

* for `|β|/ε₀ ≤ T ≤ a/y₀` and every `L ≥ 2`, `F(x, y) ≥ T |x-y| - T log C`: **linear confinement**;
* for `T ≥ a/s₀` and all `L ≥ L₀(T)`, `4 ∣ L`, `F(x, y) ≤ -T log (N²/2)` at every distance: **no
  confinement**.

`s₀ < y₀`, so the second temperatures are higher, and `x₀ y₀ < ε₀`, so the window of the first is
not empty. The theorem states the inequalities between the sums; they hold for all families of
eigenvectors, which exist (`LGT.YangMills.IsLinkBasis.exists_isInvariantEigenbasis`).

*Proof.* `LGTLean/Examples/MagneticConfinement.lean` and
`LGTLean/Examples/MagneticDeconfinement.lean`.

**Scope.** The magnetic term is small compared with the electric term. The theorem is about two
ranges of temperature: nothing is proved between them, on the number of transitions or their order,
nor below the window for `β ≠ 0`. The lattice spacing is fixed, and there is no statement on the
continuum limit, in which `|β|/a → ∞`.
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
/-- **Linear confinement in a window of temperatures for `SU(N)` with the magnetic term.** -/
theorem exists_magnetic_confinement [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ C ε₀ y₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 1 < L →
      ∀ {η : Type*} {a β β₀ : ℝ} {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ}
        {z : ℝ}, IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
          (fun _ ↦ (β : ℂ)) β₀ ψ lam p z →
        0 < β₀ → y₀ ≤ β₀ * a → β₀ * |β| ≤ ε₀ →
          0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
            ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          ∀ x y : Fin d → ZMod L, ‖staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y‖ ≤
            C * Real.exp (-(latticeDist y x : ℝ)) *
              (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
                ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re := by
  obtain ⟨z₀, -, ω, hω, -, hz₀⟩ := exists_mem_center_specialUnitaryGroup n
  obtain ⟨C, ε₀, y₀, hC, hε₀, hy₀, h⟩ := exists_norm_staticPartition_window_le hb hT
    Subtype.val_injective hc ⟨z₀, ω, hω, hz₀⟩ (12 * d ^ 2 + 2 * d)
  refine ⟨C, ε₀, y₀, hC, hε₀, hy₀, fun L _ hL η a β β₀ ψ lam p z hth hβ₀ ha hβ ↦ ?_⟩
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨h1, h2⟩ := h (fun v ↦ by
      refine le_trans ?_ (Nat.le_add_left (2 * d) (12 * d ^ 2))
      convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    (fun v ↦ (card_filter_plaquettes_torus_le v).trans (Nat.le_add_right _ _))
    (fun p ↦ Finset.card_pos.1 (by rw [card_links_hypercubicSquares]; norm_num))
    (fun p ↦ (MatterSites.hypercubicSquares_nodup p).2.le) hth hβ₀ (fun _ ↦ ha)
    fun _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ
  exact ⟨h1, fun x y ↦ h2 x y (latticeDist y) (latticeDist_self y) (latticeDist_link y)⟩

include hb hT hTh in
/-- **Confinement and deconfinement for the Kogut–Susskind Hamiltonian of `SU(N)` with its magnetic
term.** Let `N ≥ 2` and `d ≥ 2`. There are positive constants with `s₀ < y₀` and `x₀ y₀ < ε₀`, which
depend on `N` and `d`, such that the following holds for

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`, `|β| ≤ x₀ a`,

on the torus `(ℤ/L)^d`, without a cutoff of the links. Let `ω₀ i` be the energies in an orthonormal
basis of the gauge-invariant states, `ω j` those with a static quark at `x` and a static antiquark
at `y ≠ x`, `Z = Σ_i e^{-ω₀_i/τ} > 0` and `Z_{xy} = Σ_j e^{-ω_j/τ}`.

1. For `|β|/ε₀ ≤ τ ≤ a/y₀` and every `L ≥ 2`: `Z_{xy} ≤ C e^{-|x-y|} Z` for all `x ≠ y`.
2. For `τ ≥ a/s₀` and all `L ≥ L₀(τ)` with `4 ∣ L`: `Z_{xy} ≥ (N²/2) Z` for all `x ≠ y`. -/
theorem exists_magnetic_transition [Nontrivial n] (hc : 0 < c₀) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C x₀ ε₀ y₀ s₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ 0 < ε₀ ∧ 0 < s₀ ∧ s₀ < y₀ ∧ x₀ * y₀ < ε₀ ∧
      ∀ {a β : ℝ}, 0 < a → β ≤ 0 → |β| ≤ x₀ * a →
      (∀ τ, 0 < τ → |β| / ε₀ ≤ τ → τ ≤ a / y₀ → ∀ (L : ℕ) [NeZero L], 1 < L →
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
              C * Real.exp (-(latticeDist y x : ℝ)) * ∑' i, Real.exp (-(τ⁻¹ * ω₀ i))) ∧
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
  obtain ⟨C, ε₀, y₀, hC, hε₀, hy₀, hconf⟩ := exists_magnetic_confinement hb hT hc d
  obtain ⟨s₁, hs₁, hdec⟩ := exists_magnetic_deconfinement hb hc.le hT hTh hd
    (ε := 1 / 2) (by norm_num) 1
  set x₀ := ε₀ / (2 * y₀) with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  set s₀ := min s₁ (min (y₀ / 2) x₀⁻¹) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hsy : s₀ ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsx : s₀ ≤ x₀⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, x₀, ε₀, y₀, s₀, hC, hx₀0, hε₀, hs₀0, by linarith, ?_, fun {a β} ha hβ hβa ↦ ⟨?_, ?_⟩⟩
  · rw [hx₀]
    field_simp
    linarith
  · intro τ hτ0 hτ1 hτ2 L _ hL J₀ J x y φ₀ φ ω₀ ω hxy hφ₀ hφ
    have hτ' : 0 < τ⁻¹ := inv_pos.2 hτ0
    obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
      (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) hτ'
    obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
    obtain ⟨h1, h2⟩ := hconf L hL hth hτ' (by
        rw [le_div_iff₀ hy₀] at hτ2
        rw [le_inv_mul_iff₀ hτ0]
        exact hτ2) (by
        rw [div_le_iff₀ hε₀] at hτ1
        rw [inv_mul_le_iff₀ hτ0]
        exact hτ1)
    have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
    have := hφ.nonempty_quarkPair hb hxy l
    have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
    have h5 := (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2
    rw [h3.tsum_eq, h5.tsum_eq]
    exact ⟨h3.summable, h5.summable, h1, (Complex.re_le_norm _).trans (h2 x y)⟩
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
