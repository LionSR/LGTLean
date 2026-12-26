/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopLawElectric
import LGTLean.Models.TransferMatrix.HeatKernelFamily
import LGTLean.Models.TransferMatrix.PolyakovOrder

/-!
# Deconfinement at high temperature for the electric Hamiltonian of `SU(N)`

The pure `SU(N)` theory on the torus `(ℤ/L)^d`, `d ≥ 2`, with the Gauss law, **without the magnetic
term**, `H = a Σ_e E_e²`, and without a cutoff of the links. For every `ε > 0` there is `s₀ > 0`
  such
that for all temperatures `T = 1/β₀` with `β₀ a ≤ s₀`, all large `L` with `4 ∣ L`, and **all** pairs
of vertices `x`, `y`,

`Z_{xy} / Z ≥ N² (1 - ε)`

(`LGT.YangMills.exists_electric_deconfinement`), where `Z` is the partition function of the
gauge-invariant states and `Z_{xy}` that with a static quark at `x` and an antiquark at `y`. So the
free energy `F(x, y) = -T log (Z_{xy} / Z)` of the static charges is at most
`-T log (N² (1 - ε))`, at every distance and in every volume
(`LGT.YangMills.exists_staticFreeEnergy_electric_le`).

`Z(g) = Tr (e^{-β₀ H} Γ(g))` is the weight `Π_e K_{β₀ a}(g_v, g_w)` of a classical model of the
Polyakov loops (`LGT.YangMills.loopPartition_eq_kernelWeight`), the heat kernel is a heat family
(`LGT.TransferMatrix.isHeatFamily_heatDensity`), and the classical model orders
(`LGT.TransferMatrix.IsHeatFamily.exists_polyakov_order`).

**Scope.** There is no magnetic term, so this is the theory at infinite coupling in units of the
electric energy, at `T` large compared with `a`. Nothing is said on low temperatures, hence nothing
on a transition, and nothing on the continuum limit. `Z = ∫ Z(g) dg` and
`Z_{xy} = ∫ tr g_x (tr g_y)* Z(g) dg` are the definitions; that these averages over the gauge
transformations are traces over the states with the Gauss law without and with the charges is not
proved in Lean.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.TransferMatrix

noncomputable section

namespace LGT

namespace YangMills

/-- The vertices of a torus of even length are two-coloured. -/
theorem exists_twoColouring {L d : ℕ} (hL : 2 ∣ L) :
    ∃ c : (Fin d → ZMod L) → Bool, ∀ x i, c (x + Pi.single i 1) = !c x := by
  refine ⟨fun x ↦ decide (∑ i, ZMod.castHom hL (ZMod 2) (x i) = 0), fun x i ↦ ?_⟩
  have h1 : ∑ j, ZMod.castHom hL (ZMod 2) ((x + Pi.single i 1 : Fin d → ZMod L) j) =
      ∑ j, ZMod.castHom hL (ZMod 2) (x j) + 1 := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, map_one]
  beta_reduce
  rw [h1]
  generalize ∑ j, ZMod.castHom hL (ZMod 2) (x j) = t
  revert t
  decide

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

/-- The electric energies of the basis functions are nonnegative. -/
theorem IsLinkBasis.ev_nonneg_of_isHermitian
    (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c₀)
    (hTh : ∀ i, (T i).val.IsHermitian) (k : κ) : 0 ≤ ev k := by
  classical
  have h1 := haarInner_casimir_nonneg ν continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hTh (b k)
  rw [hb.haarInner_eq, hb.casimir_eq, map_smul, basisInner_basis] at h1
  simpa using h1

variable (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
  o c₀) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

include hT hTh in
/-- The weight of a link is the loop kernel of the heat density. -/
theorem electricLinkWeight_eq_loopKernel {s : ℝ} (hs : 0 < s) (x y : specialUnitaryGroup n ℂ) :
    electricLinkWeight hb s x y = (loopKernel ν (heatDensity b hb.finite) s x y : ℂ) := by
  have hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) := fun s hs ↦
    summable_exp_ev hb hT hs
  rw [electricLinkWeight_eq_integral hb hT hs, loopKernel, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  beta_reduce
  rw [kernel_eq hb.haarInner_eq hb.casimir_eq hT hb.finite (hb.ev_nonneg_of_isHermitian hTh) hsum
    hTh Subtype.val_injective hs, mul_one,
    heatDensity_inv hb.haarInner_eq hb.casimir_eq hT hb.finite hsum hs]

section Lattice

variable {hb} {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a β₀ : ℝ} {ψ : η → ConfigL2 E κ}
  {lam p : η → ℝ} {z : ℝ}

include hT hTh in
/-- **The law of the Polyakov loops of the electric Hamiltonian** `H = a Σ_e E_e²` of `SU(N)` is the
weight of the classical model with the loop kernel of the heat density. -/
theorem loopPartition_eq_kernelWeight
    (h : IsPureThermal hb Λ plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z) (ha : 0 < a) (hβ₀ : 0 < β₀)
    (g : V → specialUnitaryGroup n ℂ) : loopPartition b Λ β₀ ψ lam g =
      (kernelWeight (loopKernel ν (heatDensity b hb.finite) (β₀ * a)) Λ.src Λ.dst g : ℂ) := by
  rw [loopPartition_electric h hT (fun _ ↦ ha) hβ₀, kernelWeight, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun e _ ↦
    electricLinkWeight_eq_loopKernel hb hT hTh (mul_pos hβ₀ ha) _ _

end Lattice

include hT hTh in
/-- **Deconfinement at high temperature for the electric Hamiltonian of `SU(N)`.** Let `d ≥ 2`,
`N ≥ 1` and `ε > 0`. There is `s₀ > 0` such that for `0 < s ≤ s₀` and all large `L` with `4 ∣ L` the
following holds for `H = a Σ_e E_e²`, `a > 0`, on the torus `(ℤ/L)^d` at the inverse temperature
`β₀ = s / a`, without a cutoff of the links: the partition function `Z` of the gauge-invariant
states is positive, and with a static quark and a static antiquark at ANY two vertices
`Z_{xy} ≥ N² (1 - ε) Z`. -/
theorem exists_electric_deconfinement [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {P η : Type*} [Fintype P]
        {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
        {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
        IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
        0 < a → 0 < β₀ → β₀ * a = s → ∀ x y : Fin d → ZMod L,
          0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
            ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) *
              (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
                ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ≤
            (staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y).re := by
  have hp := isHeatFamily_heatDensity ν hT hTh hb.haarInner_eq hb.casimir_eq
    (hb.ev_nonneg_of_isHermitian hTh) hb.finite
  obtain ⟨s₀, hs₀, h⟩ := hp.exists_polyakov_order hd hε
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL h4 P η _ plaq a β₀ ψ lam p z hth ha hβ₀ hsa x y ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_twoColouring (d := d) ((by norm_num : 2 ∣ 4).trans h4)
  obtain ⟨h1, h2⟩ := hL₀ L hL h4 c hc x y
  set W := kernelWeight (loopKernel ν (heatDensity b hb.finite) s) torusSrc torusDst
    (V := Fin d → ZMod L) with hW
  have hZ : ∀ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g = (W g : ℂ) := fun g ↦ by
    rw [loopPartition_eq_kernelWeight hT hTh hth ha hβ₀, hsa]
  have hWc : Continuous W := by
    have h3 := Complex.continuous_re.comp hth.continuous_loopPartition
    exact h3.congr fun g ↦ by simp only [Function.comp_apply, hZ, Complex.ofReal_re]
  have htr : Continuous fun u : specialUnitaryGroup n ℂ ↦ (specialUnitaryHom n u).trace :=
    continuous_specialUnitaryHom.matrix_trace
  have hre : (staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y).re =
      ∫ g, W g * ((g x : Matrix n n ℂ).trace * star (g y : Matrix n n ℂ).trace).re
        ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν := by
    have hc1 : Continuous fun g : (Fin d → ZMod L) → specialUnitaryGroup n ℂ ↦
        (specialUnitaryHom n (g x)).trace * star (specialUnitaryHom n (g y)).trace * (W g : ℂ) :=
      ((htr.comp (continuous_apply x)).mul (htr.comp (continuous_apply y)).star).mul
        (Complex.continuous_ofReal.comp hWc)
    rw [staticPartition]
    simp only [hZ]
    refine (integral_re (hc1.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans ?_
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    change (_ * ((W g : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal, mul_comm]
    rfl
  have hZre : (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
      ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re =
        ∫ g, W g ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν := by
    simp only [hZ]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hZre, hre]
  refine ⟨h1, ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ h1] at h2
  exact h2

include hT hTh in
/-- **The free energy of static charges is bounded at high temperature**: in the situation of
`LGT.YangMills.exists_electric_deconfinement` with `ε < 1`,
`F(x, y) ≤ -T log (N² (1 - ε))`, `T = 1/β₀`, for ALL vertices `x`, `y`. -/
theorem exists_staticFreeEnergy_electric_le [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {P η : Type*} [Fintype P]
        {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
        {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
        IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
        0 < a → 0 < β₀ → β₀ * a = s → ∀ x y : Fin d → ZMod L,
          staticFreeEnergy ν b (hypercubicTorus L d) β₀ ψ lam x y ≤
            -(1 / β₀) * Real.log ((Fintype.card n : ℝ) ^ 2 * (1 - ε)) := by
  obtain ⟨s₀, hs₀, h⟩ := exists_electric_deconfinement hb hT hTh hd hε
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL h4 P η _ plaq a β₀ ψ lam p z hth ha hβ₀ hsa x y ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hL₀ L hL h4 hth ha hβ₀ hsa x y
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [staticFreeEnergy]
  refine mul_le_mul_of_nonpos_left (Real.log_le_log ?_ ((le_div_iff₀ h1).2 h2)) ?_
  · exact mul_pos (by positivity) (by linarith)
  · rw [neg_nonpos]
    positivity

end YangMills

end LGT
