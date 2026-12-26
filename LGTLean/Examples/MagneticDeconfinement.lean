/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ElectricDeconfinement
import LGTLean.Models.YangMills.PositiveWaves

/-!
# Deconfinement at high temperature for the Kogut–Susskind Hamiltonian of `SU(N)`

The pure `SU(N)` theory on the torus `(ℤ/L)^d`, `d ≥ 2`, without a cutoff of the links, with the
electric and the magnetic term,

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`.

For every size of `β` there is a temperature `T₀(a, β)` such that at every `T ≥ T₀`, for all large
`L` with `4 ∣ L` and **all** pairs of vertices `x`, `y`,

`Z_{xy} / Z ≥ N² (1 - ε)`

(`LGT.YangMills.exists_deconfinement_temperature`), with `Z = ∫ Z(g) dg`,
`Z_{xy} = ∫ tr g_x (tr g_y)* Z(g) dg` and `Z(g) = Tr (e^{-H/T} Γ(g))`. So the free energy
`F(x, y) = -T log (Z_{xy} / Z)` of a static quark and antiquark is at most `-T log (N² (1 - ε))`, at
every distance (`LGT.YangMills.exists_staticFreeEnergy_le`). The condition on the parameters is
`a / T ≤ s₀` and `|β| / T ≤ R`, for every `R` with `s₀` that depends on `N`, `d`, `ε` and `R`
(`LGT.YangMills.exists_magnetic_deconfinement`).

*Proof.* `Z(g)` is reflection positive (`LGT.YangMills.IsPureThermal.isReflectedLaw`), it is not
negative, and it lies between `e^{-M/T}` and `e^{M/T}` times the same function for the electric
energy alone, where `M = 2 |β| N` times the number of plaquettes
(`LGT.YangMills.IsPureThermal.re_loopPartition_mem_Icc`). The number of plaquettes at a vertex is
`d (d-1)/2`, so the comparison costs a constant for every vertex, and the order of the loops of the
electric energy at small `a / T` is stable under it
(`LGT.TransferMatrix.IsHeatFamily.exists_polyakov_order_law`).

**Scope.** The temperature is high in units of the lattice couplings, and `L₀` depends on `T`.
Nothing is said on low temperatures with the magnetic term, hence nothing on a transition for
`β ≠ 0`, and nothing on the continuum limit, in which `a` and `β` are taken to their limits at a
fixed physical temperature. `Z` and `Z_{xy}` are defined as the averages over the gauge
transformations; for the energies of the gauge-invariant states see
`LGTLean/Examples/MagneticDeconfinementTrace.lean`. The families of eigenvectors in the hypotheses
exist (`LGT.YangMills.IsLinkBasis.exists_isPureThermal`).
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.TransferMatrix
open scoped ComplexOrder

noncomputable section

universe uκ uE

namespace LGT

namespace YangMills

/-! ### The Gibbs state -/

section Existence

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type uκ}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {V P : Type*} {E : Type uE}
  [Fintype V] [Fintype E] [Fintype P]

/-- **The Gibbs state of the pure theory exists** at every coupling and every temperature. -/
theorem IsLinkBasis.exists_isPureThermal (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hT : IsColourBasis T) (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) {a : E → ℝ}
    (ha : ∀ e, 0 < a e) (β : P → ℂ) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ (η : Type (max uκ uE)) (ψ : η → ConfigL2 E κ) (lam p : η → ℝ) (z : ℝ),
      IsPureThermal hb Λ plaq a β β₀ ψ lam p z := by
  classical
  have hs : Summable fun x : E → κ ↦ Real.exp (-(β₀ * ∑ e, a e * ev (x e))) :=
    (isPureThermal_ketL2 (hb := hb) (Λ := Λ) (plaq := plaq) hT ha hβ₀).thermal.summable_exp
  have hne : (⊤ : Submodule ℂ (ConfigL2 E κ)) ≠ ⊥ := fun h ↦ by
    have h1 : (ketL2 (fun _ : E ↦ o) : ConfigL2 E κ) ∈ (⊥ : Submodule ℂ (ConfigL2 E κ)) :=
      h ▸ Submodule.mem_top
    have h2 := orthonormal_ketL2.1 (fun _ : E ↦ o)
    rw [(Submodule.mem_bot ℂ).1 h1, norm_zero] at h2
    exact zero_ne_one h2
  obtain ⟨η, ψ, lam, p, z, h1, -, h2, -⟩ := LGT.exists_isThermalFamily
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le
      (hb.ev_nonneg_of_isColourBasis hT _)) hβ₀ hs
    (isSelfAdjoint_sum Finset.univ fun i _ ↦
      hb.isSelfAdjoint_magneticOperator (β i) (plaq i).2.steps) ⊤ isClosed_univ hne
    (fun _ _ ↦ Submodule.mem_top) fun _ _ _ _ _ ↦ Submodule.mem_top
  exact ⟨η, ψ, lam, p, z, h1, fun x ↦ h2 x Submodule.mem_top⟩

end Existence

/-! ### The theorem -/

variable {n : Type*} [Fintype n] [LinearOrder n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

variable (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
  o c₀) (hc₀ : 0 ≤ c₀) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

omit [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [BorelSpace (specialUnitaryGroup n ℂ)] in
/-- The integral of a real law of the loops. -/
theorem re_integral_loopPartition {V E η : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Λ : Lattice V E} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam : η → ℝ}
    {W : (V → specialUnitaryGroup n ℂ) → ℝ} (hZ : ∀ g, loopPartition b Λ β₀ ψ lam g = (W g : ℂ)) :
    (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ ν).re =
      ∫ g, W g ∂Measure.pi fun _ : V ↦ ν := by
  simp only [hZ]
  rw [integral_complex_ofReal, Complex.ofReal_re]

omit [ν.IsHaarMeasure] in
/-- The partition function with static charges for a real law of the loops. -/
theorem re_staticPartition {V E η : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Λ : Lattice V E} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam : η → ℝ}
    {W : (V → specialUnitaryGroup n ℂ) → ℝ} (hZ : ∀ g, loopPartition b Λ β₀ ψ lam g = (W g : ℂ))
    (hWc : Continuous W) (x y : V) :
    (staticPartition ν b Λ β₀ ψ lam x y).re =
      ∫ g, W g * ((g x : Matrix n n ℂ).trace * star (g y : Matrix n n ℂ).trace).re
        ∂Measure.pi fun _ : V ↦ ν := by
  have htr : Continuous fun u : specialUnitaryGroup n ℂ ↦ (specialUnitaryHom n u).trace :=
    continuous_specialUnitaryHom.matrix_trace
  have hc1 : Continuous fun g : V → specialUnitaryGroup n ℂ ↦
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

omit [LinearOrder n] in
/-- The bound of the magnetic term of the torus with one coefficient of all squares. -/
theorem magneticBound_hypercubic {L d : ℕ} [NeZero L] (β : ℝ) :
    magneticBound (n := n)
      (fun _ : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} ↦ (β : ℂ)) =
        ((L ^ d : ℕ) : ℝ) * (Fintype.card {μν : Fin d × Fin d // μν.1 < μν.2} *
          (2 * |β| * Fintype.card n)) := by
  rw [magneticBound, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 : Fintype.card (Fin d → ZMod L) = L ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [h1]
  push_cast
  ring

include hc₀ hT hTh in
/-- **Deconfinement at high temperature for the Kogut–Susskind Hamiltonian of `SU(N)`.** Let
`d ≥ 2`, `N ≥ 1`, `ε > 0` and `R ≥ 0`. There is `s₀ > 0` such that for `0 < s ≤ s₀` and all large
`L` with `4 ∣ L` the following holds for `H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`,
`β ≤ 0`, on the torus `(ℤ/L)^d` at the inverse temperature `β₀ = s / a`, if `β₀ |β| ≤ R`, without a
cutoff of the links: the partition function `Z` is positive, and with a static quark and a static
antiquark at ANY two vertices `Z_{xy} ≥ N² (1 - ε) Z`. -/
theorem exists_magnetic_deconfinement [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {η : Type*} {a β β₀ : ℝ} {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ}
        {z : ℝ}, IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
          (fun _ ↦ (β : ℂ)) β₀ ψ lam p z →
        0 < a → β ≤ 0 → 0 < β₀ → β₀ * a = s → β₀ * |β| ≤ R → ∀ x y : Fin d → ZMod L,
          0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
            ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) *
              (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
                ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ≤
            (staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y).re := by
  have hp := isHeatFamily_heatDensity ν hT hTh hb.haarInner_eq hb.casimir_eq
    (hb.ev_nonneg_of_isHermitian hTh) hb.finite
  set q : ℝ := Fintype.card {μν : Fin d × Fin d // μν.1 < μν.2} * (2 * Fintype.card n) with hq
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨s₀, hs₀, h⟩ := hp.exists_polyakov_order_law hd hε (Real.exp_pos (2 * (R * q)))
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL h4 η a β β₀ ψ lam p z hth ha hβ hβ₀ hsa hR x y ↦ ?_⟩
  have h2L : 2 ∣ L := (by norm_num : 2 ∣ 4).trans h4
  have hL2 : 2 < L := by
    have := Nat.le_of_dvd (NeZero.pos L) h4
    omega
  obtain ⟨c, hc⟩ := exists_twoColouring (d := d) h2L
  -- the comparison with the electric energy
  have hel := isPureThermal_ketL2 (hb := hb) (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) hT (fun _ ↦ ha) hβ₀
  have hpos : ∀ g, 0 ≤ loopPartition b (hypercubicTorus L d) β₀ ψ lam g := fun g ↦
    hth.loopPartition_nonneg Subtype.val_injective hT (fun _ ↦ ha.le) hβ₀ g
  set W : ((Fin d → ZMod L) → specialUnitaryGroup n ℂ) → ℝ := fun g ↦
    (loopPartition b (hypercubicTorus L d) β₀ ψ lam g).re with hW
  have hlaw : IsReflectedLaw ν W := hth.isReflectedLaw hc₀ hT
    (fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2) h2L hL2 ha.le hβ hβ₀ hpos
  set v : ℝ := β₀ * |β| * q with hv
  have hM : β₀ * magneticBound (n := n)
      (fun _ : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} ↦ (β : ℂ)) =
        ((L ^ d : ℕ) : ℝ) * v := by
    rw [magneticBound_hypercubic, hv, hq]
    ring
  have hcmp : ∀ g, Real.exp (-v) ^ L ^ d *
        kernelWeight (loopKernel ν (heatDensity b hb.finite) s) torusSrc torusDst g ≤ W g ∧
      W g ≤ Real.exp v ^ L ^ d *
        kernelWeight (loopKernel ν (heatDensity b hb.finite) s) torusSrc torusDst g := fun g ↦ by
    have h1 := hth.re_loopPartition_mem_Icc Subtype.val_injective hT (fun _ ↦ ha.le) hβ₀ hel g
    rw [loopPartition_eq_kernelWeight hT hTh hel ha hβ₀, hsa, Complex.ofReal_re, hM] at h1
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_neg]
    exact h1
  obtain ⟨h1, h2⟩ := hL₀ L hL h4 W hlaw _ _ (Real.exp_pos (-v)) (Real.exp_pos v).le (by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : v ≤ R * q := mul_le_mul_of_nonneg_right hR hq0
    linarith) (fun g ↦ (hcmp g).1) (fun g ↦ (hcmp g).2) c hc x y
  have hZ : ∀ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g = (W g : ℂ) := fun g ↦
    Complex.ext rfl (Complex.le_def.1 (hpos g)).2.symm
  have hWc : Continuous W := Complex.continuous_re.comp hth.continuous_loopPartition
  rw [re_staticPartition hZ hWc, re_integral_loopPartition hZ]
  refine ⟨h1, ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ h1] at h2
  exact h2

include hc₀ hT hTh in
/-- **For every `a > 0` and `β ≤ 0` there is a temperature above which static charges are not
confined.** For `H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)` of `SU(N)` on `(ℤ/L)^d`, `d ≥ 2`, without a
cutoff of the links, there is `T₀ > 0` such that for `T ≥ T₀`, all large `L` with `4 ∣ L` and ALL
vertices `Z_{xy} ≥ N² (1 - ε) Z`. -/
theorem exists_deconfinement_temperature [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a β : ℝ} (ha : 0 < a) (hβ : β ≤ 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ τ, T₀ ≤ τ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {η : Type*} {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
        IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
          (fun _ ↦ (β : ℂ)) τ⁻¹ ψ lam p z → ∀ x y : Fin d → ZMod L,
          0 < (∫ g, loopPartition b (hypercubicTorus L d) τ⁻¹ ψ lam g
            ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) *
              (∫ g, loopPartition b (hypercubicTorus L d) τ⁻¹ ψ lam g
                ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ≤
            (staticPartition ν b (hypercubicTorus L d) τ⁻¹ ψ lam x y).re := by
  obtain ⟨s₀, hs₀, h⟩ := exists_magnetic_deconfinement hb hc₀ hT hTh hd hε 1
  have h0 : 0 < a / s₀ + |β| := add_pos_of_pos_of_nonneg (div_pos ha hs₀) (abs_nonneg β)
  refine ⟨a / s₀ + |β|, h0, fun τ hτ ↦ ?_⟩
  have hτ0 : 0 < τ := h0.trans_le hτ
  have h1 : τ⁻¹ * a ≤ s₀ := by
    rw [inv_mul_le_iff₀ hτ0, ← div_le_iff₀ hs₀]
    linarith [abs_nonneg β]
  have h2 : τ⁻¹ * |β| ≤ 1 := by
    rw [inv_mul_le_iff₀ hτ0, mul_one]
    linarith [div_pos ha hs₀]
  obtain ⟨L₀, hL₀⟩ := h (τ⁻¹ * a) (mul_pos (inv_pos.2 hτ0) ha) h1
  exact ⟨L₀, fun L _ hL h4 η ψ lam p z hth x y ↦
    hL₀ L hL h4 hth ha hβ (inv_pos.2 hτ0) rfl h2 x y⟩

include hc₀ hT hTh in
/-- **The free energy of static charges is bounded at high temperature**, with the magnetic term: in
the situation of `LGT.YangMills.exists_deconfinement_temperature` with `ε < 1`,
`F(x, y) ≤ -T log (N² (1 - ε))` for ALL vertices `x`, `y`. -/
theorem exists_staticFreeEnergy_le [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {a β : ℝ} (ha : 0 < a) (hβ : β ≤ 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ τ, T₀ ≤ τ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {η : Type*} {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
        IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
          (fun _ ↦ (β : ℂ)) τ⁻¹ ψ lam p z → ∀ x y : Fin d → ZMod L,
          staticFreeEnergy ν b (hypercubicTorus L d) τ⁻¹ ψ lam x y ≤
            -τ * Real.log ((Fintype.card n : ℝ) ^ 2 * (1 - ε)) := by
  obtain ⟨T₀, hT₀, h⟩ := exists_deconfinement_temperature hb hc₀ hT hTh hd hε ha hβ
  refine ⟨T₀, hT₀, fun τ hτ ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h τ hτ
  refine ⟨L₀, fun L _ hL h4 η ψ lam p z hth x y ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hL₀ L hL h4 hth x y
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [staticFreeEnergy, one_div, inv_inv]
  refine mul_le_mul_of_nonpos_left (Real.log_le_log ?_ ((le_div_iff₀ h1).2 h2)) ?_
  · exact mul_pos (by positivity) (by linarith)
  · exact neg_nonpos.2 (hT₀.le.trans hτ)

end YangMills

end LGT

end
