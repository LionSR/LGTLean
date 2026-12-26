/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ElectricDeconfinementTrace
import LGTLean.Examples.LoopLawElectric
import LGTLean.Net.CircleHeatKernel
import LGTLean.Net.PhaseTorusOrder
import LGTLean.Realization.U1Irreps

/-!
# Deconfinement for `U(1)` at high temperature in at least three space dimensions

The gauge group `U(1)` on the torus `(ℤ/L)^d`, `L` even, `d ≥ 3`, without a cutoff of the links,
with the electric Hamiltonian `H = a Σ_e E_e²` and the Gauss law. The electric energy of the flux
`m` is `m²/2`, the normalization `tr T² = 1/2` of the library. Let `ω₀_i` be the energies of the
gauge-invariant states, and `ω_j` those with a static charge at `x` and the opposite one at `y ≠ x`.
Then for every temperature `T` (`LGT.YangMills.circle_deconfinement`)

`Σ_j e^{-ω_j/T} ≥ (1 - 32 d² (e^{a/T} - 1)) Σ_i e^{-ω₀_i/T}`

for **all** `x ≠ y` and every even `L`. If `32 d² (e^{a/T} - 1) < 1`, the free energy of the two
charges is bounded uniformly in the distance and in the volume. For `d ≤ 2` it is not bounded at any
temperature (`LGT.YangMills.exists_unitary_no_deconfinement`).

*Proof.* The weight of the Polyakov loops is the product over the links of the heat kernel of the
circle (`LGT.YangMills.electricLinkWeight_circle`), a model of angles at the vertices. These are
ordered in at least three dimensions by an infrared bound (`LGTLean/Net/PhaseTorusOrder.lean`).

**Scope.** There is no magnetic term in this file, and the constant is not sharp.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.CircleIrreps LGT.CompactGroup
  LGT.QuantumDouble
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace YangMills

/-! ### Fourier coefficients on the circle -/

section Fourier

variable {μ : Measure Circle} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- A continuous function on the circle is determined by its Fourier coefficients. -/
theorem eq_of_integral_zpow_eq {F F' : C(Circle, ℂ)}
    (h : ∀ m : ℤ, ∫ z, F z * (z : ℂ) ^ m ∂μ = ∫ z, F' z * (z : ℂ) ^ m ∂μ) : F = F' := by
  have hint : ∀ (F : C(Circle, ℂ)) (m : ℤ), Integrable (fun z ↦ F z * (z : ℂ) ^ m) μ := fun F m ↦
    (F.continuous.mul (continuous_circle_zpow m)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1 : ContinuousMap.toLp 2 μ ℂ (F - F') ∈ (⊥ : Submodule ℂ (Lp ℂ 2 μ)) := by
    rw [← orthogonal_span_zpowHom μ, Submodule.mem_orthogonal]
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨⟨m, a, c⟩, rfl⟩ := hψ
      rw [ContinuousMap.inner_toLp]
      have h2 := h (-m)
      rw [← sub_eq_zero, ← integral_sub (hint F _) (hint F' _)] at h2
      refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_)) h2
      have h3 : matrixCoeff (zpowHom m) (continuous_chargeRep fun _ ↦ m) a c z = (z : ℂ) ^ m :=
        zpowHom_apply m z a c
      have h4 : conj ((z : ℂ) ^ m) = (z : ℂ) ^ (-m) := by
        rw [← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_zpow,
          _root_.zpow_neg]
      dsimp only
      rw [h3, h4, sub_apply]
      ring
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h2 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
    (((Submodule.mem_bot ℂ).1 h1).trans (map_zero _).symm)
  exact sub_eq_zero.1 h2

end Fourier

section Link

variable {μ : Measure Circle} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (zpowHom 1)} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (zpowHom 1))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

omit [Fintype ι] in
/-- The generators of `U(1)` are real numbers. -/
theorem isHermitian_circle (hT : IsColourBasis T) (i : ι) : (T i).val.IsHermitian := by
  have h1 := hT.trace_mul i i
  rw [ite_eq_left rfl, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_unique] at h1
  set w := (T i).val default default with hw
  have h2 : w.im = 0 := by
    have h3 := congrArg Complex.im h1
    have h4 := congrArg Complex.re h1
    rw [Complex.mul_im] at h3
    rw [Complex.mul_re] at h4
    norm_num at h3 h4
    by_contra h5
    have h6 : w.re = 0 := by
      have h7 : w.re * w.im = 0 := by linarith
      exact (mul_eq_zero.1 h7).resolve_right h5
    rw [h6] at h4
    nlinarith [mul_self_nonneg w.im]
  refine Matrix.ext fun a c ↦ ?_
  rw [Matrix.conjTranspose_apply, Subsingleton.elim a default, Subsingleton.elim c default]
  exact Complex.conj_eq_iff_im.2 h2

/-- `z^m` as a representative function, an eigenfunction of the electric energy. -/
theorem exists_casimir_zpow (hT : IsColourBasis T) (m : ℤ) :
    ∃ f : Space (zpowHom 1), (∀ z : Circle, f.val z = (z : ℂ) ^ m) ∧
      casimir T f = ((m ^ 2 / 2 : ℝ) : ℂ) • f := by
  have h0 : ∑ a, (T a).val () () ^ 2 = (1 / 2 : ℂ) := by
    have h := congrFun (congrFun (hT.sum_mul_self_of_top mem_lieAlgebra_zpowHom) ()) ()
    simpa [Matrix.sum_apply, Matrix.mul_apply, pow_two] using h
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · refine ⟨coeff _ () () ^ k, fun z ↦ ?_, ?_⟩
    · change (zpowHom 1 z () ()) ^ k = _
      rw [zpowHom_apply, zpow_one, zpow_natCast]
    · rw [casimir_pow_of_eigen (c := fun a ↦ -(T a).val () ()) (fun a ↦ ?_)]
      · simp only [neg_sq, h0]; push_cast; ring_nf
      · rw [leftGen_coeff]; simp
  · refine ⟨coeffInv _ () () ^ k, fun z ↦ ?_, ?_⟩
    · change (zpowHom 1 z⁻¹ () ()) ^ k = _
      rw [zpowHom_apply, zpow_one, Circle.coe_inv, _root_.zpow_neg, zpow_natCast, inv_pow]
    · rw [casimir_pow_of_eigen (c := fun a ↦ (T a).val () ()) (fun a ↦ ?_), h0]
      · push_cast; ring_nf
      · rw [leftGen_coeffInv]; simp

/-- **The electric energy of a link of `U(1)` has a gap**, so a link basis exists
(`LGT.YangMills.exists_isLinkBasis`). -/
theorem exists_hasLinkGap_circle (hT : IsColourBasis T) : ∃ c, HasLinkGap T c := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact exists_hasLinkGap (continuous_chargeRep fun _ ↦ 1) (chargeRep_mem_unitaryGroup _) hT

variable (hb : IsLinkBasis μ (continuous_chargeRep fun _ ↦ 1) (chargeRep_mem_unitaryGroup _) T b ev
  o c₀) (hT : IsColourBasis T)

include hb hT

/-- **The heat density of `U(1)`** is `Σ_m e^{-s m²/2} z^m`. -/
theorem heatDensity_circle {s : ℝ} (hs : 0 < s) (z : Circle) :
    heatDensity b hb.finite s z = circleHeat (s / 2) z := by
  have hTh := isHermitian_circle hT
  have hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) := fun s hs ↦
    summable_exp_ev hb hT hs
  have hev0 := hb.ev_nonneg_of_isHermitian hTh
  have hc1 := continuous_heatDensity hb.haarInner_eq hb.casimir_eq hT hb.finite hsum hs
  have hc2 := continuous_circleHeat (half_pos hs)
  have key : (⟨fun z ↦ (heatDensity b hb.finite s z : ℂ), Complex.continuous_ofReal.comp hc1⟩ :
      C(Circle, ℂ)) = ⟨fun z ↦ (circleHeat (s / 2) z : ℂ), Complex.continuous_ofReal.comp hc2⟩ := by
    refine eq_of_integral_zpow_eq (μ := μ) fun m ↦ ?_
    obtain ⟨f, hf, hfc⟩ := exists_casimir_zpow hT m
    have h1 := integral_heatDensity_mul hb.haarInner_eq hb.casimir_eq hT hb.finite hev0 hsum hTh
      injective_zpowHom_one hs f
    have h2 : diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f =
        (Real.exp (-(s * (m ^ 2 / 2))) : ℂ) • f := by
      refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
      have h3 : casimir T = diagonalEnd b fun k ↦ (ev k : ℂ) := b.ext fun k ↦ by
        rw [hb.casimir_eq, diagonalEnd_basis]
      have h4 := congrArg (fun f ↦ b.repr f k) hfc
      beta_reduce at h4
      rw [h3, repr_diagonalEnd, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
      rw [repr_diagonalEnd, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases h5 : b.repr f k = 0
      · rw [h5, mul_zero, mul_zero]
      · rw [Complex.ofReal_inj.1 (mul_right_cancel₀ h5 h4)]
    have h3 : ((Real.exp (-(s * (m ^ 2 / 2))) : ℂ) • f).val 1 =
        (Real.exp (-(s * (m ^ 2 / 2))) : ℂ) := by
      change (Real.exp (-(s * (m ^ 2 / 2))) : ℂ) * f.val 1 = _
      rw [hf, Circle.coe_one, _root_.one_zpow, mul_one]
    rw [h2, h3] at h1
    simp only [hf] at h1
    refine h1.trans ?_
    -- the coefficients of the heat kernel of the circle
    have h4 := integral_circleHeat_mul_zpow (μ := μ) (half_pos hs) 1 (-m)
    rw [Circle.coe_one, _root_.one_zpow, mul_one] at h4
    have := isMulRightInvariant_of_compactSpace μ
    have h5 := integral_inv_eq_self (μ := μ)
      fun z : Circle ↦ (circleHeat (s / 2) z : ℂ) * (z : ℂ) ^ m
    refine Eq.trans ?_ h5
    refine Eq.trans ?_ (h4.symm.trans (integral_congr_ae (.of_forall fun u ↦ ?_)))
    · congr 2
      push_cast
      ring
    · dsimp only
      rw [one_mul, Circle.coe_inv, _root_.inv_zpow, _root_.zpow_neg]
  have h1 := congrArg (fun F : C(Circle, ℂ) ↦ F z) key
  exact Complex.ofReal_inj.1 h1

/-- **The weight of a link of `U(1)`** is the heat kernel of the circle. -/
theorem electricLinkWeight_circle {s : ℝ} (hs : 0 < s) (x y : Circle) :
    electricLinkWeight hb s x y = (circleHeat (s / 2) (x * y⁻¹) : ℂ) := by
  have hTh := isHermitian_circle hT
  have hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) := fun s hs ↦
    summable_exp_ev hb hT hs
  have h1 : ∀ u : Circle, limitKernel b hb.finite (fun t ↦ Real.exp (-(s * t))) u (x⁻¹ * u * y) =
      (circleHeat (s / 2) (x * y⁻¹) : ℂ) := fun u ↦ by
    rw [kernel_eq hb.haarInner_eq hb.casimir_eq hT hb.finite (hb.ev_nonneg_of_isHermitian hTh) hsum
      hTh injective_zpowHom_one hs, ← heatDensity_inv hb.haarInner_eq hb.casimir_eq hT hb.finite
        hsum hs, heatDensity_circle hb hT hs]
    congr 2
    rw [mul_comm x⁻¹ u, mul_assoc, inv_mul_cancel_left, mul_inv, inv_inv]
  rw [electricLinkWeight]
  simp only [h1]
  rw [integral_const, probReal_univ, one_smul]

end Link

/-! ### Deconfinement -/

section Torus

variable {μ : Measure Circle} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (zpowHom 1)} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (zpowHom 1))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ (continuous_chargeRep fun _ ↦ 1) (chargeRep_mem_unitaryGroup _) T b ev
    o c₀) (hT : IsColourBasis T)

include hb hT

/-- **The Coulomb phase at high temperature for the electric Hamiltonian of `U(1)`.** On the torus
`(ℤ/L)^d`, `d ≥ 3`, `L` even, without a cutoff of the links, for `H = a Σ_e E_e²` and every inverse
temperature `β₀ > 0`: with a static charge at `x` and the opposite one at `y ≠ x`, at ANY distance,

`Σ_j e^{-β₀ ω_j} ≥ (1 - 32 d² (e^{β₀ a} - 1)) Σ_i e^{-β₀ ω₀_i}`,

for the energies of the gauge-invariant states with and without the charges. Both sums converge, and
the second one is positive. -/
theorem circle_deconfinement {d L : ℕ} [NeZero L] (hd : 3 ≤ d) (hL : Even L)
    {P J₀ J : Type*} [Fintype P]
    {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
    {x y : Fin d → ZMod L}
    {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
    {φ : J → ℓ²((∀ v, (pairColour x y v).Index Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
    {ω₀ : J₀ → ℝ} {ω : J → ℝ} (ha : 0 < a) (hβ₀ : 0 < β₀) (hxy : x ≠ y)
    (hφ₀ : IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
      (noMatter _ (zpowHom 1)) ev plaq (fun _ ↦ a) (fun _ ↦ 0) φ₀ ω₀)
    (hφ : IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index Unit)) b
      (hypercubicTorus L d) (quarkPair (zpowHom 1) x y) ev plaq (fun _ ↦ a) (fun _ ↦ 0) φ ω) :
    (Summable fun i ↦ Real.exp (-(β₀ * ω₀ i))) ∧ (Summable fun j ↦ Real.exp (-(β₀ * ω j))) ∧
      0 < ∑' i, Real.exp (-(β₀ * ω₀ i)) ∧
      (1 - 32 * (d : ℝ) ^ 2 * (Real.exp (β₀ * a) - 1)) * ∑' i, Real.exp (-(β₀ * ω₀ i)) ≤
        ∑' j, Real.exp (-(β₀ * ω j)) := by
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d) plaq
    (fun _ ↦ ha) (fun _ ↦ 0) hβ₀
  have hs : 0 < β₀ * a := mul_pos hβ₀ ha
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
  have := hφ.nonempty_quarkPair hb hxy l
  have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
  have h5 := (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2
  have hpos := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).1
  have hK := isPhaseKernel_circleHeat (μ := μ) (half_pos hs)
  set W : ((Fin d → ZMod L) → Circle) → ℝ := kernelWeight
    (fun x y ↦ circleHeat (β₀ * a / 2) (x * y⁻¹)) torusSrc torusDst with hW
  have hZ : ∀ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g = (W g : ℂ) := fun g ↦ by
    rw [loopPartition_electric hth hT (fun _ ↦ ha) hβ₀, hW, kernelWeight, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun e _ ↦ electricLinkWeight_circle hb hT hs _ _
  have h1 := hK.torus_order (Real.one_le_exp (by linarith)) hL hd x y
  have e1 : (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
      ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ).re =
        ∫ g, W g ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ := by
    simp only [hZ]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hWb := hK.isBddMeas_kernelWeight (V := Fin d → ZMod L) (torusSrc (D := d) (L := L)) torusDst
  have e2 : (staticPartition μ b (hypercubicTorus L d) β₀ ψ lam x y).re =
      ∫ g, W g * ((g x : ℂ) * conj (g y : ℂ)).re ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ := by
    have htr : ∀ u : Circle, (zpowHom 1 u).trace = (u : ℂ) := fun u ↦ by
      rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, zpowHom_apply, zpow_one]
    rw [staticPartition]
    simp only [hZ, htr]
    have hi := (((hK.isBddMeas_phase x).mul (hK.isBddMeas_phase y).star).mul hWb).integrable
      (Measure.pi fun _ : Fin d → ZMod L ↦ μ)
    refine (integral_re hi).symm.trans (integral_congr_ae (.of_forall fun g ↦ ?_))
    change (_ * ((W g : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal, mul_comm]
  rw [← e1, ← e2, show 2 * (β₀ * a / 2) = β₀ * a by ring] at h1
  rw [← h3.tsum_eq] at h1 hpos
  rw [← h5.tsum_eq] at h1
  exact ⟨h3.summable, h5.summable, hpos, h1⟩

end Torus

end YangMills

end LGT

end
