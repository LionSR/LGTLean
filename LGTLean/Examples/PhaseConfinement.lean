/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopLawReflection
import LGTLean.Models.YangMills.ChargeSector

/-!
# No deconfinement for gauge groups that contain all phases: the basic inequality

Pure gauge theory of a compact group of matrices that contains the phases `e^{i θ} 1`, as `U(1)` and
`U(N)`, on any finite lattice, without a cutoff of the links, with

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e > 0`,

for magnetic couplings `β_p` of any size and phase. For all real functions `θ` of the vertices, at
every temperature `T = 1/β₀`,

`|Z_{xy}| ≤ N² exp (-(θ_y - θ_x) + Σ_{e : v → w} Y (θ_v - θ_w)² T / (3 a_e)) Z`

(`LGT.YangMills.IsPureThermal.norm_staticPartition_le_of_phases`), with a number `Y` of the group:
`1 = Σ_a y_a T_a`, `Y = |y|²`, which is `2 N`. The magnetic couplings do not enter.

*Proof.* This is the method of McBryan and Spencer for the gauge transformations. In the sector of
the static charges `Σ_e (θ_v - θ_w) Q_e = θ_y - θ_x` for the abelian fluxes `Q_e`. So `H` differs
there by a constant from the Hamiltonian `H'` in which `Q_e` is replaced by `Q_e - c_e` in a part of
the electric energy, with `c_e ∝ θ_v - θ_w`. The numbers `c_e` are a constant vector potential, and
`|Tr (e^{-β₀ H'} Γ(g))| ≤ Tr (e^{-β₀ H} Γ(g))` for every gauge transformation
(`LGT.YangMills.IsPureThermal.norm_twistedPartition_shift_le`).

There is no matter: with quarks in the defining representation the static charges are screened, and
the inequality is not true in this form.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
  {c₀ : ℝ} {hb : IsLinkBasis μ hD hU T b ev o c₀} {V E P η : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
  {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z₁ : ℝ}

/-- **The mean over the gauge transformations in the sector**: the mean of the traces with the
characters of the static charges is that with the projection onto the sector. -/
theorem integral_twistedPartition_sector (hb : IsLinkBasis μ hD hU T b ev o c₀)
    {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ} (hq : IsChargedBasis b Q z q)
    (hinj : Function.Injective D) (hψ : Orthonormal ℂ ψ)
    (hs : Summable fun k ↦ Real.exp (-(β₀ * lam k))) (x₀ y₀ : V) :
    ∫ g, pairCharacter D x₀ y₀ g * twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g)
        ∂Measure.pi (fun _ : V ↦ μ) =
      ∫ g, pairCharacter D x₀ y₀ g * twistedPartition β₀ ψ lam
        (linksGaugeL2 b Λ g * sectorL2 Λ q x₀ y₀) ∂Measure.pi (fun _ : V ↦ μ) := by
  set π := Measure.pi fun _ : V ↦ μ with hπ
  have hη : Countable η := by
    have h1 := hs.countable_support
    have h2 : Function.support (fun k ↦ Real.exp (-(β₀ * lam k))) = Set.univ :=
      Set.eq_univ_of_forall fun k ↦ (Real.exp_pos _).ne'
    rw [h2] at h1
    exact Set.countable_univ_iff.1 h1
  -- the exchange of the sum with the integral
  have key : ∀ f' : η → ConfigL2 E κ, (∀ k, ‖f' k‖ ≤ 1) →
      ∫ g, pairCharacter D x₀ y₀ g * ∑' k, (Real.exp (-(β₀ * lam k)) : ℂ) *
          ⟪ψ k, linksGaugeL2 b Λ g (f' k)⟫_ℂ ∂π =
        ∑' k, (Real.exp (-(β₀ * lam k)) : ℂ) *
          ∫ g, pairCharacter D x₀ y₀ g * ⟪ψ k, linksGaugeL2 b Λ g (f' k)⟫_ℂ ∂π := fun f' hf' ↦ by
    have hcont : ∀ k, Continuous fun g : V → G ↦ (Real.exp (-(β₀ * lam k)) : ℂ) *
        (pairCharacter D x₀ y₀ g * ⟪ψ k, linksGaugeL2 b Λ g (f' k)⟫_ℂ) := fun k ↦
      continuous_const.mul ((continuous_pairCharacter (hD := hD) x₀ y₀).mul
        (continuous_inner_linksGaugeL2 hb _ _))
    have hint : ∀ k, Integrable (fun g : V → G ↦ (Real.exp (-(β₀ * lam k)) : ℂ) *
        (pairCharacter D x₀ y₀ g * ⟪ψ k, linksGaugeL2 b Λ g (f' k)⟫_ℂ)) π := fun k ↦
      (hcont k).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hbd : ∀ k (g : V → G), ‖(Real.exp (-(β₀ * lam k)) : ℂ) *
        (pairCharacter D x₀ y₀ g * ⟪ψ k, linksGaugeL2 b Λ g (f' k)⟫_ℂ)‖ ≤
          Real.exp (-(β₀ * lam k)) * (Fintype.card n : ℝ) ^ 2 := fun k g ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h2 : ‖⟪ψ k, linksGaugeL2 b Λ g (f' k)⟫_ℂ‖ ≤ 1 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hψ.1, one_mul]
        exact (norm_linksGaugeL2_apply_le (hb := hb) g _).trans (hf' k)
      exact (mul_le_mul (norm_pairCharacter_le (hU := hU) x₀ y₀ g) h2
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have h1 := hasSum_integral_of_summable_integral_norm hint
      (Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun g ↦ norm_nonneg _) (fun k ↦
        (integral_mono (hint k).norm (integrable_const _) (hbd k)).trans_eq (by
          rw [integral_const, probReal_univ, one_smul])) (hs.mul_right _))
    simp only [integral_const_mul] at h1
    rw [h1.tsum_eq]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    beta_reduce
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  simp only [twistedPartition]
  refine (key ψ fun k ↦ (hψ.1 k).le).trans (Eq.trans ?_
    (key (fun k ↦ sectorL2 Λ q x₀ y₀ (ψ k)) fun k ↦ ?_).symm)
  · exact tsum_congr fun k ↦ by
      rw [integral_inner_gauge_sector hb hq hinj]
  · have h1 : ‖sectorL2 Λ q x₀ y₀ (ψ k)‖ ^ 2 ≤ ‖ψ k‖ ^ 2 := by
      rw [← tsum_norm_sq, ← tsum_norm_sq (ψ k)]
      refine (FluxTail.summable_norm_sq _).tsum_le_tsum (fun x ↦ ?_)
        (FluxTail.summable_norm_sq _)
      rw [sectorL2_apply, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (norm_pairIndicator_le q x₀ y₀ x)) 2
    rw [hψ.1] at h1
    exact le_of_sq_le_sq h1 zero_le_one

variable [μ.IsOpenPosMeasure]

/-- **The basic inequality for gauge groups that contain all phases.** Let `1 = Σ_a y_a T_a` and
`Y = |y|²`. For the pure gauge theory `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e > 0`, with
couplings `β_p` of any size and phase, on any finite lattice, without a cutoff, at every inverse
temperature `β₀ > 0`, and for every real function `θ` of the vertices,

`|Z_{xy}| ≤ N² exp (-(θ_y - θ_x) + Σ_{e : v → w} Y (θ_v - θ_w)² / (3 a_e β₀)) Z`. -/
theorem IsPureThermal.norm_staticPartition_le_of_phases
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z₁) (hT : IsColourBasis T)
    (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D) {Q : lieAlgebra D} {z : ℝ → G}
    {q : κ → ℝ} (hq : IsChargedBasis b Q z q) {y : ι → ℝ} (hy : Q = ∑ i, (y i : ℂ) • T i) {Y : ℝ}
    (hYy : Y = ∑ i, y i ^ 2) (hY : 0 < Y) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀) (θ : V → ℝ)
    (x₀ y₀ : V) :
    ‖staticPartition μ b Λ β₀ ψ lam x₀ y₀‖ ≤ (Fintype.card n : ℝ) ^ 2 *
      Real.exp (-(θ y₀ - θ x₀) +
        ∑ e, Y * (θ (Λ.src e) - θ (Λ.dst e)) ^ 2 / (3 * a e * β₀)) *
        (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re := by
  classical
  set π := Measure.pi fun _ : V ↦ μ with hπ
  have hev0 := hb.ev_nonneg_of_isColourBasis hT
  have hle : ∀ k, ev k ≤ 4 * (ev k - 3 / (4 * Y) * q k ^ 2) := fun k ↦ by
    subst hYy
    exact (hq.isLinkBasis_shift hb hTh hy hY).2 k
  -- the shifts
  set c : E → ℝ := fun e ↦ 2 * Y * (θ (Λ.src e) - θ (Λ.dst e)) / (3 * a e * β₀) with hc
  set S := ∑ i, hb.magneticOperator (β i) (plaq i).2.steps with hS
  set u' : (E → κ) → ℝ := fun x ↦ ∑ e, (a e * ev (x e) +
    3 * a e / (4 * Y) * ((q (x e) - c e) ^ 2 - q (x e) ^ 2)) with hu'
  have hu'le : ∀ x, ∑ e, a e / 4 * ev (x e) ≤ u' x := fun x ↦ by
    rw [hu']
    beta_reduce
    rw [sum_energy_eq]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun e _ ↦ ?_) (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (div_nonneg (by linarith [ha e]) (by positivity)) (sq_nonneg _))
    have := mul_le_mul_of_nonneg_left (hle (x e)) (ha e).le
    linarith
  -- the thermal family of the shifted energy
  obtain ⟨η', ψ', lam', p', z', h', -, hψ', -⟩ := exists_isThermalFamily (β := β₀) (u := u')
    (T := S) (fun x ↦ (Finset.sum_nonneg fun e _ ↦ mul_nonneg (by linarith [ha e])
      (hev0 _)).trans (hu'le x)) hβ₀
    (Summable.of_nonneg_of_le (fun x ↦ (Real.exp_pos _).le)
      (fun x ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hu'le x) hβ₀.le)))
      (summable_exp_neg_sum (β := β₀) (u := fun e k ↦ a e / 4 * ev k) fun e ↦
        (summable_exp_ev hb hT (s := β₀ * (a e / 4))
          (mul_pos hβ₀ (by linarith [ha e]))).congr fun k ↦ by rw [mul_assoc]))
    (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) ⊤ isClosed_univ
    (fun h0 ↦ by
      have h1 : ketL2 (fun _ : E ↦ o) ∈ (⊥ : Submodule ℂ (ConfigL2 E κ)) := h0 ▸ Submodule.mem_top
      have h2 := orthonormal_ketL2.1 (fun _ : E ↦ o)
      rw [(Submodule.mem_bot ℂ).1 h1, norm_zero] at h2
      exact zero_ne_one h2)
    (fun _ _ ↦ Submodule.mem_top) fun _ _ _ _ _ ↦ Submodule.mem_top
  replace hψ' := fun x ↦ hψ' x Submodule.mem_top
  -- the traces in the sector
  set r : ℝ := (θ y₀ - θ x₀) / β₀ - ∑ e, 3 * a e / (4 * Y) * c e ^ 2 with hr
  have hsector : ∀ g : V → G,
      twistedPartition β₀ ψ lam (linksGaugeL2 b Λ g * sectorL2 Λ q x₀ y₀) =
        (Real.exp (-(β₀ * r)) : ℂ) *
          twistedPartition β₀ ψ' lam' (linksGaugeL2 b Λ g * sectorL2 Λ q x₀ y₀) := fun g ↦ by
    refine h.thermal.twistedPartition_eq_of_shift h'
      (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) h.complete hψ'
      (isSelfAdjoint_sectorL2 (Λ := Λ) q x₀ y₀) (sectorL2_magnetic hb hq hinj x₀ y₀ plaq β)
      (sectorL2_apply q x₀ y₀) (fun x hx ↦ ?_)
      (fun f ↦ congrArg (linksGaugeL2 b Λ g) (sectorL2_sectorL2 q x₀ y₀ f)) fun f ↦ ?_
    · have h1 : IsPairSector Λ q x₀ y₀ x := by
        by_contra h2
        exact hx (ite_eq_right h2)
      have h2 : ∀ e, 3 * a e / (4 * Y) * ((q (x e) - c e) ^ 2 - q (x e) ^ 2) =
          3 * a e / (4 * Y) * c e ^ 2 -
            1 / β₀ * ((θ (Λ.src e) - θ (Λ.dst e)) * q (x e)) := fun e ↦ by
        have := ha e
        rw [hc]
        field_simp
        ring
      rw [hu', hr]
      simp only [Finset.sum_add_distrib, h2, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, h1 θ]
      ring
    · change sectorL2 Λ q x₀ y₀ (linksGaugeL2 b Λ g (sectorL2 Λ q x₀ y₀ f)) = _
      rw [sectorL2_linksGaugeL2 hb hq hinj, sectorL2_sectorL2]
      rfl
  have h1 : staticPartition μ b Λ β₀ ψ lam x₀ y₀ = (Real.exp (-(β₀ * r)) : ℂ) *
      ∫ g, pairCharacter D x₀ y₀ g * twistedPartition β₀ ψ' lam' (linksGaugeL2 b Λ g) ∂π := by
    rw [integral_twistedPartition_sector hb hq hinj h'.orthonormal h'.summable_exp,
      ← integral_const_mul]
    refine (integral_twistedPartition_sector hb hq hinj h.thermal.orthonormal
      h.thermal.summable_exp x₀ y₀).trans (integral_congr_ae (.of_forall fun g ↦ ?_))
    beta_reduce
    rw [hsector]
    ring
  -- the domination
  have hZi : Integrable (loopPartition b Λ β₀ ψ lam) π :=
    h.continuous_loopPartition.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : ‖∫ g, pairCharacter D x₀ y₀ g * twistedPartition β₀ ψ' lam' (linksGaugeL2 b Λ g) ∂π‖ ≤
      (Fintype.card n : ℝ) ^ 2 * (∫ g, loopPartition b Λ β₀ ψ lam g ∂π).re := by
    have h3 : (∫ g, loopPartition b Λ β₀ ψ lam g ∂π).re =
        ∫ g, (loopPartition b Λ β₀ ψ lam g).re ∂π := (integral_re hZi).symm
    rw [h3, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hZi.re.const_mul _) (.of_forall fun g ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_pairCharacter_le (hU := hU) x₀ y₀ g)
      (h.norm_twistedPartition_shift_le x₀ hT hTh hinj hq hy hYy hY ha hβ₀ c h' hψ' g)
      (norm_nonneg _) (by positivity)
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h4 : -(β₀ * r) = -(θ y₀ - θ x₀) +
      ∑ e, Y * (θ (Λ.src e) - θ (Λ.dst e)) ^ 2 / (3 * a e * β₀) := by
    have h5 : ∀ e, Y * (θ (Λ.src e) - θ (Λ.dst e)) ^ 2 / (3 * a e * β₀) =
        β₀ * (3 * a e / (4 * Y) * c e ^ 2) := fun e ↦ by
      have := ha e
      rw [hc]
      field_simp
      ring
    simp only [h5]
    rw [← Finset.mul_sum, hr, mul_sub, mul_div_cancel₀ _ hβ₀.ne']
    ring
  rw [← h4]
  calc _ ≤ Real.exp (-(β₀ * r)) *
        ((Fintype.card n : ℝ) ^ 2 * (∫ g, loopPartition b Λ β₀ ψ lam g ∂π).re) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

end YangMills

end LGT
