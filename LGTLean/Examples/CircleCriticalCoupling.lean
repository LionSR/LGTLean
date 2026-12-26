/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleMonotone
import LGTLean.Examples.MagneticTransition

/-!
# The critical coupling of compact QED at positive temperature in at least three space dimensions

The gauge group `U(1)` on the torus `(ℤ/L)^d`, without a cutoff of the links, with the Gauss law and

`H = a Σ_e E_e² + β Σ_p (U_p + h.c.)`, `a > 0`, `β ≤ 0` of **any** size.

The electric energy of the flux `m` is `m²/2`. Let `Z` be the partition function on the
gauge-invariant states at the temperature `T` and `Z_{xy}` that with a static charge at `x` and the
opposite one at `y ≠ x` (`LGT.YangMills.IsCirclePartition`).

**Main result** (`LGT.YangMills.exists_circle_criticalCoupling`). For `d ≥ 3` there are `s₁ > 0`,
`M` and a nondecreasing function `ρ` of `|β|/T`, `s₁ ≤ ρ(y) ≤ M (1 + y)`, such that

* for every `a > T ρ(|β|/T)` the charges are linearly confined, `Z_{xy} ≤ C e^{-σ |x-y|} Z` with
  `σ > 0`, uniformly in `L`;
* for no `a < T ρ(|β|/T)` is there such a bound;
* for every `a ≤ T s₁` and **every** `β ≤ 0`, `Z_{xy} ≥ Z/2` for all `x ≠ y` and every even `L`: the
  free energy is bounded uniformly in the distance and in the volume.

For `d ≤ 2` the free energy is not bounded at any temperature
(`LGT.YangMills.exists_unitary_no_deconfinement`).

*Proof.* `Z_{xy}/Z` decreases with `a/T` and increases with `|β|/T`
(`LGT.YangMills.IsPureThermal.circle_static_mul_le`). The third item is therefore the case `β = 0`,
`LGT.YangMills.circle_deconfinement`. Confinement for large `a/T` is
`LGT.YangMills.exists_norm_staticPartition_pow_le`.

**Scope.** For `T s₁ < a < T ρ(|β|/T)` only the absence of a linear bound that is uniform in `L` is
proved, and nothing at `a = T ρ(|β|/T)`. With `a` and `β ≠ 0` fixed it does not follow that the
temperatures with confinement form an interval, since `a/T` and `|β|/T` decrease together. The
lattice spacing is fixed.

A regime without confinement at positive temperature in three or more space dimensions is announced
in the abstract of C. Borgs and E. Seiler, Commun. Math. Phys. 91, 329 (1983), and confinement at
strong coupling and low temperature with continuous time in that of C. Borgs, Commun. Math. Phys.
116, 309 (1988). The papers were not read.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.CircleIrreps LGT.QuantumDouble
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

variable {κ : Type}

/-- **The partition functions of compact QED** on `(ℤ/L)^d` at the temperature `T`: `Z` is the sum
of `e^{-ω/T}` over the energies of the gauge-invariant states, and `Z₁` that over the energies of
the gauge-invariant states with a static charge at `x` and the opposite one at `y`, for
`H = a Σ_e E_e² + β Σ_p (U_p + h.c.)`. -/
def IsCirclePartition (b : Module.Basis κ ℂ (Space (zpowHom 1))) (ev : κ → ℝ) (L d : ℕ) [NeZero L]
    (a β T : ℝ) (x y : Fin d → ZMod L) (Z₁ Z : ℝ) : Prop :=
  ∃ (J₀ J : Type)
    (φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ))
    (φ : J → ℓ²((∀ v, (pairColour x y v).Index Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ))
    (ω₀ : J₀ → ℝ) (ω : J → ℝ),
    IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d) (noMatter _ (zpowHom 1)) ev
      (hypercubicSquares L d) (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ₀ ω₀ ∧
    IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index Unit)) b
      (hypercubicTorus L d) (quarkPair (zpowHom 1) x y) ev (hypercubicSquares L d) (fun _ ↦ a)
        (fun _ ↦ (β : ℂ)) φ ω ∧
    HasSum (fun i ↦ Real.exp (-(T⁻¹ * ω₀ i))) Z ∧ HasSum (fun j ↦ Real.exp (-(T⁻¹ * ω j))) Z₁

/-- **Linear confinement**, uniformly in the size of the torus: `Z_{xy} ≤ C e^{-σ |x-y|} Z` for some
`C, σ > 0`, every `L` and all `x ≠ y`. -/
def IsCircleConfining (b : Module.Basis κ ℂ (Space (zpowHom 1))) (ev : κ → ℝ) (d : ℕ)
    (a β T : ℝ) : Prop :=
  ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ (L : ℕ) [NeZero L] (x y : Fin d → ZMod L) (Z₁ Z : ℝ), x ≠ y →
    IsCirclePartition b ev L d a β T x y Z₁ Z → Z₁ ≤ C * Real.exp (-(σ * latticeDist y x)) * Z

variable {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (zpowHom 1)}
  {b : Module.Basis κ ℂ (Space (zpowHom 1))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ (continuous_chargeRep fun _ ↦ 1) (chargeRep_mem_unitaryGroup _) T b ev
    o c₀) (hT : IsColourBasis T) {L d : ℕ} [NeZero L] {a β τ a' β' τ' : ℝ} {x y : Fin d → ZMod L}
  {Z₁ Z Z₁' Z' : ℝ}

include hb hT

/-- The partition functions as integrals over the gauge transformations. -/
theorem IsCirclePartition.exists_thermal (h : IsCirclePartition b ev L d a β τ x y Z₁ Z)
    (ha : 0 < a) (hτ : 0 < τ) (hxy : x ≠ y) :
    ∃ (η : Type) (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ) (lam p : η → ℝ) (z : ℝ),
      IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
        (fun _ ↦ (β : ℂ)) τ⁻¹ ψ lam p z ∧
      Z = (∫ g, loopPartition b (hypercubicTorus L d) τ⁻¹ ψ lam g
        ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ).re ∧
      Z₁ = (staticPartition μ b (hypercubicTorus L d) τ⁻¹ ψ lam x y).re ∧ 0 < Z ∧ 0 < Z₁ := by
  obtain ⟨J₀, J, φ₀, φ, ω₀, ω, hφ₀, hφ, hZ, hZ₁⟩ := h
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
    (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) (inv_pos.2 hτ)
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
  have := hφ.nonempty_quarkPair hb hxy l
  have h3 := pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)
  have h5 := pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)
  have e1 := hZ.unique h3.2.2
  have e2 := hZ₁.unique h5.2.2
  exact ⟨η, ψ, lam, p, z, hth, e1, e2, e1 ▸ h3.1, e2 ▸ h5.1⟩

omit [NeZero L] in
theorem exists_isCirclePartition [NeZero L] (hc : 0 < c₀) (ha : 0 < a) (hτ : 0 < τ) (β : ℝ)
    (hxy : x ≠ y) : ∃ Z₁ Z, IsCirclePartition b ev L d a β τ x y Z₁ Z := by
  obtain ⟨J₀, φ₀, ω₀, hφ₀⟩ := hb.exists_isInvariantEigenbasis (noMatterBasis (Fin d → ZMod L))
    (hypercubicTorus L d) (noMatter _ (zpowHom 1)) hT hc (hypercubicSquares L d) (fun _ ↦ ha)
      fun _ ↦ (β : ℂ)
  obtain ⟨J, φ, ω, hφ⟩ := hb.exists_isInvariantEigenbasis
    (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index Unit)) (hypercubicTorus L d)
      (quarkPair (zpowHom 1) x y) hT hc (hypercubicSquares L d) (fun _ ↦ ha) fun _ ↦ (β : ℂ)
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
    (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) (inv_pos.2 hτ)
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
  have := hφ.nonempty_quarkPair hb hxy l
  exact ⟨_, _, J₀, J, φ₀, φ, ω₀, ω, hφ₀, hφ,
    (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2,
    (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2⟩

/-- **The comparison of two sets of couplings and temperatures.** -/
theorem IsCirclePartition.mul_le (h : IsCirclePartition b ev L d a β τ x y Z₁ Z)
    (h' : IsCirclePartition b ev L d a' β' τ' x y Z₁' Z') (ha : 0 < a) (ha' : 0 < a') (hτ : 0 < τ)
    (hτ' : 0 < τ') (haa : τ'⁻¹ * a' ≤ τ⁻¹ * a) (hβ : β ≤ 0) (hββ : τ'⁻¹ * β' ≤ τ⁻¹ * β)
    (hxy : x ≠ y) : Z₁ * Z' ≤ Z₁' * Z := by
  obtain ⟨η, ψ, lam, p, z, hth, e1, e2, -⟩ := h.exists_thermal hb hT ha hτ hxy
  obtain ⟨η', ψ', lam', p', z', hth', e1', e2', -⟩ := h'.exists_thermal hb hT ha' hτ' hxy
  rw [e1, e2, e1', e2']
  exact IsPureThermal.circle_static_mul_le (β := fun _ ↦ β) (β' := fun _ ↦ β') hT hth hth'
    (fun _ ↦ ha) (fun _ ↦ ha') (inv_pos.2 hτ) (inv_pos.2 hτ') (fun _ ↦ haa) (fun _ ↦ hβ)
    (fun _ ↦ hββ) x y

omit [NeZero L] in
/-- **Confinement persists** if the electric coupling in units of the temperature increases and the
magnetic one decreases. -/
theorem IsCircleConfining.mono (hc : 0 < c₀) (h : IsCircleConfining b ev d a' β' τ') (ha : 0 < a)
    (ha' : 0 < a') (hτ : 0 < τ) (hτ' : 0 < τ') (haa : τ'⁻¹ * a' ≤ τ⁻¹ * a) (hβ : β ≤ 0)
    (hββ : τ'⁻¹ * β' ≤ τ⁻¹ * β) : IsCircleConfining b ev d a β τ := by
  obtain ⟨C, σ, hC, hσ, h⟩ := h
  refine ⟨C, σ, hC, hσ, fun L _ x y Z₁ Z hxy hZ ↦ ?_⟩
  obtain ⟨Z₁', Z', hZ'⟩ := exists_isCirclePartition hb hT hc ha' hτ' β' hxy
  obtain ⟨-, -, -, -, -, -, -, -, hZ0, -⟩ := hZ.exists_thermal hb hT ha hτ hxy
  obtain ⟨-, -, -, -, -, -, -, -, hZ0', -⟩ := hZ'.exists_thermal hb hT ha' hτ' hxy
  have h1 := hZ.mul_le hb hT hZ' ha ha' hτ hτ' haa hβ hββ hxy
  have h2 := mul_le_mul_of_nonneg_right (h L x y Z₁' Z' hxy hZ') hZ0.le
  refine le_of_mul_le_mul_right ?_ hZ0'
  linarith

/-- **The Coulomb phase at high temperature for every `β ≤ 0`**, by the comparison with `β = 0`. -/
theorem IsCirclePartition.le_of_nonpos (h : IsCirclePartition b ev L d a β τ x y Z₁ Z)
    (hc : 0 < c₀) (hd : 3 ≤ d) (hL : Even L) (ha : 0 < a) (hβ : β ≤ 0) (hτ : 0 < τ)
    (hxy : x ≠ y) : (1 - 32 * (d : ℝ) ^ 2 * (Real.exp (τ⁻¹ * a) - 1)) * Z ≤ Z₁ := by
  obtain ⟨W₁, W, hW⟩ := exists_isCirclePartition hb hT hc ha hτ 0 hxy
  have h1 := hW.mul_le hb hT h ha ha hτ hτ le_rfl le_rfl
    (by rw [mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hτ).le hβ) hxy
  obtain ⟨-, -, -, -, -, -, -, -, hZ0, -⟩ := h.exists_thermal hb hT ha hτ hxy
  obtain ⟨-, -, -, -, -, -, -, -, hW0, -⟩ := hW.exists_thermal hb hT ha hτ hxy
  obtain ⟨J₀, J, φ₀, φ, ω₀, ω, hφ₀, hφ, hs, hs₁⟩ := hW
  simp only [Complex.ofReal_zero] at hφ₀ hφ
  have h2 := (circle_deconfinement hb hT hd hL ha (inv_pos.2 hτ) hxy hφ₀ hφ).2.2.2
  rw [hs.tsum_eq, hs₁.tsum_eq] at h2
  refine le_of_mul_le_mul_right ?_ hW0
  have h3 := mul_le_mul_of_nonneg_right h2 hZ0.le
  linarith

omit [NeZero L] in
/-- Confinement at a large electric coupling. -/
theorem exists_isCircleConfining_of_le (hc : 0 < c₀) (d : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 0 ≤ y →
    IsCircleConfining b ev d (M * (1 + y)) (-y) 1 := by
  have hω : ∃ (z₀ : Circle) (ω : ℂ), ω ≠ 1 ∧ zpowHom 1 z₀ = ω • 1 := by
    refine ⟨Circle.exp Real.pi, -1, by norm_num, Matrix.ext fun i j ↦ ?_⟩
    rw [zpowHom_apply, _root_.zpow_one, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  obtain ⟨C, ε₀, y₀, hC, hε₀, hy₀, h⟩ := exists_norm_staticPartition_pow_le hb hT
    injective_zpowHom_one hc hω (12 * d ^ 2 + 2 * d)
  -- a time slice `β₁ = min(1, ε₀ / y)`
  refine ⟨y₀ * (1 + ε₀⁻¹), by positivity, fun y hy ↦ ⟨C, 1, zero_lt_one.trans_le hC, one_pos,
    fun L _ u v Z₁ Z huv hZ ↦ ?_⟩⟩
  have hL : 1 < L := by
    by_contra! hL
    have hL1 : L = 1 := le_antisymm hL (Nat.pos_of_ne_zero (NeZero.ne L))
    subst hL1
    exact huv (Subsingleton.elim _ _)
  have : Fact (1 < L) := ⟨hL⟩
  have hM : 0 < y₀ * (1 + ε₀⁻¹) * (1 + y) := by positivity
  obtain ⟨η, ψ, lam, p, z, hth, e1, e2, hZ0, -⟩ := hZ.exists_thermal hb hT hM one_pos huv
  set β₁ : ℝ := (1 + ε₀⁻¹ * y)⁻¹ with hβ₁
  have hq : 0 < 1 + ε₀⁻¹ * y := by positivity
  have hβ₁0 : 0 < β₁ := inv_pos.2 hq
  have hε : ε₀⁻¹ * ε₀ = 1 := inv_mul_cancel₀ hε₀.ne'
  obtain ⟨-, h2⟩ := h (fun v ↦ by
      refine le_trans ?_ (Nat.le_add_left (2 * d) (12 * d ^ 2))
      convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    (fun v ↦ (card_filter_plaquettes_torus_le v).trans (Nat.le_add_right _ _))
    (fun p ↦ Finset.card_pos.1 (by rw [card_links_hypercubicSquares]; norm_num))
    (fun p ↦ (MatterSites.hypercubicSquares_nodup p).2.le) hth β₁ 0 hβ₁0 (by
      rw [Nat.cast_zero, zero_add, one_mul, inv_one]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))) (fun _ ↦ by
      rw [hβ₁, ← div_eq_inv_mul, le_div_iff₀ hq]
      have h3 : 0 ≤ y₀ * (ε₀⁻¹ + y) := by positivity
      nlinarith) fun _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hy, hβ₁, ← div_eq_inv_mul,
        div_le_iff₀ hq]
      nlinarith
  have h3 := (Complex.re_le_norm _).trans
    (h2 u v (latticeDist v) (latticeDist_self v) (latticeDist_link v))
  rwa [← e1, ← e2, zero_add, pow_one, ← one_mul (latticeDist v u : ℝ)] at h3

omit hb hT [NeZero L] in
/-- Two points at a given distance on a torus with an even number of sites in every direction. -/
theorem exists_latticeDist_eq (hd : 0 < d) {m : ℕ} (hm : 0 < m) [NeZero (4 * m)] :
    ∃ x : Fin d → ZMod (4 * m), x ≠ 0 ∧ latticeDist 0 x = m := by
  set i₀ : Fin d := ⟨0, hd⟩ with hi₀
  set x : Fin d → ZMod (4 * m) := Pi.single i₀ (m : ZMod (4 * m)) with hx
  have hmin : ((m : ZMod (4 * m))).valMinAbs = m := ZMod.valMinAbs_natCast_of_le_half (by omega)
  have hdist : latticeDist 0 x = m := by
    rw [latticeDist, Finset.sum_eq_single i₀]
    · simp only [torusDist, hx, Pi.single_eq_same, Pi.zero_apply, sub_zero, hmin,
        Int.natAbs_natCast]
    · intro i _ hi
      simp [torusDist, hx, Pi.single_eq_of_ne hi]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  refine ⟨x, fun h0 ↦ ?_, hdist⟩
  rw [h0, latticeDist_self] at hdist
  omega

omit [NeZero L] in
/-- There is no linear confinement at high temperature. -/
theorem not_isCircleConfining (hc : 0 < c₀) (hd : 3 ≤ d) (ha : 0 < a) (hβ : β ≤ 0) (hτ : 0 < τ)
    (hs : 32 * (d : ℝ) ^ 2 * (Real.exp (τ⁻¹ * a) - 1) ≤ 1 / 2) :
    ¬ IsCircleConfining b ev d a β τ := by
  rintro ⟨C, σ, hC, hσ, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / σ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 2 * C / σ).trans hm
  have hm1 : 0 < m := Nat.cast_pos.1 hm0
  have : NeZero (4 * m) := ⟨by omega⟩
  obtain ⟨x, hx0, hdist⟩ := exists_latticeDist_eq (d := d) (by omega) hm1
  obtain ⟨Z₁, Z, hZ⟩ := exists_isCirclePartition (L := 4 * m) hb hT hc ha hτ β hx0
  obtain ⟨-, -, -, -, -, -, -, -, hZ0, -⟩ := hZ.exists_thermal hb hT ha hτ hx0
  have h1 := hZ.le_of_nonpos hb hT hc hd ⟨2 * m, by ring⟩ ha hβ hτ hx0
  have h2 := h1.trans (h _ x 0 Z₁ Z hx0 hZ)
  have h3 := le_of_mul_le_mul_right h2 hZ0
  rw [hdist, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h3
  have h4 := Real.add_one_le_exp (σ * m)
  rw [div_lt_iff₀ hσ] at hm
  have h5 : 1 / 2 * Real.exp (σ * m) ≤ C :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans h3
  linarith

omit [NeZero L] in
/-- **The critical coupling of compact QED at positive temperature in at least three space
dimensions.** On the tori `(ℤ/L)^d`, `d ≥ 3`, without a cutoff of the links, let
`H = a Σ_e E_e² + β Σ_p (U_p + h.c.)` with `a > 0` and **any** `β ≤ 0`, with the Gauss law. There
are `s₁ > 0`, `M` and a nondecreasing function `ρ` of `|β|/T`, `s₁ ≤ ρ(y) ≤ M (1 + y)`, such that at
every temperature `T > 0`

* for `a > T ρ(|β|/T)` the free energy of two static charges grows at least linearly in their
  distance, uniformly in `L`;
* for `a < T ρ(|β|/T)` it does not;
* for `a ≤ T s₁`, whatever `β ≤ 0` is, `Z_{xy} ≥ Z/2 > 0` for all `x ≠ y` and every even `L`. -/
theorem exists_circle_criticalCoupling (hc : 0 < c₀) {d : ℕ} (hd : 3 ≤ d) :
    ∃ (ρ : ℝ → ℝ) (s₁ M : ℝ), 0 < s₁ ∧ MonotoneOn ρ (Set.Ici 0) ∧
      (∀ y, 0 ≤ y → s₁ ≤ ρ y ∧ ρ y ≤ M * (1 + y)) ∧
      ∀ {a β T : ℝ}, 0 < a → β ≤ 0 → 0 < T →
        (T * ρ (|β| / T) < a → IsCircleConfining b ev d a β T) ∧
        (a < T * ρ (|β| / T) → ¬ IsCircleConfining b ev d a β T) ∧
        (a ≤ T * s₁ → ∀ (L : ℕ) [NeZero L], Even L → ∀ (x y : Fin d → ZMod L) (Z₁ Z : ℝ), x ≠ y →
          IsCirclePartition b ev L d a β T x y Z₁ Z → 0 < Z ∧ Z / 2 ≤ Z₁) := by
  obtain ⟨M, hM, hconf⟩ := exists_isCircleConfining_of_le hb hT hc d
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  set δ : ℝ := 1 / (64 * (d : ℝ) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  set s₁ := Real.log (1 + δ) with hs₁
  have hs₁0 : 0 < s₁ := Real.log_pos (by linarith)
  have hsmall : ∀ s, s ≤ s₁ → 32 * (d : ℝ) ^ 2 * (Real.exp s - 1) ≤ 1 / 2 := fun s hs ↦ by
    have h1 : Real.exp s ≤ 1 + δ := by
      rw [← Real.exp_log (by linarith : 0 < 1 + δ)]
      exact Real.exp_le_exp.2 hs
    calc 32 * (d : ℝ) ^ 2 * (Real.exp s - 1) ≤ 32 * (d : ℝ) ^ 2 * δ :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by
          rw [hδ]
          field_simp
          norm_num
  set A : ℝ → Set ℝ := fun y ↦ {s | 0 < s ∧ IsCircleConfining b ev d s (-y) 1} with hA
  have hMA : ∀ y, 0 ≤ y → M * (1 + y) ∈ A y := fun y hy ↦ ⟨by positivity, hconf y hy⟩
  have hlow : ∀ y, 0 ≤ y → ∀ s ∈ A y, s₁ ≤ s := fun y hy s hs ↦ by
    by_contra! h
    exact not_isCircleConfining hb hT hc hd hs.1 (neg_nonpos.2 hy) one_pos
      (hsmall _ (by rw [inv_one, one_mul]; exact h.le)) hs.2
  have hbdd : ∀ y, 0 ≤ y → BddBelow (A y) := fun y hy ↦ ⟨s₁, hlow y hy⟩
  refine ⟨fun y ↦ sInf (A y), s₁, M, hs₁0, fun y hy y' hy' hyy ↦ ?_, fun y hy ↦
    ⟨le_csInf ⟨_, hMA y hy⟩ (hlow y hy), csInf_le (hbdd y hy) (hMA y hy)⟩,
    fun {a β T} ha hβ hT0 ↦ ?_⟩
  · exact csInf_le_csInf (hbdd y hy) ⟨_, hMA y' hy'⟩ fun s hs ↦
      ⟨hs.1, hs.2.mono hb hT hc hs.1 hs.1 one_pos one_pos le_rfl (neg_nonpos.2 hy) (by linarith)⟩
  · have hy : 0 ≤ |β| / T := by positivity
    have e1 : -(|β| / T) = T⁻¹ * β := by
      rw [abs_of_nonpos hβ, neg_div, neg_neg, div_eq_inv_mul]
    dsimp only
    refine ⟨fun h ↦ ?_, fun h hcf ↦ ?_, fun h L _ hL x y Z₁ Z hxy hZ ↦ ?_⟩
    · rw [mul_comm, ← lt_div_iff₀ hT0, div_eq_inv_mul a] at h
      obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt ⟨_, hMA _ hy⟩ h
      exact hs.2.mono hb hT hc ha hs.1 hT0 one_pos (by rw [inv_one, one_mul]; exact hsa.le) hβ
        (by rw [inv_one, one_mul, e1])
    · rw [mul_comm, ← div_lt_iff₀ hT0, div_eq_inv_mul a] at h
      have hpos : 0 < T⁻¹ * a := by positivity
      refine h.not_ge (csInf_le (hbdd _ hy) ⟨hpos, ?_⟩)
      exact hcf.mono hb hT hc hpos ha one_pos hT0 (by rw [inv_one, one_mul]) (neg_nonpos.2 hy)
        (by rw [inv_one, one_mul, e1])
    · obtain ⟨-, -, -, -, -, -, -, -, hZ0, -⟩ := hZ.exists_thermal hb hT ha hT0 hxy
      have h1 := hZ.le_of_nonpos hb hT hc hd hL ha hβ hT0 hxy
      have h2 := hsmall (T⁻¹ * a) (by rwa [inv_mul_le_iff₀ hT0])
      refine ⟨hZ0, le_trans ?_ h1⟩
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hZ0.le

end YangMills

end LGT

end
