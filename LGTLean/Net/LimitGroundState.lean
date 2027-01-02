/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GappedLimitState
import LGTLean.Net.State

/-!
# Limits of ground states of finite systems whose terms converge

Let `Φ` be a potential of finite range on an infinite set `𝔼` of sites, without on-site energies of
its own, and let `Φ'_n` be potentials of finite range, with the same constants, on finite regions
`Λ_n` that exhaust the sites. Every term converges in the norm, `Φ'_n(Z) → Φ(Z)`
(`ManyBody.ConvergesTermwise`). So the finite systems may have their own terms at the boundary, as
in `ManyBody.ConvergesLocally`, and also couplings that change with `n`.

* `ManyBody.ConvergesTermwise.tendsto_conj`: **the evolutions of the finite systems converge to the
  dynamics of the infinite system**, in the norm on every quasi-local operator.
* `ManyBody.ConvergesTermwise.isGroundState`: let `ψ_n` be unit vectors of the lowest energy in
  finite-dimensional spaces `F_n` that the Hamiltonians preserve, such that every local operator
  maps `ψ_n` into `F_n` for large `n`. **If the means of all quasi-local operators in `ψ_n`
  converge, the limit is a ground state of the dynamics of the infinite system**
  (`ManyBody.IsGroundState`).
* `ManyBody.ConvergesTermwise.exists_isGroundState`: if the local operators are in the span of a
  countable set, there is a subsequence with such a limit.

No gap is assumed, and the limit need not be unique: different sequences, for example with couplings
that approach the limit from two sides, may have different limits.

*Proof.* The norm distance of the evolutions in a ball and in the infinite system is bounded by the
constants only, and in a ball they depend continuously on the terms. In the finite system
`⟨X ψ, e^{it(H - e)} X ψ⟩` is a sum of exponentials `e^{ita}` with `a ≥ 0`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology MeasureTheory LGT PeriodicAverage
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} {I : Type*} {l : Filter I}

/-! ### The evolution of a bounded Hamiltonian -/

section Bounded

variable {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-- Without on-site energies the evolution is `e^{itH} X e^{-itH}` with a bounded `H`. -/
theorem conj_onSiteFlow_zero (hΦs : star Φ = Φ) (Λ : Finset 𝔼) (t : ℝ)
    (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    (onSiteFlow (fun _ _ ↦ 0) hΦs Λ).conj t X = flow (Potential.totalOn Λ Φ) t X := by
  have hsa := Potential.isSelfAdjoint_totalOn hΦs Λ
  have h1 : onSiteFlow (fun _ _ ↦ 0) hΦs Λ = UnitaryFlow.ofBounded _ hsa := by
    refine UnitaryFlow.eq_of_forall_mem _ (B := fun f ↦ -Complex.I • Potential.totalOn Λ Φ f)
      (fun f ↦ ?_) fun f ↦ UnitaryFlow.mem_generatorGraph_ofBounded _ _ f
    have h2 : (f, 0) ∈
        (diagonalFlow fun k : 𝔼 → κ ↦ ∑ x ∈ Λ, (fun _ _ ↦ (0 : ℝ)) x (k x)).generatorGraph :=
      mem_generatorGraph_diagonalFlow_iff.2 fun k ↦ by simp
    have h3 := UnitaryFlow.mem_generatorGraph_perturb (isSymmetric_totalOn hΦs Λ) h2
    rwa [zero_sub, ← neg_smul] at h3
  rw [h1, UnitaryFlow.conj_ofBounded]

/-- `e^{itH} X e^{-itH}` is continuous in `H` and `t`. -/
theorem continuous_flow {A : Type*} [CStarAlgebra A] (X : A) :
    Continuous fun p : A × ℝ ↦ flow p.1 p.2 X := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : Continuous fun x : A ↦ NormedSpace.exp x := NormedSpace.exp_continuous
  unfold flow
  exact ((h1.comp (by fun_prop)).mul continuous_const).mul (h1.comp (by fun_prop))

theorem tendsto_flow {A : Type*} [CStarAlgebra A] {H' : I → A} {H : A} (hH : Tendsto H' l (𝓝 H))
    (t : ℝ) (X : A) : Tendsto (fun i ↦ flow (H' i) t X) l (𝓝 (flow H t X)) :=
  Tendsto.comp (g := fun p : A × ℝ ↦ flow p.1 p.2 X) (f := fun i ↦ (H' i, t)) (y := 𝓝 (H, t))
    ((continuous_flow X).tendsto (H, t)) (hH.prodMk_nhds tendsto_const_nhds)

theorem tendsto_totalOn {Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ Z, Tendsto (fun i ↦ Φ' i Z) l (𝓝 (Φ Z))) (B : Finset 𝔼) :
    Tendsto (fun i ↦ Potential.totalOn B (Φ' i)) l (𝓝 (Potential.totalOn B Φ)) := by
  simp only [Potential.totalOn]
  exact tendsto_finsetSum _ fun Z _ ↦ h Z

/-- The norm of `a - e` from intermediate operators. -/
theorem norm_sub_lt_of_four {A : Type*} [NormedRing A] {a b c c' e : A} {δ ε : ℝ}
    (h1 : ‖a - b‖ ≤ δ) (h2 : ‖b - c‖ ≤ δ) (h3 : ‖c - c'‖ < ε / 2) (h4 : ‖c' - e‖ ≤ δ)
    (h5 : 3 * δ < ε / 2) : ‖a - e‖ < ε := by
  calc ‖a - e‖ = ‖((a - b) + (b - c) + (c' - e)) + (c - c')‖ := by congr 1; abel
    _ ≤ (‖a - b‖ + ‖b - c‖ + ‖c' - e‖) + ‖c - c'‖ :=
      (norm_add_le _ _).trans (add_le_add_left norm_add₃_le _)
    _ < ε := by linarith

end Bounded

/-! ### Systems whose terms converge -/

variable [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ}
  {χ K : ℝ} {Λ : I → Finset 𝔼} {Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-- **Finite systems whose terms converge** to those of the infinite system: potentials of finite
range, with the same constants, whose regions exhaust the sites. -/
structure ConvergesTermwise (l : Filter I) (Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (Λ : I → Finset 𝔼) (Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ρ : 𝔼 → ℕ) (s q : ℕ)
    (χ K : ℝ) : Prop where
  /-- The infinite system. -/
  limit : IsFiniteRange Φ ρ s q χ K
  /-- The finite systems. -/
  finite : ∀ i, IsFiniteRange (Φ' i) ρ s q χ K
  /-- Every ball is in the regions, eventually. -/
  ball_subset : ∀ R : ℕ, ∀ᶠ i in l, ∀ x, ρ x ≤ R → x ∈ Λ i
  /-- The terms converge. -/
  tendsto : ∀ Z, Tendsto (fun i ↦ Φ' i Z) l (𝓝 (Φ Z))

omit [DecidableEq 𝔼] in
theorem tendsto_tailError (s q : ℕ) (χ K : ℝ) (r : ℕ) (t c : ℝ) :
    Tendsto (fun R ↦ 3 * (tailError s q χ K r R t * c)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun R : ℕ ↦ ((1 : ℝ) / 2) ^ R) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (((h2.const_mul (4 ^ r * 2 ^ s * (χ * K))).const_mul
    (2 * |t| * Real.exp (2 * (4 ^ s * q * χ) * |t|))).mul_const c).const_mul 3
  simpa [tailError] using h3

omit [DecidableEq 𝔼] in
theorem tailError_le_abs (hχ : 0 ≤ χ) (r R : ℕ) {t T : ℝ} (ht : |t| ≤ T) :
    tailError s q χ K r R t ≤ |tailError s q χ K r R T| := by
  have hT0 : 0 ≤ T := (abs_nonneg t).trans ht
  refine (le_abs_self _).trans ?_
  have p1 : 0 ≤ 2 * |t| * Real.exp (2 * (4 ^ s * q * χ) * |t|) := by positivity
  have p2 : 0 ≤ 2 * |T| * Real.exp (2 * (4 ^ s * q * χ) * |T|) := by positivity
  rw [tailError, tailError, abs_mul (2 * |t| * _), abs_mul (2 * |T| * _), abs_of_nonneg p1,
    abs_of_nonneg p2, abs_of_nonneg hT0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  gcongr

/-- The norm of `a - e` from intermediate operators. -/
private theorem dist_five {A : Type*} [SeminormedAddCommGroup A] {a b c d e f : A} {ε : ℝ}
    (h1 : ‖a - b‖ < ε / 8) (h2 : ‖b - c‖ ≤ ε / 8) (h3 : ‖c - d‖ < ε / 8) (h4 : ‖e - d‖ ≤ ε / 8)
    (h5 : ‖f - e‖ < ε / 8) : ‖a - f‖ < ε := by
  have h6 := (norm_nonneg _).trans_lt h1
  rw [norm_sub_rev] at h4 h5
  calc ‖a - f‖ = ‖((a - b) + (b - c) + (c - d)) + ((d - e) + (e - f))‖ := by congr 1; abel
    _ ≤ (‖a - b‖ + ‖b - c‖ + ‖c - d‖) + (‖d - e‖ + ‖e - f‖) :=
      (norm_add_le _ _).trans (add_le_add norm_add₃_le (norm_add_le _ _))
    _ < ε := by linarith

/-- **The dynamics is continuous in the norm**, without on-site energies. -/
theorem IsFiniteRange.continuous_starDynamics (h : IsFiniteRange Φ ρ s q χ K)
    (X : quasiLocalStarAlgebra 𝔼 κ) :
    Continuous fun t ↦ h.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X := by
  have hχK : 0 ≤ χ := h.strength_nonneg
  refine continuous_iff_continuousAt.2 fun t₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X (ε := ε / 8) (by positivity)
  set D := fun t ↦ h.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t with hD
  have hDn : ∀ t Z, ‖D t Z‖ = ‖Z‖ := fun t Z ↦
    h.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t ⟨Z.val, Z.property⟩
  set r := S₀.sup ρ with hr
  have hS : ∀ x ∈ S₀, ρ x ≤ r := fun x hx ↦ Finset.le_sup hx
  set T := |t₀| + 1 with hT
  have hlim : Tendsto (fun R ↦ |tailError s q χ K r R T| * ‖Y.val‖) atTop (𝓝 0) := by
    have h1 := (tendsto_tailError s q χ K r T ‖Y.val‖).abs.const_mul (1 / 3 : ℝ)
    rw [abs_zero, mul_zero] at h1
    refine h1.congr fun R ↦ ?_
    rw [abs_mul, abs_mul, abs_norm, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring
  obtain ⟨R, hRε, hR⟩ := ((hlim.eventually_lt_const (by positivity : 0 < ε / 8)).and
    (eventually_ge_atTop r)).exists
  set B := h.ball R
  have hB : ∀ t, |t| ≤ T → ‖(D t Y).val - flow (Potential.totalOn B Φ) t Y.val‖ ≤ ε / 8 :=
    fun t ht ↦ by
      have h1 := h.norm_dynamics_sub_conj_le (fun _ _ ↦ 0) (Λ := B) (R := R) subset_rfl hS hR
        (X := ⟨Y.val, Y.property⟩) hY t
      rw [conj_onSiteFlow_zero] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (tailError_le_abs hχK r R ht)
        (norm_nonneg _)).trans hRε.le)
  have hc := LGT.PeriodicAverage.continuous_flow (Potential.totalOn B Φ) Y.val
  filter_upwards [Metric.tendsto_nhds.1 (hc.tendsto t₀) (ε / 8) (by positivity),
    Metric.ball_mem_nhds t₀ one_pos] with t ht1 ht2
  have ht : |t| ≤ T := by
    rw [Metric.mem_ball, Real.dist_eq] at ht2
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have e1 : ‖D t X - D t Y‖ < ε / 8 := by rw [← map_sub, hDn]; exact hXY
  have e2 : ‖D t₀ X - D t₀ Y‖ < ε / 8 := by rw [← map_sub, hDn]; exact hXY
  have e3 := hB t ht
  have e4 := hB t₀ (by linarith)
  rw [dist_eq_norm] at ht1 ⊢
  exact dist_five (A := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) e1 e3 ht1 e4 e2

namespace ConvergesTermwise

variable (h : ConvergesTermwise l Φ' Λ Φ ρ s q χ K)
include h

/-- **The evolutions of the finite systems converge** to the dynamics of the infinite system, in the
norm. -/
theorem tendsto_conj (t : ℝ) (X : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun i ↦ (onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).conj t X.val) l
      (𝓝 (h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X).val) := by
  -- the local observables
  have key : ∀ (S₀ : Finset 𝔼) (Y : (configNet 𝔼 κ).quasiLocal),
      Y.val ∈ (configNet 𝔼 κ).region S₀ → ∀ ε > 0, ∀ᶠ i in l,
        ‖(onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).conj t Y.val -
          (h.limit.isDecayingPotential.dynamics (fun _ _ ↦ 0) t Y).val‖ < ε := by
    intro S₀ Y hY ε hε
    set r := S₀.sup ρ with hr
    have hS : ∀ x ∈ S₀, ρ x ≤ r := fun x hx ↦ Finset.le_sup hx
    obtain ⟨R, hRε, hR⟩ := (((tendsto_tailError s q χ K r t ‖Y.val‖).eventually_lt_const
      (half_pos hε)).and (eventually_ge_atTop r)).exists
    have hB := tendsto_flow (tendsto_totalOn h.tendsto (h.limit.ball R)) t Y.val
    filter_upwards [h.ball_subset R, Metric.tendsto_nhds.1 hB (ε / 2) (half_pos hε)] with i hi hi'
    have hb : (h.finite i).ball R = h.limit.ball R := by
      ext x
      rw [IsFiniteRange.mem_ball, IsFiniteRange.mem_ball]
    have h4 := (h.finite i).norm_dynamics_sub_conj_le (fun _ _ ↦ 0) (Λ := Λ i) (R := R)
      (fun x hx ↦ hi x ((h.finite i).mem_ball.1 hx)) hS hR hY t
    have h5 := (h.finite i).norm_dynamics_sub_conj_le (fun _ _ ↦ 0) (Λ := h.limit.ball R) (R := R)
      hb.le hS hR hY t
    have h6 := h.limit.norm_dynamics_sub_conj_le (fun _ _ ↦ 0) (Λ := h.limit.ball R) (R := R)
      subset_rfl hS hR hY t
    rw [conj_onSiteFlow_zero] at h5 h6
    rw [dist_eq_norm] at hi'
    rw [norm_sub_rev] at h4 h6
    exact norm_sub_lt_of_four h4 h5 hi' h6 hRε
  -- the quasi-local observables
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨S₀, Y, hS₀, hXY⟩ := exists_local_near X (ε := ε / 3) (by positivity)
  set Y' : (configNet 𝔼 κ).quasiLocal := ⟨Y.val, Y.property⟩ with hY'
  set X' : (configNet 𝔼 κ).quasiLocal := ⟨X.val, X.property⟩ with hX'
  filter_upwards [key S₀ Y' hS₀ (ε / 3) (by positivity)] with i hi
  change ‖X.val - Y.val‖ < ε / 3 at hXY
  rw [dist_eq_norm, IsDecayingPotential.starDynamics_apply]
  set U := onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)
  set D := h.limit.isDecayingPotential.dynamics (fun _ _ ↦ 0) t
  have h2 : ‖U.conj t X.val - U.conj t Y.val‖ = ‖X.val - Y.val‖ := by
    have h3 : U.conj t X.val - U.conj t Y.val = U.conj t (X.val - Y.val) := by
      simp only [UnitaryFlow.conj, mul_sub, sub_mul]
    rw [h3, UnitaryFlow.conj]
    rw [CStarRing.norm_mul_mem_unitary _ (U.toCLM_mem_unitary _),
      CStarRing.norm_mem_unitary_mul _ (U.toCLM_mem_unitary _)]
  have h3 : ‖(D Y').val - (D X').val‖ = ‖X.val - Y.val‖ := by
    have h4 := h.limit.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t (Y' - X')
    rw [map_sub] at h4
    refine h4.trans ?_
    exact norm_sub_rev Y.val X.val
  calc _ = ‖(U.conj t X.val - U.conj t Y.val) + (U.conj t Y.val - (D Y').val) +
        ((D Y').val - (D X').val)‖ := by congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ < ε := by rw [h2, h3]; linarith [show ‖U.conj t Y.val - (D Y').val‖ < ε / 3 from hi]

end ConvergesTermwise

/-! ### Positive energies -/

/-- The correlation function of a vector in a finite-dimensional space with an eigenbasis of
nonnegative energies. -/
theorem UnitaryFlow.integral_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : UnitaryFlow E) {F : Submodule ℂ E} {ν : Type*} [Fintype ν]
    (b : OrthonormalBasis ν ℂ F) {a : ν → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hV : ∀ k t, V t (b k : E) = Complex.exp (((-(a k * t) : ℝ) : ℂ) * Complex.I) • (b k : E))
    {f : ℝ → ℂ} (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0)
    {x : E} (hx : x ∈ F) : ∫ t, f t * ⟪x, V (-t) x⟫_ℂ = 0 := by
  set c : ν → ℂ := fun k ↦ ⟪(b k : E), x⟫_ℂ with hc
  have hxs : x = ∑ k, c k • (b k : E) := by
    have h1 := congrArg (fun y : F ↦ (y : E)) (b.sum_repr ⟨x, hx⟩)
    simp only [b.repr_apply_apply] at h1
    rw [Submodule.coe_sum] at h1
    exact h1.symm
  have h1 : ∀ t : ℝ, ⟪x, V (-t) x⟫_ℂ = ∑ k, c k * (starRingEnd ℂ) (c k) *
      Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I) := fun t ↦ by
    have h2 : V (-t) x = ∑ k, (c k * Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I)) •
        (b k : E) := by
      conv_lhs => rw [hxs]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hV, smul_smul, show -(a k * -t) = t * a k by ring]
    rw [h2, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm x (b k : E)]
    ring
  have h2 : ∀ k, Integrable fun t : ℝ ↦ f t * Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I) :=
    fun k ↦ hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have h3 : ∀ t : ℝ, f t * ⟪x, V (-t) x⟫_ℂ = ∑ k, c k * (starRingEnd ℂ) (c k) *
      (f t * Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I)) := fun t ↦ by
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [h3]
  rw [integral_finsetSum _ fun k _ ↦ (h2 k).const_mul _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul, hf0 _ (ha k), mul_zero]

/-! ### The limit -/

/-- A positive functional with `ω(1) = 1` as a continuous one. -/
def limitFunctional (ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ) (h1 : ω 1 = 1) :
    quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ :=
  LinearMap.mkContinuous ω.toLinearMap 1 fun X ↦ by
    rw [one_mul]
    exact norm_apply_le_of_map_one h1 X

namespace ConvergesTermwise

variable (h : ConvergesTermwise l Φ' Λ Φ ρ s q χ K) {ψ : I → ConfigL2 𝔼 κ} {e : I → ℝ}
  {F : I → Submodule ℂ (ConfigL2 𝔼 κ)} [∀ i, FiniteDimensional ℂ (F i)]
include h

omit [∀ i, FiniteDimensional ℂ (F i)] in
/-- A limit of eigenvectors of the finite systems is a limit of fixed vectors of the evolutions. -/
theorem isVacuumLimit (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    {ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X))) :
    IsVacuumLimit l (quasiLocalStarAlgebra 𝔼 κ).subtype ω
      (fun t ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t) ψ
      fun i ↦ (onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i) where
  norm_eq_one := hψ1
  fixed := fun i ↦ UnitaryFlow.mem_generator_graph_zero_iff.1
    ((mem_generator_graph_rotate_onSiteFlow_zero_iff _ _ _).2 (by rw [hψe, sub_self]))
  tendsto_state := hω
  tendsto_flow := fun t X ↦ by
    simp only [UnitaryFlow.conj_rotate]
    exact h.tendsto_conj t X
  zero := fun X ↦ Subtype.ext (congrArg (fun Y ↦ Y.val)
    (h.limit.isDecayingPotential.dynamics_zero _ ⟨X.val, X.property⟩))
  add := fun s t X ↦ Subtype.ext (congrArg (fun Y ↦ Y.val)
    (h.limit.isDecayingPotential.dynamics_add _ s t ⟨X.val, X.property⟩))

/-- **A limit of ground states is a ground state.** See the module docstring. -/
theorem isGroundState [l.NeBot] [l.IsCountablyGenerated] (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i)
    (hlow : ∀ i, ∀ x ∈ F i, e i * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    (hloc : ∀ S₀, ∀ᶠ i in l, ∀ X ∈ (configNet 𝔼 κ).region S₀, X (ψ i) ∈ F i)
    {ω : quasiLocalStarAlgebra 𝔼 κ →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X))) :
    IsGroundState (fun t X ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X)
      (limitFunctional ω h1) := by
  set τ := fun t ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t with hτ
  have hv := h.isVacuumLimit hψ1 hψe hω
  have hcont : ∀ A B, Continuous fun t ↦ ω (A * τ t B) := fun A B ↦
    (limitFunctional ω h1).continuous.comp
      (continuous_const.mul (h.limit.continuous_starDynamics B))
  have hτn : ∀ t X, ‖τ t X‖ = ‖X‖ := fun t X ↦
    h.limit.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t ⟨X.val, X.property⟩
  refine ⟨⟨h1, fun X ↦ ?_⟩, fun t X ↦ hv.apply_eq t X, hcont, fun X f hf hf0 ↦ ?_⟩
  · refine ge_of_tendsto (hω _) (Eventually.of_forall fun i ↦ ?_)
    change 0 ≤ ⟪ψ i, (star X.val * X.val) (ψ i)⟫_ℂ
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have h2 := Complex.zero_le_real.2 (sq_nonneg ‖X.val (ψ i)‖)
    rwa [Complex.ofReal_pow] at h2
  change ∫ t, f t * ω (star X * τ t X) = 0
  -- the local operators
  have key : ∀ (S₀ : Finset 𝔼) (Y : quasiLocalStarAlgebra 𝔼 κ),
      Y.val ∈ (configNet 𝔼 κ).region S₀ → ∫ t, f t * ω (star Y * τ t Y) = 0 := fun S₀ Y hY ↦ by
    have hlim : ∀ t, Tendsto (fun i ↦ ⟪Y.val (ψ i),
        ((onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i)) (-t)
          (Y.val (ψ i))⟫_ℂ) l (𝓝 (ω (star Y * τ t Y))) := fun t ↦ by
      have h2 := hv.tendsto_inner (-t) Y Y
      rwa [neg_neg] at h2
    have h2 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
      (F := fun i t ↦ f t * ⟪Y.val (ψ i),
        ((onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i)) (-t)
          (Y.val (ψ i))⟫_ℂ) (f := fun t ↦ f t * ω (star Y * τ t Y))
      (fun t ↦ ‖f t‖ * (‖Y‖ * ‖Y‖))
      (Eventually.of_forall fun i ↦ hf.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (continuous_const.inner
          ((UnitaryFlow.continuous _ _).comp continuous_neg))))
      (Eventually.of_forall fun i ↦ ae_of_all _ fun t ↦ by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
        rw [LinearIsometry.norm_map]
        have h3 := Y.val.le_opNorm (ψ i)
        rw [hψ1, mul_one] at h3
        exact mul_le_mul h3 h3 (norm_nonneg _) (norm_nonneg _))
      (hf.norm.mul_const _) (ae_of_all _ fun t ↦ (hlim t).const_mul _)
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hloc S₀] with i hi
    -- the eigenvectors of the finite system
    set H := Potential.totalOn (Λ i) (Φ' i) with hH
    have hsym : ((H : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ).restrict (hF i)).IsSymmetric :=
      (isSymmetric_totalOn (h.finite i).star_eq (Λ i)).restrict_invariant (hF i)
    set b := hsym.eigenvectorBasis rfl
    have hb : ∀ k, H (b k : ConfigL2 𝔼 κ) =
        ((hsym.eigenvalues rfl k : ℝ) : ℂ) • (b k : ConfigL2 𝔼 κ) := fun k ↦
      congrArg (fun y : F i ↦ (y : ConfigL2 𝔼 κ)) (hsym.apply_eigenvectorBasis rfl k)
    refine (UnitaryFlow.integral_inner_eq_zero _ b
      (a := fun k ↦ hsym.eigenvalues rfl k - e i) (fun k ↦ ?_) (fun k t ↦ ?_) hf hf0
        (hi _ hY)).symm
    · have h3 := hlow i _ (b k).property
      have h4 : ‖(b k : ConfigL2 𝔼 κ)‖ = 1 := b.orthonormal.1 k
      rw [← hH, hb, inner_smul_right, inner_self_eq_norm_sq_to_K, h4] at h3
      simp only [one_pow, mul_one, RCLike.ofReal_one, Complex.ofReal_re] at h3
      linarith
    · rw [UnitaryFlow.rotate_apply, onSiteFlow_zero_apply_of_eigenvector _ _ (hb k), smul_smul,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
  -- the quasi-local operators
  have hn : ∀ Z, ‖ω Z‖ ≤ ‖Z‖ := norm_apply_le_of_map_one h1
  have hint : ∀ Z Z', Integrable fun t ↦ f t * ω (star Z * τ t Z') := fun Z Z' ↦
    hf.mul_bdd (c := ‖Z‖ * ‖Z'‖) (hcont _ _).aestronglyMeasurable (ae_of_all _ fun t ↦ by
      refine (hn _).trans ((norm_mul_le _ _).trans ?_)
      rw [norm_star, hτn])
  by_contra hne
  have hne' : 0 < ‖∫ t, f t * ω (star X * τ t X)‖ := norm_pos_iff.2 hne
  set N := ∫ t, ‖f t‖ with hN
  have hN0 : 0 ≤ N := integral_nonneg fun t ↦ norm_nonneg _
  set δ := min 1 (‖∫ t, f t * ω (star X * τ t X)‖ / (2 * (N * (2 * ‖X‖ + 1) + 1))) with hδ
  have hP : 0 < N * (2 * ‖X‖ + 1) + 1 := by positivity
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X hδ0
  have h3 : ‖Y‖ ≤ ‖X‖ + 1 := by
    have h4 := norm_sub_norm_le Y X
    rw [norm_sub_rev] at h4
    linarith [min_le_left (1 : ℝ) (‖∫ t, f t * ω (star X * τ t X)‖ /
      (2 * (N * (2 * ‖X‖ + 1) + 1)))]
  have h4 : ∀ t, ‖f t * ω (star X * τ t X) - f t * ω (star Y * τ t Y)‖ ≤
      ‖f t‖ * (δ * (2 * ‖X‖ + 1)) := fun t ↦ by
    rw [← mul_sub, norm_mul, ← map_sub]
    refine mul_le_mul_of_nonneg_left ((hn _).trans ?_) (norm_nonneg _)
    have h5 : star X * τ t X - star Y * τ t Y = star (X - Y) * τ t X + star Y * τ t (X - Y) := by
      rw [star_sub, map_sub]
      noncomm_ring
    rw [h5]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [norm_star, norm_star, hτn, hτn]
    nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg (X - Y)]
  have h5 : ‖∫ t, f t * ω (star X * τ t X)‖ ≤ N * (δ * (2 * ‖X‖ + 1)) := by
    have h6 := norm_integral_le_of_norm_le (hf.norm.mul_const (δ * (2 * ‖X‖ + 1)))
      (ae_of_all _ h4)
    rwa [integral_sub (hint X X) (hint Y Y), key S₀ Y hY, sub_zero, integral_mul_const] at h6
  have h6 : δ * (2 * (N * (2 * ‖X‖ + 1) + 1)) ≤ ‖∫ t, f t * ω (star X * τ t X)‖ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith [mul_pos hδ0 hP]

end ConvergesTermwise

/-- **Existence.** There is a subsequence for which the means converge, if the local operators are
in the span of a countable set, and the limit is a ground state. -/
theorem ConvergesTermwise.exists_isGroundState {Λ : ℕ → Finset 𝔼}
    {Φ' : ℕ → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ConvergesTermwise atTop Φ' Λ Φ ρ s q χ K) {ψ : ℕ → ConfigL2 𝔼 κ} {e : ℕ → ℝ}
    {F : ℕ → Submodule ℂ (ConfigL2 𝔼 κ)} [∀ i, FiniteDimensional ℂ (F i)] (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i)
    (hlow : ∀ i, ∀ x ∈ F i, e i * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    (hloc : ∀ S₀, ∀ᶠ i in atTop, ∀ X ∈ (configNet 𝔼 κ).region S₀, X (ψ i) ∈ F i)
    {D : Set (quasiLocalStarAlgebra 𝔼 κ)} (hD : D.Countable)
    (hspan : ∀ S₀, ∀ X : quasiLocalStarAlgebra 𝔼 κ, X.val ∈ (configNet 𝔼 κ).region S₀ →
      X ∈ Submodule.span ℂ D) :
    ∃ (φ : ℕ → ℕ) (ω : quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ), StrictMono φ ∧
      (∀ X, Tendsto (fun n ↦ ⟪ψ (φ n), X.val (ψ (φ n))⟫_ℂ) atTop (𝓝 (ω X))) ∧
        IsGroundState (fun t X ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X) ω := by
  obtain ⟨φ, hφ, hlim⟩ := exists_strictMono_forall_exists_tendsto hD
    (ρ := fun n ↦ vectorState (quasiLocalStarAlgebra 𝔼 κ) (ψ n)) (C := 1) fun n ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
      have h1 := norm_vectorFunctional_apply_le (ψ n) X.val
      rw [hψ1, one_pow, mul_one] at h1
      rw [one_mul]
      exact h1
  obtain ⟨ω, h1, hω⟩ := exists_limitState (fun n ↦ hψ1 (φ n)) fun S₀ X hX ↦
    hlim X fun ε hε ↦ ⟨X, hspan S₀ X hX, fun n ↦ by rw [sub_self, norm_zero]; exact hε.le⟩
  have h' : ConvergesTermwise atTop (fun n ↦ Φ' (φ n)) (fun n ↦ Λ (φ n)) Φ ρ s q χ K :=
    { limit := h.limit
      finite := fun i ↦ h.finite _
      ball_subset := fun R ↦ hφ.tendsto_atTop.eventually (h.ball_subset R)
      tendsto := fun Z ↦ (h.tendsto Z).comp hφ.tendsto_atTop }
  exact ⟨φ, limitFunctional ω h1, hφ, hω, h'.isGroundState (F := fun n ↦ F (φ n))
    (fun n ↦ hψ1 _) (fun n ↦ hψe _) (fun n ↦ hF _) (fun n ↦ hlow _)
    (fun S₀ ↦ hφ.tendsto_atTop.eventually (hloc S₀)) h1 hω⟩

end ManyBody

end
