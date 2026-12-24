/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CutoffSpectrum
import LGTLean.Net.SqrtPolynomial
import LGTLean.Realization.RepresentativeFunctionsDense

/-!
# The diamagnetic inequality for the pure theory with a compact gauge group

A state `ψ` of the pure theory is a function of the configurations `u : E → G`
(`LGT.YangMills.wave`), the electric field `E_X` of a Hermitian generator on a link is a derivation
with `E_X (conj ψ) = - conj (E_X ψ)`, and the magnetic term multiplies by a real function. So
`|E_X |ψ|| ≤ |E_X ψ|`, and the energy of `|ψ|` is at most that of `ψ`. The function `|ψ|` is not a
polynomial in the matrix elements of the link variables, but `f = p(|ψ|²)` is, for a real polynomial
`p` with `√t ≤ p(t) ≤ √t + δ` and `4 t p'(t)² ≤ 1 + δ`, and

  `|E_X f|² = p'(|ψ|²)² |E_X |ψ|²|² ≤ 4 |ψ|² p'(|ψ|²)² |E_X ψ|² ≤ (1 + δ) |E_X ψ|²`

(`LGT.YangMills.sq_norm_deriv_polynomial_le`). Hence for every state `ψ` and `η > 0` there is a
state `f ≥ |ψ|` with `‖f‖² ≤ ‖ψ‖² + η` and `⟨f, H f⟩ ≤ ⟨ψ, H ψ⟩ + η`
(`LGT.YangMills.exists_diamagnetic`). The coefficients of the magnetic term are arbitrary.

The Hamiltonian is that of arXiv:1503.02312v2, `eq:KS_Ham` (line 699). The argument is the standard
one for Schrödinger operators.
-/

open Matrix ManyBody MeasureTheory Polynomial
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepFunctions

/-! ### Conjugation and polynomials of functions on the configurations -/

section Deriv

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {E : Type*} [Fintype E] [DecidableEq E] {e : E} {X : lieAlgebra D} {F F' : (E → G) → ℂ}

/-- The complex conjugate of a function of the configurations, with its derivatives. -/
theorem exists_value_star (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (x : ℂ ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∃ y : ℂ ⊗[ℂ] (⨂[ℂ] _ : E, Space D), (∀ u, value u y = star (value u x)) ∧
      ∀ (e : E) (X : lieAlgebra D), X.val.IsHermitian →
        ∀ u, value u (linkGen ℂ e X y) = -star (value u (linkGen ℂ e X x)) := by
  induction x with
  | add x x' ih ih' =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨y', hy'⟩ := ih'
    refine ⟨y + y', fun u ↦ ?_, fun e X hX u ↦ ?_⟩
    · rw [map_add, map_add, hy.1, hy'.1, star_add]
    · simp only [map_add]
      rw [hy.2 e X hX, hy'.2 e X hX, star_add]
      ring
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | add l l' ih ih' =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨y', hy'⟩ := ih'
      refine ⟨y + y', fun u ↦ ?_, fun e X hX u ↦ ?_⟩
      · rw [TensorProduct.tmul_add, map_add, map_add, hy.1, hy'.1, star_add]
      · simp only [TensorProduct.tmul_add, map_add]
        rw [hy.2 e X hX, hy'.2 e X hX, star_add]
        ring
    | smul_tprod r f =>
      refine ⟨Star.star (r * m) ⊗ₜ PiTensorProduct.tprod ℂ fun e ↦ conj hU (f e),
        fun u ↦ ?_, fun e X hX u ↦ ?_⟩
      · simp only [value_tmul, map_smul, linkEval_tprod, smul_eq_mul, star_mul', star_prod,
          conj_apply]
        ring
      · have h1 : ∀ (g : E → Space D) (f' : Space D), ∏ e', (Function.update g e f' e').val (u e') =
            f'.val (u e) * ∏ e' ∈ Finset.univ.erase e, (g e').val (u e') := fun g f' ↦ by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun e' he' ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
        simp only [linkGen, LinearMap.lTensor_tmul, map_smul, siteEnd_tprod, value_tmul,
          linkEval_tprod, h1, smul_eq_mul, star_mul', star_prod, conj_apply,
          leftGen_conj hU hX, neg_apply]
        ring

/-- **The electric field of a Hermitian generator is imaginary**: `E_X (conj F) = -conj (E_X F)`. -/
theorem HasLinkDeriv.star (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hX : X.val.IsHermitian)
    (h : HasLinkDeriv e X F F') : HasLinkDeriv e X (fun u ↦ star (F u)) fun u ↦ -star (F' u) := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := exists_value_star hU x
  exact ⟨y, fun u ↦ by rw [hy, hx], fun u ↦ by rw [hy' e X hX, hx']⟩

/-- The chain rule for a polynomial. -/
theorem HasLinkDeriv.polynomial (h : HasLinkDeriv e X F F') (p : ℂ[X]) :
    HasLinkDeriv e X (fun u ↦ p.eval (F u)) fun u ↦ (derivative p).eval (F u) * F' u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (fun u ↦ by rw [eval_add]) fun u ↦ by
      rw [derivative_add, eval_add, add_mul]
  | monomial k a =>
    have hpow : ∀ k : ℕ, HasLinkDeriv e X (fun u ↦ F u ^ k) fun u ↦ k * F u ^ (k - 1) * F' u := by
      intro k
      induction k with
      | zero => exact (HasLinkDeriv.const e X (1 : ℂ)).congr (fun u ↦ by simp) fun u ↦ by simp
      | succ k ih =>
        refine (ih.mul h).congr (fun u ↦ by rw [pow_succ]) fun u ↦ ?_
        rcases k with _ | k
        · simp
        · simp only [Nat.add_sub_cancel]
          push_cast
          ring
    exact ((HasLinkDeriv.const e X a).mul (hpow k)).congr (fun u ↦ by rw [eval_monomial])
      fun u ↦ by
        rw [derivative_monomial, eval_monomial]
        ring

omit [DecidableEq E] in
theorem IsRegular.polynomial (h : IsRegular D F) (p : ℂ[X]) :
    IsRegular D fun u ↦ p.eval (F u) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial k a =>
    simp only [eval_monomial]
    refine (IsRegular.const a).bilin (β := LinearMap.mul ℂ ℂ) (H := fun u ↦ F u ^ k) ?_
    simpa using IsRegular.prod (Finset.range k) (F := fun _ ↦ F) fun _ _ ↦ h

end Deriv

end RepFunctions

namespace YangMills

open RepFunctions

/-! ### The states of the pure theory as functions -/

section Wave

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [Fintype E]

/-- **The wave function of a state of the pure theory**, a function of the configurations. -/
def wave (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) : ℂ :=
  evalConfig (fun _ ↦ LinearMap.id) u ψ

theorem wave_pureVacuum (u : E → G) : wave (pureVacuum D V E) u = 1 := by
  rw [wave, pureVacuum, evalConfig_vacuum]
  simp

/-- The states of the matter of the pure theory are the numbers. -/
def scalar (V : Type*) [Fintype V] : (⨂[ℂ] _ : V, ℂ) →ₗ[ℂ] ℂ :=
  (Basis.piTensorProduct (noMatterBasis V)).coord fun _ ↦ ()

theorem wave_eq (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    wave ψ u = scalar V (value u ψ) := by
  rw [scalar, ← evalConfig_coord, wave]
  congr 1
  refine congrArg (evalConfig · u) (funext fun v ↦ LinearMap.ext_ring ?_)
  simp [noMatterBasis]

theorem scalar_tprod_one : scalar V (PiTensorProduct.tprod ℂ fun _ ↦ 1) = 1 := by
  have h := wave_pureVacuum (D := (1 : Unit →* Matrix Unit Unit ℂ)) (V := V) (E := Empty)
    fun e ↦ e.elim
  rwa [wave_eq, pureVacuum, vacuum, value_tmul_tprod, map_smul, Finset.univ_eq_empty,
    Finset.prod_empty, one_smul] at h

variable [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The electric field of a link is the derivative of the wave function. -/
theorem hasLinkDeriv_wave (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (e : E)
    (X : lieAlgebra D) :
    HasLinkDeriv e X (wave ψ) (wave ((system Λ (noMatter V D)).linkEmb e (leftGen D X) ψ)) := by
  have h : HasLinkDeriv e X (fun u ↦ value u ψ) fun u ↦ value u (linkGen _ e X ψ) :=
    ⟨ψ, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (h.map (scalar V)).congr (fun u ↦ (wave_eq ψ u).symm) fun u ↦ (wave_eq _ u).symm

/-- **Every regular function is the wave function of a state**, and its derivatives are those of the
state. -/
theorem exists_wave_eq {F : (E → G) → ℂ} (hF : IsRegular D F) :
    ∃ f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D), (∀ u, wave f u = F u) ∧
      ∀ e X F', HasLinkDeriv e X F F' →
        ∀ u, wave ((system Λ (noMatter V D)).linkEmb e (leftGen D X) f) u = F' u := by
  obtain ⟨x, hx⟩ := hF
  set φ : ℂ →ₗ[ℂ] (⨂[ℂ] _ : V, ℂ) :=
    LinearMap.toSpanSingleton ℂ _ (PiTensorProduct.tprod ℂ fun _ ↦ 1) with hφ
  have hφ1 : ∀ c, scalar V (φ c) = c := fun c ↦ by
    rw [hφ, LinearMap.toSpanSingleton_apply, map_smul, scalar_tprod_one, smul_eq_mul, mul_one]
  have h1 : ∀ u, wave (φ.rTensor _ x) u = F u := fun u ↦ by rw [wave_eq, value_rTensor, hφ1, hx]
  refine ⟨φ.rTensor _ x, h1, fun e X F' h u ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := hasLinkDeriv_wave Λ (φ.rTensor _ x) e X
  rw [← hy' u]
  exact h.value_linkGen (fun u ↦ (hy u).trans (h1 u)) u

/-! ### The magnetic term -/

variable {Λ} {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

variable (D) in
/-- The function by which the magnetic term multiplies the wave functions. -/
def magneticValue (u : E → G) : ℂ :=
  ∑ p, (β p * (D ((plaq p).2.holonomy u)).trace +
    star (β p) * (D ((plaq p).2.reverse.holonomy u)).trace)

theorem wave_magnetic (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    wave (magnetic Λ (noMatter V D) β plaq ψ) u = magneticValue D β plaq u * wave ψ u := by
  simp only [wave, magnetic, magneticValue, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_sum, map_add, map_smul, evalConfig_wilsonLoop, Finset.sum_mul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem norm_magneticValue_le (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (u : E → G) :
    ‖magneticValue D β plaq u‖ ≤ ∑ p, 2 * ‖β p‖ * Fintype.card n := by
  have h : ∀ g, ‖(D g).trace‖ ≤ Fintype.card n := fun g ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (hU g) i i).trans ?_)
    simp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, norm_star]
  nlinarith [mul_le_mul_of_nonneg_left (h ((plaq p).2.holonomy u)) (norm_nonneg (β p)),
    mul_le_mul_of_nonneg_left (h ((plaq p).2.reverse.holonomy u)) (norm_nonneg (β p))]

end Wave

/-! ### The inequality at a configuration -/

/-- **The diamagnetic inequality for a polynomial of `|z|²`**, at one point: if `w` is the
derivative of `z` and the derivative of `conj z` is `- conj w`, the derivative of `p(|z|²)` is at
most `√(4 |z|² p'(|z|²)²) |w|`. -/
theorem sq_norm_deriv_polynomial_le (p : ℝ[X]) {δ : ℝ} {z w : ℂ}
    (h : 4 * ‖z‖ ^ 2 * (derivative p).eval (‖z‖ ^ 2) ^ 2 ≤ 1 + δ) :
    ‖(derivative (p.map Complex.ofRealHom)).eval (star z * z) * (star z * w + -star w * z)‖ ^ 2 ≤
      (1 + δ) * ‖w‖ ^ 2 := by
  have h1 : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Complex.conj_mul' z
  have h2 : (derivative (p.map Complex.ofRealHom)).eval (((‖z‖ ^ 2 : ℝ) : ℂ)) =
      (((derivative p).eval (‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [derivative_map, eval_map]
    exact eval₂_at_apply Complex.ofRealHom _
  have h3 : ‖star z * w + -star w * z‖ ≤ 2 * ‖z‖ * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_star, norm_star]
    exact le_of_eq (by ring)
  rw [h1, h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc (derivative p).eval (‖z‖ ^ 2) ^ 2 * ‖star z * w + -star w * z‖ ^ 2
      ≤ (derivative p).eval (‖z‖ ^ 2) ^ 2 * (2 * ‖z‖ * ‖w‖) ^ 2 := by gcongr
    _ = 4 * ‖z‖ ^ 2 * (derivative p).eval (‖z‖ ^ 2) ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-! ### The energy of a state -/

section Energy

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

omit [DecidableEq V] [DecidableEq E] [CompactSpace G] [BorelSpace G] [MeasurableSpace G] in
theorem continuous_wave (hD : Continuous D) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Continuous (wave ψ) := by
  exact (continuous_component hD (scalar V) ψ).congr fun u ↦ (wave_eq ψ u).symm

omit [DecidableEq V] [DecidableEq E] in
theorem memLp_wave (hD : Continuous D) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (p : ENNReal) : MemLp (wave ψ) p (Measure.pi fun _ : E ↦ μ) := by
  exact (funext (wave_eq ψ) : wave ψ = _) ▸ memLp_component μ hD (scalar V) ψ p

omit [DecidableEq V] [DecidableEq E] in
theorem integrable_sq_norm_wave (hD : Continuous D)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Integrable (fun u ↦ ‖wave ψ u‖ ^ 2) (Measure.pi fun _ : E ↦ μ) :=
  (memLp_wave μ hD ψ 2).integrable_norm_pow two_ne_zero

omit [DecidableEq V] [DecidableEq E] in
theorem integrable_norm_wave (hD : Continuous D)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Integrable (fun u ↦ ‖wave ψ u‖) (Measure.pi fun _ : E ↦ μ) :=
  (memLp_one_iff_integrable.1 (memLp_wave μ hD ψ 1)).norm

omit [DecidableEq E] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] in
/-- The inner product of the pure theory. -/
theorem latticeInner_eq_wave (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (noMatterBasis V) μ ψ φ =
      ∫ u : E → G, star (wave ψ u) * wave φ u ∂Measure.pi fun _ ↦ μ :=
  latticeInner_noMatter μ ψ φ

omit [DecidableEq E] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] in
theorem re_latticeInner_self (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (latticeInner (noMatterBasis V) μ ψ ψ).re =
      ∫ u : E → G, ‖wave ψ u‖ ^ 2 ∂Measure.pi fun _ ↦ μ := by
  have h : ∀ u : E → G, star (wave ψ u) * wave ψ u = ((‖wave ψ u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    push_cast
    exact Complex.conj_mul' _
  simp only [latticeInner_eq_wave, h]
  rw [integral_complex_ofReal, Complex.ofReal_re]

omit [DecidableEq V] [DecidableEq E] in
theorem integrable_star_wave_mul (hD : Continuous D)
    (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Integrable (fun u ↦ star (wave ψ u) * wave φ u) (Measure.pi fun _ : E ↦ μ) := by
  simpa only [wave_eq] using integrable_star_component_mul μ hD (scalar V) (scalar V) ψ φ

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  (hTh : ∀ i, (T i).val.IsHermitian)

include hU hTh in
/-- **The electric energy is the integral of the squares of the derivatives**:
`⟨ψ, Σ_e a_e E_e² ψ⟩ = Σ_e a_e Σ_i ∫ |E_{e,i} ψ|²`. -/
theorem re_latticeInner_electric (hD : Continuous D) (a : E → ℝ)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (latticeInner (noMatterBasis V) μ ψ
      ((system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ)).re =
      ∑ e, a e * ∑ i, ∫ u : E → G,
        ‖wave ((system Λ (noMatter V D)).linkEmb e (leftGen D (T i)) ψ) u‖ ^ 2
          ∂Measure.pi fun _ ↦ μ := by
  classical
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hadj : ∀ e i, IsAdjoint (productBasis (noMatterBasis V) fun _ : E ↦ b)
      ((system Λ (noMatter V D)).linkEmb e (leftGen D (T i)))
      ((system Λ (noMatter V D)).linkEmb e (leftGen D (T i))) := fun e i ↦
    GaugeSystem.isAdjoint_linkEmb fun f f' ↦ by rw [← hb, ← hb, haarInner_leftGen μ hD hU (hTh i)]
  have h1 : (system Λ (noMatter V D)).electric (fun e ↦ (a e : ℂ) • casimir T) ψ =
      ∑ e, (a e : ℂ) • ∑ i, (system Λ (noMatter V D)).linkEmb e (leftGen D (T i))
        ((system Λ (noMatter V D)).linkEmb e (leftGen D (T i)) ψ) := by
    rw [GaugeSystem.electric, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, casimir, map_sum, LinearMap.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; rfl
  rw [h1, latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, map_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hadj e i, ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb,
    re_latticeInner_self]

variable {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
include hU in
/-- The magnetic energies of two states with close absolute values are close. -/
theorem re_latticeInner_magnetic_le (hD : Continuous D) {s : ℝ}
    {ψ f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (h : ∀ u : E → G, |‖wave f u‖ ^ 2 - ‖wave ψ u‖ ^ 2| ≤ s) :
    (latticeInner (noMatterBasis V) μ f (magnetic Λ (noMatter V D) β plaq f)).re ≤
      (latticeInner (noMatterBasis V) μ ψ (magnetic Λ (noMatter V D) β plaq ψ)).re +
        (∑ p, 2 * ‖β p‖ * Fintype.card n) * s := by
  set K := ∑ p, 2 * ‖β p‖ * (Fintype.card n : ℝ)
  have hval : ∀ (φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G),
      (star (wave φ u) * wave (magnetic Λ (noMatter V D) β plaq φ) u).re =
        (magneticValue D β plaq u).re * ‖wave φ u‖ ^ 2 := fun φ u ↦ by
    rw [wave_magnetic, mul_left_comm, show star (wave φ u) * wave φ u =
      ((‖wave φ u‖ ^ 2 : ℝ) : ℂ) by push_cast; exact Complex.conj_mul' _, Complex.re_mul_ofReal]
  have hint : ∀ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      Integrable (fun u ↦ (magneticValue D β plaq u).re * ‖wave φ u‖ ^ 2)
        (Measure.pi fun _ : E ↦ μ) := fun φ ↦ by
    refine (integrable_star_wave_mul μ hD φ (magnetic Λ (noMatter V D) β plaq φ)).re.congr
      (.of_forall fun u ↦ ?_)
    exact hval φ u
  have hre : ∀ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      (latticeInner (noMatterBasis V) μ φ (magnetic Λ (noMatter V D) β plaq φ)).re =
        ∫ u : E → G, (magneticValue D β plaq u).re * ‖wave φ u‖ ^ 2 ∂Measure.pi fun _ ↦ μ :=
    fun φ ↦ by
      rw [latticeInner_eq_wave]
      refine (integral_re (integrable_star_wave_mul μ hD φ _)).symm.trans ?_
      exact integral_congr_ae (.of_forall fun u ↦ hval φ u)
  rw [hre, hre]
  have h2 : ∫ u : E → G, ((magneticValue D β plaq u).re * ‖wave ψ u‖ ^ 2 + K * s)
      ∂(Measure.pi fun _ : E ↦ μ) =
        (∫ u : E → G, (magneticValue D β plaq u).re * ‖wave ψ u‖ ^ 2
          ∂Measure.pi fun _ ↦ μ) + K * s := by
    rw [integral_add (hint ψ) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← h2]
  refine integral_mono (hint f) ((hint ψ).add (integrable_const _)) fun u ↦ ?_
  have h3 : |(magneticValue D β plaq u).re| ≤ K :=
    (Complex.abs_re_le_norm _).trans (norm_magneticValue_le β plaq hU u)
  have h4 : (magneticValue D β plaq u).re * (‖wave f u‖ ^ 2 - ‖wave ψ u‖ ^ 2) ≤ K * s := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h3 (h u) (abs_nonneg _) ((abs_nonneg _).trans h3)
  beta_reduce
  linarith

variable (T) in
include hU hTh in
/-- **The diamagnetic inequality of the pure theory**: for every state `ψ` and `η > 0` there is a
state `f` with `f(u) ≥ |ψ(u)|` at every configuration, `‖ψ‖² ≤ ‖f‖² ≤ ‖ψ‖² + η` and
`⟨f, H f⟩ ≤ ⟨ψ, H ψ⟩ + η`. -/
theorem exists_diamagnetic (hD : Continuous D) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) {η : ℝ} (hη : 0 < η) :
    ∃ f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      (∀ u, ∃ r : ℝ, ‖wave ψ u‖ ≤ r ∧ wave f u = r) ∧
      (latticeInner (noMatterBasis V) μ ψ ψ).re ≤ (latticeInner (noMatterBasis V) μ f f).re ∧
      (latticeInner (noMatterBasis V) μ f f).re ≤
        (latticeInner (noMatterBasis V) μ ψ ψ).re + η ∧
      (latticeInner (noMatterBasis V) μ f
        (couplingHamiltonian Λ (noMatter V D) T a β plaq f)).re ≤
        (latticeInner (noMatterBasis V) μ ψ
          (couplingHamiltonian Λ (noMatter V D) T a β plaq ψ)).re + η := by
  classical
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_wave hD ψ).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ ↦ 1) (Set.mem_univ _))
  set K := ∑ p, 2 * ‖β p‖ * (Fintype.card n : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun p _ ↦ by positivity
  set W := fun (e : E) (i : ι) (φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) ↦
    (system Λ (noMatter V D)).linkEmb e (leftGen D (T i)) φ with hW
  set el := ∑ e, a e * ∑ i, ∫ u : E → G, ‖wave (W e i ψ) u‖ ^ 2 ∂Measure.pi fun _ ↦ μ with hel
  have hel0 : 0 ≤ el := Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun u ↦ sq_nonneg _)
  -- the choice of the polynomial
  set A := el + (K + 1) * (2 * B + 1) with hA
  have hA0 : 0 < A := by positivity
  set δ := min 1 (η / A) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδA : δ * A ≤ η := by
    calc δ * A ≤ η / A * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA0.le
      _ = η := div_mul_cancel₀ _ hA0.ne'
  obtain ⟨p, hp⟩ := exists_polynomial_sqrt (sq_nonneg B) hδ
  have hmem : ∀ u : E → G, ‖wave ψ u‖ ^ 2 ∈ Set.Icc 0 (B ^ 2) := fun u ↦
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hB u (Set.mem_univ _)) 2⟩
  -- the state
  have hreg : ∀ e X, X.val.IsHermitian → HasLinkDeriv (D := D) e X
      (fun u ↦ star (wave ψ u) * wave ψ u) fun u ↦ star (wave ψ u) *
        wave ((system Λ (noMatter V D)).linkEmb e (leftGen D X) ψ) u +
        -star (wave ((system Λ (noMatter V D)).linkEmb e (leftGen D X) ψ) u) * wave ψ u :=
    fun e X hX ↦ ((hasLinkDeriv_wave Λ ψ e X).star hU hX).mul (hasLinkDeriv_wave Λ ψ e X)
  have hreg0 : IsRegular D fun u ↦ star (wave ψ u) * wave ψ u := by
    obtain ⟨x, hx⟩ : IsRegular D (wave ψ) := by
      obtain ⟨y, hy⟩ := (IsRegular.of_value ψ).bilin (IsRegular.const (1 : ℂ))
        ((LinearMap.mul ℂ ℂ).comp (scalar V))
      exact ⟨y, fun u ↦ (hy u).trans (by simp [wave_eq])⟩
    exact (RepFunctions.IsRegular.star hU ⟨x, hx⟩).bilin ⟨x, hx⟩ (LinearMap.mul ℂ ℂ)
  obtain ⟨f, hf, hf'⟩ := exists_wave_eq Λ (hreg0.polynomial (p.map Complex.ofRealHom))
  have hfval : ∀ u, wave f u = ((p.eval (‖wave ψ u‖ ^ 2) : ℝ) : ℂ) := fun u ↦ by
    have h1 : star (wave ψ u) * wave ψ u = ((‖wave ψ u‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Complex.conj_mul' _
    rw [hf, h1, eval_map]
    exact eval₂_at_apply Complex.ofRealHom _
  have hr : ∀ u, ‖wave ψ u‖ ≤ p.eval (‖wave ψ u‖ ^ 2) ∧
      p.eval (‖wave ψ u‖ ^ 2) ≤ ‖wave ψ u‖ + δ := fun u ↦ by
    obtain ⟨h1, h2, -⟩ := hp _ (hmem u)
    rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2
    exact ⟨h1, h2⟩
  have hnorm : ∀ u, ‖wave f u‖ = p.eval (‖wave ψ u‖ ^ 2) := fun u ↦ by
    rw [hfval, Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (hr u).1)]
  set s := δ * (2 * B + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsq : ∀ u, ‖wave ψ u‖ ^ 2 ≤ ‖wave f u‖ ^ 2 ∧ ‖wave f u‖ ^ 2 ≤ ‖wave ψ u‖ ^ 2 + s :=
    fun u ↦ by
      have h0 := norm_nonneg (wave ψ u)
      have h1 := hB u (Set.mem_univ _)
      obtain ⟨h2, h3⟩ := hr u
      rw [hnorm]
      refine ⟨pow_le_pow_left₀ h0 h2 2, ?_⟩
      calc _ ≤ (‖wave ψ u‖ + δ) ^ 2 := pow_le_pow_left₀ (h0.trans h2) h3 2
        _ ≤ _ := by rw [hs]; nlinarith
  have hsη : s ≤ η := by
    refine le_trans ?_ hδA
    rw [hs, hA]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    nlinarith [mul_nonneg hK0 (by positivity : (0 : ℝ) ≤ 2 * B + 1)]
  refine ⟨f, fun u ↦ ⟨_, (hr u).1, hfval u⟩, ?_, ?_, ?_⟩
  · rw [re_latticeInner_self, re_latticeInner_self]
    exact integral_mono (integrable_sq_norm_wave μ hD ψ) (integrable_sq_norm_wave μ hD f)
      fun u ↦ (hsq u).1
  · rw [re_latticeInner_self, re_latticeInner_self]
    refine le_trans ?_ (add_le_add_right hsη _)
    have h1 : ∫ u : E → G, (‖wave ψ u‖ ^ 2 + s) ∂(Measure.pi fun _ : E ↦ μ) =
        (∫ u : E → G, ‖wave ψ u‖ ^ 2 ∂Measure.pi fun _ ↦ μ) + s := by
      rw [integral_add (integrable_sq_norm_wave μ hD ψ) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    rw [← h1]
    exact integral_mono (integrable_sq_norm_wave μ hD f)
      ((integrable_sq_norm_wave μ hD ψ).add (integrable_const _)) fun u ↦ (hsq u).2
  · -- the electric energy
    have h1 : ∑ e, a e * ∑ i, ∫ u : E → G, ‖wave (W e i f) u‖ ^ 2 ∂(Measure.pi fun _ : E ↦ μ) ≤
        (1 + δ) * el := by
      rw [hel, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (ha e)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono (integrable_sq_norm_wave μ hD _)
        ((integrable_sq_norm_wave μ hD _).const_mul _) fun u ↦ ?_
      beta_reduce
      rw [hW, hf' e (T i) _ ((hreg e (T i) (hTh i)).polynomial _) u]
      refine sq_norm_deriv_polynomial_le p ?_
      exact (hp _ (hmem u)).2.2
    have h2 := re_latticeInner_magnetic_le μ hU β plaq hD (ψ := ψ) (f := f) (s := s) fun u ↦
      abs_le.2 ⟨by linarith [(hsq u).1], by linarith [(hsq u).2]⟩
    have h3 : ∀ φ, (latticeInner (noMatterBasis V) μ φ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq φ)).re =
        ∑ e, a e * ∑ i, ∫ u : E → G, ‖wave (W e i φ) u‖ ^ 2 ∂(Measure.pi fun _ : E ↦ μ) +
          (latticeInner (noMatterBasis V) μ φ (magnetic Λ (noMatter V D) β plaq φ)).re :=
      fun φ ↦ by
        rw [← re_latticeInner_electric (Λ := Λ) μ hU hTh hD a φ, ← Complex.add_re]
        congr 1
        obtain ⟨κ, b, ev, hb, -⟩ := exists_haar_eigenbasis μ hD hU hTh
        simp only [latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb]
        rw [← map_add]
        rfl
    rw [h3, h3]
    have h4 : (1 + δ) * el + K * s ≤ el + η := by
      have h5 : δ * el + K * s ≤ δ * A := by
        rw [hs, hA, show K * (δ * (2 * B + 1)) = δ * (K * (2 * B + 1)) by ring, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hδ.le
        linarith
      linarith
    linarith

end Energy

end YangMills

end LGT

end
