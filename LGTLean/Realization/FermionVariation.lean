/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import LGTLean.Realization.FermionExchange
import LGTLean.Realization.FermionFockHilbert
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The energy of a field-dependent Gaussian transformation of fermions

A variational state of a gauge field `θ` and fermions is a function
`Ψ(θ) = g(θ) Λ(U(θ)) Φ` with a real amplitude `g`, unitary matrices `U(θ)` on the modes and a fixed
unit vector `Φ` of the Fock space. Along one coordinate of `θ`, let `f = -i U' U†`. Then
`Λ(U) Φ` has the derivative `i (ψ† f ψ) Λ(U) Φ`, the matrix `f` is Hermitian, and
`‖Ψ'‖² = (g')² + g² ⟨(ψ† f ψ)²⟩`.
The cross term vanishes, because `g` is real and `ψ† f ψ` is self-adjoint; no assumption on the
derivative of `f` is needed. Over a period the integral of `‖Ψ'‖²` is that of `⟨Ψ, -Ψ''⟩`, so that
the sum over the coordinates is the electric energy.

For `U = V W V†` with a constant `W` and `V` an eigenbasis of a hopping matrix `h`, `f` is
`V (α - W α W†) V†` with `α = -i V† V'`, and the matrix elements of `α` between different
eigenvalues follow from the derivative of `h`. If `Φ` has a set of filled modes, the expectation
values are traces with the projection `P` onto the transformed filled modes.

Source: Bender, Emonts and Cirac, arXiv:2304.05916, lines 266–290, 380–462 and 750–796. The source
argues that a term with the derivative of `f` vanishes (line 762). Pointwise that term is imaginary
and it is cancelled by the derivative of `g²`; the energy does not contain it.

## Main results

* `LGT.FermionFock.hasDerivAt_secondQ_apply`, `LGT.FermionFock.hasDerivAt_secondQ_unitary` — the
  derivative of the transformed state.
* `LGT.FermionFock.isHermitian_generator` — `f` is Hermitian.
* `LGT.FermionFock.norm_deriv_sq` — **the density of the electric energy**.
* `LGT.FermionFock.integral_electric` — the electric energy as the sum of two integrals.
* `LGT.FermionFock.secondQ_gauge` — gauge covariance of the ansatz.
* `LGT.integral_inner_neg_deriv_two` — `∫ ⟨Ψ, -Ψ''⟩ = ∫ ‖Ψ'‖²` over a period.
* `LGT.FermionFock.hasDerivAt_secondQ_conj`, `LGT.FermionFock.generator_conj`,
  `LGT.FermionFock.connection_apply` — `f` in an eigenbasis.
* `LGT.FermionFock.expect_oneBody_mul_oneBody_filled` — **the expectation value of a product of two
  bilinears in a state with filled modes**.
-/

open Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT

/-- The two terms of `a v + i b w` with real `a`, `b`, `⟨v, w⟩` are orthogonal for the real inner
product. -/
theorem norm_sq_real_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {v w : F}
    (h : conj ⟪v, w⟫_ℂ = ⟪v, w⟫_ℂ) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖(a : ℂ) • v + (b : ℂ) • Complex.I • w‖ ^ 2 = a ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
  rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, inner_smul_right, hr, norm_smul, norm_smul,
    norm_smul, hv, Complex.norm_I]
  simp [mul_pow]

/-! ### Integration by parts over a period -/

/-- **Over a period, `∫ ⟨Ψ, -Ψ''⟩ = ∫ ‖Ψ'‖²`.** -/
theorem integral_inner_neg_deriv_two {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Ψ Ψ' Ψ'' : ℝ → F} {T : ℝ} (h1 : ∀ t, HasDerivAt Ψ (Ψ' t) t)
    (h2 : ∀ t, HasDerivAt Ψ' (Ψ'' t) t) (hc : Continuous Ψ'') (hp : Function.Periodic Ψ T) :
    ∫ t in (0 : ℝ)..T, ⟪Ψ t, -Ψ'' t⟫_ℂ = ∫ t in (0 : ℝ)..T, ((‖Ψ' t‖ ^ 2 : ℝ) : ℂ) := by
  have c1 : Continuous Ψ := continuous_iff_continuousAt.mpr fun t ↦ (h1 t).continuousAt
  have c2 : Continuous Ψ' := continuous_iff_continuousAt.mpr fun t ↦ (h2 t).continuousAt
  have hp' : Ψ' T = Ψ' 0 := by
    have h3 : HasDerivAt (fun t ↦ Ψ (t + T)) (Ψ' (0 + T)) 0 := (h1 (0 + T)).comp_add_const 0 T
    rw [funext hp, zero_add] at h3
    exact h3.unique (h1 0)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ ↦ (h1 t).inner ℂ (h2 t))
    (((c1.inner (𝕜 := ℂ) hc).add (c2.inner (𝕜 := ℂ) c2)).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add ((c1.inner hc).intervalIntegrable _ _)
    ((c2.inner c2).intervalIntegrable _ _), hp', show Ψ T = Ψ 0 by simpa using hp 0, sub_self] at h
  simp only [inner_neg_right, intervalIntegral.integral_neg]
  rw [neg_eq_of_add_eq_zero_right h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

namespace FermionFock

open scoped LGT.FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The derivative of `Λ(M(t)) v`** is `(ψ† A ψ) Λ(M(t)) v` if `M' = A M`. -/
theorem hasDerivAt_secondQ_apply {M : ℝ → Matrix n n ℂ} {A : Matrix n n ℂ} {s : ℝ}
    (hM : ∀ a b, HasDerivAt (fun t ↦ M t a b) ((A * M s) a b) s) (v : Fock n) :
    HasDerivAt (fun t ↦ secondQ (M t) v) (oneBody A (secondQ (M s) v)) s := by
  induction v using cdag_induction with
  | h1 => simpa only [secondQ_apply_one, oneBody_apply_one] using hasDerivAt_const s (1 : Fock n)
  | hadd x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | hsmul z x hx =>
    simp only [map_smul]
    exact hx.const_smul z
  | hcdag a x hx =>
    simp only [secondQ_cdag_apply]
    have hL : ∀ b, HasDerivAt (fun t ↦ cdag b (secondQ (M t) x))
        (cdag b (oneBody A (secondQ (M s) x))) s := fun b ↦
      ((LinearMap.toContinuousLinearMap (cdag b : Fock n →ₗ[ℂ] Fock n)).restrictScalars ℝ
        ).hasFDerivAt.comp_hasDerivAt s hx
    refine (HasDerivAt.fun_sum fun b _ ↦ (hM b a).smul (hL b)).congr_deriv ?_
    rw [Finset.sum_add_distrib, map_sum]
    have h : ∀ b, oneBody A (M s b a • cdag b (secondQ (M s) x)) =
        M s b a • cdag b (oneBody A (secondQ (M s) x)) +
          ∑ d, (A d b * M s b a) • cdag d (secondQ (M s) x) := fun b ↦ by
      rw [map_smul, ← mul_apply_eq_comp, oneBody_mul_cdag, LinearMap.add_apply, smul_add,
        mul_apply_eq_comp, LinearMap.sum_apply, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [LinearMap.smul_apply, smul_smul, mul_comm]
    simp only [h, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]

/-- The Hermitian matrix `f = -i U' U†` of a path of unitary matrices with the derivative `U'`.
Source: arXiv:2304.05916, lines 424–430. -/
def generator (U U' : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • (U' * Uᴴ)

theorem generator_mul {U U' : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    (Complex.I • generator U U') * U = U' := by
  rw [generator, smul_smul, smul_mul_assoc, Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp hU, Matrix.mul_one, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- **Gauge covariance of the ansatz**: if the transformed field has the matrix `D U D†` and the
gauge transformation `Λ(D)` multiplies `Φ` by `χ`, then it maps `Λ(U) Φ` to `χ Λ(D U D†) Φ`. For
`U = V W V†` the hypothesis holds if the eigenbasis `V` is transformed to `D V`.
Source: arXiv:2304.05916, line 290. -/
theorem secondQ_gauge {D : Matrix n n ℂ} (hD : D ∈ unitaryGroup n ℂ)
    (U : Matrix n n ℂ) {Φ : Fock n} {χ : ℂ} (hΦ : secondQ D Φ = χ • Φ) :
    secondQ D (secondQ U Φ) = χ • secondQ (D * U * Dᴴ) Φ := by
  rw [← map_smul, ← hΦ, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← secondQ_mul, ← secondQ_mul,
    Matrix.mul_assoc _ Dᴴ, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hD, Matrix.mul_one]

variable {U : ℝ → Matrix n n ℂ} {U' : Matrix n n ℂ} {s : ℝ}

/-- **`f` is Hermitian.** -/
theorem isHermitian_generator (hU : ∀ t, U t ∈ unitaryGroup n ℂ)
    (hd : ∀ a b, HasDerivAt (fun t ↦ U t a b) (U' a b) s) : (generator (U s) U').IsHermitian := by
  have h : U' * (U s)ᴴ + U s * U'ᴴ = 0 := by
    ext a b
    have h1 : HasDerivAt (fun t ↦ ∑ j, U t a j * star (U t b j))
        (∑ j, (U' a j * star (U s b j) + U s a j * star (U' b j))) s :=
      HasDerivAt.fun_sum fun j _ ↦ (hd a j).mul (hd b j).star
    have h2 : (fun t ↦ ∑ j, U t a j * star (U t b j)) = fun _ ↦ (1 : Matrix n n ℂ) a b := by
      funext t
      rw [← mem_unitaryGroup_iff.mp (hU t), Matrix.mul_apply]
      rfl
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const s _)
    rw [Finset.sum_add_distrib] at h3
    exact h3
  rw [IsHermitian, generator, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    eq_neg_of_add_eq_zero_right h]
  simp

/-- **The derivative of the transformed state** is `i (ψ† f ψ) Λ(U) v`.
Source: arXiv:2304.05916, lines 750–757. -/
theorem hasDerivAt_secondQ_unitary (hU : U s ∈ unitaryGroup n ℂ)
    (hd : ∀ a b, HasDerivAt (fun t ↦ U t a b) (U' a b) s) (v : Fock n) :
    HasDerivAt (fun t ↦ secondQ (U t) v)
      (Complex.I • oneBody (generator (U s) U') (secondQ (U s) v)) s := by
  have h := hasDerivAt_secondQ_apply (A := Complex.I • generator (U s) U') (M := U) (s := s)
    (by rwa [generator_mul hU]) v
  rwa [map_smul] at h

theorem expect_sq_eq_norm_sq {f : Matrix n n ℂ} (hf : f.IsHermitian) {v : Fock n} (hv : ‖v‖ = 1) :
    expect v (oneBody f * oneBody f) = ((‖oneBody f v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : fockInner n v v = 1 := by rw [← coe_norm_sq_eq_fockInner, hv]; simp
  rw [expect_apply, h1, div_one, coe_norm_sq_eq_fockInner, fockInner_oneBody_left, hf.eq,
    mul_apply_eq_comp]

/-- **The density of the electric energy**: for a real amplitude `g` and a unit vector `Φ`,
`‖(g Λ(U) Φ)'‖² = (g')² + g² ⟨(ψ† f ψ)²⟩`. The two terms are those of the source for `Ψ_G` and
`Ψ_F`; the cross term vanishes. Source: arXiv:2304.05916, lines 380–430 and 785–796. -/
theorem norm_deriv_sq (hU : ∀ t, U t ∈ unitaryGroup n ℂ)
    (hd : ∀ a b, HasDerivAt (fun t ↦ U t a b) (U' a b) s) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' s) {Φ : Fock n} (hΦ : ‖Φ‖ = 1) :
    ((‖deriv (fun t ↦ (g t : ℂ) • secondQ (U t) Φ) s‖ ^ 2 : ℝ) : ℂ) =
      (g' ^ 2 : ℝ) + (g s ^ 2 : ℝ) * expect (secondQ (U s) Φ)
        (oneBody (generator (U s) U') * oneBody (generator (U s) U')) := by
  have hf := isHermitian_generator hU hd
  have h1 := (hg.ofReal_comp.smul (hasDerivAt_secondQ_unitary (hU s) hd Φ)).deriv
  set v := secondQ (U s) Φ with hv
  have hn : ‖v‖ = 1 := by
    rw [hv, norm_apply_eq_of_fockInner (fockInner_secondQ_secondQ
      (mem_unitaryGroup_iff'.mp (hU s))), hΦ]
  rw [expect_sq_eq_norm_sq hf hn, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
  rw [show deriv (fun t ↦ (g t : ℂ) • secondQ (U t) Φ) s = _ from h1, add_comm]
  have h3 : conj ⟪v, oneBody (generator (U s) U') v⟫_ℂ =
      ⟪v, oneBody (generator (U s) U') v⟫_ℂ := by
    rw [inner_conj_symm, inner_eq_fockInner, fockInner_oneBody_left, hf.eq, inner_eq_fockInner]
  exact norm_sq_real_add h3 hn g' (g s)

/-- The derivative of a function of the link variables with respect to the variable of `l`. -/
def linkDeriv {E F : Type*} [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E)
    (Ψ : (E → ℝ) → F) (θ : E → ℝ) : F :=
  deriv (fun t ↦ Ψ (Function.update θ l t)) (θ l)

/-- **The electric energy of the ansatz** `Ψ(θ) = g(θ) Λ(U(θ)) Φ` is the sum of the energy of the
real amplitude `g` and of the expectation values of `(ψ† f_l ψ)²` with the weight `g²`, for any
measure on the link variables. Source: arXiv:2304.05916, lines 380–430 and 785–796. -/
theorem integral_electric {E : Type*} [Fintype E] [DecidableEq E]
    (μ : MeasureTheory.Measure (E → ℝ)) {U : (E → ℝ) → Matrix n n ℂ}
    {U' : E → (E → ℝ) → Matrix n n ℂ} (hU : ∀ θ, U θ ∈ unitaryGroup n ℂ)
    (hd : ∀ l θ a b, HasDerivAt (fun t ↦ U (Function.update θ l t) a b) (U' l θ a b) (θ l))
    {g : (E → ℝ) → ℝ} {g' : E → (E → ℝ) → ℝ}
    (hg : ∀ l θ, HasDerivAt (fun t ↦ g (Function.update θ l t)) (g' l θ) (θ l))
    {Φ : Fock n} (hΦ : ‖Φ‖ = 1)
    (h1 : MeasureTheory.Integrable (fun θ ↦ ∑ l, g' l θ ^ 2) μ)
    (h2 : MeasureTheory.Integrable (fun θ ↦ g θ ^ 2 * ∑ l, (expect (secondQ (U θ) Φ)
      (oneBody (generator (U θ) (U' l θ)) * oneBody (generator (U θ) (U' l θ)))).re) μ) :
    ∫ θ, ∑ l, ‖linkDeriv l (fun θ ↦ (g θ : ℂ) • secondQ (U θ) Φ) θ‖ ^ 2 ∂μ =
      ∫ θ, ∑ l, g' l θ ^ 2 ∂μ + ∫ θ, g θ ^ 2 * ∑ l, (expect (secondQ (U θ) Φ)
        (oneBody (generator (U θ) (U' l θ)) * oneBody (generator (U θ) (U' l θ)))).re ∂μ := by
  rw [← MeasureTheory.integral_add h1 h2]
  congr 1
  funext θ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h := congrArg Complex.re (norm_deriv_sq (U := fun t ↦ U (Function.update θ l t)) (s := θ l)
    (fun t ↦ hU _) (hd l θ) (hg l θ) hΦ)
  simp only [Function.update_eq_self, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul] at h
  exact h

/-! ### The generator in an eigenbasis -/

/-- **`f` for `U = V W V†` with a constant `W`** is `V (α - W α W†) V†` with `α = -i V† V'`.
Source: arXiv:2304.05916, lines 433–440 and 765–773. -/
theorem generator_conj {V V' W : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hW : W ∈ unitaryGroup n ℂ) (hs : V'ᴴ * V = -(Vᴴ * V')) :
    generator (V * W * Vᴴ) (V' * W * Vᴴ + V * W * V'ᴴ) =
      V * (-Complex.I • (Vᴴ * V') - W * (-Complex.I • (Vᴴ * V')) * Wᴴ) * Vᴴ := by
  have h1 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have h2 : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  have h3 : W * Wᴴ = 1 := mem_unitaryGroup_iff.mp hW
  have h4 : (V' * W * Vᴴ + V * W * V'ᴴ) * (V * W * Vᴴ)ᴴ =
      V' * (W * (Vᴴ * V) * Wᴴ) * Vᴴ + V * W * (V'ᴴ * V) * Wᴴ * Vᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    noncomm_ring
  have h5 : V' = V * (Vᴴ * V') := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [generator, h4, h1, Matrix.mul_one, h3, Matrix.mul_one, hs]
  rw [show V' * Vᴴ = V * (Vᴴ * V') * Vᴴ by rw [← h5]]
  simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]

/-- For a path of unitary matrices `V`, `V'† V = -V† V'`. -/
theorem conjTranspose_mul_of_path {V : ℝ → Matrix n n ℂ} {V' : Matrix n n ℂ} {s : ℝ}
    (hV : ∀ t, V t ∈ unitaryGroup n ℂ) (hd : ∀ a b, HasDerivAt (fun t ↦ V t a b) (V' a b) s) :
    V'ᴴ * V s = -((V s)ᴴ * V') := by
  have h := isHermitian_generator (U := fun t ↦ (V t)ᴴ) (U' := V'ᴴ) (s := s)
    (fun t ↦ Unitary.star_mem (hV t)) fun a b ↦ (hd b a).star
  rw [IsHermitian, generator, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul,
    ← smul_neg] at h
  have h5 : (V s)ᴴ * V' = -(V'ᴴ * V s) := by
    simpa only [conjTranspose_conjTranspose] using smul_right_injective _ Complex.I_ne_zero h
  rw [h5, neg_neg]

/-- **The state of the source**: for `U(t) = V(t) W V(t)†` the derivative of `Λ(U) v` is
`i (ψ† f ψ) Λ(U) v` with `f = V (α - W α W†) V†` and `α = -i V† V'`.
Source: arXiv:2304.05916, lines 433–440 and 750–773. -/
theorem hasDerivAt_secondQ_conj {V : ℝ → Matrix n n ℂ} {V' W : Matrix n n ℂ} {s : ℝ}
    (hV : ∀ t, V t ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ)
    (hd : ∀ a b, HasDerivAt (fun t ↦ V t a b) (V' a b) s) (v : Fock n) :
    HasDerivAt (fun t ↦ secondQ (V t * W * (V t)ᴴ) v)
      (Complex.I • oneBody (V s * (-Complex.I • ((V s)ᴴ * V') -
        W * (-Complex.I • ((V s)ᴴ * V')) * Wᴴ) * (V s)ᴴ) (secondQ (V s * W * (V s)ᴴ) v)) s := by
  rw [← generator_conj (hV s) hW (conjTranspose_mul_of_path hV hd)]
  refine hasDerivAt_secondQ_unitary (U := fun t ↦ V t * W * (V t)ᴴ)
    (mul_mem (mul_mem (hV s) hW) (Unitary.star_mem (hV s))) (fun a b ↦ ?_) v
  have h : HasDerivAt (fun t ↦ ∑ k, (∑ j, V t a j * W j k) * star (V t b k))
      (∑ k, ((∑ j, V' a j * W j k) * star (V s b k) +
        (∑ j, V s a j * W j k) * star (V' b k))) s :=
    HasDerivAt.fun_sum fun k _ ↦
      (HasDerivAt.fun_sum fun j _ ↦ (hd a j).mul_const (W j k)).mul (hd b k).star
  rw [Finset.sum_add_distrib] at h
  exact h

/-- **The matrix elements of `α = -i V† V'` between different eigenvalues** of `h = V Λ V†` are
`-i (V† h' V)_{kl} / (λ_l - λ_k)`. Source: arXiv:2304.05916, lines 441–446 and 775–784. -/
theorem connection_apply {V V' h h' : Matrix n n ℂ} {a a' : n → ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hd : h' * V + h * V' = V' * diagonal a + V * diagonal a') (hh : h = V * diagonal a * Vᴴ)
    {k l : n} (hkl : a l ≠ a k) :
    (-Complex.I • (Vᴴ * V')) k l = -Complex.I * (Vᴴ * h' * V) k l / (a l - a k) := by
  have h1 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have h2 : Vᴴ * h' * V + diagonal a * (Vᴴ * V') = Vᴴ * V' * diagonal a + diagonal a' := by
    have h3 := congrArg (Vᴴ * ·) hd
    simp only [Matrix.mul_add] at h3
    rw [hh, show Vᴴ * (V * diagonal a * Vᴴ * V') = Vᴴ * V * diagonal a * (Vᴴ * V') by
      simp only [Matrix.mul_assoc], ← Matrix.mul_assoc Vᴴ V, h1, Matrix.one_mul,
      Matrix.one_mul] at h3
    simpa only [Matrix.mul_assoc] using h3
  have h4 := congrFun (congrFun h2 k) l
  have hkl' : k ≠ l := fun h ↦ hkl (by rw [h])
  rw [Matrix.add_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, diagonal_apply_ne _ hkl',
    add_zero] at h4
  rw [Matrix.smul_apply, smul_eq_mul, eq_div_iff (sub_ne_zero.mpr hkl)]
  linear_combination Complex.I * h4

/-! ### States with filled modes -/

/-- The projection `U 1_s U†` onto the modes filled by `U` and the set `s`, the transpose of the
matrix `⟨ψ†_a ψ_b⟩`; it is `1 - Γ` in the source. -/
def occupiedProj (U : Matrix n n ℂ) (s : Finset n) : Matrix n n ℂ :=
  U * diagonal (fun i ↦ if i ∈ s then 1 else 0) * Uᴴ

theorem expect_secondQ {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (v : Fock n)
    {K L : Module.End ℂ (Fock n)} (hK : secondQ U * L = K * secondQ U) :
    expect (secondQ U v) K = expect v L := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [expect_apply, expect_apply, ← mul_apply_eq_comp, ← hK, mul_apply_eq_comp,
    fockInner_secondQ_secondQ h1, fockInner_secondQ_secondQ h1]

theorem secondQ_mul_oneBody_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (f : Matrix n n ℂ) : secondQ U * oneBody (Uᴴ * f * U) = oneBody f * secondQ U := by
  have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  rw [secondQ_mul_oneBody h1]
  congr 2
  rw [show U * (Uᴴ * f * U) * Uᴴ = U * Uᴴ * f * (U * Uᴴ) by simp only [Matrix.mul_assoc], h2,
    Matrix.one_mul, Matrix.mul_one]

variable {v : Fock n} {s : Finset n}

theorem oneBody_sitePart_id (f : Matrix n n ℂ) (x y : n) :
    oneBody (sitePart id f x y) = f x y • (cdag x * c y) := by
  rw [oneBody_apply, Finset.sum_eq_single x (fun z _ hz ↦ by simp [sitePart, hz]) (by simp),
    Finset.sum_eq_single y (fun z _ hz ↦ by simp [sitePart, hz]) (by simp)]
  simp [sitePart]

theorem siteNumber_id_apply (hs : ∀ w : n → ℂ, oneBody (diagonal w) v = (∑ i ∈ s, w i) • v)
    (x : n) : siteNumber id x v = (if x ∈ s then 1 else 0 : ℂ) • v := by
  rw [siteNumber, hs]
  simp

theorem siteNumber_id (x : n) : siteNumber id x = cdag x * c x := by
  have h := oneBody_sitePart_id (1 : Matrix n n ℂ) x x
  rw [one_apply_eq, one_smul] at h
  rw [← h, siteNumber]
  congr 1
  ext i j
  rw [sitePart, of_apply, diagonal_apply, Matrix.one_apply, id, id]
  grind

theorem expect_occupied_mul (hv : v ≠ 0)
    (hs : ∀ w : n → ℂ, oneBody (diagonal w) v = (∑ i ∈ s, w i) • v) (f g : Matrix n n ℂ) :
    expect v (oneBody f * oneBody g) =
      (∑ x, (if x ∈ s then 1 else 0) * f x x) * (∑ x, (if x ∈ s then 1 else 0) * g x x) +
        ∑ x, ∑ y, (if x ∈ s then 1 else 0) * f x y * ((1 - if y ∈ s then 1 else 0) * g y x) := by
  have hstar : ∀ x, star (if x ∈ s then 1 else 0 : ℂ) = if x ∈ s then 1 else 0 := fun x ↦ by
    split_ifs <;> simp
  rw [expect_oneBody_mul_oneBody id hstar (siteNumber_id_apply hs), Finset.sum_mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [oneBody_sitePart_id, oneBody_sitePart_id, ← siteNumber_id, ← siteNumber_id,
      smul_mul_smul_comm, map_smul, expect_apply, mul_apply_eq_comp, siteNumber_id_apply hs,
      map_smul, siteNumber_id_apply hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_div_assoc, mul_div_assoc, div_self (fockInner_self_ne_zero hv)]
    ring
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_erase (a := x) Finset.univ (by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [oneBody_sitePart_id, oneBody_sitePart_id, smul_mul_smul_comm,
      hop_mul_hop_self (Finset.ne_of_mem_erase hy).symm, ← siteNumber_id, ← siteNumber_id,
      map_smul, expect_apply, LinearMap.sub_apply, mul_apply_eq_comp, siteNumber_id_apply hs,
      siteNumber_id_apply hs, map_smul, siteNumber_id_apply hs, map_sub, map_smul, map_smul,
      map_smul]
    simp only [smul_eq_mul]
    field_simp [fockInner_self_ne_zero hv]

theorem trace_occupiedProj_mul (U : Matrix n n ℂ) (s : Finset n) (f : Matrix n n ℂ) :
    trace (occupiedProj U s * f) = ∑ x, (if x ∈ s then 1 else 0) * (Uᴴ * f * U) x x := by
  rw [occupiedProj, show U * diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0) * Uᴴ * f =
    U * (diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0) * (Uᴴ * f)) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, trace]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [diag_apply, diagonal_mul]

/-- **The expectation value of a product of bilinears in a state with filled modes** is
`Tr(P f) Tr(P g) + Tr(P f (1 - P) g)`; with `g = f` this is the local electric energy.
Source: arXiv:2304.05916, lines 455–462. -/
theorem expect_oneBody_mul_oneBody_filled {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hv : v ≠ 0) (hs : ∀ w : n → ℂ, oneBody (diagonal w) v = (∑ i ∈ s, w i) • v)
    (f g : Matrix n n ℂ) :
    expect (secondQ U v) (oneBody f * oneBody g) =
      trace (occupiedProj U s * f) * trace (occupiedProj U s * g) +
        trace (occupiedProj U s * f * (1 - occupiedProj U s) * g) := by
  have h2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  rw [expect_secondQ hU v (L := oneBody (Uᴴ * f * U) * oneBody (Uᴴ * g * U)) (by
    rw [← mul_assoc, secondQ_mul_oneBody_conj hU, mul_assoc, secondQ_mul_oneBody_conj hU,
      mul_assoc]), expect_occupied_mul hv hs, trace_occupiedProj_mul, trace_occupiedProj_mul]
  congr 1
  have h3 : 1 - occupiedProj U s =
      U * diagonal (fun i ↦ 1 - if i ∈ s then (1 : ℂ) else 0) * Uᴴ := by
    rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2,
      occupiedProj]
  rw [Matrix.mul_assoc (occupiedProj U s * f), Matrix.mul_assoc (occupiedProj U s),
    trace_occupiedProj_mul, h3]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show Uᴴ * (f * (U * diagonal (fun i ↦ 1 - if i ∈ s then (1 : ℂ) else 0) * Uᴴ * g)) * U =
    Uᴴ * f * U * (diagonal (fun i ↦ 1 - if i ∈ s then (1 : ℂ) else 0) * (Uᴴ * g * U)) by
      simp only [Matrix.mul_assoc], Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [diagonal_mul]; ring

end FermionFock

end LGT

end
