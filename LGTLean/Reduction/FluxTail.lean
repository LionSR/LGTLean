/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exponential flux tails of low-energy states

On `ℓ²(X)`, `X` an arbitrary set of configurations, let

`(H ψ)(x) = d(x) ψ(x) + Σ_k (c_k(x) ψ(σ_k x) + conj (c_k(σ_k⁻¹ x)) ψ(σ_k⁻¹ x))`

with a real diagonal term `d`, unbounded in general, finitely many permutations `σ_k` of `X` and
bounded coefficients `c_k`. The untruncated Kogut–Susskind Hamiltonians of an abelian gauge group
have this form in the flux basis, with or without matter: `d` is the electric energy and the mass
term, the `σ_k` are the plaquette terms and the hopping terms. Let `m : X → ℤ` be the flux of one
link. This file bounds the weight of the low-energy states on large values of `m`, with constants
that see only the terms moving `m`, so that the bound does not depend on the size of the lattice.

*Energy of a region of large flux.* Let `τ` be a permutation of `X` that commutes with the hopping
terms and lowers the diagonal energy by at least `δ` on `{Λ₀ ≤ m}`: for a gauge theory `τ` lowers
the flux of the link by `Λ₀`, and multiplication by a function of the link variable commutes with
every plaquette and hopping term. If `E₀` bounds the energy from below, the state moved by `τ`
has energy at least `E₀`, so a state supported on `{Λ₀ ≤ m}` has energy at least `E₀ + δ`
(`LGT.FluxTail.gap_mul_le_form`). The bound `δ = g² Λ₀² / 2` is not reduced by the norm `O(1/g²)`
of the plaquette terms.

*Exponential weights.* For a real bounded weight `G`,
`⟨G ψ, (H - E₀) G ψ⟩ = Re ⟨G² ψ, (H - E₀) ψ⟩ - Σ_k Re Σ_x (G(x) - G(σ_k x))² t_k(x)`,
`t_k(x) = conj ψ(x) c_k(x) ψ(σ_k x)` (`LGT.FluxTail.form_weight`). With `G = F - 1`,
`F = exp(s · min((m - Λ₀)₊, M))`, the last sum is at most `Σ_k B_k (2 cosh(s w_k) - 2) ‖F ψ‖²`,
where `B_k` bounds `c_k` and `w_k` bounds the change of `m` under `σ_k`; it vanishes for the terms
that do not move `m`. On a subspace `W` on which `H - E₀` acts with norm at most `ω` — the span of
the eigenvectors of energy in `[E₀, E₀ + ω]` — this gives `‖G‖_W ≤ 1`, hence

`‖1_{Λ₀ + M ≤ m} ψ‖ ≤ 2 e^{-s M} ‖ψ‖` for all `ψ ∈ W`

(`LGT.FluxTail.tsum_tail_le`), for every `M`.

The statements mention no gauge theory; the file moves to QICLean once its interface is settled.

The question is that of truncating a compact gauge group, arXiv:1804.02082, outlook ("find suitable
ways to truncate compact gauge groups like for example SU(2) in a meaningful manner"). The argument
uses only that link variables commute with the magnetic and hopping terms and shift the electric
field. Other bounds for the pure `U(1)` theory, by other methods and not used here, are in
arXiv:2611.26720 and arXiv:2611.14188.

## Main definitions

* `LGT.FluxTail.HopData` — the diagonal term, the permutations and their coefficients.
* `LGT.FluxTail.HopData.act` — the operator `H` on functions.
* `LGT.FluxTail.HopData.form` — its quadratic form.
* `LGT.FluxTail.IsWindow` — a subspace of `ℓ²(X)` on which `H - E₀` acts with norm at most `ω`.
* `LGT.FluxTail.IsFluxCoordinate` — a flux coordinate of a hopping Hamiltonian.

## Main results

* `LGT.FluxTail.gap_mul_le_form` — the energy of a state supported on large flux.
* `LGT.FluxTail.form_weight` — the form of a weighted state.
* `LGT.FluxTail.tsum_tail_le_of_weight` — a weighted energy inequality gives a tail bound.
* `LGT.FluxTail.tsum_tail_le` — the exponential tail bound.
* `LGT.FluxTail.isWindow_span_of_linear`, `LGT.FluxTail.isWindow_span` — the span of eigenvectors
  is a window.
* `LGT.FluxTail.IsFluxCoordinate.tsum_tail_le` — **the tail of a flux coordinate** with electric
  term `(a/2) m²`, moved by terms of total bound `v`:
  `Σ_{|m| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(√(a/v) Λ₀ / 8)) ‖ψ‖²`.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace FluxTail

variable {X K : Type*} [Fintype K]

/-! ### Square-summable functions -/

/-- The square of the norm of `ψ ∈ ℓ²(X)` is the sum of `‖ψ x‖²`. -/
theorem hasSum_norm_sq (ψ : ℓ²(X, ℂ)) : HasSum (fun x ↦ ‖ψ x‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ψ
  simpa using h

theorem summable_norm_sq (ψ : ℓ²(X, ℂ)) : Summable fun x ↦ ‖ψ x‖ ^ 2 :=
  (hasSum_norm_sq ψ).summable

theorem tsum_norm_sq (ψ : ℓ²(X, ℂ)) : ∑' x, ‖ψ x‖ ^ 2 = ‖ψ‖ ^ 2 :=
  (hasSum_norm_sq ψ).tsum_eq

theorem memℓp_two_iff {f : X → ℂ} : Memℓp f 2 ↔ Summable fun x ↦ ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- A bounded function times a square-summable function read along a permutation is
square-summable. -/
theorem memℓp_mul_comp {ψ : X → ℂ} (hψ : Memℓp ψ 2) {c : X → ℂ} {C : ℝ}
    (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X) : Memℓp (fun x ↦ c x * ψ (σ x)) 2 := by
  rw [memℓp_two_iff] at hψ ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    (((σ.summable_iff (f := fun x ↦ ‖ψ x‖ ^ 2)).2 hψ).mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc x) 2) (by positivity)

/-- The product of two square-summable functions is summable. -/
theorem summable_mul_of_memℓp {f g : X → ℂ} (hf : Memℓp f 2) (hg : Memℓp g 2) :
    Summable fun x ↦ ‖f x‖ * ‖g x‖ := by
  rw [memℓp_two_iff] at hf hg
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (hf.add hg)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), sq_nonneg ‖f x‖, sq_nonneg ‖g x‖]

theorem summable_conj_mul {f g : X → ℂ} (hf : Memℓp f 2) (hg : Memℓp g 2) :
    Summable fun x ↦ conj (f x) * g x :=
  Summable.of_norm (by simpa using summable_mul_of_memℓp hf hg)

/-- Multiplication by a bounded real function on `ℓ²(X)`. -/
def mulOp (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x ↦ (G x : ℂ) * ψ x,
        memℓp_mul_comp (lp.memℓp ψ) (fun x ↦ by simpa using hG x) 1⟩
      map_add' := fun ψ χ ↦ lp.ext <| funext fun x ↦ mul_add (G x : ℂ) (ψ x) (χ x)
      map_smul' := fun a ψ ↦ lp.ext <| funext fun x ↦ mul_left_comm (G x : ℂ) a (ψ x) }
    |C| fun ψ ↦ by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← tsum_norm_sq, mul_pow, ← tsum_norm_sq, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun x ↦ ?_) (summable_norm_sq _)
        ((summable_norm_sq ψ).mul_left _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) ((hG x).trans (le_abs_self C)) 2) (by positivity)

@[simp]
theorem mulOp_apply (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C) (ψ : ℓ²(X, ℂ)) (x : X) :
    mulOp G C hG ψ x = (G x : ℂ) * ψ x :=
  rfl

/-- **A low-energy window** of an operator `A`: a subspace `W` of `ℓ²(X)` that `A - E₀` maps into
itself with norm at most `ω`. `A` sends `ψ ∈ ℓ²(X)` to a function on `X`, not square-summable in
general, so that unbounded operators are included. The span of finitely many eigenvectors of `A` in
`ℓ²(X)` with eigenvalues in `[E₀, E₀ + ω]` is a window, and so is the range of the spectral
projection of `[E₀, E₀ + ω]`. -/
def IsWindow (A : ℓ²(X, ℂ) → X → ℂ) (W : Submodule ℂ ℓ²(X, ℂ)) (E₀ ω : ℝ) : Prop :=
  ∀ ψ ∈ W, ∃ φ ∈ W, ‖φ‖ ≤ ω * ‖ψ‖ ∧ ∀ x, φ x = A ψ x - E₀ * ψ x

/-! ### The Hamiltonian -/

variable (X K) in
/-- **A diagonal operator plus finitely many weighted permutations and their adjoints**: the real
diagonal function `diag`, unbounded in general, the permutations `perm k` of the configurations
and their coefficients `coeff k`, bounded by `bound k`. -/
structure HopData where
  /-- the diagonal energy -/
  diag : X → ℝ
  /-- the permutation of the configurations of each hopping term -/
  perm : K → Equiv.Perm X
  /-- the coefficient of each hopping term -/
  coeff : K → X → ℂ
  /-- a bound of the coefficient -/
  bound : K → ℝ
  norm_coeff_le : ∀ k x, ‖coeff k x‖ ≤ bound k

namespace HopData

variable (𝓗 : HopData X K)

/-- **The operator**
`(H ψ)(x) = d(x) ψ(x) + Σ_k (c_k(x) ψ(σ_k x) + conj (c_k(σ_k⁻¹ x)) ψ(σ_k⁻¹ x))` on arbitrary
functions `ψ` of the configuration. -/
def act (ψ : X → ℂ) (x : X) : ℂ :=
  𝓗.diag x * ψ x + ∑ k, (𝓗.coeff k x * ψ (𝓗.perm k x) +
    conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x))

/-- **The quadratic form**
`⟨ψ, H ψ⟩ = Σ_x d(x) |ψ(x)|² + 2 Σ_k Re Σ_x conj ψ(x) c_k(x) ψ(σ_k x)`. -/
def form (ψ : X → ℂ) : ℝ :=
  ∑' x, 𝓗.diag x * ‖ψ x‖ ^ 2 +
    2 * ∑ k, (∑' x, conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x))).re

/-- **A low-energy window** of the Hamiltonian, `LGT.FluxTail.IsWindow` for the operator `act`. -/
def IsWindow (W : Submodule ℂ ℓ²(X, ℂ)) (E₀ ω : ℝ) : Prop :=
  FluxTail.IsWindow (fun ψ ↦ 𝓗.act ψ) W E₀ ω

/-- **A lower bound of the energy**: `E₀ ‖y‖² ≤ ⟨y, H y⟩` for the finitely supported `y`. -/
def IsLowerBound (E₀ : ℝ) : Prop :=
  ∀ y : X →₀ ℂ, E₀ * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y

end HopData

variable (𝓗 : HopData X K)

/-- On a square-summable function that `H` maps to a square-summable function, the diagonal term
is square-summable. -/
theorem memℓp_diag_mul {ψ : X → ℂ} (hψ : Memℓp ψ 2) (h : Memℓp (𝓗.act ψ) 2) :
    Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ψ x) 2 := by
  have hk : ∀ k, Memℓp (fun x ↦ 𝓗.coeff k x * ψ (𝓗.perm k x) +
      conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x)) 2 := fun k ↦
    (memℓp_mul_comp hψ (𝓗.norm_coeff_le k) _).add
      (memℓp_mul_comp (c := fun x ↦ conj (𝓗.coeff k ((𝓗.perm k).symm x))) hψ
        (fun x ↦ by simpa using 𝓗.norm_coeff_le k _) (𝓗.perm k).symm)
  have hs := Finset.sum_induction _ (fun f : X → ℂ ↦ Memℓp f 2) (fun _ _ ↦ Memℓp.add)
    zero_memℓp (s := Finset.univ) fun k _ ↦ hk k
  convert h.sub hs using 1
  funext x
  simp [HopData.act, Finset.sum_apply]

omit [Fintype K] in
/-- The matrix element of one hopping term, summand by summand. -/
theorem summable_hop {f g : X → ℂ} (hf : Memℓp f 2) (hg : Memℓp g 2) (k : K) :
    Summable fun x ↦ conj (f x) * (𝓗.coeff k x * g (𝓗.perm k x)) :=
  summable_conj_mul hf (memℓp_mul_comp hg (𝓗.norm_coeff_le k) _)

theorem summable_bounded_mul {t : X → ℂ} (ht : Summable t) {b : X → ℝ} {B : ℝ}
    (hb : ∀ x, |b x| ≤ B) : Summable fun x ↦ (b x : ℂ) * t x := by
  refine Summable.of_norm_bounded (ht.norm.mul_left B) fun x ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

omit [Fintype K] in
/-- The diagonal energy of a function with `d ψ` square-summable is finite, also after
multiplication by a bounded weight. -/
theorem summable_diag_mul_norm_sq {ψ : X → ℂ} (hψ : Memℓp ψ 2)
    (hd : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ψ x) 2) {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) :
    Summable fun x ↦ 𝓗.diag x * ‖(G x : ℂ) * ψ x‖ ^ 2 := by
  refine Complex.summable_ofReal.1 ?_
  convert summable_bounded_mul (summable_conj_mul hψ hd) (b := fun x ↦ G x ^ 2) (B := C ^ 2)
    (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hG x) 2) using 2 with x
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have := Complex.conj_mul' (ψ x)
  push_cast
  linear_combination (-(G x : ℂ) ^ 2 * 𝓗.diag x) * this

/-- **The form of a weighted state** (the double-commutator identity): for `φ = (H - E₀) ψ`
square-summable and a bounded real weight `G`,
`⟨G ψ, H G ψ⟩ - E₀ ‖G ψ‖² = Re ⟨G ψ, G φ⟩ - Σ_k Re Σ_x (G(x) - G(σ_k x))² t_k(x)` with
`t_k(x) = conj ψ(x) c_k(x) ψ(σ_k x)`. -/
theorem form_weight {ψ φ : X → ℂ} (hψ : Memℓp ψ 2) (hφ2 : Memℓp φ 2) {E₀ : ℝ}
    (hφ : ∀ x, φ x = 𝓗.act ψ x - E₀ * ψ x) {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) :
    𝓗.form (fun x ↦ G x * ψ x) - E₀ * ∑' x, ‖(G x : ℂ) * ψ x‖ ^ 2 =
      (∑' x, conj ((G x : ℂ) * ψ x) * (G x * φ x)).re -
        ∑ k, (∑' x, (((G x - G (𝓗.perm k x)) ^ 2 : ℝ) : ℂ) *
          (conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)))).re := by
  have hsq : ∀ x y, |G x * G y| ≤ C ^ 2 := fun x y ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (hG x) (hG y) (abs_nonneg _) ((abs_nonneg _).trans (hG x))
  have hGψ : Memℓp (fun x ↦ (G x : ℂ) * ψ x) 2 :=
    memℓp_mul_comp hψ (fun x ↦ by simpa using hG x) 1
  have hact : Memℓp (𝓗.act ψ) 2 := by
    convert hφ2.add (hψ.const_mul (E₀ : ℂ)) using 1
    funext x
    simp [hφ x]
  have hd := summable_diag_mul_norm_sq 𝓗 hψ (memℓp_diag_mul 𝓗 hψ hact) hG
  have hn : Summable fun x ↦ ‖(G x : ℂ) * ψ x‖ ^ 2 := memℓp_two_iff.1 hGψ
  -- the hopping terms, one by one
  obtain ⟨t, ht⟩ : ∃ t : K → X → ℂ,
      ∀ k x, conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)) = t k x := ⟨_, fun _ _ ↦ rfl⟩
  have hts : ∀ k, Summable (t k) := fun k ↦ by simpa only [ht] using summable_hop 𝓗 hψ hψ k
  have ha : ∀ k, Summable fun x ↦ ((G x * G x : ℝ) : ℂ) * t k x := fun k ↦
    summable_bounded_mul (hts k) fun x ↦ hsq x x
  have hb : ∀ k, Summable fun x ↦ ((G (𝓗.perm k x) * G (𝓗.perm k x) : ℝ) : ℂ) * t k x :=
    fun k ↦ summable_bounded_mul (hts k) fun x ↦ hsq _ _
  have hc : ∀ k, Summable fun x ↦ ((G x * G (𝓗.perm k x) : ℝ) : ℂ) * t k x :=
    fun k ↦ summable_bounded_mul (hts k) fun x ↦ hsq _ _
  -- the adjoint of a hopping term, reindexed
  have hr : ∀ k, HasSum (fun x ↦ ((G x * G x : ℝ) : ℂ) * (conj (ψ x) *
      (conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x))))
      (conj (∑' x, ((G (𝓗.perm k x) * G (𝓗.perm k x) : ℝ) : ℂ) * t k x)) := fun k ↦ by
    rw [← (𝓗.perm k).hasSum_iff]
    convert Complex.hasSum_conj'.2 (hb k).hasSum using 1
    funext x
    simp only [← ht, Function.comp_apply, Equiv.symm_apply_apply, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  have key : HasSum (fun x ↦ conj ((G x : ℂ) * ψ x) * (G x * φ x))
      (((∑' x, 𝓗.diag x * ‖(G x : ℂ) * ψ x‖ ^ 2 : ℝ) : ℂ) -
        ((E₀ * ∑' x, ‖(G x : ℂ) * ψ x‖ ^ 2 : ℝ) : ℂ) +
        ∑ k, (∑' x, ((G x * G x : ℝ) : ℂ) * t k x +
          conj (∑' x, ((G (𝓗.perm k x) * G (𝓗.perm k x) : ℝ) : ℂ) * t k x))) := by
    convert ((Complex.hasSum_ofReal.2 hd.hasSum).sub
      (Complex.hasSum_ofReal.2 (hn.hasSum.mul_left E₀))).add
      (hasSum_sum (s := Finset.univ) fun k _ ↦ (ha k).hasSum.add (hr k)) using 1
    funext x
    have h2 := Complex.conj_mul' (ψ x)
    have h3 : ∑ k, (((G x * G x : ℝ) : ℂ) * t k x + ((G x * G x : ℝ) : ℂ) * (conj (ψ x) *
          (conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x)))) =
        G x * G x * conj (ψ x) * ∑ k, (𝓗.coeff k x * ψ (𝓗.perm k x) +
          conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ht]
      push_cast
      ring
    rw [h3]
    simp only [hφ x, HopData.act, map_mul, Complex.conj_ofReal, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    linear_combination ((G x : ℂ) ^ 2 * (𝓗.diag x - E₀)) * h2
  have hk : ∀ k, (∑' x, conj ((G x : ℂ) * ψ x) *
      (𝓗.coeff k x * (G (𝓗.perm k x) * ψ (𝓗.perm k x)))) =
      ∑' x, ((G x * G (𝓗.perm k x) : ℝ) : ℂ) * t k x := fun k ↦ by
    refine tsum_congr fun x ↦ ?_
    rw [← ht, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hk' : ∀ k, (∑' x, (((G x - G (𝓗.perm k x)) ^ 2 : ℝ) : ℂ) * t k x) =
      ∑' x, ((G x * G x : ℝ) : ℂ) * t k x +
        ∑' x, ((G (𝓗.perm k x) * G (𝓗.perm k x) : ℝ) : ℂ) * t k x -
        2 * ∑' x, ((G x * G (𝓗.perm k x) : ℝ) : ℂ) * t k x := fun k ↦ by
    rw [← (ha k).tsum_add (hb k), ← tsum_mul_left, ← ((ha k).add (hb k)).tsum_sub
      ((hc k).mul_left 2)]
    refine tsum_congr fun x ↦ ?_
    push_cast
    ring
  have h2re : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by simp
  rw [key.tsum_eq, HopData.form]
  simp only [hk, ht, hk', h2re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum,
    Complex.conj_re, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-! ### The energy of a region of large flux -/

/-- **The form of a truncation converges**: for `ψ` and `d ψ` square-summable, the form of the
restriction of `ψ` to a finite set `S` tends to the form of `ψ`. -/
theorem tendsto_form_indicator {ψ : X → ℂ} (hψ : Memℓp ψ 2)
    (hd : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ψ x) 2) :
    Tendsto (fun S : Finset X ↦ 𝓗.form ((S : Set X).indicator ψ)) atTop (𝓝 (𝓗.form ψ)) := by
  classical
  have hmem : ∀ x : X, ∀ᶠ S : Finset X in atTop, x ∈ S := fun x ↦
    (eventually_ge_atTop {x}).mono fun S hS ↦ hS (Finset.mem_singleton_self x)
  refine Tendsto.add ?_ (Tendsto.const_mul 2 (tendsto_finsetSum _ fun k _ ↦
    (Complex.continuous_re.tendsto _).comp ?_))
  · have hs : Summable fun x ↦ 𝓗.diag x * ‖ψ x‖ ^ 2 := by
      simpa using summable_diag_mul_norm_sq 𝓗 hψ hd (G := fun _ ↦ 1) (C := 1) (by simp)
    refine tendsto_tsum_of_dominated_convergence hs.norm (fun x ↦ ?_)
      (Eventually.of_forall fun S x ↦ ?_)
    · refine tendsto_const_nhds.congr' ((hmem x).mono fun S hS ↦ ?_)
      simp [hS]
    · by_cases hx : x ∈ S <;> simp [hx, abs_nonneg, mul_nonneg]
  · refine tendsto_tsum_of_dominated_convergence (summable_hop 𝓗 hψ hψ k).norm (fun x ↦ ?_)
      (Eventually.of_forall fun S x ↦ ?_)
    · refine tendsto_const_nhds.congr' (((hmem x).and (hmem (𝓗.perm k x))).mono fun S hS ↦ ?_)
      simp [hS.1, hS.2]
    · by_cases hx : x ∈ S <;> by_cases hy : 𝓗.perm k x ∈ S <;>
        simp [hx, hy, mul_nonneg]

/-- **The energy of a state supported on large flux** (the boost inequality). Let the permutation
`τ` commute with the hopping terms and lower the diagonal energy by at least `δ` on the set `P`.
If `E₀` is a lower bound of the energy, a state supported on `P` has energy at least `E₀ + δ`. -/
theorem gap_mul_le_form {E₀ δ : ℝ} (hE : 𝓗.IsLowerBound E₀) {P : Set X} {τ : Equiv.Perm X}
    (hτσ : ∀ k x, 𝓗.perm k (τ x) = τ (𝓗.perm k x))
    (hτc : ∀ k x, 𝓗.coeff k (τ x) = 𝓗.coeff k x)
    (hτd : ∀ x ∈ P, 𝓗.diag (τ x) + δ ≤ 𝓗.diag x) {ψ : X → ℂ} (hψ : Memℓp ψ 2)
    (hd : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ψ x) 2) (hP : ∀ x ∉ P, ψ x = 0) :
    (E₀ + δ) * ∑' x, ‖ψ x‖ ^ 2 ≤ 𝓗.form ψ := by
  classical
  have hsum := memℓp_two_iff.1 hψ
  -- finitely supported states first
  have hfin : ∀ S : Finset X, (E₀ + δ) * ∑' x, ‖(S : Set X).indicator ψ x‖ ^ 2 ≤
      𝓗.form ((S : Set X).indicator ψ) := fun S ↦ by
    obtain ⟨y, hy⟩ : ∃ y : X →₀ ℂ, ∀ x, y x = (S : Set X).indicator ψ x :=
      ⟨Finsupp.onFinset S ((S : Set X).indicator ψ) fun x hx ↦ by
        by_contra h
        exact hx (by simp [h]), fun x ↦ rfl⟩
    have hyP : ∀ x ∉ P, y x = 0 := fun x hx ↦ by
      rw [hy, Set.indicator_apply]
      split_ifs
      exacts [hP x hx, rfl]
    have h := hE (y.equivMapDomain τ)
    simp only [Finsupp.equivMapDomain_apply, HopData.form] at h
    rw [← τ.tsum_eq, ← τ.tsum_eq (fun x ↦ 𝓗.diag x * _)] at h
    have hk : ∀ k, (∑' x, conj (y (τ.symm x)) * (𝓗.coeff k x * y (τ.symm (𝓗.perm k x)))) =
        ∑' x, conj (y x) * (𝓗.coeff k x * y (𝓗.perm k x)) := fun k ↦ by
      rw [← τ.tsum_eq]
      simp only [hτσ, hτc, Equiv.symm_apply_apply]
    simp only [hk, Equiv.symm_apply_apply] at h
    simp only [← hy, HopData.form]
    have hfs : ∀ f : X → ℝ, Summable fun x ↦ f x * ‖y x‖ ^ 2 := fun f ↦
      summable_of_ne_finset_zero (s := y.support) fun x hx ↦ by
        simp [Finsupp.notMem_support_iff.1 hx]
    have hdiag : ∑' x, 𝓗.diag (τ x) * ‖y x‖ ^ 2 + δ * ∑' x, ‖y x‖ ^ 2 ≤
        ∑' x, 𝓗.diag x * ‖y x‖ ^ 2 := by
      rw [← tsum_mul_left, ← (hfs _).tsum_add (hfs fun _ ↦ δ)]
      refine Summable.tsum_le_tsum (fun x ↦ ?_) ((hfs _).add (hfs fun _ ↦ δ)) (hfs _)
      by_cases hx : x ∈ P
      · rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hτd x hx) (by positivity)
      · simp [hyP x hx]
    linarith
  have hn : Tendsto (fun S : Finset X ↦ ∑' x, ‖(S : Set X).indicator ψ x‖ ^ 2) atTop
      (𝓝 (∑' x, ‖ψ x‖ ^ 2)) := by
    have : ∀ S : Finset X, ∑' x, ‖(S : Set X).indicator ψ x‖ ^ 2 = ∑ x ∈ S, ‖ψ x‖ ^ 2 :=
      fun S ↦ by
        rw [tsum_eq_sum (s := S) fun x hx ↦ by simp [hx]]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    simpa only [this, HasSum, SummationFilter.unconditional_filter] using hsum.hasSum
  exact le_of_tendsto_of_tendsto' (hn.const_mul _) (tendsto_form_indicator 𝓗 hψ hd) hfin

/-! ### The tail bound -/

/-- The difference of two exponentials, `(e^a - e^b)² = e^a e^b (2 cosh(a - b) - 2)`. -/
theorem sq_exp_sub_exp (a b : ℝ) :
    (Real.exp a - Real.exp b) ^ 2 = Real.exp a * Real.exp b * (2 * Real.cosh (a - b) - 2) := by
  rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub]
  field_simp
  ring

/-- For exponentials of functions differing by at most `w`,
`(e^a - e^b)² ≤ e^a e^b (2 cosh w - 2)`. -/
theorem sq_exp_sub_exp_le {a b w : ℝ} (h : |a - b| ≤ w) :
    (Real.exp a - Real.exp b) ^ 2 ≤ Real.exp a * Real.exp b * (2 * Real.cosh w - 2) := by
  rw [sq_exp_sub_exp]
  have : Real.cosh (a - b) ≤ Real.cosh w :=
    Real.cosh_le_cosh.2 (h.trans (le_abs_self w))
  gcongr

omit [Fintype K] in
/-- **The commutator term.** For the weight `G = F - 1`, `F = e^f`, with `f` changing by at most
`w k` along `σ_k`, the commutator term of `form_weight` is at most `B_k (2 cosh w_k - 2) ‖F ψ‖²`. -/
theorem abs_commutator_le {ψ : X → ℂ} (hψ : Memℓp ψ 2) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, Real.exp (f x) ≤ C) (k : K) {w : ℝ} (hw : ∀ x, |f x - f (𝓗.perm k x)| ≤ w) :
    |(∑' x, ((((Real.exp (f x) - 1) - (Real.exp (f (𝓗.perm k x)) - 1)) ^ 2 : ℝ) : ℂ) *
      (conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)))).re| ≤
      𝓗.bound k * (2 * Real.cosh w - 2) * ∑' x, ‖(Real.exp (f x) : ℂ) * ψ x‖ ^ 2 := by
  have hF : Memℓp (fun x ↦ ((Real.exp (f x) : ℝ) : ℂ) * ψ x) 2 :=
    memℓp_mul_comp hψ (fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hf x) 1
  have hs := memℓp_two_iff.1 hF
  have hs' : Summable fun x ↦ ‖((Real.exp (f (𝓗.perm k x)) : ℝ) : ℂ) * ψ (𝓗.perm k x)‖ ^ 2 :=
    ((𝓗.perm k).summable_iff
      (f := fun x ↦ ‖((Real.exp (f x) : ℝ) : ℂ) * ψ x‖ ^ 2)).2 hs
  have hcosh : 0 ≤ 2 * Real.cosh w - 2 := by linarith [Real.one_le_cosh w]
  set c := 𝓗.bound k * (2 * Real.cosh w - 2) with hcdef
  have hmaj : Summable fun x ↦ c / 2 * (‖((Real.exp (f x) : ℝ) : ℂ) * ψ x‖ ^ 2 +
      ‖((Real.exp (f (𝓗.perm k x)) : ℝ) : ℂ) * ψ (𝓗.perm k x)‖ ^ 2) := (hs.add hs').mul_left _
  refine (Complex.abs_re_le_norm _).trans ((tsum_of_norm_bounded hmaj.hasSum fun x ↦ ?_).trans ?_)
  · have hB : 0 ≤ 𝓗.bound k := (norm_nonneg _).trans (𝓗.norm_coeff_le k x)
    have h1 := sq_exp_sub_exp_le (hw x)
    set a := Real.exp (f x)
    set b := Real.exp (f (𝓗.perm k x))
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, abs_of_pos ha,
      abs_of_pos hb]
    rw [abs_of_nonneg (sq_nonneg _), show a - 1 - (b - 1) = a - b by ring]
    calc (a - b) ^ 2 * (‖ψ x‖ * (‖𝓗.coeff k x‖ * ‖ψ (𝓗.perm k x)‖))
        ≤ a * b * (2 * Real.cosh w - 2) * (‖ψ x‖ * (𝓗.bound k * ‖ψ (𝓗.perm k x)‖)) := by
          gcongr
          exact 𝓗.norm_coeff_le k x
      _ = c * ((a * ‖ψ x‖) * (b * ‖ψ (𝓗.perm k x)‖)) := by rw [hcdef]; ring
      _ ≤ c / 2 * ((a * ‖ψ x‖) ^ 2 + (b * ‖ψ (𝓗.perm k x)‖) ^ 2) := by
          have hc : 0 ≤ c := mul_nonneg hB hcosh
          nlinarith [mul_nonneg hc (sq_nonneg (a * ‖ψ x‖ - b * ‖ψ (𝓗.perm k x)‖))]
  · rw [tsum_mul_left, hs.tsum_add hs',
      (𝓗.perm k).tsum_eq (fun x ↦ ‖((Real.exp (f x) : ℝ) : ℂ) * ψ x‖ ^ 2)]
    linarith

/-- The exponent `f = s · min((m - Λ₀)₊, M)` of the weight, for a function `m : X → ℤ`. -/
def ramp (s : ℝ) (m : X → ℤ) (Λ₀ : ℤ) (M : ℕ) (x : X) : ℝ :=
  s * min (max ((m x : ℝ) - Λ₀) 0) M

/-- **The weight** `G = e^f - 1`, `f = s · min((m - Λ₀)₊, M)`. It vanishes for `m ≤ Λ₀`. -/
def expWeight (s : ℝ) (m : X → ℤ) (Λ₀ : ℤ) (M : ℕ) (x : X) : ℝ :=
  Real.exp (ramp s m Λ₀ M x) - 1

section Weight

variable {s : ℝ} (hs : 0 ≤ s) (m : X → ℤ) (Λ₀ : ℤ) (M : ℕ)

include hs

theorem ramp_nonneg (x : X) : 0 ≤ ramp s m Λ₀ M x :=
  mul_nonneg hs (le_min (le_max_right _ _) (Nat.cast_nonneg M))

theorem exp_ramp_le (x : X) : Real.exp (ramp s m Λ₀ M x) ≤ Real.exp (s * M) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)

theorem abs_ramp_sub_ramp_le {m' : X → ℤ} {w : ℝ} {x y : X}
    (h : |((m x : ℤ) : ℝ) - m' y| ≤ w) : |ramp s m Λ₀ M x - ramp s m' Λ₀ M y| ≤ s * w := by
  rw [ramp, ramp, ← mul_sub, abs_mul, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h) hs
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (by simp))
  simp

theorem expWeight_nonneg (x : X) : 0 ≤ expWeight s m Λ₀ M x :=
  sub_nonneg.2 (Real.one_le_exp (ramp_nonneg hs m Λ₀ M x))

theorem abs_expWeight_le (x : X) : |expWeight s m Λ₀ M x| ≤ Real.exp (s * M) := by
  rw [abs_of_nonneg (expWeight_nonneg hs m Λ₀ M x), expWeight]
  linarith [exp_ramp_le hs m Λ₀ M x]

omit hs in
theorem expWeight_of_le {x : X} (hx : m x ≤ Λ₀) : expWeight s m Λ₀ M x = 0 := by
  have : ((m x : ℤ) : ℝ) - Λ₀ ≤ 0 := by
    rw [sub_nonpos]
    exact_mod_cast hx
  simp [expWeight, ramp, max_eq_right this]

omit [Fintype K] in
/-- The norm of `F ψ`, `F = G + 1 = e^f`. -/
theorem tsum_exp_ramp_mul_le (χ : ℓ²(X, ℂ)) :
    ∑' x, ‖((Real.exp (ramp s m Λ₀ M x) : ℝ) : ℂ) * χ x‖ ^ 2 ≤
      (‖mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) χ‖ + ‖χ‖) ^ 2 := by
  set T := mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) with hT
  have h : ∀ x, ((Real.exp (ramp s m Λ₀ M x) : ℝ) : ℂ) * χ x = (T χ + χ) x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hT, mulOp_apply, expWeight]
    push_cast
    ring
  simp only [h, tsum_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- **From the weighted energy inequality to the tail.** Let `T` be the multiplication by the weight
`G = e^f - 1`, and let every `χ` in a subspace `W` have a partner `φ ∈ W`, `‖φ‖ ≤ ω ‖χ‖`, with
`δ ‖T χ‖² ≤ ‖T χ‖ ‖T φ‖ + η (‖T χ‖ + ‖χ‖)²`. If `4 η ≤ δ - ω` then `T` has norm at most one on `W`,
and `‖1_{Λ₀ + M ≤ m} ψ‖ ≤ 2 e^{-s M} ‖ψ‖` for `ψ ∈ W`. In the applications `φ = (H - E₀) χ`. -/
theorem tsum_tail_le_of_weight {W : Submodule ℂ ℓ²(X, ℂ)} {ω δ η : ℝ} (hω : ω < δ) (hη0 : 0 ≤ η)
    (hη : 4 * η ≤ δ - ω)
    (main : ∀ χ ∈ W, ∃ φ ∈ W, ‖φ‖ ≤ ω * ‖χ‖ ∧
      δ * ‖mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) χ‖ ^ 2 ≤
        ‖mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) χ‖ *
          ‖mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) φ‖ +
            η * (‖mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) χ‖ + ‖χ‖) ^ 2)
    {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ∑' x, {x | Λ₀ + M ≤ m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      (2 * Real.exp (-(s * M)) * ‖ψ‖) ^ 2 := by
  rcases eq_or_ne ψ 0 with rfl | hψ0
  · simp [Set.indicator]
  have hω0 : 0 ≤ ω := by
    obtain ⟨φ, -, hφ, -⟩ := main ψ hψ
    exact nonneg_of_mul_nonneg_left ((norm_nonneg φ).trans hφ) (norm_pos_iff.2 hψ0)
  have hδ : 0 < δ := hω0.trans_lt hω
  set T := mulOp (expWeight s m Λ₀ M) _ (abs_expWeight_le hs m Λ₀ M) with hT
  set A := ‖T.comp W.subtypeL‖ with hA
  have hA0 : 0 ≤ A := hA ▸ norm_nonneg (T.comp W.subtypeL)
  have hTA : ∀ χ ∈ W, ‖T χ‖ ≤ A * ‖χ‖ := fun χ hχ ↦ (T.comp W.subtypeL).le_opNorm ⟨χ, hχ⟩
  have main' : ∀ χ ∈ W, δ * ‖T χ‖ ^ 2 ≤ (ω * A ^ 2 + η * (A + 1) ^ 2) * ‖χ‖ ^ 2 := fun χ hχ ↦ by
    obtain ⟨φ, hφW, hφ, h⟩ := main χ hχ
    have h5 := hTA χ hχ
    have h6 : ‖T φ‖ ≤ A * (ω * ‖χ‖) :=
      (hTA φ hφW).trans (mul_le_mul_of_nonneg_left hφ hA0)
    have h7 : ‖T χ‖ * ‖T φ‖ ≤ (A * ‖χ‖) * (A * (ω * ‖χ‖)) :=
      mul_le_mul h5 h6 (norm_nonneg _) (by positivity)
    have h8 : (‖T χ‖ + ‖χ‖) ^ 2 ≤ ((A + 1) * ‖χ‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h9 := mul_le_mul_of_nonneg_left h8 hη0
    nlinarith
  -- the norm of the weight on the window is at most one
  have hA1 : A ≤ 1 := by
    have hN : A ≤ √((ω * A ^ 2 + η * (A + 1) ^ 2) / δ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun χ ↦ ?_
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
      exact main' χ χ.property
    have hN2 := pow_le_pow_left₀ hA0 hN 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hδ] at hN2
    by_contra hlt
    rw [not_le] at hlt
    have h1 : 4 * η * (A + 1) ^ 2 ≤ (δ - ω) * (A + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hη (sq_nonneg _)
    have h2 : 0 < (δ - ω) * ((A - 1) * (3 * A + 1)) :=
      mul_pos (sub_pos.2 hω) (mul_pos (sub_pos.2 hlt) (by linarith))
    nlinarith
  -- the tail
  have hFψ : (‖T ψ‖ + ‖ψ‖) ^ 2 ≤ (2 * ‖ψ‖) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := (hTA ψ hψ).trans (mul_le_mul_of_nonneg_right hA1 (norm_nonneg _))
    linarith
  have hFs : Summable fun x ↦ ‖((Real.exp (ramp s m Λ₀ M x) : ℝ) : ℂ) * ψ x‖ ^ 2 :=
    memℓp_two_iff.1 (memℓp_mul_comp (lp.memℓp ψ) (fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_ramp_le hs m Λ₀ M x) 1)
  calc ∑' x, {x | Λ₀ + M ≤ m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x
      ≤ ∑' x, Real.exp (-(s * M)) ^ 2 * ‖((Real.exp (ramp s m Λ₀ M x) : ℝ) : ℂ) * ψ x‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun x ↦ ?_) ((summable_norm_sq ψ).indicator _)
          (hFs.mul_left _)
        by_cases hx : Λ₀ + M ≤ m x
        · have hfx : ramp s m Λ₀ M x = s * M := by
            have : (M : ℝ) ≤ (m x : ℝ) - Λ₀ := by
              rw [le_sub_iff_add_le']
              exact_mod_cast hx
            rw [ramp, max_eq_left ((Nat.cast_nonneg M).trans this), min_eq_right this]
          rw [Set.indicator_of_mem (by exact hx), norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), hfx, ← mul_pow, ← mul_assoc, ← Real.exp_add]
          simp
        · rw [Set.indicator_of_notMem (by exact hx)]
          positivity
    _ = Real.exp (-(s * M)) ^ 2 * ∑' x, ‖((Real.exp (ramp s m Λ₀ M x) : ℝ) : ℂ) * ψ x‖ ^ 2 :=
        tsum_mul_left
    _ ≤ Real.exp (-(s * M)) ^ 2 * (2 * ‖ψ‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((tsum_exp_ramp_mul_le hs m Λ₀ M ψ).trans hFψ) (by positivity)
    _ = (2 * Real.exp (-(s * M)) * ‖ψ‖) ^ 2 := by ring

end Weight

/-- **Exponential flux tails of low-energy states.** Let `W` be a low-energy window of
`H - E₀` of width `ω`, `E₀` a lower bound of the energy, `m : X → ℤ` a function that the hopping
term `k` changes by at most `w k`, and `τ` a permutation that commutes with the hopping terms and
lowers the diagonal energy by at least `δ` where `Λ₀ ≤ m`. If
`4 Σ_k B_k (2 cosh(s w_k) - 2) ≤ δ - ω` and `ω < δ`, then for every `M` and every `ψ ∈ W`
`‖1_{Λ₀ + M ≤ m} ψ‖ ≤ 2 e^{-s M} ‖ψ‖`. -/
theorem tsum_tail_le {W : Submodule ℂ ℓ²(X, ℂ)} {E₀ ω δ s : ℝ} (hE : 𝓗.IsLowerBound E₀)
    (hW : 𝓗.IsWindow W E₀ ω) (hω : ω < δ) (hs : 0 ≤ s) {m : X → ℤ} {w : K → ℝ}
    (hm : ∀ k x, |((m x : ℤ) : ℝ) - m (𝓗.perm k x)| ≤ w k) {Λ₀ : ℤ} {τ : Equiv.Perm X}
    (hτσ : ∀ k x, 𝓗.perm k (τ x) = τ (𝓗.perm k x))
    (hτc : ∀ k x, 𝓗.coeff k (τ x) = 𝓗.coeff k x)
    (hτd : ∀ x, Λ₀ ≤ m x → 𝓗.diag (τ x) + δ ≤ 𝓗.diag x)
    (hη : 4 * ∑ k, 𝓗.bound k * (2 * Real.cosh (s * w k) - 2) ≤ δ - ω) (M : ℕ)
    {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ∑' x, {x | Λ₀ + M ≤ m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      (2 * Real.exp (-(s * M)) * ‖ψ‖) ^ 2 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simpa using sq_nonneg (2 * Real.exp (-(s * M)) * ‖ψ‖)
  have hη0 : 0 ≤ ∑ k, 𝓗.bound k * (2 * Real.cosh (s * w k) - 2) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg ((norm_nonneg _).trans (𝓗.norm_coeff_le k x₀))
      (by linarith [Real.one_le_cosh (s * w k)])
  refine tsum_tail_le_of_weight hs m Λ₀ M hω hη0 hη (fun χ hχ ↦ ?_) hψ
  have hGC := abs_expWeight_le hs m Λ₀ M
  have hFsq := tsum_exp_ramp_mul_le hs m Λ₀ M χ
  set T := mulOp (expWeight s m Λ₀ M) _ hGC with hT
  have hTsq : ∀ χ : ℓ²(X, ℂ), ∑' x, ‖(expWeight s m Λ₀ M x : ℂ) * χ x‖ ^ 2 = ‖T χ‖ ^ 2 := fun χ ↦
    tsum_norm_sq (T χ)
  obtain ⟨φ, hφW, hφ, hφx⟩ := hW χ hχ
  refine ⟨φ, hφW, hφ, ?_⟩
  have hχ2 := lp.memℓp χ
  have hact : Memℓp (𝓗.act χ) 2 := by
    convert (lp.memℓp φ).add (hχ2.const_mul (E₀ : ℂ)) using 1
    funext x
    simp [hφx x]
  have hd := memℓp_diag_mul 𝓗 hχ2 hact
  have hGχ : Memℓp (fun x ↦ (expWeight s m Λ₀ M x : ℂ) * χ x) 2 := lp.memℓp (T χ)
  have hdG : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ((expWeight s m Λ₀ M x : ℂ) * χ x)) 2 := by
    convert memℓp_mul_comp hd (c := fun x ↦ (expWeight s m Λ₀ M x : ℂ))
      (fun x ↦ by simpa using hGC x) 1 using 2 with x
    simp only [Equiv.Perm.coe_one, id]
    ring
  have h1 := gap_mul_le_form 𝓗 hE (P := {x | Λ₀ ≤ m x}) hτσ hτc hτd hGχ hdG fun x hx ↦ by
    simp [expWeight_of_le m Λ₀ M (not_le.1 hx).le]
  have h2 := form_weight 𝓗 hχ2 (lp.memℓp φ) hφx hGC
  have h3 : (∑' x, conj ((expWeight s m Λ₀ M x : ℂ) * χ x) * (expWeight s m Λ₀ M x * φ x)).re ≤
      ‖T χ‖ * ‖T φ‖ := by
    have : ∑' x, conj ((expWeight s m Λ₀ M x : ℂ) * χ x) * (expWeight s m Λ₀ M x * φ x) =
        inner ℂ (T χ) (T φ) := by
      rw [lp.inner_eq_tsum]
      exact tsum_congr fun x ↦ mul_comm _ _
    rw [this]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 : -(∑ k, (∑' x,
      (((expWeight s m Λ₀ M x - expWeight s m Λ₀ M (𝓗.perm k x)) ^ 2 : ℝ) : ℂ) *
        (conj (χ x) * (𝓗.coeff k x * χ (𝓗.perm k x)))).re) ≤
      (∑ k, 𝓗.bound k * (2 * Real.cosh (s * w k) - 2)) * (‖T χ‖ + ‖χ‖) ^ 2 := by
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ (abs_commutator_le 𝓗 hχ2 (exp_ramp_le hs m Λ₀ M) k
      fun x ↦ abs_ramp_sub_ramp_le hs m Λ₀ M (hm k x)).trans ?_
    exact mul_le_mul_of_nonneg_left hFsq (mul_nonneg
      ((norm_nonneg _).trans (𝓗.norm_coeff_le k x₀)) (by linarith [Real.one_le_cosh (s * w k)]))
  rw [hTsq] at h1 h2
  linarith

/-! ### Windows spanned by eigenvectors -/

/-- For a vector of `ℓ²(X)` that `H` maps to `ℓ²(X)`, the form is `Re ⟨ψ, H ψ⟩`. -/
theorem form_eq_re_tsum {ψ : X → ℂ} (hψ : Memℓp ψ 2) (h : Memℓp (𝓗.act ψ) 2) :
    𝓗.form ψ = (∑' x, conj (ψ x) * 𝓗.act ψ x).re := by
  have := form_weight 𝓗 (E₀ := 0) hψ h (fun x ↦ by simp) (G := fun _ ↦ 1) (C := 1) (by simp)
  simpa using this

omit [Fintype K] in
/-- `H` is linear on functions. -/
theorem HopData.act_sum [Fintype K] {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ψ : ι → X → ℂ)
    (x : X) : 𝓗.act (fun x ↦ ∑ i ∈ s, c i * ψ i x) x = ∑ i ∈ s, c i * 𝓗.act (ψ i) x := by
  simp only [HopData.act, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := s), Finset.sum_comm (s := s)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype K] in
/-- The norm of a combination of orthonormal vectors. -/
theorem norm_sq_sum_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ψ : ι → E} (ho : Orthonormal ℂ ψ) (c : ι → ℂ) : ‖∑ i, c i • ψ i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, c i • ψ i)
  rw [ho.inner_sum] at h
  simp only [Complex.conj_mul'] at h
  exact Complex.ofReal_injective (by push_cast; exact h.symm)

/-- The coordinates of a combination of square-summable functions. -/
theorem sum_smul_apply {ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (a : ι → ℂ) (x : X) :
    (∑ i, a i • ψ i : ℓ²(X, ℂ)) x = ∑ i, a i * ψ i x := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  rfl

omit [Fintype K] in
/-- **The span of eigenvectors is a window**: for orthonormal eigenvectors of a linear operator `A`
in `ℓ²(X)` with eigenvalues in `[E₀, E₀ + ω]`. The eigenvector equation is the equation
`A ψ = E ψ` on functions, with no truncation. -/
theorem isWindow_span_of_linear {A : ℓ²(X, ℂ) → X → ℂ} {ι : Type*} [Finite ι] {ψ : ι → ℓ²(X, ℂ)}
    (hA : ∀ [Fintype ι] (c : ι → ℂ) (x : X), A (∑ i, c i • ψ i) x = ∑ i, c i * A (ψ i) x)
    (ho : Orthonormal ℂ ψ) {ε : ι → ℝ} (hε : ∀ i x, A (ψ i) x = ε i * ψ i x) {E₀ ω : ℝ}
    (h0 : ∀ i, E₀ ≤ ε i) (h1 : ∀ i, ε i ≤ E₀ + ω) (hω : 0 ≤ ω) :
    IsWindow A (Submodule.span ℂ (Set.range ψ)) E₀ ω := by
  cases nonempty_fintype ι
  intro χ hχ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hχ
  refine ⟨∑ i, (c i * ((ε i - E₀ : ℝ) : ℂ)) • ψ i, Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_, fun x ↦ ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, norm_sq_sum_smul ho, norm_sq_sum_smul ho, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [h0 i]) ?_ 2) (by positivity)
    linarith [h1 i]
  · rw [hA, sum_smul_apply, sum_smul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hε i x]
    push_cast
    ring

/-- **The span of eigenvectors is a window** of the Hamiltonian. -/
theorem isWindow_span {ι : Type*} [Finite ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ i x, 𝓗.act (ψ i) x = ε i * ψ i x) {E₀ ω : ℝ} (h0 : ∀ i, E₀ ≤ ε i)
    (h1 : ∀ i, ε i ≤ E₀ + ω) (hω : 0 ≤ ω) :
    𝓗.IsWindow (Submodule.span ℂ (Set.range ψ)) E₀ ω :=
  isWindow_span_of_linear (fun c x ↦ by
    rw [← 𝓗.act_sum]
    exact congrArg (fun f : X → ℂ ↦ 𝓗.act f x) (funext (sum_smul_apply ψ c))) ho hε h0 h1 hω

/-! ### Flux coordinates -/

/-- The rate `s = 2 arsinh(√(a/v) Λ₀ / 8)` at which the weight of a low-energy state falls with a
coordinate of electric energy `(a/2) m²` moved by terms of total bound `v`, beyond `Λ₀`. -/
def tailRate (a v : ℝ) (Λ₀ : ℕ) : ℝ :=
  2 * Real.arsinh (√(a / v) * Λ₀ / 8)

theorem tailRate_nonneg (a v : ℝ) (Λ₀ : ℕ) : 0 ≤ tailRate a v Λ₀ := by
  have : 0 ≤ Real.arsinh (√(a / v) * Λ₀ / 8) := Real.arsinh_nonneg_iff.2 (by positivity)
  rw [tailRate]
  positivity

theorem mul_cosh_tailRate {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (Λ₀ : ℕ) :
    v * (2 * Real.cosh (tailRate a v Λ₀) - 2) = a * Λ₀ ^ 2 / 16 := by
  rw [tailRate, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh,
    show 2 * ((√(a / v) * Λ₀ / 8) ^ 2 + 1 + (√(a / v) * Λ₀ / 8) ^ 2) - 2 =
      4 * (√(a / v) * Λ₀ / 8) ^ 2 by ring, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The two sides of a tail, for large positive and large negative values of a coordinate. -/
theorem tsum_abs_tail_le_of_sides {m : X → ℤ} {a v : ℝ} {Λ₀ : ℕ} {ψ : ℓ²(X, ℂ)}
    (h : ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      ∑' x, {x | (Λ₀ : ℤ) + Λ₀ ≤ σ * m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
        (2 * Real.exp (-(tailRate a v Λ₀ * Λ₀)) * ‖ψ‖) ^ 2) :
    ∑' x, {x | 2 * (Λ₀ : ℤ) ≤ |m x|}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      8 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2 := by
  have h1 := h 1 (.inl rfl)
  have h2 := h (-1) (.inr rfl)
  have hs := summable_norm_sq ψ
  calc ∑' x, {x | 2 * (Λ₀ : ℤ) ≤ |m x|}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x
      ≤ ∑' x, ({x | (Λ₀ : ℤ) + Λ₀ ≤ 1 * m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x +
          {x | (Λ₀ : ℤ) + Λ₀ ≤ -1 * m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x) := by
        refine Summable.tsum_le_tsum (fun x ↦ ?_) (hs.indicator _)
          ((hs.indicator _).add (hs.indicator _))
        have h0 : 0 ≤ ‖ψ x‖ ^ 2 := by positivity
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, le_abs, one_mul, neg_mul]
        split_ifs <;> first | linarith | omega
    _ ≤ _ := by
        rw [(hs.indicator _).tsum_add (hs.indicator _)]
        refine (add_le_add h1 h2).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, tailRate]
        push_cast
        rw [show (2 : ℝ) * -(2 * Real.arsinh (√(a / v) * Λ₀ / 8) * Λ₀) =
          -(4 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8)) by ring]
        ring

/-- **A flux coordinate** of a hopping Hamiltonian: an integer `m` that enters the diagonal term as
`(a/2) m²`, that can be translated without changing anything else in the Hamiltonian, that every
hopping term changes by at most one, and such that the terms changing it have total bound at most
`v`. For the flux of one link of an abelian lattice gauge theory `a = g²` and `v` is
`n / (2g²)` for `n` plaquettes at the link, plus the hopping amplitude. -/
structure IsFluxCoordinate (m : X → ℤ) (a v : ℝ) : Prop where
  /-- The coordinate can be translated by any `j`, at the cost `(a/2) ((m + j)² - m²)`. -/
  exists_shift : ∀ j : ℤ, ∃ τ : Equiv.Perm X, (∀ k x, 𝓗.perm k (τ x) = τ (𝓗.perm k x)) ∧
    (∀ k x, 𝓗.coeff k (τ x) = 𝓗.coeff k x) ∧
    ∀ x, 𝓗.diag (τ x) = 𝓗.diag x + a / 2 * (((m x : ℝ) + j) ^ 2 - (m x : ℝ) ^ 2)
  /-- A hopping term changes the coordinate by at most one. -/
  abs_sub_le : ∀ k x, |m x - m (𝓗.perm k x)| ≤ 1
  /-- The terms that change the coordinate have total bound at most `v`. -/
  exists_sum_le : ∃ S : Finset K, (∀ k, k ∉ S → ∀ x, m (𝓗.perm k x) = m x) ∧
    ∑ k ∈ S, 𝓗.bound k ≤ v

variable {𝓗} in
/-- One side of the tail of a flux coordinate: `σ = 1` for large positive and `σ = -1` for large
negative values. -/
private theorem IsFluxCoordinate.tsum_tail_side {m : X → ℤ} {a v : ℝ}
    (h : IsFluxCoordinate 𝓗 m a v) (ha : 0 < a) (hv : 0 < v) {E₀ ω : ℝ} (hE : 𝓗.IsLowerBound E₀)
    {W : Submodule ℂ ℓ²(X, ℂ)} (hW : 𝓗.IsWindow W E₀ ω) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀)
    (hω : ω ≤ a * Λ₀ ^ 2 / 4) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ∑' x, {x | (Λ₀ : ℤ) + Λ₀ ≤ σ * m x}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      (2 * Real.exp (-(tailRate a v Λ₀ * Λ₀)) * ‖ψ‖) ^ 2 := by
  classical
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hΛr : (0 : ℝ) < Λ₀ := by exact_mod_cast hΛ₀
  obtain ⟨τ, hτσ, hτc, hτd⟩ := h.exists_shift (-σ * Λ₀)
  obtain ⟨S, hS, hSv⟩ := h.exists_sum_le
  have hrate := mul_cosh_tailRate ha hv Λ₀
  refine tsum_tail_le 𝓗 (δ := a / 2 * Λ₀ ^ 2) (Λ₀ := (Λ₀ : ℤ)) (s := tailRate a v Λ₀)
    (m := fun x ↦ σ * m x) (w := fun k ↦ if k ∈ S then 1 else 0) (τ := τ) hE hW ?_ ?_ ?_ hτσ hτc
    ?_ ?_ Λ₀ hψ
  · nlinarith [mul_pos ha (pow_pos hΛr 2)]
  · exact tailRate_nonneg a v Λ₀
  · intro k x
    split_ifs with hk
    · have h1 := h.abs_sub_le k x
      have h2 : |σ * m x - σ * m (𝓗.perm k x)| ≤ 1 := by rwa [← mul_sub, abs_mul, hσa, one_mul]
      exact_mod_cast h2
    · simp [hS k hk x]
  · intro x hx
    have hx' : (Λ₀ : ℝ) ≤ σ * m x := by exact_mod_cast hx
    have h1 : ((m x : ℝ) + ((-σ * Λ₀ : ℤ) : ℝ)) ^ 2 - (m x : ℝ) ^ 2 ≤ -(Λ₀ : ℝ) ^ 2 := by
      push_cast
      have : ((m x : ℝ) + -σ * Λ₀) ^ 2 - (m x : ℝ) ^ 2 = -(2 * (σ * m x) * Λ₀) + Λ₀ ^ 2 := by
        linear_combination (Λ₀ : ℝ) ^ 2 * hσ2
      rw [this]
      nlinarith
    rw [hτd]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a / 2)]
  · -- only the terms that change the coordinate contribute
    have hsum : ∑ k, 𝓗.bound k *
        (2 * Real.cosh (tailRate a v Λ₀ * if k ∈ S then 1 else 0) - 2) =
        (∑ k ∈ S, 𝓗.bound k) * (2 * Real.cosh (tailRate a v Λ₀) - 2) := by
      rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left hk, mul_one]
      · intro k _ hk
        simp [hk]
    rw [hsum]
    have := mul_le_mul_of_nonneg_right hSv
      (by linarith [Real.one_le_cosh (tailRate a v Λ₀)] : 0 ≤ 2 * Real.cosh (tailRate a v Λ₀) - 2)
    linarith

variable {𝓗} in
/-- **Exponential tails of a flux coordinate in a low-energy window.** For a window of width
`ω ≤ a Λ₀² / 4` above a lower bound of the energy and every `ψ` in it,
`Σ_{|m| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(√(a/v) Λ₀ / 8)) ‖ψ‖²`. -/
theorem IsFluxCoordinate.tsum_tail_le {m : X → ℤ} {a v : ℝ} (h : IsFluxCoordinate 𝓗 m a v)
    (ha : 0 < a) (hv : 0 < v) {E₀ ω : ℝ} (hE : 𝓗.IsLowerBound E₀) {W : Submodule ℂ ℓ²(X, ℂ)}
    (hW : 𝓗.IsWindow W E₀ ω) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω : ω ≤ a * Λ₀ ^ 2 / 4)
    {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ∑' x, {x | 2 * (Λ₀ : ℤ) ≤ |m x|}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      8 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2 :=
  tsum_abs_tail_le_of_sides fun _ hσ ↦ h.tsum_tail_side ha hv hE hW hΛ₀ hω hσ hψ

end FluxTail

end LGT
