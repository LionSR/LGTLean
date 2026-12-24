/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowComparison
import LGTLean.Net.Leakage.DigitalLocalObservable
import LGTLean.Net.Leakage.WindowNet
import LGTLean.Net.ProductFormula.Unbounded

/-!
# The violation of a conservation law as a term of the total error

A quantum simulator evolves with a Hamiltonian `H` that differs from the one to be simulated by
terms that violate a local conservation law, and by terms that are added to protect it. The
evolution `U` of `H` is approximated with a cutoff of the heights and a product formula `𝒮`
(`LGTLean.Net.Leakage.DigitalLocalObservable`). This file adds the error of `U` itself, a third
term, to the errors of truncation and product formula. It enters as a hypothesis with its bound `η`;
every result on the protection of the conservation law can be inserted.

* *Observables* (`ManyBody.IsGeneratedBy.norm_sub_inner_formula_pow_le`): if the expectation value
  of the local observable `O` in the state `U(t) x` differs from a number `z`, such as the
  expectation value in the theory to be simulated, by at most `η ‖O‖ ‖x‖²`, then that in the state
  `𝒮(t/N)^N x` differs from `z` by at most `(η + ε) ‖O‖ ‖x‖²`, where `ε` is the error of truncation
  and product formula for `O`. For bounded Hamiltonians `H`, `H₀` in a C*-algebra of operators,
  `‖τ^H_t(O) - τ^{H₀}_t(O)‖ ≤ η ‖O‖` is such a hypothesis
  (`ManyBody.norm_inner_sub_inner_le_norm_flow_sub_flow`).
* *Violation* (`ManyBody.IsGeneratedBy.norm_sub_starProjection_formula_pow_sq_le`): let `q` be a
  function of the configuration, such as the value of the Gauss law at one vertex, that only the
  terms in a set `t₀` change. If the part of `U(t) x` with `q ≠ n` has norm at most `η ‖x‖`, then
  that of `𝒮(t/N)^N x` has norm at most `(η² + ε)^{1/2} ‖x‖`.
* *Violation from that with the cutoff*: if `η` bounds the part with `q ≠ n` of the evolution with
  the cutoff, it follows with the error of the product formula alone, and no condition on the
  cutoff, for `𝒮(t/N)^N x` (`ManyBody.ChargeTerms.norm_sub_starProjection_formula_pow_sq_le`), and
  with the truncation error alone for `U(t) x`
  (`ManyBody.IsGeneratedBy.norm_sub_starProjection_sq_le_of_le`).

In all cases `ε` does not depend on the volume. The protecting terms are among the diagonal terms
`D_i`; their size does not enter the error, but the changes `d_i` do, and with them the number of
steps `N`.

These statements mention no gauge theory and belong in QICLean.

*Sources.* The truncation error and the error of product formulas are those of arXiv:2110.06942 and
arXiv:1912.08854; the third term is, for example, the one of arXiv:2007.00668, lines 197–281. The
three are not combined in these sources.
-/

open LGT ProductFormula LGT.PeriodicAverage ManyBody.UnitaryFlow NormedSpace
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Evolutions of bounded Hamiltonians -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The expectation value of an observable and the Heisenberg picture**: the expectation values
of `O` after the evolutions of two bounded self-adjoint operators differ by at most the norm of the
difference of the evolved observables. -/
theorem norm_inner_sub_inner_le_norm_flow_sub_flow {H H₀ : E →L[ℂ] E}
    (hH : (H : E →ₗ[ℂ] E).IsSymmetric) (hH₀ : (H₀ : E →ₗ[ℂ] E).IsSymmetric) (O : E →L[ℂ] E)
    (t : ℝ) (x : E) :
    ‖⟪boundedFlow H₀ hH₀ t x, O (boundedFlow H₀ hH₀ t x)⟫_ℂ -
        ⟪boundedFlow H hH t x, O (boundedFlow H hH t x)⟫_ℂ‖ ≤
      ‖flow H₀ t O - flow H t O‖ * ‖x‖ ^ 2 := by
  have key : ∀ {G : E →L[ℂ] E} (hG : (G : E →ₗ[ℂ] E).IsSymmetric),
      ⟪boundedFlow G hG t x, O (boundedFlow G hG t x)⟫_ℂ = ⟪x, flow G t O x⟫_ℂ := fun {G} hG ↦ by
    have h1 : exp (t • (Complex.I • G)) = star (exp ((-t) • (Complex.I • G))) := by
      have h2 : IsSelfAdjoint G := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 hG
      rw [star_exp, star_smul, star_smul, h2.star_eq]
      simp
    rw [boundedFlow_apply, flow, h1, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    simp only [smul_neg, neg_smul]
  rw [key hH₀, key hH, ← inner_sub_right, ← sub_apply]
  calc _ ≤ ‖x‖ * ‖(flow H₀ t O - flow H t O) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖flow H₀ t O - flow H t O‖ * ‖x‖) := by
      gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

end Flow

variable {κ M τ I ι K : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ} {rel : τ → τ → Prop}

/-! ### The violation of a conservation law as an observable -/

/-- The projection onto the configurations with `q ≠ n₀` is an observable away from the terms that
do not change `q`. -/
private theorem ChargeTerms.exists_violation (h : ChargeTerms b D T c ω r f s rel) {t₀ : Set τ}
    {Q : Type*} {q : κ → Q} {n₀ : Q}
    (hq : ∀ a ∉ t₀, ∀ j j', b.repr (T a (b j)) j' ≠ 0 → q j' = q j) :
    ∃ O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), (∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a) ∧ ‖O‖ ≤ 1 ∧
      ∀ y, ⟪y, O y⟫_ℂ =
        ((‖y - (cutoffSpace fun j ↦ q j = n₀).starProjection y‖ ^ 2 : ℝ) : ℂ) := by
  classical
  set w : κ → ℝ := fun j ↦ if q j = n₀ then 0 else 1 with hw
  set A : Module.End ℂ M := b.constr ℂ fun k ↦ (w k : ℂ) • b k with hA
  have hAd : ∀ k, A (b k) = (w k : ℂ) • b k := fun k ↦ b.constr_basis ℂ _ k
  have hAb : IsL2Bounded b A 1 := isL2Bounded_of_diagonal hAd zero_le_one fun j ↦ by
    simp only [hw]; split_ifs <;> simp
  have hAm := isMultiplication_extendL2 hAd hAb
  refine ⟨extendL2 b A, fun a ha ↦ h.isAwayFrom_of_diagonal hAd hAb fun k j hj ↦ by
    simp only [hw, hq a ha k j hj], norm_extendL2_le zero_le_one hAb, fun y ↦ ?_⟩
  rw [hAm.inner_eq_tsum, ← (hasSum_norm_sq _).tsum_eq]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, starProjection_cutoffSpace_apply]
  simp only [hw]
  split_ifs <;> simp

private theorem sq_le_of_norm_inner_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {O : E →L[ℂ] E} {v : E → ℝ} (hO : ∀ y, ⟪y, O y⟫_ℂ = ((v y ^ 2 : ℝ) : ℂ))
    {y y' : E} {η B C : ℝ} (hv : v y ≤ η * C) (hv0 : 0 ≤ v y)
    (h : ‖⟪y, O y⟫_ℂ - ⟪y', O y'⟫_ℂ‖ ≤ B * C ^ 2) : v y' ^ 2 ≤ (η ^ 2 + B) * C ^ 2 := by
  rw [hO, hO, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 := (abs_le.1 h).1
  have h2 := pow_le_pow_left₀ hv0 hv 2
  nlinarith

/-! ### The total error with three terms -/

section Total

variable [Fintype τ] [Fintype I] [Finite ι] [DecidableEq τ] [DecidableRel rel] [Fintype K]
  [DecidableEq K] {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
  (h : ChargeTerms b D T c ω r f s rel) {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
  {n : ℕ} (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) {g : ℝ}
  (hg0 : 0 ≤ g) (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) {ℓ : τ → ℕ}
  (hℓ : ∀ a a', rel a a' → ℓ a' ≤ ℓ a + 1) {t₀ : Set τ} [DecidablePred (· ∈ t₀)]
  (hℓ₀ : ∀ a ∈ t₀, ℓ a = 0) {k m : ℕ} {d : I → ℝ} (hd0 : ∀ i, 0 ≤ d i)
  (hd : ∀ i, ∀ a ∈ r i, ∀ j j', (∀ l, f l j ≤ k + m) → (∀ l, f l j' ≤ k + m) →
    b.repr (T a (b j')) j ≠ 0 → |ω i j - ω i j'| ≤ d i) {δ : ℝ}
  (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ) (grpD : I → K) (grp : τ → K)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m] {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D i +
    ∑ a with grp a = κ, ChargeTerms.truncatedTerm b T f s (k + m) a))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) {R : ℕ} {t : ℝ} {N : ℕ}
  (hN : 0 < N) (hN' : 8 * g * γ * |t| ≤ N)
include hU h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hd0 hd hδ hW hγ hl hp hS hx hN hN'

section Observable

variable {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a) {z : ℂ}
  {η : ℝ} (hz : ‖z - ⟪U t x, O (U t x)⟫_ℂ‖ ≤ η * ‖O‖ * ‖x‖ ^ 2)
include hO hz

/-- **The total error with three terms, for a local observable.** In the situation of
`ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le`, let the expectation value of `O` in
the state `U(t) x` differ from a number `z`, such as the expectation value in another theory, by at
most `η ‖O‖ ‖x‖²`. That in the state `𝒮(t/N)^N x` differs from `z` by at most
`(η + 4 (√n ∑_{ℓ_a < R} c_a |t| (χ|t|)^m/(m+1)! + ∑_{a ∈ t₀} c_a |t| e^{2(1+μ)g|t|}/μ^R) +
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a) ‖O‖ ‖x‖²`: the error of `U`, of the
cutoff and of the product formula. -/
theorem IsGeneratedBy.norm_sub_inner_formula_pow_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ‖z - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤
      (η + (4 * (√n * (∑ a with ℓ a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
            (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * ((1 + μ) * g) * |t|) / μ ^ R))) +
          2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
            Real.exp (8 * g * γ * |t|) * ∑ a with a ∈ t₀, c a)) *
        ‖O‖ * ‖x‖ ^ 2 := by
  have h1 := hU.norm_inner_sub_inner_formula_pow_le (R := R) h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hd0 hd
    hδ grpD grp hW hγ hl hp hS hx hN hN' hO hμ
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hz h1).trans_eq ?_)
  ring

/-- **The cost of a simulation whose error has three terms.** For the radius, the cutoff and the
number of steps of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_of_le`, the error of
`ManyBody.IsGeneratedBy.norm_sub_inner_formula_pow_le` is at most `(η + ε) ‖O‖ ‖x‖²`. -/
theorem IsGeneratedBy.norm_sub_inner_formula_pow_le_of_le {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * g * |t| +
      Real.log (16 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * (∑ a with ℓ a < R, c a) * |t| / ε) ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (g + δ) * γ) ^ p * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a) * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖z - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤ (η + ε) * ‖O‖ * ‖x‖ ^ 2 := by
  have h1 := hU.norm_inner_sub_inner_formula_pow_le_of_le (R := R) h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀
    hd0 hd hδ grpD grp hW hγ hl hp hS hx hN hN' hO hε hR hm hm' hNε
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hz h1).trans_eq ?_)
  ring

end Observable

section Charge

variable {Q : Type*} {q : κ → Q} {n₀ : Q}
  (hq : ∀ a ∉ t₀, ∀ j j', b.repr (T a (b j)) j' ≠ 0 → q j' = q j) {η : ℝ}
  (hη : ‖U t x - (cutoffSpace fun j ↦ q j = n₀).starProjection (U t x)‖ ≤ η * ‖x‖)
include hq hη

/-- **The violation of a local conservation law in a digital simulation, independent of the
volume.** In the situation of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le`, let `q`
be a function of the configuration that the terms outside `t₀` do not change, such as the value of
the Gauss law at one vertex, and let the part of the state `U(t) x` with `q ≠ n₀` have norm at most
`η ‖x‖`. The part of `𝒮(t/N)^N x` with `q ≠ n₀` satisfies
`‖(1 - P) 𝒮(t/N)^N x‖² ≤ (η² +
  4 (√n ∑_{ℓ_a < R} c_a |t| (χ|t|)^m/(m+1)! + ∑_{a ∈ t₀} c_a |t| e^{2(1+μ)g|t|}/μ^R) +
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a) ‖x‖²`. -/
theorem IsGeneratedBy.norm_sub_starProjection_formula_pow_sq_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q j = n₀).starProjection
        ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤
      (η ^ 2 + (4 * (√n * (∑ a with ℓ a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
            (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * ((1 + μ) * g) * |t|) / μ ^ R))) +
          2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
            Real.exp (8 * g * γ * |t|) * ∑ a with a ∈ t₀, c a)) *
        ‖x‖ ^ 2 := by
  obtain ⟨O, hO, hO1, hOP⟩ := h.exists_violation (t₀ := t₀) (n₀ := n₀) hq
  have h1 := hU.norm_inner_sub_inner_formula_pow_le (R := R) h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hd0 hd
    hδ grpD grp hW hγ hl hp hS hx hN hN' hO hμ
  refine sq_le_of_norm_inner_sub_le hOP hη (norm_nonneg _) (h1.trans ?_)
  have h2 := h.formula_constant_nonneg (d := d) hd0 hg hδ hγ p t N t₀
  have h3 : 0 ≤ ∑ a with ℓ a < R, c a := Finset.sum_nonneg fun a _ ↦ h.nonneg a
  have h4 : 0 ≤ ∑ a with a ∈ t₀, c a := Finset.sum_nonneg fun a _ ↦ h.nonneg a
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hO1) (sq_nonneg _)

/-- **The cost of a digital simulation with a local conservation law.** For the radius, the cutoff
and the number of steps of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_of_le`, the
part of `𝒮(t/N)^N x` with `q ≠ n₀` has norm at most `(η² + ε)^{1/2} ‖x‖`. -/
theorem IsGeneratedBy.norm_sub_starProjection_formula_pow_sq_le_of_le {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * g * |t| +
      Real.log (16 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * (∑ a with ℓ a < R, c a) * |t| / ε) ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (g + δ) * γ) ^ p * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a) * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q j = n₀).starProjection
        ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤ (η ^ 2 + ε) * ‖x‖ ^ 2 := by
  obtain ⟨O, hO, hO1, hOP⟩ := h.exists_violation (t₀ := t₀) (n₀ := n₀) hq
  have h1 := hU.norm_inner_sub_inner_formula_pow_le_of_le (R := R) h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀
    hd0 hd hδ grpD grp hW hγ hl hp hS hx hN hN' hO hε hR hm hm' hNε
  refine sq_le_of_norm_inner_sub_le hOP hη (norm_nonneg _) (h1.trans ?_)
  gcongr
  exact mul_le_of_le_one_right hε.le hO1

end Charge

end Total

/-! ### The violation in terms of that of the theory with the cutoff -/

section Cutoff

variable [Fintype τ] [Fintype I] [DecidableRel rel]
  (h : ChargeTerms b D T c ω r f s rel) (hrel : ∀ a a', rel a a' → rel a' a) {g : ℝ}
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) {t₀ : Set τ} [DecidablePred (· ∈ t₀)]
  {Q : Type*} {q : κ → Q} {n₀ : Q}
  (hq : ∀ a ∉ t₀, ∀ j j', b.repr (T a (b j)) j' ≠ 0 → q j' = q j)
  {U' : UnitaryFlow ℓ²(κ, ℂ)} {x : ℓ²(κ, ℂ)} {t η : ℝ}
  (hη : ‖U' t x - (cutoffSpace fun j ↦ q j = n₀).starProjection (U' t x)‖ ≤ η * ‖x‖)
include h hrel hg hq hη

/-- **The violation of a local conservation law by a product formula, independent of the volume.**
In the situation of `ManyBody.ChargeTerms.norm_inner_sub_inner_formula_pow_le` let `q` be a function
of the configuration that the terms outside `t₀` do not change, and let `U'` be the evolution with
heights cut off at `L`. If the part of `U'(t) x` with `q ≠ n₀` has norm at most `η ‖x‖`, that of
`𝒮(t/N)^N x` satisfies
`‖(1 - P) 𝒮(t/N)^N x‖² ≤
  (η² + 2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a) ‖x‖²`.
There is no condition on the cutoff. -/
theorem ChargeTerms.norm_sub_starProjection_formula_pow_sq_le [DecidableEq τ] [Fintype K]
    [DecidableEq K] {L : ℕ}
    {d : I → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hd : ∀ i, ∀ a ∈ r i, ∀ j k, (∀ l, f l j ≤ L) → (∀ l, f l k ≤ L) →
      b.repr (T a (b k)) j ≠ 0 → |ω i j - ω i k| ≤ d i) {δ : ℝ}
    (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ) (grpD : I → K) (grp : τ → K)
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    (hW : ∀ k, IsGeneratedBy b (W k) (∑ i with grpD i = k, D i +
      ∑ a with grp a = k, ChargeTerms.truncatedTerm b T f s L a))
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s L a))
    {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
    {N : ℕ} (hN : 0 < N) (hN' : 8 * g * γ * |t| ≤ N)
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) :
    ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q j = n₀).starProjection
        ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤
      (η ^ 2 + 2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * g * γ * |t|) * ∑ a with a ∈ t₀, c a) * ‖x‖ ^ 2 := by
  obtain ⟨O, hO, hO1, hOP⟩ := h.exists_violation (t₀ := t₀) (n₀ := n₀) hq
  have h1 := h.norm_inner_sub_inner_formula_pow_le hd0 hd hrel hg hδ grpD grp hW hU' hγ hl hp hS hO
    hN hN' hx
  refine sq_le_of_norm_inner_sub_le hOP hη (norm_nonneg _) (h1.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (h.formula_constant_nonneg (d := d) hd0 hg hδ hγ p t N t₀) hO1) (sq_nonneg _)

/-- **The violation of a local conservation law without a cutoff, independent of the volume.** Let
`U` be generated by `H = ∑_i D_i + ∑_a T_a` and `U'` by the Hamiltonian with terms truncated at the
heights `k + m`, as in `ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le_of_le`, and let
`q` be a function of the configuration that the terms outside `t₀` do not change. If the part of
`U'(t) x` with `q ≠ n₀` has norm at most `η ‖x‖`, that of `U(t) x` has norm at most
`(η² + ε)^{1/2} ‖x‖` for the radius `R` and the cutoff of the theorem cited, which do not depend on
the volume. -/
theorem IsGeneratedBy.norm_sub_starProjection_sq_le_of_le [Finite ι] {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) {k m : ℕ}
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ) {n : ℕ}
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hg0 : 0 ≤ g) {ℓ : τ → ℕ}
    (hℓ : ∀ a a', rel a a' → ℓ a' ≤ ℓ a + 1) (hℓ₀ : ∀ a ∈ t₀, ℓ a = 0)
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) {R : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * g * |t| +
      Real.log (8 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (8 * √n * (∑ a with ℓ a < R, c a) * |t| / ε) ≤ m) :
    ‖U t x - (cutoffSpace fun j ↦ q j = n₀).starProjection (U t x)‖ ^ 2 ≤
      (η ^ 2 + ε) * ‖x‖ ^ 2 := by
  obtain ⟨O, hO, hO1, hOP⟩ := h.exists_violation (t₀ := t₀) (n₀ := n₀) hq
  have h1 := hU.norm_inner_sub_inner_truncation_le_of_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hℓ
    hℓ₀ hO hx hε hR hm hm'
  rw [norm_sub_rev] at h1
  refine sq_le_of_norm_inner_sub_le hOP hη (norm_nonneg _) (h1.trans ?_)
  gcongr
  exact mul_le_of_le_one_right hε.le hO1

end Cutoff

end ManyBody
