/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutoffSpectrum
import Mathlib.LinearAlgebra.Lagrange
import QICLean.Spectral.Eigenvalue.PositiveRayleighEigenvalue

/-!
# Decay of the eigenvectors in the cutoff

Let `H = D + ∑_a T_a` be as in `LGTLean/Net/CutoffSpectrum.lean`, with `v = ∑_a ‖T_a‖`, and let `f`
be a function of the basis vectors with values in the natural numbers that every term raises by at
most one, only the terms in a set `s` raising it at all (`ManyBody.IsHeight`), such as the electric
flux of a link or the largest flux of all links. Put `χ = ∑_{a ∈ s} ‖T_a‖`, and let `Λ n` be a
lower bound of `D` on the basis vectors with `f > n`. If `v + χ + μ < Λ j` for `j ≥ m`, let

  `θ_n = ∏_{j = m}^{n} χ / (Λ j - v - μ)`.

* An eigenvector `Ψ` with eigenvalue `μ` has a part on `f > n` of norm at most `θ_n ‖Ψ‖`
  (`ManyBody.IsDiagonalAddTerms.norm_sub_starProjection_le_of_eigenvector`). There is no condition
  on the multiplicity of `μ` or on its distance from the rest of the spectrum.
* The `k`-th eigenvalue `μ_k(n)` of the operator truncated to `f ≤ n` satisfies
  `μ_k ≤ μ_k(n) ≤ μ_k + χ² θ_{n-1}² / (Λ n - v - μ_k)`, with `μ = μ_k` in `θ`
  (`ManyBody.IsDiagonalAddTerms.minMaxValueOn_cutoff_le_prod`).
* If `Λ n → ∞`, the error tends to zero faster than every exponential
  (`ManyBody.IsDiagonalAddTerms.tendsto_pow_mul_minMaxValueOn_sub`). For `Λ n ≥ a (n + 1)²`, as for
  the electric energy, `θ_n` decays like `(χ / a)^n / (n!)²`.

*Proof.* Let `Q_n` be the projection onto `f > n`. As `H Ψ = μ Ψ`,
`μ ‖Q_n Ψ‖² = Re ⟨Q_n Ψ, H Ψ⟩ ≥ (Λ n - v) ‖Q_n Ψ‖² - χ ‖Q_n Ψ‖ ‖Q_{n-1} Ψ‖`,
because only the part of `Ψ` on `f = n` is coupled to `f > n`. This gives the recursion for the
tails. For the eigenvalues, the same recursion holds uniformly on the span of the lowest `k + 1`
eigenvectors of the operator truncated to a large finite cutoff
(`ManyBody.IsDiagonalAddTerms.norm_sub_cutoffEnd_le_prod`), and the bound on the tails improves the
coupling in `ManyBody.IsDiagonalAddTerms.mem_minMaxBoundsOn_cutoff_of_coupling`.

The theorems of `LGTLean/Net/Leakage/Eigenstate.lean` are different: they treat an unbounded
coupling `c n` between the values `n` and `n + 1` of the height, with a gap `δ` around the
eigenvalue and a tail with factors `(1 + a δ / c n)⁻¹`, and use no growth of the diagonal.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

/-! ### A positive operator on an invariant subspace -/

section Positive

variable {F 𝓗 𝓖 : Type*} [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℂ 𝓗] [NormedAddCommGroup 𝓖] [NormedSpace ℂ 𝓖] {J : F →ₗ[ℂ] 𝓗}
  {B : Module.End ℂ F} {C : ℝ}

/-- A symmetric operator whose quadratic form lies between `0` and `C` has norm at most `C`. -/
theorem norm_apply_le_of_form_le (hB : ∀ x y, ⟪J (B x), J y⟫_ℂ = ⟪J x, J (B y)⟫_ℂ)
    (h0 : ∀ x, 0 ≤ (⟪J x, J (B x)⟫_ℂ).re) (hC : ∀ x, (⟪J x, J (B x)⟫_ℂ).re ≤ C * ‖J x‖ ^ 2)
    (hC0 : 0 ≤ C) (x : F) : ‖J (B x)‖ ≤ C * ‖J x‖ := by
  -- `C ⟨x, B x⟩ - ‖B x‖²` is a sum of two values of nonnegative forms, up to the factor `C`
  have h1 := h0 ((C : ℂ) • x - B x)
  have h2 := hC (B x)
  have h3 : ⟪J ((C : ℂ) • x - B x), J (B ((C : ℂ) • x - B x))⟫_ℂ =
      (C : ℂ) ^ 2 * ⟪J x, J (B x)⟫_ℂ - 2 * C * ⟪J (B x), J (B x)⟫_ℂ +
        ⟪J (B x), J (B (B x))⟫_ℂ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← hB x (B x)]
    ring
  have h4 : (⟪J (B x), J (B x)⟫_ℂ).re = ‖J (B x)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h5 : ((C : ℂ) ^ 2 * ⟪J x, J (B x)⟫_ℂ).re = C ^ 2 * (⟪J x, J (B x)⟫_ℂ).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have h6 : (2 * (C : ℂ) * ⟪J (B x), J (B x)⟫_ℂ).re = 2 * C * ‖J (B x)‖ ^ 2 := by
    rw [← h4, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [h3, Complex.add_re, Complex.sub_re, h5, h6] at h1
  have h7 := hC x
  rcases hC0.eq_or_lt with rfl | hC1
  · have h8 : ‖J (B x)‖ ^ 2 ≤ 0 := by
      -- for `C = 0` the form vanishes, and with it all matrix elements
      have h9 : ∀ t : ℝ, 0 ≤ (⟪J (x - (t : ℂ) • B x), J (B (x - (t : ℂ) • B x))⟫_ℂ).re := fun t ↦
        h0 _
      have h10 : ∀ t : ℝ, (⟪J (x - (t : ℂ) • B x), J (B (x - (t : ℂ) • B x))⟫_ℂ).re =
          (⟪J x, J (B x)⟫_ℂ).re - 2 * t * ‖J (B x)‖ ^ 2 +
            t ^ 2 * (⟪J (B x), J (B (B x))⟫_ℂ).re := fun t ↦ by
        have h11 : ⟪J (x - (t : ℂ) • B x), J (B (x - (t : ℂ) • B x))⟫_ℂ =
            ⟪J x, J (B x)⟫_ℂ - ((2 * t : ℝ) : ℂ) * ⟪J (B x), J (B x)⟫_ℂ +
              ((t ^ 2 : ℝ) : ℂ) * ⟪J (B x), J (B (B x))⟫_ℂ := by
          simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal, ← hB x (B x)]
          push_cast; ring
        rw [h11, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h4]
      have h12 := h9 1
      rw [h10] at h12
      linarith
    have h9 : ‖J (B x)‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h8 (sq_nonneg _))
    rw [h9, zero_mul]
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h8 : C * ‖J (B x)‖ ^ 2 ≤ C ^ 2 * (⟪J x, J (B x)⟫_ℂ).re := by linarith
    have h9 : ‖J (B x)‖ ^ 2 ≤ C * (⟪J x, J (B x)⟫_ℂ).re := by nlinarith
    nlinarith

/-- **A tail bound uniform on an invariant subspace.** Let `0 ≤ B ≤ C` be a symmetric operator and
`Q` a contraction with `λ ‖Q x‖ ≤ ‖Q (B x)‖ + d ‖x‖` for all `x`, and let `C < λ`. Then
`(λ - C) ‖Q x‖ ≤ d ‖x‖`. For an eigenvector `x` of `B` this is immediate; the point is that `x` is
an arbitrary vector of the space on which `B` acts. -/
theorem norm_le_of_invariant (hB : ∀ x y, ⟪J (B x), J y⟫_ℂ = ⟪J x, J (B y)⟫_ℂ)
    (h0 : ∀ x, 0 ≤ (⟪J x, J (B x)⟫_ℂ).re) (hC : ∀ x, (⟪J x, J (B x)⟫_ℂ).re ≤ C * ‖J x‖ ^ 2)
    (hC0 : 0 ≤ C) {Q : F →ₗ[ℂ] 𝓖} (hQ : ∀ x, ‖Q x‖ ≤ ‖J x‖) {l d : ℝ} (hl : C < l)
    (h : ∀ x, l * ‖Q x‖ ≤ ‖Q (B x)‖ + d * ‖J x‖) (x : F) : (l - C) * ‖Q x‖ ≤ d * ‖J x‖ := by
  have hl0 : 0 < l := hC0.trans_lt hl
  let K : Set ℝ := {t | 0 ≤ t ∧ ∀ x, ‖Q x‖ ≤ t * ‖J x‖}
  have hK : K.Nonempty := ⟨1, zero_le_one, fun x ↦ by rw [one_mul]; exact hQ x⟩
  have hKb : BddBelow K := ⟨0, fun t ht ↦ ht.1⟩
  have hKc : IsClosed K := by
    have : K = Set.Ici 0 ∩ ⋂ x, {t | ‖Q x‖ ≤ t * ‖J x‖} := by ext t; simp [K]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun x ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have ht := hKc.csInf_mem hK hKb
  set t := sInf K with htdef
  have h1 : ∀ x, ‖Q x‖ ≤ (t * C + d) / l * ‖J x‖ := fun x ↦ by
    have h2 := (h x).trans (add_le_add_left ((ht.2 (B x)).trans (mul_le_mul_of_nonneg_left
      (norm_apply_le_of_form_le hB h0 hC hC0 x) ht.1)) _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hl0]
    linarith
  by_cases hneg : 0 ≤ (t * C + d) / l
  · have h2 : t ≤ (t * C + d) / l := csInf_le hKb ⟨hneg, h1⟩
    rw [le_div_iff₀ hl0] at h2
    have h3 := mul_le_mul_of_nonneg_left (ht.2 x) (sub_nonneg.2 hl.le)
    nlinarith [norm_nonneg (J x)]
  · -- then every vector vanishes in the norm
    have h2 := (norm_nonneg _).trans (h1 x)
    have h3 : ‖J x‖ = 0 := by
      by_contra h4
      have h5 : 0 < ‖J x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h4)
      nlinarith [not_le.1 hneg]
    have h4 : ‖Q x‖ = 0 := le_antisymm ((hQ x).trans h3.le) (norm_nonneg _)
    rw [h3, h4, mul_zero, mul_zero]

end Positive

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {L : Submodule ℂ M} {k : ℕ}

/-- **The span of the lowest eigenvectors.** For an operator that preserves a finite-dimensional
subspace `X` and is symmetric on it, a Rayleigh bound `e` at level `k` on `X` is attained on an
invariant subspace. -/
theorem exists_invariant_of_mem_minMaxBoundsOn {X : Submodule ℂ M} [FiniteDimensional ℂ X]
    {K : Module.End ℂ M} (hK : ∀ x ∈ X, K x ∈ X)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, basisInner b (K x) y = basisInner b x (K y)) {e : ℝ}
    (he : e ∈ minMaxBoundsOn b K X k) :
    ∃ S ≤ X, Module.finrank ℂ S = k + 1 ∧ (∀ x ∈ S, K x ∈ S) ∧
      ∀ x ∈ S, (basisInner b x (K x)).re ≤ e * (basisInner b x x).re := by
  obtain ⟨W, hWX, hW, hWe⟩ := he
  let F := X.map (toL2 b)
  let c : X ≃ₗ[ℂ] F := Submodule.equivMapOfInjective (toL2 b) (toL2_injective b) X
  have hcin : ∀ x y : X, ⟪c x, c y⟫_ℂ = basisInner b (x : M) y := fun x y ↦ inner_toL2 b _ _
  have : FiniteDimensional ℂ F := c.finiteDimensional
  let A : Module.End ℂ F := c.conj (K.restrict hK)
  have hA : ∀ x : X, A (c x) = c (K.restrict hK x) := fun x ↦ by
    simp [A, LinearEquiv.conj_apply]
  have hAs : A.IsSymmetric := fun x y ↦ by
    obtain ⟨x, rfl⟩ := c.surjective x
    obtain ⟨y, rfl⟩ := c.surjective y
    rw [hA, hA, hcin, hcin]
    exact hsym x x.property y y.property
  have hnorm : ∀ x : X, ‖c x‖ ^ 2 = (basisInner b (x : M) x).re := fun x ↦ by
    rw [← hcin]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (c x)).symm
  let W' : Submodule ℂ F := (W.comap X.subtype).map c.toLinearMap
  have hW' : Module.finrank ℂ W' = k + 1 := by
    have h1 := (Submodule.equivMapOfInjective c.toLinearMap c.injective
      (W.comap X.subtype)).finrank_eq
    have h2 := (Submodule.comapSubtypeEquivOfLe hWX).finrank_eq
    rw [← hW, ← h2, h1]
  have hWe' : ∀ x ∈ W', (⟪x, A x⟫_ℂ).re ≤ e * ‖x‖ ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    change (⟪c x, A (c x)⟫_ℂ).re ≤ e * ‖c x‖ ^ 2
    rw [hA, hcin, hnorm]
    exact hWe x hx
  let R := hAs.ritzSubspace (k + 1)
  have hRinv : ∀ y ∈ R, A y ∈ R := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      rw [hAs.apply_eigenvectorBasis]
      exact R.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    | zero => rw [map_zero]; exact R.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact R.add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact R.smul_mem _ hy
  let R' : Submodule ℂ X := R.comap c.toLinearMap
  refine ⟨R'.map X.subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective X.subtype X.injective_subtype R').finrank_eq,
      (c.ofSubmodule' R).finrank_eq]
    exact hAs.finrank_ritzSubspace _ (hW' ▸ Submodule.finrank_le W')
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨K.restrict hK x, ?_, rfl⟩
    change c (K.restrict hK x) ∈ R
    rw [← hA]
    exact hRinv _ hx
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hAs.re_inner_apply_le_of_mem_ritzSubspace W' e hWe' (x := c x)
      (by rw [hW']; exact hx)
    rwa [hA, hcin, hnorm] at h1

/-! ### Cutoffs of the diagonal -/

/-- **The cutoffs of the diagonal are compatible with every invariant subspace**: if a diagonal
operator `D` preserves `L`, so does the projection onto the basis vectors whose entry has a given
property. On a vector with finitely many coefficients it is a polynomial in `D`. -/
theorem cutoffEnd_mem_of_diagonal {D : Module.End ℂ M} {ω : κ → ℝ}
    (hD : ∀ k, D (b k) = (ω k : ℂ) • b k) (hDL : ∀ x ∈ L, D x ∈ L) (q : ℝ → Prop)
    [DecidablePred fun k ↦ q (ω k)] : ∀ x ∈ L, cutoffEnd b (fun k ↦ q (ω k)) x ∈ L := by
  classical
  intro x hx
  let s := (b.repr x).support.image fun k ↦ (ω k : ℂ)
  let P : Polynomial ℂ := Lagrange.interpolate s id fun z ↦ if q z.re then 1 else 0
  have h1 : ∀ (P : Polynomial ℂ) k, Polynomial.aeval D P (b k) = P.eval (ω k : ℂ) • b k :=
    fun P k ↦ by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add, LinearMap.add_apply, hP, hQ, Polynomial.eval_add, add_smul]
      | monomial n a =>
        have h2 : ∀ n : ℕ, (D ^ n) (b k) = (ω k : ℂ) ^ n • b k := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hD, smul_smul, pow_succ]
        rw [Polynomial.aeval_monomial, mul_apply_eq_comp, h2, Polynomial.eval_monomial,
          Module.algebraMap_end_apply, smul_smul]
  have h3 : ∀ P : Polynomial ℂ, Polynomial.aeval D P x ∈ L := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact L.add_mem hP hQ
    | monomial n a =>
      rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
      refine L.smul_mem _ ?_
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hDL _ ih
  have h4 : cutoffEnd b (fun k ↦ q (ω k)) x = Polynomial.aeval D P x := by
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_smul, map_smul, cutoffEnd_basis, h1]
    have h5 : P.eval (ω k : ℂ) = if q (ω k) then 1 else 0 := by
      have := Lagrange.eval_interpolate_at_node (s := s) (v := id)
        (fun z : ℂ ↦ if q z.re then (1 : ℂ) else 0) Function.injective_id.injOn
        (Finset.mem_image_of_mem (fun k ↦ (ω k : ℂ)) hk)
      simp only [P, id_eq, Complex.ofReal_re] at this ⊢
      convert this
    rw [h5]
    split_ifs <;> simp
  rw [h4]
  exact h3 P

theorem finiteDimensional_cutoffSpan {q : κ → Prop} (hq : {k | q k}.Finite) :
    FiniteDimensional ℂ (cutoffSpan b q) := by
  have := FiniteDimensional.span_of_finite ℂ (hq.image b)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (b '' {k | q k})) fun x hx ↦ ?_
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, mem_cutoffSpan.1 hx k (Finsupp.mem_support_iff.1 hk), rfl⟩)

theorem map_mem_cutoffSpan {A : Module.End ℂ M} {p q : κ → Prop}
    (hA : ∀ k, p k → ∀ j, b.repr (A (b k)) j ≠ 0 → q j) {x : M} (hx : x ∈ cutoffSpan b p) :
    A x ∈ cutoffSpan b q := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (mem_cutoffSpan.2
    (hA k (mem_cutoffSpan.1 hx k (Finsupp.mem_support_iff.1 hk))))

/-! ### The recursion for the tails -/

/-- Bounds `t n ≤ N` on the tails with `d_n t_n ≤ χ θ N` whenever the previous tail is at most
`θ N`, uniformly in `x`, multiply. -/
theorem tail_le_prod {F : Type*} {t s : ℕ → F → ℝ} {N : F → ℝ} {d : ℕ → ℝ} {χ : ℝ} (hχ : 0 ≤ χ)
    (ht : ∀ n x, t n x ≤ N x) (hs : ∀ n x, s n x ≤ N x) (hst : ∀ n x, s (n + 1) x ≤ t n x)
    {m : ℕ} (n : ℕ) (hd : ∀ j ∈ Finset.Ico m (n + 1), 0 < d j)
    (hstep : ∀ j ∈ Finset.Ico m (n + 1), ∀ θ, 0 ≤ θ → (∀ x, s j x ≤ θ * N x) →
      ∀ x, d j * t j x ≤ χ * θ * N x) :
    (∀ x, s n x ≤ (∏ j ∈ Finset.Ico m n, χ / d j) * N x) ∧
      ∀ x, t n x ≤ (∏ j ∈ Finset.Ico m (n + 1), χ / d j) * N x := by
  have key : ∀ i ≤ n + 1, ∀ x, s i x ≤ (∏ j ∈ Finset.Ico m i, χ / d j) * N x := fun i ↦ by
    induction i with
    | zero => intro _ x; simpa using hs 0 x
    | succ i ih =>
      intro hi x
      by_cases hmi : m ≤ i
      · have h1 : i ∈ Finset.Ico m (n + 1) := Finset.mem_Ico.2 ⟨hmi, hi⟩
        have h2 : 0 ≤ ∏ j ∈ Finset.Ico m i, χ / d j := Finset.prod_nonneg fun j hj ↦
          div_nonneg hχ (hd j (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hj).1,
            (Finset.mem_Ico.1 hj).2.trans hi⟩)).le
        have h3 := hstep i h1 _ h2 (ih (by omega)) x
        refine (hst i x).trans ?_
        rw [Finset.prod_Ico_succ_top hmi, mul_div_assoc', div_mul_eq_mul_div,
          le_div_iff₀ (hd i h1), mul_comm (t i x), mul_comm _ χ]
        exact h3
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, one_mul]
        exact hs _ x
  refine ⟨key n (by omega), fun x ↦ ?_⟩
  by_cases hmn : m ≤ n
  · have h1 : n ∈ Finset.Ico m (n + 1) := Finset.mem_Ico.2 ⟨hmn, by omega⟩
    have h2 : 0 ≤ ∏ j ∈ Finset.Ico m n, χ / d j := Finset.prod_nonneg fun j hj ↦
      div_nonneg hχ (hd j (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hj).1,
        (Finset.mem_Ico.1 hj).2.trans (by omega)⟩)).le
    have h3 := hstep n h1 _ h2 (key n (by omega)) x
    rw [Finset.prod_Ico_succ_top hmn, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (hd n h1),
      mul_comm (t n x), mul_comm _ χ]
    exact h3
  · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, one_mul]
    exact ht n x

theorem cutoffEnd_lt_succ {f : κ → ℕ} (n : ℕ) (x : M) :
    cutoffEnd b (fun k ↦ f k < n + 1) x = cutoffEnd b (fun k ↦ f k ≤ n) x :=
  LinearMap.congr_fun (cutoffEnd_congr fun _ ↦ Nat.lt_succ_iff) x

theorem norm_toL2_sub_cutoffEnd_le (p : κ → Prop) [DecidablePred p] (x : M) :
    ‖toL2 b (x - cutoffEnd b p x)‖ ≤ ‖toL2 b x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_toL2_sq_eq_add (p := p) x]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The part with height at least `n` is made up of the parts with height `n` and with larger
height. -/
theorem norm_sq_tail_eq (f : κ → ℕ) (n : ℕ) (x : M) :
    ‖toL2 b (x - cutoffEnd b (fun k ↦ f k < n) x)‖ ^ 2 =
      ‖toL2 b (cutoffEnd b (fun k ↦ f k = n) x)‖ ^ 2 +
        ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ ^ 2 := by
  set u := x - cutoffEnd b (fun k ↦ f k < n) x with hu
  have h1 : cutoffEnd b (fun k ↦ f k = n) u = cutoffEnd b (fun k ↦ f k = n) x :=
    b.ext_elem fun k ↦ by
      simp only [hu, repr_cutoffEnd, map_sub, Finsupp.sub_apply]
      split_ifs <;> first | omega | simp
  have h2 : u - cutoffEnd b (fun k ↦ f k = n) x = x - cutoffEnd b (fun k ↦ f k ≤ n) x :=
    b.ext_elem fun k ↦ by
      simp only [hu, repr_cutoffEnd, map_sub, Finsupp.sub_apply]
      split_ifs <;> first | omega | simp
  rw [norm_toL2_sq_eq_add (p := fun k ↦ f k = n) u, h1, h2]

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  (h : IsDiagonalAddTerms b H ω T c) {f : κ → ℕ} {s : Finset τ} (hf : IsHeight b T f s)

include hf in
/-- **Only the part with height `n` is coupled to the larger heights**, by the terms in `s`. -/
theorem _root_.ManyBody.IsHeight.basisInner_tail (n : ℕ) (x : M) :
    basisInner b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)
        ((∑ a, T a) (cutoffEnd b (fun k ↦ f k ≤ n) x)) =
      basisInner b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)
        ((∑ a ∈ s, T a) (cutoffEnd b (fun k ↦ f k = n) x)) := by
  classical
  set y := cutoffEnd b (fun k ↦ f k ≤ n) x with hy
  have h1 : y - cutoffEnd b (fun k ↦ f k = n) x ∈ cutoffSpan b fun k ↦ f k < n :=
    mem_cutoffSpan.2 fun k hk ↦ by
      by_contra h2
      apply hk
      simp only [hy, repr_cutoffEnd, map_sub, Finsupp.sub_apply]
      split_ifs <;> first | omega | simp
  have h2 : (∑ a ∈ s, T a) (y - cutoffEnd b (fun k ↦ f k = n) x) ∈
      cutoffSpan b fun k ↦ f k ≤ n := map_mem_cutoffSpan (fun k hk j hj ↦ by
    obtain ⟨a, ha, haj⟩ := repr_sum_ne_zero hj
    exact (hf.le_of_mem a ha k j haj).trans hk) h1
  have h3 : (∑ a ∈ sᶜ, T a) y ∈ cutoffSpan b fun k ↦ f k ≤ n :=
    map_mem_cutoffSpan (fun k hk j hj ↦ by
      obtain ⟨a, ha, haj⟩ := repr_sum_ne_zero hj
      exact (hf.le_of_notMem a (Finset.mem_compl.1 ha) k j haj).trans hk) (cutoffEnd_mem x)
  have h4 : (∑ a, T a) y = (∑ a ∈ s, T a) (cutoffEnd b (fun k ↦ f k = n) x) +
      ((∑ a ∈ s, T a) (y - cutoffEnd b (fun k ↦ f k = n) x) + (∑ a ∈ sᶜ, T a) y) := by
    rw [← Finset.sum_add_sum_compl s, LinearMap.add_apply, map_sub]
    abel
  rw [h4, map_add, basisInner_sub_cutoffEnd x (Submodule.add_mem _ h2 h3), add_zero]

include h hf

theorem abs_re_basisInner_tail_le (n : ℕ) (x : M) :
    |(basisInner b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)
        ((∑ a, T a) (cutoffEnd b (fun k ↦ f k ≤ n) x))).re| ≤
      (∑ a ∈ s, c a) * ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ *
        ‖toL2 b (cutoffEnd b (fun k ↦ f k = n) x)‖ := by
  rw [hf.basisInner_tail]
  refine (abs_re_basisInner_le _ _).trans ?_
  rw [mul_comm (∑ a ∈ s, c a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.isL2Bounded_sum s _) (norm_nonneg _)

/-- **The inequality behind the recursion**, for an arbitrary vector. -/
theorem mul_norm_sq_tail_le {n : ℕ} {l : ℝ} (hl : ∀ k, n < f k → l ≤ ω k) (x : M) :
    (l - ∑ a, c a) * ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ ^ 2 ≤
      (basisInner b (x - cutoffEnd b (fun k ↦ f k ≤ n) x) (H x)).re +
        (∑ a ∈ s, c a) * ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ *
          ‖toL2 b (cutoffEnd b (fun k ↦ f k = n) x)‖ := by
  have h1 := h.mul_norm_sq_le (Λ := l) (x := x - cutoffEnd b (fun k ↦ f k ≤ n) x)
    fun k hk ↦ hl k (by
      by_contra h2
      exact hk (by rw [map_sub, Finsupp.sub_apply, repr_cutoffEnd, ite_eq_left (not_lt.1 h2),
        sub_self]))
  have h2 := (abs_le.1 (h.abs_re_basisInner_tail_le hf n x)).1
  have h3 := h.basisInner_sub_cutoffEnd_apply (p := fun k ↦ f k ≤ n) x
  have h4 : H x = H (cutoffEnd b (fun k ↦ f k ≤ n) x) +
      H (x - cutoffEnd b (fun k ↦ f k ≤ n) x) := by rw [← map_add, add_sub_cancel]
  conv_rhs => rw [h4, map_add, h3, Complex.add_re]
  linarith

/-- **The tails of the lowest eigenvectors of a truncated operator, uniformly on their span.** Let
`q` be a cutoff, with projection `P`, and `S` a space of vectors in the cutoff that `P H` preserves
and on which `⟨x, H x⟩ ≤ e ‖x‖²`. If the diagonal is at least `Λ j > v + e` at heights above `j`,
for `m ≤ j ≤ n`, the part of `x ∈ S` with height above `n` has norm at most
`∏_{j = m}^{n} χ / (Λ j - v - e) ‖x‖`. The bound depends neither on the cutoff `q` nor on the
dimension of `S`. -/
theorem norm_sub_cutoffEnd_le_prod {m₀ : ℝ} (hm₀ : ∀ k, m₀ ≤ ω k) {q : κ → Prop} [DecidablePred q]
    {S : Submodule ℂ M} (hSq : S ≤ cutoffSpan b q) (hS : ∀ x ∈ S, cutoffEnd b q (H x) ∈ S) {e : ℝ}
    (he : ∀ x ∈ S, (basisInner b x (H x)).re ≤ e * (basisInner b x x).re) {Λ : ℕ → ℝ}
    (hΛ : ∀ n k, n < f k → Λ n ≤ ω k) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), ∑ a, c a + e < Λ j) :
    (∀ x ∈ S, ‖toL2 b (x - cutoffEnd b (fun k ↦ f k < n) x)‖ ≤
      (∏ j ∈ Finset.Ico m n, (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e)) * ‖toL2 b x‖) ∧
    ∀ x ∈ S, ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e)) * ‖toL2 b x‖ := by
  set v := ∑ a, c a with hv
  set χ := ∑ a ∈ s, c a with hχ
  have hχ0 : 0 ≤ χ := h.sum_nonneg s
  by_cases hS0 : ∀ x ∈ S, x = 0
  · constructor <;> intro x hx <;> simp [hS0 x hx]
  push Not at hS0
  obtain ⟨x₀, hx₀, hx₀0⟩ := hS0
  -- the operator on `S`, shifted to be positive
  let a := v - m₀
  let B : Module.End ℂ S := (cutoffEnd b q * H).restrict (fun x hx ↦ hS x hx) + (a : ℂ) • 1
  let J : S →ₗ[ℂ] ℓ²(κ, ℂ) := (toL2 b).domRestrict S
  have hBapp : ∀ x : S, ((B x : S) : M) = cutoffEnd b q (H x) + (a : ℂ) • (x : M) := fun x ↦ rfl
  have hform : ∀ (x : S) (z : M), z ∈ cutoffSpan b q →
      basisInner b z (B x : S) = basisInner b z (H x) + a * basisInner b z (x : M) :=
    fun x z hz ↦ by
      rw [hBapp, map_add, map_smul, smul_eq_mul, ← isAdjoint_cutoffEnd, cutoffEnd_eq_self hz]
  have hJn : ∀ x : S, ‖J x‖ = ‖toL2 b (x : M)‖ := fun _ ↦ rfl
  have hre : ∀ (x : S) (z : M), z ∈ cutoffSpan b q → (basisInner b z (B x : S)).re =
      (basisInner b z (H x)).re + a * (basisInner b z (x : M)).re := fun x z hz ↦ by
    rw [hform x z hz, Complex.add_re, Complex.re_ofReal_mul]
  have hBs : ∀ x y : S, ⟪J (B x), J y⟫_ℂ = ⟪J x, J (B y)⟫_ℂ := fun x y ↦ by
    change ⟪toL2 b (B x : S), toL2 b y⟫_ℂ = ⟪toL2 b x, toL2 b (B y : S)⟫_ℂ
    rw [inner_toL2, inner_toL2, hform y x (hSq x.property), ← star_basisInner,
      hform x y (hSq y.property), star_add, star_mul', star_basisInner, star_basisInner,
      h.isAdjoint, Complex.star_def, Complex.conj_ofReal]
  have hBre : ∀ x : S, (⟪J x, J (B x)⟫_ℂ).re =
      (basisInner b (x : M) (H x)).re + a * ‖J x‖ ^ 2 := fun x ↦ by
    change (⟪toL2 b x, toL2 b (B x : S)⟫_ℂ).re = _
    rw [inner_toL2, hre x x (hSq x.property), re_basisInner_self, hJn]
  have hB0 : ∀ x : S, 0 ≤ (⟪J x, J (B x)⟫_ℂ).re := fun x ↦ by
    have h1 := h.mul_norm_sq_le (Λ := m₀) (x := (x : M)) fun k _ ↦ hm₀ k
    rw [hBre, hJn]
    simp only [a]
    linarith
  have hBC : ∀ x : S, (⟪J x, J (B x)⟫_ℂ).re ≤ (e + a) * ‖J x‖ ^ 2 := fun x ↦ by
    have h1 := he x x.property
    rw [re_basisInner_self] at h1
    rw [hBre, hJn]
    linarith
  have hC0 : 0 ≤ e + a := by
    have h1 := (hB0 ⟨x₀, hx₀⟩).trans (hBC ⟨x₀, hx₀⟩)
    have h2 : 0 < ‖J ⟨x₀, hx₀⟩‖ ^ 2 := by
      have := norm_pos_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 hx₀0)
      exact pow_pos this 2
    exact nonneg_of_mul_nonneg_left h1 h2
  let Q : ℕ → S →ₗ[ℂ] ℓ²(κ, ℂ) := fun n ↦
    (toL2 b ∘ₗ (LinearMap.id - cutoffEnd b fun k ↦ f k ≤ n)).domRestrict S
  have hQn : ∀ n (x : S), ‖Q n x‖ = ‖toL2 b ((x : M) - cutoffEnd b (fun k ↦ f k ≤ n) (x : M))‖ :=
    fun _ _ ↦ rfl
  have key := tail_le_prod (F := S) (t := fun n x ↦ ‖Q n x‖)
    (s := fun n x ↦ ‖toL2 b ((x : M) - cutoffEnd b (fun k ↦ f k < n) (x : M))‖)
    (N := fun x ↦ ‖toL2 b (x : M)‖) (d := fun j ↦ Λ j - v - e) hχ0
    (fun n x ↦ norm_toL2_sub_cutoffEnd_le _ _) (fun n x ↦ norm_toL2_sub_cutoffEnd_le _ _)
    (fun n x ↦ by rw [cutoffEnd_lt_succ]; exact (hQn n x).ge) (m := m) n
    (fun j hj ↦ by have := hd j hj; linarith) ?_
  · exact ⟨fun x hx ↦ key.1 ⟨x, hx⟩, fun x hx ↦ key.2 ⟨x, hx⟩⟩
  intro j hj θ hθ hprev x
  have hdj := hd j hj
  have h1 := norm_le_of_invariant (Q := Q j) (l := Λ j - v + a) (d := χ * θ) hBs hB0 hBC hC0
    (fun x ↦ norm_toL2_sub_cutoffEnd_le _ _) (by linarith) (fun x ↦ ?_) x
  · change (Λ j - v - e) * ‖Q j x‖ ≤ χ * θ * ‖J x‖
    linarith
  set z := (x : M) - cutoffEnd b (fun k ↦ f k ≤ j) (x : M) with hz
  have hzq : z ∈ cutoffSpan b q := mem_cutoffSpan.2 fun k hk ↦
    mem_cutoffSpan.1 (hSq x.property) k fun h0 ↦ hk (by
      rw [hz, map_sub, Finsupp.sub_apply, repr_cutoffEnd, h0, ite_self, sub_self])
  have hself : ∀ y : M, basisInner b z y =
      basisInner b z (y - cutoffEnd b (fun k ↦ f k ≤ j) y) := fun y ↦ by
    have h0 : basisInner b z _ = 0 := basisInner_sub_cutoffEnd (x : M) (cutoffEnd_mem y)
    rw [(basisInner b z).map_sub, h0, sub_zero]
  have h2 := h.mul_norm_sq_tail_le hf (hΛ j) (x : M)
  have h3 := hre x z hzq
  rw [hself (x : M), re_basisInner_self, hself] at h3
  have h4 := (le_abs_self _).trans (abs_re_basisInner_le (b := b) z
    ((B x : S) - cutoffEnd b (fun k ↦ f k ≤ j) (B x : S)))
  have h5 : ‖toL2 b (cutoffEnd b (fun k ↦ f k = j) (x : M))‖ ≤ θ * ‖J x‖ := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (hprev x)
    rw [norm_sq_tail_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← hz] at h2
  change (Λ j - v + a) * ‖toL2 b z‖ ≤
    ‖toL2 b ((B x : S) - cutoffEnd b (fun k ↦ f k ≤ j) (B x : S))‖ + χ * θ * ‖J x‖
  rcases (norm_nonneg (toL2 b z)).eq_or_lt with h6 | h6
  · rw [← h6, mul_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ h6
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hχ0 h6.le)
    nlinarith

/-- **A Rayleigh bound of the operator truncated to heights at most `n`**, from one of the operator,
with an error that contains the square of the bound on the tails. -/
theorem mem_minMaxBoundsOn_cutoff_prod (hfin : ∀ e, {k | ω k ≤ e}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
    (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L) {Λ : ℕ → ℝ} (hΛ : ∀ n k, n < f k → Λ n ≤ ω k) {m n : ℕ}
    (hmn : m ≤ n) (hPL : ∀ x ∈ L, cutoffEnd b (fun k ↦ f k ≤ n) x ∈ L) {e : ℝ}
    (hd : ∀ j ∈ Finset.Icc m n, ∑ a, c a + ∑ a ∈ s, c a + e < Λ j)
    (he : e ∈ minMaxBoundsOn b H L k) :
    e + ((∑ a ∈ s, c a) * ∏ j ∈ Finset.Ico m n, (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e)) ^ 2 /
        (Λ n - ∑ a, c a - e) ∈
      minMaxBoundsOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) k := by
  classical
  have hχ0 : 0 ≤ ∑ a ∈ s, c a := h.sum_nonneg s
  obtain ⟨m₀, hm₀⟩ := exists_le_of_finite hfin
  -- a finite cutoff of the energy that contains the trial space
  obtain ⟨t, ht⟩ := exists_finset_mem_minMaxBoundsOn he
  obtain ⟨E, hE⟩ := (t.finite_toSet.image ω).bddAbove
  let q : κ → Prop := fun k ↦ ω k ≤ E
  have heq := ht q fun k hk ↦ hE ⟨k, hk, rfl⟩
  have hqL : ∀ x ∈ L, cutoffEnd b q x ∈ L := cutoffEnd_mem_of_diagonal h.sub_sum_basis
    (fun x hx ↦ L.sub_mem (hH x hx) (hT x hx)) fun r ↦ r ≤ E
  have hXfin : FiniteDimensional ℂ (cutoffSpan b q) := finiteDimensional_cutoffSpan (hfin E)
  have : FiniteDimensional ℂ (L ⊓ cutoffSpan b q : Submodule ℂ M) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hform : ∀ x ∈ cutoffSpan b q, ∀ y, basisInner b x (cutoffEnd b q (H y)) =
      basisInner b x (H y) := fun x hx y ↦ by rw [← isAdjoint_cutoffEnd, cutoffEnd_eq_self hx]
  have heq' : e ∈ minMaxBoundsOn b (cutoffEnd b q * H) (L ⊓ cutoffSpan b q) k := by
    rwa [minMaxBoundsOn_congr (H := H) (H' := cutoffEnd b q * H) (L := L ⊓ cutoffSpan b q)
      fun x hx ↦ hform x hx.2 x]
  obtain ⟨S, hSX, hSk, hSinv, hSe⟩ := exists_invariant_of_mem_minMaxBoundsOn
    (cutoffEnd_mul_mem hH hqL) (fun x hx y hy ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hform x hx.2, ← star_basisInner, hform y hy.2,
        star_basisInner, h.isAdjoint]) heq'
  have hSe' : ∀ x ∈ S, (basisInner b x (H x)).re ≤ e * (basisInner b x x).re := fun x hx ↦ by
    have := hSe x hx
    rwa [mul_apply_eq_comp, hform x (hSX hx).2] at this
  have hd' : ∀ j ∈ Finset.Ico m (n + 1), ∑ a, c a + ∑ a ∈ s, c a + e < Λ j := fun j hj ↦
    hd j (Finset.mem_Icc.2 (by rw [Finset.mem_Ico] at hj; omega))
  have htail := (h.norm_sub_cutoffEnd_le_prod hf hm₀ (fun x hx ↦ (hSX hx).2) hSinv hSe' hΛ (m := m)
    n fun j hj ↦ by linarith [hd' j hj]).1
  set θ := ∏ j ∈ Finset.Ico m n, (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e) with hθ
  have hθ0 : 0 ≤ θ := Finset.prod_nonneg fun j hj ↦ div_nonneg hχ0 (by
    linarith [hd' j (Finset.mem_Ico.2 (by rw [Finset.mem_Ico] at hj; omega))])
  have hθ1 : θ ≤ 1 := Finset.prod_le_one₀ (fun j hj ↦ div_nonneg hχ0 (by
    linarith [hd' j (Finset.mem_Ico.2 (by rw [Finset.mem_Ico] at hj; omega))])) fun j hj ↦ by
      have := hd' j (Finset.mem_Ico.2 (by rw [Finset.mem_Ico] at hj; omega))
      exact (div_le_one (by linarith)).2 (by linarith)
  have hn := hd n (Finset.mem_Icc.2 ⟨hmn, le_rfl⟩)
  refine h.mem_minMaxBoundsOn_cutoff_of_coupling (fun k hk ↦ hΛ n k (not_le.1 hk)) hPL
    (by linarith) (fun x hx ↦ (hSX hx).1) hSk hSe' fun x hx ↦ ?_
  refine (neg_le_abs _).trans ((h.abs_re_basisInner_tail_le hf n x).trans ?_)
  have h1 : ‖toL2 b (cutoffEnd b (fun k ↦ f k = n) x)‖ ≤
      θ * ‖toL2 b (cutoffEnd b (fun k ↦ f k ≤ n) x)‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (htail x hx) 2
    rw [norm_sq_tail_eq, mul_pow, norm_toL2_sq_eq_add (p := fun k ↦ f k ≤ n) x] at h2
    rw [mul_pow]
    have h3 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ0 hθ1
    nlinarith [sq_nonneg ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hχ0
    (norm_nonneg (toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x))))
  linarith

section Limit

variable (hfin : ∀ e, {k | ω k ≤ e}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
  (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L) {Λ : ℕ → ℝ} (hΛ : ∀ n k, n < f k → Λ n ≤ ω k)

include hfin hH hT hΛ

/-- **The error of the cutoff `f ≤ n`, with the decay of the eigenvectors**: with
`v = ∑_a ‖T_a‖` and `χ = ∑_{a ∈ s} ‖T_a‖` the sum over the terms that raise `f`, and with
`v + χ + μ_k < Λ j` for `m ≤ j ≤ n`, the `k`-th eigenvalue of the operator truncated to `f ≤ n` is
at most `μ_k + (χ ∏_{j = m}^{n-1} χ / (Λ j - v - μ_k))² / (Λ n - v - μ_k)`. -/
theorem minMaxValueOn_cutoff_le_prod {m n : ℕ} (hmn : m ≤ n)
    (hPL : ∀ x ∈ L, cutoffEnd b (fun k ↦ f k ≤ n) x ∈ L)
    (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hd : ∀ j ∈ Finset.Icc m n, ∑ a, c a + ∑ a ∈ s, c a + minMaxValueOn b H L k < Λ j) :
    minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) k ≤ minMaxValueOn b H L k +
      ((∑ a ∈ s, c a) * ∏ j ∈ Finset.Ico m n,
        (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - minMaxValueOn b H L k)) ^ 2 /
        (Λ n - ∑ a, c a - minMaxValueOn b H L k) := by
  have hχ0 : 0 ≤ ∑ a ∈ s, c a := h.sum_nonneg s
  have hpos : ∀ j ∈ Finset.Icc m n, Λ j - ∑ a, c a - minMaxValueOn b H L k ≠ 0 := fun j hj ↦ by
    have := hd j hj
    exact ne_of_gt (by linarith)
  have hcont : ∀ j, ContinuousAt (fun e : ℝ ↦ Λ j - ∑ a, c a - e) (minMaxValueOn b H L k) :=
    fun j ↦ by fun_prop
  refine minMaxValueOn_le_of_forall (r := fun e ↦ e + ((∑ a ∈ s, c a) * ∏ j ∈ Finset.Ico m n,
    (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e)) ^ 2 / (Λ n - ∑ a, c a - e)) hne
    (h.bddBelow_of_finite hfin L k) (h.bddBelow_of_finite hfin _ k) ?_ ?_
  · have hprod : ContinuousAt (fun e : ℝ ↦ ∏ j ∈ Finset.Ico m n,
        (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e)) (minMaxValueOn b H L k) := by
      refine tendsto_finsetProd (f := fun j e ↦ (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - e))
        (a := fun j ↦ (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - minMaxValueOn b H L k))
        (Finset.Ico m n) fun j hj ↦ ?_
      exact continuousAt_const.div (hcont j)
        (hpos j (Finset.mem_Icc.2 (by rw [Finset.mem_Ico] at hj; omega)))
    exact continuousAt_id.add (((continuousAt_const.mul hprod).pow 2).div (hcont n)
        (hpos n (Finset.mem_Icc.2 ⟨hmn, le_rfl⟩)))
  · filter_upwards [(eventually_all_finset (Finset.Icc m n)).2 fun j hj ↦
      gt_mem_nhds (lt_sub_iff_add_lt'.2 (hd j hj))] with e hee he
    exact h.mem_minMaxBoundsOn_cutoff_prod hf hfin hH hT hΛ hmn hPL
      (fun j hj ↦ by linarith [hee j hj]) he

/-- **The truncated eigenvalues converge faster than every exponential** when the diagonal tends to
infinity with the height `f`: `ρ^n (μ_k(n) - μ_k) → 0` for every `ρ`. -/
theorem tendsto_pow_mul_minMaxValueOn_sub (hΛt : Tendsto Λ atTop atTop)
    (hPL : ∀ n, ∀ x ∈ L, cutoffEnd b (fun k ↦ f k ≤ n) x ∈ L) (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ ρ ^ n * (minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) k -
      minMaxValueOn b H L k)) atTop (𝓝 0) := by
  have hb := h.bddBelow_of_finite hfin L k
  rcases (minMaxBoundsOn b H L k).eq_empty_or_nonempty with h0 | hne
  · have h1 : ∀ n : ℕ, minMaxBoundsOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) k = ∅ := fun n ↦
      Set.subset_empty_iff.1 (h0 ▸ minMaxBoundsOn_mono inf_le_left)
    simp only [minMaxValueOn, h0, h1, sub_self, mul_zero]
    exact tendsto_const_nhds
  set μ := minMaxValueOn b H L k with hμ
  set v := ∑ a, c a with hv
  set χ := ∑ a ∈ s, c a with hχ
  have hχ0 : 0 ≤ χ := h.sum_nonneg s
  set R := |ρ| + 1 with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg ρ)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hΛt.eventually_ge_atTop (v + μ + (χ + 1 + 2 * R * χ)))
  have hσ : ∀ j ≥ m, χ / (Λ j - v - μ) ≤ (2 * R)⁻¹ := fun j hj ↦ by
    have h1 := hm j hj
    have h2 : 0 ≤ R * χ := by positivity
    rw [div_le_iff₀ (by linarith), le_inv_mul_iff₀ (by positivity)]
    linarith
  have herr : ∀ n ≥ m, minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ f k ≤ n) k - μ ≤
      χ ^ 2 * (2 * R)⁻¹ ^ (n - m) := fun n hn ↦ by
    have h2 : 0 ≤ R * χ := by positivity
    have h1 := h.minMaxValueOn_cutoff_le_prod hf hfin hH hT hΛ hn (hPL n) hne fun j hj ↦ by
      have := hm j (Finset.mem_Icc.1 hj).1
      linarith
    have h3 : ∏ j ∈ Finset.Ico m n, χ / (Λ j - v - μ) ≤ (2 * R)⁻¹ ^ (n - m) := by
      rw [← Nat.card_Ico m n, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg hχ0 (by
        linarith [hm j (Finset.mem_Ico.1 hj).1])) fun j hj ↦ hσ j (Finset.mem_Ico.1 hj).1
    have h4 : 0 ≤ ∏ j ∈ Finset.Ico m n, χ / (Λ j - v - μ) := Finset.prod_nonneg fun j hj ↦
      div_nonneg hχ0 (by linarith [hm j (Finset.mem_Ico.1 hj).1])
    have h5 : (2 * R)⁻¹ ^ (n - m) ≤ 1 := pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith))
    have h6 : (χ * ∏ j ∈ Finset.Ico m n, χ / (Λ j - v - μ)) ^ 2 ≤
        χ ^ 2 * (2 * R)⁻¹ ^ (n - m) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith
    have h7 : 1 ≤ Λ n - v - μ := by linarith [hm n hn]
    have h8 := div_le_self (sq_nonneg (χ * ∏ j ∈ Finset.Ico m n, χ / (Λ j - v - μ))) h7
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ χ ^ 2 * (2 * R) ^ m * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul (χ ^ 2 * (2 * R) ^ m)
  refine squeeze_zero_norm' ?_ hlim
  obtain ⟨e, he⟩ := hne
  obtain ⟨t, ht⟩ := exists_finset_mem_minMaxBoundsOn he
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (t.sup f)] with n hn hnt
  have h1 := minMaxValueOn_le_cutoff hb (p := fun k ↦ f k ≤ n)
    ⟨e, ht _ fun k hk ↦ (Finset.le_sup hk).trans hnt⟩
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
  have h2 : |ρ| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg _) (by linarith) n
  refine (mul_le_mul h2 (herr n hn) (sub_nonneg.2 h1) (by positivity)).trans (le_of_eq ?_)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, mul_inv, mul_pow, inv_pow, inv_pow, inv_pow, pow_add R, pow_add 2,
    mul_pow]
  field_simp

end Limit

/-! ### Eigenvectors in the Hilbert space -/

omit h hf in
theorem _root_.ManyBody.re_inner_sub_starProjection {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] (K : Submodule ℂ 𝓗) [K.HasOrthogonalProjection] (u : 𝓗) :
    (⟪u - K.starProjection u, u⟫_ℂ).re = ‖u - K.starProjection u‖ ^ 2 := by
  have h3 : ⟪u - K.starProjection u, K.starProjection u⟫_ℂ = 0 := by
    rw [← inner_conj_symm, K.sub_starProjection_mem_orthogonal _ _ (K.starProjection_apply_mem _),
      map_zero]
  have h4 := inner_self_eq_norm_sq (𝕜 := ℂ) (u - K.starProjection u)
  rw [← h4]
  conv_rhs => rw [inner_sub_right, h3, sub_zero]
  rfl

omit h hf in
/-- The graph of the closure of an operator lies in the closure of its graph. -/
theorem _root_.ManyBody.closure_graph_le {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] (A : 𝓗 →ₗ.[ℂ] 𝓗) : A.closure.graph ≤ A.graph.topologicalClosure := by
  by_cases hA : A.IsClosable
  · exact hA.graph_closure_eq_closure_graph.ge
  · rw [LinearPMap.closure_def' hA]
    exact Submodule.le_topologicalClosure _

omit h hf in
/-- A closed condition on `(x, H x)` for the vectors of `L` holds on the graph of the closure. -/
theorem _root_.ManyBody.mem_of_mem_closure_graph {hH : ∀ x ∈ L, H x ∈ L}
    {K : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ))} (hK : IsClosed K)
    (hHK : ∀ x ∈ L, (toL2 b x, toL2 b (H x)) ∈ K) {u w : L2Closure b L}
    (huw : (u, w) ∈ (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) :
    ((u : ℓ²(κ, ℂ)), (w : ℓ²(κ, ℂ))) ∈ K := by
  let ι : L2Closure b L × L2Closure b L → ℓ²(κ, ℂ) × ℓ²(κ, ℂ) := fun p ↦ (p.1, p.2)
  have hι : Continuous ι := by fun_prop
  have h1 := closure_graph_le _ huw
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h1
  refine closure_minimal (s := (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).graph)
    (fun p hp ↦ ?_) (hK.preimage hι) h1
  have hJ : Function.Injective (toL2Closure b L) :=
    injective_of_inner_eq_basisInner (inner_toL2Closure b L)
  have hgr : (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).graph = LinearMap.range
      ((toL2Closure b L).prod (toL2Closure b L ∘ₗ H.restrict hH)) :=
    Submodule.toLinearPMap_graph_eq _ (by
      rintro _ ⟨x, rfl⟩ hx
      have h2 : x = 0 := hJ (by rw [map_zero]; exact hx)
      rw [h2, map_zero]; rfl)
  rw [SetLike.mem_coe, hgr] at hp
  obtain ⟨x, rfl⟩ := hp
  exact hHK x x.property

/-- **Eigenvectors decay with the height.** Let `Ψ` be an eigenvector of the self-adjoint closure
of `H` on `L`, with eigenvalue `μ`, let every term raise `f` by at most one and only the terms in
`s` raise it, and let the diagonal be at least `Λ j > v + μ` at heights above `j`, for
`m ≤ j ≤ n`. The part of `Ψ` with height above `n` has norm at most
`∏_{j = m}^{n} χ / (Λ j - v - μ) ‖Ψ‖`, with `v = ∑_a ‖T_a‖` and `χ = ∑_{a ∈ s} ‖T_a‖`. The
eigenvalue may be degenerate and need not be isolated. -/
theorem norm_sub_starProjection_le_of_eigenvector {hH : ∀ x ∈ L, H x ∈ L} {Λ : ℕ → ℝ}
    (hΛ : ∀ n k, n < f k → Λ n ≤ ω k) {Ψ : L2Closure b L} {μ : ℝ}
    (hΨ : (Ψ, (μ : ℂ) • Ψ) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), ∑ a, c a + μ < Λ j) :
    ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ n).starProjection (Ψ : ℓ²(κ, ℂ))‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), (∑ a ∈ s, c a) / (Λ j - ∑ a, c a - μ)) * ‖Ψ‖ := by
  have hproj : ∀ (p : κ → Prop) (u : ℓ²(κ, ℂ)), ‖u - (cutoffSpace p).starProjection u‖ ≤ ‖u‖ :=
    fun p u ↦ by
      have := (cutoffSpace p)ᗮ.norm_starProjection_apply_le u
      rwa [Submodule.starProjection_orthogonal_val] at this
  have key := tail_le_prod (F := Unit)
    (t := fun n _ ↦ ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ n).starProjection
      (Ψ : ℓ²(κ, ℂ))‖)
    (s := fun n _ ↦ ‖(cutoffSpace fun k ↦ f k = n).starProjection (Ψ : ℓ²(κ, ℂ))‖)
    (N := fun _ ↦ ‖Ψ‖) (d := fun j ↦ Λ j - ∑ a, c a - μ) (h.sum_nonneg s)
    (fun n _ ↦ hproj _ _) (fun n _ ↦ (cutoffSpace _).norm_starProjection_apply_le _)
    (fun n _ ↦ ?_) (m := m) n (fun j hj ↦ by have := hd j hj; linarith) fun j hj θ hθ hprev _ ↦ ?_
  · exact key.2 ()
  · classical
    have h1 : (cutoffSpace fun k ↦ f k = n + 1).starProjection (Ψ : ℓ²(κ, ℂ)) =
        (cutoffSpace fun k ↦ f k = n + 1).starProjection ((Ψ : ℓ²(κ, ℂ)) -
          (cutoffSpace fun k ↦ f k ≤ n).starProjection (Ψ : ℓ²(κ, ℂ))) := by
      refine lp.ext (funext fun k ↦ ?_)
      rw [starProjection_cutoffSpace_apply, starProjection_cutoffSpace_apply, lp.coeFn_sub,
        Pi.sub_apply, starProjection_cutoffSpace_apply]
      split_ifs <;> first | omega | simp
    rw [h1]
    exact (cutoffSpace _).norm_starProjection_apply_le _
  · set Q : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := 1 - (cutoffSpace fun k ↦ f k ≤ j).starProjection
    set S : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := (cutoffSpace fun k ↦ f k = j).starProjection
    let K : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) := {p | (Λ j - ∑ a, c a) * ‖Q p.1‖ ^ 2 ≤
      (⟪Q p.1, p.2⟫_ℂ).re + (∑ a ∈ s, c a) * ‖Q p.1‖ * ‖S p.1‖}
    have hK : IsClosed K := isClosed_le (by fun_prop) (by fun_prop)
    have hHK : ∀ x ∈ L, (toL2 b x, toL2 b (H x)) ∈ K := fun x _ ↦ by
      classical
      have h1 := h.mul_norm_sq_tail_le hf (hΛ j) x
      rw [← inner_toL2, map_sub, toL2_cutoffEnd, toL2_cutoffEnd] at h1
      exact h1
    have h1 : (Λ j - ∑ a, c a) * ‖Q (Ψ : ℓ²(κ, ℂ))‖ ^ 2 ≤
        (⟪Q (Ψ : ℓ²(κ, ℂ)), (μ : ℂ) • (Ψ : ℓ²(κ, ℂ))⟫_ℂ).re +
          (∑ a ∈ s, c a) * ‖Q (Ψ : ℓ²(κ, ℂ))‖ * ‖S (Ψ : ℓ²(κ, ℂ))‖ := by
      have h0 : ((Ψ : ℓ²(κ, ℂ)), (((μ : ℂ) • Ψ : L2Closure b L) : ℓ²(κ, ℂ))) ∈ K :=
        mem_of_mem_closure_graph (hH := hH) hK hHK (u := Ψ) (w := (μ : ℂ) • Ψ) hΨ
      rw [Submodule.coe_smul] at h0
      exact h0
    have h2 : (⟪Q (Ψ : ℓ²(κ, ℂ)), (Ψ : ℓ²(κ, ℂ))⟫_ℂ).re = ‖Q (Ψ : ℓ²(κ, ℂ))‖ ^ 2 :=
      re_inner_sub_starProjection _ _
    rw [inner_smul_right, Complex.re_ofReal_mul, h2] at h1
    change (Λ j - ∑ a, c a - μ) * ‖Q (Ψ : ℓ²(κ, ℂ))‖ ≤ _
    have h5 := h.sum_nonneg s
    have h6 : ‖S (Ψ : ℓ²(κ, ℂ))‖ ≤ θ * ‖Ψ‖ := hprev ()
    rcases (norm_nonneg (Q (Ψ : ℓ²(κ, ℂ)))).eq_or_lt with h7 | h7
    · rw [← h7, mul_zero]
      positivity
    · refine le_of_mul_le_mul_left ?_ h7
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg h5 h7.le)
      nlinarith

end IsDiagonalAddTerms

end ManyBody

end
