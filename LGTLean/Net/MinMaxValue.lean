/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import QICLean.Spectral.Eigenvalue.PositiveRayleighEigenvalue

/-!
# Min–max values on a subspace of finitely supported wave functions

Let `M` be a complex vector space with a basis `b`, finite or not, with the inner product in which
`b` is orthonormal (`ManyBody.basisInner`), let `T` be an operator on `M` and `L` a subspace. The
`k`-th min–max value of `T` on `L`, counting from `k = 0`, is

  `inf_W sup_{x ∈ W} Re ⟨x, T x⟩ / ⟨x, x⟩`,

over the subspaces `W ≤ L` of dimension `k + 1` (`ManyBody.minMaxValueOn`). For `k = 0` it is the
infimum of the quadratic form of `T` on the unit vectors of `L`. The subspace need not be spanned by
vectors of the basis; the gauge-invariant states of a nonabelian gauge theory are an example. If it
is, this is `LGT.Compression.minMaxValue` (`LGT.Compression.minMaxBounds_eq_minMaxBoundsOn`).

For an unbounded Hamiltonian that preserves `L` and is symmetric and bounded below on it, these are
the min–max values of the Friedrichs extension of `T` on `L`, of which `L` is a form core.
For a diagonal operator with finitely many diagonal values below every level plus bounded symmetric
terms they are the eigenvalues of the self-adjoint closure (`LGTLean/Net/MinMaxEigenvalues.lean`);
in general this is not formalized.

This file mentions no gauge theory and moves to QICLean together with
`LGTLean/Net/BasisInner.lean`.

## Main definitions

* `ManyBody.minMaxBoundsOn`, `ManyBody.minMaxValueOn` — the Rayleigh bounds and the min–max values.

## Main results

* `ManyBody.minMaxBoundsOn_nonempty` — there are Rayleigh bounds if `L` is large enough.
* `ManyBody.mem_minMaxBoundsOn_of_le_range` — a Rayleigh bound of a trial space in the image of an
  isometry is a Rayleigh bound of the compression.
* `ManyBody.exists_eigenvectors_of_mem_minMaxBoundsOn` — in finite dimension, a Rayleigh bound `e`
  at level `k` on an invariant subspace gives `k + 1` independent eigenvectors in the subspace with
  eigenvalues at most `e`.
-/

open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- **The Rayleigh bounds at level `k` on a subspace `L`**: the reals `e` for which some
`(k + 1)`-dimensional subspace of `L` carries `Re ⟨x, T x⟩ ≤ e ⟨x, x⟩`, for the inner product in
which `b` is orthonormal. -/
def minMaxBoundsOn (T : Module.End ℂ M) (L : Submodule ℂ M) (k : ℕ) : Set ℝ :=
  {e | ∃ W ≤ L, Module.finrank ℂ W = k + 1 ∧
    ∀ x ∈ W, (basisInner b x (T x)).re ≤ e * (basisInner b x x).re}

/-- **The `k`-th min–max value of `T` on the subspace `L`** (counting from `k = 0`), for the inner
product in which `b` is orthonormal: the infimum over the `(k + 1)`-dimensional subspaces of `L` of
the largest Rayleigh quotient on the subspace. When `L` has dimension at most `k` there is no
Rayleigh bound and the value is `sInf ∅ = 0`. -/
def minMaxValueOn (T : Module.End ℂ M) (L : Submodule ℂ M) (k : ℕ) : ℝ :=
  sInf (minMaxBoundsOn b T L k)

variable {b} {T : Module.End ℂ M} {L L' : Submodule ℂ M} {k : ℕ}

theorem minMaxBoundsOn_mono (h : L ≤ L') : minMaxBoundsOn b T L k ⊆ minMaxBoundsOn b T L' k := by
  rintro e ⟨W, hW, hk, he⟩
  exact ⟨W, hW.trans h, hk, he⟩

/-- A vector of `L` with Rayleigh quotient `e` gives a Rayleigh bound at level zero. -/
theorem mem_minMaxBoundsOn_zero {x : M} (hx : x ∈ L) (h0 : x ≠ 0) {e : ℝ}
    (h : basisInner b x (T x) = e * basisInner b x x) : e ∈ minMaxBoundsOn b T L 0 := by
  refine ⟨Submodule.span ℂ {x}, (Submodule.span_singleton_le_iff_mem _ _).mpr hx,
    finrank_span_singleton h0, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have h1 : basisInner b (c • x) (T (c • x)) = e * basisInner b (c • x) (c • x) := by
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, h]
    ring
  rw [h1, Complex.re_ofReal_mul]

/-- **Bessel's inequality**: finitely many coefficients have squares adding up to at most the square
of the norm. -/
theorem sum_norm_repr_sq_le (x : M) (s : Finset κ) :
    ∑ i ∈ s, ‖b.repr x i‖ ^ 2 ≤ (basisInner b x x).re := by
  classical
  rw [basisInner_eq_sum b (Finset.subset_union_right (s₁ := s)), Complex.re_sum]
  have h : ∀ j, (star (b.repr x j) * b.repr x j).re = ‖b.repr x j‖ ^ 2 := fun j ↦ by
    rw [mul_comm]
    change (b.repr x j * (starRingEnd ℂ) (b.repr x j)).re = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ by positivity

theorem norm_repr_sq_le (x : M) (i : κ) : ‖b.repr x i‖ ^ 2 ≤ (basisInner b x x).re := by
  simpa using sum_norm_repr_sq_le (b := b) x {i}

/-- The vectors of a finite-dimensional subspace are combinations of finitely many basis vectors. -/
theorem exists_support_repr_subset (b : Module.Basis κ ℂ M) (W : Submodule ℂ M)
    [Module.Finite ℂ W] : ∃ s : Finset κ, ∀ x ∈ W, (b.repr x).support ⊆ s := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp ‹_›
  let s : Finset κ := t.sup fun x ↦ (b.repr x).support
  have hle : W ≤ (Finsupp.supported ℂ ℂ (s : Set κ)).comap b.repr.toLinearMap := by
    rw [← ht, Submodule.span_le]
    intro x hx
    exact (Finsupp.mem_supported (M := ℂ) ℂ _).mpr
      (Finset.coe_subset.mpr (Finset.le_sup (f := fun x ↦ (b.repr x).support) hx))
  exact ⟨s, fun x hx ↦ Finset.coe_subset.mp ((Finsupp.mem_supported (M := ℂ) ℂ _).mp (hle hx))⟩

/-- **There are Rayleigh bounds at level `k`** as soon as `L` has a subspace of dimension `k + 1`:
an operator is bounded on a finite-dimensional space. -/
theorem minMaxBoundsOn_nonempty {W : Submodule ℂ M} (hW : W ≤ L)
    (hk : Module.finrank ℂ W = k + 1) : (minMaxBoundsOn b T L k).Nonempty := by
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨s, hs⟩ := exists_support_repr_subset b W
  refine ⟨∑ i ∈ s, ∑ j ∈ s, ‖b.repr (T (b j)) i‖, W, hW, hk, fun x hx ↦ ?_⟩
  set n := (basisInner b x x).re
  have hTx : ∀ i, b.repr (T x) i = ∑ j ∈ s, b.repr x j * b.repr (T (b j)) i := fun i ↦ by
    have h1 : x = ∑ j ∈ s, b.repr x j • b j := by
      conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ (hs x hx) _ fun _ _ ↦ zero_smul _ _
    conv_lhs => rw [h1]
    simp [map_sum]
  have hn : 0 ≤ n := by
    rcases isEmpty_or_nonempty κ with h | ⟨⟨i⟩⟩
    · have : x = 0 := b.ext_elem fun i ↦ h.elim i
      simp [n, this]
    · exact (by positivity : (0 : ℝ) ≤ ‖b.repr x i‖ ^ 2).trans (norm_repr_sq_le x i)
  have hij : ∀ i j, ‖b.repr x i‖ * ‖b.repr x j‖ ≤ n := fun i j ↦ by
    nlinarith [norm_repr_sq_le (b := b) x i, norm_repr_sq_le (b := b) x j,
      sq_nonneg (‖b.repr x i‖ - ‖b.repr x j‖)]
  refine (Complex.re_le_norm _).trans ?_
  rw [basisInner_eq_sum b (hs x hx), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [norm_mul, norm_star, hTx, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul]
  calc _ = ‖b.repr (T (b j)) i‖ * (‖b.repr x i‖ * ‖b.repr x j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hij i j) (norm_nonneg _)

/-! ### Compressions -/

section Compression

variable {κ' M' : Type*} [AddCommGroup M'] [Module ℂ M'] {b' : Module.Basis κ' ℂ M'}
  {J : M' →ₗ[ℂ] M} {A : Module.End ℂ M'}

/-- **A trial space in the image of an isometry `J`**: a Rayleigh bound of `T` on it is a Rayleigh
bound of the compression `A = J† T J` on the preimage. -/
theorem mem_minMaxBoundsOn_of_le_range (hJ : Function.Injective J)
    (hJb : ∀ x y, basisInner b (J x) (J y) = basisInner b' x y)
    (hA : ∀ x y, basisInner b (J x) (T (J y)) = basisInner b' x (A y)) {e : ℝ}
    {W : Submodule ℂ M} (hW : W ≤ L) (hk : Module.finrank ℂ W = k + 1)
    (hWJ : W ≤ LinearMap.range J)
    (he : ∀ x ∈ W, (basisInner b x (T x)).re ≤ e * (basisInner b x x).re) :
    e ∈ minMaxBoundsOn b' A (L.comap J) k := by
  refine ⟨W.comap J, Submodule.comap_mono hW, ?_, fun x hx ↦ ?_⟩
  · have h := (Submodule.equivMapOfInjective J hJ (W.comap J)).finrank_eq
    rwa [Submodule.map_comap_eq_of_le hWJ, hk] at h
  · have h := he (J x) hx
    rwa [hA, hJb] at h

/-- Conversely, a Rayleigh bound of the compression is one of the operator. -/
theorem mem_minMaxBoundsOn_of_compression (hJ : Function.Injective J)
    (hJb : ∀ x y, basisInner b (J x) (J y) = basisInner b' x y)
    (hA : ∀ x y, basisInner b (J x) (T (J y)) = basisInner b' x (A y)) {e : ℝ}
    (he : e ∈ minMaxBoundsOn b' A (L.comap J) k) : e ∈ minMaxBoundsOn b T L k := by
  obtain ⟨W, hW, hk, he⟩ := he
  refine ⟨W.map J, Submodule.map_le_iff_le_comap.mpr hW, ?_, ?_⟩
  · rw [← hk]
    exact (Submodule.equivMapOfInjective J hJ W).finrank_eq.symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [hA, hJb]
    exact he x hx

end Compression

/-- **The converse Rayleigh bound** in arbitrary dimension. The eigenvectors need only
be independent. Inside a multiple eigenspace they need not be orthogonal. -/
theorem mem_minMaxBoundsOn_of_eigenvectors (hT : IsAdjoint b T T)
    {v : Fin (k + 1) → M} (hv : LinearIndependent ℂ v) (hL : ∀ i, v i ∈ L)
    {t : Fin (k + 1) → ℝ} (ht : ∀ i, T (v i) = (t i : ℂ) • v i)
    {e : ℝ} (he : ∀ i, t i ≤ e) : e ∈ minMaxBoundsOn b T L k := by
  refine ⟨Submodule.span ℂ (Set.range v), Submodule.span_le.mpr (Set.range_subset_iff.mpr hL),
    by rw [finrank_span_eq_card hv, Fintype.card_fin], fun x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  -- Factor the difference of the forms on the span as a norm square.
  let u := fun i ↦ a i • v i
  let y := ∑ i, (√(e - t i) : ℂ) • u i
  have hu (i) : T (u i) = (t i : ℂ) • u i := by
    unfold u
    rw [map_smul, ht, smul_comm]
  have h : basisInner b y y = (e : ℂ) * basisInner b (∑ i, u i) (∑ i, u i) -
      basisInner b (∑ i, u i) (T (∑ i, u i)) := by
    simp only [y, map_sum, LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hu, map_smul, map_smulₛₗ, LinearMap.smul_apply,
      Complex.conj_ofReal, smul_eq_mul]
    by_cases hij : t i = t j
    · rw [hij, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (he j)),
        Complex.ofReal_sub, sub_mul]
    have h0 := hT (u i) (u j)
    simp only [hu, map_smul, map_smulₛₗ, LinearMap.smul_apply,
      Complex.conj_ofReal, smul_eq_mul] at h0
    rw [(mul_eq_mul_right_iff.mp h0).resolve_left (Complex.ofReal_injective.ne hij)]
    ring
  have hn := (Complex.nonneg_iff.mp (basisInner_self_nonneg b y)).1
  rw [h, Complex.sub_re, Complex.re_ofReal_mul] at hn
  exact sub_nonneg.mp hn

/-! ### Eigenvectors in finite dimension -/

section Finite

/-- A space with a finite basis is isometric to `ℂ^κ`. -/
def coordinateEquiv [Fintype κ] (b : Module.Basis κ ℂ M) : M ≃ₗ[ℂ] EuclideanSpace ℂ κ :=
  b.equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm

theorem inner_coordinateEquiv [Fintype κ] (x y : M) :
    ⟪coordinateEquiv b x, coordinateEquiv b y⟫_ℂ = basisInner b x y := by
  rw [basisInner_eq_sum b (Finset.subset_univ _), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

/-- **Eigenvectors from a Rayleigh bound**: for a symmetric operator in finite dimension and an
invariant subspace `L`, a Rayleigh bound `e` at level `k` on `L` gives `k + 1` linearly independent
eigenvectors in `L` with real eigenvalues at most `e`. -/
theorem exists_eigenvectors_of_mem_minMaxBoundsOn [Finite κ] (hT : IsAdjoint b T T)
    (hL : ∀ x ∈ L, T x ∈ L) {e : ℝ} (he : e ∈ minMaxBoundsOn b T L k) :
    ∃ v : Fin (k + 1) → M, LinearIndependent ℂ v ∧
      ∀ i, v i ∈ L ∧ ∃ μ : ℝ, T (v i) = (μ : ℂ) • v i ∧ μ ≤ e := by
  have := Fintype.ofFinite κ
  obtain ⟨W, hWL, hW, hb⟩ := he
  let c := coordinateEquiv b
  let F := L.map c.toLinearMap
  have hF : ∀ x ∈ F, c.conj T x ∈ F := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T x, hL x hx, ?_⟩
    simp [LinearEquiv.conj_apply]
  let S : Module.End ℂ F := (c.conj T).restrict hF
  have hS : S.IsSymmetric := by
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    change ⟪c.conj T (c x), c y⟫_ℂ = ⟪c x, c.conj T (c y)⟫_ℂ
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    rw [inner_coordinateEquiv, inner_coordinateEquiv, hT]
  let W' : Submodule ℂ F := (W.map c.toLinearMap).comap F.subtype
  have hW' : Module.finrank ℂ W' = k + 1 := by
    have h1 : W'.map F.subtype = W.map c.toLinearMap :=
      Submodule.map_comap_eq_of_le (by
        rw [Submodule.range_subtype]
        exact Submodule.map_mono hWL)
    have h2 := (Submodule.equivMapOfInjective F.subtype F.injective_subtype W').finrank_eq
    have h3 := (Submodule.equivMapOfInjective c.toLinearMap c.injective W).finrank_eq
    rw [h2, h1, ← h3, hW]
  have hb' : ∀ x ∈ W', (⟪x, S x⟫_ℂ).re ≤ e * ‖x‖ ^ 2 := by
    rintro ⟨x', hx'⟩ ⟨x, hx, rfl : c x = x'⟩
    have h1 : ⟪(⟨c x, hx'⟩ : F), S ⟨c x, hx'⟩⟫_ℂ = basisInner b x (T x) := by
      change ⟪c x, c.conj T (c x)⟫_ℂ = _
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      exact inner_coordinateEquiv x (T x)
    have h2 : ‖(⟨c x, hx'⟩ : F)‖ ^ 2 = (basisInner b x x).re := by
      rw [← inner_coordinateEquiv (b := b), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    rw [h1, h2]
    exact hb x hx
  set n := Module.finrank ℂ F with hn
  have hkn : k + 1 ≤ n := hW' ▸ Submodule.finrank_le W'
  let j : Fin (k + 1) → Fin n := fun i ↦ ⟨n - 1 - i, by omega⟩
  have hj : Function.Injective j := fun a b h ↦ by
    have := congrArg Fin.val h
    simp only [j] at this
    exact Fin.ext (by omega)
  refine ⟨fun i ↦ c.symm (hS.eigenvectorBasis hn.symm (j i)), ?_, fun i ↦ ⟨?_,
    hS.eigenvalues hn.symm (j i), ?_, ?_⟩⟩
  · have h1 := ((hS.eigenvectorBasis hn.symm).orthonormal.comp j hj).linearIndependent
    exact (h1.map' F.subtype F.ker_subtype).map' c.symm.toLinearMap c.symm.ker
  · obtain ⟨x, hx, h⟩ := (hS.eigenvectorBasis hn.symm (j i)).property
    have h1 : c.symm (hS.eigenvectorBasis hn.symm (j i)) = x := by
      rw [← h]
      exact c.symm_apply_apply x
    exact (congrArg (· ∈ L) h1).mpr hx
  · have h1 := congrArg Subtype.val (hS.apply_eigenvectorBasis hn.symm (j i))
    apply c.injective
    have h2 : c (T (c.symm (hS.eigenvectorBasis hn.symm (j i)))) =
      (S (hS.eigenvectorBasis hn.symm (j i)) : EuclideanSpace ℂ κ) := rfl
    rw [h2, h1, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  · refine (hS.eigenvalues_antitone hn.symm (?_ : j (Fin.last k) ≤ j i)).trans
      (hS.eigenvalue_le_of_trial_subspace hn.symm W' e hb' _
        (by rw [hW']; simp only [j, Fin.val_last]; omega))
    simp only [j, Fin.mk_le_mk, Fin.val_last]
    omega

end Finite

end ManyBody

end
