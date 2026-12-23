/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import QICLean.Spectral.Eigenvalue.PositiveRayleighEigenvalue

/-!
# Min–max levels of a symmetric operator

For a linear map `T` on a complex inner product space of any dimension, `LGT.Feshbach.level T k`
is the `k`-th min–max value (Courant–Fischer), counted from below: the infimum of the `c` for
which the quadratic form of `T` is at most `c ‖x‖²` on a subspace of dimension greater than `k`.
For a self-adjoint operator bounded below on a Hilbert space these are the eigenvalues below the
essential spectrum, repeated with multiplicity and in increasing order, until its bottom is
reached; in finite dimension they are all the eigenvalues
(`LGT.Feshbach.level_eq_eigenvalues`).

Levels of operators on different spaces are compared by linear maps of the spaces
(`LGT.Feshbach.level_le_of_map`): if `L : F → E` carries every vector of energy at most `c` to a
nonzero vector of energy at most `c'`, then `level S k ≤ c'` as soon as `level T k < c`. This is
the form in which `LGT.Feshbach` compares a Hamiltonian with its effective Hamiltonians, with
multiplicities and without an assumption on the dimension.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Eigenvalue/`).

Source: the variational principle is standard, R. Bhatia, *Matrix Analysis*, Cor. III.1.2.

## Main results

* `LGT.Feshbach.level_le`, `LGT.Feshbach.le_level` — upper and lower bounds by trial subspaces.
* `LGT.Feshbach.level_le_of_map` — comparison of levels on different spaces.
* `LGT.Feshbach.level_eq_eigenvalues` — the levels in finite dimension.
* `LGT.Feshbach.exists_hasEigenvalue_abs_sub_le` — an approximate eigenvalue of a symmetric
  operator is close to an eigenvalue.
-/

namespace LGT

namespace Feshbach

open Module.End Submodule

open scoped InnerProductSpace

section Level

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- **The `k`-th min–max level** of `T`, counted from below: the infimum of the `c` such that
`Re ⟨x, T x⟩ ≤ c ‖x‖²` on a subspace of dimension greater than `k`. -/
noncomputable def level (T : F →ₗ[ℂ] F) (k : ℕ) : ℝ :=
  sInf {c | ∃ W : Submodule ℂ F, k < Module.finrank ℂ W ∧
    ∀ x ∈ W, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2}

variable {T : F →ₗ[ℂ] F} {S : E →ₗ[ℂ] E} {k : ℕ} {b c : ℝ}

/-- `|Re ⟨x, A x⟩| ≤ a ‖x‖²` when `‖A x‖ ≤ a ‖x‖`. -/
theorem abs_re_inner_apply_le {A : F →ₗ[ℂ] F} {a : ℝ} {x : F} (hA : ‖A x‖ ≤ a * ‖x‖) :
    |RCLike.re ⟪x, A x⟫_ℂ| ≤ a * ‖x‖ ^ 2 :=
  (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) x (A x)).trans
    ((mul_le_mul_of_nonneg_left hA (norm_nonneg x)).trans_eq (by ring)))

/-- **Upper bound by a trial subspace.** -/
theorem level_le (hb : ∀ x, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) {W : Submodule ℂ F}
    (hW : k < Module.finrank ℂ W) (h : ∀ x ∈ W, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2) :
    level T k ≤ c := by
  refine csInf_le ⟨b, ?_⟩ ⟨W, hW, h⟩
  rintro c' ⟨W', hW', h'⟩
  have : Nontrivial W' := Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.zero_lt_of_lt hW')
  obtain ⟨x, hx⟩ := exists_ne (0 : W')
  exact le_of_mul_le_mul_right ((hb x).trans (h' x x.property))
    (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (Subtype.ext h0)))

/-- A subspace of positive finite dimension is a trial subspace for some bound. -/
private theorem nonempty_bounds (T : F →ₗ[ℂ] F) (hk : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W) :
    {c | ∃ W : Submodule ℂ F, k < Module.finrank ℂ W ∧
      ∀ x ∈ W, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2}.Nonempty := by
  obtain ⟨W, hW⟩ := hk
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hW)
  refine ⟨‖LinearMap.toContinuousLinearMap (T ∘ₗ W.subtype)‖, W, hW, fun x hx ↦ ?_⟩
  exact (le_abs_self _).trans (abs_re_inner_apply_le
    ((LinearMap.toContinuousLinearMap (T ∘ₗ W.subtype)).le_opNorm ⟨x, hx⟩))

/-- **Trial subspaces above a level**: if `level T k < c`, the form of `T` is at most `c ‖x‖²` on
a subspace of dimension greater than `k`. -/
theorem exists_of_level_lt (hk : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W)
    (hc : level T k < c) : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W ∧
      ∀ x ∈ W, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2 := by
  obtain ⟨c', ⟨W, hW, h⟩, hc'⟩ := exists_lt_of_csInf_lt (nonempty_bounds T hk) hc
  exact ⟨W, hW, fun x hx ↦ (h x hx).trans (mul_le_mul_of_nonneg_right hc'.le (sq_nonneg _))⟩

/-- **Lower bound**: if every subspace of dimension greater than `k` contains a nonzero vector
with energy at least `c`, then `c ≤ level T k`. -/
theorem le_level (hk : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W)
    (h : ∀ W : Submodule ℂ F, k < Module.finrank ℂ W →
      ∃ x ∈ W, x ≠ 0 ∧ c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) : c ≤ level T k := by
  refine le_csInf (nonempty_bounds T hk) ?_
  rintro c' ⟨W, hW, h'⟩
  obtain ⟨x, hx, hx0, hc⟩ := h W hW
  exact le_of_mul_le_mul_right (hc.trans (h' x hx)) (sq_pos_of_pos (norm_pos_iff.mpr hx0))

/-- A form bounded below by `b ‖x‖²` has levels at least `b`. -/
theorem le_level_of_forall (hk : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W)
    (hb : ∀ x, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) : b ≤ level T k :=
  le_level hk fun W hW ↦ by
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.zero_lt_of_lt hW)
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    exact ⟨x, x.property, fun h ↦ hx (Subtype.ext h), hb x⟩

/-- An injective image of a subspace of dimension greater than `k`. -/
theorem lt_finrank_map {W : Submodule ℂ F} (hW : k < Module.finrank ℂ W) (L : F →ₗ[ℂ] E)
    (hL : ∀ x ∈ W, L x = 0 → x = 0) : k < Module.finrank ℂ (W.map L) := by
  have hinj : Function.Injective (L.domRestrict W) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (hL x x.property hx)
  rwa [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]

/-- **Comparison of levels on different spaces.** Let the form of `S` be bounded below, and let
`L : F → E` carry every nonzero `x` with `⟨x, T x⟩ ≤ c ‖x‖²` to a nonzero vector with
`⟨L x, S L x⟩ ≤ c' ‖L x‖²`. If `level T k < c` then `level S k ≤ c'`. -/
theorem level_le_of_map (hb : ∀ x, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, S x⟫_ℂ)
    (hk : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W) (hc : level T k < c) (L : F →ₗ[ℂ] E)
    {c' : ℝ} (h : ∀ x, x ≠ 0 → RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2 →
      L x ≠ 0 ∧ RCLike.re ⟪L x, S (L x)⟫_ℂ ≤ c' * ‖L x‖ ^ 2) : level S k ≤ c' := by
  obtain ⟨W, hW, hWc⟩ := exists_of_level_lt hk hc
  refine level_le hb (lt_finrank_map hW L fun x hx h0 ↦ ?_) ?_
  · by_contra hx0
    exact (h x hx0 (hWc x hx)).1 h0
  · rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · exact (h x hx0 (hWc x hx)).2

/-- The hypothesis on `k` in finite dimension. -/
theorem exists_lt_finrank (hk : k < Module.finrank ℂ F) :
    ∃ W : Submodule ℂ F, k < Module.finrank ℂ W :=
  ⟨⊤, by rwa [finrank_top]⟩

/-- The trial subspaces of a subspace are trial subspaces. -/
theorem exists_lt_finrank_of_submodule {K : Submodule ℂ F}
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) :
    ∃ W : Submodule ℂ F, k < Module.finrank ℂ W := by
  obtain ⟨W, hW⟩ := hk
  exact ⟨W.map K.subtype, lt_finrank_map hW K.subtype fun x _ h ↦ Subtype.ext h⟩

/-- **A form bounded by `c` on `K`** has its levels below the dimension of `K` at most `c`. -/
theorem level_le_of_forall_mem {K : Submodule ℂ F} (hb : ∀ x, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ)
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W)
    (h : ∀ x ∈ K, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2) : level T k ≤ c := by
  obtain ⟨W, hW⟩ := hk
  refine level_le hb (lt_finrank_map hW K.subtype fun x _ h ↦ Subtype.ext h) ?_
  rintro _ ⟨x, -, rfl⟩
  exact h x x.property

/-- **A form at least `c` on `Kᗮ`** has its levels from the dimension of `K` on at least `c`: a
subspace of dimension greater than that of `K` contains a nonzero vector of `Kᗮ`. -/
theorem le_level_of_finrank_le {K : Submodule ℂ F} [FiniteDimensional ℂ K]
    (hK : Module.finrank ℂ K ≤ k) (hk : ∃ W : Submodule ℂ F, k < Module.finrank ℂ W)
    (h : ∀ x ∈ Kᗮ, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) : c ≤ level T k := by
  refine le_level hk fun W hW ↦ ?_
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hW)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (K.orthogonalProjectionOnto : F →ₗ[ℂ] K) ∘ₗ W.subtype) (hK.trans_lt hW))
  exact ⟨x, x.property, fun h0 ↦ hx0 (Subtype.ext h0),
    h x (K.starProjection_apply_eq_zero_iff.mp (congrArg Subtype.val hx))⟩

/-- **From bounds at every `c` above a level to a bound at the level.** -/
theorem le_of_eventually_nhdsGT {f : ℝ → ℝ} (hf : Continuous f) {a l : ℝ}
    (h : ∀ᶠ c in nhdsWithin a (Set.Ioi a), l ≤ f c) : l ≤ f a :=
  ge_of_tendsto ((hf.tendsto a).mono_left nhdsWithin_le_nhds) h

end Level

section FiniteDimensional

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {T : F →ₗ[ℂ] F} {n : ℕ}

omit [FiniteDimensional ℂ F] in
private theorem finrank_span_image (b : OrthonormalBasis (Fin n) ℂ F) (S : Set (Fin n)) :
    Module.finrank ℂ (span ℂ (b '' S)) = Nat.card S := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (b.toBasis '' S) := ((Set.toFinite S).image b.toBasis).fintype
  rw [← b.coe_toBasis, Nat.card_eq_fintype_card,
    finrank_span_set_eq_card (b.toBasis.linearIndepOn S).id_image]
  simpa only [Set.toFinset_card] using
    (Fintype.card_congr (Equiv.Set.image b.toBasis S b.toBasis.injective)).symm

/-- The span of the eigenvectors `b_j`, `j ≥ i`, of a symmetric operator has dimension `n - i`. -/
theorem finrank_span_eigenvectorBasis_Ici (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) :
    Module.finrank ℂ (span ℂ (hT.eigenvectorBasis hn '' Set.Ici i)) = n - i := by
  rw [finrank_span_image]
  simp

/-- The span of the eigenvectors `b_j`, `j ≤ i`, of a symmetric operator has dimension `i + 1`. -/
theorem finrank_span_eigenvectorBasis_Iic (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) :
    Module.finrank ℂ (span ℂ (hT.eigenvectorBasis hn '' Set.Iic i)) = i + 1 := by
  rw [finrank_span_image]
  simp

/-- On the span of the eigenvectors `b_j`, `j ≥ i` (eigenvalues sorted decreasingly), the
quadratic form is at most `λ_i ‖x‖²`. -/
theorem re_inner_apply_le_of_mem_span_Ici (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) {x : F} (hx : x ∈ span ℂ (hT.eigenvectorBasis hn '' Set.Ici i)) :
    RCLike.re ⟪x, T x⟫_ℂ ≤ hT.eigenvalues hn i * ‖x‖ ^ 2 := by
  have hP : span ℂ (hT.eigenvectorBasis hn '' Set.Ici i) ≤
      spectralSpanLE (hT.eigenvectorBasis hn) (hT.eigenvalues hn) (hT.eigenvalues hn i) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact subset_span ⟨j, hT.eigenvalues_antitone hn hj, rfl⟩
  exact re_inner_apply_le_of_mem_spectralSpanLE _ _ T (hT.apply_eigenvectorBasis hn) _ (hP hx)

/-- On the span of the eigenvectors `b_j`, `j ≤ i` (eigenvalues sorted decreasingly), the
quadratic form is at least `λ_i ‖x‖²`. -/
theorem le_re_inner_apply_of_mem_span_Iic (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) {x : F} (hx : x ∈ span ℂ (hT.eigenvectorBasis hn '' Set.Iic i)) :
    hT.eigenvalues hn i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  have hneg (j : Fin n) : (-T) (hT.eigenvectorBasis hn j) =
      ((-hT.eigenvalues hn j : ℝ) : ℂ) • hT.eigenvectorBasis hn j := by
    have h : T (hT.eigenvectorBasis hn j) =
        ((hT.eigenvalues hn j : ℝ) : ℂ) • hT.eigenvectorBasis hn j :=
      hT.apply_eigenvectorBasis hn j
    change -(T _) = _
    rw [h, Complex.ofReal_neg, neg_smul]
  have hP : span ℂ (hT.eigenvectorBasis hn '' Set.Iic i) ≤
      spectralSpanLE (hT.eigenvectorBasis hn) (fun j ↦ -hT.eigenvalues hn j)
        (-hT.eigenvalues hn i) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact subset_span ⟨j, neg_le_neg (hT.eigenvalues_antitone hn hj), rfl⟩
  have h := re_inner_apply_le_of_mem_spectralSpanLE _ _ (-T) hneg _ (hP hx)
  simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_mul, neg_le_neg_iff] at h
  exact h

/-- **In finite dimension the levels are the eigenvalues**: the `(n - 1 - i)`-th level is the
`i`-th eigenvalue in decreasing order. -/
theorem level_eq_eigenvalues (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n) (i : Fin n) :
    level T (n - 1 - i) = hT.eigenvalues hn i := by
  have hi := i.isLt
  have hb : ∀ x, -‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ :=
    fun x ↦ by
      have := (abs_le.mp (abs_re_inner_apply_le
        ((LinearMap.toContinuousLinearMap T).le_opNorm x))).1
      rwa [neg_mul]
  apply le_antisymm
  · exact level_le hb (by rw [finrank_span_eigenvectorBasis_Ici hT hn i]; omega)
      fun x hx ↦ re_inner_apply_le_of_mem_span_Ici hT hn i hx
  · refine le_level (exists_lt_finrank (by omega)) fun W hW ↦ ?_
    have hnd : ¬ Disjoint (span ℂ (hT.eigenvectorBasis hn '' Set.Iic i)) W := fun hd ↦ by
      have := finrank_add_finrank_le_of_disjoint hd
      rw [finrank_span_eigenvectorBasis_Iic hT hn i, hn] at this
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ hnd (disjoint_iff.mpr h)
    exact ⟨x, hx.2, hx0, le_re_inner_apply_of_mem_span_Iic hT hn i hx.1⟩

/-- The eigenvalues as levels, with the positions counted from the bottom of a space of dimension
`m`: the `(n - m + j)`-th eigenvalue is the `(m - 1 - j)`-th level. -/
theorem eigenvalues_eq_level (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n) {m : ℕ}
    (hmn : m ≤ n) {i : Fin n} {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    hT.eigenvalues hn i = level T (m - 1 - j) := by
  have := j.isLt
  rw [← level_eq_eigenvalues hT hn i, show n - 1 - (i : ℕ) = m - 1 - j by omega]

/-- Every level below the dimension is an eigenvalue. -/
theorem hasEigenvalue_level (hT : T.IsSymmetric) {k : ℕ} (hk : k < Module.finrank ℂ F) :
    HasEigenvalue T (level T k : ℂ) := by
  have h := level_eq_eigenvalues hT rfl ⟨Module.finrank ℂ F - 1 - k, by omega⟩
  rw [show Module.finrank ℂ F - 1 - (Module.finrank ℂ F - 1 - k) = k by omega] at h
  rw [h]
  exact hT.hasEigenvalue_eigenvalues rfl _

/-- Every eigenvalue is a level. -/
theorem exists_level_eq (hT : T.IsSymmetric) {μ : ℝ} (hμ : HasEigenvalue T (μ : ℂ)) :
    ∃ k < Module.finrank ℂ F, level T k = μ := by
  obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq rfl hμ
  have := i.isLt
  exact ⟨_, by omega, (level_eq_eigenvalues hT rfl i).trans (RCLike.ofReal_injective hi)⟩

/-- **The sorted eigenvalues of `c - b T`**: if `S = c - b T` with `T` symmetric and `b ≥ 0`
real, the `k`-th eigenvalue of `S` (sorted decreasingly) is `c - b ν` with `ν` the
`(m - 1 - k)`-th eigenvalue of `T`. -/
theorem eigenvalues_eq_sub_mul_eigenvalues_rev {S : F →ₗ[ℂ] F} (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) {c b : ℝ} (hb : 0 ≤ b) (hST : S = (c : ℂ) • 1 - (b : ℂ) • T)
    (hn : Module.finrank ℂ F = n) (k : Fin n) :
    hS.eigenvalues hn k = c - b * hT.eigenvalues hn k.rev := by
  have hform : ∀ x, RCLike.re ⟪x, S x⟫_ℂ = c * ‖x‖ ^ 2 - b * RCLike.re ⟪x, T x⟫_ℂ := by
    intro x
    rw [hST, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_sub]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  have hrev : ((k.rev : Fin n) : ℕ) = n - (k + 1) := Fin.val_rev k
  have hk := k.isLt
  apply le_antisymm
  · refine hS.eigenvalue_le_of_trial_subspace hn
      (span ℂ (hT.eigenvectorBasis hn '' Set.Iic k.rev)) _ (fun x hx ↦ ?_) k
      (by rw [finrank_span_eigenvectorBasis_Iic hT hn]; omega)
    have h := le_re_inner_apply_of_mem_span_Iic hT hn k.rev hx
    change RCLike.re ⟪x, S x⟫_ℂ ≤ _
    rw [hform]
    nlinarith [mul_le_mul_of_nonneg_left h hb]
  · rw [← level_eq_eigenvalues hS hn k]
    refine le_level (exists_lt_finrank (by omega)) fun W hW ↦ ?_
    have hnd : ¬ Disjoint (span ℂ (hT.eigenvectorBasis hn '' Set.Ici k.rev)) W := fun hd ↦ by
      have := finrank_add_finrank_le_of_disjoint hd
      rw [finrank_span_eigenvectorBasis_Ici hT hn, hn] at this
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ hnd (disjoint_iff.mpr h)
    have h := re_inner_apply_le_of_mem_span_Ici hT hn k.rev hx.1
    refine ⟨x, hx.2, hx0, ?_⟩
    rw [hform]
    nlinarith [mul_le_mul_of_nonneg_left h hb]

/-- **The sorted eigenvalues of `c + S`** are those of `S` shifted by `c`. -/
theorem eigenvalues_eq_add_eigenvalues {S : F →ₗ[ℂ] F} (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) {c : ℝ} (hTS : T = (c : ℂ) • 1 + S) (hn : Module.finrank ℂ F = n)
    (k : Fin n) : hT.eigenvalues hn k = c + hS.eigenvalues hn k := by
  have hS' : ((-1 : ℂ) • S).IsSymmetric := hS.smul (by simp)
  rw [eigenvalues_eq_sub_mul_eigenvalues_rev hT hS' (c := c) (b := 1) zero_le_one
      (by rw [hTS]; ext x; simp) hn k,
    eigenvalues_eq_sub_mul_eigenvalues_rev hS' hS (c := 0) (b := 1) zero_le_one
      (by ext x; simp) hn k.rev, Fin.rev_rev]
  ring

/-- **The sorted eigenvalues of `b T`** for `b ≥ 0` are `b` times those of `T`. -/
theorem eigenvalues_smul_of_nonneg {S : F →ₗ[ℂ] F} (hS : S.IsSymmetric) (hT : T.IsSymmetric) {b : ℝ}
    (hb : 0 ≤ b) (hST : S = (b : ℂ) • T) (hn : Module.finrank ℂ F = n) (k : Fin n) :
    hS.eigenvalues hn k = b * hT.eigenvalues hn k := by
  have hT' : (-T).IsSymmetric := fun x y ↦ by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT x y]
  have h1 := eigenvalues_eq_sub_mul_eigenvalues_rev hS hT' (c := 0) hb (by rw [hST]; simp) hn k
  have h2 := eigenvalues_eq_sub_mul_eigenvalues_rev hT' hT (c := 0) (b := 1) zero_le_one
    (by simp) hn k.rev
  rw [h1, h2, Fin.rev_rev]
  ring

/-- **An approximate eigenvalue of a symmetric operator is close to an eigenvalue**: on a
finite-dimensional space, if `‖T φ - z φ‖ ≤ ε ‖φ‖` with `φ ≠ 0`, then `T` has an eigenvalue `μ`
with `|z - μ| ≤ ε` (the residual bound `dist(z, spec T) ≤ ‖(T - z) φ‖ / ‖φ‖`). -/
theorem exists_hasEigenvalue_abs_sub_le (hT : T.IsSymmetric) {z ε : ℝ} {φ : F} (hφ : φ ≠ 0)
    (h : ‖T φ - (z : ℂ) • φ‖ ≤ ε * ‖φ‖) : ∃ μ : ℝ, HasEigenvalue T μ ∧ |z - μ| ≤ ε := by
  set b := hT.eigenvectorBasis rfl
  set μ := hT.eigenvalues rfl
  have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hpos
  by_contra! hne
  have hlt : ∀ i, ε < |z - μ i| := fun i ↦ hne _ (hT.hasEigenvalue_eigenvalues rfl i)
  have hb : ∀ i, T (b i) = ((μ i : ℝ) : ℂ) • b i := hT.apply_eigenvectorBasis rfl
  have hnorm : ‖φ‖ ^ 2 = ∑ i, ‖b.repr φ i‖ ^ 2 := by
    rw [← b.repr.norm_map φ, EuclideanSpace.norm_sq_eq]
  have hres : ‖T φ - (z : ℂ) • φ‖ ^ 2 = ∑ i, |z - μ i| ^ 2 * ‖b.repr φ i‖ ^ 2 := by
    rw [show T φ - (z : ℂ) • φ = _ from b.sub_smul_eq_repr_symm_of_eigen μ hb z φ,
      b.norm_sq_repr_symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, mul_pow, abs_sub_comm]
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < ‖b.repr φ i‖ ^ 2 := by
    refine Finset.exists_lt_of_sum_lt (f := fun _ ↦ (0 : ℝ)) ?_
    rw [Finset.sum_const_zero, ← hnorm]
    positivity
  have h1 : ε ^ 2 * ‖φ‖ ^ 2 < ‖T φ - (z : ℂ) • φ‖ ^ 2 := by
    rw [hres, hnorm, Finset.mul_sum]
    have hsq : ∀ i, ε ^ 2 < |z - μ i| ^ 2 := fun i ↦ pow_lt_pow_left₀ (hlt i) hε two_ne_zero
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hsq i).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right (hsq i) hi⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h2
  linarith

end FiniteDimensional

end Feshbach

end LGT
