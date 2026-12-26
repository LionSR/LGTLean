/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LowEigenvectors

/-!
# The energy levels of a diagonal operator plus a bounded one

Let `H = d + T` on `ℓ²(X)` with a real function `d` and a bounded operator `T`, and let `K` be a
subspace. The `k`-th **level** of `H` on `K`, counting from `k = 0`, is

`inf_W sup_{w ∈ W} ⟨w, H w⟩ / ⟨w, w⟩`

over the subspaces `W` of `K` of dimension `k + 1` in the domain of `H` (`LGT.FluxTail.level`). The
difference to `ManyBody.minMaxValueOn` is the domain: here it is that of the self-adjoint operator
`H`, which unitary operators obtained from an expansion preserve, and there the finitely supported
functions.

* `LGT.FluxTail.exists_eigenvectors_level`: if `d` tends to infinity on the configurations that
  occur in `K`, and `H` preserves `K`, the levels are the eigenvalues of `H` on `K` in increasing
  order, with multiplicity.
* `LGT.FluxTail.le_level_of_orthogonal`, `LGT.FluxTail.level_le`: bounds from `k` vectors with a
  lower bound of the energy on their complement, and from `k + 1` trial vectors.
* `LGT.FluxTail.abs_level_sub_le`: **all levels at once**. If for every `η > 0` a unitary operator
  `U` that preserves `K` and the domain gives
  `|⟨ψ, H ψ⟩ - E ‖ψ‖² - ⟨U ψ, d U ψ⟩| ≤ s ⟨U ψ, d U ψ⟩ + η ‖ψ‖²`, with `s < 1` independent of `η`,
  then the levels `E_k` of `H` and `e_k` of `d` satisfy `|E_k - E_0 - e_k| ≤ s e_k` for every `k`,
  if `e_0 = 0`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.LocalCutoff LGT.UniformTrotter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d d' : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)}
  {B : ℕ → Set X} {S : Set X} {k : ℕ} {e : ℝ}

/-- **The bounds of the energy at level `k`**: the numbers `e` such that the energy is at most `e`
on the span of some `k + 1` linearly independent vectors of `K` in the domain. -/
def levelBounds (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (k : ℕ) :
    Set ℝ :=
  {e | ∃ a : Fin (k + 1) → ℓ²(X, ℂ), LinearIndependent ℂ a ∧ (∀ i, a i ∈ K) ∧
    ∀ w ∈ Submodule.span ℂ (Set.range a), ∃ z : ℓ²(X, ℂ),
      (∀ x, z x = d x * w x + T w x) ∧ (⟪w, z⟫_ℂ).re ≤ e * ‖w‖ ^ 2}

/-- **The `k`-th level of `d + T` on `K`**, counting from `k = 0`. If `K` has no `k + 1` independent
vectors in the domain it is `sInf ∅ = 0`. -/
def level (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (k : ℕ) : ℝ :=
  sInf (levelBounds K d T k)

/-- **A lower bound of a level**: the energy is at least `γ` on the vectors of `K` that are
orthogonal to `k` given vectors. -/
theorem le_of_mem_levelBounds {b : Fin k → ℓ²(X, ℂ)} {γ : ℝ}
    (hγ : ∀ w ∈ K, (∀ i, ⟪b i, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ), (∀ x, z x = d x * w x + T w x) →
      γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) (he : e ∈ levelBounds K d T k) : γ ≤ e := by
  obtain ⟨a, ha, haK, hae⟩ := he
  obtain ⟨w, hw, hw1, hwb⟩ := exists_mem_span_orthogonal ha b (by simp)
  obtain ⟨z, hz, hze⟩ := hae w hw
  have haS : Submodule.span ℂ (Set.range a) ≤ K := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact haK i
  have h1 := (hγ w (haS hw) hwb z hz).trans hze
  simpa [hw1] using h1

theorem le_level_of_orthogonal {b : Fin k → ℓ²(X, ℂ)} {γ : ℝ}
    (hγ : ∀ w ∈ K, (∀ i, ⟪b i, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ), (∀ x, z x = d x * w x + T w x) →
      γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) (hne : (levelBounds K d T k).Nonempty) : γ ≤ level K d T k :=
  le_csInf hne fun _ he ↦ le_of_mem_levelBounds hγ he

/-- The energies are bounded below by `m - ‖T‖` for a lower bound `m` of `d`. -/
theorem neg_norm_mul_le {m : ℝ} (hm : ∀ x, m ≤ d x) {w z : ℓ²(X, ℂ)}
    (hz : ∀ x, z x = d x * w x + T w x) : (m - ‖T‖) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
  have hdiag : ∀ x, (z - T w) x = d x * w x := fun x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
  have h1 : (⟪w, z⟫_ℂ).re = (⟪w, z - T w⟫_ℂ).re + (⟪w, T w⟫_ℂ).re := by
    rw [← Complex.add_re, ← inner_add_right, sub_add_cancel]
  have h2 : -(‖T‖ * ‖w‖ ^ 2) ≤ (⟪w, T w⟫_ℂ).re := by
    have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) w (T w)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg w))))).1
    linarith [h5, show ‖w‖ * (‖T‖ * ‖w‖) = ‖T‖ * ‖w‖ ^ 2 by ring]
  have h3 : m * ‖w‖ ^ 2 ≤ (⟪w, z - T w⟫_ℂ).re := by
    rw [← tsum_diag_eq_inner hdiag, ← tsum_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _))
      ((FluxTail.summable_norm_sq w).mul_left _) ?_
    refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) w (z - T w))).summable.congr fun x ↦ ?_
    rw [hdiag x, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1]
  linarith

theorem bddBelow_levelBounds {m : ℝ} (hm : ∀ x, m ≤ d x) : BddBelow (levelBounds K d T k) :=
  ⟨m - ‖T‖, fun _ he ↦ le_of_mem_levelBounds (b := fun _ ↦ 0)
    (fun _ _ _ _ hz ↦ neg_norm_mul_le hm hz) he⟩

/-- **An upper bound of a level** from `k + 1` trial vectors. -/
theorem level_le {m : ℝ} (hm : ∀ x, m ≤ d x) (he : e ∈ levelBounds K d T k) : level K d T k ≤ e :=
  csInf_le (bddBelow_levelBounds hm) he

/-- The domain does not depend on the bounded operator. -/
theorem levelBounds_nonempty (h : (levelBounds K d 0 k).Nonempty) :
    (levelBounds K d T k).Nonempty := by
  obtain ⟨e, a, ha, haK, hae⟩ := h
  refine ⟨e + ‖T‖, a, ha, haK, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, hze⟩ := hae w hw
  refine ⟨z + T w, fun x ↦ ?_, ?_⟩
  · rw [lp.coeFn_add, Pi.add_apply, hz]
    change (d x : ℂ) * w x + 0 + T w x = _
    rw [add_zero]
  · rw [inner_add_right, Complex.add_re]
    have h1 : (⟪w, T w⟫_ℂ).re ≤ ‖w‖ * (‖T‖ * ‖w‖) := (Complex.re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg w)))
    linarith [show ‖w‖ * (‖T‖ * ‖w‖) = ‖T‖ * ‖w‖ ^ 2 by ring]

/-- A space with `k + 1` independent vectors in the domain has `j + 1` for `j ≤ k`. -/
theorem levelBounds_nonempty_of_le {j : ℕ} (hjk : j ≤ k) (h : (levelBounds K d T k).Nonempty) :
    (levelBounds K d T j).Nonempty := by
  obtain ⟨e, a, ha, haK, hae⟩ := h
  have h1 : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
  refine ⟨e, fun i ↦ a (Fin.castLE h1 i), ha.comp _ (Fin.castLE_injective h1), fun i ↦ haK _,
    fun w hw ↦ hae w (Submodule.span_mono ?_ hw)⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨_, rfl⟩

/-- An orthonormal family of `k + 1` vectors of `K` in the domain gives a bound at level `k`. -/
theorem levelBounds_nonempty_of_orthonormal {a z : Fin (k + 1) → ℓ²(X, ℂ)} (ha : Orthonormal ℂ a)
    (haK : ∀ i, a i ∈ K) (hz : ∀ i x, z i x = d x * a i x) : (levelBounds K d 0 k).Nonempty := by
  refine ⟨∑ i, ‖z i‖, a, ha.linearIndependent, haK, fun w hw ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  refine ⟨∑ i, c i • z i, fun x ↦ ?_, ?_⟩
  · rw [lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    change _ = _ + (0 : ℂ)
    rw [add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * z i x = d x * (c i * a i x)
    rw [hz]
    ring
  · set w := ∑ i, c i • a i with hw'
    have hc : ∀ i, ‖c i‖ ≤ ‖w‖ := fun i ↦ by
      have h1 : ⟪a i, w⟫_ℂ = c i := ha.inner_right_fintype c i
      rw [← h1]
      simpa [ha.1 i] using norm_inner_le_norm (𝕜 := ℂ) (a i) w
    have h2 : ‖∑ i, c i • z i‖ ≤ ∑ i, ‖w‖ * ‖z i‖ :=
      norm_sum_le_of_le _ fun i _ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
    rw [← Finset.mul_sum] at h2
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc ‖w‖ * ‖∑ i, c i • z i‖ ≤ ‖w‖ * (‖w‖ * ∑ i, ‖z i‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring

/-- A further vector of `K` in the domain, orthogonal to `k` orthonormal eigenvectors, gives a bound
at level `k`. -/
theorem levelBounds_nonempty_of_eigen {Ψ : Fin k → ℓ²(X, ℂ)} {E : Fin k → ℝ}
    (hΨK : ∀ j, Ψ j ∈ K) (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ j x, d x * Ψ j x + T (Ψ j) x = E j * Ψ j x) {w z : ℓ²(X, ℂ)} (hw : w ∈ K)
    (hw0 : w ≠ 0) (hwΨ : ∀ j, ⟪Ψ j, w⟫_ℂ = 0) (hz : ∀ x, z x = d x * w x + T w x) :
    (levelBounds K d 0 k).Nonempty := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine levelBounds_nonempty_of_orthonormal
    (a := (Fin.snoc Ψ (((‖w‖⁻¹ : ℝ) : ℂ) • w) : Fin (k + 1) → ℓ²(X, ℂ)))
    (z := (Fin.snoc (fun j ↦ (E j : ℂ) • Ψ j - T (Ψ j))
      (((‖w‖⁻¹ : ℝ) : ℂ) • (z - T w)) : Fin (k + 1) → ℓ²(X, ℂ)))
    (orthonormal_snoc hΨ ?_ fun j ↦ ?_) (fun j ↦ ?_) fun j x ↦ ?_
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [inner_smul_right, hwΨ, mul_zero]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last]; exact K.smul_mem _ hw
    · rw [Fin.snoc_castSucc]; exact hΨK j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last, Fin.snoc_last]
      change ((‖w‖⁻¹ : ℝ) : ℂ) * (z x - T w x) = d x * (((‖w‖⁻¹ : ℝ) : ℂ) * w x)
      rw [hz]
      ring
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      change (E j : ℂ) * Ψ j x - T (Ψ j) x = d x * Ψ j x
      linear_combination -hE j x

/-! ### The levels are the eigenvalues -/

/-- `n` orthonormal eigenvectors whose energies are the first `n` levels, below all other energies.
-/
private structure IsLowFamily (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {n : ℕ} (Ψ : Fin n → ℓ²(X, ℂ)) : Prop where
  mem : ∀ j, Ψ j ∈ K
  orthonormal : Orthonormal ℂ Ψ
  eigen : ∀ (j : Fin n) (x), d x * Ψ j x + T (Ψ j) x = level K d T j * Ψ j x
  le_energy : ∀ j : Fin n, ∀ w ∈ K, (∀ i, ⟪Ψ i, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ),
    (∀ x, z x = d x * w x + T w x) → level K d T j * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re

private theorem IsLowFamily.exists_next [K.HasOrthogonalProjection] {m : ℝ} (hm : ∀ x, m ≤ d x)
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = d x)
    (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) {n : ℕ} {Ψ : Fin n → ℓ²(X, ℂ)} (h : IsLowFamily K d T Ψ)
    {v z : ℓ²(X, ℂ)} (hv : v ∈ K) (hv1 : ‖v‖ = 1) (hvΨ : ∀ j, ⟪Ψ j, v⟫_ℂ = 0)
    (hz : ∀ x, z x = d x * v x + T v x) :
    (∃ y, IsLowFamily K d T (Fin.snoc Ψ y : Fin (n + 1) → ℓ²(X, ℂ))) ∧
      ∀ w ∈ K, (∀ i, ⟪Ψ i, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ), (∀ x, z x = d x * w x + T w x) →
        level K d T n * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
  obtain ⟨y, E, hyK, hy1, hyE, hyΨ, hy⟩ := exists_eigenvector_orthogonal hd' hdd hKS hT hTK hdK hB
    hmono hex (E := fun j : Fin n ↦ level K d T j) h.mem h.orthonormal h.eigen hv hv1 hvΨ hz
  have hle : ∀ j : Fin n, level K d T j ≤ E := fun j ↦ by
    have h1 := h.le_energy j y hyK hyΨ ((E : ℂ) • y) fun x ↦ (hyE x).symm
    rwa [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq, hy1, one_pow, mul_one, mul_one] at h1
  have hON := orthonormal_snoc h.orthonormal hy1 hyΨ
  have hmem : ∀ j, (Fin.snoc Ψ y : Fin (n + 1) → ℓ²(X, ℂ)) j ∈ K := fun j ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]; exact h.mem j
  have hEB : E ∈ levelBounds K d T n := by
    refine ⟨_, hON.linearIndependent, hmem, fun w hw ↦ ?_⟩
    obtain ⟨z, -, h1, h2⟩ := exists_energy_le_of_mem_span (d := d) (T := T) (μ := E)
      (E := (Fin.snoc (fun j : Fin n ↦ level K d T j) E : Fin (n + 1) → ℝ)) hON (fun j x ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rw [Fin.snoc_last, Fin.snoc_last]; exact hyE x
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h.eigen j x) (fun j ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; exact hle j) hw
    exact ⟨z, h1, h2⟩
  have hE : level K d T n = E := le_antisymm (level_le hm hEB)
    (le_level_of_orthogonal (b := Ψ) (fun w hw h0 z hz ↦ hy w z hw h0 hz) ⟨E, hEB⟩)
  refine ⟨⟨y, hmem, hON, fun j x ↦ ?_, fun j w hw h0 z hz ↦ ?_⟩, fun w hw h0 z hz ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last, Fin.val_last, hE]; exact hyE x
    · rw [Fin.snoc_castSucc]; exact h.eigen j x
  · have h0' : ∀ i, ⟪Ψ i, w⟫_ℂ = 0 := fun i ↦ by
      have h1 := h0 i.castSucc
      rwa [Fin.snoc_castSucc] at h1
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.val_last, hE]; exact hy w z hw h0' hz
    · exact h.le_energy j w hw h0' z hz
  · rw [hE]; exact hy w z hw h0 hz

/-- **The levels are the eigenvalues.** Let `d` and `T` be as in
`LGT.FluxTail.exists_groundState_mem`, and let `K` contain `n` independent vectors in the domain
with finite energy. Then `H = d + T` has `n` orthonormal eigenvectors in `K` with the first `n`
levels as eigenvalues, and the energy is at least the next level on the vectors of `K` that are
orthogonal to them. -/
theorem exists_eigenvectors_level [K.HasOrthogonalProjection] {m : ℝ} (hm : ∀ x, m ≤ d x)
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = d x)
    (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) {n : ℕ} (hne : ∀ j < n, (levelBounds K d T j).Nonempty) :
    ∃ Ψ : Fin n → ℓ²(X, ℂ), (∀ j, Ψ j ∈ K) ∧ Orthonormal ℂ Ψ ∧
      (∀ (j : Fin n) x, d x * Ψ j x + T (Ψ j) x = level K d T j * Ψ j x) ∧
      ∀ w ∈ K, (∀ i, ⟪Ψ i, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ), (∀ x, z x = d x * w x + T w x) →
        level K d T n * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
  have key : ∃ Ψ : Fin n → ℓ²(X, ℂ), IsLowFamily K d T Ψ := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩,
        fun j ↦ j.elim0, fun j : Fin 0 ↦ j.elim0⟩
    | succ n ih =>
      obtain ⟨Ψ, hΨ⟩ := ih fun j hj ↦ hne j (hj.trans (Nat.lt_succ_self n))
      obtain ⟨e, a, ha, haK, hae⟩ := hne n (Nat.lt_succ_self n)
      obtain ⟨v, hv, hv1, hvΨ⟩ := exists_mem_span_orthogonal ha Ψ (by simp)
      obtain ⟨z, hz, -⟩ := hae v hv
      have haS : Submodule.span ℂ (Set.range a) ≤ K := Submodule.span_le.2 <| by
        rintro _ ⟨i, rfl⟩
        exact haK i
      obtain ⟨⟨y, hy⟩, -⟩ := hΨ.exists_next hm hd' hdd hKS hT hTK hdK hB hmono hex (haS hv) hv1
        hvΨ hz
      exact ⟨_, hy⟩
  obtain ⟨Ψ, hΨ⟩ := key
  refine ⟨Ψ, hΨ.mem, hΨ.orthonormal, hΨ.eigen, fun w hw h0 z hz ↦ ?_⟩
  by_cases hw0 : w = 0
  · rw [hw0]; simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine (hΨ.exists_next hm hd' hdd hKS hT hTK hdK hB hmono hex
    (v := ((‖w‖⁻¹ : ℝ) : ℂ) • w) (z := ((‖w‖⁻¹ : ℝ) : ℂ) • z) (K.smul_mem _ hw) ?_ (fun j ↦ ?_)
    fun x ↦ ?_).2 w hw h0 z hz
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [inner_smul_right, h0, mul_zero]
  · rw [map_smul]
    change ((‖w‖⁻¹ : ℝ) : ℂ) * z x = d x * (((‖w‖⁻¹ : ℝ) : ℂ) * w x) + ((‖w‖⁻¹ : ℝ) : ℂ) * T w x
    rw [hz]
    ring

/-! ### The levels of a diagonal operator with a band -/

/-- A vector without components of an energy below `γ` has an energy of at least `γ`. -/
theorem mul_norm_sq_le_of_forall {γ : ℝ} {w z : ℓ²(X, ℂ)}
    (hz : ∀ x, z x = d x * w x + (0 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) w x)
    (hw : ∀ x, w x ≠ 0 → γ ≤ d x) : γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
  have hz' : ∀ x, z x = d x * w x := fun x ↦ by simpa using hz x
  have hs : Summable fun x ↦ d x * ‖w x‖ ^ 2 := by
    refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) w z)).summable.congr fun x ↦ ?_
    rw [hz' x, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← tsum_diag_eq_inner hz', ← tsum_norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) ((FluxTail.summable_norm_sq w).mul_left _) hs
  by_cases h0 : w x = 0
  · rw [h0]; simp
  · exact mul_le_mul_of_nonneg_right (hw x h0) (sq_nonneg _)

/-- **The levels of a diagonal operator with a band.** Let `d ≥ 0`, let `v` be a vector of `K`
without energy, and let `u_i`, `i < m`, be vectors of `K` with the energy `ε ≥ 0`, all independent.
Let the energy be at least `ε` on the vectors of `K` orthogonal to `v`, and at least `γ` on those
orthogonal to `v` and to all `u_i`. Then `e_0 = 0`, `e_1 = … = e_m = ε` and `γ ≤ e_{m+1}`. -/
theorem level_of_band (hd : ∀ x, 0 ≤ d x) {v : ℓ²(X, ℂ)} {m : ℕ} {u : Fin m → ℓ²(X, ℂ)}
    {ε γ : ℝ} (hε : 0 ≤ ε) (hv : v ∈ K) (hu : ∀ i, u i ∈ K)
    (hli : LinearIndependent ℂ (Fin.cons v u : Fin (m + 1) → ℓ²(X, ℂ)))
    (hdv : ∀ x, (d x : ℂ) * v x = 0) (hdu : ∀ i x, (d x : ℂ) * u i x = ε * u i x)
    (h1 : ∀ w ∈ K, ⟪v, w⟫_ℂ = 0 → ∀ x, w x ≠ 0 → ε ≤ d x)
    (h2 : ∀ w ∈ K, ⟪v, w⟫_ℂ = 0 → (∀ i, ⟪u i, w⟫_ℂ = 0) → ∀ x, w x ≠ 0 → γ ≤ d x) :
    (∀ j ≤ m, (levelBounds K d 0 j).Nonempty) ∧ level K d 0 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ m → level K d 0 j = ε) ∧
      ((levelBounds K d 0 (m + 1)).Nonempty → γ ≤ level K d 0 (m + 1)) := by
  have hall : ∀ i, (Fin.cons v u : Fin (m + 1) → ℓ²(X, ℂ)) i ∈ K := fun i ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Fin.cons_zero]; exact hv
    · rw [Fin.cons_succ]; exact hu i
  -- the energies are zero or `ε`, so at most `ε`
  have hmem : ε ∈ levelBounds K d 0 m := by
    refine ⟨_, hli, hall, fun w hw ↦ ?_⟩
    have h3 : ∃ s : ℓ²(X, ℂ), ∃ c : ℂ, w = c • v + s ∧ ∀ x, (d x : ℂ) * s x = ε * s x := by
      rw [Fin.range_cons, Submodule.span_insert, Submodule.mem_sup] at hw
      obtain ⟨y, hy, s, hs, rfl⟩ := hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨s, c, rfl, fun x ↦ ?_⟩
      induction hs using Submodule.span_induction with
      | mem s hs => obtain ⟨i, rfl⟩ := hs; exact hdu i x
      | zero => simp
      | add s t _ _ hs ht =>
        rw [lp.coeFn_add, Pi.add_apply, mul_add, hs, ht, mul_add]
      | smul c s _ hs =>
        change (d x : ℂ) * (c * s x) = ε * (c * s x)
        linear_combination c * hs
    obtain ⟨s, c, rfl, hs⟩ := h3
    have hz : ∀ x, ((ε : ℂ) • s) x = d x * (c • v + s) x := fun x ↦ by
      change (ε : ℂ) * s x = d x * (c * v x + s x)
      rw [mul_add, hs]
      linear_combination -c * hdv x
    refine ⟨(ε : ℂ) • s, fun x ↦ by rw [hz]; simp, ?_⟩
    have hle : ∀ x, (c • v + s) x ≠ 0 → d x ≤ ε := fun x hx ↦ by
      by_contra hlt
      have h4 : s x = 0 := by
        have h5 : ((d x - ε : ℝ) : ℂ) * s x = 0 := by push_cast; linear_combination hs x
        exact (mul_eq_zero.1 h5).resolve_left
          (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (not_le.1 hlt).ne'))
      have h5 : v x = 0 := (mul_eq_zero.1 (hdv x)).resolve_left
        (Complex.ofReal_ne_zero.2 (hε.trans_lt (not_le.1 hlt)).ne')
      refine hx ?_
      change c * v x + s x = 0
      rw [h4, h5, mul_zero, add_zero]
    rw [← tsum_diag_eq_inner hz, ← tsum_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) ?_
      ((FluxTail.summable_norm_sq (c • v + s)).mul_left _)
    · by_cases h0 : (c • v + s) x = 0
      · rw [h0]; simp
      · exact mul_le_mul_of_nonneg_right (hle x h0) (sq_nonneg _)
    · refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (c • v + s)
        ((ε : ℂ) • s))).summable.congr fun x ↦ ?_
      rw [hz x, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  have hne : ∀ j ≤ m, (levelBounds K d 0 j).Nonempty := fun j hj ↦
    levelBounds_nonempty_of_le hj ⟨_, hmem⟩
  have hmono : ∀ j ≤ m, ε ∈ levelBounds K d 0 j := fun j hj ↦ by
    obtain ⟨a, ha, haK, hae⟩ := hmem
    have h3 : j + 1 ≤ m + 1 := Nat.succ_le_succ hj
    refine ⟨fun i ↦ a (Fin.castLE h3 i), ha.comp _ (Fin.castLE_injective h3), fun i ↦ haK _,
      fun w hw ↦ hae w (Submodule.span_mono ?_ hw)⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  refine ⟨hne, le_antisymm (level_le hd ?_) ?_, fun j hj1 hjm ↦
    le_antisymm (level_le hd (hmono j hjm)) ?_, fun hm ↦ ?_⟩
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have hv0 : v ≠ 0 := by simpa using hli.ne_zero 0
    refine ⟨fun _ ↦ v, LinearIndependent.of_subsingleton 0 hv0, fun _ ↦ hv, fun w hw ↦ ⟨0, ?_, ?_⟩⟩
    · rw [Set.range_const, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      intro x
      change (0 : ℂ) = d x * (c * v x) + 0
      linear_combination -c * hdv x
    · simp
  · exact le_level_of_orthogonal (b := fun _ ↦ 0)
      (fun w _ _ z hz ↦ mul_norm_sq_le_of_forall hz fun x _ ↦ hd x) (hne 0 (Nat.zero_le _))
  · exact le_level_of_orthogonal (b := fun _ ↦ v) (fun w hw h0 z hz ↦
      mul_norm_sq_le_of_forall hz (h1 w hw (h0 ⟨0, hj1⟩))) (hne j hjm)
  · refine le_level_of_orthogonal (b := (Fin.cons v u : Fin (m + 1) → ℓ²(X, ℂ)))
      (fun w hw h0 z hz ↦ mul_norm_sq_le_of_forall hz (h2 w hw ?_ fun i ↦ ?_)) hm
    · simpa using h0 0
    · simpa using h0 i.succ

/-! ### All levels at once -/

/-- **A transformation with a relative bound** of the energy: `U` is unitary, preserves `K` and the
domain, and `|⟨ψ, (d + T) ψ⟩ - E ‖ψ‖² - ⟨U ψ, d U ψ⟩| ≤ s ⟨U ψ, d U ψ⟩ + η ‖ψ‖²`. -/
structure IsRelativeTransform (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (E s η : ℝ) : Prop where
  /-- `U` is unitary. -/
  mem_unitary : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
  /-- `U` preserves the subspace. -/
  apply_mem : ∀ ψ ∈ K, U ψ ∈ K
  /-- The inverse of `U` preserves the subspace. -/
  star_apply_mem : ∀ ψ ∈ K, star U ψ ∈ K
  /-- The inverse of `U` preserves the domain. -/
  exists_star : ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) →
    ∃ φ' : ℓ²(X, ℂ), ∀ x, φ' x = d x * star U ψ x
  /-- `U` preserves the domain. -/
  exists_apply : ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) →
    ∃ φ' : ℓ²(X, ℂ), ∀ x, φ' x = d x * U ψ x
  /-- The relative bound. -/
  abs_sub_le : ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) →
    |(⟪ψ, φ + T ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, d x * ‖U ψ x‖ ^ 2| ≤
      s * ∑' x, d x * ‖U ψ x‖ ^ 2 + η * ‖ψ‖ ^ 2

namespace IsRelativeTransform

variable {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E s η : ℝ} (h : IsRelativeTransform K d T U E s η)

include h

private theorem apply_star (ψ : ℓ²(X, ℂ)) : U (star U ψ) = ψ :=
  DFunLike.congr_fun (Unitary.mem_iff.1 h.mem_unitary).2 ψ

private theorem star_apply (ψ : ℓ²(X, ℂ)) : star U (U ψ) = ψ :=
  DFunLike.congr_fun (Unitary.mem_iff.1 h.mem_unitary).1 ψ

private theorem norm_apply (ψ : ℓ²(X, ℂ)) : ‖U ψ‖ = ‖ψ‖ := by
  have h1 : ⟪U ψ, U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (h.star_apply ψ)
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]

private theorem norm_star_apply (ψ : ℓ²(X, ℂ)) : ‖star U ψ‖ = ‖ψ‖ := by
  rw [← h.norm_apply, h.apply_star]

omit h in
private theorem map_mem_span {n : ℕ} {a : Fin n → ℓ²(X, ℂ)} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {w : ℓ²(X, ℂ)} (hw : w ∈ Submodule.span ℂ (Set.range fun i ↦ A (a i))) :
    ∃ v ∈ Submodule.span ℂ (Set.range a), A v = w := by
  have h1 : Set.range (fun i ↦ A (a i)) = (A : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) '' Set.range a := by
    rw [← Set.range_comp]; rfl
  rw [h1, Submodule.span_image] at hw
  exact hw

/-- From the levels of `d` to those of `d + T`. -/
theorem add_mem_levelBounds (hs : 0 ≤ s) (he : e ∈ levelBounds K d 0 k) :
    E + (1 + s) * e + η ∈ levelBounds K d T k := by
  obtain ⟨a, ha, haK, hae⟩ := he
  refine ⟨fun i ↦ star U (a i), ?_, fun i ↦ h.star_apply_mem _ (haK i), fun w hw ↦ ?_⟩
  · refine ha.map' ((star U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ))
      (LinearMap.ker_eq_bot.2 fun x y hxy ↦ ?_)
    rw [← h.apply_star x, ← h.apply_star y]
    exact congrArg U hxy
  obtain ⟨v, hv, rfl⟩ := map_mem_span hw
  obtain ⟨z, hz, hze⟩ := hae v hv
  have hz' : ∀ x, z x = d x * v x := fun x ↦ by simpa using hz x
  obtain ⟨φ, hφ⟩ := h.exists_star v z hz'
  refine ⟨φ + T (star U v), fun x ↦ by rw [lp.coeFn_add, Pi.add_apply, hφ], ?_⟩
  have h1 := (abs_le.1 (h.abs_sub_le _ φ hφ)).2
  rw [h.apply_star, tsum_diag_eq_inner hz', h.norm_star_apply] at h1
  have h2 := mul_le_mul_of_nonneg_left hze (by linarith : 0 ≤ 1 + s)
  rw [h.norm_star_apply]
  linarith

/-- From the levels of `d + T` to those of `d`. -/
theorem div_mem_levelBounds (hs : s < 1) (he : e ∈ levelBounds K d T k) :
    (e - E + η) / (1 - s) ∈ levelBounds K d 0 k := by
  obtain ⟨a, ha, haK, hae⟩ := he
  refine ⟨fun i ↦ U (a i), ?_, fun i ↦ h.apply_mem _ (haK i), fun w hw ↦ ?_⟩
  · refine ha.map' (U : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) (LinearMap.ker_eq_bot.2 fun x y hxy ↦ ?_)
    rw [← h.star_apply x, ← h.star_apply y]
    exact congrArg (star U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) hxy
  obtain ⟨v, hv, rfl⟩ := map_mem_span hw
  obtain ⟨z, hz, hze⟩ := hae v hv
  have hz' : ∀ x, (z - T v) x = d x * v x := fun x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
  obtain ⟨φ, hφ⟩ := h.exists_apply v _ hz'
  refine ⟨φ, fun x ↦ by simpa using hφ x, ?_⟩
  have h1 := (abs_le.1 (h.abs_sub_le _ _ hz')).1
  rw [sub_add_cancel, tsum_diag_eq_inner hφ] at h1
  rw [h.norm_apply, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

end IsRelativeTransform

/-- If `d` vanishes on a vector of `K`, zero is a bound of its lowest level. -/
theorem zero_mem_levelBounds {v : ℓ²(X, ℂ)} (hv : v ∈ K) (hv0 : v ≠ 0)
    (hdv : ∀ x, (d x : ℂ) * v x = 0) : (0 : ℝ) ∈ levelBounds K d 0 0 := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨fun _ ↦ v, LinearIndependent.of_subsingleton 0 hv0, fun _ ↦ hv, fun w hw ↦ ⟨0, ?_, ?_⟩⟩
  · rw [Set.range_const, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    intro x
    change (0 : ℂ) = d x * (c * v x) + 0
    linear_combination -c * hdv x
  · simp

/-- **The lowest level of a transformed energy.** If `d ≥ 0` vanishes on a vector of `K`, the lowest
level of `d + T` is `E` up to the error `η`. -/
theorem IsRelativeTransform.abs_level_zero_sub_le {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E s η : ℝ}
    (hU : IsRelativeTransform K d T U E s η) (hd : ∀ x, 0 ≤ d x) (hs0 : 0 ≤ s) (hs : s < 1)
    {v : ℓ²(X, ℂ)} (hv : v ∈ K) (hv0 : v ≠ 0) (hdv : ∀ x, (d x : ℂ) * v x = 0) :
    |level K d T 0 - E| ≤ η := by
  have h00 := zero_mem_levelBounds hv hv0 hdv
  rw [abs_le]
  constructor
  · refine le_sub_iff_add_le'.2 (le_csInf ⟨_, hU.add_mem_levelBounds hs0 h00⟩ fun e he ↦ ?_)
    have h2 : 0 ≤ (e - E + η) / (1 - s) :=
      le_of_mem_levelBounds (b := fun _ ↦ 0) (fun w _ _ z hz ↦ by
        have h1 := neg_norm_mul_le hd hz
        rwa [norm_zero, sub_zero] at h1) (hU.div_mem_levelBounds hs he)
    rw [le_div_iff₀ (by linarith), zero_mul] at h2
    linarith
  · have := level_le hd (hU.add_mem_levelBounds hs0 h00)
    linarith

/-- **All levels at once.** Let `d ≥ 0` vanish on a vector of `K`, and suppose that for every
`η > 0` there is a transformation of `d + T` with the relative bound `s < 1` and the error `η`. Then
`|E_k - E_0 - e_k| ≤ s e_k` for every `k`, for the levels `E_k` of `d + T` and `e_k` of `d`. -/
theorem abs_level_sub_le (hd : ∀ x, 0 ≤ d x) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1)
    (h : ∀ η : ℝ, 0 < η → ∃ U E, IsRelativeTransform K d T U E s η) {v : ℓ²(X, ℂ)} (hv : v ∈ K)
    (hv0 : v ≠ 0) (hdv : ∀ x, (d x : ℂ) * v x = 0) (hne : (levelBounds K d 0 k).Nonempty) :
    |level K d T k - level K d T 0 - level K d 0 k| ≤ s * level K d 0 k := by
  have h00 := zero_mem_levelBounds hv hv0 hdv
  have key : ∀ η : ℝ, 0 < η →
      level K d T k - level K d T 0 ≤ (1 + s) * level K d 0 k + η ∧
        (1 - s) * level K d 0 k - η ≤ level K d T k - level K d T 0 := by
    intro η hη
    obtain ⟨U, E, hU⟩ := h (η / 2) (by positivity)
    obtain ⟨h2, h1⟩ := abs_le.1 (hU.abs_level_zero_sub_le hd hs0 hs hv hv0 hdv)
    have h3 : (level K d T k - E - η / 2) / (1 + s) ≤ level K d 0 k :=
      le_csInf hne fun e he ↦ by
        rw [div_le_iff₀ (by linarith)]
        have := level_le hd (hU.add_mem_levelBounds hs0 he)
        linarith
    have h4 : E + (1 - s) * level K d 0 k - η / 2 ≤ level K d T k := by
      obtain ⟨e₀, he₀⟩ := hne
      refine le_csInf ⟨_, hU.add_mem_levelBounds hs0 he₀⟩ fun e he ↦ ?_
      have h5 := level_le hd (hU.div_mem_levelBounds hs he)
      rw [le_div_iff₀ (by linarith)] at h5
      linarith
    rw [div_le_iff₀ (by linarith)] at h3
    constructor <;> linarith
  rw [abs_le]
  constructor
  · have h1 : (1 - s) * level K d 0 k ≤ level K d T k - level K d T 0 :=
      le_of_forall_pos_le_add fun η hη ↦ by linarith [(key η hη).2]
    linarith
  · have h1 : level K d T k - level K d T 0 ≤ (1 + s) * level K d 0 k :=
      le_of_forall_pos_le_add fun η hη ↦ (key η hη).1
    linarith

end FluxTail

end LGT

end
