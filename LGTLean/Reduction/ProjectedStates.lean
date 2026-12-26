/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandCovariance

/-!
# The projections of localized vectors on a band

Let a band have the orthonormal basis `Φ_i`, in which `H = d + T` has the matrix `t` with
`|t_{ij} - ε δ_{ij}| ≤ K e^{-κ ρ(i, j)}`, and let `g_i` be vectors with
`|⟨Φ_j, g_i⟩ - ζ δ_{ij}| ≤ η e^{-κ ρ(j, i)}`. Then the projections `g'_i` of the `g_i` on the band
have scalar products `|⟨g'_i, g'_j⟩ - |ζ|² δ_{ij}| ≤ 3 η e^{-κ ρ(i, j) / 2}`, and
`|⟨g'_i, (H - ε) g'_j⟩| ≤ 3 K e^{-κ ρ(i, j) / 2}` (`LGT.hasLocalizedProjections`). Neither statement
depends on the choice of the basis. No gauge theory is mentioned.
-/

open Finset
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {ι : Type*} [Fintype ι] {ρ : ι → ι → ℝ} {κ N : ℝ}

/-- **The product of two matrices that decay**, the second one with half of the rate. -/
theorem norm_sum_mul_le_of_decay (hρ0 : ∀ i j, 0 ≤ ρ i j) (hρt : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hκ : 0 ≤ κ) (hN : ∀ i, ∑ j, Real.exp (-(κ / 2 * ρ i j)) ≤ N) {X Y : ι → ι → ℂ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hX : ∀ i j, ‖X i j‖ ≤ p * Real.exp (-(κ * ρ i j)))
    (hY : ∀ i j, ‖Y i j‖ ≤ q * Real.exp (-(κ / 2 * ρ i j))) (i j : ι) :
    ‖∑ k, X i k * Y k j‖ ≤ N * p * q * Real.exp (-(κ / 2 * ρ i j)) := by
  calc _ ≤ ∑ k, p * q * Real.exp (-(κ / 2 * ρ i j)) * Real.exp (-(κ / 2 * ρ i k)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul]
        refine (mul_le_mul (hX i k) (hY k j) (norm_nonneg _) (by positivity)).trans ?_
        have h1 : Real.exp (-(κ * ρ i k)) * Real.exp (-(κ / 2 * ρ k j)) ≤
            Real.exp (-(κ / 2 * ρ i j)) * Real.exp (-(κ / 2 * ρ i k)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h2 := mul_le_mul_of_nonneg_left (hρt i k j) (by positivity : 0 ≤ κ / 2)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp hq)
        refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_)) <;> ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans (le_of_eq (by ring))

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **Localized projections on a band `W`** of `H = d + T`: the vectors `g_i` have projections
`g'_i` on `W`, with `y_i = (H - ε) g'_i ∈ W`, and there is a number `ζ` with `1/2 ≤ |ζ|` such that
`|⟨g'_i, g'_j⟩ - |ζ|² δ_{ij}| ≤ η e^{-r ρ(i, j)}` and `|⟨g'_i, y_j⟩| ≤ K e^{-r ρ(i, j)}`. -/
def HasLocalizedProjections {ι : Type*} [DecidableEq ι] (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (ρ : ι → ι → ℝ) (r : ℝ) (W : Submodule ℂ ℓ²(X, ℂ)) (g : ι → ℓ²(X, ℂ)) (ε : ℂ) (η K : ℝ) :
    Prop :=
  ∃ (ζ : ℂ) (g' y : ι → ℓ²(X, ℂ)), 1 / 2 ≤ ‖ζ‖ ∧ (∀ i, g' i ∈ W) ∧ (∀ i, y i ∈ W) ∧
    (∀ i, ∀ w ∈ W, ⟪w, g i - g' i⟫_ℂ = 0) ∧
    (∀ i x, y i x = (d x : ℂ) * g' i x + T (g' i) x - ε * g' i x) ∧
    (∀ i j, ‖⟪g' i, g' j⟫_ℂ - if i = j then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
      η * Real.exp (-(r * ρ i j))) ∧
    ∀ i j, ‖⟪g' i, y j⟫_ℂ‖ ≤ K * Real.exp (-(r * ρ i j))

/-- **The projections on a band** are localized, if the vectors and the matrix of `H` are. -/
theorem hasLocalizedProjections [DecidableEq ι] (hρ0 : ∀ i j, 0 ≤ ρ i j)
    (hρs : ∀ i j, ρ i j = ρ j i) (hρt : ∀ i j k, ρ i k ≤ ρ i j + ρ j k) (hκ : 0 ≤ κ)
    (hN : ∀ i, ∑ j, Real.exp (-(κ / 2 * ρ i j)) ≤ N) {Φ g : ι → ℓ²(X, ℂ)}
    (hΦ : Orthonormal ℂ Φ) {t : Matrix ι ι ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x) {ε : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (htε : ∀ i j, ‖t i j - if i = j then ε else 0‖ ≤ K * Real.exp (-(κ * ρ i j))) {ζ : ℂ} {η : ℝ}
    (hζ' : 1 / 2 ≤ ‖ζ‖) (hζ : ‖ζ‖ ≤ 1) (hη : 0 ≤ η)
    (hg : ∀ i j, ‖⟪Φ j, g i⟫_ℂ - if j = i then ζ else 0‖ ≤ η * Real.exp (-(κ * ρ j i)))
    (hNη : N * η ≤ 1 / 2) :
    HasLocalizedProjections d T ρ (κ / 2) (Submodule.span ℂ (Set.range Φ)) g ε (3 * η)
      (3 * K) := by
  set A : ι → ι → ℂ := fun j i ↦ ⟪Φ j, g i⟫_ℂ with hA
  set u : ι → ι → ℂ := fun i j ↦ t i j - if i = j then ε else 0 with hu
  set b : ι → ι → ℂ := fun j i ↦ A j i - if j = i then ζ else 0 with hb
  set c : ι → ι → ℂ := fun j i ↦ ∑ k, u j k * A k i with hc
  have hhalf : ∀ i j, Real.exp (-(κ * ρ i j)) ≤ Real.exp (-(κ / 2 * ρ i j)) := fun i j ↦
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hκ (hρ0 i j)])
  have hAb : ∀ j i, A j i = (if j = i then ζ else 0) + b j i := fun j i ↦ by
    rw [hb]; ring
  have hbs : ∀ i j, ‖starRingEnd ℂ (b j i)‖ ≤ η * Real.exp (-(κ * ρ i j)) := fun i j ↦ by
    rw [RCLike.norm_conj, hρs i j]
    exact hg i j
  -- products with the matrix `A` and its adjoint
  have hright : ∀ (Y : ι → ι → ℂ) i j, ∑ k, starRingEnd ℂ (A k i) * Y k j =
      starRingEnd ℂ ζ * Y i j + ∑ k, starRingEnd ℂ (b k i) * Y k j := fun Y i j ↦ by
    simp only [hAb, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right hk, map_zero, zero_mul]
    · simp
  have hsmall : ∀ {q : ℝ} (Y : ι → ι → ℂ), 0 ≤ q →
      (∀ i j, ‖Y i j‖ ≤ q * Real.exp (-(κ / 2 * ρ i j))) → ∀ i j,
        ‖∑ k, starRingEnd ℂ (b k i) * Y k j‖ ≤ q * Real.exp (-(κ / 2 * ρ i j)) :=
    fun {q} Y hq hY i j ↦ by
      refine (norm_sum_mul_le_of_decay hρ0 hρt hκ hN hη hq (X := fun i k ↦ starRingEnd ℂ (b k i))
        hbs hY i j).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact mul_le_of_le_one_left hq (hNη.trans (by norm_num))
  have hb' : ∀ i j, ‖b i j‖ ≤ η * Real.exp (-(κ / 2 * ρ i j)) := fun i j ↦
    (hg j i).trans (mul_le_mul_of_nonneg_left (hhalf i j) hη)
  have hc' : ∀ i j, ‖c i j‖ ≤ (K + K) * Real.exp (-(κ / 2 * ρ i j)) := fun i j ↦ by
    have h1 : c i j = u i j * ζ + ∑ k, u i k * b k j := by
      simp only [hc, hAb, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
      · intro k _ hk
        rw [ite_eq_right hk, mul_zero]
      · simp
    have h2 : ‖u i j * ζ‖ ≤ K * Real.exp (-(κ / 2 * ρ i j)) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans
        ((htε i j).trans (mul_le_mul_of_nonneg_left (hhalf i j) hK))
    have h3 := (norm_sum_mul_le_of_decay hρ0 hρt hκ hN hK hη htε hb' i j)
    have h4 : N * K * η ≤ K := by
      rw [mul_right_comm]
      exact mul_le_of_le_one_left hK (hNη.trans (by norm_num))
    rw [h1, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h2
      (h3.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)))
  have hin : ∀ (Y Z : ι → ι → ℂ) i j, ⟪∑ k, Y k i • Φ k, ∑ k, Z k j • Φ k⟫_ℂ =
      ∑ k, starRingEnd ℂ (Y k i) * Z k j := fun Y Z i j ↦ by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, hΦ.inner_right_fintype]
  have hmem : ∀ (Y : ι → ι → ℂ) i, ∑ k, Y k i • Φ k ∈ Submodule.span ℂ (Set.range Φ) :=
    fun Y i ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩)
  have hζn : ‖starRingEnd ℂ ζ‖ ≤ 1 := by rwa [RCLike.norm_conj]
  refine ⟨ζ, fun i ↦ ∑ k, A k i • Φ k, fun i ↦ ∑ k, c k i • Φ k, hζ', hmem A, hmem c,
    fun i w hw ↦ ?_, fun i x ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      rw [inner_sub_right, hΦ.inner_right_fintype, sub_self]
    | zero => exact inner_zero_left _
    | add w w' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul r w _ h => rw [inner_smul_left, h, mul_zero]
  · have h1 : ∀ (Y : ι → ι → ℂ) i, (∑ k, Y k i • Φ k : ℓ²(X, ℂ)) x = ∑ k, Y k i * Φ k x :=
      fun Y i ↦ by
        rw [lp.coeFn_sum, Finset.sum_apply]
        rfl
    have h2 : T (∑ k, A k i • Φ k) x = ∑ k, A k i * T (Φ k) x := by
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
    have h3 : ∀ k, ∑ l, u l k * Φ l x = (d x : ℂ) * Φ k x + T (Φ k) x - ε * Φ k x := fun k ↦ by
      rw [hHΦ]
      simp only [hu, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [h1, h1, h2]
    calc ∑ l, c l i * Φ l x = ∑ k, A k i * ∑ l, u l k * Φ l x := by
          simp only [hc, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = _ := by
          simp only [h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [hin, hright, hAb]
    have h1 : starRingEnd ℂ ζ * ((if i = j then ζ else 0) + b i j) +
        ∑ k, starRingEnd ℂ (b k i) * A k j - (if i = j then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0) =
          starRingEnd ℂ ζ * b i j + starRingEnd ℂ (b j i) * ζ +
            ∑ k, starRingEnd ℂ (b k i) * b k j := by
      have h2 : ∑ k, starRingEnd ℂ (b k i) * A k j =
          starRingEnd ℂ (b j i) * ζ + ∑ k, starRingEnd ℂ (b k i) * b k j := by
        simp only [hAb, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
        · intro k _ hk
          rw [ite_eq_right hk, mul_zero]
        · simp
      have h3 : starRingEnd ℂ ζ * ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']
        push_cast
        rfl
      rw [h2]
      split_ifs
      · rw [← h3]
        ring
      · ring
    rw [h1]
    have h4 : ‖starRingEnd ℂ ζ * b i j‖ ≤ η * Real.exp (-(κ / 2 * ρ i j)) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζn).trans (hb' i j)
    have h5 : ‖starRingEnd ℂ (b j i) * ζ‖ ≤ η * Real.exp (-(κ / 2 * ρ i j)) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans
        ((hbs i j).trans (mul_le_mul_of_nonneg_left (hhalf i j) hη))
    have h6 := hsmall b hη hb' i j
    refine (norm_add₃_le).trans ?_
    linarith
  · rw [hin, hright]
    have h4 : ‖starRingEnd ℂ ζ * c i j‖ ≤ (K + K) * Real.exp (-(κ / 2 * ρ i j)) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζn).trans (hc' i j)
    have h5 : ‖∑ k, starRingEnd ℂ (b k i) * c k j‖ ≤ K * Real.exp (-(κ / 2 * ρ i j)) := by
      refine (norm_sum_mul_le_of_decay hρ0 hρt hκ hN hη (by positivity : 0 ≤ K + K)
        (X := fun i k ↦ starRingEnd ℂ (b k i)) hbs hc' i j).trans
          (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      nlinarith
    refine (norm_add_le _ _).trans ?_
    linarith

theorem HasLocalizedProjections.mono {ι : Type*} [DecidableEq ι] {ρ : ι → ι → ℝ} {r : ℝ}
    {W : Submodule ℂ ℓ²(X, ℂ)} {g : ι → ℓ²(X, ℂ)} {ε : ℂ} {η K η' K' : ℝ}
    (h : HasLocalizedProjections d T ρ r W g ε η K) (hη : η ≤ η') (hK : K ≤ K') :
    HasLocalizedProjections d T ρ r W g ε η' K' := by
  obtain ⟨ζ, g', y, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨ζ, g', y, h1, h2, h3, h4, h5, fun i j ↦ (h6 i j).trans
    (mul_le_mul_of_nonneg_right hη (Real.exp_pos _).le), fun i j ↦ (h7 i j).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)⟩

end LGT

end
