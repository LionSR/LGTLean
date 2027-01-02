/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoVacua

/-!
# The crossing of two bands with different conserved charges

Consider an affine family on an interval of length one. Suppose that the lowest band
at each endpoint has width at most `δ` and that all remaining energies are at least
`Δ` above the corresponding lower bound. If the two bands have different fixed
slopes, their levels cross with no mixing. The space orthogonal to both bands remains
at least `Δ - δ - (l-r)/4` above the lower of their two minima throughout the interval.

No truncation of the diagonal energy is assumed. The finite sets `B n` are used only
to extend a quadratic form estimate from finite support to the eigenvectors.
-/

open LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.FluxTail

variable {X I J : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {d₀ d₁ : X → ℝ} {ψ : I → ℓ²(X, ℂ)} {φ : J → ℓ²(X, ℂ)}
    {E : I → ℝ} {F : J → ℝ} {e f δ Δ l r : ℝ} {B : ℕ → Set X}

/-- A unit eigenvector orthogonal to all the low levels has energy above the threshold. -/
theorem IsGappedGroundSpaceOn.threshold_le [Finite I]
    (h : IsGappedGroundSpaceOn K d₀ T ψ E e δ Δ)
    (hB : ∀ n, (B n).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ n, x ∈ B n)
    (hBK : ∀ n, ∀ z ∈ K, cut (B n) z ∈ K)
    {z : ℓ²(X, ℂ)} (hz : z ∈ K) (hn : ‖z‖ = 1) (ho : ∀ i, ⟪ψ i, z⟫_ℂ = 0)
    {a : ℝ} (ha : ∀ x, d₀ x * z x + T z x = a * z x) :
    e + Δ ≤ a := by
  have hh := h.gap_of_forall_eq hB hmono hex hBK
    (y := (a : ℂ) • z) (fun x ↦ (ha x).symm) hz ho
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hh
  simpa using hh

/-- Linear interpolation of a diagonal potential. -/
def interpolate (d₀ d₁ : X → ℝ) (u : ℝ) (x : X) : ℝ :=
  (1 - u) * d₀ x + u * d₁ x

/-- The gap estimate on the common orthogonal complement interpolates without loss. -/
theorem IsGappedGroundSpaceOn.interpolated_gap
    (h₀ : IsGappedGroundSpaceOn K d₀ T ψ E e δ Δ)
    (h₁ : IsGappedGroundSpaceOn K d₁ T φ F f δ Δ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (y : ℓ²(X, ℂ)) (hy : y ∈ K)
    (hfin : (Function.support y).Finite) (hp : ∀ i, ⟪ψ i, y⟫_ℂ = 0)
    (hq : ∀ j, ⟪φ j, y⟫_ℂ = 0) :
    ((1 - u) * e + u * f + Δ) * ‖y‖ ^ 2 ≤ energyForm (interpolate d₀ d₁ u) T y := by
  have he : energyForm (interpolate d₀ d₁ u) T y =
      (1 - u) * energyForm d₀ T y + u * energyForm d₁ T y := by
    have hs : ∀ x, interpolate d₀ d₁ u x * ‖y x‖ ^ 2 =
        (1 - u) * (d₀ x * ‖y x‖ ^ 2) + u * (d₁ x * ‖y x‖ ^ 2) := fun x ↦ by
      unfold interpolate
      ring
    unfold energyForm
    simp only [hs]
    rw [((summable_diag hfin d₀).mul_left (1 - u)).tsum_add ((summable_diag hfin d₁).mul_left u),
      tsum_mul_left, tsum_mul_left]
    ring
  rw [he, energyForm, energyForm]
  linarith only [mul_le_mul_of_nonneg_left (h₀.gap y hy hfin hp) (sub_nonneg.2 hu'),
    mul_le_mul_of_nonneg_left (h₁.gap y hy hfin hq) hu]


/-- The levels issuing from the two ends of the interval. -/
def movedLevels (E : I → ℝ) (F : J → ℝ) (l r u : ℝ) : I ⊕ J → ℝ :=
  Sum.elim (fun i ↦ E i + u * l) (fun j ↦ F j + (u - 1) * r)

private theorem separate_slopes {p q : ℓ²(X, ℂ)} (h : r < l)
    (hp : ∀ x, p x ≠ 0 → d₁ x - d₀ x = l)
    (hq : ∀ x, q x ≠ 0 → d₁ x - d₀ x = r) : ⟪p, q⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ ↦ (0 : ℂ)) ?_).trans (by simp)
  intro x
  by_cases hx : p x = 0
  · rw [hx, inner_zero_left]
  · have hy : q x = 0 := by
      by_contra hy
      exact h.ne ((hq x hy).symm.trans (hp x hx))
    rw [hy, inner_zero_right]

private theorem left_eigen (h₀ : IsGappedGroundSpaceOn K d₀ T ψ E e δ Δ)
    (hp : ∀ i x, ψ i x ≠ 0 → d₁ x - d₀ x = l) (u : ℝ) (i : I) (x : X) :
    interpolate d₀ d₁ u x * ψ i x + T (ψ i) x = ↑(E i + u * l : ℝ) * ψ i x := by
  have he := h₀.eigen i x
  by_cases hx : ψ i x = 0
  · simpa [hx] using he
  unfold interpolate
  rw [show d₁ x = l + d₀ x from sub_eq_iff_eq_add.mp (hp i x hx)]
  push_cast
  linear_combination he

private theorem right_eigen (h₁ : IsGappedGroundSpaceOn K d₁ T φ F f δ Δ)
    (hq : ∀ j x, φ j x ≠ 0 → d₁ x - d₀ x = r) (u : ℝ) (j : J) (x : X) :
    interpolate d₀ d₁ u x * φ j x + T (φ j) x = ↑(F j + (u - 1) * r : ℝ) * φ j x := by
  have he := h₁.eigen j x
  by_cases hx : φ j x = 0
  · simpa [hx] using he
  unfold interpolate
  rw [show d₀ x = d₁ x - r from by linarith [hq j x hx]]
  push_cast
  linear_combination he

private theorem below_chord {a b u : ℝ} (h : r < l) (ha : a ≤ e + δ) (hb : b ≤ f + δ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    min (a + u * l) (b + (u - 1) * r) + (Δ - δ - (l - r) / 4) ≤ (1 - u) * e + u * f + Δ := by
  have h₀ := mul_le_mul_of_nonneg_left (min_le_left (a + u * l) (b + (u - 1) * r))
    (sub_nonneg.mpr hu')
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right (a + u * l) (b + (u - 1) * r)) hu
  linarith only [h₀, h₁, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left hb hu, mul_nonneg (sq_nonneg (2 * u - 1)) (sub_nonneg.mpr h.le)]


/-- Two affine families of exact eigenvalues enclose the entire bottom of the spectrum.
At `u = c` their minima agree. The numbers `Δ - δ` and `l - r - Δ + δ` bound the
crossing coordinate in units of the difference of slopes. -/
theorem IsGappedGroundSpaceOn.crossing [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (h₀ : IsGappedGroundSpaceOn K d₀ T ψ E e δ Δ)
    (h₁ : IsGappedGroundSpaceOn K d₁ T φ F f δ Δ)
    (hB : ∀ n, (B n).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ n, x ∈ B n)
    (hBK : ∀ n, ∀ z ∈ K, cut (B n) z ∈ K)
    (h : r < l) (hp : ∀ i x, ψ i x ≠ 0 → d₁ x - d₀ x = l)
    (hq : ∀ j x, φ j x ≠ 0 → d₁ x - d₀ x = r) :
    ∃ (i : I) (j : J) (c : ℝ), Δ - δ ≤ c * (l - r) ∧ c * (l - r) ≤ l - r - Δ + δ ∧
      (∀ u, E i + u * l - (F j + (u - 1) * r) = (u - c) * (l - r)) ∧
      (∀ k, E i ≤ E k) ∧ (∀ k, F j ≤ F k) ∧
      ∀ u, 0 ≤ u → u ≤ 1 →
        IsGappedGroundSpaceOn K (interpolate d₀ d₁ u) T (Sum.elim ψ φ) (movedLevels E F l r u)
          (min (E i + u * l) (F j + (u - 1) * r)) (δ + |(u - c) * (l - r)|) (Δ - δ - (l - r) /
            4) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have hort : ∀ i j, ⟪ψ i, φ j⟫_ℂ = 0 := fun i j ↦ separate_slopes h (hp i) (hq j)
  have hor : ∀ j i, ⟪φ j, ψ i⟫_ℂ = 0 :=
    fun j i ↦ by rw [← inner_conj_symm, hort i j, map_zero]
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  have hx : e + Δ ≤ F j - r :=
    h₀.threshold_le hB hmono hex hBK (h₁.mem j) (h₁.orthonormal.1 j)
      (fun a ↦ hort a j) fun x ↦ by
        simpa [interpolate, sub_eq_add_neg] using right_eigen h₁ hq 0 j x
  have hy : f + Δ ≤ E i + l :=
    h₁.threshold_le hB hmono hex hBK (h₀.mem i) (h₀.orthonormal.1 i)
      (fun a ↦ hor a i) fun x ↦ by
        simpa [interpolate] using left_eigen h₀ hp 1 i x
  let c := (F j - r - E i) / (l - r)
  have hc : c * (l - r) = F j - r - E i := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have hd : ∀ u, E i + u * l - (F j + (u - 1) * r) = (u - c) * (l - r) :=
    fun u ↦ by linarith only [hc]
  refine ⟨i, j, c, by linarith only [hx, hc, h₀.energy_le i],
    by linarith only [hy, hc, h₁.energy_le j], hd, fun k ↦ hi k (Finset.mem_univ _),
    fun k ↦ hj k (Finset.mem_univ _), ?_⟩
  intro u hu hu'
  refine ⟨Sum.rec h₀.mem h₁.mem, ⟨Sum.rec h₀.orthonormal.1 h₁.orthonormal.1, ?_⟩,
    Sum.rec (left_eigen h₀ hp u) (right_eigen h₁ hq u), ?_, ?_, ?_⟩
  · intro v w hne
    rcases v with v | v <;> rcases w with w | w
    · exact h₀.orthonormal.2 (fun he ↦ hne (congrArg Sum.inl he))
    · exact hort v w
    · exact hor v w
    · exact h₁.orthonormal.2 (fun he ↦ hne (congrArg Sum.inr he))
  · rintro (k | k)
    · exact (min_le_left _ _).trans (add_le_add_left (hi k (Finset.mem_univ _)) _)
    · exact (min_le_right _ _).trans (add_le_add_left (hj k (Finset.mem_univ _)) _)
  · have hL := le_abs_self ((u - c) * (l - r))
    have hR := neg_le_abs ((u - c) * (l - r))
    rw [min_def]
    rintro (k | k) <;> simp only [movedLevels, Sum.elim_inl, Sum.elim_inr] <;> split
    · linarith only [h₀.energy_le k, h₀.le_energy i, abs_nonneg ((u - c) * (l - r))]
    · linarith only [h₀.energy_le k, h₀.le_energy i, hL, hd u]
    · linarith only [h₁.energy_le k, h₁.le_energy j, hR, hd u]
    · linarith only [h₁.energy_le k, h₁.le_energy j, abs_nonneg ((u - c) * (l - r))]
  · intro y hy hfin ho
    exact (mul_le_mul_of_nonneg_right
      (below_chord h (h₀.energy_le i) (h₁.energy_le j) hu hu') (sq_nonneg _)).trans
        (h₀.interpolated_gap h₁ hu hu' y hy hfin (fun i ↦ ho (.inl i)) (fun j ↦ ho (.inr j)))

/-- Change the labels of the band. -/
theorem IsGappedGroundSpaceOn.relabel (h : IsGappedGroundSpaceOn K d₀ T ψ E e δ Δ) (p : J ≃ I) :
    IsGappedGroundSpaceOn K d₀ T (ψ ∘ p) (E ∘ p) e δ Δ where
  mem i := h.mem (p i)
  orthonormal := h.orthonormal.comp p p.injective
  eigen i := h.eigen (p i)
  le_energy i := h.le_energy (p i)
  energy_le i := h.energy_le (p i)
  gap y hy hs ho := h.gap y hy hs fun i ↦ by simpa using ho (p.symm i)

/-- Use the true minimum as the origin of the band. -/
theorem IsGappedGroundSpaceOn.sharpen (h : IsGappedGroundSpaceOn K d₀ T ψ E e δ Δ)
    {i : I} (hi : ∀ k, E i ≤ E k) :
    IsGappedGroundSpaceOn K d₀ T ψ E (E i) δ (Δ - δ) where
  mem := h.mem
  orthonormal := h.orthonormal
  eigen := h.eigen
  le_energy := hi
  energy_le k := (h.energy_le k).trans (add_le_add_left (h.le_energy i) _)
  gap y hy hs ho := (mul_le_mul_of_nonneg_right (by linarith [h.energy_le i])
    (sq_nonneg _)).trans (h.gap y hy hs ho)

end LGT.FluxTail
