/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundStateLevels

/-!
# The number of low levels from independent copies of the ground state

Let `M` be a real symmetric matrix on a finite set `X`, with a positive eigenvector `Ω` for the
eigenvalue `l`, and let `p_t(x, y)` be the numbers `LGT.GroundStateLevels.twoTime` at two times in
the ground state. Take `k` independent copies `x = (x_1, …, x_k)`.

* `LGT.CopyLevels.sum_prod_mul_det`: `Σ_x Π_i w_i(x_i) det(v_j(x_i)) = det(⟨w_i, v_j⟩)`.
* `LGT.CopyLevels.sum_twoTime_det`: for orthonormal eigenvectors `v_1, …, v_k` of `M` with the
  eigenvalues `μ_j`, the function `F(x) = det(v_j(x_i)) / Π_i Ω(x_i)` changes its sign if two copies
  are exchanged, and its correlation at the times `0` and `t` is **equal** to
  `k! e^{-t Σ_j (l - μ_j)}`.
* `LGT.CopyLevels.le_sum_sub_of_antisymmetric`: **if the correlation of every function `F` of `k`
  copies that changes its sign under the exchange of two copies is at most `C_F e^{-gt}` at
  arbitrarily large `t`, then `Σ_j (l - μ_j) ≥ g` for any `k` eigenvalues of `M`, with
  multiplicity.**
* `LGT.CopyLevels.card_levels_le_of_antisymmetric`: **so for `k = n + 1` copies at most `n`
  eigenvalues are larger than `l - g/n`.**

For `n` phases and `n + 1` copies two of the copies are in the same phase, and an exchange of these
two at times before a surface where this is so gives the decay. No phase has to be singled out, and
nothing has to be known on their probabilities. `C_F` may depend on the volume.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.CopyLevels

open GroundStateLevels

variable {X : Type*} [Fintype X] [DecidableEq X] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The sum of a product against a determinant.** -/
theorem sum_prod_mul_det (w v : κ → X → ℝ) :
    ∑ x : κ → X, (∏ i, w i (x i)) * (Matrix.of fun i j ↦ v j (x i)).det =
      (Matrix.of fun i j ↦ ∑ x, w i x * v j x).det := by
  have h1 : ∀ A : Matrix κ κ ℝ,
      A.det = ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := fun A ↦ by
    rw [← det_transpose, det_apply']
    rfl
  simp only [h1, of_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h2 := sum_prod_piFinset (univ : Finset X) fun i x ↦ w i x * v (σ i) x
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib]
  ring

/-- The square of the norm of the determinant of orthonormal functions. -/
theorem sum_det_sq {v : κ → X → ℝ} (hv : ∀ i j, ∑ x, v i x * v j x = if i = j then 1 else 0) :
    ∑ x : κ → X, (Matrix.of fun i j ↦ v j (x i)).det ^ 2 = (Fintype.card κ).factorial := by
  have h1 : ∀ x : κ → X, (Matrix.of fun i j ↦ v j (x i)).det ^ 2 = ∑ σ : Equiv.Perm κ,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ i, v (σ i) (x i)) *
        (Matrix.of fun i j ↦ v j (x i)).det) := fun x ↦ by
    rw [sq]
    nth_rewrite 1 [← det_transpose]
    rw [det_apply', sum_mul]
    exact sum_congr rfl fun σ _ ↦ mul_assoc _ _ _
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ σ : Equiv.Perm κ, ∑ x : κ → X, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((∏ i, v (σ i) (x i)) * (Matrix.of fun i j ↦ v j (x i)).det) = 1 := fun σ ↦ by
    rw [← mul_sum, sum_prod_mul_det (fun i ↦ v (σ i)) v]
    have h3 : (Matrix.of fun i j ↦ ∑ x, v (σ i) x * v j x) =
        (1 : Matrix κ κ ℝ).submatrix σ id := by
      ext i j
      rw [of_apply, hv, submatrix_apply, Matrix.one_apply]
      rfl
    rw [h3, det_permute, det_one, mul_one, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  simp only [h2, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one]

variable {M : Matrix X X ℝ}

/-- **The correlation at two times of the determinant** of `k` eigenfunctions, in `k` independent
copies of the ground state. -/
theorem sum_twoTime_det (hM : M.IsHermitian) {Ω : X → ℝ} (hΩ : ∀ x, 0 < Ω x) {l : ℝ}
    {v : κ → X → ℝ} {μ : κ → ℝ} (hv : ∀ i j, ∑ x, v i x * v j x = if i = j then 1 else 0)
    (hμ : ∀ j, M *ᵥ v j = μ j • v j) (t : ℝ) :
    ∑ x : κ → X, ∑ y : κ → X, (∏ i, twoTime M Ω l t (x i) (y i)) *
      ((Matrix.of fun i j ↦ v j (x i)).det / (∏ i, Ω (x i)) *
        ((Matrix.of fun i j ↦ v j (y i)).det / ∏ i, Ω (y i))) =
      (Fintype.card κ).factorial * Real.exp (-(t * ∑ j, (l - μ j))) := by
  set D : (κ → X) → ℝ := fun x ↦ (Matrix.of fun i j ↦ v j (x i)).det with hD
  have hp : ∀ x : κ → X, ∏ i, Ω (x i) ≠ 0 := fun x ↦ (prod_pos fun i _ ↦ hΩ (x i)).ne'
  have h1 : ∀ x y : κ → X, (∏ i, twoTime M Ω l t (x i) (y i)) *
      (D x / (∏ i, Ω (x i)) * (D y / ∏ i, Ω (y i))) =
        (∏ _i : κ, Real.exp (-(t * l))) *
          (D x * ((∏ i, NormedSpace.exp (t • M) (x i) (y i)) * D y)) := fun x y ↦ by
    have h2 := hp x
    have h3 := hp y
    simp only [twoTime, prod_mul_distrib]
    field_simp
  have h4 : ∀ x : κ → X, ∑ y : κ → X, (∏ i, NormedSpace.exp (t • M) (x i) (y i)) * D y =
      (∏ j, Real.exp (t * μ j)) * D x := fun x ↦ by
    rw [hD, sum_prod_mul_det (fun i ↦ NormedSpace.exp (t • M) (x i)) v, ← det_mul_row]
    congr 1
    ext i j
    exact congrFun (exp_mulVec_eigenvector hM (hμ j) t) (x i)
  change ∑ x, ∑ y, (∏ i, twoTime M Ω l t (x i) (y i)) *
    (D x / (∏ i, Ω (x i)) * (D y / ∏ i, Ω (y i))) = _
  simp only [h1, ← mul_sum, h4]
  have h5 : ∑ x, D x * ((∏ j, Real.exp (t * μ j)) * D x) =
      (∏ j, Real.exp (t * μ j)) * ∑ x, D x ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h5, sum_det_sq hv, ← mul_assoc, ← prod_mul_distrib, mul_comm]
  congr 1
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_add]
  ring_nf

/-- The determinant changes its sign if two copies are exchanged. -/
theorem det_comp_swap (v : κ → X → ℝ) (Ω : X → ℝ) {i j : κ} (hij : i ≠ j) (x : κ → X) :
    (Matrix.of fun a b ↦ v b ((x ∘ Equiv.swap i j) a)).det / (∏ a, Ω ((x ∘ Equiv.swap i j) a)) =
      -((Matrix.of fun a b ↦ v b (x a)).det / ∏ a, Ω (x a)) := by
  have h1 : (Matrix.of fun a b ↦ v b ((x ∘ Equiv.swap i j) a)) =
      (Matrix.of fun a b ↦ v b (x a)).submatrix (Equiv.swap i j) id := rfl
  have h2 : ∏ a, Ω ((x ∘ Equiv.swap i j) a) = ∏ a, Ω (x a) :=
    Equiv.prod_comp (Equiv.swap i j) fun a ↦ Ω (x a)
  rw [h1, h2, det_permute, Equiv.Perm.sign_swap hij]
  simp [neg_div]

/-- The columns of the matrix of the eigenvectors. -/
theorem eigenvector_facts (hM : M.IsHermitian) :
    (∀ i j, ∑ x, (hM.eigenvectorUnitary : Matrix X X ℝ) x i *
      (hM.eigenvectorUnitary : Matrix X X ℝ) x j = if i = j then 1 else 0) ∧
    ∀ j, (M *ᵥ fun x ↦ (hM.eigenvectorUnitary : Matrix X X ℝ) x j) =
      hM.eigenvalues j • fun x ↦ (hM.eigenvectorUnitary : Matrix X X ℝ) x j := by
  set U : Matrix X X ℝ := (hM.eigenvectorUnitary : Matrix X X ℝ) with hU
  have h0 := transpose_mul_eigenvectorUnitary hM
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · exact (congrFun (congrFun h0 i) j).trans Matrix.one_apply
  · have h1 : M = U * diagonal hM.eigenvalues * Uᵀ := hM.spectral_theorem
    have h2 : M * U = U * diagonal hM.eigenvalues := by
      conv_lhs => rw [h1]
      rw [Matrix.mul_assoc, h0, Matrix.mul_one]
    funext x
    have h3 := congrFun (congrFun h2 x) j
    rw [mul_diagonal, mul_comm] at h3
    exact h3

/-- **The sum of `k` excitation energies** is at least the rate of decay of the correlations of the
antisymmetric functions of `k` copies. -/
theorem le_sum_sub_of_antisymmetric (hM : M.IsHermitian) {Ω : X → ℝ} (hΩ : ∀ x, 0 < Ω x)
    {l g : ℝ} (h : ∀ F : (κ → X) → ℝ, (∀ i j, i ≠ j → ∀ x, F (x ∘ Equiv.swap i j) = -F x) →
      ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ∑ x : κ → X, ∑ y : κ → X,
        (∏ i, twoTime M Ω l t (x i) (y i)) * (F x * F y) ≤ C * Real.exp (-(g * t)))
    (e : κ ↪ X) : g ≤ ∑ j, (l - hM.eigenvalues (e j)) := by
  obtain ⟨h1, h2⟩ := eigenvector_facts hM
  set v : κ → X → ℝ := fun j x ↦ (hM.eigenvectorUnitary : Matrix X X ℝ) x (e j) with hv
  have hv1 : ∀ i j, ∑ x, v i x * v j x = if i = j then 1 else 0 := fun i j ↦ by
    simp only [hv, h1, e.injective.eq_iff]
  obtain ⟨C, hC⟩ := h (fun x ↦ (Matrix.of fun i j ↦ v j (x i)).det / ∏ i, Ω (x i))
    fun i j hij x ↦ det_comp_swap v Ω hij x
  by_contra! hlt
  set d := ∑ j, (l - hM.eigenvalues (e j)) with hd
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (t * (g - d))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.2 hlt))
  obtain ⟨t, ht1, ht2⟩ := (hC.and_eventually (hlim.eventually (eventually_gt_atTop C))).exists
  rw [sum_twoTime_det hM hΩ hv1 (fun j ↦ h2 (e j)), ← hd] at ht1
  have h3 : Real.exp (-(t * d)) = Real.exp (t * (g - d)) * Real.exp (-(g * t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h3, ← mul_assoc] at ht1
  have h4 := le_of_mul_le_mul_right ht1 (Real.exp_pos _)
  have h5 : (1 : ℝ) ≤ (Fintype.card κ).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (t * (g - d))).le
  linarith

/-- **At most `n` low levels from `n + 1` copies.** -/
theorem card_levels_le_of_antisymmetric (hM : M.IsHermitian) {Ω : X → ℝ} (hΩ : ∀ x, 0 < Ω x)
    [Nonempty X] {l g : ℝ} (hg : 0 < g) (hl : M *ᵥ Ω = l • Ω) {n : ℕ} (hn : 0 < n)
    (h : ∀ F : (Fin (n + 1) → X) → ℝ,
      (∀ i j, i ≠ j → ∀ x, F (x ∘ Equiv.swap i j) = -F x) →
        ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ∑ x : Fin (n + 1) → X, ∑ y : Fin (n + 1) → X,
          (∏ i, twoTime M Ω l t (x i) (y i)) * (F x * F y) ≤ C * Real.exp (-(g * t))) :
    #{i | l - g / n < hM.eigenvalues i} ≤ n := by
  by_contra! hcon
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq hM hΩ hl
  set B : Finset X := {i | l - g / n < hM.eigenvalues i} with hB
  have hi₀B : i₀ ∈ B := mem_filter.2 ⟨mem_univ _, by rw [hi₀]; linarith [div_pos hg hn0]⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hi₀B)
    (n := n + 1) (by rw [card_singleton]; omega) hcon
  set e : Fin (n + 1) ↪ X := (T.equivFinOfCardEq hT3).symm.toEmbedding.trans
    (Function.Embedding.subtype _) with he
  have h1 := le_sum_sub_of_antisymmetric hM hΩ h e
  have h2 : ∑ j, (l - hM.eigenvalues (e j)) = ∑ i ∈ T, (l - hM.eigenvalues i) := by
    rw [← sum_coe_sort T]
    exact Equiv.sum_comp (T.equivFinOfCardEq hT3).symm fun i : T ↦ l - hM.eigenvalues i
  have hi₀T : i₀ ∈ T := singleton_subset_iff.1 hT1
  rw [h2, ← add_sum_erase T _ hi₀T, hi₀, sub_self, zero_add] at h1
  have hcard : #(T.erase i₀) = n := by rw [card_erase_of_mem hi₀T, hT3, Nat.add_sub_cancel]
  have h3 : ∑ i ∈ T.erase i₀, (l - hM.eigenvalues i) < ∑ _i ∈ T.erase i₀, g / n :=
    sum_lt_sum_of_nonempty (card_pos.1 (hcard ▸ hn)) fun i hi ↦ by
      have := (mem_filter.1 (hT2 (mem_of_mem_erase hi))).2
      linarith
  rw [sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne'] at h3
  linarith

end LGT.CopyLevels

end
