/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalShiftSystem
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.Dynamics.Interaction

/-!
# Hamiltonians that shift variables, on a finite register

Let the variables `l_i` have values in a finite subset `R ∋ 0` of a commutative group `G`. Consider

`H = Σ_i φ_i(l_i) + Σ_k (a_k(l) T_{w_k} + h.c.)`,

where `T_w` translates `l` by `w` if this does not leave the register and is zero otherwise, and
where the coefficient `a_k` and the translation `w_k` depend on the variables in `p_k` only.

* `LGT.FluxTail.shiftMatrix`, `LGT.FluxTail.hopMatrix`: the matrices of `T_w` and of
  `a T_w + (a T_w)†`; the second is Hermitian, has norm at most `2 sup |a|`, and is an operator of
  the variables in `p` if `a` and `w` depend on these only.
* `LGT.FluxTail.shiftInteraction`: `H` as a sum of local terms, with the bounds of the terms.
* `LGT.FluxTail.eq_of_hamiltonian_shiftInteraction_ne_zero`: `H` conserves every quantity that the
  translations with non-zero coefficients conserve.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FluxTail

open ClusterAlgebra

variable {E G K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  {R : Finset G}

/-! ### Shifts -/

/-- The matrix of the translation by `w` on a register, zero where it leaves the register. -/
def shiftMatrix (w : E → G) : Matrix (E → R) (E → R) ℂ :=
  Matrix.of fun l l' ↦ if lift l' = lift l + w then 1 else 0

theorem shiftMatrix_mulVec (w : E → G) (f : ClusterAlgebra E R) :
    shiftMatrix w *ᵥ (f : (E → R) → ℂ) = shiftOp w f := by
  funext l
  refine (sum_congr rfl fun l' _ ↦ ?_).trans (shiftOp_apply w f l).symm
  change (if lift l' = lift l + w then (1 : ℂ) else 0) * f l' = _
  split_ifs
  exacts [one_mul _, zero_mul _]

omit [DecidableEq E] in
theorem conjTranspose_shiftMatrix (w : E → G) :
    (shiftMatrix (R := R) w)ᴴ = shiftMatrix (-w) := by
  ext l l'
  simp only [conjTranspose_apply, shiftMatrix, of_apply, apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
  · rw [h, add_neg_cancel_right]
  · rw [h, neg_add_cancel_right]

theorem norm_shiftMatrix_le (w : E → G) : ‖shiftMatrix (R := R) w‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_conjTranspose_mul_self_le_one ?_
  have h1 : (shiftMatrix (R := R) w)ᴴ * shiftMatrix w =
      diagonal fun l' ↦ if ∃ l : E → R, lift l' = lift l + w then 1 else 0 := by
    ext l₁ l₂
    have h2 (l : E → R) : (shiftMatrix (R := R) w)ᴴ l₁ l * shiftMatrix w l l₂ =
        if lift l₁ = lift l + w ∧ lift l₂ = lift l + w then 1 else 0 := by
      simp only [conjTranspose_apply, shiftMatrix, of_apply, apply_ite star, star_one, star_zero,
        ite_and]
      split_ifs <;> simp
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [h2]
    by_cases h3 : ∃ l : E → R, lift l₁ = lift l + w ∧ lift l₂ = lift l + w
    · obtain ⟨l, hl₁, hl₂⟩ := h3
      rw [sum_eq_single l (fun l' _ hl' ↦ ite_eq_right fun h4 ↦ hl' (lift_injective
        (add_right_cancel (h4.1.symm.trans hl₁)))) fun h4 ↦ absurd (mem_univ l) h4,
        ite_eq_left ⟨hl₁, hl₂⟩, ite_eq_left (lift_injective (hl₁.trans hl₂.symm)),
        ite_eq_left ⟨l, hl₁⟩]
    · rw [sum_eq_zero fun l _ ↦ ite_eq_right fun h4 ↦ h3 ⟨l, h4⟩]
      split_ifs with h4 h5
      · subst h4
        exact absurd (h5.imp fun l hl ↦ ⟨hl, hl⟩) h3
      · rfl
      · rfl
  rw [h1, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  split_ifs
  exacts [norm_one.le, norm_zero.trans_le zero_le_one]

theorem shiftMatrix_mem_supportedOperators (w : E → G) :
    shiftMatrix (R := R) w ∈
      supportedOperators (fun _ : E ↦ R) (univ.filter fun e ↦ w e ≠ 0) := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun l l' ⟨e, he, hne⟩ ↦ ite_eq_right fun h ↦ hne ?_, fun l l' m m' h1 h2 h3 h4 ↦ ?_⟩
  · have h1 : w e = 0 := by simpa using he
    have h2 := congrFun h e
    rw [Pi.add_apply, h1, add_zero] at h2
    exact Subtype.ext h2.symm
  · refine if_congr ?_ rfl rfl
    simp only [funext_iff, Pi.add_apply]
    refine forall_congr' fun e ↦ ?_
    by_cases he : e ∈ univ.filter fun e ↦ w e ≠ 0
    · rw [lift_apply, lift_apply, lift_apply, lift_apply, h1 e he, h2 e he]
    · have h5 : w e = 0 := by simpa using he
      rw [lift_apply, lift_apply, lift_apply, lift_apply, h3 e he, h4 e he, h5, add_zero, add_zero]
      exact iff_of_true rfl rfl

/-! ### Shifts with coefficients -/

/-- **The matrix of a shift with a coefficient, and its adjoint**: `a(l) f(l + w) + h.c.` on a
register, zero where the shift leaves the register. -/
def hopMatrix (a : (E → G) → ℂ) (w : E → G) : Matrix (E → R) (E → R) ℂ :=
  diagonal (fun l ↦ a (lift l)) * shiftMatrix w +
    (diagonal (fun l ↦ a (lift l)) * shiftMatrix w)ᴴ

/-- The shift with a constant real coefficient. -/
theorem hopTerm_const (c : ℝ) (w : E → G) :
    hopTerm (R := R) (fun _ ↦ (c : ℂ)) w = (c : ℂ) • (shiftOp w + shiftOp (-w)) := by
  have h1 : mulFun (I := E) (R := R) (fun _ ↦ (c : ℂ)) = (c : ℂ) • LinearMap.id :=
    LinearMap.ext fun f ↦ rfl
  have h2 : mulFun (I := E) (R := R) (fun _ ↦ conj (c : ℂ)) = (c : ℂ) • LinearMap.id := by
    rw [Complex.conj_ofReal, h1]
  rw [hopTerm, h1, h2, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
    LinearMap.comp_id, smul_add]

theorem hopMatrix_mulVec (a : (E → G) → ℂ) (w : E → G) (f : ClusterAlgebra E R) :
    hopMatrix a w *ᵥ (f : (E → R) → ℂ) = hopTerm a w f := by
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : ClusterAlgebra E R, f₁ = mulFun (fun x ↦ conj (a x)) f := ⟨_, rfl⟩
  have h1 : (diagonal fun l : E → R ↦ a (lift l))ᴴ *ᵥ (f : (E → R) → ℂ) = f₁ := by
    rw [diagonal_conjTranspose, hf₁]
    exact funext fun l ↦ mulVec_diagonal _ _ _
  have h2 : (diagonal (fun l : E → R ↦ a (lift l)) * shiftMatrix w) *ᵥ (f : (E → R) → ℂ) =
      mulFun a (shiftOp w f) := by
    refine (mulVec_mulVec _ _ _).symm.trans ((congrArg _ (shiftMatrix_mulVec w f)).trans ?_)
    exact funext fun l ↦ mulVec_diagonal _ _ _
  have h3 : (diagonal (fun l : E → R ↦ a (lift l)) * shiftMatrix w)ᴴ *ᵥ (f : (E → R) → ℂ) =
      shiftOp (-w) f₁ := by
    rw [conjTranspose_mul, conjTranspose_shiftMatrix]
    exact (mulVec_mulVec _ _ _).symm.trans ((congrArg _ h1).trans (shiftMatrix_mulVec _ f₁))
  exact (add_mulVec _ _ _).trans ((congrArg₂ _ h2 h3).trans (by rw [hf₁]; rfl))

theorem hopMatrix_apply (a : (E → G) → ℂ) (w : E → G) (l l' : E → R) :
    hopMatrix a w l l' = (if lift l' = lift l + w then a (lift l) else 0) +
      if lift l = lift l' + w then conj (a (lift l')) else 0 := by
  rw [hopMatrix, Matrix.add_apply, conjTranspose_apply, diagonal_mul, diagonal_mul, shiftMatrix,
    of_apply, of_apply]
  split_ifs <;> simp

theorem isHermitian_hopMatrix (a : (E → G) → ℂ) (w : E → G) :
    (hopMatrix (R := R) a w).IsHermitian := isHermitian_add_transpose_self _

theorem norm_hopMatrix_le {a : (E → G) → ℂ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖a x‖ ≤ C)
    (w : E → G) : ‖hopMatrix (R := R) a w‖ ≤ 2 * C := by
  have h1 : ‖diagonal (fun l : E → R ↦ a (lift l)) * shiftMatrix w‖ ≤ C := by
    refine (norm_mul_le _ _).trans ((mul_le_mul ?_ (norm_shiftMatrix_le w) (norm_nonneg _)
      hC0).trans_eq (mul_one C))
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC0).2 fun l ↦ hC _
  refine (norm_add_le _ _).trans ?_
  rw [← star_eq_conjTranspose, norm_star]
  linarith

theorem hopMatrix_mem_supportedOperators {a : (E → G) → ℂ} {w : E → G} {p : Finset E}
    (ha : ∀ x y, (∀ i ∈ p, x i = y i) → a x = a y) (hw : ∀ i, w i ≠ 0 → i ∈ p) :
    hopMatrix a w ∈ supportedOperators (fun _ : E ↦ R) p := by
  have h1 : diagonal (fun l : E → R ↦ a (lift l)) * shiftMatrix w ∈
      supportedOperators (fun _ : E ↦ R) p :=
    mul_mem (diagonal_mem_supportedOperators fun l l' h ↦ ha _ _ fun i hi ↦ by
      rw [lift_apply, lift_apply, h i hi])
      (supportedOperators_mono (fun i hi ↦ hw i (mem_filter.1 hi).2)
        (shiftMatrix_mem_supportedOperators w))
  exact add_mem h1 (star_mem h1)

/-! ### The Hamiltonian as a sum of local terms -/

variable (R) in
/-- **The Hamiltonian `Σ_i φ_i(l_i) + Σ_k (a_k(l) T_{w_k} + h.c.)` on a register** as a sum of local
terms, where the shift `w_k` and the coefficient `a_k` depend on the variables in `p_k` only. -/
def shiftInteraction (φ : E → G → ℝ) {a : K → (E → G) → ℂ} {w : K → E → G} {p : K → Finset E}
    (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k) :
    Interaction (fun _ : E ↦ R) (Sum.elim (fun e ↦ {e}) p : E ⊕ K → Finset E) where
  term := Sum.elim (fun e ↦ diagonal fun l ↦ (φ e (l e) : ℂ)) fun k ↦ hopMatrix (a k) (w k)
  mem := by
    rintro (e | k)
    · refine diagonal_mem_supportedOperators fun l l' h ↦ ?_
      rw [h e (mem_singleton_self e)]
    · exact hopMatrix_mem_supportedOperators (ha k) (hw k)

section Interaction

variable {φ : E → G → ℝ} {a : K → (E → G) → ℂ} {w : K → E → G} {p : K → Finset E}
  (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k)

omit [Fintype K] in
theorem isHermitian_shiftInteraction (j : E ⊕ K) :
    ((shiftInteraction R φ ha hw).term j).IsHermitian := by
  rcases j with e | k
  · exact isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
  · exact isHermitian_hopMatrix _ _

omit [Fintype K] in
/-- The terms have norm at most `J` if `|φ_i| ≤ J` on the register and `2 |a_k| ≤ J`. -/
theorem norm_shiftInteraction_le {J C : ℝ} (hJ : 0 ≤ J) (hφ : ∀ e, ∀ b ∈ R, |φ e b| ≤ J)
    (hC0 : 0 ≤ C) (hC : ∀ k x, ‖a k x‖ ≤ C) (hCJ : 2 * C ≤ J) (j : E ⊕ K) :
    ‖(shiftInteraction R φ ha hw).term j‖ ≤ J := by
  rcases j with e | k
  · change ‖diagonal fun l : E → R ↦ (φ e (l e) : ℂ)‖ ≤ J
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hJ]
    intro l
    rw [Complex.norm_real]
    exact hφ _ _ (l e).2
  · exact (norm_hopMatrix_le hC0 (hC k) _).trans hCJ

theorem hamiltonian_shiftInteraction : (shiftInteraction R φ ha hw).hamiltonian =
    diagonal (fun l ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) + ∑ k, hopMatrix (a k) (w k) := by
  rw [LocalInteraction.hamiltonian, Fintype.sum_sum_type]
  congr 1
  ext l l'
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    exact sum_congr rfl fun e _ ↦ diagonal_apply_eq _ _
  · rw [ite_eq_right h]
    exact sum_eq_zero fun e _ ↦ diagonal_apply_ne _ h

/-- **The action on functions**, as an operator of the algebra of the clusters. -/
theorem hamiltonian_shiftInteraction_mulVec (f : ClusterAlgebra E R) :
    (shiftInteraction R φ ha hw).hamiltonian *ᵥ (f : (E → R) → ℂ) =
      ClusterAlgebra.weight (fun l : E → R ↦ ∑ e, φ e (l e)) f + ∑ k, hopTerm (a k) (w k) f := by
  rw [hamiltonian_shiftInteraction]
  exact (add_mulVec _ _ _).trans (congrArg₂ _ (funext fun l ↦ mulVec_diagonal _ _ _)
    ((sum_mulVec _ _ _).trans (sum_congr rfl fun k _ ↦ hopMatrix_mulVec (a k) (w k) f)))

/-- **The Hamiltonian conserves every quantity that the shifts conserve.** -/
theorem eq_of_hamiltonian_shiftInteraction_ne_zero {𝒬 : Type*} {σ : (E → G) → 𝒬}
    (hσ : ∀ k x, a k x ≠ 0 → σ (x + w k) = σ x) {l l' : E → R}
    (h : (shiftInteraction R φ ha hw).hamiltonian l l' ≠ 0) : σ (lift l) = σ (lift l') := by
  by_contra h1
  refine h ?_
  rw [hamiltonian_shiftInteraction, Matrix.add_apply,
    diagonal_apply_ne _ fun h3 ↦ h1 (by rw [h3]), zero_add, Matrix.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [hopMatrix_apply]
  have h2 {x y : E → G} (hxy : σ x ≠ σ y) (h4 : y = x + w k) : a k x = 0 :=
    by_contra fun h5 ↦ hxy (h4 ▸ (hσ k x h5).symm)
  split_ifs with h3 h4 h4
  · rw [h2 h1 h3, h2 (Ne.symm h1) h4, _root_.map_zero, add_zero]
  · rw [h2 h1 h3, add_zero]
  · rw [h2 (Ne.symm h1) h4, _root_.map_zero, add_zero]
  · exact add_zero 0

end Interaction

/-- **A shift with a coefficient conserves every quantity that the shift conserves**: its values on
a sector depend on the values of the function on this sector only. -/
theorem hopTerm_congr_of_sector {𝒬 : Type*} {σ : (E → G) → 𝒬} {a : (E → G) → ℂ} {w : E → G}
    (hσ : ∀ x, a x ≠ 0 → σ (x + w) = σ x) (f f' : ClusterAlgebra E R) (l : E → R)
    (h : ∀ l', σ (lift l') = σ (lift l) → f l' = f' l') : hopTerm a w f l = hopTerm a w f' l := by
  rw [← hopMatrix_mulVec, ← hopMatrix_mulVec]
  refine sum_congr rfl fun l' _ ↦ ?_
  by_cases h1 : σ (lift l') = σ (lift l)
  · exact congrArg _ (h l' h1)
  · have h2 : hopMatrix (R := R) a w l l' = 0 := by
      rw [hopMatrix_apply]
      have h2 {x y : E → G} (hxy : σ y ≠ σ x) (h4 : y = x + w) : a x = 0 :=
        by_contra fun h5 ↦ hxy (h4 ▸ hσ x h5)
      split_ifs with h3 h4 h4
      · rw [h2 h1 h3, h2 (Ne.symm h1) h4, _root_.map_zero, add_zero]
      · rw [h2 h1 h3, add_zero]
      · rw [h2 (Ne.symm h1) h4, _root_.map_zero, add_zero]
      · exact add_zero 0
    change hopMatrix a w l l' * _ = hopMatrix a w l l' * _
    rw [h2, zero_mul, zero_mul]

end FluxTail

end LGT
