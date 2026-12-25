/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteRangeRegister
import LGTLean.Net.ProductFormula.InterlacedEvolution
import LGTLean.Net.RegisterMatrix
import LGTLean.Net.Trotter

/-!
# A circuit on a finite register for an infinite system

The Hamiltonian of the register of `LGTLean.Net.RegisterMatrix` is the sum of the energies of the
single sites of the register and of the terms of the potential in it
(`ManyBody.registerMatrix_eq_sum`). The first-order product formula of these terms is a circuit
`ManyBody.registerCircuit`; the error of `N` steps is at most `t² S² / (2N)`, where `S` is the sum
of the norms of the terms (`ManyBody.norm_exp_sub_registerCircuit_le`), and
`S ≤ n (w + χ)` for `n` sites with on-site energies of size at most `w` on the register and a
potential of strength `χ` (`ManyBody.IsFiniteRange.sum_norm_registerTerm_le`).

`ManyBody.IsFiniteRange.norm_inner_dynamics_sub_circuit_le` adds this error to the error of the
register: the circuit reproduces the matrix elements of a local observable evolved with the dynamics
of the infinite system. The same holds for every contraction close to the evolution of the
register (`ManyBody.IsFiniteRange.norm_inner_dynamics_sub_matrix_le`), such as the evolution with an
imperfect Hamiltonian (`ManyBody.norm_exp_sub_exp_matrix_le`). No quantity in the bound refers to
the size of the system, and the on-site energies need not be bounded.

The bound for the product formula is not optimal: it does not use that only few terms of the
Hamiltonian fail to commute.
-/

open Filter Topology LGT ProductFormula
open scoped InnerProductSpace lp Matrix Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### The product formula for Hermitian matrices -/

section Matrix

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι]

/-- The first-order product formula of a finite family of matrices, in some order of the family. -/
def familyTrotter (H : ι → Matrix A A ℂ) (t : ℝ) (N : ℕ) : Matrix A A ℂ :=
  trotter (H ∘ (Fintype.equivFin ι).symm) t N

theorem norm_exp_neg_I_smul_matrix_le {B : Matrix A A ℂ} (hB : B.IsHermitian) (u : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * u) • B)‖ ≤ 1 :=
  norm_exp_neg_I_smul_le_one (𝔸 := Matrix A A ℂ) hB u

theorem norm_one_matrix_le : ‖(1 : Matrix A A ℂ)‖ ≤ 1 := by
  simpa using norm_exp_neg_I_smul_matrix_le (B := (0 : Matrix A A ℂ)) Matrix.isHermitian_zero 0

/-- **Two Hermitian matrices** generate evolutions that differ by at most `|t| ‖H - H'‖`. -/
theorem norm_exp_sub_exp_matrix_le {H H' : Matrix A A ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (t : ℝ) : ‖NormedSpace.exp (t • (-Complex.I • H)) - NormedSpace.exp (t • (-Complex.I • H'))‖ ≤
      |t| * ‖H - H'‖ := by
  have key : ∀ {B B' : Matrix A A ℂ}, B.IsHermitian → B'.IsHermitian → ∀ {s : ℝ}, 0 ≤ s →
      ‖NormedSpace.exp (s • (-Complex.I • B)) - NormedSpace.exp (s • (-Complex.I • B'))‖ ≤
        s * ‖B - B'‖ := fun {B B'} hB hB' s hs ↦ by
    have h1 := norm_exp_add_sub_exp_le (A := Matrix A A ℂ) (K := B') (V := B - B') hB'
      (hB.sub hB') hs
    simpa only [add_sub_cancel, neg_smul, smul_neg] using h1
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact key hH hH' ht
  · have h1 := key hH.neg hH'.neg (neg_nonneg.2 ht)
    rw [neg_sub_neg, norm_sub_rev H' H] at h1
    rw [abs_of_nonpos ht]
    simpa only [neg_smul, smul_neg, neg_neg] using h1

variable {H : ι → Matrix A A ℂ} (hH : ∀ j, (H j).IsHermitian)
include hH

theorem norm_familyTrotter_le (t : ℝ) (N : ℕ) : ‖familyTrotter H t N‖ ≤ 1 := by
  have h1 : ∀ l : List (Matrix A A ℂ), (∀ B ∈ l, ‖B‖ ≤ 1) → ‖l.prod‖ ≤ 1 := fun l hl ↦ by
    induction l with
    | nil => exact norm_one_matrix_le
    | cons B l ih =>
      rw [List.prod_cons]
      have h1 := hl B List.mem_cons_self
      have h2 := ih fun B' hB' ↦ hl B' (List.mem_cons_of_mem _ hB')
      calc _ ≤ ‖B‖ * ‖l.prod‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
  rw [familyTrotter, trotter, ← List.prod_replicate]
  refine h1 _ fun B hB ↦ ?_
  rw [List.eq_of_mem_replicate hB]
  refine h1 _ fun B hB ↦ ?_
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hB
  exact norm_exp_neg_I_smul_matrix_le (hH _) _

/-- The first-order product formula has the error `t² S² / (2N)`, `S` the sum of the norms. -/
theorem norm_exp_sub_familyTrotter_le {S : ℝ} (hS : ∑ j, ‖H j‖ ≤ S) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • ∑ j, H j) - familyTrotter H t N‖ ≤
      t ^ 2 * S ^ 2 / (2 * N) := by
  set e := (Fintype.equivFin ι).symm with he
  have h1 := norm_exp_sub_trotter_le (H ∘ e)
    (fun j ↦ norm_exp_neg_I_smul_matrix_le (hH (e j))) t hN
  rw [show ∑ j, (H ∘ e) j = ∑ j, H j from Equiv.sum_comp e H] at h1
  refine h1.trans ?_
  have h2 : ∑ j, ∑ k with j < k, ‖(H ∘ e) j * (H ∘ e) k - (H ∘ e) k * (H ∘ e) j‖ ≤ S ^ 2 := by
    set a := fun j ↦ ‖H (e j)‖ with ha
    have hsum : ∑ j, a j ≤ S := (Equiv.sum_comp e fun j ↦ ‖H j‖).trans_le hS
    have h3 : (∑ j, a j) ^ 2 = ∑ j, ∑ k, a j * a k := by rw [sq, Finset.sum_mul_sum]
    have h4 : ∑ j, ∑ k with j < k, a j * a k = ∑ j, ∑ k with k < j, a j * a k := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm]
    have h5 : ∑ j, ∑ k with j < k, 2 * a j * a k ≤ ∑ j, ∑ k, a j * a k := by
      calc _ = ∑ j, ∑ k with j < k, a j * a k + ∑ j, ∑ k with k < j, a j * a k := by
            rw [← h4, ← two_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        _ ≤ _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← Finset.sum_union (Finset.disjoint_filter.2 fun k _ h h' ↦ lt_asymm h h')]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun k _ _ ↦ by positivity
    calc _ ≤ ∑ j, ∑ k with j < k, 2 * a j * a k :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ norm_mul_sub_mul_le _ _
      _ ≤ (∑ j, a j) ^ 2 := h5.trans_eq h3.symm
      _ ≤ S ^ 2 := by
          have : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          gcongr
  calc _ ≤ t ^ 2 / (2 * N) * S ^ 2 := by gcongr
    _ = _ := by ring

end Matrix

/-! ### The terms of the Hamiltonian of the register -/

section Register

variable {𝔼 κ : Type*} {f : 𝔼 → κ → ℕ} {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {Λ : Finset 𝔼} {M : ℕ} {o : 𝔼 → κ}

theorem compressMatrix_sum {A B τ : Type*} (j : A ↪ B) (s : Finset τ)
    (O : τ → ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) :
    compressMatrix j (∑ i ∈ s, O i) = ∑ i ∈ s, compressMatrix j (O i) := by
  ext x y
  rw [Matrix.sum_apply, compressMatrix_apply, sum_apply, ← inner_ketL2, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_ketL2, compressMatrix_apply]

open Classical in
variable (Φ Λ) in
/-- The regions in `Λ` with a term of the potential. -/
def activeRegions : Finset (Finset 𝔼) := Λ.powerset.filter fun Z ↦ Φ Z ≠ 0

open Classical in
variable (f Φ Λ M o) in
/-- **The terms of the Hamiltonian of the register**: the energies of the single sites and the terms
of the potential. -/
def registerTerm (E : 𝔼 → κ → ℝ) :
    Λ ⊕ activeRegions Φ Λ → Matrix (RegisterConfig f Λ M) (RegisterConfig f Λ M) ℂ :=
  Sum.elim (fun x ↦ Matrix.diagonal fun a ↦ (E x (a x).val : ℂ))
    fun Z ↦ compressMatrix (registerEmb f Λ M o) (Φ Z.val)

theorem registerMatrix_eq_sum (E : 𝔼 → κ → ℝ) :
    registerMatrix f Φ Λ M o E = ∑ j, registerTerm f Φ Λ M o E j := by
  classical
  rw [Fintype.sum_sum_type, registerMatrix]
  congr 1
  · ext a a'
    simp only [registerTerm, Sum.elim_inl, Matrix.sum_apply, Matrix.diagonal_apply]
    split_ifs with h
    · push_cast
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [registerEmb_apply_of_mem _ x.property]
    · simp
  · simp only [registerTerm, Sum.elim_inr]
    rw [Finset.sum_coe_sort (activeRegions Φ Λ)
      fun Z ↦ compressMatrix (registerEmb f Λ M o) (Φ Z), ← compressMatrix_sum, activeRegions,
      Finset.sum_filter_ne_zero, Potential.totalOn]

theorem isHermitian_registerTerm (hΦs : star Φ = Φ) (E : 𝔼 → κ → ℝ) (j) :
    (registerTerm f Φ Λ M o E j).IsHermitian := by
  classical
  rcases j with x | Z
  · exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun a ↦ Complex.conj_ofReal _)
  · ext a a'
    have h : (Φ Z.val : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (congrFun hΦs Z.val : star (Φ Z.val) = Φ Z.val)
    have h1 := h (ketL2 (registerEmb f Λ M o a)) (ketL2 (registerEmb f Λ M o a'))
    rw [registerTerm, Sum.elim_inr, Matrix.conjTranspose_apply, compressMatrix_apply,
      compressMatrix_apply, ← inner_ketL2, ← inner_ketL2, Complex.star_def, inner_conj_symm]
    exact h1

variable (f Φ Λ M o) in
/-- **The circuit on the register**: `N` steps of the first-order product formula, with one gate for
every site and one for every term of the potential. -/
def registerCircuit [Fintype (RegisterConfig f Λ M)] [DecidableEq (RegisterConfig f Λ M)]
    (E : 𝔼 → κ → ℝ) (t : ℝ) (N : ℕ) : Matrix (RegisterConfig f Λ M) (RegisterConfig f Λ M) ℂ :=
  familyTrotter (registerTerm f Φ Λ M o E) t N

end Register

namespace IsFiniteRange

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {f : 𝔼 → κ → ℕ}
  {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ}
  (h : IsFiniteRange Φ ρ s q χ K) {Λ : Finset 𝔼} {M : ℕ} {o : 𝔼 → κ}
include h

theorem sum_norm_activeRegions_le (h0 : Φ ∅ = 0) :
    ∑ Z ∈ activeRegions Φ Λ, ‖Φ Z‖ ≤ Λ.card * χ := by
  classical
  have h1 : ∀ Z ∈ activeRegions Φ Λ, ‖Φ Z‖ ≤ ∑ x ∈ Λ with x ∈ Z, ‖Φ Z‖ := fun Z hZ ↦ by
    obtain ⟨hZ1, hZ2⟩ := Finset.mem_filter.1 hZ
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 fun e : Z = ∅ ↦ hZ2 (e ▸ h0)
    exact Finset.single_le_sum (f := fun _ ↦ ‖Φ Z‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hZ1 hx, hx⟩)
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ x ∈ Λ, ∑ Z ∈ activeRegions Φ Λ, (if x ∈ Z then ‖Φ Z‖ else 0) ≤ χ := fun x _ ↦ by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (Finset.filter_subset _ _)) fun _ _ _ ↦ norm_nonneg _).trans ?_
    convert h.sum_le Λ x
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

variable [Fintype (RegisterConfig f Λ M)] [DecidableEq (RegisterConfig f Λ M)]

/-- The sum of the norms of the terms on the register. -/
theorem sum_norm_registerTerm_le (h0 : Φ ∅ = 0) {E : 𝔼 → κ → ℝ} {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ x ∈ Λ, ∀ a, f x a ≤ M → |E x a| ≤ w) :
    ∑ j, ‖registerTerm f Φ Λ M o E j‖ ≤ Λ.card * (w + χ) := by
  classical
  rw [Fintype.sum_sum_type, mul_add]
  refine add_le_add ?_ ?_
  · have h1 : ∀ x ∈ (Finset.univ : Finset Λ), ‖registerTerm f Φ Λ M o E (Sum.inl x)‖ ≤ w :=
      fun x _ ↦ by
        have e : registerTerm f Φ Λ M o E (Sum.inl x) =
            Matrix.diagonal fun a ↦ (E x (a x).val : ℂ) := by
          rw [registerTerm, Sum.elim_inl]
          congr!
        rw [e, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hw0]
        intro a
        rw [Complex.norm_real]
        exact hw x x.property _ (a x).property
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  · simp only [registerTerm, Sum.elim_inr]
    refine (Finset.sum_le_sum fun Z _ ↦
      norm_compressMatrix_le (registerEmb f Λ M o) (Φ Z.val)).trans ?_
    rw [Finset.sum_coe_sort (activeRegions Φ Λ) fun Z ↦ ‖Φ Z‖]
    exact h.sum_norm_activeRegions_le h0

/-- **The error of the circuit on the register**, `t² (n (w + χ))² / (2N)`. -/
theorem norm_exp_sub_registerCircuit_le (h0 : Φ ∅ = 0)
    {E : 𝔼 → κ → ℝ} {w : ℝ} (hw0 : 0 ≤ w) (hw : ∀ x ∈ Λ, ∀ a, f x a ≤ M → |E x a| ≤ w) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp (t • (-Complex.I • registerMatrix f Φ Λ M o E)) -
        registerCircuit f Φ Λ M o E t N‖ ≤ t ^ 2 * (Λ.card * (w + χ)) ^ 2 / (2 * N) := by
  have h1 := norm_exp_sub_familyTrotter_le (isHermitian_registerTerm h.star_eq E)
    (h.sum_norm_registerTerm_le (o := o) h0 hw0 hw) t hN
  rw [← registerMatrix_eq_sum] at h1
  have h2 : t • (-Complex.I • registerMatrix f Φ Λ M o E) =
      (-Complex.I * t) • registerMatrix f Φ Λ M o E := by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  rw [h2]
  exact h1

/-- A contraction `W` close to the evolution of the register, against this evolution, for the matrix
elements of an operator `Y`. -/
theorem norm_inner_registerFlow_sub_matrix_le {E : 𝔼 → κ → ℝ} {t δ : ℝ}
    {W : Matrix (RegisterConfig f Λ M) (RegisterConfig f Λ M) ℂ} (hW : ‖W‖ ≤ 1)
    (hVW : ‖NormedSpace.exp (t • (-Complex.I • registerMatrix f Φ Λ M o E)) - W‖ ≤ δ)
    (Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (φ φ' : RegisterConfig f Λ M → ℂ) :
    ‖⟪registerFlow f E h.star_eq Λ M t (finiteL2 (registerEmb f Λ M o) φ),
        Y (registerFlow f E h.star_eq Λ M t (finiteL2 (registerEmb f Λ M o) φ'))⟫_ℂ -
      star (W.mulVec φ) ⬝ᵥ (compressMatrix (registerEmb f Λ M o) Y).mulVec (W.mulVec φ')‖ ≤
      2 * δ * ‖Y‖ * ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  set j := registerEmb f Λ M o with hj
  set V := NormedSpace.exp (t • (-Complex.I • registerMatrix f Φ Λ M o E)) with hV
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hVW
  have hflow : ∀ φ, registerFlow f E h.star_eq Λ M t (finiteL2 j φ) =
      finiteL2 j (V.mulVec φ) := fun φ ↦ by
    rw [registerFlow_finiteL2 E h.star_eq h.isLocal φ t, hV]
    congr!
  have hsub : ∀ φ, finiteL2 j (V.mulVec φ) - finiteL2 j (W.mulVec φ) =
      finiteL2 j ((V - W).mulVec φ) := fun φ ↦ by
    rw [Matrix.sub_mulVec, sub_eq_iff_eq_add, ← finiteL2_add, sub_add_cancel]
  have hd : ∀ φ, ‖finiteL2 j (V.mulVec φ) - finiteL2 j (W.mulVec φ)‖ ≤ δ * ‖WithLp.toLp 2 φ‖ :=
    fun φ ↦ by
      rw [hsub, norm_finiteL2]
      exact (Matrix.l2_opNorm_mulVec (V - W) (WithLp.toLp 2 φ)).trans (by gcongr)
  have hWn : ∀ φ, ‖finiteL2 j (W.mulVec φ)‖ ≤ ‖WithLp.toLp 2 φ‖ := fun φ ↦ by
    rw [norm_finiteL2]
    refine (Matrix.l2_opNorm_mulVec W (WithLp.toLp 2 φ)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hW
  have hVn : ∀ φ, ‖finiteL2 j (V.mulVec φ)‖ = ‖WithLp.toLp 2 φ‖ := fun φ ↦ by
    rw [← hflow, ((registerFlow f E h.star_eq Λ M) t).norm_map, norm_finiteL2]
  have h2 : ‖⟪finiteL2 j (V.mulVec φ), Y (finiteL2 j (V.mulVec φ'))⟫_ℂ -
      ⟪finiteL2 j (W.mulVec φ), Y (finiteL2 j (W.mulVec φ'))⟫_ℂ‖ ≤
        2 * δ * ‖Y‖ * ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
    set u := finiteL2 j (V.mulVec φ)
    set u' := finiteL2 j (V.mulVec φ')
    set v := finiteL2 j (W.mulVec φ)
    set v' := finiteL2 j (W.mulVec φ')
    have e : ⟪u, Y u'⟫_ℂ - ⟪v, Y v'⟫_ℂ = ⟪u - v, Y u'⟫_ℂ + ⟪v, Y (u' - v')⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    rw [e]
    calc _ ≤ ‖u - v‖ * (‖Y‖ * ‖u'‖) + ‖v‖ * (‖Y‖ * ‖u' - v'‖) :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_inner_le_norm _ _).trans (by gcongr; exact Y.le_opNorm _))
            ((norm_inner_le_norm _ _).trans (by gcongr; exact Y.le_opNorm _)))
      _ ≤ δ * ‖WithLp.toLp 2 φ‖ * (‖Y‖ * ‖WithLp.toLp 2 φ'‖) +
            ‖WithLp.toLp 2 φ‖ * (‖Y‖ * (δ * ‖WithLp.toLp 2 φ'‖)) := by
          gcongr
          · exact hd φ
          · exact (hVn φ').le
          · exact hWn φ
          · exact hd φ'
      _ = _ := by ring
  rw [hflow, hflow, ← inner_finiteL2_apply]
  exact h2

/-- **A finite register for the dynamics of an infinite system.** Let `X` be an observable on sites
with `ρ ≤ r ≤ R`, and let `φ`, `φ'` be states of the register with the sites of the ball of radius
`R` and the heights at most `M = k + m`, whose own heights are at most `k`. If the contraction `W`
differs from the evolution of the register by at most `δ`, then it reproduces the matrix element of
`τ_t(X)`, the evolution of the infinite system, up to
`(ManyBody.registerError n s q χ K r R m t + 2δ) ‖X‖ ‖φ‖ ‖φ'‖`. -/
theorem norm_inner_dynamics_sub_matrix_le (hf : IsHeightStep f Φ) {E : 𝔼 → κ → ℝ}
    {S₀ : Finset 𝔼} {r R : ℕ} (hS : ∀ x ∈ S₀, ρ x ≤ r) (hrR : r ≤ R)
    {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) {k m : ℕ}
    [Fintype (RegisterConfig f (h.ball R) (k + m))]
    [DecidableEq (RegisterConfig f (h.ball R) (k + m))]
    {φ φ' : RegisterConfig f (h.ball R) (k + m) → ℂ}
    (hφ : ∀ a, φ a ≠ 0 → ∀ x : h.ball R, f x (a x) ≤ k)
    (hφ' : ∀ a, φ' a ≠ 0 → ∀ x : h.ball R, f x (a x) ≤ k) {t δ : ℝ}
    {W : Matrix (RegisterConfig f (h.ball R) (k + m)) (RegisterConfig f (h.ball R) (k + m)) ℂ}
    (hW : ‖W‖ ≤ 1)
    (hVW : ‖NormedSpace.exp (t • (-Complex.I • registerMatrix f Φ (h.ball R) (k + m) o E)) - W‖ ≤
      δ) :
    ‖⟪finiteL2 (registerEmb f (h.ball R) (k + m) o) φ,
        (h.isDecayingPotential.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (finiteL2 (registerEmb f (h.ball R) (k + m) o) φ')⟫_ℂ -
      star (W.mulVec φ) ⬝ᵥ
        (compressMatrix (registerEmb f (h.ball R) (k + m) o) X).mulVec (W.mulVec φ')‖ ≤
      (registerError (h.ball R).card s q χ K r R m t + 2 * δ) *
        ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  have hmem : ∀ φ : RegisterConfig f (h.ball R) (k + m) → ℂ,
      (∀ a, φ a ≠ 0 → ∀ x : h.ball R, f x (a x) ≤ k) →
        finiteL2 (registerEmb f (h.ball R) (k + m) o) φ ∈ registerSpace f (h.ball R) k :=
    fun φ hφ b hb ↦ by
      by_cases hb' : ∃ a, registerEmb f (h.ball R) (k + m) o a = b
      · obtain ⟨a, rfl⟩ := hb'
        rw [finiteL2_apply]
        by_contra h1
        refine hb fun x hx ↦ ?_
        rw [registerEmb_apply_of_mem _ hx]
        exact hφ a h1 ⟨x, hx⟩
      · push Not at hb'
        exact finiteL2_apply_of_notMem _ _ hb'
  have h1 := h.norm_inner_dynamics_sub_register_le hf E hS hrR hX (hmem φ hφ) (hmem φ' hφ') m t
  have h2 := h.norm_inner_registerFlow_sub_matrix_le (o := o) hW hVW X.val φ φ'
  rw [norm_finiteL2, norm_finiteL2] at h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **A circuit for the dynamics of an infinite system.** Let `X` be an observable on sites with
`ρ ≤ r ≤ R`, and let `φ`, `φ'` be states of the register with the sites of the ball of radius `R`
and the heights at most `M = k + m`, whose own heights are at most `k`. Let the on-site energies be
at most `w` on the register, which has `n` sites. The circuit `W` of `N` steps reproduces the matrix
element of `τ_t(X)`, the evolution of the infinite system, up to
`(ManyBody.registerError n s q χ K r R m t + t² (n (w + χ))² / N) ‖X‖ ‖φ‖ ‖φ'‖`. -/
theorem norm_inner_dynamics_sub_circuit_le (h0 : Φ ∅ = 0) (hf : IsHeightStep f Φ) {E : 𝔼 → κ → ℝ}
    {S₀ : Finset 𝔼} {r R : ℕ} (hS : ∀ x ∈ S₀, ρ x ≤ r) (hrR : r ≤ R)
    {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) {k m : ℕ}
    [Fintype (RegisterConfig f (h.ball R) (k + m))]
    [DecidableEq (RegisterConfig f (h.ball R) (k + m))]
    {φ φ' : RegisterConfig f (h.ball R) (k + m) → ℂ}
    (hφ : ∀ a, φ a ≠ 0 → ∀ x : h.ball R, f x (a x) ≤ k)
    (hφ' : ∀ a, φ' a ≠ 0 → ∀ x : h.ball R, f x (a x) ≤ k) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : ∀ x ∈ h.ball R, ∀ a, f x a ≤ k + m → |E x a| ≤ w) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖⟪finiteL2 (registerEmb f (h.ball R) (k + m) o) φ,
        (h.isDecayingPotential.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (finiteL2 (registerEmb f (h.ball R) (k + m) o) φ')⟫_ℂ -
      star ((registerCircuit f Φ (h.ball R) (k + m) o E t N).mulVec φ) ⬝ᵥ
        (compressMatrix (registerEmb f (h.ball R) (k + m) o) X).mulVec
          ((registerCircuit f Φ (h.ball R) (k + m) o E t N).mulVec φ')‖ ≤
      (registerError (h.ball R).card s q χ K r R m t +
          t ^ 2 * ((h.ball R).card * (w + χ)) ^ 2 / N) *
        ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  have h1 := h.norm_inner_dynamics_sub_matrix_le (o := o) hf hS hrR hX hφ hφ'
    (norm_familyTrotter_le (isHermitian_registerTerm h.star_eq E) t N)
    (h.norm_exp_sub_registerCircuit_le h0 hw0 hw t hN)
  refine h1.trans_eq ?_
  rw [show t ^ 2 * ((h.ball R).card * (w + χ)) ^ 2 / N =
    2 * (t ^ 2 * ((h.ball R).card * (w + χ)) ^ 2 / (2 * N)) by field_simp]

end IsFiniteRange

end ManyBody

end
