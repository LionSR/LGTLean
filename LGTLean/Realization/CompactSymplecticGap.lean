/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.SymplecticGroup
import LGTLean.Realization.UnitaryLinkHaar
import LGTLean.Realization.WeightGap

/-!
# The gap of the electric energy of an `Sp(N)` link

The compact symplectic group `Sp(N) = U(2N) ∩ Sp(2N, ℂ)` consists of the unitary `2N × 2N` matrices
`U` with `U J Uᵀ = J` for the canonical skew-symmetric matrix `J`
(`LGT.RepFunctions.compactSymplecticGroup`). On its link space, all representative functions of the
defining representation without truncation, in the normalization `tr(T_a T_b) = δ_{ab}/2` of the
trace of the defining representation of dimension `2N`, the electric energy `E² = Σ_a E_a²` has the
eigenvalue zero on the constants and **every other eigenvalue is at least `(2N + 1)/4`**, for every
`N ≥ 1` (`LGT.RepFunctions.hasLinkGap_compactSymplectic`). The bound is sharp
(`LGT.RepFunctions.isLeast_casimir_eigenvalue_compactSymplectic`): it is the value `Σ_a T_a T_a` of
the defining representation, the eigenvalue of the matrix entries. For `N = 1` it is `3/4`, the
value of `SU(2) = Sp(1)`.

**The proof** is the criterion of `LGTLean/Realization/WeightGap.lean`. Let `x ↦ x̄` be the
exchange of the two blocks of indices and `H_x = E_{xx} - E_{x̄x̄}`. The squares of the fields with
an index in `{x, x̄}` give `E² ≥ ¼ H_x² + (N/2) H_x`.

**The group `Sp(N)` is connected** (`LGT.RepFunctions.connectedSpace_compactSymplectic`). If `v` is
a unit eigenvector of `U` with an eigenvalue `λ ≠ 1`, then `J v̄` is one with the eigenvalue `λ̄`,
orthogonal to `v`. The matrix that multiplies `v` by `z` and `J v̄` by `z̄`, `|z| = 1`, and fixes
the orthogonal complement, belongs to `Sp(N)` and is connected to the identity. The product of `U`
with that matrix for `z = λ̄` has more fixed vectors than `U`. The topological statements mention no
gauge theory and belong in Mathlib.

## Main definitions

* `LGT.RepFunctions.compactSymplecticGroup` — the group `Sp(N)`, a subgroup of `U(2N)`.
* `LGT.RepFunctions.compactSymplecticHom` — its defining representation.

## Main results

* `LGT.RepFunctions.connectedSpace_compactSymplectic`,
  `LGT.RepFunctions.mem_lieAlgebra_compactSymplectic`
* `LGT.RepFunctions.hasLinkGap_compactSymplectic`,
  `LGT.RepFunctions.isLeast_casimir_eigenvalue_compactSymplectic`
-/

open Matrix ManyBody MeasureTheory NormedSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {l : Type*} [Fintype l] [DecidableEq l]

/-! ### The least eigenvalue for the Lie algebra `sp_{2N}` -/

/-- The sign of an index in the symplectic form: `1` in the first block and `-1` in the second. -/
private def blockSign : l ⊕ l → ℂ :=
  Sum.elim (fun _ ↦ 1) fun _ ↦ -1

omit [Fintype l] [DecidableEq l] in
private theorem blockSign_mul_self (x : l ⊕ l) : blockSign x * blockSign x = 1 := by
  cases x <;> simp [blockSign]

omit [Fintype l] [DecidableEq l] in
private theorem blockSign_swap (x : l ⊕ l) : blockSign x.swap = -blockSign x := by
  cases x <;> simp [blockSign]

omit [Fintype l] [DecidableEq l] in
private theorem star_blockSign (x : l ⊕ l) : star (blockSign x) = blockSign x := by
  cases x <;> simp [blockSign]

omit [Fintype l] [DecidableEq l] in
private theorem swap_ne (x : l ⊕ l) : x.swap ≠ x := by
  cases x <;> simp

omit [Fintype l] in
private theorem J_apply_eq (x y : l ⊕ l) :
    J l ℂ x y = if x.swap = y then -blockSign x else 0 := by
  cases x <;> cases y <;> simp [J, blockSign, Matrix.one_apply]
  split_ifs <;> simp

/-- The condition on the elements of `sp_{2N}` for the matrix entries. -/
private theorem mul_J_add_eq_zero_iff (X : Matrix (l ⊕ l) (l ⊕ l) ℂ) :
    X * J l ℂ + J l ℂ * Xᵀ = 0 ↔
      ∀ x y, X y.swap x.swap = -(blockSign x * blockSign y) * X x y := by
  have h : ∀ x y, (X * J l ℂ + J l ℂ * Xᵀ) x y =
      blockSign y * X x y.swap - blockSign x * X y x.swap := fun x y ↦ by
    have h1 : ∀ c : l ⊕ l, c.swap = y ↔ c = y.swap := fun c ↦
      ⟨fun h ↦ by rw [← h, Sum.swap_swap], fun h ↦ by rw [h, Sum.swap_swap]⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [J_apply_eq, h1, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, blockSign_swap, transpose_apply]
    ring
  constructor
  · intro h0 x y
    have h1 := h x y.swap
    rw [h0, Matrix.zero_apply, blockSign_swap, Sum.swap_swap] at h1
    linear_combination blockSign x * h1 - X y.swap x.swap * blockSign_mul_self x
  · intro h0
    ext x y
    have h1 := h0 x y.swap
    rw [Sum.swap_swap, blockSign_swap] at h1
    rw [h, h1, Matrix.zero_apply]
    linear_combination (-blockSign y * X x y.swap) * blockSign_mul_self x

section Symplectic

variable {G : Type*} [Group G] {D : G →* Matrix (l ⊕ l) (l ⊕ l) ℂ}
  (hL : ∀ X, X ∈ lieAlgebra D ↔ X * J l ℂ + J l ℂ * Xᵀ = 0)

/-- The projection `(E_{xy} - s_x s_y E_{ȳx̄})/2` of a matrix unit to `sp_{2N}`. -/
private def symplecticUnit (x y : l ⊕ l) : lieAlgebra D :=
  ⟨(1 / 2 : ℂ) • (Matrix.single x y 1 -
    (blockSign x * blockSign y) • Matrix.single y.swap x.swap 1), by
    rw [hL, mul_J_add_eq_zero_iff]
    intro a b
    have h1 : ∀ c d : l ⊕ l, c.swap = d.swap ↔ c = d := fun c d ↦
      Sum.swap_leftInverse.injective.eq_iff
    have h2 : ∀ c d : l ⊕ l, c = d.swap ↔ c.swap = d := fun c d ↦
      ⟨fun h ↦ by rw [h, Sum.swap_swap], fun h ↦ by rw [← h, Sum.swap_swap]⟩
    have hp : (if x = a ∧ y = b then (1 : ℂ) else 0) *
        (blockSign a * blockSign b - blockSign x * blockSign y) = 0 := by
      split_ifs with h
      · rw [h.1, h.2, sub_self, mul_zero]
      · rw [zero_mul]
    have hq : (if y.swap = a ∧ x.swap = b then (1 : ℂ) else 0) *
        (blockSign a * blockSign b - blockSign x * blockSign y) = 0 := by
      split_ifs with h
      · rw [← h.1, ← h.2, blockSign_swap, blockSign_swap]
        ring
      · rw [zero_mul]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, h1, h2, smul_eq_mul]
    simp only [and_comm (a := x.swap = b), and_comm (a := y = b)]
    have hx := blockSign_mul_self x
    have hy := blockSign_mul_self y
    linear_combination (1 / 2 : ℂ) * hp - (blockSign x * blockSign y / 2) * hq -
      (if y.swap = a ∧ x.swap = b then (1 : ℂ) else 0) / 2 *
        (hx * (blockSign y * blockSign y) + hy)⟩

private theorem conjTranspose_symplecticUnit (x y : l ⊕ l) :
    (symplecticUnit hL x y).val = (symplecticUnit hL y x).valᴴ := by
  simp [symplecticUnit, conjTranspose_smul, conjTranspose_sub, conjTranspose_single, star_blockSign,
    mul_comm]

private theorem trace_symplecticUnit_mul {ι : Type*} {T : ι → lieAlgebra D} (x y : l ⊕ l) (a : ι) :
    ((symplecticUnit hL x y).val * (T a).val).trace = (T a).val y x := by
  have h1 := (mul_J_add_eq_zero_iff _).1 ((hL _).1 (T a).property) y x
  change ((1 / 2 : ℂ) • (Matrix.single x y 1 -
    (blockSign x * blockSign y) • Matrix.single y.swap x.swap 1) * (T a).val).trace = _
  rw [smul_mul_assoc, sub_mul, trace_smul, trace_sub, smul_mul_assoc, trace_smul,
    Matrix.trace_single_mul, Matrix.trace_single_mul, h1]
  simp only [smul_eq_mul, one_mul]
  linear_combination ((T a).val y x / 2) * (blockSign_mul_self x * (blockSign y * blockSign y) +
    blockSign_mul_self y)

/-- The element `H_x = E_{xx} - E_{x̄x̄}`. -/
private def blockGen (x : l ⊕ l) : lieAlgebra D :=
  (2 : ℂ) • symplecticUnit hL x x

private theorem blockGen_val (x : l ⊕ l) :
    (blockGen hL x).val = Matrix.single x x 1 - Matrix.single x.swap x.swap 1 := by
  change (2 : ℂ) • (1 / 2 : ℂ) • (Matrix.single x x 1 -
    (blockSign x * blockSign x) • Matrix.single x.swap x.swap 1) = _
  rw [blockSign_mul_self, one_smul, smul_smul]
  norm_num

private theorem blockGen_swap (x : l ⊕ l) : blockGen hL x.swap = -blockGen hL x :=
  Subtype.ext (by
    change _ = -(blockGen hL x).val
    rw [blockGen_val, blockGen_val, Sum.swap_swap, neg_sub])

private theorem blockGen_cube (x : l ⊕ l) :
    (blockGen hL x).val * (blockGen hL x).val * (blockGen hL x).val = (blockGen hL x).val := by
  rw [blockGen_val]
  simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, mul_one, zero_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ (swap_ne x),
    Matrix.single_mul_single_of_ne _ _ _ _ (swap_ne x).symm]
  abel

/-- `[u_{xy}, u_{yx}] = (H_x - H_y)/4` for `y ≠ x, x̄`. -/
private theorem lie_symplecticUnit {x y : l ⊕ l} (h : y ≠ x) (h' : y ≠ x.swap) :
    ⁅symplecticUnit hL x y, symplecticUnit hL y x⁆ =
      (1 / 4 : ℂ) • (blockGen hL x - blockGen hL y) := by
  have h1 : y.swap ≠ x := fun h1 ↦ h' (by rw [← h1, Sum.swap_swap])
  have h2 : y.swap ≠ x.swap := fun h2 ↦ h (Sum.swap_leftInverse.injective h2)
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  change _ = (1 / 4 : ℂ) • ((blockGen hL x).val - (blockGen hL y).val)
  rw [blockGen_val, blockGen_val]
  simp only [symplecticUnit, sub_mul, mul_sub, Matrix.single_mul_single_same,
    smul_mul_assoc, mul_smul_comm, Matrix.single_mul_single_of_ne _ _ _ _ h',
    Matrix.single_mul_single_of_ne _ _ _ _ h'.symm, Matrix.single_mul_single_of_ne _ _ _ _ h1,
    Matrix.single_mul_single_of_ne _ _ _ _ h1.symm, mul_one, smul_zero, sub_zero, zero_sub]
  rcases mul_self_eq_one_iff.1 (blockSign_mul_self x) with hx | hx <;>
    rcases mul_self_eq_one_iff.1 (blockSign_mul_self y) with hy | hy <;>
      simp only [hx, hy] <;> module

/-- `[u_{xx̄}, u_{x̄x}] = H_x`. -/
private theorem lie_symplecticUnit_swap (x : l ⊕ l) :
    ⁅symplecticUnit hL x x.swap, symplecticUnit hL x.swap x⁆ = blockGen hL x := by
  have h : ∀ x : l ⊕ l, (symplecticUnit hL x x.swap).val = Matrix.single x x.swap 1 := fun x ↦ by
    change (1 / 2 : ℂ) • (Matrix.single x x.swap 1 -
      (blockSign x * blockSign x.swap) • Matrix.single x.swap.swap x.swap 1) = _
    rw [blockSign_swap, mul_neg, blockSign_mul_self, Sum.swap_swap]
    module
  have h' := h x.swap
  rw [Sum.swap_swap] at h'
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, h, h', blockGen_val, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, mul_one]

private theorem lieSpan_blockGen :
    LieSubmodule.lieSpan ℂ (lieAlgebra D) (Set.range (blockGen hL)) = ⊤ := by
  refine eq_top_iff.2 fun X _ ↦ ?_
  have h : X = ∑ x, ∑ y, X.val x y • symplecticUnit hL x y := by
    refine Subtype.ext ?_
    have h1 : (∑ x, ∑ y, X.val x y • symplecticUnit hL x y : lieAlgebra D).val =
        ∑ x, ∑ y, X.val x y • (symplecticUnit hL x y).val := by
      change (lieAlgebra D).toSubmodule.subtype _ = _
      simp only [map_sum, map_smul]
      rfl
    have h3 : ∀ x y, X.val x y • (symplecticUnit hL x y).val =
        (1 / 2 : ℂ) • (Matrix.single x y (X.val x y) +
          Matrix.single y.swap x.swap (X.val y.swap x.swap)) := fun x y ↦ by
      change X.val x y • (1 / 2 : ℂ) • (Matrix.single x y 1 -
        (blockSign x * blockSign y) • Matrix.single y.swap x.swap 1) = _
      rw [(mul_J_add_eq_zero_iff _).1 ((hL _).1 X.property) x y, smul_comm, smul_sub, smul_smul,
        Matrix.smul_single, Matrix.smul_single, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
        sub_eq_add_neg, Matrix.single_neg]
      congr 3
      ring
    have h2 : ∑ x : l ⊕ l, ∑ y : l ⊕ l,
        Matrix.single y.swap x.swap (X.val y.swap x.swap) = X.val := by
      conv_rhs => rw [Matrix.matrix_eq_sum_single X.val]
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.sumComm l l) _ _ fun y ↦ ?_
      exact Fintype.sum_equiv (Equiv.sumComm l l) _ _ fun x ↦ rfl
    rw [h1]
    simp only [h3, ← Finset.smul_sum, Finset.sum_add_distrib]
    rw [h2, ← Matrix.matrix_eq_sum_single]
    module
  rw [h]
  refine sum_mem fun x _ ↦ sum_mem fun y _ ↦ SMulMemClass.smul_mem _ ?_
  have hx : blockGen hL x ∈ LieSubmodule.lieSpan ℂ (lieAlgebra D) (Set.range (blockGen hL)) :=
    LieSubmodule.subset_lieSpan ⟨x, rfl⟩
  by_cases hxy : y = x
  · have h1 : symplecticUnit hL x y = (1 / 2 : ℂ) • blockGen hL x := by
      rw [blockGen, smul_smul, hxy]
      norm_num
    rw [h1]
    exact SMulMemClass.smul_mem _ hx
  -- otherwise `u_{xy}` is a multiple of `[H_x, u_{xy}]`
  have h1 : (if y = x.swap then 2 else 1 : ℂ) • symplecticUnit hL x y =
      -⁅symplecticUnit hL x y, blockGen hL x⁆ := by
    refine Subtype.ext ?_
    change _ • (symplecticUnit hL x y).val = -(⁅symplecticUnit hL x y, blockGen hL x⁆ : _).val
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, blockGen_val]
    have h2 : y.swap ≠ x.swap := fun h2 ↦ hxy (Sum.swap_leftInverse.injective h2)
    by_cases h' : y = x.swap
    · subst h'
      simp only [symplecticUnit, sub_mul, mul_sub, Matrix.single_mul_single_same, smul_mul_assoc,
        mul_smul_comm, Sum.swap_swap, Matrix.single_mul_single_of_ne _ _ _ _ (swap_ne x),
        mul_one, smul_zero, sub_zero, zero_sub, ite_true]
      module
    · have h3 : y.swap ≠ x := fun h1 ↦ h' (by rw [← h1, Sum.swap_swap])
      simp only [symplecticUnit, sub_mul, mul_sub, Matrix.single_mul_single_same, smul_mul_assoc,
        mul_smul_comm, Matrix.single_mul_single_of_ne _ _ _ _ (swap_ne x),
        Matrix.single_mul_single_of_ne _ _ _ _ hxy, Matrix.single_mul_single_of_ne _ _ _ _ h',
        Matrix.single_mul_single_of_ne _ _ _ _ h3.symm,
        Matrix.single_mul_single_of_ne _ _ _ _ h2.symm, mul_one, smul_zero, sub_zero, zero_sub,
        ite_eq_right h']
      module
  have h2 : (if y = x.swap then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
  rw [← one_smul ℂ (symplecticUnit hL x y), ← inv_mul_cancel₀ h2, mul_smul, h1]
  exact SMulMemClass.smul_mem _ (neg_mem (LieSubmodule.lie_mem _ hx))

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup (l ⊕ l) ℂ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

/-- `E² ≥ ¼ H_x² + (N/2) H_x`. -/
private theorem blockGen_le_casimir (hT : IsColourBasis T) (x : l ⊕ l) (f : Space D) :
    1 / 4 * (haarInner μ hD hU (leftGen D (blockGen hL x) f) (leftGen D (blockGen hL x) f)).re +
      (Fintype.card l : ℝ) / 2 * (haarInner μ hD hU f (leftGen D (blockGen hL x) f)).re ≤
        (haarInner μ hD hU f (casimir T f)).re := by
  set q : l ⊕ l → l ⊕ l → ℝ := fun x y ↦ (haarInner μ hD hU
    (leftGen D (symplecticUnit hL x y) f) (leftGen D (symplecticUnit hL x y) f)).re with hq
  have hq0 : ∀ x y, 0 ≤ q x y := fun x y ↦ haarInner_self_nonneg μ hD hU _
  have hE : (haarInner μ hD hU f (casimir T f)).re = (∑ x, ∑ y, q x y) / 2 :=
    re_haarInner_casimir_eq_units μ hD hU hT (trace_symplecticUnit_mul hL)
      (conjTranspose_symplecticUnit hL) f
  have hH : ∀ x, (haarInner μ hD hU (leftGen D (blockGen hL x) f)
      (leftGen D (blockGen hL x) f)).re = 4 * q x x := fun x ↦ by
    rw [blockGen, leftGen_smul, LinearMap.smul_apply, haarInner_smul_left, haarInner_smul_right,
      ← mul_assoc, show star (2 : ℂ) * 2 = ((4 : ℝ) : ℂ) by simp; norm_num,
      Complex.re_ofReal_mul]
  set F : l ⊕ l → ℝ := fun y ↦ (haarInner μ hD hU f (leftGen D (blockGen hL y) f)).re with hF
  have hneg : ∀ y, leftGen D (blockGen hL y.swap) f = (-1 : ℂ) • leftGen D (blockGen hL y) f :=
    fun y ↦ by
      rw [blockGen_swap, ← leftGenₗ_apply, map_neg, LinearMap.neg_apply, leftGenₗ_apply,
        neg_one_smul]
  have hFs : ∀ y, F y.swap = -F y := fun y ↦ by
    simp only [hF]
    rw [hneg, haarInner_smul_right]
    simp
  have hHs : q x.swap x.swap = q x x := by
    have h1 := hH x.swap
    rw [hneg, haarInner_smul_left, haarInner_smul_right, ← mul_assoc,
      show star (-1 : ℂ) * -1 = 1 by simp, one_mul, hH] at h1
    linarith
  have hlie : ∀ x y, y ≠ x → y ≠ x.swap → 1 / 4 * (F x - F y) ≤ q y x := fun x y h h' ↦ by
    have h1 := re_haarInner_lie_le μ hD hU (conjTranspose_symplecticUnit hL x y) f
    rw [lie_symplecticUnit hL h h', leftGen_smul, LinearMap.smul_apply, haarInner_smul_right,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      ← leftGenₗ_apply, map_sub, LinearMap.sub_apply, leftGenₗ_apply, leftGenₗ_apply,
      sub_eq_add_neg, haarInner_add_right, ← neg_one_smul ℂ (leftGen D (blockGen hL y) f),
      haarInner_smul_right, neg_one_mul, Complex.add_re, Complex.neg_re, ← sub_eq_add_neg] at h1
    exact h1
  have hy : ∀ y ∈ (Finset.univ.erase x).erase x.swap,
      1 / 2 * F x ≤ q x y + q x.swap y + q y x + q y x.swap := fun y hy ↦ by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    have h1 := hlie x y hy.2 hy.1
    have h2 := hlie y x.swap hy.1.symm fun h ↦ hy.2 (Sum.swap_leftInverse.injective h).symm
    rw [hFs] at h2
    linarith [hq0 x y, hq0 y x.swap]
  have hswap : F x ≤ q x.swap x := by
    have h1 := re_haarInner_lie_le μ hD hU (conjTranspose_symplecticUnit hL x x.swap) f
    rwa [lie_symplecticUnit_swap] at h1
  have hsum := sum_cross_le_sum hq0 (swap_ne x).symm
  have h1 := Finset.sum_le_sum hy
  have hcard : (((Finset.univ.erase x).erase x.swap).card : ℝ) = 2 * Fintype.card l - 2 := by
    have h2 : 1 < Fintype.card (l ⊕ l) := Fintype.one_lt_card_iff.2 ⟨x, x.swap, (swap_ne x).symm⟩
    rw [Finset.card_erase_of_mem (by simp [swap_ne]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Nat.sub_sub, Nat.cast_sub h2, Fintype.card_sum]
    push_cast
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at h1
  rw [hE, hH]
  linarith [hq0 x x.swap]

end Symplectic

section Gap

variable {G : Type*} [Group G] {D : G →* Matrix (l ⊕ l) (l ⊕ l) ℂ}
  (hL : ∀ X, X ∈ lieAlgebra D ↔ X * J l ℂ + J l ℂ * Xᵀ = 0) {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D}

include hL in
/-- **The Casimir number of the defining representation of `sp_{2N}`**: `Σ_a T_a T_a = (2N + 1)/4`.
-/
theorem IsColourBasis.sum_mul_self_of_mem_iff_symplectic (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = (((2 * (Fintype.card l : ℝ) + 1) / 4 : ℝ) : ℂ) • 1 := by
  rw [hT.sum_mul_self_eq_units (u := symplecticUnit hL) (trace_symplecticUnit_mul hL)]
  have h1 : ∀ x y : l ⊕ l, (symplecticUnit hL x y).val * (symplecticUnit hL y x).val =
      (1 / 4 : ℂ) • (Matrix.single x x 1 + Matrix.single y.swap y.swap 1) +
        (if x.swap = y then (1 / 2 : ℂ) • Matrix.single x x (1 : ℂ) else 0) := fun x y ↦ by
    by_cases hxy : x.swap = y
    · subst hxy
      simp only [symplecticUnit, blockSign_swap, sub_mul, mul_sub, Matrix.single_mul_single_same,
        smul_mul_assoc, mul_smul_comm, Sum.swap_swap, mul_one, ite_true]
      rcases mul_self_eq_one_iff.1 (blockSign_mul_self x) with hx | hx <;> simp only [hx] <;> module
    · have h2 : y.swap ≠ x := fun h ↦ hxy (by rw [← h, Sum.swap_swap])
      simp only [symplecticUnit, sub_mul, mul_sub, Matrix.single_mul_single_same, smul_mul_assoc,
        mul_smul_comm, Matrix.single_mul_single_of_ne _ _ _ _ hxy,
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hxy), ite_eq_right hxy, mul_one,
        smul_zero, sub_zero, zero_sub]
      rcases mul_self_eq_one_iff.1 (blockSign_mul_self x) with hx | hx <;>
        rcases mul_self_eq_one_iff.1 (blockSign_mul_self y) with hy | hy <;>
          simp only [hx, hy] <;> module
  have h2 : ∑ x : l ⊕ l, Matrix.single x x (1 : ℂ) = 1 := by
    rw [Matrix.sum_single_eq_diagonal, Matrix.diagonal_one]
  have h3 : ∑ x : l ⊕ l, Matrix.single x.swap x.swap (1 : ℂ) = 1 := by
    rw [← h2]
    exact Fintype.sum_equiv (Equiv.sumComm l l) _ _ fun x ↦ rfl
  simp only [h1, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, h2, h3, Finset.card_univ, Fintype.card_sum,
    ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup (l ⊕ l) ℂ)

include hD hU hL

/-- **The least nonzero electric energy for the Lie algebra `sp_{2N}(ℂ)`**: for a continuous unitary
representation of a compact group by `2N × 2N` matrices with this complexified Lie algebra, an
eigenvalue of `E²` is zero or at least `(2N + 1)/4`. The group need not be connected. -/
theorem casimir_eigenvalue_of_mem_iff_symplectic (hT : IsColourBasis T) {f : Space D} (hf : f ≠ 0)
    {t : ℝ} (ht : casimir T f = (t : ℂ) • f) : t = 0 ∨ (2 * (Fintype.card l : ℝ) + 1) / 4 ≤ t := by
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have h := add_le_casimir_eigenvalue (Measure.haarMeasure ⊤) hD hU hT (H := blockGen hL)
    (blockGen_cube hL) (fun x ↦ ⟨x.swap, blockGen_swap hL x⟩) (lieSpan_blockGen hL)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity : (0 : ℝ) ≤ (Fintype.card l : ℝ) / 2)
    (blockGen_le_casimir hL (Measure.haarMeasure ⊤) hD hU hT) hf ht
  rwa [show 1 / 4 + (Fintype.card l : ℝ) / 2 = (2 * (Fintype.card l : ℝ) + 1) / 4 by ring] at h

/-- **The link gap for the Lie algebra `sp_{2N}(ℂ)`**, for a compact connected group. -/
theorem hasLinkGap_of_mem_iff_symplectic [ConnectedSpace G] (hT : IsColourBasis T) :
    HasLinkGap T ((2 * (Fintype.card l : ℝ) + 1) / 4) :=
  .of_connected hD hU hT (by positivity) fun _ hf _ ht ↦
    casimir_eigenvalue_of_mem_iff_symplectic hL hD hU hT hf ht

end Gap

/-! ### The group `Sp(N)` -/

variable (l) in
/-- **The compact symplectic group** `Sp(N) = U(2N) ∩ Sp(2N, ℂ)`: the unitary matrices `U` with
`U J Uᵀ = J`. -/
def compactSymplecticGroup : Subgroup (unitaryGroup (l ⊕ l) ℂ) where
  carrier := {U | U.val ∈ symplecticGroup l ℂ}
  mul_mem' hU hV := (symplecticGroup l ℂ).mul_mem hU hV
  one_mem' := one_mem (symplecticGroup l ℂ)
  inv_mem' {U} hU := by
    have h := (⟨U.val, hU⟩ : symplecticGroup l ℂ)⁻¹.property
    rw [SymplecticGroup.coe_inv'] at h
    have h1 : (U⁻¹).val = (U.val)⁻¹ :=
      (inv_eq_left_inv (congrArg Subtype.val (inv_mul_cancel U))).symm
    change (U⁻¹).val ∈ symplecticGroup l ℂ
    rwa [h1]

variable (l) in
/-- **The defining representation of `Sp(N)`** by complex `2N × 2N` matrices. -/
def compactSymplecticHom : compactSymplecticGroup l →* Matrix (l ⊕ l) (l ⊕ l) ℂ :=
  (unitaryHom (l ⊕ l)).comp (compactSymplecticGroup l).subtype

@[simp]
theorem compactSymplecticHom_apply (g : compactSymplecticGroup l) :
    compactSymplecticHom l g = g.val.val :=
  rfl

theorem compactSymplecticHom_mem_unitaryGroup (g : compactSymplecticGroup l) :
    compactSymplecticHom l g ∈ unitaryGroup (l ⊕ l) ℂ :=
  g.val.property

theorem compactSymplecticHom_mul_J_mul_transpose (g : compactSymplecticGroup l) :
    compactSymplecticHom l g * J l ℂ * (compactSymplecticHom l g)ᵀ = J l ℂ :=
  SymplecticGroup.mem_iff.1 (show g.val.val ∈ symplecticGroup l ℂ from g.property)

theorem compactSymplecticHom_injective : Function.Injective (compactSymplecticHom l) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem continuous_compactSymplecticHom : Continuous (compactSymplecticHom l) :=
  continuous_subtypeVal.comp continuous_subtypeVal

theorem mem_compactSymplecticGroup_iff {U : unitaryGroup (l ⊕ l) ℂ} :
    U ∈ compactSymplecticGroup l ↔ U.val * J l ℂ * U.valᵀ = J l ℂ :=
  SymplecticGroup.mem_iff (A := U.val)

/-- **`Sp(N)` is compact**, a closed subgroup of `U(2N)`. -/
instance instCompactSpaceCompactSymplectic : CompactSpace (compactSymplecticGroup l) := by
  have h : IsClosed (compactSymplecticGroup l : Set (unitaryGroup (l ⊕ l) ℂ)) := by
    have : (compactSymplecticGroup l : Set (unitaryGroup (l ⊕ l) ℂ)) =
        {U | U.val * J l ℂ * U.valᵀ = J l ℂ} := 
          Set.ext fun U ↦ mem_compactSymplecticGroup_iff
    rw [this]
    exact isClosed_eq ((continuous_subtypeVal.matrix_mul continuous_const).matrix_mul
      continuous_subtypeVal.matrix_transpose) continuous_const
  exact isCompact_iff_compactSpace.1 h.isCompact

omit [Fintype l] in
theorem conjTranspose_J : (J l ℂ)ᴴ = -J l ℂ := by
  rw [conjTranspose, J_transpose, Matrix.map_neg _ (fun _ ↦ star_neg _)]
  exact congrArg _ (map_J l (starRingEnd ℂ))

/-- The Lie algebra `sp_{2N}(ℂ)` is closed under the adjoint. -/
private theorem conjTranspose_mul_J_add {X : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hX : X * J l ℂ + J l ℂ * Xᵀ = 0) : Xᴴ * J l ℂ + J l ℂ * Xᴴᵀ = 0 := by
  refine (mul_J_add_eq_zero_iff _).2 fun x y ↦ ?_
  rw [conjTranspose_apply, conjTranspose_apply, (mul_J_add_eq_zero_iff _).1 hX y x, star_mul',
    star_neg, star_mul', star_blockSign, star_blockSign, mul_comm (blockSign y)]

/-- **The complexified Lie algebra of `Sp(N)`** is `sp_{2N}(ℂ) = {X | X J + J Xᵀ = 0}`. -/
theorem mem_lieAlgebra_compactSymplectic (X : Matrix (l ⊕ l) (l ⊕ l) ℂ) :
    X ∈ lieAlgebra (compactSymplecticHom l) ↔ X * J l ℂ + J l ℂ * Xᵀ = 0 := by
  refine ⟨fun hX ↦ mul_add_mul_transpose_eq_zero compactSymplecticHom_mul_J_mul_transpose ⟨X, hX⟩,
    fun hX ↦ ?_⟩
  have key : ∀ T : Matrix (l ⊕ l) (l ⊕ l) ℂ, T.IsHermitian → T * J l ℂ + J l ℂ * Tᵀ = 0 →
      T ∈ (lieAlgebra (compactSymplecticHom l)).toSubmodule := fun T hT hT' ↦ by
    have hE : ∀ t : ℝ, exp ((t * Complex.I : ℂ) • T) ∈ symplecticGroup l ℂ := fun t ↦ by
      have hu : IsUnit (J l ℂ) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_J l ℂ)
      have h1 : J l ℂ * ((t * Complex.I : ℂ) • T)ᵀ * (J l ℂ)⁻¹ = -((t * Complex.I : ℂ) • T) := by
        rw [transpose_smul, mul_smul_comm, eq_neg_of_add_eq_zero_right hT', smul_mul_assoc,
          Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_J l ℂ),
          Matrix.mul_one, smul_neg]
      have h2 := Matrix.exp_conj (J l ℂ) ((t * Complex.I : ℂ) • T)ᵀ hu
      rw [h1, Matrix.exp_transpose] at h2
      have h3 : exp ((t * Complex.I : ℂ) • T) * exp (-((t * Complex.I : ℂ) • T)) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _
          (Commute.neg_right (Commute.refl ((t * Complex.I : ℂ) • T))), add_neg_cancel, exp_zero]
      rw [SymplecticGroup.mem_iff]
      calc _ = exp ((t * Complex.I : ℂ) • T) *
            (J l ℂ * (exp ((t * Complex.I : ℂ) • T))ᵀ * (J l ℂ)⁻¹) * J l ℂ := by
            simp only [Matrix.mul_assoc]
            rw [Matrix.nonsing_inv_mul _ (isUnit_det_J l ℂ), Matrix.mul_one]
        _ = J l ℂ := by rw [← h2, h3, Matrix.one_mul]
    exact IsOneParameter.mem_lieAlgebra (γ := fun t ↦
      ⟨⟨exp ((t * Complex.I : ℂ) • T), exp_mem_unitaryGroup hT t⟩,
        mem_compactSymplecticGroup_iff.2 (SymplecticGroup.mem_iff.1 (hE t))⟩)
      ⟨Subtype.ext (Subtype.ext (by simp)), fun t ↦ rfl⟩
  have h1 := conjTranspose_mul_J_add hX
  refine mem_of_hermitian_parts (key _ (isHermitian_add_conjTranspose X) ?_)
    (key _ (isHermitian_I_smul_sub_conjTranspose X) ?_)
  · rw [transpose_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_add_add_comm, hX, h1, add_zero]
  · rw [transpose_smul, transpose_sub, smul_mul_assoc, mul_smul_comm, Matrix.sub_mul,
      Matrix.mul_sub, ← smul_add]
    rw [show X * J l ℂ - Xᴴ * J l ℂ + (J l ℂ * Xᵀ - J l ℂ * Xᴴᵀ) =
      (X * J l ℂ + J l ℂ * Xᵀ) - (Xᴴ * J l ℂ + J l ℂ * Xᴴᵀ) by abel, hX, h1, sub_zero, smul_zero]

/-- **`Sp(N)` has normalized Hermitian generators**, `tr(T_a T_b) = δ_{ab}/2`. -/
theorem exists_isColourBasis_compactSymplectic :
    ∃ (m : ℕ) (T : Fin m → lieAlgebra (compactSymplecticHom l)),
      (∀ a, (T a).val.IsHermitian) ∧ IsColourBasis T :=
  exists_isColourBasis_of_conjTranspose_mem fun X hX ↦
    (mem_lieAlgebra_compactSymplectic _).2
      (conjTranspose_mul_J_add ((mem_lieAlgebra_compactSymplectic X).1 hX))

/-! ### `Sp(N)` is connected -/

section Connected

variable {v : l ⊕ l → ℂ}

private theorem star_J_mulVec (v : l ⊕ l → ℂ) : star (J l ℂ *ᵥ star v) = J l ℂ *ᵥ v := by
  rw [star_mulVec, star_star, conjTranspose_J, vecMul_neg, ← mulVec_transpose, J_transpose,
    neg_mulVec, neg_neg]

private theorem J_mulVec_J_mulVec (v : l ⊕ l → ℂ) : J l ℂ *ᵥ (J l ℂ *ᵥ v) = -v := by
  rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]

private theorem vecMul_J (v : l ⊕ l → ℂ) : v ᵥ* J l ℂ = -(J l ℂ *ᵥ v) := by
  rw [← mulVec_transpose, J_transpose, neg_mulVec]

private theorem dotProduct_J_self (v : l ⊕ l → ℂ) : v ⬝ᵥ (J l ℂ *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (J l ℂ *ᵥ v) = -(v ⬝ᵥ (J l ℂ *ᵥ v)) := by
    conv_lhs => rw [dotProduct_mulVec, vecMul_J, neg_dotProduct, dotProduct_comm]
  exact self_eq_neg.1 h

/-- The matrix that multiplies `v` by `z` and `J v̄` by `z̄` and fixes the orthogonal complement. -/
private def twist (v : l ⊕ l → ℂ) (z : ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ :=
  1 + (z - 1) • vecMulVec v (star v) +
    (star z - 1) • vecMulVec (J l ℂ *ᵥ star v) (star (J l ℂ *ᵥ star v))

private theorem dotProduct_J_star (hv : star v ⬝ᵥ v = 1) :
    star (J l ℂ *ᵥ star v) ⬝ᵥ (J l ℂ *ᵥ star v) = 1 := by
  rw [star_J_mulVec, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec,
    J_mulVec_J_mulVec, neg_neg, dotProduct_comm, hv]

private theorem dotProduct_star_J (v : l ⊕ l → ℂ) : star v ⬝ᵥ (J l ℂ *ᵥ star v) = 0 :=
  dotProduct_J_self _

private theorem dotProduct_J_star_self (v : l ⊕ l → ℂ) : star (J l ℂ *ᵥ star v) ⬝ᵥ v = 0 := by
  rw [star_J_mulVec, dotProduct_comm, dotProduct_J_self]

private theorem twist_mul_twist (hv : star v ⬝ᵥ v = 1) {z : ℂ} (hz : z * star z = 1) :
    twist v z * twist v (star z) = 1 := by
  have h1 := dotProduct_J_star hv
  have h2 := dotProduct_star_J v
  have h3 := dotProduct_J_star_self v
  have hz' : star z * z = 1 := by rw [mul_comm, hz]
  rw [twist, twist, star_star]
  generalize J l ℂ *ᵥ star v = w at *
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm,
    vecMulVec_mul_vecMulVec, hv, h1, h2, h3, one_smul, zero_smul, vecMulVec_zero, smul_zero,
    add_zero]
  have h4 : (z - 1) * (star z - 1) = -(z - 1) - (star z - 1) := by linear_combination hz
  have h5 : (star z - 1) * (z - 1) = -(z - 1) - (star z - 1) := by linear_combination hz'
  rw [h4, h5]
  module

private theorem conjTranspose_twist (z : ℂ) : (twist v z)ᴴ = twist v (star z) := by
  simp only [twist, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    conjTranspose_vecMulVec, star_star, star_sub, star_one]

private theorem twist_mul_J (z : ℂ) : twist v z * J l ℂ = J l ℂ * (twist v (star z))ᵀ := by
  have h1 : vecMulVec v (star v) * J l ℂ =
      J l ℂ * (vecMulVec (J l ℂ *ᵥ star v) (star (J l ℂ *ᵥ star v)))ᵀ := by
    rw [transpose_vecMulVec, vecMulVec_mul, vecMul_J, mul_vecMulVec, star_J_mulVec,
      J_mulVec_J_mulVec, vecMulVec_neg, neg_vecMulVec]
  have h2 : vecMulVec (J l ℂ *ᵥ star v) (star (J l ℂ *ᵥ star v)) * J l ℂ =
      J l ℂ * (vecMulVec v (star v))ᵀ := by
    rw [transpose_vecMulVec, vecMulVec_mul, vecMul_J, mul_vecMulVec, star_J_mulVec,
      J_mulVec_J_mulVec, neg_neg]
  simp only [twist, star_star, add_mul, transpose_add, transpose_smul, transpose_one, mul_add,
    smul_mul_assoc, mul_smul_comm, h1, h2, Matrix.one_mul, Matrix.mul_one]
  abel

private theorem twist_mem (hv : star v ⬝ᵥ v = 1) {z : ℂ} (hz : z * star z = 1) :
    ∃ h : twist v z ∈ unitaryGroup (l ⊕ l) ℂ, (⟨_, h⟩ : unitaryGroup (l ⊕ l) ℂ) ∈
      compactSymplecticGroup l := by
  refine ⟨mem_unitaryGroup_iff.2 ?_, mem_compactSymplecticGroup_iff.2 ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_twist, twist_mul_twist hv hz]
  · change twist v z * J l ℂ * (twist v z)ᵀ = J l ℂ
    rw [twist_mul_J, Matrix.mul_assoc, ← transpose_mul, twist_mul_twist hv hz, transpose_one,
      Matrix.mul_one]

private theorem twist_mem_component (hv : star v ⬝ᵥ v = 1) {z : ℂ} (hz : z * star z = 1) :
    (⟨⟨_, (twist_mem hv hz).choose⟩, (twist_mem hv hz).choose_spec⟩ : compactSymplecticGroup l) ∈
      Subgroup.connectedComponentOfOne (compactSymplecticGroup l) := by
  have hs : IsConnected (Metric.sphere (0 : ℂ) 1) :=
    isConnected_sphere (by
      rw [Complex.rank_real_complex]
      norm_num) 0 zero_le_one
  have := isConnected_iff_connectedSpace.1 hs
  have hs1 : ∀ w : ℂ, ‖w‖ = 1 ↔ w * star w = 1 := fun w ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).symm
  let φ : Metric.sphere (0 : ℂ) 1 → compactSymplecticGroup l := fun w ↦
    ⟨⟨_, (twist_mem hv ((hs1 _).1 (mem_sphere_zero_iff_norm.1 w.property))).choose⟩,
      (twist_mem hv ((hs1 _).1 (mem_sphere_zero_iff_norm.1 w.property))).choose_spec⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold twist
    exact (continuous_const.add ((continuous_subtypeVal.sub continuous_const).smul
      continuous_const)).add (((continuous_star.comp continuous_subtypeVal).sub
        continuous_const).smul continuous_const)
  have h1 : (1 : compactSymplecticGroup l) ∈ Set.range φ :=
    ⟨⟨1, by simp⟩, Subtype.ext (Subtype.ext (by
      change twist v 1 = 1
      simp [twist]))⟩
  exact (isPreconnected_range hφ).subset_connectedComponent h1
    ⟨⟨z, mem_sphere_zero_iff_norm.2 ((hs1 z).2 hz)⟩, rfl⟩

private theorem twist_mulVec (z : ℂ) (x : l ⊕ l → ℂ) : twist v z *ᵥ x =
    x + ((z - 1) * (star v ⬝ᵥ x)) • v +
      ((star z - 1) * (star (J l ℂ *ᵥ star v) ⬝ᵥ x)) • (J l ℂ *ᵥ star v) := by
  simp only [twist, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]

/-- An eigenvector of a unitary matrix with an eigenvalue `≠ 1` is orthogonal to the fixed
vectors. -/
private theorem dotProduct_eq_zero_of_fixed {U : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hU : U ∈ unitaryGroup (l ⊕ l) ℂ) {v x : l ⊕ l → ℂ} {z : ℂ} (hz : z ≠ 1)
    (hv : U *ᵥ v = z • v) (hx : U *ᵥ x = x) : star x ⬝ᵥ v = 0 := by
  have h1 : star (U *ᵥ x) ⬝ᵥ (U *ᵥ v) = star x ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hU, vecMul_one]
  rw [hx, hv, dotProduct_smul, smul_eq_mul] at h1
  have h2 : (z - 1) * (star x ⬝ᵥ v) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hz)

/-- A unitary matrix that is not the identity has a unit eigenvector with an eigenvalue `≠ 1`. -/
private theorem exists_eigenvector_ne_one {U : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hU : U ∈ unitaryGroup (l ⊕ l) ℂ) (h1 : U ≠ 1) :
    ∃ (v : l ⊕ l → ℂ) (z : ℂ), star v ⬝ᵥ v = 1 ∧ z * star z = 1 ∧ z ≠ 1 ∧ U *ᵥ v = z • v := by
  obtain ⟨V, θ, hV, hV', hUV⟩ := exists_eq_conj_diagonal_exp hU
  obtain ⟨i, hi⟩ : ∃ i, Complex.exp (θ i * Complex.I) ≠ 1 := by
    by_contra! h
    refine h1 ?_
    rw [hUV]
    simp only [h, diagonal_one, Matrix.mul_one, hV']
  refine ⟨V *ᵥ Pi.single i 1, Complex.exp (θ i * Complex.I), ?_, ?_, hi, ?_⟩
  · rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one]
    simp
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  · rw [hUV, mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one, ← mulVec_mulVec,
      diagonal_mulVec_single, mul_one, ← mulVec_smul]
    congr 1
    rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- **`Sp(N)` is connected.** -/
instance connectedSpace_compactSymplectic : ConnectedSpace (compactSymplecticGroup l) := by
  let F : Matrix (l ⊕ l) (l ⊕ l) ℂ → Submodule ℂ (l ⊕ l → ℂ) := fun U ↦
    LinearMap.ker (Matrix.toLin' U - 1)
  have hF : ∀ U x, x ∈ F U ↔ U *ᵥ x = x := fun U x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  -- induction on the codimension of the space of fixed vectors
  have key : ∀ (k : ℕ) (g : compactSymplecticGroup l),
      Module.finrank ℂ (l ⊕ l → ℂ) - Module.finrank ℂ (F g.val.val) = k →
        g ∈ Subgroup.connectedComponentOfOne (compactSymplecticGroup l) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro g hk
      by_cases h1 : g.val.val = 1
      · rw [show g = 1 from Subtype.ext (Subtype.ext h1)]
        exact one_mem _
      obtain ⟨v, z, hv, hz, hz1, hgv⟩ := exists_eigenvector_ne_one g.val.property h1
      have hz' : star z * star (star z) = 1 := by rw [star_star, mul_comm, hz]
      have hz1' : star z ≠ 1 := fun h ↦ hz1 (by rw [← star_star z, h, star_one])
      set w := J l ℂ *ᵥ star v with hw
      have hgw : g.val.val *ᵥ w = star z • w := by
        have h2 : g.val.val * J l ℂ = J l ℂ * (g.val.val)ᴴᵀ := by
          have h3 := compactSymplecticHom_mul_J_mul_transpose g
          have h4 : (g.val.val)ᵀ * (g.val.val)ᴴᵀ = 1 := by
            rw [← transpose_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 g.val.property,
              transpose_one]
          calc _ = g.val.val * J l ℂ * ((g.val.val)ᵀ * (g.val.val)ᴴᵀ) := by
                rw [h4, Matrix.mul_one]
            _ = _ := by
                rw [← Matrix.mul_assoc]
                exact congrArg (· * _) h3
        have h5 : (g.val.val)ᴴᵀ *ᵥ star v = star z • star v := by
          rw [mulVec_transpose, ← star_mulVec, hgv, star_smul]
        rw [hw, mulVec_mulVec, h2, ← mulVec_mulVec, h5, mulVec_smul]
      let s : compactSymplecticGroup l :=
        ⟨⟨_, (twist_mem hv hz').choose⟩, (twist_mem hv hz').choose_spec⟩
      have hs : s ∈ Subgroup.connectedComponentOfOne (compactSymplecticGroup l) :=
        twist_mem_component hv hz'
      have hsv : ∀ x, (g * s).val.val *ᵥ x = g.val.val *ᵥ (twist v (star z) *ᵥ x) := fun x ↦
        (mulVec_mulVec _ _ _).symm
      have hlt : F g.val.val < F (g * s).val.val := by
        refine lt_of_le_of_ne (fun x hx ↦ ?_) fun h ↦ ?_
        · rw [hF] at hx ⊢
          have h2 := dotProduct_eq_zero_of_fixed g.val.property hz1 hgv hx
          have h3 := dotProduct_eq_zero_of_fixed g.val.property hz1' hgw hx
          have h2' : star v ⬝ᵥ x = 0 := by
            rw [star_dotProduct, h2, star_zero]
          have h3' : star w ⬝ᵥ x = 0 := by
            rw [star_dotProduct, h3, star_zero]
          rw [hsv, twist_mulVec, h2', ← hw, h3', mul_zero, mul_zero, zero_smul, zero_smul,
            add_zero, add_zero, hx]
        · have h2 : v ∈ F (g * s).val.val := by
            rw [hF, hsv, twist_mulVec, hv, dotProduct_J_star_self, mul_zero, zero_smul, add_zero,
              mul_one, sub_smul, one_smul, add_sub_cancel, mulVec_smul, hgv, smul_smul,
              mul_comm, hz, one_smul]
          rw [← h, hF, hgv] at h2
          have h3 : (z - 1) • v = 0 := by rw [sub_smul, one_smul, h2, sub_self]
          rcases smul_eq_zero.1 h3 with h3 | h3
          · exact hz1 (sub_eq_zero.1 h3)
          · rw [h3, dotProduct_zero] at hv
            exact zero_ne_one hv
      have hfin := Submodule.finrank_lt_finrank_of_lt hlt
      have hle := Submodule.finrank_le (F (g * s).val.val)
      have h2 := ih _ (by omega) (g * s) rfl
      exact ((Subgroup.connectedComponentOfOne _).mul_mem_cancel_right hs).1 h2
  exact connectedSpace_iff_connectedComponent.2 ⟨1, Set.eq_univ_of_forall fun g ↦ key _ g rfl⟩

end Connected

/-! ### The gap for `Sp(N)` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (compactSymplecticHom l)}

/-- **The Casimir number of the defining representation of `Sp(N)`** is `(2N + 1)/4`. -/
theorem IsColourBasis.sum_mul_self_compactSymplectic (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = (((2 * (Fintype.card l : ℝ) + 1) / 4 : ℝ) : ℂ) • 1 :=
  hT.sum_mul_self_of_mem_iff_symplectic mem_lieAlgebra_compactSymplectic

/-- **The gap of the electric energy of an `Sp(N)` link** is `(2N + 1)/4` in the normalization
`tr(T_a T_b) = δ_{ab}/2` of the trace of the defining representation of dimension `2N`. -/
theorem hasLinkGap_compactSymplectic (hT : IsColourBasis T) :
    HasLinkGap T ((2 * (Fintype.card l : ℝ) + 1) / 4) :=
  hasLinkGap_of_mem_iff_symplectic mem_lieAlgebra_compactSymplectic continuous_compactSymplecticHom
    compactSymplecticHom_mem_unitaryGroup hT

/-- **The least nonzero eigenvalue of the electric energy of an `Sp(N)` link**, `N ≥ 1`, is
`(2N + 1)/4`, attained by the matrix entries. For `N = 1` it is the value `3/4` of `SU(2)`. -/
theorem isLeast_casimir_eigenvalue_compactSymplectic [Nonempty l] (hT : IsColourBasis T) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ f : Space (compactSymplecticHom l), f ≠ 0 ∧
      casimir T f = (t : ℂ) • f} ((2 * (Fintype.card l : ℝ) + 1) / 4) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (l ⊕ l))
  refine (hasLinkGap_compactSymplectic hT).isLeast (f := coeff _ i i) (fun h ↦ ?_)
    (casimir_coeff_of_eq_smul hT.sum_mul_self_compactSymplectic i i)
  have := congrArg (fun f : Space (compactSymplecticHom l) ↦ f.val 1) h
  simp at this

end RepFunctions

end LGT

end
