/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Wigner
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Schur's lemma for the Wigner matrices on `SU(2)`

The Wigner matrices `D^j(M)` of `LGTLean/Realization/SU2Wigner.lean`, restricted to the group
`SU(2)` of unitary `2 × 2` matrices of determinant one, are irreducible and pairwise inequivalent:
a matrix `A` with `D^j(g) A = A D^{j'}(g)` for every `g ∈ SU(2)` is a scalar multiple of the
identity when `j = j'` (`LGT.SU2Irreps.eq_smul_one_of_forall_wigner_mul_eq`) and vanishes when
`j ≠ j'` (`LGT.SU2Irreps.eq_zero_of_forall_wigner_mul_eq`). This is the form of Schur's lemma that
the orthogonality of the matrix coefficients needs (`LGTLean/Realization/SU2Haar.lean`), and the
algebraic input of the identification of the link space with `L²(SU(2))` (arXiv:1409.3085v2,
equation `Fourier`, lines 92–98 and 690–697; arXiv:1511.08426, equation `FTrans`, lines 188–193
and 232).

## Proof

Two elements of `SU(2)` suffice.

* The diagonal matrix `diag(ζ, ζ̄)` with `ζ` a primitive root of unity of order `2j + 2j' + 1`
  acts on `|j μ⟩` by `ζ^{2μ}`, with distinct weights for distinct `μ`, so an intertwiner preserves
  the weights: `A_{ab} = 0` unless `j - μ_a = j' - μ'_b` in the labelling `a = j + μ`
  (`LGT.SU2Irreps.eq_of_wigner_diagonal_mul_eq`). For `j = j'` this makes `A` diagonal.
* The rotation `R = [[3/5, -4/5], [4/5, 3/5]]` factors as a lower unipotent, a diagonal and an
  upper unipotent matrix, so the first row and the first column of `D^j(R)` have no zero entry
  (`LGT.SU2Irreps.wigner_rot_zero_left_ne_zero`, `LGT.SU2Irreps.wigner_rot_zero_right_ne_zero`).
  Comparing the first columns of `D^j(R) A` and `A D^j(R)` makes the diagonal of `A` constant;
  for `j > j'` the first row of `A` vanishes by the weights, and comparing the first rows gives
  `A = 0`. The case `j < j'` follows by transposition, since `D^j(gᵀ) = D^j(g)ᵀ`.

No integration and no Lie algebra is needed. Like the rest of `LGT.SU2Irreps` this file mentions
no gauge theory and moves to QICLean with it (`docs/paper-gaps/su2_monomial_coupling.tex`).

## Main definitions

* `LGT.SU2Irreps.SU2` — the group `SU(2)` as a type.
* `LGT.SU2Irreps.rot` — the rotation `[[3/5, -4/5], [4/5, 3/5]]`.

## Main results

* `LGT.SU2Irreps.eq_smul_one_of_forall_wigner_mul_eq` — the commutant of `D^j` on `SU(2)` is the
  scalars.
* `LGT.SU2Irreps.eq_zero_of_forall_wigner_mul_eq` — `D^j` and `D^{j'}` are inequivalent on
  `SU(2)` for `j ≠ j'`.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–98 and 690–697.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193 and 232.
-/

open Matrix
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-- **The group `SU(2)`** of unitary `2 × 2` complex matrices of determinant one, the gauge group
of arXiv:1409.3085v2, Appendix `sec:SU2EX` (lines 680–697). -/
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-! ### The weights -/

/-- The diagonal matrix `diag(z, z̄)` with `|z| = 1` lies in `SU(2)`. -/
theorem diagonal_mem_specialUnitaryGroup {z : ℂ} (hz : star z * z = 1) :
    diagonal ![z, star z] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    ext i
    fin_cases i
    · simpa using hz
    · simpa [mul_comm] using hz
  · change (diagonal ![z, star z]).det = 1
    simpa [det_diagonal, Fin.prod_univ_two, mul_comm z] using hz

/-- An intertwiner at a diagonal matrix `diag(v₀, v₁)` with `v₁ v₀ = 1` relates its entries by
the weights: `v₀^{j - a + b} A_{ab} = v₀^{j' - b + a} A_{ab}`. -/
theorem pow_mul_eq_of_wigner_diagonal_mul_eq {J K : ℕ} {A : Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ}
    {v : Fin 2 → ℂ} (hv : v 1 * v 0 = 1)
    (h : wigner J (diagonal v) * A = A * wigner K (diagonal v)) (a : Fin (J + 1))
    (b : Fin (K + 1)) : v 0 ^ (J - a + b : ℕ) * A a b = v 0 ^ (K - b + a : ℕ) * A a b := by
  have hab := congrFun (congrFun h a) b
  simp only [Matrix.mul_apply, wigner_diagonal, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hab
  have ha : v 1 ^ (a : ℕ) * v 0 ^ (a : ℕ) = 1 := by rw [← mul_pow, hv, one_pow]
  have hb : v 1 ^ (b : ℕ) * v 0 ^ (b : ℕ) = 1 := by rw [← mul_pow, hv, one_pow]
  rw [pow_add, pow_add]
  linear_combination (v 0 ^ (a : ℕ) * v 0 ^ (b : ℕ)) * hab -
    v 0 ^ (J - a : ℕ) * v 0 ^ (b : ℕ) * A a b * ha + v 0 ^ (K - b : ℕ) * v 0 ^ (a : ℕ) * A a b * hb

/-- The primitive root of unity `exp(2πi / n)`. -/
def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- The number `exp(2πi / n)` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_rootOfUnity {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (rootOfUnity n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- A root of unity has modulus one: `conj(ζ) ζ = 1`. -/
theorem star_rootOfUnity_mul_self {n : ℕ} (hn : n ≠ 0) :
    star (rootOfUnity n) * rootOfUnity n = 1 := by
  have h := (isPrimitiveRoot_rootOfUnity hn).norm'_eq_one hn
  calc star (rootOfUnity n) * rootOfUnity n = (Complex.normSq (rootOfUnity n) : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
    _ = 1 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num

/-- The diagonal element `diag(ζ, ζ̄)` of `SU(2)`, with `ζ = exp(2πi / n)`. -/
def torusRoot (n : ℕ) (hn : n ≠ 0) : SU2 :=
  ⟨diagonal ![rootOfUnity n, star (rootOfUnity n)],
    diagonal_mem_specialUnitaryGroup (star_rootOfUnity_mul_self hn)⟩

/-- **Intertwiners preserve the weights.** If `D^j(t) A = A D^{j'}(t)` for the diagonal element
`t = diag(ζ, ζ̄)` of order `2j + 2j' + 1`, then `A_{ab} ≠ 0` forces `j - a + b = j' - b + a`, that
is `j - μ_a = j' - μ'_b` in the doubled labelling `a = j + μ`. -/
theorem eq_of_wigner_diagonal_mul_eq {J K : ℕ} {A : Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ}
    (h : wigner J (torusRoot (J + K + 1) (Nat.succ_ne_zero _) : Matrix (Fin 2) (Fin 2) ℂ) * A =
      A * wigner K (torusRoot (J + K + 1) (Nat.succ_ne_zero _)))
    {a : Fin (J + 1)} {b : Fin (K + 1)} (hab : A a b ≠ 0) :
    (J - a + b : ℕ) = K - b + a := by
  have hn : J + K + 1 ≠ 0 := Nat.succ_ne_zero _
  have hv : (![rootOfUnity (J + K + 1), star (rootOfUnity (J + K + 1))] : Fin 2 → ℂ) 1 *
      (![rootOfUnity (J + K + 1), star (rootOfUnity (J + K + 1))] : Fin 2 → ℂ) 0 = 1 := by
    simpa using star_rootOfUnity_mul_self hn
  have heq := mul_right_cancel₀ hab (pow_mul_eq_of_wigner_diagonal_mul_eq hv h a b)
  have ha := a.isLt
  have hb := b.isLt
  exact (isPrimitiveRoot_rootOfUnity hn).pow_inj (by omega) (by omega) heq

/-! ### A rotation with nonzero first row and column -/

/-- The rotation `[[3/5, -4/5], [4/5, 3/5]]` of `SU(2)`. -/
def rot : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

/-- The Gauss decomposition of `rot` into a lower unipotent, a diagonal and an upper unipotent
matrix. -/
theorem rot_eq : rot = (upper (4 / 3))ᵀ * diagonal ![3 / 5, 5 / 3] * upper (-4 / 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, upper, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The rotation `[[3/5, -4/5], [4/5, 3/5]]` lies in `SU(2)`. -/
theorem rot_mem_specialUnitaryGroup : rot ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        map_ofNat] <;> norm_num
  · simp [rot, det_fin_two]
    norm_num

/-- `D^j([[1, t], [0, 1]])` is upper triangular. -/
theorem wigner_upper_eq_zero_of_lt (k : ℕ) (t : ℂ) {a b : Fin (k + 1)} (h : b < a) :
    wigner k (upper t) a b = 0 := by
  have := Fin.lt_def.1 h
  rw [wigner_upper]
  simp [show ¬ (a : ℕ) ≤ b by omega]

/-- The first diagonal entry of `D^j([[1, t], [0, 1]])` is one. -/
theorem wigner_upper_zero_zero (k : ℕ) (t : ℂ) : wigner k (upper t) 0 0 = 1 := by
  rw [wigner_upper]
  have := (monoNorm_pos k 0).ne'
  simp [this]

/-- The first row of `D^j([[1, t], [0, 1]])` has no zero entry for `t ≠ 0`. -/
theorem wigner_upper_zero_ne_zero (k : ℕ) {t : ℂ} (ht : t ≠ 0) (b : Fin (k + 1)) :
    wigner k (upper t) 0 b ≠ 0 := by
  rw [wigner_upper]
  have h0 := (monoNorm_pos k 0).ne'
  have hb := (monoNorm_pos k b).ne'
  simp [h0, hb, ht]

/-- The first row of a product `Lᵀ D U` in which the first column of `L` is `(1, 0, …, 0)` and
the first row of `D` vanishes off the diagonal. -/
theorem transpose_mul_mul_apply_zero_left {n : ℕ} (L D U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hL0 : L 0 0 = 1) (hL : ∀ e, e ≠ 0 → L e 0 = 0) (hD : ∀ c, c ≠ 0 → D 0 c = 0)
    (b : Fin (n + 1)) : (Lᵀ * D * U) 0 b = D 0 0 * U 0 b := by
  have hLD : ∀ c, (Lᵀ * D) 0 c = D 0 c := fun c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun e _ he ↦ by
      rw [transpose_apply, hL e he, zero_mul])
      (by simp), transpose_apply, hL0, one_mul]
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun c _ hc ↦ by
    rw [hLD, hD c hc, zero_mul]) (by simp), hLD]

/-- The first column of a product `Lᵀ D U` in which the first column of `U` is `(1, 0, …, 0)` and
the first column of `D` vanishes off the diagonal. -/
theorem transpose_mul_mul_apply_zero_right {n : ℕ}
    (L D U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hU0 : U 0 0 = 1)
    (hU : ∀ c, c ≠ 0 → U c 0 = 0) (hD : ∀ e, e ≠ 0 → D e 0 = 0) (a : Fin (n + 1)) :
    (Lᵀ * D * U) a 0 = L 0 a * D 0 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun c _ hc ↦ by rw [hU c hc, mul_zero]) (by simp),
    hU0, mul_one, Matrix.mul_apply,
    Finset.sum_eq_single 0 (fun e _ he ↦ by rw [hD e he, mul_zero]) (by simp), transpose_apply]

/-- The first row of `D^j(diag(v₀, v₁))` vanishes off the diagonal. -/
theorem wigner_diagonal_zero_left (k : ℕ) (v : Fin 2 → ℂ) {c : Fin (k + 1)} (hc : c ≠ 0) :
    wigner k (diagonal v) 0 c = 0 := by
  simp [wigner_diagonal, Ne.symm hc]

/-- The first column of `D^j(diag(v₀, v₁))` vanishes off the diagonal. -/
theorem wigner_diagonal_zero_right (k : ℕ) (v : Fin 2 → ℂ) {e : Fin (k + 1)} (he : e ≠ 0) :
    wigner k (diagonal v) e 0 = 0 := by
  simp [wigner_diagonal, he]

/-- The first diagonal entry of `D^j(diag(v₀, v₁))` is `v₀^{2j}`. -/
theorem wigner_diagonal_zero_zero (k : ℕ) (v : Fin 2 → ℂ) :
    wigner k (diagonal v) 0 0 = v 0 ^ k := by
  simp [wigner_diagonal]

/-- The first row of `D^j(L D U)` for a lower unipotent `L`, a diagonal `D` and an upper
unipotent `U`. -/
theorem wigner_gauss_zero_left (k : ℕ) (u t : ℂ) (v : Fin 2 → ℂ) (b : Fin (k + 1)) :
    wigner k ((upper u)ᵀ * diagonal v * upper t) 0 b = v 0 ^ k * wigner k (upper t) 0 b := by
  rw [wigner_mul, wigner_mul, wigner_transpose, transpose_mul_mul_apply_zero_left _ _ _
    (wigner_upper_zero_zero k u)
    (fun e he ↦ wigner_upper_eq_zero_of_lt k u (Fin.pos_iff_ne_zero.2 he))
    (fun c hc ↦ wigner_diagonal_zero_left k v hc), wigner_diagonal_zero_zero]

/-- The first column of `D^j(L D U)` for a lower unipotent `L`, a diagonal `D` and an upper
unipotent `U`. -/
theorem wigner_gauss_zero_right (k : ℕ) (u t : ℂ) (v : Fin 2 → ℂ) (a : Fin (k + 1)) :
    wigner k ((upper u)ᵀ * diagonal v * upper t) a 0 = wigner k (upper u) 0 a * v 0 ^ k := by
  rw [wigner_mul, wigner_mul, wigner_transpose, transpose_mul_mul_apply_zero_right _ _ _
    (wigner_upper_zero_zero k t)
    (fun c hc ↦ wigner_upper_eq_zero_of_lt k t (Fin.pos_iff_ne_zero.2 hc))
    (fun e he ↦ wigner_diagonal_zero_right k v he), wigner_diagonal_zero_zero]

/-- The first row of `D^j(rot)` has no zero entry. -/
theorem wigner_rot_zero_left_ne_zero (k : ℕ) (b : Fin (k + 1)) : wigner k rot 0 b ≠ 0 := by
  rw [rot_eq, wigner_gauss_zero_left]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (wigner_upper_zero_ne_zero k (by norm_num) b)

/-- The first column of `D^j(rot)` has no zero entry. -/
theorem wigner_rot_zero_right_ne_zero (k : ℕ) (a : Fin (k + 1)) : wigner k rot a 0 ≠ 0 := by
  rw [rot_eq, wigner_gauss_zero_right]
  exact mul_ne_zero (wigner_upper_zero_ne_zero k (by norm_num) a) (pow_ne_zero _ (by norm_num))

/-! ### Schur's lemma -/

/-- **The commutant of `D^j` on `SU(2)` is the scalars** (Schur's lemma; irreducibility of the
Wigner representations). Source: the great orthogonality theorem quoted at arXiv:1409.3085v2,
lines 92–98. -/
theorem eq_smul_one_of_forall_wigner_mul_eq {J : ℕ} {A : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ}
    (h : ∀ g : SU2, wigner J g * A = A * wigner J g) : A = A 0 0 • 1 := by
  have hdiag : ∀ a b, a ≠ b → A a b = 0 := fun a b hab ↦ by
    by_contra hA
    have := eq_of_wigner_diagonal_mul_eq (h _) hA
    have := a.isLt
    have := b.isLt
    exact hab (Fin.ext (by omega))
  have hcol := h ⟨rot, rot_mem_specialUnitaryGroup⟩
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · have h1 := congrFun (congrFun hcol a) 0
    simp only [Matrix.mul_apply] at h1
    rw [Finset.sum_eq_single 0 (fun c _ hc ↦ by rw [hdiag c 0 hc, mul_zero]) (by simp),
      Finset.sum_eq_single a (fun c _ hc ↦ by rw [hdiag a c (Ne.symm hc), zero_mul]) (by simp)]
      at h1
    have := mul_left_cancel₀ (wigner_rot_zero_right_ne_zero J a) (h1.trans (mul_comm _ _))
    simp [this]
  · simp [hdiag a b hab, one_apply_ne hab]

/-- The case `j > j'` of `LGT.SU2Irreps.eq_zero_of_forall_wigner_mul_eq`. -/
theorem eq_zero_of_forall_wigner_mul_eq_of_lt {J K : ℕ} (hKJ : K < J)
    {A : Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ} (h : ∀ g : SU2, wigner J g * A = A * wigner K g) :
    A = 0 := by
  have hw := h (torusRoot (J + K + 1) (Nat.succ_ne_zero _))
  have hrow : ∀ c, A 0 c = 0 := fun c ↦ by
    by_contra hA
    have e := eq_of_wigner_diagonal_mul_eq hw hA
    have := c.isLt
    simp only [Fin.val_zero] at e
    omega
  ext b c
  by_contra hA
  have h1 := congrFun (congrFun (h ⟨rot, rot_mem_specialUnitaryGroup⟩) 0) c
  simp only [Matrix.mul_apply, hrow, zero_mul, Finset.sum_const_zero] at h1
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by
    by_cases hA' : A b' c = 0
    · rw [hA', mul_zero]
    · have e1 := eq_of_wigner_diagonal_mul_eq hw hA
      have e2 := eq_of_wigner_diagonal_mul_eq hw hA'
      have := b.isLt
      have := b'.isLt
      exact absurd (Fin.ext (by omega)) hb') (by simp)] at h1
  exact mul_ne_zero (wigner_rot_zero_left_ne_zero J b) hA h1

/-- The transpose of a matrix of `SU(2)` lies in `SU(2)`. -/
theorem transpose_mem_specialUnitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Mᵀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · have h := Matrix.mem_unitaryGroup_iff.1 hM.1
    rw [Matrix.star_eq_conjTranspose] at h ⊢
    rw [show Mᵀᴴ = Mᴴᵀ by ext i j; rfl, ← transpose_mul, h, transpose_one]
  · change Mᵀ.det = 1
    rw [det_transpose]
    exact hM.2

/-- **The Wigner representations of distinct spins are inequivalent on `SU(2)`** (Schur's lemma):
an intertwiner `D^j(g) A = A D^{j'}(g)` vanishes for `j ≠ j'`. Source: the great orthogonality
theorem quoted at arXiv:1409.3085v2, lines 92–98. -/
theorem eq_zero_of_forall_wigner_mul_eq {J K : ℕ} (hJK : J ≠ K)
    {A : Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ} (h : ∀ g : SU2, wigner J g * A = A * wigner K g) :
    A = 0 := by
  rcases lt_or_gt_of_ne hJK with hlt | hlt
  · have hT : ∀ g : SU2, wigner K g * Aᵀ = Aᵀ * wigner J g := fun g ↦ by
      have := h ⟨(g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, transpose_mem_specialUnitaryGroup g.property⟩
      change wigner J (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * A =
        A * wigner K (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ at this
      simp only [wigner_transpose] at this
      have h' := congrArg transpose this
      simp only [transpose_mul, transpose_transpose] at h'
      exact h'.symm
    rw [← transpose_transpose A, eq_zero_of_forall_wigner_mul_eq_of_lt hlt hT, transpose_zero]
  · exact eq_zero_of_forall_wigner_mul_eq_of_lt hlt h

end SU2Irreps

end LGT

end
