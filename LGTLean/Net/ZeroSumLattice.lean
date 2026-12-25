/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PoissonMoments

/-!
# Poisson summation between integer vectors of sum zero and integer vectors modulo constants

Let `P` be a finite set. The lattice of the `N ∈ ℤ^P` with `Σ_p N_p = 0` and the group `ℤ^P / ℤ` of
the integer vectors modulo constants are dual to each other under `Σ_p N_p M_p`. Let `G` be a
complex symmetric matrix whose real part is positive definite on the vectors of sum zero, and `H` a
symmetric matrix that vanishes on the constants and inverts `G` up to constants
(`ManyBody.GaussianSum.IsDualPair`). Then there is a constant `c ≠ 0` such that for every
`X ∈ ℂ^P`
`Σ_{N, Σ N = 0} exp(-π N·GN + 2πi N·X) = c Σ_{M ∈ ℤ^P / ℤ} exp(-π (M - X)·H(M - X))`,
and the second moments correspond as in `LGTLean.Net.PoissonMoments`
(`ManyBody.GaussianSum.IsDualPair.exists_tsum_eq`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Complex Matrix
open scoped Real

noncomputable section

namespace ManyBody

namespace GaussianSum

variable (P : Type*) [Fintype P]

/-- The integer vectors of sum zero. -/
abbrev ZeroSum := {N : P → ℤ // ∑ p, N p = 0}

/-- The integer vectors modulo constants. -/
abbrev ModConst := (P → ℤ) ⧸ (Pi.constAddMonoidHom P ℤ).range

variable {P}

/-- `G` is positive on the vectors of sum zero, and `H` inverts it up to constants. -/
structure IsDualPair (G H : Matrix P P ℂ) : Prop where
  symm : G.IsSymm
  pos : ∀ x : P → ℝ, ∑ p, x p = 0 → x ≠ 0 →
    0 < ((fun p ↦ (x p : ℂ)) ⬝ᵥ G *ᵥ fun p ↦ (x p : ℂ)).re
  symm' : H.IsSymm
  mulVec_one : H *ᵥ 1 = 0
  inverse : ∀ X : P → ℂ, ∃ a : ℂ, G *ᵥ (H *ᵥ X) = X - a • 1

/-- The terms `exp(-π (M - X)·H(M - X))` of the dual sum. -/
def dualTerm (H : Matrix P P ℂ) (X : P → ℂ) (M : P → ℤ) : ℂ :=
  cexp (-π * ((intVec M - X) ⬝ᵥ H *ᵥ (intVec M - X)))

variable [DecidableEq P] (p₀ : P)

/-- The matrix of the coordinates `N_p`, `p ≠ p₀`, on the vectors of sum zero. -/
def coordMatrix : Matrix P {p // p ≠ p₀} ℂ :=
  of fun p i ↦ (if p = i then 1 else 0) - if p = p₀ then 1 else 0

theorem coordMatrix_mulVec (y : P → ℂ) (hy : ∑ p, y p = 0) :
    coordMatrix p₀ *ᵥ (fun i ↦ y i) = y := by
  have h := Fintype.sum_eq_add_sum_subtype_ne y p₀
  ext p
  simp only [mulVec, dotProduct, coordMatrix, of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]
  by_cases hp : p = p₀
  · subst hp
    have h1 : ∀ i : {q // q ≠ p}, ¬ p = i := fun i ↦ i.property.symm
    simp only [h1, ite_false, ite_true, Finset.sum_const_zero]
    linear_combination h - hy
  · have h1 : ∀ i : {q // q ≠ p₀}, (p = i) = ((⟨p, hp⟩ : {q // q ≠ p₀}) = i) := fun i ↦ by
      simp [Subtype.ext_iff]
    simp [hp, h1]

theorem transpose_coordMatrix_mulVec (X : P → ℂ) :
    (coordMatrix p₀)ᵀ *ᵥ X = fun i : {p // p ≠ p₀} ↦ X i - X p₀ := by
  ext i
  simp [mulVec, dotProduct, coordMatrix, sub_mul]

/-- The vector of sum zero with given coordinates. -/
def extend {R : Type*} [AddCommGroup R] (x : {p // p ≠ p₀} → R) (p : P) : R :=
  if h : p = p₀ then -∑ i, x i else x ⟨p, h⟩

theorem extend_coe {R : Type*} [AddCommGroup R] (x : {p // p ≠ p₀} → R) (i : {p // p ≠ p₀}) :
    extend p₀ x i = x i := dite_eq_right i.property

theorem sum_extend {R : Type*} [AddCommGroup R] (x : {p // p ≠ p₀} → R) :
    ∑ p, extend p₀ x p = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p₀, Finset.sum_congr rfl fun i _ ↦ extend_coe p₀ x i]
  simp [extend]

/-- The coordinates on the vectors of sum zero. -/
def zeroSumEquiv : ({p // p ≠ p₀} → ℤ) ≃ ZeroSum P where
  toFun n := ⟨extend p₀ n, sum_extend p₀ n⟩
  invFun N i := N.val i
  right_inv N := by
    ext p
    have h := Fintype.sum_eq_add_sum_subtype_ne N.val p₀
    by_cases hp : p = p₀
    · subst hp
      simp only [extend, dite_eq_left]
      linarith [N.property]
    · simp [extend, hp]
  left_inv n := funext fun i ↦ extend_coe p₀ n i

/-- The coordinates `M_p - M_{p₀}` on the vectors modulo constants. -/
def modConstEquiv : ModConst P ≃ ({p // p ≠ p₀} → ℤ) where
  toFun := Quotient.lift (fun M i ↦ M i.val - M p₀) fun M M' h ↦ by
    obtain ⟨a, ha⟩ := QuotientAddGroup.leftRel_apply.mp h
    ext i
    have h1 := congrFun ha i.val
    have h2 := congrFun ha p₀
    simp only [Pi.constAddMonoidHom_apply, Function.const_apply, Pi.add_apply,
      Pi.neg_apply] at h1 h2
    linarith
  invFun m := QuotientAddGroup.mk fun p ↦ if h : p = p₀ then 0 else m ⟨p, h⟩
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H M =>
      refine QuotientAddGroup.eq.mpr ⟨M p₀, ?_⟩
      ext p
      by_cases hp : p = p₀
      · simp [hp]
      · simp [hp, Quotient.lift, QuotientAddGroup.mk, Quotient.mk'']
  right_inv m := by
    ext i
    simp [i.property, Quotient.lift, QuotientAddGroup.mk, Quotient.mk'']

omit [Fintype P] in
theorem modConstEquiv_apply (q : ModConst P) (i : {p // p ≠ p₀}) :
    modConstEquiv p₀ q i = q.out i.val - q.out p₀ := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

theorem dotProduct_coordMatrix (B : Matrix P P ℂ) (x y : {p // p ≠ p₀} → ℂ) :
    x ⬝ᵥ ((coordMatrix p₀)ᵀ * B * coordMatrix p₀) *ᵥ y =
      (coordMatrix p₀ *ᵥ x) ⬝ᵥ B *ᵥ (coordMatrix p₀ *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem coordMatrix_mulVec_intVec (n : {p // p ≠ p₀} → ℤ) :
    coordMatrix p₀ *ᵥ intVec n = intVec (zeroSumEquiv p₀ n).val := by
  rw [← coordMatrix_mulVec p₀ (intVec _)]
  · congr 1
    ext i
    exact congrArg _ (extend_coe p₀ n i).symm
  · simp only [intVec]
    exact_mod_cast (zeroSumEquiv p₀ n).property

theorem dotProduct_coord (n : {p // p ≠ p₀} → ℤ) (Y : P → ℂ) :
    intVec n ⬝ᵥ ((coordMatrix p₀)ᵀ *ᵥ Y) = intVec (zeroSumEquiv p₀ n).val ⬝ᵥ Y := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, coordMatrix_mulVec_intVec,
    dotProduct_comm]

theorem wave_coord (G : Matrix P P ℂ) (X : P → ℂ) (n : {p // p ≠ p₀} → ℤ) :
    wave ((coordMatrix p₀)ᵀ * G * coordMatrix p₀) ((coordMatrix p₀)ᵀ *ᵥ X) n =
      wave G X (zeroSumEquiv p₀ n).val := by
  rw [wave, wave, dotProduct_coord, dotProduct_coordMatrix, coordMatrix_mulVec_intVec]

theorem coord_add (X : P → ℂ) (q : ModConst P) :
    (coordMatrix p₀)ᵀ *ᵥ X + intVec (-modConstEquiv p₀ q) =
      (coordMatrix p₀)ᵀ *ᵥ (X - intVec q.out) := by
  rw [transpose_coordMatrix_mulVec, transpose_coordMatrix_mulVec]
  ext i
  simp only [intVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, modConstEquiv_apply]
  push_cast
  ring

namespace IsDualPair

variable {G H : Matrix P P ℂ} (h : IsDualPair G H)

include h

theorem isGaussian : IsGaussian ((coordMatrix p₀)ᵀ * G * coordMatrix p₀) where
  symm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.symm.eq, Matrix.mul_assoc]
  pos x hx := by
    let x' : P → ℝ := extend p₀ x
    have h0 : ∑ p, x' p = 0 := sum_extend p₀ x
    have hi : ∀ i : {p // p ≠ p₀}, x' i = x i := extend_coe p₀ x
    have h1 : coordMatrix p₀ *ᵥ (fun i ↦ (x i : ℂ)) = fun p ↦ (x' p : ℂ) := by
      rw [← coordMatrix_mulVec p₀ (fun p ↦ (x' p : ℂ)) (by exact_mod_cast h0)]
      simp only [hi]
    rw [dotProduct_coordMatrix, h1]
    exact h.pos _ h0 fun h2 ↦ hx (funext fun i ↦ (hi i).symm.trans (congrFun h2 i))

/-- The inverse form in coordinates is the form of `H`. -/
theorem dotProduct_inv (X Y : P → ℂ) :
    ((coordMatrix p₀)ᵀ *ᵥ X) ⬝ᵥ ((coordMatrix p₀)ᵀ * G * coordMatrix p₀)⁻¹ *ᵥ
      ((coordMatrix p₀)ᵀ *ᵥ Y) = X ⬝ᵥ H *ᵥ Y := by
  have h0 : ∑ p, (H *ᵥ Y) p = 0 := by
    have h1 : (1 : P → ℂ) ⬝ᵥ H *ᵥ Y = 0 := by
      rw [dotProduct_mulVec_comm h.symm', h.mulVec_one, dotProduct_zero]
    simpa [dotProduct] using h1
  have h1 := coordMatrix_mulVec p₀ _ h0
  obtain ⟨a, ha⟩ := h.inverse Y
  have h2 : ((coordMatrix p₀)ᵀ * G * coordMatrix p₀) *ᵥ (fun i ↦ (H *ᵥ Y) i) =
      (coordMatrix p₀)ᵀ *ᵥ Y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, ha, transpose_coordMatrix_mulVec,
      transpose_coordMatrix_mulVec]
    ext i
    simp
  have h3 : ((coordMatrix p₀)ᵀ * G * coordMatrix p₀)⁻¹ *ᵥ ((coordMatrix p₀)ᵀ *ᵥ Y) =
      fun i : {p // p ≠ p₀} ↦ (H *ᵥ Y) i := by
    rw [← h2, mulVec_mulVec, nonsing_inv_mul _ (h.isGaussian p₀).isUnit_det, one_mulVec]
  rw [h3, mulVec_transpose, ← dotProduct_mulVec, h1]

theorem dual_coord (X : P → ℂ) (q : ModConst P) :
    dual ((coordMatrix p₀)ᵀ * G * coordMatrix p₀) ((coordMatrix p₀)ᵀ *ᵥ X)
      (-modConstEquiv p₀ q) = dualTerm H X q.out := by
  rw [dual, dualTerm, coord_add, h.dotProduct_inv, ← neg_sub (intVec _) X, mulVec_neg,
    neg_dotProduct, dotProduct_neg, neg_neg]

omit [DecidableEq P] in
/-- Both sums converge absolutely. -/
theorem summable [Nonempty P] (X : P → ℂ) : (Summable fun N : ZeroSum P ↦ wave G X N.val) ∧
    Summable fun q : ModConst P ↦ dualTerm H X q.out := by
  classical
  let p₀ := Classical.arbitrary P
  have hA := h.isGaussian p₀
  constructor
  · rw [← (zeroSumEquiv p₀).summable_iff]
    exact (hA.summable_wave _).congr (wave_coord p₀ G X)
  · exact (((modConstEquiv p₀).trans (Equiv.neg _)).summable_iff.mpr
      (hA.summable_dual ((coordMatrix p₀)ᵀ *ᵥ X))).congr (h.dual_coord p₀ X)

omit [DecidableEq P] in
/-- **Poisson summation between the vectors of sum zero and the vectors modulo constants**, with
the second moments. -/
theorem exists_tsum_eq [Nonempty P] : ∃ c : ℂ, c ≠ 0 ∧ ∀ X : P → ℂ,
    (∑' N : ZeroSum P, wave G X N.val = c * ∑' q : ModConst P, dualTerm H X q.out) ∧
    ∀ U V : P → ℂ, ∑' N : ZeroSum P, (intVec N.val ⬝ᵥ U) * (intVec N.val ⬝ᵥ V) * wave G X N.val =
      c * (U ⬝ᵥ H *ᵥ V / (2 * π) * ∑' q : ModConst P, dualTerm H X q.out -
        ∑' q : ModConst P, ((intVec q.out - X) ⬝ᵥ H *ᵥ U) * ((intVec q.out - X) ⬝ᵥ H *ᵥ V) *
          dualTerm H X q.out) := by
  classical
  let p₀ := Classical.arbitrary P
  have hA := h.isGaussian p₀
  obtain ⟨c, hc, hc1⟩ := hA.exists_tsum_eq
  refine ⟨c, fun h0 ↦ by simp [h0] at hc, fun X ↦ ?_⟩
  have hN := dotProduct_coord p₀ (P := P)
  have hw := wave_coord p₀ G X
  have hM := coord_add p₀ X
  have hd := h.dual_coord p₀ X
  let e := (modConstEquiv p₀).trans (Equiv.neg _)
  have hD : ∑' m, dual ((coordMatrix p₀)ᵀ * G * coordMatrix p₀) ((coordMatrix p₀)ᵀ *ᵥ X) m =
      ∑' q : ModConst P, dualTerm H X q.out := (e.tsum_eq _).symm.trans (tsum_congr hd)
  refine ⟨?_, fun U V ↦ ?_⟩
  · rw [← hD, ← hc1, ← (zeroSumEquiv p₀).tsum_eq]
    exact (tsum_congr hw).symm
  · have h1 := hA.tsum_second_moment hc1 ((coordMatrix p₀)ᵀ *ᵥ X) ((coordMatrix p₀)ᵀ *ᵥ U)
      ((coordMatrix p₀)ᵀ *ᵥ V)
    rw [hD, h.dotProduct_inv] at h1
    rw [← (zeroSumEquiv p₀).tsum_eq]
    refine ((tsum_congr fun n ↦ ?_).trans h1).trans ?_
    · rw [hw, hN, hN]
    · rw [← e.tsum_eq]
      refine congrArg (fun s ↦ c * (_ - s)) (tsum_congr fun q ↦ ?_)
      change _ * _ * dual _ _ (-modConstEquiv p₀ q) = _
      rw [hd]
      change (((coordMatrix p₀)ᵀ *ᵥ X + intVec (-modConstEquiv p₀ q)) ⬝ᵥ _) *
        (((coordMatrix p₀)ᵀ *ᵥ X + intVec (-modConstEquiv p₀ q)) ⬝ᵥ _) * _ = _
      rw [hM, h.dotProduct_inv, h.dotProduct_inv, ← neg_sub (intVec _) X, neg_dotProduct,
        neg_dotProduct, neg_mul_neg]

end IsDualPair

end GaussianSum

end ManyBody

end
