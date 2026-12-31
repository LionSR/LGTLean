/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ElectricLoopAlgebra
import LGTLean.Realization.SpecialUnitaryGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.Derivation.Lie
import QICLean.Probability.Haar.UnitaryHaar

/-!
# The electric fields of `SU(N)`

The wave functions are the polynomial functions of the links of a lattice of `SU(N)` link
variables: the finite combinations of matrix elements of irreducible representations, without a
truncation. The functions of the links act by multiplication. A pair `(X, Y)` of traceless
matrices acts on the link `e` by the derivation with `U_e ↦ X U_e + U_e Y`
(`LGT.exists_isLinkDerivation`), for anti-Hermitian matrices the derivative along
`g_e ↦ e^{tX} g_e e^{tY}`. The **electric fields** `LGT.electricField` are these derivations for
the traceless parts of the matrix units: the left field `Σ_a T^a L_a` at the source of the link and
the right field `Σ_a T^a R_a` at its target, up to the sign and the normalization of the
generators.

They satisfy the hypotheses of `LGT.ElectricFields` (`LGT.specialUnitaryFields`), so the operators
polynomial in the links and the electric fields that commute with the gauge transformations are
the polynomials in the Wilson loops with insertions of electric fields
(`LGT.commute_gaugeUnit_iff_mem_insertionAlgebra`; arXiv:1503.02312, lines 661–670 and 807–812).
Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.
-/

open Matrix

noncomputable section

namespace LGT

open RepFunctions (specialUnitaryHom)

open LinkFunction GroupElement

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### One-parameter subgroups of `SU(N)` -/

section Exp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The determinant of the exponential of an anti-Hermitian matrix. -/
theorem det_exp_of_skewAdjoint {X : Matrix n n ℂ} (hX : star X = -X) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  have hH : (-(Complex.I • X)).IsHermitian := by
    rw [IsHermitian, conjTranspose_neg, conjTranspose_smul, ← star_eq_conjTranspose, hX]
    simp
  set H := -(Complex.I • X) with hHdef
  have hXH : X = Complex.I • H := by simp [hHdef, smul_smul]
  let U : unitaryGroup n ℂ := hH.eigenvectorUnitary
  have hU : IsUnit (U : Matrix n n ℂ) := ⟨Unitary.toUnits U, rfl⟩
  have hUinv : (U : Matrix n n ℂ)⁻¹ = star (U : Matrix n n ℂ) :=
    Matrix.inv_eq_left_inv U.property.1
  have hspec : X = (U : Matrix n n ℂ) *
      diagonal (fun i ↦ Complex.I * (hH.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)⁻¹ := by
    have h : H = (U : Matrix n n ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
        star (U : Matrix n n ℂ) := hH.spectral_theorem
    rw [hUinv, hXH]
    conv_lhs => rw [h]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  have htr : X.trace = ∑ i, Complex.I * (hH.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    rw [trace_mul_comm, ← mul_assoc, hUinv, U.property.1, one_mul, trace_diagonal]
  rw [htr, Complex.exp_sum]
  conv_lhs => rw [hspec]
  rw [Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, det_mul_right_comm,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), one_mul,
    det_diagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The elements of the Lie algebra of `SU(N)`: the traceless anti-Hermitian matrices. -/
def IsSu (X : Matrix n n ℂ) : Prop := star X = -X ∧ X.trace = 0

omit [DecidableEq n] in
theorem IsSu.smul {X : Matrix n n ℂ} (hX : IsSu X) (t : ℝ) : IsSu (t • X) :=
  ⟨by rw [star_smul, hX.1, star_trivial, smul_neg], by rw [trace_smul, hX.2, smul_zero]⟩

theorem star_exp_of_skewAdjoint {X : Matrix n n ℂ} (hX : star X = -X) :
    star (NormedSpace.exp X) = NormedSpace.exp (-X) := by
  rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← star_eq_conjTranspose, hX]

/-- The exponential of an element of the Lie algebra. -/
def suExp {X : Matrix n n ℂ} (hX : IsSu X) : specialUnitaryGroup n ℂ :=
  ⟨NormedSpace.exp X, mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr (by
      rw [star_exp_of_skewAdjoint hX.1, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]),
    by rw [det_exp_of_skewAdjoint hX.1, hX.2, Complex.exp_zero]⟩⟩

theorem coe_suExp_inv {X : Matrix n n ℂ} (hX : IsSu X) :
    (((suExp hX)⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = NormedSpace.exp (-X) := by
  exact star_exp_of_skewAdjoint hX.1

theorem hasDerivAt_exp_mul_mul_exp (X Y M : Matrix n n ℂ) (a b : n) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • X) * M * NormedSpace.exp (t • Y)) a b)
      ((X * M + M * Y) a b) 0 := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const M).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0)
  have h' := (hasDerivAt_pi.mp (hasDerivAt_pi.mp h a)) b
  have h0 : ∀ X : Matrix n n ℂ, NormedSpace.exp ((0 : ℝ) • X) = 1 := fun X ↦ by
    rw [zero_smul, NormedSpace.exp_zero]
  have hf : ∀ A B : Matrix n n ℂ, A = 1 → B = 1 →
      A * X * M * B + A * M * (B * Y) = X * M + M * Y := by
    rintro _ _ rfl rfl
    simp only [one_mul, mul_one]
  exact h'.congr_deriv (congrFun (congrFun (hf _ _ (h0 X) (h0 Y)) a) b)

end Exp

/-! ### Derivations of the polynomial functions of the links -/

variable {E : Type*}

/-- The variable of an oriented link. -/
def linkVar (o : E × Bool) (g : E → specialUnitaryGroup n ℂ) : Matrix n n ℂ :=
  if o.2 then specialUnitaryHom n (g o.1) else specialUnitaryHom n (g o.1)⁻¹

theorem linkVar_mem (o : E × Bool) (a b : n) :
    (fun g ↦ linkVar o g a b) ∈ polynomialAlgebra (specialUnitaryHom n) E := by
  obtain ⟨e, _ | _⟩ := o
  · exact Algebra.subset_adjoin ⟨e, a, b, .inr rfl⟩
  · exact Algebra.subset_adjoin ⟨e, a, b, .inl rfl⟩

/-- The matrix element of `P U_o Q` as a polynomial. -/
def entry (o : E × Bool) (P Q : Matrix n n ℂ) (a b : n) : polynomialAlgebra (specialUnitaryHom n) E
    :=
  ∑ d, ∑ c, (P a c * Q d b) • ⟨fun g ↦ linkVar o g c d, linkVar_mem o c d⟩

theorem entry_apply (o : E × Bool) (P Q : Matrix n n ℂ) (a b : n)
    (g : E → specialUnitaryGroup n ℂ) : (entry o P Q a b).val g = (P * linkVar o g * Q) a b := by
  simp only [entry, Matrix.mul_apply, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem adjoin_entry : Algebra.adjoin ℂ {p : polynomialAlgebra (specialUnitaryHom n) E |
    ∃ (o : E × Bool) (a b : n), p = entry o 1 1 a b} = ⊤ := by
  refine top_le_iff.mp ((Algebra.adjoin_adjoin_coe_preimage (R := ℂ)).ge.trans
    (Algebra.adjoin_mono ?_))
  rintro p ⟨e, a, b, hp⟩
  rcases hp with hp | hp
  · exact ⟨(e, true), a, b, Subtype.ext (funext fun g ↦ by
      rw [entry_apply, hp]; simp [linkVar])⟩
  · exact ⟨(e, false), a, b, Subtype.ext (funext fun g ↦ by
      rw [entry_apply, hp]; simp [linkVar])⟩

/-- The action `U_e ↦ X U_e + U_e Y` on the variable of the link in either orientation. -/
def side (Z : Matrix n n ℂ × Matrix n n ℂ) (s : Bool) : Matrix n n ℂ × Matrix n n ℂ :=
  if s then Z else (-Z.2, -Z.1)

open Classical in
/-- The derivation `d` acts on the variable of the link `e` by `U_e ↦ X U_e + U_e Y`, `Z = (X, Y)`,
and on the other links by zero. -/
def IsLinkDerivation (e : E) (Z : Matrix n n ℂ × Matrix n n ℂ)
    (d : Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
        (specialUnitaryHom n) E)) : Prop :=
  ∀ o a b, d (entry o 1 1 a b) =
    if o.1 = e then entry o (side Z o.2).1 1 a b + entry o 1 (side Z o.2).2 a b else 0

namespace IsLinkDerivation

variable {e : E} {Z Z' : Matrix n n ℂ × Matrix n n ℂ}
  {d d' : Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
      (specialUnitaryHom n) E)}

theorem unique (h : IsLinkDerivation e Z d) (h' : IsLinkDerivation e Z d') : d = d' := by
  refine Derivation.ext_of_adjoin_eq_top _ adjoin_entry ?_
  rintro _ ⟨o, a, b, rfl⟩
  rw [h, h']

theorem add (h : IsLinkDerivation e Z d) (h' : IsLinkDerivation e Z' d') :
    IsLinkDerivation e (Z + Z') (d + d') := fun o a b ↦ by
  rw [add_apply, h, h']
  split_ifs
  · refine Subtype.ext (funext fun g ↦ ?_)
    simp only [Subalgebra.coe_add, Pi.add_apply, entry_apply, side]
    split_ifs <;> simp [add_mul, mul_add] <;> ring
  · exact add_zero 0

theorem smul (h : IsLinkDerivation e Z d) (c : ℂ) : IsLinkDerivation e (c • Z) (c • d) :=
  fun o a b ↦ by
    rw [smul_apply, h]
    split_ifs
    · refine Subtype.ext (funext fun g ↦ ?_)
      simp only [Subalgebra.coe_add, Pi.add_apply, entry_apply, side, SetLike.val_smul,
        Pi.smul_apply]
      split_ifs <;> simp [mul_add]
    · exact smul_zero c

theorem zero : IsLinkDerivation e (0 : Matrix n n ℂ × Matrix n n ℂ) 0 := fun o a b ↦ by
  have : ∀ s, side (0 : Matrix n n ℂ × Matrix n n ℂ) s = 0 := fun s ↦ by cases s <;> simp [side]
  rw [zero_apply, this]
  split_ifs
  · exact Subtype.ext (funext fun g ↦ by simp [entry_apply])
  · rfl

theorem sum {ι : Type*} (s : Finset ι) {Z : ι → Matrix n n ℂ × Matrix n n ℂ}
    {d : ι → Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
        (specialUnitaryHom n) E)}
    (h : ∀ i, IsLinkDerivation e (Z i) (d i)) :
    IsLinkDerivation e (∑ i ∈ s, Z i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem apply_entry (h : IsLinkDerivation e Z d) (o : E × Bool) (P Q : Matrix n n ℂ) (a b : n) :
    d (entry o P Q a b) = open Classical in if o.1 = e then
      entry o (P * (side Z o.2).1) Q a b + entry o P ((side Z o.2).2 * Q) a b else 0 := by
  have he : entry o P Q a b = ∑ j, ∑ c, (P a c * Q j b) • entry o 1 1 c j :=
    Subtype.ext (funext fun g ↦ by
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, entry_apply, one_mul, mul_one, smul_eq_mul]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [he]
  simp only [map_sum, Derivation.map_smul]
  split_ifs with ho
  · simp only [h o, ho, ite_true]
    refine Subtype.ext (funext fun g ↦ ?_)
    have hm : ∀ M : Matrix n n ℂ, ∑ j, ∑ c, (P a c * Q j b) * M c j = (P * M * Q) a b := fun M ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
      Pi.smul_apply, Subalgebra.coe_add, Pi.add_apply, entry_apply, one_mul, mul_one, smul_eq_mul,
      ← Matrix.add_apply, hm]
    noncomm_ring
  · simp [h o, ho]

/-- The commutator of two derivations of the same link. -/
theorem lie (h : IsLinkDerivation e Z d) (h' : IsLinkDerivation e Z' d') :
    IsLinkDerivation e (Z'.1 * Z.1 - Z.1 * Z'.1, Z.2 * Z'.2 - Z'.2 * Z.2) ⁅d, d'⁆ := fun o a b ↦ by
  rw [Derivation.commutator_apply, h, h']
  split_ifs with ho
  · simp only [map_add, h.apply_entry, h'.apply_entry, ho, ite_true]
    refine Subtype.ext (funext fun g ↦ ?_)
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Pi.sub_apply, Pi.add_apply, entry_apply,
      ← Matrix.add_apply, ← Matrix.sub_apply]
    refine congrFun (congrFun ?_ a) b
    cases o.2 <;> simp only [side, ite_true, Bool.false_eq_true, ite_false] <;> noncomm_ring
  · simp

/-- Fields on different links commute. -/
theorem lie_of_ne {e' : E} (he : e ≠ e') (h : IsLinkDerivation e Z d)
    (h' : IsLinkDerivation e' Z' d') : ⁅d, d'⁆ = 0 := by
  refine Derivation.ext_of_adjoin_eq_top _ adjoin_entry ?_
  rintro _ ⟨o, a, b, rfl⟩
  rw [Derivation.commutator_apply, h, h']
  by_cases ho : o.1 = e
  · have ho' : o.1 ≠ e' := fun h ↦ he (ho.symm.trans h)
    simp [ho, h'.apply_entry, he]
  · by_cases ho' : o.1 = e'
    · simp [ho', h.apply_entry, he.symm]
    · simp [ho, ho']

end IsLinkDerivation

/-! ### Existence -/

section Existence

variable [DecidableEq E]

/-- The configurations `g_e ↦ e^{tX} g_e e^{tY}`. -/
def linkCurve (e : E) {X Y : Matrix n n ℂ} (hX : IsSu X) (hY : IsSu Y) (t : ℝ)
    (g : E → specialUnitaryGroup n ℂ) : E → specialUnitaryGroup n ℂ :=
  Function.update g e (suExp (hX.smul t) * g e * suExp (hY.smul t))

theorem linkCurve_zero (e : E) {X Y : Matrix n n ℂ} (hX : IsSu X) (hY : IsSu Y)
    (g : E → specialUnitaryGroup n ℂ) : linkCurve e hX hY 0 g = g := by
  have h0 : ∀ {X : Matrix n n ℂ} (hX : IsSu X), suExp (hX.smul 0) = 1 := fun {X} hX ↦
    Subtype.ext (by
      change NormedSpace.exp ((0 : ℝ) • X) = 1
      rw [zero_smul, NormedSpace.exp_zero])
  rw [linkCurve, h0 hX, h0 hY, one_mul, mul_one, Function.update_eq_self]

theorem hasDerivAt_linkVar (e : E) {X Y : Matrix n n ℂ} (hX : IsSu X) (hY : IsSu Y)
    (o : E × Bool) (g : E → specialUnitaryGroup n ℂ) (a b : n) :
    HasDerivAt (fun t ↦ linkVar o (linkCurve e hX hY t g) a b)
      (if o.1 = e then ((side (X, Y) o.2).1 * linkVar o g + linkVar o g * (side (X, Y) o.2).2) a b
        else 0) 0 := by
  obtain ⟨e', s⟩ := o
  by_cases he : e' = e
  · subst he
    rw [ite_eq_left rfl]
    cases s
    · convert hasDerivAt_exp_mul_mul_exp (-Y) (-X) (linkVar (e', false) g) a b using 1
      · funext t
        simp only [linkVar, linkCurve, Function.update_self, Bool.false_eq_true, ite_false,
          _root_.mul_inv_rev, map_mul, specialUnitaryHom, Submonoid.subtype_apply, coe_suExp_inv,
              smul_neg, mul_assoc]
      · simp [side]
    · convert hasDerivAt_exp_mul_mul_exp X Y (linkVar (e', true) g) a b using 1
      · funext t
        simp only [linkVar, linkCurve, Function.update_self, ite_true, map_mul]
        rfl
      · simp [side]
  · rw [ite_eq_right he]
    have : ∀ t, linkVar (e', s) (linkCurve e hX hY t g) a b = linkVar (e', s) g a b := fun t ↦ by
      simp only [linkVar, linkCurve, Function.update_of_ne he]
    simp only [this]
    exact hasDerivAt_const _ _

/-- The derivative of a polynomial along `linkCurve` is a polynomial. -/
theorem exists_hasDerivAt (e : E) {X Y : Matrix n n ℂ} (hX : IsSu X) (hY : IsSu Y)
    (p : polynomialAlgebra (specialUnitaryHom n) E) : ∃ q : polynomialAlgebra (specialUnitaryHom n)
        E,
      ∀ g, HasDerivAt (fun t ↦ p.val (linkCurve e hX hY t g)) (q.val g) 0 := by
  have hp : p ∈ Algebra.adjoin ℂ {p : polynomialAlgebra (specialUnitaryHom n) E |
      ∃ (o : E × Bool) (a b : n), p = entry o 1 1 a b} := by
    rw [adjoin_entry]
    exact Algebra.mem_top
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨o, a, b, rfl⟩ := hp
    refine ⟨if o.1 = e then entry o (side (X, Y) o.2).1 1 a b + entry o 1 (side (X, Y) o.2).2 a b
      else 0, fun g ↦ ?_⟩
    simp only [entry_apply, one_mul, mul_one]
    convert hasDerivAt_linkVar e hX hY o g a b using 1
    split_ifs
    · simp only [Subalgebra.coe_add, Pi.add_apply, entry_apply, one_mul, mul_one, Matrix.add_apply]
    · rfl
  | algebraMap c => exact ⟨0, fun g ↦ hasDerivAt_const _ _⟩
  | add p p' _ _ h h' =>
    obtain ⟨q, h⟩ := h
    obtain ⟨q', h'⟩ := h'
    exact ⟨q + q', fun g ↦ (h g).add (h' g)⟩
  | mul p p' _ _ h h' =>
    obtain ⟨q, h⟩ := h
    obtain ⟨q', h'⟩ := h'
    refine ⟨q * p' + p * q', fun g ↦ ?_⟩
    have := (h g).mul (h' g)
    rw [linkCurve_zero] at this
    exact this

omit [DecidableEq E] in
theorem exists_isLinkDerivation_of_isSu (e : E) {X Y : Matrix n n ℂ} (hX : IsSu X) (hY : IsSu Y) :
    ∃ d, IsLinkDerivation e (X, Y) d := by
  classical
  choose d hd using exists_hasDerivAt e hX hY
  have huniq : ∀ (p q : polynomialAlgebra (specialUnitaryHom n) E),
      (∀ g, HasDerivAt (fun t ↦ p.val (linkCurve e hX hY t g)) (q.val g) 0) → d p = q := fun p q h ↦
    Subtype.ext (funext fun g ↦ (hd p g).unique (h g))
  refine ⟨Derivation.mk'
    { toFun := d
      map_add' := fun p p' ↦ huniq _ _ fun g ↦ (hd p g).add (hd p' g)
      map_smul' := fun c p ↦ huniq _ _ fun g ↦ (hd p g).const_smul c } fun p p' ↦
      huniq _ _ fun g ↦ ?_, fun o a b ↦ huniq _ _ fun g ↦ ?_⟩
  · have := (hd p g).mul (hd p' g)
    rw [linkCurve_zero] at this
    refine this.congr_deriv ?_
    change (d p).val g * p'.val g + p.val g * (d p').val g =
      p.val g * (d p').val g + p'.val g * (d p).val g
    ring
  · simp only [entry_apply, one_mul, mul_one]
    convert hasDerivAt_linkVar e hX hY o g a b using 1
    split_ifs
    · simp only [Subalgebra.coe_add, Pi.add_apply, entry_apply, one_mul, mul_one, Matrix.add_apply]
    · rfl

omit [DecidableEq E] in
/-- **Every pair of traceless matrices acts on a link by a derivation.** -/
theorem exists_isLinkDerivation (e : E) {Z : Matrix n n ℂ × Matrix n n ℂ} (h₁ : Z.1.trace = 0)
    (h₂ : Z.2.trace = 0) : ∃ d, IsLinkDerivation e Z d := by
  classical
  have hsu : ∀ X : Matrix n n ℂ, X.trace = 0 → ∃ A B : Matrix n n ℂ, IsSu A ∧ IsSu B ∧
      X = A + Complex.I • B := by
    intro X hX
    have hX' : (star X).trace = 0 := by
      rw [star_eq_conjTranspose, trace_conjTranspose, hX, star_zero]
    refine ⟨(2⁻¹ : ℂ) • (X - star X), (-(Complex.I * 2⁻¹)) • (X + star X), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [star_smul, star_sub, star_star, ← smul_neg, neg_sub]
      simp
    · rw [trace_smul, trace_sub, hX, hX', sub_zero, smul_zero]
    · rw [star_smul, star_add, star_star, ← neg_smul, add_comm]
      simp
    · rw [trace_smul, trace_add, hX, hX', add_zero, smul_zero]
    · rw [smul_smul, show Complex.I * -(Complex.I * 2⁻¹) = 2⁻¹ by
        rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring, ← smul_add]
      rw [sub_add_add_cancel, ← two_smul ℂ X, smul_smul]
      simp
  obtain ⟨A, B, hA, hB, hX⟩ := hsu _ h₁
  obtain ⟨A', B', hA', hB', hY⟩ := hsu _ h₂
  obtain ⟨d, hd⟩ := exists_isLinkDerivation_of_isSu e hA hA'
  obtain ⟨d', hd'⟩ := exists_isLinkDerivation_of_isSu e hB hB'
  refine ⟨d + Complex.I • d', ?_⟩
  convert hd.add (hd'.smul Complex.I) using 1
  exact Prod.ext hX hY

end Existence

/-! ### The electric fields -/

/-- The traceless part of the matrix unit `|b⟩⟨a|`. -/
def slUnit (a b : n) : Matrix n n ℂ :=
  Matrix.single b a 1 - (if a = b then (Fintype.card n : ℂ)⁻¹ else 0) • 1

theorem trace_slUnit (a b : n) : (slUnit a b).trace = 0 := by
  have : Nonempty n := ⟨a⟩
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [slUnit, trace_sub, trace_smul, trace_one]
  by_cases h : a = b
  · subst h
    simp [hn]
  · rw [trace_single_eq_of_ne _ _ _ (Ne.symm h)]
    simp [h]

/-- A traceless matrix is a combination of the matrices `slUnit a b`. -/
theorem sum_smul_slUnit {X : Matrix n n ℂ} (hX : X.trace = 0) :
    ∑ a, ∑ b, X b a • slUnit a b = X := by
  have h1 : ∑ a, ∑ b, X b a • Matrix.single b a (1 : ℂ) = X := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  have h2 : ∑ a, ∑ b, X b a • ((if a = b then (Fintype.card n : ℂ)⁻¹ else 0) •
      (1 : Matrix n n ℂ)) = 0 := by
    simp only [ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_smul]
    change X.trace • _ = _
    rw [hX, zero_smul]
  simp only [slUnit, smul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]

theorem conj_slUnit {k k' : Matrix n n ℂ} (h : k * k' = 1) (a b : n) :
    k * slUnit a b * k' = ∑ x, ∑ y, (k' a x * k y b) • slUnit x y := by
  have htr : (k * slUnit a b * k').trace = 0 := by
    rw [trace_mul_comm, ← mul_assoc, mul_eq_one_comm.mp h, one_mul, trace_slUnit]
  have hentry : ∀ x y, (k * slUnit a b * k') y x = k' a x * k y b -
      (if a = b then (Fintype.card n : ℂ)⁻¹ else 0) * (1 : Matrix n n ℂ) y x := fun x y ↦ by
    rw [slUnit, mul_sub, sub_mul, Matrix.sub_apply, mul_smul_comm, mul_one, smul_mul_assoc, h,
      Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_comm]
  have hone : ∑ x, ∑ y, (1 : Matrix n n ℂ) y x • slUnit x y = 0 := by
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, slUnit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Subsingleton.elim _ _
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul, sub_eq_zero]
      ext i j
      simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  conv_lhs => rw [← sum_smul_slUnit htr]
  simp only [hentry, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hone,
    smul_zero, sub_zero]

/-- The matrices by which the entry `(a, b)` of the left field (`true`) and of the right field
(`false`) of a link act on the link variable. -/
def fieldMatrix (s : Bool) (a b : n) : Matrix n n ℂ × Matrix n n ℂ :=
  if s then (slUnit a b, 0) else (0, slUnit a b)

/-- **The electric fields of `SU(N)`** as derivations of the polynomial functions of the links:
the entry `(a, b)` of the left field of the link `e` is `U_e ↦ T U_e` and that of the right field
`U_e ↦ U_e T`, with `T` the traceless part of `|b⟩⟨a|`. -/
def electricField (f : E × Bool) (a b : n) :
    Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra (specialUnitaryHom
        n) E) :=
  (exists_isLinkDerivation f.1 (Z := fieldMatrix f.2 a b)
    (by cases f.2 <;> simp [fieldMatrix, trace_slUnit])
    (by cases f.2 <;> simp [fieldMatrix, trace_slUnit])).choose

theorem isLinkDerivation_electricField (f : E × Bool) (a b : n) :
    IsLinkDerivation f.1 (fieldMatrix f.2 a b) (electricField f a b) :=
  Exists.choose_spec _

/-- A derivation by traceless matrices is a combination of electric fields. -/
theorem IsLinkDerivation.mem_span {e : E} {Z : Matrix n n ℂ × Matrix n n ℂ}
    {d : Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
        (specialUnitaryHom n) E)}
    (h : IsLinkDerivation e Z d) (h₁ : Z.1.trace = 0) (h₂ : Z.2.trace = 0) :
    d ∈ Submodule.span ℂ (Set.range fun t : (E × Bool) × n × n ↦
      electricField t.1 t.2.1 t.2.2) := by
  have h' := (IsLinkDerivation.sum Finset.univ fun a ↦ IsLinkDerivation.sum Finset.univ fun b ↦
    (isLinkDerivation_electricField (e, true) a b).smul (Z.1 b a)).add
    (IsLinkDerivation.sum Finset.univ fun a ↦ IsLinkDerivation.sum Finset.univ fun b ↦
    (isLinkDerivation_electricField (e, false) a b).smul (Z.2 b a))
  have hZ : (∑ a, ∑ b, Z.1 b a • fieldMatrix true a b) +
      ∑ a, ∑ b, Z.2 b a • fieldMatrix false a b = Z := by
    refine Prod.ext ?_ ?_
    · simpa [fieldMatrix, Prod.fst_sum] using sum_smul_slUnit h₁
    · simpa [fieldMatrix, Prod.snd_sum] using sum_smul_slUnit h₂
  rw [hZ] at h'
  rw [h.unique h']
  exact add_mem
    (sum_mem fun a _ ↦ sum_mem fun b _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨((e, true), a, b), rfl⟩))
    (sum_mem fun a _ ↦ sum_mem fun b _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨((e, false), a, b), rfl⟩))

/-! ### The gauge transformations -/

variable {V : Type*} (Λ : Lattice V E)

theorem translate_one {G : Type*} [Group G] (D : G →* Matrix n n ℂ) :
    translate D Λ 1 = AlgHom.id ℂ (polynomialAlgebra D E) := by
  refine AlgHom.ext fun p ↦ Subtype.ext (funext fun g ↦ ?_)
  exact congrArg p.val (funext fun e ↦ by simp [gaugeAct])

/-- The gauge transformations of the wave functions. -/
def gaugeUnit (k : V → specialUnitaryGroup n ℂ) :
    (Module.End ℂ (polynomialAlgebra (specialUnitaryHom n) E))ˣ where
  val := (translate (specialUnitaryHom n) Λ k).toLinearMap
  inv := (translate (specialUnitaryHom n) Λ k⁻¹).toLinearMap
  val_inv := LinearMap.ext fun p ↦ by
    change translate _ Λ k (translate _ Λ k⁻¹ p) = p
    rw [← translate_mul, mul_inv_cancel, translate_one]
    rfl
  inv_val := LinearMap.ext fun p ↦ by
    change translate _ Λ k⁻¹ (translate _ Λ k p) = p
    rw [← translate_mul, inv_mul_cancel, translate_one]
    rfl

theorem translate_entry (k : V → specialUnitaryGroup n ℂ) (o : E × Bool) (P Q : Matrix n n ℂ)
    (a b : n) : translate (specialUnitaryHom n) Λ k (entry o P Q a b) =
      entry o (P * specialUnitaryHom n (k (if o.2 then Λ.src o.1 else Λ.dst o.1))⁻¹)
        (specialUnitaryHom n (k (if o.2 then Λ.dst o.1 else Λ.src o.1)) * Q) a b := by
  refine Subtype.ext (funext fun g ↦ ?_)
  change (entry o P Q a b).val _ = _
  rw [entry_apply, entry_apply]
  have : linkVar o (gaugeAct (Λ := Λ) k⁻¹ g) =
      specialUnitaryHom n (k (if o.2 then Λ.src o.1 else Λ.dst o.1))⁻¹ * linkVar o g *
        specialUnitaryHom n (k (if o.2 then Λ.dst o.1 else Λ.src o.1)) := by
    simp only [linkVar, gaugeAct, Pi.inv_apply, inv_inv]
    cases o.2 <;> simp [mul_assoc]
  rw [this]
  simp only [mul_assoc]

/-- The conjugate of a derivation by a gauge transformation. -/
theorem IsLinkDerivation.conj {e : E} {Z : Matrix n n ℂ × Matrix n n ℂ}
    {d : Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
        (specialUnitaryHom n) E)}
    (h : IsLinkDerivation e Z d) (k : V → specialUnitaryGroup n ℂ) :
    ∃ d', IsLinkDerivation e
        (specialUnitaryHom n (k (Λ.src e)) * Z.1 * specialUnitaryHom n (k (Λ.src e))⁻¹,
          specialUnitaryHom n (k (Λ.dst e)) * Z.2 * specialUnitaryHom n (k (Λ.dst e))⁻¹) d' ∧
      ∀ p, d' p = translate (specialUnitaryHom n) Λ k (d (translate (specialUnitaryHom n) Λ k⁻¹ p))
          := by
  have hinv : ∀ p, translate (specialUnitaryHom n) Λ k (translate (specialUnitaryHom n) Λ k⁻¹ p) = p
      := fun p ↦ by
    rw [← translate_mul, mul_inv_cancel, translate_one]
    rfl
  refine ⟨Derivation.mk' ((translate (specialUnitaryHom n) Λ k).toLinearMap ∘ₗ d.toLinearMap ∘ₗ
    (translate (specialUnitaryHom n) Λ k⁻¹).toLinearMap) fun p q ↦ ?_, fun o a b ↦ ?_, fun _ ↦ rfl⟩
  · change translate _ Λ k (d (translate _ Λ k⁻¹ (p * q))) = _
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hinv,
      hinv]
    rfl
  · change translate _ Λ k (d (translate _ Λ k⁻¹ _)) = _
    rw [translate_entry, h.apply_entry]
    by_cases ho : o.1 = e
    · rw [ite_eq_left ho, ite_eq_left ho, map_add, translate_entry, translate_entry]
      have hk : ∀ x, specialUnitaryHom n (k x) * specialUnitaryHom n (k x)⁻¹ = 1 := fun x ↦ by
        rw [← map_mul, mul_inv_cancel, map_one]
      subst ho
      refine Subtype.ext (funext fun g ↦ ?_)
      simp only [Subalgebra.coe_add, Pi.add_apply, entry_apply, ← Matrix.add_apply]
      refine congrFun (congrFun ?_ a) b
      cases o.2 <;> simp only [side, Bool.false_eq_true, ite_true, ite_false, Pi.inv_apply,
        inv_inv, one_mul, mul_one, mul_assoc, neg_mul, mul_neg, hk] <;> rfl
    · rw [ite_eq_right ho, ite_eq_right ho, map_zero]

/-- **The operators of the pure `SU(N)` gauge theory** on the polynomial wave functions of the
links: the functions of the links act by multiplication and the electric fields as derivations. -/
def specialUnitaryFields :
    ElectricFields (specialUnitaryHom n) Λ (E × Bool)
      (Module.End ℂ (polynomialAlgebra (specialUnitaryHom n) E)) where
  link := Algebra.lmul ℂ _
  loc f := if f.2 then Λ.src f.1 else Λ.dst f.1
  el f a b := (electricField f a b).toLinearMap
  act k := (conjAlgEquiv ℂ (gaugeUnit Λ k)).toAlgHom
  act_link k p p' h := by
    have hp : p' = translate (specialUnitaryHom n) Λ k p := Subtype.ext (funext h)
    refine LinearMap.ext fun q ↦ ?_
    change translate _ Λ k (p * translate _ Λ k⁻¹ q) = p' * q
    rw [map_mul, ← hp, ← translate_mul, mul_inv_cancel, translate_one]
    rfl
  act_el k f a b := by
    obtain ⟨e, s⟩ := f
    obtain ⟨d', hd', h⟩ := (isLinkDerivation_electricField (e, s) a b).conj Λ k
    set x := if s then Λ.src e else Λ.dst e with hx
    have hsum : IsLinkDerivation e _ _ := .sum Finset.univ fun c ↦ .sum Finset.univ fun d ↦
      (isLinkDerivation_electricField (e, s) c d).smul
        (specialUnitaryHom n (k x)⁻¹ a c * specialUnitaryHom n (k x) d b)
    have hZ : (∑ c, ∑ d, (specialUnitaryHom n (k x)⁻¹ a c * specialUnitaryHom n (k x) d b) •
        fieldMatrix s c d) =
        (specialUnitaryHom n (k (Λ.src e)) * (fieldMatrix s a b).1 * specialUnitaryHom n (k (Λ.src
            e))⁻¹,
          specialUnitaryHom n (k (Λ.dst e)) * (fieldMatrix s a b).2 * specialUnitaryHom n (k (Λ.dst
              e))⁻¹) := by
      have hk := conj_slUnit (k := specialUnitaryHom n (k x)) (k' := specialUnitaryHom n (k x)⁻¹)
        (by rw [← map_mul, mul_inv_cancel, map_one]) a b
      rw [hx] at hk ⊢
      cases s <;> refine Prod.ext ?_ ?_ <;>
        simp only [fieldMatrix, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
          smul_zero, Finset.sum_const_zero, mul_zero, zero_mul, ite_true, Bool.false_eq_true,
          ite_false] at hk ⊢ <;> exact hk.symm
    rw [hZ] at hsum
    have hd := hd'.unique hsum
    refine LinearMap.ext fun p ↦ ?_
    refine (h p).symm.trans ?_
    rw [hd]
    let ev : Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
        (specialUnitaryHom n) E) →ₗ[ℂ]
        polynomialAlgebra (specialUnitaryHom n) E :=
      { toFun := fun d ↦ d p
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change ev _ = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  el_link f a b p := ⟨electricField f a b p, LinearMap.ext fun q ↦ by
    change electricField f a b (p * q) = p * electricField f a b q + electricField f a b p * q
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q]⟩
  el_el f a b f' a' b' := by
    have hbr : ⁅electricField f a b, electricField f' a' b'⁆ ∈ Submodule.span ℂ
        (Set.range fun t : (E × Bool) × n × n ↦ electricField t.1 t.2.1 t.2.2) := by
      by_cases he : f.1 = f'.1
      · have h' := isLinkDerivation_electricField f' a' b'
        rw [← he] at h'
        refine ((isLinkDerivation_electricField f a b).lie h').mem_span ?_ ?_ <;>
          rw [trace_sub, trace_mul_comm, sub_self]
      · rw [IsLinkDerivation.lie_of_ne he (isLinkDerivation_electricField f a b)
          (isLinkDerivation_electricField f' a' b')]
        exact zero_mem _
    let ι : Derivation ℂ (polynomialAlgebra (specialUnitaryHom n) E) (polynomialAlgebra
        (specialUnitaryHom n) E) →ₗ[ℂ]
        Module.End ℂ (polynomialAlgebra (specialUnitaryHom n) E) :=
      { toFun := fun d ↦ d.toLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have := Submodule.mem_map_of_mem (f := ι) hbr
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this

/-- **For the pure `SU(N)` lattice gauge theory, the operators polynomial in the links and the
electric fields that commute with the gauge transformations are the polynomials in the Wilson
loops with insertions of electric fields.** -/
theorem commute_gaugeUnit_iff_mem_insertionAlgebra
    {X : Module.End ℂ (polynomialAlgebra (specialUnitaryHom n) E)}
    (hX : X ∈ (specialUnitaryFields (n := n) Λ).operatorAlgebra) :
    (∀ k : V → specialUnitaryGroup n ℂ,
        Commute (gaugeUnit Λ k : Module.End ℂ (polynomialAlgebra (specialUnitaryHom n) E)) X) ↔
      X ∈ (specialUnitaryFields (n := n) Λ).insertionAlgebra := by
  rw [ElectricFields.mem_insertionAlgebra_iff _ continuous_subtypeVal
    (fun U hU ↦ ⟨⟨U, hU⟩, rfl⟩), and_iff_right hX]
  refine forall_congr' fun k ↦ ?_
  change _ ↔ conjAlgEquiv ℂ (gaugeUnit Λ k) X = X
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul]
  rfl

end LGT
