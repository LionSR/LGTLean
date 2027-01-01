/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsCasimir
import LGTLean.Realization.RepresentativeFunctionsExp
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Haar inner product and the positivity of the electric energy

For a compact group `G` with a continuous unitary representation `D` and a left invariant measure
`μ`, the representative functions carry the inner product `⟨f, f'⟩ = ∫ conj f f' dμ` of `L²(G)`, in
which the operators of the Kogut–Susskind Hamiltonian have the properties of quantum mechanics:

* the translations are unitary and the link variables are unitary matrices of operators,
  `⟨U_{ab} f, f'⟩ = ⟨f, (U†)_{ba} f'⟩`;
* the electric field `E_T` of a Hermitian generator `T` is symmetric
  (`LGT.RepFunctions.haarInner_leftGen`, `LGT.RepFunctions.haarInner_rightGen`);
* the electric energy is a sum of squares, `⟨f, E² f⟩ = Σ_a ‖E_a f‖² ≥ 0`
  (`LGT.RepFunctions.haarInner_casimir`);
* on a group in which every element is an exponential, such as `SU(N)` and `U(N)`, the electric
  energy vanishes only on the constants: the state without flux is the unique ground state of the
  electric Hamiltonian of a link (`LGT.RepFunctions.casimir_eq_zero_iff`).

## Proof of symmetry

`∫ E_X f dμ = 0` for every `X` in the Lie algebra (`LGT.RepFunctions.integral_leftGen`): `E_X`
commutes with the right translations, so the integral is the value of `E_X` on the average of the
right translates of `f`, a constant function. Apply this to `conj f · f'` with the Leibniz rule and
`E_T (conj f) = -conj (E_T f)`. No one-parameter group enters, and only finitely many functions of
the group occur.

## Main definitions

* `LGT.RepFunctions.haarInner` — the inner product, as a sesquilinear map.
* `LGT.RepFunctions.haarCore` — the inner product space structure.

## Reference

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–129.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-! ### Conjugation and the electric field -/

section Conj

variable (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

theorem conj_add (f f' : Space D) : conj hU (f + f') = conj hU f + conj hU f' :=
  ext fun g ↦ by simp

theorem conj_mul (f f' : Space D) : conj hU (f * f') = conj hU f * conj hU f' :=
  ext fun g ↦ by simp

theorem conj_smul (r : ℂ) (f : Space D) : conj hU (r • f) = star r • conj hU f :=
  ext fun g ↦ by simp

theorem conj_algebraMap (r : ℂ) :
    conj hU (algebraMap ℂ (Space D) r) = algebraMap ℂ (Space D) (star r) :=
  ext fun g ↦ by simp

/-- **The electric field of a Hermitian generator is imaginary**: `E_T (conj f) = -conj (E_T f)`. -/
theorem leftGen_conj {T : lieAlgebra D} (hT : T.val.IsHermitian) (f : Space D) :
    leftGen D T (conj hU f) = -conj hU (leftGen D T f) := by
  induction f using induction with
  | coeff a b =>
    refine ext fun g ↦ ?_
    rw [conj_coeff, leftGen_coeffInv_apply, neg_apply, conj_apply, leftGen_coeff_apply,
      star_neg, neg_neg, Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [star_mul', ← map_inv_apply_eq_star _ (hU _), hT.apply, mul_comm]
  | coeffInv a b =>
    refine ext fun g ↦ ?_
    rw [conj_coeffInv, leftGen_coeff_apply, neg_apply, conj_apply, leftGen_coeffInv_apply,
      Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
    rw [star_mul', ← map_inv_apply_eq_star _ (hU _), hT.apply, inv_inv, mul_comm]
  | algebraMap r =>
    rw [conj_algebraMap, leftGen_algebraMap, leftGen_algebraMap]
    exact ext fun g ↦ by simp
  | add f f' hf hf' => rw [conj_add, map_add, map_add, hf, hf', conj_add, neg_add]
  | mul f f' hf hf' =>
    rw [conj_mul, leftGen_mul, leftGen_mul, hf, hf', conj_add, conj_mul, conj_mul, neg_add,
      mul_neg, mul_neg]

theorem rightGen_conj {T : lieAlgebra D} (hT : T.val.IsHermitian) (f : Space D) :
    rightGen D T (conj hU f) = -conj hU (rightGen D T f) := by
  have h : ∀ f, inversion D (conj hU f) = conj hU (inversion D f) := fun f ↦ ext fun g ↦ by simp
  rw [rightGen_apply, h, leftGen_conj hU hT, map_neg, h, rightGen_apply]

end Conj

/-! ### The integral -/

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The representative functions of a continuous representation are continuous. -/
theorem continuous [IsTopologicalGroup G] (hD : Continuous D) (f : Space D) : Continuous f.val := by
  have h : ∀ a b, Continuous fun g ↦ D g a b := fun a b ↦ hD.matrix_elem a b
  induction f using induction with
  | coeff a b => exact h a b
  | coeffInv a b => exact (h a b).comp continuous_inv
  | algebraMap r => exact continuous_const
  | add f f' hf hf' => exact hf.add hf'
  | mul f f' hf hf' => exact hf.mul hf'

variable [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ]

theorem integrable (hD : Continuous D) (f : Space D) : Integrable f.val μ :=
  (continuous hD f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral of representative functions. -/
def integral (hD : Continuous D) : Space D →ₗ[ℂ] ℂ where
  toFun f := ∫ g, f.val g ∂μ
  map_add' f f' := integral_add (integrable μ hD f) (integrable μ hD f')
  map_smul' r f := integral_const_mul r f.val

theorem integral_apply (hD : Continuous D) (f : Space D) : integral μ hD f = ∫ g, f.val g ∂μ :=
  rfl

theorem integral_leftHom [μ.IsMulLeftInvariant] (hD : Continuous D) (g : G) (f : Space D) :
    integral μ hD (leftHom D g f) = integral μ hD f :=
  integral_mul_left_eq_self f.val g⁻¹

theorem integral_rightHom [μ.IsMulRightInvariant] (hD : Continuous D) (g : G) (f : Space D) :
    integral μ hD (rightHom D g f) = integral μ hD f :=
  integral_mul_right_eq_self f.val g

/-- **The integral of an electric field vanishes**: `∫ E_X f dμ = 0`. The integral of `E_X f` is
the value at the identity of `E_X` applied to the average of the right translates of `f`, which is
constant. -/
theorem integral_leftGen [μ.IsMulLeftInvariant] (hD : Continuous D) (X : lieAlgebra D)
    (f : Space D) : integral μ hD (leftGen D X f) = 0 := by
  obtain ⟨κ, _, u, v, h⟩ := exists_apply_mul_eq f
  have h1 : ∀ g, rightHom D g f = ∑ k, (v k).val g • u k := fun g ↦ ext fun x ↦ by
    rw [rightHom_apply, rightTranslate_apply, h, sum_smul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : ∀ g, (leftGen D X f).val g = ∑ k, (leftGen D X (u k)).val 1 * (v k).val g := fun g ↦ by
    have h3 := congrArg (fun f : Space D ↦ f.val 1)
      (LinearMap.congr_fun (commute_leftGen_rightHom X g).eq f)
    simp only [mul_apply_eq_comp, h1, map_sum, map_smul, rightHom_apply] at h3
    rw [rightTranslate_apply, one_mul, sum_smul_apply] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h4 : ∑ k, (∫ g, (v k).val g ∂μ) • u k = algebraMap ℂ (Space D) (∫ g, f.val g ∂μ) := by
    refine ext fun x ↦ ?_
    rw [sum_smul_apply]
    change _ = ∫ g, f.val g ∂μ
    rw [← integral_mul_left_eq_self f.val x]
    simp only [h]
    rw [integral_finsetSum _ fun k _ ↦ (integrable μ hD (v k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, mul_comm]
  have h5 := congrArg (fun f : Space D ↦ (leftGen D X f).val 1) h4
  simp only [map_sum, map_smul, leftGen_algebraMap, sum_smul_apply] at h5
  rw [integral_apply]
  simp only [h2]
  rw [integral_finsetSum _ fun k _ ↦ (integrable μ hD (v k)).const_mul _]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h5
  rw [integral_const_mul, mul_comm]

theorem integral_rightGen [μ.IsMulRightInvariant] (hD : Continuous D) (X : lieAlgebra D)
    (f : Space D) : integral μ hD (rightGen D X f) = 0 := by
  have h := integral_leftGen μ.inv hD X (inversion D f)
  rw [integral_apply, Measure.inv_def, integral_map measurable_inv.aemeasurable
    (continuous hD _).aestronglyMeasurable] at h
  exact h

/-! ### The inner product -/

variable (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- **The inner product of `L²(G)`** on representative functions, `⟨f, f'⟩ = ∫ conj f f' dμ`. -/
def haarInner (f f' : Space D) : ℂ :=
  integral μ hD (conj hU f * f')

theorem haarInner_eq (f f' : Space D) :
    haarInner μ hD hU f f' = ∫ g, star (f.val g) * f'.val g ∂μ :=
  rfl

theorem star_haarInner (f f' : Space D) :
    star (haarInner μ hD hU f f') = haarInner μ hD hU f' f := by
  rw [haarInner_eq, haarInner_eq]
  refine (integral_conj (f := fun g ↦ star (f.val g) * f'.val g)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp [mul_comm]

theorem haarInner_sum_right {ι : Type*} (s : Finset ι) (f : Space D) (f' : ι → Space D) :
    haarInner μ hD hU f (∑ i ∈ s, f' i) = ∑ i ∈ s, haarInner μ hD hU f (f' i) := by
  simp only [haarInner, Finset.mul_sum, map_sum]

theorem haarInner_self (f : Space D) :
    haarInner μ hD hU f f = ((∫ g, ‖f.val g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [haarInner_eq, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simpa using Complex.conj_mul' (f.val g)

theorem haarInner_self_nonneg (f : Space D) : 0 ≤ (haarInner μ hD hU f f).re := by
  rw [haarInner_self, Complex.ofReal_re]
  exact integral_nonneg fun g ↦ by positivity

/-- **The inner product is definite**, for a measure that is positive on open sets. -/
theorem haarInner_self_eq_zero [μ.IsOpenPosMeasure] {f : Space D} :
    haarInner μ hD hU f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [haarInner_self, Complex.ofReal_eq_zero] at h
    have hc : Continuous fun g ↦ ‖f.val g‖ ^ 2 := (continuous hD f).norm.pow 2
    refine ext fun g ↦ ?_
    by_contra hg
    exact absurd h (hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ)
      (HasCompactSupport.of_compactSpace _) (fun g ↦ by positivity) (x := g)
      (by simpa using hg)).ne'
  · rintro rfl
    simp [haarInner]

/-- **The representative functions with the inner product of `L²(G)`** as an inner product
space. -/
@[implicit_reducible]
def haarCore [μ.IsOpenPosMeasure] : InnerProductSpace.Core ℂ (Space D) where
  inner := haarInner μ hD hU
  conj_inner_symm f f' := star_haarInner μ hD hU f' f
  re_inner_nonneg := haarInner_self_nonneg μ hD hU
  add_left f f' f'' := by simp only [haarInner, conj_add, add_mul, map_add]
  smul_left f f' r := by
    simp only [haarInner, conj_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    rfl
  definite _ := (haarInner_self_eq_zero μ hD hU).1

/-- **The left translations are unitary.** -/
theorem haarInner_leftHom [μ.IsMulLeftInvariant] (g : G) (f f' : Space D) :
    haarInner μ hD hU (leftHom D g f) (leftHom D g f') = haarInner μ hD hU f f' :=
  integral_leftHom μ hD g (conj hU f * f')

/-- **The right translations are unitary.** -/
theorem haarInner_rightHom [μ.IsMulRightInvariant] (g : G) (f f' : Space D) :
    haarInner μ hD hU (rightHom D g f) (rightHom D g f') = haarInner μ hD hU f f' :=
  integral_rightHom μ hD g (conj hU f * f')

/-- **The reverse link variable is the adjoint of the link variable**:
`⟨U_{ab} f, f'⟩ = ⟨f, (U†)_{ba} f'⟩`. -/
theorem haarInner_linkU (a b : n) (f f' : Space D) :
    haarInner μ hD hU (linkU D a b f) f' = haarInner μ hD hU f (linkUrev D b a f') := by
  refine congrArg (integral μ hD) ?_
  change conj hU (coeff D a b * f) * f' = conj hU f * (coeffInv D b a * f')
  rw [conj_mul, conj_coeff]
  ring

/-- **The left electric field of a Hermitian generator is symmetric**, `⟨E_T f, f'⟩ = ⟨f, E_T f'⟩`.
Source: the Hermitian operators `L_a` of arXiv:1409.3085v2, lines 111–129. -/
theorem haarInner_leftGen [μ.IsMulLeftInvariant] {T : lieAlgebra D}
    (hT : T.val.IsHermitian) (f f' : Space D) :
    haarInner μ hD hU (leftGen D T f) f' = haarInner μ hD hU f (leftGen D T f') := by
  have h1 := integral_leftGen μ hD T (conj hU f * f')
  rw [leftGen_mul, leftGen_conj hU hT, map_add, mul_neg, map_neg, ← sub_eq_add_neg,
    sub_eq_zero, mul_comm f'] at h1
  exact h1.symm

/-- **The right electric field of a Hermitian generator is symmetric.** -/
theorem haarInner_rightGen [μ.IsMulRightInvariant] {T : lieAlgebra D}
    (hT : T.val.IsHermitian) (f f' : Space D) :
    haarInner μ hD hU (rightGen D T f) f' = haarInner μ hD hU f (rightGen D T f') := by
  have h1 := integral_rightGen μ hD T (conj hU f * f')
  rw [rightGen_mul, rightGen_conj hU hT, map_add, mul_neg, map_neg, ← sub_eq_add_neg,
    sub_eq_zero, mul_comm f'] at h1
  exact h1.symm

/-- **The electric energy is a sum of squares**: `⟨f, E² f⟩ = Σ_a ⟨E_a f, E_a f⟩` for Hermitian
generators. -/
theorem haarInner_casimir [μ.IsMulLeftInvariant] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
    (hT : ∀ a, (T a).val.IsHermitian) (f : Space D) :
    haarInner μ hD hU f (casimir T f) =
      ∑ a, haarInner μ hD hU (leftGen D (T a) f) (leftGen D (T a) f) := by
  rw [casimir, LinearMap.sum_apply, haarInner_sum_right]
  exact Finset.sum_congr rfl fun a _ ↦ (haarInner_leftGen μ hD hU (hT a) f _).symm

/-- **The electric energy is positive.** -/
theorem haarInner_casimir_nonneg [μ.IsMulLeftInvariant] {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra D} (hT : ∀ a, (T a).val.IsHermitian) (f : Space D) :
    0 ≤ (haarInner μ hD hU f (casimir T f)).re := by
  rw [haarInner_casimir μ hD hU hT, Complex.re_sum]
  exact Finset.sum_nonneg fun a _ ↦ haarInner_self_nonneg μ hD hU _

include μ hD hU in
/-- **The state without flux is the unique state without electric energy**: if every element of
the group is an exponential, `E² f = 0` if and only if `f` is constant. -/
theorem casimir_eq_zero_iff [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hexp : IsExponential D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hTb : IsColourBasis T)
    (hT : ∀ a, (T a).val.IsHermitian) (f : Space D) :
    casimir T f = 0 ↔ ∃ c, f = algebraMap ℂ (Space D) c := by
  constructor
  · intro hf
    have h1 : ∑ a, (haarInner μ hD hU (leftGen D (T a) f) (leftGen D (T a) f)).re = 0 := by
      rw [← Complex.re_sum, ← haarInner_casimir μ hD hU hT, hf]
      simp [haarInner]
    have h2 : ∀ a, leftGen D (T a) f = 0 := fun a ↦ by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        fun a _ ↦ haarInner_self_nonneg μ hD hU _).1 h1 a (Finset.mem_univ a)
      rw [haarInner_self, Complex.ofReal_re] at h3
      rw [← haarInner_self_eq_zero μ hD hU, haarInner_self, h3, Complex.ofReal_zero]
    refine hexp.exists_eq_algebraMap fun X ↦ ?_
    rw [hTb.eq_sum X, ← leftGenₗ_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_smul, leftGenₗ_apply, LinearMap.smul_apply, h2, smul_zero]
  · rintro ⟨c, rfl⟩
    simp [casimir, LinearMap.sum_apply]

end RepFunctions

end LGT

end
