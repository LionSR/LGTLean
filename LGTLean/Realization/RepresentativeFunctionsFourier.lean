/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLieAlgebra
import LGTLean.Realization.CompactIsotypic
import LGTLean.Realization.RepresentativeFunctionsDense

/-!
# The irreducible representations in the representative functions

Let `D` be a continuous unitary matrix representation of a compact group `G` and `Space D` its
representative functions. For a continuous function `c` the average of the left translations,

`(A_c f)(g) = ∫ c(h) f(h⁻¹ g) dμ(h)`,

maps representative functions to representative functions
(`LGT.RepFunctions.leftAverage`), and commutes with every linear map that commutes with the left
translations.

If `D` is faithful, the functions `conj D^J_{ab}` of every irreducible representation `J` of `G`
are representative functions of `D` (`LGT.RepFunctions.exists_val_eq_star_rep`), and
`A_{d_J conj χ_J}` is the projection onto their span. By Schur's lemma every linear map that
commutes with the left and with the right translations, such as the electric energy of a link, is a
number `c_J` on this span (`LGT.RepFunctions.exists_mul_leftAverage_isotypicCoeff`).

For the electric energy `E² = Σ_a E_a²` the number is real and nonnegative; it is the value `C₂(J)`
of the quadratic Casimir operator (`LGT.RepFunctions.existsUnique_casimir_mul_leftAverage`,
`LGT.RepFunctions.nonneg_of_casimir_mul_leftAverage`).

This file completes `LGTLean/Realization/RepresentativeFunctionsDense.lean`; except for the
statement on the electric energy it mentions no gauge theory.

## Main definition

* `LGT.RepFunctions.leftAverage` — the operator `A_c`.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace RepFunctions

open CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)

/-! ### Averages of the left translations -/

section Average

variable [IsFiniteMeasure μ] (c : C(G, ℂ))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
include hD in
private theorem continuous_mul_translate (f : Space D) (g : G) :
    Continuous fun h ↦ c h * f.val (h⁻¹ * g) :=
  c.continuous.mul ((continuous hD f).comp (by fun_prop : Continuous fun h : G ↦ h⁻¹ * g))

include hD in
private theorem integrable_mul_translate (f : Space D) (g : G) :
    Integrable (fun h ↦ c h * f.val (h⁻¹ * g)) μ :=
  (continuous_mul_translate hD c f g).integrable_of_hasCompactSupport (.of_compactSpace _)

include hD in
/-- The left translations of one function lie in a finite-dimensional space: with
`f(x y) = Σ_k u_k(x) v_k(y)` the average is `Σ_k (∫ c(h) u_k(h⁻¹) dμ(h)) v_k`. -/
private theorem integral_translate_eq {f : Space D} {κ : Type} [Fintype κ] {u v : κ → Space D}
    (h : ∀ x y, f.val (x * y) = ∑ k, (u k).val x * (v k).val y) (g : G) :
    ∫ h, c h * f.val (h⁻¹ * g) ∂μ =
      (∑ k, (∫ h, c h * (u k).val h⁻¹ ∂μ) • v k : Space D).val g := by
  have hi : ∀ k, Integrable (fun h ↦ c h * (u k).val h⁻¹) μ := fun k ↦ by
    simpa using integrable_mul_translate μ hD c (u k) 1
  simp only [h, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun k _ ↦ (hi k).mul_const _, sum_smul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _

/-- **The average of the left translations**, `(A_c f)(g) = ∫ c(h) f(h⁻¹ g) dμ(h)`, on the
representative functions. -/
def leftAverage : Module.End ℂ (Space D) where
  toFun f := ⟨fun g ↦ ∫ h, c h * f.val (h⁻¹ * g) ∂μ, by
    obtain ⟨κ, _, u, v, h⟩ := exists_apply_mul_eq f
    rw [show (fun g ↦ ∫ h, c h * f.val (h⁻¹ * g) ∂μ) = _ from
      funext (integral_translate_eq μ hD c h)]
    exact Subtype.property _⟩
  map_add' f f' := ext fun g ↦ by
    simp only [add_apply, mul_add]
    exact integral_add (integrable_mul_translate μ hD c f g)
      (integrable_mul_translate μ hD c f' g)
  map_smul' r f := ext fun g ↦ by
    simp only [smul_apply, RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun h ↦ by ring)

theorem leftAverage_apply (f : Space D) (g : G) :
    (leftAverage μ hD c f).val g = ∫ h, c h * f.val (h⁻¹ * g) ∂μ :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- With `f(x y) = Σ_k u_k(x) v_k(y)` the translations of `f` are combinations of the `v_k`. -/
theorem leftHom_eq_sum {f : Space D} {κ : Type} [Fintype κ] {u v : κ → Space D}
    (h : ∀ x y, f.val (x * y) = ∑ k, (u k).val x * (v k).val y) (x : G) :
    leftHom D x f = ∑ k, (u k).val x⁻¹ • v k :=
  ext fun g ↦ by rw [sum_smul_apply]; exact h _ _

theorem leftAverage_eq_sum {f : Space D} {κ : Type} [Fintype κ] {u v : κ → Space D}
    (h : ∀ x y, f.val (x * y) = ∑ k, (u k).val x * (v k).val y) :
    leftAverage μ hD c f = ∑ k, (∫ h, c h * (u k).val h⁻¹ ∂μ) • v k :=
  ext (integral_translate_eq μ hD c h)

/-- **A linear map that commutes with the left translations commutes with their averages.** -/
theorem commute_leftAverage {C : Module.End ℂ (Space D)} (hC : ∀ h, Commute C (leftHom D h)) :
    Commute C (leftAverage μ hD c) := by
  refine LinearMap.ext fun f ↦ ext fun g ↦ ?_
  obtain ⟨κ, _, u, v, h⟩ := exists_apply_mul_eq f
  have hi : ∀ k, Integrable (fun h ↦ c h * (u k).val h⁻¹) μ := fun k ↦ by
    simpa using integrable_mul_translate μ hD c (u k) 1
  have h1 : ∀ x, (C f).val (x⁻¹ * g) = ∑ k, (u k).val x⁻¹ * (C (v k)).val g := fun x ↦ by
    have h2 := congrArg (fun F ↦ F.val g) (LinearMap.congr_fun (hC x).eq f)
    simp only [mul_apply_eq_comp, leftHom_eq_sum h, map_sum, map_smul, sum_smul_apply] at h2
    exact h2.symm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, leftAverage_apply, leftAverage_eq_sum μ hD c h,
    map_sum]
  simp only [map_smul, h1, sum_smul_apply, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun k _ ↦ (hi k).mul_const _]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm

end Average

/-! ### The matrix coefficients of the irreducible representations -/

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)

/-- The number `d_J ∫ conj D^J_{cb}(k⁻¹) f(k) dμ(k) = d_J ∫ D^J_{bc}(k) f(k) dμ(k)`. -/
private def coord (J : ι) (b : d J) (f : G → ℂ) (c : d J) : ℂ :=
  Fintype.card (d J) * ∫ k, R.rep J k b c * f k ∂μ

/-- The average with a matrix coefficient, `Σ_c λ_c(f) conj D^J_{ac}`. -/
private theorem leftAverage_unitCoeff_apply (J : ι) (a b : d J) (f : Space D) (g : G) :
    (leftAverage μ hD (unitCoeff R J a b) f).val g =
      ∑ c, coord μ R J b f.val c * star (R.rep J g a c) := by
  have hi : ∀ c, Integrable (fun k ↦ R.rep J k b c * f.val k) μ := fun c ↦
    (((R.continuous_rep J).matrix_elem b c).mul (continuous hD f)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [leftAverage_apply,
    ← integral_div_left_eq_self (fun h ↦ unitCoeff R J a b h * f.val (h⁻¹ * g)) μ g]
  have h1 : ∀ k, unitCoeff R J a b (g / k) * f.val ((g / k)⁻¹ * g) =
      ∑ c, Fintype.card (d J) * star (R.rep J g a c) * (R.rep J k b c * f.val k) := fun k ↦ by
    have h2 : ∀ c, star (R.rep J k⁻¹ c b) = R.rep J k b c := fun c ↦ R.star_rep_inv J k c b
    rw [unitCoeff_apply, inv_div, div_mul_cancel, div_eq_mul_inv, map_mul,
      Matrix.mul_apply, star_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [star_mul', h2]; ring
  simp only [h1]
  rw [integral_finsetSum _ fun c _ ↦ (hi c).const_mul _]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_const_mul, coord]
  ring

/-- The numbers `λ_c(f)` depend continuously on a continuous function `f`. -/
private def coordCLM (J : ι) (b : d J) : C(G, ℂ) →L[ℂ] (d J → ℂ) :=
  ContinuousLinearMap.pi fun c ↦ (Fintype.card (d J) : ℂ) •
    (innerSL ℂ (ContinuousMap.toLp 2 μ ℂ (star (R.coeff ⟨J, b, c⟩)))).comp
      (ContinuousMap.toLp 2 μ ℂ)

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
private theorem coordCLM_apply (J : ι) (b : d J) (f : C(G, ℂ)) (c : d J) :
    coordCLM μ R J b f c = coord μ R J b f c := by
  change (Fintype.card (d J) : ℂ) • innerSL ℂ (ContinuousMap.toLp 2 μ ℂ (star (R.coeff ⟨J, b, c⟩)))
    (ContinuousMap.toLp 2 μ ℂ f) = _
  rw [innerSL_apply_apply, ContinuousMap.inner_toLp, smul_eq_mul, coord]
  congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp [mul_comm]

include μ hD in
/-- **The functions `conj D^J_{ac}` of the irreducible representations are representative
functions** of a faithful continuous unitary matrix representation. -/
theorem exists_val_eq_star_rep (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)
    (J : ι) (a c : d J) : ∃ f : Space D, ∀ g, f.val g = star (R.rep J g a c) := by
  classical
  have := R.irreducible J
  let Λ : Space D →ₗ[ℂ] (d J → ℂ) := (coordCLM μ R J c).toLinearMap ∘ₗ toContinuousMap hD
  -- the unit vector `e_c` is the value of `λ` at `conj D^J_{cc}`
  have h1 : coordCLM μ R J c (star (R.coeff ⟨J, c, c⟩)) = Pi.single c 1 := by
    funext e
    rw [coordCLM_apply, coord]
    have h2 := integral_mul_star_self (μ := μ) (R.continuous_rep J) (R.unitary J) c e c c
    change (Fintype.card (d J) : ℂ) * ∫ k, R.rep J k c e * star (R.rep J k c c) ∂μ = _
    have hc : (Fintype.card (d J) : ℂ) ≠ 0 := by
      have : Nonempty (d J) := ⟨c⟩
      exact_mod_cast Fintype.card_ne_zero
    rw [h2]
    by_cases he : e = c
    · subst he
      simp [hc]
    · simp [he]
  have h3 : (Pi.single c 1 : d J → ℂ) ∈ LinearMap.range Λ := by
    have h4 : IsClosed (LinearMap.range Λ : Set (d J → ℂ)) :=
      Submodule.isClosed_of_finiteDimensional _
    rw [← SetLike.mem_coe, ← h4.closure_eq, ← h1]
    refine map_mem_closure (coordCLM μ R J c).continuous
      (denseRange_toContinuousMap hD hU hinj (star (R.coeff ⟨J, c, c⟩))) ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  obtain ⟨f, hf⟩ := h3
  refine ⟨leftAverage μ hD (unitCoeff R J a c) f, fun g ↦ ?_⟩
  have h5 : ∀ e, coord μ R J c f.val e = (Pi.single c 1 : d J → ℂ) e := fun e ↦
    (coordCLM_apply μ R J c (toContinuousMap hD f) e).symm.trans (congrFun hf e)
  rw [leftAverage_unitCoeff_apply]
  simp [h5, Pi.single_apply]

/-- **Schur's lemma for the representative functions**: a linear map that commutes with the left
and with the right translations is a number on the functions of the irreducible representation `J`,
the range of `A_{d_J conj χ_J}`. -/
theorem exists_mul_leftAverage_isotypicCoeff (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) {C : Module.End ℂ (Space D)}
    (hL : ∀ h, Commute C (leftHom D h)) (hR : ∀ h, Commute C (rightHom D h)) (J : ι) :
    ∃ c : ℂ, C * leftAverage μ hD (isotypicCoeff R J) =
      c • leftAverage μ hD (isotypicCoeff R J) := by
  classical
  have := R.irreducible J
  choose F hF using exists_val_eq_star_rep μ hD R hU hinj J
  let M : Matrix (d J) (d J) ℂ := of fun a b ↦ (C (F a b)).val 1
  -- the right translations give `C F_{ab} = Σ_c M_{ac} F_{cb}`
  have h1 : ∀ a b, C (F a b) = ∑ c, M a c • F c b := fun a b ↦ ext fun g ↦ by
    have h2 : rightHom D g (F a b) = ∑ c, star (R.rep J g c b) • F a c := ext fun x ↦ by
      change (F a b).val (x * g) = _
      rw [hF, map_mul, Matrix.mul_apply, star_sum, sum_smul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [star_mul', hF, mul_comm]
    have h3 := congrArg (fun f ↦ f.val 1) (LinearMap.congr_fun (hR g).eq (F a b))
    simp only [mul_apply_eq_comp, h2, map_sum, map_smul, sum_smul_apply] at h3
    have h4 : (rightHom D g (C (F a b))).val 1 = (C (F a b)).val g :=
      congrArg (C (F a b)).val (one_mul g)
    rw [← h4, ← h3, sum_smul_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hF, mul_comm]; rfl
  -- the left translations give that `Mᵀ` commutes with the representation
  have h2 : ∀ h, R.rep J h * Mᵀ = Mᵀ * R.rep J h := fun h ↦ by
    ext b a
    have h3 : leftHom D h (F a b) = ∑ c, R.rep J h c a • F c b := ext fun x ↦ by
      change (F a b).val (h⁻¹ * x) = _
      rw [hF, map_mul, Matrix.mul_apply, star_sum, sum_smul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [star_mul', hF]
      exact congrArg (· * _) (R.star_rep_inv J h a c)
    have h4 := congrArg (fun f ↦ f.val 1) (LinearMap.congr_fun (hL h).eq (F a b))
    simp only [mul_apply_eq_comp, h3, map_sum, map_smul, sum_smul_apply] at h4
    have h5 : (leftHom D h (C (F a b))).val 1 = ∑ c, M a c * R.rep J h b c := by
      change (C (F a b)).val (h⁻¹ * 1) = _
      rw [mul_one, h1, sum_smul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ congrArg _ ((hF c b _).trans (R.star_rep_inv J h c b))
    rw [h5] at h4
    simp only [Matrix.mul_apply, transpose_apply]
    refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ mul_comm _ _) (h4.symm.trans ?_)
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  obtain ⟨c, hc⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep J) h2
  have hM : ∀ a b, M a b = if a = b then c else 0 := fun a b ↦ by
    have := congrFun (congrFun hc b) a
    rw [scalar_apply, diagonal_apply, transpose_apply] at this
    rw [← this]
    exact if_congr eq_comm rfl rfl
  have h3 : ∀ a b, C (F a b) = c • F a b := fun a b ↦ by
    simp [h1, hM]
  refine ⟨c, LinearMap.ext fun f ↦ ?_⟩
  have h4 : leftAverage μ hD (isotypicCoeff R J) f = ∑ a, ∑ e, coord μ R J a f.val e • F a e :=
    ext fun g ↦ by
      have h5 : ∀ a, (∑ e, coord μ R J a f.val e • F a e : Space D).val g =
          (leftAverage μ hD (unitCoeff R J a a) f).val g := fun a ↦ by
        rw [leftAverage_unitCoeff_apply, sum_smul_apply]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [hF]
      rw [sum_apply, Finset.sum_congr rfl fun a _ ↦ h5 a]
      simp only [leftAverage_apply, isotypicCoeff, _root_.sum_apply, Finset.sum_mul]
      exact integral_finsetSum _ fun a _ ↦ integrable_mul_translate μ hD _ f g
  rw [mul_apply_eq_comp, LinearMap.smul_apply, h4]
  simp only [map_sum, map_smul, h3, Finset.smul_sum, smul_comm c]

/-- **The average `A_{d_J conj χ_J}` fixes the functions `conj D^J_{ac}`.** -/
theorem leftAverage_isotypicCoeff_of_val_eq {J : ι} {a c : d J} {F : Space D}
    (hF : ∀ g, F.val g = star (R.rep J g a c)) :
    leftAverage μ hD (isotypicCoeff R J) F = F := by
  classical
  have := R.irreducible J
  have hc : (Fintype.card (d J) : ℂ) ≠ 0 := by
    have : Nonempty (d J) := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  refine ext fun g ↦ ?_
  have h1 : (leftAverage μ hD (isotypicCoeff R J) F).val g =
      ∑ b, (leftAverage μ hD (unitCoeff R J b b) F).val g := by
    simp only [leftAverage_apply, isotypicCoeff, _root_.sum_apply, Finset.sum_mul]
    exact integral_finsetSum _ fun b _ ↦ integrable_mul_translate μ hD _ F g
  have h2 : ∀ b e, coord μ R J b F.val e = if b = a ∧ e = c then 1 else 0 := fun b e ↦ by
    simp only [coord, hF]
    rw [integral_mul_star_self (R.continuous_rep J) (R.unitary J)]
    split_ifs <;> simp [hc]
  rw [h1, hF]
  simp [leftAverage_unitCoeff_apply, h2, ite_and]

/-- Every irreducible representation occurs in the representative functions of a faithful
representation: the average `A_{d_J conj χ_J}` is not zero. -/
theorem leftAverage_isotypicCoeff_ne_zero (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) (J : ι) : leftAverage μ hD (isotypicCoeff R J) ≠ 0 := by
  obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
  obtain ⟨F, hF⟩ := exists_val_eq_star_rep μ hD R hU hinj J a a
  intro h
  have h1 : F.val 1 = 0 := by
    rw [← leftAverage_isotypicCoeff_of_val_eq μ hD R hF, h]
    rfl
  simp [hF] at h1

/-! ### The electric energy -/

include μ hD in
open scoped ComplexOrder in
/-- An eigenvalue `c` of the electric energy with eigenvector `f ≠ 0` satisfies `0 ≤ c`. -/
private theorem eigenvalue_nonneg (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra D} (hT : IsColourBasis T) {f : Space D} (hf : f ≠ 0) {c : ℂ}
    (hc : casimir T f = c • f) : 0 ≤ c := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ
    isCompact_univ (by simp)
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have h1 := haarInner_casimir μ hD hU hTh f
  have h2 : ∀ x, 0 ≤ haarInner μ hD hU x x := fun x ↦ by
    rw [haarInner_self]
    exact_mod_cast integral_nonneg fun g ↦ by positivity
  have h3 : haarInner μ hD hU f (c • f) = c * haarInner μ hD hU f f := by
    rw [haarInner_eq, haarInner_eq, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun g ↦ by simp only [smul_apply]; ring)
  rw [casimir_eq_casimir hT hT', hc, h3] at h1
  have h4 : 0 < haarInner μ hD hU f f :=
    (h2 f).lt_of_ne fun h ↦ hf ((haarInner_self_eq_zero μ hD hU).1 h.symm)
  have h5 : 0 ≤ c * haarInner μ hD hU f f := h1 ▸ Finset.sum_nonneg fun a _ ↦ h2 _
  rw [haarInner_self] at h4 h5
  have h6 : 0 < ∫ g, ‖f.val g‖ ^ 2 ∂μ := Complex.zero_lt_real.1 h4
  rw [Complex.nonneg_iff, Complex.re_mul_ofReal, Complex.im_mul_ofReal] at h5
  exact Complex.nonneg_iff.2 ⟨nonneg_of_mul_nonneg_left h5.1 h6,
    ((mul_eq_zero.1 h5.2.symm).resolve_right h6.ne').symm⟩

open scoped ComplexOrder in
/-- **The electric energy of a link is a nonnegative number `C₂(J)` on each irreducible
representation `J`**, the value of the quadratic Casimir operator. -/
theorem existsUnique_casimir_mul_leftAverage (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D}
    (hT : IsColourBasis T) (J : ι) :
    ∃! c : ℝ, casimir T * leftAverage μ hD (isotypicCoeff R J) =
      (c : ℂ) • leftAverage μ hD (isotypicCoeff R J) := by
  have hne := leftAverage_isotypicCoeff_ne_zero μ hD R hU hinj J
  obtain ⟨c, hc⟩ := exists_mul_leftAverage_isotypicCoeff μ hD R hU hinj
    (commute_casimir_leftHom hT) (commute_casimir_rightHom T) J
  obtain ⟨f, hf⟩ : ∃ f, leftAverage μ hD (isotypicCoeff R J) f ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  have hr : c = (c.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.1
    (eigenvalue_nonneg μ hD hU hT hf (LinearMap.congr_fun hc f))).2.symm
  refine ⟨c.re, by change _ = (c.re : ℂ) • _; rwa [← hr], fun c' hc' ↦ ?_⟩
  have h1 := smul_left_injective ℂ hne (hc'.symm.trans hc)
  simp [← h1]

/-- **The value `C₂(J)` of the electric energy can be read off from one function** `f ≠ 0` of the
irreducible representation `J`. -/
theorem casimir_mul_leftAverage_of_apply (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D}
    (hT : IsColourBasis T) {J : ι} {f : Space D} (hf : f ≠ 0)
    (hJ : leftAverage μ hD (isotypicCoeff R J) f = f) {c : ℂ} (hc : casimir T f = c • f) :
    casimir T * leftAverage μ hD (isotypicCoeff R J) =
      c • leftAverage μ hD (isotypicCoeff R J) := by
  obtain ⟨c', hc'⟩ := exists_mul_leftAverage_isotypicCoeff μ hD R hU hinj
    (commute_casimir_leftHom hT) (commute_casimir_rightHom T) J
  have h1 := LinearMap.congr_fun hc' f
  rw [mul_apply_eq_comp, LinearMap.smul_apply, hJ, hc] at h1
  rw [hc', smul_left_injective ℂ hf h1]

open scoped ComplexOrder in
/-- **The value of the electric energy on an irreducible representation is not negative.** -/
theorem nonneg_of_casimir_mul_leftAverage (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D}
    (hT : IsColourBasis T) {J : ι} {c : ℝ}
    (hc : casimir T * leftAverage μ hD (isotypicCoeff R J) =
      (c : ℂ) • leftAverage μ hD (isotypicCoeff R J)) : 0 ≤ c := by
  obtain ⟨f, hf⟩ : ∃ f, leftAverage μ hD (isotypicCoeff R J) f ≠ 0 := by
    by_contra! h
    exact leftAverage_isotypicCoeff_ne_zero μ hD R hU hinj J (LinearMap.ext h)
  exact_mod_cast eigenvalue_nonneg μ hD hU hT hf (LinearMap.congr_fun hc f)

end RepFunctions

end LGT

end
