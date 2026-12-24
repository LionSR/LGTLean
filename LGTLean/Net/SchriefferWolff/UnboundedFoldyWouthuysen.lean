/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.DirectRotation
import LGTLean.Net.SchriefferWolff.ResolventOperator
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The Foldy–Wouthuysen transformation of an unbounded operator

Let `H = m β + T` on a Hilbert space, with `m > 0`, `β` bounded and self-adjoint, `β² = 1`, and `T`
self-adjoint, in general unbounded, and odd: `β` preserves the domain of `T` and `T β = -β T`. There
is a bounded antihermitian `S` that anticommutes with `β`, with `‖S‖ ≤ π / 4` and

`e^S H e^{-S} = β (m² + T²)^{1/2}`.

`H` is self-adjoint on the domain of `T` and `‖H x‖² = m² ‖x‖² + ‖T x‖²`, so `R = H⁻¹` is bounded by
`1 / m`. As `T` is odd, `β R + R β = 2 m R²`; hence `β` commutes with `P = |R|`, and the sign `F` of
`H`, `F P = R`, satisfies `β F + F β = 2 m P ≥ 0`. Then `‖F - β‖ ≤ √2`, and the direct rotation
between the spectral projections of `β` and `F` (`LGTLean.Net.SchriefferWolff.DirectRotation`) gives
`S` with `e^S F e^{-S} = β`; it commutes with `P`. The operator `W = P⁻¹` is the square root of
`m² + T²`.

No condition is put on `T` beyond these. For `T` bounded,
`LGTLean.Net.SchriefferWolff.FoldyWouthuysen` gives `S` in closed form. The statements and proofs
are not taken from a source. The file mentions no gauge theory; it belongs in QICLean, beside the
Schrieffer–Wolff transformation.

## Main results

* `ManyBody.FoldyWouthuysen.exists_exp_conj` — two symmetries with nonnegative anticommutator are
  conjugate by `e^S` with `‖S‖ ≤ π / 4`.
* `ManyBody.FoldyWouthuysen.exists_transformation` — the transformation.
-/

open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace ManyBody

namespace FoldyWouthuysen

/-! ### Two symmetries -/

section Symmetries

variable {A : Type*} [CStarAlgebra A] {β : A}

/-- **Two symmetries with nonnegative anticommutator are conjugate by the exponential of a small
generator.** Let `β` and `F` be self-adjoint with square `1`, and `β F + F β ≥ 0`. There is an
antihermitian `S` that anticommutes with `β`, with `‖S‖ ≤ π / 4` and `e^S F e^{-S} = β`, such that
`e^S` commutes with everything that commutes with `β` and `F`. -/
theorem exists_exp_conj [PartialOrder A] [StarOrderedRing A] {F : A} (hβ : IsSelfAdjoint β)
    (hβ1 : β * β = 1) (hF : IsSelfAdjoint F) (hF1 : F * F = 1) (h : 0 ≤ β * F + F * β) :
    ∃ S : A, star S = -S ∧ β * S = -(S * β) ∧ ‖S‖ ≤ Real.pi / 4 ∧
      NormedSpace.exp S * F * NormedSpace.exp (-S) = β ∧
      ∀ X, Commute X β → Commute X F → Commute X (NormedSpace.exp S) := by
  have hproj : ∀ {a : A}, IsSelfAdjoint a → a * a = 1 →
      IsStarProjection ((1 / 2 : ℂ) • (1 + a)) ∧ 2 * ((1 / 2 : ℂ) • (1 + a)) - 1 = a := by
    intro a ha ha1
    refine ⟨⟨?_, IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ((IsSelfAdjoint.one A).add ha)⟩, ?_⟩
    · rw [IsIdempotentElem, smul_mul_smul_comm, add_mul, mul_add, mul_add, ha1]
      simp only [one_mul, mul_one]
      module
    · rw [two_mul]
      module
  obtain ⟨hp₀, hr₀⟩ := hproj hβ hβ1
  obtain ⟨hp, hr⟩ := hproj hF hF1
  set p₀ := (1 / 2 : ℂ) • (1 + β)
  set p := (1 / 2 : ℂ) • (1 + F)
  have h1 : ‖F - β‖ * ‖F - β‖ ≤ 2 := by
    have h2 : star (F - β) * (F - β) = 2 - (β * F + F * β) := by
      rw [star_sub, hF.star_eq, hβ.star_eq, sub_mul, mul_sub, mul_sub, hF1, hβ1,
        ← one_add_one_eq_two]
      abel
    rw [← CStarRing.norm_star_mul_self, CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_two
      (star_mul_self_nonneg _), h2, map_ofNat]
    exact sub_le_self _ h
  have h2 : ‖p - p₀‖ ≤ √2 / 2 := by
    rw [show p - p₀ = (1 / 2 : ℂ) • (F - β) by module, norm_smul]
    have h3 := Real.le_sqrt_of_sq_le (by rwa [sq] : ‖F - β‖ ^ 2 ≤ 2)
    norm_num
    linarith
  have h3 : √2 / 2 < 1 := by
    have h4 : √2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
    linarith
  have h4 : ‖p - p₀‖ < 1 := h2.trans_lt h3
  refine ⟨DirectRotation.generator p₀ p, DirectRotation.star_generator p₀ p, ?_, ?_, ?_,
    fun X hX hXF ↦ ?_⟩
  · have h5 := (isOffDiag_iff_reflection hp₀.isIdempotentElem).mp
      (DirectRotation.isOffDiag_generator hp₀ hp h4)
    rw [hr₀] at h5
    calc _ = β * DirectRotation.generator p₀ p * β * β := by rw [mul_assoc _ β β, hβ1, mul_one]
      _ = _ := by rw [h5, neg_mul]
  · rw [DirectRotation.norm_generator hp₀ hp h4, Real.arcsin_le_iff_le_sin ?_ ?_,
      Real.sin_pi_div_four]
    · exact h2
    · exact ⟨by linarith [norm_nonneg (p - p₀)], h4.le⟩
    · constructor <;> linarith [Real.pi_pos]
  · have h5 := DirectRotation.exp_generator_conj hp₀ hp h4
    set S := DirectRotation.generator p₀ p
    conv_lhs => rw [← hr]
    conv_rhs => rw [← hr₀, ← h5]
    rw [mul_sub, sub_mul, mul_one, DirectRotation.exp_mul_exp_neg]
    noncomm_ring
  · have h5 : Commute X (DirectRotation.doubleReflection p₀ p) := by
      rw [DirectRotation.doubleReflection, hr, hr₀]
      exact hX.mul_right hXF
    have h6 : Commute X (star (DirectRotation.doubleReflection p₀ p)) := by
      rw [DirectRotation.star_doubleReflection hp₀ hp, hr, hr₀]
      exact hXF.mul_right hX
    have h7 : Commute X (DirectRotation.generator p₀ p) := by
      rw [DirectRotation.generator]
      exact ((h5.symm.cfc h6.symm _).symm).smul_right _
    exact h7.exp_right

end Symmetries

/-! ### The transformation of an unbounded operator -/

section Unbounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Two self-adjoint operators with the same square have the same norm on every vector. -/
private theorem norm_apply_eq {X Y : E →L[ℂ] E} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (h : X * X = Y * Y) (x : E) : ‖X x‖ = ‖Y x‖ := by
  have h1 : ⟪X x, X x⟫_ℂ = ⟪Y x, Y x⟫_ℂ := by
    rw [hX.isSymmetric.apply_clm, hY.isSymmetric.apply_clm]
    exact congrArg (fun A : E →L[ℂ] E ↦ ⟪x, A x⟫_ℂ) h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h1)

/-- The absolute value `P` and the sign `F` of an injective self-adjoint operator: `R = F P`. -/
private theorem exists_abs_sign {R : E →L[ℂ] E} (hR : IsSelfAdjoint R)
    (hi : Function.Injective R) : ∃ P F : E →L[ℂ] E, 0 ≤ P ∧ P * P = R * R ∧ DenseRange P ∧
      IsSelfAdjoint F ∧ F * F = 1 ∧ F * P = R ∧ P * F = R ∧
      ∀ X, Commute X (R * R) → Commute X P := by
  have hRR : 0 ≤ R * R := by
    have h1 := star_mul_self_nonneg R
    rwa [hR.star_eq] at h1
  set P := cfc Real.sqrt (R * R) with hP
  have hP0 : 0 ≤ P := cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x
  have hPs : IsSelfAdjoint P := cfc_predicate _ _
  have hPP : P * P = R * R := by
    rw [hP, ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← cfc_id' ℝ (R * R)]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hRR hx)
  have hPc : ∀ X, Commute X (R * R) → Commute X P := fun X hX ↦ (hX.symm.cfc_real _).symm
  have hn : ∀ x, ‖R x‖ = ‖P x‖ := norm_apply_eq hR hPs hPP.symm
  have hPi : Function.Injective P := (injective_iff_map_eq_zero P).mpr fun x hx ↦
    (injective_iff_map_eq_zero R).mp hi x (norm_eq_zero.mp (by rw [hn, hx, norm_zero]))
  have hd : DenseRange P := by
    have h1 : (P : E →L[ℂ] E).rangeᗮ = ⊥ := by
      rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, hPs.star_eq]
      exact LinearMap.ker_eq_bot.mpr hPi
    have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr h1)
    exact h2
  have hc : ∀ {X Y : E →L[ℂ] E}, X * P = Y * P → X = Y := fun {X Y} h ↦
    DFunLike.coe_injective (hd.equalizer X.continuous Y.continuous
      (funext fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) h))
  have hc' : ∀ {X Y : E →L[ℂ] E}, P * X = P * Y → X = Y := fun {X Y} h ↦
    ContinuousLinearMap.ext fun x ↦ hPi (congrArg (fun A : E →L[ℂ] E ↦ A x) h)
  set F := (R : E →ₗ[ℂ] E).extendOfNorm (P : E →ₗ[ℂ] E)
  have hFP : F * P = R := ContinuousLinearMap.ext fun x ↦
    LinearMap.extendOfNorm_eq (f := (R : E →ₗ[ℂ] E)) (e := (P : E →ₗ[ℂ] E)) hd
      ⟨1, fun x ↦ by rw [one_mul]; exact (hn x).le⟩ x
  have hRP : Commute R P := hPc R ((Commute.refl R).mul_right (Commute.refl R))
  have hPF : P * F = R := hc (by rw [mul_assoc, hFP, ← hRP.eq])
  have hFs : star F = F := hc' (by
    have h1 := congrArg star hFP
    rw [star_mul, hPs.star_eq, hR.star_eq] at h1
    rw [h1, hPF])
  refine ⟨P, F, hP0, hPP, hd, hFs, hc (hc ?_), hFP, hPF, hPc⟩
  rw [one_mul, mul_assoc F, hFP, mul_assoc, hRP.eq, ← mul_assoc, hFP, hPP]

/-- An operator with a self-adjoint bounded inverse is self-adjoint. -/
private theorem isSelfAdjoint_of_inverse {W : E →ₗ.[ℂ] E} {P : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    (hd : DenseRange P) (h : ∀ {x z}, (x, z) ∈ W.graph ↔ x = P z) : IsSelfAdjoint W := by
  have hdW : Dense (W.domain : Set E) := hd.mono (by
    rintro _ ⟨z, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (h.mpr rfl))
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨x, z⟩
  change _ ∈ W.adjoint.graph ↔ _
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdW, Submodule.mem_adjoint_iff, h]
  constructor
  · intro h1
    refine ext_inner_left ℂ fun v ↦ ?_
    have h2 := h1 (P v) v (h.mpr rfl)
    rw [sub_eq_zero.mp h2]
    exact hP.isSymmetric v z
  · rintro rfl a b hab
    rw [h.mp hab, sub_eq_zero]
    exact (hP.isSymmetric b z).symm

variable {T : E →ₗ.[ℂ] E} {β : E →L[ℂ] E} {m : ℝ}

/-- **The Foldy–Wouthuysen transformation of an unbounded operator.** Let `T` be self-adjoint, `β`
bounded and self-adjoint with `β² = 1`, and let `β` map the domain of `T` into itself with
`T β = -β T`. Then `H = m β + T` is self-adjoint on the domain of `T`, and there are

* a bounded antihermitian `S` that anticommutes with `β`, with `‖S‖ ≤ π / 4`;
* a self-adjoint `W ≥ m` on the domain of `T` that commutes with `β`, with
  `‖W x‖² = m² ‖x‖² + ‖T x‖²`, that is, `W = (m² + T²)^{1/2}`;

such that `e^S` carries the graph of `H` onto the graph of `β W`: it preserves the common domain,
and `e^S H e^{-S} = β W`. -/
theorem exists_transformation (hT : IsSelfAdjoint T) (hβ : IsSelfAdjoint β) (hβ1 : β * β = 1)
    (hodd : ∀ {x y}, (x, y) ∈ T.graph → (β x, -β y) ∈ T.graph) (hm : 0 < m) :
    IsSelfAdjoint ((((m : ℂ) • β : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T) ∧
    ∃ (S : E →L[ℂ] E) (W : E →ₗ.[ℂ] E), star S = -S ∧ β * S = -(S * β) ∧ ‖S‖ ≤ Real.pi / 4 ∧
      IsSelfAdjoint W ∧ W.domain = T.domain ∧
      (∀ {x y z}, (x, y) ∈ T.graph → (x, z) ∈ W.graph →
        m * ‖x‖ ^ 2 ≤ (⟪x, z⟫_ℂ).re ∧ ‖z‖ ^ 2 = m ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
      (∀ {x z}, (x, z) ∈ W.graph → (β x, β z) ∈ W.graph) ∧
      ∀ {x y}, (x, y) ∈ ((((m : ℂ) • β : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T).graph ↔
        (NormedSpace.exp S x, NormedSpace.exp S y) ∈ ((β : E →ₗ[ℂ] E).compPMap W).graph := by
  have hB : IsSelfAdjoint ((m : ℂ) • β) := IsSelfAdjoint.smul (Complex.conj_ofReal m) hβ
  have hH := hT.vadd hB
  refine ⟨hH, ?_⟩
  set H := (((m : ℂ) • β : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T with hHdef
  have hββ : ∀ x, β (β x) = x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hβ1
  have hβn : ∀ x, ‖β x‖ = ‖x‖ := norm_apply_eq hβ (.one _) (hβ1.trans (one_mul 1).symm)
  have hmem : ∀ {x y}, (x, y) ∈ H.graph ↔ (x, y - (m : ℂ) • β x) ∈ T.graph := fun {x y} ↦
    LinearPMap.mem_graph_vadd_iff
  -- the square of the norm
  have hsq : ∀ {x y}, (x, y) ∈ T.graph → ‖y + (m : ℂ) • β x‖ ^ 2 = m ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y hxy
    have h1 := hT.mem_graph_iff_inner.mp hxy _ _ (hodd hxy)
    have h2 : (⟪y, β x⟫_ℂ).re = 0 := by
      rw [inner_neg_left, hβ.isSymmetric.apply_clm, ← inner_conj_symm (β x) y] at h1
      have h3 := congrArg Complex.re h1
      rw [Complex.neg_re, Complex.conj_re] at h3
      linarith
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, hβn, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    change _ + 2 * ((m : ℂ) * _).re + _ = _
    rw [Complex.re_ofReal_mul, h2]
    ring
  have hsq' : ∀ {x y y'}, (x, y) ∈ T.graph → (x, y') ∈ H.graph →
      ‖y'‖ ^ 2 = m ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y y' h1 h2
    have h3 := T.mem_graph_snd_inj h1 (hmem.mp h2) rfl
    rw [← hsq h1, h3, sub_add_cancel]
  -- the inverse
  obtain ⟨R, hR, hRs, hRn⟩ := exists_isResolventAt (c := 0) hH hm fun x ↦ by
    have h1 := hsq' (hmem.mp (H.mem_graph x)) (H.mem_graph x)
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [h1, mul_pow]
    linarith [sq_nonneg ‖H x - (m : ℂ) • β x‖]
  have hg : ∀ w, (R w, w) ∈ H.graph := fun w ↦ by simpa using hR.mem_graph w
  have hinv : ∀ {x y}, (x, y) ∈ H.graph → R y = x := fun {x y} h ↦ by simpa using hR.apply_eq h
  have hanti : β * R + R * β = (2 * m : ℂ) • (R * R) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 : (β (R w), (2 * m : ℂ) • R w - β w) ∈ H.graph := by
      rw [hmem, hββ]
      convert hodd (hmem.mp (hg w)) using 2
      rw [map_sub, map_smul, hββ]
      module
    have h2 := hinv h1
    rw [map_sub, map_smul] at h2
    exact (sub_eq_iff_eq_add.mp h2).symm
  obtain ⟨P, F, hP0, hPP, hPd, hFs, hF1, hFP, hPF, hPc⟩ := exists_abs_sign hRs hR.injective
  have hPs : IsSelfAdjoint P := .of_nonneg hP0
  have hPm : 0 ≤ P * (1 - (m : ℂ) • P) := by
    have h1 : ‖P‖ ≤ m⁻¹ := P.opNorm_le_bound (inv_nonneg.mpr hm.le) fun x ↦ by
      rw [norm_apply_eq hPs hRs hPP]
      exact R.le_of_opNorm_le hRn x
    have h2 : (m : ℂ) • P ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ ?_).mp ?_
      · rw [Complex.coe_smul]
        exact smul_nonneg hm.le hP0
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm.le]
        exact (mul_le_mul_of_nonneg_left h1 hm.le).trans (mul_inv_cancel₀ hm.ne').le
    exact Commute.mul_nonneg hP0 (sub_nonneg.mpr h2)
      ((Commute.one_right P).sub_right ((Commute.refl P).smul_right _))
  have hβP : Commute β P := by
    refine hPc β ?_
    have h1 := congrArg (· * R) hanti
    have h2 := congrArg (R * ·) hanti
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at h1 h2
    rw [mul_assoc R R R] at h1
    have h3 := h1.trans h2.symm
    rw [mul_assoc β, mul_assoc R β, add_comm (R * (β * R))] at h3
    rw [Commute, SemiconjBy, mul_assoc R]
    exact add_right_cancel h3
  have hc : ∀ {X Y : E →L[ℂ] E}, X * P = Y * P → X = Y := fun {X Y} h ↦
    DFunLike.coe_injective (hPd.equalizer X.continuous Y.continuous
      (funext fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) h))
  have hβF : β * F + F * β = (2 * m : ℂ) • P := hc (by
    rw [add_mul, mul_assoc, mul_assoc, hFP, hβP.eq, ← mul_assoc, hFP, hanti, smul_mul_assoc, hPP])
  obtain ⟨S, hS1, hS2, hS3, hS4, hS5⟩ := exists_exp_conj hβ hβ1 hFs hF1 (by
    rw [hβF, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.coe_smul]
    exact smul_nonneg (by positivity) hP0)
  have hUP := hS5 P hβP.symm (hPF.trans hFP.symm)
  set U := NormedSpace.exp S
  have hUF : U * F = β * U := by
    rw [← hS4, mul_assoc _ _ U, DirectRotation.exp_neg_mul_exp, mul_one]
  have hUi : Function.Injective U := Function.LeftInverse.injective (g := ⇑(NormedSpace.exp (-S)))
    fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) (DirectRotation.exp_neg_mul_exp S)
  set W := (F : E →ₗ[ℂ] E).compPMap H with hW
  have hFF : ∀ x, F (F x) = x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hF1
  have hPFa : ∀ x, P (F x) = R x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hPF
  have hcomp : ∀ {G : E →L[ℂ] E} {V : E →ₗ.[ℂ] E}, (∀ x, G (G x) = x) → ∀ {x z},
      (x, z) ∈ ((G : E →ₗ[ℂ] E).compPMap V).graph ↔ (x, G z) ∈ V.graph := by
    intro G V hG x z
    rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨w, h1, h2⟩
      exact ⟨w, h1, (hG _).symm.trans (congrArg G h2)⟩
    · rintro ⟨w, h1, h2⟩
      exact ⟨w, h1, (congrArg G h2).trans (hG z)⟩
  have hWP : ∀ {x z}, (x, z) ∈ W.graph ↔ x = P z := by
    intro x z
    rw [hW, hcomp hFF]
    constructor
    · intro h
      rw [← hinv h, ← hPFa, hFF]
    · rintro rfl
      have h1 := hg (F z)
      rwa [← hPFa, hFF] at h1
  refine ⟨S, W, hS1, hS2, hS3, isSelfAdjoint_of_inverse hPs hPd hWP, rfl, ?_, ?_, ?_⟩
  · intro x y z hxy hxz
    refine ⟨?_, ?_⟩
    · have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hPm).re_inner_nonneg_left z
      have h2 : ⟪(P * (1 - (m : ℂ) • P)) z, z⟫_ℂ = ⟪P z, z⟫_ℂ - (m : ℂ) * (‖P z‖ : ℂ) ^ 2 := by
        change ⟪P (z - (m : ℂ) • P z), z⟫_ℂ = _
        rw [map_sub, map_smul, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
        congr 2
        exact (hPs.isSymmetric (P z) z).trans (inner_self_eq_norm_sq_to_K _)
      rw [h2] at h1
      change 0 ≤ (_ - _ : ℂ).re at h1
      rw [Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
      rw [hWP.mp hxz]
      exact sub_nonneg.mp h1
    · rw [← show ‖F z‖ = ‖z‖ from norm_apply_eq hFs (.one _) (hF1.trans (one_mul 1).symm) z]
      exact hsq' hxy ((hcomp hFF).mp hxz)
  · intro x z hxz
    rw [hWP] at hxz ⊢
    rw [hxz]
    exact congrArg (fun A : E →L[ℂ] E ↦ A z) hβP.eq
  · intro x y
    have h1 : P (β (U y)) = U (R y) := by
      have h2 : P * (β * U) = U * R := by rw [← hUF, ← mul_assoc, hUP.eq, mul_assoc, hPF]
      exact congrArg (fun A : E →L[ℂ] E ↦ A y) h2
    rw [hcomp hββ, hWP, h1, hUi.eq_iff]
    constructor
    · exact fun h ↦ (hinv h).symm
    · rintro rfl
      exact hg y

end Unbounded

end FoldyWouthuysen

end ManyBody

end
