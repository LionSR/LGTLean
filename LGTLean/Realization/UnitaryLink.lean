/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsCasimir
import LGTLean.Realization.RepresentativeFunctionsExp
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# The groups `SU(N)` and `U(N)`: Lie algebra, generators, exponentials

For the defining representations of `SU(N)` and `U(N)` this file identifies the data that enter the
electric field on representative functions
(`LGTLean/Realization/RepresentativeFunctionsLie.lean`,
`LGTLean/Realization/RepresentativeFunctionsCasimir.lean`).

* Every Hermitian matrix generates a one-parameter group `t ↦ exp(itT)` in `U(N)`, and in `SU(N)`
  if it is traceless (`LGT.RepFunctions.exists_isOneParameter_unitary`,
  `LGT.RepFunctions.exists_isOneParameter_specialUnitary`), since `det exp(itT) = exp(it tr T)`.
* The Lie algebra `LGT.RepFunctions.lieAlgebra` consists of all matrices for `U(N)` and of the
  traceless ones for `SU(N)` (`LGT.RepFunctions.mem_lieAlgebra_unitary`,
  `LGT.RepFunctions.mem_lieAlgebra_specialUnitary`): the complexified Lie algebras. That the trace
  must vanish for `SU(N)` is the derivative of the relation `det D = 1` between the matrix
  entries.
* Hermitian generators with `tr(T_a T_b) = δ_{ab}/2` spanning the Lie algebra exist
  (`LGT.RepFunctions.exists_isColourBasis_unitary`,
  `LGT.RepFunctions.exists_isColourBasis_specialUnitary`), such as half the Pauli or half the
  Gell-Mann matrices, and for all of them `Σ_a T_a T_a` is `N/2` for `U(N)` and
  `C_F = (N² - 1)/(2N)` for `SU(N)`.
* Every element of `U(N)` and of `SU(N)` is `exp(iT)` with a Hermitian generator `T` of the group
  (`LGT.RepFunctions.isExponential_unitary`, `LGT.RepFunctions.isExponential_specialUnitary`):
  both groups are connected, and wave functions without electric field are constant.

Sources: Kogut and Susskind; Zohar and Burrello, arXiv:1409.3085v2, lines 111–129; Zohar, Cirac and
Reznik, arXiv:1503.02312v2, lines 590–631 and 1106–1122.

## Main definitions

* `LGT.RepFunctions.unitaryHom`, `LGT.RepFunctions.specialUnitaryHom` — the defining
  representations of `U(N)` and `SU(N)`.
-/

open Matrix NormedSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The defining representation of `U(N)`. -/
def unitaryHom : unitaryGroup n ℂ →* Matrix n n ℂ :=
  (unitaryGroup n ℂ).subtype

/-- The defining representation of `SU(N)`. -/
def specialUnitaryHom : specialUnitaryGroup n ℂ →* Matrix n n ℂ :=
  (specialUnitaryGroup n ℂ).subtype

variable {n}

@[simp]
theorem unitaryHom_apply (g : unitaryGroup n ℂ) : unitaryHom n g = g.val :=
  rfl

@[simp]
theorem specialUnitaryHom_apply (g : specialUnitaryGroup n ℂ) : specialUnitaryHom n g = g.val :=
  rfl

theorem unitaryHom_mem (g : unitaryGroup n ℂ) : unitaryHom n g ∈ unitaryGroup n ℂ :=
  g.property

theorem specialUnitaryHom_mem (g : specialUnitaryGroup n ℂ) :
    specialUnitaryHom n g ∈ unitaryGroup n ℂ :=
  (mem_specialUnitaryGroup_iff.1 g.property).1

/-! ### Exponentials of Hermitian matrices in an eigenbasis -/

/-- `V diag(θ) V†`, the Hermitian matrix with eigenvalues `θ` and eigenvectors the columns
of `V`. -/
def ofEigen (V : Matrix n n ℂ) (θ : n → ℝ) : Matrix n n ℂ :=
  V * diagonal (fun i ↦ (θ i : ℂ)) * Vᴴ

theorem isHermitian_ofEigen (V : Matrix n n ℂ) (θ : n → ℝ) : (ofEigen V θ).IsHermitian := by
  rw [IsHermitian, ofEigen, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

/-- A Hermitian matrix is `V diag(θ) V†` with `V` unitary. -/
theorem _root_.Matrix.IsHermitian.exists_eq_ofEigen {T : Matrix n n ℂ} (hT : T.IsHermitian) :
    ∃ (V : Matrix n n ℂ) (θ : n → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ T = ofEigen V θ := by
  obtain ⟨V, a, -, h1, h2, h3, -⟩ := exists_unitary_diagonal_of_commute hT hT rfl
  exact ⟨V, a, h1, h2, h3⟩

variable {V : Matrix n n ℂ}

theorem trace_ofEigen (hV : Vᴴ * V = 1) (θ : n → ℝ) : (ofEigen V θ).trace = ∑ i, (θ i : ℂ) := by
  rw [ofEigen, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]

/-- `exp(itT) = V diag(e^{itθ}) V†` for `T = V diag(θ) V†`. -/
theorem exp_ofEigen (hV : V * Vᴴ = 1) (θ : n → ℝ) (t : ℝ) :
    exp ((t * Complex.I : ℂ) • ofEigen V θ) =
      V * diagonal (fun i ↦ Complex.exp (t * θ i * Complex.I)) * Vᴴ := by
  have hinv : V⁻¹ = Vᴴ := inv_eq_right_inv hV
  have hU : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).2 (isUnit_det_of_right_inverse hV)
  rw [ofEigen, ← smul_mul_assoc, ← mul_smul_comm, ← hinv, exp_conj _ _ hU, ← diagonal_smul,
    exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  congr 1
  ring

theorem mem_unitaryGroup_conj_diagonal (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (φ : n → ℝ) :
    V * diagonal (fun i ↦ Complex.exp (φ i * Complex.I)) * Vᴴ ∈ unitaryGroup n ℂ := by
  have h1 : V ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff.2 hV
  have h2 : Vᴴ ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff.2 (by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, hV'])
  refine mul_mem (mul_mem h1 (mem_unitaryGroup_iff.2 ?_)) h2
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem exp_ofEigen_mem_unitaryGroup (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (θ : n → ℝ) (t : ℝ) :
    exp ((t * Complex.I : ℂ) • ofEigen V θ) ∈ unitaryGroup n ℂ := by
  rw [exp_ofEigen hV]
  simpa using mem_unitaryGroup_conj_diagonal hV hV' fun i ↦ t * θ i

theorem det_conj_diagonal (hV : V * Vᴴ = 1) (φ : n → ℂ) :
    (V * diagonal φ * Vᴴ).det = ∏ i, φ i := by
  have h := congrArg det hV
  rw [det_mul, det_one] at h
  rw [det_mul, det_mul, det_diagonal, mul_right_comm, h, one_mul]

/-- `det exp(itT) = exp(it tr T)` for Hermitian `T`. -/
theorem det_exp_ofEigen (hV : V * Vᴴ = 1) (θ : n → ℝ) (t : ℝ) :
    (exp ((t * Complex.I : ℂ) • ofEigen V θ)).det =
      Complex.exp (t * (∑ i, (θ i : ℂ)) * Complex.I) := by
  rw [exp_ofEigen hV, det_conj_diagonal hV, ← Complex.exp_sum, Finset.mul_sum, Finset.sum_mul]

/-- **Every unitary matrix is diagonal in an orthonormal basis**, with eigenvalues `e^{iθ}`. -/
theorem exists_eq_conj_diagonal_exp {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ∃ (V : Matrix n n ℂ) (θ : n → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      U = V * diagonal (fun i ↦ Complex.exp (θ i * Complex.I)) * Vᴴ := by
  have h1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have h2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hA : (U + Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hB : (Complex.I • (U - Uᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  obtain ⟨V, a, b, hV, hV', hVa, hVb⟩ := exists_unitary_diagonal_of_commute hA hB (by
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, h1, h2]
    congr 1
    abel)
  set z : n → ℂ := fun i ↦ ((a i : ℂ) - Complex.I * b i) / 2 with hz
  have hUz : U = V * diagonal z * Vᴴ := by
    have h3 : U = (1 / 2 : ℂ) • ((U + Uᴴ) - Complex.I • (Complex.I • (U - Uᴴ))) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      module
    have h4 : diagonal z = (1 / 2 : ℂ) • (diagonal (fun i ↦ (a i : ℂ)) -
        Complex.I • diagonal fun i ↦ (b i : ℂ)) := by
      rw [← diagonal_smul, diagonal_sub, ← diagonal_smul]
      congr 1
      funext i
      simp [hz]
      ring
    rw [h4, mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
      smul_mul_assoc, ← hVa, ← hVb]
    exact h3
  have hone : ∀ i, ‖z i‖ = 1 := fun i ↦ by
    have h5 : diagonal z * diagonal (star z) = 1 := by
      calc diagonal z * diagonal (star z) = Vᴴ * (U * Uᴴ) * V := by
            rw [hUz, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
              diagonal_conjTranspose]
            calc _ = (Vᴴ * V) * diagonal z * (Vᴴ * V) * diagonal (star z) * (Vᴴ * V) := by
                  rw [hV]; simp
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hV]
    have h6 := congrFun (congrFun h5 i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h6
    have h7 : ‖z i‖ ^ 2 = 1 := by exact_mod_cast h6
    nlinarith [norm_nonneg (z i)]
  refine ⟨V, fun i ↦ (z i).arg, hV, hV', ?_⟩
  rw [hUz]
  congr 3
  funext i
  have := Complex.norm_mul_exp_arg_mul_I (z i)
  rw [hone, Complex.ofReal_one, one_mul] at this
  exact this.symm

/-! ### `U(N)` -/

/-- **Every Hermitian matrix generates a one-parameter group in `U(N)`.** -/
theorem exists_isOneParameter_unitary {T : Matrix n n ℂ} (hT : T.IsHermitian) :
    ∃ γ, IsOneParameter (unitaryHom n) T γ := by
  obtain ⟨V, θ, hV, hV', rfl⟩ := hT.exists_eq_ofEigen
  exact ⟨fun t ↦ ⟨_, exp_ofEigen_mem_unitaryGroup hV' hV θ t⟩, Subtype.ext (by simp), fun t ↦ rfl⟩

/-- **Every element of `U(N)` is `exp(iT)` with `T` Hermitian.** -/
theorem isExponential_unitary : IsExponential (unitaryHom n) := by
  intro g
  obtain ⟨V, θ, hV, hV', hg⟩ := exists_eq_conj_diagonal_exp g.property
  refine ⟨ofEigen V θ, fun t ↦ ⟨_, exp_ofEigen_mem_unitaryGroup hV' hV θ t⟩,
    isHermitian_ofEigen V θ, ⟨Subtype.ext (by simp), fun t ↦ rfl⟩, Subtype.ext ?_⟩
  change exp _ = g.val
  rw [exp_ofEigen hV', hg]
  simp

omit [Fintype n] [DecidableEq n] in
/-- A subspace of matrices containing the Hermitian and skew-Hermitian parts: every matrix is
`A + iB` with `A`, `B` Hermitian combinations of itself and its adjoint. -/
theorem mem_of_hermitian_parts {W : Submodule ℂ (Matrix n n ℂ)} {X : Matrix n n ℂ}
    (h1 : X + Xᴴ ∈ W) (h2 : Complex.I • (X - Xᴴ) ∈ W) : X ∈ W := by
  have h : X = (1 / 2 : ℂ) • (X + Xᴴ) + (-Complex.I / 2) • Complex.I • (X - Xᴴ) := by
    rw [smul_smul, show -Complex.I / 2 * Complex.I = (1 / 2 : ℂ) by
      rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]]
    module
  rw [h]
  exact add_mem (W.smul_mem _ h1) (W.smul_mem _ h2)

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_add_conjTranspose (X : Matrix n n ℂ) : (X + Xᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_I_smul_sub_conjTranspose (X : Matrix n n ℂ) :
    (Complex.I • (X - Xᴴ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- **The complexified Lie algebra of `U(N)`** consists of all matrices. -/
theorem mem_lieAlgebra_unitary (X : Matrix n n ℂ) : X ∈ lieAlgebra (unitaryHom n) := by
  have h : ∀ T : Matrix n n ℂ, T.IsHermitian → T ∈ (lieAlgebra (unitaryHom n)).toSubmodule :=
    fun T hT ↦ (exists_isOneParameter_unitary hT).choose_spec.mem_lieAlgebra
  exact mem_of_hermitian_parts (h _ (isHermitian_add_conjTranspose X))
    (h _ (isHermitian_I_smul_sub_conjTranspose X))

/-! ### `SU(N)` -/

/-- **Every traceless Hermitian matrix generates a one-parameter group in `SU(N)`.** -/
theorem exists_isOneParameter_specialUnitary {T : Matrix n n ℂ} (hT : T.IsHermitian)
    (h0 : T.trace = 0) : ∃ γ, IsOneParameter (specialUnitaryHom n) T γ := by
  obtain ⟨V, θ, hV, hV', rfl⟩ := hT.exists_eq_ofEigen
  rw [trace_ofEigen hV] at h0
  exact ⟨fun t ↦ ⟨_, mem_specialUnitaryGroup_iff.2 ⟨exp_ofEigen_mem_unitaryGroup hV' hV θ t, by
    rw [det_exp_ofEigen hV', h0]; simp⟩⟩, Subtype.ext (by simp), fun t ↦ rfl⟩

/-- **Every element of `SU(N)` is `exp(iT)` with `T` Hermitian and traceless.** The eigenphases of
an element add up to a multiple of `2π`, which is subtracted from one of them. -/
theorem isExponential_specialUnitary : IsExponential (specialUnitaryHom n) := by
  intro g
  obtain ⟨hgU, hgdet⟩ := mem_specialUnitaryGroup_iff.1 g.property
  obtain ⟨V, θ, hV, hV', hg⟩ := exists_eq_conj_diagonal_exp hgU
  obtain ⟨θ', h0, hθ'⟩ : ∃ θ' : n → ℝ, ∑ i, (θ' i : ℂ) = 0 ∧
      ∀ i, Complex.exp (θ' i * Complex.I) = Complex.exp (θ i * Complex.I) := by
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · exact ⟨θ, by simp, fun i ↦ rfl⟩
    · rw [hg, det_conj_diagonal hV', ← Complex.exp_sum, Complex.exp_eq_one_iff] at hgdet
      obtain ⟨k, hk⟩ := hgdet
      rw [← Finset.sum_mul] at hk
      have hk' : ∑ i, (θ i : ℂ) = k * (2 * Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hk]
        ring
      refine ⟨fun i ↦ θ i - if i = i₀ then k * (2 * Real.pi) else 0, ?_, fun i ↦ ?_⟩
      · push_cast
        rw [Finset.sum_sub_distrib, hk']
        rw [← Complex.ofReal_sum, Finset.sum_ite_eq' Finset.univ i₀]
        simp
      · by_cases hi : i = i₀
        · rw [Complex.exp_eq_exp_iff_exists_int]
          refine ⟨-k, ?_⟩
          simp only [hi, ↓reduceIte]
          push_cast
          ring
        · simp [hi]
  refine ⟨ofEigen V θ', fun t ↦ ⟨_, mem_specialUnitaryGroup_iff.2
    ⟨exp_ofEigen_mem_unitaryGroup hV' hV θ' t, by rw [det_exp_ofEigen hV', h0]; simp⟩⟩,
    isHermitian_ofEigen V θ', ⟨Subtype.ext (by simp), fun t ↦ rfl⟩, Subtype.ext ?_⟩
  change exp _ = g.val
  rw [exp_ofEigen hV', hg]
  simp [hθ']

/-- The derivative at the identity of a relation between the matrix entries: a derivation `δ` of the
representative functions gives the algebra homomorphism `f ↦ f(1) + ε (δf)(1)` into the dual
numbers. -/
def tangentHom {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (δ : Derivation ℂ (Space D) (Space D)) : Space D →ₐ[ℂ] DualNumber ℂ :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ).toLinearMap ∘ₗ (eval (D := D) 1).toLinearMap +
      (TrivSqZeroExt.inrHom ℂ ℂ).restrictScalars ℂ ∘ₗ (eval (D := D) 1).toLinearMap ∘ₗ
        (δ : Space D →ₗ[ℂ] Space D))
    (by ext <;> simp) fun f f' ↦ by
      ext
      · simp
      · simp [mul_comm]

/-- The electric field of the determinant at the identity. -/
private theorem leftGen_det_one {G : Type*} [Group G] {D : G →* Matrix n n ℂ} (X : lieAlgebra D) :
    (leftGen D X (Matrix.of (coeff D)).det).val 1 = -X.val.trace := by
  have h2 : (tangentHom (leftDer D X)).mapMatrix (Matrix.of (coeff D)) =
      1 + (DualNumber.eps : DualNumber ℂ) • (-X.val).map TrivSqZeroExt.inl := by
    ext a b
    · simp [tangentHom, Matrix.one_apply, apply_ite]
    · simp [tangentHom, (isLeftGen_leftDer X).coeff, Matrix.one_apply, apply_ite]
  have h1 := (tangentHom (leftDer D X)).map_det (Matrix.of (coeff D))
  rw [h2, det_one_add_smul] at h1
  have h3 := congrArg TrivSqZeroExt.snd h1
  simpa [pow_two, Matrix.trace, TrivSqZeroExt.fst_sum, tangentHom, leftGen_apply] using h3

/-- **The determinant is an eigenfunction of the electric fields**: `E_X det = -tr(X) det`. -/
theorem leftGen_det {G : Type*} [Group G] {D : G →* Matrix n n ℂ} (X : lieAlgebra D) :
    leftGen D X (Matrix.of (coeff D)).det = -X.val.trace • (Matrix.of (coeff D)).det := by
  have hdet : ∀ g, ((Matrix.of (coeff D)).det : Space D).val g = (D g).det := fun g ↦
    (eval (D := D) g).map_det (Matrix.of (coeff D))
  refine ext fun g ↦ ?_
  have h1 : rightHom D g (Matrix.of (coeff D)).det = (D g).det • (Matrix.of (coeff D)).det :=
    ext fun x ↦ by
      rw [rightHom_apply, rightTranslate_apply, hdet, map_mul, det_mul, mul_comm, ← hdet x]
      rfl
  have h2 := congrArg (fun f : Space D ↦ f.val 1)
    (LinearMap.congr_fun (commute_leftGen_rightHom X g).eq (Matrix.of (coeff D)).det)
  simp only [mul_apply_eq_comp, h1, map_smul] at h2
  rw [rightHom_apply, rightTranslate_apply, one_mul] at h2
  rw [← h2]
  refine (congrArg ((D g).det * ·) (leftGen_det_one X)).trans ?_
  rw [mul_comm, ← hdet g]
  rfl

/-- `E² det = (Σ_a (tr T_a)²) det`. -/
theorem casimir_det {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {ι : Type*} [Fintype ι]
    (T : ι → lieAlgebra D) :
    casimir T (Matrix.of (coeff D)).det =
      (∑ a, (T a).val.trace ^ 2) • (Matrix.of (coeff D)).det := by
  rw [casimir_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [leftGen_det, map_smul, leftGen_det, smul_smul]
  congr 1
  ring

/-- The Lie algebra of a group of matrices of determinant one consists of traceless matrices. -/
theorem trace_eq_zero_of_mem_lieAlgebra {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (hD : ∀ g, (D g).det = 1) {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra D) : X.trace = 0 := by
  have hdet : (Matrix.of (coeff D)).det = 1 := ext fun g ↦
    ((eval (D := D) g).map_det (Matrix.of (coeff D))).trans (hD g)
  have h := leftGen_det_one ⟨X, hX⟩
  rw [hdet, leftGen_one] at h
  simpa using h.symm

/-- **The complexified Lie algebra of `SU(N)`** consists of the traceless matrices, `sl_N(ℂ)`. -/
theorem mem_lieAlgebra_specialUnitary (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (specialUnitaryHom n) ↔ X.trace = 0 := by
  refine ⟨trace_eq_zero_of_mem_lieAlgebra fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2,
    fun hX ↦ ?_⟩
  have h : ∀ T : Matrix n n ℂ, T.IsHermitian → T.trace = 0 →
      T ∈ (lieAlgebra (specialUnitaryHom n)).toSubmodule :=
    fun T hT h0 ↦ (exists_isOneParameter_specialUnitary hT h0).choose_spec.mem_lieAlgebra
  exact mem_of_hermitian_parts
    (h _ (isHermitian_add_conjTranspose X) (by simp [hX, trace_conjTranspose]))
    (h _ (isHermitian_I_smul_sub_conjTranspose X) (by simp [hX, trace_conjTranspose]))

/-! ### Hermitian generators -/

omit [DecidableEq n] in
/-- A real space of Hermitian matrices has a basis with `tr(T_a T_b) = δ_{ab}/2`: the form
`tr(XY)` is real and positive definite on Hermitian matrices. -/
theorem exists_normalized_generators (W : Submodule ℝ (Matrix n n ℂ))
    (hW : ∀ X ∈ W, X.IsHermitian) :
    ∃ (m : ℕ) (T : Fin m → Matrix n n ℂ), (∀ a, T a ∈ W) ∧
      (∀ a b, (T a * T b).trace = if a = b then 1 / 2 else 0) ∧
        W ≤ Submodule.span ℝ (Set.range T) := by
  let B : LinearMap.BilinForm ℝ W := LinearMap.mk₂ ℝ (fun X Y ↦ (X.val * Y.val).trace.re)
    (fun X X' Y ↦ by simp [Matrix.add_mul]) (fun r X Y ↦ by simp)
    (fun X Y Y' ↦ by simp [Matrix.mul_add]) fun r X Y ↦ by simp
  have hBtr : ∀ X Y : W, (X.val * Y.val).trace = (B X Y : ℂ) := fun X Y ↦ by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, (hW _ X.property).eq,
      (hW _ Y.property).eq, trace_mul_comm]
  have hBsymm : LinearMap.IsSymm B := ⟨fun X Y ↦ by
    change (X.val * Y.val).trace.re = (Y.val * X.val).trace.re
    rw [trace_mul_comm]⟩
  have hBpos : ∀ X : W, X ≠ 0 → 0 < B X X := fun X hX ↦ by
    open scoped ComplexOrder in
    have h1 : 0 ≤ (X.valᴴ * X.val).trace := (posSemidef_conjTranspose_mul_self X.val).trace_nonneg
    have h2 : (X.valᴴ * X.val).trace ≠ 0 := fun h ↦
      hX (Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 h))
    rw [(hW _ X.property).eq, hBtr] at h1 h2
    exact lt_of_le_of_ne (by exact_mod_cast h1) fun h ↦ h2 (by rw [← h]; simp)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBsymm
  set c : Fin (Module.finrank ℝ W) → ℝ := fun a ↦ (√(2 * B (v a) (v a)))⁻¹ with hc
  have hpos : ∀ a, 0 < B (v a) (v a) := fun a ↦ hBpos _ (v.ne_zero a)
  have hc0 : ∀ a, c a ≠ 0 := fun a ↦ by
    have := hpos a
    exact inv_ne_zero (Real.sqrt_ne_zero'.2 (by linarith))
  refine ⟨_, fun a ↦ (c a • v a : W).val, fun a ↦ (c a • v a : W).property, fun a b ↦ ?_, ?_⟩
  · rw [hBtr, map_smul, map_smul, LinearMap.smul_apply]
    split_ifs with hab
    · subst hab
      have := hpos a
      have h3 : c a * c a = (2 * B (v a) (v a))⁻¹ := by
        rw [hc, ← mul_inv, Real.mul_self_sqrt (by linarith)]
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, h3, mul_inv, mul_assoc,
        inv_mul_cancel₀ this.ne']
      simp
    · rw [hv hab]
      simp
  · intro X hX
    have h4 := congrArg Subtype.val (v.sum_repr ⟨X, hX⟩)
    change X ∈ _
    rw [← show _ = X from h4, Submodule.coe_sum]
    refine sum_mem fun a _ ↦ ?_
    have h5 : ((v.repr ⟨X, hX⟩ a • v a : W) : Matrix n n ℂ) =
        (v.repr ⟨X, hX⟩ a * (c a)⁻¹) • (c a • v a : W).val := by
      rw [Submodule.coe_smul, Submodule.coe_smul, smul_smul, inv_mul_cancel_right₀ (hc0 a)]
    rw [h5]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Normalized Hermitian generators exist whenever the Lie algebra is the complex span of its
Hermitian elements. -/
theorem exists_isColourBasis_of_conjTranspose_mem {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (hD : ∀ X ∈ lieAlgebra D, Xᴴ ∈ lieAlgebra D) :
    ∃ (m : ℕ) (T : Fin m → lieAlgebra D), (∀ a, (T a).val.IsHermitian) ∧ IsColourBasis T := by
  let W : Submodule ℝ (Matrix n n ℂ) :=
    { carrier := {X | X ∈ lieAlgebra D ∧ X.IsHermitian}
      add_mem' := fun h h' ↦ ⟨add_mem h.1 h'.1, h.2.add h'.2⟩
      zero_mem' := ⟨zero_mem _, isHermitian_zero⟩
      smul_mem' := fun r X h ↦ by
        have he : r • X = (r : ℂ) • X := (Complex.coe_smul r X).symm
        exact ⟨he ▸ (lieAlgebra D).smul_mem (r : ℂ) h.1, h.2.smul (IsSelfAdjoint.all r)⟩ }
  obtain ⟨m, T, hTW, hT, hspan⟩ := exists_normalized_generators W fun X h ↦ h.2
  refine ⟨m, fun a ↦ ⟨T a, (hTW a).1⟩, fun a ↦ (hTW a).2, hT, ?_⟩
  rw [eq_top_iff]
  rintro ⟨X, hX⟩ -
  have h1 : W.carrier ⊆ (Submodule.span ℂ (Set.range T) : Set (Matrix n n ℂ)) := fun Y hY ↦
    Submodule.span_le_restrictScalars ℝ ℂ _ (hspan hY)
  have h2 : X ∈ Submodule.span ℂ (Set.range T) := mem_of_hermitian_parts
    (h1 ⟨add_mem hX (hD X hX), isHermitian_add_conjTranspose X⟩)
    (h1 ⟨(lieAlgebra D).smul_mem _ (sub_mem hX (hD X hX)),
      isHermitian_I_smul_sub_conjTranspose X⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h2
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, Subtype.ext ?_⟩
  simpa using hc

/-- **`U(N)` has normalized Hermitian generators**, `tr(T_a T_b) = δ_{ab}/2`. -/
theorem exists_isColourBasis_unitary : ∃ (m : ℕ) (T : Fin m → lieAlgebra (unitaryHom n)),
    (∀ a, (T a).val.IsHermitian) ∧ IsColourBasis T :=
  exists_isColourBasis_of_conjTranspose_mem fun _ _ ↦ mem_lieAlgebra_unitary _

/-- **`SU(N)` has normalized Hermitian generators**, `tr(T_a T_b) = δ_{ab}/2`, such as half the
Pauli matrices for `N = 2` and half the Gell-Mann matrices for `N = 3`. -/
theorem exists_isColourBasis_specialUnitary :
    ∃ (m : ℕ) (T : Fin m → lieAlgebra (specialUnitaryHom n)),
      (∀ a, (T a).val.IsHermitian) ∧ IsColourBasis T :=
  exists_isColourBasis_of_conjTranspose_mem fun X hX ↦ by
    rw [mem_lieAlgebra_specialUnitary] at hX ⊢
    rw [trace_conjTranspose, hX, star_zero]

/-- **The quadratic Casimir of the defining representation of `U(N)` is `N/2`.** -/
theorem IsColourBasis.sum_mul_self_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (unitaryHom n)} (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = ((Fintype.card n : ℂ) / 2) • (1 : Matrix n n ℂ) :=
  hT.sum_mul_self_of_top mem_lieAlgebra_unitary

/-- **The quadratic Casimir of the defining representation of `SU(N)`** is
`C_F = (N² - 1)/(2N)`: `3/4` for `SU(2)` and `4/3` for `SU(3)`.
Source: arXiv:1503.02312v2, lines 1106–1122. -/
theorem IsColourBasis.sum_mul_self_specialUnitary [Nonempty n] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val =
      (((Fintype.card n : ℂ) ^ 2 - 1) / (2 * Fintype.card n)) • (1 : Matrix n n ℂ) :=
  hT.sum_mul_self_of_trace mem_lieAlgebra_specialUnitary

end RepFunctions

end LGT

end
