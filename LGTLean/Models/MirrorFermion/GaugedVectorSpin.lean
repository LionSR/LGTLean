/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.MirrorPartition
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Mirror fermions in an `SO(6)` vector spin field: nonzero gauge field

In the `1⁴(-1)⁴` model of Y. Kikukawa, arXiv:1710.11101v4, the determinant
`det (u† i Γ⁶ Γ^a E^a u)` depends on the `U(1)` link field through the basis `u` of the chiral
projection. The source states that it is nonnegative at zero gauge coupling only. This file proves
what remains true for an arbitrary matrix `u` with orthonormal columns, hence for every link field
and in every topological sector, or for `u` arbitrary:

* `LGT.MirrorFermion.conj_det_vectorSpin`: the reflection of the first five components of `E`
  conjugates the determinant;
* `LGT.MirrorFermion.exists_gaugedPartition_eq_ofReal`: so the partition function
  `∫ D[E] det (u† i Γ⁶ Γ^a E^a u)` is real;
* `LGT.MirrorFermion.exists_det_vectorSpin_eq_ofReal_of_orthogonal`: the determinant is
  nonnegative if all `E(x)` are orthogonal to two orthonormal vectors;
* `LGT.MirrorFermion.exists_det_vectorSpin_eq_ofReal_of_card_le_four`: so it is nonnegative for
  every `E` and every gauge field on a lattice with at most four sites, such as the `2 × 2` lattice.

For the overlap projection with link variables `±1` it is nonnegative for every `E` and every
lattice size (`LGT.MirrorFermion.exists_det_vectorSpin_eq_ofReal_of_real_links`), because the charge
conjugation of the projection exchanges `U` and `U*`.

On the `3 × 3` lattice the determinant is not real in general for a nonzero gauge field; see
`docs/conjectures/hamiltonian_limit_candidates.md`.
-/

open Matrix ComplexConjugate MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace MirrorFermion

variable {S m : Type*} [Fintype S] [DecidableEq S] [Fintype m] [DecidableEq m]

/-! ### Reflection of the spin field -/

/-- The compression of the flavour matrices `w y` by `u`. -/
def flavourCompression (u : Matrix (S × Fin 2) m ℂ) (w : S × Fin 2 → Matrix Flavour Flavour ℂ) :
    Matrix (Flavour × m) (Flavour × m) ℂ :=
  ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ * blockDiagonal w * ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)

theorem det_smul_flavour {c : ℂ} (hc : c ^ 4 = 1) (A : Matrix (Flavour × m) (Flavour × m) ℂ) :
    (c • A).det = A.det := by
  have h : Fintype.card (Flavour × m) = 4 * Fintype.card m := by simp
  rw [det_smul, h, pow_mul, hc, one_pow, one_mul]

omit [Fintype m] [DecidableEq m] in
theorem flavourCompression_smul (u : Matrix (S × Fin 2) m ℂ)
    (w : S × Fin 2 → Matrix Flavour Flavour ℂ) (c : ℂ) :
    flavourCompression u (fun y ↦ c • w y) = c • flavourCompression u w := by
  have : (fun y ↦ c • w y) = c • w := rfl
  rw [flavourCompression, this, blockDiagonal_smul, Matrix.mul_smul, Matrix.smul_mul,
    flavourCompression]

omit [Fintype m] [DecidableEq m] in
theorem flavourCompression_conjTranspose (u : Matrix (S × Fin 2) m ℂ)
    (w : S × Fin 2 → Matrix Flavour Flavour ℂ) :
    (flavourCompression u w)ᴴ = flavourCompression u fun y ↦ (w y)ᴴ := by
  rw [flavourCompression, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    blockDiagonal_conjTranspose, ← Matrix.mul_assoc, flavourCompression]

theorem det_vectorSpinMatrix (u : Matrix (S × Fin 2) m ℂ) (E : S → Fin 6 → ℝ) :
    (vectorSpinMatrix u E).det = (flavourCompression u fun y ↦
      spinor (E y.1 (Fin.last 5)) fun j ↦ E y.1 j.castSucc).det := by
  have h := flavourCompression_smul u (fun y ↦
    spinor (E y.1 (Fin.last 5)) fun j ↦ E y.1 j.castSucc) Complex.I
  rw [← det_smul_flavour Complex.I_pow_four (flavourCompression u _), ← h]
  rfl

/-- The reflection of the first five components of a vector of `ℝ⁶`. -/
def reflectSpin (e : Fin 6 → ℝ) : Fin 6 → ℝ :=
  Fin.snoc (fun j : Fin 5 ↦ -e j.castSucc) (e (Fin.last 5))

/-- **The reflection of the spin field conjugates the determinant**, for every matrix `u`. -/
theorem conj_det_vectorSpin (u : Matrix (S × Fin 2) m ℂ) (E : S → Fin 6 → ℝ) :
    conj (vectorSpinMatrix u E).det = (vectorSpinMatrix u fun x ↦ reflectSpin (E x)).det := by
  rw [det_vectorSpinMatrix, det_vectorSpinMatrix, starRingEnd_apply, ← det_conjTranspose,
    flavourCompression_conjTranspose]
  congr 2
  funext y
  rw [spinor_conjTranspose]
  simp only [reflectSpin, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

/-! ### A flavour matrix that anticommutes -/

/-- A Hermitian matrix that anticommutes with a Hermitian involution of determinant `1` has a
nonnegative determinant. -/
theorem exists_det_eq_ofReal_of_anticommute {n : Type*} [Fintype n] [DecidableEq n]
    {M G : Matrix n n ℂ} (hM : M.IsHermitian) (hG : G.IsHermitian) (hG2 : G * G = 1)
    (hdet : G.det = 1) (hMG : M * G = -(G * M)) : ∃ r : ℝ, 0 ≤ r ∧ M.det = r := by
  have hreal : ∀ A : Matrix n n ℂ, A.IsHermitian → A.det = (A.det.re : ℂ) := fun A hA ↦ by
    have h : conj A.det = A.det := by
      rw [starRingEnd_apply, ← det_conjTranspose, hA.eq]
    exact (Complex.conj_eq_iff_re.1 h).symm
  -- the interpolation `s M + c G`
  let F : ℝ → ℝ → Matrix n n ℂ := fun s c ↦ (s : ℂ) • M + (c : ℂ) • G
  have hF : ∀ s c, (F s c).IsHermitian := fun s c ↦ by
    simp only [F, IsHermitian, conjTranspose_add, conjTranspose_smul, hM.eq, hG.eq,
      RCLike.star_def, Complex.conj_ofReal]
  have hsq : ∀ s c, F s c * F s c = ((s : ℂ) • M) * ((s : ℂ) • M) + ((c : ℂ) ^ 2) • 1 :=
    fun s c ↦ by
      simp only [F, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hMG, hG2]
      module
  have hne : ∀ s c, c ≠ 0 → (F s c).det ≠ 0 := fun s c hc h0 ↦ by
    have hs : ((s : ℂ) • M).IsHermitian := by
      simp only [IsHermitian, conjTranspose_smul, hM.eq, RCLike.star_def, Complex.conj_ofReal]
    have h1 : (F s c * F s c).PosDef := by
      rw [hsq]
      refine PosDef.posSemidef_add ?_ ?_
      · have := posSemidef_conjTranspose_mul_self ((s : ℂ) • M)
        rwa [hs.eq] at this
      · have hc2 : (0 : ℂ) < (c : ℂ) ^ 2 := by
          have : (0 : ℝ) < c ^ 2 := by positivity
          exact_mod_cast this
        exact PosDef.one.smul hc2
    have h2 := h1.det_pos.ne'
    rw [det_mul, h0, mul_zero] at h2
    exact h2 rfl
  have hcont : Continuous fun p : ℝ × ℝ ↦ (F p.1 p.2).det.re := by
    refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
    simp only [F]
    fun_prop
  have hpos : ∀ s c, 0 < c → 0 < (F s c).det.re := fun s c hc ↦ by
    by_contra! hle
    have hc' : Continuous fun t : ℝ ↦ (F (t * s) (1 - t + t * c)).det.re :=
      hcont.comp (by fun_prop : Continuous fun t : ℝ ↦ ((t * s, 1 - t + t * c) : ℝ × ℝ))
    have h0 : (F (0 * s) (1 - 0 + 0 * c)).det.re = 1 := by simp [F, hdet]
    have h1 : (F (1 * s) (1 - 1 + 1 * c)).det.re ≤ 0 := by simpa using hle
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc'.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h1, by rw [h0]; exact zero_le_one⟩)
    have hct : 0 < 1 - t + t * c := by
      rcases ht.2.lt_or_eq with h | h
      · have := mul_nonneg ht.1 hc.le
        linarith
      · rw [h]
        linarith
    refine hne (t * s) _ hct.ne' ?_
    rw [hreal _ (hF _ _)]
    exact_mod_cast ht0
  refine ⟨M.det.re, ?_, hreal M hM⟩
  have h1 : Filter.Tendsto (fun c : ℝ ↦ (F 1 c).det.re) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (F 1 0).det.re) :=
    ((hcont.comp (by fun_prop : Continuous fun c : ℝ ↦ ((1, c) : ℝ × ℝ))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h2 : F 1 0 = M := by simp [F]
  rw [h2] at h1
  exact ge_of_tendsto h1 (by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (hpos 1 c hc).le)

/-- The matrix `w(E) = E⁶ - i ∑_j E^j g_j` of a vector of `ℝ⁶`. -/
def spinOf (e : Fin 6 → ℝ) : Matrix Flavour Flavour ℂ :=
  spinor (e (Fin.last 5)) fun j ↦ e j.castSucc

theorem spinOf_polar (e f : Fin 6 → ℝ) :
    (spinOf e)ᴴ * spinOf f + (spinOf f)ᴴ * spinOf e = ((2 * ∑ a, e a * f a : ℝ) : ℂ) • 1 := by
  rw [spinOf, spinOf, spinor_conjTranspose, spinor_conjTranspose, spinor_apply, spinor_apply,
    spinor_apply, spinor_apply, Fin.sum_univ_castSucc, Fin.sum_univ_five]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, SpinCover.pauli_zero, SpinCover.pauli_one,
        SpinCover.pauli_two, Matrix.one_apply] <;>
    ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_four] <;> ring

theorem spinOf_unitary {e : Fin 6 → ℝ} (he : ∑ a, e a ^ 2 = 1) : (spinOf e)ᴴ * spinOf e = 1 := by
  have h := spinOf_polar e e
  have h1 : ∑ a, e a * e a = 1 := by simpa [sq] using he
  rw [h1, ← two_smul ℂ, mul_one] at h
  have h2 := congrArg (fun A ↦ (2 : ℂ)⁻¹ • A) h
  simpa [smul_smul] using h2

theorem det_spinOf {e : Fin 6 → ℝ} (he : ∑ a, e a ^ 2 = 1) : (spinOf e).det = 1 := by
  refine det_spinor _ _ ?_
  rw [Fin.sum_univ_castSucc] at he
  linarith

/-- **The determinant is nonnegative if the spin field is orthogonal to two orthonormal vectors**,
for every matrix `u`. -/
theorem exists_det_vectorSpin_eq_ofReal_of_orthogonal (u : Matrix (S × Fin 2) m ℂ)
    {E : S → Fin 6 → ℝ} {n₁ n₂ : Fin 6 → ℝ} (h₁ : ∑ a, n₁ a ^ 2 = 1) (h₂ : ∑ a, n₂ a ^ 2 = 1)
    (h₁₂ : ∑ a, n₁ a * n₂ a = 0) (hE₁ : ∀ x, ∑ a, n₁ a * E x a = 0)
    (hE₂ : ∀ x, ∑ a, n₂ a * E x a = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (vectorSpinMatrix u E).det = r := by
  let A := spinOf n₁
  let B := spinOf n₂
  have hA : Aᴴ * A = 1 := spinOf_unitary h₁
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.1 hA
  have hB : Bᴴ * B = 1 := spinOf_unitary h₂
  have anti : ∀ {e f : Fin 6 → ℝ}, ∑ a, e a * f a = 0 →
      (spinOf e)ᴴ * spinOf f = -((spinOf f)ᴴ * spinOf e) := fun {e f} h ↦ by
    have := spinOf_polar e f
    rw [h, mul_zero, Complex.ofReal_zero, zero_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  let G : Matrix Flavour Flavour ℂ := Complex.I • (Aᴴ * B)
  let h : S × Fin 2 → Matrix Flavour Flavour ℂ := fun y ↦ Complex.I • (Aᴴ * spinOf (E y.1))
  have hherm : ∀ f : Fin 6 → ℝ, ∑ a, n₁ a * f a = 0 →
      (Complex.I • (Aᴴ * spinOf f))ᴴ = Complex.I • (Aᴴ * spinOf f) := fun f hf ↦ by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, anti hf,
      RCLike.star_def, Complex.conj_I, neg_smul, smul_neg]
  -- products of the form `A† X A† Y = - X† Y`
  have hprod : ∀ e f : Fin 6 → ℝ, ∑ a, n₁ a * e a = 0 →
      Aᴴ * spinOf e * (Aᴴ * spinOf f) = -((spinOf e)ᴴ * spinOf f) := fun e f he ↦ by
    rw [anti he, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA', Matrix.one_mul]
  have hII : ∀ X Y : Matrix Flavour Flavour ℂ, (Complex.I • X) * (Complex.I • Y) = -(X * Y) :=
    fun X Y ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hG : Gᴴ = G := hherm n₂ h₁₂
  have hG2 : G * G = 1 := by
    simp only [G]
    rw [hII, hprod _ _ h₁₂, neg_neg, hB]
  have hGh : ∀ y, h y * G = -(G * h y) := fun y ↦ by
    simp only [G, h]
    rw [hII, hII, hprod _ _ (hE₁ y.1), hprod _ _ h₁₂, neg_neg, neg_neg, anti (by
      rw [← hE₂ y.1]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)]
  have hGdet : G.det = 1 := by
    have h4 : Fintype.card Flavour = 4 := by simp
    simp only [G]
    rw [det_smul, h4, Complex.I_pow_four, one_mul, det_mul, det_conjTranspose, det_spinOf h₁,
      det_spinOf h₂, star_one, one_mul]
  -- multiplication by a flavour matrix on the left and on the right
  have hblock : ∀ C : Matrix Flavour Flavour ℂ, C ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ) =
      blockDiagonal fun _ ↦ C := fun C ↦ by
    ext i j
    rw [kroneckerMap_apply, blockDiagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hl : ∀ (C : Matrix Flavour Flavour ℂ) (w : S × Fin 2 → Matrix Flavour Flavour ℂ),
      (C ⊗ₖ (1 : Matrix m m ℂ)) * flavourCompression u w =
        flavourCompression u fun y ↦ C * w y := fun C w ↦ by
    have e1 : (C ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ =
        ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ * (C ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)) := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp
    rw [flavourCompression, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, hblock,
      Matrix.mul_assoc _ (blockDiagonal fun _ ↦ C), ← blockDiagonal_mul, flavourCompression]
  have hr : ∀ (C : Matrix Flavour Flavour ℂ) (w : S × Fin 2 → Matrix Flavour Flavour ℂ),
      flavourCompression u w * (C ⊗ₖ (1 : Matrix m m ℂ)) =
        flavourCompression u fun y ↦ w y * C := fun C w ↦ by
    have e1 : ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u) * (C ⊗ₖ (1 : Matrix m m ℂ)) =
        (C ⊗ₖ (1 : Matrix (S × Fin 2) (S × Fin 2) ℂ)) * ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      simp
    rw [flavourCompression, Matrix.mul_assoc, e1, hblock, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (blockDiagonal fun _ ↦ C), ← blockDiagonal_mul, flavourCompression]
  have hdetK : ∀ C : Matrix Flavour Flavour ℂ, C.det = 1 → (C ⊗ₖ (1 : Matrix m m ℂ)).det = 1 :=
    fun C hC ↦ by rw [det_kronecker, hC, det_one, one_pow, one_pow, one_mul]
  have key : (vectorSpinMatrix u E).det = (flavourCompression u h).det := by
    have e1 : (Aᴴ).det = 1 := by rw [det_conjTranspose, det_spinOf h₁, star_one]
    have e2 := hl Aᴴ fun y ↦ spinOf (E y.1)
    rw [det_vectorSpinMatrix]
    change (flavourCompression u fun y ↦ spinOf (E y.1)).det = _
    rw [← one_mul (flavourCompression u fun y ↦ spinOf (E y.1)).det, ← hdetK _ e1, ← det_mul, e2,
      ← det_smul_flavour Complex.I_pow_four, ← flavourCompression_smul]
  rw [key]
  refine exists_det_eq_ofReal_of_anticommute (G := G ⊗ₖ (1 : Matrix m m ℂ)) ?_ ?_ ?_
    (hdetK _ hGdet) ?_
  · rw [IsHermitian, flavourCompression_conjTranspose]
    exact congrArg _ (funext fun y ↦ hherm _ (hE₁ y.1))
  · rw [IsHermitian, conjTranspose_kronecker, hG, conjTranspose_one]
  · rw [← mul_kronecker_mul, hG2, Matrix.one_mul, one_kronecker_one]
  · rw [hl, hr]
    have : (fun y ↦ h y * G) = fun y ↦ (-1 : ℂ) • (G * h y) := funext fun y ↦ by
      rw [hGh, neg_one_smul]
    rw [this, flavourCompression_smul, neg_one_smul]

/-- **On a lattice with at most four sites the determinant is nonnegative for every spin field and
every gauge field**: the matrix `u` is arbitrary. The `2 × 2` lattice is an example. -/
theorem exists_det_vectorSpin_eq_ofReal_of_card_le_four (hS : Fintype.card S ≤ 4)
    (u : Matrix (S × Fin 2) m ℂ) (E : S → Fin 6 → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (vectorSpinMatrix u E).det = r := by
  let V := EuclideanSpace ℝ (Fin 6)
  let K : Submodule ℝ V := Submodule.span ℝ (Set.range fun x ↦ (WithLp.toLp 2 (E x) : V))
  have hK : Module.finrank ℝ K ≤ 4 := (finrank_range_le_card _).trans hS
  have hK' : 2 ≤ Module.finrank ℝ Kᗮ := by
    have h1 := K.finrank_add_finrank_orthogonal
    have h2 : Module.finrank ℝ V = 6 := by simp [V]
    omega
  let b := stdOrthonormalBasis ℝ Kᗮ
  let i₁ : Fin (Module.finrank ℝ Kᗮ) := ⟨0, by omega⟩
  let i₂ : Fin (Module.finrank ℝ Kᗮ) := ⟨1, by omega⟩
  have hinner : ∀ v w : V, inner ℝ v w = ∑ a, v a * w a := fun v w ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  have hone : ∀ i, ∑ a, (b i).val a ^ 2 = 1 := fun i ↦ by
    have h1 := b.orthonormal.1 i
    have h2 := EuclideanSpace.norm_sq_eq (b i).val
    rw [show ‖(b i).val‖ = 1 from h1] at h2
    simpa using h2.symm
  have horth : ∀ i x, ∑ a, (b i).val a * E x a = 0 := fun i x ↦ by
    have h1 : inner ℝ (WithLp.toLp 2 (E x) : V) (b i).val = 0 :=
      (b i).property _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [hinner] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  refine exists_det_vectorSpin_eq_ofReal_of_orthogonal u (hone i₁) (hone i₂) ?_ (horth i₁)
    (horth i₂)
  rw [← hinner]
  exact b.orthonormal.2 fun h ↦ zero_ne_one (congrArg Fin.val h)

/-! ### The partition function -/

section Partition

variable {N : ℕ} [NeZero N]

/-- The reflection of the first five components, as an isometry of `ℝ⁶`. -/
def reflectIsometry : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun a : Fin 6 ↦
    if a = Fin.last 5 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem reflectIsometry_apply (v : EuclideanSpace ℝ (Fin 6)) (a : Fin 6) :
    reflectIsometry v a = reflectSpin (fun i ↦ v i) a := by
  have key : reflectIsometry v a = (if a = Fin.last 5 then LinearIsometryEquiv.refl ℝ ℝ else
      LinearIsometryEquiv.neg ℝ) (v a) := rfl
  rw [key]
  induction a using Fin.lastCases with
  | last =>
    rw [ite_eq_left rfl, reflectSpin, Fin.snoc_last]
    rfl
  | cast j =>
    rw [ite_eq_right (Fin.castSucc_ne_last j), reflectSpin, Fin.snoc_castSucc]
    rfl

/-- The action of an isometry on the unit sphere. -/
def sphereMap (f : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 :=
  ⟨f v.val, by simp⟩

theorem measurePreserving_sphereMap
    (f : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)) :
    MeasurePreserving (sphereMap f) (volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere := by
  have hc : Continuous (sphereMap f) :=
    (f.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨hc.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hc.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  refine Eq.trans ?_ (MeasurePreserving.measure_preimage_equiv (f := f.toMeasurableEquiv)
    f.measurePreserving _)
  congr 1
  ext v
  simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereMap f w, hw, rfl⟩, (map_smul f r w.val).symm⟩
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hv⟩
    refine ⟨r, hr, _, ⟨sphereMap f.symm w, ?_, rfl⟩, ?_⟩
    · have : sphereMap f (sphereMap f.symm w) = w := Subtype.ext (f.apply_symm_apply _)
      change sphereMap f (sphereMap f.symm w) ∈ s
      rwa [this]
    · apply f.injective
      change f (r • f.symm w.val) = f v
      rw [map_smul, f.apply_symm_apply]
      exact hv

/-- **The partition function of the mirror sector in a gauge field**, for a matrix `u` whose columns
are a basis of the chiral fermions in this field. -/
def gaugedPartition (u : Matrix (Site N × Fin 2) m ℂ) : ℂ :=
  ∫ E : SpinField N, (vectorSpinMatrix u fun x i ↦ (E x).val i).det ∂spinMeasure N

/-- **The partition function of the mirror sector is real in every gauge field.** -/
theorem exists_gaugedPartition_eq_ofReal (u : Matrix (Site N × Fin 2) m ℂ) :
    ∃ r : ℝ, gaugedPartition u = r := by
  have hmp : MeasurePreserving (fun (E : SpinField N) x ↦ sphereMap reflectIsometry (E x))
      (spinMeasure N) (spinMeasure N) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_sphereMap reflectIsometry
  have hinv : ∀ E : SpinField N,
      (vectorSpinMatrix u fun x i ↦ (sphereMap reflectIsometry (E x)).val i).det =
        conj (vectorSpinMatrix u fun x i ↦ (E x).val i).det := fun E ↦ by
    rw [conj_det_vectorSpin]
    congr 2
    funext x i
    exact reflectIsometry_apply _ _
  have hemb : MeasurableEmbedding
      (fun (E : SpinField N) x ↦ sphereMap reflectIsometry (E x)) := by
    have hc : ∀ f, Continuous (sphereMap f) := fun f ↦
      (f.continuous.comp continuous_subtypeVal).subtype_mk _
    let e : SpinField N ≃ₜ SpinField N :=
      { toFun := fun E x ↦ sphereMap reflectIsometry (E x)
        invFun := fun E x ↦ sphereMap reflectIsometry.symm (E x)
        left_inv := fun E ↦ funext fun x ↦
          Subtype.ext (reflectIsometry.symm_apply_apply _)
        right_inv := fun E ↦ funext fun x ↦
          Subtype.ext (reflectIsometry.apply_symm_apply _)
        continuous_toFun := continuous_pi fun x ↦ (hc _).comp (continuous_apply x)
        continuous_invFun := continuous_pi fun x ↦ (hc _).comp (continuous_apply x) }
    exact e.measurableEmbedding
  have h1 := hmp.integral_comp hemb
    fun E : SpinField N ↦ (vectorSpinMatrix u fun x i ↦ (E x).val i).det
  have h2 : conj (gaugedPartition u) = gaugedPartition u := by
    rw [gaugedPartition, ← integral_conj]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun E ↦ (hinv E).symm)).trans h1
  exact ⟨_, (Complex.conj_eq_iff_re.1 h2).symm⟩

/-- On the `2 × 2` lattice the determinant is nonnegative for every spin field and gauge field. -/
theorem exists_det_vectorSpin_two_eq_ofReal (u : Matrix (Site 2 × Fin 2) m ℂ)
    (E : Site 2 → Fin 6 → ℝ) : ∃ r : ℝ, 0 ≤ r ∧ (vectorSpinMatrix u E).det = r :=
  exists_det_vectorSpin_eq_ofReal_of_card_le_four (by simp [ZMod.card]) u E

/-! ### The overlap projection and real links -/

/-- The covariant shift `(S_μ ψ)(x) = U(x, μ) ψ(x + μ)`. -/
def linkShift (U : Site N → Fin 2 → ℂ) (μ : Fin 2) : Matrix (Site N) (Site N) ℂ :=
  of fun x y ↦ if y = x + ![(1, 0), (0, 1)] μ then U x μ else 0

/-- `γ_μ` with `γ₀ = σ₁`, `γ₁ = σ₂`. -/
def diracGamma : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![SpinCover.pauli 0, SpinCover.pauli 1]

/-- **The Hermitian Wilson–Dirac operator** `H_w = γ₃ (D_w - m₀)` in the link field `U`, where
`D_w = ∑_μ (γ_μ (S_μ - S_μ†)/2 + 1 - (S_μ + S_μ†)/2)`. -/
def wilsonKernel (U : Site N → Fin 2 → ℂ) (m₀ : ℝ) :
    Matrix (Site N × Fin 2) (Site N × Fin 2) ℂ :=
  ∑ μ, (((1 / 2 : ℂ) • (linkShift U μ - (linkShift U μ)ᴴ)) ⊗ₖ (SpinCover.pauli 2 * diracGamma μ) +
      (1 - (1 / 2 : ℂ) • (linkShift U μ + (linkShift U μ)ᴴ)) ⊗ₖ (SpinCover.pauli 2)) -
    (m₀ : ℂ) • ((1 : Matrix (Site N) (Site N) ℂ) ⊗ₖ (SpinCover.pauli 2))

omit [NeZero N] in
theorem wilsonKernel_isHermitian (U : Site N → Fin 2 → ℂ) (m₀ : ℝ) :
    (wilsonKernel U m₀).IsHermitian := by
  have h3 : (SpinCover.pauli 2)ᴴ = SpinCover.pauli 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_two]
  have hg : ∀ μ, (SpinCover.pauli 2 * diracGamma μ)ᴴ = -(SpinCover.pauli 2 * diracGamma μ) :=
      fun μ ↦ by
    ext a b
    fin_cases μ <;> fin_cases a <;> fin_cases b <;>
      simp [SpinCover.pauli_zero, SpinCover.pauli_one, SpinCover.pauli_two, diracGamma]
  rw [IsHermitian, wilsonKernel, conjTranspose_sub, conjTranspose_sum, conjTranspose_smul,
    conjTranspose_kronecker, h3, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  refine congrArg (· - (m₀ : ℂ) • ((1 : Matrix (Site N) (Site N) ℂ) ⊗ₖ SpinCover.pauli 2)) ?_
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, hg, h3]
  refine congrArg₂ (· + ·) ?_ ?_
  · ext i j
    simp [kroneckerMap_apply, -SpinCover.pauli_two]
    ring
  · ext i j
    simp [kroneckerMap_apply, add_comm]

/-- The charge conjugation `A ↦ σ₁ conj A σ₁`, a real star homomorphism. -/
def chargeConj (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (S × Fin 2) (S × Fin 2) ℂ →⋆ₐ[ℝ] Matrix (S × Fin 2) (S × Fin 2) ℂ where
  toFun A := spinFlip S * A.map conj * spinFlip S
  map_one' := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, spinFlip_mul_self]
  map_mul' A B := by
    rw [Matrix.map_mul]
    calc _ = spinFlip S * A.map conj * (spinFlip S * spinFlip S) * B.map conj * spinFlip S := by
          rw [spinFlip_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    have h1 : (algebraMap ℝ (Matrix (S × Fin 2) (S × Fin 2) ℂ) r).map conj = (r : ℂ) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, spinFlip_mul_self]
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
  map_star' A := by
    have h1 : (spinFlip S)ᴴ = spinFlip S := by
      have h2 : (SpinCover.pauli 0)ᴴ = SpinCover.pauli 0 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero]
      rw [spinFlip, conjTranspose_kronecker, conjTranspose_one, h2]
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, h1,
      Matrix.mul_assoc]
    rfl

/-- The charge conjugation maps the Wilson–Dirac operator in the field `U` to minus the one in the
field `U*`. -/
theorem chargeConj_wilsonKernel (U : Site N → Fin 2 → ℂ) (m₀ : ℝ) :
    chargeConj (Site N) (wilsonKernel U m₀) = -wilsonKernel (fun x μ ↦ conj (U x μ)) m₀ := by
  have hk : ∀ (A : Matrix (Site N) (Site N) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      chargeConj (Site N) (A ⊗ₖ B) = A.map conj ⊗ₖ
          (SpinCover.pauli 0 * B.map conj * SpinCover.pauli 0) := fun A B ↦ by
    have h1 : (A ⊗ₖ B).map conj = A.map conj ⊗ₖ B.map conj := by
      ext i j
      simp [kroneckerMap_apply]
    change spinFlip (Site N) * (A ⊗ₖ B).map conj * spinFlip (Site N) = _
    rw [h1, spinFlip, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hn : ∀ (A : Matrix (Site N) (Site N) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B ↦ by
    ext i j
    simp [kroneckerMap_apply]
  have c1 : (SpinCover.pauli 0).map conj = SpinCover.pauli 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero]
  have c2 : (SpinCover.pauli 1).map conj = -SpinCover.pauli 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_one]
  have c3 : (SpinCover.pauli 2).map conj = SpinCover.pauli 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_two]
  have h3 : SpinCover.pauli 0 * (SpinCover.pauli 2).map conj * SpinCover.pauli 0
      = -SpinCover.pauli 2 := by
    rw [c3]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero, SpinCover.pauli_two]
  have hg : ∀ μ, SpinCover.pauli 0 * (SpinCover.pauli 2 * diracGamma μ).map conj * SpinCover.pauli 0
      = -(SpinCover.pauli 2 * diracGamma μ) :=
    fun μ ↦ by
      rw [Matrix.map_mul, c3]
      fin_cases μ
      · change SpinCover.pauli 0 * (SpinCover.pauli 2 * (SpinCover.pauli 0).map conj) *
          SpinCover.pauli 0 = -(SpinCover.pauli 2 * SpinCover.pauli 0)
        rw [c1]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero, SpinCover.pauli_two]
      · change SpinCover.pauli 0 * (SpinCover.pauli 2 * (SpinCover.pauli 1).map conj) *
          SpinCover.pauli 0 = -(SpinCover.pauli 2 * SpinCover.pauli 1)
        rw [c2]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero, SpinCover.pauli_one,
            SpinCover.pauli_two]
  have hS : ∀ μ, (linkShift U μ).map conj = linkShift (fun x μ ↦ conj (U x μ)) μ := fun μ ↦ by
    ext x y
    simp only [linkShift, Matrix.map_apply, of_apply]
    split_ifs <;> simp
  have hS' : ∀ μ, ((linkShift U μ)ᴴ).map conj = (linkShift (fun x μ ↦ conj (U x μ)) μ)ᴴ :=
    fun μ ↦ by
      rw [← hS]
      rfl
  have h2 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  have hone : (1 : Matrix (Site N) (Site N) ℂ).map conj = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have e1 : ∀ μ, ((1 / 2 : ℂ) • (linkShift U μ - (linkShift U μ)ᴴ)).map conj =
      (1 / 2 : ℂ) • (linkShift (fun x μ ↦ conj (U x μ)) μ -
        (linkShift (fun x μ ↦ conj (U x μ)) μ)ᴴ) := fun μ ↦ by
    rw [← hS', ← hS]
    ext x y
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub,
      h2]
  have e2 : ∀ μ, (1 - (1 / 2 : ℂ) • (linkShift U μ + (linkShift U μ)ᴴ)).map conj =
      1 - (1 / 2 : ℂ) • (linkShift (fun x μ ↦ conj (U x μ)) μ +
        (linkShift (fun x μ ↦ conj (U x μ)) μ)ᴴ) := fun μ ↦ by
    rw [← hS', ← hS, Matrix.map_sub _ (map_sub _), hone]
    congr 1
    ext x y
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      h2]
  have e3 : ((m₀ : ℂ) • (1 : Matrix (Site N) (Site N) ℂ)).map conj = (m₀ : ℂ) • 1 := by
    ext x y
    by_cases h : x = y <;> simp [h]
  rw [wilsonKernel, wilsonKernel, ← smul_kronecker, map_sub, map_sum]
  simp only [map_add, hk, h3, hg, hn, e1, e2, e3]
  simp only [← neg_add, Finset.sum_neg_distrib]
  abel

/-- **The chiral projection**: the spectral projection of `H_w` on the negative eigenvalues. -/
def overlapProjection (U : Site N → Fin 2 → ℂ) (m₀ : ℝ) :
    Matrix (Site N × Fin 2) (Site N × Fin 2) ℂ :=
  cfc (fun x : ℝ ↦ if x < 0 then 1 else 0) (wilsonKernel U m₀)

/-- **The charge conjugation of the chiral projection**, `σ₁ conj P[U] σ₁ = 1 - P[U*]`, for a link
field in which `H_w` has no zero mode. -/
theorem chargeConj_overlapProjection {U : Site N → Fin 2 → ℂ} {m₀ : ℝ}
    (hU : IsUnit (wilsonKernel (fun x μ ↦ conj (U x μ)) m₀)) :
    chargeConj (Site N) (overlapProjection U m₀) =
      1 - overlapProjection (fun x μ ↦ conj (U x μ)) m₀ := by
  have hc : ∀ (f : ℝ → ℝ) (A : Matrix (Site N × Fin 2) (Site N × Fin 2) ℂ),
      ContinuousOn f (spectrum ℝ A) := fun f A ↦
    (Matrix.finite_real_spectrum (A := A)).continuousOn f
  have hH := wilsonKernel_isHermitian U m₀
  have hH' := wilsonKernel_isHermitian (fun x μ ↦ conj (U x μ)) m₀
  have hφ : Continuous (chargeConj (Site N)) := by
    have : Continuous fun A : Matrix (Site N × Fin 2) (Site N × Fin 2) ℂ ↦
        spinFlip (Site N) * A.map conj * spinFlip (Site N) :=
      (continuous_const.matrix_mul (continuous_id.matrix_map Complex.continuous_conj)).matrix_mul
        continuous_const
    exact this
  have h1 := StarAlgHom.map_cfc (chargeConj (Site N)) (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0)
    (wilsonKernel U m₀) (hc _ _) hφ hH.isSelfAdjoint (hH.isSelfAdjoint.map _)
  rw [overlapProjection, overlapProjection, h1, chargeConj_wilsonKernel, ← cfc_comp_neg _ _
    ((Matrix.finite_real_spectrum.image _).continuousOn _) hH'.isSelfAdjoint,
    ← cfc_one ℝ (wilsonKernel (fun x μ ↦ conj (U x μ)) m₀) hH'.isSelfAdjoint,
    ← cfc_sub _ _ _ (hc _ _) (hc _ _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : x ≠ 0 := fun h ↦ spectrum.zero_notMem ℝ hU (h ▸ hx)
  rcases hx0.lt_or_gt with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

/-- **For link variables `±1` the determinant is nonnegative** for every spin field and every
lattice size, if `H_w` has no zero mode. -/
theorem exists_det_vectorSpin_eq_ofReal_of_real_links {U : Site N → Fin 2 → ℂ} {m₀ : ℝ}
    (hreal : ∀ x μ, conj (U x μ) = U x μ) (hU : IsUnit (wilsonKernel U m₀))
    {u : Matrix (Site N × Fin 2) m ℂ} (hu : uᴴ * u = 1) (hP : u * uᴴ = overlapProjection U m₀)
    {E : Site N → Fin 6 → ℝ} (hE : ∀ x, ∑ a, E x a ^ 2 = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ (vectorSpinMatrix u E).det = r := by
  have hUU : (fun x μ ↦ conj (U x μ)) = U := funext fun x ↦ funext fun μ ↦ hreal x μ
  refine exists_det_vectorSpin_eq_ofReal hu ?_ hE
  have h1 := chargeConj_overlapProjection (U := U) (m₀ := m₀) (by rwa [hUU])
  rw [hUU, ← hP] at h1
  have h2 := congrArg (· * spinFlip (Site N)) h1
  change spinFlip (Site N) * (u * uᴴ).map conj * spinFlip (Site N) * spinFlip (Site N) = _ at h2
  rwa [Matrix.mul_assoc _ (spinFlip (Site N)), spinFlip_mul_self, Matrix.mul_one] at h2

end Partition

end MirrorFermion

end LGT

end
