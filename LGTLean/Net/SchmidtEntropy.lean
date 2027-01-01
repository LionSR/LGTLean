/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntanglementEntropy
import Mathlib.Analysis.InnerProductSpace.l2Space
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# The entanglement entropy of a Schmidt decomposition

`LGT.SiteEntropy.entanglementEntropy` is defined as a supremum over finite sections in given bases.
Here it is computed. Let `u_i` and `v_i` be orthonormal families of `ℓ²(X)` and `ℓ²(Y)`, let
`p_i ≥ 0` have the sum one, and let `M x y = ∑_i √p_i u_i(x) v_i(y)`. Then

`entanglementEntropy M = ∑_i η(p_i)`, `η t = -t log t`

(`LGT.SiteEntropy.entanglementEntropy_eq_tsum`), as numbers in `[0, ∞]`. The `p_i` are the nonzero
eigenvalues of the reduced density operator `ρ`, so this is `-tr ρ log ρ`. In particular the entropy
does not depend on the bases. That every unit vector has a Schmidt decomposition is not used here;
it is proved in `LGTLean/Net/DensityOperator.lean` (`LGT.exists_isEigenfamily`).

*Proof.* The function `G(N) = S(N Nᴴ) - η(tr N Nᴴ)` does not increase when `N` is multiplied by a
contraction (`LGT.SiteEntropy.weightedEntropy_mul_le`). A finite section of a partial sum over a
finite set `F` of indices is the diagonal matrix `(√p_i)_{i ∈ F}` between two contractions, and in
the other direction this diagonal matrix is the limit of finite sections between two contractions.

The statements mention no gauge theory and belong in QICLean.

## Main results

* `LGT.SiteEntropy.weightedEntropy_mul_le`, `LGT.SiteEntropy.weightedEntropy_mul_left_le` —
  contractions do not increase the weighted entropy.
* `LGT.SiteEntropy.continuous_weightedEntropy` — the weighted entropy is continuous.
* `LGT.SiteEntropy.entanglementEntropy_eq_tsum` — **the entropy of a Schmidt decomposition**.
-/

open Matrix Filter
open scoped ENNReal Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

open private entropy_sub_negMulLog_trace_nonneg from QICLean.Entropy.Typical.PureState

noncomputable section

namespace LGT

namespace SiteEntropy

section Finite

variable {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- **A contraction on the right does not increase the weighted entropy.** -/
theorem weightedEntropy_mul_le (M : Matrix m n ℂ) {B : Matrix n n' ℂ} (hB : ‖B‖ ≤ 1) :
    weightedEntropy (M * B) ≤ weightedEntropy M := by
  have h1 : (1 - B * Bᴴ).PosSemidef := by
    refine Matrix.le_iff.1 ((CStarAlgebra.norm_le_one_iff_of_nonneg (B * Bᴴ)
      (nonneg_iff_posSemidef.2 (posSemidef_self_mul_conjTranspose B))).1 ?_)
    have := l2_opNorm_conjTranspose_mul_self Bᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at this
    rw [this]
    nlinarith [norm_nonneg B]
  let A : Bool → Matrix m m ℂ := fun i ↦ if i then (M * B) * (M * B)ᴴ else M * (1 - B * Bᴴ) * Mᴴ
  have hA : ∀ i, (A i).PosSemidef := fun i ↦ by
    cases i
    · exact h1.mul_mul_conjTranspose_same M
    · exact posSemidef_self_mul_conjTranspose _
  have hsum : ∑ i, A i = M * Mᴴ := by
    rw [Fintype.sum_bool]
    change (M * B) * (M * B)ᴴ + M * (1 - B * Bᴴ) * Mᴴ = _
    rw [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  have key := Entropy.sum_vonNeumannEntropy_sub_negMulLog_le A hA
  rw [Fintype.sum_bool, vonNeumannEntropy_congr hsum _
    (isHermitian_mul_conjTranspose_self M), congrArg (fun X : Matrix m m ℂ ↦ X.trace.re) hsum]
    at key
  have h0 := entropy_sub_negMulLog_trace_nonneg (hA false)
  unfold weightedEntropy
  change vonNeumannEntropy (A true) _ - Real.negMulLog (A true).trace.re ≤ _
  linarith

/-- **A contraction on the left does not increase the weighted entropy.** -/
theorem weightedEntropy_mul_left_le (M : Matrix m n ℂ) {A : Matrix m' m ℂ} (hA : ‖A‖ ≤ 1) :
    weightedEntropy (A * M) ≤ weightedEntropy M := by
  rw [← weightedEntropy_conjTranspose (A * M), conjTranspose_mul, ← weightedEntropy_conjTranspose M]
  exact weightedEntropy_mul_le _ (by rwa [l2_opNorm_conjTranspose])

omit [DecidableEq n] in
/-- The weighted entropy is continuous. -/
theorem continuous_weightedEntropy :
    Continuous (weightedEntropy : Matrix m n ℂ → ℝ) := by
  have hc : Continuous fun M : Matrix m n ℂ ↦ M * Mᴴ :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  have htr : Continuous fun M : Matrix m n ℂ ↦ (M * Mᴴ).trace.re :=
    Complex.continuous_re.comp hc.matrix_trace
  refine continuous_iff_continuousAt.2 fun M₀ ↦ ?_
  set R := (M₀ * M₀ᴴ).trace.re + 1
  set T : Set (Matrix m n ℂ) := {M | (M * Mᴴ).trace.re < R}
  have hT : T ∈ 𝓝 M₀ := (isOpen_lt htr continuous_const).mem_nhds
    (show (M₀ * M₀ᴴ).trace.re < R from lt_add_one _)
  unfold weightedEntropy
  simp_rw [vonNeumannEntropy_eq_re_trace_cfc]
  refine ContinuousAt.sub ?_ (Real.continuous_negMulLog.comp htr).continuousAt
  have hcfc : ContinuousOn (fun M : Matrix m n ℂ ↦ cfc Real.negMulLog (M * Mᴴ)) T :=
    ContinuousOn.cfc' (isCompact_Icc (a := (0 : ℝ)) (b := R)) Real.negMulLog hc.continuousOn
      (fun M hM ↦ by
        have hpos := posSemidef_self_mul_conjTranspose M
        rw [hpos.isHermitian.spectrum_real_eq_range_eigenvalues]
        rintro _ ⟨i, rfl⟩
        refine ⟨hpos.eigenvalues_nonneg i, ?_⟩
        have h1 := congrArg Complex.re hpos.isHermitian.trace_eq_sum_eigenvalues
        simp only [Complex.re_sum, Complex.coe_algebraMap, Complex.ofReal_re] at h1
        exact ((Finset.single_le_sum (fun j _ ↦ hpos.eigenvalues_nonneg j)
          (Finset.mem_univ i)).trans h1.symm.le).trans (le_of_lt hM))
      (fun M _ ↦ (isHermitian_mul_conjTranspose_self M).isSelfAdjoint)
      Real.continuous_negMulLog.continuousOn
  exact Complex.continuous_re.continuousAt.comp
    ((continuous_id.matrix_trace.comp_continuousOn hcfc).continuousAt hT)

/-- The weighted entropy of a diagonal matrix with the entries `√p_i`. -/
theorem weightedEntropy_diagonal {p : m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    weightedEntropy (diagonal fun i ↦ ((√(p i) : ℝ) : ℂ)) =
      ∑ i, Real.negMulLog (p i) - Real.negMulLog (∑ i, p i) := by
  have h1 : (diagonal fun i ↦ ((√(p i) : ℝ) : ℂ)) * (diagonal fun i ↦ ((√(p i) : ℝ) : ℂ))ᴴ =
      diagonal fun i ↦ (p i : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  have h2 : (diagonal fun i ↦ (p i : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)
  rw [weightedEntropy, vonNeumannEntropy_congr h1 _ h2, vonNeumannEntropy_diagonal, h1,
    trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]

end Finite

/-! ### Orthonormal families and finite sections -/

section Orthonormal

variable {X ι : Type*} [DecidableEq ι] {u : ι → lp (fun _ : X ↦ ℂ) 2} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- Finitely many rows and columns of the matrix of an orthonormal family. -/
def familyMatrix (u : ι → lp (fun _ : X ↦ ℂ) 2) (f : m → X) (F : Finset ι) : Matrix m F ℂ :=
  .of fun a i ↦ u i (f a)

omit [DecidableEq m] [DecidableEq ι] in
theorem sum_norm_sq_familyMatrix_mulVec_le (hu : Orthonormal ℂ u) {f : m → X}
    (hf : Function.Injective f) (F : Finset ι) (x : F → ℂ) :
    ∑ a, ‖(familyMatrix u f F *ᵥ x) a‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  classical
  set w : lp (fun _ : X ↦ ℂ) 2 := ∑ i : F, x i • u i with hw
  have h1 : ∀ a, (familyMatrix u f F *ᵥ x) a = w (f a) := fun a ↦ by
    rw [hw, lp.coeFn_sum, Finset.sum_apply]
    simp [familyMatrix, mulVec, dotProduct, mul_comm]
  have h2 : ‖w‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    have h3 := (hu.comp _ (Subtype.val_injective (p := (· ∈ F)))).inner_sum x x Finset.univ
    have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
    rw [hw] at h4 ⊢
    simp only [Function.comp_apply] at h3
    rw [h3] at h4
    have h5 : ∀ i, (starRingEnd ℂ) (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp only [h5] at h4
    exact Complex.ofReal_injective (by simpa using h4.symm)
  rw [← h2]
  simp only [h1]
  have h3 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) w (Finset.univ.image f)
  rw [Finset.sum_image fun _ _ _ _ h ↦ hf h] at h3
  simpa using h3

theorem norm_le_one_of_mulVec {k l : Type*} [Fintype k] [Fintype l] [DecidableEq l]
    {A : Matrix k l ℂ} (h : ∀ x : l → ℂ, ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (h (WithLp.ofLp x))

omit [DecidableEq m] in
theorem norm_familyMatrix_le (hu : Orthonormal ℂ u) {f : m → X} (hf : Function.Injective f)
    (F : Finset ι) : ‖familyMatrix u f F‖ ≤ 1 := by
  classical
  exact norm_le_one_of_mulVec (sum_norm_sq_familyMatrix_mulVec_le hu hf F)

omit [DecidableEq m] in
theorem norm_familyMatrix_map_star_le (hu : Orthonormal ℂ u) {f : m → X}
    (hf : Function.Injective f) (F : Finset ι) : ‖(familyMatrix u f F).map star‖ ≤ 1 := by
  classical
  refine norm_le_one_of_mulVec fun x ↦ ?_
  have h := sum_norm_sq_familyMatrix_mulVec_le hu hf F (star x)
  simp only [Pi.star_apply, norm_star] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)) h
  rw [← norm_star]
  congr 2
  simp [mulVec, dotProduct]

end Orthonormal

/-! ### The entropy of a Schmidt decomposition -/

section Schmidt

variable {X Y ι : Type*} [DecidableEq ι] {p : ι → ℝ} {u : ι → lp (fun _ : X ↦ ℂ) 2}
  {v : ι → lp (fun _ : Y ↦ ℂ) 2} {M : X → Y → ℂ}

private theorem section_le (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1) (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v)
    (hM : ∀ x y, HasSum (fun i ↦ ((√(p i) : ℝ) : ℂ) * u i x * v i y) (M x y)) {k l : ℕ}
    (f : Fin k ↪ X) (g : Fin l ↪ Y) :
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ M (f i) (g j))) ≤
      ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) := by
  classical
  have hp1 : ∀ F : Finset ι, ∑ i ∈ F, p i ≤ 1 := fun F ↦ sum_le_hasSum F (fun i _ ↦ hp i) hsum
  have hη : ∀ i, 0 ≤ Real.negMulLog (p i) := fun i ↦ Real.negMulLog_nonneg (hp i)
    (by simpa using hp1 {i})
  let K (F : Finset ι) : Matrix (Fin k) (Fin l) ℂ :=
    familyMatrix u f F * diagonal (fun i : F ↦ ((√(p i) : ℝ) : ℂ)) * (familyMatrix v g F)ᵀ
  have hK : Tendsto K atTop (𝓝 (Matrix.of fun i j ↦ M (f i) (g j))) := by
    refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ ?_
    refine (hM (f a) (g b)).congr fun F ↦ ?_
    simp only [K]
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, familyMatrix, transpose_apply, of_apply]
    rw [← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine le_of_tendsto (ENNReal.tendsto_ofReal ((continuous_weightedEntropy.tendsto _).comp hK))
    (Eventually.of_forall fun F ↦ ?_)
  have h1 : weightedEntropy (K F) ≤ ∑ i ∈ F, Real.negMulLog (p i) := by
    have h2 : ‖(familyMatrix v g F)ᵀ‖ ≤ 1 := by
      have h3 : (familyMatrix v g F)ᵀ = ((familyMatrix v g F).map star)ᴴ := by
        ext i j; simp
      rw [h3, l2_opNorm_conjTranspose]
      exact norm_familyMatrix_map_star_le hv g.injective F
    refine ((weightedEntropy_mul_le _ h2).trans
      (weightedEntropy_mul_left_le _ (norm_familyMatrix_le hu f.injective F))).trans ?_
    rw [weightedEntropy_diagonal (p := fun i : F ↦ p i) fun i ↦ hp i,
      Finset.sum_coe_sort F fun i ↦ Real.negMulLog (p i), Finset.sum_coe_sort F p]
    linarith [Real.negMulLog_nonneg (Finset.sum_nonneg fun i (_ : i ∈ F) ↦ hp i) (hp1 F)]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hη i]
  exact sum_le_tsum F

/-- The rows of a Schmidt decomposition. -/
private theorem hasSum_row (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1) (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v)
    (hM : ∀ x y, HasSum (fun i ↦ ((√(p i) : ℝ) : ℂ) * u i x * v i y) (M x y)) (x : X) (j : ι) :
    HasSum (fun y ↦ M x y * star (v j y)) (((√(p j) : ℝ) : ℂ) * u j x) := by
  classical
  set c : ι → ℂ := fun i ↦ ((√(p i) : ℝ) : ℂ) * u i x
  have hc : Summable fun i ↦ ‖c i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hsum.summable
    have h1 : ‖u i x‖ ≤ 1 := (lp.norm_apply_le_norm two_ne_zero _ _).trans_eq (hu.1 i)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp i)]
    exact mul_le_of_le_one_right (hp i) (pow_le_one₀ (norm_nonneg _) h1)
  have hs : Summable fun i ↦ c i • v i := by
    have h1 := (hv.orthogonalFamily.summable_iff_norm_sq_summable c).2 (by simpa using hc)
    simpa using h1
  obtain ⟨r, hr⟩ := hs
  have h1 : ∀ y, r y = M x y := fun y ↦ by
    have h2 := (lp.evalCLM ℂ (fun _ : Y ↦ ℂ) 2 y).hasSum hr
    refine h2.unique ?_
    exact hM x y
  have h2 : ⟪v j, r⟫_ℂ = c j := by
    have h3 := (innerSL ℂ (v j)).hasSum hr
    refine h3.unique ?_
    have h4 : (fun i ↦ (innerSL ℂ (v j)) (c i • v i)) = fun i ↦ if i = j then c j else 0 := by
      funext i
      rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 hv j i]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h4]
    exact hasSum_ite_eq j (c j)
  have h3 := lp.hasSum_inner (𝕜 := ℂ) (v j) r
  rw [h2] at h3
  refine h3.congr_fun fun y ↦ ?_
  rw [h1]
  simp

private theorem ofReal_diagonal_le (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1) (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v)
    (hM : ∀ x y, HasSum (fun i ↦ ((√(p i) : ℝ) : ℂ) * u i x * v i y) (M x y)) (F : Finset ι) :
    ENNReal.ofReal (weightedEntropy (diagonal fun i : F ↦ ((√(p i) : ℝ) : ℂ))) ≤
      entanglementEntropy M := by
  classical
  -- finite sections between two contractions
  let K (s : Finset X) (t : Finset Y) : Matrix F F ℂ :=
    (familyMatrix u (Subtype.val : s → X) F)ᴴ * Matrix.of (fun (a : s) (b : t) ↦ M a b) *
      (familyMatrix v (Subtype.val : t → Y) F).map star
  have hK (s : Finset X) (t : Finset Y) :
      ENNReal.ofReal (weightedEntropy (K s t)) ≤ entanglementEntropy M := by
    refine (ENNReal.ofReal_le_ofReal ((weightedEntropy_mul_le _
      (norm_familyMatrix_map_star_le hv Subtype.val_injective F)).trans
        (weightedEntropy_mul_left_le _ ?_))).trans
          (ofReal_weightedEntropy_le M Subtype.val_injective Subtype.val_injective)
    rw [l2_opNorm_conjTranspose]
    exact norm_familyMatrix_le hu Subtype.val_injective F
  -- all columns
  let K' (s : Finset X) : Matrix F F ℂ :=
    .of fun i j ↦ ∑ a ∈ s, star (u i a) * (((√(p j) : ℝ) : ℂ) * u j a)
  have h1 (s : Finset X) : Tendsto (K s) atTop (𝓝 (K' s)) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have h2 : Tendsto (fun t : Finset Y ↦ ∑ a ∈ s, star (u i a) * ∑ b ∈ t, M a b * star (v j b))
        atTop (𝓝 (K' s i j)) :=
      tendsto_finsetSum _ fun a _ ↦ (hasSum_row hp hsum hu hv hM a j).const_mul _
    refine h2.congr fun t ↦ ?_
    simp only [K, Matrix.mul_assoc, Matrix.mul_apply, familyMatrix, conjTranspose_apply, of_apply,
      map_apply]
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_coe_sort t]
  have hK' (s : Finset X) : ENNReal.ofReal (weightedEntropy (K' s)) ≤ entanglementEntropy M :=
    le_of_tendsto (ENNReal.tendsto_ofReal ((continuous_weightedEntropy.tendsto _).comp (h1 s)))
      (Eventually.of_forall (hK s))
  -- all rows
  have h2 : Tendsto K' atTop (𝓝 (diagonal fun i : F ↦ ((√(p i) : ℝ) : ℂ))) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have h3 := (lp.hasSum_inner (𝕜 := ℂ) (u i) (u j)).mul_left ((√(p j) : ℝ) : ℂ)
    rw [orthonormal_iff_ite.1 hu i j] at h3
    have h4 : (diagonal fun i : F ↦ ((√(p i) : ℝ) : ℂ)) i j =
        ((√(p j) : ℝ) : ℂ) * if (i : ι) = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · simp [diagonal_apply_ne _ h, Subtype.val_injective.ne h]
    rw [h4]
    refine h3.congr fun s ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp
    ring
  exact le_of_tendsto (ENNReal.tendsto_ofReal ((continuous_weightedEntropy.tendsto _).comp h2))
    (Eventually.of_forall hK')

omit [DecidableEq ι] in
/-- **The entropy of a Schmidt decomposition.** Let `u_i` and `v_i` be orthonormal families of
`ℓ²(X)` and `ℓ²(Y)`, let `p_i ≥ 0` have the sum one, and let `M x y = ∑_i √p_i u_i(x) v_i(y)`. The
entropy of `M` is `∑_i -p_i log p_i`, in `[0, ∞]`. -/
theorem entanglementEntropy_eq_tsum (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1) (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v)
    (hM : ∀ x y, HasSum (fun i ↦ ((√(p i) : ℝ) : ℂ) * u i x * v i y) (M x y)) :
    entanglementEntropy M = ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) := by
  classical
  refine le_antisymm (entanglementEntropy_le fun k l f g ↦ section_le hp hsum hu hv hM f g) ?_
  have hη : ∀ i, 0 ≤ Real.negMulLog (p i) := fun i ↦ Real.negMulLog_nonneg (hp i)
    (by simpa using sum_le_hasSum {i} (fun i _ ↦ hp i) hsum)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F₀ ↦ ?_
  have h1 : Tendsto (fun F : Finset ι ↦ entanglementEntropy M +
      ENNReal.ofReal (Real.negMulLog (∑ i ∈ F, p i))) atTop (𝓝 (entanglementEntropy M)) := by
    have h2 := (ENNReal.tendsto_ofReal ((Real.continuous_negMulLog.tendsto 1).comp hsum)).const_add
      (entanglementEntropy M)
    simpa using h2
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop F₀] with F hF
  have h3 := ofReal_diagonal_le hp hsum hu hv hM F
  rw [weightedEntropy_diagonal (p := fun i : F ↦ p i) fun i ↦ hp i,
    Finset.sum_coe_sort F fun i ↦ Real.negMulLog (p i), Finset.sum_coe_sort F p] at h3
  calc ∑ i ∈ F₀, ENNReal.ofReal (Real.negMulLog (p i))
      ≤ ∑ i ∈ F, ENNReal.ofReal (Real.negMulLog (p i)) := Finset.sum_le_sum_of_subset hF
    _ = ENNReal.ofReal (∑ i ∈ F, Real.negMulLog (p i)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hη i).symm
    _ ≤ ENNReal.ofReal (∑ i ∈ F, Real.negMulLog (p i) - Real.negMulLog (∑ i ∈ F, p i)) +
          ENNReal.ofReal (Real.negMulLog (∑ i ∈ F, p i)) := by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        linarith
    _ ≤ _ := by gcongr

end Schmidt

end SiteEntropy

end LGT

end
