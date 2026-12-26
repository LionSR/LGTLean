/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.SpecialUnitaryHaar
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Analysis.Majorization.CompoundMatrix

/-!
# The number of `SU(N)` invariants of fermions grows at most like a power of `N`

`fermionMatrix M W` is the matrix of `W` on the states of fermions with `N` colors and `M` flavors,
the `M`-th tensor power of the exterior algebra of `ℂ^N`. Its average over `SU(N)` is the projector
on the invariants (`projector`), with diagonal entries `weightOf A ≥ 0`, and
`∫ det(1 + h W)^M dW = ∑_A h^{|A|} weightOf A`.

`sum_weightOf_le`: the sum of the diagonal entries is at most `(N + 1)^(2^M)`.

*Proof.* The absolute values of the entries `T_{AB}` do not change under permutations of the colors,
which are in `SU(N)` up to signs. So `T_{AA} = ∑_B |T_{AB}|² ≥ n T_{AA}²`, where `n` is the number
of images of `A`, and the sum of `T_{AA}` over the images is at most `1`. The number of classes of
states `A` under permutations is at most `(N + 1)^(2^M)`.

These statements mention no gauge theory and belong in QICLean. They are used in
`LGTLean/HeavyDense/LargeColorLimit.lean`.
-/

open Matrix MeasureTheory Finset LGT.DualWeights

namespace LGT.HeavyDense

variable {N M : ℕ}

/-! ### The exterior algebra of the colors -/

/-- The matrix of `W` on the exterior algebra of `ℂ^N`: the minors of `W`. -/
noncomputable def minorMatrix (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  Matrix.of fun S T ↦ if h : T.card = S.card then compoundMatrix S.card W ⟨S, rfl⟩ ⟨T, h⟩ else 0

theorem minorMatrix_apply (W : Matrix (Fin N) (Fin N) ℂ) {S T : Finset (Fin N)} {k : ℕ}
    (hS : S.card = k) (hT : T.card = k) :
    minorMatrix W S T = compoundMatrix k W ⟨S, hS⟩ ⟨T, hT⟩ := by
  subst hS
  rw [minorMatrix, of_apply, dite_eq_left hT]

theorem minorMatrix_of_card_ne (W : Matrix (Fin N) (Fin N) ℂ) {S T : Finset (Fin N)}
    (h : T.card ≠ S.card) : minorMatrix W S T = 0 := by
  rw [minorMatrix, of_apply, dite_eq_right h]

theorem minorMatrix_mul (A B : Matrix (Fin N) (Fin N) ℂ) :
    minorMatrix (A * B) = minorMatrix A * minorMatrix B := by
  ext S U
  rw [Matrix.mul_apply]
  by_cases h : U.card = S.card
  · rw [minorMatrix_apply _ rfl h, compoundMatrix_mul, Matrix.mul_apply,
      ← sum_filter_add_sum_filter_not univ (fun T : Finset (Fin N) ↦ T.card = S.card)]
    have h0 : ∑ T with ¬ T.card = S.card, minorMatrix A S T * minorMatrix B T U = 0 :=
      sum_eq_zero fun T hT ↦ by rw [minorMatrix_of_card_ne _ (mem_filter.mp hT).2, zero_mul]
    rw [h0, add_zero, sum_subtype (p := fun T : Finset (Fin N) ↦ T.card = S.card) _ (by simp)]
    exact sum_congr rfl fun T _ ↦ by rw [minorMatrix_apply _ rfl T.2, minorMatrix_apply _ T.2 h]
  · rw [minorMatrix_of_card_ne _ h]
    refine (sum_eq_zero fun T _ ↦ ?_).symm
    by_cases h1 : T.card = S.card
    · rw [minorMatrix_of_card_ne B (by omega), mul_zero]
    · rw [minorMatrix_of_card_ne A h1, zero_mul]

theorem minorMatrix_conjTranspose (W : Matrix (Fin N) (Fin N) ℂ) :
    minorMatrix Wᴴ = (minorMatrix W)ᴴ := by
  ext S T
  rw [conjTranspose_apply]
  by_cases h : T.card = S.card
  · rw [minorMatrix_apply _ rfl h, minorMatrix_apply _ h rfl, compoundMatrix_conjTranspose,
      conjTranspose_apply]
  · rw [minorMatrix_of_card_ne _ h, minorMatrix_of_card_ne _ (Ne.symm h), star_zero]

theorem minorMatrix_one_self (S : Finset (Fin N)) :
    minorMatrix (1 : Matrix (Fin N) (Fin N) ℂ) S S = 1 := by
  rw [minorMatrix_apply _ rfl rfl, compoundMatrix_one, Matrix.one_apply_eq]

theorem minorMatrix_smul (z : ℂ) (W : Matrix (Fin N) (Fin N) ℂ) (S T : Finset (Fin N)) :
    minorMatrix (z • W) S T = z ^ S.card * minorMatrix W S T := by
  by_cases h : T.card = S.card
  · rw [minorMatrix_apply _ rfl h, minorMatrix_apply _ rfl h, compoundMatrix, compoundMatrix,
      submatrix_smul]
    simp
  · rw [minorMatrix_of_card_ne _ h, minorMatrix_of_card_ne _ h, mul_zero]

theorem minorMatrix_empty (W : Matrix (Fin N) (Fin N) ℂ) : minorMatrix W ∅ ∅ = 1 := by
  rw [minorMatrix_apply (k := 0) _ rfl rfl, compoundMatrix, det_fin_zero]

theorem continuous_minorMatrix (S T : Finset (Fin N)) :
    Continuous fun W : SU N ↦ minorMatrix (W : Matrix (Fin N) (Fin N) ℂ) S T := by
  by_cases h : T.card = S.card
  · simp only [minorMatrix_apply _ rfl h, compoundMatrix]
    exact (continuous_subtype_val.matrix_submatrix _ _).matrix_det
  · simp only [minorMatrix_of_card_ne _ h]
    exact continuous_const

/-- The determinant as the value of a polynomial. -/
theorem det_eq_eval (h : ℂ) (W : Matrix (Fin N) (Fin N) ℂ) : (1 + h • W).det =
    ((1 + (Polynomial.X : Polynomial ℂ) • W.map Polynomial.C).det).eval h := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- The determinant as a sum of principal minors. -/
theorem det_one_add_smul_eq (h : ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    (1 + h • W).det = ∑ S, h ^ S.card * minorMatrix W S S := by
  have h1 := det_eq_eval h W
  have h2 : (1 + (Polynomial.X : Polynomial ℂ) • W.map Polynomial.C).det =
      ∑ k ∈ range (N + 1), Polynomial.C (∑ s ∈ (univ : Finset (Fin N)).powersetCard k,
        minorMatrix W s s) * Polynomial.X ^ k := by
    ext k
    rw [coeff_det_one_add_X_smul_eq_sum_minors, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    have h3 : ∀ s ∈ (univ : Finset (Fin N)).powersetCard k,
        (W.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det =
          minorMatrix W s s := by
      intro s hs
      have hc := (mem_powersetCard.mp hs).2
      rw [minorMatrix_apply _ hc hc, compoundMatrix, ← det_submatrix_equiv_self
        (s.orderIsoOfFin hc).toEquiv]
      rfl
    rw [sum_congr rfl h3]
    by_cases hk : k < N + 1
    · rw [sum_ite_eq (range (N + 1)) k, ite_eq_left (mem_range.mpr hk)]
    · rw [powersetCard_eq_empty.mpr (by simpa using hk)]
      simp only [sum_empty]
      refine (sum_eq_zero fun j hj ↦ ?_).symm
      have := mem_range.mp hj
      rw [ite_eq_right (by omega)]
  rw [h1, h2, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    sum_mul]
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun s hs ↦ ?_
  rw [(mem_powersetCard.mp hs).2, mul_comm]

/-! ### Several flavors -/

/-- The occupied colors for every flavor. -/
abbrev Occupation (N M : ℕ) : Type := Fin M → Finset (Fin N)

/-- The matrix of `W` on the fermion states of `M` flavors. -/
noncomputable def fermionMatrix (M : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Occupation N M) (Occupation N M) ℂ :=
  Matrix.of fun A B ↦ ∏ j, minorMatrix W (A j) (B j)

/-- The number of the fermions. -/
def number (A : Occupation N M) : ℕ := ∑ j, (A j).card

theorem fermionMatrix_mul (V W : Matrix (Fin N) (Fin N) ℂ) :
    fermionMatrix M (V * W) = fermionMatrix M V * fermionMatrix M W := by
  ext A B
  simp only [fermionMatrix, of_apply, minorMatrix_mul, Matrix.mul_apply]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun C _ ↦ prod_mul_distrib

theorem fermionMatrix_conjTranspose (W : Matrix (Fin N) (Fin N) ℂ) :
    fermionMatrix M Wᴴ = (fermionMatrix M W)ᴴ := by
  ext A B
  simp [fermionMatrix, minorMatrix_conjTranspose]

theorem fermionMatrix_smul (z : ℂ) (W : Matrix (Fin N) (Fin N) ℂ) (A B : Occupation N M) :
    fermionMatrix M (z • W) A B = z ^ number A * fermionMatrix M W A B := by
  simp only [fermionMatrix, of_apply, minorMatrix_smul, prod_mul_distrib, number,
    prod_pow_eq_pow_sum]

theorem det_pow_eq_sum (h : ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    (1 + h • W).det ^ M = ∑ A : Occupation N M, h ^ number A * fermionMatrix M W A A := by
  rw [det_one_add_smul_eq, ← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  rfl

theorem continuous_fermionMatrix (A B : Occupation N M) :
    Continuous fun W : SU N ↦ fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A B := by
  simp only [fermionMatrix, of_apply]
  exact continuous_finsetProd _ fun j _ ↦ continuous_minorMatrix (A j) (B j)

/-! ### The projector on the invariants -/

/-- The average of `fermionMatrix` over `SU(N)`. -/
noncomputable def projector (N M : ℕ) (A B : Occupation N M) : ℂ :=
  ∫ W : SU N, fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A B ∂haar N

theorem integrable_su {f : SU N → ℂ} (hf : Continuous f) : Integrable f (haar N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem sum_mul_projector (V : SU N) (A B : Occupation N M) :
    ∑ C, fermionMatrix M (V : Matrix (Fin N) (Fin N) ℂ) A C * projector N M C B =
      projector N M A B := by
  have h := integral_mul_left_eq_self (μ := haar N)
    (fun W : SU N ↦ fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A B) V
  rw [projector, ← h]
  simp only [projector, ← integral_const_mul]
  have h2 := integral_finsetSum (μ := haar N) univ (f := fun (C : Occupation N M) (W : SU N) ↦
    fermionMatrix M (V : Matrix (Fin N) (Fin N) ℂ) A C *
      fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) C B)
    fun C _ ↦ integrable_su (continuous_const.mul (continuous_fermionMatrix C B))
  rw [← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  change _ = fermionMatrix M ((V : Matrix (Fin N) (Fin N) ℂ) * (W : Matrix (Fin N) (Fin N) ℂ)) A B
  rw [fermionMatrix_mul, Matrix.mul_apply]

theorem projector_mul (A B : Occupation N M) :
    ∑ C, projector N M A C * projector N M C B = projector N M A B := by
  have h : ∫ V : SU N, ∑ C, fermionMatrix M (V : Matrix (Fin N) (Fin N) ℂ) A C *
      projector N M C B ∂haar N = projector N M A B := by
    simp only [sum_mul_projector, integral_const, probReal_univ, one_smul]
  have h2 := integral_finsetSum (μ := haar N) univ (f := fun (C : Occupation N M) (V : SU N) ↦
    fermionMatrix M (V : Matrix (Fin N) (Fin N) ℂ) A C * projector N M C B)
    fun C _ ↦ integrable_su ((continuous_fermionMatrix A C).mul continuous_const)
  rw [← h, h2]
  exact sum_congr rfl fun C _ ↦ (integral_mul_const _ _).symm

/-- The Haar measure of the compact group `SU(N)` is invariant under the inverse. -/
instance : (haar N).IsInvInvariant where
  inv_eq_self := by
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace (haar N).inv (haar N)
    have h1 : (haar N).inv Set.univ = 1 := by
      rw [Measure.inv_apply, Set.inv_univ, measure_univ]
    have h2 := congrArg (fun ν : Measure (SU N) ↦ ν Set.univ) h
    simp only [h1, Measure.smul_apply, measure_univ] at h2
    rw [h]
    have h3 : Measure.haarScalarFactor (haar N).inv (haar N) = 1 := by
      rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h2
      exact_mod_cast h2.symm
    rw [h3, one_smul]

theorem projector_star (A B : Occupation N M) :
    projector N M B A = star (projector N M A B) := by
  have h := integral_inv_eq_self (μ := haar N)
    (fun W : SU N ↦ fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) B A)
  rw [projector, ← h, projector]
  refine Eq.trans ?_ (integral_conj (μ := haar N)
    (f := fun W : SU N ↦ fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A B))
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  change fermionMatrix M ((W : Matrix (Fin N) (Fin N) ℂ)ᴴ) B A = _
  rw [fermionMatrix_conjTranspose, conjTranspose_apply]
  rfl

/-- The diagonal entries of the projector. -/
theorem projector_self (A : Occupation N M) :
    projector N M A A = ((∑ B, ‖projector N M A B‖ ^ 2 : ℝ) : ℂ) := by
  rw [← projector_mul]
  push_cast
  refine sum_congr rfl fun B _ ↦ ?_
  rw [projector_star A B, Complex.star_def, Complex.mul_conj']

/-- The diagonal entry as a real number. -/
noncomputable def weightOf (A : Occupation N M) : ℝ := ∑ B, ‖projector N M A B‖ ^ 2

theorem weightOf_nonneg (A : Occupation N M) : 0 ≤ weightOf A := by unfold weightOf; positivity

/-! ### Permutations of the colors -/

/-- The action of a permutation of the colors. -/
def permute (σ : Equiv.Perm (Fin N)) (A : Occupation N M) : Occupation N M :=
  fun j ↦ (A j).map σ.toEmbedding

theorem minorMatrix_signedSwap_eq_zero {i j : Fin N} (hij : i ≠ j) {S T : Finset (Fin N)}
    (h : T ≠ S.map (Equiv.swap i j).toEmbedding) :
    minorMatrix (signedSwap hij : Matrix (Fin N) (Fin N) ℂ) S T = 0 := by
  by_cases hc : T.card = S.card
  · rw [minorMatrix_apply _ rfl hc, compoundMatrix]
    obtain ⟨c, hcS, hcT⟩ : ∃ c ∈ S, Equiv.swap i j c ∉ T := by
      by_contra hcon
      push Not at hcon
      refine h (eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_map, hc])).symm
      obtain ⟨c, hc, rfl⟩ := mem_map.mp hx
      exact hcon c hc
    have hr : c ∈ Set.range (S.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hcS
    obtain ⟨r, hr⟩ := hr
    refine det_eq_zero_of_row_eq_zero r fun k ↦ ?_
    have h1 : compoundEmb ⟨S, rfl⟩ r = c := hr
    have h2 : compoundEmb (⟨T, hc⟩ : CompoundIndex N S.card) k ∈ T := orderEmbOfFin_mem T hc k
    rw [submatrix_apply, h1]
    change (if Equiv.swap i j c = _ then _ else (0 : ℂ)) = 0
    rw [ite_eq_right]
    intro h3
    rw [← h3] at h2
    exact hcT h2
  · exact minorMatrix_of_card_ne _ hc

theorem norm_minorMatrix_signedSwap {i j : Fin N} (hij : i ≠ j) (S : Finset (Fin N)) :
    ‖minorMatrix (signedSwap hij : Matrix (Fin N) (Fin N) ℂ) S
      (S.map (Equiv.swap i j).toEmbedding)‖ = 1 := by
  set V := (signedSwap hij : Matrix (Fin N) (Fin N) ℂ) with hV
  have hu : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp (signedSwap hij).2.1
  have h := congrFun (congrFun (minorMatrix_mul V Vᴴ) S) S
  rw [hu, minorMatrix_one_self, Matrix.mul_apply,
    sum_eq_single (S.map (Equiv.swap i j).toEmbedding), minorMatrix_conjTranspose,
    conjTranspose_apply, Complex.star_def, Complex.mul_conj'] at h
  · have h1 : ‖minorMatrix V S (S.map (Equiv.swap i j).toEmbedding)‖ ^ 2 = 1 := by
      exact_mod_cast h.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  · intro T _ hT
    rw [hV, minorMatrix_signedSwap_eq_zero hij hT, zero_mul]
  · simp

theorem norm_projector_swap {i j : Fin N} (hij : i ≠ j) (A B : Occupation N M) :
    ‖projector N M (permute (Equiv.swap i j) A) B‖ = ‖projector N M A B‖ := by
  rw [← sum_mul_projector (signedSwap hij) A B, sum_eq_single (permute (Equiv.swap i j) A)]
  · rw [norm_mul, fermionMatrix, of_apply, norm_prod]
    simp only [permute, norm_minorMatrix_signedSwap, prod_const_one, one_mul]
  · intro C _ hC
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hC
    rw [fermionMatrix, of_apply, prod_eq_zero (mem_univ k)
      (minorMatrix_signedSwap_eq_zero hij hk), zero_mul]
  · simp

theorem norm_projector_permute (σ : Equiv.Perm (Fin N)) (A B : Occupation N M) :
    ‖projector N M (permute σ A) B‖ = ‖projector N M A B‖ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have : permute (1 : Equiv.Perm (Fin N)) A = A := by 
      funext j
      simp only [permute]
      exact Finset.map_refl
    rw [this]
  | swap_mul f i j hij ih =>
    have : permute (Equiv.swap i j * f) A = permute (Equiv.swap i j) (permute f A) := by
      funext k
      simp only [permute, Finset.map_map]
      congr 1
    rw [this, norm_projector_swap hij, ih]

/-- The flavors that have the color `c`. -/
def flavorsAt (A : Occupation N M) (c : Fin N) : Finset (Fin M) := {j | c ∈ A j}

/-- How many colors have a given set of flavors. -/
def histogram (A : Occupation N M) (F : Finset (Fin M)) : Fin (N + 1) :=
  ⟨#{c | flavorsAt A c = F}, by
    refine Nat.lt_succ_of_le ((card_filter_le _ _).trans ?_)
    simp⟩

theorem exists_permute {A B : Occupation N M} (h : histogram A = histogram B) :
    ∃ σ, B = permute σ A := by
  have hc (F : Finset (Fin M)) :
      Fintype.card {c // flavorsAt A c = F} = Fintype.card {c // flavorsAt B c = F} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrArg Fin.val (congrFun h F)
  let σ : Equiv.Perm (Fin N) := (Equiv.sigmaFiberEquiv (flavorsAt A)).symm.trans
    ((Equiv.sigmaCongrRight fun F ↦ Fintype.equivOfCardEq (hc F)).trans
      (Equiv.sigmaFiberEquiv (flavorsAt B)))
  have hσ (c : Fin N) : flavorsAt B (σ c) = flavorsAt A c :=
    (Fintype.equivOfCardEq (hc (flavorsAt A c)) ⟨c, rfl⟩).2
  refine ⟨σ, funext fun j ↦ ?_⟩
  ext x
  obtain ⟨c, rfl⟩ := σ.surjective x
  have h1 : j ∈ flavorsAt B (σ c) ↔ j ∈ flavorsAt A c := by rw [hσ]
  simpa [flavorsAt, permute] using h1

/-- An entry of the projector is at most the inverse of the number of its images. -/
theorem card_mul_weightOf_le (A : Occupation N M) :
    #{B : Occupation N M | histogram B = histogram A} * weightOf A ≤ 1 := by
  have h1 : ∀ B ∈ ({B : Occupation N M | histogram B = histogram A} : Finset _),
      ‖projector N M A B‖ ^ 2 = weightOf A ^ 2 := by
    intro B hB
    obtain ⟨σ, rfl⟩ := exists_permute (mem_filter.mp hB).2.symm
    have h2 : ‖projector N M A (permute σ A)‖ = weightOf A := by
      rw [← norm_star, ← projector_star, norm_projector_permute, projector_self, Complex.norm_real]
      exact Real.norm_of_nonneg (weightOf_nonneg A)
    rw [h2]
  have h3 : #{B : Occupation N M | histogram B = histogram A} * weightOf A ^ 2 ≤ weightOf A := by
    calc _ = ∑ B with histogram B = histogram A, ‖projector N M A B‖ ^ 2 := by
          rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      _ ≤ weightOf A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
  rcases (weightOf_nonneg A).eq_or_lt with h | h
  · rw [← h]; simp
  · by_contra hcon
    push Not at hcon
    nlinarith

/-- **The number of invariants grows at most like a power of `N`.** -/
theorem sum_weightOf_le (N M : ℕ) :
    ∑ A : Occupation N M, weightOf A ≤ (N + 1 : ℝ) ^ 2 ^ M := by
  rw [← sum_fiberwise univ histogram]
  have h (F : Finset (Fin M) → Fin (N + 1)) :
      ∑ A : Occupation N M with histogram A = F, weightOf A ≤ 1 := by
    rcases ({A : Occupation N M | histogram A = F} : Finset _).eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · have hc : (0 : ℝ) < #{A : Occupation N M | histogram A = F} := by exact_mod_cast h.card_pos
      refine (sum_le_card_nsmul _ _ ((#{A : Occupation N M | histogram A = F} : ℝ)⁻¹)
        fun A hA ↦ ?_).trans (le_of_eq ?_)
      · have h1 := card_mul_weightOf_le A
        rw [(mem_filter.mp hA).2] at h1
        rwa [← one_div, le_div_iff₀ hc, mul_comm]
      · rw [nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  refine (sum_le_sum fun F _ ↦ h F).trans (le_of_eq ?_)
  simp

/-- Only multiples of `N` fermions have invariants. -/
theorem weightOf_eq_zero (hN : N ≠ 0) (A : Occupation N M) (h : ¬ N ∣ number A) :
    weightOf A = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN
  have h2 : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.norm'_eq_one hN]
    norm_num
  let g : SU N := ⟨z • 1, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, h2, mul_one, one_smul]
    · rw [det_smul, det_one, Fintype.card_fin, hz.pow_eq_one, mul_one]⟩
  have h3 := integral_mul_left_eq_self (μ := haar N)
    (fun W : SU N ↦ fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A A) g
  have h4 (W : SU N) : fermionMatrix M ((g * W : SU N) : Matrix (Fin N) (Fin N) ℂ) A A =
      z ^ number A * fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A A := by
    rw [← fermionMatrix_smul]
    congr 1
    change z • (1 : Matrix (Fin N) (Fin N) ℂ) * (W : Matrix (Fin N) (Fin N) ℂ) = _
    rw [smul_mul_assoc, one_mul]
  simp only [h4, integral_const_mul] at h3
  have h5 : (z ^ number A - 1) * projector N M A A = 0 := by
    rw [sub_mul, one_mul]; exact sub_eq_zero.mpr h3
  have h6 : z ^ number A - 1 ≠ 0 := sub_ne_zero.mpr fun h7 ↦ h (hz.dvd_of_pow_eq_one _ h7)
  have h7 := (mul_eq_zero.mp h5).resolve_left h6
  rw [projector_self] at h7
  exact_mod_cast h7

end LGT.HeavyDense
