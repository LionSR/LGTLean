/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Splitting
import LGTLean.Reduction.ProductVacuum.Subsystem
import QICLean.Analysis.TraceNorm.RectangularTraceNormTruncation
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Entropy.Renyi.VonNeumannBound
import QICLean.ManyBody.Sites.RegionState

/-!
# The sum of the Schmidt coefficients of a dressed product vacuum

A function `f` of the configurations of a finite system is, for a set `A` of sites, a matrix with
the configurations of `A` as rows and those of the complement as columns. Its trace norm
`cutNorm A f` is the sum of the Schmidt coefficients of `f` for the cut along `A`. For a unit vector
the Rényi entropy of order `1/2` of the regional state is `2 log (cutNorm A f)`, and it bounds the
von Neumann entropy.

A creation operator `a†_x` of excitations is a product of two contractions, one for each side of the
cut, so it does not increase `cutNorm A`. Hence `e^{a†(T)}` increases it at most by the factor
`e^{Σ_x |T(x)|}`, and so does its inverse for the Euclidean norm, which is the case where `A`
contains all sites. In `e^{T} |o⟩` only the part of `T` that excites both sides of the cut creates
entanglement. So the entropy of the normalized vector is at most four times the sum of `|T(x)|` over
the configurations `x` excited on both sides (`regionEntropy_dressed_le`).

The dimensions of the sites do not enter. This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.cutMatrix`, `LGT.ProductVacuum.cutNorm` — the matrix of a function for a cut
  and its trace norm.
* `LGT.ProductVacuum.crossing` — the part of `T` that excites both sides of a cut.

## Main results

* `LGT.ProductVacuum.cutNorm_exp_creation_le` — the growth of the norm under `e^{a†(T)}`.
* `LGT.ProductVacuum.vonNeumannEntropy_le_two_mul_log_traceNorm` — the entropy and the sum of the
  Schmidt coefficients.
* `LGT.ProductVacuum.regionEntropy_dressed_le` — the entropy of a dressed vacuum.
-/

open ManyBody Matrix
open scoped Matrix ComplexOrder

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

/-! ### The entropy and the sum of the Schmidt coefficients -/

section Entropy

/-- **The Shannon entropy is at most the Rényi entropy of order `1/2`**: for a probability vector,
`-Σ p log p ≤ 2 log Σ √p`. -/
theorem sum_negMulLog_le_two_mul_log_sum_sqrt {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ∑ i, Real.negMulLog (p i) ≤ 2 * Real.log (∑ i, √(p i)) := by
  classical
  set t := Finset.univ.filter fun i ↦ 0 < p i with ht
  have hz : ∀ i, i ∉ t → p i = 0 := fun i hi ↦ by
    simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (h0 i)
  have hs : ∀ g : ι → ℝ, (∀ i, p i = 0 → g i = 0) → ∑ i ∈ t, g i = ∑ i, g i := fun g hg ↦
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hg i (hz i hi)
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := t) (w := p)
    (p := fun i ↦ (√(p i))⁻¹) (fun i _ ↦ h0 i) ((hs p fun _ h ↦ h).trans h1)
    (fun i hi ↦ inv_pos.2 (Real.sqrt_pos.2 (Finset.mem_filter.1 hi).2))
  simp only [smul_eq_mul] at hJ
  have e1 : ∑ i ∈ t, p i * (√(p i))⁻¹ = ∑ i, √(p i) := by
    rw [← hs (fun i ↦ √(p i)) fun i hi ↦ by rw [hi, Real.sqrt_zero]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h2 := Real.sqrt_pos.2 (Finset.mem_filter.1 hi).2
    rw [← div_eq_mul_inv, div_eq_iff h2.ne', Real.mul_self_sqrt (h0 i)]
  have e2 : ∑ i ∈ t, p i * Real.log (√(p i))⁻¹ = (∑ i, Real.negMulLog (p i)) / 2 := by
    rw [← hs (fun i ↦ Real.negMulLog (p i)) fun i hi ↦ by rw [hi, Real.negMulLog_zero],
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_inv, Real.log_sqrt (h0 i), Real.negMulLog]
    ring
  rw [e1, e2] at hJ
  linarith

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The square roots of the eigenvalues of `M Mᴴ` sum to the trace norm of `M`. -/
theorem sum_sqrt_eigenvalues_mul_conjTranspose (M : Matrix m n ℂ) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (h : ρ = M * Mᴴ) : ∑ i, √(hρ.eigenvalues i) = traceNorm M := by
  subst h
  rw [← traceNorm_conjTranspose M, traceNorm_eq_sum_sqrt_eigenvalues]
  have key : ∀ {B : Matrix m m ℂ} (hB : B.IsHermitian), B = M * Mᴴ →
      ∑ i, √(hB.eigenvalues i) = ∑ i, √(hρ.eigenvalues i) := by
    rintro B hB rfl
    rfl
  exact (key _ (by rw [conjTranspose_conjTranspose])).symm

/-- **The entropy of a state `M Mᴴ` of unit trace** is at most `2 log ‖M‖₁`. -/
theorem vonNeumannEntropy_le_two_mul_log_traceNorm (M : Matrix m n ℂ) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (h : ρ = M * Mᴴ) (htr : ρ.trace = 1) :
    vonNeumannEntropy ρ hρ ≤ 2 * Real.log (traceNorm M) := by
  have hpos : ρ.PosSemidef := h ▸ posSemidef_self_mul_conjTranspose M
  rw [← sum_sqrt_eigenvalues_mul_conjTranspose M hρ h, vonNeumannEntropy]
  refine sum_negMulLog_le_two_mul_log_sum_sqrt hpos.eigenvalues_nonneg ?_
  have h2 := congrArg RCLike.re hρ.trace_eq_sum_eigenvalues
  rw [htr] at h2
  simpa using h2.symm

/-- The Rényi entropy of order `1/2` of a state `M Mᴴ` is `2 log ‖M‖₁`. -/
theorem renyiEntropy_half_eq (M : Matrix m n ℂ) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (h : ρ = M * Mᴴ) :
    renyiEntropy ρ hρ (1 / 2) = 2 * Real.log (traceNorm M) := by
  have h1 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h2 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [← sum_sqrt_eigenvalues_mul_conjTranspose M hρ h, renyiEntropy, ite_eq_right h1,
    ite_eq_right h2]
  change _ * Real.log (RCLike.re ((hρ.cfc fun x ↦ x ^ (1 / 2 : ℝ)).trace)) = _
  rw [hρ.trace_cfc_eq_sum_re]
  simp only [Real.sqrt_eq_rpow]
  norm_num

end Entropy

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {A : Finset E}

/-! ### The matrix of a function for a cut -/

variable (A) in
/-- The matrix of a function of the configuration, with the configurations of `A` as rows and those
of the complement as columns. -/
def cutMatrix (f : L1 (Config X)) : Matrix (RegionConfig X A) (ComplConfig X A) ℂ :=
  .of fun a b ↦ f ((cutEquiv X A).symm (a, b))

variable (A) in
/-- **The sum of the Schmidt coefficients** of `f` for the cut along `A`. -/
def cutNorm (f : L1 (Config X)) : ℝ :=
  traceNorm (cutMatrix A f)

omit [Fintype E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem cutMatrix_apply_restrict (f : L1 (Config X)) (x : Config X) :
    cutMatrix A f (fun e ↦ x e) (fun e ↦ x e) = f x := by
  rw [cutMatrix, of_apply]
  exact congrArg f ((cutEquiv X A).symm_apply_apply x)

theorem cutNorm_add_le (f g : L1 (Config X)) : cutNorm A (f + g) ≤ cutNorm A f + cutNorm A g :=
  traceNorm_add_le (cutMatrix A f) (cutMatrix A g)

theorem cutNorm_smul (c : ℂ) (f : L1 (Config X)) : cutNorm A (c • f) = ‖c‖ * cutNorm A f :=
  traceNorm_smul c (cutMatrix A f)

variable (X A) in
/-- `cutNorm A` as a seminorm. -/
def cutSeminorm : Seminorm ℂ (L1 (Config X)) :=
  Seminorm.of (cutNorm A) cutNorm_add_le cutNorm_smul

theorem cutSeminorm_apply (f : L1 (Config X)) : cutSeminorm X A f = cutNorm A f := rfl

/-! ### Exponentials and seminorms -/

/-- A continuous seminorm that an operator `B` increases at most by the factor `b` is increased by
`e^B` at most by the factor `e^b`. -/
theorem seminorm_exp_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {N : Seminorm ℂ V} (hN : Continuous N) {B : V →L[ℂ] V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ f, N (B f) ≤ b * N f) (f : V) : N (NormedSpace.exp B f) ≤ Real.exp b * N f := by
  have hpow : ∀ n : ℕ, N ((B ^ n) f) ≤ b ^ n * N f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih hb)
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ V f)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) b).mul_right (N f)
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine le_of_tendsto_of_tendsto' ((hN.tendsto _).comp h1.tendsto_sum_nat) h2.tendsto_sum_nat
    fun n ↦ ?_
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  change N (((i.factorial : ℂ)⁻¹ • B ^ i) f) ≤ _
  rw [smul_apply, map_smul_eq_mul, norm_inv, Complex.norm_natCast, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpow i) (by positivity)

/-- A seminorm on the functions on a finite set is continuous. -/
theorem continuous_seminorm {Ω : Type*} [Finite Ω] (N : Seminorm ℂ (PiLp 1 fun _ : Ω ↦ ℂ)) :
    Continuous N := by
  classical
  have := Fintype.ofFinite Ω
  set C := ∑ x, N (ket x) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  have h : ∀ f, N f ≤ C * ‖f‖ := fun f ↦ by
    conv_lhs => rw [← sum_smul_ket f]
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
    rw [hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [map_smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f x) (apply_nonneg N _)
  have hL : LipschitzWith C.toNNReal N := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact (abs_sub_map_le_sub N f g).trans (h _)
  exact hL.continuous

/-! ### Creation operators are products of contractions -/

/-- The configuration `z` with the excitations of `x` removed. -/
def removeExc (o x z : Config X) : Config X := fun e ↦ if x e = o e then z e else o e

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem apart_and_join_eq_iff {x y z : Config X} : (Apart o x y ∧ join o x y = z) ↔
    (∀ e, x e = o e ∨ z e = x e) ∧ y = removeExc o x z := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun e ↦ ?_
  grind [join, removeExc]

/-- The values of the image of a function under a creation operator. -/
theorem create_apply (x : Config X) (f : L1 (Config X)) (z : Config X) :
    create (.trivial o) x f z = if ∀ e, x e = o e ∨ z e = x e then f (removeExc o x z) else 0 := by
  rw [apply_eq_sum]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    create_trivial_ket]
  have h : ∀ y, f y * (if Apart o x y then ket (join o x y) else 0 : L1 (Config X)) z =
      if (∀ e, x e = o e ∨ z e = x e) ∧ y = removeExc o x z then f y else 0 := fun y ↦ by
    rw [← if_congr (apart_and_join_eq_iff (o := o)) rfl rfl]
    by_cases h1 : Apart o x y
    · rw [ite_eq_left h1, ket_apply, mul_ite, mul_one, mul_zero]
      exact if_congr ⟨fun h ↦ ⟨h1, h.symm⟩, fun h ↦ h.2.symm⟩ rfl rfl
    · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 h2.1, PiLp.zero_apply, mul_zero]
  rw [Finset.sum_congr rfl fun y _ ↦ h y]
  split_ifs with h1 <;> simp [h1]

variable (o) in
/-- The matrix of a creation operator. -/
def createMatrix (x : Config X) : Matrix (Config X) (Config X) ℂ :=
  .of fun z y ↦ if (∀ e, x e = o e ∨ z e = x e) ∧ y = removeExc o x z then 1 else 0

theorem createMatrix_mulVec (x : Config X) (f : L1 (Config X)) :
    createMatrix o x *ᵥ WithLp.ofLp f = WithLp.ofLp (create (.trivial o) x f) := by
  funext z
  rw [create_apply, mulVec, dotProduct]
  simp only [createMatrix, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h <;> simp [h]

section L2

open scoped Matrix.Norms.L2Operator

/-- A creation operator is a contraction of the Euclidean norm. -/
theorem l2_opNorm_createMatrix_le (x : Config X) : ‖createMatrix o x‖ ≤ 1 := by
  have h : (createMatrix o x)ᴴ * createMatrix o x =
      diagonal fun y ↦ if Apart o x y then (1 : ℂ) else 0 := by
    ext y y'
    rw [Matrix.mul_apply, diagonal_apply]
    have h1 : ∀ z, (createMatrix o x)ᴴ y z * createMatrix o x z y' =
        if z = join o x y then (if Apart o x y ∧ Apart o x y' ∧ join o x y' = join o x y
          then 1 else 0) else 0 := fun z ↦ by
      simp only [conjTranspose_apply, createMatrix, of_apply, ← apart_and_join_eq_iff]
      by_cases hz : z = join o x y
      · subst hz
        by_cases h2 : Apart o x y
        · simp only [eq_true h2, true_and, and_true, ↓reduceIte, star_one, one_mul]
        · simp only [eq_false h2, false_and, ↓reduceIte, star_zero, zero_mul]
      · simp [hz, Ne.symm hz]
    rw [Finset.sum_congr rfl fun z _ ↦ h1 z, Finset.sum_ite_eq' Finset.univ,
      ite_eq_left (Finset.mem_univ _)]
    by_cases hy : y = y'
    · subst hy
      simp
    · rw [ite_eq_right hy, ite_eq_right]
      rintro ⟨h2, h3, h4⟩
      refine hy (funext fun e ↦ ?_)
      have h5 := congrFun h4 e
      have := h2 e
      have := h3 e
      grind [join]
  have h2 : ‖createMatrix o x‖ * ‖createMatrix o x‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, h, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y ↦ ?_
    split_ifs <;> simp
  nlinarith [norm_nonneg (createMatrix o x)]

/-- **A creation operator does not increase the sum of the Schmidt coefficients.** -/
theorem cutNorm_create_le (x : Config X) (f : L1 (Config X)) :
    cutNorm A (create (.trivial o) x f) ≤ cutNorm A f := by
  have h : cutMatrix A (create (.trivial o) x f) =
      createMatrix (X := fun e : {e // e ∈ A} ↦ X e) (fun e ↦ o e) (fun e ↦ x e) *
        cutMatrix A f *
        (createMatrix (X := fun e : {e // e ∉ A} ↦ X e) (fun e ↦ o e) (fun e ↦ x e))ᴴ := by
    ext a b
    obtain ⟨z, hz⟩ := (cutEquiv X A).surjective (a, b)
    obtain ⟨rfl, rfl⟩ : (fun e : {e // e ∈ A} ↦ z e) = a ∧ (fun e : {e // e ∉ A} ↦ z e) = b :=
      Prod.ext_iff.1 hz
    rw [cutMatrix_apply_restrict, create_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, createMatrix, of_apply]
    have h1 : (∀ e, x e = o e ∨ z e = x e) ↔
        (∀ e : {e // e ∈ A}, x e = o e ∨ z e = x e) ∧
          ∀ e : {e // e ∉ A}, x e = o e ∨ z e = x e := by
      simp only [Subtype.forall, ← forall_and]
      exact forall_congr' fun e ↦ by tauto
    by_cases h2 : ∀ e : {e // e ∈ A}, x e = o e ∨ z e = x e
    · by_cases h3 : ∀ e : {e // e ∉ A}, x e = o e ∨ z e = x e
      · rw [ite_eq_left (h1.2 ⟨h2, h3⟩), ← cutMatrix_apply_restrict (A := A)]
        simp only [h2, h3, implies_true, true_and, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, apply_ite star, star_one, star_zero,
          mul_ite, mul_one, mul_zero]
        rfl
      · rw [ite_eq_right fun h ↦ h3 (h1.1 h).2]
        simp only [eq_false h3, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
    · rw [ite_eq_right fun h ↦ h2 (h1.1 h).1]
      simp only [eq_false h2, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [cutNorm, h]
  exact traceNorm_mul_conjTranspose_le _ _ _ (l2_opNorm_createMatrix_le _)
    (l2_opNorm_createMatrix_le _)

variable (X) in
/-- The Euclidean norm as a seminorm. -/
def euclideanSeminorm : Seminorm ℂ (L1 (Config X)) :=
  Seminorm.of (fun f ↦ ‖WithLp.toLp 2 (WithLp.ofLp f)‖)
    (fun f g ↦ norm_add_le (WithLp.toLp 2 (WithLp.ofLp f)) (WithLp.toLp 2 (WithLp.ofLp g)))
    fun c f ↦ norm_smul c (WithLp.toLp 2 (WithLp.ofLp f))

omit [∀ e, DecidableEq (X e)] in
theorem euclideanSeminorm_apply (f : L1 (Config X)) :
    euclideanSeminorm X f = ‖WithLp.toLp 2 (WithLp.ofLp f)‖ := rfl

theorem euclideanSeminorm_create_le (x : Config X) (f : L1 (Config X)) :
    euclideanSeminorm X (create (.trivial o) x f) ≤ euclideanSeminorm X f := by
  rw [euclideanSeminorm_apply, euclideanSeminorm_apply, ← createMatrix_mulVec]
  refine (l2_opNorm_mulVec _ (WithLp.toLp 2 (WithLp.ofLp f))).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_createMatrix_le x)

end L2

/-- A seminorm that creation operators do not increase is increased by `e^{a†(T)}` at most by the
factor `e^{Σ_x |T(x)|}`. -/
theorem seminorm_exp_creation_le {N : Seminorm ℂ (L1 (Config X))}
    (h : ∀ x f, N (create (.trivial o) x f) ≤ N f) (T : Config X → ℂ) (f : L1 (Config X)) :
    N (NormedSpace.exp (creation (.trivial o) T) f) ≤ Real.exp (∑ x, ‖T x‖) * N f := by
  refine seminorm_exp_le ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun f ↦ ?_) f
  · exact continuous_seminorm N
  · rw [creation, sum_apply, Finset.sum_mul]
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
      (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [smul_apply, map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h x f) (norm_nonneg _)

/-- **The growth of the sum of the Schmidt coefficients under `e^{a†(T)}`.** -/
theorem cutNorm_exp_creation_le (T : Config X → ℂ) (f : L1 (Config X)) :
    cutNorm A (NormedSpace.exp (creation (.trivial o) T) f) ≤ Real.exp (∑ x, ‖T x‖) * cutNorm A f :=
  seminorm_exp_creation_le (N := cutSeminorm X A) cutNorm_create_le T f

/-! ### Product functions -/

/-- The sum of the Schmidt coefficients of a product function is its Euclidean norm. -/
theorem cutNorm_le_of_product {f : L1 (Config X)} {g : RegionConfig X A → ℂ}
    {h : ComplConfig X A → ℂ} (hf : ∀ x : Config X, f x = g (fun e ↦ x e) * h fun e ↦ x e) :
    cutNorm A f ≤ ‖WithLp.toLp 2 (WithLp.ofLp f)‖ := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : cutMatrix A f = replicateCol Unit g * (replicateCol Unit h)ᵀ := by
    ext a b
    obtain ⟨z, hz⟩ := (cutEquiv X A).surjective (a, b)
    obtain ⟨rfl, rfl⟩ : (fun e : {e // e ∈ A} ↦ z e) = a ∧ (fun e : {e // e ∉ A} ↦ z e) = b :=
      Prod.ext_iff.1 hz
    rw [cutMatrix_apply_restrict, hf]
    simp only [transpose_replicateCol]
    rw [Matrix.mul_apply]
    simp
  rw [cutNorm, h1]
  refine (traceNorm_mul_transpose_le _ _).trans (le_of_eq ?_)
  rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow, frobenius_norm_sq_eq_sum,
    frobenius_norm_sq_eq_sum, EuclideanSpace.norm_sq_eq, ← (cutEquiv X A).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  obtain ⟨z, hz⟩ := (cutEquiv X A).surjective (a, b)
  obtain ⟨rfl, rfl⟩ : (fun e : {e // e ∈ A} ↦ z e) = a ∧ (fun e : {e // e ∉ A} ↦ z e) = b :=
    Prod.ext_iff.1 hz
  rw [← hz, Equiv.symm_apply_apply]
  change _ = ‖f z‖ ^ 2
  rw [hf, norm_mul, mul_pow]
  simp

variable (o A) in
/-- The configuration equal to `x` in `A` and to the vacuum outside. -/
def keep (x : Config X) : Config X := fun e ↦ if e ∈ A then x e else o e

variable (o A) in
/-- Multiplication by a function of the configuration in `A` of a function of the configuration
outside `A`. -/
def productMap (g : L1 (Config X)) : L1 (Config X) →L[ℂ] L1 (Config X) :=
  LinearMap.toContinuousLinearMap
    { toFun h := WithLp.toLp 1 fun x ↦ g (keep o A x) * h (keep o Aᶜ x)
      map_add' h h' := by ext x; simp [mul_add]
      map_smul' c h := by ext x; simp [mul_left_comm] }

omit [∀ e, DecidableEq (X e)] in
theorem productMap_apply (g h : L1 (Config X)) (x : Config X) :
    productMap o A g h x = g (keep o A x) * h (keep o Aᶜ x) := rfl

/-- Creation operators outside `A` commute with the multiplication by a function in `A`. -/
theorem productMap_create (g : L1 (Config X)) {x : Config X} (hx : excited o x ⊆ Aᶜ)
    (f : L1 (Config X)) :
    productMap o A g (create (.trivial o) x f) = create (.trivial o) x (productMap o A g f) := by
  have hx' : ∀ e ∈ A, x e = o e := fun e he ↦ by
    by_contra h
    exact Finset.mem_compl.1 (hx ((mem_excited o).2 h)) he
  ext z
  rw [productMap_apply, create_apply, create_apply, productMap_apply]
  have h1 : (∀ e, x e = o e ∨ keep o Aᶜ z e = x e) ↔ ∀ e, x e = o e ∨ z e = x e :=
    forall_congr' fun e ↦ by
      by_cases he : e ∈ A
      · simp [hx' e he]
      · simp [keep, he]
  have h2 : keep o A (removeExc o x z) = keep o A z := funext fun e ↦ by
    by_cases he : e ∈ A
    · simp [keep, he, removeExc, hx' e he]
    · simp [keep, he]
  have h3 : keep o Aᶜ (removeExc o x z) = removeExc o x (keep o Aᶜ z) := funext fun e ↦ by
    by_cases he : e ∈ A
    · simp [keep, he, removeExc]
    · simp [keep, he, removeExc]
  rw [if_congr h1 rfl rfl, h2, h3, mul_ite, mul_zero]

/-- The vacuum dressed by excitations in `A` only is excited in `A` only. -/
theorem exp_creation_mem_regionVectors {T : Config X → ℂ} (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A) :
    NormedSpace.exp (creation (.trivial o) T) (ket o) ∈ regionVectors o A := by
  refine apply_mem_regionVectors (fun e he ↦ ?_) ket_mem_regionVectors
  refine (commute_creation_excitedAt o fun x hx ↦ ?_).exp_left
  by_contra h
  exact he (hT x hx ((mem_excited o).2 h))

/-- **Without excitations across the cut the dressed vacuum is a product**, and the sum of its
Schmidt coefficients is its norm. -/
theorem cutNorm_dressed_le_of_split {T : Config X → ℂ}
    (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ) :
    cutNorm A (NormedSpace.exp (creation (.trivial o) T) (ket o)) ≤
      ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o)))‖ := by
  set a : Config X → ℂ := fun x ↦ if excited o x ⊆ A then T x else 0 with ha
  set b : Config X → ℂ := fun x ↦ if excited o x ⊆ A then 0 else T x with hb
  have hab : T = b + a := by
    funext x
    simp only [ha, hb, Pi.add_apply]
    split_ifs <;> simp
  set g := NormedSpace.exp (creation (.trivial o) a) (ket o) with hg
  set h := NormedSpace.exp (creation (.trivial o) b) (ket o) with hh
  have hgA : g ∈ regionVectors o A := exp_creation_mem_regionVectors fun x hx ↦ by
    by_contra h'
    exact hx (ite_eq_right h')
  have h1 : productMap o A g (ket o) = g := by
    ext x
    rw [productMap_apply, ket_apply]
    by_cases hx : keep o Aᶜ x = o
    · have h2 : keep o A x = x := funext fun e ↦ by
        by_cases he : e ∈ A
        · simp [keep, he]
        · have := congrFun hx e
          simp only [keep, Finset.mem_compl, he, not_false_eq_true, ↓reduceIte] at this
          simp [keep, he, this]
      rw [ite_eq_left hx, h2, mul_one]
    · rw [ite_eq_right hx, mul_zero]
      by_contra h2
      refine hx (funext fun e ↦ ?_)
      by_cases he : e ∈ A
      · simp [keep, he]
      · have h3 : x e = o e := by
          by_contra h4
          exact he (hgA x (Ne.symm h2) ((mem_excited o).2 h4))
        simp [keep, h3]
  have h2 : NormedSpace.exp (creation (.trivial o) T) (ket o) = productMap o A g h := by
    rw [hh, exp_intertwine (J := productMap o A g) (B := creation (.trivial o) b) (fun f ↦ ?_), h1,
      hg, ← mul_apply_eq_comp, ← exp_add_of_commute (commute_creation (isCentralFun_trivial b) a),
      ← creation_add, ← hab]
    simp only [creation, sum_apply, smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : b x = 0
    · rw [hx, zero_smul, zero_smul]
    · rw [productMap_create]
      have h3 : ¬ excited o x ⊆ A := fun h' ↦ hx (ite_eq_left h')
      refine (hT x fun h4 ↦ hx ?_).resolve_left h3
      rw [hb]
      simp [h4]
  rw [h2]
  refine cutNorm_le_of_product
    (g := fun a ↦ g fun e ↦ if he : e ∈ A then a ⟨e, he⟩ else o e)
    (h := fun a ↦ h fun e ↦ if he : e ∈ A then o e else a ⟨e, he⟩) fun x ↦ ?_
  rw [productMap_apply]
  have h3 : keep o Aᶜ x = fun e ↦ if e ∈ A then o e else x e := funext fun e ↦ by
    by_cases he : e ∈ A <;> simp [keep, he]
  rw [h3]
  rfl

/-! ### The dressed vacuum -/

variable (o A) in
/-- **The part of `T` that excites both sides of the cut** along `A`. -/
def crossing (T : Config X → ℂ) (x : Config X) : ℂ :=
  if excited o x ⊆ A ∨ excited o x ⊆ Aᶜ then 0 else T x

/-- **The sum of the Schmidt coefficients of a dressed vacuum** is at most its norm times
`e^{2τ}`, with `τ` the sum of `|T(x)|` over the excitations across the cut. -/
theorem cutNorm_dressed_le (T : Config X → ℂ) :
    cutNorm A (NormedSpace.exp (creation (.trivial o) T) (ket o)) ≤
      Real.exp (2 * ∑ x, ‖crossing o A T x‖) *
        ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o)))‖ := by
  set c := crossing o A T with hc
  set r : Config X → ℂ := T - c with hr
  have hT : T = c + r := by rw [hr]; abel
  have hsplit : ∀ x, r x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ := fun x hx ↦ by
    by_contra h
    exact hx (by rw [hr, Pi.sub_apply, hc, crossing, ite_eq_right h, sub_self])
  set ψ := NormedSpace.exp (creation (.trivial o) T) (ket o) with hψ
  set φ := NormedSpace.exp (creation (.trivial o) r) (ket o) with hφ
  have h1 : ψ = NormedSpace.exp (creation (.trivial o) c) φ := by
    rw [hψ, hφ, ← mul_apply_eq_comp,
      ← exp_add_of_commute (commute_creation (isCentralFun_trivial c) r),
      ← creation_add, ← hT]
  have h2 : φ = NormedSpace.exp (creation (.trivial o) (-c)) ψ := by
    have h3 : r = -c + T := by rw [hr]; abel
    rw [hψ, hφ, ← mul_apply_eq_comp,
      ← exp_add_of_commute (commute_creation (isCentralFun_trivial (-c)) T),
      ← creation_add, ← h3]
  have h4 : ‖WithLp.toLp 2 (WithLp.ofLp φ)‖ ≤
      Real.exp (∑ x, ‖c x‖) * ‖WithLp.toLp 2 (WithLp.ofLp ψ)‖ := by
    have h5 := seminorm_exp_creation_le (N := euclideanSeminorm X) euclideanSeminorm_create_le
      (o := o) (-c) ψ
    rw [← h2] at h5
    simpa only [euclideanSeminorm_apply, Pi.neg_apply, norm_neg] using h5
  calc cutNorm A ψ ≤ Real.exp (∑ x, ‖c x‖) * cutNorm A φ := by
        rw [h1]; exact cutNorm_exp_creation_le c φ
    _ ≤ Real.exp (∑ x, ‖c x‖) * (Real.exp (∑ x, ‖c x‖) * ‖WithLp.toLp 2 (WithLp.ofLp ψ)‖) := by
        gcongr
        exact (cutNorm_dressed_le_of_split hsplit).trans h4
    _ = _ := by rw [two_mul, Real.exp_add]; ring

omit [∀ e, DecidableEq (X e)] in
/-- The regional state is `M Mᴴ` with `M` the matrix of the cut. -/
theorem regionState_eq_cutMatrix (χ : EuclideanSpace ℂ (Config X)) :
    regionState χ A = cutMatrix A (WithLp.toLp 1 (WithLp.ofLp χ)) *
      (cutMatrix A (WithLp.toLp 1 (WithLp.ofLp χ)))ᴴ := by
  rw [regionState_eq_partialTraceRight_cutVector, partialTraceRight_vecMulVec_eq]
  rfl

/-- **The entropy of a dressed vacuum**: if a unit vector `χ` is proportional to `e^{a†(T)} |o⟩`,
the entropy of the regional state on `A` is at most four times the sum of `|T(x)|` over the
configurations `x` excited both in `A` and outside. The bound does not involve the dimensions of
the sites. The same holds for the Rényi entropy of order `1/2`, which is not smaller. -/
theorem regionEntropy_dressed_le (T : Config X → ℂ) {χ : EuclideanSpace ℂ (Config X)}
    (hχ : ‖χ‖ = 1) {r : ℂ}
    (h : ∀ x, χ x = r * NormedSpace.exp (creation (.trivial o) T) (ket o) x) :
    regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
      renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
        4 * ∑ x, ‖crossing o A T x‖ := by
  set f : L1 (Config X) := WithLp.toLp 1 (WithLp.ofLp χ) with hf
  have h1 : f = r • NormedSpace.exp (creation (.trivial o) T) (ket o) := by
    ext x
    rw [PiLp.smul_apply, smul_eq_mul, ← h x]
  have h2 : cutNorm A f ≤ Real.exp (2 * ∑ x, ‖crossing o A T x‖) := by
    have h3 := mul_le_mul_of_nonneg_left (cutNorm_dressed_le (o := o) (A := A) T) (norm_nonneg r)
    have h4 : ‖r‖ *
        ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o)))‖ = 1 := by
      rw [← norm_smul, ← hχ]
      congr 1
      ext x
      exact (h x).symm
    rw [h1, cutNorm_smul]
    refine h3.trans (le_of_eq ?_)
    rw [mul_left_comm, h4, mul_one]
  have hren := renyiEntropy_half_eq (cutMatrix A f) (regionState_isHermitian A χ)
    (regionState_eq_cutMatrix χ)
  refine ⟨(vonNeumannEntropy_le_two_mul_log_traceNorm (cutMatrix A f)
    (regionState_isHermitian A χ) (regionState_eq_cutMatrix χ)
    (trace_regionState_eq_one hχ)).trans hren.ge, ?_⟩
  rw [hren]
  have hnn : 0 ≤ ∑ x, ‖crossing o A T x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases (show 0 ≤ cutNorm A f from apply_nonneg (cutSeminorm X A) f).eq_or_lt with h0 | h0
  · rw [show traceNorm (cutMatrix A f) = 0 from h0.symm, Real.log_zero]
    linarith
  · have h5 := Real.log_le_log h0 h2
    rw [Real.log_exp] at h5
    change 2 * Real.log (cutNorm A f) ≤ _
    linarith

end ProductVacuum

end LGT

end
