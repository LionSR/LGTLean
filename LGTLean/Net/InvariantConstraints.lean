/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Filter.FilterLocality

/-!
# Positive constraints from a gap on an invariant subspace

Let `H = ∑ᵢ hᵢ` with Hermitian terms of norm at most `J`, let `Ω` be a unit vector with
`H Ω = E₀ Ω`, and let `P` be an orthogonal projection that commutes with all `hᵢ`, with `P Ω = Ω`.
QICLean's `SpectralFilter.positive_replacement` constructs positive operators `kᵢ ≤ 1` with
`kᵢ Ω = 0` and `∑ᵢ kᵢ ≥ (Δ / c) (1 - |Ω⟩⟨Ω|)` from a gap `Δ` of `H` on all states. Here **the gap is
assumed on the range of `P` only**. In a gauge theory `P` is the projection onto the
gauge-invariant states, and `H` may have energies below `E₀` on the other states.

The same operators `kᵢ` still annihilate `Ω` and commute with `P`, and their sum has the gap on the
range of `P` (`SpectralFilter.positive_replacement_of_commute`). If `R` is an operator with `1 - P
≤ R`, then `∑ᵢ kᵢ + R ≥ min (Δ / c) 1 · (1 - |Ω⟩⟨Ω|)` **on all states**
(`SpectralFilter.smul_one_sub_le_sum_add`). For the Gauss law one takes `R = ∑_v (1 - P_v)`, a sum
of strictly local operators. The energy of the other states does not enter the constants, since the
`kᵢ` are positive.

*Proof.* The filtered term is an integral over the evolution of `hᵢ` under `H`. As `1 - P` commutes
with `H` and `hᵢ`, the evolution is the same for `H + λ (1 - P)`, which has the gap `Δ` on all
states for large `λ`.

The statements mention no gauge theory and belong in QICLean, where the first contains
`SpectralFilter.positive_replacement` as the case `P = 1`.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

noncomputable section

namespace SpectralFilter

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution of an operator does not see a part of the Hamiltonian that commutes with the rest
and with the operator. -/
theorem hermitianUnitaryPath_add_conj {H Q A : Matrix n n ℂ} (hHQ : Commute H Q)
    (hAQ : Commute A Q) (t : ℝ) :
    hermitianUnitaryPath (H + Q) t * A * hermitianUnitaryPath (H + Q) (-t) =
      hermitianUnitaryPath H t * A * hermitianUnitaryPath H (-t) := by
  have h1 (s : ℝ) : hermitianUnitaryPath (H + Q) s =
      hermitianUnitaryPath H s * hermitianUnitaryPath Q s := by
    rw [hermitianUnitaryPath, smul_add, smul_add, Matrix.exp_add_of_commute]
    · rfl
    · exact ((hHQ.smul_left _).smul_right _).smul_left _ |>.smul_right _
  have h2 : Commute A (hermitianUnitaryPath Q t) :=
    ((hAQ.smul_right Complex.I).smul_right t).exp_right
  have h3 : Commute (hermitianUnitaryPath H (-t)) (hermitianUnitaryPath Q (-t)) :=
    (((hHQ.smul_left _).smul_right _).smul_left _ |>.smul_right _).exp
  have h4 : hermitianUnitaryPath Q t * hermitianUnitaryPath Q (-t) = 1 :=
    hermitianUnitaryPath_mul_neg Q t
  calc _ = hermitianUnitaryPath H t * (hermitianUnitaryPath Q t * A) *
        (hermitianUnitaryPath H (-t) * hermitianUnitaryPath Q (-t)) := by
          rw [h1, h1]; simp only [Matrix.mul_assoc]
    _ = hermitianUnitaryPath H t * (A * hermitianUnitaryPath Q t) *
        (hermitianUnitaryPath Q (-t) * hermitianUnitaryPath H (-t)) := by rw [h2.eq, h3.eq]
    _ = hermitianUnitaryPath H t * A * (hermitianUnitaryPath Q t * hermitianUnitaryPath Q (-t)) *
        hermitianUnitaryPath H (-t) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4, Matrix.mul_one]

theorem filterIntegral_add_of_commute {H Q A : Matrix n n ℂ} (hHQ : Commute H Q)
    (hAQ : Commute A Q) (p : ℕ) (δ : ℝ) :
    filterIntegral p δ (H + Q) A = filterIntegral p δ H A := by
  unfold filterIntegral
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    simp only [hermitianUnitaryPath_add_conj hHQ hAQ t])

/-- The filtered term commutes with what commutes with the Hamiltonian and the term. -/
theorem commute_filterIntegral {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {H Q A : Matrix n n ℂ}
    (hH : H.IsHermitian) (hHQ : Commute H Q) (hAQ : Commute A Q) :
    Commute (filterIntegral p δ H A) Q := by
  have hint := integrable_filterIntegrand hp hδ hH A
  have h1 (s : ℝ) : Commute (hermitianUnitaryPath H s) Q :=
    ((hHQ.smul_left Complex.I).smul_left s).exp_left
  have h2 := (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ Q)).integral_comp_comm hint
  have h3 := (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ Q)).integral_comp_comm hint
  change filterIntegral p δ H A * Q = Q * filterIntegral p δ H A
  refine h2.symm.trans (Eq.trans ?_ h3)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change (spectralKernel p δ t : ℂ) •
      (hermitianUnitaryPath H t * A * hermitianUnitaryPath H (-t)) * Q =
    Q * ((spectralKernel p δ t : ℂ) •
      (hermitianUnitaryPath H t * A * hermitianUnitaryPath H (-t)))
  rw [Matrix.smul_mul, Matrix.mul_smul, (((h1 t).mul_left hAQ).mul_left (h1 (-t))).eq]

variable {H P : Matrix n n ℂ} {Ω : EuclideanSpace ℂ n}

/-- The parts of a Hermitian operator on the range of a projection that commutes with it, and on
its complement. -/
theorem eq_add_of_commute (hP2 : P * P = P) {A : Matrix n n ℂ} (hA : Commute A P) :
    A = P * A * P + (1 - P) * A * (1 - P) := by
  have h1 : P * A * P = A * P := by rw [← hA.eq, Matrix.mul_assoc, hP2]
  have h2 : (1 - P) * A * (1 - P) = A - A * P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← hA.eq, Matrix.sub_mul,
      Matrix.mul_assoc A P P, hP2, sub_self, sub_zero]
  rw [h1, h2, add_sub_cancel]

theorem posSemidef_add_norm_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A + (‖A‖ : ℂ) • 1).PosSemidef := by
  have h2 := IsSelfAdjoint.neg_algebraMap_norm_le_self A hA.isSelfAdjoint
  rw [Matrix.le_iff, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h2
  exact h2

/-- **A gap on the range of `P` is a gap of `H + λ (1 - P)` on all states**, for some `λ`. -/
theorem exists_posSemidef_gap (hP : P.IsHermitian) (hP2 : P * P = P) (hH : H.IsHermitian)
    (hHP : Commute H P) (hPΩ : P *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω) {E₀ Δ : ℝ}
    (hgap : (P * (H - (E₀ : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) * P).PosSemidef) :
    ∃ l : ℝ, (H + (l : ℂ) • (1 - P) - (E₀ : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef := by
  set ω := WithLp.ofLp Ω
  set A := H - (E₀ : ℂ) • 1 - (Δ : ℂ) • (1 - vecMulVec ω (star ω)) with hA
  have hωP : star ω ᵥ* P = star ω := by
    have := congrArg star hPΩ
    rwa [star_mulVec, hP.eq] at this
  have hW : Commute (vecMulVec ω (star ω)) P := by
    change _ * _ = _ * _
    rw [vecMulVec_mul, hωP, mul_vecMulVec, hPΩ]
  have hAP : Commute A P := ((hHP.sub_left ((Commute.one_left P).smul_left _)).sub_left
    (((Commute.one_left P).sub_left hW).smul_left _))
  have hAh : A.IsHermitian := by
    refine (hH.sub ?_).sub ?_
    · exact isHermitian_one.smul (by simp [IsSelfAdjoint])
    · exact (isHermitian_one.sub (posSemidef_vecMulVec_self_star ω).isHermitian).smul
        (by simp [IsSelfAdjoint])
  refine ⟨‖A‖, ?_⟩
  have h1 := posSemidef_add_norm_smul hAh
  have h2 := h1.conjTranspose_mul_mul_same (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hP.eq] at h2
  convert hgap.add h2 using 1
  have h3 : (1 - P) * (A + (‖A‖ : ℂ) • 1) * (1 - P) =
      (1 - P) * A * (1 - P) + (‖A‖ : ℂ) • (1 - P) := by
    have h4 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, sub_zero]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h4]
  rw [h3, ← add_assoc, ← eq_add_of_commute hP2 hAP, hA]
  abel

/-- **The positive constraints from a gap on the range of `P`.** Let `H = ∑ᵢ hᵢ` with Hermitian
terms of norm at most `J`, a unit vector `Ω` with `H Ω = E₀ Ω`, and a projection `P` that
commutes with every `hᵢ`, with `P Ω = Ω`. Let `H` have the gap `Δ` on the range of `P`. The
constraints of `SpectralFilter.positive_replacement` are positive and at most one, annihilate `Ω`
and commute with `P`, and their sum is at least `(H - E₀) / c`. -/
theorem positive_replacement_of_commute {p : ℕ} (hp : 1 ≤ p) {Δ E₀ J : ℝ} (hΔ : 0 < Δ)
    (hΩ : ‖Ω‖ = 1) (hHΩ : H *ᵥ WithLp.ofLp Ω = (E₀ : ℂ) • WithLp.ofLp Ω) (hP : P.IsHermitian)
    (hP2 : P * P = P) (hPΩ : P *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω)
    (hgap : (P * (H - (E₀ : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) * P).PosSemidef)
    {ι : Type*} [Fintype ι] (h : ι → Matrix n n ℂ) (hh : ∀ i, (h i).IsHermitian)
    (hJ : ∀ i, ‖h i‖ ≤ J) (hsum : ∑ i, h i = H) (hcomm : ∀ i, Commute (h i) P) :
    let c := positiveNormalization p (Δ / 2) J
    let k := fun i ↦ positiveConstraint c (centeredFilter p (Δ / 2) H Ω (h i))
    (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0 ∧ Commute (k i) P) ∧
      c⁻¹ • (H - (E₀ : ℂ) • 1) ≤ ∑ i, k i := by
  intro c k
  have hH : H.IsHermitian := by
    rw [← hsum, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hh i
  have hHP : Commute H P := hsum ▸ Commute.sum_left _ _ _ fun i _ ↦ hcomm i
  have hδ : 0 < Δ / 2 := half_pos hΔ
  have hc : 0 < c := positiveNormalization_pos p (Δ / 2) J
  have hMh (i) : (centeredFilter p (Δ / 2) H Ω (h i)).IsHermitian :=
    isHermitian_centeredFilter p _ hH Ω (hh i)
  have hMn (i) : ‖centeredFilter p (Δ / 2) H Ω (h i)‖ ≤ c := by
    refine (norm_centeredFilter_le hp hδ hH hΩ (h i)).trans ?_
    exact (mul_le_mul_of_nonneg_right (hJ i)
      (add_nonneg (filterL1_nonneg _ _) zero_le_one)).trans (le_max_right _ _)
  -- the filtered terms annihilate `Ω`
  obtain ⟨l, hl⟩ := exists_posSemidef_gap hP hP2 hH hHP hPΩ hgap
  have hQ {A : Matrix n n ℂ} (hA : Commute A P) : Commute A ((l : ℂ) • (1 - P)) :=
    ((Commute.one_right A).sub_right hA).smul_right _
  have hM0 (i) : centeredFilter p (Δ / 2) H Ω (h i) *ᵥ WithLp.ofLp Ω = 0 := by
    have h1 := centeredFilter_mulVec_eq_zero hp hδ (half_le_self hΔ.le)
      (H := H + (l : ℂ) • (1 - P)) (hH.add ((isHermitian_one.sub hP).smul
        (by simp [IsSelfAdjoint]))) hΩ (E₀ := E₀)
      (by rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPΩ,
        sub_self, smul_zero, add_zero, hHΩ]) hl (h i)
    rwa [centeredFilter, filterIntegral_add_of_commute (hQ hHP) (hQ (hcomm i))] at h1
  refine ⟨fun i ↦ ⟨positiveConstraint_nonneg hc.le _, positiveConstraint_le_one hc (hMn i),
    positiveConstraint_mulVec_eq_zero c (hMh i) (hM0 i), ?_⟩, ?_⟩
  · have h1 : Commute (centeredFilter p (Δ / 2) H Ω (h i)) P :=
      (commute_filterIntegral hp hδ hH hHP (hcomm i)).sub_left ((Commute.one_left P).smul_left _)
    refine Commute.smul_left (Commute.cfcAbs_left h1 ?_) _
    rwa [star_eq_conjTranspose, hP.eq]
  · rw [← sum_centeredFilter hp hδ hH hΩ hHΩ Finset.univ h hsum, Finset.smul_sum]
    exact Finset.sum_le_sum fun i _ ↦ smul_le_positiveConstraint hc.le (hMh i)

/-- **From the range of `P` to all states.** Let `S ≥ 0` commute with `P`, let `S ≥ c⁻¹ (H - E₀)`
with a gap `Δ` of `H` on the range of `P`, and let `1 - P ≤ R`. Then
`S + R ≥ min (Δ / c) 1 · (1 - |Ω⟩⟨Ω|)` on all states. -/
theorem smul_one_sub_le_sum_add (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPΩ : P *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω) (hΩ : ‖Ω‖ = 1) {E₀ Δ c : ℝ} (hc : 0 < c)
    (hgap : (P * (H - (E₀ : ℂ) • 1 - (Δ : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) * P).PosSemidef)
    {S R : Matrix n n ℂ} (hS : 0 ≤ S) (hSP : Commute S P) (hle : c⁻¹ • (H - (E₀ : ℂ) • 1) ≤ S)
    (hR : 1 - P ≤ R) :
    ((min (Δ / c) 1 : ℝ) : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ S + R := by
  set ω := WithLp.ofLp Ω
  set W := 1 - vecMulVec ω (star ω) with hW
  have hωP : star ω ᵥ* P = star ω := by
    have := congrArg star hPΩ
    rwa [star_mulVec, hP.eq] at this
  have hWh : W.IsHermitian := isHermitian_one.sub (posSemidef_vecMulVec_self_star ω).isHermitian
  have hWP : W * P = P * W := by
    rw [hW, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul, hωP, mul_vecMulVec, hPΩ,
      Matrix.one_mul, Matrix.mul_one]
  have hW0 : W.PosSemidef := by
    have h1 : star ω ⬝ᵥ ω = 1 := EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hΩ
    have h2 : W * W = W := by
      rw [hW, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        vecMulVec_mul_vecMulVec, h1, one_smul, sub_self, sub_zero]
    have h3 := posSemidef_conjTranspose_mul_self W
    rwa [hWh.eq, h2] at h3
  -- the parts of `W`
  have hWsplit : W = P * W * P + (1 - P) := by
    have h1 : (1 - P) * W * (1 - P) = 1 - P := by
      have h2 : (1 - P) * W = 1 - P := by
        rw [hW, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          hPΩ, sub_self, zero_vecMulVec, sub_zero]
      rw [h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self,
        sub_zero]
    conv_lhs => rw [eq_add_of_commute hP2 hWP, h1]
  set g := min (Δ / c) 1 with hg
  have hPW := hW0.conjTranspose_mul_mul_same P
  rw [hP.eq] at hPW
  have hQ0 : (1 - P).PosSemidef := by
    have h3 := posSemidef_conjTranspose_mul_self (1 - P)
    rwa [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, sub_zero] at h3
  have hreal {x : ℝ} (hx : 0 ≤ x) : (0 : ℂ) ≤ x := Complex.zero_le_real.2 hx
  -- the range of `P`
  have h1 : (P * S * P - ((Δ / c : ℝ) : ℂ) • (P * W * P)).PosSemidef := by
    have h2 := (Matrix.le_iff.1 hle).conjTranspose_mul_mul_same P
    rw [hP.eq] at h2
    have h3 := hgap.smul (hreal (inv_nonneg.2 hc.le))
    convert h2.add h3 using 1
    have h4 : c⁻¹ • (H - (E₀ : ℂ) • (1 : Matrix n n ℂ)) =
        ((c⁻¹ : ℝ) : ℂ) • (H - (E₀ : ℂ) • 1) := (Complex.coe_smul _ _).symm
    rw [h4]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_smul, div_eq_inv_mul, Complex.ofReal_mul]
    abel
  -- the complement
  have h5 : ((1 - P) * S * (1 - P)).PosSemidef := by
    have := (Matrix.nonneg_iff_posSemidef.1 hS).conjTranspose_mul_mul_same (1 - P)
    rwa [conjTranspose_sub, conjTranspose_one, hP.eq] at this
  rw [Matrix.le_iff] at hR ⊢
  have h6 := hPW.smul (hreal (sub_nonneg.2 (min_le_left (Δ / c) 1)))
  have h7 := hQ0.smul (hreal (sub_nonneg.2 (min_le_right (Δ / c) 1)))
  convert (((h1.add h5).add hR).add h6).add h7 using 1
  conv_lhs => rw [eq_add_of_commute hP2 hSP, hWsplit]
  rw [← hg]
  push_cast
  simp only [smul_add, sub_smul, one_smul]
  abel

/-! ### The projection onto the common range -/

/-- **Commuting projections.** For commuting orthogonal projections `P v` there is an orthogonal
projection `P`, their product, that commutes with everything that commutes with all `P v`, projects
onto the vectors that all `P v` fix, and satisfies `1 - P ≤ ∑_v (1 - P v)`. -/
theorem exists_projection_of_commute {V : Type*} (s : Finset V) {Pv : V → Matrix n n ℂ}
    (hP : ∀ v, (Pv v).IsHermitian) (hP2 : ∀ v, Pv v * Pv v = Pv v)
    (hcomm : ∀ v w, Commute (Pv v) (Pv w)) :
    ∃ P : Matrix n n ℂ, P.IsHermitian ∧ P * P = P ∧
      (∀ A, (∀ v ∈ s, Commute A (Pv v)) → Commute A P) ∧
      (∀ ω : n → ℂ, (∀ v ∈ s, Pv v *ᵥ ω = ω) → P *ᵥ ω = ω) ∧ (∀ v ∈ s, Pv v * P = P) ∧
      1 - P ≤ ∑ v ∈ s, (1 - Pv v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, isHermitian_one, Matrix.one_mul 1, fun A _ ↦ Commute.one_right A,
      fun ω _ ↦ Matrix.one_mulVec ω, by simp, by simp⟩
  | insert v s hv ih =>
    obtain ⟨P, h1, h2, h3, h4, h4', h5⟩ := ih
    have h6 : Commute (Pv v) P := h3 _ fun w _ ↦ hcomm v w
    refine ⟨Pv v * P, ?_, ?_, fun A hA ↦ ?_, fun ω hω ↦ ?_, fun w hw ↦ ?_, ?_⟩
    · rw [IsHermitian, conjTranspose_mul, h1.eq, (hP v).eq, h6.eq]
    · calc Pv v * P * (Pv v * P) = Pv v * (P * Pv v) * P := by simp only [Matrix.mul_assoc]
        _ = Pv v * (Pv v * P) * P := by rw [h6.eq]
        _ = Pv v * Pv v * (P * P) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP2, h2]
    · exact (hA v (Finset.mem_insert_self v s)).mul_right
        (h3 A fun w hw ↦ hA w (Finset.mem_insert_of_mem hw))
    · rw [← Matrix.mulVec_mulVec, h4 ω fun w hw ↦ hω w (Finset.mem_insert_of_mem hw),
        hω v (Finset.mem_insert_self v s)]
    · rw [← Matrix.mul_assoc]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [hP2]
      · rw [(hcomm w v).eq, Matrix.mul_assoc, h4' w hw]
    · rw [Finset.sum_insert hv]
      -- `1 - P_v P = (1 - P) + P (1 - P_v) P`
      have h7 : ((1 - Pv v)).PosSemidef := by
        have h8 := posSemidef_conjTranspose_mul_self (1 - Pv v)
        rwa [conjTranspose_sub, conjTranspose_one, (hP v).eq, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, sub_zero] at h8
      have h9 : Commute (1 - Pv v) P := (Commute.one_left P).sub_left h6
      have h10 := h7.conjTranspose_mul_mul_same (1 - P)
      rw [conjTranspose_sub, conjTranspose_one, h1.eq] at h10
      rw [Matrix.le_iff] at h5 ⊢
      convert h5.add h10 using 1
      have h11 := eq_add_of_commute h2 h9
      have h12 : P * (1 - Pv v) * P = P - Pv v * P := by
        rw [← h9.eq, Matrix.mul_assoc, h2, Matrix.sub_mul, Matrix.one_mul]
      rw [h12] at h11
      rw [← sub_eq_iff_eq_add'.2 h11]
      abel

end SpectralFilter

end
