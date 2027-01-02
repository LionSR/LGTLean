/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Two integrals over `SU(N)`

The normalized Haar measure of `SU(N)` (`haar`) and the integrals

* `∫ tr (U A) tr (U⁻¹ B) dU = tr (A B) / N` (`integral_trace_mul_trace_inv`), and
* `∫ tr (U²) (tr U)^{N-2} dU = -1` for `N ≥ 2` (`integral_trace_sq`).

*Proof.* Only the left invariance of the measure is used, with diagonal matrices and with the
transpositions of two basis vectors with a sign. For the second integral the matrix
`∫ ∏_k U_{f(k) g(k)} dU` vanishes unless `f` is a permutation and is antisymmetric in it. The trace
in question is its trace against a transposition, that is, minus `∫ det U dU`.

These statements mention no gauge theory and belong in QICLean. They are used in
`LGTLean/Models/DualWeights/NegativeWeight.lean`.
-/

open Matrix MeasureTheory Finset

namespace LGT.DualWeights

variable {N : ℕ}

/-- The gauge group `SU(N)`. -/
abbrev SU (N : ℕ) : Type := specialUnitaryGroup (Fin N) ℂ

/-! ### The Haar measure -/

instance : IsTopologicalGroup (SU N) where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

instance : CompactSpace (SU N) := by
  have hclosed : IsClosed (specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have : (specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        {M | M * star M = 1} ∩ {M | M.det = 1} := by
      ext M
      exact and_congr mem_unitaryGroup_iff Iff.rfl
    rw [this]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  have hbdd : (specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1 :=
    fun M hM i _ j _ ↦ by simpa using entry_norm_bound_of_unitary hM.1 i j
  have hcpt : IsCompact (Set.pi Set.univ fun _ : Fin N ↦
      Set.pi Set.univ fun _ : Fin N ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  exact isCompact_iff_compactSpace.1 (hcpt.of_isClosed_subset hclosed hbdd)

noncomputable instance : MeasurableSpace (SU N) := borel _

instance : BorelSpace (SU N) := ⟨rfl⟩

/-- The normalized Haar measure of `SU(N)`. -/
noncomputable def haar (N : ℕ) : Measure (SU N) := Measure.haarMeasure ⊤

instance : (haar N).IsHaarMeasure := by unfold haar; infer_instance

instance : IsProbabilityMeasure (haar N) := ⟨by
  have h := Measure.haarMeasure_self (G := SU N) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- The Haar measure of the compact group `SU(N)` is right invariant. -/
instance : (haar N).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace ((haar N).map (· * g)) (haar N)
    have h1 : (haar N).map (· * g) Set.univ = 1 := by
      rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have h2 := congrArg (fun ν : Measure (SU N) ↦ ν Set.univ) h
    simp only [h1, Measure.smul_apply, measure_univ] at h2
    rw [h]
    have h3 : Measure.haarScalarFactor ((haar N).map (· * g)) (haar N) = 1 := by
      rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h2
      exact_mod_cast h2.symm
    rw [h3, one_smul]

/-! ### Two families of group elements -/

/-- The diagonal matrix with `z` at `i`, `z⁻¹` at `j` and `1` elsewhere. -/
noncomputable def phase {i j : Fin N} (hij : i ≠ j) (z : Circle) : SU N :=
  ⟨diagonal fun k ↦ if k = i then (z : ℂ) else if k = j then (z⁻¹ : Circle) else 1, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, det_diagonal]
    refine ⟨?_, ?_⟩
    · rw [← diagonal_one]
      congr 1
      funext k
      simp only [Pi.star_apply]
      split_ifs
      · simp [Complex.mul_conj]
      · rw [Complex.star_def, ← Circle.coe_inv_eq_conj, inv_inv, ← Circle.coe_mul,
          inv_mul_cancel, Circle.coe_one]
      · simp
    · rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _
        (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), prod_eq_one]
      · simp [hij.symm]
      · intro k hk
        rw [mem_erase, mem_erase] at hk
        simp [hk.1, hk.2.1]⟩

/-- The transposition of the basis vectors `i, j` with a sign at `i`. -/
noncomputable def signedSwap {i j : Fin N} (hij : i ≠ j) : SU N :=
  ⟨Matrix.of fun a b ↦ if Equiv.swap i j a = b then (if a = i then -1 else 1) else 0, by
    have h : (Matrix.of fun a b ↦ if Equiv.swap i j a = b then (if a = i then (-1 : ℂ) else 1)
        else 0) = diagonal (fun a ↦ if a = i then (-1 : ℂ) else 1) *
          (Equiv.swap i j).permMatrix ℂ := by
      ext a b
      rw [diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      simp [eq_comm]
    rw [h, mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · have hP : (Equiv.swap i j).permMatrix ℂ * ((Equiv.swap i j).permMatrix ℂ)ᴴ = 1 := by
        rw [conjTranspose_permMatrix, Equiv.swap_inv, ← permMatrix_mul, Equiv.swap_mul_self,
          permMatrix_one]
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((Equiv.swap i j).permMatrix ℂ), hP, Matrix.one_mul,
        diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext k
      simp only [Pi.star_apply]
      split_ifs <;> simp
    · rw [det_mul, det_diagonal, det_permutation, Equiv.Perm.sign_swap hij, prod_ite_eq']
      simp⟩

/-- The matrix elements. -/
def entry (U : SU N) (a b : Fin N) : ℂ := (U : Matrix (Fin N) (Fin N) ℂ) a b

theorem entry_phase_mul {i j : Fin N} (hij : i ≠ j) (z : Circle) (U : SU N) (a b : Fin N) :
    entry (phase hij z * U) a b =
      (if a = i then (z : ℂ) else if a = j then (z⁻¹ : Circle) else 1) * entry U a b :=
  diagonal_mul ..

theorem entry_signedSwap_mul {i j : Fin N} (hij : i ≠ j) (U : SU N) (a b : Fin N) :
    entry (signedSwap hij * U) a b =
      (if a = i then -1 else 1) * entry U (Equiv.swap i j a) b := by
  change (∑ c, (if Equiv.swap i j a = c then (if a = i then (-1 : ℂ) else 1) else 0) *
    entry U c b) = _
  simp

theorem entry_inv (U : SU N) (a b : Fin N) : entry U⁻¹ a b = (starRingEnd ℂ) (entry U b a) := rfl

/-! ### The orthogonality relation -/

theorem continuous_entry (a b : Fin N) : Continuous fun U : SU N ↦ entry U a b :=
  continuous_subtype_val.matrix_elem a b

theorem continuous_entry_conj (a b c d : Fin N) :
    Continuous fun U : SU N ↦ entry U a b * (starRingEnd ℂ) (entry U c d) :=
  (continuous_entry a b).mul (Complex.continuous_conj.comp (continuous_entry c d))

theorem integrable_of_continuous {f : SU N → ℂ} (hf : Continuous f) : Integrable f (haar N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem sum_conj_mul (U : SU N) (b d : Fin N) :
    ∑ a, entry U a b * (starRingEnd ℂ) (entry U a d) = if b = d then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp U.2.1) d) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [eq_comm (a := d)] at h
  rw [← h]
  exact sum_congr rfl fun a _ ↦ mul_comm _ _

/-- **Schur orthogonality** for the fundamental representation of `SU(N)`, `N ≥ 2`. -/
theorem integral_entry_mul_conj (hN : 2 ≤ N) (a b c d : Fin N) :
    ∫ U, entry U a b * (starRingEnd ℂ) (entry U c d) ∂haar N =
      if a = c ∧ b = d then (N : ℂ)⁻¹ else 0 := by
  have hoff {a c : Fin N} (hac : a ≠ c) :
      ∫ U, entry U a b * (starRingEnd ℂ) (entry U c d) ∂haar N = 0 := by
    let z : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    have h := integral_mul_left_eq_self (μ := haar N)
      (fun U : SU N ↦ entry U a b * (starRingEnd ℂ) (entry U c d)) (phase hac z)
    have h1 (U : SU N) : entry (phase hac z * U) a b *
        (starRingEnd ℂ) (entry (phase hac z * U) c d) =
          (-1) * (entry U a b * (starRingEnd ℂ) (entry U c d)) := by
      rw [entry_phase_mul, entry_phase_mul, ite_eq_left rfl, ite_eq_right (Ne.symm hac),
        ite_eq_left rfl, map_mul, Circle.coe_inv_eq_conj, Complex.conj_conj]
      change Complex.I * _ * (Complex.I * _) = _
      linear_combination (entry U a b * (starRingEnd ℂ) (entry U c d)) * Complex.I_sq
    simp only [h1] at h
    rw [integral_const_mul] at h
    linear_combination (-(1 / 2 : ℂ)) * h
  have hdiag (a c : Fin N) : ∫ U, entry U a b * (starRingEnd ℂ) (entry U a d) ∂haar N =
      ∫ U, entry U c b * (starRingEnd ℂ) (entry U c d) ∂haar N := by
    by_cases hac : a = c
    · rw [hac]
    rw [← integral_mul_left_eq_self (μ := haar N)
      (fun U : SU N ↦ entry U a b * (starRingEnd ℂ) (entry U a d)) (signedSwap hac)]
    congr 1
    funext U
    rw [entry_signedSwap_mul, entry_signedSwap_mul, ite_eq_left rfl, Equiv.swap_apply_left,
      map_mul, map_neg, map_one]
    ring
  by_cases hac : a = c
  · subst hac
    have hsum : ∑ c : Fin N, ∫ U, entry U c b * (starRingEnd ℂ) (entry U c d) ∂haar N =
        if b = d then 1 else 0 := by
      rw [← integral_finsetSum _ fun c _ ↦ integrable_of_continuous (continuous_entry_conj c b c d)]
      simp only [sum_conj_mul]
      split_ifs <;> simp
    rw [sum_congr rfl fun c _ ↦ hdiag c a, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp only [true_and]
    rw [← mul_right_inj' hN0, hsum]
    split_ifs <;> simp [hN0]
  · rw [hoff hac, ite_eq_right fun h ↦ hac h.1]

/-- **The gluing integral** `∫ tr (U A) tr (U⁻¹ B) dU = tr (A B) / N`. -/
theorem integral_trace_mul_trace_inv (hN : 2 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : SU N, ((U : Matrix (Fin N) (Fin N) ℂ) * A).trace *
      (((U⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) * B).trace ∂haar N =
        (N : ℂ)⁻¹ * (A * B).trace := by
  have h (U : SU N) : ((U : Matrix (Fin N) (Fin N) ℂ) * A).trace *
      (((U⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) * B).trace =
      ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N, (A p.2 p.1 * B q.1 q.2) *
        (entry U p.1 p.2 * (starRingEnd ℂ) (entry U q.1 q.2)) := by
    have h1 : ((U : Matrix (Fin N) (Fin N) ℂ) * A).trace =
        ∑ p : Fin N × Fin N, entry U p.1 p.2 * A p.2 p.1 := by
      rw [Fintype.sum_prod_type]; rfl
    have h2 : (((U⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) * B).trace =
        ∑ q : Fin N × Fin N, (starRingEnd ℂ) (entry U q.1 q.2) * B q.1 q.2 := by
      rw [Fintype.sum_prod_type_right]; rfl
    rw [h1, h2, sum_mul_sum]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring
  have hc (p q : Fin N × Fin N) : Integrable (fun U : SU N ↦ (A p.2 p.1 * B q.1 q.2) *
      (entry U p.1 p.2 * (starRingEnd ℂ) (entry U q.1 q.2))) (haar N) :=
    integrable_of_continuous (continuous_const.mul (continuous_entry_conj _ _ _ _))
  simp only [h]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hc p q]
  have h3 : (A * B).trace = ∑ p : Fin N × Fin N, A p.2 p.1 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type_right]; rfl
  rw [h3, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hc p q, sum_eq_single p]
  · rw [integral_const_mul, integral_entry_mul_conj hN, ite_eq_left ⟨rfl, rfl⟩]
    ring
  · intro q _ hqp
    rw [integral_const_mul, integral_entry_mul_conj hN, ite_eq_right, mul_zero]
    exact fun h ↦ hqp (Prod.ext h.1.symm h.2.symm)
  · simp

/-! ### The integral of `tr (U²) (tr U)^{N-2}` -/

/-- The integral of a product of `N` matrix elements. -/
noncomputable def tensorIntegral (f g : Fin N → Fin N) : ℂ :=
  ∫ U, ∏ k, entry U (f k) (g k) ∂haar N

/-- It vanishes unless the row indices are a permutation. -/
theorem tensorIntegral_eq_zero {f : Fin N → Fin N} (hf : ¬ Function.Surjective f)
    (g : Fin N → Fin N) : tensorIntegral f g = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ k, f k ≠ i := by
    simpa [Function.Surjective] using hf
  have hN : 0 < N := i.pos
  set j := f ⟨0, hN⟩ with hj
  have hij : i ≠ j := (hi _).symm
  set c := (univ.filter fun k ↦ f k = j).card with hc
  have hc0 : 0 < c := card_pos.mpr ⟨⟨0, hN⟩, by simp [hj]⟩
  -- a phase whose power with the multiplicity of `j` is `-1`
  let z : Circle := Circle.exp (Real.pi / c)
  have hz : ((z⁻¹ : Circle) : ℂ) ^ c = -1 := by
    have h1 : (z ^ c : Circle) = Circle.exp Real.pi := by
      rw [← Circle.exp_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      field_simp
    rw [← Circle.coe_pow, inv_pow, h1, ← Circle.exp_neg, Circle.coe_exp]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h := integral_mul_left_eq_self (μ := haar N)
    (fun U : SU N ↦ ∏ k, entry U (f k) (g k)) (phase hij z)
  have h1 (U : SU N) : ∏ k, entry (phase hij z * U) (f k) (g k) =
      (-1) * ∏ k, entry U (f k) (g k) := by
    have h2 (k : Fin N) : entry (phase hij z * U) (f k) (g k) =
        (if f k = j then ((z⁻¹ : Circle) : ℂ) else 1) * entry U (f k) (g k) := by
      rw [entry_phase_mul, ite_eq_right (hi k)]
    simp only [h2]
    rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one, ← hc, hz]
  simp only [h1] at h
  rw [integral_const_mul] at h
  unfold tensorIntegral
  linear_combination (-(1 / 2 : ℂ)) * h

/-- It is antisymmetric in the permutation of the row indices. -/
theorem tensorIntegral_perm (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin N) :
    tensorIntegral σ g = (Equiv.Perm.sign σ : ℂ) * tensorIntegral id g := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [tensorIntegral]
  | swap_mul σ i j hij ih =>
    have h : tensorIntegral (σ : Fin N → Fin N) g =
        -tensorIntegral ((Equiv.swap i j * σ : Equiv.Perm (Fin N)) : Fin N → Fin N) g := by
      unfold tensorIntegral
      rw [← integral_mul_left_eq_self (μ := haar N)
        (fun U : SU N ↦ ∏ k, entry U (σ k) (g k)) (signedSwap hij), ← integral_neg]
      congr 1
      funext U
      simp only [entry_signedSwap_mul]
      rw [prod_mul_distrib, Equiv.prod_comp σ (fun a ↦ if a = i then (-1 : ℂ) else 1),
        prod_ite_eq' univ i, ite_eq_left (mem_univ i), neg_one_mul]
      rfl
    rw [← neg_eq_iff_eq_neg.mpr h, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    push_cast
    ring

/-- **The integral** `∫ tr (U²) (tr U)^{N-2} dU = -1` over `SU(N)`, `N = m + 2`. -/
theorem integral_trace_sq (m : ℕ) : ∫ U : SU (m + 2),
    ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) * U).trace *
      (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).trace ^ m ∂haar (m + 2) = -1 := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
  have h (U : SU (m + 2)) : ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) * U).trace *
      (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).trace ^ m =
        ∑ f : Fin (m + 2) → Fin (m + 2), ∏ k, entry U (f k) (f (τ k)) := by
    have h1 : ((U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) * U).trace =
        ∑ a, ∑ b, entry U a b * entry U b a := rfl
    have h2 : (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).trace ^ m =
        ∑ r : Fin m → Fin (m + 2), ∏ k, entry U (r k) (r k) := by
      rw [← Fintype.prod_sum fun (_ : Fin m) j ↦ entry U j j, prod_const, card_univ,
        Fintype.card_fin]
      rfl
    rw [h1, h2, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 2) ↦ Fin (m + 2)),
      Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin (m + 2)),
      Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    have h3 (k : Fin m) : τ k.succ.succ = k.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ h))
    have h4 : τ 0 = Fin.succ 0 := Equiv.swap_apply_left _ _
    have h5 : τ (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
    simp only [h3, h4, h5]
    rfl
  have hc (f g : Fin (m + 2) → Fin (m + 2)) :
      Integrable (fun U ↦ ∏ k, entry U (f k) (g k)) (haar (m + 2)) :=
    integrable_of_continuous (continuous_finsetProd _ fun k _ ↦ continuous_entry _ _)
  simp only [h]
  rw [integral_finsetSum _ fun f _ ↦ hc f fun k ↦ f (τ k)]
  change ∑ f : Fin (m + 2) → Fin (m + 2), tensorIntegral f (f ∘ τ) = -1
  have h1 : ∑ f : Fin (m + 2) → Fin (m + 2), tensorIntegral f (f ∘ τ) =
      ∑ σ : Equiv.Perm (Fin (m + 2)), tensorIntegral (σ : Fin (m + 2) → Fin (m + 2)) (σ ∘ τ) := by
    symm
    refine sum_of_injOn (fun σ : Equiv.Perm (Fin (m + 2)) ↦ (σ : Fin (m + 2) → Fin (m + 2)))
      (fun σ _ σ' _ h ↦ DFunLike.coe_injective h) (fun _ _ ↦ mem_coe.mpr (mem_univ _)) ?_ ?_
    · intro f _ hf
      refine tensorIntegral_eq_zero (fun hs ↦ hf ?_) _
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_surjective.mpr hs |>.bijective_of_finite),
        by simp, rfl⟩
    · intro σ _; rfl
  rw [h1]
  simp only [tensorIntegral_perm _ (_ ∘ _)]
  have h2 : ∑ σ : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign σ : ℂ) *
      tensorIntegral id ((σ : Fin (m + 2) → Fin (m + 2)) ∘ τ) =
        -∑ ρ : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign ρ : ℂ) *
          tensorIntegral id (ρ : Fin (m + 2) → Fin (m + 2)) := by
    rw [← sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight τ) fun σ ↦
      (Equiv.Perm.sign σ : ℂ) * tensorIntegral id ((σ : Fin (m + 2) → Fin (m + 2)) ∘ τ)]
    refine sum_congr rfl fun σ _ ↦ ?_
    have h3 : ((σ * τ : Equiv.Perm (Fin (m + 2))) : Fin (m + 2) → Fin (m + 2)) ∘ τ = σ := by
      funext k; simp [τ]
    rw [Equiv.coe_mulRight, h3, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp)]
    push_cast
    ring
  have h4 : ∑ ρ : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign ρ : ℂ) *
      tensorIntegral id (ρ : Fin (m + 2) → Fin (m + 2)) = 1 := by
    unfold tensorIntegral
    simp only [← integral_const_mul]
    rw [← integral_finsetSum (f := fun (ρ : Equiv.Perm (Fin (m + 2))) (U : SU (m + 2)) ↦
      (Equiv.Perm.sign ρ : ℂ) * ∏ k, entry U (id k) (ρ k)) _
      fun ρ _ ↦ (hc id ρ).const_mul _]
    have h5 (U : SU (m + 2)) : ∑ ρ : Equiv.Perm (Fin (m + 2)), (Equiv.Perm.sign ρ : ℂ) *
        ∏ k, entry U (id k) (ρ k) = 1 := by
      have h6 := U.2.2
      change (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).det = 1 at h6
      rw [← h6, ← det_transpose, det_apply']
      rfl
    simp only [h5]
    simp
  rw [h2, h4]

end LGT.DualWeights
