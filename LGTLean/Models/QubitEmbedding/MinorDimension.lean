/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QubitEmbedding.MinorAction
import LGTLean.Realization.RepresentativeFunctionsCutoff

/-!
# The dimension of the space of minors

The space `H_Q` of the matrix elements of `1, N, ⋀²N, …, ⋀^{N-1}N` has dimension
`binom(2N, N) - 1` (`LGT.QubitEmbedding.finrank_minorSpace`): the minors with increasing rows and
columns are orthogonal in `L²(SU(N))` and nonzero. They are orthogonal because the diagonal
generators `E_{pp}` act on `M(I; J)` with the eigenvalue `k/N` or `k/N - 1` according to whether `p`
belongs to the rows, and similarly from the right for the columns. They are nonzero because the
projected link variables carry a minor with distinct rows and distinct columns to one of size `N`,
which is `± 1`.
-/

open Matrix ManyBody MeasureTheory Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

open RepFunctions

variable {N k : ℕ}

/-- The defining representation of `SU(N)`. -/
local notation "𝐃" => specialUnitaryHom (Fin N)

theorem isHermitian_tracelessUnit (p : Fin N) : (tracelessUnit p p).val.IsHermitian := by
  ext a c
  rw [conjTranspose_apply, tracelessUnit_val, tracelessUnit_val]
  by_cases h : a = c
  · subst h
    by_cases hp : p = a <;> simp [hp]
  · have h' : c ≠ a := Ne.symm h
    by_cases hp : p = a
    · subst hp
      simp [h, h']
    · simp [hp, h, h']

/-! ### The weights -/

/-- The left weight of a minor. -/
theorem leftGen_tracelessUnit_self_tupleMinor (p : Fin N) (I J : Fin k → Fin N) :
    leftGen 𝐃 (tracelessUnit p p) (tupleMinor I J) =
      ((k * (N : ℝ)⁻¹ - (Finset.univ.filter fun a ↦ p = I a).card : ℝ) : ℂ) • tupleMinor I J := by
  have h : ∀ a, (if p = I a then tupleMinor (Function.update I a p) J else 0) =
      (if p = I a then (1 : ℂ) else 0) • tupleMinor I J := fun a ↦ by
    by_cases hp : p = I a
    · rw [ite_eq_left hp, ite_eq_left hp, hp, Function.update_eq_self, one_smul]
    · rw [ite_eq_right hp, ite_eq_right hp, zero_smul]
  rw [leftGen_tracelessUnit_tupleMinor, ite_eq_left rfl, Finset.sum_congr rfl fun a _ ↦ h a,
    ← Finset.sum_smul, Finset.sum_boole, ← sub_smul]
  push_cast
  rfl

private theorem rightGen_prod (p : Fin N) (I J : Fin k → Fin N) :
    rightGen 𝐃 (tracelessUnit p p) (∏ a, coeff 𝐃 (I a) (J a)) =
      ((∑ a, (if p = J a then (1 : ℂ) else 0)) - k * (N : ℂ)⁻¹) •
        ∏ a, coeff 𝐃 (I a) (J a) := by
  have h1 : ∀ i j : Fin N, rightGen 𝐃 (tracelessUnit p p) (coeff 𝐃 i j) =
      ((if p = j then (1 : ℂ) else 0) - (N : ℂ)⁻¹) • coeff 𝐃 i j := by
    intro i j
    rw [rightGen_coeff, Finset.sum_eq_single j]
    · rw [tracelessUnit_val]
      simp
    · intro c _ hc
      rw [tracelessUnit_val]
      by_cases hp : p = c
      · subst hp
        simp [hc]
      · simp [hp, hc]
    · simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, rightGen_mul, ih (fun a ↦ I a.succ) (fun a ↦ J a.succ), h1,
      Fin.sum_univ_succ, mul_smul_comm, mul_smul_comm, mul_comm (∏ _, _)]
    push_cast
    module

/-- The right weight of a minor. -/
theorem rightGen_tracelessUnit_self_tupleMinor (p : Fin N) (I J : Fin k → Fin N) :
    rightGen 𝐃 (tracelessUnit p p) (tupleMinor I J) =
      (((Finset.univ.filter fun a ↦ p = J a).card - k * (N : ℝ)⁻¹ : ℝ) : ℂ) •
        tupleMinor I J := by
  have h : tupleMinor I J =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ a, coeff 𝐃 (I (σ a)) (J a) := by
    rw [tupleMinor, det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Int.cast_smul_eq_zsmul]
    rfl
  rw [h, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, rightGen_prod p (fun a ↦ I (σ a)) J, smul_comm, Finset.sum_boole]
  push_cast
  rfl

section Measure

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The inner product `∫ conj f h dg`. -/
local notation "𝐈" => haarInner μ (continuous_specialUnitaryHom (n := Fin N))
  specialUnitaryHom_mem_unitaryGroup

omit [μ.IsMulLeftInvariant] in
private theorem eq_zero_of_eigen {A : Module.End ℂ (Space 𝐃)}
    (hA : ∀ f h, 𝐈 (A f) h = 𝐈 f (A h)) {f h : Space 𝐃} {a b : ℝ} (hf : A f = (a : ℂ) • f)
    (hh : A h = (b : ℂ) • h) (hab : a ≠ b) : 𝐈 f h = 0 := by
  have h1 := hA f h
  rw [hf, hh, haarInner, haarInner, conj_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    Complex.star_def, Complex.conj_ofReal] at h1
  change (a : ℂ) * 𝐈 f h = (b : ℂ) * 𝐈 f h at h1
  have h2 : ((a - b : ℝ) : ℂ) * 𝐈 f h = 0 := by
    push_cast
    linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hab))

/-- Minors of the same size with different sets of rows are orthogonal. -/
theorem haarInner_tupleMinor_left {I I' : Fin k → Fin N} (J J' : Fin k → Fin N) {p : Fin N}
    (h : (Finset.univ.filter fun a ↦ p = I a).card ≠
      (Finset.univ.filter fun a ↦ p = I' a).card) :
    𝐈 (tupleMinor I J) (tupleMinor I' J') = 0 :=
  eq_zero_of_eigen μ (haarInner_leftGen μ _ _ (isHermitian_tracelessUnit p))
    (leftGen_tracelessUnit_self_tupleMinor p I J) (leftGen_tracelessUnit_self_tupleMinor p I' J')
    fun h' ↦ h (by exact_mod_cast sub_right_injective h')

omit [μ.IsMulLeftInvariant] in
/-- Minors of the same size with different sets of columns are orthogonal. -/
theorem haarInner_tupleMinor_right [μ.IsMulRightInvariant] (I I' : Fin k → Fin N)
    {J J' : Fin k → Fin N} {p : Fin N} (h : (Finset.univ.filter fun a ↦ p = J a).card ≠
      (Finset.univ.filter fun a ↦ p = J' a).card) :
    𝐈 (tupleMinor I J) (tupleMinor I' J') = 0 :=
  eq_zero_of_eigen μ (haarInner_rightGen μ _ _ (isHermitian_tracelessUnit p))
    (rightGen_tracelessUnit_self_tupleMinor p I J) (rightGen_tracelessUnit_self_tupleMinor p I' J')
    fun h' ↦ h (by exact_mod_cast sub_left_injective h')

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
private theorem card_emb (I : CompoundIndex N k) (p : Fin N) :
    (Finset.univ.filter fun a ↦ p = compoundEmb I a).card = if p ∈ I.val then 1 else 0 := by
  have hr : p ∈ I.val ↔ ∃ a, compoundEmb I a = p := by
    have := Finset.range_orderEmbOfFin I.val I.property
    rw [← Finset.mem_coe, ← this]
    rfl
  split_ifs with h
  · obtain ⟨a, rfl⟩ := hr.1 h
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext b
    simp [eq_comm]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun a _ ha ↦ h (hr.2 ⟨a, ha.symm⟩)

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
private theorem exists_card_ne {I I' : CompoundIndex N k} (h : I ≠ I') :
    ∃ p, (Finset.univ.filter fun a ↦ p = compoundEmb I a).card ≠
      (Finset.univ.filter fun a ↦ p = compoundEmb I' a).card := by
  obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ I.val ↔ p ∈ I'.val) := by
    by_contra! h'
    exact h (Subtype.ext (Finset.ext h'))
  refine ⟨p, ?_⟩
  rw [card_emb, card_emb]
  by_cases h1 : p ∈ I.val <;> by_cases h2 : p ∈ I'.val <;> simp_all

/-- **Different minors are orthogonal.** -/
theorem haarInner_minor [μ.IsMulRightInvariant] {p q : MinorIndex N} (h : p ≠ q) :
    𝐈 (minor p.2.1 p.2.2) (minor q.2.1 q.2.2) = 0 := by
  obtain ⟨k, I, J⟩ := p
  obtain ⟨l, I', J'⟩ := q
  by_cases hkl : k = l
  · subst hkl
    by_cases hI : I = I'
    · have hJ : J ≠ J' := fun hJ ↦ h (by rw [hI, hJ])
      obtain ⟨p, hp⟩ := exists_card_ne hJ
      exact haarInner_tupleMinor_right μ _ _ hp
    · obtain ⟨p, hp⟩ := exists_card_ne hI
      exact haarInner_tupleMinor_left μ _ _ hp
  · exact (hasLevel_tupleMinor (compoundEmb I) (compoundEmb J)).haarInner_eq_zero μ
      (hasLevel_tupleMinor (compoundEmb I') (compoundEmb J')) k.isLt l.isLt.le
      (fun h ↦ hkl (Fin.ext h)) (fun h ↦ by have := l.isLt; omega)

variable [μ.IsOpenPosMeasure]

include μ in
/-- **A minor with distinct rows and distinct columns is not zero.** -/
theorem tupleMinor_ne_zero_aux (m : ℕ) : ∀ {k : ℕ}, k + m = N → ∀ {I J : Fin k → Fin N},
    Function.Injective I → Function.Injective J → tupleMinor I J ≠ 0 := by
  induction m with
  | zero =>
    intro k hk I J hI hJ h
    obtain rfl : k = N := by omega
    obtain ⟨s, hs⟩ := tupleMinor_eq_sign hI hJ
    have h1 := congrArg (fun f ↦ f.val 1) (hs.symm.trans h)
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h1
  | succ m ih =>
    intro k hk I J hI hJ h
    have hex : ∀ {I : Fin k → Fin N}, ∃ i, i ∉ Set.range I := by
      intro I
      by_contra! hall
      have := Fintype.card_le_of_surjective I hall
      rw [Fintype.card_fin, Fintype.card_fin] at this
      omega
    obtain ⟨i, hi⟩ := hex (I := I)
    obtain ⟨j, hj⟩ := hex (I := J)
    have h1 := compress_linkU_tupleMinor μ (by omega : k + 1 ≤ N) i j I J
    have h2 : (⟨tupleMinor I J, tupleMinor_mem (by omega) (by omega) I J⟩ : minorSpace N) = 0 :=
      Subtype.ext h
    rw [h2, map_zero, Submodule.coe_zero] at h1
    refine ih (by omega) (Fin.cons_injective_iff.2 ⟨hi, hI⟩) (Fin.cons_injective_iff.2 ⟨hj, hJ⟩)
      ((smul_eq_zero.1 h1.symm).resolve_left ?_)
    exact inv_ne_zero (Nat.cast_ne_zero.2 k.succ_ne_zero)

include μ in
theorem linearIndependent_minor_aux [μ.IsMulRightInvariant] :
    LinearIndependent ℂ fun p : MinorIndex N ↦ minor p.2.1 p.2.2 := by
  refine Fintype.linearIndependent_iff.2 fun c hc p ↦ ?_
  have h1 : 𝐈 (minor p.2.1 p.2.2) (∑ q, c q • minor q.2.1 q.2.2) =
      c p * 𝐈 (minor p.2.1 p.2.2) (minor p.2.1 p.2.2) := by
    rw [haarInner_sum_right, Finset.sum_eq_single p]
    · rw [haarInner, mul_smul_comm, map_smul]
      rfl
    · intro q _ hq
      rw [haarInner, mul_smul_comm, map_smul]
      change c q * 𝐈 _ _ = 0
      rw [haarInner_minor μ hq.symm, mul_zero]
    · simp
  rw [hc, haarInner, mul_zero, map_zero] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_right fun h ↦ ?_
  exact tupleMinor_ne_zero_aux μ (N - p.1) (by have := p.1.isLt; omega)
    (compoundEmb p.2.1).injective (compoundEmb p.2.2).injective
    ((haarInner_self_eq_zero μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup).1 h)

end Measure

/-- **The minors with increasing rows and columns are linearly independent** functions on
`SU(N)`. -/
theorem linearIndependent_minor :
    LinearIndependent ℂ fun p : MinorIndex N ↦ minor p.2.1 p.2.2 := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  let μ := Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (specialUnitaryGroup (Fin N) ℂ))
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  exact linearIndependent_minor_aux μ

/-- **`dim H_Q = binom(2N, N) - 1`** for `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}`. -/
theorem finrank_minorSpace : finrank ℂ (minorSpace N) = (2 * N).choose N - 1 := by
  rw [minorSpace, finrank_span_eq_card (linearIndependent_minor (N := N)), card_minorIndex]

end QubitEmbedding

end LGT

end
