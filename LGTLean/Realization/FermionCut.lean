/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionEmbedding

/-!
# Fermionic operators across a cut and their transfer maps

Let `R` and `S` be disjoint sets of fermion modes. Every even operator `Q` of the modes `R ∪ S` is a
finite sum `Q = Σ_k q_k p_k` of products of an operator `q_k` of the modes `R` and an operator `p_k`
of the modes `S` with the same parity (`LGT.FermionFock.exists_cut`). The **transfer map** of the
cut is

`𝒯_Q(Y) = Σ_k ntr(p_k Y) q_k`,

a linear map on the operators of the Fock space, with `ntr` the normalized trace. It does not depend
on the decomposition: it is defined here by `ntr(Z 𝒯_Q(Y)) = ntr(Z' Q' Y'')`, where on the right the
modes are doubled, `Z'` is `Z` on the first copy, `Y''` is `Y` on the second copy, and `Q'` is `Q`
with the modes `R` in the first copy and the others in the second
(`LGT.FermionFock.cutTransfer`, `LGT.FermionFock.cutTransfer_apply_eq_sum`). In particular it is
linear in `Q`.

For `Q` a product of operators of links crossing a horizontal line of a lattice and `Y` an operator
of the modes just above that line this is the contraction of the row by which transfer matrices of
tensor networks are built, with the signs of the fermionic modes.

An even operator of the modes `R` multiplying `Q` can be taken out of the transfer map, and an even
operator of the other modes can be moved to the argument
(`LGT.FermionFock.cutTransfer_mul_left`, `LGT.FermionFock.cutTransfer_mul_right`).

This file mentions no gauge theory; it belongs in QICLean.

Source for the use of the construction: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115,
`SU2PEPS.tex`, `transfer`, lines 1210–1260.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace FermionFock

/-! ### Even operators across a cut -/

section Decomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A product of operators of disjoint sets of modes with a common parity `ε`. -/
private def cutProducts (R S : Set n) : Set (Module.End ℂ (Fock n)) :=
  {Z | ∃ q ∈ modeAlgebra R, ∃ p ∈ modeAlgebra S, ∃ ε η : ℂ, (ε = 1 ∨ ε = -1) ∧
    (η = 1 ∨ η = -1) ∧ parity * q = ε • (q * parity) ∧ parity * p = η • (p * parity) ∧
      Z = q * p}

/-- An operator `x` that anticommutes with the generators of `R` passes a homogeneous operator of
`R` at the price of a sign. -/
private theorem mul_eq_smul_mul {R : Set n} {x : Module.End ℂ (Fock n)}
    (hx : ∀ a ∈ R, x * cdag a = -(cdag a * x) ∧ x * c a = -(c a * x))
    {q : Module.End ℂ (Fock n)} (hq : q ∈ modeAlgebra R) {ε : ℂ}
    (h : parity * q = ε • (q * parity)) : x * q = ε • (q * x) := by
  rw [mul_eq_parity_conj_mul hx hq, h, smul_mul_assoc, mul_assoc q, parity_mul_self, mul_one,
    smul_mul_assoc]

private theorem modeAlgebra_union_le_span {R S : Set n} (hRS : Disjoint R S)
    {Z : Module.End ℂ (Fock n)} (hZ : Z ∈ modeAlgebra (R ∪ S)) :
    Z ∈ Submodule.span ℂ (cutProducts R S) := by
  have hne : ∀ a ∈ R, ∀ b ∈ S, a ≠ b := fun a ha b hb h ↦ Set.disjoint_left.mp hRS ha (h ▸ hb)
  have hodd : ∀ {x : Module.End ℂ (Fock n)}, parity * x = -(x * parity) →
      ∀ {q : Module.End ℂ (Fock n)} {ε : ℂ}, parity * q = ε • (q * parity) →
        parity * (x * q) = (-ε) • (x * q * parity) := fun hx q ε hq ↦ by
    rw [← mul_assoc, hx, neg_mul, mul_assoc, hq, mul_smul_comm, neg_smul, mul_assoc]
  have hneg : ∀ {ε : ℂ}, ε = 1 ∨ ε = -1 → -ε = 1 ∨ -ε = -1 := by
    rintro ε (rfl | rfl) <;> simp
  -- left multiplication by a generator preserves the span
  have key : ∀ x ∈ (cdag '' (R ∪ S) ∪ c '' (R ∪ S) : Set (Module.End ℂ (Fock n))),
      ∀ W ∈ cutProducts R S, x * W ∈ Submodule.span ℂ (cutProducts R S) := by
    rintro x hx _ ⟨q, hq, p, hp, ε, η, hε, hη, hq', hp', rfl⟩
    have hxodd : parity * x = -(x * parity) := by
      rcases hx with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      exacts [parity_anticomm_cdag a, parity_anticomm_c a]
    have hR : x ∈ modeAlgebra R → x * (q * p) ∈ Submodule.span ℂ (cutProducts R S) := fun h ↦
      Submodule.subset_span ⟨x * q, mul_mem h hq, p, hp, -ε, η, hneg hε, hη, hodd hxodd hq', hp',
        (mul_assoc _ _ _).symm⟩
    have hS : x ∈ modeAlgebra S →
        (∀ a ∈ R, x * cdag a = -(cdag a * x) ∧ x * c a = -(c a * x)) →
          x * (q * p) ∈ Submodule.span ℂ (cutProducts R S) := fun h h' ↦ by
      rw [← mul_assoc, mul_eq_smul_mul h' hq hq', smul_mul_assoc, mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, x * p, mul_mem h hp, ε, -η, hε,
        hneg hη, hq', hodd hxodd hp', rfl⟩)
    rcases hx with ⟨a, ha | ha, rfl⟩ | ⟨a, ha | ha, rfl⟩
    · exact hR (cdag_mem_modeAlgebra ha)
    · exact hS (cdag_mem_modeAlgebra ha) fun b hb ↦
        ⟨eq_neg_of_add_eq_zero_left (cdag_cdag a b), eq_neg_of_add_eq_zero_left
          ((add_comm _ _).trans (c_cdag_of_ne (hne b hb a ha)))⟩
    · exact hR (c_mem_modeAlgebra ha)
    · exact hS (c_mem_modeAlgebra ha) fun b hb ↦
        ⟨eq_neg_of_add_eq_zero_left (c_cdag_of_ne (hne b hb a ha).symm),
          eq_neg_of_add_eq_zero_left (c_c a b)⟩
  have hmul : ∀ W ∈ modeAlgebra (R ∪ S), ∀ Y ∈ Submodule.span ℂ (cutProducts R S),
      W * Y ∈ Submodule.span ℂ (cutProducts R S) := by
    intro W hW
    induction hW using Algebra.adjoin_induction with
    | mem x hx =>
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY => exact key x hx Y hY
      | zero => simp
      | add Y Y' _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul z Y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | algebraMap z =>
      intro Y hY
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hY
    | add W W' _ _ h h' =>
      intro Y hY
      rw [add_mul]
      exact add_mem (h Y hY) (h' Y hY)
    | mul W W' _ _ h h' =>
      intro Y hY
      rw [mul_assoc]
      exact h _ (h' Y hY)
  have h1 : (1 : Module.End ℂ (Fock n)) ∈ Submodule.span ℂ (cutProducts R S) :=
    Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, 1, 1, .inl rfl, .inl rfl, by simp, by simp,
      (mul_one _).symm⟩
  simpa using hmul Z hZ 1 h1

/-- **An even operator across a cut** is a finite sum of products `q_k p_k` of an operator `q_k` of
the modes on one side and an operator `p_k` of the modes on the other side, both with the parity
`ε_k = ±1`. -/
theorem exists_cut {R S : Set n} (hRS : Disjoint R S) {Q : Module.End ℂ (Fock n)}
    (hQ : Q ∈ evenModeAlgebra (R ∪ S)) :
    ∃ (N : ℕ) (q p : Fin N → Module.End ℂ (Fock n)) (ε : Fin N → ℂ),
      (∀ k, q k ∈ modeAlgebra R) ∧ (∀ k, p k ∈ modeAlgebra S) ∧ (∀ k, ε k * ε k = 1) ∧
        (∀ k, parity * q k = ε k • (q k * parity)) ∧
          (∀ k, parity * p k = ε k • (p k * parity)) ∧ Q = ∑ k, q k * p k := by
  obtain ⟨hQ1, hQ2⟩ := mem_evenModeAlgebra_iff.mp hQ
  -- the property, without the names of the summands
  let P : Module.End ℂ (Fock n) → Prop := fun Q ↦
    ∃ (N : ℕ) (q p : Fin N → Module.End ℂ (Fock n)) (ε : Fin N → ℂ),
      (∀ k, q k ∈ modeAlgebra R) ∧ (∀ k, p k ∈ modeAlgebra S) ∧ (∀ k, ε k * ε k = 1) ∧
        (∀ k, parity * q k = ε k • (q k * parity)) ∧
          (∀ k, parity * p k = ε k • (p k * parity)) ∧ Q = ∑ k, q k * p k
  have hP : ∀ Z ∈ Submodule.span ℂ (cutProducts R S),
      P ((2⁻¹ : ℂ) • (Z + parity * Z * parity)) := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨q, hq, p, hp, ε, η, hε, hη, hq', hp', rfl⟩ := hZ
      have hc : parity * (q * p) * parity = (ε * η) • (q * p) := by
        rw [← mul_assoc, hq', smul_mul_assoc, smul_mul_assoc, mul_assoc q, hp', mul_smul_comm,
          smul_mul_assoc, mul_assoc, mul_assoc, parity_mul_self, mul_one, smul_smul]
      rw [hc]
      by_cases h : ε = η
      · subst h
        have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
        refine ⟨1, fun _ ↦ q, fun _ ↦ p, fun _ ↦ ε, fun _ ↦ hq, fun _ ↦ hp, fun _ ↦ hεε,
          fun _ ↦ hq', fun _ ↦ hp', ?_⟩
        rw [hεε, one_smul, ← two_smul ℂ, smul_smul, Fin.sum_univ_one]
        norm_num
      · have hεη : ε * η = -1 := by
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> simp at h ⊢
        refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
          fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
        rw [hεη, neg_one_smul, add_neg_cancel, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
        fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
      simp
    | add Z Z' _ _ h h' =>
      obtain ⟨N, q, p, ε, h1, h2, h3, h4, h5, h6⟩ := h
      obtain ⟨N', q', p', ε', h1', h2', h3', h4', h5', h6'⟩ := h'
      refine ⟨N + N', Fin.append q q', Fin.append p p', Fin.append ε ε', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun k ↦ Fin.addCases (by simpa using h1) (by simpa using h1') k
      · exact fun k ↦ Fin.addCases (by simpa using h2) (by simpa using h2') k
      · exact fun k ↦ Fin.addCases (by simpa using h3) (by simpa using h3') k
      · exact fun k ↦ Fin.addCases (by simpa using h4) (by simpa using h4') k
      · exact fun k ↦ Fin.addCases (by simpa using h5) (by simpa using h5') k
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [← h6, ← h6', ← smul_add, mul_add, add_mul, add_add_add_comm]
    | smul z Z _ h =>
      obtain ⟨N, q, p, ε, h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨N, fun k ↦ z • q k, p, ε, fun k ↦ Subalgebra.smul_mem _ (h1 k) z, h2, h3,
        fun k ↦ ?_, h5, ?_⟩
      · rw [mul_smul_comm, h4, smul_mul_assoc, smul_comm]
      · simp only [smul_mul_assoc]
        rw [← Finset.smul_sum, ← h6, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
  have h := hP Q (modeAlgebra_union_le_span hRS hQ1)
  have hc : parity * Q * parity = Q := by
    rw [show parity * Q = Q * parity from hQ2, mul_assoc, parity_mul_self, mul_one]
  rw [hc, ← two_smul ℂ, smul_smul] at h
  norm_num at h
  exact h

end Decomposition

/-! ### The transfer map of a cut -/

section Transfer

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **The normalized trace is a nondegenerate pairing.** -/
theorem eq_of_normTrace_mul_eq {X Y : Module.End ℂ (Fock n)}
    (h : ∀ Z, normTrace n (Z * X) = normTrace n (Z * Y)) : X = Y := by
  refine LinearMap.ext fun v ↦ ?_
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have h' := h (f.smulRight v)
  have e : ∀ X : Module.End ℂ (Fock n), f.smulRight v * X = (f ∘ₗ X).smulRight v := fun X ↦
    LinearMap.ext fun w ↦ by simp
  rw [e, e, normTrace_apply, normTrace_apply, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight] at h'
  exact mul_left_cancel₀ (inv_ne_zero finrank_fock_ne_zero) h'

variable (n) in
/-- The operators of the Fock space are identified with their dual by `(Z, X) ↦ ntr(Z X)`. -/
def normTraceDual : Module.End ℂ (Fock n) ≃ₗ[ℂ] Module.Dual ℂ (Module.End ℂ (Fock n)) :=
  LinearEquiv.ofInjectiveOfFinrankEq
    ((LinearMap.mul ℂ (Module.End ℂ (Fock n))).flip.compr₂ (normTrace n))
    (fun _ _ h ↦ eq_of_normTrace_mul_eq fun Z ↦ LinearMap.congr_fun h Z)
    Subspace.dual_finrank_eq.symm

omit [DecidableEq n] in
theorem normTraceDual_apply (X Z : Module.End ℂ (Fock n)) :
    normTraceDual n X Z = normTrace n (Z * X) :=
  rfl

open Classical in
/-- The modes `R` in the first copy of the modes and the others in the second. -/
def cutEmbedding (R : Set n) : n ↪ n ⊕ n where
  toFun a := if a ∈ R then .inl a else .inr a
  inj' a b h := by
    by_cases ha : a ∈ R <;> by_cases hb : b ∈ R <;> simp_all

omit [Fintype n] [DecidableEq n] in
theorem cutEmbedding_of_mem {R : Set n} {a : n} (ha : a ∈ R) : cutEmbedding R a = .inl a :=
  ite_eq_left ha

omit [Fintype n] [DecidableEq n] in
theorem cutEmbedding_of_notMem {R : Set n} {a : n} (ha : a ∉ R) : cutEmbedding R a = .inr a :=
  ite_eq_right ha

/-- **The transfer map of a cut**: `ntr(Z 𝒯_Q(Y)) = ntr(Z' Q' Y'')` in the doubled modes, with `Z'`
on the first copy, `Y''` on the second copy, and `Q'` the operator `Q` with the modes `R` in the
first copy and the others in the second. For `Q = Σ_k q_k p_k` it is `Y ↦ Σ_k ntr(p_k Y) q_k`,
`LGT.FermionFock.cutTransfer_apply_eq_sum`. It is linear in `Q`. -/
def cutTransfer (R : Set n) :
    Module.End ℂ (Fock n) →ₗ[ℂ] Module.End ℂ (Module.End ℂ (Fock n)) :=
  LinearMap.mk₂ ℂ (fun Q Y ↦ (normTraceDual n).symm (normTrace (n ⊕ n) ∘ₗ
      LinearMap.mulRight ℂ (embedModes (cutEmbedding R) Q * embedModes .inr Y) ∘ₗ
        (embedModes .inl).toLinearMap))
    (fun Q Q' Y ↦ by
      rw [← map_add]
      congr 1
      refine LinearMap.ext fun Z ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, map_add,
        add_mul, mul_add])
    (fun z Q Y ↦ by
      rw [← map_smul]
      congr 1
      refine LinearMap.ext fun Z ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, map_smul,
        smul_mul_assoc, mul_smul_comm])
    (fun Q Y Y' ↦ by
      rw [← map_add]
      congr 1
      refine LinearMap.ext fun Z ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, map_add,
        mul_add])
    (fun z Q Y ↦ by
      rw [← map_smul]
      congr 1
      refine LinearMap.ext fun Z ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, map_smul,
        mul_smul_comm])

/-- The defining property of the transfer map. -/
theorem normTrace_mul_cutTransfer (R : Set n) (Q Y Z : Module.End ℂ (Fock n)) :
    normTrace n (Z * cutTransfer R Q Y) =
      normTrace (n ⊕ n) (embedModes .inl Z *
        (embedModes (cutEmbedding R) Q * embedModes .inr Y)) := by
  rw [← normTraceDual_apply]
  change normTraceDual n ((normTraceDual n).symm _) Z = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **The transfer map of a cut in terms of a decomposition**: `𝒯_Q(Y) = Σ_k ntr(p_k Y) q_k` for
`Q = Σ_k q_k p_k` with `q_k` an operator of the modes `R` and `p_k` one of modes outside `R`. -/
theorem cutTransfer_apply_eq_sum {K : Type*} [Fintype K] {R S : Set n} (hRS : Disjoint R S)
    {q p : K → Module.End ℂ (Fock n)} (hq : ∀ k, q k ∈ modeAlgebra R)
    (hp : ∀ k, p k ∈ modeAlgebra S) (Y : Module.End ℂ (Fock n)) :
    cutTransfer R (∑ k, q k * p k) Y = ∑ k, normTrace n (p k * Y) • q k := by
  refine eq_of_normTrace_mul_eq fun Z ↦ ?_
  rw [normTrace_mul_cutTransfer]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : embedModes (cutEmbedding R) (q k) = embedModes .inl (q k) :=
    embedModes_congr (fun a ha ↦ cutEmbedding_of_mem ha) (hq k)
  have h2 : embedModes (cutEmbedding R) (p k) = embedModes .inr (p k) :=
    embedModes_congr (fun a ha ↦ cutEmbedding_of_notMem (Set.disjoint_right.mp hRS ha)) (hp k)
  have h : embedModes (.inl : n ↪ n ⊕ n) Z * (embedModes .inl (q k) * embedModes .inr (p k) *
      embedModes .inr Y) = embedModes .inl (Z * q k) * embedModes .inr (p k * Y) := by
    simp only [map_mul, mul_assoc]
  have hu : ∀ X : Module.End ℂ (Fock n), X ∈ modeAlgebra Set.univ := fun X ↦ by
    rw [modeAlgebra_univ]
    exact Algebra.mem_top
  rw [h1, h2, h, normTrace_mul_of_disjoint (S := Set.range Sum.inl) (T := Set.range Sum.inr)
    Set.isCompl_range_inl_range_inr.disjoint, normTrace_embedModes, normTrace_embedModes, mul_comm]
  · simpa using embedModes_mem_modeAlgebra (.inl : n ↪ n ⊕ n) (hu (Z * q k))
  · simpa using embedModes_mem_modeAlgebra (.inr : n ↪ n ⊕ n) (hu (p k * Y))

/-- The values of the transfer map are operators of the modes `R`. -/
theorem cutTransfer_mem {R S : Set n} (hRS : Disjoint R S) {Q : Module.End ℂ (Fock n)}
    (hQ : Q ∈ evenModeAlgebra (R ∪ S)) (Y : Module.End ℂ (Fock n)) :
    cutTransfer R Q Y ∈ modeAlgebra R := by
  obtain ⟨N, q, p, ε, hq, hp, -, -, -, rfl⟩ := exists_cut hRS hQ
  rw [cutTransfer_apply_eq_sum hRS hq hp]
  exact sum_mem fun k _ ↦ Subalgebra.smul_mem _ (hq k) _

/-- **Even operators of the modes `R` are taken out of the transfer map**:
`𝒯_{V Q V'}(Y) = V 𝒯_Q(Y) V'`. -/
theorem cutTransfer_mul_left {R S : Set n} (hRS : Disjoint R S) {Q V V' : Module.End ℂ (Fock n)}
    (hQ : Q ∈ evenModeAlgebra (R ∪ S)) (hV : V ∈ evenModeAlgebra R) (hV' : V' ∈ evenModeAlgebra R)
    (Y : Module.End ℂ (Fock n)) :
    cutTransfer R (V * Q * V') Y = V * cutTransfer R Q Y * V' := by
  obtain ⟨N, q, p, ε, hq, hp, -, -, -, rfl⟩ := exists_cut hRS hQ
  have h : V * (∑ k, q k * p k) * V' = ∑ k, V * q k * V' * p k := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_assoc]
    rw [(commute_of_mem_evenModeAlgebra hRS hV' (hp k)).eq]
  rw [h, cutTransfer_apply_eq_sum hRS (fun k ↦ mul_mem (mul_mem
      (mem_evenModeAlgebra_iff.mp hV).1 (hq k)) (mem_evenModeAlgebra_iff.mp hV').1) hp,
    cutTransfer_apply_eq_sum hRS hq hp, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc]

/-- **Even operators of the modes `S` are moved to the argument of the transfer map**:
`𝒯_{W Q W'}(Y) = 𝒯_Q(W' Y W)`. -/
theorem cutTransfer_mul_right {R S : Set n} (hRS : Disjoint R S) {Q W W' : Module.End ℂ (Fock n)}
    (hQ : Q ∈ evenModeAlgebra (R ∪ S)) (hW : W ∈ evenModeAlgebra S) (hW' : W' ∈ evenModeAlgebra S)
    (Y : Module.End ℂ (Fock n)) :
    cutTransfer R (W * Q * W') Y = cutTransfer R Q (W' * Y * W) := by
  obtain ⟨N, q, p, ε, hq, hp, -, -, -, rfl⟩ := exists_cut hRS hQ
  have h : W * (∑ k, q k * p k) * W' = ∑ k, q k * (W * p k * W') := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc W, (commute_of_mem_evenModeAlgebra hRS.symm hW (hq k)).eq]
    simp only [mul_assoc]
  rw [h, cutTransfer_apply_eq_sum hRS hq fun k ↦ mul_mem (mul_mem
      (mem_evenModeAlgebra_iff.mp hW).1 (hp k)) (mem_evenModeAlgebra_iff.mp hW').1,
    cutTransfer_apply_eq_sum hRS hq hp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_assoc, normTrace_mul_comm W]
  simp only [mul_assoc]

/-- **Covariance of the transfer map** under the conjugation by an invertible operator that
preserves the operators of the modes `R` and those of the modes `S`:
`𝒯_{θ Q θ⁻¹}(θ Y θ⁻¹) = θ 𝒯_Q(Y) θ⁻¹`. -/
theorem cutTransfer_conj {R S : Set n} (hRS : Disjoint R S) {Q θ θ' : Module.End ℂ (Fock n)}
    (hQ : Q ∈ evenModeAlgebra (R ∪ S)) (h : θ' * θ = 1)
    (hR : ∀ Z ∈ modeAlgebra R, θ * Z * θ' ∈ modeAlgebra R)
    (hS : ∀ Z ∈ modeAlgebra S, θ * Z * θ' ∈ modeAlgebra S) (Y : Module.End ℂ (Fock n)) :
    cutTransfer R (θ * Q * θ') (θ * Y * θ') = θ * cutTransfer R Q Y * θ' := by
  obtain ⟨N, q, p, ε, hq, hp, -, -, -, rfl⟩ := exists_cut hRS hQ
  have hc : ∀ A B : Module.End ℂ (Fock n), θ * A * θ' * (θ * B * θ') = θ * (A * B) * θ' :=
    fun A B ↦ by
      calc θ * A * θ' * (θ * B * θ') = θ * A * (θ' * θ) * (B * θ') := by simp only [mul_assoc]
        _ = _ := by rw [h, mul_one]; simp only [mul_assoc]
  have h1 : θ * (∑ k, q k * p k) * θ' = ∑ k, θ * q k * θ' * (θ * p k * θ') := by
    simp only [hc, Finset.mul_sum, Finset.sum_mul]
  rw [h1, cutTransfer_apply_eq_sum hRS (fun k ↦ hR _ (hq k)) fun k ↦ hS _ (hp k),
    cutTransfer_apply_eq_sum hRS hq hp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hc, normTrace_mul_comm, ← mul_assoc, h, one_mul, mul_smul_comm, smul_mul_assoc]

end Transfer

end FermionFock

end LGT

end
