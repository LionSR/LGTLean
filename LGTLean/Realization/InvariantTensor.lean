/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpecialLinearCasimir
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.Basic

/-!
# Invariant tensors of `sl_N` from the size of the Casimir operators

Let `e_{ij}` and `e'_{ij}` be operators with the commutation relations of the traceless matrix units
of `N × N` matrices on two nonzero finite-dimensional spaces `A` and `B`, with the quadratic Casimir
numbers `c` and `c'`, in the normalization `½ Σ_{ij} e_{ij} e_{ji}`. Let the weights of the tensor
product, the eigenvalues of `e_{ii} ⊗ 1 + 1 ⊗ e'_{ii}`, be integers. If `c + c' < N`, there is a
nonzero vector in `A ⊗ B` that all `e_{ij} ⊗ 1 + 1 ⊗ e'_{ij}` annihilate
(`LGT.SpecialLinear.exists_invariant_tensor`).

*Proof.* The Casimir operator of the tensor product is `c + c' + X`, and `X` has trace zero, since
the operators `e_{ij}` have. So one of its eigenvalues is not larger than `c + c'`. A nonzero
eigenvalue with integral weights is at least `N`, the value of the adjoint representation
(`LGT.SpecialLinear.two_mul_card_le_sum_sq_add_sum_abs`). So zero is an eigenvalue, and its highest
weight vector has the weight zero.

The file mentions no gauge theory and belongs in QICLean.
-/

open Module Finset
open scoped TensorProduct

namespace LGT

namespace SpecialLinear

variable {n : Type*} [Fintype n]

/-- The inequality for integers of sum zero, not all zero:
`Σ_i r_i² + ½ Σ_{ij} |r_i - r_j| ≥ 2 N`. -/
theorem two_mul_card_le_sum_sq_add_sum_abs {r : n → ℝ} (hint : ∀ i, ∃ k : ℤ, r i = k)
    (h0 : ∑ i, r i = 0) (hne : ∃ i, r i ≠ 0) :
    2 * (Fintype.card n : ℝ) ≤ ∑ i, r i ^ 2 + (∑ i, ∑ j, |r i - r j|) / 2 := by
  classical
  -- a positive and a negative one
  have hpos : ∃ a, 1 ≤ r a := by
    by_contra! h
    have h1 : ∀ i, r i ≤ 0 := fun i ↦ by
      obtain ⟨k, hk⟩ := hint i
      have h2 := h i
      rw [hk] at h2 ⊢
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast h2)
    obtain ⟨i, hi⟩ := hne
    exact hi ((sum_eq_zero_iff_of_nonpos fun i _ ↦ h1 i).1 h0 i (mem_univ i))
  have hneg : ∃ b, r b ≤ -1 := by
    by_contra! h
    have h1 : ∀ i, 0 ≤ r i := fun i ↦ by
      obtain ⟨k, hk⟩ := hint i
      have h2 := h i
      rw [hk] at h2 ⊢
      have h3 : -1 < k := by exact_mod_cast h2
      exact_mod_cast (by omega : 0 ≤ k)
    obtain ⟨i, hi⟩ := hne
    exact hi ((sum_eq_zero_iff_of_nonneg fun i _ ↦ h1 i).1 h0 i (mem_univ i))
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  have hab : a ≠ b := by
    rintro rfl
    linarith
  -- the squares
  have h1 : 2 ≤ ∑ i, r i ^ 2 := by
    have h2 : ∑ i ∈ ({a, b} : Finset n), r i ^ 2 ≤ ∑ i, r i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ sq_nonneg _
    rw [sum_pair hab] at h2
    nlinarith
  -- the differences with `a` and `b`
  have h3 : ∀ j, 2 ≤ |r a - r j| + |r b - r j| := fun j ↦ by
    have h4 := le_abs_self (r a - r j)
    have h5 := neg_le_abs (r b - r j)
    linarith
  have h6 : 4 * (Fintype.card n : ℝ) - 4 ≤ ∑ i, ∑ j, |r i - r j| := by
    have h8 : ∑ j, (|r a - r j| + |r b - r j|) + ∑ i ∈ (univ.erase a).erase b,
        (|r i - r a| + |r i - r b|) ≤ ∑ i, ∑ j, |r i - r j| := by
      have h9 : ∑ i, ∑ j, |r i - r j| = ∑ j, |r a - r j| + ∑ j, |r b - r j| +
          ∑ i ∈ (univ.erase a).erase b, ∑ j, |r i - r j| := by
        rw [add_assoc, add_sum_erase (univ.erase a) (fun i ↦ ∑ j, |r i - r j|)
          (mem_erase.2 ⟨hab.symm, mem_univ b⟩), add_sum_erase univ (fun i ↦ ∑ j, |r i - r j|)
            (mem_univ a)]
      rw [h9, sum_add_distrib]
      refine add_le_add_right (sum_le_sum fun i _ ↦ ?_) _
      calc |r i - r a| + |r i - r b| = ∑ j ∈ ({a, b} : Finset n), |r i - r j| :=
            (sum_pair (f := fun j ↦ |r i - r j|) hab).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have h9 : 2 * (Fintype.card n : ℝ) ≤ ∑ j, (|r a - r j| + |r b - r j|) := by
      calc 2 * (Fintype.card n : ℝ) = ∑ _j : n, (2 : ℝ) := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun j _ ↦ h3 j
    have h10 : 2 * ((Fintype.card n : ℝ) - 2) ≤ ∑ i ∈ (univ.erase a).erase b,
        (|r i - r a| + |r i - r b|) := by
      calc 2 * ((Fintype.card n : ℝ) - 2) = ∑ _i ∈ (univ.erase a).erase b, (2 : ℝ) := by
            rw [sum_const, card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ b⟩),
              card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul]
            have h11 : 2 ≤ Fintype.card n := by
              rw [← Finset.card_pair hab]
              exact card_le_univ _
            rw [Nat.sub_sub, Nat.cast_sub h11]
            push_cast
            ring
        _ ≤ _ := sum_le_sum fun i _ ↦ by
            rw [abs_sub_comm (r i) (r a), abs_sub_comm (r i) (r b)]
            exact h3 i
    linarith
  linarith

variable [DecidableEq n]

/-- The Casimir operator commutes with the units. -/
theorem IsUnits.commute_casimir {M : Type*} [AddCommGroup M] [Module ℂ M]
    {e : n → n → Module.End ℂ M} (he : IsUnits e) (k l : n) :
    Commute (∑ i, ∑ j, e i j * e j i) (e k l) := by
  have h1 : ∀ i j, e i j * e j i * e k l - e k l * (e i j * e j i) =
      e i j * ((if i = k then e j l else 0) - if l = j then e k i else 0) +
        ((if j = k then e i l else 0) - if l = i then e k j else 0) * e j i := fun i j ↦ by
    rw [← he.comm, ← he.comm]
    noncomm_ring
  refine sub_eq_zero.1 ?_
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, h1]
  simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  have h2 : ∑ i, ∑ j, (if i = k then e i j * e j l else 0) = ∑ j, e k j * e j l := by
    rw [sum_comm]
    simp
  have h3 : ∑ i, ∑ j, (if l = i then e k j * e j i else 0) = ∑ j, e k j * e j l := by
    rw [sum_comm]
    simp
  rw [h2, h3]
  abel

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

private theorem map_sub_one (f g : Module.End ℂ A) :
    TensorProduct.map (f - g) (1 : Module.End ℂ B) =
      TensorProduct.map f 1 - TensorProduct.map g 1 :=
  map_sub ((TensorProduct.mapBilinear (.id ℂ) A B A B).flip 1) f g

private theorem map_one_sub (f g : Module.End ℂ B) :
    TensorProduct.map (1 : Module.End ℂ A) (f - g) =
      TensorProduct.map 1 f - TensorProduct.map 1 g :=
  map_sub (TensorProduct.mapBilinear (.id ℂ) A B A B 1) f g

/-- The units on a tensor product. -/
noncomputable def tensorUnits (e : n → n → Module.End ℂ A) (e' : n → n → Module.End ℂ B)
    (i j : n) : Module.End ℂ (A ⊗[ℂ] B) :=
  TensorProduct.map (e i j) 1 + TensorProduct.map 1 (e' i j)

variable {e : n → n → Module.End ℂ A} {e' : n → n → Module.End ℂ B}

omit [Fintype n] in
theorem isUnits_tensorUnits (he : IsUnits e) (he' : IsUnits e') : IsUnits (tensorUnits e e') where
  comm i j k l := by
    have h1 := he.comm i j k l
    have h2 := he'.comm i j k l
    have h3 : tensorUnits e e' i j * tensorUnits e e' k l -
        tensorUnits e e' k l * tensorUnits e e' i j =
          TensorProduct.map (e i j * e k l - e k l * e i j) 1 +
            TensorProduct.map 1 (e' i j * e' k l - e' k l * e' i j) := by
      simp only [tensorUnits, add_mul, mul_add, ← TensorProduct.map_mul, one_mul, mul_one,
        map_sub_one, map_one_sub]
      abel
    rw [h3, h1, h2, map_sub_one, map_one_sub]
    split_ifs <;> simp [tensorUnits] <;> abel

omit [Fintype n] in
/-- The units of `sl_N` have trace zero. -/
theorem IsUnits.trace_eq_zero [Fintype n] [FiniteDimensional ℂ A] (he : IsUnits e)
    (htr : ∑ i, e i i = 0) (i j : n) : LinearMap.trace ℂ A (e i j) = 0 := by
  have hcom : ∀ X Y : Module.End ℂ A, LinearMap.trace ℂ A (X * Y - Y * X) = 0 := fun X Y ↦ by
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ j, LinearMap.trace ℂ A (e j j) = LinearMap.trace ℂ A (e i i) := fun j ↦ by
      have h2 := hcom (e j i) (e i j)
      rw [he.comm, ite_eq_left_of_eq_true _ _ (eq_self i), ite_eq_left_of_eq_true _ _ (eq_self j),
        map_sub, sub_eq_zero] at h2
      exact h2
    have h3 := congrArg (LinearMap.trace ℂ A) htr
    rw [map_sum, map_zero, sum_congr rfl fun j _ ↦ h1 j, sum_const, card_univ, nsmul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne')
  · have h2 := hcom (e i i) (e i j)
    rwa [he.comm, ite_eq_left_of_eq_true _ _ (eq_self i), ite_eq_right fun h ↦ hij h.symm,
      sub_zero] at h2

omit [Fintype n] in
/-- The units on an invariant subspace. -/
theorem IsUnits.restrict (he : IsUnits e) {p : Submodule ℂ A}
    (hp : ∀ i j, ∀ f ∈ p, e i j f ∈ p) : IsUnits fun i j ↦ (e i j).restrict (hp i j) where
  comm i j k l := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h := LinearMap.congr_fun (he.comm i j k l) x.val
    split_ifs at h ⊢ <;> exact h

/-- **Invariant tensors.** If the sum of the Casimir numbers is less than `N` and the weights of the
tensor product are integers, there is a nonzero invariant vector in the tensor product. -/
theorem exists_invariant_tensor [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [Nontrivial A]
    [Nontrivial B] (he : IsUnits e) (he' : IsUnits e') (htr : ∑ i, e i i = 0)
    (htr' : ∑ i, e' i i = 0) {c c' : ℝ}
    (hc : (1 / 2 : ℂ) • ∑ i, ∑ j, e i j * e j i = (c : ℂ) • 1)
    (hc' : (1 / 2 : ℂ) • ∑ i, ∑ j, e' i j * e' j i = (c' : ℂ) • 1)
    (hcc : c + c' < Fintype.card n)
    (hint : ∀ i, ∀ t : A ⊗[ℂ] B, t ≠ 0 → ∀ z : ℂ, tensorUnits e e' i i t = z • t →
      ∃ k : ℤ, z = k) :
    ∃ t : A ⊗[ℂ] B, t ≠ 0 ∧ ∀ i j, tensorUnits e e' i j t = 0 := by
  classical
  have hE := isUnits_tensorUnits he he'
  set E := tensorUnits e e' with hEdef
  set C : Module.End ℂ (A ⊗[ℂ] B) := (1 / 2 : ℂ) • ∑ i, ∑ j, E i j * E j i with hC
  have hCapp : ∀ t, C t = (1 / 2 : ℂ) • ∑ i, ∑ j, E i j (E j i t) := fun t ↦ by
    simp only [hC, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp]
  have hcomm : ∀ i j, Commute C (E i j) := fun i j ↦ (hE.commute_casimir i j).smul_left _
  have hEtr : ∑ i, E i i = 0 := by
    simp only [hEdef, tensorUnits, sum_add_distrib]
    have h1 : ∑ i, TensorProduct.map (e i i) (1 : Module.End ℂ B) = 0 := by
      have h2 := map_sum ((TensorProduct.mapBilinear (.id ℂ) A B A B).flip 1) (fun i ↦ e i i) univ
      rw [htr, map_zero] at h2
      exact h2.symm
    have h1' : ∑ i, TensorProduct.map (1 : Module.End ℂ A) (e' i i) = 0 := by
      have h2 := map_sum ((TensorProduct.mapBilinear (.id ℂ) A B A B) 1) (fun i ↦ e' i i) univ
      rw [htr', map_zero] at h2
      exact h2.symm
    rw [h1, h1', add_zero]
  -- the eigenvalues of the Casimir operator
  have heig : ∀ z, C.HasEigenvalue z → (∃ t, t ≠ 0 ∧ ∀ i j, E i j t = 0) ∨
      (Fintype.card n : ℝ) ≤ z.re := fun z hz ↦ by
    obtain ⟨t, -, ht0, m, hm, -, hkill, hval⟩ := hE.exists_weight (p := C.eigenspace z) hz
      (fun i j f hf ↦ by
        rw [Module.End.mem_eigenspace_iff] at hf ⊢
        rw [← mul_apply_eq_comp, (hcomm i j).eq, mul_apply_eq_comp, hf, map_smul])
      (c := z) fun f hf ↦ by rw [← hCapp, Module.End.mem_eigenspace_iff.1 hf]
    choose k hk using fun i ↦ hint i t ht0 (m i) (hm i)
    have hsum : ∑ i, m i = 0 := by
      have h := LinearMap.congr_fun hEtr t
      simp only [LinearMap.sum_apply, hm, ← sum_smul, LinearMap.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_right ht0
    by_cases hne : ∃ i, (k i : ℝ) ≠ 0
    · right
      have h1 := two_mul_card_le_sum_sq_add_sum_abs (r := fun i ↦ (k i : ℝ)) (fun i ↦ ⟨k i, rfl⟩)
        (by
          simp only [hk] at hsum
          exact_mod_cast hsum) hne
      have h2 : z = (((∑ i, (k i : ℝ) ^ 2 + (∑ i, ∑ j, |(k i : ℝ) - k j|) / 2) / 2 : ℝ) : ℂ) := by
        rw [hval]
        simp only [hk, Complex.intCast_re]
        push_cast
        rfl
      rw [h2, Complex.ofReal_re]
      linarith
    · left
      push Not at hne
      have hz : ∀ i, m i = 0 := fun i ↦ by
        rw [hk]
        exact_mod_cast hne i
      refine ⟨t, ht0, fun i j ↦ ?_⟩
      by_cases hij : i = j
      · rw [hij, hm, hz, zero_smul]
      · exact hkill i j hij (by rw [hz, hz])
  by_contra hno
  have hre : ∀ z, C.HasEigenvalue z → (Fintype.card n : ℝ) ≤ z.re := fun z hz ↦
    (heig z hz).resolve_left fun ⟨t, h⟩ ↦ hno ⟨t, h⟩
  -- the trace
  set X : Module.End ℂ (A ⊗[ℂ] B) := (1 / 2 : ℂ) • ∑ i, ∑ j,
    (TensorProduct.map (e i j) (e' j i) + TensorProduct.map (e j i) (e' i j)) with hX
  have hCX : C = ((c + c' : ℝ) : ℂ) • 1 + X := by
    have h1 : ∀ i j, E i j * E j i = TensorProduct.map (e i j * e j i) 1 +
        TensorProduct.map 1 (e' i j * e' j i) +
          (TensorProduct.map (e i j) (e' j i) + TensorProduct.map (e j i) (e' i j)) :=
      fun i j ↦ by
        simp only [hEdef, tensorUnits, add_mul, mul_add, ← TensorProduct.map_mul, one_mul, mul_one]
        abel
    have h2 : (1 / 2 : ℂ) • ∑ i, ∑ j, TensorProduct.map (e i j * e j i) (1 : Module.End ℂ B) =
        (c : ℂ) • 1 := by
      have h3 := congrArg ((TensorProduct.mapBilinear (.id ℂ) A B A B).flip 1) hc
      simp only [map_smul, map_sum] at h3
      refine h3.trans ?_
      congr 1
      exact TensorProduct.map_one
    have h2' : (1 / 2 : ℂ) • ∑ i, ∑ j, TensorProduct.map (1 : Module.End ℂ A) (e' i j * e' j i) =
        (c' : ℂ) • 1 := by
      have h3 := congrArg ((TensorProduct.mapBilinear (.id ℂ) A B A B) 1) hc'
      simp only [map_smul, map_sum] at h3
      refine h3.trans ?_
      congr 1
      exact TensorProduct.map_one
    rw [hC, hX]
    simp only [h1, sum_add_distrib, smul_add] at h2 h2' ⊢
    rw [h2, h2']
    push_cast
    rw [add_smul]
  have htrX : LinearMap.trace ℂ _ X = 0 := by
    have h1 : ∀ i j, LinearMap.trace ℂ _ (TensorProduct.map (e i j) (e' j i)) = 0 := fun i j ↦ by
      rw [LinearMap.trace_tensorProduct', he.trace_eq_zero htr, zero_mul]
    simp only [hX, map_smul, map_sum, map_add, h1, add_zero, sum_const_zero, smul_zero]
  have htrC : (LinearMap.trace ℂ _ C).re = (c + c') * Module.finrank ℂ (A ⊗[ℂ] B) := by
    rw [hCX, map_add, htrX, add_zero, map_smul, LinearMap.trace_one, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.natCast_re]
  have hroots := Module.End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits C.charpoly)
  have hcard : (C.charpoly.roots.card : ℝ) = Module.finrank ℂ (A ⊗[ℂ] B) := by
    rw [← LinearMap.charpoly_natDegree C, IsAlgClosed.card_roots_eq_natDegree]
  have hbound : (Fintype.card n : ℝ) * C.charpoly.roots.card ≤ (C.charpoly.roots.sum).re := by
    have h1 : ∀ z ∈ C.charpoly.roots, (Fintype.card n : ℝ) ≤ z.re := fun z hz ↦
      hre z ((Module.End.hasEigenvalue_iff_isRoot_charpoly C z).2
        (Polynomial.isRoot_of_mem_roots hz))
    generalize C.charpoly.roots = R at h1
    induction R using Multiset.induction_on with
    | empty => simp
    | cons z R ih =>
      have h2 := ih fun y hy ↦ h1 y (Multiset.mem_cons_of_mem hy)
      have h3 := h1 z (Multiset.mem_cons_self z R)
      rw [Multiset.card_cons, Multiset.sum_cons, Complex.add_re]
      push_cast
      linarith
  rw [← hroots, htrC, hcard] at hbound
  have hpos : (0 : ℝ) < Module.finrank ℂ (A ⊗[ℂ] B) := Nat.cast_pos.2 (by
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos)
  exact absurd (le_of_mul_le_mul_right hbound hpos) (not_le.2 hcc)

/-- The inclusion of the tensor product of two subspaces. -/
noncomputable def tensorIncl (p q : Submodule ℂ A) : p ⊗[ℂ] q →ₗ[ℂ] A ⊗[ℂ] A :=
  TensorProduct.map p.subtype q.subtype

theorem tensorIncl_injective (p q : Submodule ℂ A) : Function.Injective (tensorIncl p q) :=
  TensorProduct.map_injective_of_flat_flat _ _ (Submodule.subtype_injective _)
    (Submodule.subtype_injective _)

/-- **Invariant tensors of two invariant subspaces.** -/
theorem exists_invariant_tensorIncl (he : IsUnits e) (htr : ∑ i, e i i = 0) {p q : Submodule ℂ A}
    [FiniteDimensional ℂ p] [FiniteDimensional ℂ q] [Nontrivial p] [Nontrivial q]
    (hp : ∀ i j, ∀ f ∈ p, e i j f ∈ p) (hq : ∀ i j, ∀ f ∈ q, e i j f ∈ q) {c c' : ℝ}
    (hc : ∀ f ∈ p, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = (c : ℂ) • f)
    (hc' : ∀ f ∈ q, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = (c' : ℂ) • f)
    (hcc : c + c' < Fintype.card n)
    (hint : ∀ i, ∀ t : p ⊗[ℂ] q, tensorIncl p q t ≠ 0 → ∀ z : ℂ,
      tensorUnits e e i i (tensorIncl p q t) = z • tensorIncl p q t → ∃ k : ℤ, z = k) :
    ∃ t : p ⊗[ℂ] q, tensorIncl p q t ≠ 0 ∧ ∀ i j, tensorUnits e e i j (tensorIncl p q t) = 0 := by
  have hdiag : ∀ i j t, tensorIncl p q (tensorUnits (fun i j ↦ (e i j).restrict (hp i j))
      (fun i j ↦ (e i j).restrict (hq i j)) i j t) =
        tensorUnits e e i j (tensorIncl p q t) := fun i j t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f w => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrestr : ∀ (r : Submodule ℂ A) (hr : ∀ i j, ∀ f ∈ r, e i j f ∈ r) (c : ℝ),
      (∀ f ∈ r, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = (c : ℂ) • f) →
      (1 / 2 : ℂ) • ∑ i, ∑ j, (e i j).restrict (hr i j) * (e j i).restrict (hr j i) =
        (c : ℂ) • 1 := fun r hr c hc ↦ by
    refine LinearMap.ext fun f ↦ Subtype.ext ?_
    refine Eq.trans ?_ (hc f.val f.2)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sum]
    rfl
  have htrace : ∀ (r : Submodule ℂ A) (hr : ∀ i j, ∀ f ∈ r, e i j f ∈ r),
      ∑ i, (e i i).restrict (hr i i) = 0 := fun r hr ↦ by
    refine LinearMap.ext fun f ↦ Subtype.ext ?_
    refine Eq.trans ?_ (LinearMap.congr_fun htr f.val)
    simp only [LinearMap.sum_apply, Submodule.coe_sum]
    rfl
  have hinj := tensorIncl_injective p q
  have hne : ∀ t : p ⊗[ℂ] q, t ≠ 0 → tensorIncl p q t ≠ 0 := fun t ht h ↦
    ht (hinj (h.trans (LinearMap.map_zero _).symm))
  obtain ⟨t, ht0, ht⟩ := exists_invariant_tensor (he.restrict hp) (he.restrict hq)
    (htrace p hp) (htrace q hq) (hrestr p hp c hc) (hrestr q hq c' hc') hcc
    fun i t ht z hz ↦ hint i t (hne t ht) z (by
      rw [← hdiag, hz, LinearMap.map_smul])
  exact ⟨t, hne t ht0, fun i j ↦ by rw [← hdiag, ht, LinearMap.map_zero]⟩

end SpecialLinear

end LGT
