/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The least nonzero quadratic Casimir of `gl_N` and of `sl_N`

Let operators `e_{ij}` satisfy the commutation relations of the matrix units,
`[e_{ij}, e_{kl}] = δ_{jk} e_{il} - δ_{li} e_{kj}`, and let `C = ½ Σ_{ij} e_{ij} e_{ji}`. On a
finite-dimensional subrepresentation on which `C` is a number `c`:

* if the `e_{ij}` represent the traceless matrices `E_{ij} - δ_{ij}/N` of `sl_N`, then `c` is real,
  and zero or at least `C_F = (N² - 1)/(2N)`
  (`LGT.SpecialLinear.IsUnits.eigenvalue_eq_zero_or_le`);
* if the `e_{ij}` represent `gl_N` and the eigenvalues of the `e_{ii}` are integers, as for a
  representation of the group `U(N)`, then `c` is real, and zero or at least `N/2`
  (`LGT.SpecialLinear.IsUnits.eigenvalue_eq_zero_or_le_of_int`).

Both values are those of the defining representation, in the normalization
`tr(T_a T_b) = δ_{ab}/2`; `N/2` is also the value of the determinant.

## Proof

Order the indices. A joint eigenvector `f` of the commuting operators `e_{ii}`, `e_{ii} f = r_i f`,
whose weight is highest in the direction of a decreasing function of the indices is annihilated by
`e_{ij}` for `i < j`. The `sl₂` triple `e_{ij}, e_{ji}, e_{ii} - e_{jj}` shows that `r_i - r_j` is a
natural number for `i < j`, and

`C f = ½ (Σ_i r_i² + Σ_{i<j} (r_i - r_j)) f`

(`LGT.SpecialLinear.IsUnits.exists_weight`).

For `sl_N`, unless all `r_i` are equal, and then zero, the set `A` of the largest `r_i` and its
complement are both nonempty and `r_i - r_j ≥ 1` between them, so that `Σ_{i<j} (r_i - r_j)` is at
least `|A| (N - |A|) ≥ N - 1` and `N Σ_i r_i² = Σ_{i<j} (r_i - r_j)² ≥ N - 1`. The sum is at least
`(N - 1)(1 + 1/N)`.

For `gl_N` with integers `r_i`, of which `k ≥ 1` do not vanish, `Σ_i r_i² ≥ k` and
`Σ_{i<j} (r_i - r_j) ≥ k (N - k)`, and `k + k (N - k) - N = (k - 1)(N - k) ≥ 0`.

The file mentions no gauge theory and belongs in QICLean, with the representation theory of
`QICLean/Representation/`.

## Main definitions

* `LGT.SpecialLinear.IsUnits` — operators with the commutation relations of the matrix units.
-/

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace SpecialLinear

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Operators with the commutation relations of the matrix units** `E_{ij}`, or of the traceless
matrix units `E_{ij} - δ_{ij}/N`: `[e_{ij}, e_{kl}] = δ_{jk} e_{il} - δ_{li} e_{kj}`. In the second
case also `Σ_i e_{ii} = 0`. -/
structure IsUnits (e : n → n → Module.End ℂ M) : Prop where
  comm : ∀ i j k l, e i j * e k l - e k l * e i j =
    (if j = k then e i l else 0) - if l = i then e k j else 0

/-! ### The inequalities for the weights -/

omit [DecidableEq n] in
/-- If the values on `A` and on its complement differ by at least one, the differences of all pairs
add up to at least `2 |A| |Aᶜ|`. -/
theorem two_mul_card_mul_card_le_sum_abs {r : n → ℝ} (p : n → Prop) [DecidablePred p]
    (h : ∀ i j, p i → ¬ p j → 1 ≤ |r i - r j|) :
    2 * (((Finset.univ.filter p).card : ℝ) * (Finset.univ.filter fun i ↦ ¬ p i).card) ≤
      ∑ i, ∑ j, |r i - r j| := by
  calc _ = ∑ i, ∑ j, ((if p i then (1 : ℝ) else 0) * (if ¬ p j then 1 else 0) +
          (if ¬ p i then 1 else 0) * if p j then 1 else 0) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        by_cases hi : p i <;> by_cases hj : p j
        · simp [hi, hj]
        · simpa [hi, hj] using h i j hi hj
        · simpa [hi, hj, abs_sub_comm (r i)] using h j i hj hi
        · simp [hi, hj]

omit [DecidableEq n] in
/-- The inequality for a sequence of numbers with integer differences, not all equal and of sum
zero: `Σ_i r_i² + ½ Σ_{ij} |r_i - r_j| ≥ (N² - 1)/N`. -/
theorem le_sum_sq_add_sum_abs {r : n → ℝ} (h0 : ∑ i, r i = 0)
    (hint : ∀ i j, ∃ k : ℤ, r i - r j = k) (hne : ∃ i j, r i ≠ r j) :
    ((Fintype.card n : ℝ) ^ 2 - 1) / Fintype.card n ≤
      ∑ i, r i ^ 2 + (∑ i, ∑ j, |r i - r j|) / 2 := by
  classical
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, r j < r i := by
    obtain ⟨i, j, h⟩ := hne
    rcases lt_or_gt_of_ne h with h | h
    exacts [⟨j, i, h⟩, ⟨i, j, h⟩]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hAc : (1 : ℝ) ≤ (Finset.univ.filter fun i ↦ r i₀ ≤ r i).card := by
    exact_mod_cast Finset.card_pos.2 ⟨i₀, by simp⟩
  have hBc : (1 : ℝ) ≤ (Finset.univ.filter fun i ↦ ¬ r i₀ ≤ r i).card := by
    exact_mod_cast Finset.card_pos.2 ⟨j₀, by simp [hij]⟩
  have hAB : ((Finset.univ.filter fun i ↦ r i₀ ≤ r i).card : ℝ) +
      (Finset.univ.filter fun i ↦ ¬ r i₀ ≤ r i).card = Fintype.card n := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ r i₀ ≤ r i
  have hD := two_mul_card_mul_card_le_sum_abs (r := r) (fun i ↦ r i₀ ≤ r i) fun i j hi hj ↦ by
    obtain ⟨k, hk⟩ := hint i j
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hj (hi.trans (sub_eq_zero.1 (by simpa using hk)).le)
    rw [hk]
    exact_mod_cast Int.one_le_abs hk0
  replace hD : 2 * ((Fintype.card n : ℝ) - 1) ≤ ∑ i, ∑ j, |r i - r j| := by
    refine le_trans ?_ hD
    nlinarith
  have hsq : ∑ i, ∑ j, |r i - r j| ≤ ∑ i, ∑ j, (r i - r j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨k, hk⟩ := hint i j
    rw [hk, ← sq_abs (k : ℝ)]
    exact_mod_cast Int.le_self_sq |k|
  have hsum : ∑ i, ∑ j, (r i - r j) ^ 2 = 2 * (Fintype.card n * ∑ i, r i ^ 2) := by
    have : ∀ i, ∑ j, (r i - r j) ^ 2 = Fintype.card n * r i ^ 2 + ∑ j, r j ^ 2 := fun i ↦ by
      have h1 : ∀ j, (r i - r j) ^ 2 = r i ^ 2 + r j ^ 2 - 2 * r i * r j := fun j ↦ by ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have h1 : (Fintype.card n : ℝ) - 1 ≤ Fintype.card n * ∑ i, r i ^ 2 := by linarith
  rw [div_le_iff₀ hN]
  nlinarith

omit [DecidableEq n] in
/-- The inequality for integers, not all zero: `Σ_i r_i² + ½ Σ_{ij} |r_i - r_j| ≥ N`. -/
theorem card_le_sum_sq_add_sum_abs {r : n → ℝ} (hint : ∀ i, ∃ k : ℤ, r i = k)
    (hne : ∃ i, r i ≠ 0) :
    (Fintype.card n : ℝ) ≤ ∑ i, r i ^ 2 + (∑ i, ∑ j, |r i - r j|) / 2 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have hone : ∀ i, r i ≠ 0 → (1 : ℝ) ≤ |r i| := fun i h ↦ by
    obtain ⟨k, hk⟩ := hint i
    rw [hk] at h ⊢
    exact_mod_cast Int.one_le_abs (by exact_mod_cast h)
  have hAc : (1 : ℝ) ≤ (Finset.univ.filter fun i ↦ r i ≠ 0).card := by
    exact_mod_cast Finset.card_pos.2 ⟨i₀, by simp [hi₀]⟩
  have hAB : ((Finset.univ.filter fun i ↦ r i ≠ 0).card : ℝ) +
      (Finset.univ.filter fun i ↦ ¬ r i ≠ 0).card = Fintype.card n := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ r i ≠ 0
  have hsq : ((Finset.univ.filter fun i ↦ r i ≠ 0).card : ℝ) ≤ ∑ i, r i ^ 2 := by
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · rw [← sq_abs]
      nlinarith [hone i h]
    · positivity
  have hD := two_mul_card_mul_card_le_sum_abs (r := r) (fun i ↦ r i ≠ 0) fun i j hi hj ↦ by
    rw [not_not.1 hj, sub_zero]
    exact hone i hi
  have hBc : (0 : ℝ) ≤ (Finset.univ.filter fun i ↦ ¬ r i ≠ 0).card := Nat.cast_nonneg _
  nlinarith

/-! ### Joint eigenvectors -/

/-- Commuting operators on a nonzero finite-dimensional space have a joint eigenspace. -/
theorem exists_joint_eigenspace {κ : Type*} {A : κ → Module.End ℂ M}
    (hA : ∀ k l, Commute (A k) (A l)) (s : Finset κ) {p : Submodule ℂ M} [FiniteDimensional ℂ p]
    (hp : p ≠ ⊥) (hinv : ∀ k, ∀ f ∈ p, A k f ∈ p) :
    ∃ q ≤ p, q ≠ ⊥ ∧ (∀ k, ∀ f ∈ q, A k f ∈ q) ∧
      ∃ m : κ → ℂ, ∀ k ∈ s, ∀ f ∈ q, A k f = m k • f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, hp, hinv, 0, by simp⟩
  | insert k s hk ih =>
    obtain ⟨q, hqp, hq, hqi, m, hm⟩ := ih
    have : FiniteDimensional ℂ q := Submodule.finiteDimensional_of_le hqp
    have : Nontrivial q := Submodule.nontrivial_iff_ne_bot.2 hq
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((A k).restrict (hqi k))
    obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
    refine ⟨q ⊓ Module.End.eigenspace (A k) c, inf_le_left.trans hqp, ?_, ?_,
      Function.update m k c, ?_⟩
    · refine Submodule.ne_bot_iff _ |>.2 ⟨f.val, ⟨f.property, ?_⟩, fun h ↦ hf.2 (Subtype.ext h)⟩
      exact Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hf.apply_eq_smul)
    · rintro l f ⟨hfq, hfe⟩
      refine ⟨hqi l f hfq, Module.End.mem_eigenspace_iff.2 ?_⟩
      rw [← mul_apply_eq_comp, (hA k l).eq, mul_apply_eq_comp,
        Module.End.mem_eigenspace_iff.1 hfe, map_smul]
    · rintro l hl f ⟨hfq, hfe⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simpa using Module.End.mem_eigenspace_iff.1 hfe
      · rw [Function.update_of_ne (fun h : l = k ↦ hk (h ▸ hl))]
        exact hm l hl f hfq

/-! ### Highest weight vectors -/

namespace IsUnits

variable {e : n → n → Module.End ℂ M} (he : IsUnits e)
include he

omit [Fintype n] in
theorem comm_apply (i j k l : n) (f : M) : e i j (e k l f) =
    e k l (e i j f) + ((if j = k then e i l f else 0) - if l = i then e k j f else 0) := by
  have h := LinearMap.congr_fun (he.comm i j k l) f
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h
  rw [sub_eq_iff_eq_add'] at h
  rw [h]
  split_ifs <;> simp

omit [Fintype n] in
theorem commute_diag (i j : n) : Commute (e i i) (e j j) := by
  refine sub_eq_zero.1 ((he.comm i i j j).trans ?_)
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

omit [Fintype n] in
/-- **A primitive vector of an `sl₂` triple has a natural number as weight.** -/
theorem exists_nat_of_primitive {i j : n} (hij : i ≠ j) {p : Submodule ℂ M}
    [FiniteDimensional ℂ p] (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p) {f : M} (hfp : f ∈ p)
    (hf : f ≠ 0) {c : ℂ} (hc : e i i f - e j j f = c • f) (h0 : e i j f = 0) :
    ∃ k : ℕ, c = k := by
  let R : n → n → Module.End ℂ p := fun i j ↦ (e i j).restrict (hinv i j)
  have hR : ∀ i j k l, R i j * R k l - R k l * R i j =
      (if j = k then R i l else 0) - if l = i then R k j else 0 := fun i j k l ↦ by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h := LinearMap.congr_fun (he.comm i j k l) x.val
    split_ifs at h ⊢ <;> exact h
  by_cases hh : R i i - R j j = 0
  · refine ⟨0, ?_⟩
    have h := congrArg Subtype.val (LinearMap.congr_fun hh ⟨f, hfp⟩)
    change e i i f - e j j f = 0 at h
    rw [hc] at h
    simpa using (smul_eq_zero.1 h).resolve_right hf
  · have t : IsSl2Triple (R i i - R j j) (R i j) (R j i) := by
      refine ⟨hh, ?_, ?_, ?_⟩
      · rw [Ring.lie_def, hR]
        simp
      · rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, hR, hR]
        simp [hij.symm, two_smul]
      · rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, hR, hR]
        simp [hij, two_smul]
        abel
    have P : t.HasPrimitiveVectorWith (⟨f, hfp⟩ : p) c :=
      ⟨fun h ↦ hf (congrArg Subtype.val h), Subtype.ext hc, Subtype.ext h0⟩
    exact P.exists_nat

omit [Fintype n] in
/-- **A primitive vector of weight zero of an `sl₂` triple is invariant.** -/
theorem apply_eq_zero_of_primitive {i j : n} (hij : i ≠ j) {p : Submodule ℂ M}
    [FiniteDimensional ℂ p] (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p) {f : M} (hfp : f ∈ p)
    (hf : f ≠ 0) (hc : e i i f = e j j f) (h0 : e i j f = 0) : e j i f = 0 := by
  let R : n → n → Module.End ℂ p := fun i j ↦ (e i j).restrict (hinv i j)
  have hR : ∀ i j k l, R i j * R k l - R k l * R i j =
      (if j = k then R i l else 0) - if l = i then R k j else 0 := fun i j k l ↦ by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h := LinearMap.congr_fun (he.comm i j k l) x.val
    split_ifs at h ⊢ <;> exact h
  have h2 : ⁅R i i - R j j, R j i⁆ = -(2 • R j i) := by
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, hR, hR]
    simp [hij, two_smul]
    abel
  by_cases hh : R i i - R j j = 0
  · rw [hh, zero_lie, eq_comm, neg_eq_zero, two_smul, ← two_smul ℂ] at h2
    have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    exact congrArg Subtype.val (LinearMap.congr_fun h3 ⟨f, hfp⟩)
  · have t : IsSl2Triple (R i i - R j j) (R i j) (R j i) := by
      refine ⟨hh, ?_, ?_, h2⟩
      · rw [Ring.lie_def, hR]
        simp
      · rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, hR, hR]
        simp [hij.symm, two_smul]
    have P : t.HasPrimitiveVectorWith (⟨f, hfp⟩ : p) (0 : ℂ) :=
      ⟨fun h ↦ hf (congrArg Subtype.val h), Subtype.ext (by
        change e i i f - e j j f = (0 : ℂ) • f
        rw [hc, sub_self, zero_smul]), Subtype.ext h0⟩
    have h3 := P.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
    rw [zero_add, pow_one] at h3
    exact congrArg Subtype.val h3

omit [Fintype n] in
/-- **Highest weight vectors exist** in a nonzero finite-dimensional representation: for every
linear order of the indices there is a joint eigenvector of the `e_{ii}` annihilated by the
`e_{ij}` with `i < j`. -/
theorem exists_highest_weight [Finite n] [LinearOrder n] {p : Submodule ℂ M} [FiniteDimensional ℂ p]
    (hp : p ≠ ⊥) (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p) :
    ∃ f ∈ p, f ≠ 0 ∧ (∃ m : n → ℂ, ∀ i, e i i f = m i • f) ∧ ∀ i j, i < j → e i j f = 0 := by
  classical
  have := Fintype.ofFinite n
  -- a strictly decreasing function of the indices
  let ht : n → ℝ := fun i ↦ ((Finset.univ.filter fun j ↦ i < j).card : ℝ)
  have hht : ∀ i j, i < j → ht j < ht i := fun i j hij ↦ by
    refine Nat.cast_lt.2 (Finset.card_lt_card ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hij.trans hk
    · have := h (by simpa using hij : j ∈ Finset.univ.filter fun k ↦ i < k)
      simp at this
  let H : Module.End ℂ M := ∑ i, (ht i : ℂ) • e i i
  have hHp : ∀ f ∈ p, H f ∈ p := fun f hf ↦ by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply]
    exact p.sum_mem fun i _ ↦ p.smul_mem _ (hinv i i f hf)
  let S : Set ℂ := {c | ∃ f ∈ p, f ≠ 0 ∧ ∃ m : n → ℂ, (∀ i, e i i f = m i • f) ∧
    c = ∑ i, (ht i : ℂ) * m i}
  have hSfin : S.Finite := by
    refine (Module.End.finite_hasEigenvalue (H.restrict hHp)).subset ?_
    rintro c ⟨f, hfp, hf, m, hm, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨f, hfp⟩)
      ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_), fun h ↦ hf (congrArg Subtype.val h)⟩
    change H f = (∑ i, (ht i : ℂ) * m i) • f
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, hm, smul_smul, Finset.sum_smul]
  have hSne : S.Nonempty := by
    obtain ⟨q, hqp, hq, -, m, hm⟩ := exists_joint_eigenspace (A := fun i ↦ e i i)
      (fun i j ↦ he.commute_diag i j) Finset.univ hp fun i ↦ hinv i i
    obtain ⟨f, hfq, hf⟩ := q.ne_bot_iff.1 hq
    exact ⟨_, f, hqp hfq, hf, m, fun i ↦ hm i (Finset.mem_univ i) f hfq, rfl⟩
  obtain ⟨c, ⟨f, hfp, hf, m, hm, hc⟩, hmax⟩ := hSfin.exists_maximalFor Complex.re S hSne
  refine ⟨f, hfp, hf, ⟨m, hm⟩, fun i j hij ↦ ?_⟩
  by_contra h0
  -- otherwise `e_{ij} f` has a higher weight
  have hw : ∀ k, e k k (e i j f) =
      (m k + ((if k = i then 1 else 0) - if k = j then 1 else 0)) • e i j f := fun k ↦ by
    rw [he.comm_apply, hm, map_smul, add_smul, sub_smul]
    congr 2
    · by_cases h : k = i <;> simp [h]
    · by_cases h : j = k
      · subst h
        simp
      · simp [h, Ne.symm h]
  have hmem : ∑ k, (ht k : ℂ) * (m k + ((if k = i then 1 else 0) - if k = j then 1 else 0)) ∈ S :=
    ⟨_, hinv i j f hfp, h0, _, hw, rfl⟩
  have hval : (∑ k, (ht k : ℂ) * (m k + ((if k = i then 1 else 0) - if k = j then 1 else 0))) =
      c + ((ht i - ht j : ℝ) : ℂ) := by
    rw [hc]
    simp [mul_add, mul_sub, Finset.sum_add_distrib]
  have hlt := hht i j hij
  have hle : c.re ≤ (c + ((ht i - ht j : ℝ) : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have := hmax (hval ▸ hmem) hle
  rw [Complex.add_re, Complex.ofReal_re] at this
  linarith

/-- **The Casimir of a highest weight vector.** On a nonzero finite-dimensional subrepresentation
`p` on which `C = ½ Σ_{ij} e_{ij} e_{ji}` is the number `c` there is a joint eigenvector of the
`e_{ii}`, with eigenvalues `m_i` that differ by integers, such that
`c = ½ (Σ_i m_i² + ½ Σ_{ij} |m_i - m_j|)`. The `e_{ij}` with `m_i = m_j`, `i ≠ j`, annihilate it. -/
theorem exists_weight {p : Submodule ℂ M} [FiniteDimensional ℂ p] (hp : p ≠ ⊥)
    (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p) {c : ℂ}
    (hc : ∀ f ∈ p, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = c • f) :
    ∃ f ∈ p, f ≠ 0 ∧ ∃ m : n → ℂ, (∀ i, e i i f = m i • f) ∧
      (∀ i j, ∃ k : ℤ, m i - m j = k) ∧ (∀ i j, i ≠ j → m i = m j → e i j f = 0) ∧
      c = (∑ i, m i ^ 2 + (((∑ i, ∑ j, |(m i).re - (m j).re|) / 2 : ℝ) : ℂ)) / 2 := by
  classical
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  obtain ⟨f, hfp, hf, ⟨m, hm⟩, h0⟩ := he.exists_highest_weight hp hinv
  have hdiff : ∀ i j, i < j → ∃ k : ℕ, m i - m j = k := fun i j hij ↦
    he.exists_nat_of_primitive hij.ne hinv hfp hf (by rw [hm, hm, sub_smul]) (h0 i j hij)
  refine ⟨f, hfp, hf, m, hm, fun i j ↦ ?_, fun i j hij hmij ↦ ?_, ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨k, hk⟩ := hdiff i j h
      exact ⟨k, by simpa using hk⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := hdiff j i h
      exact ⟨-k, by rw [← neg_sub, hk]; simp⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact h0 i j h
    · exact he.apply_eq_zero_of_primitive hij.symm hinv hfp hf (by rw [hm, hm, hmij]) (h0 j i h)
  -- the value of the Casimir
  have hterm : ∀ i j, e i j (e j i f) =
      ((if i = j then m i ^ 2 else 0) + if i < j then m i - m j else 0) • f := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [he.comm_apply, h0 i j h, map_zero, zero_add, ite_eq_left_of_eq_true _ _ (eq_self j),
        ite_eq_left_of_eq_true _ _ (eq_self i), hm, hm, ← sub_smul]
      simp [h.ne, h]
    · rw [hm, map_smul, hm, smul_smul]
      simp [sq]
    · rw [h0 j i h, map_zero]
      simp [h.ne', h.not_gt]
  have hcval : c = (∑ i, m i ^ 2 + ∑ i, ∑ j, if i < j then m i - m j else 0) / 2 := by
    have h := hc f hfp
    simp only [hterm, ← Finset.sum_smul, smul_smul] at h
    rw [← sub_eq_zero, ← sub_smul] at h
    rw [← sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hf)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hreal : ∀ i j, (if i < j then m i - m j else 0) =
      ((if i < j then (m i).re - (m j).re else 0 : ℝ) : ℂ) := fun i j ↦ by
    split_ifs with h
    · obtain ⟨k, hk⟩ := hdiff i j h
      have h1 : (m i).re - (m j).re = k := by simpa using congrArg Complex.re hk
      rw [hk, h1, Complex.ofReal_natCast]
    · simp
  have habs : ∑ i, ∑ j, |(m i).re - (m j).re| =
      2 * ∑ i, ∑ j, if i < j then (m i).re - (m j).re else 0 := by
    have h1 : ∀ i j, |(m i).re - (m j).re| = (if i < j then (m i).re - (m j).re else 0) +
        if j < i then (m j).re - (m i).re else 0 := fun i j ↦ by
      have hnn : ∀ i j, i < j → 0 ≤ (m i).re - (m j).re := fun i j h ↦ by
        obtain ⟨k, hk⟩ := hdiff i j h
        have : (m i).re - (m j).re = k := by simpa using congrArg Complex.re hk
        exact this ▸ k.cast_nonneg
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.not_gt, abs_of_nonneg (hnn i j h)]
      · simp
      · simp [h, h.not_gt, abs_sub_comm (m i).re, abs_of_nonneg (hnn j i h)]
    simp only [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if j < i then (m j).re - (m i).re else 0), two_mul]
  rw [habs, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), hcval]
  simp only [hreal]
  push_cast
  rfl

/-- **The least nonzero quadratic Casimir of `gl_N` with integral weights.** On a nonzero
finite-dimensional subrepresentation `p` on which the eigenvalues of the `e_{ii}` are integers and
`C = ½ Σ_{ij} e_{ij} e_{ji}` is the number `c`, this number is real, and zero or at least `N/2`, the
value of the defining representation. -/
theorem eigenvalue_eq_zero_or_le_of_int {p : Submodule ℂ M} [FiniteDimensional ℂ p] (hp : p ≠ ⊥)
    (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p)
    (hint : ∀ i, ∀ f ∈ p, f ≠ 0 → ∀ z : ℂ, e i i f = z • f → ∃ k : ℤ, z = k) {c : ℂ}
    (hc : ∀ f ∈ p, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = c • f) :
    c = 0 ∨ ∃ t : ℝ, c = t ∧ (Fintype.card n : ℝ) / 2 ≤ t := by
  obtain ⟨f, hfp, hf, m, hm, -, -, hcval⟩ := he.exists_weight hp hinv hc
  choose k hk using fun i ↦ hint i f hfp hf (m i) (hm i)
  by_cases hne : ∃ i, (k i : ℝ) ≠ 0
  · refine Or.inr ⟨(∑ i, (k i : ℝ) ^ 2 + (∑ i, ∑ j, |(k i : ℝ) - k j|) / 2) / 2, ?_, ?_⟩
    · rw [hcval]
      simp only [hk, Complex.intCast_re]
      push_cast
      rfl
    · have := card_le_sum_sq_add_sum_abs (fun i ↦ ⟨k i, rfl⟩) hne
      linarith
  · push Not at hne
    refine Or.inl ?_
    have hz : ∀ i, m i = 0 := fun i ↦ by
      rw [hk]
      exact_mod_cast hne i
    rw [hcval]
    simp [hz]

/-- **The least nonzero quadratic Casimir of `sl_N`.** On a nonzero finite-dimensional
subrepresentation `p` on which `C = ½ Σ_{ij} e_{ij} e_{ji}` is the scalar `c`, this scalar is
real, and zero or at least `C_F = (N² - 1)/(2N)`, the value of the defining representation. -/
theorem eigenvalue_eq_zero_or_le (htr : ∑ i, e i i = 0) {p : Submodule ℂ M}
    [FiniteDimensional ℂ p] (hp : p ≠ ⊥) (hinv : ∀ i j, ∀ f ∈ p, e i j f ∈ p) {c : ℂ}
    (hc : ∀ f ∈ p, (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = c • f) :
    c = 0 ∨ ∃ t : ℝ, c = t ∧ ((Fintype.card n : ℝ) ^ 2 - 1) / (2 * Fintype.card n) ≤ t := by
  obtain ⟨f, -, hf, m, hm, hdiff, -, hcval⟩ := he.exists_weight hp hinv hc
  have hsum : ∑ i, m i = 0 := by
    have h := LinearMap.congr_fun htr f
    simp only [LinearMap.sum_apply, hm, ← Finset.sum_smul, LinearMap.zero_apply] at h
    exact (smul_eq_zero.1 h).resolve_right hf
  -- the weights are real
  have hreal : ∀ i, m i = ((m i).re : ℂ) := fun i ↦ by
    choose k hk using hdiff i
    have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
    have h1 : (Fintype.card n : ℂ) * m i = ∑ j, (k j : ℂ) := by
      simp only [← hk, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sub_zero]
    have h2 : m i = (((∑ j, k j : ℤ) : ℝ) / (Fintype.card n : ℝ) : ℝ) := by
      push_cast
      rw [eq_div_iff hN, mul_comm, h1]
    rw [h2, Complex.ofReal_re]
  set r : n → ℝ := fun i ↦ (m i).re with hr
  have hcval' : c = (((∑ i, r i ^ 2 + (∑ i, ∑ j, |r i - r j|) / 2) / 2 : ℝ) : ℂ) := by
    rw [hcval, Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hreal i)]
    push_cast
    rfl
  have hr0 : ∑ i, r i = 0 := by simpa [hr] using congrArg Complex.re hsum
  by_cases hne : ∃ i j, r i ≠ r j
  · refine Or.inr ⟨_, hcval', ?_⟩
    have h := le_sum_sq_add_sum_abs hr0 (fun i j ↦ by
      obtain ⟨k, hk⟩ := hdiff i j
      exact ⟨k, by simpa [hr] using congrArg Complex.re hk⟩) hne
    rw [mul_comm 2, ← div_div]
    linarith
  · push Not at hne
    refine Or.inl ?_
    have hz : ∀ i, r i = 0 := fun i ↦ by
      have h1 : (Fintype.card n : ℝ) * r i = 0 := by
        rw [← hr0, Finset.sum_congr rfl fun j _ ↦ hne j i]
        simp
      exact (mul_eq_zero.1 h1).resolve_left
        (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne')
    rw [hcval']
    simp [hz]

end IsUnits

end SpecialLinear

end LGT
