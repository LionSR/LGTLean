/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.CommutatorScaling
import LGTLean.Net.TrotterLocal

/-!
# Trotter error of any order for sums of local terms

Let `h_a`, `a ∈ T`, be finitely many elements of a normed ring such that `h_a` and `h_b` commute
unless `r a b`, and let `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`. The nested commutators of length
`p + 1` then satisfy

`∑_{a_1, …, a_{p+1}} ‖[h_{a_{p+1}}, … [h_{a_2}, h_{a_1}]]‖ ≤ p! (2g)^p ∑_a ‖h_a‖`,

since the `(j+1)`-st term has to be related to one of the `j` preceding ones. For terms of norm at
most `J`, each related to at most `Δ` terms, the right side is at most `p! (2ΔJ)^p J #T`: it is
proportional to the number of terms. Grouping the terms into parts does not increase the sum of the
nested commutators, so that the error of a product formula of order `p` over the parts is bounded by
the same quantity, for any grouping.

For terms on a set of sites, related when their supports meet, with supports of at most `k` sites
and `∑_{b ∋ x} ‖h_b‖ ≤ M` for every site `x`, one may take `g = k M`: this is the bound
`O(|||H|||_1^p ‖H‖_1)` of the source for `k`-local Hamiltonians, with an explicit constant.

The last section states the error for self-adjoint elements of a C*-algebra and for Suzuki's
formulas.

These statements mention no gauge theory and belong in QICLean.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local.tex`, lines 1–57 (`k`-local Hamiltonians), and `theory.tex`, lines 269–290.

## Main results

* `ProductFormula.commutatorSum_le_of_local` — `α̃_comm ≤ p! (2g)^p ∑_a ‖h_a‖`.
* `ProductFormula.commutatorSum_le_of_degree` — the bound `p! (2ΔJ)^p J #T`.
* `ProductFormula.sum_norm_meets_le` — `g = k M` for terms supported on at most `k` sites.
* `ProductFormula.sum_nestedNorm_parts_le`, `ProductFormula.commutatorSum_parts_le` — grouping terms
  into parts.
* `ProductFormula.norm_productFormula_pow_sub_exp_le_of_local` — the error of `N` steps.
* `ProductFormula.norm_suzuki_pow_sub_exp_le` — the error of `N` steps of `𝒮_{2k+2}` for
  self-adjoint elements of a C*-algebra.
-/

open NormedSpace Finset
open scoped Nat

namespace ProductFormula

/-! ### Nested commutators of local terms -/

/-- A sum over the terms related to one of the terms of `s` is at most the sum over `s` of the sums
over the terms related to each. -/
theorem sum_exists_related_le {T : Type*} [Fintype T] {r : T → T → Prop} [DecidableRel r]
    {f : T → ℝ} (hf : ∀ b, 0 ≤ f b) (s : Finset T) :
    ∑ b, (if ∃ a ∈ s, r a b then f b else 0) ≤ ∑ a ∈ s, ∑ b with r a b, f b := by
  calc _ ≤ ∑ b, ∑ a ∈ s, if r a b then f b else 0 := by
        refine sum_le_sum fun b _ ↦ ?_
        have h0 : ∀ a ∈ s, 0 ≤ if r a b then f b else 0 := fun a _ ↦ by
          split_ifs
          exacts [hf b, le_rfl]
        split_ifs with hb
        · obtain ⟨a, ha, hab⟩ := hb
          exact (ite_eq_left hab).symm.trans_le (single_le_sum h0 ha)
        · exact sum_nonneg h0
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ ↦ (sum_filter _ _).symm

section Local

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {T : Type*} [Fintype T] {h : T → 𝔸}
  {r : T → T → Prop} [DecidableRel r] (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ}
  (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
include hc hg

/-- The nested commutators of an element `X` that commutes with every `h_b` not related to one of
the at most `m` terms of `s`. -/
private theorem nestedNorm_le_of_local (hg0 : 0 ≤ g) (n : ℕ) {m : ℕ} {s : Finset T}
    (hs : s.card ≤ m) {X : 𝔸} (hX : ∀ b, (∀ a ∈ s, ¬r a b) → Commute (h b) X) :
    nestedNorm (normSeminorm ℝ 𝔸) h (fun _ ↦ 1) n X ≤ ‖X‖ * (2 * g) ^ n * m.ascFactorial n := by
  classical
  induction n generalizing m s X with
  | zero => simp [nestedNorm]
  | succ n ih =>
    set D : ℝ := (2 * g) ^ n * (m + 1).ascFactorial n with hD
    have hD0 : 0 ≤ D := by positivity
    have h1 : ∀ b, nestedNorm (normSeminorm ℝ 𝔸) h (fun _ ↦ 1) n ⁅h b, X⁆ ≤
        (if ∃ a ∈ s, r a b then ‖h b‖ else 0) * (2 * ‖X‖ * D) := fun b ↦ by
      split_ifs with hb
      · refine (ih (m := m + 1) (s := insert b s) ((card_insert_le _ _).trans (by omega))
          fun c hcs ↦ ?_).trans ?_
        · have h2 : Commute (h c) (h b) := (hc b c (hcs b (mem_insert_self b s))).symm
          have h3 : Commute (h c) X := hX c fun a ha ↦ hcs a (mem_insert_of_mem ha)
          rw [Ring.lie_def]
          exact (h2.mul_right h3).sub_right (h3.mul_right h2)
        · rw [mul_assoc, ← hD]
          refine (mul_le_mul_of_nonneg_right (norm_lie_le_of_le le_rfl le_rfl) hD0).trans_eq ?_
          ring
      · push Not at hb
        rw [(hX b hb).lie_eq, nestedNorm_zero, zero_mul]
    have h2 : ∑ b, (if ∃ a ∈ s, r a b then ‖h b‖ else 0) ≤ m * g := by
      calc _ ≤ ∑ _a ∈ s, g := (sum_exists_related_le (fun b ↦ norm_nonneg (h b)) s).trans
            (sum_le_sum fun a _ ↦ hg a)
        _ ≤ m * g := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hg0
    have h3 : (m : ℝ) * (m + 1).ascFactorial n = m.ascFactorial (n + 1) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      push_cast
      rfl
    simp only [nestedNorm, one_mul]
    refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [← h3, hD, pow_succ]
    ring

/-- **The nested commutators of a sum of local terms**: if `h_a` and `h_b` commute unless `r a b`,
and `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, then
`∑_{a_1, …, a_{p+1}} ‖[h_{a_{p+1}}, … [h_{a_2}, h_{a_1}]]‖ ≤ p! (2g)^p ∑_a ‖h_a‖`. The index set
and the relation are arbitrary. -/
theorem commutatorSum_le_of_local (p : ℕ) :
    commutatorSum h p ≤ p ! * (2 * g) ^ p * ∑ a, ‖h a‖ := by
  rw [commutatorSum_eq, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ norm_nonneg (h b)).trans (hg a)
  refine (nestedNorm_le_of_local hc hg hg0 p (m := 1) (s := {a}) (by simp)
    fun b hb ↦ (hc a b (hb a (mem_singleton_self a))).symm).trans_eq ?_
  rw [Nat.one_ascFactorial]
  ring

omit hg in
/-- **Extensive bound**: for terms of norm at most `J`, each related to at most `Δ` terms, the sum
of the nested commutators is at most `p! (2ΔJ)^p J` times the number of terms. -/
theorem commutatorSum_le_of_degree {J : ℝ} (hJ : ∀ a, ‖h a‖ ≤ J) {Δ : ℕ}
    (hΔ : ∀ a, (univ.filter (r a)).card ≤ Δ) (p : ℕ) :
    commutatorSum h p ≤ p ! * (2 * (Δ * J)) ^ p * (Fintype.card T * J) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · simp [commutatorSum_eq]
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ a₀)
  refine (commutatorSum_le_of_local hc (g := Δ * J) (fun a ↦ ?_) p).trans ?_
  · refine (sum_le_card_nsmul _ _ J fun b _ ↦ hJ b).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hΔ a)) hJ0
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_card_nsmul univ _ J fun b _ ↦ hJ b).trans_eq ?_
    rw [nsmul_eq_mul, card_univ]

end Local

section Support

variable {𝔸 : Type*} [NormedRing 𝔸] {T Λ : Type*} [Fintype T] [DecidableEq Λ] (h : T → 𝔸)
  (supp : T → Finset Λ)

/-- If `∑_{b ∋ x} ‖h_b‖ ≤ M` for every site `x`, then the terms that meet a set `s` of sites have
total norm at most `M #s`. -/
theorem sum_norm_meets_finset_le {M : ℝ} (hM : ∀ x, ∑ b with x ∈ supp b, ‖h b‖ ≤ M)
    (s : Finset Λ) : ∑ b with ¬Disjoint s (supp b), ‖h b‖ ≤ s.card * M := by
  calc _ ≤ ∑ b, ∑ x ∈ s, if x ∈ supp b then ‖h b‖ else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun b _ ↦ ?_
        have h0 : ∀ x ∈ s, 0 ≤ if x ∈ supp b then ‖h b‖ else 0 := fun x _ ↦ by
          split_ifs <;> simp
        by_cases hb : Disjoint s (supp b)
        · rw [ite_eq_right (not_not.mpr hb)]
          exact sum_nonneg h0
        · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hb
          rw [ite_eq_left hb]
          exact (ite_eq_left hx').symm.trans_le (single_le_sum h0 hx)
    _ ≤ ∑ _x ∈ s, M := by
        rw [sum_comm]
        exact sum_le_sum fun x _ ↦ by rw [← sum_filter]; exact hM x
    _ = s.card * M := by rw [sum_const, nsmul_eq_mul]

/-- **Terms supported on at most `k` sites** (arXiv:1912.08854, `local.tex`): if every support has
at most `k` sites and `∑_{b ∋ x} ‖h_b‖ ≤ M` for every site `x`, then the terms that meet a given one
have total norm at most `k M`. -/
theorem sum_norm_meets_le {k : ℕ} (hk : ∀ a, (supp a).card ≤ k) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ∑ b with x ∈ supp b, ‖h b‖ ≤ M) (a : T) :
    ∑ b with ¬Disjoint (supp a) (supp b), ‖h b‖ ≤ k * M :=
  (sum_norm_meets_finset_le h supp hM (supp a)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk a)) hM0)

end Support

/-! ### Grouping terms into parts -/

section Parts

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {T κ : Type*} [Fintype T]
  [Fintype κ] [DecidableEq κ] (ν : Seminorm ℝ 𝔸) (h : T → 𝔸) (grp : T → κ)

/-- Nested norms of the parts are at most those of the terms. -/
theorem nestedNorm_parts_le (n : ℕ) (X : 𝔸) :
    nestedNorm ν (fun k ↦ ∑ a with grp a = k, h a) (fun _ ↦ 1) n X ≤
      nestedNorm ν h (fun _ ↦ 1) n X := by
  induction n generalizing X with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [nestedNorm, one_mul]
    rw [← sum_fiberwise univ grp]
    refine sum_le_sum fun k _ ↦ (ih _).trans ?_
    rw [finset_sum_lie]
    exact nestedNorm_sum_le (fun _ ↦ zero_le_one) n _ _

/-- **Grouping the terms into parts** `H_k = ∑_{grp a = k} h_a` does not increase the sum of the
nested commutators, measured by any seminorm. -/
theorem sum_nestedNorm_parts_le (p : ℕ) :
    ∑ k, nestedNorm ν (fun k ↦ ∑ a with grp a = k, h a) (fun _ ↦ 1) p (∑ a with grp a = k, h a) ≤
      ∑ a, nestedNorm ν h (fun _ ↦ 1) p (h a) := by
  rw [← sum_fiberwise univ grp]
  exact sum_le_sum fun k _ ↦ (nestedNorm_parts_le ν h grp p _).trans
    (nestedNorm_sum_le (fun _ ↦ zero_le_one) p _ _)

omit ν in
/-- **Grouping the terms into parts** does not increase `α̃_comm`. -/
theorem commutatorSum_parts_le (p : ℕ) :
    commutatorSum (fun k ↦ ∑ a with grp a = k, h a) p ≤ commutatorSum h p := by
  rw [commutatorSum_eq, commutatorSum_eq]
  exact sum_nestedNorm_parts_le _ h grp p

end Parts

/-! ### The Trotter error of a sum of local terms -/

section Error

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {T κ : Type*}
  [Fintype T] [Finite κ] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ} {r : T → T → Prop}
  [DecidableRel r]

/-- **The Trotter error of order `p` of a sum of local terms.** Let `h_a` and `h_b` commute unless
`r a b`, let `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, and let the terms be grouped into parts
`A_k = ∑_{grp a = k} h_a` such that every `e^{uA_k}`, `u` real, is a contraction. If the product
formula `l` for the parts has order `p ≥ 1` for `∑_a h_a` and `∑_{j : k_j = k} |a_j| ≤ c` for
every `k`, then `N` steps have error at most
`c^{p+1}/(p+1) |t|^{p+1}/N^p p! (2g)^p ∑_a ‖h_a‖`. -/
theorem norm_productFormula_pow_sub_exp_le_of_local
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hA : ∀ k, ExpGrowth (∑ a with grp a = k, h a) 0) {l : List (ℝ × κ)} {c : ℝ} (hc0 : 0 ≤ c)
    (hl : ∀ k, weight l k ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun k ↦ ∑ a with grp a = k, h a) l (t / N) ^ N - exp (t • ∑ a, h a)‖ ≤
      c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (2 * g) ^ p * ∑ a, ‖h a‖) := by
  have := Fintype.ofFinite κ
  have h1 := norm_productFormula_pow_sub_exp_le hA hl hp hS t hN
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((commutatorSum_parts_le h grp p).trans (commutatorSum_le_of_local hc hg p)) (by positivity))

end Error

/-! ### Self-adjoint elements of a C*-algebra -/

section SelfAdjoint

variable {𝔸 κ : Type*}

/-- Scaling the elements by a complex number. -/
theorem commutatorSum_smul [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [Fintype κ] (A : κ → 𝔸) (z : ℂ)
    (p : ℕ) : commutatorSum (fun k ↦ z • A k) p = ‖z‖ ^ (p + 1) * commutatorSum A p := by
  have h1 : ∀ (n : ℕ) (a : ℂ) (X : 𝔸),
      nestedNorm (normSeminorm ℝ 𝔸) (fun k ↦ z • A k) (fun _ ↦ 1) n (a • X) =
        ‖a‖ * ‖z‖ ^ n * nestedNorm (normSeminorm ℝ 𝔸) A (fun _ ↦ 1) n X := by
    intro n
    induction n with
    | zero => intro a X; simp [nestedNorm, norm_smul]
    | succ n ih =>
      intro a X
      have h2 : ∀ k, ⁅z • A k, a • X⁆ = (z * a) • ⁅A k, X⁆ := fun k ↦ by
        rw [Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a z,
          smul_sub]
      simp only [nestedNorm, one_mul, h2, ih, mul_sum, norm_mul]
      exact sum_congr rfl fun k _ ↦ by ring
  rw [commutatorSum_eq, commutatorSum_eq, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [h1, pow_succ]; ring

variable [CStarAlgebra 𝔸]

/-- The exponentials `e^{-iuH}` of a self-adjoint element of a C*-algebra are contractions. -/
theorem expGrowth_neg_I_smul {H : 𝔸} (hH : IsSelfAdjoint H) : ExpGrowth ((-Complex.I) • H) 0 :=
  expGrowth_zero_iff.mpr fun u ↦ by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
    exact norm_exp_neg_I_smul_le_one hH u

variable [Fintype κ] {H : κ → 𝔸} (hH : ∀ k, IsSelfAdjoint (H k))
include hH

/-- **Trotter error with commutator scaling for self-adjoint elements** of a C*-algebra
(arXiv:1912.08854, `theory.tex`, `thm:trotter_error_comm_scaling` and
`cor:trotter_number_comm_scaling` for physical Hamiltonians): `N` steps of a formula of order
`p ≥ 1` with `∑_{j : k_j = k} |a_j| ≤ c` satisfy
`‖𝒮(t/N)^N - e^{-itH}‖ ≤ c^{p+1}/(p+1) |t|^{p+1}/N^p ∑ ‖[H_{k_{p+1}}, … [H_{k_2}, H_{k_1}]]‖`. -/
theorem norm_productFormula_pow_sub_exp_le_of_isSelfAdjoint [DecidableEq κ] {l : List (ℝ × κ)}
    {c : ℝ} (hl : ∀ k, weight l k ≤ c) {p : ℕ} (hp : 1 ≤ p) {K : 𝔸}
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • H k) l) ((-Complex.I) • K) p) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun k ↦ (-Complex.I) • H k) l (t / N) ^ N - exp ((-Complex.I * t) • K)‖ ≤
      c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) * commutatorSum H p := by
  have h1 := norm_productFormula_pow_sub_exp_le (fun k ↦ expGrowth_neg_I_smul (hH k)) hl hp hS t hN
  rwa [commutatorSum_smul, norm_neg, Complex.norm_I, one_pow, one_mul, ← Complex.coe_smul,
    smul_smul, mul_comm (t : ℂ), show ∑ k, weight l k * (0 : ℝ) = 0 by simp, mul_zero,
    Real.exp_zero, mul_one] at h1

/-- **The error of Suzuki's formulas.** For self-adjoint `H_k` in a C*-algebra, the sum
`H = ∑_k H_k` and any order `order` of the summands, `N` steps of `𝒮_{2k+2}` satisfy
`‖𝒮_{2k+2}(t/N)^N - e^{-itH}‖ ≤ (7/3)^{k(2k+3)}/(2k+3) |t|^{2k+3}/N^{2k+2}
∑ ‖[H_{k_{2k+3}}, … [H_{k_2}, H_{k_1}]]‖`. -/
theorem norm_suzuki_pow_sub_exp_le {order : List κ} (horder : order.Perm univ.toList) (k : ℕ)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula (fun j ↦ (-Complex.I) • H j) (suzukiList order k) (t / N) ^ N -
        exp ((-Complex.I * t) • ∑ j, H j)‖ ≤
      ((7 / 3) ^ k) ^ (2 * k + 3) / (2 * k + 3) * (|t| ^ (2 * k + 3) / N ^ (2 * k + 2)) *
        commutatorSum H (2 * k + 2) := by
  classical
  have hcount : ∀ j, order.count j = 1 := fun j ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ j))]
  have hS := isOrder_suzukiList (fun j ↦ (-Complex.I) • H j) order k
  rw [gen_smul, gen_eq_sum H horder] at hS
  refine (norm_productFormula_pow_sub_exp_le_of_isSelfAdjoint hH (c := (7 / 3) ^ k) (fun j ↦ by
    simpa [hcount j] using weight_suzukiList_le order k j) (by omega) hS t hN).trans_eq ?_
  push_cast
  ring_nf

end SelfAdjoint

end ProductFormula
