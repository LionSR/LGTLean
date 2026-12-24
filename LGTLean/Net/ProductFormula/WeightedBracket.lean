/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.DiagonalTerms

/-!
# Nested commutators measured by a seminorm, with weights

`LGTLean/Net/ProductFormula/DiagonalTerms.lean` bounds the norms of the nested commutators of terms
`h_a` and of commuting terms `D_i` of large norm by the commutators of the `D_i` with the `h_a`. If
these commutators are not bounded uniformly either, such as for electric energies without a cutoff,
the nested commutators can still be bounded on vectors with moments of a weight. This file contains
the algebra of this estimate.

* `ProductFormula.sum_nestedNorm_le_of_seed`: the sum of the nested commutators of length `p + 1`,
  measured by any seminorm `ν`, is at most `M p! ∑_a c_a (2 (g + δ_a))^p` if `ν` is at most `M`
  times the formal bound on the brackets that grow from the term `a`. The bounds `δ_a` of the
  commutators with the `D_i` may depend on the first term `a`, so that only terms near `a` matter.
* `ProductFormula.IsRescaled`: let `P_i` be commuting elements, the inverses of the weights. The
  element `X` is bounded by `B` relative to the word `w` of weights if `X P_w P_v = P_v Y` with
  `‖Y‖ ≤ B` for every word `v` such that `v` and `w` have together at most `N` letters. This is
  multiplicative (`ProductFormula.IsRescaled.mul`), so that a bound of the dressed terms
  `[D_{i_1}, … [D_{i_n}, h_a]]` gives one of all brackets
  (`ProductFormula.Bracket.isRescaled_eval`).

These statements mention no gauge theory and belong in QICLean.

*Source.* The sum over nested commutators is that of Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `local.tex`, lines 1–80; the weights are not in the source.
-/

open Finset
open scoped Nat

namespace ProductFormula

section Seed

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {T I : Type*} [Fintype T] [Fintype I]
  {h : T → 𝔸} {D : I → 𝔸} {c : T → ℝ} {g : ℝ} {r : T → T → Prop} [DecidableRel r]
  {ν : Seminorm ℝ 𝔸} {M : ℝ}

/-- A sum over the terms related to one of the letters of a list. -/
private theorem sum_exists_mem_related_le (hc : ∀ a, 0 ≤ c a) (hg : ∀ a, ∑ b with r a b, c b ≤ g)
    [∀ (l : List T) b, Decidable (∃ a ∈ l, r a b)] (l : List T) :
    ∑ b, (if ∃ a ∈ l, r a b then c b else 0) ≤ l.length * g := by
  induction l with
  | nil => simp
  | cons a l ihl =>
    have h3 : ∀ b, (if ∃ a' ∈ a :: l, r a' b then c b else 0) ≤
        (if r a b then c b else 0) + if ∃ a' ∈ l, r a' b then c b else 0 := fun b ↦ by
      have hcb := hc b
      simp only [List.mem_cons, exists_eq_or_imp]
      by_cases p1 : r a b <;> by_cases p2 : ∃ a' ∈ l, r a' b <;> simp [p1, p2, hcb]
    refine (sum_le_sum fun b _ ↦ h3 b).trans ?_
    rw [sum_add_distrib, ← sum_filter, List.length_cons]
    push_cast
    linarith [hg a]

/-- **The nested commutators of `n` terms with a bracket**, measured by a seminorm `ν`. The
predicate `Q n` contains the brackets from which `n` more commutators are formed; `ν` is at most
`M` times the formal bound on those with `n = 0`. -/
theorem nestedNorm_eval_le_of_invariant (hc : ∀ a, 0 ≤ c a) {d : T → I → ℝ} {δ : ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hδ : ∀ a, ∑ i, d a i ≤ δ)
    (hr : ∀ a b, ¬r a b → ∀ w, Commute (h b) (adWord D w (h a)))
    (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hδ0 : 0 ≤ δ) (hg0 : 0 ≤ g) (hM : 0 ≤ M)
    {Q : ℕ → Bracket T I → Prop} (hν : ∀ e, Q 0 e → ν (e.eval h D) ≤ M * e.bound c d)
    (hQh : ∀ n e b, Q (n + 1) e → (∃ a ∈ e.letters, r a b) → Q n (.lie (.term b []) e))
    (hQD : ∀ n e i, Q (n + 1) e → ∀ e' ∈ e.derive i, Q n e') (n : ℕ) (e : Bracket T I)
    (he : Q n e) : nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) n (e.eval h D) ≤
      M * (e.bound c d * (2 * g + δ) ^ n * e.letters.length.ascFactorial n) := by
  classical
  induction n generalizing e with
  | zero => simpa [nestedNorm] using hν e he
  | succ n ih =>
    set m := e.letters.length with hm
    set B := e.bound c d with hB
    have hB0 : 0 ≤ B := Bracket.bound_nonneg hc hd e
    set K : ℝ := (2 * g + δ) ^ n * (m + 1).ascFactorial n with hK
    have hK0 : 0 ≤ K := by positivity
    have h1 : ∀ b, nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) n ⁅h b, e.eval h D⁆ ≤
        (if ∃ a ∈ e.letters, r a b then c b else 0) * (M * (2 * B * K)) := fun b ↦ by
      split_ifs with hrb
      · refine (ih (.lie (.term b []) e) (hQh n e b he hrb)).trans_eq ?_
        rw [show (Bracket.lie (.term b []) e).letters.length = m + 1 by
          simp [Bracket.letters, hm, add_comm]]
        simp only [Bracket.bound, List.map_nil, List.prod_nil, mul_one, hK, hB]
        ring
      · push Not at hrb
        rw [(Bracket.commute_eval hr hrb).lie_eq, nestedNorm_zero, zero_mul]
    have h2 := sum_exists_mem_related_le hc hg e.letters
    have h4 : ∑ i, nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) n ⁅D i, e.eval h D⁆ ≤
        M * (m * δ * B * K) := by
      have hle : (m.ascFactorial n : ℝ) ≤ (m + 1).ascFactorial n :=
        Nat.cast_le.mpr (Nat.ascFactorial_le n (Nat.le_succ m))
      have h5 : ∀ i, nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) n ⁅D i, e.eval h D⁆ ≤
          ((e.derive i).map (Bracket.bound c d)).sum * (M * K) := fun i ↦ by
        rw [Bracket.lie_eval]
        refine (nestedNorm_list_sum_le _ _ n _).trans ?_
        rw [List.map_map, ← List.sum_map_mul_right]
        refine List.sum_le_sum fun e' he' ↦ ?_
        refine (ih e' (hQD n e i he e' he')).trans ?_
        rw [Bracket.letters_of_mem_derive he', hK, mul_left_comm _ M, mul_assoc (e'.bound c d)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (by positivity)) (Bracket.bound_nonneg hc hd e')) hM
      refine (sum_le_sum fun i _ ↦ h5 i).trans ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (Bracket.sum_bound_derive_le hc hd hδ e)
        (by positivity)).trans_eq ?_
      ring
    have h6 : (m : ℝ) * (m + 1).ascFactorial n = m.ascFactorial (n + 1) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      push_cast
      rfl
    simp only [nestedNorm, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    refine (add_le_add (sum_le_sum fun b _ ↦ h1 b) h4).trans ?_
    rw [← sum_mul]
    refine (add_le_add_left (mul_le_mul_of_nonneg_right h2 (by positivity)) _).trans_eq ?_
    rw [← h6, hK, pow_succ]
    ring

/-- **The sum of the nested commutators, by their first term.** Let the `D_i` commute with each
other and let `h_b` commute with the `[D_{i_1}, … [D_{i_n}, h_a]]` unless `r a b`, where
`∑_{b : r a b} c_b ≤ g`. For every term `a` let `Q a n` contain the brackets that grow from `a` and
from which `n` more commutators are formed, and let `ν` be at most `M` times the bound of the
brackets in `Q a 0`, formed with numbers `d_a(b, i)` such that `∑_i d_a(b, i) ≤ δ_a`. For `p ≥ 1`
the sum of `ν` over the nested commutators of length `p + 1` of all terms `h_a`, `D_i` is at most
`M p! ∑_a c_a (2 (g + δ_a))^p`. -/
theorem sum_nestedNorm_le_of_seed (hc : ∀ a, 0 ≤ c a) {d : T → T → I → ℝ} {δ : T → ℝ}
    (hd : ∀ a b i, 0 ≤ d a b i) (hδ : ∀ a b, ∑ i, d a b i ≤ δ a)
    (hr : ∀ a b, ¬r a b → ∀ w, Commute (h b) (adWord D w (h a)))
    (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hD : ∀ i j, Commute (D i) (D j)) (hM : 0 ≤ M)
    {Q : T → ℕ → Bracket T I → Prop}
    (hν : ∀ a e, Q a 0 e → ν (e.eval h D) ≤ M * e.bound c (d a))
    (hQh : ∀ a n e b, Q a (n + 1) e → (∃ a' ∈ e.letters, r a' b) → Q a n (.lie (.term b []) e))
    (hQD : ∀ a n e i, Q a (n + 1) e → ∀ e' ∈ e.derive i, Q a n e') {p : ℕ} (hp : 1 ≤ p)
    (hQ : ∀ a, Q a p (.term a [])) :
    ∑ y, nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) p (Sum.elim h D y) ≤
      M * (p ! * ∑ a, c a * (2 * (g + δ a)) ^ p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hδ0 : ∀ a, 0 ≤ δ a := fun a ↦ (sum_nonneg fun i _ ↦ hd a a i).trans (hδ a a)
  have hg0 : T → 0 ≤ g := fun a ↦ (sum_nonneg fun b _ ↦ hc b).trans (hg a)
  have h1 : ∀ a, nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) (q + 1) (h a) ≤
      M * (c a * ((2 * g + δ a) ^ (q + 1) * (q + 1)!)) := fun a ↦ by
    simpa [Bracket.eval, Bracket.bound, Bracket.letters, Nat.one_ascFactorial, mul_assoc] using
      nestedNorm_eval_le_of_invariant hc (hd a) (hδ a) hr hg (hδ0 a) (hg0 a) hM (hν a) (hQh a)
        (hQD a) (q + 1) (.term a []) (hQ a)
  have h2 : ∀ i, nestedNorm ν (Sum.elim h D) (fun _ ↦ 1) (q + 1) (D i) ≤
      ∑ a, M * (d a a i * (c a * ((2 * g + δ a) ^ q * q !))) := fun i ↦ by
    simp only [nestedNorm, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      (hD _ _).lie_eq, nestedNorm_zero, sum_const_zero, add_zero]
    refine sum_le_sum fun a _ ↦ ?_
    rw [show ⁅h a, D i⁆ = -⁅D i, h a⁆ by simp only [Ring.lie_def]; noncomm_ring, nestedNorm_neg]
    refine le_of_le_of_eq (nestedNorm_eval_le_of_invariant hc (hd a) (hδ a) hr hg (hδ0 a) (hg0 a)
      hM (hν a) (hQh a) (hQD a) q (.term a [i])
      (hQD a q _ i (hQ a) _ (by simp [Bracket.derive]))) ?_
    simp only [Bracket.bound, Bracket.letters, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.length_singleton, Nat.one_ascFactorial]
    ring
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (add_le_add (sum_le_sum fun a _ ↦ h1 a) ((sum_le_sum fun i _ ↦ h2 i).trans_eq
    sum_comm)).trans ?_
  rw [← sum_add_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have hg0 := hg0 a
  have hδ0 := hδ0 a
  have hca := hc a
  rw [← mul_sum, ← mul_add, ← sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hM
  have h4 : (2 * g + δ a) ^ q ≤ (2 * (g + δ a)) ^ q :=
    pow_le_pow_left₀ (by positivity) (by linarith) q
  have h5 : (q ! : ℝ) ≤ (q + 1)! := Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ q))
  calc c a * ((2 * g + δ a) ^ (q + 1) * (q + 1)!) +
        (∑ i, d a a i) * (c a * ((2 * g + δ a) ^ q * q !))
      ≤ c a * ((2 * g + δ a) ^ (q + 1) * (q + 1)!) +
        δ a * (c a * ((2 * g + δ a) ^ q * (q + 1)!)) := by
        gcongr
        exact hδ a a
    _ = (q + 1)! * (c a * ((2 * g + δ a) ^ q * (2 * (g + δ a)))) := by rw [pow_succ]; ring
    _ ≤ (q + 1)! * (c a * ((2 * (g + δ a)) ^ q * (2 * (g + δ a)))) := by gcongr
    _ = _ := by rw [Nat.succ_eq_add_one, pow_succ (2 * (g + δ a))]

end Seed

/-! ### Weights -/

section Rescaled

variable {𝔸 I T : Type*} [NormedRing 𝔸] {P : I → 𝔸} {N : ℕ}

/-- **Bounds relative to weights.** For commuting elements `P_i`, the inverses of weights, and
`P_w = P_{i_1} ⋯ P_{i_n}` for a word `w`, the element `X` is bounded by `B` relative to `w`: for
every word `v` such that `v` and `w` have at most `N` letters together, `X P_w P_v = P_v Y` with
`‖Y‖ ≤ B`. -/
def IsRescaled (P : I → 𝔸) (N : ℕ) (X : 𝔸) (w : List I) (B : ℝ) : Prop :=
  ∀ v : List I, v.length + w.length ≤ N →
    ∃ Y, ‖Y‖ ≤ B ∧ X * (w.map P).prod * (v.map P).prod = (v.map P).prod * Y

theorem commute_prod_map (hP : ∀ i j, Commute (P i) (P j)) (w v : List I) :
    Commute (w.map P).prod (v.map P).prod := by
  refine Commute.list_prod_left _ _ fun x hx ↦ Commute.list_prod_right _ _ fun y hy ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact hP i j

/-- Relative bounds are multiplicative. -/
theorem IsRescaled.mul (hP : ∀ i j, Commute (P i) (P j)) {X X' : 𝔸} {w w' : List I} {B B' : ℝ}
    (hX : IsRescaled P N X w B) (hX' : IsRescaled P N X' w' B') (hB : 0 ≤ B) :
    IsRescaled P N (X * X') (w ++ w') (B * B') := fun v hv ↦ by
  rw [List.length_append] at hv
  obtain ⟨Y', hY', h1⟩ := hX' (w ++ v) (by rw [List.length_append]; omega)
  obtain ⟨Y, hY, h2⟩ := hX v (by omega)
  refine ⟨Y * Y', (norm_mul_le _ _).trans (mul_le_mul hY hY' (norm_nonneg _) hB), ?_⟩
  rw [List.map_append, List.prod_append] at h1 ⊢
  calc X * X' * ((w.map P).prod * (w'.map P).prod) * (v.map P).prod
      = X * (X' * (w'.map P).prod * ((w.map P).prod * (v.map P).prod)) := by
        rw [(commute_prod_map hP w w').eq]; simp only [mul_assoc]
    _ = X * (w.map P).prod * (v.map P).prod * Y' := by rw [h1]; simp only [mul_assoc]
    _ = _ := by rw [h2, mul_assoc]

/-- Relative bounds of commutators. -/
theorem IsRescaled.lie (hP : ∀ i j, Commute (P i) (P j)) {X X' : 𝔸} {w w' : List I} {B B' : ℝ}
    (hX : IsRescaled P N X w B) (hX' : IsRescaled P N X' w' B') (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    IsRescaled P N ⁅X, X'⁆ (w ++ w') (2 * (B * B')) := fun v hv ↦ by
  obtain ⟨Y, hY, h1⟩ := hX.mul hP hX' hB v hv
  obtain ⟨Y', hY', h2⟩ := hX'.mul hP hX hB' v (by
    rw [List.length_append] at hv ⊢; omega)
  refine ⟨Y - Y', (norm_sub_le _ _).trans ((add_le_add hY hY').trans_eq (by ring)), ?_⟩
  rw [List.map_append, List.prod_append, (commute_prod_map hP w' w).eq, ← List.prod_append,
    ← List.map_append] at h2
  rw [Ring.lie_def, sub_mul, sub_mul, h1, h2, mul_sub]

/-- Relative bounds are preserved by scalars of modulus at most one. -/
theorem IsRescaled.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 𝔸] {X : 𝔸} {w : List I}
    {B : ℝ} (hX : IsRescaled P N X w B) {z : 𝕜} (hz : ‖z‖ ≤ 1) : IsRescaled P N (z • X) w B :=
  fun v hv ↦ by
    obtain ⟨Y, hY, h1⟩ := hX v hv
    refine ⟨z • Y, ?_, by rw [smul_mul_assoc, smul_mul_assoc, h1, mul_smul_comm]⟩
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg Y) hz).trans hY

theorem adWord_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 𝔸] (D : I → 𝔸) (z z' : 𝕜)
    (w : List I) (X : 𝔸) :
    adWord (fun i ↦ z • D i) w (z' • X) = (z ^ w.length * z') • adWord D w X := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [adWord_cons, adWord_cons, ih, Ring.lie_def, Ring.lie_def, smul_mul_smul_comm,
      smul_mul_smul_comm, List.length_cons, pow_succ', mul_comm _ z, ← mul_assoc, smul_sub]

namespace Bracket

/-- The letters `i` of the `D_i` that occur, with multiplicity. -/
def word : Bracket T I → List I
  | term _ w => w
  | lie e f => e.word ++ f.word

theorem length_word_of_mem_derive {i : I} {e e' : Bracket T I} (he : e' ∈ e.derive i) :
    e'.word.length = e.word.length + 1 := by
  induction e generalizing e' with
  | term a w => simp only [derive, List.mem_singleton] at he; subst he; rfl
  | lie e f ihe ihf =>
    simp only [derive, List.mem_append, List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · simp only [word, List.length_append, ihe hx]; omega
    · simp only [word, List.length_append, ihf hx]; omega

/-- **A bracket is bounded relative to the weights of its letters** if the dressed terms
`[D_{i_1}, … [D_{i_n}, h_a]]` of its letters `a` are. -/
theorem isRescaled_eval (hP : ∀ i j, Commute (P i) (P j)) {h : T → 𝔸} {D : I → 𝔸} {c : T → ℝ}
    {d : T → I → ℝ} (hc : ∀ a, 0 ≤ c a) (hd : ∀ a i, 0 ≤ d a i)
    (e : Bracket T I) (hb : ∀ a ∈ e.letters, ∀ w,
      IsRescaled P N (adWord D w (h a)) w (c a * (w.map (d a)).prod)) :
    IsRescaled P N (e.eval h D) e.word (e.bound c d) := by
  induction e with
  | term a w => exact hb a (by simp [letters]) w
  | lie e f ihe ihf =>
    exact (ihe fun a ha ↦ hb a (List.mem_append_left _ ha)).lie hP
      (ihf fun a ha ↦ hb a (List.mem_append_right _ ha)) (bound_nonneg hc hd e)
      (bound_nonneg hc hd f)

/-- A bracket with a letter `i` at a term `a` for which `[D_i, …]` vanishes is zero. -/
theorem eval_eq_zero_or {h : T → 𝔸} {D : I → 𝔸} {s : T → I → Prop}
    (hs : ∀ a w, (∃ i ∈ w, ¬s a i) → adWord D w (h a) = 0) (e : Bracket T I) :
    e.eval h D = 0 ∨ ∀ i ∈ e.word, ∃ a ∈ e.letters, s a i := by
  induction e with
  | term a w =>
    by_cases hw : ∃ i ∈ w, ¬s a i
    · exact .inl (hs a w hw)
    · push Not at hw
      exact .inr fun i hi ↦ ⟨a, by simp [letters], hw i hi⟩
  | lie e f ihe ihf =>
    rcases ihe with he | he
    · exact .inl (by rw [eval, he, Ring.lie_def, zero_mul, mul_zero, sub_zero])
    rcases ihf with hf | hf
    · exact .inl (by rw [eval, hf, Ring.lie_def, zero_mul, mul_zero, sub_zero])
    refine .inr fun i hi ↦ ?_
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨a, ha, h1⟩ := he i hi
      exact ⟨a, List.mem_append_left _ ha, h1⟩
    · obtain ⟨a, ha, h1⟩ := hf i hi
      exact ⟨a, List.mem_append_right _ ha, h1⟩

end Bracket

end Rescaled

/-! ### Terms within a number of steps -/

section Near

variable {T I : Type*} (r : T → T → Prop)

/-- The term `b` is reached from `a` in at most `n` steps of the relation `r`. -/
def Near : ℕ → T → T → Prop
  | 0, a, b => b = a
  | n + 1, a, b => Near n a b ∨ ∃ c, Near n a c ∧ r c b

theorem near_self (n : ℕ) (a : T) : Near r n a a := by
  induction n with
  | zero => rfl
  | succ n ih => exact .inl ih

/-- The brackets from which `n` more commutators are formed, in the nested commutators of length
`p + 1` that contain the term `a` first: the letters are within `p - n` steps of `a`, and there are
at most `p - n` letters `i`. -/
def Grown (p : ℕ) (a : T) (n : ℕ) (e : Bracket T I) : Prop :=
  n ≤ p ∧ (∀ b ∈ e.letters, Near r (p - n) a b) ∧ e.word.length + n ≤ p

variable {r} {p : ℕ} {a : T}

theorem grown_term : Grown r p a p (.term a [] : Bracket T I) :=
  ⟨le_rfl, by simp [Bracket.letters, Near], by simp [Bracket.word]⟩

theorem Grown.lie {n : ℕ} {e : Bracket T I} (h : Grown r p a (n + 1) e) {b : T}
    (hb : ∃ c ∈ e.letters, r c b) : Grown r p a n (.lie (.term b []) e) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : p - n = p - (n + 1) + 1 := by omega
  refine ⟨by omega, fun b' hb' ↦ ?_, by simp only [Bracket.word, List.nil_append]; omega⟩
  rw [hp]
  simp only [Bracket.letters, List.cons_append, List.nil_append, List.mem_cons] at hb'
  rcases hb' with rfl | hb'
  · obtain ⟨c, hc, hr⟩ := hb
    exact .inr ⟨c, h2 c hc, hr⟩
  · exact .inl (h2 b' hb')

theorem Grown.derive {n : ℕ} {e : Bracket T I} (h : Grown r p a (n + 1) e) {i : I}
    {e' : Bracket T I} (he : e' ∈ e.derive i) : Grown r p a n e' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : p - n = p - (n + 1) + 1 := by omega
  refine ⟨by omega, fun b hb ↦ ?_, ?_⟩
  · rw [Bracket.letters_of_mem_derive he] at hb
    rw [hp]
    exact .inl (h2 b hb)
  · rw [Bracket.length_word_of_mem_derive he]; omega

end Near

end ProductFormula
