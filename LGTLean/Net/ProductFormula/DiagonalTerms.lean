/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalTerms

/-!
# Nested commutators with commuting terms of large norm

Consider `∑_i D_i + ∑_a h_a` in a normed algebra, where the `D_i` commute with each other and may
have a very large norm, such as electric energies on a large window of the flux, while the
commutators of the `D_i` with the terms `h_a` are moderate. The bound of
`LGTLean.Net.ProductFormula.LocalTerms` for the nested commutators contains the norms of all
terms. Here only the commutators of the `D_i` with the `h_a` enter: suppose

* `‖[D_{i_1}, … [D_{i_n}, h_a]]‖ ≤ c_a d_{a,i_1} ⋯ d_{a,i_n}` for all words, `∑_i d_{a,i} ≤ δ`;
* `h_b` commutes with all of these for a fixed `a` unless `r a b`, and `∑_{b : r a b} c_b ≤ g`.

Then, for `p ≥ 1`,

`∑ ‖[A_{k_{p+1}}, … [A_{k_2}, A_{k_1}]]‖ ≤ p! (2(g + δ))^p ∑_a c_a`,

the sum over all words of length `p + 1` in the terms `D_i` and `h_a`
(`ProductFormula.commutatorSum_le_of_diagonal`). No norm of a `D_i` appears, and the sum on the
right does not contain them either. For `D_i = 0` it is `ProductFormula.commutatorSum_le_of_local`.

The reason is that `[D_i, ·]` is a derivation: applied to a nested commutator of `m` of the terms
`h_a` it gives a sum of `m` nested commutators, in each of which one `h_a` is replaced by
`[D_i, h_a]`. Such expressions are recorded by `ProductFormula.Bracket`.

These statements mention no gauge theory and belong in QICLean.

*Source.* The commutator bound is that of Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854,
`theory.tex`, lines 269–282. That the commutator with a diagonal term grows slower with the cutoff
than the term itself is used for the bosonic energy `∑ ω_α (X_α² + P_α²) / 2` by Tong, Albert,
McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, section
`sec:bounding_the_nested_commutators` (lines 1386–1504).
-/

open Finset
open scoped Nat

namespace ProductFormula

section Bracket

variable {𝔸 T I : Type*} [NormedRing 𝔸]

/-- `[D_{i_1}, … [D_{i_n}, X]]` for the word `w = [i_1, …, i_n]`. -/
def adWord (D : I → 𝔸) (w : List I) (X : 𝔸) : 𝔸 :=
  w.foldr (fun i Y ↦ ⁅D i, Y⁆) X

@[simp] theorem adWord_nil (D : I → 𝔸) (X : 𝔸) : adWord D [] X = X := rfl

@[simp] theorem adWord_cons (D : I → 𝔸) (i : I) (w : List I) (X : 𝔸) :
    adWord D (i :: w) X = ⁅D i, adWord D w X⁆ := rfl

/-- An element commuting with `X` and with all `D i` of the word commutes with `adWord D w X`. -/
theorem commute_adWord {D : I → 𝔸} {w : List I} {X Y : 𝔸} (hX : Commute Y X)
    (hD : ∀ i ∈ w, Commute Y (D i)) : Commute Y (adWord D w X) := by
  induction w with
  | nil => exact hX
  | cons i w ih =>
    have h1 := hD i List.mem_cons_self
    have h2 := ih fun j hj ↦ hD j (List.mem_cons_of_mem _ hj)
    rw [adWord_cons, Ring.lie_def]
    exact (h1.mul_right h2).sub_right (h2.mul_right h1)

/-- Nested commutators of terms `h_a` dressed with words of the `D_i`: a leaf `term a w` stands for
`[D_{i_1}, … [D_{i_n}, h_a]]`, a node for the commutator. -/
inductive Bracket (T I : Type*) : Type _
  /-- A dressed term. -/
  | term (a : T) (w : List I) : Bracket T I
  /-- The commutator of two expressions. -/
  | lie (e f : Bracket T I) : Bracket T I

namespace Bracket

/-- The element of the algebra. -/
def eval (h : T → 𝔸) (D : I → 𝔸) : Bracket T I → 𝔸
  | term a w => adWord D w (h a)
  | lie e f => ⁅e.eval h D, f.eval h D⁆

/-- The terms `h_a` that occur, with multiplicity. -/
def letters : Bracket T I → List T
  | term a _ => [a]
  | lie e f => e.letters ++ f.letters

/-- The bound of the norm: `c_a ∏ d_{a,i}` for a leaf and `2 B B'` for a commutator. -/
def bound (c : T → ℝ) (d : T → I → ℝ) : Bracket T I → ℝ
  | term a w => c a * (w.map (d a)).prod
  | lie e f => 2 * (e.bound c d * f.bound c d)

/-- The summands of the derivation `[D_i, ·]`: one leaf gets the additional letter `i`. -/
def derive (i : I) : Bracket T I → List (Bracket T I)
  | term a w => [term a (i :: w)]
  | lie e f => (e.derive i).map (lie · f) ++ (f.derive i).map (lie e ·)

theorem letters_of_mem_derive {i : I} {e e' : Bracket T I} (he : e' ∈ e.derive i) :
    e'.letters = e.letters := by
  induction e generalizing e' with
  | term a w => simp only [derive, List.mem_singleton] at he; subst he; rfl
  | lie e f ihe ihf =>
    simp only [derive, List.mem_append, List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [letters, letters, ihe hx]
    · rw [letters, letters, ihf hx]

theorem lie_eval (h : T → 𝔸) (D : I → 𝔸) (i : I) (e : Bracket T I) :
    ⁅D i, e.eval h D⁆ = ((e.derive i).map (eval h D)).sum := by
  have hl : ∀ (l : List (Bracket T I)) (f : Bracket T I),
      ((l.map (lie · f)).map (eval h D)).sum = ⁅(l.map (eval h D)).sum, f.eval h D⁆ := fun l f ↦ by
    induction l with
    | nil => simp [Ring.lie_def]
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, eval]
      simp only [Ring.lie_def]; noncomm_ring
  have hr : ∀ (l : List (Bracket T I)) (f : Bracket T I),
      ((l.map (lie f ·)).map (eval h D)).sum = ⁅f.eval h D, (l.map (eval h D)).sum⁆ := fun l f ↦ by
    induction l with
    | nil => simp [Ring.lie_def]
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, eval]
      simp only [Ring.lie_def]; noncomm_ring
  induction e with
  | term a w => simp [eval, derive]
  | lie e f ihe ihf =>
    rw [derive, List.map_append, List.sum_append, hl, hr, ← ihe, ← ihf, eval]
    simp only [Ring.lie_def]; noncomm_ring

variable {c : T → ℝ} {d : T → I → ℝ}

theorem bound_nonneg (hc : ∀ a, 0 ≤ c a) (hd : ∀ a i, 0 ≤ d a i) (e : Bracket T I) :
    0 ≤ e.bound c d := by
  induction e with
  | term a w =>
    exact mul_nonneg (hc a) (List.prod_nonneg fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hd a i)
  | lie e f ihe ihf => exact mul_nonneg zero_le_two (mul_nonneg ihe ihf)

/-- The bounds of the summands of all derivations `[D_i, ·]` add up to at most `m δ` times the
bound of the expression, with `m` the number of its letters. -/
theorem sum_bound_derive_le [Fintype I] (hc : ∀ a, 0 ≤ c a) (hd : ∀ a i, 0 ≤ d a i) {δ : ℝ}
    (hδ : ∀ a, ∑ i, d a i ≤ δ) (e : Bracket T I) :
    ∑ i, ((e.derive i).map (bound c d)).sum ≤ e.letters.length * δ * e.bound c d := by
  have hl : ∀ (l : List (Bracket T I)) (f : Bracket T I),
      ((l.map (lie · f)).map (bound c d)).sum = 2 * ((l.map (bound c d)).sum * f.bound c d) :=
    fun l f ↦ by
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, bound]; ring
  have hr : ∀ (l : List (Bracket T I)) (f : Bracket T I),
      ((l.map (lie f ·)).map (bound c d)).sum = 2 * (f.bound c d * (l.map (bound c d)).sum) :=
    fun l f ↦ by
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, bound]; ring
  induction e with
  | term a w =>
    have h0 := bound_nonneg hc hd (term a w : Bracket T I)
    calc ∑ i, (((term a w : Bracket T I).derive i).map (bound c d)).sum
        = (∑ i, d a i) * (term a w : Bracket T I).bound c d := by
          rw [sum_mul]
          exact sum_congr rfl fun i _ ↦ by simp [derive, bound]; ring
      _ ≤ _ := by
          simpa [letters] using mul_le_mul_of_nonneg_right (hδ a) h0
  | lie e f ihe ihf =>
    have he := bound_nonneg hc hd e
    have hf := bound_nonneg hc hd f
    simp only [derive, List.map_append, List.sum_append, hl, hr, sum_add_distrib, ← mul_sum,
      ← sum_mul]
    have h1 := mul_le_mul_of_nonneg_right ihe hf
    have h2 := mul_le_mul_of_nonneg_left ihf he
    simp only [letters, List.length_append, bound]
    push_cast
    nlinarith

theorem norm_eval_le {h : T → 𝔸} {D : I → 𝔸}
    (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod) (e : Bracket T I) :
    ‖e.eval h D‖ ≤ e.bound c d := by
  induction e with
  | term a w => exact hb a w
  | lie e f ihe ihf =>
    refine (norm_lie_le_of_le ihe ihf).trans_eq ?_
    rw [bound]; ring

/-- `h_b` commutes with an expression none of whose letters is related to `b`. -/
theorem commute_eval {h : T → 𝔸} {D : I → 𝔸} {r : T → T → Prop}
    (hr : ∀ a b, ¬r a b → ∀ w, Commute (h b) (adWord D w (h a))) {b : T} {e : Bracket T I}
    (he : ∀ a ∈ e.letters, ¬r a b) : Commute (h b) (e.eval h D) := by
  induction e with
  | term a w => exact hr a b (he a (by simp [letters])) w
  | lie e f ihe ihf =>
    have h1 := ihe fun a ha ↦ he a (List.mem_append_left _ ha)
    have h2 := ihf fun a ha ↦ he a (List.mem_append_right _ ha)
    rw [eval, Ring.lie_def]
    exact (h1.mul_right h2).sub_right (h2.mul_right h1)

end Bracket

end Bracket

/-! ### The sum of the nested commutators -/

section Sum

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {T I : Type*} [Fintype T] [Fintype I]
  {h : T → 𝔸} {D : I → 𝔸} {c : T → ℝ} {d : T → I → ℝ} {δ g : ℝ} {r : T → T → Prop} [DecidableRel r]

theorem nestedNorm_neg {κ : Type*} [Fintype κ] (ν : Seminorm ℝ 𝔸) (A : κ → 𝔸)
    (w : κ → ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν A w n (-X) = nestedNorm ν A w n X := by
  induction n generalizing X with
  | zero => exact map_neg_eq_map ν X
  | succ n ih =>
    simp only [nestedNorm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show ⁅A k, -X⁆ = -⁅A k, X⁆ by simp only [Ring.lie_def]; noncomm_ring, ih]

theorem nestedNorm_list_sum_le {κ : Type*} [Fintype κ] (ν : Seminorm ℝ 𝔸)
    (A : κ → 𝔸) (n : ℕ) (l : List 𝔸) :
    nestedNorm ν A (fun _ ↦ 1) n l.sum ≤ (l.map (nestedNorm ν A (fun _ ↦ 1) n)).sum := by
  induction l with
  | nil => simp [nestedNorm_zero]
  | cons X l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (nestedNorm_add_le (fun _ ↦ zero_le_one) n _ _).trans (add_le_add_right ih _)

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
theorem nestedNorm_eval_le_of_invariant {ν : Seminorm ℝ 𝔸} {M : ℝ} (hc : ∀ a, 0 ≤ c a)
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

variable (hc : ∀ a, 0 ≤ c a) (hd : ∀ a i, 0 ≤ d a i)
  (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod) (hδ : ∀ a, ∑ i, d a i ≤ δ)
  (hr : ∀ a b, ¬r a b → ∀ w, Commute (h b) (adWord D w (h a)))
  (hg : ∀ a, ∑ b with r a b, c b ≤ g)
include hc hd hb hδ hr hg

/-- The nested commutators of `n` terms with an expression of `m` letters. -/
theorem nestedNorm_eval_le (hδ0 : 0 ≤ δ) (hg0 : 0 ≤ g) (n : ℕ) (e : Bracket T I) :
    nestedNorm (normSeminorm ℝ 𝔸) (Sum.elim h D) (fun _ ↦ 1) n (e.eval h D) ≤
      e.bound c d * (2 * g + δ) ^ n * e.letters.length.ascFactorial n := by
  simpa using nestedNorm_eval_le_of_invariant (M := 1) (Q := fun _ _ ↦ True) hc hd hδ hr hg hδ0 hg0
    zero_le_one (fun e _ ↦ by simpa using Bracket.norm_eval_le hb e) (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ trivial) n e trivial

/-- **Nested commutators with commuting terms of large norm.** Let the `D_i` commute with each
other, let `‖[D_{i_1}, … [D_{i_n}, h_a]]‖ ≤ c_a ∏_j d_{a,i_j}` for all words with
`∑_i d_{a,i} ≤ δ`, and let `h_b` commute with these unless `r a b`, where `∑_{b : r a b} c_b ≤ g`.
For `p ≥ 1` the sum of the norms of the nested commutators of length `p + 1` of all terms `h_a`,
`D_i` is at most `p! (2(g + δ))^p ∑_a c_a`. The norms of the `D_i` do not enter. -/
theorem commutatorSum_le_of_diagonal (hD : ∀ i j, Commute (D i) (D j)) {p : ℕ} (hp : 1 ≤ p) :
    commutatorSum (Sum.elim h D) p ≤ p ! * (2 * (g + δ)) ^ p * ∑ a, c a := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [commutatorSum_eq]
    simp [Fintype.sum_sum_type, nestedNorm, (hD _ _).lie_eq, nestedNorm_zero]
  have hδ0 : 0 ≤ δ := (sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀)
  have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ hc b).trans (hg a₀)
  have hC : 0 ≤ ∑ a, c a := sum_nonneg fun a _ ↦ hc a
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have h1 : ∀ a, nestedNorm (normSeminorm ℝ 𝔸) (Sum.elim h D) (fun _ ↦ 1) (q + 1) (h a) ≤
      c a * ((2 * g + δ) ^ (q + 1) * (q + 1)!) := fun a ↦ by
    simpa [Bracket.eval, Bracket.bound, Bracket.letters, Nat.one_ascFactorial, mul_assoc] using
      nestedNorm_eval_le hc hd hb hδ hr hg hδ0 hg0 (q + 1) (.term a [])
  have h2 : ∀ i, nestedNorm (normSeminorm ℝ 𝔸) (Sum.elim h D) (fun _ ↦ 1) (q + 1) (D i) ≤
      ∑ a, d a i * (c a * ((2 * g + δ) ^ q * q !)) := fun i ↦ by
    simp only [nestedNorm, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      (hD _ _).lie_eq, nestedNorm_zero, sum_const_zero, add_zero]
    refine sum_le_sum fun a _ ↦ ?_
    rw [show ⁅h a, D i⁆ = -⁅D i, h a⁆ by simp only [Ring.lie_def]; noncomm_ring, nestedNorm_neg]
    refine le_of_le_of_eq (nestedNorm_eval_le hc hd hb hδ hr hg hδ0 hg0 q (.term a [i])) ?_
    simp only [Bracket.bound, Bracket.letters, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.length_singleton, Nat.one_ascFactorial]
    ring
  rw [commutatorSum_eq, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hs := add_nonneg (mul_nonneg zero_le_two hg0) hδ0
  have h3 : ∑ i, ∑ a, d a i * (c a * ((2 * g + δ) ^ q * q !)) ≤
      δ * ((∑ a, c a) * ((2 * g + δ) ^ q * q !)) := by
    rw [sum_comm, sum_mul, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hδ a) (mul_nonneg (hc a) (by positivity))
  refine (add_le_add ((sum_le_sum fun a _ ↦ h1 a).trans_eq (sum_mul ..).symm)
    ((sum_le_sum fun i _ ↦ h2 i).trans h3)).trans ?_
  have h4 : (2 * g + δ) ^ q ≤ (2 * (g + δ)) ^ q := pow_le_pow_left₀ hs (by linarith) q
  have h5 : (q ! : ℝ) ≤ (q + 1)! := Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ q))
  calc (∑ a, c a) * ((2 * g + δ) ^ (q + 1) * (q + 1)!) +
        δ * ((∑ a, c a) * ((2 * g + δ) ^ q * q !))
      ≤ (∑ a, c a) * ((2 * g + δ) ^ (q + 1) * (q + 1)!) +
        δ * ((∑ a, c a) * ((2 * g + δ) ^ q * (q + 1)!)) := by gcongr
    _ = (q + 1)! * (2 * g + δ) ^ q * (2 * (g + δ)) * ∑ a, c a := by rw [pow_succ]; ring
    _ ≤ (q + 1)! * (2 * (g + δ)) ^ q * (2 * (g + δ)) * ∑ a, c a := by
        have : 0 ≤ g + δ := add_nonneg hg0 hδ0
        gcongr
    _ = _ := by rw [Nat.succ_eq_add_one, pow_succ (2 * (g + δ))]; ring

end Sum

end ProductFormula
