/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OnSitePropagation
import LGTLean.Net.ProductFormula.Conjugation
import LGTLean.Net.ProductFormula.DiagonalTerms

/-!
# Trotter error of a local observable, with on-site terms of any size

Let `H = ∑_i D_i + ∑_a h_a` be a finite sum of self-adjoint elements of a C*-algebra. The terms
`h_a` are local, that is `h_a` and `h_b` commute unless `r a b`. The terms `D_i` commute with each
other and are on-site, that is a `D_i` that does not commute with `h_a` commutes with every `h_b`
unrelated to `a`. The `D_i` may have a very large norm, such as electric energies on a large window
of the flux; what enters is the size of their commutators with the `h_a`,

`‖[D_{i_1}, … [D_{i_n}, h_a]]‖ ≤ c_a d_{a,i_1} ⋯ d_{a,i_n}`, `∑_i d_{a,i} ≤ δ`,
`∑_{b : r a b} c_b ≤ g`.

Let `𝒮` be a product formula of order `p ≥ 1` for any grouping of all terms into parts, with
`∑_{j : k_j = k} |a_j| ≤ γ` for every part. For an observable `O` that commutes with the `h_a`,
`a ∉ s`, and with the `D_i` that do not commute with them, `N ≥ 8 g γ |t|` steps satisfy

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ‖O‖ ∑_{a ∈ s} c_a`

(`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le`). The number of terms does not
appear, and neither do the norms of the `D_i`: the exponent and the least number of steps contain
only `g`, and `δ` enters as in the error of the state.

*Proof.* The conjugation by `𝒮(t)` is the product formula of the operators `[A_k, ·]` applied to
the vector `O`, so that `ProductFormula.norm_productFormula_sub_exp_smul_le` applies with the
seminorm `ψ(X) = sup_z ‖[X, z]‖`, `z` running through the path of `O` under the exponentials.

* `ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))`, and `[D_i, ·]` is a derivation. The sum of `ψ` over the
  nested commutators of length `p + 1` is then at most `(p+1)! (2(g+δ))^p ∑_a q_a`, where `q_a`
  bounds the `ψ([D_{i_1}, … [D_{i_n}, h_a]]) / ∏_j d_{a,i_j}`
  (`ProductFormula.sum_nestedNorm_le_of_diagonal`).
* Let `P_a` be the elements of norm at most `c_a` that commute with everything with which `h_a` and
  its `D_i` commute. This set contains the elements `[D_{i_1}, … [D_{i_n}, h_a]] / ∏_j d_{a,i_j}`,
  and is invariant under the evolution of the on-site terms, so that these drop out of the growth of
  `q_a = sup_z sup_{B ∈ P_a} ‖[B, z]‖` along the path, as in `LGTLean.Net.OnSitePropagation`. Hence
  `∑_a q_a ≤ ∑_a sup_{B ∈ P_a} ‖[B, O]‖ + 4gγ|t| ∑_a q_a`, a Lieb–Robinson bound for the sum of the
  commutators, in which no distance is needed.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex`, and `app.tex`, lines 198–317, for local observables of Hamiltonians with
bounded terms (see `LGTLean.Net.ProductFormula.LocalObservable` for the comparison). Tong, Albert,
McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, sections
`sec:bounding_the_nested_commutators` and `sec:LR_veclocity_on_site`, for nested commutators in
which the energy of the bosons enters by its changes, and for the independence of the Lieb–Robinson
velocity of the norm of the on-site terms. The combination of the two for one observable is in
neither.
-/

open NormedSpace Set Finset Filter Asymptotics ManyBody
open scoped Nat Topology

namespace ProductFormula

/-! ### Nested commutators measured by a seminorm that obeys the product rule -/

section Nested

/-- Moving weights through a symmetric relation: if the weights `x_b` of the elements related to any
one add up to at most `g`, then `∑_a x_a ∑_{b : r a b} f_b ≤ g ∑_a f_a`. -/
theorem sum_mul_sum_related_le {T : Type*} [Fintype T] {r : T → T → Prop} [DecidableRel r]
    (hr : ∀ a b, r a b → r b a) {x f : T → ℝ} {g : ℝ} (hg : ∀ a, ∑ b with r a b, x b ≤ g)
    (hf : ∀ a, 0 ≤ f a) : ∑ a, x a * ∑ b with r a b, f b ≤ g * ∑ a, f a := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun b _ ↦ ?_
  have h1 : ∑ a, x a * (if r a b then f b else 0) = (∑ a with r b a, x a) * f b := by
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h : r a b
    · rw [ite_eq_left h, ite_eq_left (hr a b h)]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hr b a h'), mul_zero, zero_mul]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hg b) (hf b)

/-- The growth of the nested commutators through one of `m` related terms, in the proof of
`sum_nestedNorm_le_of_diagonal`. -/
private def chainWeight {T : Type*} [Fintype T] (r : T → T → Prop) [DecidableRel r]
    (c q : T → ℝ) (G : ℝ) : ℕ → ℕ → T → ℝ
  | 0, _, _ => 0
  | n + 1, m, a => 2 * (G ^ n * (m + 1).ascFactorial n) * ∑ b with r a b, q b +
      m * G * chainWeight r c q G n (m + 1) a +
      2 * ∑ b with r a b, c b * chainWeight r c q G n (m + 1) b

variable {T : Type*} [Fintype T] {r : T → T → Prop} [DecidableRel r]

private theorem chainWeight_nonneg {c q : T → ℝ} {G : ℝ} (hc : ∀ a, 0 ≤ c a) (hq : ∀ a, 0 ≤ q a)
    (hG0 : 0 ≤ G) (n m : ℕ) (a : T) : 0 ≤ chainWeight r c q G n m a := by
  induction n generalizing m a with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 : 0 ≤ ∑ b with r a b, q b := sum_nonneg fun b _ ↦ hq b
    have h2 := ih (m + 1) a
    have h3 : 0 ≤ ∑ b with r a b, c b * chainWeight r c q G n (m + 1) b :=
      sum_nonneg fun b _ ↦ mul_nonneg (hc b) (ih (m + 1) b)
    rw [chainWeight]
    positivity

private theorem sum_mul_chainWeight_le (hr : ∀ a b, r a b → r b a) {c q : T → ℝ} {g G : ℝ}
    (hc : ∀ a, 0 ≤ c a) (hq : ∀ a, 0 ≤ q a) (hG0 : 0 ≤ G) (hgG : 2 * g ≤ G)
    (hg : ∀ a, ∑ b with r a b, c b ≤ g) (n m : ℕ) : ∑ a, c a * chainWeight r c q G n m a ≤
      G ^ n * (n * (m + 1).ascFactorial (n - 1)) * ∑ a, q a := by
  have hQ : 0 ≤ ∑ a, q a := sum_nonneg fun a _ ↦ hq a
  induction n generalizing m with
  | zero => simp [chainWeight]
  | succ n ih =>
    set w := chainWeight r c q G n (m + 1)
    have hw0 : ∀ a, 0 ≤ c a * w a := fun a ↦
      mul_nonneg (hc a) (chainWeight_nonneg (r := r) hc hq hG0 n (m + 1) a)
    have h1 := sum_mul_sum_related_le hr hg hq
    have h2 := sum_mul_sum_related_le hr hg hw0
    have h3 := ih (m + 1)
    have h5 : 0 ≤ ∑ a, c a * w a := sum_nonneg fun a _ ↦ hw0 a
    have h4 : ((m : ℝ) + 1) * (n * (m + 1 + 1).ascFactorial (n - 1)) =
        n * (m + 1).ascFactorial n := by
      rcases n with - | n
      · simp
      · rw [Nat.add_sub_cancel, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
        push_cast
        ring
    have h6 : ∑ a, c a * chainWeight r c q G (n + 1) m a =
        2 * (G ^ n * (m + 1).ascFactorial n) * ∑ a, c a * ∑ b with r a b, q b +
          m * G * ∑ a, c a * w a + 2 * ∑ a, c a * ∑ b with r a b, c b * w b := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ ↦ by rw [chainWeight]; ring
    rw [h6, Nat.add_sub_cancel]
    calc _ ≤ (G ^ n * (m + 1).ascFactorial n) * (G * ∑ a, q a) +
          m * G * ∑ a, c a * w a + G * ∑ a, c a * w a := by
          refine add_le_add (add_le_add ?_ le_rfl) ?_
          · rw [mul_comm 2, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hgG hQ
          · refine (mul_le_mul_of_nonneg_left h2 zero_le_two).trans ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hgG h5
      _ = G ^ (n + 1) * (m + 1).ascFactorial n * ∑ a, q a +
          G * (m + 1) * ∑ a, c a * w a := by rw [pow_succ]; ring
      _ ≤ G ^ (n + 1) * (m + 1).ascFactorial n * ∑ a, q a +
          G * (m + 1) * (G ^ n * (n * (m + 1 + 1).ascFactorial (n - 1)) * ∑ a, q a) := by gcongr
      _ = G ^ (n + 1) * ((m + 1).ascFactorial n +
            (m + 1) * (n * (m + 1 + 1).ascFactorial (n - 1))) * ∑ a, q a := by
          rw [pow_succ]; ring
      _ = _ := by rw [h4]; push_cast; ring

/-! ### Dressed brackets -/

namespace Bracket

variable {I : Type*} {c q : T → ℝ} {d : T → I → ℝ}

omit [Fintype T] in
/-- The bound of a seminorm that obeys the product rule: `q_a ∏ d_{a,i}` for a leaf and
`2 (Q B' + B Q')` for a commutator. -/
def seminormBound (c q : T → ℝ) (d : T → I → ℝ) : Bracket T I → ℝ
  | term a w => q a * (w.map (d a)).prod
  | lie e f => 2 * (e.seminormBound c q d * f.bound c d + e.bound c d * f.seminormBound c q d)

omit [Fintype T] in
theorem seminormBound_nonneg (hc : ∀ a, 0 ≤ c a) (hq : ∀ a, 0 ≤ q a) (hd : ∀ a i, 0 ≤ d a i)
    (e : Bracket T I) : 0 ≤ e.seminormBound c q d := by
  induction e with
  | term a w =>
    exact mul_nonneg (hq a) (List.prod_nonneg fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hd a i)
  | lie e f ihe ihf =>
    exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg ihe (bound_nonneg hc hd f))
      (mul_nonneg (bound_nonneg hc hd e) ihf))

omit [Fintype T] in
/-- The seminorm bounds of the summands of all derivations `[D_i, ·]` add up to at most `m δ` times
that of the expression, with `m` the number of its letters. -/
theorem sum_seminormBound_derive_le [Fintype I] (hc : ∀ a, 0 ≤ c a) (hq : ∀ a, 0 ≤ q a)
    (hd : ∀ a i, 0 ≤ d a i) {δ : ℝ} (hδ : ∀ a, ∑ i, d a i ≤ δ) (e : Bracket T I) :
    ∑ i, ((e.derive i).map (seminormBound c q d)).sum ≤
      e.letters.length * δ * e.seminormBound c q d := by
  have hl : ∀ (l : List (Bracket T I)) (f : Bracket T I),
      ((l.map (lie · f)).map (seminormBound c q d)).sum =
        2 * ((l.map (seminormBound c q d)).sum * f.bound c d +
          (l.map (bound c d)).sum * f.seminormBound c q d) := fun l f ↦ by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, seminormBound]; ring
  have hr : ∀ (l : List (Bracket T I)) (f : Bracket T I),
      ((l.map (lie f ·)).map (seminormBound c q d)).sum =
        2 * (f.seminormBound c q d * (l.map (bound c d)).sum +
          f.bound c d * (l.map (seminormBound c q d)).sum) := fun l f ↦ by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, seminormBound]; ring
  induction e with
  | term a w =>
    simp only [derive, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      seminormBound, letters, List.length_singleton, List.prod_cons]
    have h1 : 0 ≤ q a * (w.map (d a)).prod := seminormBound_nonneg hc hq hd (.term a w)
    calc _ = (∑ i, d a i) * (q a * (w.map (d a)).prod) := by
          rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ δ * (q a * (w.map (d a)).prod) := mul_le_mul_of_nonneg_right (hδ a) h1
      _ = _ := by push_cast; ring
  | lie e f ihe ihf =>
    have be := bound_nonneg hc hd e
    have bf := bound_nonneg hc hd f
    have qe := seminormBound_nonneg hc hq hd e
    have qf := seminormBound_nonneg hc hq hd f
    have de := sum_bound_derive_le hc hd hδ e
    have df := sum_bound_derive_le hc hd hδ f
    simp only [derive, List.map_append, List.sum_append, hl, hr, seminormBound, letters,
      List.length_append]
    calc _ = 2 * ((∑ i, ((e.derive i).map (seminormBound c q d)).sum) * f.bound c d +
          (∑ i, ((e.derive i).map (bound c d)).sum) * f.seminormBound c q d +
          e.seminormBound c q d * ∑ i, ((f.derive i).map (bound c d)).sum +
          e.bound c d * ∑ i, ((f.derive i).map (seminormBound c q d)).sum) := by
          simp only [sum_mul, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ 2 * (e.letters.length * δ * e.seminormBound c q d * f.bound c d +
          e.letters.length * δ * e.bound c d * f.seminormBound c q d +
          e.seminormBound c q d * (f.letters.length * δ * f.bound c d) +
          e.bound c d * (f.letters.length * δ * f.seminormBound c q d)) := by gcongr
      _ = _ := by push_cast; ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [Fintype T] in
/-- A seminorm with `ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))` is bounded by its values on the leaves. -/
theorem seminorm_eval_le {ψ : Seminorm ℝ 𝔸}
    (hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y)) {h : T → 𝔸} {D : I → 𝔸}
    (hc : ∀ a, 0 ≤ c a) (hd : ∀ a i, 0 ≤ d a i)
    (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod)
    (hqb : ∀ a w, ψ (adWord D w (h a)) ≤ q a * (w.map (d a)).prod) (e : Bracket T I) :
    ψ (e.eval h D) ≤ e.seminormBound c q d := by
  induction e with
  | term a w => exact hqb a w
  | lie e f ihe ihf =>
    refine (hψ _ _).trans ?_
    have h1 := norm_eval_le hb e
    have h2 := norm_eval_le hb f
    have h3 := bound_nonneg hc hd e
    have h4 : 0 ≤ ψ (f.eval h D) := apply_nonneg ψ _
    have h5 := (apply_nonneg ψ (e.eval h D)).trans ihe
    rw [seminormBound]
    gcongr

end Bracket

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {I : Type*} [Fintype I]
  {ψ : Seminorm ℝ 𝔸} (hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y))
  {h : T → 𝔸} {D : I → 𝔸} {c q : T → ℝ} {d : T → I → ℝ} {δ g : ℝ} (hc : ∀ a, 0 ≤ c a)
  (hq : ∀ a, 0 ≤ q a) (hd : ∀ a i, 0 ≤ d a i)
  (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod)
  (hqb : ∀ a w, ψ (adWord D w (h a)) ≤ q a * (w.map (d a)).prod) (hδ : ∀ a, ∑ i, d a i ≤ δ)
  (hcomm : ∀ a b, ¬r a b → ∀ w, Commute (h b) (adWord D w (h a)))
  (hg : ∀ a, ∑ b with r a b, c b ≤ g)
include hψ hc hq hd hb hqb hδ hcomm hg

private theorem nestedNorm_eval_le_chainWeight (hδ0 : 0 ≤ δ) (hg0 : 0 ≤ g) (n : ℕ) {m : ℕ}
    (e : Bracket T I) (hm : e.letters.length ≤ m) :
    nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) n (e.eval h D) ≤
      e.seminormBound c q d * ((2 * g + δ) ^ n * m.ascFactorial n) +
      e.bound c d * (e.letters.map (chainWeight r c q (2 * g + δ) n m)).sum := by
  classical
  have hG0 : 0 ≤ 2 * g + δ := by positivity
  induction n generalizing m e with
  | zero =>
    have h1 : (e.letters.map (chainWeight r c q (2 * g + δ) 0 m)).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; rfl
    simpa [nestedNorm, h1] using Bracket.seminorm_eval_le hψ hc hd hb hqb e
  | succ n ih =>
    set w := chainWeight r c q (2 * g + δ) n (m + 1) with hw
    have hw0 : ∀ a, 0 ≤ w a := chainWeight_nonneg (r := r) hc hq hG0 n (m + 1)
    set A : ℝ := (2 * g + δ) ^ n * (m + 1).ascFactorial n with hA
    have hA0 : 0 ≤ A := by positivity
    set B := e.bound c d with hB
    set Q := e.seminormBound c q d with hQ
    have hB0 : 0 ≤ B := Bracket.bound_nonneg hc hd e
    have hQ0 : 0 ≤ Q := Bracket.seminormBound_nonneg hc hq hd e
    set S := (e.letters.map w).sum with hS
    have hS0 : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact hw0 a
    have hmr : (e.letters.length : ℝ) ≤ m := Nat.cast_le.2 hm
    -- the terms related to one of the letters
    have hrel : ∀ (F : T → ℝ), (∀ b, 0 ≤ F b) → ∀ l : List T,
        ∑ b, (if ∃ a ∈ l, r a b then F b else 0) ≤
          (l.map fun a ↦ ∑ b with r a b, F b).sum := fun F hF l ↦ by
      induction l with
      | nil => simp
      | cons a l ihl =>
        have h3 : ∀ b, (if ∃ a' ∈ a :: l, r a' b then F b else 0) ≤
            (if r a b then F b else 0) + if ∃ a' ∈ l, r a' b then F b else 0 := fun b ↦ by
          have hcb := hF b
          simp only [List.mem_cons, exists_eq_or_imp]
          by_cases p1 : r a b <;> by_cases p2 : ∃ a' ∈ l, r a' b <;> simp [p1, p2, hcb]
        refine (sum_le_sum fun b _ ↦ h3 b).trans ?_
        rw [sum_add_distrib, ← sum_filter, List.map_cons, List.sum_cons]
        exact add_le_add le_rfl ihl
    have hgm : ∑ b, (if ∃ a ∈ e.letters, r a b then c b else 0) ≤ m * g := by
      refine (hrel c hc e.letters).trans ((List.sum_le_length_nsmul _ g fun x hx ↦ ?_).trans ?_)
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact hg a
      · rw [List.length_map, nsmul_eq_mul]; gcongr
    have h1 : ∀ b, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) n ⁅h b, e.eval h D⁆ ≤
        (if ∃ a ∈ e.letters, r a b then q b else 0) * (2 * B * A) +
        (if ∃ a ∈ e.letters, r a b then c b else 0) * (2 * Q * A + 2 * B * S) +
        (if ∃ a ∈ e.letters, r a b then c b * w b else 0) * (2 * B) := fun b ↦ by
      split_ifs with hrb
      · refine (ih (m := m + 1) (.lie (.term b []) e) ?_).trans_eq ?_
        · simp only [Bracket.letters, List.length_append, List.length_singleton]; omega
        · simp only [Bracket.bound, Bracket.seminormBound, Bracket.letters, List.map_nil,
            List.prod_nil, mul_one, List.singleton_append, List.map_cons, List.sum_cons]
          rw [← hw, ← hB, ← hQ, ← hS]
          ring
      · push Not at hrb
        rw [(Bracket.commute_eval hcomm hrb).lie_eq, nestedNorm_zero]
        simp
    have h4 : ∑ i, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) n ⁅D i, e.eval h D⁆ ≤
        m * δ * (Q * A + B * S) := by
      have h5 : ∀ i, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) n ⁅D i, e.eval h D⁆ ≤
          ((e.derive i).map (Bracket.seminormBound c q d)).sum * A +
          ((e.derive i).map (Bracket.bound c d)).sum * S := fun i ↦ by
        rw [Bracket.lie_eval]
        refine (nestedNorm_list_sum_le _ _ n _).trans ?_
        rw [List.map_map, ← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_add]
        refine List.sum_le_sum fun e' he' ↦ ?_
        have h6 := Bracket.letters_of_mem_derive he'
        refine (ih (m := m + 1) e' (by rw [h6]; omega)).trans_eq ?_
        rw [h6]
      refine (sum_le_sum fun i _ ↦ h5 i).trans ?_
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      have h7 := Bracket.sum_seminormBound_derive_le hc hq hd hδ e
      have h8 := Bracket.sum_bound_derive_le hc hd hδ e
      calc _ ≤ e.letters.length * δ * Q * A + e.letters.length * δ * B * S := by gcongr
        _ ≤ m * δ * Q * A + m * δ * B * S := by gcongr
        _ = _ := by ring
    have h9 : (m : ℝ) * (m + 1).ascFactorial n = m.ascFactorial (n + 1) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      push_cast
      rfl
    have h10 : (e.letters.map (chainWeight r c q (2 * g + δ) (n + 1) m)).sum =
        2 * A * (e.letters.map fun a ↦ ∑ b with r a b, q b).sum + m * (2 * g + δ) * S +
          2 * (e.letters.map fun a ↦ ∑ b with r a b, c b * w b).sum := by
      rw [hS, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
        ← List.sum_map_add, ← List.sum_map_add]
      rfl
    simp only [nestedNorm, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    refine (add_le_add (sum_le_sum fun b _ ↦ h1 b) h4).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, h10, ← h9]
    have hq' := hrel q hq e.letters
    have hw' := hrel (fun b ↦ c b * w b) (fun b ↦ mul_nonneg (hc b) (hw0 b)) e.letters
    calc _ ≤ (e.letters.map fun a ↦ ∑ b with r a b, q b).sum * (2 * B * A) +
          m * g * (2 * Q * A + 2 * B * S) +
          (e.letters.map fun a ↦ ∑ b with r a b, c b * w b).sum * (2 * B) +
          m * δ * (Q * A + B * S) := by gcongr
      _ = _ := by rw [hA, pow_succ]; ring

/-- **Nested commutators with commuting terms of large norm, measured near an observable.** Let the
seminorm `ψ` obey `ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))`. Let the `D_i` commute with each other, let
`‖[D_{i_1}, … [D_{i_n}, h_a]]‖ ≤ c_a ∏_j d_{a,i_j}` and
`ψ([D_{i_1}, … [D_{i_n}, h_a]]) ≤ q_a ∏_j d_{a,i_j}` for all words, with `∑_i d_{a,i} ≤ δ`, and let
`h_b` commute with these unless `r a b`, for a symmetric relation with `∑_{b : r a b} c_b ≤ g`. For
`p ≥ 1` the sum of `ψ` over the nested commutators of length `p + 1` of all terms `h_a`, `D_i` is at
most `(p + 1)! (2(g + δ))^p ∑_a q_a`. -/
theorem sum_nestedNorm_le_of_diagonal (hr : ∀ a b, r a b → r b a)
    (hD : ∀ i j, Commute (D i) (D j)) {p : ℕ} (hp : 1 ≤ p) :
    ∑ y, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) p (Sum.elim h D y) ≤
      (p + 1)! * (2 * (g + δ)) ^ p * ∑ a, q a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · simp [Fintype.sum_sum_type, nestedNorm, (hD _ _).lie_eq, nestedNorm_zero]
  have hδ0 : 0 ≤ δ := (sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀)
  have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ hc b).trans (hg a₀)
  have hG0 : 0 ≤ 2 * g + δ := by positivity
  have hq0 : 0 ≤ ∑ a, q a := sum_nonneg fun a _ ↦ hq a
  -- the sum over the first term
  have key : ∀ n, ∑ a, (q a * ((2 * g + δ) ^ n * (1 : ℕ).ascFactorial n) +
      c a * chainWeight r c q (2 * g + δ) n 1 a) ≤ (n + 1)! * (2 * g + δ) ^ n * ∑ a, q a := by
    intro n
    rw [sum_add_distrib, ← sum_mul]
    refine (add_le_add le_rfl (sum_mul_chainWeight_le hr hc hq hG0 (by linarith) hg n
      1)).trans_eq ?_
    have h1 : (n : ℝ) * (1 + 1).ascFactorial (n - 1) = n * n ! := by
      rcases n with - | n
      · simp
      · rw [Nat.add_sub_cancel, Nat.ascFactorial_eq_div, Nat.factorial_one, Nat.div_one,
          add_comm 1 n]
    rw [h1, Nat.one_ascFactorial, Nat.factorial_succ]
    push_cast
    ring
  have h1 : ∑ a, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) (n + 1) (h a) ≤
      (n + 1 + 1)! * (2 * g + δ) ^ (n + 1) * ∑ a, q a := by
    refine (sum_le_sum fun a _ ↦ ?_).trans (key (n + 1))
    simpa [Bracket.eval, Bracket.bound, Bracket.seminormBound, Bracket.letters] using
      nestedNorm_eval_le_chainWeight hψ hc hq hd hb hqb hδ hcomm hg hδ0 hg0 (n + 1) (m := 1)
        (.term a []) (by simp [Bracket.letters])
  have h2 : ∀ i, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) (n + 1) (D i) ≤
      ∑ a, d a i * (q a * ((2 * g + δ) ^ n * (1 : ℕ).ascFactorial n) +
        c a * chainWeight r c q (2 * g + δ) n 1 a) := fun i ↦ by
    simp only [nestedNorm, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      (hD _ _).lie_eq, nestedNorm_zero, sum_const_zero, add_zero]
    refine sum_le_sum fun a _ ↦ ?_
    rw [show ⁅h a, D i⁆ = -⁅D i, h a⁆ by simp only [Ring.lie_def]; noncomm_ring, nestedNorm_neg]
    refine le_of_le_of_eq (nestedNorm_eval_le_chainWeight hψ hc hq hd hb hqb hδ hcomm hg hδ0 hg0 n
      (m := 1) (.term a [i]) (by simp [Bracket.letters])) ?_
    simp only [Bracket.bound, Bracket.seminormBound, Bracket.letters, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    ring
  have h3 : ∑ i, nestedNorm ψ (Sum.elim h D) (fun _ ↦ 1) (n + 1) (D i) ≤
      δ * ((n + 1)! * (2 * g + δ) ^ n * ∑ a, q a) := by
    refine (sum_le_sum fun i _ ↦ h2 i).trans ?_
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (key n) hδ0)
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hδ a) (add_nonneg (mul_nonneg (hq a) (by positivity))
      (mul_nonneg (hc a) (chainWeight_nonneg (r := r) hc hq hG0 n 1 a)))
  rw [Fintype.sum_sum_type]
  refine (add_le_add h1 h3).trans ?_
  have h4 : (2 * g + δ) ^ n ≤ (2 * (g + δ)) ^ n := pow_le_pow_left₀ hG0 (by linarith) n
  have h5 : ((n + 1)! : ℝ) ≤ (n + 1 + 1)! := Nat.cast_le.2 (Nat.factorial_le (Nat.le_succ _))
  calc _ ≤ (n + 1 + 1)! * (2 * g + δ) ^ (n + 1) * ∑ a, q a +
        δ * ((n + 1 + 1)! * (2 * g + δ) ^ n * ∑ a, q a) := by gcongr
    _ = (n + 1 + 1)! * ((2 * g + δ) ^ n * (2 * (g + δ))) * ∑ a, q a := by ring
    _ ≤ (n + 1 + 1)! * ((2 * (g + δ)) ^ n * (2 * (g + δ))) * ∑ a, q a := by gcongr
    _ = _ := by rw [← pow_succ]

end Nested

/-! ### The error of a local observable -/

section Observable

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsBoundedSMul (E →L[ℝ] E) E :=
  .of_norm_smul_le fun T y ↦ T.le_opNorm y

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsScalarTower ℝ (E →L[ℝ] E) E :=
  ⟨fun _ _ _ ↦ rfl⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
/-- `‖[[X, Y], B]‖ ≤ 2 (‖[X, B]‖ ‖Y‖ + ‖X‖ ‖[Y, B]‖)`. -/
private theorem norm_lie_lie_le (X Y B : 𝔸) :
    ‖⁅⁅X, Y⁆, B⁆‖ ≤ 2 * (‖⁅X, B⁆‖ * ‖Y‖ + ‖X‖ * ‖⁅Y, B⁆‖) := by
  have h1 : ⁅⁅X, Y⁆, B⁆ = ⁅X, ⁅Y, B⁆⁆ - ⁅Y, ⁅X, B⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h2 : ‖⁅X, ⁅Y, B⁆⁆‖ ≤ 2 * ‖X‖ * ‖⁅Y, B⁆‖ := norm_lie_le_of_le le_rfl le_rfl
  have h3 : ‖⁅Y, ⁅X, B⁆⁆‖ ≤ 2 * ‖Y‖ * ‖⁅X, B⁆‖ := norm_lie_le_of_le le_rfl le_rfl
  rw [h1]
  exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))

/-- The nested norms of the commutators with the `A_k`. -/
private theorem nestedNorm_adLinear {κ : Type*} [Fintype κ] (ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸))
    (A : κ → 𝔸) (c : κ → ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν (fun k ↦ adLinear 𝔸 (A k)) c n (adLinear 𝔸 X) =
      nestedNorm (ν.comp (adLinear 𝔸)) A c n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [nestedNorm, ← adLinear_lie, ih]

variable [CompleteSpace 𝔸] {T I κ : Type*} [Fintype T] [Fintype I] [DecidableEq κ] {h : T → 𝔸}
  {D : I → 𝔸} {grp : T → κ} {grpD : I → κ} {r : T → T → Prop} [DecidableRel r] {P : T → Set 𝔸}
  {c : T → ℝ} (hPc : ∀ a, ∀ B ∈ P a, ‖B‖ ≤ c a) (hP : ∀ a, h a ∈ P a)
  (hPD : ∀ a, ∀ B ∈ P a, ∀ (k : κ) (u : ℝ),
    exp (u • ∑ i with grpD i = k, D i) * B * exp ((-u) • ∑ i with grpD i = k, D i) ∈ P a)
  (hPh : ∀ a, ∀ B ∈ P a, ∀ b, ¬r a b → Commute B (h b))
  (hA : ∀ k, ExpGrowth (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) 0)
include hPc hP hPD hPh hA

/-- One exponential of a product formula. -/
private theorem commutatorSup_exp_le {v : T → ℝ} (a : T) (k : κ) (y : 𝔸) (θ : ℝ)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, commutatorSup (P b) (exp ((θ * s) •
      adLinear 𝔸 (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) • y) ≤ v b) :
    commutatorSup (P a)
        (exp (θ • adLinear 𝔸 (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) • y) ≤
      commutatorSup (P a) y +
        |θ| * ∑ b with r a b, if k = grp b then 2 * (c b * v a + c a * v b) else 0 := by
  have hc : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hPc a _ (hP a))
  set X := ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a with hX
  have hz : ∀ s : ℝ, exp ((-(-θ * s)) • X) * y * exp ((-θ * s) • X) =
      exp ((θ * s) • adLinear 𝔸 X) • y := fun s ↦ by
    rw [show exp ((θ * s) • adLinear 𝔸 X) • y = exp ((θ * s) • adLinear 𝔸 X) y from rfl,
      exp_smul_adLinear_apply, neg_mul, neg_neg]
  have h1 := commutatorSup_conj_le_integral (T := h) (rel := r) (O := y)
    (t₀ := univ.filter fun a ↦ grp a = k) (hA k) hPc hP (fun a B hB ↦ hPD a B hB k)
    (fun a B hB b _ hab ↦ hPh a B hB b hab) (-θ) a zero_le_one
  have hz1 := hz 1
  simp only [mul_one] at hz1
  simp only [← hX, hz, hz1, mul_one, abs_neg] at h1
  refine h1.trans (add_le_add le_rfl ((le_abs_self _).trans ?_))
  have hint : ∀ (G : ℝ → ℝ) (C : ℝ), (∀ u ∈ uIoc (0 : ℝ) 1, ‖G u‖ ≤ C) →
      |∫ u in (0 : ℝ)..1, G u| ≤ C := fun G C hG ↦ by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hG
  refine hint _ _ fun u hu ↦ ?_
  rw [uIoc_of_le zero_le_one] at hu
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have hQ := fun b ↦ commutatorSup_nonneg (P b) (exp ((θ * u) • adLinear 𝔸 X) • y)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sum_nonneg fun b _ ↦
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hc b) (hQ a)) (mul_nonneg (hc a) (hQ b)))))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [filter_filter, sum_filter, sum_filter]
  refine sum_le_sum fun b _ ↦ ?_
  by_cases h2 : r a b <;> by_cases h3 : grp b = k
  · have h4 := hs u hu' a
    have h5 := hs u hu' b
    have h6 := hc a
    have h7 := hc b
    simp only [h2, h3, and_self, ite_true]
    gcongr
  · simp [h3, Ne.symm h3]
  · simp [h2]
  · simp [h2]

/-- The commutators with the test elements along the path of `y` under the conjugations of a product
formula, in terms of a bound `v` for them along the whole path. -/
private theorem commutatorSup_onPath_le {t₀ t : ℝ} (ht : |t| ≤ t₀) {v : T → ℝ}
    (hv : ∀ a, 0 ≤ v a) {l : List (ℝ × κ)} {y z : 𝔸}
    (hz : OnPath t (exponents (fun k ↦ adLinear 𝔸 (∑ i with grpD i = k, D i +
      ∑ a with grp a = k, h a)) l) y z)
    (hw : ∀ w, OnPath t (exponents (fun k ↦ adLinear 𝔸 (∑ i with grpD i = k, D i +
      ∑ a with grp a = k, h a)) l) y w → ∀ a, commutatorSup (P a) w ≤ v a) (a : T) :
    commutatorSup (P a) z ≤ commutatorSup (P a) y +
      t₀ * ∑ b with r a b, weight l (grp b) * (2 * (c b * v a + c a * v b)) := by
  have hc : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hPc a _ (hP a))
  have ht0 : 0 ≤ t₀ := (abs_nonneg t).trans ht
  have hq : ∀ b, 0 ≤ 2 * (c b * v a + c a * v b) := fun b ↦ by
    have := hv a; have := hv b; have := hc a; have := hc b
    positivity
  induction l generalizing y with
  | nil =>
    cases hz
    simp
  | cons x l ih =>
    set A := adLinear 𝔸 (∑ i with grpD i = x.2, D i + ∑ a with grp a = x.2, h a) with hAdef
    have hseg : ∀ θ : ℝ, |θ| ≤ t₀ → (∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
        commutatorSup (P b) (exp ((θ * s) • x.1 • A) • y) ≤ v b) →
        commutatorSup (P a) (exp (θ • x.1 • A) • y) ≤ commutatorSup (P a) y +
          t₀ * ∑ b with r a b, (if x.2 = grp b then |x.1| else 0) *
            (2 * (c b * v a + c a * v b)) := by
      intro θ hθ hs
      have h1 := commutatorSup_exp_le hPc hP hPD hPh hA (v := v) a x.2 y (θ * x.1)
        fun s hs' b ↦ by
          have := hs s hs' b
          rwa [smul_smul, mul_right_comm] at this
      rw [← hAdef] at h1
      rw [smul_smul]
      refine h1.trans (add_le_add le_rfl ?_)
      rw [abs_mul, mul_assoc]
      refine (mul_le_mul_of_nonneg_right hθ (mul_nonneg (abs_nonneg _) (sum_nonneg fun b _ ↦ by
        split_ifs
        · exact hq b
        · exact le_rfl))).trans_eq ?_
      rw [mul_sum]
      exact congr_arg _ (sum_congr rfl fun b _ ↦ by split_ifs <;> ring)
    have hsplit : t₀ * ∑ b with r a b, weight (x :: l) (grp b) *
          (2 * (c b * v a + c a * v b)) =
        t₀ * ∑ b with r a b, (if x.2 = grp b then |x.1| else 0) *
            (2 * (c b * v a + c a * v b)) +
          t₀ * ∑ b with r a b, weight l (grp b) * (2 * (c b * v a + c a * v b)) := by
      rw [← mul_add, ← sum_add_distrib]
      simp only [weight_cons, add_mul]
    have hrest : 0 ≤ t₀ * ∑ b with r a b, weight l (grp b) * (2 * (c b * v a + c a * v b)) :=
      mul_nonneg ht0 (sum_nonneg fun b _ ↦ mul_nonneg (weight_nonneg l _) (hq b))
    rw [hsplit]
    cases hz with
    | @here _ _ _ u hu =>
      have h1 := hseg (t * u) (by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_right (abs_nonneg t) hu.2).trans ht) fun s hs b ↦
          hw _ (by
            rw [mul_assoc]
            exact .here ⟨mul_nonneg hu.1 hs.1, (mul_le_of_le_one_right hu.1 hs.2).trans hu.2⟩) b
      linarith
    | later hz =>
      have h1 := hseg t ht fun s hs b ↦ hw _ (.here hs) b
      have h2 := ih hz fun w hw' ↦ hw w hw'.later
      linarith

variable {g δ : ℝ} {d : T → I → ℝ} (hd : ∀ a i, 0 ≤ d a i) (hδ : ∀ a, ∑ i, d a i ≤ δ)
  (hDD : ∀ i j, Commute (D i) (D j))
  (hPw : ∀ a w, ∃ B ∈ P a, adWord D w (h a) = (w.map (d a)).prod • B)
  (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hr : ∀ a b, r a b → r b a)
  {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ)
include hd hδ hDD hPw hg hr hγ hl

/-- One step of a product formula, as conjugation. -/
private theorem norm_conj_step_le [Fintype κ] (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l)
      (∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) p) {τ : ℝ}
    (hτ : 8 * g * γ * |τ| ≤ 1) (B : 𝔸) :
    ‖(productFormula (fun k ↦ adLinear 𝔸 (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l τ -
        exp (τ • adLinear 𝔸 (∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)))) • B‖ ≤
      γ * p ! * (2 * (g + δ) * γ) ^ p * |τ| ^ (p + 1) *
        (Real.exp (8 * g * γ * |τ|) * ∑ a, commutatorSup (P a) B) ∧
    ∑ a, commutatorSup (P a) (productFormula (fun k ↦ adLinear 𝔸 (∑ i with grpD i = k, D i +
        ∑ a with grp a = k, h a)) l τ • B) ≤
      Real.exp (8 * g * γ * |τ|) * ∑ a, commutatorSup (P a) B := by
  have hc : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hPc a _ (hP a))
  set A : κ → 𝔸 := fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a with hAdef
  have hA' : ∀ k, ExpGrowth (A k) 0 := hA
  set L := exponents (fun k ↦ adLinear 𝔸 (A k)) l with hL
  have hLg : ∀ X ∈ L, ExpGrowth X 0 := by
    intro X hX
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hX
    simpa using (hA' x.2).adLinear.smul x.1
  set Z : Set 𝔸 := {z | ∃ u ∈ Icc (0 : ℝ) 1, OnPath (τ * u) L B z} with hZdef
  have hZ : ∀ z ∈ Z, ‖z‖ ≤ ‖B‖ := fun z ⟨u, _, hz⟩ ↦ hz.norm_le hLg
  have hZe : productFormula (fun k ↦ adLinear 𝔸 (A k)) l τ • B ∈ Z :=
    ⟨1, right_mem_Icc.mpr zero_le_one, by rw [mul_one]; exact onPath_end τ L B⟩
  -- the largest commutators with the test elements along the path
  set q : T → ℝ := fun a ↦ ⨆ z : Z, commutatorSup (P a) z with hqdef
  have hqle : ∀ a, ∀ z ∈ Z, commutatorSup (P a) z ≤ q a := fun a z hz ↦
    le_ciSup (f := fun z : Z ↦ commutatorSup (P a) z) ⟨2 * c a * ‖B‖, by
      rintro _ ⟨z, rfl⟩
      refine (commutatorSup_le_two_mul (hc a) (hPc a) z).trans ?_
      have := hZ z z.property
      have := hc a
      gcongr⟩ ⟨z, hz⟩
  have hq : ∀ a, 0 ≤ q a := fun a ↦ Real.iSup_nonneg fun _ ↦ commutatorSup_nonneg _ _
  have hZne : Nonempty Z := ⟨⟨_, hZe⟩⟩
  have hsum : ∑ a, q a ≤ Real.exp (8 * g * γ * |τ|) * ∑ a, commutatorSup (P a) B := by
    have h1 : ∀ a, q a ≤ commutatorSup (P a) B +
        |τ| * ∑ b with r a b, γ * (2 * (c b * q a + c a * q b)) := fun a ↦ by
      refine ciSup_le fun ⟨z, u, hu, hz⟩ ↦ ?_
      refine (commutatorSup_onPath_le hPc hP hPD hPh hA (t₀ := |τ|) (by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact mul_le_of_le_one_right (abs_nonneg τ) hu.2) hq hz
        (fun w hw a ↦ hqle a w ⟨u, hu, hw⟩) a).trans ?_
      have := hq a
      have := hc a
      gcongr with b hb
      · have := hq b; have := hc b; positivity
      · exact hl _
    have h2 : ∑ a, ∑ b with r a b, γ * (2 * (c b * q a + c a * q b)) ≤ 4 * g * γ * ∑ a, q a := by
      have h3 := sum_mul_sum_related_le hr hg hq
      have h4 : ∑ a, q a * ∑ b with r a b, c b ≤ (∑ a, q a) * g := by
        rw [sum_mul]
        exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hg a) (hq a)
      calc _ = 2 * γ * (∑ a, q a * ∑ b with r a b, c b + ∑ a, c a * ∑ b with r a b, q b) := by
            simp only [mul_add, mul_sum, sum_add_distrib]
            congr 1 <;> exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
        _ ≤ 2 * γ * ((∑ a, q a) * g + g * ∑ a, q a) := by gcongr
        _ = _ := by ring
    have h5 := sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h1 a
    rw [sum_add_distrib, ← mul_sum] at h5
    set W := ∑ a, q a
    have h6 : 0 ≤ W := sum_nonneg fun a _ ↦ hq a
    have hW0 : 0 ≤ ∑ a, commutatorSup (P a) B := sum_nonneg fun a _ ↦ commutatorSup_nonneg _ _
    set ρ := 4 * g * γ * |τ| with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have h7 : W * (1 - ρ) ≤ ∑ a, commutatorSup (P a) B := by
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg τ)
      rw [hρ]
      linarith
    have h8 : 1 ≤ Real.exp (2 * ρ) * (1 - ρ) := by
      have h9 := Real.add_one_le_exp (2 * ρ)
      have h10 : ρ ≤ 1 / 2 := by rw [hρ]; linarith
      nlinarith
    calc W ≤ W * (Real.exp (2 * ρ) * (1 - ρ)) := le_mul_of_one_le_right h6 h8
      _ = Real.exp (2 * ρ) * (W * (1 - ρ)) := by ring
      _ ≤ Real.exp (2 * ρ) * ∑ a, commutatorSup (P a) B := by gcongr
      _ = _ := by rw [hρ]; ring_nf
  refine ⟨?_, (sum_le_sum fun a _ ↦ hqle a _ hZe).trans hsum⟩
  set ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸) := supSeminorm (𝔸 →L[ℝ] 𝔸) Z with hν
  set ψ : Seminorm ℝ 𝔸 := ν.comp (adLinear 𝔸) with hψdef
  have hle : ∀ X, ∀ z ∈ Z, ‖⁅X, z⁆‖ ≤ ψ X := fun X z hz ↦
    norm_smul_le_supSeminorm hZ (adLinear 𝔸 X) hz
  have hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y) := fun X Y ↦
    supSeminorm_le ⟨_, hZe⟩ hZ fun z hz ↦ (norm_lie_lie_le X Y z).trans (by
      have h1 := hle X z hz
      have h2 := hle Y z hz
      gcongr)
  have hprod : ∀ a (w : List I), 0 ≤ (w.map (d a)).prod := fun a w ↦ List.prod_nonneg fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hd a i
  have hS' : IsOrder (productFormula (fun k ↦ adLinear 𝔸 (A k)) l) (adLinear 𝔸 (∑ k, A k)) p := by
    have h1 := IsOrder.adLinear hS
    rwa [show (exponents A l).map (adLinear 𝔸) = L by simp [hL, exponents]] at h1
  have h1 := norm_productFormula_sub_exp_smul_le (E := 𝔸) (ω := fun _ ↦ 0) (ν := ν) (y := B)
    (M := 1) (t := τ) (fun k ↦ by simpa using (hA' k).adLinear) hl hp hS'
    ContinuousLinearMap.norm_id_le zero_le_one fun u hu ↦ by
      have h2 := pathBound_of_onPath (ν := ν) (t := τ * u) (r := L) (y := B)
        fun z hz T ↦ norm_smul_le_supSeminorm hZ T ⟨u, hu, hz⟩
      have h3 : (l.map fun x ↦ |x.1| * (0 : ℝ)) = L.map fun _ ↦ 0 := by
        rw [hL, exponents, List.map_map]
        exact List.map_congr_left fun x _ ↦ mul_zero _
      rwa [h3]
  refine h1.trans ?_
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one]
  have hAparts : A = fun k ↦ ∑ y with Sum.elim grp grpD y = k, Sum.elim h D y := by
    funext k
    rw [sum_filter _ (Sum.elim h D), Fintype.sum_sum_type]
    simp only [hAdef, Sum.elim_inl, Sum.elim_inr, sum_filter]
    rw [add_comm]
    rfl
  have h2 : ∑ k, nestedNorm ν (fun k ↦ adLinear 𝔸 (A k)) (fun _ ↦ 1) p (adLinear 𝔸 (A k)) ≤
      (p + 1)! * (2 * (g + δ)) ^ p * ∑ a, q a := by
    simp only [nestedNorm_adLinear]
    rw [hAparts]
    refine (sum_nestedNorm_parts_le ψ (Sum.elim h D) (Sum.elim grp grpD) p).trans
      (sum_nestedNorm_le_of_diagonal hψ hc hq hd (fun a w ↦ ?_) (fun a w ↦ ?_) hδ
        (fun a b hab w ↦ ?_) hg hr hDD hp)
    · obtain ⟨B', hB', h3⟩ := hPw a w
      rw [h3, norm_smul, Real.norm_of_nonneg (hprod a w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hPc a B' hB') (hprod a w)
    · obtain ⟨B', hB', h3⟩ := hPw a w
      rw [h3, map_smul_eq_mul, Real.norm_of_nonneg (hprod a w), mul_comm]
      refine mul_le_mul_of_nonneg_right (supSeminorm_le ⟨_, hZe⟩ hZ fun z hz ↦ ?_) (hprod a w)
      exact (norm_lie_le_commutatorSup (hPc a) hB' z).trans (hqle a z hz)
    · obtain ⟨B', hB', h3⟩ := hPw a w
      rw [h3]
      exact ((hPh a B' hB' b hab).smul_left _).symm
  calc _ ≤ γ ^ (p + 1) / (p + 1) * |τ| ^ (p + 1) * ((p + 1)! * (2 * (g + δ)) ^ p *
        (Real.exp (8 * g * γ * |τ|) * ∑ a, commutatorSup (P a) B)) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by
        rw [Nat.factorial_succ, mul_pow (2 * (g + δ)) γ, pow_succ γ p]
        push_cast
        field_simp

private theorem norm_conj_pow_sub_le_aux [Fintype κ] (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ) {p : ℕ}
    (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l)
      (∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) p) {t : ℝ}
    {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * γ * |t| ≤ N) (B : 𝔸) :
    ‖productFormula (fun k ↦ adLinear 𝔸 (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l
          (t / N) ^ N • B -
        exp ((t / N) • adLinear 𝔸 (∑ k, (∑ i with grpD i = k, D i +
          ∑ a with grp a = k, h a))) ^ N • B‖ ≤
      γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * γ * |t|) *
        ∑ a, commutatorSup (P a) B := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hstep := fun {τ : ℝ} ↦ norm_conj_step_le hPc hP hPD hPh hA hd hδ hDD hPw hg hr hγ hl hg0 hδ0
    hp hS (τ := τ)
  set A : κ → 𝔸 := fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a with hAdef
  have hA' : ∀ k, ExpGrowth (A k) 0 := hA
  set τ := t / N with hτdef
  set U := productFormula (fun k ↦ adLinear 𝔸 (A k)) l τ with hU
  have hτ : |τ| = |t| / N := by rw [hτdef, abs_div, Nat.abs_cast]
  have hτ1 : 8 * g * γ * |τ| ≤ 1 := by
    rw [hτ, ← mul_div_assoc]
    exact (div_le_one hN').mpr hN
  replace hstep := hstep hτ1
  set q := Real.exp (8 * g * γ * |τ|) with hq
  set W := ∑ a, commutatorSup (P a) B with hW
  have hW0 : 0 ≤ W := sum_nonneg fun a _ ↦ commutatorSup_nonneg _ _
  have hq1 : 1 ≤ q := Real.one_le_exp (by positivity)
  have hpow : ∀ m, ∑ a, commutatorSup (P a) (U ^ m • B) ≤ q ^ m * W := fun m ↦ by
    induction m with
    | zero => simp [hW]
    | succ m ih =>
      rw [pow_succ', mul_smul, pow_succ', mul_assoc]
      exact (hstep (U ^ m • B)).2.trans (by gcongr)
  have hH : ExpGrowth (adLinear 𝔸 (∑ k, A k)) 0 := by
    have h1 : (exponents A l).sum = ∑ k, A k := (isOrder_one_iff _ _).mp (hS.mono hp)
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
    · refine expGrowth_zero_iff.mpr fun u ↦ ?_
      rw [univ_eq_empty, sum_empty, map_zero, smul_zero, exp_zero]
      exact ContinuousLinearMap.norm_id_le
    · have h2 := expGrowth_sum (hA' k).norm_one_le (expGrowth_exponents hA' l)
      rw [h1] at h2
      simpa using h2.adLinear
  refine (norm_pow_smul_sub_pow_smul_le (expGrowth_zero_iff.mp hH τ) B N).trans ?_
  set K := γ * p ! * (2 * (g + δ) * γ) ^ p * |τ| ^ (p + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hle : ∀ m ∈ range N, ‖(U - exp (τ • adLinear 𝔸 (∑ k, A k))) • U ^ m • B‖ ≤
      K * (q ^ N * W) := fun m hm ↦ by
    refine (hstep (U ^ m • B)).1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    calc _ ≤ q * (q ^ m * W) := by gcongr; exact hpow m
      _ = q ^ (m + 1) * W := by ring
      _ ≤ q ^ N * W := by
          gcongr
          exact Nat.succ_le_of_lt (mem_range.mp hm)
  refine (sum_le_card_nsmul _ _ _ hle).trans_eq ?_
  rw [card_range, nsmul_eq_mul, hq, ← Real.exp_natCast_mul, hK, hτ, div_pow, pow_succ (N : ℝ)]
  have h3 : (N : ℝ) * (8 * g * γ * (|t| / N)) = 8 * g * γ * |t| := by field_simp
  rw [h3]
  field_simp

/-- **The error of a product formula on one observable, with on-site terms of any size, in a
complete normed algebra.** Let the parts be `A_k = ∑_{grpD i = k} D_i + ∑_{grp a = k} h_a`, with
every `e^{uA_k}`, `u` real, a contraction, and let the `D_i` commute. Let `P_a` be sets of elements
of norm at most `c_a` that contain `h_a`, commute with the `h_b` unless `r a b`, are invariant under
the conjugation by the exponentials of the sums `∑_{grpD i = k} D_i`, and contain an element `C`
with `[D_{i_1}, … [D_{i_n}, h_a]] = ∏_j d_{a,i_j} C` for every word. Let `r` be symmetric,
`∑_{b : r a b} c_b ≤ g` and `∑_i d_{a,i} ≤ δ`. For a product formula of order `p ≥ 1` with
`∑_{j : k_j = k} |a_j| ≤ γ` for every `k`, and `N ≥ 8 g γ |t|`,

`‖𝒮(t/N)^N B 𝒮(t/N)^{-N} - e^{tH} B e^{-tH}‖ ≤
  γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_a sup_{C ∈ P_a} ‖[C, B]‖`. -/
theorem norm_conj_productFormula_pow_sub_le_of_testElements [Fintype κ] {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l)
      (∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) p) {t : ℝ}
    {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * γ * |t| ≤ N) (B : 𝔸) :
    ‖productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l (t / N) ^ N *
          B * productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l.reverse
            (-(t / N)) ^ N -
        exp (t • ∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) * B *
          exp ((-t) • ∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a))‖ ≤
      γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * γ * |t|) *
        ∑ a, commutatorSup (P a) B := by
  have haux := fun hg0 hδ0 ↦ norm_conj_pow_sub_le_aux hPc hP hPD hPh hA hd hδ hDD hPw hg hr hγ hl
    hg0 hδ0 hp hS hN0 hN B
  set A : κ → 𝔸 := fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a with hAdef
  set S := productFormula A l (t / N) with hSdef
  set S' := productFormula A l.reverse (-(t / N)) with hS'def
  have hU : ∀ (m : ℕ) (B : 𝔸), productFormula (fun k ↦ adLinear 𝔸 (A k)) l (t / N) ^ m • B =
        S ^ m * B * S' ^ m := fun m B ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := expProd_adLinear_apply (exponents A l) (t / N) (S ^ m * B * S' ^ m)
      rw [← exponents_reverse, show (exponents A l).map (adLinear 𝔸) =
        exponents (fun k ↦ adLinear 𝔸 (A k)) l by simp [exponents]] at h1
      rw [pow_succ', mul_smul, ih]
      refine h1.trans ?_
      rw [pow_succ', pow_succ]
      simp only [mul_assoc]
      rfl
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hV : exp ((t / N) • adLinear 𝔸 (∑ k, A k)) ^ N • B =
      exp (t • ∑ k, A k) * B * exp ((-t) • ∑ k, A k) := by
    let _ : NormedAlgebra ℚ (𝔸 →L[ℝ] 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hN'.ne']
    exact exp_smul_adLinear_apply _ t B
  rw [← hU, ← hV]
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · refine (norm_conj_pow_sub_le_aux hPc hP hPD hPh hA (g := 0) (δ := 0) hd (fun a ↦ hT.elim a) hDD
      hPw (fun a ↦ hT.elim a) hr hγ hl le_rfl le_rfl hp hS hN0 (by simp) B).trans_eq ?_
    simp
  · exact haux ((sum_nonneg fun b _ ↦ (norm_nonneg _).trans (hPc b _ (hP b))).trans (hg a₀))
      ((sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀))

end Observable

/-! ### Self-adjoint terms in a C*-algebra -/

section SelfAdjoint

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- The adjoint of a product formula for skew-adjoint elements. -/
theorem star_productFormula_neg_I_smul {κ : Type*} {A : κ → 𝔸} (hA : ∀ k, IsSelfAdjoint (A k))
    (l : List (ℝ × κ)) (t : ℝ) :
    star (productFormula (fun k ↦ (-Complex.I) • A k) l t) =
      productFormula (fun k ↦ (-Complex.I) • A k) l.reverse (-t) := by
  have h1 : ∀ (k : κ) (u : ℝ), star (exp (u • (-Complex.I) • A k)) =
      exp ((-u) • (-Complex.I) • A k) := fun k u ↦ by
    rw [star_exp, star_smul, star_smul, (hA k).star_eq, star_trivial]
    simp
  induction l with
  | nil => simp [productFormula]
  | cons x l ih =>
    have h2 := h1 x.2 (t * x.1)
    rw [List.reverse_cons, productFormula_append, ← ih]
    simp only [productFormula, exponents_cons, exponents_nil, expProd_cons, expProd_nil, one_mul,
      star_mul, smul_smul _ x.1]
    rw [h2, neg_mul]

/-- Multiplying all elements of a nested commutator by the same number. -/
theorem adWord_smul_smul {I : Type*} (z : ℂ) (D : I → 𝔸) (w : List I) (X : 𝔸) :
    adWord (fun i ↦ z • D i) w (z • X) = z ^ (w.length + 1) • adWord D w X := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [adWord_cons, ih, adWord_cons, Ring.lie_def, Ring.lie_def, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_sub, List.length_cons, pow_succ' z (w.length + 1),
      mul_comm (z ^ (w.length + 1)) z]

variable {T I κ : Type*} [Fintype T] [Fintype I] [Finite κ] [DecidableEq κ] {h : T → 𝔸}
  {D : I → 𝔸} {grp : T → κ} {grpD : I → κ} {r : T → T → Prop} [DecidableRel r] {m : T → I → Prop}

/-- **The error of a product formula in the Heisenberg picture, independent of the volume and of the
norms of the on-site terms.** Let `h_a`, `D_i` be finitely many elements of a C*-algebra such that
the sums `∑_{grp a = k} h_a` and `∑_{grpD i = k} D_i` are self-adjoint. Suppose that

* `h_a` and `h_b` commute unless `r a b`, for a symmetric relation `r`;
* the `D_i` commute with each other, `D_i` commutes with `h_a` unless `m a i`, and if `m a i` then
  `D_i` commutes with every `h_b` unrelated to `a`;
* `‖[D_{i_1}, … [D_{i_n}, h_a]]‖ ≤ c_a ∏_j d_{a,i_j}` for all words, `∑_i d_{a,i} ≤ δ` and
  `∑_{b : r a b} c_b ≤ g`;
* `O` commutes with `h_a` and with the `D_i`, `m a i`, for every `a ∉ s`.

For a product formula `𝒮` of order `p ≥ 1` for the parts of `H = ∑_i D_i + ∑_a h_a`, with
`∑_{j : k_j = k} |a_j| ≤ γ` for every `k`, `N ≥ 8 g γ |t|` steps satisfy

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ‖O‖ ∑_{a ∈ s} c_a`. -/
theorem norm_heisenberg_onSite_productFormula_pow_sub_le
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hDs : ∀ k, IsSelfAdjoint (∑ i with grpD i = k, D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hm : ∀ a i, ¬m a i → Commute (h a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → Commute (D i) (h b)) {c : T → ℝ} {d : T → I → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod)
    {g δ : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hδ : ∀ a, ∑ i, d a i ≤ δ)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) •
        (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l)
      ((-Complex.I) • (∑ i, D i + ∑ a, h a)) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * g * γ * |t| ≤ N) {O : 𝔸} {s : Finset T} (hO : ∀ a ∉ s, Commute (h a) O)
    (hDO : ∀ a ∉ s, ∀ i, m a i → Commute (D i) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N -
        exp ((Complex.I * t) • (∑ i, D i + ∑ a, h a)) * O *
          exp ((-Complex.I * t) • (∑ i, D i + ∑ a, h a))‖ ≤
      2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * g * γ * |t|) * (‖O‖ * ∑ a ∈ s, c a) := by
  classical
  have := Fintype.ofFinite κ
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ by simpa using (norm_nonneg _).trans (hb a [])
  have hI : ∀ X : 𝔸, ‖(-Complex.I) • X‖ = ‖X‖ := fun X ↦ by simp [norm_smul]
  -- the test elements: the locality of the term `a`
  set P : T → Set 𝔸 := fun a ↦ {B | ‖B‖ ≤ c a ∧ (∀ i, ¬m a i → Commute B (D i)) ∧
    (∀ b, ¬r a b → Commute B (h b)) ∧ (a ∉ s → Commute B O)} with hPdef
  have hword : ∀ a (w : List I), 0 ≤ (w.map (d a)).prod := fun a w ↦
    List.prod_nonneg fun x hx ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hd a i
  have hP0 : ∀ a, (0 : 𝔸) ∈ P a := fun a ↦
    ⟨by simpa using hc0 a, fun _ _ ↦ .zero_left _, fun _ _ ↦ .zero_left _, fun _ ↦ .zero_left _⟩
  have hPw : ∀ a (w : List I), ∃ B ∈ P a, adWord D w (h a) = (w.map (d a)).prod • B := by
    intro a w
    by_cases hw : ∀ i ∈ w, m a i
    swap
    · -- a letter that commutes with the term
      push Not at hw
      obtain ⟨i, hi, hai⟩ := hw
      refine ⟨0, hP0 a, ?_⟩
      rw [smul_zero]
      clear hword
      induction w with
      | nil => exact absurd hi List.not_mem_nil
      | cons j w ih =>
        rw [adWord_cons]
        rcases List.mem_cons.1 hi with rfl | hi
        · exact (commute_adWord (hm a i hai).symm fun j _ ↦ hDD i j).lie_eq
        · rw [ih hi, Ring.lie_def, mul_zero, zero_mul, sub_zero]
    by_cases hd0 : (w.map (d a)).prod = 0
    · refine ⟨0, hP0 a, ?_⟩
      have h1 := hb a w
      rw [hd0, mul_zero] at h1
      rw [smul_zero, norm_le_zero_iff.1 h1]
    · have hpos := (hword a w).lt_of_ne (Ne.symm hd0)
      have key : ∀ C, Commute (h a) C → (∀ i ∈ w, Commute (D i) C) →
          Commute ((w.map (d a)).prod⁻¹ • adWord D w (h a)) C := fun C h1 h2 ↦
        ((commute_adWord h1.symm fun i hi ↦ (h2 i hi).symm).symm).smul_left _
      refine ⟨(w.map (d a)).prod⁻¹ • adWord D w (h a), ⟨?_, fun i hi ↦ key _ (hm a i hi)
        fun j _ ↦ hDD j i, fun b hab ↦ key _ (hc a b hab) fun i hi ↦ hrm a b hab i (hw i hi),
        fun ha ↦ key _ (hO a ha) fun i hi ↦ hDO a ha i (hw i hi)⟩, by
          rw [smul_smul, mul_inv_cancel₀ hd0, one_smul]⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_comm]
      exact hb a w
  have hPs : ∀ a (z : ℂ), ‖z‖ = 1 → ∀ B ∈ P a, z • B ∈ P a := fun a z hz B hB ↦
    ⟨by rw [norm_smul, hz, one_mul]; exact hB.1, fun i hi ↦ (hB.2.1 i hi).smul_left z,
      fun b hab ↦ (hB.2.2.1 b hab).smul_left z, fun ha ↦ (hB.2.2.2 ha).smul_left z⟩
  have hnI : ‖-Complex.I‖ = 1 := by simp
  have hPh : ∀ a, h a ∈ P a := fun a ↦
    ⟨by simpa using hb a [], fun i hi ↦ hm a i hi, fun b hab ↦ hc a b hab, fun ha ↦ hO a ha⟩
  -- the parts with the factor `-i`
  have hpart : ∀ k, (-Complex.I) • (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) =
      ∑ i with grpD i = k, (-Complex.I) • D i + ∑ a with grp a = k, (-Complex.I) • h a :=
    fun k ↦ by rw [smul_add, smul_sum, smul_sum]
  have htot : ∑ k, (∑ i with grpD i = k, (-Complex.I) • D i +
      ∑ a with grp a = k, (-Complex.I) • h a) = (-Complex.I) • (∑ i, D i + ∑ a, h a) := by
    rw [sum_add_distrib, sum_fiberwise, sum_fiberwise, smul_add, smul_sum, smul_sum]
  have hrev := IsOrder.reverse hS
  rw [← exponents_reverse, ← htot] at hrev
  simp only [hpart] at hrev
  have h1 := norm_conj_productFormula_pow_sub_le_of_testElements (h := fun a ↦ (-Complex.I) • h a)
    (D := fun i ↦ (-Complex.I) • D i) (grp := grp) (grpD := grpD) (r := r) (P := P) (c := c)
    (t := -t) (N := N) (l := l.reverse) (p := p) (g := g) (δ := δ) (γ := γ) (d := d)
    (fun a B hB ↦ hB.1) (fun a ↦ hPs a _ hnI _ (hPh a)) (fun a B hB k u ↦ ?_)
    (fun a B hB b hab ↦ (hB.2.2.1 b hab).smul_right _)
    (fun k ↦ by rw [← hpart]; exact expGrowth_neg_I_smul ((hDs k).add (hh k))) hd hδ
    (fun i j ↦ ((hDD i j).smul_left _).smul_right _) (fun a w ↦ ?_) hg hr hγ
    (fun k ↦ by rw [weight_reverse]; exact hl k) hp hrev hN0 (by rwa [abs_neg]) O
  · have h2 := star_productFormula_neg_I_smul (fun k ↦ (hDs k).add (hh k)) l (t / N)
    simp only [← hpart] at h1
    rw [List.reverse_reverse, neg_div, neg_neg, ← h2, ← star_pow, abs_neg, neg_neg,
      ← smul_sum, sum_add_distrib, sum_fiberwise, sum_fiberwise] at h1
    have h3 : ∀ u : ℝ, u • (-Complex.I) • (∑ i, D i + ∑ a, h a) =
        (-Complex.I * u) • (∑ i, D i + ∑ a, h a) := fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    rw [h3, h3] at h1
    refine le_trans (le_of_eq ?_) (h1.trans ?_)
    · push_cast
      simp only [neg_mul, mul_neg, neg_neg]
    have h5 : ∑ a, commutatorSup (P a) O ≤ 2 * (‖O‖ * ∑ a ∈ s, c a) := by
      rw [← sum_subset (subset_univ s) fun a _ ha ↦ le_antisymm (commutatorSup_le (S := P a) le_rfl
        fun B hB ↦ by rw [(hB.2.2.2 ha).lie_eq, norm_zero]) (commutatorSup_nonneg _ _),
        mul_sum, mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      exact (commutatorSup_le_two_mul (S := P a) (hc0 a) (fun B hB ↦ hB.1) O).trans_eq (by ring)
    rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
    · simp [Finset.eq_empty_of_isEmpty s]
    have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ hc0 b).trans (hg a₀)
    have hδ0 : 0 ≤ δ := (sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀)
    exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq (by ring)
  · -- the test elements are invariant under the on-site evolution
    set X := ∑ i with grpD i = k, (-Complex.I) • D i with hX
    set Z := ∑ i with grpD i = k ∧ m a i, (-Complex.I) • D i with hZ
    have hXZ : X - Z = ∑ i with grpD i = k ∧ ¬m a i, (-Complex.I) • D i := by
      rw [sub_eq_iff_eq_add', hX, hZ, ← filter_filter, ← filter_filter,
        sum_filter_add_sum_filter_not]
    have hZC : ∀ C, (∀ i, m a i → Commute (D i) C) → Commute Z C := fun C hC ↦
      Commute.sum_left _ _ _ fun i hi ↦ (hC i (mem_filter.1 hi).2.2).smul_left _
    have h2 := exp_conj_eq_of_commute (X := X) (Z := Z) (B := B)
      (hZC X fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ (hDD i j).smul_right _) (by
        rw [hXZ]
        exact Commute.sum_right _ _ _ fun i hi ↦
          (hB.2.1 i (mem_filter.1 hi).2.2).smul_right _) u
    have hXg : ExpGrowth X 0 := by
      rw [hX, ← smul_sum]; exact expGrowth_neg_I_smul (hDs k)
    refine ⟨(norm_exp_conj_le hXg B u).trans hB.1, ?_⟩
    rw [h2]
    exact ⟨fun i hi ↦ commute_exp_conj (hZC _ fun j _ ↦ hDD j i) (hB.2.1 i hi) u,
      fun b hab ↦ commute_exp_conj (hZC _ (hrm a b hab)) (hB.2.2.1 b hab) u,
      fun ha ↦ commute_exp_conj (hZC _ (hDO a ha)) (hB.2.2.2 ha) u⟩
  · obtain ⟨B, hB, h2⟩ := hPw a w
    refine ⟨(-Complex.I) ^ (w.length + 1) • B, hPs a _ (by rw [norm_pow, hnI, one_pow]) B hB, ?_⟩
    rw [adWord_smul_smul, h2, smul_comm]

end SelfAdjoint

end ProductFormula
