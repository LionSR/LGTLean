/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Lower bounds for the degree of polynomials that vanish on constant cells

Let every variable `i` touch a set `E i` of points. A polynomial *vanishes at the point `v`* if it
is zero whenever all variables that touch `v` have the same value (`ManyBody.VanishesAt`). This
file bounds from below the degree of a nonzero polynomial that vanishes at every point of a set
`S`; the bound is stated for the given variables and any further ones that touch at most one point
of `S` each (`ManyBody.DegreeBound`).

The method is to compare two variables `X_i`, `X_j`. Either `X_i - X_j` divides the polynomial, and
the quotient has a smaller degree and vanishes at all points of `S` that are not touched by both, or
the polynomial is still nonzero after `X_j` is replaced by `X_i`, and the new variable touches the
points of both (`ManyBody.DegreeBound.pair`). If at most two variables touch a point, the
second case is impossible (`ManyBody.DegreeBound.vert`, `ManyBody.DegreeBound.forced`). For a point
touched by four variables this gives the elimination of the point: the variables are joined in two
pairs, at the price of one degree (`ManyBody.DegreeBound.elim`).

The file does not mention spins; it is used in `LGTLean/Models/QuantumLink/LargeTorus.lean`.

## Main definitions

* `ManyBody.VanishesAt`, `ManyBody.DegreeBound`.
-/

open MvPolynomial

noncomputable section

namespace ManyBody

variable {J V : Type*}

/-- **The polynomial vanishes at the point `v`**: it is zero whenever the variables that touch `v`
have the same value. -/
def VanishesAt (H : J → Set V) (v : V) (q : MvPolynomial J ℂ) : Prop :=
  ∀ x : J → ℂ, (∀ i j, v ∈ H i → v ∈ H j → x i = x j) → eval x q = 0

theorem VanishesAt.mono {H H' : J → Set V} {v : V} {q : MvPolynomial J ℂ} (h : VanishesAt H v q)
    (hH : ∀ i, v ∈ H i → v ∈ H' i) : VanishesAt H' v q := fun x hx ↦
  h x fun i j hi hj ↦ hx i j (hH i hi) (hH j hj)

section PairStep

variable [DecidableEq J]

/-- Replacing the variable `b` by the variable `a`. -/
private def join (a b : J) (k : J) : J :=
  if k = b then a else k

/-- A polynomial that vanishes for `X_a = X_b` is divisible by `X_a - X_b`. -/
theorem dvd_of_rename_eq_zero {a b : J} {q : MvPolynomial J ℂ}
    (h : rename (fun k ↦ if k = b then a else k) q = 0) : X a - X b ∣ q := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  set I := Ideal.span {(X a - X b : MvPolynomial J ℂ)} with hI
  have h1 : (Ideal.Quotient.mkₐ ℂ I).comp (rename fun k ↦ if k = b then a else k) =
      Ideal.Quotient.mkₐ ℂ I := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, rename_X]
    split_ifs with hk
    · subst hk
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    · rfl
  have h2 := DFunLike.congr_fun h1 q
  rw [AlgHom.comp_apply, h, map_zero] at h2
  exact h2.symm

/-- **The comparison of two variables.** A nonzero polynomial that vanishes at the points of `S`
either is a multiple of `X_a - X_b`, and the quotient vanishes at the points of `S` not touched by
both, or it is nonzero after `X_b` is replaced by `X_a`. -/
theorem pair_step {H : J → Set V} {S : Set V} {q : MvPolynomial J ℂ} (hq : q ≠ 0)
    (h : ∀ v ∈ S, VanishesAt H v q) {a b : J} (hab : a ≠ b) :
    (∃ r ≠ 0, r.totalDegree + 1 ≤ q.totalDegree ∧
      ∀ v ∈ S, ¬(v ∈ H a ∧ v ∈ H b) → VanishesAt H v r) ∨
      rename (fun k ↦ if k = b then a else k) q ≠ 0 := by
  by_cases h0 : rename (fun k ↦ if k = b then a else k) q = 0
  · left
    obtain ⟨r, rfl⟩ := dvd_of_rename_eq_zero h0
    have hr : r ≠ 0 := right_ne_zero_of_mul hq
    refine ⟨r, hr, ?_, fun v hv hvab x hx ↦ ?_⟩
    · rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) hr, add_comm]
      refine Nat.add_le_add_right ?_ _
      rw [Nat.one_le_iff_ne_zero, ne_eq, totalDegree_eq_zero_iff_eq_C]
      intro h1
      have h2 := congrArg (eval fun k ↦ if k = a then (1 : ℂ) else 0) h1
      have h3 := congrArg (eval fun _ ↦ (0 : ℂ)) h1
      simp only [map_sub, eval_X, eval_C, ite_true, hab.symm, ite_false] at h2 h3
      rw [← h2] at h3
      norm_num at h3
    · -- change the value of one of the two variables that does not touch `v`
      obtain ⟨c, hc, hcv⟩ : ∃ c, (c = a ∨ c = b) ∧ v ∉ H c := by
        by_cases ha : v ∈ H a
        · exact ⟨b, .inr rfl, fun hb ↦ hvab ⟨ha, hb⟩⟩
        · exact ⟨a, .inl rfl, ha⟩
      set φ : MvPolynomial J ℂ →ₐ[ℂ] Polynomial ℂ :=
        aeval fun k ↦ if k = c then Polynomial.X else Polynomial.C (x k) with hφ
      have heval (s : ℂ) (p : MvPolynomial J ℂ) :
          (φ p).eval s = eval (Function.update x c s) p := by
        have h1 : (Polynomial.aeval s).comp φ = aeval (Function.update x c s) := by
          refine MvPolynomial.algHom_ext fun k ↦ ?_
          rw [AlgHom.comp_apply, hφ, aeval_X, aeval_X]
          by_cases hk : k = c
          · subst hk
            simp
          · simp [hk]
        have h2 := DFunLike.congr_fun h1 p
        rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h2
        rw [h2, MvPolynomial.aeval_eq_eval]
      have h1 : φ ((X a - X b) * r) = 0 := by
        refine Polynomial.funext fun s ↦ ?_
        rw [heval, Polynomial.eval_zero]
        refine h v hv _ fun i j hi hj ↦ ?_
        have hi' : i ≠ c := fun h ↦ hcv (h ▸ hi)
        have hj' : j ≠ c := fun h ↦ hcv (h ▸ hj)
        rw [Function.update_of_ne hi', Function.update_of_ne hj']
        exact hx i j hi hj
      rw [map_mul] at h1
      have h2 : φ (X a - X b) ≠ 0 := by
        rw [map_sub, hφ, aeval_X, aeval_X]
        rcases hc with rfl | rfl
        · rw [ite_eq_left rfl, ite_eq_right hab.symm]
          exact Polynomial.X_sub_C_ne_zero _
        · rw [ite_eq_left rfl, ite_eq_right hab, ← neg_ne_zero, neg_sub]
          exact Polynomial.X_sub_C_ne_zero _
      have h3 := heval (x c) r
      rw [(mul_eq_zero.mp h1).resolve_left h2, Polynomial.eval_zero, Function.update_eq_self] at h3
      exact h3.symm
  · exact .inr h0

/-- After `X_b` is replaced by `X_a`, the polynomial vanishes at `v` for every incidence in which
`a` touches what `a` and `b` touched. -/
theorem VanishesAt.rename_join {H H' : J → Set V} {v : V} {q : MvPolynomial J ℂ}
    (h : VanishesAt H v q) {a b : J} (hb : v ∈ H b → v ∈ H' a)
    (hH : ∀ i, i ≠ b → v ∈ H i → v ∈ H' i) :
    VanishesAt H' v (rename (fun k ↦ if k = b then a else k) q) := fun x hx ↦ by
  rw [eval_rename]
  refine h _ fun i j hi hj ↦ hx _ _ ?_ ?_
  · dsimp only
    split_ifs with h1
    · exact hb (h1 ▸ hi)
    · exact hH i h1 hi
  · dsimp only
    split_ifs with h1
    · exact hb (h1 ▸ hj)
    · exact hH j h1 hj

end PairStep

variable {I : Type*}

/-- **A lower bound for the degree**: every nonzero polynomial in the variables `I`, which touch the
points `E i`, and in finitely many further variables, each of which touches at most one point of
`S`, that vanishes at every point of `S` has degree at least `D`. -/
def DegreeBound (E : I → Set V) (S : Set V) (D : ℕ) : Prop :=
  ∀ (K : Type) [Finite K] (F : K → Set V), (∀ k, (F k ∩ S).Subsingleton) →
    ∀ q : MvPolynomial (I ⊕ K) ℂ, q ≠ 0 → (∀ v ∈ S, VanishesAt (Sum.elim E F) v q) →
      D ≤ q.totalDegree

namespace DegreeBound

theorem zero (E : I → Set V) (S : Set V) : DegreeBound E S 0 := fun _ _ _ _ _ _ _ ↦ Nat.zero_le _

/-- Only the points of `S` matter, and touching more points weakens the hypothesis. -/
theorem mono {E E' : I → Set V} {S : Set V} {D : ℕ} (h : DegreeBound E' S D)
    (hE : ∀ i, ∀ v ∈ S, v ∈ E i → v ∈ E' i) : DegreeBound E S D := fun K _ F hF q hq hv ↦
  h K F hF q hq fun v hvS ↦ (hv v hvS).mono fun i hi ↦ by
    rcases i with i | k
    · exact hE i v hvS hi
    · exact hi

private theorem subsingleton_diff {F S T : Set V} (h : (F ∩ S).Subsingleton) :
    (F ∩ (S \ T)).Subsingleton :=
  h.anti (Set.inter_subset_inter_right _ Set.sdiff_subset)

/-- **Comparing two variables.** -/
theorem pair {E E' : I → Set V} {S : Set V} {D : ℕ} {a b : I} (hab : a ≠ b)
    (h1 : DegreeBound E (S \ (E a ∩ E b)) D) (h2 : DegreeBound E' S (D + 1))
    (hb : ∀ v ∈ S, v ∈ E b → v ∈ E' a) (hE : ∀ i, i ≠ b → ∀ v ∈ S, v ∈ E i → v ∈ E' i) :
    DegreeBound E S (D + 1) := by
  classical
  intro K _ F hF q hq hv
  rcases pair_step hq hv (a := Sum.inl a) (b := Sum.inl b) (by simpa using hab) with
    ⟨r, hr, hd, hr2⟩ | hne
  · refine le_trans (Nat.add_le_add_right (h1 K F (fun k ↦ subsingleton_diff (hF k)) r hr
      fun v hvS ↦ hr2 v hvS.1 hvS.2) 1) hd
  · refine (h2 K F hF _ hne fun v hvS ↦ (hv v hvS).rename_join (fun h ↦ hb v hvS h)
      fun i hi h ↦ ?_).trans (totalDegree_rename_le _ _)
    rcases i with i | k
    · exact hE i (fun h ↦ hi (by rw [h])) v hvS h
    · exact h

/-- **Two variables that touch no common point can be joined** without loss. -/
theorem free {E E' : I → Set V} {S : Set V} {D : ℕ} {a b : I} (hab : a ≠ b)
    (h0 : ∀ v ∈ S, v ∈ E a → v ∉ E b) (h2 : DegreeBound E' S D)
    (hb : ∀ v ∈ S, v ∈ E b → v ∈ E' a) (hE : ∀ i, i ≠ b → ∀ v ∈ S, v ∈ E i → v ∈ E' i) :
    DegreeBound E S D := by
  classical
  intro K _ F hF q hq hv
  induction hn : q.totalDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    subst hn
    rcases pair_step hq hv (a := Sum.inl a) (b := Sum.inl b) (by simpa using hab) with
      ⟨r, hr, hd, hr2⟩ | hne
    · exact (ih _ (by omega) r hr (fun v hvS ↦ hr2 v hvS fun h ↦ h0 v hvS h.1 h.2) rfl).trans
        (by omega)
    · refine (h2 K F hF _ hne fun v hvS ↦ (hv v hvS).rename_join (fun h ↦ hb v hvS h)
        fun i hi h ↦ ?_).trans (totalDegree_rename_le _ _)
      rcases i with i | k
      · exact hE i (fun h ↦ hi (by rw [h])) v hvS h
      · exact h

/-- **The further variables at a point can be removed**: to bound the degree by `D + 1` it is enough
to bound it by `D` without the point `v`, and by `D + 1` for polynomials in which a variable that
touches `v` and is not in `I` is the only variable that touches `v`. -/
private theorem absorb {E : I → Set V} {S : Set V} {D : ℕ} {v : V} (hvS : v ∈ S)
    (h1 : DegreeBound E (S \ {v}) D)
    (h2 : ∀ (K : Type) [Finite K] (F : K → Set V), (∀ k, (F k ∩ S).Subsingleton) →
      (∀ k, v ∈ F k → ∀ j, v ∈ Sum.elim E F j → j = Sum.inr k) →
        ∀ q : MvPolynomial (I ⊕ K) ℂ, q ≠ 0 → (∀ w ∈ S, VanishesAt (Sum.elim E F) w q) →
          D + 1 ≤ q.totalDegree) :
    DegreeBound E S (D + 1) := by
  classical
  intro K _ F hF q hq hv
  have := Fintype.ofFinite K
  induction hn : (Finset.univ.filter fun k ↦ v ∈ F k).card using Nat.strong_induction_on
    generalizing F q with
  | _ n ih =>
    subst hn
    by_cases hk : ∀ k, v ∈ F k → ∀ j, v ∈ Sum.elim E F j → j = Sum.inr k
    · exact h2 K F hF hk q hq hv
    · push Not at hk
      obtain ⟨k, hvk, j, hvj, hjk⟩ := hk
      -- the variable `k` touches no other point of `S`
      have honly (w : V) (hw : w ∈ S) (hwk : w ∈ F k) : w = v := hF k ⟨hwk, hw⟩ ⟨hvk, hvS⟩
      rcases pair_step hq hv hjk with ⟨r, hr, hd, hr2⟩ | hne
      · refine le_trans (Nat.add_le_add_right (h1 K F (fun k ↦ subsingleton_diff (hF k)) r hr
          fun w hw ↦ hr2 w hw.1 fun h ↦ hw.2 (honly w hw.1 h.2)) 1) hd
      · set F' : K → Set V := fun l ↦ if l = k then ∅ else F l with hF'
        refine (ih _ (Finset.card_lt_card ?_) F' (fun l ↦ ?_) _ hne (fun w hw ↦
          (hv w hw).rename_join (fun h ↦ ?_) fun i hi h ↦ ?_) rfl).trans (totalDegree_rename_le _ _)
        · refine (Finset.ssubset_iff_of_subset fun l hl ↦ ?_).mpr
            ⟨k, by simp [hvk], by simp [hF']⟩
          by_cases hlk : l = k <;> simp_all
        · by_cases hlk : l = k
          · simp [hF', hlk]
          · simpa [hF', hlk] using hF l
        · -- `k` touches only `v`, which `j` touches
          have hwv := honly w hw h
          subst hwv
          rcases j with i | l
          · exact hvj
          · have hlk : l ≠ k := fun h ↦ hjk (by rw [h])
            simpa [hF', hlk] using hvj
        · rcases i with i | l
          · exact h
          · have hlk : l ≠ k := fun h ↦ hi (by rw [h])
            simpa [hF', hlk] using h

/-- **A point touched by at most one variable of `I`.** -/
theorem vert {E : I → Set V} {S : Set V} {D : ℕ} {v : V} (hvS : v ∈ S)
    (h1 : DegreeBound E (S \ {v}) D) (hv1 : ∀ i j, v ∈ E i → v ∈ E j → i = j) :
    DegreeBound E S (D + 1) := by
  refine absorb hvS h1 fun K _ F hF hk q hq hv ↦ absurd (MvPolynomial.funext fun x ↦ ?_) hq
  rw [map_zero]
  refine hv v hvS x fun i j hi hj ↦ ?_
  rcases i with i | k
  · rcases j with j | l
    · rw [hv1 i j hi hj]
    · rw [hk l hj _ hi]
  · rw [hk k hi _ hj]

/-- **A point touched by exactly two variables of `I`.** -/
theorem forced {E : I → Set V} {S : Set V} {D : ℕ} {v : V} (hvS : v ∈ S) {a b : I} (hab : a ≠ b)
    (h1 : DegreeBound E (S \ {v}) D) (h2 : DegreeBound E (S \ (E a ∩ E b)) D)
    (hv1 : ∀ i, v ∈ E i → i = a ∨ i = b) : DegreeBound E S (D + 1) := by
  classical
  refine absorb hvS h1 fun K _ F hF hk q hq hv ↦ ?_
  rcases pair_step hq hv (a := Sum.inl a) (b := Sum.inl b) (by simpa using hab) with
    ⟨r, hr, hd, hr2⟩ | hne
  · exact le_trans (Nat.add_le_add_right (h2 K F (fun k ↦ subsingleton_diff (hF k)) r hr
      fun v hvS ↦ hr2 v hvS.1 hvS.2) 1) hd
  · refine absurd (MvPolynomial.funext fun x ↦ ?_) hne
    rw [map_zero, eval_rename]
    refine hv v hvS _ fun i j hi hj ↦ ?_
    have key (i : I ⊕ K) (hi : v ∈ Sum.elim E F i) (hi' : ∃ i', i = Sum.inl i') :
        (x ∘ fun k ↦ if k = Sum.inl b then Sum.inl a else k) i = x (Sum.inl a) := by
      obtain ⟨i', rfl⟩ := hi'
      rcases hv1 i' hi with rfl | rfl <;> simp
    rcases i with i | k
    · rcases j with j | l
      · rw [key _ hi ⟨i, rfl⟩, key _ hj ⟨j, rfl⟩]
      · rw [hk l hj _ hi]
    · rw [hk k hi _ hj]

/-- **The elimination of a point touched by four variables of `I`**, no two of which touch another
common point. The variables are joined in the pairs `a, b` and `c, d`; the degree decreases by
one. -/
theorem elim {E E' : I → Set V} {S : Set V} {D : ℕ} {v : V} (hvS : v ∈ S) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hv1 : ∀ i, v ∈ E i → i = a ∨ i = b ∨ i = c ∨ i = d)
    (h1 : ∀ w ∈ S, w ≠ v → (w ∈ E a → w ∉ E b ∧ w ∉ E c ∧ w ∉ E d) ∧
      (w ∈ E b → w ∉ E c ∧ w ∉ E d) ∧ (w ∈ E c → w ∉ E d))
    (h : DegreeBound E' (S \ {v}) D)
    (hEa : ∀ w ∈ S, w ≠ v → w ∈ E a ∨ w ∈ E b → w ∈ E' a)
    (hEc : ∀ w ∈ S, w ≠ v → w ∈ E c ∨ w ∈ E d → w ∈ E' c)
    (hE : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → ∀ w ∈ S, w ≠ v → w ∈ E i → w ∈ E' i) :
    DegreeBound E S (D + 1) := by
  classical
  set E₁ : I → Set V := fun i ↦ if i = b then ∅ else if i = a then E a ∪ E b else E i with hE₁
  set E₂ : I → Set V := fun i ↦ if i = d then ∅ else if i = c then E c ∪ E d else E₁ i with hE₂
  have e1a : E₁ a = E a ∪ E b := by simp [hE₁, hab]
  have e1b : E₁ b = ∅ := by simp [hE₁]
  have e1 (i : I) (hia : i ≠ a) (hib : i ≠ b) : E₁ i = E i := by simp [hE₁, hia, hib]
  have e2c : E₂ c = E c ∪ E d := by simp [hE₂, hcd]
  have e2d : E₂ d = ∅ := by simp [hE₂]
  have e2 (i : I) (hic : i ≠ c) (hid : i ≠ d) : E₂ i = E₁ i := by simp [hE₂, hic, hid]
  -- without `v`: all joins are free
  have g2 : DegreeBound E₂ (S \ {v}) D := by
    refine h.mono fun i w hw hi ↦ ?_
    by_cases hid : i = d
    · simp [hid, e2d] at hi
    by_cases hic : i = c
    · subst hic
      rw [e2c] at hi
      exact hEc w hw.1 hw.2 hi
    rw [e2 i hic hid] at hi
    by_cases hib : i = b
    · simp [hib, e1b] at hi
    by_cases hia : i = a
    · subst hia
      rw [e1a] at hi
      exact hEa w hw.1 hw.2 hi
    rw [e1 i hia hib] at hi
    exact hE i hia hib hic hid w hw.1 hw.2 hi
  have g1 : DegreeBound E₁ (S \ {v}) D := by
    refine free hcd (fun w hw hwc ↦ ?_) g2 (fun w _ hw ↦ ?_) fun i hid w _ hw ↦ ?_
    · rw [e1 c hac.symm hbc.symm] at hwc
      rw [e1 d had.symm hbd.symm]
      exact (h1 w hw.1 hw.2).2.2 hwc
    · rw [e1 d had.symm hbd.symm] at hw
      exact e2c ▸ .inr hw
    · by_cases hic : i = c
      · subst hic
        rw [e1 i hac.symm hbc.symm] at hw
        exact e2c ▸ .inl hw
      · rwa [e2 i hic hid]
  have g0 : DegreeBound E (S \ {v}) D := by
    refine free hab (fun w hw hwa ↦ ((h1 w hw.1 hw.2).1 hwa).1) g1 (fun w _ hw ↦ ?_)
      fun i hib w _ hw ↦ ?_
    · exact e1a ▸ .inr hw
    · by_cases hia : i = a
      · subst hia
        exact e1a ▸ .inl hw
      · rwa [e1 i hia hib]
  -- the points other than `v` touched by both variables of a pair
  have hsub {T : Set V} {E : I → Set V} (hE : DegreeBound E (S \ {v}) D)
      (hT : ∀ w ∈ S, w ≠ v → w ∉ T) : DegreeBound E (S \ T) D := by
    by_cases hvT : v ∈ T
    · have h2 : S \ T = S \ {v} := by
        ext w
        constructor
        · rintro ⟨hw, hwT⟩
          exact ⟨hw, fun h ↦ hwT (h ▸ hvT)⟩
        · rintro ⟨hw, hwv⟩
          exact ⟨hw, hT w hw hwv⟩
      rwa [h2]
    · intro K _ F hF q hq hv
      exact hE K F (fun k ↦ (hF k).anti fun w hw ↦ ⟨hw.1, hw.2.1, hT w hw.2.1 hw.2.2⟩) q hq
        fun w hw ↦ hv w ⟨hw.1, hT w hw.1 hw.2⟩
  refine pair (E' := E₁) hab (hsub g0 fun w hw hwv hT ↦ ((h1 w hw hwv).1 hT.1).1 hT.2) ?_
    (fun w _ hw ↦ e1a ▸ .inr hw) fun i hib w _ hw ↦ ?_
  · refine pair (E' := E₂) hcd (hsub g1 fun w hw hwv hT ↦ ?_) ?_
      (fun w _ hw ↦ ?_) fun i hid w _ hw ↦ ?_
    · rw [e1 c hac.symm hbc.symm, e1 d had.symm hbd.symm] at hT
      exact (h1 w hw hwv).2.2 hT.1 hT.2
    · refine forced hvS hac g2 (hsub g2 fun w hw hwv hT ↦ ?_) fun i hi ↦ ?_
      · rw [e2 a hac had, e1a, e2c] at hT
        have h2 := h1 w hw hwv
        rcases hT with ⟨h3 | h3, h4 | h4⟩
        · exact (h2.1 h3).2.1 h4
        · exact (h2.1 h3).2.2 h4
        · exact (h2.2.1 h3).1 h4
        · exact (h2.2.1 h3).2 h4
      · by_cases hid : i = d
        · simp [hid, e2d] at hi
        by_cases hic : i = c
        · exact .inr hic
        rw [e2 i hic hid] at hi
        by_cases hib : i = b
        · simp [hib, e1b] at hi
        by_cases hia : i = a
        · exact .inl hia
        rw [e1 i hia hib] at hi
        rcases hv1 i hi with h | h | h | h <;> contradiction
    · rw [e1 d had.symm hbd.symm] at hw
      exact e2c ▸ .inr hw
    · by_cases hic : i = c
      · subst hic
        rw [e1 i hac.symm hbc.symm] at hw
        exact e2c ▸ .inl hw
      · rwa [e2 i hic hid]
  · by_cases hia : i = a
    · subst hia
      exact e1a ▸ .inl hw
    · rwa [e1 i hia hib]

/-- **Changing the variables and the points.** The variables `i` with `g i = none`, of which there
are finitely many, touch at most one point of `S`; the others are mapped injectively. -/
theorem transport {I : Type} {I' V' : Type*} {E : I → Set V} {S : Set V} {E' : I' → Set V'}
    {S' : Set V'} {D : ℕ} (h : DegreeBound E' S' D) (φ : V → V')
    (g : I → Option I') [Finite {i // g i = none}]
    (hg : ∀ i j k, g i = some k → g j = some k → i = j)
    (hφ : ∀ v' ∈ S', ∃ v ∈ S, φ v = v')
    (hE : ∀ i k, g i = some k → ∀ v ∈ S, v ∈ E i → φ v ∈ E' k)
    (hnone : ∀ i, g i = none → (E i ∩ S).Subsingleton) : DegreeBound E S D := by
  classical
  intro K _ F hF q hq hv
  set G : I ⊕ K → I' ⊕ ({i // g i = none} ⊕ K) := fun j ↦ match j with
    | .inl i => match hi : g i with
      | some k => .inl k
      | none => .inr (.inl ⟨i, hi⟩)
    | .inr k => .inr (.inr k) with hG
  have hGi (i : I) (k : I') (hk : g i = some k) : G (.inl i) = .inl k := by
    simp only [hG]
    split
    · simp_all
    · simp_all
  have hGn (i : I) (hk : g i = none) : G (.inl i) = .inr (.inl ⟨i, hk⟩) := by
    simp only [hG]
    split
    · simp_all
    · rfl
  have hGk (k : K) : G (.inr k) = .inr (.inr k) := rfl
  have hinj : Function.Injective G := by
    rintro (i | k) (j | l) h
    · cases hi : g i with
      | none =>
        rw [hGn i hi] at h
        cases hj : g j with
        | none =>
          rw [hGn j hj] at h
          simpa using h
        | some l =>
          rw [hGi j l hj] at h
          simp at h
      | some k =>
        rw [hGi i k hi] at h
        cases hj : g j with
        | none =>
          rw [hGn j hj] at h
          simp at h
        | some l =>
          rw [hGi j l hj] at h
          obtain rfl : k = l := by simpa using h
          rw [hg i j k hi hj]
    · rw [hGk] at h
      cases hi : g i with
      | none => simp [hGn i hi] at h
      | some k => simp [hGi i k hi] at h
    · rw [hGk] at h
      cases hj : g j with
      | none => simp [hGn j hj] at h
      | some k => simp [hGi j k hj] at h
    · simpa [hGk] using h
  set F' : {i // g i = none} ⊕ K → Set V' := fun j ↦ match j with
    | .inl i => φ '' (E i.val ∩ S)
    | .inr k => φ '' (F k ∩ S) with hF'
  have hq' : rename G q ≠ 0 := fun h0 ↦ hq (rename_injective G hinj (by rw [h0, map_zero]))
  refine (h ({i // g i = none} ⊕ K) F' (fun j ↦ ?_) _ hq' fun v' hv' x hx ↦ ?_).trans
    (totalDegree_rename_le _ _)
  · refine Set.Subsingleton.anti ?_ Set.inter_subset_left
    rcases j with i | k
    · exact (hnone i.val i.property).image φ
    · exact (hF k).image φ
  · obtain ⟨v, hvS, rfl⟩ := hφ v' hv'
    rw [eval_rename]
    have key (j : I ⊕ K) (hj : v ∈ Sum.elim E F j) : φ v ∈ Sum.elim E' F' (G j) := by
      rcases j with i | k
      · cases hi : g i with
        | none =>
          rw [hGn i hi, Sum.elim_inr]
          exact ⟨v, ⟨hj, hvS⟩, rfl⟩
        | some k =>
          rw [hGi i k hi]
          exact hE i k hi v hvS hj
      · exact ⟨v, ⟨hj, hvS⟩, rfl⟩
    exact hv v hvS _ fun i j hi hj ↦ hx _ _ (key i hi) (key j hj)

/-- The variables of a finite set that touch at most one point of `S` can be counted among the
further variables. -/
theorem drop {I : Type} {E : I → Set V} {S : Set V} {D : ℕ} (T : Set I) [Finite T]
    [DecidablePred (· ∈ T)] (hT : ∀ i ∈ T, (E i ∩ S).Subsingleton)
    (h : DegreeBound (fun i ↦ if i ∈ T then ∅ else E i) S D) : DegreeBound E S D := by
  have hfin : Finite {i // (if i ∈ T then none else some i) = none} :=
    Finite.of_injective (fun i ↦ (⟨i.val, by
      by_contra hi
      have h1 := i.property
      rw [ite_eq_right hi] at h1
      exact absurd h1 (by simp)⟩ : T)) fun i j h ↦ by simpa [Subtype.ext_iff] using h
  refine h.transport id (fun i ↦ if i ∈ T then none else some i) (fun i j k hi hj ↦ ?_)
    (fun v hv ↦ ⟨v, hv, rfl⟩) (fun i k hi v _ hvi ↦ ?_) fun i hi ↦ hT i ?_
  · split_ifs at hi hj
    rw [Option.some.inj hi, Option.some.inj hj]
  · split_ifs at hi with hiT
    obtain rfl := Option.some.inj hi
    rw [ite_eq_right hiT]
    exact hvi
  · by_contra hiT
    rw [ite_eq_right hiT] at hi
    exact absurd hi (by simp)

end DegreeBound

/-! ### Certificates -/

/-- **A certificate for a lower bound of the degree**: the rules `vert`, `forced` and `pair`, with
the point and the variables to which they are applied. -/
inductive DegreeCert : Type
  /-- The bound `0`. -/
  | done : DegreeCert
  /-- The rule `DegreeBound.vert` for the point `v`, touched at most by the variable `i` and by
  variables that touch no other point. -/
  | vert (v i : ℕ) (c : DegreeCert) : DegreeCert
  /-- The rule `DegreeBound.forced` for the point `v`, touched only by the variables `i`, `j` and by
  variables that touch no other point. -/
  | forced (v i j : ℕ) (c₁ c₂ : DegreeCert) : DegreeCert
  /-- The rule `DegreeBound.pair` for the variables `i`, `j`. -/
  | pair (i j : ℕ) (c₁ c₂ : DegreeCert) : DegreeCert

/-- The bits of `s` that are not bits of `m`. -/
private def bitDiff (s m : ℕ) : ℕ :=
  s ^^^ (s &&& m)

/-- At most one binary digit of `m` is a digit of `s`. -/
private def small (s m : ℕ) : Bool :=
  (m &&& s) &&& ((m &&& s) - 1) == 0

private theorem subsingleton_of_small {s m : ℕ} (h : small s m = true) :
    ({v : ℕ | m.testBit v = true} ∩ {v : ℕ | s.testBit v = true}).Subsingleton := by
  rw [small, beq_iff_eq] at h
  have key {a b : ℕ} (hab : a < b) (ha : (m &&& s).testBit a = true)
      (hb : (m &&& s).testBit b = true) : False := by
    -- the digit `b` does not change when one is subtracted, because of the smaller digit `a`
    generalize m &&& s = x at *
    have h1 : ¬2 ^ b ∣ x := by
      rintro ⟨k, rfl⟩
      rw [Nat.testBit_two_pow_mul, decide_eq_false (by omega), Bool.false_and] at ha
      exact Bool.false_ne_true ha
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 ↦ h1 (h0 ▸ dvd_zero _)
    have h2 : y.testBit b = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb ⊢
      rwa [Nat.succ_div_of_not_dvd h1] at hb
    have h3 : ((y + 1) &&& (y + 1 - 1)).testBit b = true := by
      rw [Nat.testBit_and, hb, Nat.add_sub_cancel, h2]
      rfl
    rw [h, Nat.zero_testBit] at h3
    exact Bool.false_ne_true h3
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
  have ha2 : (m &&& s).testBit a = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨ha, ha'⟩
  have hb2 : (m &&& s).testBit b = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hb, hb'⟩
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact (key h1 ha2 hb2).elim
  · exact h1
  · exact (key h1 hb2 ha2).elim

private theorem testBit_bitDiff (s m v : ℕ) :
    (bitDiff s m).testBit v = (s.testBit v && !m.testBit v) := by
  rw [bitDiff, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit v <;> cases m.testBit v <;> rfl

private theorem setOf_testBit_bitDiff (s m : ℕ) :
    {v : ℕ | (bitDiff s m).testBit v = true} =
      {v : ℕ | s.testBit v = true} \ {v : ℕ | m.testBit v = true} := by
  ext w
  change (bitDiff s m).testBit w = true ↔ s.testBit w = true ∧ ¬m.testBit w = true
  rw [testBit_bitDiff]
  cases s.testBit w <;> cases m.testBit w <;> decide

private theorem setOf_testBit_two_pow (v : ℕ) : {w : ℕ | (2 ^ v).testBit w = true} = {v} := by
  ext w
  change (2 ^ v).testBit w = true ↔ w = v
  rw [Nat.testBit_two_pow, decide_eq_true_iff, eq_comm]

private theorem setOf_testBit_and (m n : ℕ) : {w : ℕ | (m &&& n).testBit w = true} =
    {w : ℕ | m.testBit w = true} ∩ {w : ℕ | n.testBit w = true} := by
  ext w
  change (m &&& n).testBit w = true ↔ m.testBit w = true ∧ n.testBit w = true
  rw [Nat.testBit_and, Bool.and_eq_true]

namespace DegreeCert

/-- **The verification of a certificate** for the variables that touch the points given by the
binary digits of the entries of `L`, the set of points given by the digits of `s`, and the bound
`D`. -/
def check : DegreeCert → (s : ℕ) → (L : List ℕ) → (D : ℕ) → Bool
  | done, _, _, D => D == 0
  | vert _ _ _, _, _, 0 => true
  | vert v i c, s, L, D + 1 => s.testBit v &&
      ((List.range L.length).all fun k ↦ k == i || small s (L.getD k 0) ||
        !(L.getD k 0).testBit v) &&
        c.check (bitDiff s (2 ^ v)) L D
  | forced _ _ _ _ _, _, _, 0 => true
  | forced v i j c₁ c₂, s, L, D + 1 => s.testBit v && i != j &&
      ((List.range L.length).all fun k ↦ k == i || k == j || small s (L.getD k 0) ||
        !(L.getD k 0).testBit v) &&
        c₁.check (bitDiff s (L.getD i 0 &&& L.getD j 0)) L D && c₂.check (bitDiff s (2 ^ v)) L D
  | pair _ _ _ _, _, _, 0 => true
  | pair i j c₁ c₂, s, L, D + 1 => i != j && decide (i < L.length) &&
      c₁.check (bitDiff s (L.getD i 0 &&& L.getD j 0)) L D &&
        c₂.check s ((L.set i (L.getD i 0 ||| L.getD j 0)).set j 0) (D + 1)

private theorem not_testBit_of_all {L : List ℕ} {v : ℕ} {P : ℕ → Bool}
    (h : ((List.range L.length).all fun k ↦ P k || !(L.getD k 0).testBit v) = true) (k : ℕ)
    (hk : (L.getD k 0).testBit v = true) : P k = true := by
  by_cases hkL : k < L.length
  · have h1 := List.all_eq_true.mp h k (List.mem_range.mpr hkL)
    rwa [hk, Bool.not_true, Bool.or_false] at h1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hkL)] at hk
    simp at hk

private theorem lt_length_of_testBit {L : List ℕ} {k v : ℕ}
    (hk : (L.getD k 0).testBit v = true) : k < L.length := by
  by_contra h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h)] at hk
  simp at hk

private theorem finite_of_lt {P : ℕ → Prop} {N : ℕ} (h : ∀ k, P k → k < N) :
    Finite {k | P k} :=
  ((Set.finite_lt_nat N).subset h).to_subtype

/-- **A verified certificate proves the bound.** -/
theorem degreeBound_of_check : ∀ (c : DegreeCert) (s : ℕ) (L : List ℕ) (D : ℕ),
    c.check s L D = true → DegreeBound (fun k : ℕ ↦ {v : ℕ | (L.getD k 0).testBit v = true})
      {v : ℕ | s.testBit v = true} D
  | done, s, L, D, h => by
    rw [check, beq_iff_eq] at h
    subst h
    exact DegreeBound.zero _ _
  | vert _ _ _, _, _, 0, _ => DegreeBound.zero _ _
  | forced _ _ _ _ _, _, _, 0, _ => DegreeBound.zero _ _
  | pair _ _ _ _, _, _, 0, _ => DegreeBound.zero _ _
  | vert v i c, s, L, D + 1, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := degreeBound_of_check c _ _ _ h3
    -- the variables that touch no other point
    have hfin : Finite {k | k < L.length ∧ k ≠ i ∧ small s (L.getD k 0) = true} :=
      finite_of_lt (N := L.length) fun _ hk ↦ hk.1
    refine DegreeBound.drop {k | k < L.length ∧ k ≠ i ∧ small s (L.getD k 0) = true}
      (fun k hk ↦ subsingleton_of_small hk.2.2) ?_
    rw [setOf_testBit_bitDiff, setOf_testBit_two_pow] at ih
    refine DegreeBound.vert (v := v) h1 (ih.mono fun k w _ hw ↦ ?_) fun k l hk hl ↦ ?_
    · split_ifs at hw
      · exact absurd hw (Set.notMem_empty _)
      · exact hw
    · have key (k : ℕ) (hk : v ∈ (if k ∈ {k | k < L.length ∧ k ≠ i ∧ small s (L.getD k 0) = true}
          then ∅ else {v : ℕ | (L.getD k 0).testBit v = true} : Set ℕ)) : k = i := by
        split_ifs at hk with hkT
        · exact absurd hk (Set.notMem_empty _)
        · have h4 := not_testBit_of_all (P := fun k ↦ k == i || small s (L.getD k 0)) h2 k hk
          rw [Bool.or_eq_true, beq_iff_eq] at h4
          rcases h4 with h4 | h4
          · exact h4
          · by_contra hki
            exact hkT ⟨lt_length_of_testBit hk, hki, h4⟩
      rw [key k hk, key l hl]
  | forced v i j c₁ c₂, s, L, D + 1, h => by
    simp only [check, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have ih1 := degreeBound_of_check c₁ _ _ _ h4
    have ih2 := degreeBound_of_check c₂ _ _ _ h5
    have hfin : Finite {k | k < L.length ∧ k ≠ i ∧ k ≠ j ∧ small s (L.getD k 0) = true} :=
      finite_of_lt (N := L.length) fun _ hk ↦ hk.1
    refine DegreeBound.drop {k | k < L.length ∧ k ≠ i ∧ k ≠ j ∧ small s (L.getD k 0) = true}
      (fun k hk ↦ subsingleton_of_small hk.2.2.2) ?_
    rw [setOf_testBit_bitDiff, setOf_testBit_two_pow] at ih2
    rw [setOf_testBit_bitDiff, setOf_testBit_and] at ih1
    have hmono (k w : ℕ) (hw : w ∈ (if k ∈ {k | k < L.length ∧ k ≠ i ∧ k ≠ j ∧
        small s (L.getD k 0) = true} then ∅
          else {v : ℕ | (L.getD k 0).testBit v = true} : Set ℕ)) :
        w ∈ {v : ℕ | (L.getD k 0).testBit v = true} := by
      split_ifs at hw
      · exact absurd hw (Set.notMem_empty _)
      · exact hw
    refine DegreeBound.forced (v := v) h1 h2 (ih2.mono fun k w _ hw ↦ hmono k w hw) ?_
      fun k hk ↦ ?_
    · have h6 := ih1.mono (E := fun k ↦ if k ∈ {k | k < L.length ∧ k ≠ i ∧ k ≠ j ∧
        small s (L.getD k 0) = true} then ∅
          else {v : ℕ | (L.getD k 0).testBit v = true}) fun k w _ hw ↦ hmono k w hw
      simpa using h6
    · split_ifs at hk with hkT
      · exact absurd hk (Set.notMem_empty _)
      · have h6 := not_testBit_of_all
          (P := fun k ↦ k == i || k == j || small s (L.getD k 0)) h3 k hk
        rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h6
        rcases h6 with h6 | h6
        · exact h6
        · by_contra hki
          rw [not_or] at hki
          exact hkT ⟨lt_length_of_testBit hk, hki.1, hki.2, h6⟩
  | pair i j c₁ c₂, s, L, D + 1, h => by
    simp only [check, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have ih1 := degreeBound_of_check c₁ _ _ _ h3
    have ih2 := degreeBound_of_check c₂ _ _ _ h4
    refine DegreeBound.pair h1 ?_ ih2 (fun w _ hw ↦ ?_) fun k hk w _ hw ↦ ?_
    · rwa [setOf_testBit_bitDiff, setOf_testBit_and] at ih1
    · change (List.getD _ i 0).testBit w = true
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h1.symm, List.getElem?_set_self h2,
        Option.getD_some, Nat.testBit_or, show (L.getD j 0).testBit w = true from hw, Bool.or_true]
    · change (List.getD _ k 0).testBit w = true
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hk.symm]
      by_cases hki : k = i
      · subst hki
        rw [List.getElem?_set_self h2, Option.getD_some, Nat.testBit_or,
          show (L.getD k 0).testBit w = true from hw, Bool.true_or]
      · rw [List.getElem?_set_ne (Ne.symm hki), ← List.getD_eq_getElem?_getD]
        exact hw

end DegreeCert

end ManyBody

end
