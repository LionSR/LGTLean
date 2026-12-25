/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColumnChain
import LGTLean.Net.DegreePart

/-!
# The number of spins up in a ring of columns with two spins each

Let `2N` spins be arranged in two rows and `N ≥ 4` columns in a ring. Let a wave function have, for
every column `x` and every row `b`, no component of maximal total spin on a set of spins contained
in the column `x` and the two spins `(x - 1, b)`, `(x + 1, b)`. Then every configuration on which it
does not vanish has at least `N - 1` spins up (`ManyBody.ColumnChain.le_card_of_cellSum_eq_zero`).

The part with `d` spins up defines a multilinear form of the states of the columns
(`ManyBody.ColumnChain.columnForm`), to which `ManyBody.ColumnChain.sub_one_le_weight` applies.

## Main results

* `ManyBody.ColumnChain.le_card_of_cellSum_eq_zero`.
-/

open Finset

noncomputable section

namespace ManyBody

namespace ColumnChain

variable {A : Type*} [DecidableEq A] [Fintype A] {N : ℕ} [NeZero N] (e : ZMod N × Bool ≃ A)

/-- The states of the spins of the column `x` in a configuration. -/
def columnState (σ : Finset A) (x : ZMod N) : Bool × Bool :=
  (decide (e (x, false) ∈ σ), decide (e (x, true) ∈ σ))

/-- **The part of a wave function with `d` spins up as a multilinear form of the states of the
columns.** -/
def columnForm (ψ : Finset A → ℂ) (d : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ZMod N ↦ Column) ℂ :=
  ∑ σ ∈ univ.powersetCard d, ψ σ • (MultilinearMap.mkPiAlgebra ℂ (ZMod N) ℂ).compLinearMap
    fun x ↦ LinearMap.proj (columnState e σ x)

omit [Fintype A] [NeZero N] in
theorem columnState_injective : Function.Injective (columnState e) := fun σ τ h ↦ by
  ext a
  obtain ⟨⟨x, b⟩, rfl⟩ := e.surjective a
  have h1 := congrFun h x
  simp only [columnState, Prod.mk.injEq, decide_eq_decide] at h1
  cases b
  · exact h1.1
  · exact h1.2

theorem columnForm_apply (ψ : Finset A → ℂ) (d : ℕ) (K : ZMod N → Column) :
    columnForm e ψ d K = ∑ σ ∈ univ.powersetCard d, ψ σ * ∏ x, K x (columnState e σ x) := by
  simp [columnForm]

omit [Fintype A] in
/-- The number of spins up, counted by columns. -/
theorem card_eq_sum_columns [Finite A] (σ : Finset A) :
    #σ = ∑ x, ((if e (x, false) ∈ σ then 1 else 0) + if e (x, true) ∈ σ then 1 else 0) := by
  have := Fintype.ofFinite A
  have h : #σ = ∑ a, if a ∈ σ then 1 else 0 := by simp
  rw [h, ← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

/-- On the coherent states of the columns the form is the value of the polynomial. -/
theorem columnForm_coh (ψ : Finset A → ℂ) (d : ℕ) (v : A → ℂ) :
    columnForm e ψ d (fun x ↦ coh (v (e (x, false))) (v (e (x, true)))) =
      ∑ σ ∈ univ.powersetCard d, ψ σ * ∏ a ∈ σ, v a := by
  rw [columnForm_apply]
  refine sum_congr rfl fun σ _ ↦ congrArg _ ?_
  have h : ∏ a ∈ σ, v a = ∏ a, if a ∈ σ then v a else 1 := by simp
  rw [h, ← e.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun x _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  simp [coh, columnState]

/-- The products `(1, u) ⊗ (1, v)` span the states of a column. -/
theorem mem_span_coh (w : Column) :
    w ∈ Submodule.span ℂ (Set.range fun p : ℂ × ℂ ↦ coh p.1 p.2) := by
  have h (u v : ℂ) : coh u v ∈ Submodule.span ℂ (Set.range fun p : ℂ × ℂ ↦ coh p.1 p.2) :=
    Submodule.subset_span ⟨(u, v), rfl⟩
  have h1 : w = (w (false, false) - w (true, false) - w (false, true) + w (true, true)) • coh 0 0 +
      (w (true, false) - w (true, true)) • coh 1 0 +
        (w (false, true) - w (true, true)) • coh 0 1 + w (true, true) • coh 1 1 := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> simp [coh]
    ring
  rw [h1]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h _ _)) (Submodule.smul_mem _ _ (h _ _)))
    (Submodule.smul_mem _ _ (h _ _))) (Submodule.smul_mem _ _ (h _ _))

/-- If the polynomial vanishes for equal variables on the cells, the form satisfies the condition of
the lower bound. -/
private theorem columnForm_eq_zero {ψ : Finset A → ℂ} (d : ℕ) {x : ZMod N} {b : Bool} {c : Finset A}
    (hc : ∀ a ∈ c, a = e (x, false) ∨ a = e (x, true) ∨ a = e (x - 1, b) ∨ a = e (x + 1, b))
    (h : ∀ k ρ, Disjoint c ρ → cellSum c ρ k ψ = 0) {K : ZMod N → Column} {t : ℂ} {u v : Bool → ℂ}
    (hu : u b = t) (hv : v b = t) (h0 : K x = coh t t)
    (h1 : K (x - 1) = coh (u false) (u true)) (h2 : K (x + 1) = coh (v false) (v true)) :
    columnForm e ψ d K = 0 := by
  classical
  by_contra hne
  obtain ⟨K', a1, a2, a3⟩ := exists_of_span (columnForm e ψ d)
    (univ.filter fun y ↦ y ≠ x ∧ y ≠ x - 1 ∧ y ≠ x + 1) (fun y _ ↦ mem_span_coh (K y)) hne
  -- the value of the variables of every column
  have a4 (y : ZMod N) : ∃ p : Bool → ℂ, coh (p false) (p true) = K' y ∧
      (y = x → ∀ i, p i = t) ∧ (y = x - 1 ∨ y = x + 1 → p b = t) := by
    by_cases hy : y ≠ x ∧ y ≠ x - 1 ∧ y ≠ x + 1
    · obtain ⟨p, hp⟩ := a1 y (by simpa using hy)
      exact ⟨fun i ↦ if i then p.2 else p.1, by simpa using hp, fun h ↦ absurd h hy.1,
        fun h ↦ (h.elim hy.2.1 hy.2.2).elim⟩
    · have hK := a2 y (by simpa using hy)
      by_cases hx : y = x
      · exact ⟨fun _ ↦ t, by rw [hK, hx, h0], fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      by_cases hx1 : y = x - 1
      · exact ⟨u, by rw [hK, hx1, h1], fun h ↦ absurd h hx, fun _ ↦ hu⟩
      · have hx2 : y = x + 1 := by tauto
        exact ⟨v, by rw [hK, hx2, h2], fun h ↦ absurd h hx, fun _ ↦ hv⟩
  choose p hp hp0 hp1 using a4
  have a5 : K' = fun y ↦ coh ((fun a ↦ p (e.symm a).1 (e.symm a).2) (e (y, false)))
      ((fun a ↦ p (e.symm a).1 (e.symm a).2) (e (y, true))) := by
    funext y
    simp [hp]
  refine a3 ?_
  rw [a5]
  refine (columnForm_coh e ψ d fun a ↦ p (e.symm a).1 (e.symm a).2).trans ?_
  refine sum_powersetCard_eq_zero h d (t := t) fun a ha ↦ ?_
  rcases hc a ha with rfl | rfl | rfl | rfl
  · simp [hp0 x rfl]
  · simp [hp0 x rfl]
  · simp [hp1 (x - 1) (.inl rfl)]
  · simp [hp1 (x + 1) (.inr rfl)]

omit [Fintype A] in
/-- **The number of spins up in a ring of `N ≥ 4` columns.** Let a wave function have, for every
column `x` and every row `b`, no component of maximal total spin on a set of spins contained in the
column `x` and the spins of the row `b` in the two neighbouring columns. Then every configuration on
which it does not vanish has at least `N - 1` spins up. -/
theorem le_card_of_cellSum_eq_zero [Finite A] (hN : 4 ≤ N) {ψ : Finset A → ℂ}
    (h : ∀ (x : ZMod N) (b : Bool), ∃ c : Finset A,
      (∀ a ∈ c, a = e (x, false) ∨ a = e (x, true) ∨ a = e (x - 1, b) ∨ a = e (x + 1, b)) ∧
        ∀ k ρ, Disjoint c ρ → cellSum c ρ k ψ = 0) {σ : Finset A} (hσ : ψ σ ≠ 0) :
    N ≤ #σ + 1 := by
  have := Fintype.ofFinite A
  classical
  have hL : Condition (columnForm e ψ #σ) := by
    constructor
    · intro K x t w w' h0 h1 h2
      obtain ⟨c, hc, hs⟩ := h x false
      exact columnForm_eq_zero e _ hc hs (u := fun i ↦ if i then w else t)
        (v := fun i ↦ if i then w' else t) rfl rfl h0 (by simpa using h1) (by simpa using h2)
    · intro K x t w w' h0 h1 h2
      obtain ⟨c, hc, hs⟩ := h x true
      exact columnForm_eq_zero e _ hc hs (u := fun i ↦ if i then t else w)
        (v := fun i ↦ if i then t else w') rfl rfl h0 (by simpa using h1) (by simpa using h2)
  refine Nat.le_add_of_sub_le (sub_one_le_weight hN hL (d := #σ) (fun F c hc ↦ ?_)
    (K := fun x p ↦ if p = columnState e σ x then 1 else 0) ?_)
  · rw [← sum_ring]
    rw [columnForm_apply] at hc
    obtain ⟨τ, hτ, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
    rw [← (mem_powersetCard.mp hτ).2, card_eq_sum_columns e]
    refine sum_congr rfl fun x _ ↦ ?_
    have h1 := prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) x (mem_univ x)
    rw [conf] at h1
    rw [weight]
    simp only [columnState] at h1
    by_cases hx : x ∈ F
    · by_cases i1 : e (x, false) ∈ τ <;> by_cases i2 : e (x, true) ∈ τ <;>
        simp_all [sing]
    · generalize c x = m at h1 ⊢
      by_cases i1 : e (x, false) ∈ τ <;> by_cases i2 : e (x, true) ∈ τ <;> fin_cases m <;>
        simp_all [tri]
  · rw [columnForm_apply, sum_eq_single σ (fun τ _ hne ↦ ?_) (by simp)]
    · simpa using hσ
    · obtain ⟨x, hx⟩ : ∃ x, columnState e τ x ≠ columnState e σ x := by
        by_contra hc
        push Not at hc
        exact hne (columnState_injective e (funext hc))
      rw [prod_eq_zero (mem_univ x) (by simp [hx]), mul_zero]

end ColumnChain

end ManyBody

end
