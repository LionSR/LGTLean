/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConstraintCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Runs of a history and the constraints on their values

Variables `e ∈ E` have values in a set `X` with `q` elements at the times `0, 1, 2, …`. The value of
`e` may change from `t` to `t + 1` only if `(e, t)` is in a finite set `c` of *cuts*. A *run* is a
maximal interval of times without a cut of `e`; it is given by `e` and its first time. A history
with the cuts `c` is a function on the runs (`LGT.RunConstraints.hist`).

Let `p ∈ P` be constraints on the values of the variables in `bd p` at one time, each of which
allows at most `κ` values of any of its variables for given values of the others. A constraint that
is satisfied at some time is a condition on the values of the runs at this time. A second kind of condition is that a variable has
the same value in a run as at the beginning of the slab of `r` steps in which the run begins. Call a
run *bound* if it is in a condition that is satisfied (`LGT.RunConstraints.bound`).

* `LGT.RunConstraints.mem_bound_of_flat`, `LGT.RunConstraints.mem_bound_of_return`: the runs in
  satisfied conditions are bound.
* `LGT.RunConstraints.sum_bound_le`: **if `ξ e > 0` are numbers with `κ/q ≤ ∏_{e ∈ bd p} ξ e` for
  every `p`, `κ/q ≤ (ξ e)²` and `ξ e ≤ 1`, then for every `F ≥ 0`**

  `Σ_u F (bound u) ≤ q ^ #runs · Σ_S F S · ∏_{(e, s) ∈ S} (2 ^ (m + 1) ξ e)`,

  over all sets `S` of runs, where `m` bounds the number of the constraints at a variable.

So a set of bound runs costs the product of the `ξ`, whatever the conditions are that bind them. The
factor `2 ^ (m + 1)` is for the choice of the conditions that begin with a run. The proof is the
counting lemma `LGT.ConstraintCount.card_sat_le` for each family of conditions.
-/

open Finset Function

noncomputable section

namespace LGT.RunConstraints

variable {E X P : Type*}

/-! ### Runs -/

open scoped Classical in
/-- The first time of the run of `e` that contains the time `t`. -/
def first (c : Finset (E × ℕ)) (e : E) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if (e, t) ∈ c then t + 1 else first c e t

variable {c : Finset (E × ℕ)} {e f : E} {s t : ℕ}

theorem first_succ_of_mem (h : (e, t) ∈ c) : first c e (t + 1) = t + 1 := ite_eq_left h

theorem first_succ_of_notMem (h : (e, t) ∉ c) : first c e (t + 1) = first c e t := ite_eq_right h

theorem first_le (c : Finset (E × ℕ)) (e : E) (t : ℕ) : first c e t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    by_cases h : (e, t) ∈ c
    · rw [first_succ_of_mem h]
    · rw [first_succ_of_notMem h]
      exact ih.trans t.le_succ

/-- The run does not change between its first time and `t`. -/
theorem first_eq_of_le (h1 : first c e t ≤ s) (h2 : s ≤ t) : first c e s = first c e t := by
  induction t with
  | zero => rw [Nat.le_zero.1 h2]
  | succ t ih =>
    rcases h2.eq_or_lt with rfl | h2
    · rfl
    by_cases h : (e, t) ∈ c
    · rw [first_succ_of_mem h] at h1
      omega
    · rw [first_succ_of_notMem h] at h1 ⊢
      exact ih h1 (Nat.lt_succ_iff.1 h2)

theorem first_first (c : Finset (E × ℕ)) (e : E) (t : ℕ) : first c e (first c e t) = first c e t :=
  first_eq_of_le le_rfl (first_le c e t)

variable [Fintype E] [DecidableEq E]

/-- The beginnings of the runs: the time zero, and the times after a cut. -/
def starts (c : Finset (E × ℕ)) : Finset (E × ℕ) :=
  univ.map ⟨fun e ↦ (e, 0), fun _ _ h ↦ (Prod.ext_iff.1 h).1⟩ ∪
    c.map ⟨fun y ↦ (y.1, y.2 + 1), fun y y' h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext h1 (Nat.succ_injective h2)⟩

theorem mem_starts {x : E × ℕ} : x ∈ starts c ↔ x.2 = 0 ∨ ∃ t, x.2 = t + 1 ∧ (x.1, t) ∈ c := by
  simp only [starts, mem_union, mem_map, mem_univ, true_and]
  refine or_congr ⟨?_, fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩
    rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, rfl, hy⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨_, h2, Prod.ext rfl h1.symm⟩

theorem card_starts (c : Finset (E × ℕ)) : #(starts c) = Fintype.card E + #c := by
  rw [starts, card_union_of_disjoint, card_map, card_map, card_univ]
  refine disjoint_left.2 fun x h1 h2 ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_map.1 h1
  obtain ⟨y, -, h3⟩ := mem_map.1 h2
  exact absurd (Prod.ext_iff.1 h3).2 (Nat.succ_ne_zero _)

theorem first_mem (c : Finset (E × ℕ)) (e : E) (t : ℕ) : (e, first c e t) ∈ starts c := by
  induction t with
  | zero => exact mem_starts.2 (.inl rfl)
  | succ t ih =>
    by_cases h : (e, t) ∈ c
    · rw [first_succ_of_mem h]
      exact mem_starts.2 (.inr ⟨t, rfl, h⟩)
    · rwa [first_succ_of_notMem h]

theorem first_eq_self {x : E × ℕ} (h : x ∈ starts c) : first c x.1 x.2 = x.2 := by
  obtain ⟨e, s⟩ := x
  rcases mem_starts.1 h with h | ⟨t, h, h1⟩
  · dsimp only at h ⊢
    rw [h]
    rfl
  · dsimp only at h ⊢
    rw [h, first_succ_of_mem h1]

/-- The runs of the histories with the cuts `c`. -/
abbrev Run (c : Finset (E × ℕ)) : Type _ := {x : E × ℕ // x ∈ starts c}

/-- The run of `e` at the time `t`. -/
def run (c : Finset (E × ℕ)) (e : E) (t : ℕ) : Run c := ⟨(e, first c e t), first_mem c e t⟩

theorem run_eq_iff : run c e s = run c f t ↔ e = f ∧ first c e s = first c f t := by
  rw [Subtype.ext_iff, Prod.ext_iff]
  rfl

theorem run_self (x : Run c) : run c x.val.1 x.val.2 = x :=
  Subtype.ext (Prod.ext rfl (first_eq_self x.property))

theorem run_succ_of_notMem (h : (e, t) ∉ c) : run c e (t + 1) = run c e t :=
  run_eq_iff.2 ⟨rfl, first_succ_of_notMem h⟩

/-- **The history** with given values of the runs. -/
def hist (u : Run c → X) (t : ℕ) (e : E) : X := u (run c e t)

/-- Every history with the cuts `c` is given by the values of its runs. -/
theorem hist_eq {g : ℕ → E → X} (h : ∀ e t, (e, t) ∉ c → g (t + 1) e = g t e) :
    hist (fun x : Run c ↦ g x.val.2 x.val.1) = g := by
  funext t e
  change g (first c e t) e = g t e
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h1 : (e, t) ∈ c
    · rw [first_succ_of_mem h1]
    · rw [first_succ_of_notMem h1, ih, h e t h1]

/-! ### Conditions on the values of the runs -/

variable (bd : P → Finset E) (flat : P → (E → X) → Prop) (r : ℕ)

/-- The conditions: a constraint at the first time of a run, and the return of a variable to its
value at the beginning of the slab. -/
abbrev Cond (P : Type*) (c : Finset (E × ℕ)) : Type _ := (Run c × P) ⊕ Run c

/-- The beginning of the slab in which a run begins. -/
def slabOf (r s : ℕ) : ℕ := r * ((s - 1) / r)

theorem slabOf_lt (hs : s ≠ 0) : slabOf r s < s :=
  (Nat.mul_div_le _ _).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero hs) one_pos)

/-- The runs in a condition. -/
def condRuns : Cond P c → Finset (Run c)
  | .inl (x, p) => (bd p).image fun e ↦ run c e x.val.2
  | .inr x => if x.val.2 = 0 then ∅ else {run c x.val.1 (slabOf r x.val.2), x}

/-- A condition is satisfied. -/
def Holds : Cond P c → (Run c → X) → Prop
  | .inl (x, p), u => flat p (hist u x.val.2)
  | .inr x, u => x.val.2 = 0 ∨ u (run c x.val.1 (slabOf r x.val.2)) = u x

variable {bd flat r}

open scoped Classical in
theorem determines [Fintype X] (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hcard : ∀ p, ∀ e ∈ bd p, ∀ g, #(univ.filter fun x ↦ flat p (update g e x)) ≤ κ) :
    ConstraintCount.Determines (condRuns (c := c) bd r) (Holds flat r) κ where
  congr k u u' h hk := by
    rcases k with ⟨x, p⟩ | x
    · exact hflat p _ _ (fun e he ↦ h _ (mem_image_of_mem _ he)) hk
    · rcases hk with hk | hk
      · exact .inl hk
      · by_cases h0 : x.val.2 = 0
        · exact .inl h0
        · simp only [condRuns, h0, ite_false, mem_insert, mem_singleton, forall_eq_or_imp,
            forall_eq] at h
          exact .inr (h.1 ▸ h.2 ▸ hk)
  card_le k z hz u := by
    rcases k with ⟨x, p⟩ | x
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      have h1 : ∀ y, hist (update u (run c e x.val.2) y) x.val.2 = update (hist u x.val.2) e y :=
        fun y ↦ funext fun f ↦ by
          by_cases hf : f = e
          · subst hf
            simp [hist]
          · have h2 : run c f x.val.2 ≠ run c e x.val.2 := fun h ↦ hf (run_eq_iff.1 h).1
            simp [hist, hf, h2]
      simp only [Holds, h1]
      exact hcard p e he _
    · refine le_trans (card_le_one.2 fun y hy y' hy' ↦ ?_) hκ
      have hy := (mem_filter.1 hy).2
      have hy' := (mem_filter.1 hy').2
      by_cases h0 : x.val.2 = 0
      · simp [condRuns, h0] at hz
      have h2 : run c x.val.1 (slabOf r x.val.2) ≠ x := fun h ↦ by
        have h3 := (first_le c x.val.1 (slabOf r x.val.2)).trans_lt (slabOf_lt r h0)
        exact h3.ne (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).2
      simp only [condRuns, h0, ite_false, mem_insert, mem_singleton] at hz
      simp only [Holds, h0, false_or] at hy hy'
      rcases hz with rfl | rfl
      · rw [update_self, update_of_ne h2.symm] at hy hy'
        rw [hy, hy']
      · rw [update_self, update_of_ne h2] at hy hy'
        rw [← hy, ← hy']

variable [Fintype P]

open scoped Classical in
/-- The conditions that begin with a run. -/
def conds (bd : P → Finset E) (c : Finset (E × ℕ)) : Finset (Cond P c) :=
  univ.filter fun k ↦ match k with
    | .inl (x, p) => x.val.1 ∈ bd p
    | .inr x => x.val.2 ≠ 0

variable (bd flat r) in
open scoped Classical in
/-- **The bound runs**: those in a condition that is satisfied. -/
def bound (u : Run c → X) : Finset (Run c) :=
  ((conds bd c).filter fun k ↦ Holds flat r k u).biUnion (condRuns bd r)

/-- The runs in a constraint that is satisfied at some time are bound. -/
theorem mem_bound_of_flat (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    (u : Run c → X) {p : P} (h : flat p (hist u t)) (he : e ∈ bd p) :
    run c e t ∈ bound bd flat r u := by
  classical
  obtain ⟨f, hf, hmax⟩ := exists_max_image (bd p) (fun f ↦ first c f t) ⟨e, he⟩
  have h1 : ∀ e ∈ bd p, run c e (first c f t) = run c e t := fun e he ↦
    run_eq_iff.2 ⟨rfl, first_eq_of_le (hmax e he) (first_le c f t)⟩
  refine mem_biUnion.2 ⟨.inl (run c f t, p), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hf⟩, ?_⟩,
    mem_image.2 ⟨e, he, h1 e he⟩⟩
  exact hflat p _ _ (fun e he ↦ congrArg u (h1 e he).symm) h

/-- The run that begins after a cut in a slab is bound if its value is that at the beginning of the
slab. -/
theorem mem_bound_of_return (u : Run c → X) (hk : (e, t) ∈ c)
    (h : hist u (t + 1) e = hist u (r * (t / r)) e) : run c e (t + 1) ∈ bound bd flat r u := by
  classical
  have h1 : (run c e (t + 1)).val.2 = t + 1 := first_succ_of_mem hk
  have h2 : slabOf r (run c e (t + 1)).val.2 = r * (t / r) := by rw [h1]; rfl
  have h3 : (run c e (t + 1)).val.1 = e := rfl
  refine mem_biUnion.2 ⟨.inr (run c e (t + 1)), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
    .inr ?_⟩, ?_⟩
  · change (run c e (t + 1)).val.2 ≠ 0
    rw [h1]
    exact t.succ_ne_zero
  · rw [h2, h3]
    exact h.symm
  · simp [condRuns, h1]

/-! ### The sum over the values -/

theorem card_conds_le {m : ℕ} (hm : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m)
    (S : Finset (Run c)) :
    #((conds bd c).filter fun k ↦ condRuns bd r k ⊆ S) ≤ (m + 1) * #S := by
  classical
  have h1 : (conds bd c).filter (fun k ↦ condRuns bd r k ⊆ S) ⊆
      (S.sigma fun x ↦ univ.filter fun p ↦ x.val.1 ∈ bd p).image (fun y ↦ .inl (y.1, y.2)) ∪
        S.image .inr := fun k hk ↦ by
    obtain ⟨h2, h3⟩ := mem_filter.1 hk
    have h4 := (mem_filter.1 h2).2
    rcases k with ⟨x, p⟩ | x
    · have h5 : x ∈ S := h3 (mem_image.2 ⟨x.val.1, h4, run_self x⟩)
      exact mem_union_left _ (mem_image.2 ⟨⟨x, p⟩, mem_sigma.2
        ⟨h5, mem_filter.2 ⟨mem_univ _, h4⟩⟩, rfl⟩)
    · have h4 : x.val.2 ≠ 0 := h4
      have h5 : x ∈ S := h3 (by simp [condRuns, h4])
      exact mem_union_right _ (mem_image_of_mem _ h5)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [add_mul, one_mul]
  refine add_le_add (card_image_le.trans ?_) card_image_le
  rw [card_sigma, mul_comm]
  exact (sum_le_sum fun x _ ↦ hm x.val.1).trans_eq (by rw [sum_const, smul_eq_mul])

variable [Fintype X] [DecidableEq X] [Nonempty X]

open scoped Classical in
/-- **The sum over the values of the runs**, by the set of the bound ones. -/
theorem sum_bound_le (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g')
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hval : ∀ p, ∀ e ∈ bd p, ∀ g, #(univ.filter fun x ↦ flat p (update g e x)) ≤ κ)
    {m : ℕ} (hm : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m) {ξ : E → ℝ} (h0 : ∀ e, 0 ≤ ξ e)
    (h1 : ∀ e, ξ e ≤ 1) (hξ : ∀ p, κ / (Fintype.card X : ℝ) ≤ ∏ e ∈ bd p, ξ e)
    (hξ2 : ∀ e, κ / (Fintype.card X : ℝ) ≤ ξ e ^ 2) {F : Finset (Run c) → ℝ} (hF : ∀ S, 0 ≤ F S) :
    ∑ u : Run c → X, F (bound bd flat r u) ≤
      (Fintype.card X : ℝ) ^ (Fintype.card E + #c) *
        ∑ S, F S * ∏ x ∈ S, (2 ^ (m + 1) * ξ x.val.1) := by
  classical
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hcard : Fintype.card (Run c) = Fintype.card E + #c := by
    rw [Fintype.card_coe, card_starts]
  -- each condition alone pays for its runs
  have hpay : ∀ k ∈ conds bd c, κ / q ≤ ∏ x ∈ condRuns bd r k, ξ x.val.1 := fun k hk ↦ by
    have hk := (mem_filter.1 hk).2
    rcases k with ⟨x, p⟩ | x
    · rw [condRuns, prod_image fun e _ f _ h ↦ (run_eq_iff.1 h).1]
      exact hξ p
    · have h3 : x.val.2 ≠ 0 := hk
      rw [condRuns, if_neg h3]
      refine (hξ2 x.val.1).trans ?_
      by_cases h4 : run c x.val.1 (slabOf r x.val.2) = x
      · rw [h4, pair_eq_singleton, prod_singleton, sq]
        exact mul_le_of_le_one_left (h0 _) (h1 _)
      · rw [prod_pair h4, sq]
        rfl
  set sat : (Run c → X) → Finset (Cond P c) := fun u ↦
    (conds bd c).filter fun k ↦ Holds flat r k u with hsat
  have hsub : ∀ u, sat u ∈ (conds bd c).powerset := fun u ↦ mem_powerset.2 (filter_subset _ _)
  have h2 : ∀ 𝒞 ∈ (conds bd c).powerset, ∑ u with sat u = 𝒞, F (bound bd flat r u) ≤
      q ^ (Fintype.card E + #c) *
        (F (𝒞.biUnion (condRuns bd r)) * ∏ x ∈ 𝒞.biUnion (condRuns bd r), ξ x.val.1) :=
    fun 𝒞 h𝒞 ↦ by
    have h3 : ∀ u ∈ univ.filter (fun u ↦ sat u = 𝒞), F (bound bd flat r u) =
        F (𝒞.biUnion (condRuns bd r)) := fun u hu ↦ by rw [← (mem_filter.1 hu).2, bound]
    have h4 : #(univ.filter fun u ↦ sat u = 𝒞) ≤
        #(ConstraintCount.solutions (Holds (c := c) flat r) 𝒞) := card_le_card fun u hu ↦
      ConstraintCount.mem_solutions.2 fun k hk ↦ by
        rw [← (mem_filter.1 hu).2] at hk
        exact (mem_filter.1 hk).2
    have h5 := ConstraintCount.card_sat_le (determines (c := c) (r := r) hflat hκ hval)
      (ξ := fun x ↦ ξ x.val.1) (fun x ↦ h0 _) (fun x ↦ h1 _) 𝒞 fun k hk ↦
        hpay k (mem_powerset.1 h𝒞 hk)
    rw [hcard] at h5
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.2 h4).trans h5) (hF _)
      _ = _ := by ring
  rw [← sum_fiberwise_of_maps_to (fun u _ ↦ hsub u)]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← sum_fiberwise_of_maps_to (g := fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r)) (fun 𝒞 _ ↦ mem_univ _)]
  refine sum_le_sum fun S _ ↦ ?_
  have h6 : ∀ 𝒞 ∈ (conds bd c).powerset.filter (fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r) = S),
      F (𝒞.biUnion (condRuns bd r)) * ∏ x ∈ 𝒞.biUnion (condRuns bd r), ξ x.val.1 =
        F S * ∏ x ∈ S, ξ x.val.1 := fun 𝒞 h ↦ by rw [(mem_filter.1 h).2]
  have h7 : #((conds bd c).powerset.filter fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r) = S) ≤
      2 ^ ((m + 1) * #S) := by
    have h8 : (conds bd c).powerset.filter (fun 𝒞 ↦ 𝒞.biUnion (condRuns bd r) = S) ⊆
        ((conds bd c).filter fun k ↦ condRuns bd r k ⊆ S).powerset := fun 𝒞 h ↦ by
      obtain ⟨h9, h10⟩ := mem_filter.1 h
      exact mem_powerset.2 fun k hk ↦ mem_filter.2 ⟨mem_powerset.1 h9 hk,
        h10 ▸ subset_biUnion_of_mem (condRuns bd r) hk⟩
    refine (card_le_card h8).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right two_pos (card_conds_le hm S)
  have hP : 0 ≤ ∏ x ∈ S, ξ x.val.1 := prod_nonneg fun x _ ↦ h0 _
  rw [sum_congr rfl h6, sum_const, nsmul_eq_mul, prod_mul_distrib, prod_const, ← pow_mul]
  calc _ ≤ (2 : ℝ) ^ ((m + 1) * #S) * (F S * ∏ x ∈ S, ξ x.val.1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h7) (mul_nonneg (hF S) hP)
    _ = _ := by ring

end LGT.RunConstraints

end
