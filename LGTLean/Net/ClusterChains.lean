/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LGTLean.Net.DisjointClusters

/-!
# Chains of clusters of two kinds

Let `O₁`, `O₂` be independent random sets of open elements of two kinds, with multiplicative weights
as in `LGTLean/Net/DisjointClusters.lean`, and let `ι` be a finite set of blocks. A cluster `K` of
the first kind joins the block `x` with the block `y` if it meets the vertices `b x` and `y ∈ T K`.
A cluster `K` of the second kind joins `y` with `z` if it contains an element `ℓ` of a set `L` of
marked elements and `y, z ∈ H K`; `H K` can be larger than the set of the blocks that meet `K`, for
example a box around it.

* `LGT.Clusters.IsChain` — alternating chains `x → y → z → …` of clusters of the two kinds.
* `LGT.Clusters.exists_successive` — the clusters of a shortest chain are distinct, and they give
  two lists of successive events.
* `LGT.Clusters.sum_exists_isChain_le` — **let `g₁ x y` and `g₂ y ℓ z` bound the probabilities of
  the single steps, and let `f ≥ 0` be a function of the blocks with**

  `∑_y ∑_ℓ ∑_z g₁ x y g₂ y ℓ z f z ≤ f x / 2` **for all `x`.**

  **Then the probability of a chain from `x` to a block with `f ≥ 1` is at most `2 f x`.** With
  `f z = e^{-θ (R - d(x₀, z))}` this is an exponential bound for a chain of the length `R`.
  The clusters of the first kind that are connected with a set `r`, for example with a boundary, do
  not count in the chain, and the bounds `g₁` are needed only for the elements apart from `r`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.Clusters

variable {ι V₁ E₁ V₂ E₂ : Type*} [DecidableEq E₁] [DecidableEq E₂]

section

variable (S₁ : E₁ → Finset V₁) (S₂ : E₂ → Finset V₂) (b : ι → Finset V₁) (T : Finset E₁ → Set ι)
  (L : Set E₂) (H : Finset E₂ → Set ι)

/-- A step of the first kind: a set of vertices and an event for a cluster. -/
def stepOne (x y : ι) : Finset V₁ × (Finset E₁ → Prop) := (b x, fun K ↦ y ∈ T K)

/-- A step of the second kind. -/
def stepTwo (y : ι) (ℓ : E₂) (z : ι) : Finset V₂ × (Finset E₂ → Prop) :=
  (S₂ ℓ, fun K ↦ ℓ ∈ K ∧ ℓ ∈ L ∧ y ∈ H K ∧ z ∈ H K)

/-- **Alternating chains of clusters.** An entry `(y, ℓ, z)` of the list is a step `x → y` by a
cluster of the first kind and a step `y → z` by the cluster of `ℓ` of the second kind. -/
def IsChain (O₁ : Finset E₁) (O₂ : Finset E₂) : ι → List (ι × E₂ × ι) → Prop
  | _, [] => True
  | x, (y, ℓ, z) :: l => Meets S₁ (stepOne b T x y).1 (stepOne b T x y).2 O₁ ∧
      Meets S₂ (stepTwo S₂ L H y ℓ z).1 (stepTwo S₂ L H y ℓ z).2 O₂ ∧ IsChain O₁ O₂ z l

/-- The last block of a chain. -/
def lastBlock : ι → List (ι × E₂ × ι) → ι
  | x, [] => x
  | _, (_, _, z) :: l => lastBlock z l

/-- The steps of the first kind. -/
def stepsOne : ι → List (ι × E₂ × ι) → List (Finset V₁ × (Finset E₁ → Prop))
  | _, [] => []
  | x, (y, _, z) :: l => stepOne b T x y :: stepsOne z l

/-- The steps of the second kind. -/
def stepsTwo (l : List (ι × E₂ × ι)) : List (Finset V₂ × (Finset E₂ → Prop)) :=
  l.map fun t ↦ stepTwo S₂ L H t.1 t.2.1 t.2.2

end

variable {S₁ : E₁ → Finset V₁} {S₂ : E₂ → Finset V₂} {b : ι → Finset V₁} {T : Finset E₁ → Set ι}
  {L : Set E₂} {H : Finset E₂ → Set ι}

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- A shortcut by a cluster of the first kind. -/
theorem exists_shortcut_one {O₁ : Finset E₁} {O₂ : Finset E₂} {x y₀ z : ι}
    {l : List (ι × E₂ × ι)} (hl : IsChain S₁ S₂ b T L H O₁ O₂ z l)
    (h : ¬∀ i ∈ stepsOne b T z l, Apart S₁ O₁ (stepOne b T x y₀) i) :
    ∃ l', IsChain S₁ S₂ b T L H O₁ O₂ x l' ∧ lastBlock x l' = lastBlock z l ∧
      l'.length ≤ l.length := by
  induction l generalizing z with
  | nil => exact absurd (fun i hi ↦ by simp [stepsOne] at hi) h
  | cons t l ih =>
    obtain ⟨y, ℓ, w⟩ := t
    obtain ⟨h1, h2, h3⟩ := hl
    by_cases h4 : Apart S₁ O₁ (stepOne b T x y₀) (stepOne b T z y)
    · have h5 : ¬∀ i ∈ stepsOne b T w l, Apart S₁ O₁ (stepOne b T x y₀) i := fun h6 ↦
        h fun i hi ↦ by
          rcases List.mem_cons.1 hi with rfl | hi
          exacts [h4, h6 i hi]
      obtain ⟨l', h6, h7, h8⟩ := ih h3 h5
      exact ⟨l', h6, h7, h8.trans (Nat.le_succ _)⟩
    · unfold Apart at h4
      push Not at h4
      obtain ⟨v, _, h6, h7⟩ := h4
      obtain ⟨u, hu, h8⟩ := h7.exists_mem
      refine ⟨(y, ℓ, w) :: l, ⟨⟨u, hu, ?_⟩, h2, h3⟩, rfl, le_rfl⟩
      rw [cluster_congr h8]
      exact h6

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- A shortcut by a cluster of the second kind. -/
theorem exists_shortcut_two {O₁ : Finset E₁} {O₂ : Finset E₂} {x y₀ z₀ z : ι} {ℓ₀ : E₂}
    {l : List (ι × E₂ × ι)} (hl : IsChain S₁ S₂ b T L H O₁ O₂ z l)
    (h1 : Meets S₁ (stepOne b T x y₀).1 (stepOne b T x y₀).2 O₁)
    (h2 : Meets S₂ (stepTwo S₂ L H y₀ ℓ₀ z₀).1 (stepTwo S₂ L H y₀ ℓ₀ z₀).2 O₂)
    (h : ¬∀ i ∈ stepsTwo S₂ L H l, Apart S₂ O₂ (stepTwo S₂ L H y₀ ℓ₀ z₀) i) :
    ∃ l', IsChain S₁ S₂ b T L H O₁ O₂ x l' ∧ lastBlock x l' = lastBlock z l ∧
      l'.length ≤ l.length := by
  induction l generalizing z with
  | nil => exact absurd (fun i hi ↦ by simp [stepsTwo] at hi) h
  | cons t l ih =>
    obtain ⟨y, ℓ, w⟩ := t
    obtain ⟨_, _, h3⟩ := hl
    by_cases h4 : Apart S₂ O₂ (stepTwo S₂ L H y₀ ℓ₀ z₀) (stepTwo S₂ L H y ℓ w)
    · have h5 : ¬∀ i ∈ stepsTwo S₂ L H l, Apart S₂ O₂ (stepTwo S₂ L H y₀ ℓ₀ z₀) i := fun h6 ↦
        h fun i hi ↦ by
          rcases List.mem_cons.1 hi with rfl | hi
          exacts [h4, h6 i hi]
      obtain ⟨l', h6, h7, h8⟩ := ih h3 h5
      exact ⟨l', h6, h7, h8.trans (Nat.le_succ _)⟩
    · unfold Apart at h4
      push Not at h4
      obtain ⟨v, _, h6, h7⟩ := h4
      obtain ⟨u, hu, h8⟩ := h7.exists_mem
      obtain ⟨v₀, hv₀, h9, h10, h11, _⟩ := h2
      have h12 : Reach S₂ O₂ {v₀} v :=
        (Reach.step (.start (mem_singleton_self _)) (mem_cluster.1 h9).1 hv₀ hu).trans h8
      refine ⟨(y₀, ℓ₀, w) :: l, ⟨h1, ⟨v₀, hv₀, h9, h10, h11, ?_⟩, h3⟩, rfl, le_rfl⟩
      rw [cluster_congr h12]
      exact h6.2.2.2

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- The steps of a shortest chain are apart from each other. -/
theorem pairwise_of_minimal {O₁ : Finset E₁} {O₂ : Finset E₂} {x : ι} {l : List (ι × E₂ × ι)}
    (hl : IsChain S₁ S₂ b T L H O₁ O₂ x l)
    (hmin : ∀ l', IsChain S₁ S₂ b T L H O₁ O₂ x l' → lastBlock x l' = lastBlock x l →
      l.length ≤ l'.length) :
    (stepsOne b T x l).Pairwise (Apart S₁ O₁) ∧ (stepsTwo S₂ L H l).Pairwise (Apart S₂ O₂) := by
  induction l generalizing x with
  | nil => exact ⟨List.Pairwise.nil, List.Pairwise.nil⟩
  | cons t l ih =>
    obtain ⟨y, ℓ, z⟩ := t
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h4, h5⟩ := ih h3 fun l' h6 h7 ↦ by
      have := hmin ((y, ℓ, z) :: l') ⟨h1, h2, h6⟩ h7
      simpa using this
    have h0 : ¬∃ l', IsChain S₁ S₂ b T L H O₁ O₂ x l' ∧ lastBlock x l' = lastBlock z l ∧
        l'.length ≤ l.length := by
      rintro ⟨l', h6, h7, h8⟩
      have := hmin l' h6 h7
      rw [List.length_cons] at this
      omega
    refine ⟨List.pairwise_cons.2 ⟨?_, h4⟩, List.pairwise_cons.2 ⟨?_, h5⟩⟩
    · by_contra h6
      exact h0 (exists_shortcut_one h3 h6)
    · by_contra h6
      exact h0 (exists_shortcut_two h3 h1 h2 h6)

omit [DecidableEq E₁] [DecidableEq E₂] in
theorem meets_of_isChain {O₁ : Finset E₁} {O₂ : Finset E₂} {x : ι} {l : List (ι × E₂ × ι)}
    (hl : IsChain S₁ S₂ b T L H O₁ O₂ x l) :
    (∀ i ∈ stepsOne b T x l, Meets S₁ i.1 i.2 O₁) ∧
      ∀ i ∈ stepsTwo S₂ L H l, Meets S₂ i.1 i.2 O₂ := by
  induction l generalizing x with
  | nil => exact ⟨fun i hi ↦ by simp [stepsOne] at hi, fun i hi ↦ by simp [stepsTwo] at hi⟩
  | cons t l ih =>
    obtain ⟨y, ℓ, z⟩ := t
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h4, h5⟩ := ih h3
    constructor
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      exacts [h1, h4 i hi]
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      exacts [h2, h5 i hi]

omit [DecidableEq E₁] in
theorem not_stepsOne_empty (hT : T ∅ = ∅) (x : ι) (l : List (ι × E₂ × ι)) :
    ∀ i ∈ stepsOne b T x l, ¬i.2 ∅ := by
  induction l generalizing x with
  | nil => exact fun i hi ↦ by simp [stepsOne] at hi
  | cons t l ih =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · simp [stepOne, hT]
    · exact ih _ i hi

/-- The event of a step, for the cluster of its set. -/
def event {V E : Type*} (S : E → Finset V) (i : Finset V × (Finset E → Prop)) :
    Finset V × (Finset E → Prop) := (i.1, Meets S i.1 i.2)

/-- **A shortest chain consists of successive events in distinct clusters.** -/
theorem exists_successive (hT : T ∅ = ∅) {O₁ : Finset E₁} {O₂ : Finset E₂} {x : ι}
    {l : List (ι × E₂ × ι)} (hl : IsChain S₁ S₂ b T L H O₁ O₂ x l) :
    ∃ l', lastBlock x l' = lastBlock x l ∧ l'.length ≤ l.length ∧
      Successive S₁ O₁ ((stepsOne b T x l').map (event S₁)) ∧
      Successive S₂ O₂ ((stepsTwo S₂ L H l').map (event S₂)) := by
  classical
  have hex : ∃ n, ∃ l', l'.length = n ∧ IsChain S₁ S₂ b T L H O₁ O₂ x l' ∧
    lastBlock x l' = lastBlock x l := ⟨_, l, rfl, hl, rfl⟩
  obtain ⟨l', h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ l'', IsChain S₁ S₂ b T L H O₁ O₂ x l'' → lastBlock x l'' = lastBlock x l →
      l'.length ≤ l''.length := fun l'' h4 h5 ↦ by
    rw [h1]
    exact Nat.find_min' hex ⟨l'', rfl, h4, h5⟩
  obtain ⟨h4, h5⟩ := pairwise_of_minimal h2 fun l'' h6 h7 ↦ hmin l'' h6 (h7.trans h3)
  obtain ⟨h6, h7⟩ := meets_of_isChain h2
  refine ⟨l', h3, hmin l hl rfl, successive_of_pairwise (not_stepsOne_empty hT x l') h6 h4,
    successive_of_pairwise (fun i hi ↦ ?_) h7 h5⟩
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi
  exact fun h8 ↦ notMem_empty _ h8.1

/-! ### The probability of a chain -/

/-- The product of the bounds for the steps. -/
def chainBound (g₁ : ι → ι → ℝ) (g₂ : ι → E₂ → ι → ℝ) : ι → List (ι × E₂ × ι) → ℝ
  | _, [] => 1
  | x, (y, ℓ, z) :: l => g₁ x y * g₂ y ℓ z * chainBound g₁ g₂ z l

section

variable [Fintype ι] [DecidableEq ι] [Fintype E₂]

variable (ι E₂) in
/-- The lists of the length `n`. -/
def lists : ℕ → Finset (List (ι × E₂ × ι))
  | 0 => {[]}
  | n + 1 => ((univ : Finset (ι × E₂ × ι)) ×ˢ lists n).image fun t ↦ t.1 :: t.2

theorem mem_lists (l : List (ι × E₂ × ι)) : l ∈ lists ι E₂ l.length := by
  induction l with
  | nil => exact mem_singleton_self _
  | cons t l ih => exact mem_image.2 ⟨(t, l), mem_product.2 ⟨mem_univ _, ih⟩, rfl⟩

/-- The sum over all chains with `n` steps. -/
theorem sum_lists_le {g₁ : ι → ι → ℝ} {g₂ : ι → E₂ → ι → ℝ} (h₁ : ∀ x y, 0 ≤ g₁ x y)
    (h₂ : ∀ y ℓ z, 0 ≤ g₂ y ℓ z) {f : ι → ℝ}
    (hf : ∀ x, ∑ t : ι × E₂ × ι, g₁ x t.1 * g₂ t.1 t.2.1 t.2.2 * f t.2.2 ≤ f x / 2)
    (n : ℕ) (x : ι) :
    ∑ l ∈ lists ι E₂ n, chainBound g₁ g₂ x l * f (lastBlock x l) ≤ f x * (1 / 2) ^ n := by
  induction n generalizing x with
  | zero => simp [lists, chainBound, lastBlock]
  | succ n ih =>
    have hinj : Set.InjOn (fun t : (ι × E₂ × ι) × List (ι × E₂ × ι) ↦ t.1 :: t.2)
        ((univ : Finset (ι × E₂ × ι)) ×ˢ lists ι E₂ n : Finset _) := by
      rintro ⟨t, l⟩ _ ⟨t', l'⟩ _ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [lists, sum_image hinj, sum_product]
    calc _ ≤ ∑ t : ι × E₂ × ι, g₁ x t.1 * g₂ t.1 t.2.1 t.2.2 * (f t.2.2 * (1 / 2) ^ n) := by
          refine sum_le_sum fun t _ ↦ ?_
          obtain ⟨y, ℓ, z⟩ := t
          simp only [chainBound, lastBlock, mul_assoc (g₁ x y * g₂ y ℓ z)]
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (ih z) (mul_nonneg (h₁ _ _) (h₂ _ _ _))
      _ = (∑ t : ι × E₂ × ι, g₁ x t.1 * g₂ t.1 t.2.1 t.2.2 * f t.2.2) * (1 / 2) ^ n := by
          rw [sum_mul]
          exact sum_congr rfl fun t _ ↦ by ring
      _ ≤ f x / 2 * (1 / 2) ^ n := mul_le_mul_of_nonneg_right (hf x) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end

/-- The steps of the first kind with their bounds. -/
def boundsOne (S₁ : E₁ → Finset V₁) (b : ι → Finset V₁) (T : Finset E₁ → Set ι) (g₁ : ι → ι → ℝ) :
    ι → List (ι × E₂ × ι) → List ((Finset V₁ × (Finset E₁ → Prop)) × ℝ)
  | _, [] => []
  | x, (y, _, z) :: l => (event S₁ (stepOne b T x y), g₁ x y) :: boundsOne S₁ b T g₁ z l

/-- The steps of the second kind with their bounds. -/
def boundsTwo (S₂ : E₂ → Finset V₂) (L : Set E₂) (H : Finset E₂ → Set ι) (g₂ : ι → E₂ → ι → ℝ)
    (l : List (ι × E₂ × ι)) : List ((Finset V₂ × (Finset E₂ → Prop)) × ℝ) :=
  l.map fun t ↦ (event S₂ (stepTwo S₂ L H t.1 t.2.1 t.2.2), g₂ t.1 t.2.1 t.2.2)

omit [DecidableEq E₁] [DecidableEq E₂] in
theorem bounds_eq (g₁ : ι → ι → ℝ) (g₂ : ι → E₂ → ι → ℝ) (x : ι) (l : List (ι × E₂ × ι)) :
    (boundsOne S₁ b T g₁ x l).map Prod.fst = (stepsOne b T x l).map (event S₁) ∧
    (boundsTwo S₂ L H g₂ l).map Prod.fst = (stepsTwo S₂ L H l).map (event S₂) ∧
    ((boundsOne S₁ b T g₁ x l).map Prod.snd).prod * ((boundsTwo S₂ L H g₂ l).map Prod.snd).prod =
      chainBound g₁ g₂ x l := by
  induction l generalizing x with
  | nil => simp [boundsOne, boundsTwo, stepsOne, stepsTwo, chainBound]
  | cons t l ih =>
    obtain ⟨y, ℓ, z⟩ := t
    obtain ⟨h1, h2, h3⟩ := ih z
    refine ⟨congrArg (_ :: ·) h1, congrArg (_ :: ·) h2, ?_⟩
    simp only [boundsTwo] at h3
    simp only [boundsOne, boundsTwo, chainBound, List.map_cons, List.prod_cons, ← h3]
    ring

omit [DecidableEq E₁] [DecidableEq E₂] in
theorem mem_boundsOne {g₁ : ι → ι → ℝ} {x : ι} {l : List (ι × E₂ × ι)}
    {i : (Finset V₁ × (Finset E₁ → Prop)) × ℝ} (hi : i ∈ boundsOne S₁ b T g₁ x l) :
    ∃ x' y', i = (event S₁ (stepOne b T x' y'), g₁ x' y') := by
  induction l generalizing x with
  | nil => simp [boundsOne] at hi
  | cons t l ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    exacts [⟨_, _, rfl⟩, ih hi]

open scoped Classical in
/-- **The probability of a chain.** See the module docstring. -/
theorem sum_exists_isChain_le [Fintype ι] [DecidableEq ι] [Fintype E₂]
    {w₁ : Finset E₁ → ℝ} {w₂ : Finset E₂ → ℝ}
    (hw₁ : ∀ O, 0 ≤ w₁ O) (hw₂ : ∀ O, 0 ≤ w₂ O)
    (hm₁ : IsMultiplicative S₁ w₁) (hm₂ : IsMultiplicative S₂ w₂) (hT : T ∅ = ∅)
    {D₀ D₁ : Finset E₁} {D₂ : Finset E₂} {r : Finset V₁} (hr : ∀ C ⊆ D₁, away S₁ D₁ C r ⊆ D₀)
    {g₁ : ι → ι → ℝ} {g₂ : ι → E₂ → ι → ℝ} (h₁ : ∀ x y, 0 ≤ g₁ x y) (h₂ : ∀ y ℓ z, 0 ≤ g₂ y ℓ z)
    (hg₁ : ∀ x y, ∀ D ⊆ D₀, ∑ O ∈ D.powerset with
      Meets S₁ (b x) (fun K ↦ y ∈ T K) (cluster S₁ O (b x)), w₁ O ≤ g₁ x y * ∑ O ∈ D.powerset, w₁ O)
    (hg₂ : ∀ y ℓ z, ∀ D ⊆ D₂, ∑ O ∈ D.powerset with
      Meets S₂ (S₂ ℓ) (fun K ↦ ℓ ∈ K ∧ ℓ ∈ L ∧ y ∈ H K ∧ z ∈ H K) (cluster S₂ O (S₂ ℓ)), w₂ O ≤
        g₂ y ℓ z * ∑ O ∈ D.powerset, w₂ O)
    {f : ι → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x, ∑ t : ι × E₂ × ι, g₁ x t.1 * g₂ t.1 t.2.1 t.2.2 * f t.2.2 ≤ f x / 2)
    {Z : Set ι} (hZ : ∀ z ∈ Z, 1 ≤ f z) (x : ι) :
    ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset with
      ∃ l, IsChain S₁ S₂ b T L H (O₁ \ cluster S₁ O₁ r) O₂ x l ∧ lastBlock x l ∈ Z,
        w₁ O₁ * w₂ O₂ ≤
      2 * f x * ((∑ O ∈ D₁.powerset, w₁ O) * ∑ O ∈ D₂.powerset, w₂ O) := by
  set Z₁ := ∑ O ∈ D₁.powerset, w₁ O with hZ₁
  set Z₂ := ∑ O ∈ D₂.powerset, w₂ O with hZ₂
  have hZ₁0 : 0 ≤ Z₁ := sum_nonneg fun O _ ↦ hw₁ O
  have hZ₂0 : 0 ≤ Z₂ := sum_nonneg fun O _ ↦ hw₂ O
  -- the events for a list
  set B₁ : List (ι × E₂ × ι) → Finset E₁ → Prop := fun l O ↦
    Successive S₁ (O \ cluster S₁ O r) ((stepsOne b T x l).map (event S₁)) with hB₁
  set B₂ : List (ι × E₂ × ι) → Finset E₂ → Prop := fun l O ↦
    Successive S₂ O ((stepsTwo S₂ L H l).map (event S₂)) with hB₂
  -- a bound for the lengths
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ O₁ ∈ D₁.powerset, ∀ O₂ ∈ D₂.powerset,
      (∃ l, IsChain S₁ S₂ b T L H (O₁ \ cluster S₁ O₁ r) O₂ x l ∧ lastBlock x l ∈ Z) →
      ∃ n < N, ∃ l ∈ lists ι E₂ n, lastBlock x l ∈ Z ∧ B₁ l O₁ ∧ B₂ l O₂ := by
    have h1 : ∀ q : Finset E₁ × Finset E₂, ∃ n : ℕ,
        (∃ l, IsChain S₁ S₂ b T L H (q.1 \ cluster S₁ q.1 r) q.2 x l ∧ lastBlock x l ∈ Z) →
        ∃ l ∈ lists ι E₂ n, lastBlock x l ∈ Z ∧ B₁ l q.1 ∧ B₂ l q.2 := fun q ↦ by
      by_cases h : ∃ l, IsChain S₁ S₂ b T L H (q.1 \ cluster S₁ q.1 r) q.2 x l ∧ lastBlock x l ∈ Z
      · obtain ⟨l, h2, h3⟩ := h
        obtain ⟨l', h4, _, h5, h6⟩ := exists_successive hT h2
        exact ⟨l'.length, fun _ ↦ ⟨l', mem_lists l', h4 ▸ h3, h5, h6⟩⟩
      · exact ⟨0, fun h2 ↦ absurd h2 h⟩
    choose n hn using h1
    refine ⟨(D₁.powerset ×ˢ D₂.powerset).sup n + 1, fun O₁ hO₁ O₂ hO₂ h ↦
      ⟨n (O₁, O₂), Nat.lt_succ_of_le (le_sup (mem_product.2 ⟨hO₁, hO₂⟩)), hn (O₁, O₂) h⟩⟩
  -- one list
  have hlist : ∀ l, ∑ O₁ ∈ D₁.powerset with B₁ l O₁, w₁ O₁ ≤
      ((boundsOne S₁ b T g₁ x l).map Prod.snd).prod * Z₁ := fun l ↦ by
    have h1 := sum_cluster_and_le (S := S₁) hw₁ hm₁ (D := D₁) (b := r) (fun _ ↦ True)
      (B := fun O ↦ Successive S₁ O ((boundsOne S₁ b T g₁ x l).map Prod.fst)) fun C hC ↦
        sum_successive_le hw₁ hm₁ (D₀ := D₀) (boundsOne S₁ b T g₁ x l)
          (fun i hi ↦ by obtain ⟨x', y', rfl⟩ := mem_boundsOne hi; exact h₁ x' y')
          (fun i hi ↦ by obtain ⟨x', y', rfl⟩ := mem_boundsOne hi; exact hg₁ x' y') (hr C hC)
    simpa only [true_and, filter_true, (bounds_eq (S₂ := S₂) (L := L) (H := H) g₁ g₂ x l).1]
      using h1
  have hlist' : ∀ l, ∑ O₂ ∈ D₂.powerset with B₂ l O₂, w₂ O₂ ≤
      ((boundsTwo S₂ L H g₂ l).map Prod.snd).prod * Z₂ := fun l ↦ by
    have h1 := sum_successive_le (S := S₂) hw₂ hm₂ (D₀ := D₂) (boundsTwo S₂ L H g₂ l)
      (fun i hi ↦ by obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi; exact h₂ _ _ _)
      (fun i hi ↦ by obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi; exact hg₂ _ _ _) subset_rfl
    rwa [(bounds_eq (S₁ := S₁) (b := b) (T := T) g₁ g₂ x l).2.1] at h1
  have hchain0 : ∀ (l : List (ι × E₂ × ι)) (x : ι), 0 ≤ chainBound g₁ g₂ x l := fun l ↦ by
    induction l with
    | nil => exact fun _ ↦ zero_le_one
    | cons t l ih => exact fun x ↦ mul_nonneg (mul_nonneg (h₁ _ _) (h₂ _ _ _)) (ih _)
  have hboth : ∀ l, (∑ O₁ ∈ D₁.powerset with B₁ l O₁, w₁ O₁) *
      (∑ O₂ ∈ D₂.powerset with B₂ l O₂, w₂ O₂) ≤ chainBound g₁ g₂ x l * (Z₁ * Z₂) := fun l ↦ by
    refine (mul_le_mul (hlist l) (hlist' l) (sum_nonneg fun O _ ↦ hw₂ O)
      ((sum_nonneg fun O _ ↦ hw₁ O).trans (hlist l))).trans (le_of_eq ?_)
    rw [← (bounds_eq (S₁ := S₁) (S₂ := S₂) (b := b) (T := T) (L := L) (H := H) g₁ g₂ x l).2.2]
    ring
  -- all lists
  calc _ ≤ ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset, ∑ n ∈ range N, ∑ l ∈ lists ι E₂ n with
          lastBlock x l ∈ Z, (if B₁ l O₁ then w₁ O₁ else 0) * if B₂ l O₂ then w₂ O₂ else 0 := by
        refine sum_le_sum fun O₁ hO₁ ↦ ?_
        rw [sum_filter]
        refine sum_le_sum fun O₂ hO₂ ↦ ?_
        have h0 : ∀ l, 0 ≤ (if B₁ l O₁ then w₁ O₁ else 0) * if B₂ l O₂ then w₂ O₂ else 0 :=
          fun l ↦ mul_nonneg (by split_ifs; exacts [hw₁ O₁, le_rfl])
            (by split_ifs; exacts [hw₂ O₂, le_rfl])
        split_ifs with h
        · obtain ⟨n, hn, l, hl, h1, h2, h3⟩ := hN O₁ hO₁ O₂ hO₂ h
          refine le_trans ?_ (single_le_sum (fun n _ ↦ sum_nonneg fun l _ ↦ h0 l) (mem_range.2 hn))
          refine le_trans ?_ (single_le_sum (fun l _ ↦ h0 l) (mem_filter.2 ⟨hl, h1⟩))
          simp only [h2, h3, ite_true, le_refl]
        · exact sum_nonneg fun n _ ↦ sum_nonneg fun l _ ↦ h0 l
    _ = ∑ n ∈ range N, ∑ l ∈ lists ι E₂ n with lastBlock x l ∈ Z,
          (∑ O₁ ∈ D₁.powerset with B₁ l O₁, w₁ O₁) *
            ∑ O₂ ∈ D₂.powerset with B₂ l O₂, w₂ O₂ := by
        have h1 : ∀ O₁, ∑ O₂ ∈ D₂.powerset, ∑ n ∈ range N, ∑ l ∈ lists ι E₂ n with
            lastBlock x l ∈ Z, (if B₁ l O₁ then w₁ O₁ else 0) * (if B₂ l O₂ then w₂ O₂ else 0) =
            ∑ n ∈ range N, ∑ l ∈ lists ι E₂ n with lastBlock x l ∈ Z, ∑ O₂ ∈ D₂.powerset,
              (if B₁ l O₁ then w₁ O₁ else 0) * (if B₂ l O₂ then w₂ O₂ else 0) := fun O₁ ↦ by
          rw [sum_comm]
          exact sum_congr rfl fun n _ ↦ sum_comm
        rw [sum_congr rfl fun O₁ _ ↦ h1 O₁, sum_comm]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [sum_filter, sum_filter, sum_mul_sum]
    _ ≤ ∑ n ∈ range N, ∑ l ∈ lists ι E₂ n,
          chainBound g₁ g₂ x l * f (lastBlock x l) * (Z₁ * Z₂) := by
        refine sum_le_sum fun n _ ↦ (sum_le_sum fun l hl ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ ↦
            mul_nonneg (mul_nonneg (hchain0 l x) (hf0 _)) (mul_nonneg hZ₁0 hZ₂0))
        refine (hboth l).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hZ₁0 hZ₂0))
        exact le_mul_of_one_le_right (hchain0 l x) (hZ _ (mem_filter.1 hl).2)
    _ ≤ ∑ n ∈ range N, f x * (1 / 2) ^ n * (Z₁ * Z₂) := by
        refine sum_le_sum fun n _ ↦ ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_lists_le h₁ h₂ hf n x) (mul_nonneg hZ₁0 hZ₂0)
    _ ≤ 2 * f x * (Z₁ * Z₂) := by
        rw [← sum_mul, ← mul_sum]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hZ₁0 hZ₂0)
        rw [mul_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (hf0 x)
        have h1 : ∀ n : ℕ, ∑ k ∈ range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2) ^ n := fun n ↦ by
          induction n with
          | zero => norm_num
          | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
        rw [h1]
        have : (0 : ℝ) < (1 / 2) ^ N := by positivity
        linarith

end LGT.Clusters

end
