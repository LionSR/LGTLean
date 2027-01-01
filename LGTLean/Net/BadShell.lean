/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainDecay

/-!
# The event that a shell is bad

Two independent random sets `O₁`, `O₂` of open elements as in `LGTLean/Net/ClusterChains.lean`: the
closed plaquettes of a shell as bonds between cubes, and the open links. `r` are the vertices of the
first kind outside the shell, `X` the blocks at its inner side, and `Y` the blocks that are not near
its outer side.

* `LGT.Clusters.IsBad` — **a shell is bad** if
  1. some cluster of the second kind is long, or
  2. the cluster of `r` meets a block of `Y`, or
  3. a cluster of the first kind joins a block of `Y` with one at a distance of at least `R`, or
  4. an alternating chain of clusters goes from a block `x ∈ X` to a distance of at least `R`.

  In a good shell a chain can therefore end with one more step of the first kind.
* `LGT.Clusters.IsBad.mono` — this is an increasing event. All clusters of the first kind are
  allowed in 3 and 4, also those that are connected with `r`; without them the event would not be
  increasing.
* `LGT.Clusters.sum_isBad_le` — **if all blocks outside `Y` have at least the distance `R` from `X`,
  and the first two events have the probabilities `δ₁` and `δ₂`, a shell is bad with a probability
  of at most `δ₁ + δ₂ + (C M |Y| + 2 |X|) e^{-θ R}`**, under the hypotheses of
  `LGTLean/Net/ChainDecay.lean`. *Reason:* a chain can be cut at the first block outside `Y`.
  If a cluster before it is connected with `r`, the second event occurs. If not, it is a chain of
  clusters that are apart from `r`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.Clusters

variable {ι V₁ E₁ V₂ E₂ : Type*} [DecidableEq E₁] [DecidableEq E₂] {S₁ : E₁ → Finset V₁}
  {S₂ : E₂ → Finset V₂} {b : ι → Finset V₁} {T : Finset E₁ → Set ι} {L : Set E₂}
  {H : Finset E₂ → Set ι}

omit [DecidableEq E₁] in
theorem cluster_mono {O O' : Finset E₁} (h : O ⊆ O') (c : Finset V₁) :
    cluster S₁ O c ⊆ cluster S₁ O' c := fun e he ↦ by
  obtain ⟨h1, v, hv, h2⟩ := mem_cluster.1 he
  exact mem_cluster.2 ⟨h h1, v, hv, h2.mono h⟩

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- Chains stay chains if more elements are open. -/
theorem IsChain.mono (hT : Monotone T) (hH : Monotone H) {O₁ O₁' : Finset E₁} {O₂ O₂' : Finset E₂}
    (h₁ : O₁ ⊆ O₁') (h₂ : O₂ ⊆ O₂') {x : ι} {l : List (ι × E₂ × ι)}
    (hl : IsChain S₁ S₂ b T L H O₁ O₂ x l) : IsChain S₁ S₂ b T L H O₁' O₂' x l := by
  induction l generalizing x with
  | nil => trivial
  | cons t l ih =>
    obtain ⟨y, ℓ, z⟩ := t
    obtain ⟨⟨v, hv, h1⟩, ⟨u, hu, h2, h3, h4, h5⟩, h6⟩ := hl
    have h7 := cluster_mono (S₁ := S₂) h₂ {u}
    exact ⟨⟨v, hv, hT (cluster_mono h₁ {v}) h1⟩, ⟨u, hu, h7 h2, h3, hH h7 h4, hH h7 h5⟩, ih h6⟩

section

variable (S₁ : E₁ → Finset V₁) (S₂ : E₂ → Finset V₂) (b : ι → Finset V₁) (T : Finset E₁ → Set ι)
  (L : Set E₂) (H : Finset E₂ → Set ι)

/-- **A bad shell.** See the module docstring. -/
def IsBad (Long : Finset E₂ → Prop) (r : Finset V₁) (X Y : Finset ι) (d : ι → ι → ℝ)
    (R : ℝ) (O₁ : Finset E₁) (O₂ : Finset E₂) : Prop :=
  (∃ v, Long (cluster S₂ O₂ {v})) ∨ (∃ y ∈ Y, ∃ v ∈ b y, Reach S₁ O₁ r v) ∨
    (∃ x ∈ Y, ∃ y, R ≤ d x y ∧ Meets S₁ (b x) (fun K ↦ y ∈ T K) O₁) ∨
    ∃ x ∈ X, ∃ l, IsChain S₁ S₂ b T L H O₁ O₂ x l ∧ R ≤ d x (lastBlock x l)

end

variable {Long : Finset E₂ → Prop} {r : Finset V₁} {X Y : Finset ι} {d : ι → ι → ℝ}
  {R : ℝ}

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- **To be bad is an increasing event.** -/
theorem IsBad.mono (hT : Monotone T) (hH : Monotone H) (hLong : ∀ K K', K ⊆ K' → Long K → Long K')
    {O₁ O₁' : Finset E₁} {O₂ O₂' : Finset E₂} (h₁ : O₁ ⊆ O₁') (h₂ : O₂ ⊆ O₂')
    (h : IsBad S₁ S₂ b T L H Long r X Y d R O₁ O₂) :
    IsBad S₁ S₂ b T L H Long r X Y d R O₁' O₂' := by
  rcases h with ⟨v, h⟩ | ⟨y, hy, v, hv, h⟩ | ⟨x, hx, y, h, v, hv, h'⟩ |
    ⟨x, hx, l, h, h'⟩
  · exact .inl ⟨v, hLong _ _ (cluster_mono h₂ {v}) h⟩
  · exact .inr (.inl ⟨y, hy, v, hv, h.mono h₁⟩)
  · exact .inr (.inr (.inl ⟨x, hx, y, h, v, hv, hT (cluster_mono h₁ {v}) h'⟩))
  · exact .inr (.inr (.inr ⟨x, hx, l, h.mono hT hH h₁ h₂, h'⟩))

omit [DecidableEq E₂] in
/-- **A chain can be cut**: if the cluster of `r` meets no block of `Y`, a chain gives a
chain of clusters apart from `r`, from the same block and with the same last block or one outside
`Y`. -/
theorem exists_chain_apart {O₁ : Finset E₁} {O₂ : Finset E₂}
    (hr : ∀ y ∈ Y, ∀ v ∈ b y, ¬Reach S₁ O₁ r v) {x : ι} {l : List (ι × E₂ × ι)}
    (hl : IsChain S₁ S₂ b T L H O₁ O₂ x l) :
    ∃ l', IsChain S₁ S₂ b T L H (O₁ \ cluster S₁ O₁ r) O₂ x l' ∧
      (lastBlock x l' = lastBlock x l ∨ lastBlock x l' ∉ Y) := by
  induction l generalizing x with
  | nil => exact ⟨[], trivial, .inl rfl⟩
  | cons t l ih =>
    by_cases hx : x ∈ Y
    · obtain ⟨y, ℓ, z⟩ := t
      obtain ⟨⟨v, hv, h1⟩, h2, h3⟩ := hl
      obtain ⟨l', h4, h5⟩ := ih h3
      refine ⟨(y, ℓ, z) :: l', ⟨⟨v, hv, ?_⟩, h2, h4⟩, h5⟩
      rw [cluster_sdiff_cluster (hr x hx v hv)]
      exact h1
    · exact ⟨[], trivial, .inr hx⟩

open scoped Classical in
/-- **A shell is rarely bad.** See the module docstring. -/
theorem sum_isBad_le [Fintype ι] [Fintype E₂] {w₁ : Finset E₁ → ℝ}
    {w₂ : Finset E₂ → ℝ} (hw₁ : ∀ O, 0 ≤ w₁ O) (hw₂ : ∀ O, 0 ≤ w₂ O)
    (hm₁ : IsMultiplicative S₁ w₁) (hm₂ : IsMultiplicative S₂ w₂) (hT : T ∅ = ∅)
    {D₀ D₁ : Finset E₁} {D₂ : Finset E₂} (hr : ∀ C ⊆ D₁, away S₁ D₁ C r ⊆ D₀)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hd0 : ∀ x, d x x = 0)
    {ρ : E₂ → ι} {c : E₂ → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) {C κ θ ε M : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hg₁ : ∀ x y, ∀ D ⊆ D₀, ∑ O ∈ D.powerset with
      Meets S₁ (b x) (fun K ↦ y ∈ T K) (cluster S₁ O (b x)), w₁ O ≤
        C * Real.exp (-(κ * d x y)) * ∑ O ∈ D.powerset, w₁ O)
    (hg₂ : ∀ y ℓ z, ∀ D ⊆ D₂, ∑ O ∈ D.powerset with
      Meets S₂ (S₂ ℓ) (fun K ↦ ℓ ∈ K ∧ ℓ ∈ L ∧ y ∈ H K ∧ z ∈ H K) (cluster S₂ O (S₂ ℓ)), w₂ O ≤
        c ℓ * Real.exp (-(κ * (d y (ρ ℓ) + d (ρ ℓ) z))) * ∑ O ∈ D.powerset, w₂ O)
    (hε : ∀ u, ∑ ℓ with ρ ℓ = u, c ℓ ≤ ε) (hε0 : 0 ≤ ε)
    (hM : ∀ x, ∑ y, Real.exp (-((κ - θ) * d x y)) ≤ M) (hM0 : 0 ≤ M)
    (hsmall : C * ε * M ^ 3 ≤ 1 / 2) (hXY : ∀ x ∈ X, ∀ y ∉ Y, R ≤ d x y) {δ₁ δ₂ : ℝ}
    (hδ₁ : ∑ O ∈ D₂.powerset with ∃ v, Long (cluster S₂ O {v}), w₂ O ≤
      δ₁ * ∑ O ∈ D₂.powerset, w₂ O)
    (hδ₂ : ∑ O ∈ D₁.powerset with ∃ y ∈ Y, ∃ v ∈ b y, Reach S₁ O r v, w₁ O ≤
      δ₂ * ∑ O ∈ D₁.powerset, w₁ O) :
    ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset with IsBad S₁ S₂ b T L H Long r X Y d R O₁ O₂,
        w₁ O₁ * w₂ O₂ ≤
      (δ₁ + δ₂ + (C * M * Y.card + 2 * X.card) * Real.exp (-(θ * R))) *
        ((∑ O ∈ D₁.powerset, w₁ O) * ∑ O ∈ D₂.powerset, w₂ O) := by
  set Z₁ := ∑ O ∈ D₁.powerset, w₁ O with hZ₁
  set Z₂ := ∑ O ∈ D₂.powerset, w₂ O with hZ₂
  have hZ₁0 : 0 ≤ Z₁ := sum_nonneg fun O _ ↦ hw₁ O
  have hZ₂0 : 0 ≤ Z₂ := sum_nonneg fun O _ ↦ hw₂ O
  set A₁ : Finset E₂ → Prop := fun O ↦ ∃ v, Long (cluster S₂ O {v}) with hA₁
  set A₂ : Finset E₁ → Prop := fun O ↦ ∃ y ∈ Y, ∃ v ∈ b y, Reach S₁ O r v with hA₂
  set A₃ : ι → Finset E₁ → Finset E₂ → Prop := fun x O₁ O₂ ↦
    ∃ l, IsChain S₁ S₂ b T L H (O₁ \ cluster S₁ O₁ r) O₂ x l ∧ R ≤ d x (lastBlock x l) with hA₃
  set A₄ : ι → ι → Finset E₁ → Prop := fun x y O ↦
    Meets S₁ (b x) (fun K ↦ y ∈ T K) (O \ cluster S₁ O r) with hA₄
  have hcases : ∀ O₁ O₂, IsBad S₁ S₂ b T L H Long r X Y d R O₁ O₂ →
      A₁ O₂ ∨ A₂ O₁ ∨ (∃ x ∈ Y, ∃ y, R ≤ d x y ∧ A₄ x y O₁) ∨ ∃ x ∈ X, A₃ x O₁ O₂ :=
      fun O₁ O₂ h ↦ by
    rcases h with h | h | ⟨x, hx, y, h1, v, hv, h2⟩ | ⟨x, hx, l, h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · by_cases h3 : A₂ O₁
      · exact .inr (.inl h3)
      · refine .inr (.inr (.inl ⟨x, hx, y, h1, v, hv, ?_⟩))
        rw [cluster_sdiff_cluster fun h6 ↦ h3 ⟨x, hx, v, hv, h6⟩]
        exact h2
    · by_cases h3 : A₂ O₁
      · exact .inr (.inl h3)
      · obtain ⟨l', h4, h5⟩ := exists_chain_apart
          (fun y hy v hv h6 ↦ h3 ⟨y, hy, v, hv, h6⟩) h1
        refine .inr (.inr (.inr ⟨x, hx, l', h4, ?_⟩))
        rcases h5 with h5 | h5
        · rw [h5]; exact h2
        · exact hXY x hx _ h5
  have hprod : ∀ O₁ O₂, 0 ≤ w₁ O₁ * w₂ O₂ := fun O₁ O₂ ↦ mul_nonneg (hw₁ _) (hw₂ _)
  -- one cluster of the first kind
  have hone : ∀ x y, R ≤ d x y → ∑ O ∈ D₁.powerset with A₄ x y O, w₁ O ≤
      C * Real.exp (-(θ * R)) * Real.exp (-((κ - θ) * d x y)) * Z₁ := fun x y hxy ↦ by
    have h1 := sum_cluster_and_le (S := S₁) hw₁ hm₁ (D := D₁) (b := r) (fun _ ↦ True)
      (B := Meets S₁ (b x) fun K ↦ y ∈ T K) (P := C * Real.exp (-(κ * d x y))) fun E hE ↦ by
        have h2 := hg₁ x y _ (hr E hE)
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun O hO ↦ ?_) fun O _ _ ↦ hw₁ O) h2
        obtain ⟨h3, v, hv, h4⟩ := mem_filter.1 hO
        exact mem_filter.2 ⟨h3, v, hv, by rwa [cluster_cluster_of_mem hv]⟩
    simp only [true_and, filter_true] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hZ₁0)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have := mul_le_mul_of_nonneg_left hxy hθ
    linarith
  -- the union bound
  have hpoint : ∀ O₁ O₂,
      (if IsBad S₁ S₂ b T L H Long r X Y d R O₁ O₂ then w₁ O₁ * w₂ O₂ else 0) ≤
      w₁ O₁ * (if A₁ O₂ then w₂ O₂ else 0) + (if A₂ O₁ then w₁ O₁ else 0) * w₂ O₂ +
        (∑ x ∈ Y, ∑ y with R ≤ d x y, if A₄ x y O₁ then w₁ O₁ else 0) * w₂ O₂ +
        ∑ x ∈ X, if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0 := fun O₁ O₂ ↦ by
    have g1 : ∀ x y, 0 ≤ if A₄ x y O₁ then w₁ O₁ else 0 := fun x y ↦ by
      split_ifs; exacts [hw₁ _, le_rfl]
    have g2 : 0 ≤ (∑ x ∈ Y, ∑ y with R ≤ d x y, if A₄ x y O₁ then w₁ O₁ else 0) * w₂ O₂ :=
      mul_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ g1 x y) (hw₂ _)
    have h1 : 0 ≤ w₁ O₁ * (if A₁ O₂ then w₂ O₂ else 0) :=
      mul_nonneg (hw₁ _) (by split_ifs; exacts [hw₂ _, le_rfl])
    have h2 : 0 ≤ (if A₂ O₁ then w₁ O₁ else 0) * w₂ O₂ :=
      mul_nonneg (by split_ifs; exacts [hw₁ _, le_rfl]) (hw₂ _)
    have h3 : ∀ x, 0 ≤ if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0 := fun x ↦ by
      split_ifs; exacts [hprod _ _, le_rfl]
    have h4 : 0 ≤ ∑ x ∈ X, if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0 := sum_nonneg fun x _ ↦ h3 x
    by_cases h : IsBad S₁ S₂ b T L H Long r X Y d R O₁ O₂
    · rw [ite_eq_left h]
      rcases hcases O₁ O₂ h with h5 | h5 | ⟨x, hx, y, hy, h5⟩ | ⟨x, hx, h5⟩
      · rw [ite_eq_left h5] at h1 ⊢
        linarith
      · rw [ite_eq_left h5] at h2 ⊢
        linarith
      · have h6 : w₁ O₁ ≤ ∑ x ∈ Y, ∑ y with R ≤ d x y, if A₄ x y O₁ then w₁ O₁ else 0 := by
          refine le_trans ?_ (single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ g1 x y) hx)
          refine le_trans ?_ (single_le_sum (fun y _ ↦ g1 x y) (mem_filter.2 ⟨mem_univ y, hy⟩))
          rw [ite_eq_left h5]
        have h7 := mul_le_mul_of_nonneg_right h6 (hw₂ O₂)
        linarith
      · have h6 := single_le_sum (f := fun x ↦ if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0)
          (fun x _ ↦ h3 x) hx
        simp only [h5, ite_true] at h6
        linarith
    · rw [ite_eq_right h]
      linarith
  have hpairs : ∑ O ∈ D₁.powerset, ∑ x ∈ Y, ∑ y with R ≤ d x y, (if A₄ x y O then w₁ O else 0) ≤
      C * M * Y.card * Real.exp (-(θ * R)) * Z₁ := by
    have hE : 0 ≤ C * Real.exp (-(θ * R)) * Z₁ := by positivity
    rw [sum_comm]
    calc _ ≤ ∑ _x ∈ Y, C * Real.exp (-(θ * R)) * Z₁ * M := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [sum_comm]
          calc _ ≤ ∑ y with R ≤ d x y, C * Real.exp (-(θ * R)) * Z₁ *
                Real.exp (-((κ - θ) * d x y)) := sum_le_sum fun y hy ↦ by
                  rw [← sum_filter]
                  exact (hone x y (mem_filter.1 hy).2).trans (le_of_eq (by ring))
            _ ≤ ∑ y, C * Real.exp (-(θ * R)) * Z₁ * Real.exp (-((κ - θ) * d x y)) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ by positivity
            _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hM x) hE
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hchain : ∀ x, ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset,
      (if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0) ≤ 2 * Real.exp (-(θ * R)) * (Z₁ * Z₂) := fun x ↦ by
    have h1 := sum_exists_isChain_le_exp (S₁ := S₁) (S₂ := S₂) (b := b) (T := T) (L := L) (H := H)
      hw₁ hw₂ hm₁ hm₂ hT hr htri hd0 hc hC hθ hg₁ hg₂ hε hε0 hM hM0 hsmall x R
    simpa only [sum_filter] using h1
  simp only [sum_filter] at hδ₁ hδ₂ ⊢
  calc _ ≤ ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset,
        (w₁ O₁ * (if A₁ O₂ then w₂ O₂ else 0) + (if A₂ O₁ then w₁ O₁ else 0) * w₂ O₂ +
          (∑ x ∈ Y, ∑ y with R ≤ d x y, if A₄ x y O₁ then w₁ O₁ else 0) * w₂ O₂ +
          ∑ x ∈ X, if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0) :=
        sum_le_sum fun O₁ _ ↦ sum_le_sum fun O₂ _ ↦ hpoint O₁ O₂
    _ = Z₁ * (∑ O ∈ D₂.powerset, if A₁ O then w₂ O else 0) +
          (∑ O ∈ D₁.powerset, if A₂ O then w₁ O else 0) * Z₂ +
          (∑ O ∈ D₁.powerset, ∑ x ∈ Y, ∑ y with R ≤ d x y, if A₄ x y O then w₁ O else 0) * Z₂ +
          ∑ x ∈ X, ∑ O₁ ∈ D₁.powerset, ∑ O₂ ∈ D₂.powerset,
            if A₃ x O₁ O₂ then w₁ O₁ * w₂ O₂ else 0 := by
        simp only [sum_add_distrib]
        rw [hZ₁, hZ₂, sum_mul_sum, sum_mul_sum, sum_mul_sum]
        congr 1
        rw [sum_congr rfl fun O₁ _ ↦ sum_comm (s := D₂.powerset) (t := X), sum_comm]
    _ ≤ Z₁ * (δ₁ * Z₂) + δ₂ * Z₁ * Z₂ + C * M * Y.card * Real.exp (-(θ * R)) * Z₁ * Z₂ +
          ∑ _x ∈ X, 2 * Real.exp (-(θ * R)) * (Z₁ * Z₂) :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hδ₁ hZ₁0)
          (mul_le_mul_of_nonneg_right hδ₂ hZ₂0)) (mul_le_mul_of_nonneg_right hpairs hZ₂0))
          (sum_le_sum fun x _ ↦ hchain x)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        ring

end LGT.Clusters

end
