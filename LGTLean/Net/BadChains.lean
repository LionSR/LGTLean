/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterDerivative
import LGTLean.Net.WiredShell

/-!
# The exploration of chains of bad cells

Let `O` be a random subset of a finite set `E` with a monotone law, and let there be *cells*
`x ∈ X`, each with a block `Bl x ⊆ E`. A cell is *bad* by a condition on `O ∩ Bl x`, and
`LGT.BadChains.BadReach` are the cells that are joined to a set `b` of cells by a chain of bad
cells. If being bad is a decreasing condition, this is a dual kind of connection: the bad chains
separate the clusters of `O`.

* `LGT.BadChains.asks_explore`, `LGT.BadChains.determines_explore`: a decision tree that asks for
  all elements of a cell at once. It asks for `e` only if a cell with `e` in its block is in `b` or
  next to a bad cell that is joined to `b`, and it determines the set of the cells that are joined
  to `b`.
* `LGT.BadChains.card_mul_variance_le`: the variance of an increasing function of the set of these
  cells, by the inequality for decision trees, `LGT.DecisionTree.variance_le`, averaged over several
  sets `b`.
* `LGT.BadChains.exists_deriv_mean_ge`: **the differential inequality for bad chains** in random
  cluster models. The bound does not depend on the numbers of the elements of the blocks, since the
  derivative of a mean is the sum of the covariances with all elements, each with the weight one.

This is the argument of H. Duminil-Copin, A. Raoufi, V. Tassion, arXiv:1705.03104v2, Lemma
`cor:OSSS`, for chains of cells in place of open bonds; see also
`LGTLean/Net/ClusterExploration.lean`, which is the case of the open bonds.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/DecisionTree.lean`.
-/

open Finset LGT.DecisionTree

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.BadChains

variable {E X : Type*} [Fintype E] [DecidableEq E]

/-- The cells that are joined to `b` by a chain of bad cells. All cells of the chain are bad, the
first one is in `b`. -/
inductive BadReach (Bad : X → Finset E → Prop) (Adj : X → X → Prop) (O : Finset E) (b : Set X) :
    X → Prop
  | start {x : X} : x ∈ b → Bad x O → BadReach Bad Adj O b x
  | step {x y : X} : BadReach Bad Adj O b x → Adj x y → Bad y O → BadReach Bad Adj O b y

/-- The cells of `b`, and those next to a bad cell that is joined to `b`. -/
def Touched (Bad : X → Finset E → Prop) (Adj : X → X → Prop) (O : Finset E) (b : Set X)
    (x : X) : Prop := x ∈ b ∨ ∃ y, BadReach Bad Adj O b y ∧ Adj y x

theorem BadReach.mono {Bad Bad' : X → Finset E → Prop} {Adj : X → X → Prop} {O O' : Finset E}
    {b : Set X} (h : ∀ x, Bad x O → Bad' x O') {x : X} (hx : BadReach Bad Adj O b x) :
    BadReach Bad' Adj O' b x := by
  induction hx with
  | start hb hB => exact .start hb (h _ hB)
  | step _ ha hB ih => exact .step ih ha (h _ hB)

variable (Bl : X → Finset E) (Bad : X → Finset E → Prop) (Adj : X → X → Prop) (b : Set X)

/-- The cell is known to be bad after the questions `A`. -/
def Known (A : Finset E) (x : X) (η : Finset E) : Prop := Bl x ⊆ A ∧ Bad x η

/-- The next element: one in the block of a cell that is known to be touched. -/
def IsNext (A η : Finset E) (e : E) : Prop :=
  e ∉ A ∧ ∃ x, e ∈ Bl x ∧ Touched (Known Bl Bad A) Adj η b x

open scoped Classical in
/-- The exploration with at most `n` questions, after the questions `A` with the open elements
`η`. -/
def exploreFrom : ℕ → Finset E → Finset E → DecisionTree E
  | 0, _, _ => .leaf
  | n + 1, A, η =>
    if h : ∃ e, IsNext Bl Bad Adj b A η e then
      .query h.choose (exploreFrom n (insert h.choose A) η)
        (exploreFrom n (insert h.choose A) (insert h.choose η))
    else .leaf

/-- **The exploration of the bad cells that are joined to `b`.** -/
def explore : DecisionTree E := exploreFrom Bl Bad Adj b (Fintype.card E) ∅ ∅

variable {Bl Bad Adj b}

theorem isFresh_exploreFrom : ∀ (n : ℕ) (A η : Finset E),
    (exploreFrom Bl Bad Adj b n A η).IsFresh A
  | 0, _, _ => trivial
  | n + 1, A, η => by
    rw [exploreFrom]
    split_ifs with h
    · exact ⟨h.choose_spec.1, isFresh_exploreFrom n _ _, isFresh_exploreFrom n _ _⟩
    · trivial

variable (hBad : ∀ x O, Bad x O ↔ Bad x (O ∩ Bl x))
include hBad

/-- What is known is true. -/
theorem known_iff {A O : Finset E} {x : X} (hx : Bl x ⊆ A) : Bad x (O ∩ A) ↔ Bad x O := by
  rw [hBad x (O ∩ A), hBad x O, inter_assoc, inter_eq_right.2 hx]

theorem Touched.of_known {A O : Finset E} {x : X}
    (h : Touched (Known Bl Bad A) Adj (O ∩ A) b x) : Touched Bad Adj O b x := by
  rcases h with h | ⟨y, h, ha⟩
  · exact .inl h
  · exact .inr ⟨y, h.mono fun x hx ↦ (known_iff hBad hx.1).1 hx.2, ha⟩

theorem asks_exploreFrom {O : Finset E} {e : E} : ∀ (n : ℕ) (A η : Finset E), O ∩ A = η →
    (exploreFrom Bl Bad Adj b n A η).Asks O e → ∃ x, e ∈ Bl x ∧ Touched Bad Adj O b x
  | 0, _, _, _, h => h.elim
  | n + 1, A, η, hη, h => by
    rw [exploreFrom] at h
    split_ifs at h with h1
    · obtain ⟨-, x, hx, ht⟩ := h1.choose_spec
      rcases h with rfl | h
      · subst hη
        exact ⟨x, hx, ht.of_known hBad⟩
      · split_ifs at h with h2
        · exact asks_exploreFrom n _ _ (by rw [inter_insert_of_mem h2, hη]) h
        · exact asks_exploreFrom n _ _ (by rw [inter_insert_of_notMem h2, hη]) h
    · exact h.elim

/-- The exploration asks only for elements of touched cells. -/
theorem asks_explore {O : Finset E} {e : E} (h : (explore Bl Bad Adj b).Asks O e) :
    ∃ x, e ∈ Bl x ∧ Touched Bad Adj O b x :=
  asks_exploreFrom hBad _ _ _ (inter_empty O) h

/-- If no element is left, the cells that are joined to `b` are known. -/
theorem badReach_iff_of_forall {A η O : Finset E} (hO : O ∩ A = η)
    (h : ∀ e, ¬IsNext Bl Bad Adj b A η e) (x : X) :
    BadReach Bad Adj O b x ↔ BadReach (Known Bl Bad A) Adj η b x := by
  subst hO
  have h1 : ∀ x, Touched (Known Bl Bad A) Adj (O ∩ A) b x → Bl x ⊆ A := fun x hx e he ↦
    by_contra fun h2 ↦ h e ⟨h2, x, he, hx⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.mono fun x hx ↦ (known_iff hBad hx.1).1 hx.2⟩
  induction hx with
  | start hb hB =>
    have h2 := h1 _ (.inl hb)
    exact .start hb ⟨h2, (known_iff hBad h2).2 hB⟩
  | step _ ha hB ih =>
    have h2 := h1 _ (.inr ⟨_, ih, ha⟩)
    exact .step ih ha ⟨h2, (known_iff hBad h2).2 hB⟩

theorem determines_exploreFrom {f : Finset E → ℝ}
    (hf : ∀ O O', (∀ x, BadReach Bad Adj O b x ↔ BadReach Bad Adj O' b x) → f O = f O') :
    ∀ (n : ℕ) (A η : Finset E), #(univ \ A) ≤ n →
      (exploreFrom Bl Bad Adj b n A η).Determines f A η
  | 0, A, η, hn => fun O O' hO hO' ↦ by
    have h1 : ∀ e, ¬IsNext Bl Bad Adj b A η e := fun e he ↦ by
      have h2 := card_pos.2 ⟨e, mem_sdiff.2 ⟨mem_univ e, he.1⟩⟩
      omega
    exact hf _ _ fun x ↦ (badReach_iff_of_forall hBad hO h1 x).trans
      (badReach_iff_of_forall hBad hO' h1 x).symm
  | n + 1, A, η, hn => by
    rw [exploreFrom]
    split_ifs with h
    · have hA' := h.choose_spec.1
      have h2 : #(univ \ insert h.choose A) ≤ n := by
        have h3 : #(univ \ insert h.choose A) < #(univ \ A) := card_lt_card
          ((ssubset_iff_of_subset (sdiff_subset_sdiff (subset_refl _) (subset_insert _ A))).2
            ⟨_, mem_sdiff.2 ⟨mem_univ _, hA'⟩, fun h4 ↦ (mem_sdiff.1 h4).2 (mem_insert_self _ _)⟩)
        omega
      exact ⟨determines_exploreFrom hf n _ _ h2, determines_exploreFrom hf n _ _ h2⟩
    · have h1 : ∀ e, ¬IsNext Bl Bad Adj b A η e := fun e he ↦ h ⟨e, he⟩
      exact fun O O' hO hO' ↦ hf _ _ fun x ↦ (badReach_iff_of_forall hBad hO h1 x).trans
        (badReach_iff_of_forall hBad hO' h1 x).symm

/-- **The exploration determines the functions of the set of the cells that are joined to `b`.** -/
theorem determines_explore {f : Finset E → ℝ}
    (hf : ∀ O O', (∀ x, BadReach Bad Adj O b x ↔ BadReach Bad Adj O' b x) → f O = f O') :
    (explore Bl Bad Adj b).Determines f ∅ ∅ :=
  determines_exploreFrom hBad hf _ _ _ (by rw [sdiff_empty, card_univ])

open scoped Classical in
/-- **The variance of a function of the bad cells that are joined to `b`.** -/
theorem variance_le_explore {μ : Finset E → ℝ} (H : IsMonotoneWeight μ) {f : Finset E → ℝ}
    (hf : Monotone f) (h0 : ∀ O, 0 ≤ f O) (h1 : ∀ O, f O ≤ 1)
    (hfb : ∀ O O', (∀ x, BadReach Bad Adj O b x ↔ BadReach Bad Adj O' b x) → f O = f O') :
    cov μ f f ≤ ∑ e, mean μ (fun O ↦ if ∃ x, e ∈ Bl x ∧ Touched Bad Adj O b x then 1 else 0) *
      cov μ f fun O ↦ if e ∈ O then 1 else 0 := by
  refine (variance_le H hf h0 h1 (explore Bl Bad Adj b) (isFresh_exploreFrom _ _ _)
    (determines_explore hBad hfb)).trans ?_
  refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (cov_nonneg H hf (monotone_mem e))
  refine mean_mono H.pos fun O ↦ ?_
  split_ifs with h3 h4
  exacts [le_rfl, (h4 (asks_explore hBad h3)).elim, zero_le_one, le_rfl]

open scoped Classical in
/-- **The mean over several starting sets.** -/
theorem card_mul_variance_le {μ : Finset E → ℝ} (H : IsMonotoneWeight μ) {f : Finset E → ℝ}
    (hf : Monotone f) (h0 : ∀ O, 0 ≤ f O) (h1 : ∀ O, f O ≤ 1) {ι : Type*} (I : Finset ι)
    (b : ι → Set X) {M : ℝ} (hfb : ∀ k ∈ I, ∀ O O',
      (∀ x, BadReach Bad Adj O (b k) x ↔ BadReach Bad Adj O' (b k) x) → f O = f O')
    (hM : ∀ e, ∑ k ∈ I, mean μ
      (fun O ↦ if ∃ x, e ∈ Bl x ∧ Touched Bad Adj O (b k) x then 1 else 0) ≤ M) :
    #I * cov μ f f ≤ M * ∑ e, cov μ f fun O ↦ if e ∈ O then 1 else 0 := by
  have h2 := sum_le_sum fun k hk ↦ variance_le_explore hBad H hf h0 h1 (hfb k hk)
  rw [sum_const, nsmul_eq_mul, sum_comm] at h2
  refine h2.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hM e) (cov_nonneg H hf (monotone_mem e))

section RandomCluster

open RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}

open scoped Classical in
/-- **The differential inequality for bad chains.** `N` is an increasing event, such as the absence
of a bad chain, that depends for every `k ∈ I` only on the set of the bad cells joined to `b k`. For
every element `e`, the probabilities that a cell with `e` in its block is touched from `b k` have at
most the sum `M` over `k`. If all odds are proportional to `e^s`, then
`∂_s P(N) ≥ (|I| / M) P(N) (1 - P(N))`. -/
theorem exists_deriv_mean_ge {w : E → ℝ} (hw : ∀ e, 0 < w e) {s : ℝ} {N : Finset E → Prop}
    (hN : ∀ O O', O ⊆ O' → N O → N O') {ι : Type*} (I : Finset ι) (b : ι → Set X) {M : ℝ}
    (hM0 : 0 < M) (hNb : ∀ k ∈ I, ∀ O O',
      (∀ x, BadReach Bad Adj O (b k) x ↔ BadReach Bad Adj O' (b k) x) → (N O ↔ N O'))
    (hM : ∀ e, ∑ k ∈ I, mean (weight K (expOdds w s) D)
      (fun O ↦ if ∃ x, e ∈ Bl x ∧ Touched Bad Adj O (b k) x then 1 else 0) ≤ M) :
    ∃ θ' : ℝ, HasDerivAt (fun s ↦ mean (weight K (expOdds w s) D) fun O ↦ if N O then 1 else 0)
        θ' s ∧
      #I / M * (mean (weight K (expOdds w s) D) (fun O ↦ if N O then 1 else 0) *
        (1 - mean (weight K (expOdds w s) D) fun O ↦ if N O then 1 else 0)) ≤ θ' := by
  have ha := expOdds_pos hw s
  set μ := weight K (expOdds w s) D with hμ
  set f : Finset E → ℝ := fun O ↦ if N O then 1 else 0 with hf
  have H : IsMonotoneWeight μ := isMonotoneWeight_weight K D ha
  have hmono : Monotone f := fun O O' hO ↦ by
    simp only [hf]
    split_ifs with h2 h3
    exacts [le_rfl, (h3 (hN O O' hO h2)).elim, zero_le_one, le_rfl]
  have h0 : ∀ O, 0 ≤ f O := fun O ↦ by simp only [hf]; split_ifs <;> norm_num
  have h1 : ∀ O, f O ≤ 1 := fun O ↦ by simp only [hf]; split_ifs <;> norm_num
  have hd : ∀ e, HasDerivAt (fun s ↦ expOdds w s e) (expOdds w s e) s := fun e ↦
    (Real.hasDerivAt_exp s).const_mul (w e)
  refine ⟨_, hasDerivAt_mean K D (a := fun e s ↦ expOdds w s e) ha hd f, ?_⟩
  have h2 := card_mul_variance_le hBad H hmono h0 h1 I b (fun k hk O O' h ↦ by
    simp only [hf, hNb k hk O O' h]) hM
  have h3 : cov μ f f = mean μ f * (1 - mean μ f) := by
    have h4 : (fun O ↦ f O * f O) = f := funext fun O ↦ by simp only [hf]; split_ifs <;> norm_num
    rw [cov, h4]
    ring
  rw [h3] at h2
  calc _ = #I * (mean μ f * (1 - mean μ f)) / M := by ring
    _ ≤ ∑ e, cov μ f fun O ↦ if e ∈ O then 1 else 0 := (div_le_iff₀' hM0).2 h2
    _ ≤ _ := le_of_eq (sum_congr rfl fun e _ ↦ by
        rw [div_self (ha e).ne', one_mul])

end RandomCluster

end LGT.BadChains

end
