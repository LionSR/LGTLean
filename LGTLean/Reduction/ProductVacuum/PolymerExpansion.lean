/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CreationAlgebra
import LGTLean.Reduction.ProductVacuum.DressingOrders

/-!
# The polymer expansion of a dressed vacuum

Let the terms `c_i V_i` of a perturbation of a product vacuum satisfy the weak-coupling condition
(`LGT.ProductVacuum.IsWeakPerturbationIn`, `p = 2`, `|c_i| ≤ 1`) for an exchange factor `σ`, for
example that of fermions, and let `ρ < 1`. The terms preserve a charge whose neutral configurations
are central (`LGT.ProductVacuum.IsCentralCharge`); for fermions this is the parity. At the couplings
`ρ c_i` the ground vector is a multiple of `Ω = e^{a†(T)} |o⟩`, with the dressing
`T = Σ_n ρ^n T⁽ⁿ⁾`. A *polymer* is a pair `(I, n)`: the part of `ρ^n T⁽ⁿ⁾` with the set `I` of
excited sites. Its sites are those of a smallest connected set of terms that covers `I`, which has
at most `n` terms. Since the square of the creation operator of a polymer vanishes, `Ω` is the sum
over the sets of polymers of the products of their creation operators.

Keep only the sets of polymers whose connected parts have total order at most `M`. The result is
`LGT.ProductVacuum.truncatedVacuum`.

* *The error* (`LGT.ProductVacuum.norm_truncatedVacuum_sub_le`). Let `N ≥ 1` bound the number of
  sites in a common term with a given site. If `λ ≥ 1` and `λ ρ N e^{1/2} ≤ 1/3`, the relative error
  in `ℓ²` is at most `exp((e^{1/(2k)} - 1) |E| λ^{-(M+1)}) - 1`. So `M` proportional to
  `log(|E|/ε)` is enough for the error `ε`.
* *The form* (`LGT.ProductVacuum.truncatedVacuum_eq`). The truncated vector is a sum over the sets
  of pairwise disjoint sets `J` of sites of products of functions `clusterFun J` of the
  configuration in `J`, with the factor of the order of the sets, which is one for `σ = 1`.
* *The clusters* (`LGT.ProductVacuum.clusterFun_ne_zero`). Only the unions `J` of the supports of
  connected sets of at most `M` terms contribute, and the total height of a configuration in `J` is
  bounded by a multiple of `M` if that of `T⁽ⁿ⁾` is bounded by a multiple of `n`.

The orders larger than `M` are put into one polymer for every `I`, so that the family is finite.

The argument is that of `docs/conjectures/peps_from_expansion.md`. This file mentions no gauge
theory; it belongs in QICLean.
-/

open ManyBody Finset
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor IsWeakPerturbationIn

/-! ### Covers -/

section Cover

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] {S : ι → Finset E}

variable (S) in
/-- The set `I` of sites is covered by the connected set `Q` of terms. -/
def Covers (I : Finset E) (Q : Finset ι) : Prop :=
  IsConnectedFamily S Q ∧ I ⊆ Q.biUnion S

theorem exists_min_cover {I : Finset E} (h : ∃ Q, Covers S I Q) :
    ∃ Q, Covers S I Q ∧ ∀ Q', Covers S I Q' → Q.card ≤ Q'.card := by
  classical
  have h1 : ∃ n, ∃ Q, Covers S I Q ∧ Q.card = n := h.imp' card fun Q hQ ↦ ⟨Q, hQ, rfl⟩
  obtain ⟨Q, hQ, hn⟩ := Nat.find_spec h1
  exact ⟨Q, hQ, fun Q' hQ' ↦ hn ▸ Nat.find_min' h1 ⟨Q', hQ', rfl⟩⟩

open Classical in
variable (S) in
/-- A smallest connected set of terms that covers `I`, if there is one. -/
def coverSet (I : Finset E) : Finset ι :=
  if h : ∃ Q, Covers S I Q then (exists_min_cover h).choose else ∅

variable (S) in
/-- The sites of the chosen cover of `I`. -/
def coverSites (I : Finset E) : Finset E := (coverSet S I).biUnion S

theorem coverSet_spec {I : Finset E} {Q : Finset ι} (h : Covers S I Q) :
    Covers S I (coverSet S I) ∧ (coverSet S I).card ≤ Q.card := by
  have h1 : ∃ Q, Covers S I Q := ⟨Q, h⟩
  rw [coverSet, dite_eq_left h1]
  exact ⟨(exists_min_cover h1).choose_spec.1, (exists_min_cover h1).choose_spec.2 Q h⟩

/-- The union of the covers of a connected family is connected. -/
theorem isConnectedFamily_biUnion_coverSet {Γ : Type*} [DecidableEq Γ] {Q : Γ → Finset ι}
    {C : Finset Γ} (hC : IsConnectedFamily (fun γ ↦ (Q γ).biUnion S) C)
    (hQ : ∀ γ ∈ C, IsConnectedFamily S (Q γ)) : IsConnectedFamily S (C.biUnion Q) := by
  classical
  obtain ⟨γ₀, hγ₀⟩ := hC.1
  refine ⟨(hQ γ₀ hγ₀).1.mono (subset_biUnion_of_mem Q hγ₀), fun U hU hne hUC ↦ ?_⟩
  by_cases h1 : ∃ γ ∈ C, (U ∩ Q γ).Nonempty ∧ U ∩ Q γ ≠ Q γ
  · obtain ⟨γ, hγ, h2, h3⟩ := h1
    obtain ⟨i, hi, h4⟩ := (hQ γ hγ).2 _ inter_subset_right h2 h3
    refine ⟨i, (mem_inter.1 hi).1, fun h5 ↦ h4 (h5.mono_right
      (biUnion_subset_biUnion_of_subset_left S fun j hj ↦ ?_))⟩
    obtain ⟨h6, h7⟩ := mem_sdiff.1 hj
    exact mem_sdiff.2 ⟨mem_biUnion.2 ⟨γ, hγ, h6⟩, fun h8 ↦ h7 (mem_inter.2 ⟨h8, h6⟩)⟩
  have h2 : ∀ γ ∈ C, ∀ i ∈ Q γ, i ∈ U → Q γ ⊆ U := fun γ hγ i hi hiU ↦ by
    by_contra h3
    exact h1 ⟨γ, hγ, ⟨i, mem_inter.2 ⟨hiU, hi⟩⟩, fun h4 ↦ h3 (inter_eq_right.1 h4)⟩
  obtain ⟨γ, hγ, h3⟩ := hC.2 (C.filter fun γ ↦ Q γ ⊆ U) (filter_subset _ _) (by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨γ, hγ, h3⟩ := mem_biUnion.1 (hU hi)
    exact ⟨γ, mem_filter.2 ⟨hγ, h2 γ hγ i h3 hi⟩⟩) fun h3 ↦ hUC (hU.antisymm
      (biUnion_subset.2 fun γ hγ ↦ (filter_eq_self.1 h3) γ hγ))
  obtain ⟨hγC, hγU⟩ := mem_filter.1 hγ
  obtain ⟨e, he, h4⟩ := not_disjoint_iff.1 h3
  obtain ⟨i, hi, h5⟩ := mem_biUnion.1 he
  obtain ⟨δ, hδ, h6⟩ := mem_biUnion.1 h4
  obtain ⟨j, hj, h7⟩ := mem_biUnion.1 h6
  obtain ⟨hδC, h8⟩ := mem_sdiff.1 hδ
  refine ⟨i, hγU hi, not_disjoint_iff.2 ⟨e, h5, mem_biUnion.2 ⟨j, mem_sdiff.2
    ⟨mem_biUnion.2 ⟨δ, hδC, hj⟩, fun h9 ↦ h8 (mem_filter.2 ⟨hδC, h2 δ hδC j hj h9⟩)⟩, h7⟩⟩⟩

end Cover

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : ι → Finset E} {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ}
  {A : ι → Matrix (Config X) (Config X) ℂ} {Δ v : ℝ} {k d : ℕ}
  {Q : Type*} [AddCommGroup Q] {χ : Config X → Q}

section Ball

/-- The sites of a connected set of `n` terms are within `n` terms of each other. -/
theorem biUnion_subset_termBall {Q : Finset ι} (hQ : IsConnectedFamily S Q) {e : E}
    (he : e ∈ Q.biUnion S) : Q.biUnion S ⊆ termBall S {e} Q.card := by
  classical
  have key : ∀ j ≤ Q.card, j ≤ (Q.filter fun i ↦ S i ⊆ termBall S {e} j).card := by
    intro j
    induction j with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ j ih =>
      intro hj
      set A := Q.filter fun i ↦ S i ⊆ termBall S {e} j with hA
      have hmono : A ⊆ Q.filter fun i ↦ S i ⊆ termBall S {e} (j + 1) := fun i hi ↦ by
        obtain ⟨h1, h2⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨h1, h2.trans (termBall_mono (Nat.le_succ j))⟩
      by_cases hAQ : A = Q
      · exact hj.trans (card_le_card (hAQ ▸ hmono))
      -- One more term is in the larger ball.
      have h1 : ∃ i ∈ Q \ A, ∃ a ∈ S i, a ∈ termBall S {e} j := by
        by_cases hA0 : A = ∅
        · obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he
          exact ⟨i, by rw [hA0, sdiff_empty]; exact hi, e, hei,
            termBall_mono (Nat.zero_le j) (mem_singleton_self e)⟩
        · obtain ⟨i, hi, h2⟩ := hQ.2 (Q \ A) sdiff_subset (sdiff_nonempty.2 fun h ↦
            hAQ ((filter_subset _ _).antisymm h)) fun h ↦ hA0 (by
              rw [Finset.sdiff_eq_self_iff_disjoint] at h
              exact disjoint_self_iff_empty A |>.1 (h.mono_left (filter_subset _ _)))
          obtain ⟨a, ha, h3⟩ := not_disjoint_iff.1 h2
          obtain ⟨i', hi', h4⟩ := mem_biUnion.1 h3
          rw [Finset.sdiff_sdiff_eq_self (filter_subset _ _)] at hi'
          exact ⟨i, hi, a, ha, (mem_filter.1 hi').2 h4⟩
      obtain ⟨i, hi, a, ha, h2⟩ := h1
      obtain ⟨hiQ, hiA⟩ := mem_sdiff.1 hi
      have h3 : insert i A ⊆ Q.filter fun i ↦ S i ⊆ termBall S {e} (j + 1) :=
        insert_subset (mem_filter.2 ⟨hiQ, fun b hb ↦
          mem_termBall_succ.2 (Or.inr ⟨i, hb, a, ha, h2⟩)⟩) hmono
      have h4 := card_le_card h3
      rw [card_insert_of_notMem hiA] at h4
      exact (Nat.add_le_add_right (ih (Nat.le_of_succ_le hj)) 1).trans h4
  have h1 := eq_of_subset_of_card_le (filter_subset _ _) (key _ le_rfl)
  exact biUnion_subset.2 fun i hi ↦ (filter_eq_self.1 h1) i hi

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- The number of sites within `n` terms. -/
theorem card_termBall_le [Fintype ι] {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ e, (univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ N) (e : E) (n : ℕ) :
    (termBall S {e} n).card ≤ N ^ n := by
  induction n with
  | zero => simp [termBall]
  | succ n ih =>
    have h1 : termBall S {e} (n + 1) ⊆ (termBall S {e} n).biUnion fun e' ↦
        if ∃ i, e' ∈ S i then univ.filter fun e'' ↦ ∃ i, e' ∈ S i ∧ e'' ∈ S i else {e'} := by
      intro a ha
      obtain h2 | ⟨i, h2, a', h3, h4⟩ := mem_termBall_succ.1 ha
      · refine mem_biUnion.2 ⟨a, h2, ?_⟩
        split_ifs with h3
        · obtain ⟨i, hi⟩ := h3
          exact mem_filter.2 ⟨mem_univ _, i, hi, hi⟩
        · exact mem_singleton_self a
      · refine mem_biUnion.2 ⟨a', h4, ?_⟩
        rw [ite_eq_left ⟨i, h3⟩]
        exact mem_filter.2 ⟨mem_univ _, i, h3, h2⟩
    calc _ ≤ _ := card_le_card h1
      _ ≤ (termBall S {e} n).card * N := card_biUnion_le_card_mul _ _ _ fun e' _ ↦ by
          split_ifs
          · exact hN e'
          · rwa [card_singleton]
      _ ≤ N ^ (n + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right N ih

end Ball

/-! ### The parts of the coefficients -/

section Parts

variable {c : ι → ℂ}

/-- The norm of the part of the coefficient `T⁽ⁿ⁾` with the set `I` of excited sites. -/
def partNorm (σ : ExchangeFactor o) (ε : ∀ e, X e → ℝ)
    (A : ι → Matrix (Config X) (Config X) ℂ) (c : ι → ℂ) (I : Finset E)
    (n : ℕ) : ℝ :=
  ‖WithLp.toLp 2 (part o I (dressingCoeff σ ε A c n))‖

theorem partNorm_nonneg (I : Finset E) (n : ℕ) : 0 ≤ partNorm σ ε A c I n := norm_nonneg _

variable (h : IsWeakPerturbationIn σ 2 ε S A Δ v k d) (hch : IsCentralCharge σ A χ)
  (hc : ‖c‖ ≤ 1)

include h hch hc

/-- The parts excited at a site are bounded together. -/
theorem sum_partNorm_le (e : E) (n : ℕ) :
    ∑ I with e ∈ I, partNorm σ ε A c I n ≤ 1 / (2 * k) := by
  have h1 := h.excSiteNorm_dressingCoeff_le hch (isExcitationNorm_lpSeminorm 2 σ)
    h.term_le hc n e
  rw [excSiteNorm, excNorm_weigh _ _ fun I ↦ by split_ifs <;> positivity] at h1
  refine le_trans ?_ h1
  rw [sum_filter]
  refine sum_le_sum fun I _ ↦ ?_
  split_ifs with heI
  · refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact_mod_cast card_pos.2 ⟨e, heI⟩
  · rw [zero_mul]

/-- A part that does not vanish is not the vacuum part, and has a cover by at most `n` terms. -/
theorem covers_of_partNorm_ne_zero {I : Finset E} {n : ℕ} (hI : partNorm σ ε A c I n ≠ 0) :
    I.Nonempty ∧ Covers S I (coverSet S I) ∧ (coverSet S I).card ≤ n := by
  have h1 : part o I (dressingCoeff σ ε A c n) ≠ 0 := fun h0 ↦ hI (by
    rw [partNorm, h0, WithLp.toLp_zero, norm_zero])
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h1
  rw [part, Pi.zero_apply, ite_ne_right_iff] at hx
  obtain ⟨rfl, hx⟩ := hx
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := h.exists_cover_of_dressingCoeff_ne_zero hch hc hx
  obtain ⟨h2, h3⟩ := coverSet_spec (S := S) ⟨hQ1, hQ2⟩
  refine ⟨ne_empty_iff_nonempty.1 fun h4 ↦ hx ?_, h2, h3.trans hQ⟩
  rw [(excited_eq_empty_iff o).1 h4]
  exact h.dressingCoeff_vacuum hch hc n

theorem partNorm_le (I : Finset E) (n : ℕ) : partNorm σ ε A c I n ≤ 1 / (2 * k) := by
  by_cases h0 : partNorm σ ε A c I n = 0
  · rw [h0]
    positivity
  obtain ⟨⟨e, he⟩, -⟩ := covers_of_partNorm_ne_zero h hch hc h0
  exact (single_le_sum (f := fun I ↦ partNorm σ ε A c I n) (fun _ _ ↦ partNorm_nonneg _ _)
    (mem_filter.2 ⟨mem_univ I, he⟩)).trans (sum_partNorm_le h hch hc e n)

open Classical in
/-- **The parts whose cover contains a given site**, with an exponential weight in the number of
sites of the cover. -/
theorem sum_partNorm_cover_le {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ e, (univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (e : E) (n : ℕ) :
    ∑ I with e ∈ coverSites S I, partNorm σ ε A c I n * Real.exp (β * (coverSites S I).card) ≤
      1 / (2 * k) * (N * Real.exp (β * k)) ^ n := by
  have h1 : ∀ I ∈ univ.filter fun I ↦ e ∈ coverSites S I,
      partNorm σ ε A c I n * Real.exp (β * (coverSites S I).card) ≤
        ∑ e' ∈ termBall S {e} n, if e' ∈ I then partNorm σ ε A c I n * Real.exp (β * k) ^ n
          else 0 := fun I hI ↦ by
    have hterm : ∀ e', 0 ≤ if e' ∈ I then partNorm σ ε A c I n * Real.exp (β * k) ^ n else 0 :=
      fun e' ↦ by
        split_ifs
        · exact mul_nonneg (partNorm_nonneg _ _) (by positivity)
        · exact le_rfl
    by_cases h0 : partNorm σ ε A c I n = 0
    · refine le_trans (by rw [h0, zero_mul]) (?_ : (0 : ℝ) ≤ _)
      exact sum_nonneg fun e' _ ↦ hterm e'
    obtain ⟨⟨a, ha⟩, ⟨h2, h3⟩, h4⟩ := covers_of_partNorm_ne_zero h hch hc h0
    have h5 : a ∈ termBall S {e} n := termBall_mono h4
      (biUnion_subset_termBall h2 (mem_filter.1 hI).2 (h3 ha))
    refine le_trans ?_ (single_le_sum (fun e' _ ↦ hterm e') h5)
    rw [ite_eq_left ha, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (partNorm_nonneg _ _)
    have h6 : ((coverSites S I).card : ℝ) ≤ n * k := by
      have h7 : (coverSites S I).card ≤ (coverSet S I).card * k :=
        card_biUnion_le_card_mul _ _ _ fun i _ ↦ h.card_support_le i
      exact_mod_cast h7.trans (Nat.mul_le_mul_right k h4)
    calc β * (coverSites S I).card ≤ β * (n * k) := by gcongr
      _ = n * (β * k) := by ring
  calc _ ≤ ∑ I with e ∈ coverSites S I, ∑ e' ∈ termBall S {e} n,
        if e' ∈ I then partNorm σ ε A c I n * Real.exp (β * k) ^ n else 0 := sum_le_sum h1
    _ ≤ ∑ I, ∑ e' ∈ termBall S {e} n,
        if e' ∈ I then partNorm σ ε A c I n * Real.exp (β * k) ^ n else 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I _ _ ↦ sum_nonneg fun e' _ ↦ by
        split_ifs
        · exact mul_nonneg (partNorm_nonneg _ _) (by positivity)
        · exact le_rfl
    _ = ∑ e' ∈ termBall S {e} n, (∑ I with e' ∈ I, partNorm σ ε A c I n) *
          Real.exp (β * k) ^ n := by
        rw [sum_comm]
        exact sum_congr rfl fun e' _ ↦ by rw [← sum_filter, sum_mul]
    _ ≤ ∑ _e' ∈ termBall S {e} n, 1 / (2 * (k : ℝ)) * Real.exp (β * k) ^ n :=
        sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_right (sum_partNorm_le h hch hc e' n)
          (by positivity)
    _ ≤ N ^ n * (1 / (2 * (k : ℝ)) * Real.exp (β * k) ^ n) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_termBall_le hN1 hN e n
    _ = _ := by rw [mul_pow]; ring

end Parts

/-! ### The polymers -/

section Polymers

variable {c : ι → ℂ} {ρ lam : ℝ} {M : ℕ}

variable (σ ε A c ρ M) in
/-- The part of the dressing of order `n ≤ M`, and the rest for larger `n`. -/
def orderPart (n : ℕ) : Config X → ℂ :=
  if n ≤ M then (ρ : ℂ) ^ n • dressingCoeff σ ε A c n else
    dressingWith σ ε A ((ρ : ℂ) • c) -
      ∑ j ∈ range (M + 1), (ρ : ℂ) ^ j • dressingCoeff σ ε A c j

variable (σ ε A c ρ M) in
/-- **The function of a polymer** `(I, n)`: the part of order `n` with the excited sites `I`. -/
def polymerFun (γ : Finset E × ℕ) : Config X → ℂ := part o γ.1 (orderPart σ ε A c ρ M γ.2)

variable (S M) in
/-- The polymers with a nonempty cover, up to the order `M + 1`, which stands for all orders larger
than `M`. -/
def polymers : Finset (Finset E × ℕ) :=
  (univ ×ˢ range (M + 2)).filter fun γ ↦ (coverSites S γ.1).Nonempty

theorem sum_orderPart : ∑ n ∈ range (M + 2), orderPart σ ε A c ρ M n =
    dressingWith σ ε A ((ρ : ℂ) • c) := by
  rw [sum_range_succ, orderPart, ite_eq_right (by omega), sum_congr rfl fun n hn ↦ ?_,
    add_sub_cancel]
  rw [orderPart, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn))]

variable (h : IsWeakPerturbationIn σ 2 ε S A Δ v k d) (hch : IsCentralCharge σ A χ)
  (hc : ‖c‖ ≤ 1)

include h hch hc

theorem norm_part_smul_dressingCoeff (hρ0 : 0 ≤ ρ) (I : Finset E) (n : ℕ) :
    ‖WithLp.toLp 2 (part o I ((ρ : ℂ) ^ n • dressingCoeff σ ε A c n))‖ =
      ρ ^ n * partNorm σ ε A c I n := by
  rw [part_smul, WithLp.toLp_smul, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hρ0, partNorm]

theorem summable_pow_mul_partNorm {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (I : Finset E) :
    Summable fun n ↦ q ^ n * partNorm σ ε A c I n :=
  ((summable_geometric_of_lt_one hq0 hq).mul_right (1 / (2 * (k : ℝ)))).of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (partNorm_nonneg _ _)) fun n ↦
      mul_le_mul_of_nonneg_left (partNorm_le h hch hc I n) (by positivity)

/-- The polymer that stands for the large orders. -/
theorem norm_polymerFun_tail_le (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (I : Finset E) :
    ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M (I, M + 1))‖ ≤
      ∑' n, ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1)) := by
  let L : (Config X → ℂ) →L[ℂ] EuclideanSpace ℂ (Config X) := LinearMap.toContinuousLinearMap
    { toFun f := WithLp.toLp 2 (part o I f)
      map_add' f g := by rw [part_add, WithLp.toLp_add]
      map_smul' z f := by rw [part_smul, WithLp.toLp_smul]; rfl }
  have h1 := L.hasSum (h.hasSum_dressingCoeff hch hc (z := (ρ : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ0]))
  have h2 := (hasSum_nat_add_iff' (M + 1)).2 h1
  have h3 : WithLp.toLp 2 (polymerFun σ ε A c ρ M (I, M + 1)) =
      L (dressingWith σ ε A ((ρ : ℂ) • c)) -
        ∑ j ∈ range (M + 1), L ((ρ : ℂ) ^ j • dressingCoeff σ ε A c j) := by
    rw [← map_sum, ← map_sub, polymerFun, orderPart, ite_eq_right (by simp)]
    rfl
  have h4 : ∀ n, ‖L ((ρ : ℂ) ^ (n + (M + 1)) • dressingCoeff σ ε A c (n + (M + 1)))‖ =
      ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1)) := fun n ↦
    norm_part_smul_dressingCoeff h hch hc hρ0 I _
  have h5 : Summable fun n ↦ ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1)) :=
    (summable_nat_add_iff (M + 1)).2 (summable_pow_mul_partNorm h hch hc hρ0 hρ I)
  rw [h3]
  exact h2.norm_le_of_bounded h5.hasSum fun n ↦ (h4 n).le

/-- The polymers with the excited sites `I`, with the weight `lam ^ n` for the order `n`. -/
theorem sum_norm_polymerFun_le (hρ0 : 0 ≤ ρ) (hlam : 1 ≤ lam) (hq : lam * ρ < 1) (I : Finset E) :
    ∑ n ∈ range (M + 2), ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M (I, n))‖ * lam ^ n ≤
      ∑' n, (lam * ρ) ^ n * partNorm σ ε A c I n := by
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hρ : ρ < 1 := (le_mul_of_one_le_left hρ0 hlam).trans_lt hq
  have hs := summable_pow_mul_partNorm h hch hc (mul_nonneg hlam0 hρ0) hq I
  have hs' : Summable fun n ↦ ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1)) :=
    (summable_nat_add_iff (M + 1)).2 (summable_pow_mul_partNorm h hch hc hρ0 hρ I)
  rw [← hs.sum_add_tsum_nat_add (M + 1), sum_range_succ]
  refine add_le_add (sum_le_sum fun n hn ↦ le_of_eq ?_) ?_
  · rw [polymerFun, orderPart, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn)),
      norm_part_smul_dressingCoeff h hch hc hρ0, mul_pow]
    ring
  · calc _ ≤ (∑' n, ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1))) * lam ^ (M + 1) := by
          gcongr
          exact norm_polymerFun_tail_le h hch hc hρ0 hρ I
      _ = ∑' n, ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1)) * lam ^ (M + 1) :=
          tsum_mul_right.symm
      _ ≤ _ := by
          refine (hs'.mul_right _).tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff (M + 1)).2 hs)
          have h1 : lam ^ (M + 1) ≤ lam ^ (n + (M + 1)) :=
            pow_le_pow_right₀ hlam (Nat.le_add_left _ _)
          have h2 := partNorm_nonneg (σ := σ) (ε := ε) (A := A) (c := c) I (n + (M + 1))
          calc _ ≤ ρ ^ (n + (M + 1)) * partNorm σ ε A c I (n + (M + 1)) * lam ^ (n + (M + 1)) := by
                gcongr
            _ = _ := by rw [mul_pow]; ring

theorem partNorm_zero (I : Finset E) : partNorm σ ε A c I 0 = 0 := by
  by_contra h0
  obtain ⟨-, h1, h2⟩ := covers_of_partNorm_ne_zero h hch hc h0
  exact h1.1.1.ne_empty (card_eq_zero.1 (Nat.le_zero.1 h2))

/-- A polymer whose function does not vanish has a nonempty set of excited sites, inside its
cover. -/
theorem nonempty_of_polymerFun_ne_zero (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {γ : Finset E × ℕ}
    (hγ2 : γ.2 ≤ M + 1) (hγ : polymerFun σ ε A c ρ M γ ≠ 0) :
    γ.1.Nonempty ∧ Covers S γ.1 (coverSet S γ.1) ∧ (γ.2 ≤ M → (coverSet S γ.1).card ≤ γ.2) := by
  obtain ⟨I, n⟩ := γ
  have h0 : ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M (I, n))‖ ≠ 0 := fun h0 ↦
    hγ ((WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 h0))
  by_cases hn : n ≤ M
  · have h1 : partNorm σ ε A c I n ≠ 0 := fun h1 ↦ h0 (by
      rw [polymerFun, orderPart, ite_eq_left hn, norm_part_smul_dressingCoeff h hch hc hρ0, h1,
        mul_zero])
    obtain ⟨h2, h3, h4⟩ := covers_of_partNorm_ne_zero h hch hc h1
    exact ⟨h2, h3, fun _ ↦ h4⟩
  · obtain rfl : n = M + 1 := le_antisymm hγ2 (not_le.1 hn)
    have h1 : ∃ j, partNorm σ ε A c I j ≠ 0 := by
      by_contra h1
      push Not at h1
      refine h0 (le_antisymm ((norm_polymerFun_tail_le h hch hc hρ0 hρ I).trans (le_of_eq ?_))
        (norm_nonneg _))
      simp [h1]
    obtain ⟨j, h1⟩ := h1
    obtain ⟨h2, h3, -⟩ := covers_of_partNorm_ne_zero h hch hc h1
    exact ⟨h2, h3, fun h4 ↦ absurd h4 hn⟩

/-- **The function of a polymer is neutral.** -/
theorem polymerFun_eq_zero_of_charge (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (γ : Finset E × ℕ) {x : Config X}
    (hx : χ x ≠ 0) : polymerFun σ ε A c ρ M γ x = 0 := by
  have h1 := fun n ↦ h.dressingCoeff_eq_zero_of_charge hch hc n hx
  have h2 := h.dressingWith_eq_zero hch (norm_smul_lt_one hc (z := (ρ : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ0])) x hx
  rw [polymerFun, part]
  split_ifs
  · rw [orderPart]
    split_ifs
    · rw [Pi.smul_apply, h1, smul_zero]
    · rw [Pi.sub_apply, h2, Finset.sum_apply, zero_sub, neg_eq_zero]
      exact sum_eq_zero fun j _ ↦ by rw [Pi.smul_apply, h1, smul_zero]
  · rfl

/-- **The function of a polymer is central.** -/
theorem isCentralFun_polymerFun (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (γ : Finset E × ℕ) :
    σ.IsCentralFun (polymerFun σ ε A c ρ M γ) :=
  hch.isCentralFun fun _ hx ↦ polymerFun_eq_zero_of_charge h hch hc hρ0 hρ γ hx

theorem of_polymerFun_sq (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {γ : Finset E × ℕ} (hγ2 : γ.2 ≤ M + 1) :
    CreationAlgebra.of σ (polymerFun σ ε A c ρ M γ) ^ 2 = 0 := by
  refine CreationAlgebra.of_sq_eq_zero fun x y hx hy hxy ↦ ?_
  obtain ⟨⟨e, he⟩, -⟩ := nonempty_of_polymerFun_ne_zero h hch hc hρ0 hρ hγ2
    (Function.ne_iff.2 ⟨x, hx⟩)
  have h1 := (ite_ne_right_iff.1 hx).1
  have h2 := (ite_ne_right_iff.1 hy).1
  exact (hxy e).elim ((mem_excited o).1 (h1 ▸ he)) ((mem_excited o).1 (h2 ▸ he))

/-- **The dressing is the sum over the polymers.** -/
theorem sum_polymerFun (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∑ γ ∈ polymers S M, polymerFun σ ε A c ρ M γ = dressingWith σ ε A ((ρ : ℂ) • c) := by
  rw [polymers, sum_filter_of_ne fun γ hγ h0 ↦ ?_, sum_product]
  · rw [sum_comm]
    simp only [polymerFun, sum_part]
    exact sum_orderPart
  · obtain ⟨⟨e, he⟩, h1, -⟩ := nonempty_of_polymerFun_ne_zero h hch hc hρ0 hρ
      (Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hγ).2)) h0
    exact ⟨e, h1.2 he⟩

/-! ### The estimate -/

open Classical in
/-- **The criterion for the convergence of the sum over the clusters** holds for the polymers. -/
theorem sum_polymers_le {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ e, (univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ N) (hρ0 : 0 ≤ ρ)
    (hlam : 1 ≤ lam) (hq : lam * ρ * N * Real.exp (1 / 2) ≤ 1 / 3) (e : E) :
    ∑ γ ∈ polymers S M with e ∈ coverSites S γ.1,
        2 * ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M γ)‖ * lam ^ γ.2 *
          Real.exp (1 / (2 * k) * (coverSites S γ.1).card) ≤ 1 / (2 * k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set β : ℝ := 1 / (2 * k) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβk : β * k = 1 / 2 := by rw [hβ]; field_simp
  set q : ℝ := lam * ρ * N * Real.exp (1 / 2) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hlr : lam * ρ ≤ q := by
    have h1 : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    have h2 : 0 ≤ lam * ρ := by positivity
    calc lam * ρ = lam * ρ * 1 * 1 := by ring
      _ ≤ q := by rw [hqdef]; gcongr
  have hlr1 : lam * ρ < 1 := by linarith
  set w : Finset E → ℝ := fun I ↦ Real.exp (β * (coverSites S I).card)
  have hs : ∀ I, Summable fun n ↦ (lam * ρ) ^ n * partNorm σ ε A c I n := fun I ↦
    summable_pow_mul_partNorm h hch hc (by positivity) hlr1 I
  calc _ ≤ ∑ γ ∈ (univ.filter fun I ↦ e ∈ coverSites S I) ×ˢ range (M + 2),
        2 * ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M γ)‖ * lam ^ γ.2 * w γ.1 := by
        refine sum_le_sum_of_subset_of_nonneg (fun γ hγ ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨h1, h2⟩ := mem_filter.1 hγ
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩,
          (mem_product.1 (mem_filter.1 h1).1).2⟩
    _ = ∑ I with e ∈ coverSites S I, 2 * w I * ∑ n ∈ range (M + 2),
          ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M (I, n))‖ * lam ^ n := by
        rw [sum_product]
        refine sum_congr rfl fun I _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun n _ ↦ by ring
    _ ≤ ∑ I with e ∈ coverSites S I, 2 * w I * ∑' n, (lam * ρ) ^ n * partNorm σ ε A c I n := by
        refine sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_left
          (sum_norm_polymerFun_le h hch hc hρ0 hlam hlr1 I) (by positivity)
    _ = ∑' n, ∑ I with e ∈ coverSites S I, 2 * w I * ((lam * ρ) ^ n * partNorm σ ε A c I n) := by
        rw [Summable.tsum_finsetSum fun I _ ↦ (hs I).mul_left _]
        exact sum_congr rfl fun I _ ↦ tsum_mul_left.symm
    _ ≤ ∑' n, (if n = 0 then 0 else 1 / k * q ^ n) := by
        have hg : Summable fun n ↦ (if n = 0 then 0 else 1 / (k : ℝ) * q ^ n) :=
          ((summable_geometric_of_lt_one hq0 (by linarith)).mul_left (1 / (k : ℝ))).of_nonneg_of_le
            (fun n ↦ by split_ifs <;> positivity) fun n ↦ by
              split_ifs
              · positivity
              · exact le_rfl
        refine (summable_sum fun I _ ↦ (hs I).mul_left _).tsum_le_tsum (fun n ↦ ?_) hg
        split_ifs with hn
        · refine le_of_eq (sum_eq_zero fun I _ ↦ ?_)
          rw [hn, partNorm_zero h hch hc, mul_zero, mul_zero]
        · calc _ = 2 * (lam * ρ) ^ n * ∑ I with e ∈ coverSites S I,
                partNorm σ ε A c I n * w I := by
                rw [mul_sum]
                exact sum_congr rfl fun I _ ↦ by ring
            _ ≤ 2 * (lam * ρ) ^ n * (1 / (2 * k) * (N * Real.exp (β * k)) ^ n) := by
                gcongr
                exact sum_partNorm_cover_le h hch hc hN1 hN hβ0 e n
            _ = _ := by
                rw [hβk, hqdef, mul_assoc (lam * ρ), mul_pow (lam * ρ)]
                field_simp
    _ = 1 / k * (q / (1 - q)) := by
        have hg := (hasSum_geometric_of_lt_one hq0 (by linarith : q < 1)).mul_left (q / (k : ℝ))
        have h1 : Summable fun n ↦ (if n = 0 then 0 else 1 / (k : ℝ) * q ^ n) :=
          (summable_nat_add_iff 1).1 (hg.summable.congr fun n ↦ by
            rw [ite_eq_right (Nat.succ_ne_zero n), pow_succ]
            ring)
        rw [h1.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
        have h2 : ∀ n, (if n + 1 = 0 then 0 else 1 / (k : ℝ) * q ^ (n + 1)) = q / k * q ^ n :=
          fun n ↦ by
            rw [ite_eq_right (Nat.succ_ne_zero n), pow_succ]
            ring
        simp_rw [h2]
        rw [hg.tsum_eq]
        field_simp
    _ ≤ β := by
        have h1 : q / (1 - q) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        calc _ ≤ 1 / (k : ℝ) * (1 / 2) := by gcongr
          _ = β := by rw [hβ]; field_simp

omit h hch hc in
variable (σ ε A c ρ M) in
/-- The polymers as elements of the algebra of the creation operators. -/
def polymerElem (γ : Finset E × ℕ) : CreationAlgebra σ :=
  CreationAlgebra.of σ (polymerFun σ ε A c ρ M γ)

omit h hch hc in
variable (S) in
/-- The sites of a polymer: those of its cover. -/
abbrev polymerSites (γ : Finset E × ℕ) : Finset E := coverSites S γ.1

omit h hch hc in
open Classical in
variable (S σ ε A c ρ M) in
/-- **The truncated dressed vacuum**: the families of polymers all of whose clusters have order at
most `M`. -/
def truncatedVacuum : Config X → ℂ :=
  CreationAlgebra.vec σ (∑ F ∈ (polymers S M).powerset with
    HasSmallClusters (polymerSites S) Prod.snd M F, ∏ γ ∈ F, polymerElem σ ε A c ρ M γ)

theorem snd_le_of_mem_polymers {γ : Finset E × ℕ} (hγ : γ ∈ polymers S M) : γ.2 ≤ M + 1 :=
  Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 hγ).1).2)

theorem opSeminorm_polymerElem_le (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (γ : Finset E × ℕ) :
    CreationAlgebra.opSeminorm σ (polymerElem σ ε A c ρ M γ) ≤
      ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M γ)‖ := by
  refine (CreationAlgebra.opSeminorm_of_le
    (isCentralFun_polymerFun h hch hc hρ0 hρ γ)).trans (le_of_eq ?_)
  exact excNorm_eq _ o fun x hx ↦ (ite_ne_right_iff.1 hx).1

open Classical in
/-- **The error of the truncation.** Let `N ≥ 1` bound the number of sites that are in a common term
with a given site, and let `lam ρ N e^{1/2} ≤ 1/3`, `lam ≥ 1`. The truncation of the dressed vacuum
`Ω` at the couplings `ρ c` to clusters of order at most `M` has the relative error
`exp((e^{1/(2k)} - 1) |E| / lam^{M+1}) - 1` in `ℓ²`. -/
theorem norm_truncatedVacuum_sub_le {N : ℕ} (hN1 : 1 ≤ N)
    (hN : ∀ e, (univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ N) (hρ0 : 0 ≤ ρ)
    (hlam : 1 ≤ lam) (hq : lam * ρ * N * Real.exp (1 / 2) ≤ 1 / 3) :
    ‖WithLp.toLp 2 (truncatedVacuum S σ ε A c ρ M - WithLp.ofLp (NormedSpace.exp
        (creation σ (dressingWith σ ε A ((ρ : ℂ) • c))) (ket o)))‖ ≤
      (Real.exp (Fintype.card E * ((Real.exp (1 / (2 * k)) - 1) / lam ^ (M + 1))) - 1) *
        ‖WithLp.toLp 2 (WithLp.ofLp (NormedSpace.exp
          (creation σ (dressingWith σ ε A ((ρ : ℂ) • c))) (ket o)))‖ := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hρ : ρ < 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    calc ρ = 1 * ρ * 1 * 1 := by ring
      _ ≤ lam * ρ * N * Real.exp (1 / 2) := by gcongr
      _ < 1 := by linarith
  set τ := polymerElem σ ε A c ρ M
  set s := polymers S M
  have hτ : ∀ γ ∈ s, τ γ ^ 2 = 0 := fun γ hγ ↦
    of_polymerFun_sq h hch hc hρ0 hρ (snd_le_of_mem_polymers h hch hc hγ)
  obtain ⟨G, hG, hG1⟩ := exists_mul_eq_truncated_sum (CreationAlgebra.opSeminorm σ)
    CreationAlgebra.opSeminorm_one_le hτ (polymerSites S) Prod.snd M
  have hΩ : WithLp.ofLp (NormedSpace.exp (creation σ
      (dressingWith σ ε A ((ρ : ℂ) • c))) (ket o)) =
        CreationAlgebra.vec σ (∏ γ ∈ s, (1 + τ γ)) := by
    rw [← sum_polymerFun (M := M) h hch hc hρ0 hρ, CreationAlgebra.exp_sum_eq_prod _ _
      (fun γ _ ↦ isCentralFun_polymerFun h hch hc hρ0 hρ γ) hτ]
    rfl
  have h1 : truncatedVacuum S σ ε A c ρ M - CreationAlgebra.vec σ (∏ γ ∈ s, (1 + τ γ)) =
      CreationAlgebra.vec σ ((G - 1) * ∏ γ ∈ s, (1 + τ γ)) := by
    rw [sub_eq_iff_eq_add, ← CreationAlgebra.vec_add, truncatedVacuum, hG]
    congr 1
    ring
  rw [hΩ, h1]
  refine (CreationAlgebra.norm_vec_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hG1.trans ?_) (norm_nonneg _))
  refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
  -- The sum over the large clusters.
  set ν := CreationAlgebra.opSeminorm σ
  set u : Finset E × ℕ → ℝ := fun γ ↦
    2 * ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M γ)‖ * lam ^ γ.2 with hu
  have hu0 : ∀ γ, 0 ≤ u γ := fun γ ↦ by positivity
  have h2 := sum_connected_prod_le (J := polymerSites S) (s := s) (v := u) (β := 1 / (2 * k))
    (fun γ _ ↦ hu0 γ) (sum_polymers_le h hch hc hN1 hN hρ0 hlam hq)
  have h3 : ∀ C ∈ s.powerset.filter (fun C ↦ IsConnectedFamily (polymerSites S) C ∧
      M < ∑ γ ∈ C, γ.2), ∏ γ ∈ C, 2 * ν (τ γ) ≤
        ∑ e, if e ∈ C.biUnion (polymerSites S) then (∏ γ ∈ C, u γ) / lam ^ (M + 1) else 0 := by
    intro C hC
    obtain ⟨hCs, hC1, hC2⟩ := mem_filter.1 hC
    rw [mem_powerset] at hCs
    obtain ⟨γ, hγ⟩ := hC1.1
    obtain ⟨e, he⟩ := (mem_filter.1 (hCs hγ)).2
    have h4 : 0 ≤ (∏ γ ∈ C, u γ) / lam ^ (M + 1) :=
      div_nonneg (prod_nonneg fun γ _ ↦ hu0 γ) (by positivity)
    refine le_trans ?_ (single_le_sum (f := fun e ↦ if e ∈ C.biUnion (polymerSites S) then
      (∏ γ ∈ C, u γ) / lam ^ (M + 1) else 0) (fun e _ ↦ ?_) (mem_univ e))
    · rw [ite_eq_left (mem_biUnion.2 ⟨γ, hγ, he⟩), le_div_iff₀ (by positivity)]
      calc _ ≤ (∏ γ ∈ C, 2 * ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M γ)‖) *
            lam ^ ∑ γ ∈ C, γ.2 := by
            have h5 : ∏ γ ∈ C, 2 * ν (τ γ) ≤
                ∏ γ ∈ C, 2 * ‖WithLp.toLp 2 (polymerFun σ ε A c ρ M γ)‖ :=
              prod_le_prod₀ (fun γ _ ↦ mul_nonneg zero_le_two (apply_nonneg ν _)) fun γ _ ↦
                mul_le_mul_of_nonneg_left (opSeminorm_polymerElem_le h hch hc hρ0 hρ γ) zero_le_two
            refine mul_le_mul h5 (pow_le_pow_right₀ hlam hC2) (by positivity) ?_
            exact prod_nonneg fun γ _ ↦ by positivity
        _ = ∏ γ ∈ C, u γ := by rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    · split_ifs
      · exact h4
      · exact le_rfl
  calc _ ≤ ∑ C ∈ s.powerset with IsConnectedFamily (polymerSites S) C ∧ M < ∑ γ ∈ C, γ.2,
        ∑ e, if e ∈ C.biUnion (polymerSites S) then (∏ γ ∈ C, u γ) / lam ^ (M + 1) else 0 :=
        sum_le_sum h3
    _ = ∑ e, ∑ C ∈ s.powerset with IsConnectedFamily (polymerSites S) C ∧ M < ∑ γ ∈ C, γ.2,
        if e ∈ C.biUnion (polymerSites S) then (∏ γ ∈ C, u γ) / lam ^ (M + 1) else 0 := sum_comm
    _ ≤ ∑ _e : E, (Real.exp (1 / (2 * k)) - 1) / lam ^ (M + 1) := by
        refine sum_le_sum fun e _ ↦ ?_
        rw [← sum_filter, ← sum_div]
        refine div_le_div_of_nonneg_right (le_trans ?_ (h2 e)) (by positivity)
        refine sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_) fun C _ _ ↦
          prod_nonneg fun γ _ ↦ hu0 γ
        obtain ⟨h5, h6⟩ := mem_filter.1 hC
        obtain ⟨h7, h8, -⟩ := mem_filter.1 h5
        exact mem_filter.2 ⟨h7, h8, h6⟩
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### The clusters -/

omit h hch hc in
open Classical in
variable (S σ ε A c ρ M) in
/-- **The creation operator of the clusters** with the sites `J`: the sum of the products of
polymers over the clusters of order at most `M` with these sites. -/
def clusterElem (J : Finset E) : CreationAlgebra σ :=
  ∑ C ∈ (smallClusters (polymerSites S) Prod.snd M (polymers S M)).filter
    fun C ↦ sitesOf (polymerSites S) C = J, ∏ γ ∈ C, polymerElem σ ε A c ρ M γ

omit h hch hc in
variable (S σ ε A c ρ M) in
/-- **The function of the clusters** with the sites `J`: the vector of their creation operator. -/
def clusterFun (J : Finset E) : Config X → ℂ :=
  CreationAlgebra.vec σ (clusterElem S σ ε A c ρ M J)

omit h hch hc in
open Classical in
variable (S M) in
/-- The sets of sites of the clusters of order at most `M`. -/
def clusterSets : Finset (Finset E) :=
  (smallClusters (polymerSites S) Prod.snd M (polymers S M)).image (sitesOf (polymerSites S))

/-- The function of a polymer is excited in its sites. -/
theorem excited_subset_polymerSites (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {γ : Finset E × ℕ}
    (hγ : γ.2 ≤ M + 1) {x : Config X} (hx : polymerFun σ ε A c ρ M γ x ≠ 0) :
    excited o x ⊆ polymerSites S γ := by
  rw [(ite_ne_right_iff.1 hx).1]
  exact (nonempty_of_polymerFun_ne_zero h hch hc hρ0 hρ hγ (Function.ne_iff.2 ⟨x, hx⟩)).2.1.2

/-- The vector of a product of polymers is excited in their sites. -/
theorem excited_subset_sitesOf (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {C : Finset (Finset E × ℕ)}
    (hC : ∀ γ ∈ C, γ.2 ≤ M + 1) {x : Config X}
    (hx : CreationAlgebra.vec σ (∏ γ ∈ C, polymerElem σ ε A c ρ M γ) x ≠ 0) :
    excited o x ⊆ sitesOf (polymerSites S) C := by
  refine CreationAlgebra.vec_prod_induction
    (P := fun C x ↦ excited o x ⊆ sitesOf (polymerSites S) C) ?_ ?_ hx
  · rw [(excited_eq_empty_iff o).2 rfl]
    exact empty_subset _
  · intro F _ γ hγ _ x y _ hx hy e he
    rw [polymerElem, CreationAlgebra.vec_of (isCentralFun_polymerFun h hch hc hρ0 hρ _)] at hx
    rw [sitesOf, biUnion_insert]
    rw [mem_excited, join] at he
    split_ifs at he with h1
    · exact mem_union_right _ (hy ((mem_excited o).2 he))
    · exact mem_union_left _ (excited_subset_polymerSites h hch hc hρ0 hρ (hC γ hγ) hx
        ((mem_excited o).2 h1))

/-- The function of the clusters with the sites `J` is excited in `J`. -/
theorem excited_subset_of_clusterFun_ne_zero (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {J : Finset E}
    {x : Config X} (hx : clusterFun S σ ε A c ρ M J x ≠ 0) : excited o x ⊆ J := by
  classical
  rw [clusterFun, clusterElem, CreationAlgebra.vec_sum, Finset.sum_apply] at hx
  obtain ⟨C, hC, hCx⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hC1, rfl⟩ := mem_filter.1 hC
  exact excited_subset_sitesOf h hch hc hρ0 hρ (fun γ hγ ↦
    snd_le_of_mem_polymers h hch hc ((mem_smallClusters.1 hC1).1 hγ)) hCx

open Classical in
omit h hch hc in
/-- **The truncated dressed vacuum in the creation algebra**: the sum over the sets of pairwise
disjoint sets of sites of the products of the creation operators of the clusters. -/
theorem truncatedVacuum_eq_vec : truncatedVacuum S σ ε A c ρ M =
    CreationAlgebra.vec σ (∑ 𝒥 ∈ (clusterSets S M).powerset.filter
      fun 𝒥 : Finset (Finset E) ↦ (𝒥 : Set (Finset E)).PairwiseDisjoint id,
        ∏ J ∈ 𝒥, clusterElem S σ ε A c ρ M J) := by
  have hJ : ∀ γ ∈ polymers S M, (polymerSites S γ).Nonempty := fun γ hγ ↦ (mem_filter.1 hγ).2
  have h1 := sum_hasSmallClusters_prod_components (m := Prod.snd) (M := M) hJ
    (fun _ ↦ (1 : CreationAlgebra σ)) fun C ↦ ∏ γ ∈ C, polymerElem σ ε A c ρ M γ
  rw [truncatedVacuum]
  congr 1
  simp only [one_mul] at h1
  refine (sum_congr rfl fun F _ ↦ ?_).trans h1
  conv_lhs => rw [← biUnion_components (polymerSites S) F]
  exact prod_biUnion (pairwiseDisjoint_components _ F)

open Classical in
/-- **The truncated dressed vacuum is a sum over disjoint clusters.** The factor
`LGT.ProductVacuum.CreationAlgebra.familyFactor` of the order of the clusters is one for bosons and
spins. -/
theorem truncatedVacuum_eq (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (x : Config X) :
    truncatedVacuum S σ ε A c ρ M x =
      ∑ 𝒥 ∈ (clusterSets S M).powerset.filter
        fun 𝒥 : Finset (Finset E) ↦ (𝒥 : Set (Finset E)).PairwiseDisjoint id,
          (if excited o x ⊆ 𝒥.biUnion id then CreationAlgebra.familyFactor σ id 𝒥 x else 0) *
            ∏ J ∈ 𝒥, clusterFun S σ ε A c ρ M J (keep o J x) := by
  rw [truncatedVacuum_eq_vec, CreationAlgebra.vec_sum, Finset.sum_apply]
  refine sum_congr rfl fun 𝒥 h𝒥 ↦ ?_
  rw [CreationAlgebra.vec_prod_of_pairwiseDisjoint (J := id)
    (a := clusterElem S σ ε A c ρ M) (mem_filter.1 h𝒥).2 fun J _ y hy ↦
    excited_subset_of_clusterFun_ne_zero h hch hc hρ0 hρ hy, ite_zero_mul]
  rfl

omit h hch hc in
theorem nonempty_of_mem_clusterSets {J : Finset E} (hJ : J ∈ clusterSets S M) : J.Nonempty := by
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hJ
  obtain ⟨h1, h2, -⟩ := mem_smallClusters.1 hC
  obtain ⟨γ, hγ⟩ := h2.1
  exact (mem_filter.1 (h1 hγ)).2.mono (subset_biUnion_of_mem (polymerSites S) hγ)

/-- **The function of the clusters with the sites `J`** vanishes unless `J` is the union of the
supports of a connected set of at most `M` terms, and on the configurations with excitations outside
`J`. A height that vanishes at the vacuum and is at most `r n` in the order `n` of the dressing is
at most `r M`. -/
theorem clusterFun_ne_zero (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {J : Finset E} {y : Config X}
    (hy : clusterFun S σ ε A c ρ M J y ≠ 0) :
    (∃ Q : Finset ι, IsConnectedFamily S Q ∧ Q.card ≤ M ∧ J = Q.biUnion S) ∧ excited o y ⊆ J ∧
      ∀ (ht : ∀ e, X e → ℕ) (r : ℕ), (∀ e, ht e (o e) = 0) →
        (∀ n x, dressingCoeff σ ε A c n x ≠ 0 → ∑ e, ht e (x e) ≤ r * n) →
          ∑ e, ht e (y e) ≤ r * M := by
  classical
  rw [clusterFun, clusterElem, CreationAlgebra.vec_sum, Finset.sum_apply] at hy
  obtain ⟨C, hC, hCy⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hC1, rfl⟩ := mem_filter.1 hC
  obtain ⟨hCs, hCc, hCM⟩ := mem_smallClusters.1 hC1
  have hle : ∀ γ ∈ C, γ.2 ≤ M := fun γ hγ ↦
    (single_le_sum (f := fun γ : Finset E × ℕ ↦ γ.2) (fun _ _ ↦ Nat.zero_le _) hγ).trans hCM
  have hne : ∀ γ ∈ C, polymerFun σ ε A c ρ M γ ≠ 0 := fun γ hγ h0 ↦ by
    refine hCy ?_
    have h1 : ∏ γ ∈ C, polymerElem σ ε A c ρ M γ = 0 := prod_eq_zero hγ (by
      rw [polymerElem, h0, CreationAlgebra.of_zero])
    rw [h1, CreationAlgebra.vec, map_zero]
    rfl
  have hcov := fun γ hγ ↦ nonempty_of_polymerFun_ne_zero h hch hc hρ0 hρ
    ((hle γ hγ).trans (Nat.le_succ M)) (hne γ hγ)
  refine ⟨⟨C.biUnion fun γ ↦ coverSet S γ.1, ?_, ?_, ?_⟩, ?_, fun ht r h0 hr ↦ ?_⟩
  · exact isConnectedFamily_biUnion_coverSet hCc fun γ hγ ↦ (hcov γ hγ).2.1.1
  · exact (card_biUnion_le.trans (sum_le_sum fun γ hγ ↦ (hcov γ hγ).2.2 (hle γ hγ))).trans hCM
  · rw [biUnion_biUnion]
    rfl
  · exact excited_subset_sitesOf h hch hc hρ0 hρ (fun γ hγ ↦ (hle γ hγ).trans (Nat.le_succ M)) hCy
  · refine le_trans ?_ (Nat.mul_le_mul_left r hCM)
    refine CreationAlgebra.vec_prod_induction
      (P := fun C y ↦ ∑ e, ht e (y e) ≤ r * ∑ γ ∈ C, γ.2) ?_ ?_ hCy
    · simp [h0]
    · intro F _ γ hγ hγF x y hxy hx hy
      rw [polymerElem, CreationAlgebra.vec_of (isCentralFun_polymerFun h hch hc hρ0 hρ _)] at hx
      have h1 : dressingCoeff σ ε A c γ.2 x ≠ 0 := fun h1 ↦
        (ite_ne_right_iff.1 hx).2 (by
          rw [orderPart, ite_eq_left (hle γ hγ), Pi.smul_apply, h1, smul_zero])
      rw [sum_insert hγF, mul_add]
      refine le_trans ?_ (add_le_add (hr _ x h1) hy)
      rw [← sum_add_distrib]
      refine sum_le_sum fun e _ ↦ ?_
      rw [join]
      split_ifs
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right _ _

/-- **The heights of the truncated vacuum**: a height that vanishes at the vacuum and whose sum is
at most `r n` in the order `n` of the dressing is at most `r M` at every site. -/
theorem height_le_of_truncatedVacuum_ne_zero (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {ht : ∀ e, X e → ℕ}
    {r : ℕ} (h0 : ∀ e, ht e (o e) = 0)
    (hr : ∀ n x, dressingCoeff σ ε A c n x ≠ 0 → ∑ e, ht e (x e) ≤ r * n) {x : Config X}
    (hx : truncatedVacuum S σ ε A c ρ M x ≠ 0) (e : E) : ht e (x e) ≤ r * M := by
  classical
  rw [truncatedVacuum_eq h hch hc hρ0 hρ] at hx
  obtain ⟨𝒥, -, h𝒥⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h1 := (ite_ne_right_iff.1 (left_ne_zero_of_mul h𝒥)).1
  by_cases he : x e = o e
  · rw [he, h0]
    exact Nat.zero_le _
  · obtain ⟨J, hJ, heJ⟩ := mem_biUnion.1 (h1 ((mem_excited o).2 he))
    have h2 := prod_ne_zero_iff.1 (right_ne_zero_of_mul h𝒥) J hJ
    have h3 := (clusterFun_ne_zero h hch hc hρ0 hρ h2).2.2 ht r h0 hr
    refine le_trans ?_ ((single_le_sum (f := fun e ↦ ht e (keep o J x e))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ e)).trans h3)
    rw [keep, ite_eq_left (show e ∈ J from heJ)]

/-- **The function of the clusters is neutral.** For fermions the clusters have an even parity. -/
theorem clusterFun_eq_zero_of_charge (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {J : Finset E} {y : Config X}
    (hy : χ y ≠ 0) : clusterFun S σ ε A c ρ M J y = 0 := by
  classical
  by_contra h0
  rw [clusterFun, clusterElem, CreationAlgebra.vec_sum, Finset.sum_apply] at h0
  obtain ⟨C, -, hCy⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine hy (CreationAlgebra.vec_prod_induction (P := fun _ y ↦ χ y = 0) ?_ ?_ hCy)
  · have h1 := hch.join_eq o o fun _ ↦ .inl rfl
    rwa [join_vacuum, left_eq_add] at h1
  · intro F _ γ _ _ x y hxy hx hy
    rw [polymerElem, CreationAlgebra.vec_of (isCentralFun_polymerFun h hch hc hρ0 hρ _)] at hx
    rw [hch.join_eq x y hxy, hy, add_zero]
    exact not_not.1 fun h1 ↦ hx (polymerFun_eq_zero_of_charge h hch hc hρ0 hρ γ h1)

end Polymers

end ProductVacuum

end LGT

end
