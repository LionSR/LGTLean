/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StringOscillation
import LGTLean.Reduction.StripStringAmplitude
import LGTLean.Reduction.TwoLevelSupersolution

/-!
# The oscillation of a string of fermions with any number of colours

The theorems of `LGT.StringBreaking.IsModel` on all times for the chains of Young diagrams between
two static charges.

* `LGT.StripString.exists_rabi`: the formula of Rabi near the resonance.
* `LGT.StripString.splitting_le`: **the upper bound of the frequency**, `M (7 N θ / M)^k` with
  `k = 2 m + 1`. The chains are grouped into fibres by their numbers of quarks. In a fibre only the
  norm is compared, with the bound `LGT.StripString.amplitude`, and a hop has the norm at most `N`
  between two fibres. The broken string is separated from the other chains with the same numbers,
  which exist for `N ≥ 3` and have flux on all links (`LGT.StripString.electric_ge_of_quarksAt`).
* `LGT.StripString.exists_oscillation`: at the resonance the string breaks and forms again, with a
  frequency that is known up to a factor `C^k`, `C` depending on `N` and the ratio of the largest
  and the smallest hopping amplitude.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

namespace LGT

namespace StripString

open StripPaths TwoLevel ArcWeight

noncomputable section

variable {N m : ℕ}

/-! ### The hops between chains with given numbers of quarks -/

/-- A hop changes the numbers of quarks at the two ends of its link by one. -/
theorem quarksAt_of_hopMatrix {v : ℕ} (hv : 1 ≤ v) {x y : Chains N m}
    (h : hopMatrix N (2 * m + 4) (m + 2) v y x ≠ 0) :
    (v % 2 = 1 → quarksAt x.val = bump (v - 1) (quarksAt y.val)) ∧
      (v % 2 = 0 → quarksAt y.val = bump (v - 1) (quarksAt x.val)) := by
  have h1 : ∀ u, (#(y.val u) : ℤ) = #(x.val u) + (if u = v then 1 else 0) -
      if u = v + 1 then 1 else 0 := fun u ↦ by exact_mod_cast card_of_hopMatrix h u
  constructor <;>
  · intro hv2
    funext p
    have h2 := h1 (p + 1)
    have h3 := card_le y.val (p + 1)
    have h4 := card_le x.val (p + 1)
    simp only [bump, quarksAt, quarks]
    split_ifs at h2 ⊢ <;> omega

theorem drop_bump (e : ℕ) (q : ℕ → ℕ) : drop e (bump e q) = q := by
  funext p
  rw [drop, bump]
  omega

variable [NeZero N]

open scoped Classical in
/-- A block of a hop, on vectors whose norm is bounded for given numbers of quarks. -/
theorem sum_block_le {K : Matrix (Chains N m) (Chains N m) ℝ}
    (hK : ∀ f : Chains N m → ℝ, ∑ y, (∑ x, K y x * f x) ^ 2 ≤ N ^ 2 * ∑ x, f x ^ 2)
    {s : Finset (sector N m)} {T : ℕ → ℕ}
    (hT : ∀ x ∈ s, ∀ z : sector N m, K x.val z.val ≠ 0 → quarksAt z.val.val = T)
    {y : sector N m → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hy : ∑ z with quarksAt z.val.val = T, y z ^ 2 ≤ A ^ 2) (u : sector N m → ℝ) :
    ∑ x ∈ s, u x * ∑ z : sector N m, K x.val z.val * y z ≤ √(∑ x ∈ s, u x ^ 2) * (N * A) := by
  classical
  set g : Chains N m → ℝ := fun z ↦ if hz : z ∈ sector N m then
    (if quarksAt z.val = T then y ⟨z, hz⟩ else 0) else 0 with hg
  have hgz : ∀ z : sector N m, g z.val = if quarksAt z.val.val = T then y z else 0 :=
    fun z ↦ dite_eq_left z.property
  have hsum : ∀ G : Chains N m → ℝ, (∀ z, z ∉ sector N m → G z = 0) →
      ∑ z, G z = ∑ z : sector N m, G z.val := fun G hG ↦ by
    rw [← sum_subset (subset_univ (univ.filter (· ∈ sector N m))) fun z _ hz ↦
      hG z fun h ↦ hz (mem_filter.2 ⟨mem_univ z, h⟩)]
    exact sum_subtype _ (fun z ↦ by simp) G
  have hg0 : ∀ z, z ∉ sector N m → g z = 0 := fun z hz ↦ dite_eq_right hz
  have h1 : ∀ x ∈ s, ∑ z : sector N m, K x.val z.val * y z = ∑ z, K x.val z * g z :=
    fun x hx ↦ by
      rw [hsum _ fun z hz ↦ by rw [hg0 z hz, mul_zero]]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [hgz]
      by_cases h2 : K x.val z.val = 0
      · rw [h2, zero_mul, zero_mul]
      · rw [ite_eq_left (hT x hx z h2)]
  have h2 : ∑ z, g z ^ 2 ≤ A ^ 2 := by
    rw [hsum _ fun z hz ↦ by rw [hg0 z hz, zero_pow two_ne_zero]]
    refine le_trans (le_of_eq ?_) hy
    rw [sum_filter]
    exact sum_congr rfl fun z _ ↦ by rw [hgz]; split_ifs <;> simp
  have h3 : ∑ x ∈ s, (∑ z, K x.val z * g z) ^ 2 ≤ (N * A) ^ 2 := by
    calc _ ≤ ∑ x : sector N m, (∑ z, K x.val z * g z) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ x, (∑ z, K x z * g z) ^ 2 := by
          rw [← sum_subtype (univ.filter (· ∈ sector N m)) (fun z ↦ by simp)
            fun x ↦ (∑ z, K x z * g z) ^ 2]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ N ^ 2 * A ^ 2 := (hK g).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  rw [sum_congr rfl fun x hx ↦ by rw [h1 x hx]]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.sqrt_le_iff.2 ⟨by positivity, h3⟩

/-! ### The supersolution -/

variable {L a θ : ℝ}

open Classical in
/-- The fibre of a chain: its numbers of quarks, and whether it is the broken string. For `N ≥ 3`
other chains have the same numbers as the broken string, with flux on all links. -/
def fibre (x : sector N m) : (ℕ → ℕ) × Prop :=
  (quarksAt x.val.val, x = sectorStep N m (2 * m + 1))

open Classical in
/-- The bound of the norm in a fibre. The numbers of the broken string belong to two fibres. -/
def fibreBound (N m : ℕ) [NeZero N] (L a θ : ℝ) (n : (ℕ → ℕ) × Prop) : ℝ :=
  if n.1 = quarksAt (step N m (2 * m + 1)).val then amplitude m L a θ n.1 / 2
    else amplitude m L a θ n.1

theorem quarksAt_string {p : ℕ} (hp : p < 2 * m + 2) : quarksAt (step N m 0).val p = 0 :=
  quarks_string (by omega) (by omega)

theorem quarksAt_broken {p : ℕ} (hp : p < 2 * m + 2) :
    quarksAt (step N m (2 * m + 1)).val p = if p = 0 ∨ p = 2 * m + 1 then 1 else 0 := by
  rw [quarksAt, quarks_step le_rfl (by omega) (by omega)]
  exact ite_congr (propext (by omega)) (fun _ ↦ rfl) fun _ ↦ rfl

theorem amplitude_string : amplitude m L a θ (quarksAt (step N m 0).val) = 1 := by
  have h1 : evens m (quarksAt (step N m 0).val) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    obtain ⟨g1, g2⟩ := mem_evens.1 hx
    rw [quarksAt_string (by omega)] at g2
    omega
  have h2 : odds m (quarksAt (step N m 0).val) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    obtain ⟨g1, g2⟩ := mem_odds.1 hx
    rw [quarksAt_string (by omega)] at g2
    omega
  rw [amplitude, h1, h2, matchingSum_empty]

theorem evens_broken : evens m (quarksAt (step N m (2 * m + 1)).val) = {⟨0, 0⟩} := by
  ext ⟨i, c⟩
  rw [mem_evens, mem_singleton]
  simp only [Sigma.mk.injEq, heq_eq_eq]
  constructor
  · rintro ⟨g1, g2⟩
    rw [quarksAt_broken (by omega)] at g2
    by_cases g3 : i = 0
    · rw [ite_eq_left (by omega)] at g2
      omega
    · rw [ite_eq_right (by omega)] at g2
      omega
  · rintro ⟨rfl, rfl⟩
    rw [quarksAt_broken (by omega), ite_eq_left (by omega)]
    omega

theorem odds_broken : odds m (quarksAt (step N m (2 * m + 1)).val) = {⟨m, 0⟩} := by
  ext ⟨i, c⟩
  rw [mem_odds, mem_singleton]
  simp only [Sigma.mk.injEq, heq_eq_eq]
  constructor
  · rintro ⟨g1, g2⟩
    rw [quarksAt_broken (by omega)] at g2
    by_cases g3 : i = m
    · rw [ite_eq_left (by omega)] at g2
      omega
    · rw [ite_eq_right (by omega)] at g2
      omega
  · rintro ⟨rfl, rfl⟩
    rw [quarksAt_broken (by omega), ite_eq_left (by omega)]
    omega

theorem amplitude_broken :
    amplitude m L a θ (quarksAt (step N m (2 * m + 1)).val) = weight m L a θ m := by
  rw [amplitude, evens_broken, odds_broken, matchingSum_singleton, pairWeight, arc, len]
  congr 1
  simp only
  omega

/-- The chains with the numbers of the broken string need at most half of the masses. -/
theorem inflow_broken_le (h : IsNear m L a θ) :
    θ * inflow m L a θ (quarksAt (step N m (2 * m + 1)).val) ≤
      L / 2 * amplitude m L a θ (quarksAt (step N m (2 * m + 1)).val) := by
  refine (inflow_le h _).trans ?_
  rw [amplitude, matchingSum, mul_sum]
  refine sum_le_sum fun π hπ ↦ ?_
  have hπ := mem_matchings.1 hπ
  have h2 : #π = 1 := by rw [hπ.card_eq, evens_broken, card_singleton]
  have h3 : ∑ p ∈ π, (2 / 5 * cost m L a (len (2 * p.1.1) (2 * p.2.1 + 1) / 2) + a / 25) ≤
      #π * (2 / 5 * L + a / 25) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ ↦ by
      linarith [h.cost_le (len (2 * p.1.1) (2 * p.2.1 + 1) / 2)]
  rw [h2, Nat.cast_one, one_mul] at h3
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p _ ↦ (h.pairWeight_pos _ _).le)
  rw [demand]
  linarith [h.mass_ge, h.pos]

/-- **The other chains with the numbers of the broken string** have flux on all links. -/
theorem electric_ge_of_quarksAt (hN : 2 ≤ N) {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : a * boxEnergy N = a₀)
    {x : sector N m} (hx : quarksAt x.val.val = quarksAt (step N m (2 * m + 1)).val)
    (hx' : x ≠ sectorStep N m (2 * m + 1)) : (2 * m + 1 : ℕ) * a₀ ≤ electric m a x.val.val := by
  have h1 : quarkNumber m x.val.val = 2 := by
    refine Eq.trans ?_ (quarkNumber_broken (N := N) (m := m))
    refine sum_congr rfl fun v hv ↦ ?_
    have := congrFun hx (v - 1)
    rwa [quarksAt, quarksAt, Nat.sub_add_cancel (mem_Ico.1 hv).1] at this
  have h2 : ¬∀ v ∈ Ico 2 (2 * m + 3), ∀ r s, count x.val.val v r = count x.val.val v s :=
    fun h ↦ hx' (Subtype.ext (eq_broken hN x.property h1 h))
  -- the full and the empty sites do not change the diagram
  have h3 : ∀ v, 2 ≤ v → v < 2 * m + 2 →
      ((∀ r s, count x.val.val (v + 1) r = count x.val.val (v + 1) s) ↔
        ∀ r s, count x.val.val v r = count x.val.val v s) := fun v hv hv' ↦ by
    have h4 : quarks x.val.val v = 0 := by
      have h5 := congrFun hx (v - 1)
      rw [quarksAt_broken (by omega), ite_eq_right (by omega), quarksAt,
        Nat.sub_add_cancel (by omega)] at h5
      exact h5
    have h5 := eq_fill h4
    have h6 : ∀ r s, (if r ∈ x.val.val v then (1 : ℤ) else 0) = if s ∈ x.val.val v then 1 else 0 :=
      fun r s ↦ by
        rw [h5, fill]
        split_ifs <;> simp_all
    constructor <;> intro h r s <;> have h7 := h r s <;> have h8 := h6 r s
    · rw [count_succ, count_succ] at h7
      linarith
    · rw [count_succ, count_succ, h7, h8]
  have h4 : ∀ n, n ≤ 2 * m → ((∀ r s, count x.val.val (n + 2) r = count x.val.val (n + 2) s) ↔
      ∀ r s, count x.val.val 2 r = count x.val.val 2 s) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ Iff.rfl
    | succ n ih =>
      intro hn
      rw [← ih (by omega), ← h3 (n + 2) (by omega) (by omega)]
  have h5 : ∀ v ∈ Ico 2 (2 * m + 3), a₀ ≤ a * linkEnergy N (count x.val.val v) := fun v hv ↦ by
    rw [← ha₀]
    refine mul_le_mul_of_nonneg_left (linkEnergy_ge (count_antitone (x.val.property.anti v)) ?_) ha
    by_contra h6
    push Not at h6
    have hv := mem_Ico.1 hv
    refine h2 fun u hu ↦ ?_
    have hu := mem_Ico.1 hu
    have h7 := h4 (v - 2) (by omega)
    have h8 := h4 (u - 2) (by omega)
    rw [Nat.sub_add_cancel hv.1] at h7
    rw [Nat.sub_add_cancel hu.1] at h8
    exact h8.2 (h7.1 h6)
  have h6 := card_nsmul_le_sum _ _ _ h5
  rw [Nat.card_Ico, nsmul_eq_mul, show 2 * m + 3 - 2 = 2 * m + 1 by omega] at h6
  exact h6

/-- The numbers of quarks between the static charges determine the function. -/
theorem quarksAt_ext {x y : Chains N m} (hx : x ∈ sector N m) (hy : y ∈ sector N m)
    (h : ∀ p < 2 * m + 2, quarksAt x.val p = quarksAt y.val p) :
    quarksAt x.val = quarksAt y.val := by
  funext p
  rcases Nat.lt_or_ge p (2 * m + 2) with hp | hp
  · exact h p hp
  · rw [quarksAt, quarksAt, quarks, quarks,
      show x.val (p + 1) = y.val (p + 1) from
        (mem_sector_iff.1 hx _ (.inr (by omega))).trans
          (mem_sector_iff.1 hy _ (.inr (by omega))).symm]

/-- A matching with a single pair at the two ends belongs to the numbers of the broken string. -/
theorem quarksAt_eq_of_single {x : Chains N m} (hx : x ∈ sector N m)
    {π : Finset ((Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ)}
    (hπ : IsMatching (evens m (quarksAt x.val)) (odds m (quarksAt x.val)) π) (h1 : #π = 1)
    {c : (Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ} (hc : c ∈ π)
    (h2 : len (2 * c.1.1) (2 * c.2.1 + 1) = 2 * m + 1) :
    quarksAt x.val = quarksAt (step N m (2 * m + 1)).val := by
  have huniq : ∀ c' ∈ π, c' = c := fun c' hc' ↦ card_le_one.1 h1.le c' hc' c hc
  obtain ⟨g1, g2⟩ := hπ.mem c hc
  obtain ⟨g3, g4⟩ := mem_evens.1 g1
  obtain ⟨g5, g6⟩ := mem_odds.1 g2
  simp only [len] at h2
  have g7 : c.1.1 = 0 := by omega
  have g8 : c.2.1 = m := by omega
  rw [g7] at g4
  rw [g8] at g6
  have heven : ∀ i < m + 1, ∀ l < quarksAt x.val (2 * i), c.1 = ⟨i, l⟩ := fun i hi l hl ↦ by
    obtain ⟨j, hj⟩ := hπ.row ⟨i, l⟩ (mem_evens.2 ⟨hi, hl⟩)
    rw [← huniq _ hj]
  have hodd : ∀ i < m + 1, ∀ l < quarksAt x.val (2 * i + 1), c.2 = ⟨i, l⟩ := fun i hi l hl ↦ by
    obtain ⟨j, hj⟩ := hπ.column ⟨i, l⟩ (mem_odds.2 ⟨hi, hl⟩)
    rw [← huniq _ hj]
  refine quarksAt_ext hx (step_mem _) fun p hp ↦ ?_
  rw [quarksAt_broken hp]
  rcases Nat.mod_two_eq_zero_or_one p with g | g
  · obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i := ⟨p / 2, by omega⟩
    have e1 := heven i (by omega)
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left (.inl rfl)]
      by_contra e2
      have e3 := (e1 0 (by omega)).symm.trans (e1 1 (by omega))
      simp at e3
    · rw [ite_eq_right (by omega)]
      by_contra e2
      have e3 := congrArg Sigma.fst (e1 0 (by omega))
      simp only at e3
      omega
  · obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i + 1 := ⟨p / 2, by omega⟩
    have e1 := hodd i (by omega)
    by_cases hi : i = m
    · subst hi
      rw [ite_eq_left (.inr rfl)]
      by_contra e2
      have e3 := (e1 0 (by omega)).symm.trans (e1 1 (by omega))
      simp at e3
    · rw [ite_eq_right (by omega)]
      by_contra e2
      have e3 := congrArg Sigma.fst (e1 0 (by omega))
      simp only at e3
      omega

open scoped Classical in
/-- The norm for given numbers of quarks. -/
theorem sum_quarksAt_le (h : IsNear m L a θ) {y : sector N m → ℝ}
    (hy : ∀ n, fibreNorm fibre n y ≤ fibreBound N m L a θ n) (T : ℕ → ℕ) :
    ∑ z with quarksAt z.val.val = T, y z ^ 2 ≤ amplitude m L a θ T ^ 2 := by
  classical
  have hA := amplitude_nonneg h T
  have hsq : ∀ n, ∑ z with fibre z = n, y z ^ 2 ≤ fibreBound N m L a θ n ^ 2 := fun n ↦ by
    have h1 := hy n
    rw [fibreNorm] at h1
    exact (Real.sqrt_le_iff.1 h1).2
  by_cases hT : T = quarksAt (step N m (2 * m + 1)).val
  · have h1 := hsq (T, True)
    have h2 := hsq (T, False)
    rw [fibreBound, ite_eq_left hT] at h1 h2
    have h3 : ∑ z with quarksAt z.val.val = T, y z ^ 2 ≤
        ∑ z with fibre z = (T, True), y z ^ 2 + ∑ z with fibre z = (T, False), y z ^ 2 := by
      rw [← sum_union (disjoint_left.2 fun z hz hz' ↦ ?_)]
      · refine sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦ sq_nonneg _
        have hz := (mem_filter.1 hz).2
        rw [mem_union, mem_filter, mem_filter, fibre, Prod.mk.injEq, Prod.mk.injEq]
        by_cases h4 : z = sectorStep N m (2 * m + 1)
        · exact .inl ⟨mem_univ z, hz, eq_true h4⟩
        · exact .inr ⟨mem_univ z, hz, eq_false h4⟩
      · have g1 := (mem_filter.1 hz).2
        have g2 := (mem_filter.1 hz').2
        rw [g1, Prod.mk.injEq] at g2
        exact (g2.2 ▸ trivial : False)
    simp only at h1 h2
    nlinarith
  · have h1 := hsq (T, False)
    rw [fibreBound, ite_eq_right hT] at h1
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦ sq_nonneg _) h1
    have hz := (mem_filter.1 hz).2
    rw [mem_filter, fibre, Prod.mk.injEq]
    refine ⟨mem_univ z, hz, eq_false fun g ↦ hT ?_⟩
    rw [← hz, g]
    rfl

open scoped Classical in
/-- **The hops into the chains with given numbers of quarks.** -/
theorem sum_hops_mul_le (hB : HopBound N m) {θ₁ : ℝ} (h : IsNear m L a (N * θ₁)) {w : ℕ → ℝ}
    (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ₁) {y : sector N m → ℝ} (hy0 : ∀ x, 0 ≤ y x)
    (hy : ∀ n, fibreNorm fibre n y ≤ fibreBound N m L a (N * θ₁) n) {u : sector N m → ℝ}
    (hu : ∀ x, 0 ≤ u x) {q : ℕ → ℕ} {s : Finset (sector N m)}
    (hs : ∀ x ∈ s, quarksAt x.val.val = q) :
    ∑ x ∈ s, u x * ∑ z, hops N m w x z * y z ≤
      √(∑ x ∈ s, u x ^ 2) * (N * θ₁ * inflow m L a (N * θ₁) q) := by
  set θ := N * θ₁ with hθ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hθ₁ : 0 < θ₁ := pos_of_mul_pos_right (hθ ▸ h.hop_pos) hN0.le
  set ν := √(∑ x ∈ s, u x ^ 2) with hν
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  set D : Matrix (Chains N m) (Chains N m) ℝ → ℝ := fun K ↦
    ∑ x ∈ s, u x * ∑ z : sector N m, K x.val z.val * y z with hD
  -- one link
  have key : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 →
      D (hopMatrix N (2 * m + 4) (m + 2) v) + D (hopMatrix N (2 * m + 4) (m + 2) v).transpose ≤
        ν * (N * (amplitude m L a θ (bump (v - 1) q) +
          if 1 ≤ q (v - 1) ∧ 1 ≤ q (v - 1 + 1) then amplitude m L a θ (drop (v - 1) q) else 0)) :=
    fun v hv hv' ↦ by
      have hup : ∀ K : Matrix (Chains N m) (Chains N m) ℝ,
          (∀ f : Chains N m → ℝ, ∑ y, (∑ x, K y x * f x) ^ 2 ≤ N ^ 2 * ∑ x, f x ^ 2) →
          (∀ x z : Chains N m, K x z ≠ 0 → quarksAt z.val = bump (v - 1) (quarksAt x.val)) →
          D K ≤ ν * (N * amplitude m L a θ (bump (v - 1) q)) := fun K hK hK' ↦
        sum_block_le hK (fun x hx z hz ↦ by rw [hK' _ _ hz, hs x hx]) (amplitude_nonneg h _)
          (sum_quarksAt_le h hy _) u
      have hdown : ∀ K : Matrix (Chains N m) (Chains N m) ℝ,
          (∀ f : Chains N m → ℝ, ∑ y, (∑ x, K y x * f x) ^ 2 ≤ N ^ 2 * ∑ x, f x ^ 2) →
          (∀ x z : Chains N m, K x z ≠ 0 → quarksAt x.val = bump (v - 1) (quarksAt z.val)) →
          D K ≤ ν * (N * if 1 ≤ q (v - 1) ∧ 1 ≤ q (v - 1 + 1) then
            amplitude m L a θ (drop (v - 1) q) else 0) := fun K hK hK' ↦ by
        split_ifs with hq
        · exact sum_block_le hK (fun x hx z hz ↦ by
              have g : q = bump (v - 1) (quarksAt z.val.val) := by rw [← hs x hx, hK' _ _ hz]
              rw [g, drop_bump])
            (amplitude_nonneg h _) (sum_quarksAt_le h hy _) u
        · rw [mul_zero, mul_zero]
          refine le_of_eq (sum_eq_zero fun x hx ↦ ?_)
          rw [sum_eq_zero fun z _ ↦ ?_, mul_zero]
          by_cases hz : K x.val z.val = 0
          · rw [hz, zero_mul]
          · refine absurd ?_ hq
            rw [← hs x hx, hK' _ _ hz, bump, bump, ite_eq_left (.inl rfl), ite_eq_left (.inr rfl)]
            omega
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
      · have h1 := hdown (hopMatrix N (2 * m + 4) (m + 2) v)
          (fun f ↦ (hB v (by omega) f).1) fun x z hz ↦ (quarksAt_of_hopMatrix hv hz).2 hv2
        have h2 := hup (hopMatrix N (2 * m + 4) (m + 2) v).transpose
          (fun f ↦ (hB v (by omega) f).2) fun x z hz ↦ (quarksAt_of_hopMatrix hv hz).2 hv2
        rw [mul_add, mul_add]
        linarith
      · have h1 := hup (hopMatrix N (2 * m + 4) (m + 2) v)
          (fun f ↦ (hB v (by omega) f).1) fun x z hz ↦ (quarksAt_of_hopMatrix hv hz).1 hv2
        have h2 := hdown (hopMatrix N (2 * m + 4) (m + 2) v).transpose
          (fun f ↦ (hB v (by omega) f).2) fun x z hz ↦ (quarksAt_of_hopMatrix hv hz).1 hv2
        rw [mul_add, mul_add]
        linarith
  have h0 : ∀ K : Matrix (Chains N m) (Chains N m) ℝ, (∀ x z, 0 ≤ K x z) → 0 ≤ D K :=
    fun K hK ↦ sum_nonneg fun x _ ↦ mul_nonneg (hu x)
      (sum_nonneg fun z _ ↦ mul_nonneg (hK _ _) (hy0 z))
  have h1 : ∑ x ∈ s, u x * ∑ z, hops N m w x z * y z = ∑ v ∈ Ico 1 (2 * m + 2),
      w v * (D (hopMatrix N (2 * m + 4) (m + 2) v) +
        D (hopMatrix N (2 * m + 4) (m + 2) v).transpose) := by
    simp only [hD, hops_apply, sum_mul, mul_sum, ← sum_add_distrib, Matrix.transpose_apply]
    rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by ring
  rw [h1, inflow, mul_sum, mul_sum]
  have h2 : ∑ v ∈ Ico 1 (2 * m + 2), w v * (D (hopMatrix N (2 * m + 4) (m + 2) v) +
      D (hopMatrix N (2 * m + 4) (m + 2) v).transpose) ≤ ∑ v ∈ Ico 1 (2 * m + 2),
        ν * (θ * (amplitude m L a θ (bump (v - 1) q) +
          if 1 ≤ q (v - 1) ∧ 1 ≤ q (v - 1 + 1) then amplitude m L a θ (drop (v - 1) q)
            else 0)) := sum_le_sum fun v hv ↦ by
    obtain ⟨hv, hv'⟩ := mem_Ico.1 hv
    have h3 := key v hv (by omega)
    have h4 := add_nonneg (h0 _ fun x z ↦ hopMatrix_nonneg v x z)
      (h0 (hopMatrix N (2 * m + 4) (m + 2) v).transpose fun x z ↦ hopMatrix_nonneg v z x)
    calc _ ≤ θ₁ * _ := mul_le_mul (hw v hv (by omega)) h3 h4 hθ₁.le
      _ = _ := by rw [hθ]; ring
  refine h2.trans (le_of_eq ?_)
  rw [sum_Ico_eq_sum_range]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [show 1 + e - 1 = e by omega]

theorem eq_string_of_quarksAt {x : sector N m} (hx : ∀ p < 2 * m + 2, quarksAt x.val.val p = 0) :
    x = sectorStep N m 0 :=
  Subtype.ext (eq_string x.property (sum_eq_zero fun v hv ↦ by
    have hv := mem_Ico.1 hv
    have := hx (v - 1) (by omega)
    rwa [quarksAt, Nat.sub_add_cancel hv.1] at this))

theorem eq_of_fibre_string {x : sector N m} (hx : fibre x = fibre (sectorStep N m 0)) :
    x = sectorStep N m 0 := eq_string_of_quarksAt fun p hp ↦
  (congrFun (congrArg Prod.fst hx) p).trans (quarksAt_string hp)

theorem eq_of_fibre_broken {x : sector N m} (hx : fibre x = fibre (sectorStep N m (2 * m + 1))) :
    x = sectorStep N m (2 * m + 1) :=
  (congrArg Prod.snd hx).mpr rfl

theorem fibreBound_string : fibreBound N m L a θ (fibre (sectorStep N m 0)) = 1 := by
  have h1 : quarksAt (step N m 0).val ≠ quarksAt (step N m (2 * m + 1)).val := fun g ↦ by
    have g1 := congrFun g 0
    rw [quarksAt_broken (by omega), ite_eq_left (.inl rfl), quarksAt_string (by omega)] at g1
    exact zero_ne_one g1
  have h2 : (fibre (sectorStep N m 0)).1 = quarksAt (step N m 0).val := rfl
  rw [fibreBound, h2, ite_eq_right h1, amplitude_string]

theorem fibreBound_broken : fibreBound N m L a θ (fibre (sectorStep N m (2 * m + 1))) =
    amplitude m L a θ (quarksAt (step N m (2 * m + 1)).val) / 2 := by
  have h2 : (fibre (sectorStep N m (2 * m + 1))).1 = quarksAt (step N m (2 * m + 1)).val := rfl
  rw [fibreBound, h2, ite_eq_left rfl]

/-- **The bound of the norms is a supersolution** outside the string and the broken string. -/
theorem inflow_le_fibreBound (hN : 2 ≤ N) {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : a * boxEnergy N = a₀)
    {θ' M E : ℝ} (h : IsNear m (2 * M) a₀ θ') (hE0 : E ≤ (2 * m + 1 : ℕ) * a₀) {x : sector N m}
    (hx : x ≠ sectorStep N m 0) (hx' : x ≠ sectorStep N m (2 * m + 1)) :
    θ' * inflow m (2 * M) a₀ θ' (quarksAt x.val.val) ≤
      (electric m a x.val.val + M * quarkNumber m x.val.val - E) *
        fibreBound N m (2 * M) a₀ θ' (fibre x) := by
  classical
  have ha' := h.pos
  have hM0 : 0 < M := by linarith [h.mass_pos]
  set qB := quarksAt (step N m (2 * m + 1)).val with hqB
  set A := amplitude m (2 * M) a₀ θ' qB with hA
  have hA0 : 0 ≤ A := amplitude_nonneg h _
  by_cases hq : quarksAt x.val.val = qB
  · -- the same numbers as the broken string, with flux
    have g1 := electric_ge_of_quarksAt hN ha ha₀ hq hx'
    have g2 : (quarkNumber m x.val.val : ℝ) = 2 := by
      refine (congrArg (Nat.cast (R := ℝ)) (Eq.trans ?_
        (quarkNumber_broken (N := N) (m := m)))).trans (by norm_num)
      refine sum_congr rfl fun v hv ↦ ?_
      have := congrFun hq (v - 1)
      rwa [hqB, quarksAt, quarksAt, Nat.sub_add_cancel (mem_Ico.1 hv).1] at this
    have g3 := inflow_broken_le (N := N) h
    have g4 : fibreBound N m (2 * M) a₀ θ' (fibre x) = A / 2 := by
      rw [fibreBound, ite_eq_left (show (fibre x).1 = _ from hq), show (fibre x).1 = qB from hq]
    rw [g4, hq, g2]
    have g5 := mul_le_mul_of_nonneg_right (show 2 * M ≤ electric m a x.val.val + M * 2 - E by
      linarith) hA0
    linarith
  · rw [fibreBound, ite_eq_right (show ¬(fibre x).1 = _ from hq)]
    refine (inflow_le h _).trans ?_
    change _ ≤ _ * amplitude m (2 * M) a₀ θ' (quarksAt x.val.val)
    rw [amplitude, matchingSum, mul_sum]
    refine sum_le_sum fun π hπ ↦ ?_
    have hπ : IsMatching (evens m (quarksAt x.val.val)) (odds m (quarksAt x.val.val)) π :=
      mem_matchings.1 hπ
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p _ ↦ (h.pairWeight_pos _ _).le)
    obtain ⟨e1, e2⟩ := energy_ge_matching (M := M) hN x.property ha ha₀ ha' hπ
    have hempty : ∀ p < 2 * m + 2, quarksAt x.val.val p ≠ 0 →
        ∃ c ∈ π, 2 * c.1.1 = p ∨ 2 * c.2.1 + 1 = p := fun p hp hp' ↦ by
      rcases Nat.mod_two_eq_zero_or_one p with g | g
      · obtain ⟨j, hj⟩ := hπ.row ⟨p / 2, 0⟩ (mem_evens.2 ⟨by simp only; omega, by
          simp only
          rw [show 2 * (p / 2) = p by omega]
          omega⟩)
        exact ⟨_, hj, .inl (by simp only; omega)⟩
      · obtain ⟨j, hj⟩ := hπ.column ⟨p / 2, 0⟩ (mem_odds.2 ⟨by simp only; omega, by
          simp only
          rw [show 2 * (p / 2) + 1 = p by omega]
          omega⟩)
        exact ⟨_, hj, .inr (by simp only; omega)⟩
    refine demand_le h hπ (by linarith) (by linarith) ?_ fun g1 c hc g2 ↦ hq ?_
    · by_contra g1
      have g1 : π = ∅ := card_eq_zero.1 (by omega)
      refine hx (eq_string_of_quarksAt fun p hp ↦ ?_)
      by_contra g2
      obtain ⟨c, hc, -⟩ := hempty p hp g2
      rw [g1] at hc
      exact notMem_empty _ hc
    · exact quarksAt_eq_of_single x.property hπ g1 hc g2

/-- The splitting is bounded by the flow into the fibre of the broken string. -/
theorem splitting_mul_le (hN : 2 ≤ N) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) {w : ℕ → ℝ} {θ₁ M : ℝ}
    (h : IsNear m (2 * M) a₀ (N * θ₁))
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ₁)
    {κ g E E' : ℝ} {φ φ' : sector N m → ℝ}
    (h2 : IsTwoLevel (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
      (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M) (sectorStep N m 0)
        (sectorStep N m (2 * m + 1)) κ g E E' φ φ') (h0 : ∀ x, 0 < φ x)
    (heq : φ (sectorStep N m 0) = φ (sectorStep N m (2 * m + 1))) {A : ℝ}
    (hA : A = amplitude m (2 * M) a₀ (N * θ₁) (quarksAt (step N m (2 * m + 1)).val))
    (hA1 : A < 1) :
    (E' - E) * (1 - A / 2) ≤
      2 * (N * θ₁ * inflow m (2 * M) a₀ (N * θ₁) (quarksAt (step N m (2 * m + 1)).val)) := by
  classical
  have hm := isModel hN h.one_le hB ha ha₀ h.pos hw₀ hw
  have hE0 : E ≤ (2 * m + 1 : ℕ) * a₀ :=
    (h2.ground.le_apply_self _).trans_eq (hm.ham_string M)
  have hhop : ∀ x z, hopPart (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
      (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M) x z = hops N m w x z := fun x z ↦ by
    rw [hopPart]
    split_ifs with g
    · rw [g, hm.diag]
    · rw [StringBreaking.ham_ne _ _ _ M g, neg_neg]
  have hA0 : 0 ≤ A := hA ▸ amplitude_nonneg h _
  have hFB : fibreBound N m (2 * M) a₀ (N * θ₁) (fibre (sectorStep N m (2 * m + 1))) = A / 2 := by
    rw [fibreBound_broken, ← hA]
  have hq : (fibre (sectorStep N m (2 * m + 1))).1 = quarksAt (step N m (2 * m + 1)).val := rfl
  have hF0 : ∀ n, 0 ≤ fibreBound N m (2 * M) a₀ (N * θ₁) n := fun n ↦ by
    have := amplitude_nonneg h n.1
    rw [fibreBound]
    split_ifs <;> positivity
  have hflow : ∀ y : sector N m → ℝ, (∀ x, 0 ≤ y x) →
      (∀ n, fibreNorm fibre n y ≤ fibreBound N m (2 * M) a₀ (N * θ₁) n) → ∀ u : sector N m → ℝ,
        (∀ x, 0 ≤ u x) → ∀ n, ∑ x with fibre x = n, u x * ∑ z, hopPart (StringBreaking.ham
          (fun x : sector N m ↦ electric m a x.val.val) (fun x ↦ (quarkNumber m x.val.val : ℝ))
            (hops N m w) M) x z * y z ≤
          fibreNorm fibre n u * (N * θ₁ * inflow m (2 * M) a₀ (N * θ₁) n.1) :=
    fun y hy0 hy u hu n ↦ by
      simp only [hhop]
      exact sum_hops_mul_le hB h hw hy0 hy hu fun x hx ↦
        congrArg Prod.fst (mem_filter.1 hx).2
  have hsuper : ∀ x : sector N m, x ≠ sectorStep N m 0 → x ≠ sectorStep N m (2 * m + 1) →
      N * θ₁ * inflow m (2 * M) a₀ (N * θ₁) (fibre x).1 ≤
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M x x - E) *
            fibreBound N m (2 * M) a₀ (N * θ₁) (fibre x) := fun x hx hx' ↦ by
    rw [StringBreaking.ham_self hm.diag]
    exact inflow_le_fibreBound hN ha ha₀ h hE0 hx hx'
  have hsplit := splitting_le_of_fibres (hm.isSymm_ham M) h2.ground h0 h2.next
    h2.le h2.ne heq fibre (fun _ hx ↦ eq_of_fibre_string hx) (fun _ hx ↦ eq_of_fibre_broken hx)
    (F := fibreBound N m (2 * M) a₀ (N * θ₁))
    (G := fun n ↦ N * θ₁ * inflow m (2 * M) a₀ (N * θ₁) n.1) hF0 fibreBound_string
    (by rw [hFB]; linarith) hflow hsuper
  rwa [hFB, hq] at hsplit

/-- **The splitting at the resonance** is at most `2 M (7 N θ / M)^(2 m + 1)`. -/
theorem splitting_le (hN : 2 ≤ N) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) {w : ℕ → ℝ} {θ₁ M : ℝ}
    (h : IsNear m (2 * M) a₀ (N * θ₁))
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ₁)
    {κ g E E' : ℝ} {φ φ' : sector N m → ℝ}
    (h2 : IsTwoLevel (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
      (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M) (sectorStep N m 0)
        (sectorStep N m (2 * m + 1)) κ g E E' φ φ') (h0 : ∀ x, 0 < φ x)
    (heq : φ (sectorStep N m 0) = φ (sectorStep N m (2 * m + 1))) :
    (E' - E) / 2 ≤ M * (7 * (N * θ₁) / M) ^ (2 * m + 1) := by
  have hM0 : 0 < M := by linarith [h.mass_pos]
  obtain ⟨A, hA⟩ : ∃ A, A = amplitude m (2 * M) a₀ (N * θ₁)
    (quarksAt (step N m (2 * m + 1)).val) := ⟨_, rfl⟩
  have hAw : A = weight m (2 * M) a₀ (N * θ₁) m := by rw [hA, amplitude_broken]
  have hlast := h.weight_last_le rfl
  have hA0 := h.weight_pos m
  rw [← hAw] at hlast hA0
  have hsmall : (7 * (N * θ₁) / M) ^ (2 * m + 1) ≤ 1 := by
    have := h.hop_pos
    refine pow_le_one₀ (by positivity) ((div_le_one hM0).2 ?_)
    linarith [h.mass_ge, h.hop_le]
  have hsplit := splitting_mul_le hN hB ha ha₀ h hw₀ hw h2 h0 heq hA (by linarith)
  have g1 := inflow_broken_le (N := N) h
  rw [← hA] at g1
  have g4 : (E' - E) * (3 / 4) ≤ (E' - E) * (1 - A / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h2.le)
  have g5 := mul_le_mul_of_nonneg_left hlast hM0.le
  have g6 := mul_pos hM0 hA0
  linarith

/-- **The formula of Rabi for the string**, for `N ≥ 2` colours and `|2 M - (2 m + 1) a₀| ≤ a₀ / 4`,
with `a₀` the energy of the string on one link. -/
theorem exists_rabi (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ M : ℝ}
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ)
    (hθ : N * θ ≤ a₀ / 20) (hM : |2 * M - (2 * m + 1 : ℕ) * a₀| ≤ a₀ / 4) :
    ∃ Ω δ : ℝ, 0 ≤ Ω ∧ |δ - (2 * M - (2 * m + 1 : ℕ) * a₀)| ≤ 108 * (N * θ) ^ 2 / a₀ ∧ ∀ t : ℝ,
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m (2 * m + 1)) (sectorStep N m 0)‖ ^ 2 -
        Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * t) ^ 2| ≤
          288 * (N * θ / a₀) ^ 2 ∧
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m 0) (sectorStep N m 0)‖ ^ 2 -
        (1 - Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * t) ^ 2)| ≤
          576 * (N * θ / a₀) ^ 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hθpos : 0 < θ := (hw₀ 1 le_rfl (by omega)).trans_le (hw 1 le_rfl (by omega))
  exact (isModel hN hm hB ha ha₀ ha' (fun v h1 h2 ↦ (hw₀ v h1 h2).le) hw).exists_rabi (by omega) ha'
    (by positivity) hθ hM fun hφ h0 ↦ groundState_pos hw₀ hφ h0

/-- **At the resonance the string breaks and forms again**, for `N ≥ 2` colours, with the
probabilities `sin² (Ω t)` and `cos² (Ω t)` up to an error of the second order at all times, and
with

`θ₁ (θ₁ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ M (7 N θ / M)^k`,

`θ₁ = θ₀ / √N`, `k = 2 m + 1`. -/
theorem exists_oscillation (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → θ₀ ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ)
    (hθ : N * θ ≤ a₀ / 20) :
    ∃ M Ω : ℝ, |2 * M - (2 * m + 1 : ℕ) * a₀| ≤ 40 * (N * θ) ^ 2 / a₀ ∧
      θ₀ / √N * (θ₀ / √N / (5 * M)) ^ (2 * m) / (2 * (2 * m + 1 : ℕ)) ≤ Ω ∧
      Ω ≤ M * (7 * (N * θ) / M) ^ (2 * m + 1) ∧ ∀ t : ℝ,
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m (2 * m + 1)) (sectorStep N m 0)‖ ^ 2 - Real.sin (Ω * t) ^ 2| ≤
          288 * (N * θ / a₀) ^ 2 ∧
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m 0) (sectorStep N m 0)‖ ^ 2 - Real.cos (Ω * t) ^ 2| ≤
          576 * (N * θ / a₀) ^ 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hθpos : 0 < θ := hθ₀.trans_le ((hw₀ 1 le_rfl (by omega)).trans (hw 1 le_rfl (by omega)))
  have hpos : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < w v := fun v h1 h2 ↦ hθ₀.trans_le (hw₀ v h1 h2)
  obtain ⟨M, E, E', φ, φ', h1, h2, h3, h0, heq, h4, h5⟩ :=
    (isModel hN hm hB ha ha₀ ha' (fun v h1 h2 ↦ (hpos v h1 h2).le) hw).exists_resonance
      (by omega) ha' (by positivity) hθ (θ₀ := θ₀ / √N) (by positivity) (p := sectorStep N m)
      sectorStep_injOn rfl rfl (fun i hi ↦ hops_step_ge hθ₀ hw₀ hi)
      (fun {M} hM i hi ↦ electric_add_le ha ha₀ hM hi) fun hφ h0 ↦ groundState_pos hpos hφ h0
  obtain ⟨g1, g2⟩ := abs_le.1 h2
  push_cast at g1 g2
  have hnear : IsNear m (2 * M) a₀ (N * θ) :=
    ⟨hm, ha', by positivity, hθ, by linarith, by linarith⟩
  exact ⟨M, (E' - E) / 2, h1, h4, splitting_le hN hB ha ha₀ hnear
    (fun v h1 h2 ↦ (hpos v h1 h2).le) hw h3 h0 heq, h5⟩

end

end StripString

end LGT
