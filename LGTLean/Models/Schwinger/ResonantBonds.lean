/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Resonant bonds of the lattice Schwinger model at strong coupling

The lattice Schwinger model of arXiv:2409.08320v2 (`main_v3.tex`) on `N = 2 m` sites with background
charges `q`, after the elimination of the gauge field, at `θ = π`, `m = 0` and total spin zero. Its
diagonal part `H_ZZ + H_q` (`spin_ham_ZZ`, `spin_ham_charge_background`, `spin_ham_local_fields`)
has degenerate levels. In the limit `J / w → ∞` only the projection `H^[1]` of the hopping term to these
levels remains (lines 593-598); its eigenvalues are the sums over "active regions" of line 342. A
bond is **resonant** if the exchange of its two opposite spins conserves the diagonal energy, which
is the condition `resonant_hop_condition` of the source (`diagonalEnergy_exchange_iff`).

For **every** choice of integer background charges:

* `card_condition_le`, `card_condition_central_le`: the condition holds at the central bond for at
  most the fraction `√(8 / N)` of the states. The source finds `O(N^{-1/2})` numerically for a
  random choice of the charges (line 488).
* `sum_card_resonantBonds_le`: the mean number of resonant bonds of a state is at most `4 √2 √N`.
* `trace_resonantHopping_sq_le`: the mean square of the eigenvalues of `H^[1]`, over all levels
  together, is at most `4 √2 w² √N`. So the width of their distribution is **at most of the order
  `w N^{1/4}`**.

The source expects that the width "would also grow as `O(√N)`" (line 344). As an upper bound this is
correct; the width is smaller. Its conclusion at this place, a stronger mixing of the levels for
larger `N`, needs only that the width grows and is not contradicted. There is no lower bound here,
and the statement is about the average over all levels, not about every Krylov subspace.

**Proof.** For given charges the condition prescribes the number of spins up on the sites on the
left of the bond. The number of such states is a product of two binomial coefficients, and
`binom(n, k) ≤ 2 ^ n / √(n + 1)`.

The sites are counted from zero here and from one in the source. The energies are given without the
common factor `J / 2`.
-/

open Finset

namespace LGT.Schwinger.Resonant

/-! ### The model -/

/-- The states with total spin zero on `2 m` sites, as the sets of the sites with spin up. -/
def states (m : ℕ) : Finset (Finset ℕ) := powersetCard m (range (2 * m))

/-- The spin `±1` at a site. -/
def spin (s : Finset ℕ) (j : ℕ) : ℤ := if j ∈ s then 1 else -1

/-- The local field `h_k` of the source at `θ = π`, `m = 0`, without the factor `J / 2`. -/
def localField (q : ℕ → ℤ) (N k : ℕ) : ℤ :=
  (N - k : ℕ) - ((N - k + 1) / 2 : ℕ) + 2 * ∑ j ∈ Ico k N, ∑ i ∈ range j, q i

/-- The diagonal part `H_ZZ + H_q` of the Hamiltonian, without the factor `J / 2`. -/
def diagonalEnergy (q : ℕ → ℤ) (N : ℕ) (s : Finset ℕ) : ℤ :=
  ∑ k ∈ range N, (N - (k + 1) : ℕ) * (∑ j ∈ range k, spin s j) * spin s k +
    ∑ k ∈ range N, localField q N (k + 1) * spin s k

/-- The spins at `i` and `i + 1` are opposite. -/
def Opposite (s : Finset ℕ) (i : ℕ) : Prop := i ∈ s ↔ i + 1 ∉ s

instance (s : Finset ℕ) (i : ℕ) : Decidable (Opposite s i) := inferInstanceAs (Decidable (_ ↔ _))

/-- The state with the spins at `i` and `i + 1` exchanged, if they are opposite. -/
def exchange (s : Finset ℕ) (i : ℕ) : Finset ℕ := symmDiff s {i, i + 1}

/-- The magnetization of the first `n` sites. -/
def partialSpin (s : Finset ℕ) (n : ℕ) : ℤ := ∑ j ∈ range n, spin s j

/-- The condition of the source for the bond between the sites `i`, `i + 1`, counted from zero. -/
def Condition (q : ℕ → ℤ) (s : Finset ℕ) (i : ℕ) : Prop :=
  partialSpin s i + 2 * ∑ j ∈ range (i + 1), q j = ((i + 1) % 2 : ℕ) - 1

instance (q : ℕ → ℤ) (s : Finset ℕ) (i : ℕ) : Decidable (Condition q s i) :=
  inferInstanceAs (Decidable (_ = _))

/-! ### The energy -/

theorem sum_weight (N : ℕ) (f : ℕ → ℤ) : ∑ k ∈ range N, ((N - (k + 1) : ℕ) : ℤ) * f k =
    ∑ n ∈ range N, ∑ k ∈ range n, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ← ih, ← sum_add_distrib]
    simp only [show N + 1 - (N + 1) = 0 by omega, Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have := mem_range.1 hk
    rw [show N + 1 - (k + 1) = N - (k + 1) + 1 by omega]
    push_cast
    ring

theorem two_mul_sum_partialSpin (s : Finset ℕ) (n : ℕ) :
    2 * ∑ k ∈ range n, partialSpin s k * spin s k = partialSpin s n ^ 2 - n := by
  induction n with
  | zero => simp [partialSpin]
  | succ n ih =>
    have h : spin s n ^ 2 = 1 := by unfold spin; split_ifs <;> rfl
    rw [sum_range_succ, mul_add, ih, partialSpin, partialSpin, sum_range_succ]
    push_cast
    linear_combination -h

theorem sum_tail (N : ℕ) (c f : ℕ → ℤ) :
    ∑ k ∈ range N, (∑ n ∈ Ico (k + 1) N, c n) * f k = ∑ n ∈ range N, c n * ∑ k ∈ range n, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ← ih, Ico_self, sum_empty, zero_mul, add_zero, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [sum_Ico_succ_top (by have := mem_range.1 hk; omega)]
    ring

theorem localField_eq (q : ℕ → ℤ) {N : ℕ} (hN : Even N) (k : ℕ) (hk : k ≤ N) :
    localField q N k =
      ∑ n ∈ Ico k N, (1 - ((n % 2 : ℕ) : ℤ) + 2 * ∑ i ∈ range n, q i) := by
  have h : ∑ n ∈ Ico k N, ((n % 2 : ℕ) : ℤ) = ((N - k + 1) / 2 : ℕ) := by
    induction hk using Nat.decreasingInduction with
    | self => simp
    | of_succ k hk ih =>
      rw [sum_eq_sum_Ico_succ_bot hk, ih]
      obtain ⟨M, rfl⟩ := hN
      omega
  rw [localField, sum_add_distrib, sum_sub_distrib, h, mul_sum]
  simp

/-- Twice the diagonal energy is a sum of squares of the electric field, up to a constant. -/
theorem two_mul_diagonalEnergy (q : ℕ → ℤ) {N : ℕ} (hN : Even N) (s : Finset ℕ) :
    2 * diagonalEnergy q N s = ∑ n ∈ range N, (partialSpin s n ^ 2 - n +
      2 * (1 - ((n % 2 : ℕ) : ℤ) + 2 * ∑ i ∈ range n, q i) * partialSpin s n) := by
  have h1 : ∑ k ∈ range N, ((N - (k + 1) : ℕ) : ℤ) * (∑ j ∈ range k, spin s j) * spin s k =
      ∑ n ∈ range N, ∑ k ∈ range n, partialSpin s k * spin s k := by
    rw [← sum_weight]
    exact sum_congr rfl fun k _ ↦ by rw [partialSpin]; ring
  have h2 : ∑ k ∈ range N, localField q N (k + 1) * spin s k =
      ∑ n ∈ range N, (1 - ((n % 2 : ℕ) : ℤ) + 2 * ∑ i ∈ range n, q i) * partialSpin s n := by
    unfold partialSpin
    rw [← sum_tail]
    exact sum_congr rfl fun k hk ↦ by rw [localField_eq q hN _ (mem_range.1 hk)]
  rw [diagonalEnergy, h1, h2, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ ↦ by rw [two_mul_sum_partialSpin]; ring

theorem mem_exchange {s : Finset ℕ} {i : ℕ} (h : Opposite s i) (j : ℕ) :
    j ∈ exchange s i ↔ if j = i then i + 1 ∈ s else if j = i + 1 then i ∈ s else j ∈ s := by
  unfold Opposite at h
  rw [exchange, mem_symmDiff, mem_insert, mem_singleton]
  by_cases h1 : j = i
  · subst h1; simp; tauto
  by_cases h2 : j = i + 1
  · subst h2; simp; tauto
  simp [h1, h2]

theorem partialSpin_exchange {s : Finset ℕ} {i : ℕ} (h : Opposite s i) (n : ℕ) :
    partialSpin (exchange s i) n = partialSpin s n - if n = i + 1 then 2 * spin s i else 0 := by
  have hs (j : ℕ) : spin (exchange s i) j =
      if j = i then spin s (i + 1) else if j = i + 1 then spin s i else spin s j := by
    simp only [spin, mem_exchange h]
    split_ifs <;> simp_all
  have ho : spin s (i + 1) = -spin s i := by
    unfold Opposite at h
    unfold spin
    by_cases h1 : i ∈ s <;> simp_all
  induction n with
  | zero => simp [partialSpin]
  | succ n ih =>
    have h1 (t : Finset ℕ) : partialSpin t (n + 1) = partialSpin t n + spin t n :=
      sum_range_succ _ _
    rw [h1, h1, ih, hs, ho]
    by_cases a : n = i
    · subst a; simp; ring
    by_cases b : n = i + 1
    · subst b; simp [ho]; ring
    simp [a, b]

/-- **The resonance condition**: the exchange of two opposite spins does not change the diagonal
energy if and only if the condition of the source holds. -/
theorem diagonalEnergy_exchange_iff (q : ℕ → ℤ) {N : ℕ} (hN : Even N) {s : Finset ℕ} {i : ℕ}
    (h : Opposite s i) (hi : i + 1 < N) :
    diagonalEnergy q N (exchange s i) = diagonalEnergy q N s ↔ Condition q s i := by
  have h1 : 2 * diagonalEnergy q N (exchange s i) - 2 * diagonalEnergy q N s =
      -4 * spin s i * (partialSpin s i + 2 * ∑ j ∈ range (i + 1), q j -
        (((i + 1) % 2 : ℕ) - 1)) := by
    rw [two_mul_diagonalEnergy q hN, two_mul_diagonalEnergy q hN, ← sum_sub_distrib,
      sum_eq_single_of_mem (i + 1) (mem_range.2 hi) fun n _ hn ↦ by
        rw [partialSpin_exchange h, ite_eq_right hn, sub_zero, sub_self]]
    rw [partialSpin_exchange h, ite_eq_left rfl, show partialSpin s (i + 1) =
      partialSpin s i + spin s i from sum_range_succ _ _]
    ring
  have h2 : spin s i ≠ 0 := by unfold spin; split_ifs <;> norm_num
  unfold Condition
  constructor
  · intro h3
    rw [h3, sub_self] at h1
    have := (mul_eq_zero.1 h1.symm).resolve_left (by simpa using h2)
    linarith
  · intro h3
    rw [h3, sub_self, mul_zero] at h1
    linarith

/-! ### Binomial coefficients -/

theorem centralBinom_sq_mul_le (k : ℕ) : k.centralBinom ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h1 : 0 < (k + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h1
    calc (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1)) =
          ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * k + 3) := by ring
      _ = 4 * (2 * k + 1) * (2 * k + 3) * (k.centralBinom ^ 2 * (2 * k + 1)) := by rw [h]; ring
      _ ≤ 4 * (2 * k + 1) * (2 * k + 3) * 16 ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (16 * (k + 1) ^ 2) * 16 ^ k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

theorem le_centralBinom_sq_mul {k : ℕ} (hk : 1 ≤ k) : 16 ^ k ≤ k.centralBinom ^ 2 * (4 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h1 : 0 < k * (k + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ h1
    calc k * (k + 1) * 16 ^ (k + 1) = 16 * k * (k + 1) * 16 ^ k := by ring
      _ ≤ 16 * k * (k + 1) * (k.centralBinom ^ 2 * (4 * k)) := Nat.mul_le_mul_left _ ih
      _ = (16 * k * (k + 1)) * (4 * k * k.centralBinom ^ 2) := by ring
      _ ≤ (4 * (2 * k + 1) ^ 2) * (4 * k * k.centralBinom ^ 2) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2 * (2 * k + 1) * k.centralBinom) ^ 2 * (4 * k) := by ring
      _ = ((k + 1) * (k + 1).centralBinom) ^ 2 * (4 * k) := by rw [h]
      _ = _ := by ring

/-- Every binomial coefficient is at most `2 ^ n / √(n + 1)`. -/
theorem choose_sq_mul_le (n k : ℕ) : n.choose k ^ 2 * (n + 1) ≤ 4 ^ n := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_middle k n) 2)) ?_
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
  · rw [show 2 * a / 2 = a by omega, ← Nat.centralBinom, pow_mul]
    exact centralBinom_sq_mul_le a
  · have h1 : (a + 1).centralBinom = 2 * (2 * a + 1).choose a := by
      rw [Nat.centralBinom, show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_half]
      ring
    have h2 := centralBinom_sq_mul_le (a + 1)
    rw [h1] at h2
    rw [show (2 * a + 1) / 2 = a by omega]
    have h3 : (16 : ℕ) ^ (a + 1) = 4 * 4 ^ (2 * a + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    rw [h3] at h2
    nlinarith [Nat.zero_le ((2 * a + 1).choose a ^ 2)]

/-! ### The number of resonant bonds -/

theorem card_states (m : ℕ) : #(states m) = m.centralBinom := by
  rw [states, card_powersetCard, card_range, Nat.centralBinom]

theorem partialSpin_eq (s : Finset ℕ) (n : ℕ) :
    partialSpin s n = 2 * #(s.filter (· < n)) - n := by
  induction n with
  | zero => simp [partialSpin]
  | succ n ih =>
    rw [partialSpin, sum_range_succ, ← partialSpin, ih, spin]
    have h : s.filter (· < n + 1) = s.filter (· < n) ∪ s.filter (· = n) := by
      ext j
      simp only [mem_filter, mem_union, ← and_or_left, and_congr_right_iff]
      intro; omega
    rw [h, card_union_of_disjoint (disjoint_filter.2 fun j _ h1 h2 ↦ by omega), filter_eq']
    split_ifs <;> simp <;> ring

/-- The number of the states with `k` spins up on the first `i` sites. -/
theorem card_filter_le (m i k : ℕ) :
    #((states m).filter fun s ↦ #(s.filter (· < i)) = k) ≤
      i.choose k * (2 * m - i).choose (m - k) := by
  calc _ ≤ #(powersetCard k (range i) ×ˢ powersetCard (m - k) (Ico i (2 * m))) := by
        refine card_le_card_of_injOn (fun s ↦ (s.filter (· < i), s.filter (¬ · < i)))
          (fun s hs ↦ ?_) fun s _ t _ h ↦ ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hs
          obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
          have h5 := card_filter_add_card_filter_not (s := s) (· < i)
          refine mem_product.2 ⟨mem_powersetCard.2 ⟨fun j hj ↦ ?_, h2⟩,
            mem_powersetCard.2 ⟨fun j hj ↦ ?_, by dsimp only; omega⟩⟩
          · exact mem_range.2 (mem_filter.1 hj).2
          · obtain ⟨h6, h7⟩ := mem_filter.1 hj
            exact mem_Ico.2 ⟨not_lt.1 h7, mem_range.1 (h3 h6)⟩
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          rw [← filter_union_filter_not_eq (· < i) s, h1, h2, filter_union_filter_not_eq]
    _ = _ := by rw [card_product, card_powersetCard, card_powersetCard, card_range, Nat.card_Ico]

/-- The number of the states which satisfy the condition at one bond, for all charges. -/
theorem card_condition_sq_mul_le (q : ℕ → ℤ) {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ 2 * m) :
    #((states m).filter fun s ↦ Condition q s i) ^ 2 * ((i + 1) * (2 * m - i + 1)) ≤
      4 * m * #(states m) ^ 2 := by
  rcases ((states m).filter fun s ↦ Condition q s i).eq_empty_or_nonempty with h | ⟨s₀, h₀⟩
  · rw [h]; simp
  set k := #(s₀.filter (· < i)) with hk
  have h1 : #((states m).filter fun s ↦ Condition q s i) ≤
      i.choose k * (2 * m - i).choose (m - k) := by
    refine (card_le_card fun s hs ↦ ?_).trans (card_filter_le m i k)
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    have h3 := (mem_filter.1 h₀).2
    unfold Condition at h2 h3
    rw [partialSpin_eq] at h2 h3
    exact mem_filter.2 ⟨h1, by omega⟩
  calc _ ≤ (i.choose k * (2 * m - i).choose (m - k)) ^ 2 * ((i + 1) * (2 * m - i + 1)) := by gcongr
    _ = (i.choose k ^ 2 * (i + 1)) * ((2 * m - i).choose (m - k) ^ 2 * (2 * m - i + 1)) := by ring
    _ ≤ 4 ^ i * 4 ^ (2 * m - i) := Nat.mul_le_mul (choose_sq_mul_le _ _) (choose_sq_mul_le _ _)
    _ = 16 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hi, pow_mul]; norm_num
    _ ≤ m.centralBinom ^ 2 * (4 * m) := le_centralBinom_sq_mul hm
    _ = _ := by rw [card_states]; ring

/-- **The fraction of resonant states at a bond**: for every choice of the background charges at
most `√(2 N / ((i + 1) (N - i + 1)))`, where `N = 2 m`. -/
theorem card_condition_le (q : ℕ → ℤ) {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ 2 * m) :
    (#((states m).filter fun s ↦ Condition q s i) : ℝ) ≤
      √(4 * m / ((i + 1) * (2 * m - i + 1))) * #(states m) := by
  have h : (#((states m).filter fun s ↦ Condition q s i) : ℝ) ^ 2 *
      ((i + 1) * (2 * m - i + 1)) ≤ 4 * m * #(states m) ^ 2 := by
    have := card_condition_sq_mul_le q hm hi
    have h1 : ((2 * m - i : ℕ) : ℝ) = 2 * m - i := by push_cast [Nat.cast_sub hi]; ring
    rw [← h1]
    exact_mod_cast this
  have hi' : (i : ℝ) ≤ 2 * m := by exact_mod_cast hi
  have hpos : (0 : ℝ) < (i + 1) * (2 * m - i + 1) := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact mul_pos (by linarith) (by linarith)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h

/-- At the central bond the fraction is at most `√(8 / N)`. -/
theorem card_condition_central_le (q : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (#((states m).filter fun s ↦ Condition q s (m - 1)) : ℝ) ≤ √(4 / m) * #(states m) := by
  refine (card_condition_le q hm (by omega)).trans ?_
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by push_cast [Nat.cast_sub hm]; ring
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Nat.cast_nonneg _)
  rw [h1, div_le_div_iff₀ (by nlinarith) h0]
  nlinarith

theorem sum_inv_sqrt_le (n : ℕ) : ∑ i ∈ range n, 1 / √((i : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have h4 : 1 / √((n : ℝ) + 1) ≤ 2 * (√((n : ℝ) + 1) - √n) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √n)]
    push_cast
    linarith

/-- The number of resonant bonds of a state: the two spins are opposite and the condition holds. -/
def resonantBonds (q : ℕ → ℤ) (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range (2 * m - 1)).filter fun i ↦ Opposite s i ∧ Condition q s i

/-- **The mean number of resonant bonds is at most `4 √2 √N`**, for every choice of the background
charges, where `N = 2 m`. -/
theorem sum_card_resonantBonds_le (q : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s ∈ states m, #(resonantBonds q m s) : ℝ) ≤ 4 * √2 * √(2 * m) * #(states m) := by
  have h1 : (∑ s ∈ states m, #(resonantBonds q m s) : ℝ) ≤
      ∑ i ∈ range (2 * m - 1), (#((states m).filter fun s ↦ Condition q s i) : ℝ) := by
    have h : ∑ s ∈ states m, #(resonantBonds q m s) ≤
        ∑ i ∈ range (2 * m - 1), #((states m).filter fun s ↦ Condition q s i) := by
      simp only [resonantBonds, card_filter]
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun s _ ↦ ?_
      split_ifs <;> simp_all
    exact_mod_cast h
  refine h1.trans ?_
  have h2 : ∀ i ∈ range (2 * m - 1), (#((states m).filter fun s ↦ Condition q s i) : ℝ) ≤
      √2 * (1 / √((i : ℝ) + 1) + 1 / √(((2 * m - 1 - 1 - i : ℕ) : ℝ) + 1)) * #(states m) := by
    intro i hi
    have hi := mem_range.1 hi
    refine (card_condition_le q hm (by omega)).trans ?_
    gcongr
    have hb : ((2 * m - 1 - 1 - i : ℕ) : ℝ) + 1 ≤ 2 * m - i + 1 := by
      have : (2 * m - 1 - 1 - i) + 1 + i ≤ 2 * m + 1 := by omega
      have : (((2 * m - 1 - 1 - i : ℕ) : ℝ) + 1 + i) ≤ 2 * m + 1 := by exact_mod_cast this
      linarith
    set a : ℝ := (i : ℝ) + 1 with ha
    set c : ℝ := ((2 * m - 1 - 1 - i : ℕ) : ℝ) + 1 with hc
    have ha0 : 0 < a := by positivity
    have hc0 : 0 < c := by positivity
    have hd0 : (0 : ℝ) < 2 * m - i + 1 := hc0.trans_le hb
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have h3 : 1 / a + 1 / c ≤ (1 / √a + 1 / √c) ^ 2 := by
      have e1 : (1 / √a) ^ 2 = 1 / a := by rw [div_pow, Real.sq_sqrt ha0.le, one_pow]
      have e2 : (1 / √c) ^ 2 = 1 / c := by rw [div_pow, Real.sq_sqrt hc0.le, one_pow]
      have : 0 ≤ 1 / √a * (1 / √c) := by positivity
      nlinarith
    have h4 : 4 * (m : ℝ) / (a * (2 * m - i + 1)) ≤ 2 * (1 / a + 1 / (2 * m - i + 1)) := by
      rw [div_add_div _ _ ha0.ne' hd0.ne', mul_div_assoc',
        div_le_div_iff_of_pos_right (by positivity)]
      rw [ha]; linarith
    have h5 : 1 / (2 * (m : ℝ) - i + 1) ≤ 1 / c := one_div_le_one_div_of_le hc0 hb
    linarith
  refine (sum_le_sum h2).trans ?_
  rw [← sum_mul, ← mul_sum, sum_add_distrib,
    sum_range_reflect (fun i ↦ 1 / √((i : ℝ) + 1)) (2 * m - 1)]
  have h3 := sum_inv_sqrt_le (2 * m - 1)
  have h4 : √((2 * m - 1 : ℕ) : ℝ) ≤ √(2 * m) := Real.sqrt_le_sqrt (by
    have : 2 * m - 1 ≤ 2 * m := by omega
    exact_mod_cast this)
  have h5 : 0 ≤ √2 := Real.sqrt_nonneg _
  have h6 : √2 * (∑ i ∈ range (2 * m - 1), 1 / √((i : ℝ) + 1) +
      ∑ i ∈ range (2 * m - 1), 1 / √((i : ℝ) + 1)) ≤ 4 * √2 * √(2 * m) := by nlinarith
  exact mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)

/-! ### The resonant hopping -/

/-- The hopping term `H_±` of the source in the basis of the states. -/
noncomputable def hopping (w : ℝ) (m : ℕ) : Matrix (states m) (states m) ℝ := fun s t ↦
  open Classical in
  if ∃ i < 2 * m - 1, Opposite s.val i ∧ t.val = exchange s.val i then w else 0

/-- **The resonant hopping** `H^[1]` of the source: the hopping term between states with the same
diagonal energy, that is, its projection to the degenerate levels, summed over the levels. -/
noncomputable def resonantHopping (q : ℕ → ℤ) (w : ℝ) (m : ℕ) :
    Matrix (states m) (states m) ℝ := fun s t ↦
  if diagonalEnergy q (2 * m) t.val = diagonalEnergy q (2 * m) s.val then hopping w m s t else 0

theorem opposite_exchange {s : Finset ℕ} {i : ℕ} (h : Opposite s i) :
    Opposite (exchange s i) i := by
  have h1 := mem_exchange h i
  have h2 := mem_exchange h (i + 1)
  simp only [ite_true, Nat.add_eq_left, one_ne_zero, ite_false] at h1 h2
  unfold Opposite at h ⊢
  rw [h1, h2]
  tauto

theorem exchange_exchange (s : Finset ℕ) (i : ℕ) : exchange (exchange s i) i = s := by
  simp [exchange]

theorem exchange_injective (s : Finset ℕ) : Function.Injective (exchange s) := by
  intro i j h
  have h1 : ({i, i + 1} : Finset ℕ) = {j, j + 1} := symmDiff_right_injective s h
  have h2 : i ∈ ({j, j + 1} : Finset ℕ) := h1 ▸ mem_insert_self _ _
  have h3 : j ∈ ({i, i + 1} : Finset ℕ) := h1 ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at h2 h3
  omega

theorem exchange_mem_states {m i : ℕ} {s : Finset ℕ} (hs : s ∈ states m) (h : Opposite s i)
    (hi : i < 2 * m - 1) : exchange s i ∈ states m := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hs
  have hsub : exchange s i ⊆ range (2 * m) := fun j hj ↦ by
    rw [mem_exchange h] at hj
    split_ifs at hj with a b
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by omega)
    · exact h1 hj
  refine mem_powersetCard.2 ⟨hsub, ?_⟩
  have h3 := partialSpin_exchange h (2 * m)
  rw [ite_eq_right (by omega), sub_zero, partialSpin_eq, partialSpin_eq,
    filter_true_of_mem fun j hj ↦ mem_range.1 (hsub hj),
    filter_true_of_mem fun j hj ↦ mem_range.1 (h1 hj)] at h3
  omega

theorem resonantHopping_symm (q : ℕ → ℤ) (w : ℝ) (m : ℕ) (s t : states m) :
    resonantHopping q w m s t = resonantHopping q w m t s := by
  have h (s t : states m) : (∃ i < 2 * m - 1, Opposite s.val i ∧ t.val = exchange s.val i) →
      ∃ i < 2 * m - 1, Opposite t.val i ∧ s.val = exchange t.val i := by
    rintro ⟨i, hi, h1, h2⟩
    exact ⟨i, hi, h2 ▸ opposite_exchange h1, by rw [h2, exchange_exchange]⟩
  have h' : (∃ i < 2 * m - 1, Opposite s.val i ∧ t.val = exchange s.val i) ↔
      ∃ i < 2 * m - 1, Opposite t.val i ∧ s.val = exchange t.val i := ⟨h s t, h t s⟩
  simp only [resonantHopping, hopping, h', eq_comm]

/-- The trace of the square counts the resonant bonds. -/
theorem trace_resonantHopping_sq (q : ℕ → ℤ) (w : ℝ) (m : ℕ) :
    (resonantHopping q w m * resonantHopping q w m).trace =
      w ^ 2 * ∑ s ∈ states m, (#(resonantBonds q m s) : ℝ) := by
  classical
  rw [Matrix.trace, mul_sum, ← sum_coe_sort (states m)]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  have h1 (t : states m) : resonantHopping q w m s t * resonantHopping q w m t s =
      if t.val ∈ (resonantBonds q m s.val).image (exchange s.val) then w ^ 2 else 0 := by
    rw [resonantHopping_symm q w m t s]
    have h2 : t.val ∈ (resonantBonds q m s.val).image (exchange s.val) ↔
        diagonalEnergy q (2 * m) t.val = diagonalEnergy q (2 * m) s.val ∧
          ∃ i < 2 * m - 1, Opposite s.val i ∧ t.val = exchange s.val i := by
      simp only [resonantBonds, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨hi, ho, hc⟩, h⟩
        rw [← h]
        exact ⟨(diagonalEnergy_exchange_iff q ⟨m, by ring⟩ ho (by omega)).2 hc, i, hi, ho, rfl⟩
      · rintro ⟨he, i, hi, ho, h⟩
        rw [h] at he
        exact ⟨i, ⟨hi, ho, (diagonalEnergy_exchange_iff q ⟨m, by ring⟩ ho (by omega)).1 he⟩,
          h.symm⟩
    simp only [h2, resonantHopping, hopping]
    split_ifs <;> simp_all [sq]
  rw [sum_congr rfl fun t _ ↦ h1 t, sum_coe_sort (states m)
    (fun t ↦ if t ∈ (resonantBonds q m s.val).image (exchange s.val) then w ^ 2 else 0),
    ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [filter_mem_eq_inter, inter_eq_right.2 fun t ht ↦ ?_,
    card_image_of_injective _ (exchange_injective _)]
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
  obtain ⟨h3, h4, -⟩ := mem_filter.1 hi
  exact exchange_mem_states s.property h4 (mem_range.1 h3)

/-- **The mean square of the eigenvalues of the resonant hopping is at most `4 √2 w² √N`**, for
every choice of the background charges. -/
theorem trace_resonantHopping_sq_le (q : ℕ → ℤ) (w : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (resonantHopping q w m * resonantHopping q w m).trace ≤
      4 * √2 * w ^ 2 * √(2 * m) * #(states m) := by
  rw [trace_resonantHopping_sq]
  have := mul_le_mul_of_nonneg_left (sum_card_resonantBonds_le q hm) (sq_nonneg w)
  linarith

end LGT.Schwinger.Resonant
