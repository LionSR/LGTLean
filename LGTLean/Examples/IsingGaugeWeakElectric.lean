/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeBounded

/-!
# Bounded energy of static charges for a weak electric term

For the `ℤ₂` gauge theory `H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)` on `(ℤ/L)²` with
`0 ≤ 64 a ≤ -β`, the finite criterion for the dual spins
(`LGT.GroupElement.HasFiniteCriterion`) holds (`LGT.GroupElement.hasFiniteCriterion_of_le`).

*Proof.* The set `S` is one plaquette at the times between `0` and `R + 1`. Inside `S` the dual
spins form an open chain in time, with correlations at most `w^{|j-k|}`, `w` the coupling in time
(`LGT.GroupElement.mean_column_le`), by repeated use of the inequality of Simon and Lieb. The sum
over the links in space that leave `S` is at most `8 u/(1 - w)`, `u` the coupling in space, which is
of the order of `a/|β|` for every time step, and the two links in time at the ends of `S` contribute
little if `R` is large.
-/

open Finset Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising

variable {N : ℕ} [NeZero N]

/-- The points of the column over one plaquette. -/
def columnPoint (N : ℕ) (k : ℕ) : Box (sides 3 N)
  | none => (k : ZMod N)
  | some _ => (1 : ZMod 3)

/-- The time of a point. -/
def timeOf (v : Box (sides 3 N)) : ZMod N := v none

/-- The coordinates of a point in space. -/
def spaceOf (v : Box (sides 3 N)) (i : Fin 2) : ZMod 3 := v (some i)

/-- The time of a point as a number. -/
def timeVal (v : Box (sides 3 N)) : ℕ := (timeOf v).val

theorem timeVal_columnPoint {k : ℕ} (hk : k < N) : timeVal (columnPoint N k) = k :=
  ZMod.val_natCast_of_lt hk

theorem timeVal_lt (v : Box (sides 3 N)) : timeVal v < N := ZMod.val_lt _

/-- One plaquette at all times but `0`. -/
def column (N : ℕ) [NeZero N] : Finset (Box (sides 3 N)) :=
  univ.filter fun v ↦ (∀ i, spaceOf v i = 1) ∧ timeOf v ≠ 0

theorem mem_column {v : Box (sides 3 N)} : v ∈ column N ↔
    (∀ i, spaceOf v i = 1) ∧ timeOf v ≠ 0 := by
  simp [column]

theorem disjoint_column : Disjoint (column N) (walls (sides 3 N)) := by
  refine disjoint_left.2 fun v hv hw ↦ ?_
  obtain ⟨h1, h2⟩ := mem_column.1 hv
  obtain ⟨-, i, h3⟩ := mem_filter.1 hw
  rcases i with - | i
  · exact h2 h3
  · have h4 : spaceOf v i = 0 := h3
    rw [h1 i] at h4
    exact absurd h4 (by decide)

theorem columnPoint_mem {k : ℕ} (hk : 1 ≤ k) (hkN : k < N) : columnPoint N k ∈ column N := by
  refine mem_column.2 ⟨fun _ ↦ rfl, fun h ↦ ?_⟩
  change (k : ZMod N) = 0 at h
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkN, ZMod.val_zero] at h1
  omega

theorem eq_columnPoint {v : Box (sides 3 N)} (hv : v ∈ column N) :
    1 ≤ timeVal v ∧ v = columnPoint N (timeVal v) := by
  obtain ⟨h1, h2⟩ := mem_column.1 hv
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h ↦ h2 ((ZMod.val_eq_zero _).1 h), ?_⟩
  funext i
  rcases i with - | i
  · exact (ZMod.natCast_zmod_val (timeOf v)).symm
  · exact h1 i

theorem columnPoint_add_single (k : ℕ) :
    columnPoint N k + Pi.single none 1 = columnPoint N (k + 1) := by
  funext i
  rcases i with - | i
  · rw [Pi.add_apply, Pi.single_eq_same]
    change (k : ZMod N) + 1 = ((k + 1 : ℕ) : ZMod N)
    push_cast
    rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne (by simp), add_zero]
    rfl

theorem not_mem_column_add {v : Box (sides 3 N)} (hv : v ∈ column N) (i : Fin 2) :
    v + Pi.single (some i) 1 ∉ column N ∧ v - Pi.single (some i) 1 ∉ column N := by
  have h1 := (mem_column.1 hv).1 i
  constructor <;> intro h <;> have h2 := (mem_column.1 h).1 i
  · have h3 : spaceOf v i + 1 = 1 := by
      refine Eq.trans ?_ h2
      simp only [spaceOf, Pi.add_apply, Pi.single_eq_same]
      rfl
    rw [h1] at h3
    exact absurd h3 (by decide)
  · have h3 : spaceOf v i - 1 = 1 := by
      refine Eq.trans ?_ h2
      simp only [spaceOf, Pi.sub_apply, Pi.single_eq_same]
      rfl
    rw [h1] at h3
    exact absurd h3 (by decide)

variable {t : Option (Fin 2) → ℝ}

theorem inner_column_mem (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (S : Finset (Box (sides 3 N)))
    (e : Box (sides 3 N) × Option (Fin 2)) :
    0 ≤ Ising.inner (bsrc _) (bdst _) S (dirCoupling (sides 3 N) t) e ∧
      Ising.inner (bsrc _) (bdst _) S (dirCoupling (sides 3 N) t) e ≤ 1 := by
  unfold Ising.inner
  split_ifs
  · exact ⟨ht e.2, ht1 e.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **The correlations in the open chain**, forward in time. -/
theorem mean_column_forward (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) {j : ℕ} (hj : j < N) :
    ∀ n k : ℕ, 1 ≤ k → k + n = j →
      mean (bsrc _) (bdst _) (Ising.inner (bsrc _) (bdst _) (column N)
        (dirCoupling (sides 3 N) t)) (fun σ ↦ spin {columnPoint N k} σ *
          spin {columnPoint N j} σ) ≤ t none ^ n := by
  have hin := inner_column_mem ht ht1 (column N)
  intro n
  induction n with
  | zero =>
    intro k _ _
    rw [pow_zero]
    exact mean_pair_le_one (fun e ↦ (hin e).1) (fun e ↦ (hin e).2) _ _
  | succ n ih =>
    intro k hk hkj
    set c := Ising.inner (bsrc _) (bdst _) (column N) (dirCoupling (sides 3 N) t) with hc
    set S' := (column N).filter fun v ↦ timeVal v ≤ k with hS'
    have hval : ∀ i : ℕ, i < N → timeVal (columnPoint N i) = i := fun i hi ↦
      timeVal_columnPoint hi
    have hx : columnPoint N k ∈ S' := mem_filter.2 ⟨columnPoint_mem hk (by omega), by
      rw [hval k (by omega)]⟩
    have hz : columnPoint N j ∉ S' := fun h ↦ by
      have h1 := (mem_filter.1 h).2
      rw [hval j hj] at h1
      omega
    have hSL := simon_lieb (src := bsrc _) (dst := bdst _) (fun e ↦ (hin e).1) hx hz
    refine hSL.trans ?_
    have hnext : columnPoint N (k + 1) ∉ S' := fun h ↦ by
      have h1 := (mem_filter.1 h).2
      rw [hval (k + 1) (by omega)] at h1
      omega
    set e₀ : Box (sides 3 N) × Option (Fin 2) := (columnPoint N k, none) with he₀
    have hd : bdst _ e₀ = columnPoint N (k + 1) := columnPoint_add_single k
    have he₀S : e₀ ∈ leaving (bsrc _) (bdst _) S' := by
      refine mem_filter.2 ⟨mem_univ _, fun h ↦ hnext ?_⟩
      rw [← hd]
      exact h.1 hx
    -- all other links that leave the set have the coupling zero
    have hzero : ∀ e ∈ leaving (bsrc _) (bdst _) S', e ≠ e₀ → c e = 0 := fun ⟨v, i⟩ he hne ↦ by
      by_contra h0
      have h1 : Inside (bsrc _) (bdst _) (column N) (v, i) := by
        by_contra h2
        exact h0 (ite_eq_right h2)
      obtain ⟨hv, hv'⟩ := h1
      change v ∈ column N at hv
      change v + Pi.single i 1 ∈ column N at hv'
      rcases i with - | i
      · obtain ⟨h2, h3⟩ := eq_columnPoint hv
        set l := timeVal v with hl
        have hlN : l < N := timeVal_lt _
        have h4 : v + Pi.single none 1 = columnPoint N (l + 1) := by
          rw [h3]
          exact columnPoint_add_single l
        have h5 : l + 1 < N := by
          by_contra h6
          have h7 : l + 1 = N := by omega
          rw [h4, h7] at hv'
          refine (mem_column.1 hv').2 ?_
          change ((N : ℕ) : ZMod N) = 0
          exact ZMod.natCast_self N
        refine (mem_filter.1 he).2 ?_
        have h6 : l ≠ k := fun h ↦ hne (by rw [he₀, h3, h])
        change v ∈ S' ↔ v + Pi.single none 1 ∈ S'
        have h7 : (v ∈ S' ↔ l ≤ k) := ⟨fun h ↦ (mem_filter.1 h).2, fun h ↦ mem_filter.2 ⟨hv, h⟩⟩
        have h8 : (v + Pi.single none 1 ∈ S' ↔ l + 1 ≤ k) := by
          rw [h4]
          refine ⟨fun h ↦ ?_, fun h ↦ mem_filter.2 ⟨h4 ▸ hv', ?_⟩⟩
          · have h9 := (mem_filter.1 h).2
            rwa [hval _ h5] at h9
          · rwa [hval _ h5]
        rw [h7, h8]
        omega
      · exact (not_mem_column_add hv i).1 hv'
    rw [sum_eq_single e₀ (fun e he hne ↦ by rw [hzero e he hne, zero_mul])
      fun h ↦ (h he₀S).elim]
    have hout : outEnd (bsrc _) (bdst _) S' e₀ = columnPoint N (k + 1) := by
      rw [outEnd, ite_eq_left (show bsrc _ e₀ ∈ S' from hx), hd]
    rw [hout, pow_succ']
    have h1 := ih (k + 1) (by omega) (by omega)
    have h2 : c e₀ ≤ t none := by
      rw [hc]
      unfold Ising.inner
      split_ifs
      · exact le_rfl
      · exact ht none
    have hin2 : ∀ e, 0 ≤ Ising.inner (bsrc _) (bdst _) S' c e ∧
        Ising.inner (bsrc _) (bdst _) S' c e ≤ 1 := fun e ↦ by
      unfold Ising.inner
      split_ifs
      · exact hin e
      · exact ⟨le_rfl, zero_le_one⟩
    have h3 := mean_pair_le_one (src := bsrc _) (dst := bdst _) (fun e ↦ (hin2 e).1)
      (fun e ↦ (hin2 e).2) (columnPoint N k) (inEnd (bsrc _) (bdst _) S' e₀)
    have h4 : 0 ≤ mean (bsrc _) (bdst _) c fun σ ↦
        spin {columnPoint N (k + 1)} σ * spin {columnPoint N j} σ :=
      mean_nonneg (fun e ↦ (hin e).1) (fun e ↦ (hin e).2)
        ((isPositive_spin _).mul (isPositive_spin _))
    refine mul_le_mul h2 ((mul_le_of_le_one_left h4 h3).trans h1) ?_ (ht none)
    exact mul_nonneg (mean_nonneg (fun e ↦ (hin2 e).1) (fun e ↦ (hin2 e).2)
      ((isPositive_spin _).mul (isPositive_spin _))) h4

/-- **The correlations in the open chain.** -/
theorem mean_column_le (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) {j k : ℕ} (hj : j < N) (hk : k < N)
    (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) :
    mean (bsrc _) (bdst _) (Ising.inner (bsrc _) (bdst _) (column N)
      (dirCoupling (sides 3 N) t)) (fun σ ↦ spin {columnPoint N k} σ *
        spin {columnPoint N j} σ) ≤ t none ^ ((j - k) + (k - j)) := by
  rcases le_total k j with h | h
  · have h1 := mean_column_forward ht ht1 hj (j - k) k hk1 (by omega)
    rwa [Nat.sub_eq_zero_of_le h, add_zero]
  · have h1 := mean_column_forward ht ht1 hk (k - j) j hj1 (by omega)
    rw [Nat.sub_eq_zero_of_le h, zero_add]
    simpa only [mul_comm] using h1

theorem sum_pow_dist_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (k N : ℕ) :
    ∑ j ∈ range N, w ^ ((j - k) + (k - j)) ≤ 2 / (1 - w) := by
  have hs := summable_geometric_of_lt_one hw hw1
  have h1 : ∀ j ∈ range N, w ^ ((j - k) + (k - j)) ≤
      (if k ≤ j then w ^ (j - k) else 0) + if j ≤ k then w ^ (k - j) else 0 := fun j _ ↦ by
    have h2 := pow_nonneg hw (j - k)
    have h3 := pow_nonneg hw (k - j)
    rcases le_total k j with h | h
    · rw [Nat.sub_eq_zero_of_le h, add_zero, ite_eq_left h]
      split_ifs <;> linarith
    · rw [Nat.sub_eq_zero_of_le h, zero_add, ite_eq_left h]
      split_ifs <;> linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  have h2 : ∑ j ∈ range N with k ≤ j, w ^ (j - k) ≤ (1 - w)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hw hw1,
      ← sum_image (f := fun i ↦ w ^ i) (g := fun j ↦ j - k) fun i hi j hj h ↦ by
        have h3 := (mem_filter.1 hi).2
        have h4 := (mem_filter.1 hj).2
        have h5 : i - k = j - k := h
        omega]
    exact hs.sum_le_tsum _ fun n _ ↦ pow_nonneg hw n
  have h3 : ∑ j ∈ range N with j ≤ k, w ^ (k - j) ≤ (1 - w)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hw hw1,
      ← sum_image (f := fun i ↦ w ^ i) (g := fun j ↦ k - j) fun i hi j hj h ↦ by
        have h3 := (mem_filter.1 hi).2
        have h4 := (mem_filter.1 hj).2
        have h5 : k - i = k - j := h
        omega]
    exact hs.sum_le_tsum _ fun n _ ↦ pow_nonneg hw n
  rw [div_eq_mul_inv]
  linarith

/-- The sum of the correlations to the boundary of the column. -/
theorem exitWeight_column_le {u w : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w) (hw1 : w < 1)
    (htn : t none = w) (hts : ∀ i, t (some i) = u) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ N) :
    exitWeight (sides 3 N) t (column N) (columnPoint N k) ≤ 8 * u / (1 - w) + 2 * w ^ (k - 1) := by
  have ht : ∀ i, 0 ≤ t i := by rintro (- | i) <;> simp only [htn, hts, hu, hw]
  have ht1 : ∀ i, t i ≤ 1 := by rintro (- | i) <;> simp only [htn, hts, hu1, hw1.le]
  set g : Box (sides 3 N) → ℝ := fun v ↦ mean (bsrc _) (bdst _) (Ising.inner (bsrc _) (bdst _)
    (column N) (dirCoupling (sides 3 N) t)) fun σ ↦ spin {columnPoint N k} σ * spin {v} σ with hg
  have hin := inner_column_mem ht ht1 (column N)
  have hg0 : ∀ v, 0 ≤ g v := fun v ↦ mean_nonneg (fun e ↦ (hin e).1) (fun e ↦ (hin e).2)
    ((isPositive_spin _).mul (isPositive_spin _))
  have hgle : ∀ j, 1 ≤ j → j < N → g (columnPoint N j) ≤ w ^ ((j - k) + (k - j)) :=
    fun j hj1 hj ↦ by
      have h1 := mean_column_le ht ht1 hj (by omega) hj1 hk1
      rwa [htn] at h1
  rw [exitWeight, sum_leaving_box (column N) fun v i ↦ t i * g v]
  -- one vertex of the column
  have hv : ∀ v ∈ column N, ∑ i, ((if v + Pi.single i 1 ∈ column N then 0 else t i * g v) +
      if v - Pi.single i 1 ∈ column N then 0 else t i * g v) ≤ 4 * u * g v +
        ((if timeVal v = N - 1 then w ^ (k - 1) else 0) +
          if timeVal v = 1 then w ^ (k - 1) else 0) := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := eq_columnPoint hv
    set l := timeVal v with hl
    have hlN : l < N := timeVal_lt _
    have hgv : g v ≤ w ^ ((l - k) + (k - l)) := by
      have h3 := hgle l h1 hlN
      rwa [← h2] at h3
    have hwg : ∀ n, n ≤ (l - k) + (k - l) → w * g v ≤ w ^ n := fun n hn ↦
      (mul_le_of_le_one_left (hg0 v) hw1.le).trans
        (hgv.trans (pow_le_pow_of_le_one hw hw1.le hn))
    have hpw := pow_nonneg hw (k - 1)
    rw [Fintype.sum_option, Fin.sum_univ_two]
    have h3 := not_mem_column_add hv 0
    have h4 := not_mem_column_add hv 1
    rw [ite_eq_right h3.1, ite_eq_right h3.2, ite_eq_right h4.1, ite_eq_right h4.2, hts, hts, htn]
    have h5 : (if v + Pi.single none 1 ∈ column N then 0 else w * g v) ≤
        if l = N - 1 then w ^ (k - 1) else 0 := by
      by_cases h6 : l = N - 1
      · rw [ite_eq_left h6]
        split_ifs
        · exact hpw
        · exact hwg _ (by omega)
      · have h7 : v + Pi.single none 1 = columnPoint N (l + 1) := by
          rw [h2]
          exact columnPoint_add_single l
        rw [ite_eq_right h6, h7, ite_eq_left (columnPoint_mem (by omega) (by omega))]
    have h6 : (if v - Pi.single none 1 ∈ column N then 0 else w * g v) ≤
        if l = 1 then w ^ (k - 1) else 0 := by
      by_cases h6 : l = 1
      · rw [ite_eq_left h6]
        split_ifs
        · exact hpw
        · exact hwg _ (by omega)
      · have h7 : v - Pi.single none 1 = columnPoint N (l - 1) := by
          rw [sub_eq_iff_eq_add, columnPoint_add_single, Nat.sub_add_cancel h1]
          exact h2
        rw [ite_eq_right h6, h7, ite_eq_left (columnPoint_mem (by omega) (by omega))]
    linarith
  refine (sum_le_sum hv).trans ?_
  -- the column as an interval
  have hsum : ∀ F : ℕ → ℝ, (∀ j, 0 ≤ F j) → ∑ v ∈ column N, F (timeVal v) ≤
      ∑ j ∈ range N, F j := fun F hF ↦ by
    rw [← sum_image (f := F) (g := fun v : Box (sides 3 N) ↦ timeVal v)
      fun v hv v' hv' h ↦ by
        rw [(eq_columnPoint hv).2, (eq_columnPoint hv').2]
        exact congrArg (columnPoint N) h]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hF j
    obtain ⟨v, -, rfl⟩ := mem_image.1 hj
    exact mem_range.2 (timeVal_lt _)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hpw := pow_nonneg hw (k - 1)
  have h1 : ∑ v ∈ column N, g v ≤ 2 / (1 - w) := by
    refine (sum_le_sum fun v hv ↦ ?_).trans ((hsum (fun j ↦ w ^ ((j - k) + (k - j)))
      fun j ↦ pow_nonneg hw _).trans (sum_pow_dist_le hw hw1 k N))
    obtain ⟨h1, h2⟩ := eq_columnPoint hv
    have h3 := hgle _ h1 (timeVal_lt _)
    rwa [← h2] at h3
  have h2 : ∀ j₀, ∑ v ∈ column N, (if timeVal v = j₀ then w ^ (k - 1) else 0) ≤
      w ^ (k - 1) := fun j₀ ↦ by
    refine (hsum (fun j ↦ if j = j₀ then w ^ (k - 1) else 0) fun j ↦ by
      split_ifs
      exacts [hpw, le_rfl]).trans ?_
    rw [sum_ite_eq']
    split_ifs
    exacts [le_rfl, hpw]
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu)
  have h4 : 4 * u * (2 / (1 - w)) = 8 * u / (1 - w) := by ring
  linarith [h2 (N - 1), h2 1]

/-- **The finite criterion holds for a weak electric term.** -/
theorem hasFiniteCriterion_of_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (hab : 64 * a ≤ -β) :
    HasFiniteCriterion a β := by
  set b : ℝ := -(2 * β) with hb
  have hb0 : 0 < b := by linarith
  obtain ⟨R, hR⟩ := exists_nat_ge (14 / b)
  refine ⟨2, R, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (⌈2 * b⌉₊ + 3)] with m hm
  have hk : (0 : ℝ) < m + 1 := by positivity
  have hm1 : 2 * b ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  set N := (R + 1) * (m + 1) with hN
  have hN4 : 4 ≤ N := by
    have : 1 * (m + 1) ≤ (R + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  set r : ℝ := b / (m + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, div_le_iff₀ hk]
    linarith
  set s : ℝ := a / (m + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  set u := spaceCoupling s with hu
  set w := timeCoupling r with hw
  have hw0 : 0 ≤ w := timeCoupling_nonneg hr0.le
  have hw1 : w < 1 := timeCoupling_lt_one hr0
  have hu2 : u ≤ 2 * s := by
    have h1 := Real.add_one_le_exp (-(2 * s))
    have h2 := Real.exp_pos (-(2 * s))
    rw [hu, spaceCoupling, div_le_iff₀ (by linarith)]
    nlinarith
  have htanh : r / 2 ≤ Real.tanh r := by
    have h1 : Real.tanh r * (1 + Real.exp (-(2 * r))) = 1 - Real.exp (-(2 * r)) := by
      have h2 : Real.exp (-(2 * r)) = Real.exp (-r) * Real.exp (-r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2]
      have h4 := Real.exp_pos r
      have h5 := Real.exp_pos (-r)
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (Real.exp (-r) / 2 + Real.exp (-r) / 2) * h3
    have h2 : Real.exp (-(2 * r)) ≤ 1 / (1 + 2 * r) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (2 * r)])
    have h3 : Real.exp (-(2 * r)) ≤ 1 - r := by
      refine h2.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 := Real.exp_pos (-(2 * r))
    have h5 := tanh_nonneg hr0.le
    nlinarith
  have hw2 : w ≤ 1 - r / 2 := by
    have h1 := Real.tanh_lt_one r
    have h2 := tanh_nonneg hr0.le
    rw [hw, timeCoupling, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨column N, disjoint_column, columnPoint N (N / 2),
    columnPoint_mem (by omega) (by omega), ?_⟩
  refine (exitWeight_column_le (t := stepPlane a β m) (u := u) (w := w) (spaceCoupling_nonneg hs0)
    (spaceCoupling_lt_one s).le hw0 hw1 rfl (fun _ ↦ rfl) (by omega) (by omega)).trans ?_
  have h1 : 8 * u / (1 - w) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : 64 * s ≤ r / 2 := by
      rw [hs, hr, ← mul_div_assoc, div_div, div_le_div_iff₀ hk (by positivity)]
      nlinarith
    linarith
  have h2 : w ^ (N / 2 - 1) ≤ 1 / 8 := by
    have h3 : w ≤ Real.exp (-(r / 2)) := hw2.trans (by linarith [Real.add_one_le_exp (-(r / 2))])
    refine (pow_le_pow_left₀ hw0 h3 _).trans ?_
    rw [← Real.exp_natCast_mul]
    have h4 : (N : ℝ) / 2 - 2 ≤ (N / 2 - 1 : ℕ) := by
      have h5 : N ≤ 2 * (N / 2 - 1) + 4 := by omega
      have h6 : (N : ℝ) ≤ 2 * (N / 2 - 1 : ℕ) + 4 := by exact_mod_cast h5
      linarith
    have h5 : r * N = b * (R + 1) := by
      rw [hr, hN]
      push_cast
      field_simp
    have h6 : 14 ≤ b * R := by
      rw [div_le_iff₀ hb0] at hR
      linarith
    have h7 : ((N / 2 - 1 : ℕ) : ℝ) * -(r / 2) ≤ -3 := by
      nlinarith [mul_le_mul_of_nonneg_right h4 hr0.le]
    refine (Real.exp_le_exp.2 h7).trans ?_
    have h8 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h9 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [h9]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ zero_le_two h8 3
  linarith

/-- **Two static charges have a bounded energy for a weak electric term**, at zero temperature in
two dimensions: for `0 ≤ 64 a ≤ -β`, `β < 0`, `E_{xy} - E₀ ≤ C` on every torus `(ℤ/L)²`, for charges
in any position. -/
theorem hasBoundedEnergy_of_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (hab : 64 * a ≤ -β) :
    HasBoundedEnergy a β :=
  (hasFiniteCriterion_of_le ha hβ hab).hasBoundedEnergy ha hβ

end GroupElement

end LGT

end
