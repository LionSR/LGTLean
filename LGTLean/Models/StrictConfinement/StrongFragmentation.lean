/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrictConfinement.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Strong fragmentation from strict confinement

For the spin chain of arXiv:1912.04300v3, `manuscript_v3.tex`, with `L` spins, the source reads
from numerical values (line 119) that "the ratio of the dimension of the largest emergent subsector
within the largest `(n_DW, Sᶻ)` sector to that of the whole sector decreases exponentially with
`L`". This file proves it, with `φ` the golden ratio:

* every fragment has at most the Fibonacci number `F_L ≤ φ^{L-1}` of configurations
  (`Fragment.dim_le`);
* the largest sector has at least `2^{L-2} / L²` configurations (`two_pow_le_sectorDim`);
* so the ratio is at most `(4 / φ) L² (φ / 2)^L`, where `φ / 2 = 0.809…`
  (`Fragment.dim_div_sectorDim_le`), and converges to zero (`tendsto_ratio`).

The bound is an upper bound; the exact rate of the decay is not determined here.

**The proof.** On the bonds the moves are `110 ↔ 011`: a pair of neighbouring domain walls moves by
one bond, and it can pass a further domain wall. So the word that is left after deleting pairs `11`
is conserved (`reduced`, `reduced_bonds_eq_of_adj`). A word is determined by the reduced word and
the positions of the deleted pairs (`merge_skeleton`), and these positions form a tiling by pieces
of the lengths one and two (`mem_tilings`). The reduction to such words is standard for diffusing
dimers; the source uses the equivalent root configurations.
-/

open Filter Topology Finset
open scoped goldenRatio

namespace LGT.StrictConfinement

variable {n : ℕ}

/-! ### The conserved word -/

/-- Put a letter in front of a reduced word, and delete the pair `11` if one arises. -/
def push : Bool → List Bool → List Bool
  | true, true :: w => w
  | b, w => b :: w

/-- The word that is left after deleting pairs `11`. -/
def reduced (w : List Bool) : List Bool := w.foldr push []

theorem reduced_cons (b : Bool) (w : List Bool) : reduced (b :: w) = push b (reduced w) := rfl

/-- A reduced word has no pair `11` at its beginning. -/
theorem reduced_ne (w v : List Bool) : reduced w ≠ true :: true :: v := by
  suffices h : (reduced w).IsChain fun x y ↦ ¬(x = true ∧ y = true) by
    intro e
    rw [e, List.isChain_cons_cons] at h
    exact h.1 ⟨rfl, rfl⟩
  induction w with
  | nil => simp [reduced]
  | cons b w ih =>
    rw [reduced_cons]
    rcases h : reduced w with _ | ⟨c, r⟩
    · cases b <;> simp [push]
    · rw [h] at ih
      cases b <;> cases c <;> simp only [push, List.isChain_cons_cons]
      · exact ⟨by simp, ih⟩
      · exact ⟨by simp, ih⟩
      · exact ⟨by simp, ih⟩
      · exact ih.tail

/-- A pair `11` can be deleted. -/
theorem push_true_push_true (w : List Bool) :
    push true (push true (reduced w)) = reduced w := by
  rcases h : reduced w with _ | ⟨_ | _, _ | ⟨_ | _, r⟩⟩
  all_goals first | rfl | exact absurd h (reduced_ne w r)

theorem reduced_append (u v v' : List Bool) (h : reduced v = reduced v') :
    reduced (u ++ v) = reduced (u ++ v') := by
  induction u with
  | nil => exact h
  | cons b u ih => rw [List.cons_append, List.cons_append, reduced_cons, reduced_cons, ih]

/-- The reduced word of the bonds is conserved. -/
theorem reduced_bonds_eq_of_adj {s s' : Config n} (h : (moveGraph n).Adj s s') :
    reduced (bonds (word s)) = reduced (bonds (word s')) := by
  obtain ⟨u, v, a, b, h1, h2⟩ := exists_word_eq h
  rw [h1, h2, bonds_append, bonds_append u ((!b) :: _)]
  refine reduced_append _ _ _ ?_
  have key (w : List Bool) :
      reduced (true :: true :: false :: w) = reduced (false :: true :: true :: w) := by
    have e := push_true_push_true (false :: w)
    simp only [reduced_cons] at e ⊢
    rw [e, push_true_push_true]
  cases a <;> cases b <;> simp [bonds, key]

/-! ### Words and tilings -/

/-- The positions of the deleted pairs: `true` for a pair, `false` for a letter that remains. -/
def skeleton : List Bool → List Bool
  | [] => []
  | false :: w => false :: skeleton w
  | [true] => [false]
  | true :: true :: w => true :: skeleton w
  | true :: false :: w => false :: false :: skeleton w

/-- Put the letters of the second word at the places marked by `false`, and pairs `11` at the
others. -/
def merge : List Bool → List Bool → List Bool
  | true :: t, w => true :: true :: merge t w
  | false :: t, b :: w => b :: merge t w
  | _, _ => []

/-- A word is determined by its reduced word and the positions of the deleted pairs. -/
theorem merge_skeleton (w : List Bool) : merge (skeleton w) (reduced w) = w := by
  induction w using skeleton.induct with
  | case1 => rfl
  | case2 w ih => simp [skeleton, reduced_cons, push, merge, ih]
  | case3 => rfl
  | case4 w ih => simp [skeleton, reduced_cons, push_true_push_true, merge, ih]
  | case5 w ih => simp [skeleton, reduced_cons, push, merge, ih]

/-- The words of pieces of the lengths one (`false`) and two (`true`) with total length `n`. -/
def tilings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false]}
  | n + 2 => (tilings (n + 1)).image (false :: ·) ∪ (tilings n).image (true :: ·)

theorem card_tilings (n : ℕ) : (tilings n).card = Nat.fib (n + 1) := by
  induction n using tilings.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih1 ih2 =>
    rw [tilings, Nat.fib_add_two (n := n + 1), add_comm (Nat.fib _), card_union_of_disjoint,
      card_image_of_injective _ List.cons_injective, card_image_of_injective _ List.cons_injective,
      ih1, ih2]
    simp only [disjoint_left, mem_image, not_exists, not_and]
    rintro _ ⟨v, _, rfl⟩ u _
    simp

theorem false_cons_mem_tilings {n : ℕ} {w : List Bool} (h : w ∈ tilings n) :
    false :: w ∈ tilings (n + 1) := by
  cases n with
  | zero => simp_all [tilings]
  | succ n => exact mem_union_left _ (mem_image_of_mem _ h)

theorem mem_tilings (w : List Bool) : skeleton w ∈ tilings w.length := by
  induction w using skeleton.induct with
  | case1 => simp [skeleton, tilings]
  | case2 w ih => exact false_cons_mem_tilings ih
  | case3 => simp [skeleton, tilings]
  | case4 w ih => exact mem_union_right _ (mem_image_of_mem _ ih)
  | case5 w ih => exact false_cons_mem_tilings (false_cons_mem_tilings ih)

/-! ### The size of a fragment -/

@[simp] theorem length_word (s : Config n) : (word s).length = n + 3 := by simp [word]

theorem length_bonds (w : List Bool) : (bonds w).length = w.length - 1 := by
  induction w using bonds.induct with
  | case1 a b l ih => simp_all [bonds]
  | case2 w h =>
    rcases w with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · rfl
    · exact absurd rfl (h a b l)

/-- A word is determined by its first letter and its bonds. -/
theorem eq_of_bonds_eq {a : Bool} {w w' : List Bool} (h : bonds (a :: w) = bonds (a :: w')) :
    w = w' := by
  induction w generalizing a w' with
  | nil => cases w' <;> simp_all [bonds]
  | cons b w ih =>
    cases w' with
    | nil => simp [bonds] at h
    | cons c w' =>
      simp only [bonds, List.cons.injEq, Bool.xor_right_inj] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih h]

theorem word_eq_cons (s : Config n) :
    word s = false :: (List.range (n + 2)).map fun i ↦ spin s (i + 1) := by
  rw [word, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem word_injective : Function.Injective (word (n := n)) := by
  intro s s' h
  ext i
  have := List.map_inj_left.1 h (i + 1) (List.mem_range.2 (by omega))
  have hi : (i : ℕ) ≤ n := by omega
  simpa [spin, hi] using this

theorem bonds_word_injective : Function.Injective fun s : Config n ↦ bonds (word s) := by
  intro s s' h
  apply word_injective
  simp only [word_eq_cons] at h ⊢
  rw [eq_of_bonds_eq h]

theorem reduced_bonds_eq_of_reachable {s s' : Config n} (h : (moveGraph n).Reachable s s') :
    reduced (bonds (word s)) = reduced (bonds (word s')) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih => rw [reduced_bonds_eq_of_adj h, ih]

/-- Every fragment of the chain with `L = n + 3` spins has at most `F_L` configurations. -/
theorem Fragment.dim_le (F : Fragment n) : F.dim ≤ Nat.fib (n + 3) := by
  refine le_trans ?_ (card_tilings (n + 2)).le
  rw [Fragment.dim, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun s ↦ skeleton (bonds (word s))) (fun s _ ↦ ?_) ?_
    (Finset.finite_toSet _)
  · have := mem_tilings (bonds (word s))
    rwa [length_bonds, length_word] at this
  · intro s hs s' hs' h
    apply bonds_word_injective
    have hr := reduced_bonds_eq_of_reachable (SimpleGraph.ConnectedComponent.exact
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hs |>.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hs').symm))
    change skeleton _ = skeleton _ at h
    change bonds _ = bonds _
    rw [← merge_skeleton (bonds (word s)), h, hr, merge_skeleton]

/-! ### The largest sector -/

theorem sum_intSign (w : List Bool) : (w.map intSign).sum = 2 * w.count true - w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [intSign, ih] <;> ring

/-- There are at most `L²` symmetry sectors, so the largest one has at least `2^{L-2} / L²`
configurations, with `L = n + 3`. -/
theorem two_pow_le_sectorDim {q : ℕ × ℤ} (hq : ∀ q', sectorDim n q' ≤ sectorDim n q) :
    2 ^ (n + 1) ≤ (n + 3) ^ 2 * sectorDim n q := by
  classical
  let Q : Finset (ℕ × ℤ) :=
    range (n + 3) ×ˢ (range (n + 3)).image fun k : ℕ ↦ (2 * k - (n + 3) : ℤ)
  have hQ : Q.card ≤ (n + 3) ^ 2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul (card_range _).le (card_image_le.trans (card_range _).le)
  have hmem : ∀ s ∈ (univ : Finset (Config n)), (domainWalls s, magnetization s) ∈ Q := by
    intro s _
    rw [mem_product, mem_range, mem_image]
    constructor
    · have := List.count_le_length (a := true) (l := bonds (word s))
      rw [length_bonds, length_word] at this
      change (bonds (word s)).count true < _
      omega
    · refine ⟨(word s).count true, ?_, ?_⟩
      · rw [mem_range, word_eq_cons, List.count_cons_of_ne (by simp)]
        refine lt_of_le_of_lt List.count_le_length ?_
        simp
      · change _ = ((word s).map intSign).sum
        rw [sum_intSign, length_word]
        push_cast
        rfl
  have h := card_le_mul_card_image_of_maps_to hmem (sectorDim n q) fun q' _ ↦ by
    refine le_trans (le_of_eq ?_) (hq q')
    rw [sectorDim, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [sector]
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm] at h
  exact h.trans (Nat.mul_le_mul_right _ hQ)

/-- There is a largest sector. -/
theorem exists_largest_sector (n : ℕ) : ∃ q, ∀ q', sectorDim n q' ≤ sectorDim n q := by
  have h : (Set.range (sectorDim n)).Finite := by
    refine (Set.finite_Iic (Nat.card (Config n))).subset ?_
    rintro _ ⟨q, rfl⟩
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := h.exists_maximal (Set.range_nonempty _)
  exact ⟨q, fun q' ↦ (le_total _ _).elim id fun h' ↦ hq ⟨q', rfl⟩ h'⟩

/-! ### The ratio -/

theorem fib_succ_le_goldenRatio_pow (k : ℕ) : (Nat.fib (k + 1) : ℝ) ≤ φ ^ k := by
  have h := Real.goldenRatio_mul_fib_succ_add_fib k
  have h0 : (0 : ℝ) ≤ Nat.fib k := Nat.cast_nonneg _
  refine le_of_mul_le_mul_left ?_ Real.goldenRatio_pos
  rw [← pow_succ', ← h]
  linarith

theorem goldenRatio_div_two_lt_one : φ / 2 < 1 := by
  linarith [Real.goldenRatio_lt_two]

/-- **Strong fragmentation.** In the chain with `L = n + 3` spins, any fragment is at most the part
`(4 / φ) L² (φ / 2)^L` of the largest sector with given numbers of domain walls and magnetization.
In particular this holds for the largest fragment in this sector. -/
theorem Fragment.dim_div_sectorDim_le (F : Fragment n) {q : ℕ × ℤ}
    (hq : ∀ q', sectorDim n q' ≤ sectorDim n q) :
    (F.dim : ℝ) / sectorDim n q ≤ 4 / φ * (n + 3 : ℕ) ^ 2 * (φ / 2) ^ (n + 3) := by
  have h1 : (F.dim : ℝ) ≤ φ ^ (n + 2) :=
    (Nat.cast_le.2 F.dim_le).trans (fib_succ_le_goldenRatio_pow _)
  have h2 : (2 : ℝ) ^ (n + 1) ≤ (n + 3 : ℕ) ^ 2 * sectorDim n q := by
    exact_mod_cast two_pow_le_sectorDim hq
  have h3 : 0 < (sectorDim n q : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) (sectorDim n q)).eq_or_lt with h | h
    · rw [← h, mul_zero] at h2
      exact absurd h2 (not_le.2 (by positivity))
    · exact h
  have hφ := Real.goldenRatio_pos
  rw [div_le_iff₀ h3]
  calc (F.dim : ℝ) ≤ φ ^ (n + 2) := h1
    _ = 4 / φ * (φ / 2) ^ (n + 3) * 2 ^ (n + 1) := by
      generalize φ = x at hφ
      rw [div_pow, pow_succ 2 (n + 2), pow_succ 2 (n + 1), pow_succ x (n + 2)]
      field_simp
      ring
    _ ≤ 4 / φ * (φ / 2) ^ (n + 3) * ((n + 3 : ℕ) ^ 2 * sectorDim n q) := by gcongr
    _ = _ := by ring

/-- The part of the largest sector in any fragment converges to zero, for every choice of a largest
sector and of a fragment for each length of the chain. -/
theorem tendsto_ratio (F : ∀ n, Fragment n) (q : ℕ → ℕ × ℤ)
    (hq : ∀ n q', sectorDim n q' ≤ sectorDim n (q n)) :
    Tendsto (fun n ↦ ((F n).dim : ℝ) / sectorDim n (q n)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := φ / 2) (by
    rw [abs_of_pos (by linarith [Real.goldenRatio_pos])]
    exact goldenRatio_div_two_lt_one)
  have h' := ((tendsto_add_atTop_iff_nat 3).2 h).const_mul (4 / φ)
  rw [mul_zero] at h'
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ (F n).dim_div_sectorDim_le (hq n)) ?_
  simpa only [mul_assoc] using h'

end LGT.StrictConfinement
