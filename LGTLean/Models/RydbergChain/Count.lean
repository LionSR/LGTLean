/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RydbergChain.BlockCount
import LGTLean.Models.RydbergChain.Fragments

/-!
# The number of fragments

The fragments of the constrained Rydberg chain with `N` atoms, padded with two atoms in the ground
state at each end (arXiv:2505.18143v1, `main.tex`, line 78), correspond to the nonempty words in the
letters `charged` and `neutral`, of lengths `3` and `4`, whose length is at most `N + 5` and has the
parity of `N + 5` (`mem_patterns`). Hence their number is
```
a_{N+6} + a_{N+5} + a_{N+4} - 1,    a_{n+4} = a_{n+1} + a_n,
```
with `a = blockCount` (`card_fragment_add_one`), and it grows as a positive multiple of `η^N`, where
`η = 1.2207…` is the positive root of `η⁴ = η + 1` (`exists_tendsto_card_fragment_div`). The source
finds "`N_Krylov ∝ 1.22^{N_a}`" from a numerical plot of its sum of binomial coefficients (line
735). -/

open Filter Topology

namespace LGT.RydbergChain

variable {N : ℕ}

/-- The length of a pattern of net charges: a cluster and the least vacuum next to it take `3` sites
if it has a net charge and `4` sites if it has none. -/
def weight (p : List Bool) : ℕ := (p.map fun c ↦ minRun c + 1).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl

@[simp] theorem weight_cons (c : Bool) (p : List Bool) :
    weight (c :: p) = minRun c + 1 + weight p := by simp [weight]

/-- The patterns of a given length. -/
def patternsOfWeight : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => ∅
  | 2 => ∅
  | 3 => {[true]}
  | n + 4 => (patternsOfWeight (n + 1)).image (true :: ·) ∪ (patternsOfWeight n).image (false :: ·)

theorem mem_patternsOfWeight {n : ℕ} {p : List Bool} :
    p ∈ patternsOfWeight n ↔ weight p = n := by
  induction n using patternsOfWeight.induct generalizing p with
  | case1 => rcases p with _ | ⟨_ | _, p⟩ <;> simp [patternsOfWeight, minRun]
  | case2 => rcases p with _ | ⟨_ | _, p⟩ <;> simp [patternsOfWeight, minRun] <;> omega
  | case3 => rcases p with _ | ⟨_ | _, p⟩ <;> simp [patternsOfWeight, minRun] <;> omega
  | case4 =>
    rcases p with _ | ⟨_ | _, p⟩
    · simp [patternsOfWeight]
    · simp [patternsOfWeight, minRun]; omega
    · rcases p with _ | ⟨_ | _, p⟩ <;> simp [patternsOfWeight, minRun]
  | case5 n ih1 ih2 =>
    rcases p with _ | ⟨_ | _, p⟩
    · simp [patternsOfWeight]
    · simp [patternsOfWeight, minRun, ih2]; omega
    · simp [patternsOfWeight, minRun, ih1]; omega

theorem card_patternsOfWeight (n : ℕ) : (patternsOfWeight n).card = blockCount n := by
  induction n using patternsOfWeight.induct with
  | case1 | case2 | case3 | case4 => simp [patternsOfWeight, blockCount]
  | case5 n ih1 ih2 =>
    rw [patternsOfWeight, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
      (List.cons_injective), Finset.card_image_of_injective _ (List.cons_injective), ih1, ih2,
      blockCount]
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨p, _, rfl⟩ q _
    simp

/-- The patterns of net charges of the configurations of `N` atoms. -/
def patterns (N : ℕ) : Finset (List Bool) :=
  ((Finset.range ((N + 5) / 2 + 1)).biUnion fun k ↦ patternsOfWeight (N + 5 - 2 * k)).erase []

theorem mem_patterns {p : List Bool} :
    p ∈ patterns N ↔ p ≠ [] ∧ ∃ k, weight p + 2 * k = N + 5 := by
  simp only [patterns, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_range,
    mem_patternsOfWeight]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by omega⟩

theorem card_patterns_add_one (N : ℕ) :
    (patterns N).card + 1 = blockCount (N + 6) + blockCount (N + 5) + blockCount (N + 4) := by
  have h := sum_blockCount (n := N + 5) (by omega)
  have hU : ((Finset.range ((N + 5) / 2 + 1)).biUnion
      fun k ↦ patternsOfWeight (N + 5 - 2 * k)).card =
      ∑ k ∈ Finset.range ((N + 5) / 2 + 1), blockCount (N + 5 - 2 * k) := by
    rw [Finset.card_biUnion]
    · simp only [card_patternsOfWeight]
    · intro i hi j hj hij
      replace hi := Finset.mem_range.1 hi
      replace hj := Finset.mem_range.1 hj
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      rw [mem_patternsOfWeight] at hp hp'
      omega
  rw [show N + 5 + 1 = N + 6 from rfl, show N + 5 - 1 = N + 4 from rfl, ← hU] at h
  rw [← h, patterns]
  rcases Nat.mod_two_eq_zero_or_one (N + 5) with h2 | h2
  · rw [h2, Nat.add_zero]
    refine Finset.card_erase_add_one (Finset.mem_biUnion.2 ⟨(N + 5) / 2, ?_, ?_⟩)
    · rw [Finset.mem_range]
      omega
    · rw [mem_patternsOfWeight, weight_nil]
      omega
  · rw [Finset.erase_eq_of_notMem, h2]
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_patternsOfWeight, weight_nil]
    rintro ⟨k, hk, hk'⟩
    omega

theorem exists_runLength_eq {l : List ℕ} (hl : ∀ m ∈ l, 1 ≤ m) :
    ∃ k, weight (pattern l) + 2 * k = runLength l := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons m l ih =>
    obtain ⟨k, hk⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rcases (hl m (by simp)).eq_or_lt with rfl | hm
    · exact ⟨k + 1, by simp; omega⟩
    · obtain ⟨i, hi⟩ := exists_eq_minRun_add hm
      refine ⟨k + i, ?_⟩
      rw [pattern_cons hm, weight_cons, runLength_cons]
      omega

theorem pattern_map_minRun (p : List Bool) : pattern (p.map minRun) = p := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [List.map_cons, pattern_cons (two_le_minRun c), ih, minRun_mod_two]

theorem runLength_map_minRun (p : List Bool) : runLength (p.map minRun) = weight p := by
  simp [runLength, weight, Function.comp_def]

/-- The pattern of net charges of a configuration. -/
noncomputable def Config.pattern (c : Config N) : List Bool := RydbergChain.pattern (runs c)

theorem pattern_mem_patterns (c : Config N) : c.pattern ∈ patterns N := by
  rw [mem_patterns]
  constructor
  · have hl := isRunList_runs c
    have hN := runLength_runs c
    unfold Config.pattern
    cases h : runs c with
    | nil => simp [h] at hN
    | cons m l =>
      rw [h] at hl
      simp [pattern_cons (hl.two_le_head m (by simp))]
  · rw [← runLength_runs c]
    exact exists_runLength_eq (isRunList_runs c).one_le

theorem exists_pattern_eq {p : List Bool} (hp : p ∈ patterns N) :
    ∃ c : Config N, c.pattern = p := by
  obtain ⟨h0, k, hk⟩ := mem_patterns.1 hp
  obtain ⟨c, p, rfl⟩ := List.exists_cons_of_ne_nil h0
  have hc := two_le_minRun c
  have hall : ∀ m ∈ (minRun c + 2 * k) :: p.map minRun, 2 ≤ m := by
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
      exact two_le_minRun d
  have hl : IsRunList ((minRun c + 2 * k) :: p.map minRun) :=
    ⟨fun m hm ↦ by have := hall m hm; omega, fun m hm ↦ hall m (List.mem_of_mem_head? hm),
      fun m hm ↦ hall m (List.mem_of_getLast? hm)⟩
  obtain ⟨d, hd⟩ := exists_config (N := N) hl (by
    rw [runLength_cons, runLength_map_minRun, ← hk, weight_cons]; ring)
  refine ⟨d, ?_⟩
  rw [Config.pattern, hd, pattern_cons (by omega), pattern_map_minRun, Nat.add_mul_mod_self_left,
    minRun_mod_two]

/-- The fragments are the patterns of net charges that fit into the chain. -/
noncomputable def fragmentEquiv (N : ℕ) : Fragment N ≃ patterns N :=
  Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.lift (fun c ↦ ⟨c.pattern, pattern_mem_patterns c⟩)
      fun c c' w _ ↦ Subtype.ext ((reachable_iff c c').1 w.reachable))
    ⟨by
      intro F F'
      induction F using SimpleGraph.ConnectedComponent.ind
      induction F' using SimpleGraph.ConnectedComponent.ind
      intro h
      exact SimpleGraph.ConnectedComponent.sound ((reachable_iff _ _).2 (congrArg Subtype.val h)),
    fun ⟨p, hp⟩ ↦ by
      obtain ⟨c, hc⟩ := exists_pattern_eq hp
      exact ⟨(fragmentGraph N).connectedComponentMk c, Subtype.ext hc⟩⟩

@[simp] theorem fragmentEquiv_mk (c : Config N) :
    (fragmentEquiv N ((fragmentGraph N).connectedComponentMk c) : List Bool) = c.pattern := rfl

/-- The exact number of fragments of the chain with `N` atoms. -/
theorem card_fragment_add_one (N : ℕ) :
    Nat.card (Fragment N) + 1 = blockCount (N + 6) + blockCount (N + 5) + blockCount (N + 4) := by
  rw [Nat.card_congr (fragmentEquiv N), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_patterns_add_one]

theorem tendsto_growth_pow_inv : Tendsto (fun n : ℕ ↦ (growth ^ n)⁻¹) atTop (𝓝 0) := by
  have h1 : 1 < growth := by linarith [le_growth]
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt h1)

/-- The number of fragments is asymptotic to a positive multiple of `η^N`, where `η⁴ = η + 1`. -/
theorem exists_tendsto_card_fragment_div :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun N ↦ (Nat.card (Fragment N) : ℝ) / growth ^ N) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := exists_tendsto_blockCount_div
  have hg := growth_pos
  have h' (i : ℕ) : Tendsto (fun N ↦ (blockCount (N + i) : ℝ) / growth ^ N) atTop
      (𝓝 (c * growth ^ i)) := by
    refine ((h.comp (tendsto_add_atTop_nat i)).mul_const (growth ^ i)).congr fun N ↦ ?_
    simp only [Function.comp_apply, pow_add]
    field_simp
  refine ⟨c * growth ^ 6 + c * growth ^ 5 + c * growth ^ 4 - 0, by rw [sub_zero]; positivity,
    ((((h' 6).add (h' 5)).add (h' 4)).sub tendsto_growth_pow_inv).congr fun N ↦ ?_⟩
  have := card_fragment_add_one N
  have e : (Nat.card (Fragment N) : ℝ) =
      blockCount (N + 6) + blockCount (N + 5) + blockCount (N + 4) - 1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  rw [e]
  ring

end LGT.RydbergChain
