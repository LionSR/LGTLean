/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RydbergChain.Dimension
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Strong fragmentation of the constrained Rydberg chain, with its constants

For the "PPXPQ + QPXPP" chain of arXiv:2505.18143v1, `main.tex`, which the source maps to a
constrained `U(1)` lattice gauge theory, with `N` atoms and two atoms in the ground state added at
each end:

* the space without neighbouring excited atoms has the dimension `fib (N + 2)` (`card_config`);
* every fragment has at most `η^{2N+4}` configurations (`Fragment.dim_le`), where `η = 1.2207…` is
  the positive root of `η⁴ = η + 1`. Since `η² = 1.4902… < φ = 1.618…`, its part of the space is at
  most `η⁴ (η² / φ)^N`, so it vanishes exponentially (`Fragment.dim_div_le`,
  `growth_sq_div_lt_one`);
* exactly `a_{N+5} + 1` fragments are frozen, that is, have a single configuration
  (`card_frozen`), and their fraction converges to `1 - η⁻² = 0.3289…` (`tendsto_frozen_fraction`).

The source has the exact finite sums and reads the asymptotic statements from plots (line 735): "the
dimension of the largest fragment vanishes relative to the entire Hilbert space dimension […],
verifying strong fragmentation", and "the fraction of fragments that remain completely frozen
appears to rapidly approach `1/3`". The limit proved here refines the second reading. -/

open Filter Topology Finset
open scoped goldenRatio

namespace LGT.RydbergChain

variable {N : ℕ}

/-! ### The dimension of the space -/

/-- The words of length `n` without neighbouring excited atoms. -/
def blockadedWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | n + 2 => (blockadedWords (n + 1)).image (false :: ·) ∪
      (blockadedWords n).image fun w ↦ true :: false :: w

theorem mem_blockadedWords {n : ℕ} {w : List Bool} :
    w ∈ blockadedWords n ↔
      w.length = n ∧ w.IsChain (fun x y ↦ ¬(x = true ∧ y = true)) := by
  induction n using blockadedWords.induct generalizing w with
  | case1 => simp +contextual [blockadedWords, List.length_eq_zero_iff]
  | case2 => rcases w with _ | ⟨_ | _, _ | ⟨b, w⟩⟩ <;> simp [blockadedWords]
  | case3 n ih1 ih2 =>
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, w⟩⟩ <;>
      simp [blockadedWords, ih1, ih2, List.isChain_cons_cons]
    cases w <;> simp

theorem card_blockadedWords (n : ℕ) : (blockadedWords n).card = Nat.fib (n + 2) := by
  induction n using blockadedWords.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih1 ih2 =>
    rw [blockadedWords, card_union_of_disjoint, card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ (fun w w' h ↦ by simpa using h), ih1, ih2,
      Nat.fib_add_two (n := n + 2), add_comm]
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨p, _, rfl⟩ q _
    simp

/-- The space without neighbouring excited atoms has the dimension `F_{N+2}`. -/
theorem card_config (N : ℕ) : Nat.card (Config N) = Nat.fib (N + 2) := by
  have hinj : Function.Injective fun c : Config N ↦ List.ofFn c.val :=
    fun c c' h ↦ Subtype.ext (List.ofFn_injective h)
  have himg : Set.range (fun c : Config N ↦ List.ofFn c.val) = blockadedWords N := by
    ext w
    rw [Finset.mem_coe, mem_blockadedWords]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨List.length_ofFn, List.isChain_iff_getElem.2 fun i hi ↦ ?_⟩
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact c.property _ _ rfl
    · rintro ⟨rfl, hw⟩
      refine ⟨⟨w.get, fun i j hij ↦ ?_⟩, List.ofFn_get w⟩
      have h := List.isChain_iff_getElem.1 hw i (by omega)
      simpa only [List.get_eq_getElem, hij] using h
  rw [← card_blockadedWords, ← Set.ncard_coe_finset, ← himg, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

/-! ### The largest fragment -/

/-- Every fragment has at most `η^{2N+4}` configurations. -/
theorem Fragment.dim_le (F : Fragment N) : (F.dim : ℝ) ≤ growth ^ (2 * N + 4) := by
  obtain ⟨h0, k, hk⟩ := mem_patterns.1 (fragmentEquiv N F).property
  rw [F.dim_eq hk]
  generalize (fragmentEquiv N F : List Bool) = p at *
  have hw : ∀ p : List Bool, 3 * p.length ≤ weight p := by
    intro p
    induction p with
    | nil => simp
    | cons c p ih =>
      have := two_le_minRun c
      rw [weight_cons, List.length_cons]
      omega
  have hw := hw p
  have hp : 1 ≤ p.length := List.length_pos_of_ne_nil h0
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hp
  rw [hn] at hw ⊢
  rw [Nat.add_sub_cancel]
  have hg := growth_pos
  have h1 : 1 ≤ growth := by linarith [le_growth]
  have e : (growth ^ 3)⁻¹ + (growth ^ 4)⁻¹ = 1 := by
    have := growth_pow_four
    field_simp
    linarith
  have h2 : ((growth ^ 3)⁻¹) ^ (2 * n) * ((growth ^ 4)⁻¹) ^ k *
      ((2 * n + k).choose (2 * n) : ℝ) ≤ 1 := by
    have := add_pow ((growth ^ 3)⁻¹) ((growth ^ 4)⁻¹) (2 * n + k)
    rw [e, one_pow] at this
    rw [this]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ ↦ by positivity)
      (mem_range.2 (show 2 * n < 2 * n + k + 1 by omega)))
    rw [Nat.add_sub_cancel_left]
  calc ((2 * n + k).choose (2 * n) : ℝ) ≤ growth ^ (3 * (2 * n)) * growth ^ (4 * k) := by
        rw [inv_pow, inv_pow, ← mul_inv, ← pow_mul, ← pow_mul, inv_mul_le_iff₀ (by positivity),
          mul_one] at h2
        exact h2
    _ = growth ^ (6 * n + 4 * k) := by rw [← pow_add]; congr 1; ring
    _ ≤ growth ^ (2 * N + 4) := pow_le_pow_right₀ h1 (by omega)

theorem goldenRatio_pow_le_fib (N : ℕ) : φ ^ N ≤ Nat.fib (N + 2) := by
  have h := Real.goldenRatio_mul_fib_succ_add_fib (N + 1)
  have h1 : (Nat.fib (N + 1) : ℝ) ≤ Nat.fib (N + 2) := by exact_mod_cast Nat.fib_le_fib_succ
  have h2 : φ ^ (N + 1 + 1) = φ ^ N * (φ + 1) := by rw [← Real.goldenRatio_sq]; ring
  have h3 := Real.goldenRatio_pos
  rw [h2] at h
  have : φ ^ N * (φ + 1) ≤ Nat.fib (N + 2) * (φ + 1) := by
    rw [← h]; linarith
  exact le_of_mul_le_mul_right this (by positivity)

theorem growth_sq_div_lt_one : growth ^ 2 / φ < 1 := by
  have h := growth_le
  have h0 := growth_pos
  rw [div_lt_one Real.goldenRatio_pos]
  have h1 : growth ^ 2 ≤ 1.221 ^ 2 := pow_le_pow_left₀ h0.le h 2
  have h2 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [Real.goldenRatio]
  norm_num at h1
  linarith

/-- **Strong fragmentation**: the part of the space in any one fragment is at most `η⁴ (η² / φ)^N`,
where `η² / φ < 1`. -/
theorem Fragment.dim_div_le (F : Fragment N) :
    (F.dim : ℝ) / Nat.card (Config N) ≤ growth ^ 4 * (growth ^ 2 / φ) ^ N := by
  have h := goldenRatio_pow_le_fib N
  have h1 : 0 < φ ^ N := pow_pos Real.goldenRatio_pos N
  have hg := growth_pos
  rw [card_config]
  calc (F.dim : ℝ) / Nat.fib (N + 2) ≤ growth ^ (2 * N + 4) / φ ^ N :=
        div_le_div₀ (by positivity) F.dim_le h1 h
    _ = growth ^ 4 * (growth ^ 2 / φ) ^ N := by
      generalize φ = x
      rw [div_pow, ← pow_mul]
      ring

/-! ### The frozen fragments -/

theorem Fragment.dim_eq_one_iff (F : Fragment N) :
    F.dim = 1 ↔ weight (fragmentEquiv N F) = N + 5 ∨
      (fragmentEquiv N F : List Bool).length = 1 := by
  obtain ⟨h0, k, hk⟩ := mem_patterns.1 (fragmentEquiv N F).property
  rw [F.dim_eq hk, Nat.choose_eq_one_iff]
  have hp : 1 ≤ (fragmentEquiv N F : List Bool).length := List.length_pos_of_ne_nil h0
  omega

/-- There are `a_{N+5} + 1` frozen fragments: those without pairs in excess, and the one with a
single cluster. -/
theorem card_frozen (N : ℕ) :
    Nat.card {F : Fragment N // F.dim = 1} = blockCount (N + 5) + 1 := by
  let c : Bool := (N + 5) % 2 == 1
  have hc : minRun c + 1 ≤ 4 ∧ (minRun c + 1) % 2 = (N + 5) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (N + 5) with h | h <;> simp [c, h, minRun]
  have hset : ∀ p : List Bool, (p ∈ patterns N ∧ (weight p = N + 5 ∨ p.length = 1)) ↔
      p ∈ insert [c] (patternsOfWeight (N + 5)) := by
    intro p
    rw [mem_insert, mem_patternsOfWeight, mem_patterns]
    constructor
    · rintro ⟨⟨-, k, hk⟩, h | h⟩
      · exact .inr h
      · left
        obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 h
        rw [weight_cons, weight_nil] at hk
        have : (minRun d + 1) % 2 = (minRun c + 1) % 2 := by omega
        generalize c = c' at this
        cases d <;> cases c' <;> simp_all [minRun]
    · rintro (rfl | h)
      · refine ⟨⟨by simp, (N + 5 - (minRun c + 1)) / 2, ?_⟩, .inr rfl⟩
        rw [weight_cons, weight_nil]
        omega
      · exact ⟨⟨by rintro rfl; simp at h, 0, h⟩, .inl h⟩
  have e : {F : Fragment N // F.dim = 1} ≃ (insert [c] (patternsOfWeight (N + 5)) : Finset _) :=
    ((fragmentEquiv N).subtypeEquiv fun F ↦ F.dim_eq_one_iff (N := N)).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans (Equiv.subtypeEquivRight hset))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_insert_of_notMem,
    card_patternsOfWeight]
  rw [mem_patternsOfWeight, weight_cons, weight_nil]
  omega

/-- The fraction of the fragments that are frozen converges to `1 - η⁻² = 0.3289…`. -/
theorem tendsto_frozen_fraction :
    Tendsto (fun N ↦ (Nat.card {F : Fragment N // F.dim = 1} : ℝ) / Nat.card (Fragment N))
      atTop (𝓝 (1 - (growth ^ 2)⁻¹)) := by
  obtain ⟨c, hc, h⟩ := exists_tendsto_blockCount_div
  have hg := growth_pos
  have h' (i : ℕ) : Tendsto (fun N ↦ (blockCount (N + i) : ℝ) / growth ^ N) atTop
      (𝓝 (c * growth ^ i)) := by
    refine ((h.comp (tendsto_add_atTop_nat i)).mul_const (growth ^ i)).congr fun N ↦ ?_
    simp only [Function.comp_apply, pow_add]
    field_simp
  have hnum := (h' 5).add tendsto_growth_pow_inv
  have hden := (((h' 6).add (h' 5)).add (h' 4)).sub tendsto_growth_pow_inv
  have hlim := hnum.div hden (by rw [sub_zero]; positivity)
  have e : (c * growth ^ 5 + 0) / (c * growth ^ 6 + c * growth ^ 5 + c * growth ^ 4 - 0) =
      1 - (growth ^ 2)⁻¹ := by
    rw [sub_zero, add_zero, div_eq_iff (by positivity)]
    field_simp
    linear_combination (-1 : ℝ) * growth_pow_four
  rw [e] at hlim
  refine hlim.congr fun N ↦ ?_
  have h1 : (Nat.card (Fragment N) : ℝ) =
      blockCount (N + 6) + blockCount (N + 5) + blockCount (N + 4) - 1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast card_fragment_add_one N
  have hgN : growth ^ N ≠ 0 := by positivity
  rw [Pi.div_apply, card_frozen, h1, Nat.cast_add, Nat.cast_one]
  refine Eq.trans ?_ (mul_div_mul_right _ _ (inv_ne_zero hgN))
  congr 1 <;> ring

/-- The limit of the fraction of frozen fragments lies between `0.328` and `0.3293`. -/
theorem frozen_limit_mem : 1 - (growth ^ 2)⁻¹ ∈ Set.Ioo (0.328 : ℝ) 0.3293 := by
  have h0 := growth_pos
  have h1 : 1.22 ^ 2 ≤ growth ^ 2 := pow_le_pow_left₀ (by norm_num) le_growth 2
  have h2 : growth ^ 2 ≤ 1.221 ^ 2 := pow_le_pow_left₀ h0.le growth_le 2
  have h3 := inv_anti₀ (by norm_num) h1
  have h4 := inv_anti₀ (by positivity) h2
  norm_num at h3 h4 ⊢
  constructor <;> linarith

end LGT.RydbergChain
