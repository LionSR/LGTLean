/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.FiniteFlux
import LGTLean.Models.BilayerDimer.FluxFreeSector
import LGTLean.Models.BilayerDimer.SignedSum
import Mathlib.RingTheory.IntegralDomain

/-!
# The states with given chiral subcharges are exponentially rare at finite flux

For the bilayer dimer model of arXiv:2011.10055v1 on a cylinder with open ends and even
circumference `2 r ≥ 4`: for all `ε, η > 0` there are `C` and `ρ < 1` such that for every length `X`
and every flux with `ε X ≤ |W| ≤ (1 - η) X` the states with the flux `W` and given values of all
chiral subcharges `Q_φ` are at most the part `C ρ ^ X` of the states with the flux `W`
(`exists_card_labels_le`).

This is the statement of the source at finite flux density (`main.tex`, line 506): "the relative
size of *every* `{Q_φ}`-subsector is exponentially suppressed with respect to the full Hilbert
space". The source derives it from sampled distributions of the single `Q_φ`, which it takes as
independent (line 491). A set of states with given `Q_φ` is a union of fragments, so the statement
contains the one on fragments in `LGTLean/Models/BilayerDimer/FiniteFlux.lean` for these fluxes.

**The range of the flux.** Every fixed density `|W| / X` strictly between `0` and `1` is covered; the
source says `W_y / L_x > 0`. Neither end can be included, so the two conditions are part of the
statement and not a restriction of it. For `W = 0` the statement is false, see
`LGTLean/Models/BilayerDimer/LabelsWithoutFlux.lean`. At the largest flux `|W| = X` there is only
one state for each sign of `W`, which is then the whole set, so nothing is suppressed. (This was
counted for the circumferences `4` and `6` and small `X`; it is not proved here.) Fluxes `W ≠ 0`
that are not proportional to the length are not covered. The constants depend on the circumference,
on `ε` and on `η`, and are not explicit.

**Proof.** Take signs `z_φ = ±1`, chosen independently for a number of `φ` near levels between `0`
and `W`. The average of `Π_φ z_φ ^ (Q_φ(s) + Q_φ(s'))` over the signs is `1` for states with the
same labels and never negative. So the number of states with given labels is at most the average of
the absolute value of the sum over all states with signs, which `abs_signSum_le` estimates. The
gains at different levels depend on different signs, so the average of the product is a product.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-! ### The word in signs and the subcharges -/

theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (f : ι → ℤ) (a : G) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]

/-- **In a commutative group the word is given by the subcharges.** -/
theorem word_eq_prod_subcharge {G : Type*} [CommGroup G] (a : ℤ → G) {X : ℕ}
    {s : Occupation (2 * r)} (hs : IsState X s) :
    word a X s = ∏ φ ∈ Icc (-(X : ℤ)) X, a φ ^ subcharge X s φ := by
  have h1 : word a X s = ∏ x ∈ range X, ∏ y, letter a s x y := by
    have hl (n : ℕ) (f : ℕ → G) : ((List.range n).map f).prod = ∏ x ∈ range n, f x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]
        simp
    rw [word, hl]
    refine prod_congr rfl fun x _ ↦ ?_
    rw [columnWord_eq_noncommProd a s x fun _ _ ↦ Commute.all _ _, noncommProd_eq_prod]
  have h2 : ∀ x ∈ range X, ∀ y, letter a s x y = ∏ φ ∈ Icc (-(X : ℤ)) X,
      a φ ^ (sgn x y * s.h x y * if chirality s x y = φ then 1 else 0) := by
    intro x hx y
    have hx := mem_range.1 hx
    have h := abs_le.1 (abs_chirality_le hs x y)
    rw [prod_eq_single_of_mem (chirality s x y) (mem_Icc.2 ⟨by omega, by omega⟩) fun φ _ hφ ↦ by
      simp [Ne.symm hφ]]
    simp [letter]
  rw [h1, prod_congr rfl fun x hx ↦ prod_congr rfl fun y _ ↦ h2 x hx y]
  simp only [subcharge, ← prod_zpow_eq_zpow_sum]
  rw [prod_congr rfl fun x _ ↦ prod_comm, prod_comm]

/-! ### Signs near the levels -/

/-- The number of signs near one level. -/
noncomputable abbrev bandLength (r : ℕ) [NeZero r] : ℕ := 3 * signBlock r + 1

/-- The signs near `K` levels. -/
abbrev LevelSigns (r : ℕ) [NeZero r] (K : ℕ) : Type := Fin K → Fin (bandLength r) → ℤˣ

theorem signBlock_pos : 0 < signBlock r := Nat.succ_pos _

/-- The signs for all chiralities: those near the levels, and `1` elsewhere. -/
noncomputable def signsOf {K : ℕ} (ω : LevelSigns r K) (φ : ℤ) : ℤˣ :=
  if h : 0 ≤ φ - 3 * signBlock r ∧ ((φ - 3 * signBlock r) / (4 * signBlock r)).toNat < K ∧
      ((φ - 3 * signBlock r) % (4 * signBlock r)).toNat < bandLength r then
    ω ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else 1

theorem signsOf_mul {K : ℕ} (ω ω' : LevelSigns r K) :
    signsOf (ω * ω') = signsOf ω * signsOf ω' := by
  funext φ
  simp only [signsOf, Pi.mul_apply]
  split_ifs <;> simp

theorem signsOf_level {K : ℕ} (ω : LevelSigns r K) (j : Fin K) (i : Fin (bandLength r)) :
    signsOf ω (level r j - signBlock r + i) = ω j i := by
  have hB := signBlock_pos (r := r)
  have hi := i.isLt
  have e : level r j - signBlock r + i - 3 * signBlock r =
      (i : ℤ) + 4 * signBlock r * (j : ℕ) := by
    simp only [level]
    ring
  have hB' : (4 * signBlock r : ℤ) ≠ 0 := by omega
  have hi' : ((i : ℕ) : ℤ) < 4 * signBlock r := by
    have : (i : ℕ) < 3 * signBlock r + 1 := hi
    omega
  have h1 : ((i : ℤ) + 4 * signBlock r * (j : ℕ)) / (4 * signBlock r) = (j : ℕ) := by
    rw [Int.add_mul_ediv_left _ _ hB', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hi', zero_add]
  have h2 : ((i : ℤ) + 4 * signBlock r * (j : ℕ)) % (4 * signBlock r) = (i : ℕ) := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hi']
  have h3 : (0 : ℤ) ≤ (i : ℤ) + 4 * signBlock r * (j : ℕ) := by positivity
  have h4 : 0 ≤ level r j - signBlock r + i - 3 * signBlock r ∧
      ((level r j - signBlock r + i - 3 * signBlock r) / (4 * signBlock r)).toNat < K ∧
        ((level r j - signBlock r + i - 3 * signBlock r) % (4 * signBlock r)).toNat <
          bandLength r := by
    rw [e, h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    exact ⟨h3, j.isLt, hi⟩
  rw [signsOf, dite_eq_left h4]
  refine congrArg₂ (fun a b ↦ ω a b) (Fin.ext ?_) (Fin.ext ?_)
  · simp only [e, h1, Int.toNat_natCast]
  · simp only [e, h2, Int.toNat_natCast]

/-- The signs near one level alternate. -/
def BandAlternates (x : Fin (bandLength r) → ℤˣ) : Prop :=
  ∀ i : Fin (3 * signBlock r), x i.succ = -x i.castSucc

theorem alternates_signsOf {K : ℕ} (ω : LevelSigns r K) (j : Fin K)
    (h : BandAlternates (ω j)) : Alternates r (signsOf ω) j := by
  intro φ h1 h2
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ φ - (level r j - signBlock r) by omega)
  have hi3 : i < 3 * signBlock r := by omega
  have h3 := h ⟨i, hi3⟩
  rw [← signsOf_level ω j, ← signsOf_level ω j] at h3
  have e1 : φ = level r j - signBlock r + ((⟨i, hi3⟩ : Fin (3 * signBlock r)).castSucc : ℕ) := by
    simp only [Fin.val_castSucc]
    omega
  have e2 : φ + 1 = level r j - signBlock r + ((⟨i, hi3⟩ : Fin (3 * signBlock r)).succ : ℕ) := by
    simp only [Fin.val_succ]
    push_cast
    omega
  rw [e2, h3, ← e1]

open Classical in
/-- The gain for the signs near one level. -/
noncomputable def bandGain (V : ℝ≥0) (x : Fin (bandLength r) → ℤˣ) : ℝ :=
  if BandAlternates x then signFactor r V else 1

/-- The average gain for one level. -/
noncomputable def meanGain (r : ℕ) [NeZero r] (V : ℝ≥0) : ℝ :=
  1 - (1 - signFactor r V) / Fintype.card (Fin (bandLength r) → ℤˣ)

theorem meanGain_lt_one (V : ℝ≥0) : meanGain r V < 1 := by
  have h : 0 < 1 - signFactor r V := by linarith [signFactor_lt_one (r := r) V]
  have h1 : (0 : ℝ) < Fintype.card (Fin (bandLength r) → ℤˣ) := by exact_mod_cast Fintype.card_pos
  have := div_pos h h1
  rw [meanGain]
  linarith

theorem meanGain_nonneg (V : ℝ≥0) : 0 ≤ meanGain r V := by
  have h1 : (1 : ℝ) ≤ Fintype.card (Fin (bandLength r) → ℤˣ) := by exact_mod_cast Fintype.card_pos
  have h2 := signFactor_nonneg (r := r) V
  rw [meanGain, sub_nonneg, div_le_one (by linarith)]
  linarith

theorem sum_bandGain_le (V : ℝ≥0) : ∑ x : Fin (bandLength r) → ℤˣ, bandGain V x ≤
    meanGain r V * Fintype.card (Fin (bandLength r) → ℤˣ) := by
  classical
  let x₀ : Fin (bandLength r) → ℤˣ := fun i ↦ (-1) ^ (i : ℕ)
  have h0 : BandAlternates x₀ := fun i ↦ by simp [x₀, pow_succ]
  have hle (x : Fin (bandLength r) → ℤˣ) : bandGain V x ≤ 1 := by
    rw [bandGain]
    split_ifs
    · exact (signFactor_lt_one V).le
    · exact le_rfl
  have hc : (Fintype.card (Fin (bandLength r) → ℤˣ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ x ∈ univ.erase x₀, bandGain V x ≤ Fintype.card (Fin (bandLength r) → ℤˣ) - 1 := by
    refine (sum_le_sum fun x _ ↦ hle x).trans ?_
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
    simp
  have h2 : bandGain V x₀ = signFactor r V := by rw [bandGain, ite_eq_left h0]
  rw [← add_sum_erase univ _ (mem_univ x₀), h2, meanGain, sub_mul, div_mul_cancel₀ _ hc]
  linarith

/-! ### The number of states with given labels -/

/-- The sum with signs as a sum over the states. -/
theorem signSum_eq (z : ℤ → ℤˣ) (u : ℝ≥0) (W : ℤ) (X : ℕ) :
    signSum z u W X false (noMask : Mask r) 0 =
      ∑ s : State X (2 * r) with flux X s.val 0 = W,
        (u : ℝ) ^ W * (((word z X s.val : ℤˣ) : ℤ) : ℝ) := by
  rw [signSum, ← sum_filter]
  refine (sum_bij (fun s _ ↦ colsFrom s.val 0 X) (fun s hs ↦ ?_) (fun s _ s' _ h ↦
    colsFrom_injective h) (fun q hq ↦ ?_) fun s hs ↦ ?_).symm
  · have h1 := mem_filter.1 ((stateEquiv X) s).property
    refine mem_filter.2 (And.intro h1.1 (And.intro h1.2 ?_))
    rw [zero_add, pathShift_colsOf s.property]
    exact (mem_filter.1 hs).2
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    obtain ⟨s, hs⟩ := (stateEquiv X).surjective ⟨q, mem_filter.2 (And.intro h1 h2)⟩
    have hs' : colsFrom s.val 0 X = q := congrArg Subtype.val hs
    refine ⟨s, mem_filter.2 (And.intro (mem_univ _) ?_), hs'⟩
    rw [← h3, ← hs', zero_add, pathShift_colsOf s.property]
  · rw [pathShift_colsOf s.property, pathSign_colsOf z s.property, (mem_filter.1 hs).2]

/-- The signs of a state, as a character of the group of the signs near the levels. -/
noncomputable def stateCharacter (K : ℕ) {X : ℕ} (s : State X (2 * r)) :
    LevelSigns r K →* ℤˣ where
  toFun ω := word (signsOf ω) X s.val
  map_one' := by
    have h : signsOf (1 : LevelSigns r K) = fun _ ↦ 1 := by
      funext φ
      simp [signsOf]
    rw [word_eq_prod_subcharge _ s.property, h]
    simp
  map_mul' ω ω' := by
    rw [word_eq_prod_subcharge _ s.property, word_eq_prod_subcharge _ s.property,
      word_eq_prod_subcharge _ s.property, signsOf_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun φ _ ↦ mul_zpow _ _ _

/-- A character with the values `1` and `-1` has a nonnegative sum. -/
theorem sum_character_nonneg {G : Type*} [Group G] [Fintype G] (f : G →* ℤˣ) :
    0 ≤ ∑ g, ((f g : ℤ) : ℝ) := by
  classical
  let F : G →* ℝ := ((Int.castRingHom ℝ : ℤ →* ℝ).comp (Units.coeHom ℤ)).comp f
  have h := sum_hom_units F
  have e : ∑ g, ((f g : ℤ) : ℝ) = ∑ g, F g := rfl
  rw [e, h]
  split_ifs <;> simp

open Classical in
/-- **The number of states with given labels**, with the weight of the flux. -/
theorem card_labels_mul_le (hr : 2 ≤ r) {u V : ℝ≥0} (hu : WeightLE u V) {X K : ℕ}
    (hX : closingLength r ≤ X) (s₀ : State X (2 * r)) (hW : level r K ≤ flux X s₀.val 0) :
    (#{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
      ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} : ℝ) * (u : ℝ) ^ flux X s₀.val 0 ≤
        meanGain r V ^ K * stateSum u X false (noMask : Mask r) := by
  classical
  set W := flux X s₀.val 0 with hWdef
  have hu0 : (0 : ℝ) ≤ (u : ℝ) ^ W := zpow_nonneg u.coe_nonneg _
  have hZ : (0 : ℝ) ≤ stateSum u X false (noMask : Mask r) := NNReal.coe_nonneg _
  -- the average over the signs from below
  have low : (Fintype.card (LevelSigns r K) : ℝ) *
      ((#{s : State X (2 * r) | flux X s.val 0 = W ∧
        ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} : ℝ) * (u : ℝ) ^ W) ≤
          ∑ ω : LevelSigns r K, (((word (signsOf ω) X s₀.val : ℤˣ) : ℤ) : ℝ) *
            signSum (signsOf ω) u W X false (noMask : Mask r) 0 := by
    have h1 : ∑ ω : LevelSigns r K, (((word (signsOf ω) X s₀.val : ℤˣ) : ℤ) : ℝ) *
        signSum (signsOf ω) u W X false (noMask : Mask r) 0 =
          ∑ s : State X (2 * r) with flux X s.val 0 = W, (u : ℝ) ^ W *
            ∑ ω : LevelSigns r K,
              (((stateCharacter K s₀ * stateCharacter K s) ω : ℤ) : ℝ) := by
      simp only [signSum_eq, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ sum_congr rfl fun ω _ ↦ ?_
      have : (stateCharacter K s₀ * stateCharacter K s) ω =
        word (signsOf ω) X s₀.val * word (signsOf ω) X s.val := rfl
      rw [this]
      push_cast
      ring
    rw [h1, ← filter_filter]
    calc _ = ∑ s ∈ ({s : State X (2 * r) | flux X s.val 0 = W} : Finset _) with
          ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ,
            (u : ℝ) ^ W * Fintype.card (LevelSigns r K) := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ = ∑ s ∈ ({s : State X (2 * r) | flux X s.val 0 = W} : Finset _) with
          ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ, (u : ℝ) ^ W *
            ∑ ω : LevelSigns r K,
              (((stateCharacter K s₀ * stateCharacter K s) ω : ℤ) : ℝ) := by
          refine sum_congr rfl fun s hs ↦ ?_
          have h2 := (mem_filter.1 hs).2
          have h3 : stateCharacter K s = stateCharacter K s₀ := by
            refine MonoidHom.ext fun ω ↦ ?_
            change word (signsOf ω) X s.val = word (signsOf ω) X s₀.val
            rw [word_eq_prod_subcharge _ s.property, word_eq_prod_subcharge _ s₀.property]
            exact prod_congr rfl fun φ _ ↦ by rw [h2]
          have h4 (ω : LevelSigns r K) :
              (((stateCharacter K s₀ * stateCharacter K s) ω : ℤ) : ℝ) = 1 := by
            rw [h3, MonoidHom.mul_apply, Int.units_mul_self]
            simp
          simp only [h4, sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ ↦
          mul_nonneg hu0 (sum_character_nonneg _)
  -- and from above
  have up : ∑ ω : LevelSigns r K, (((word (signsOf ω) X s₀.val : ℤˣ) : ℤ) : ℝ) *
      signSum (signsOf ω) u W X false (noMask : Mask r) 0 ≤
        stateSum u X false (noMask : Mask r) *
          (meanGain r V * Fintype.card (Fin (bandLength r) → ℤˣ)) ^ K := by
    have h1 (ω : LevelSigns r K) : (((word (signsOf ω) X s₀.val : ℤˣ) : ℤ) : ℝ) *
        signSum (signsOf ω) u W X false (noMask : Mask r) 0 ≤
          stateSum u X false (noMask : Mask r) * ∏ j, bandGain V (ω j) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sign, one_mul]
      have hB := signBlock_pos (r := r)
      have hc : closingLength r ≤ signBlock r := Nat.le_add_right _ _
      have e : signBlock r * ((X - closingLength r) / signBlock r) +
          (closingLength r + (X - closingLength r) % signBlock r) = X := by
        have := Nat.div_add_mod (X - closingLength r) (signBlock r)
        omega
      have hmod := Nat.mod_lt (X - closingLength r) hB
      have h2 := abs_signSum_le hr (signsOf ω) hu hW
        (fun j ↦ if h : j < K then bandGain V (ω ⟨j, h⟩) else 1)
        (fun j ↦ by
          split_ifs
          · rw [bandGain]
            split_ifs
            · exact signFactor_nonneg V
            · exact zero_le_one
          · exact zero_le_one)
        (fun j hj ↦ by
          rw [dite_eq_left hj, bandGain]
          split_ifs with h
          · exact .inr ⟨rfl, alternates_signsOf ω ⟨j, hj⟩ h⟩
          · exact .inl rfl)
        ((X - closingLength r) / signBlock r) ((X - closingLength r) % signBlock r) (by omega)
        reachable_noMask (Nat.zero_le K) (h := 0) (by
          have : (0 : ℤ) < level r 0 := by
            simp only [level]
            push_cast
            omega
          omega)
      rw [e, ← range_eq_Ico, prod_range] at h2
      simpa using h2
    refine (sum_le_sum fun ω _ ↦ h1 ω).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hZ
    have h3 : ∑ ω : LevelSigns r K, ∏ j, bandGain V (ω j) =
        (∑ x : Fin (bandLength r) → ℤˣ, bandGain V x) ^ K := by
      have := (prod_univ_sum (fun _ : Fin K ↦ (univ : Finset (Fin (bandLength r) → ℤˣ)))
        fun _ x ↦ bandGain (r := r) V x).symm
      rw [Fintype.piFinset_univ] at this
      rw [this, prod_const, card_univ, Fintype.card_fin]
    rw [h3]
    refine pow_le_pow_left₀ (sum_nonneg fun x _ ↦ ?_) (sum_bandGain_le V) K
    rw [bandGain]
    split_ifs
    · exact signFactor_nonneg V
    · exact zero_le_one
  have hcard : (Fintype.card (LevelSigns r K) : ℝ) =
      (Fintype.card (Fin (bandLength r) → ℤˣ) : ℝ) ^ K := by
    have : Fintype.card (LevelSigns r K) = Fintype.card (Fin (bandLength r) → ℤˣ) ^ K := by
      rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast this
  have hpos : (0 : ℝ) < Fintype.card (LevelSigns r K) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ((low.trans up).trans (le_of_eq ?_)) hpos
  rw [hcard, mul_pow]
  ring

/-! ### The theorem -/

open Classical in
/-- The case of a positive flux. -/
theorem exists_card_labels_le_of_pos (hr : 2 ≤ r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη1 : η ≤ 1) : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (X : ℕ) (s₀ : State X (2 * r)),
      ε * X ≤ flux X s₀.val 0 → |(flux X s₀.val 0 : ℝ)| ≤ (1 - η) * X →
        (#{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
          ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} : ℝ) ≤
            C * ρ ^ X * #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} := by
  classical
  obtain ⟨V, hV⟩ := exists_weight r hη hη1
  -- one level for every `N` columns
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * signBlock r / ε)
  have hB := signBlock_pos (r := r)
  have hBr : (0 : ℝ) < signBlock r := by exact_mod_cast hB
  have hN0r : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hN0r
  rw [div_le_iff₀ hε] at hN
  obtain ⟨C₁, ρ, hC₁, h0, h1, h2, -⟩ :=
    exists_pow_div_le (meanGain_nonneg (r := r) V) (meanGain_lt_one V) N N hN0
  have hσ0 : 0 < √ρ := Real.sqrt_pos.2 h0
  have hσ1 : √ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using h1
  obtain ⟨C₂, X₀, hC₂, hW⟩ := hV (√ρ) hσ0 hσ1
  set X₁ := X₀ + N + closingLength r with hX₁
  refine ⟨C₁ * C₂ + (√ρ ^ X₁)⁻¹, √ρ, hσ0, hσ1, fun X s₀ hs hs' ↦ ?_⟩
  have hN0 : (0 : ℝ) ≤ #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} :=
    Nat.cast_nonneg _
  by_cases hX : X₁ ≤ X
  · obtain ⟨u, hu, h3⟩ := hW X _ (by omega) hs'
    have hu0 : (0 : ℝ) < u := by
      have := pos_iff_ne_zero.2 hu.ne_zero
      exact_mod_cast this
    have hZ : (0 : ℝ) ≤ stateSum u X false (noMask : Mask r) := NNReal.coe_nonneg _
    -- the levels below the flux
    have hK : level r ((X - N) / N) ≤ flux X s₀.val 0 := by
      have e : (X - N) / N * N ≤ X - N := Nat.div_mul_le_self _ _
      have e' : ((X - N) / N + 1) * N ≤ X := by
        rw [add_mul, one_mul]
        omega
      have e'' : (((X - N) / N : ℕ) + 1 : ℝ) * N ≤ X := by exact_mod_cast e'
      have h4 : ((level r ((X - N) / N) : ℤ) : ℝ) ≤ flux X s₀.val 0 := by
        refine le_trans ?_ hs
        simp only [level]
        push_cast
        calc 4 * (signBlock r : ℝ) * (((X - N) / N : ℕ) + 1)
            ≤ N * ε * (((X - N) / N : ℕ) + 1) := by gcongr
          _ = ε * ((((X - N) / N : ℕ) + 1) * N) := by ring
          _ ≤ ε * X := by gcongr
      exact_mod_cast h4
    have h4 := card_labels_mul_le hr hu (by omega) s₀ hK
    have h5 := h2 X (by omega)
    rw [← card_flux_eq] at h3
    have h6 : (#{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
        ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} : ℝ) * (u : ℝ) ^ flux X s₀.val 0 ≤
          C₁ * C₂ * √ρ ^ X * #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} *
            (u : ℝ) ^ flux X s₀.val 0 := by
      calc _ ≤ meanGain r V ^ ((X - N) / N) * stateSum u X false (noMask : Mask r) := h4
        _ ≤ C₁ * ρ ^ X * stateSum u X false (noMask : Mask r) := by gcongr
        _ = C₁ * √ρ ^ X * (√ρ ^ X * stateSum u X false (noMask : Mask r)) := by
            have : ρ ^ X = √ρ ^ X * √ρ ^ X := by rw [← mul_pow, Real.mul_self_sqrt h0.le]
            rw [this]
            ring
        _ ≤ C₁ * √ρ ^ X * (C₂ *
              (#{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} *
                (u : ℝ) ^ flux X s₀.val 0)) := by gcongr
        _ = _ := by ring
    refine (le_of_mul_le_mul_right h6 (zpow_pos hu0 _)).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h3 : (1 : ℝ) ≤ (C₁ * C₂ + (√ρ ^ X₁)⁻¹) * √ρ ^ X := by
      calc (1 : ℝ) ≤ (√ρ ^ X₁)⁻¹ * √ρ ^ X := by
            rw [← div_eq_inv_mul, one_le_div (by positivity)]
            exact pow_le_pow_of_le_one hσ0.le hσ1.le (not_le.1 hX).le
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left (by positivity)
    have h4 : #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
        ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} ≤
          #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} := by
      refine card_le_card fun s hs ↦ ?_
      have h5 := (mem_filter.1 hs).2
      exact mem_filter.2 (And.intro (mem_univ _) h5.1)
    calc _ ≤ (#{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} : ℝ) := by
          exact_mod_cast h4
      _ ≤ _ := le_mul_of_one_le_left hN0 h3

omit [NeZero r] in
theorem subcharge_swapLayers [NeZero r] (X : ℕ) (s : Occupation (2 * r)) (φ : ℤ) :
    subcharge X (swapLayers s) φ = subcharge X s (-φ) := by
  simp only [subcharge, chirality_swapLayers, neg_eq_iff_eq_neg]
  rfl

/-- The exchange of the layers, as a map of the states. -/
def swapState {X : ℕ} (s : State X (2 * r)) : State X (2 * r) :=
  ⟨swapLayers s.val, isState_swapLayers s.property⟩

omit [NeZero r] in
theorem swapState_injective {X : ℕ} : Function.Injective (swapState (r := r) (X := X)) := by
  intro s s' h
  have h1 := congrArg (fun t : State X (2 * r) ↦ swapLayers t.val) h
  simp only [swapState, swapLayers_swapLayers] at h1
  exact Subtype.ext h1

omit [NeZero r] in
theorem flux_swapState {X : ℕ} (s : State X (2 * r)) :
    flux X (swapState s).val 0 = -flux X s.val 0 := chirality_swapLayers _ X 0

open Classical in
/-- **The states with given chiral subcharges are exponentially rare at finite flux**: on a cylinder
of even circumference `2 r ≥ 4`, for fluxes `ε X ≤ |W| ≤ (1 - η) X`, the states with the flux `W`
and the same values of all `Q_φ` as a given state are an exponentially small part of the states with
the flux `W`. -/
theorem exists_card_labels_le (hr : 2 ≤ r) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (X : ℕ) (s₀ : State X (2 * r)),
      ε * X ≤ |(flux X s₀.val 0 : ℝ)| → |(flux X s₀.val 0 : ℝ)| ≤ (1 - η) * X →
        (#{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
          ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} : ℝ) ≤
            C * ρ ^ X * #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} := by
  classical
  obtain ⟨C, ρ, h0, h1, h⟩ := exists_card_labels_le_of_pos hr hε hη hη1
  have hC (X : ℕ) (s₀ : State X (2 * r)) (h2 : ε * X ≤ flux X s₀.val 0)
      (h3 : |(flux X s₀.val 0 : ℝ)| ≤ (1 - η) * X) :
      (0 : ℝ) ≤ C * ρ ^ X := by
    by_contra h4
    have h5 := h X s₀ h2 h3
    have h6 : (0 : ℝ) < #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} := by
      exact_mod_cast card_pos.2 ⟨s₀, by simp⟩
    have h7 := mul_neg_of_neg_of_pos (not_le.1 h4) h6
    have h8 : (0 : ℝ) ≤ #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
      ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} := Nat.cast_nonneg _
    linarith
  refine ⟨C, ρ, h0, h1, fun X s₀ h2 h3 ↦ ?_⟩
  rcases le_total 0 (flux X s₀.val 0) with h4 | h4
  · rw [abs_of_nonneg (by exact_mod_cast h4)] at h2
    exact h X s₀ h2 h3
  · have h5 : (flux X (swapState s₀).val 0 : ℝ) = |(flux X s₀.val 0 : ℝ)| := by
      rw [flux_swapState, abs_of_nonpos (by exact_mod_cast h4)]
      push_cast
      ring
    have h6 := h5 ▸ h2
    have h7 : |(flux X (swapState s₀).val 0 : ℝ)| ≤ (1 - η) * X := by rwa [h5, abs_abs]
    have h8 := h X (swapState s₀) h6 h7
    have h9 : #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
        ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} ≤
          #{s : State X (2 * r) | flux X s.val 0 = flux X (swapState s₀).val 0 ∧
            ∀ φ, subcharge X s.val φ = subcharge X (swapState s₀).val φ} := by
      refine card_le_card_of_injOn swapState (fun s hs ↦ ?_) swapState_injective.injOn
      obtain ⟨a1, a2⟩ := (mem_filter.1 hs).2
      refine mem_filter.2 (And.intro (mem_univ _) (And.intro ?_ fun φ ↦ ?_))
      · rw [flux_swapState, flux_swapState, a1]
      · change subcharge X (swapLayers s.val) φ = subcharge X (swapLayers s₀.val) φ
        rw [subcharge_swapLayers, subcharge_swapLayers, a2]
    have h10 : #{s : State X (2 * r) | flux X s.val 0 = flux X (swapState s₀).val 0} ≤
        #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0} := by
      refine card_le_card_of_injOn swapState (fun s hs ↦ ?_) swapState_injective.injOn
      have a1 := (mem_filter.1 hs).2
      refine mem_filter.2 (And.intro (mem_univ _) ?_)
      rw [flux_swapState, a1, flux_swapState, neg_neg]
    calc _ ≤ _ := by exact_mod_cast h9
      _ ≤ _ := h8
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (hC X _ h6 h7)
        exact_mod_cast h10

end LGT.BilayerDimer
