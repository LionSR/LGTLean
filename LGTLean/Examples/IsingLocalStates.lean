/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoxDecay
import LGTLean.Examples.IsingTwoTimes
import LGTLean.Net.BoundaryInfluence

/-!
# Local observables do not see antiperiodic boundary conditions

The ground states of the quantum Ising model on `(ℤ/L)²` with periodic and with antiperiodic
boundary conditions, at couplings where the finite criterion holds. For products of couplings of
neighbouring spins and of averages over the flips of single spins, all in one ball of radius `r`,
the expectations in the two ground states differ by at most `C 2^{-n}` if
`2 (r + n (M + 2)) + 3 ≤ L`; `C` depends on the number of spins that are involved, `M` on the
couplings only (`LGT.Ising.localMean_sub_le`).

*Proof.*

1. The average over the flips of the spins in `B` at the time zero is the classical model in which
   the links in time at the time zero are taken out for the points of `B`
   (`LGT.Ising.trace_cut_eq`).
2. In a box in space-time around the ball the signs of the antiperiodic boundary conditions can be
   removed by the flip of some spins (`LGT.Ising.unwind_link`). So the two classical models differ
   only by a positive factor that depends on the spins outside the box.
3. By `LGT.Ising.abs_weightedMean_sub_le` the expectations differ by at most the mean of the spins
   if all spins outside the box are `+1`, and this decays exponentially by the finite criterion
   (`LGT.Ising.plusMean_box_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open LGT.GroupElement (sgn)
open Finset Matrix Filter LGT.FieldResponse
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l : ℕ} [NeZero l]

/-! ### Removing the signs in a box -/

/-- The coordinate of `z` in a window around `c`. -/
def windowPos (ρ : ℕ) (c z : ZMod l) : ℕ := (z - c + ((ρ + 1 : ℕ) : ZMod l)).val

theorem windowPos_of_dist {ρ : ℕ} (hρ : 2 * ρ + 3 ≤ l) {c z : ZMod l} (h : torusDist z c ≤ ρ) :
    1 ≤ windowPos ρ c z ∧ windowPos ρ c z ≤ 2 * ρ + 1 := by
  set m := (c - z).valMinAbs with hm
  have h1 : m.natAbs ≤ ρ := h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ρ + 1 - m := ⟨(ρ + 1 - m).toNat, by omega⟩
  have h2 : z - c + ((ρ + 1 : ℕ) : ZMod l) = (k : ZMod l) := by
    have h3 : ((m : ℤ) : ZMod l) = c - z := ZMod.coe_valMinAbs _
    have h4 : ((k : ℤ) : ZMod l) = ((ρ + 1 - m : ℤ) : ZMod l) := by rw [hk]
    push_cast at h4 ⊢
    rw [h4, h3]
    ring
  rw [windowPos, h2, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- A step in the window. -/
theorem windowPos_step {ρ : ℕ} (hρ : 2 * ρ + 3 ≤ l) {c z : ZMod l}
    (h : torusDist z c ≤ ρ ∨ torusDist (z + 1) c ≤ ρ) :
    windowPos ρ c (z + 1) = windowPos ρ c z + 1 := by
  have h1 : z + 1 - c + ((ρ + 1 : ℕ) : ZMod l) =
      z - c + ((ρ + 1 : ℕ) : ZMod l) + 1 := by ring
  have h2 : (z - c + ((ρ + 1 : ℕ) : ZMod l)).val + 1 < l := by
    rcases h with h | h
    · have := (windowPos_of_dist hρ h).2
      rw [windowPos] at this
      omega
    · have h3 := windowPos_of_dist hρ h
      rw [windowPos, h1] at h3
      by_contra h4
      have h5 := ZMod.val_lt (z - c + ((ρ + 1 : ℕ) : ZMod l))
      have h6 : z - c + ((ρ + 1 : ℕ) : ZMod l) + 1 = 0 := by
        have h7 : ((z - c + ((ρ + 1 : ℕ) : ZMod l)).val + 1 : ℕ) = l := by omega
        rw [← ZMod.natCast_zmod_val (z - c + ((ρ + 1 : ℕ) : ZMod l)), ← Nat.cast_succ,
          Nat.succ_eq_add_one, h7, ZMod.natCast_self]
      rw [h6, ZMod.val_zero] at h3
      omega
  rw [windowPos, h1, val_add_one h2]
  rfl

/-- The spins that are flipped to remove the signs in one direction. -/
def unwindOne (s : ℤˣ) (ρ : ℕ) (c z : ZMod l) : ℤˣ :=
  if s = -1 ∧ windowPos ρ c 0 ≤ windowPos ρ c z then -1 else 1

theorem windowPos_injective (ρ : ℕ) (c : ZMod l) : Function.Injective (windowPos ρ c) :=
  fun z z' h ↦ by
    have h1 := ZMod.val_injective l h
    exact sub_left_injective (add_right_cancel h1)

/-- The spins that are flipped to remove the signs. -/
def unwind (s : Fin 2 → ℤˣ) (ρ : ℕ) (c x : Fin 2 → ZMod l) : ℤˣ :=
  ∏ ν, unwindOne (s ν) ρ (c ν) (x ν)

/-- **The signs are trivial in a box.** -/
theorem unwind_link {ρ : ℕ} (hρ : 2 * ρ + 3 ≤ l) (s : Fin 2 → ℤˣ) {c x : Fin 2 → ZMod l}
    {ν : Fin 2} (h : torusDist (x ν) (c ν) ≤ ρ ∨ torusDist (x ν + 1) (c ν) ≤ ρ) :
    torusSign s (x, ν) * (unwind s ρ c x * unwind s ρ c (x + Pi.single ν 1)) = 1 := by
  have h1 : unwind s ρ c x * unwind s ρ c (x + Pi.single ν 1) =
      unwindOne (s ν) ρ (c ν) (x ν) * unwindOne (s ν) ρ (c ν) (x ν + 1) := by
    rw [unwind, unwind, ← prod_mul_distrib, prod_eq_single ν]
    · rw [Pi.add_apply, Pi.single_eq_same]
    · intro μ _ hμ
      rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]
      exact Int.units_mul_self _
    · exact fun h ↦ (h (mem_univ _)).elim
  have h2 := windowPos_step hρ h
  have h3 : x ν + 1 = 0 ↔ windowPos ρ (c ν) 0 = windowPos ρ (c ν) (x ν) + 1 := by
    rw [← h2]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (windowPos_injective ρ (c ν) h).symm⟩
  rw [h1, torusSign, unwindOne, unwindOne, h2]
  simp only [h3]
  by_cases hs : s ν = -1
  · simp only [hs, true_and]
    split_ifs <;> first | omega | decide
  · simp [hs]

/-! ### The classical model with links in time taken out -/

section Classical

variable {N : ℕ} [NeZero N]

/-- The point of the space below `v`. -/
def spacePart (v : Box (sides l N)) : Fin 2 → ZMod l := fun μ ↦ v (some μ)

/-- The couplings, without the links from the time `-1` to the time `0` at the points of `B`. -/
def cutCoupling (N : ℕ) [NeZero N] (w y : ℝ) (B : Finset (Fin 2 → ZMod l))
    (e : Box (sides l N) × Option (Fin 2)) : ℝ :=
  if e.2 = none ∧ e.1 + Pi.single none 1 ∈ B.image fun p ↦ columnEquiv l N (p, 0) then 0
  else spaceTime (Real.tanh y) w e.2

/-- The factor of a link with a sign. -/
def seamLink (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (t : Box (sides l N) × Option (Fin 2) → ℝ)
    (e : Box (sides l N) × Option (Fin 2)) (σ : Box (sides l N) → ℤˣ) : ℝ :=
  1 + sgnR (spaceSign N J e) * t e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e)))

/-- The weight with signs. -/
def seamWeight (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (t : Box (sides l N) × Option (Fin 2) → ℝ)
    (σ : Box (sides l N) → ℤˣ) : ℝ := ∏ e, seamLink J t e σ

variable {w y : ℝ}

theorem cutCoupling_mem (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y) (B : Finset (Fin 2 → ZMod l))
    (e : Box (sides l N) × Option (Fin 2)) : 0 ≤ cutCoupling N w y B e ∧
      cutCoupling N w y B e ≤ spaceTime (Real.tanh y) w e.2 ∧ cutCoupling N w y B e < 1 := by
  have h := spaceTime_mem hw hw1 hy e.2
  rw [cutCoupling]
  split_ifs
  exacts [⟨le_rfl, h.1, one_pos⟩, ⟨h.1, le_rfl, h.2⟩]

theorem seamLink_pos {t : Box (sides l N) × Option (Fin 2) → ℝ} (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e < 1) (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ)
    (e : Box (sides l N) × Option (Fin 2)) (σ : Box (sides l N) → ℤˣ) :
    0 < seamLink J t e σ := by
  have h1 := ht e
  have h2 := ht1 e
  rw [seamLink]
  rcases sgnR_eq (spaceSign N J e) with h | h <;> rcases sgnR_eq (σ (bsrc _ e)) with h' | h' <;>
    rcases sgnR_eq (σ (bdst _ e)) with h'' | h'' <;> rw [h, h', h''] <;> linarith

theorem seamWeight_pos {t : Box (sides l N) × Option (Fin 2) → ℝ} (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e < 1) (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (σ : Box (sides l N) → ℤˣ) :
    0 < seamWeight J t σ := prod_pos fun e _ ↦ seamLink_pos ht ht1 J e σ

/-- **The comparison of the two boundary conditions**, for a function `f` of spins in the box and
its image `f'` under the flip of the spins that removes the signs. -/
theorem abs_signedMean_sub_le {ρ : ℕ} (hρ : 2 * ρ + 3 ≤ l) (s : Fin 2 → ℤˣ) (c : Fin 2 → ZMod l)
    (ρ' : ℕ) {t : Box (sides l N) × Option (Fin 2) → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (A : Finset (Box (sides l N))) {f f' : (Box (sides l N) → ℤˣ) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hA : ∀ σ τ : Box (sides l N) → ℤˣ, (∀ a ∈ A, σ a = τ a) → f σ = f τ)
    (hf' : ∀ σ, f' (fun v ↦ unwind s ρ c (spacePart v) * σ v) = f σ) :
    |weightedMean (seamWeight (torusSign s) t) f' -
      weightedMean (seamWeight (fun _ ↦ 1) t) f| ≤ 4 * ∑ a ∈ A, plusMean (bsrc _) (bdst _) t
        (outside (sides l N) (columnEquiv l N (c, 0)) (sides ρ ρ')) a := by
  classical
  set P := outside (sides l N) (columnEquiv l N (c, 0)) (sides ρ ρ') with hP
  set η : Box (sides l N) → ℤˣ := fun v ↦ unwind s ρ c (spacePart v) with hη
  -- the links inside
  set I : Finset (Box (sides l N) × Option (Fin 2)) :=
    univ.filter fun e ↦ bsrc _ e ∉ P ∨ bdst _ e ∉ P with hI
  set tin : Box (sides l N) × Option (Fin 2) → ℝ := fun e ↦ if e ∈ I then t e else 0 with htin
  set G : ((Fin 2 → ZMod l) × Fin 2 → ℤˣ) → (Box (sides l N) → ℤˣ) → (Box (sides l N) → ℤˣ) → ℝ :=
    fun J ξ σ ↦ ∏ e ∈ Iᶜ, seamLink J t e fun v ↦ ξ v * σ v with hG
  have hsplit : ∀ (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (ξ : Box (sides l N) → ℤˣ),
      (∀ e ∈ I, sgnR (spaceSign N J e) * (sgnR (ξ (bsrc _ e)) * sgnR (ξ (bdst _ e))) = 1) → ∀ σ,
        seamWeight J t (fun v ↦ ξ v * σ v) =
          Ising.weight (bsrc _) (bdst _) tin σ * G J ξ σ := fun J ξ h σ ↦ by
    rw [seamWeight, ← prod_mul_prod_compl I, hG]
    dsimp only
    congr 1
    rw [weight_eq_prod_val, ← prod_mul_prod_compl I fun e ↦ 1 + tin e * _]
    have h1 : ∏ e ∈ Iᶜ, (1 + tin e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e)))) = 1 :=
      prod_eq_one fun e he ↦ by
        rw [htin]
        dsimp only
        rw [ite_eq_right (mem_compl.1 he), zero_mul, add_zero]
    rw [h1, mul_one]
    refine prod_congr rfl fun e he ↦ ?_
    rw [seamLink, htin]
    dsimp only
    rw [ite_eq_left he, sgnR_mul, sgnR_mul]
    linear_combination t e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e))) * h e he
  have hGpos : ∀ J ξ σ, 0 < G J ξ σ := fun J ξ σ ↦
    prod_pos fun e _ ↦ seamLink_pos ht ht1 J e _
  have hGP : ∀ J ξ (σ τ : Box (sides l N) → ℤˣ), (∀ b ∈ P, σ b = τ b) → G J ξ σ = G J ξ τ :=
    fun J ξ σ τ h ↦ prod_congr rfl fun e he ↦ by
      have h1 : ¬ (bsrc _ e ∉ P ∨ bdst _ e ∉ P) := fun h2 ↦
        mem_compl.1 he (mem_filter.2 ⟨mem_univ _, h2⟩)
      push Not at h1
      rw [seamLink, seamLink, h _ h1.1, h _ h1.2]
  -- the signs in the box
  have hsigns : ∀ e ∈ I, sgnR (spaceSign N (torusSign s) e) *
      (sgnR (η (bsrc _ e)) * sgnR (η (bdst _ e))) = 1 := by
    rintro ⟨v, i⟩ he
    have hin : ∀ u : Box (sides l N), u ∉ P → ∀ μ : Fin 2, torusDist (u (some μ)) (c μ) ≤ ρ :=
      fun u hu μ ↦ by
        by_contra h1
        exact hu (mem_filter.2 ⟨mem_univ _, some μ, not_le.1 h1⟩)
    rw [← sgnR_mul, ← sgnR_mul]
    rcases i with - | ν
    · have h1 : spacePart (bdst (sides l N) (v, none)) = spacePart v := funext fun μ ↦ by
        change (v + Pi.single none 1 : Box (sides l N)) (some μ) = _
        rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ), add_zero]
        rfl
      rw [hη]
      dsimp only
      rw [h1]
      change sgnR (1 * (unwind s ρ c (spacePart v) * unwind s ρ c (spacePart v))) = 1
      rw [Int.units_mul_self, one_mul, val_one]
    · have h1 : spacePart (bdst (sides l N) (v, some ν)) = spacePart v + Pi.single ν 1 :=
        funext fun μ ↦ by
          change (v + Pi.single (some ν) 1 : Box (sides l N)) (some μ) = _
          rw [Pi.add_apply, Pi.add_apply]
          by_cases h : μ = ν
          · subst h
            rw [Pi.single_eq_same, Pi.single_eq_same]
            rfl
          · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h2 ↦ h (Option.some.inj h2)]
            rfl
      have h2 : torusDist (spacePart v ν) (c ν) ≤ ρ ∨ torusDist (spacePart v ν + 1) (c ν) ≤ ρ := by
        rcases (mem_filter.1 he).2 with h3 | h3
        · exact .inl (hin _ h3 ν)
        · right
          have h4 := hin _ h3 ν
          have h5 := congrFun h1 ν
          rw [Pi.add_apply, Pi.single_eq_same] at h5
          rw [← h5]
          exact h4
      rw [hη]
      dsimp only
      rw [h1]
      change sgnR (torusSign s (spacePart v, ν) *
        (unwind s ρ c (spacePart v) * unwind s ρ c (spacePart v + Pi.single ν 1))) = 1
      rw [unwind_link hρ s h2, val_one]
  -- the flip of the spins
  have hflip : ∀ g : (Box (sides l N) → ℤˣ) → ℝ,
      ∑ σ : Box (sides l N) → ℤˣ, g (fun v ↦ η v * σ v) = ∑ σ, g σ :=
    fun g ↦ Equiv.sum_comp (Equiv.mulLeft η) g
  have h1 : weightedMean (seamWeight (torusSign s) t) f' =
      weightedMean (fun σ ↦ Ising.weight (bsrc _) (bdst _) tin σ * G (torusSign s) η σ) f := by
    rw [weightedMean, weightedMean, ← hflip, ← hflip (seamWeight (torusSign s) t)]
    refine congrArg₂ (· / ·) (sum_congr rfl fun σ _ ↦ ?_) (sum_congr rfl fun σ _ ↦ ?_)
    · rw [hsplit _ _ hsigns, ← hf' σ]
    · rw [hsplit _ _ hsigns]
  have h2 : seamWeight (fun _ ↦ 1) t = fun σ ↦
      Ising.weight (bsrc _) (bdst _) tin σ * G (fun _ ↦ 1) (fun _ ↦ 1) σ := funext fun σ ↦ by
    rw [← hsplit _ _ fun e _ ↦ ?_]
    · simp only [one_mul]
    · obtain ⟨v, i⟩ := e
      rcases i with - | i <;> simp [spaceSign]
  have htin0 : ∀ e, 0 ≤ tin e := fun e ↦ by
    rw [htin]
    dsimp only
    split_ifs
    exacts [ht e, le_rfl]
  have htin1 : ∀ e, tin e ≤ 1 := fun e ↦ by
    rw [htin]
    dsimp only
    split_ifs
    exacts [(ht1 e).le, zero_le_one]
  have hpos : ∀ J ξ, 0 < ∑ σ, Ising.weight (bsrc _) (bdst _) tin σ * G J ξ σ := fun J ξ ↦
    sum_pos' (fun σ _ ↦ mul_nonneg (weight_nonneg htin0 htin1 σ) (hGpos J ξ σ).le)
      ⟨fun _ ↦ 1, mem_univ _, mul_pos (weight_const_pos htin0 1) (hGpos J ξ _)⟩
  rw [h1, h2]
  refine (abs_weightedMean_sub_le htin0 htin1 P A hf hA (fun σ ↦ (hGpos _ _ σ).le)
    (fun σ ↦ (hGpos _ _ σ).le) (hGP _ _) (hGP _ _) (hpos _ _) (hpos _ _)).trans (le_of_eq ?_)
  -- the links outside do not matter if all spins there are fixed
  refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
  have h3 : ∀ σ ∈ univ.filter fun σ : Box (sides l N) → ℤˣ ↦ σ ∈ plus P,
      Ising.weight (bsrc _) (bdst _) t σ = (∏ e ∈ Iᶜ, (1 + t e)) *
        Ising.weight (bsrc _) (bdst _) tin σ := fun σ hσ ↦ by
    rw [weight_eq_prod_val, weight_eq_prod_val, ← prod_mul_prod_compl I,
      ← prod_mul_prod_compl I fun e ↦ 1 + tin e * _]
    have h4 : ∏ e ∈ Iᶜ, (1 + tin e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e)))) = 1 :=
      prod_eq_one fun e he ↦ by
        rw [htin]
        dsimp only
        rw [ite_eq_right (mem_compl.1 he), zero_mul, add_zero]
    have h5 : ∏ e ∈ Iᶜ, (1 + t e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e)))) =
        ∏ e ∈ Iᶜ, (1 + t e) := prod_congr rfl fun e he ↦ by
      have h6 : ¬ (bsrc _ e ∉ P ∨ bdst _ e ∉ P) := fun h2 ↦
        mem_compl.1 he (mem_filter.2 ⟨mem_univ _, h2⟩)
      push Not at h6
      have h7 := (mem_filter.1 hσ).2
      rw [h7 _ h6.1, h7 _ h6.2, val_one, mul_one, mul_one]
    have h6 : ∏ e ∈ I, (1 + tin e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e)))) =
        ∏ e ∈ I, (1 + t e * (sgnR (σ (bsrc _ e)) * sgnR (σ (bdst _ e)))) :=
      prod_congr rfl fun e he ↦ by
        rw [htin]
        dsimp only
        rw [ite_eq_left he]
    rw [h4, h5, h6]
    ring
  have h4 : (∏ e ∈ Iᶜ, (1 + t e)) ≠ 0 := (prod_pos fun e _ ↦ by linarith [ht e]).ne'
  have h5 : ∑ σ with σ ∈ plus P, ((σ a : ℤ) : ℝ) * Ising.weight (bsrc _) (bdst _) t σ =
      (∏ e ∈ Iᶜ, (1 + t e)) * ∑ σ with σ ∈ plus P,
        ((σ a : ℤ) : ℝ) * Ising.weight (bsrc _) (bdst _) tin σ := by
    rw [mul_sum]
    exact sum_congr rfl fun σ hσ ↦ by rw [h3 σ hσ]; ring
  rw [plusMean, plusMean, sum_congr rfl h3, h5, ← mul_sum, mul_div_mul_left _ _ h4]

/-- The links that are taken out. -/
theorem seamWeight_full (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (w y : ℝ)
    (B : Finset (Fin 2 → ZMod l)) (σ : Box (sides l N) → ℤˣ) :
    seamWeight J (cutCoupling N w y ∅) σ = (∏ p ∈ B, (1 + w *
      (sgnR (σ (columnEquiv l N (p, -1))) * sgnR (σ (columnEquiv l N (p, 0)))))) *
        seamWeight J (cutCoupling N w y B) σ := by
  classical
  set K : Finset (Box (sides l N) × Option (Fin 2)) :=
    B.image fun p ↦ (columnEquiv l N (p, -1), none) with hK
  have hstep : ∀ p : Fin 2 → ZMod l, columnEquiv l N (p, -1) + Pi.single none 1 =
      columnEquiv l N (p, 0) := fun p ↦ by rw [columnEquiv_add_time, neg_add_cancel]
  have hmem : ∀ e : Box (sides l N) × Option (Fin 2), e ∈ K ↔
      e.2 = none ∧ e.1 + Pi.single none 1 ∈ B.image fun p ↦ columnEquiv l N (p, 0) := by
    rintro ⟨v, i⟩
    constructor
    · intro h
      obtain ⟨p, hp, h1⟩ := mem_image.1 h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact ⟨h3.symm, mem_image.2 ⟨p, hp, by rw [← h2, hstep]⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, h3⟩ := mem_image.1 h2
      refine mem_image.2 ⟨p, hp, Prod.ext ?_ h1.symm⟩
      rw [← hstep] at h3
      exact add_right_cancel h3
  have h1 : ∏ p ∈ B, (1 + w *
      (sgnR (σ (columnEquiv l N (p, -1))) * sgnR (σ (columnEquiv l N (p, 0))))) =
      ∏ e ∈ K, seamLink J (cutCoupling N w y ∅) e σ := by
    rw [hK, prod_image fun p _ q _ h ↦ by
      have h2 := (columnEquiv l N).injective (Prod.mk.inj h).1
      exact (Prod.mk.inj h2).1]
    refine prod_congr rfl fun p _ ↦ ?_
    have h2 : bdst (sides l N) (columnEquiv l N (p, -1), none) = columnEquiv l N (p, 0) := hstep p
    rw [seamLink, h2, cutCoupling, image_empty, ite_eq_right fun h ↦ notMem_empty _ h.2]
    change _ = 1 + Ising.sgnR 1 * w * _
    rw [val_one, one_mul]
    rfl
  rw [h1, seamWeight, seamWeight, ← prod_mul_prod_compl K, ← prod_mul_prod_compl K
    fun e ↦ seamLink J (cutCoupling N w y B) e σ]
  have h2 : ∏ e ∈ K, seamLink J (cutCoupling N w y B) e σ = 1 := prod_eq_one fun e he ↦ by
    rw [seamLink, cutCoupling, ite_eq_left ((hmem e).1 he)]
    ring
  rw [h2, one_mul]
  congr 1
  refine prod_congr rfl fun e he ↦ ?_
  rw [seamLink, seamLink, cutCoupling, cutCoupling, image_empty,
    ite_eq_right fun h ↦ notMem_empty _ h.2, ite_eq_right fun h ↦ mem_compl.1 he ((hmem e).2 h)]

end Classical

/-! ### The average over the flips of spins, and the trace -/

/-- The matrix of the average over the flips of the spins in `B`, `Π_{p ∈ B} (1 + F_p)/2`. -/
def averageMatrix (B : Finset (Fin 2 → ZMod l)) :
    Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ :=
  .of fun U U' ↦ ∏ p, if p ∈ B then 1 / 2 else if U p = U' p then 1 else 0

theorem averageMatrix_empty : averageMatrix (l := l) ∅ = 1 := by
  ext U U'
  rw [averageMatrix, Matrix.of_apply, Matrix.one_apply]
  simp only [notMem_empty, ite_false]
  by_cases h : U = U'
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

/-- One step in time and the average. -/
theorem signedStep_mul_average (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (m : ℕ)
    (B : Finset (Fin 2 → ZMod l)) (U U' : (Fin 2 → ZMod l) → ℤ₂) :
    (signedStep J a b m * averageMatrix B) U U' =
      Real.exp (((m + 1 : ℕ) : ℝ)⁻¹ * isingPotential J a U) *
        ∏ p, (1 + (if p ∈ B then 0 else stepTime b m) * (sgn (U p) * sgn (U' p))) *
          (1 / 2) := by
  have ht : ((m + 1 : ℕ) : ℝ)⁻¹ * b = b / (m + 1) := by
    push_cast
    ring
  have h1 : ∀ p, ∑ x : ℤ₂, ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2))
      (((m + 1 : ℕ) : ℝ)⁻¹ * b) (U p * x⁻¹) *
        (if p ∈ B then 1 / 2 else if x = U' p then 1 else 0) =
      (1 + (if p ∈ B then 0 else stepTime b m) * (sgn (U p) * sgn (U' p))) * (1 / 2) := by
    intro p
    simp only [weight_two, ht]
    by_cases hp : p ∈ B
    · simp only [hp, ite_true]
      have h2 : ∀ f : ℤ₂ → ℝ, ∑ x, f x = f 1 + f (Multiplicative.ofAdd 1) := fun f ↦ by
        rw [show (univ : Finset ℤ₂) = {1, Multiplicative.ofAdd 1} by decide,
          sum_pair (by decide)]
      have h3 : sgn 1 = 1 := by
        have : signEquiv (1 : ℤ₂) = 1 := by decide
        rw [sgn, this]
        norm_num
      have h4 : sgn (Multiplicative.ofAdd 1) = -1 := by
        have : signEquiv (Multiplicative.ofAdd 1 : ℤ₂) = -1 := by decide
        rw [sgn, this]
        norm_num
      rw [h2, h3, h4]
      ring
    · simp only [hp, ite_false]
      simp [stepTime]
  rw [Matrix.mul_apply]
  simp only [signedStep, averageMatrix, Matrix.of_apply, mul_assoc, ← prod_mul_distrib]
  rw [← mul_sum]
  congr 1
  have h2 := Finset.prod_univ_sum (fun _ : Fin 2 → ZMod l ↦ (univ : Finset ℤ₂)) fun p x ↦
    ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) (((m + 1 : ℕ) : ℝ)⁻¹ * b) (U p * x⁻¹) *
      (if p ∈ B then 1 / 2 else if x = U' p then 1 else 0)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  exact (prod_congr rfl fun p _ ↦ h1 p).trans (prod_congr rfl fun p _ ↦ by ring)

/-- The weight with signs in terms of a path of configurations. -/
theorem seamWeight_pathSpins (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (w y : ℝ) (n : ℕ)
    (B : Finset (Fin 2 → ZMod l)) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) :
    seamWeight J (cutCoupling (n + 1) w y B) (pathSpins n ω) =
      ∏ z : ZMod (n + 1), ((∏ p, (1 + (if z + 1 = 0 ∧ p ∈ B then 0 else w) *
        pairValue n ω (p, z) (p, z + 1))) * ∏ e : (Fin 2 → ZMod l) × Fin 2,
          (1 + sgnR (J e) * Real.tanh y * pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z))) := by
  have hval : ∀ q q' : (Fin 2 → ZMod l) × ZMod (n + 1),
      sgnR (pathSpins n ω (columnEquiv l (n + 1) q)) *
        sgnR (pathSpins n ω (columnEquiv l (n + 1) q')) =
        pairValue n ω q q' := fun q q' ↦ rfl
  rw [seamWeight, Fintype.prod_prod_type_right, Fintype.prod_option, prod_mul_distrib]
  congr 1
  · rw [← Equiv.prod_comp (columnEquiv l (n + 1)), Fintype.prod_prod_type_right]
    refine prod_congr rfl fun z _ ↦ prod_congr rfl fun p _ ↦ ?_
    have h5 : bdst (sides l (n + 1)) (columnEquiv l (n + 1) (p, z), none) =
        columnEquiv l (n + 1) (p, z + 1) := columnEquiv_add_time p z
    have h6 : (columnEquiv l (n + 1) (p, z) + Pi.single none 1 ∈
        B.image fun p ↦ columnEquiv l (n + 1) (p, 0)) ↔ z + 1 = 0 ∧ p ∈ B := by
      rw [columnEquiv_add_time, mem_image]
      constructor
      · rintro ⟨q, hq, h⟩
        obtain ⟨h7, h8⟩ := Prod.mk.inj ((columnEquiv l (n + 1)).injective h)
        exact ⟨h8.symm, h7 ▸ hq⟩
      · rintro ⟨h7, h8⟩
        exact ⟨p, h8, by rw [h7]⟩
    rw [seamLink, h5, bsrc, hval, cutCoupling]
    have h7 : sgnR (spaceSign (n + 1) J (columnEquiv l (n + 1) (p, z), none)) = 1 := val_one
    simp only [h7, one_mul, h6, true_and]
    rfl
  · have h1 : ∀ μ : Fin 2, ∏ v, seamLink J (cutCoupling (n + 1) w y B) (v, some μ)
        (pathSpins n ω) = ∏ z : ZMod (n + 1), ∏ p : Fin 2 → ZMod l, (1 + sgnR (J (p, μ)) *
          Real.tanh y * pairValue n ω (p, z) (p + Pi.single μ 1, z)) := fun μ ↦ by
      rw [← Equiv.prod_comp (columnEquiv l (n + 1)), Fintype.prod_prod_type_right]
      refine prod_congr rfl fun z _ ↦ prod_congr rfl fun p _ ↦ ?_
      have h5 : bdst (sides l (n + 1)) (columnEquiv l (n + 1) (p, z), some μ) =
          columnEquiv l (n + 1) (p + Pi.single μ 1, z) := columnEquiv_add_space p z μ
      rw [seamLink, h5, bsrc, hval, cutCoupling, ite_eq_right fun h ↦ Option.some_ne_none μ h.1]
      rfl
    have h2 : ∀ z : ZMod (n + 1), ∏ e : (Fin 2 → ZMod l) × Fin 2, (1 + sgnR (J e) * Real.tanh y *
        pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z)) = ∏ μ : Fin 2, ∏ p : Fin 2 → ZMod l,
          (1 + sgnR (J (p, μ)) * Real.tanh y * pairValue n ω (p, z) (p + Pi.single μ 1, z)) :=
      fun z ↦ Fintype.prod_prod_type_right _
    refine (prod_congr rfl fun μ _ ↦ h1 μ).trans ?_
    simp only [h2]
    exact prod_comm

/-- **The trace with an average** is a sum over paths, with links in time taken out. -/
theorem trace_cut_eq (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n)
    (χ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (B : Finset (Fin 2 → ZMod l)) :
    (diagonal χ * signedStep J a b m ^ (n + 1) * averageMatrix B).trace =
      stepFactor l (a / (m + 1)) ^ (n + 1) * ∑ ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂,
        χ (fun p ↦ ω p 0) * seamWeight J (cutCoupling (n + 1) (stepTime b m) (a / (m + 1)) B)
          (pathSpins n ω) := by
  set S := signedStep (l := l) J a b m with hS
  set A : ℕ → Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ := fun i ↦
    if i = 0 then diagonal χ * S else if i = n then S * averageMatrix B else S with hA
  have h1 : ((List.range (n + 1)).map A).prod = diagonal χ * S ^ (n + 1) * averageMatrix B := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    have h2 : (List.range (r + 1)).map A =
        (List.range (r + 1)).map fun i ↦ if i = 0 then diagonal χ * S else S := by
      refine List.map_congr_left fun i hi ↦ ?_
      have := List.mem_range.1 hi
      simp only [hA]
      rw [ite_eq_right (show ¬ i = r + 1 by omega)]
    have h3 : A (r + 1) = S * averageMatrix B := by
      simp [hA]
    rw [Nat.succ_eq_add_one, h2, h3, prod_range_first, pow_succ S (r + 1)]
    simp only [Matrix.mul_assoc]
  rw [← h1, trace_prod_range, mul_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ ℤ₂).symm _ _ fun u ↦ ?_
  set ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂ := fun p i ↦ u i p with hω
  change _ = _ * (χ (u 0) * seamWeight J (cutCoupling (n + 1) (stepTime b m) (a / (m + 1)) B)
    (pathSpins n ω))
  have ht : ((m + 1 : ℕ) : ℝ)⁻¹ * a = a / (m + 1) := by
    push_cast
    ring
  have h4 : ∀ z : ZMod (n + 1), A (ZMod.val z) (u z) (u (z + 1 : ZMod (n + 1))) =
      (if z = 0 then χ (u 0) else 1) * (stepFactor l (a / (m + 1)) *
        ((∏ p, (1 + (if z + 1 = 0 ∧ p ∈ B then 0 else stepTime b m) *
          pairValue n ω (p, z) (p, z + 1))) * ∏ e : (Fin 2 → ZMod l) × Fin 2,
            (1 + sgnR (J e) * Real.tanh (a / (m + 1)) *
              pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z)))) := fun z ↦ by
    have hlast : z.val = n ↔ z + 1 = 0 := by
      constructor
      · intro h
        rw [← ZMod.natCast_zmod_val z, h, ← Nat.cast_succ, Nat.succ_eq_add_one, ZMod.natCast_self]
      · intro h
        by_contra h5
        have h6 : z.val + 1 < n + 1 := by
          have := ZMod.val_lt z
          omega
        have h7 := val_add_one h6
        rw [h, ZMod.val_zero] at h7
        omega
    have h5 : ∀ B' : Finset (Fin 2 → ZMod l), (S * averageMatrix B') (u z)
        (u (z + 1 : ZMod (n + 1))) = stepFactor l (a / (m + 1)) *
          ((∏ p, (1 + (if p ∈ B' then 0 else stepTime b m) *
            pairValue n ω (p, z) (p, z + 1))) * ∏ e : (Fin 2 → ZMod l) × Fin 2,
              (1 + sgnR (J e) * Real.tanh (a / (m + 1)) *
                pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z))) := fun B' ↦ by
      have h6 := exp_isingPotential (l := l) J a (((m + 1 : ℕ) : ℝ)⁻¹) n ω z
      rw [hS, signedStep_mul_average]
      change Real.exp (_ * isingPotential J a fun e ↦ ω e z) * _ = _
      rw [h6]
      simp only [prod_mul_distrib, prod_const, card_univ, ht, stepFactor, mul_pow]
      change _ * ((∏ p, (1 + (if p ∈ B' then 0 else stepTime b m) *
        pairValue n ω (p, z) (p, z + 1))) * _) = _
      ring
    by_cases h0 : z = 0
    · have h6 : ¬ z + 1 = 0 := fun h ↦ by
        have := hlast.2 h
        rw [h0, ZMod.val_zero] at this
        omega
      have h7 := h5 ∅
      rw [averageMatrix_empty, mul_one] at h7
      simp only [notMem_empty, ite_false] at h7
      have h8 : A (ZMod.val z) = diagonal χ * S := by
        simp only [hA]
        rw [h0, ZMod.val_zero, ite_eq_left rfl]
      rw [h8, diagonal_mul, h7, ite_eq_left h0]
      simp only [h6, false_and, ite_false]
      rw [h0]
      rfl
    · have h6 : ¬ z.val = 0 := fun h ↦ h0 ((ZMod.val_eq_zero z).1 h)
      rw [ite_eq_right h0, one_mul]
      by_cases h7 : z + 1 = 0
      · have h8 : A (ZMod.val z) = S * averageMatrix B := by
          simp only [hA]
          rw [ite_eq_right h6, ite_eq_left (hlast.2 h7)]
        rw [h8, h5 B]
        simp only [h7, true_and]
      · have h8 : A (ZMod.val z) = S := by
          simp only [hA]
          rw [ite_eq_right h6, ite_eq_right fun h ↦ h7 (hlast.1 h)]
        have h9 := h5 ∅
        rw [averageMatrix_empty, mul_one] at h9
        simp only [notMem_empty, ite_false] at h9
        rw [h8, h9]
        simp only [h7, false_and, ite_false]
  change ∏ z : ZMod (n + 1), A (ZMod.val z) (u z) (u (z + 1 : ZMod (n + 1))) = _
  rw [prod_congr rfl fun z _ ↦ h4 z, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ,
    ZMod.card, prod_ite_eq' univ (0 : ZMod (n + 1)), ite_eq_left (mem_univ _),
    seamWeight_pathSpins]
  ring

/-! ### The local observables -/

/-- The product of the couplings of the links in `A`, with the signs `J`. -/
def linkProd (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (A : Finset ((Fin 2 → ZMod l) × Fin 2))
    (U : (Fin 2 → ZMod l) → ℤ₂) : ℝ :=
  ∏ e ∈ A, sgnR (J e) * (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1)))

/-- The expectation of `χ Π_{p ∈ B} (1 + F_p)/2` in the ground state. -/
def localMean (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂)
    (χ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (B : Finset (Fin 2 → ZMod l)) : ℝ :=
  ∑ U, ∑ U', χ U * averageMatrix B U' U * ((isHermitian_twistedMatrix J a b).eigenfunction i₀ U *
    (isHermitian_twistedMatrix J a b).eigenfunction i₀ U')

/-- The expectation at a finite temperature. -/
def thermalMean (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (T : ℕ)
    (χ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (B : Finset (Fin 2 → ZMod l)) : ℝ :=
  (diagonal χ * NormedSpace.exp (twistedMatrix J a b) ^ T * averageMatrix B).trace /
    (NormedSpace.exp (twistedMatrix J a b) ^ T).trace

/-- The expectation for a finite time step. -/
def stepMean (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (T m : ℕ)
    (χ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (B : Finset (Fin 2 → ZMod l)) : ℝ :=
  (diagonal χ * signedStep J a b m ^ (T * (m + 1)) * averageMatrix B).trace /
    (signedStep J a b m ^ (T * (m + 1))).trace

theorem exp_pow_eq (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (T : ℕ) :
    NormedSpace.exp (twistedMatrix J a b) ^ T =
      NormedSpace.exp ((T : ℝ) • twistedMatrix J a b) := by
  rw [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]

theorem tendsto_stepMean (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (T : ℕ)
    (χ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (B : Finset (Fin 2 → ZMod l)) :
    Tendsto (fun m ↦ stepMean J a b T m χ B) atTop (𝓝 (thermalMean J a b T χ B)) := by
  have h1 := tendsto_signedStep (l := l) J a b
  have hc : Continuous fun M : Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ ↦
      (diagonal χ * M ^ T * averageMatrix B).trace := by
        exact ((continuous_const.mul (continuous_id.pow T)).mul continuous_const).matrix_trace
  have hc' : Continuous fun M : Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ ↦
      (M ^ T).trace := (continuous_id.pow T).matrix_trace
  have hpos : (NormedSpace.exp (twistedMatrix (l := l) J a b) ^ T).trace ≠ 0 := by
    rw [exp_pow_eq, (isHermitian_twistedMatrix (l := l) J a b).trace_exp_smul]
    exact (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'
  refine (((hc.tendsto _).comp h1).div ((hc'.tendsto _).comp h1) hpos).congr fun m ↦ ?_
  rw [Pi.div_apply]
  simp only [Function.comp_apply, ← pow_mul]
  rw [mul_comm (m + 1) T, stepMean]

theorem tendsto_thermalMean (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a : ℝ) {b : ℝ} (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂} (hi₀ : ∀ i, (isHermitian_twistedMatrix J a b).eigenvalues i ≤
      (isHermitian_twistedMatrix J a b).eigenvalues i₀)
    (χ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (B : Finset (Fin 2 → ZMod l)) :
    Tendsto (fun T ↦ thermalMean J a b T χ B) atTop (𝓝 (localMean J a b i₀ χ B)) := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) J a b
  have hlt := (twistedMatrix_top (l := l) J a hb hi₀).1
  set Λ := hM.eigenvalues i₀ with hΛ
  have key : ∀ c : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, Tendsto (fun t : ℕ ↦
      ∑ j, Real.exp (t * (hM.eigenvalues j - Λ)) * c j) atTop (𝓝 (c i₀)) := fun c ↦ by
    have h2 : c i₀ = ∑ i, (if i = i₀ then (1 : ℝ) else 0) * c i := by simp
    rw [h2]
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.mul_const _ ?_
    by_cases hi : i = i₀
    · subst hi
      simp [hΛ]
    · rw [ite_eq_right hi]
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hlt i hi)))
      refine h3.congr fun t ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      ring
  set C : ((Fin 2 → ZMod l) → ℤ₂) → ℝ := fun j ↦ ∑ U, ∑ U', χ U * averageMatrix B U' U *
    (hM.eigenfunction j U * hM.eigenfunction j U') with hC
  have h3 := (key C).div (key fun _ ↦ 1) one_ne_zero
  rw [div_one] at h3
  refine h3.congr fun T ↦ ?_
  have hE : Real.exp (-(T * Λ)) ≠ 0 := (Real.exp_pos _).ne'
  have hsplit : ∀ j, Real.exp (T * (hM.eigenvalues j - Λ)) =
      Real.exp (-(T * Λ)) * Real.exp (T * hM.eigenvalues j) := fun j ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Pi.div_apply, thermalMean, exp_pow_eq, hM.trace_exp_smul]
  refine Eq.trans ?_ (mul_div_mul_left _ _ hE)
  simp only [hsplit, mul_one, mul_assoc, ← mul_sum]
  refine congrArg₂ _ (congrArg _ ?_) rfl
  have hdiag : ∀ U, (diagonal χ * NormedSpace.exp ((T : ℝ) • twistedMatrix J a b) *
      averageMatrix B).diag U = ∑ U', ∑ j, Real.exp (T * hM.eigenvalues j) *
        (χ U * averageMatrix B U' U * (hM.eigenfunction j U * hM.eigenfunction j U')) := fun U ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun U' _ ↦ ?_
    rw [diagonal_mul, hM.exp_smul_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [← Matrix.mul_assoc, trace, sum_congr rfl fun U _ ↦ hdiag U]
  simp only [hC, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ ↦ ?_
  exact sum_comm

/-! ### The comparison -/

/-- The algebra of the two ratios. -/
theorem abs_ratio_sub_le {e e' f f' k δ : ℝ} (hk : 0 < k) (hf : 0 < f) (hf' : 0 < f')
    (he : |e| ≤ 1) (h1 : |e - e'| ≤ δ) (h2 : |f - f'| ≤ δ) :
    |e / (k * f) - e' / (k * f')| ≤ δ * (k * (1 / (k * f) * (1 / (k * f'))) + 1 / (k * f')) := by
  have h3 : e / (k * f) - e' / (k * f') = e * (f' - f) * (k * (1 / (k * f) * (1 / (k * f')))) +
      (e - e') * (1 / (k * f')) := by
    field_simp
    ring
  have hA : 0 < k * (1 / (k * f) * (1 / (k * f'))) := by positivity
  have hB : 0 < 1 / (k * f') := by positivity
  rw [h3, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hA, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ hA.le
    calc |e| * |f' - f| ≤ 1 * |f' - f| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ ≤ δ := by rw [one_mul, abs_sub_comm]; exact h2
  · rw [abs_mul, abs_of_pos hB]
    exact mul_le_mul_of_nonneg_right h1 hB.le

/-- The product of couplings as a function of the spins in space-time. -/
def slabProd (N : ℕ) [NeZero N] (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ)
    (A : Finset ((Fin 2 → ZMod l) × Fin 2)) (σ : Box (sides l N) → ℤˣ) : ℝ :=
  ∏ e ∈ A, sgnR (J e) * (sgnR (σ (columnEquiv l N (e.1, 0))) *
    sgnR (σ (columnEquiv l N (e.1 + Pi.single e.2 1, 0))))

/-- The links in time that are taken out, as a function with values in `[0, 1]`. -/
def cutProd (N : ℕ) [NeZero N] (w : ℝ) (B : Finset (Fin 2 → ZMod l))
    (σ : Box (sides l N) → ℤˣ) : ℝ :=
  ∏ p ∈ B, (1 + w * (sgnR (σ (columnEquiv l N (p, -1))) * sgnR (σ (columnEquiv l N (p, 0))))) / 2

theorem abs_val (u : ℤˣ) : |sgnR u| = 1 := by rcases sgnR_eq u with h | h <;> rw [h] <;> simp

theorem abs_slabProd {N : ℕ} [NeZero N] (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ)
    (A : Finset ((Fin 2 → ZMod l) × Fin 2)) (σ : Box (sides l N) → ℤˣ) :
    |slabProd N J A σ| ≤ 1 := by
  rw [slabProd, abs_prod]
  exact (prod_eq_one fun e _ ↦ by rw [abs_mul, abs_mul, abs_val, abs_val, abs_val]; norm_num).le

theorem cutProd_mem {N : ℕ} [NeZero N] {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)
    (B : Finset (Fin 2 → ZMod l)) (σ : Box (sides l N) → ℤˣ) :
    0 < cutProd N w B σ ∧ cutProd N w B σ ≤ 1 := by
  have h1 : ∀ p : Fin 2 → ZMod l, 0 < (1 + w * (sgnR (σ (columnEquiv l N (p, -1))) *
      sgnR (σ (columnEquiv l N (p, 0))))) / 2 ∧ (1 + w * (sgnR (σ (columnEquiv l N (p, -1))) *
        sgnR (σ (columnEquiv l N (p, 0))))) / 2 ≤ 1 := fun p ↦ by
    rcases sgnR_eq (σ (columnEquiv l N (p, -1))) with h | h <;>
      rcases sgnR_eq (σ (columnEquiv l N (p, 0))) with h' | h' <;> rw [h, h'] <;>
        constructor <;> linarith
  exact ⟨prod_pos fun p _ ↦ (h1 p).1, prod_le_one₀ (fun p _ ↦ (h1 p).1.le) fun p _ ↦ (h1 p).2⟩

/-- **The expectation as a ratio of classical means.** -/
theorem stepMean_eq (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (m : ℕ) {T : ℕ} (hT : 2 ≤ T) (A : Finset ((Fin 2 → ZMod l) × Fin 2))
    (B : Finset (Fin 2 → ZMod l)) :
    stepMean J a b T m (linkProd J A) B =
      weightedMean (seamWeight J (cutCoupling (T * (m + 1) - 1 + 1) (stepTime b m)
        (a / (m + 1)) B)) (slabProd _ J A) / (2 ^ B.card *
          weightedMean (seamWeight J (cutCoupling (T * (m + 1) - 1 + 1) (stepTime b m)
            (a / (m + 1)) B)) (cutProd _ (stepTime b m) B)) := by
  have hN : T * (m + 1) - 1 + 1 = T * (m + 1) := time_eq (by omega) m
  have hn : 0 < T * (m + 1) - 1 := by
    have : 2 * 1 ≤ T * (m + 1) := Nat.mul_le_mul hT (by omega)
    omega
  have hw := (stepTime_pos b m).le
  have hw1 := stepTime_lt_one hb m
  have hy : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  set n := T * (m + 1) - 1 with hndef
  set W := seamWeight J (cutCoupling (n + 1) (stepTime b m) (a / (m + 1)) B) with hW
  have hWpos : 0 < ∑ σ, W σ := sum_pos (fun σ _ ↦ seamWeight_pos
    (fun e ↦ (cutCoupling_mem hw hw1 hy B e).1) (fun e ↦ (cutCoupling_mem hw hw1 hy B e).2.2) J σ)
      univ_nonempty
  have h1 := trace_cut_eq (l := l) J a b m hn (linkProd J A) B
  have h2 := trace_cut_eq (l := l) J a b m hn (fun _ ↦ 1) ∅
  rw [averageMatrix_empty, mul_one, diagonal_one, one_mul] at h2
  have h3 : ∑ ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂, linkProd J A (fun p ↦ ω p 0) *
      seamWeight J (cutCoupling (n + 1) (stepTime b m) (a / (m + 1)) B) (pathSpins n ω) =
        ∑ σ, slabProd (n + 1) J A σ * W σ :=
    Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ rfl
  have h4 : ∑ ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂, 1 *
      seamWeight J (cutCoupling (n + 1) (stepTime b m) (a / (m + 1)) ∅) (pathSpins n ω) =
        2 ^ B.card * ∑ σ, cutProd (n + 1) (stepTime b m) B σ * W σ := by
    rw [mul_sum]
    refine Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ ?_
    rw [one_mul, seamWeight_full J _ _ B, cutProd, prod_div_distrib, prod_const]
    field_simp
    rfl
  rw [h3] at h1
  rw [h4] at h2
  have hS : stepFactor l (a / ((m : ℝ) + 1)) ^ (n + 1) ≠ 0 := (pow_pos (stepFactor_pos _) _).ne'
  rw [stepMean, ← hN, h1, h2, mul_div_mul_left _ _ hS, weightedMean, weightedMean]
  field_simp

/-- **One time step and one temperature.** -/
theorem abs_stepMean_sub_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) {M R m : ℕ}
    {S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1))))} (hS : Disjoint S (walls _))
    {x₀ : Box (sides (M + 1) ((R + 1) * (m + 1)))} (hx₀ : x₀ ∈ S)
    (hexit : exitWeight _ (stepPlane a β m) S x₀ ≤ 1 / 2) (hMl : M + 1 ≤ l) {r k : ℕ}
    (hrk : 2 * (r + k * (M + 2)) + 3 ≤ l) {T : ℕ} (hT : 2 * (k * (R + 2) + 2) ≤ T) (hRT : R + 1 ≤ T)
    (s : Fin 2 → ℤˣ) (c : Fin 2 → ZMod l) {Q : Finset (Fin 2 → ZMod l)}
    (hQ : ∀ p ∈ Q, ∀ μ, torusDist (p μ) (c μ) ≤ r) {A : Finset ((Fin 2 → ZMod l) × Fin 2)}
    (hA : ∀ e ∈ A, e.1 ∈ Q ∧ e.1 + Pi.single e.2 1 ∈ Q) {B : Finset (Fin 2 → ZMod l)}
    (hB : B ⊆ Q) :
    |stepMean (torusSign s) a (-(2 * β)) T m (linkProd (torusSign s) A) B -
      stepMean (fun _ ↦ 1) a (-(2 * β)) T m (linkProd (fun _ ↦ 1) A) B| ≤
      8 * Q.card * (1 / 2) ^ k * (2 ^ B.card *
        (stepMean (torusSign s) a (-(2 * β)) T m (linkProd (torusSign s) ∅) B *
          stepMean (fun _ ↦ 1) a (-(2 * β)) T m (linkProd (fun _ ↦ 1) ∅) B) +
        stepMean (fun _ ↦ 1) a (-(2 * β)) T m (linkProd (fun _ ↦ 1) ∅) B) := by
  classical
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  have hT2 : 2 ≤ T := by omega
  have hw := (stepTime_pos b m).le
  have hw1 := stepTime_lt_one hb m
  have hy : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  have hNT : T * (m + 1) - 1 + 1 = T * (m + 1) := time_eq (by omega) m
  set N := T * (m + 1) - 1 + 1 with hN
  set t := cutCoupling (l := l) N (stepTime b m) (a / (m + 1)) B with ht
  have hmem := cutCoupling_mem (l := l) (N := N) hw hw1 hy B
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ (hmem e).1
  have ht1 : ∀ e, t e < 1 := fun e ↦ (hmem e).2.2
  -- the points that are involved
  set A' : Finset (Box (sides l N)) := (Q.image fun p ↦ columnEquiv l N (p, 0)) ∪
    Q.image fun p ↦ columnEquiv l N (p, -1) with hA'
  have hA0 : ∀ p ∈ Q, columnEquiv l N (p, 0) ∈ A' := fun p hp ↦
    mem_union_left _ (mem_image_of_mem _ hp)
  have hA1 : ∀ p ∈ Q, columnEquiv l N (p, -1) ∈ A' := fun p hp ↦
    mem_union_right _ (mem_image_of_mem _ hp)
  have hcard : (A'.card : ℝ) ≤ 2 * Q.card := by
    have h1 := (card_union_le (Q.image fun p ↦ columnEquiv l N (p, 0))
      (Q.image fun p ↦ columnEquiv l N (p, -1))).trans (add_le_add card_image_le card_image_le)
    have h2 : (A'.card : ℝ) ≤ (Q.card + Q.card : ℕ) := Nat.cast_le.2 h1
    push_cast at h2
    linarith
  -- the radii
  set ρ := r + k * (M + 2) with hρ
  set ρ' := 1 + k * ((R + 1) * (m + 1) + 1) with hρ'
  have hρ'N : 2 * (ρ' + 1) ≤ N := by
    have h1 : k * ((R + 1) * (m + 1) + 1) ≤ k * ((R + 2) * (m + 1)) := by
      refine Nat.mul_le_mul_left _ ?_
      have : (R + 2) * (m + 1) = (R + 1) * (m + 1) + (m + 1) := by ring
      omega
    have h2 : 2 * (k * (R + 2) + 2) * (m + 1) ≤ T * (m + 1) := Nat.mul_le_mul_right _ hT
    have h3 : 2 * (k * (R + 2) + 2) * (m + 1) = 2 * (k * ((R + 2) * (m + 1))) + 4 * (m + 1) := by
      ring
    omega
  set P := outside (sides l N) (columnEquiv l N (c, 0)) (sides ρ ρ') with hP
  have hb₀ : columnEquiv l N (c, ((ρ' + 1 : ℕ) : ZMod N)) ∈ P := by
    refine mem_filter.2 ⟨mem_univ _, none, ?_⟩
    change ρ' < torusDist ((ρ' + 1 : ℕ) : ZMod N) 0
    have h1 := torusDist_add_natCast (0 : ZMod N) hρ'N
    rw [zero_add] at h1
    rw [torusDist_comm, h1]
    exact Nat.lt_succ_self _
  -- the decay
  have hstep : ∀ i, stepPlane a β m i < 1 := fun i ↦ by
    rw [stepPlane_eq]
    exact (spaceTime_mem hw hw1 hy i).2
  have htle : ∀ e, t e ≤ stepPlane a β m e.2 := fun e ↦ by
    rw [stepPlane_eq]
    exact (hmem e).2.1
  have hone : torusDist (-1 : ZMod N) 0 ≤ 1 := by
    have h1 := torusDist_add_natCast (-1 : ZMod N) (n := 1) (by omega)
    rw [Nat.cast_one, neg_add_cancel] at h1
    exact h1.le
  have hdecay : ∀ v ∈ A', plusMean (bsrc _) (bdst _) t P v ≤ (1 / 2) ^ k := fun v hv ↦ by
    have hv1 : ∃ p ∈ Q, ∃ z : ZMod N, torusDist z 0 ≤ 1 ∧ v = columnEquiv l N (p, z) := by
      rcases mem_union.1 hv with h | h
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
        exact ⟨p, hp, 0, by rw [torusDist_self]; omega, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
        exact ⟨p, hp, -1, hone, rfl⟩
    obtain ⟨p, hp, z, hz, rfl⟩ := hv1
    refine plusMean_box_le (M := sides (M + 1) ((R + 1) * (m + 1))) (L := sides l N) hstep ht0 htle
      (fun i ↦ ?_) hS hx₀ hexit _ _ hb₀ k _ fun i ↦ ?_
    · rcases i with - | i
      · change (R + 1) * (m + 1) ≤ N
        rw [hNT]
        exact Nat.mul_le_mul_right _ hRT
      · exact hMl
    · rcases i with - | i
      · change torusDist z 0 + k * ((R + 1) * (m + 1) + 1) ≤ ρ'
        omega
      · change torusDist (p i) (c i) + k * (M + 2) ≤ ρ
        have := hQ p hp i
        omega
  have hsum : 4 * ∑ v ∈ A', plusMean (bsrc _) (bdst _) t P v ≤ 8 * Q.card * (1 / 2) ^ k := by
    have h1 := sum_le_sum hdecay
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)
    linarith
  -- spins in the box
  have hdist : ∀ p ∈ Q, ∀ μ, torusDist (p μ) (c μ) ≤ ρ := fun p hp μ ↦
    (hQ p hp μ).trans (Nat.le_add_right _ _)
  have hsq : ∀ x : Fin 2 → ZMod l, sgnR (unwind s ρ c x) * sgnR (unwind s ρ c x) = 1 := fun x ↦ by
    rcases sgnR_eq (unwind s ρ c x) with h | h <;> rw [h] <;> norm_num
  have hspace : ∀ (p : Fin 2 → ZMod l) (z : ZMod N), spacePart (columnEquiv l N (p, z)) = p :=
    fun _ _ ↦ rfl
  -- the two functions
  have h1 : |weightedMean (seamWeight (torusSign s) t) (slabProd N (torusSign s) A) -
      weightedMean (seamWeight (fun _ ↦ 1) t) (slabProd N (fun _ ↦ 1) A)| ≤
        8 * Q.card * (1 / 2) ^ k := by
    refine (abs_signedMean_sub_le hrk s c ρ' ht0 ht1 A' (abs_slabProd _ A) (fun σ τ h ↦ ?_)
      fun σ ↦ ?_).trans hsum
    · exact prod_congr rfl fun e he ↦ by
        rw [h _ (hA0 _ (hA e he).1), h _ (hA0 _ (hA e he).2)]
    · refine prod_congr rfl fun e he ↦ ?_
      have h2 := unwind_link (l := l) hrk s (c := c) (x := e.1) (ν := e.2)
        (.inl (hdist _ (hA e he).1 _))
      have h3 := congrArg sgnR h2
      rw [sgnR_mul, sgnR_mul, val_one] at h3
      rw [sgnR_mul, sgnR_mul, hspace, hspace, val_one, one_mul]
      linear_combination (sgnR (σ (columnEquiv l N (e.1, 0))) *
        sgnR (σ (columnEquiv l N (e.1 + Pi.single e.2 1, 0)))) * h3
  have h2 : |weightedMean (seamWeight (torusSign s) t) (cutProd N (stepTime b m) B) -
      weightedMean (seamWeight (fun _ ↦ 1) t) (cutProd N (stepTime b m) B)| ≤
        8 * Q.card * (1 / 2) ^ k := by
    refine (abs_signedMean_sub_le hrk s c ρ' ht0 ht1 A' (fun σ ↦ ?_) (fun σ τ h ↦ ?_)
      fun σ ↦ ?_).trans hsum
    · have h3 := cutProd_mem hw hw1 B σ
      rw [abs_of_pos h3.1]
      exact h3.2
    · exact prod_congr rfl fun p hp ↦ by rw [h _ (hA0 _ (hB hp)), h _ (hA1 _ (hB hp))]
    · refine prod_congr rfl fun p hp ↦ ?_
      rw [sgnR_mul, sgnR_mul, hspace, hspace]
      linear_combination (stepTime b m * (sgnR (σ (columnEquiv l N (p, -1))) *
        sgnR (σ (columnEquiv l N (p, 0)))) / 2) * hsq p
  -- positivity
  have hW : ∀ J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ, 0 < ∑ σ, seamWeight J t σ := fun J ↦
    sum_pos (fun σ _ ↦ seamWeight_pos ht0 ht1 J σ) univ_nonempty
  have hf : ∀ J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ,
      0 < weightedMean (seamWeight J t) (cutProd N (stepTime b m) B) := fun J ↦
    div_pos (sum_pos (fun σ _ ↦ mul_pos (cutProd_mem hw hw1 B σ).1 (seamWeight_pos ht0 ht1 J σ))
      univ_nonempty) (hW J)
  have he : |weightedMean (seamWeight (torusSign s) t) (slabProd N (torusSign s) A)| ≤ 1 := by
    rw [weightedMean, abs_div, abs_of_pos (hW _), div_le_one (hW _)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
    rw [abs_mul, abs_of_pos (seamWeight_pos ht0 ht1 _ σ)]
    exact mul_le_of_le_one_left (seamWeight_pos ht0 ht1 _ σ).le (abs_slabProd _ A σ)
  have hempty : ∀ J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ,
      weightedMean (seamWeight J t) (slabProd N J ∅) = 1 := fun J ↦ by
    have h3 : slabProd (l := l) N J ∅ = fun _ ↦ 1 := funext fun σ ↦ prod_empty
    rw [h3, weightedMean_const (hW J)]
  have h3 := abs_ratio_sub_le (k := 2 ^ B.card) (by positivity) (hf (torusSign s))
    (hf fun _ ↦ 1) he h1 h2
  rw [stepMean_eq _ ha hb m hT2, stepMean_eq _ ha hb m hT2, stepMean_eq _ ha hb m hT2,
    stepMean_eq _ ha hb m hT2]
  have h4 : ∀ J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ, weightedMean (seamWeight J
      (cutCoupling (T * (m + 1) - 1 + 1) (stepTime b m) (a / (m + 1)) B)) (slabProd _ J ∅) = 1 :=
    hempty
  rw [h4, h4]
  exact h3

/-- **Local observables do not see antiperiodic boundary conditions.** -/
theorem localMean_sub_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ M : ℕ, ∀ (l : ℕ) [NeZero l] (s : Fin 2 → ℤˣ) (i₀ i₁ : (Fin 2 → ZMod l) → ℤ₂),
      (∀ i, (isHermitian_twistedMatrix (l := l) (torusSign s) a (-(2 * β))).eigenvalues i ≤
        (isHermitian_twistedMatrix (l := l) (torusSign s) a (-(2 * β))).eigenvalues i₀) →
      (∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues i ≤
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues i₁) →
      ∀ r k : ℕ, M + 1 ≤ l → 2 * (r + k * (M + 2)) + 3 ≤ l → ∀ (c : Fin 2 → ZMod l)
        (Q : Finset (Fin 2 → ZMod l)), (∀ p ∈ Q, ∀ μ, torusDist (p μ) (c μ) ≤ r) →
        ∀ A : Finset ((Fin 2 → ZMod l) × Fin 2), (∀ e ∈ A, e.1 ∈ Q ∧ e.1 + Pi.single e.2 1 ∈ Q) →
        ∀ B ⊆ Q, |localMean (torusSign s) a (-(2 * β)) i₀ (linkProd (torusSign s) A) B -
          localMean (fun _ ↦ 1) a (-(2 * β)) i₁ (linkProd (fun _ ↦ 1) A) B| ≤
            8 * Q.card * (1 / 2) ^ k * (2 ^ B.card *
              (localMean (torusSign s) a (-(2 * β)) i₀ (linkProd (torusSign s) ∅) B *
                localMean (fun _ ↦ 1) a (-(2 * β)) i₁ (linkProd (fun _ ↦ 1) ∅) B) +
              localMean (fun _ ↦ 1) a (-(2 * β)) i₁ (linkProd (fun _ ↦ 1) ∅) B) := by
  obtain ⟨M, R, hfreq⟩ := h
  have hb : 0 < -(2 * β) := by linarith
  refine ⟨M, fun l _ s i₀ i₁ hi₀ hi₁ r k hMl hrk c Q hQ A hA B hB ↦ ?_⟩
  have t1 := fun A ↦ tendsto_thermalMean (l := l) (torusSign s) a hb hi₀
    (linkProd (torusSign s) A) B
  have t2 := fun A ↦ tendsto_thermalMean (l := l) (fun _ ↦ 1) a hb hi₁ (linkProd (fun _ ↦ 1) A) B
  refine le_of_tendsto_of_tendsto ((t1 A).sub (t2 A)).abs
    (((((t1 ∅).mul (t2 ∅)).const_mul _).add (t2 ∅)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (2 * (k * (R + 2) + 2)), eventually_ge_atTop (R + 1)]
    with T hT hRT
  have u1 := fun A ↦ tendsto_stepMean (l := l) (torusSign s) a (-(2 * β)) T
    (linkProd (torusSign s) A) B
  have u2 := fun A ↦ tendsto_stepMean (l := l) (fun _ ↦ 1) a (-(2 * β)) T
    (linkProd (fun _ ↦ 1) A) B
  refine le_of_tendsto_of_tendsto_of_frequently ((u1 A).sub (u2 A)).abs
    (((((u1 ∅).mul (u2 ∅)).const_mul _).add (u2 ∅)).const_mul _) (hfreq.mono ?_)
  rintro m ⟨S, hS, x₀, hx₀, hexit⟩
  exact abs_stepMean_sub_le ha hβ hS hx₀ hexit hMl hrk hT hRT s c hQ hA hB

end LGT.Ising

end
