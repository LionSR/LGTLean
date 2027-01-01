/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoundaryDecay
import LGTLean.Net.SeamEnergy

/-!
# Partition functions on circles in time of different lengths

The Ising model on `(ℤ/l)² × ℤ/N` with the coupling `tanh K` in space and `w` in time, and its
partition function `Z_N(K)` (`LGT.Ising.circleSum`). If the finite criterion for the decay of the
correlations holds at `K`, for a box with the side `M_t` in time, then for `q ≥ 1`

`Z_N(K)^q ≤ e^{q (l² w^N + 2 l² N K 2^{-n})} Z_{qN}(K)`, `2 n (M_t + 1) ≤ N`
(`LGT.Ising.circleSum_pow_le`).

If the time is discretized with the step `ε`, `K` is of the order of `ε`, so `N K` is a time, and
`w^N` and `2^{-n}` are exponentially small in the time `ε N`. For `q → ∞` the right side is given by
the lowest energy, so the trace of `e^{-u H}` is `e^{-u E₀}` up to a factor
`1 + O(l² (1 + u) e^{-c u})` (a paper argument, not in this file).

*Proof.* At `K = 0` the columns are independent. The derivative of `q log Z_N - log Z_{qN}` is `q`
times a sum over the links in space of the difference of the correlations on the two circles
(`LGT.Ising.mean_circle_le`). See section 4 of `docs/conjectures/toric_code_critical_point.md`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

variable {l N : ℕ} [NeZero l] [NeZero N]

/-- The couplings `u` in space and `w` in time. -/
def spaceTime (u w : ℝ) : Option (Fin 2) → ℝ
  | none => w
  | some _ => u

/-- The partition function on a circle in time with `N` steps. -/
def circleSum (l N : ℕ) [NeZero l] [NeZero N] (w K : ℝ) : ℝ :=
  ∑ σ, Ising.weight (bsrc (sides l N)) (bdst (sides l N))
    (dirCoupling (sides l N) (spaceTime (Real.tanh K) w)) σ

/-- The links in space. -/
def spaceLinks (l N : ℕ) [NeZero l] [NeZero N] : Finset (Box (sides l N) × Option (Fin 2)) :=
  univ.filter fun e ↦ e.2 ≠ none

theorem dirCoupling_spaceTime (w K : ℝ) : dirCoupling (sides l N) (spaceTime (Real.tanh K) w) =
    partCoupling (spaceLinks l N) (fun _ ↦ w) K := by
  funext ⟨v, i⟩
  rcases i with - | i
  · exact (ite_eq_right (by simp [spaceLinks])).symm
  · exact (ite_eq_left (by simp [spaceLinks])).symm

/-! ### Independent columns -/

/-- Without couplings in space the columns are independent. -/
theorem circleSum_zero_le {w : ℝ} (hw : 0 ≤ w) : circleSum l N w 0 ≤
    Fintype.card (Box (sides l N) → ℤˣ) * Real.exp (l ^ 2 * w ^ N) := by
  classical
  set t := dirCoupling (sides l N) (spaceTime (Real.tanh 0) w) with ht
  set S : Box (sides l N) × Option (Fin 2) → Finset (Box (sides l N)) :=
    fun e ↦ symmDiff {bsrc _ e} {bdst _ e} with hS
  have ht0 : ∀ e, 0 ≤ t e := by
    rintro ⟨v, - | i⟩
    · exact hw
    · exact Real.tanh_zero.symm.le
  have h1 : circleSum l N w 0 = Fintype.card (Box (sides l N) → ℤˣ) * chainSum S t 0 :=
    sum_coupledWeight_eq_chainSum S t
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  -- a closed chain without links in space is constant on the columns
  set col : (Fin 2 → ZMod l) → ZMod N → Box (sides l N) := fun p z ↦ fun
    | none => z
    | some μ => p μ with hcol
  have hcol_add : ∀ p z, col p z + Pi.single none 1 = col p (z + 1) := fun p z ↦ by
    funext i
    rcases i with - | μ
    · rw [Pi.add_apply, Pi.single_eq_same]
      rfl
    · rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ), add_zero]
  have hcol_eq : ∀ v : Box (sides l N), v = col (fun μ ↦ v (some μ)) (v none) := fun v ↦ by
    funext i
    rcases i with - | μ <;> rfl
  set Φ : ((Fin 2 → ZMod l) → ZMod 2) → Box (sides l N) × Option (Fin 2) → ZMod 2 :=
    fun g e ↦ if e.2 = none then g fun μ ↦ e.1 (some μ) else 0 with hΦ
  have hconst : ∀ f, chainBoundary S f = 0 → (∀ v μ, f (v, some μ) = 0) →
      f = Φ fun p ↦ f (col p 0, none) := fun f hf hs ↦ by
    have h2 : ∀ p (z : ZMod N), f (col p (z + 1), none) = f (col p z, none) := fun p z ↦ by
      have h3 := congrFun hf (col p (z + 1))
      rw [chainBoundary, Finset.sum_apply, Fintype.sum_prod_type_right, Fintype.sum_option,
        sum_eq_zero (s := (univ : Finset (Fin 2))) fun μ _ ↦ sum_eq_zero fun v _ ↦ by
          rw [hs, zero_smul, Pi.zero_apply], add_zero] at h3
      have h4 : ∀ v : Box (sides l N), (f (v, none) • indicatorTwo (S (v, none)))
          (col p (z + 1)) = (if v = col p (z + 1) then f (v, none) else 0) +
            if v = col p z then f (v, none) else 0 := fun v ↦ by
        have h5 : bdst (sides l N) (v, none) = v + Pi.single none 1 := rfl
        have h6 : col p (z + 1) = v + Pi.single none 1 ↔ v = col p z := by
          rw [← hcol_add, add_left_inj, eq_comm]
        rw [Pi.smul_apply, hS]
        dsimp only
        rw [indicatorTwo_symmDiff, indicatorTwo_singleton, indicatorTwo_singleton, h5,
          Pi.add_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul, mul_add]
        simp only [h6, mul_ite, mul_one, mul_zero, bsrc, @eq_comm _ (col p (z + 1)) v]
      rw [sum_congr rfl fun v _ ↦ h4 v, sum_add_distrib] at h3
      simp only [sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at h3
      revert h3
      generalize f (col p (z + 1), none) = a
      generalize f (col p z, none) = b
      revert a b
      decide
    have h3 : ∀ p (j : ℕ), f (col p (j : ZMod N), none) = f (col p 0, none) := fun p j ↦ by
      induction j with
      | zero => rw [Nat.cast_zero]
      | succ j ih => rw [Nat.cast_succ, h2, ih]
    funext ⟨v, i⟩
    rcases i with - | μ
    · have h4 := h3 (fun μ ↦ v (some μ)) (ZMod.val (n := N) (v none))
      have h5 : @Eq (ZMod N) ((ZMod.val (n := N) (v none) : ℕ) : ZMod N) (v none) :=
        ZMod.natCast_zmod_val (n := N) (v none)
      rw [h5, ← hcol_eq] at h4
      simp only [hΦ, ite_true, h4]
    · simp [hΦ, hs]
  have hnn : ∀ f : Box (sides l N) × Option (Fin 2) → ZMod 2,
      0 ≤ ∏ e, chainWeight (t e) (f e) := fun f ↦ prod_nonneg fun e _ ↦ chainWeight_nonneg (ht0 e) _
  have hval : ∀ g, ∏ e, chainWeight (t e) (Φ g e) =
      ∏ p, if g p = 0 then (1 : ℝ) else w ^ N := fun g ↦ by
    rw [Fintype.prod_prod_type_right, Fintype.prod_option]
    have h2 : ∏ μ : Fin 2, ∏ v : Box (sides l N),
        chainWeight (t (v, some μ)) (Φ g (v, some μ)) = 1 :=
      prod_eq_one fun μ _ ↦ prod_eq_one fun v _ ↦ by simp [hΦ, chainWeight]
    rw [h2, mul_one]
    set eqv : (Fin 2 → ZMod l) × ZMod N ≃ Box (sides l N) :=
      { toFun := fun q ↦ col q.1 q.2
        invFun := fun v ↦ (fun μ ↦ v (some μ), v none)
        left_inv := fun q ↦ rfl
        right_inv := fun v ↦ (hcol_eq v).symm } with heqv
    rw [← Equiv.prod_comp eqv, Fintype.prod_prod_type]
    refine prod_congr rfl fun p _ ↦ ?_
    have h3 : ∀ z : ZMod N, chainWeight (t (eqv (p, z), none)) (Φ g (eqv (p, z), none)) =
        if g p = 0 then 1 else w := fun z ↦ rfl
    rw [prod_congr rfl fun z _ ↦ h3 z, prod_const, card_univ, ZMod.card]
    split_ifs <;> simp
  have h2 : chainSum S t 0 ≤ ∑ g, ∏ e, chainWeight (t e) (Φ g e) := by
    rw [chainSum]
    have h3 : ∑ f with chainBoundary S f = 0, ∏ e, chainWeight (t e) (f e) =
        ∑ f with chainBoundary S f = 0 ∧ ∀ v μ, f (v, some μ) = 0,
          ∏ e, chainWeight (t e) (f e) := by
      rw [← filter_filter]
      refine (sum_subset (filter_subset _ _) fun f hf hf' ↦ ?_).symm
      have h4 : ¬ ∀ v μ, f (v, some μ) = 0 := fun h ↦ hf' (mem_filter.2 ⟨hf, h⟩)
      push Not at h4
      obtain ⟨v, μ, h4⟩ := h4
      refine prod_eq_zero (mem_univ (v, some μ)) ?_
      rw [chainWeight, ite_eq_right h4]
      exact Real.tanh_zero
    rw [h3]
    refine (sum_le_sum_of_subset_of_nonneg (t := univ.image Φ) (fun f hf ↦ ?_)
      fun f _ _ ↦ hnn f).trans (sum_image_le_of_nonneg fun f _ ↦ hnn f)
    obtain ⟨h4, h5⟩ := (mem_filter.1 hf).2
    exact mem_image.2 ⟨fun p ↦ f (col p 0, none), mem_univ _, (hconst f h4 h5).symm⟩
  refine h2.trans ?_
  rw [sum_congr rfl fun g _ ↦ hval g]
  have h3 : ∑ g : (Fin 2 → ZMod l) → ZMod 2, ∏ p, (if g p = 0 then (1 : ℝ) else w ^ N) =
      (1 + w ^ N) ^ (l ^ 2) := by
    have h4 := (prod_univ_sum (fun _ : Fin 2 → ZMod l ↦ (univ : Finset (ZMod 2)))
      fun _ a ↦ if a = 0 then (1 : ℝ) else w ^ N).symm
    rw [Fintype.piFinset_univ] at h4
    rw [h4]
    have h5 : ∑ a : ZMod 2, (if a = 0 then (1 : ℝ) else w ^ N) = 1 + w ^ N := by
      have h6 : (univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [h6, sum_pair (by decide)]
      simp
    rw [prod_congr rfl fun _ _ ↦ h5, prod_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  rw [h3]
  have hwN : 0 ≤ w ^ N := pow_nonneg hw N
  calc (1 + w ^ N) ^ (l ^ 2) ≤ Real.exp (w ^ N) ^ (l ^ 2) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (w ^ N)]) _
    _ = _ := by
      rw [← Real.exp_natCast_mul]
      push_cast
      rfl

/-- The partition function is at least the number of configurations. -/
theorem card_le_circleSum {w K : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K) :
    (Fintype.card (Box (sides l N) → ℤˣ) : ℝ) ≤ circleSum l N w K := by
  classical
  have ht0 : ∀ e, 0 ≤ dirCoupling (sides l N) (spaceTime (Real.tanh K) w) e := by
    rintro ⟨v, - | i⟩
    exacts [hw, tanh_nonneg hK]
  rw [circleSum, Ising.weight, sum_coupledWeight_eq_chainSum, chainSum]
  refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
  let t := dirCoupling (sides l N) (spaceTime (Real.tanh K) w)
  let S := fun e ↦ symmDiff ({bsrc (sides l N) e} : Finset _) {bdst (sides l N) e}
  have h0 : (0 : Box (sides l N) × Option (Fin 2) → ZMod 2) ∈
      univ.filter (fun f ↦ chainBoundary S f = 0) := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp [chainBoundary]
  have h := Finset.single_le_sum (f := fun f : Box (sides l N) × Option (Fin 2) → ZMod 2 ↦
    ∏ e, chainWeight (t e) (f e)) (fun f _ ↦ prod_nonneg fun e _ ↦
      chainWeight_nonneg (ht0 e) _) h0
  simpa only [Pi.zero_apply, chainWeight, ite_true, prod_const_one] using h

/-! ### The derivative in the coupling -/

theorem circleSum_pos {w K : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K) :
    0 < circleSum l N w K :=
  lt_of_lt_of_le (Nat.cast_pos.2 Fintype.card_pos) (card_le_circleSum hw hK)

/-- The correlation of two neighbours in space. -/
def bondMean (l N : ℕ) [NeZero l] [NeZero N] (w K : ℝ) (v : Box (sides l N)) (μ : Fin 2) : ℝ :=
  mean (bsrc _) (bdst _) (dirCoupling (sides l N) (spaceTime (Real.tanh K) w))
    fun σ ↦ spin {v} σ * spin {v + Pi.single (some μ) 1} σ

theorem bondMean_eq (w K : ℝ) (v v' : Box (sides l N)) (μ : Fin 2) :
    bondMean l N w K v μ = bondMean l N w K v' μ := by
  have h1 := mean_box_add (spaceTime (Real.tanh K) w) v (v + Pi.single (some μ) 1) (v' - v)
  rw [add_sub_cancel, add_right_comm, add_sub_cancel] at h1
  exact h1.symm

theorem card_box_sides : Fintype.card (Box (sides l N)) = l ^ 2 * N := by
  rw [Fintype.card_pi, Fintype.prod_option]
  simp only [ZMod.card]
  rw [Fin.prod_univ_two]
  change N * (l * l) = _
  ring

/-- The derivative of the logarithm of the partition function. -/
theorem hasDerivAt_log_circleSum {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) {K : ℝ} (hK : 0 ≤ K)
    (v : Box (sides l N)) : HasDerivAt (fun K ↦ Real.log (circleSum l N w K))
      (l ^ 2 * N * ∑ μ, (bondMean l N w K v μ - Real.tanh K)) K := by
  classical
  have h1 := hasDerivAt_log_signed (S := fun e ↦ symmDiff {bsrc (sides l N) e} {bdst _ e})
    (A := spaceLinks l N) (w := fun _ ↦ w) (fun _ ↦ hw) (fun _ ↦ hw1) (fun _ ↦ 1) hK
  have hone : ∀ K, (fun e ↦ sgnR 1 * partCoupling (spaceLinks l N) (fun _ ↦ w) K e) =
      dirCoupling (sides l N) (spaceTime (Real.tanh K) w) := fun K ↦ by
    rw [dirCoupling_spaceTime]
    funext e
    simp [sgnR]
  simp only [hone] at h1
  refine h1.congr_deriv ?_
  have h2 : ∀ (u : Box (sides l N)) (μ : Fin 2), sgnR 1 *
      signedMean (fun e ↦ symmDiff {bsrc (sides l N) e} {bdst _ e})
        (partCoupling (spaceLinks l N) (fun _ ↦ w) K) (fun _ ↦ 1)
          (spin (symmDiff {bsrc (sides l N) (u, some μ)} {bdst _ (u, some μ)})) =
            bondMean l N w K v μ := fun u μ ↦ by
    rw [signedMean, hone, bondMean_eq w K v u μ, bondMean, mean]
    have h3 : sgnR 1 = 1 := by simp [sgnR]
    rw [h3, one_mul]
    congr 1
    funext σ
    rw [spin_mul_spin]
    rfl
  have h3 : ∀ f : Box (sides l N) × Option (Fin 2) → ℝ,
      ∑ e ∈ spaceLinks l N, f e = ∑ μ : Fin 2, ∑ u, f (u, some μ) := fun f ↦ by
    rw [spaceLinks, sum_filter, Fintype.sum_prod_type_right, Fintype.sum_option]
    simp
  rw [h3]
  simp only [h2]
  rw [mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_const, card_univ, card_box_sides, nsmul_eq_mul]
  push_cast
  ring

/-! ### The comparison -/

theorem spaceTime_mem {w K : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hK : 0 ≤ K) (i : Option (Fin 2)) :
    0 ≤ spaceTime (Real.tanh K) w i ∧ spaceTime (Real.tanh K) w i < 1 := by
  rcases i with - | i
  exacts [⟨hw, hw1⟩, ⟨tanh_nonneg hK, Real.tanh_lt_one K⟩]

/-- The correlation of two neighbours in space is almost the same on a longer circle. -/
theorem bondMean_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) {K : ℝ} (hK : 0 ≤ K) {N' : ℕ} [NeZero N']
    (hN : N ≤ N') {M : Option (Fin 2) → ℕ} [∀ i, NeZero (M i)] (hML : ∀ i, M i ≤ sides l N i)
    {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S)
    (h : exitWeight M (spaceTime (Real.tanh K) w) S x₀ ≤ 1 / 2) (n : ℕ)
    (hn : 2 * (n * (M none + 1)) ≤ N) (hN2 : 2 ≤ N) (μ : Fin 2) :
    bondMean l N w K 0 μ ≤ (1 / 2) ^ n + bondMean l N' w K 0 μ := by
  classical
  set v : Box (sides l N) := fun
    | none => ((N / 2 : ℕ) : ZMod N)
    | some _ => 0 with hv
  have hlt : N / 2 < N := Nat.div_lt_self (by omega) one_lt_two
  have hval : ZMod.val (n := N) (v none) = N / 2 := ZMod.val_natCast_of_lt hlt
  have hdist : ∀ z : ZMod N, z = ((N / 2 : ℕ) : ZMod N) → torusDist z 0 = N / 2 := by
    rintro z rfl
    have h1 := torusDist_add_natCast (0 : ZMod N) (n := N / 2) (by omega)
    rwa [zero_add, torusDist_comm] at h1
  have hmem : ∀ x : Box (sides l N), x none = v none → x ∉ slice (sides l N) none :=
    fun x hx hx' ↦ by
      have h1 : v none = 0 := by rw [← hx]; exact (mem_filter.1 hx').2
      have h2 := (ZMod.val_eq_zero (n := N) (v none)).2 h1
      omega
  have hv' : (v + Pi.single (some μ) 1 : Box (sides l N)) none = v none := by
    rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ).symm, add_zero]
  have h1 := mean_circle_le (l := l) (fun i ↦ (spaceTime_mem hw hw1 hK i).1)
    (fun i ↦ (spaceTime_mem hw hw1 hK i).2) hN hML hS hx₀ h n (x := v)
    (y := v + Pi.single (some μ) 1) (le_trans (by omega) (hdist _ rfl).ge)
    (hmem v rfl) (hmem _ hv')
  have h2 : longer l N N' (v + Pi.single (some μ) 1) =
      longer l N N' v + Pi.single (some μ) 1 := by
    funext i
    rcases i with - | j
    · rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none μ).symm, add_zero]
      change ((ZMod.val (n := N) _ : ℕ) : ZMod N') = ((ZMod.val (n := N) _ : ℕ) : ZMod N')
      rw [hv']
    · change (v + Pi.single (some μ) 1 : Box (sides l N)) (some j) = _
      rw [Pi.add_apply, Pi.add_apply]
      by_cases hj : j = μ
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_same]
        rfl
      · have hj' : (some j : Option (Fin 2)) ≠ some μ := fun h ↦ hj (Option.some_injective _ h)
        rw [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj']
        rfl
  rw [h2] at h1
  rw [bondMean_eq w K 0 v μ, bondMean_eq w K 0 (longer l N N' v) μ]
  exact h1

/-- The criterion holds at all smaller couplings. -/
theorem exitWeight_spaceTime_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) {K K' : ℝ} (hK' : 0 ≤ K')
    (hK : K' ≤ K) {M : Option (Fin 2) → ℕ} [∀ i, NeZero (M i)] (S : Finset (Box M)) (x₀ : Box M) :
    exitWeight M (spaceTime (Real.tanh K') w) S x₀ ≤
      exitWeight M (spaceTime (Real.tanh K) w) S x₀ := by
  refine exitWeight_mono (fun i ↦ (spaceTime_mem hw hw1 hK' i).1) (fun i ↦ ?_)
    (fun i ↦ (spaceTime_mem hw hw1 (hK'.trans hK) i).2) S x₀
  rcases i with - | i
  exacts [le_refl w, tanh_mono hK]

/-- The logarithm of the ratio of the partition functions, with a linear term. -/
def logRatio (l N N' : ℕ) [NeZero l] [NeZero N] [NeZero N'] (q : ℕ) (w Γ K : ℝ) : ℝ :=
  Γ * K + Real.log (circleSum l N' w K) - q * Real.log (circleSum l N w K)

theorem hasDerivAt_logRatio {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) {K : ℝ} (hK : 0 ≤ K) (q : ℕ)
    {N' : ℕ} [NeZero N'] (Γ : ℝ) : HasDerivAt (logRatio l N N' q w Γ) (Γ * 1 +
      l ^ 2 * N' * ∑ μ, (bondMean l N' w K 0 μ - Real.tanh K) -
        q * (l ^ 2 * N * ∑ μ, (bondMean l N w K 0 μ - Real.tanh K))) K :=
  (((hasDerivAt_id K).const_mul Γ).add (hasDerivAt_log_circleSum hw hw1 hK 0)).sub
    ((hasDerivAt_log_circleSum hw hw1 hK 0).const_mul (q : ℝ))

/-- The derivative is nonnegative if the correlations on the two circles are close. -/
theorem deriv_logRatio_nonneg {N' q : ℕ} (hN' : N' = q * N) {m m' : Fin 2 → ℝ} {δ r : ℝ}
    (h : ∀ μ, m μ ≤ δ + m' μ) : 0 ≤ q * (2 * (l : ℝ) ^ 2 * N * δ) * 1 +
      l ^ 2 * N' * ∑ μ, (m' μ - r) - q * (l ^ 2 * N * ∑ μ, (m μ - r)) := by
  have h3 : 0 ≤ (q : ℝ) * (l ^ 2 * N) * (2 * δ + ∑ μ, m' μ - ∑ μ, m μ) := by
    refine mul_nonneg (by positivity) ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    linarith [h 0, h 1]
  have h4 : (N' : ℝ) = q * N := by rw [hN']; push_cast; rfl
  rw [sum_sub_distrib, sum_sub_distrib, h4]
  linarith

/-- The logarithm of the ratio grows at most linearly in the coupling. -/
theorem log_circleSum_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) {K : ℝ} (hK : 0 ≤ K) {q N' : ℕ}
    [NeZero N'] (hN' : N' = q * N) (hq : 0 < q) {M : Option (Fin 2) → ℕ} [∀ i, NeZero (M i)]
    (hML : ∀ i, M i ≤ sides l N i) {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M}
    (hx₀ : x₀ ∈ S) (h : exitWeight M (spaceTime (Real.tanh K) w) S x₀ ≤ 1 / 2) (n : ℕ)
    (hn : 2 * (n * (M none + 1)) ≤ N) (hN2 : 2 ≤ N) :
    logRatio l N N' q w (q * (2 * l ^ 2 * N * (1 / 2) ^ n)) 0 ≤
      logRatio l N N' q w (q * (2 * l ^ 2 * N * (1 / 2) ^ n)) K := by
  have hNN : N ≤ N' := by rw [hN']; exact Nat.le_mul_of_pos_left N hq
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 K)
    (fun K' h ↦ (hasDerivAt_logRatio hw hw1 h.1 q _).continuousAt.continuousWithinAt)
    (fun K' h ↦ (hasDerivAt_logRatio hw hw1 (interior_subset h).1 q
      _).differentiableAt.differentiableWithinAt)
    (fun K' hK' ↦ ?_) (Set.left_mem_Icc.2 hK) (Set.right_mem_Icc.2 hK) hK
  have h0 := (interior_subset hK' : K' ∈ Set.Icc 0 K)
  rw [(hasDerivAt_logRatio hw hw1 h0.1 q _).deriv]
  exact deriv_logRatio_nonneg hN' fun μ ↦ bondMean_le hw hw1 h0.1 hNN hML hS hx₀
    ((exitWeight_spaceTime_le hw hw1 h0.1 h0.2 S x₀).trans h) n hn hN2 μ

theorem card_spins (l N q N' : ℕ) [NeZero l] [NeZero N] [NeZero N'] (hN' : N' = q * N) :
    (Fintype.card (Box (sides l N') → ℤˣ) : ℝ) =
      (Fintype.card (Box (sides l N) → ℤˣ) : ℝ) ^ q := by
  rw [Fintype.card_fun, Fintype.card_fun, card_box_sides, card_box_sides, hN']
  push_cast
  rw [← pow_mul]
  congr 1
  ring

/-- **The partition functions on circles in time of different lengths**, if the correlations decay.
The circle has `N` steps, the longer one `N' = q N`. -/
theorem circleSum_pow_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) {K : ℝ} (hK : 0 ≤ K) {q N' : ℕ}
    [NeZero N'] (hN' : N' = q * N) (hq : 0 < q) {M : Option (Fin 2) → ℕ} [∀ i, NeZero (M i)]
    (hML : ∀ i, M i ≤ sides l N i) {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M}
    (hx₀ : x₀ ∈ S) (h : exitWeight M (spaceTime (Real.tanh K) w) S x₀ ≤ 1 / 2) (n : ℕ)
    (hn : 2 * (n * (M none + 1)) ≤ N) (hN2 : 2 ≤ N) :
    circleSum l N w K ^ q ≤ Real.exp (q * (l ^ 2 * w ^ N + 2 * l ^ 2 * N * K * (1 / 2) ^ n)) *
      circleSum l N' w K := by
  have h1 := log_circleSum_le hw hw1 hK hN' hq hML hS hx₀ h n hn hN2
  rw [logRatio, logRatio, mul_zero, zero_add] at h1
  have hcard := card_spins l N q N' hN'
  have hC : (0 : ℝ) < Fintype.card (Box (sides l N) → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have h2 : q * Real.log (circleSum l N w 0) ≤
      q * Real.log (Fintype.card (Box (sides l N) → ℤˣ)) + q * (l ^ 2 * w ^ N) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    refine (Real.log_le_log (circleSum_pos hw le_rfl) (circleSum_zero_le hw)).trans ?_
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h3 : q * Real.log (Fintype.card (Box (sides l N) → ℤˣ)) ≤
      Real.log (circleSum l N' w 0) := by
    rw [← Real.log_pow, ← hcard]
    exact Real.log_le_log (by rw [hcard]; exact pow_pos hC q) (card_le_circleSum hw le_rfl)
  have h5 : Real.log (circleSum l N w K ^ q) ≤
      q * (l ^ 2 * w ^ N + 2 * l ^ 2 * N * K * (1 / 2) ^ n) +
        Real.log (circleSum l N' w K) := by
    rw [Real.log_pow]
    linarith
  have h6 := Real.exp_le_exp.2 h5
  rwa [Real.exp_add, Real.exp_log (pow_pos (circleSum_pos hw hK) q),
    Real.exp_log (circleSum_pos hw hK)] at h6

end LGT.Ising

end
