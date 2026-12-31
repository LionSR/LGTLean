/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FreeBadChains
import LGTLean.Net.LoopTraces
import LGTLean.Net.WiredComparison

/-!
# The mean of the site term of the quantum Potts model

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`,
`X = α Σ_e 1{s_{src e} = s_{dst e}} + β Σ_y E_y` with `α, β > 0` (`LGT.SpaceTime.pottsMatrix`), and
its random clusters in space and time (`LGT.HomogeneousClusters.clusterWeight` with the odds
`LGT.SpaceTime.odds`).

* `LGT.SpaceTime.rejoinedProb`: the probability that the ends of a bond `e` are joined by the open
  bonds other than `e`.
* `LGT.SpaceTime.prob_rejoined_and_mem`: this event and "`e` is open" have the probability
  `a_e/(1 + a_e)` times that of this event, `a_e` the odds.
* `LGT.SpaceTime.tendsto_siteMean`: **the mean of `Σ_y E_y` in the state `e^{k X}` is the limit of
  the sum over `y` of `1/q + (1 - 1/q) (1 - a/(1 + a) P(J_y))`**, `J_y` the event for the bond in
  time from `(y, -1)` to `(y, 0)`, and `a = q (m + 1)/β`.
* `LGT.SpaceTime.abs_siteMean_sub_le`: if these probabilities on the tori with `k` and with `k'`
  units of time differ by at most `ε` for infinitely many numbers of time steps, the means differ by
  at most `M^d ε`.

*Proof.* `E_y` is the mean over the operators that multiply the spin at `y` by an element `g` of
`K`. With such an operator between two steps in time, the condition at the bond from `(y, -1)` to
`(y, 0)` is changed by `g`. For `g ≠ 1` it cannot be satisfied if this bond is open and its ends are
joined by the others, and otherwise the number of the spins is not changed.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.PottsTrace

variable {X K : Type*} [Fintype X] [DecidableEq X] [CommGroup K] [Fintype K] [DecidableEq K]

/-- **The site term** as a sum over the multiplications of one spin. -/
theorem siteSum_eq_sum_shift : siteSum X K =
    ∑ v, (Fintype.card K : ℝ)⁻¹ • ∑ g : K, shiftOperator (fun _ ↦ 1) (Pi.mulSingle v g) := by
  ext s s'
  simp only [siteSum, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shiftOperator]
  refine sum_congr rfl fun v _ ↦ congrArg _ ?_
  rw [prod_ite_zero, prod_const_one]
  have h1 : ∀ g : K, s = s' * Pi.mulSingle v g ↔
      g = (s' v)⁻¹ * s v ∧ ∀ u ∈ univ.erase v, s u = s' u := fun g ↦ by
    constructor
    · rintro rfl
      refine ⟨by simp, fun u hu ↦ ?_⟩
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hu), mul_one]
    · rintro ⟨rfl, h⟩
      funext u
      by_cases hu : u = v
      · subst hu
        simp
      · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hu, mul_one, h u (mem_erase.2 ⟨hu, mem_univ u⟩)]
  simp only [h1]
  by_cases h : ∀ u ∈ univ.erase v, s u = s' u
  · rw [ite_eq_left h]
    simp only [and_iff_left h, sum_ite_eq', mem_univ, ite_true]
  · rw [ite_eq_right h, sum_eq_zero fun g _ ↦ ite_eq_right fun h' ↦ h h'.2]

end LGT.PottsTrace

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### One bond in time -/

/-- The bond in time from `(v, -1)` to `(v, 0)`. -/
def seamBond (v : Fin d → ZMod M) : Bond d M T := ((v, -1), none)

/-- The ends of `e` are joined by the open bonds other than `e`. -/
def IsRejoined (e : Bond d M T) (O : Finset (Bond d M T)) : Prop :=
  Reach ends (O.erase e) {e.1} (e.1 + step e.2)

open scoped Classical in
/-- **The probability that the ends of a bond are joined by the others.** -/
def rejoinedProb (G : Type*) [CommGroup G] [Finite G] (q α β τ : ℝ) (e : Bond d M T) : ℝ :=
  mean (clusterWeight G ends (odds q α β τ) ∅) fun O ↦ if IsRejoined e O then 1 else 0

open scoped Classical in
/-- Given that the ends of `e` are joined by the others, `e` is open with the probability
`a_e/(1 + a_e)`. -/
theorem prob_rejoined_and_mem {G : Type*} [CommGroup G] [Finite G] {q α β τ : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (e : Bond d M T) :
    mean (clusterWeight G ends (odds q α β τ) ∅)
        (fun O ↦ if e ∈ O ∧ IsRejoined e O then 1 else 0) =
      odds q α β τ e / (1 + odds q α β τ e) * rejoinedProb G q α β τ e := by
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ
  have h1 := eventWeight_mem_mul (G := G) (S := ends) (B := ∅) (a := odds q α β τ) (r := 1)
    (P := IsRejoined e) (isFree_erase fun O ↦ Reach ends O {e.1} (e.1 + step e.2))
    fun O hO h ↦ by
      rw [IsRejoined, erase_eq_of_notMem hO] at h
      exact clusterWeight_insert_of_reach (fun v ↦ mem_ends) hO h
  rw [rejoinedProb]
  unfold clusterWeight
  rw [mean_event, show (fun O ↦ if e ∈ O ∧ IsRejoined e O then (1 : ℝ) else 0) = fun O ↦
    @ite ℝ (e ∈ O ∧ IsRejoined e O) (Classical.propDecidable _) 1 0 from funext fun O ↦ by congr,
    mean_event, ← mul_div_assoc]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith [ha e]), mul_comm, ← h1]
  exact congrArg _ (eventWeight_congr fun O ↦ and_comm)

theorem reach_erase_const {h : Vertex d M T → K} {e : Bond d M T} {O : Finset (Bond d M T)}
    (hO : ∀ e' ∈ O.erase e, h e'.1 = h (e'.1 + step e'.2)) {x w : Vertex d M T}
    (hw : Reach ends (O.erase e) {x} w) : h w = h x := by
  induction hw with
  | start hv => rw [mem_singleton.1 hv]
  | step _ he hu hv ih =>
    rw [← ih]
    have h1 := hO _ he
    rcases mem_ends.1 hu with rfl | rfl <;> rcases mem_ends.1 hv with rfl | rfl
    exacts [rfl, h1.symm, h1, rfl]

/-- **The spins with a changed condition at one bond in time.** -/
theorem slitSpins_mulSingle_nonempty (v : Fin d → ZMod M) (g : K) (O : Finset (Bond d M T)) :
    (slitSpins (1 : Fin d → K) (Pi.mulSingle v g) O).Nonempty ↔
      g = 1 ∨ ¬(seamBond v ∈ O ∧ IsRejoined (seamBond v) O) := by
  classical
  -- the condition at the bonds
  have h0 : ∀ (h : Vertex d M T → K) (e : Bond d M T), e ≠ seamBond v →
      (IsSlit (1 : Fin d → K) (Pi.mulSingle v g) h e ↔ h e.1 = h (e.1 + step e.2)) :=
    fun h e he ↦ by
      unfold IsSlit
      rw [twist_one, mul_one]
      split_ifs with h1
      · have h2 : e.1.1 ≠ v := fun h2 ↦ he (Prod.ext (Prod.ext h2 (eq_neg_of_add_eq_zero_left h1.2))
          h1.1)
        rw [Pi.mulSingle_eq_of_ne h2, mul_one]
      · rfl
  have h1 : ∀ h : Vertex d M T → K, IsSlit (1 : Fin d → K) (Pi.mulSingle v g) h (seamBond v) ↔
      h (seamBond (T := T) v).1 = h ((seamBond (T := T) v).1 + step none) * g := fun h ↦ by
    unfold IsSlit
    rw [ite_eq_left ⟨rfl, neg_add_cancel 1⟩]
    simp [seamBond]
  constructor
  · rintro ⟨h, hh⟩
    have h2 := (mem_filter.1 hh).2
    refine or_iff_not_imp_right.2 fun h3 ↦ ?_
    obtain ⟨h4, h5⟩ := not_not.1 h3
    have h6 := reach_erase_const (h := h)
      (fun e he ↦ (h0 h e (ne_of_mem_erase he)).1 (h2 e (mem_of_mem_erase he))) h5
    have h7 := (h1 h).1 (h2 _ h4)
    rw [← h6] at h7
    exact mul_eq_left.1 h7.symm
  · rintro (rfl | h)
    · refine ⟨1, mem_filter.2 ⟨mem_univ _, fun e _ ↦ ?_⟩⟩
      by_cases he : e = seamBond v
      · subst he
        exact (h1 1).2 (by simp)
      · exact (h0 1 e he).2 rfl
    · refine ⟨fun w ↦ if seamBond v ∈ O ∧ Reach ends (O.erase (seamBond v))
        {(seamBond (T := T) v).1} w then g else 1, mem_filter.2 ⟨mem_univ _, fun e heO ↦ ?_⟩⟩
      by_cases he : e = seamBond v
      · subst he
        refine (h1 _).2 ?_
        have h' : ¬(seamBond v ∈ O ∧ Reach ends (O.erase (seamBond v)) {(seamBond (T := T) v).1}
          ((seamBond (T := T) v).1 + step none)) := h
        rw [ite_eq_left ⟨heO, .start (mem_singleton_self _)⟩, ite_eq_right h', one_mul]
      · refine (h0 _ e he).2 ?_
        have h2 := mem_erase.2 ⟨he, heO⟩
        have h3 := mem_ends.2 (.inl rfl : e.1 = e.1 ∨ e.1 = e.1 + step e.2)
        have h4 := mem_ends.2 (.inr rfl : e.1 + step e.2 = e.1 ∨ e.1 + step e.2 = e.1 + step e.2)
        exact ite_congr (propext (and_congr_right fun _ ↦
          ⟨fun h ↦ h.step h2 h3 h4, fun h ↦ h.step h2 h4 h3⟩)) (fun _ ↦ rfl) fun _ ↦ rfl

/-- The sum over the multiplications of one spin. -/
theorem sum_slitSum_mulSingle (v : Fin d → ZMod M) {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) : (Fintype.card K : ℝ)⁻¹ *
      ∑ g : K, slitSum T (1 : Fin d → K) (fun _ ↦ 1) (Pi.mulSingle v g) α β τ /
        pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist (1 : Fin d → K)) T
          (fun _ ↦ 1) (α / τ) (β / τ) =
      (Fintype.card K : ℝ)⁻¹ + (1 - (Fintype.card K : ℝ)⁻¹) *
        (1 - odds (Fintype.card K) α β τ (seamBond (T := T) v) /
          (1 + odds (Fintype.card K) α β τ (seamBond (T := T) v)) *
            rejoinedProb K (Fintype.card K) α β τ (seamBond (T := T) v)) := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hpos := clusterWeight_pos (G := K) (S := ends)
    (odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ) ∅
  set μ := clusterWeight K ends (odds (d := d) (M := M) (T := T) (Fintype.card K) α β τ) ∅ with hμ
  set P := mean μ fun O ↦ if ¬(seamBond v ∈ O ∧ IsRejoined (seamBond v) O) then 1 else 0 with hP
  have h1 : ∀ g : K, slitSum T (1 : Fin d → K) (fun _ ↦ 1) (Pi.mulSingle v g) α β τ /
      pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist (1 : Fin d → K)) T
        (fun _ ↦ 1) (α / τ) (β / τ) = if g = 1 then 1 else P := fun g ↦ by
    have h2 : slitSum T (1 : Fin d → K) (fun _ ↦ 1) (Pi.mulSingle v g) α β τ /
        pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist (1 : Fin d → K)) T
          (fun _ ↦ 1) (α / τ) (β / τ) =
        mean μ fun O ↦ if g = 1 ∨ ¬(seamBond v ∈ O ∧ IsRejoined (seamBond v) O) then 1 else 0 := by
      rw [slitSum_eq _ _ _ hβ hτ, pathSum_twist 1 hβ hτ, mul_div_mul_left _ _ (by positivity), mean]
      simp only [isCompatible_one, ite_true, one_mul, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun O _ ↦ ?_
      by_cases h : g = 1 ∨ ¬(seamBond v ∈ O ∧ IsRejoined (seamBond v) O)
      · rw [ite_eq_left h, card_slitSpins_eq ((slitSpins_mulSingle_nonempty v g O).2 h), one_mul]
        rfl
      · rw [ite_eq_right h, not_nonempty_iff_eq_empty.1
          (mt (slitSpins_mulSingle_nonempty v g O).1 h)]
        simp
    rw [h2]
    by_cases hg : g = 1
    · rw [ite_eq_left hg]
      simp only [hg, true_or, ite_true]
      rw [mean]
      simp only [one_mul]
      exact div_self (sum_pos (fun O _ ↦ hpos O) univ_nonempty).ne'
    · rw [ite_eq_right hg]
      simp only [hg, false_or]
      rfl
  have h3 : P = 1 - odds (Fintype.card K) α β τ (seamBond (T := T) v) /
      (1 + odds (Fintype.card K) α β τ (seamBond (T := T) v)) *
        rejoinedProb K (Fintype.card K) α β τ (seamBond (T := T) v) := by
    rw [← prob_rejoined_and_mem hq hα hβ hτ, hP]
    convert LGT.BadChains.mean_not hpos fun O ↦ seamBond v ∈ O ∧ IsRejoined (seamBond v) O
  simp only [h1]
  rw [← h3, ← add_sum_erase univ _ (mem_univ (1 : K)), ite_eq_left rfl,
    sum_congr rfl fun g hg ↦ ite_eq_right (ne_of_mem_erase hg), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  field_simp

/-! ### The limit -/

variable {α β : ℝ}

/-- **The mean of the site term** is the limit of a sum of probabilities. -/
theorem tendsto_siteMean (hα : 0 < α) (hβ : 0 < β) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ ∑ v : Fin d → ZMod M, ((Fintype.card K : ℝ)⁻¹ +
      (1 - (Fintype.card K : ℝ)⁻¹) * (1 -
        (Fintype.card K * ((m : ℝ) + 1) / β) / (1 + Fintype.card K * ((m : ℝ) + 1) / β) *
          rejoinedProb K (Fintype.card K) α β ((m : ℝ) + 1)
            (seamBond (T := k * (m + 1)) v)))) atTop
      (𝓝 ((siteSum (Fin d → ZMod M) K *
        NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace /
          (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace)) := by
  have h1 : (siteSum (Fin d → ZMod M) K *
      NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace =
        ∑ v, (Fintype.card K : ℝ)⁻¹ * ∑ g : K, (shiftOperator (fun _ ↦ 1) (Pi.mulSingle v g) *
          NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace := by
    rw [siteSum_eq_sum_shift, Matrix.sum_mul, trace_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.sum_mul, trace_sum]
  rw [h1, sum_div]
  refine tendsto_finsetSum _ fun v _ ↦ ?_
  rw [mul_div_assoc, sum_div]
  refine ((tendsto_finsetSum univ fun g _ ↦ (tendsto_slitSum 1 α β (Pi.mulSingle v g) k).div
    (tendsto_trace_one 1 α β k) (trace_exp_pottsMatrix_pos 1 α β k).ne').const_mul _).congr
      fun m ↦ ?_
  exact sum_slitSum_mulSingle (T := k * (m + 1)) v hα hβ (by positivity)

/-- **The means of the site term for two lengths of time.** -/
theorem abs_siteMean_sub_le (hα : 0 < α) (hβ : 0 < β) {k k' : ℕ} [NeZero k] [NeZero k'] {ε : ℝ}
    (h : ∃ᶠ m : ℕ in atTop, ∀ v : Fin d → ZMod M,
      |rejoinedProb K (Fintype.card K) α β ((m : ℝ) + 1) (seamBond (T := k * (m + 1)) v) -
        rejoinedProb K (Fintype.card K) α β ((m : ℝ) + 1) (seamBond (T := k' * (m + 1)) v)| ≤ ε) :
    |(siteSum (Fin d → ZMod M) K *
        NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace /
          (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace -
      (siteSum (Fin d → ZMod M) K *
        NormedSpace.exp ((k' : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace /
          (NormedSpace.exp ((k' : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace| ≤
        M ^ d * ε := by
  have hq : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.2 Fintype.card_pos
  refine le_of_tendsto_of_frequently ((tendsto_siteMean hα hβ k).sub
    (tendsto_siteMean hα hβ k')).abs (h.mono fun m hm ↦ ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ε fun v _ ↦ ?_).trans
    (le_of_eq ?_))
  · set θ : ℝ := (Fintype.card K * ((m : ℝ) + 1) / β) / (1 + Fintype.card K * ((m : ℝ) + 1) / β)
    have h0 : 0 < Fintype.card K * ((m : ℝ) + 1) / β := by positivity
    have h1 : 0 ≤ θ := by positivity
    have h2 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h3 : 0 ≤ (Fintype.card K : ℝ)⁻¹ := by positivity
    have h4 : (Fintype.card K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
    rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_left, ← mul_sub, ← mul_assoc,
      abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 h4) h1), abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (by linarith) h2).trans (by linarith))).trans (hm v)
  · rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl

end LGT.SpaceTime

end
