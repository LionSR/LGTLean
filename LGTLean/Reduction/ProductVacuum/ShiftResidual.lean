/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ShiftGap

/-!
# The cluster equation about its first iterate

Write `C` for the first iterate of the cluster equation, starting at zero.
It is supported on single shifts. Suppose that a site belongs to at most
`d` terms, and that at most `b` terms avoiding a site of a shift can meet
the shift. For square plaquettes with both signs these numbers are `4` and `6`.

Assume `d c ≤ Δ m κ`, where `m` is the least allowed number of excited sites
of a nonzero neutral configuration. For neutral functions in the ball
`siteNorm (T - C) ≤ R` the sum of absolute coefficients at each site is at most
`τ = κ + R / m`. Put `u = 1 + τ (1 + τ)` and `M = (1 + 2 τ) u^(k-1)`.
This ball is invariant provided

`d c (u^k - 1) + c M (b κ + d R) ≤ Δ R`.

For a term acting on the site, removing the bare shift saves one in `u^k`.
For the remaining terms, `C` costs at most `b κ` and `T - C` costs at most
`d R`. This gives equation (2) of `docs/conjectures/compact_qed_gap.md`,
§1, by a fixed point in a translated ball. The conclusion controls the
sum of absolute coefficients used for the gap. The separate bounds on
energy-weighted coefficients are not needed. All estimates are at finite
volume and finite local dimension.
-/

open ManyBody
open scoped ENNReal

noncomputable section

namespace LGT.ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {Q : Type*} [AddCommGroup Q] {ι : Type*} [Fintype ι]
  {ε : ∀ e, X e → ℝ} {S : ι → Finset E} {A : ι → Matrix (Config X) (Config X) ℂ}
  {q : Config X → Q} {Δ c κ τ R : ℝ} {k d m b : ℕ}

omit [AddCommGroup Q] in
/-- The first iterate of the cluster equation is the sum of the vacuum
columns divided by the unperturbed energy, with a minus sign. -/
theorem clusterStep_zero (x : Config X) :
    clusterStep ε (.trivial o) A 0 x = -(∑ i, A i x o) / (energy ε x : ℂ) := by
  simp only [clusterStep, creation_zero, conjExp, neg_zero, NormedSpace.exp_zero,
    one_mul, mul_one, ofMatrix_ket_apply, Matrix.sum_apply]

omit [AddCommGroup Q] [Fintype ι] in
private theorem site_part_le (e : E) (f : Config X → ℂ) :
    blockNorm 1 o (weigh o (fun I ↦ if e ∈ I then 1 else 0) f) ≤ ∑ x, ‖f x‖ := by
  rw [blockNorm_one_eq]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simp only [weigh]
  split_ifs <;> simp

omit [AddCommGroup Q] [Fintype ι] in
private theorem off_site_eq {s : Finset E} {V : Matrix (Config X) (Config X) ℂ}
    (hV : IsShift s V c) {e : E} (he : e ∉ s) (f : Config X → ℂ) :
    weigh o (fun I ↦ if e ∈ I then 1 else 0) (f - fun x ↦ V x o) =
      weigh o (fun I ↦ if e ∈ I then 1 else 0) f := by
  funext x
  by_cases hx : V x o = 0
  · simp [weigh, hx]
  · simp [weigh, hV.excited_eq_of_vacuum hx, he]

namespace IsShiftFamily

/-- The first iterate costs at most `d c / Δ` at each site. -/
theorem siteNorm_first_le (h : IsShiftFamily o ε S A q Δ c k d m)
    (hκ : d * c ≤ Δ * (m * κ)) (e : E) :
    siteNorm o 1 (clusterStep ε (.trivial o) A 0) e ≤ m * κ := by
  let w := fun I : Finset E ↦ if e ∈ I then (1 : ℝ) else 0
  have hcost : ∀ i, blockNorm 1 o (weigh o w (fun x ↦ A i x o)) ≤
      c * (if e ∈ S i then 1 else 0) := by
    intro i
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one]
      exact (site_part_le e _).trans ((h.isShift i).column_sum_le o)
    · have hz : weigh o w (fun x ↦ A i x o) = 0 := by
        funext x
        by_cases hx : A i x o = 0
        · simp [weigh, hx]
        · simp [weigh, w, (h.isShift i).excited_eq_of_vacuum hx, he]
      rw [hz, blockNorm_zero, ite_eq_right he, mul_zero]
  have h0 : clusterStep ε (.trivial o) A 0 =
      fun x ↦ -(∑ i, (fun y ↦ A i y o)) x / (energy ε x : ℂ) := by
    funext x
    rw [clusterStep_zero, Finset.sum_apply]
  rw [h0]
  have h1 := h.isWeakCoupling.excSiteNorm_div_le_sum
    (isExcitationNorm_lpSeminorm 1 (.trivial o)) (fun i x ↦ A i x o) e
  refine h1.trans ?_
  rw [inv_mul_le_iff₀ h.gap_pos]
  refine (Finset.sum_le_sum fun i _ ↦ hcost i).trans (le_trans ?_ hκ)
  rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_terms_le e) h.nonneg

/-- Only one shift is needed to generate a configuration in the support
of the first iterate. -/
theorem support_first (h : IsShiftFamily o ε S A q Δ c k d m) {x : Config X}
    (hx : clusterStep ε (.trivial o) A 0 x ≠ 0) : ∃ j, excited o x = S j := by
  by_contra hn
  have hz : ∀ i, A i x o = 0 := fun i ↦ by_contra fun hi ↦
    hn ⟨i, (h.isShift i).excited_eq_of_vacuum hi⟩
  exact hx (by simp [clusterStep_zero, hz])

end IsShiftFamily

omit [AddCommGroup Q] in
/-- If the configurations contributing at `e` each meet at most `b` terms
away from `e`, the resulting contribution is at most `b` times their total mass. -/
theorem sum_near_avoiding_le {F : Config X → ℂ} {e : E}
    (hcount : ∀ x, F x ≠ 0 → e ∈ excited o x →
      ((meeting S (excited o x)).filter fun i ↦ e ∉ S i).card ≤ b) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ e ∉ S i),
      blockNorm 1 o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o (S i) F)) ≤
      b * excitedSum o F e := by
  let G := weigh o (fun I ↦ if e ∈ I then 1 else 0) F
  have heq : ∀ i, weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o (S i) F) =
      near o (S i) G := by
    intro i
    simp only [G, near, weigh_weigh, mul_comm]
  simp only [heq]
  simp only [near]
  rw [sum_blockNorm_weigh 1 o _ fun i I ↦ by split_ifs <;> norm_num,
    blockNorm_one_eq, excitedSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x e = o e
  · simp [G, weigh, mem_excited, hx]
  by_cases hF : F x = 0
  · simp [G, weigh, hF]
  have he := (mem_excited o).mpr hx
  have heq' : (Finset.univ.filter fun i ↦ e ∉ S i).filter
      (fun i ↦ ∃ j ∈ S i, j ∈ excited o x) =
      (meeting S (excited o x)).filter fun i ↦ e ∉ S i := by
    ext i
    simp [mem_meeting, and_comm]
  simp only [weigh, G, ite_eq_left he, Complex.ofReal_one, one_mul, Finset.sum_boole, heq',
    norm_mul, Complex.norm_real, Real.norm_natCast, ite_eq_right hx]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount x hF he) (norm_nonneg _)

namespace IsShiftFamily

private theorem neutral_step (h : IsShiftFamily o ε S A q Δ c k d m)
    {T : Config X → ℂ} (hT : T ∈ neutralFunctions q) :
    clusterStep ε (.trivial o) A T ∈ neutralFunctions q :=
  clusterStep_eq_zero_of_charge h.charge_join h.charge_eq hT

/-- At a site `e` the first iterate is charged only for the terms that
meet a single shift without containing `e`. -/
theorem sum_near_avoiding_le_of_sub (h : IsShiftFamily o ε S A q Δ c k d m)
    (hκ : d * c ≤ Δ * (m * κ))
    (hb : ∀ j, ∀ e ∈ S j, ((meeting S (S j)).filter fun i ↦ e ∉ S i).card ≤ b)
    {T : Config X → ℂ} (e : E)
    (hT : siteNorm o 1 (T - clusterStep ε (.trivial o) A 0) e ≤ R) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ e ∉ S i),
      blockNorm 1 o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o (S i) T)) ≤
      b * κ + d * R := by
  let C := clusterStep ε (.trivial o) A 0
  let w := fun I : Finset E ↦ if e ∈ I then (1 : ℝ) else 0
  let F := fun (i : ι) (V : Config X → ℂ) ↦ blockNorm 1 o (weigh o w (near o (S i) V))
  let J := Finset.univ.filter (fun i ↦ e ∉ S i)
  have hc : excitedSum o C e ≤ κ :=
    h.excitedSum_le (h.neutral_step (neutralFunctions q).zero_mem) e (h.siteNorm_first_le hκ e)
  have hfirst : ∑ i ∈ J, F i C ≤ b * κ := by
    refine le_trans (sum_near_avoiding_le (F := C) (S := S) (e := e) (b := b) ?_)
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    intro x hx hex
    obtain ⟨j, hj⟩ := h.support_first hx
    rw [hj] at hex ⊢
    exact hb j e hex
  have hrest : ∑ i ∈ J, F i (T - C) ≤ d * R := by
    calc _ ≤ ∑ i, F i (T - C) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun i _ _ ↦ blockNorm_nonneg 1 o _)
      _ ≤ _ := (h.isWeakCoupling.sum_blockNorm_weigh_near_le (p := 1) (T - C) e).trans
          (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _))
  refine le_trans ?_ (add_le_add hfirst hrest)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsum : T = C + (T - C) := (add_sub_cancel _ _).symm
  calc F i T = F i (C + (T - C)) := congrArg (F i) hsum
    _ ≤ _ := by
      simp only [F, near, weigh_add]
      exact blockNorm_add_le 1 o _ _

private theorem excitedSum_le_of_sub (h : IsShiftFamily o ε S A q Δ c k d m)
    (hκ : d * c ≤ Δ * (m * κ)) (hτ : m * κ + R ≤ m * τ)
    {T : Config X → ℂ} (hTq : T ∈ neutralFunctions q)
    (hT : ∀ e, siteNorm o 1 (T - clusterStep ε (.trivial o) A 0) e ≤ R) (e : E) :
    excitedSum o T e ≤ τ := by
  let C := clusterStep ε (.trivial o) A 0
  refine h.excitedSum_le hTq e (le_trans ?_ hτ)
  calc siteNorm o 1 T e = siteNorm o 1 (C + (T - C)) e := by rw [add_sub_cancel]
    _ ≤ siteNorm o 1 C e + siteNorm o 1 (T - C) e := by
        simp only [siteNorm, weigh_add]
        exact blockNorm_add_le 1 o _ _
    _ ≤ _ := add_le_add (h.siteNorm_first_le hκ e) (hT e)

/-- **The residual in one step.** The two summands in (2) of
`docs/conjectures/compact_qed_gap.md`, §1, correspond to the terms containing
`e` and those avoiding `e`. -/
theorem siteNorm_step_sub_first_le (h : IsShiftFamily o ε S A q Δ c k d m)
    (hκ : d * c ≤ Δ * (m * κ))
    (hb : ∀ j, ∀ e ∈ S j, ((meeting S (S j)).filter fun i ↦ e ∉ S i).card ≤ b)
    (hτ0 : 0 ≤ τ) (hτ : m * κ + R ≤ m * τ)
    {T : Config X → ℂ} (hTq : T ∈ neutralFunctions q)
    (hT : ∀ e, siteNorm o 1 (T - clusterStep ε (.trivial o) A 0) e ≤ R) (e : E) :
    Δ * siteNorm o 1 (clusterStep ε (.trivial o) A T - clusterStep ε (.trivial o) A 0) e ≤
      d * c * ((1 + τ * (1 + τ)) ^ k - 1) +
        c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) * (b * κ + d * R) := by
  have hc := h.nonneg
  have hex := h.excitedSum_le_of_sub hκ hτ hTq hT
  let w := fun I : Finset E ↦ if e ∈ I then (1 : ℝ) else 0
  let D := fun i ↦ WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (A i)) (ket o)) -
    fun x ↦ A i x o
  have hD : clusterStep ε (.trivial o) A T - clusterStep ε (.trivial o) A 0 =
      fun x ↦ -(∑ i, D i) x / (energy ε x : ℂ) := by
    funext x
    rw [Pi.sub_apply, clusterStep_zero, clusterStep, ofMatrix_sum, conjExp_sum]
    simp only [D, Finset.sum_apply, sum_apply, WithLp.ofLp_sum, Pi.sub_apply]
    rw [← sub_div, Finset.sum_sub_distrib]
    ring
  set u := 1 + τ * (1 + τ)
  set M := (1 + 2 * τ) * u ^ (k - 1)
  have hu : 1 ≤ u := by unfold u; nlinarith
  have hu' : 0 ≤ u ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ hu)
  have hM : 0 ≤ M := by positivity
  have h1 : Δ * siteNorm o 1 (clusterStep ε (.trivial o) A T - clusterStep ε (.trivial o) A 0) e ≤
      ∑ i, blockNorm 1 o (weigh o w (D i)) := by
    rw [hD, ← le_inv_mul_iff₀ h.gap_pos]
    exact h.isWeakCoupling.excSiteNorm_div_le_sum
      (isExcitationNorm_lpSeminorm 1 (.trivial o)) D e
  have h2 : ∀ i, blockNorm 1 o (weigh o w (D i)) ≤
      c * (u ^ k - 1) * (if e ∈ S i then 1 else 0) +
        c * M * (if e ∉ S i then blockNorm 1 o (weigh o w (near o (S i) T)) else 0) := by
    intro i
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one, ite_eq_right (not_not.mpr he), mul_zero, add_zero]
      refine (site_part_le e _).trans (((h.isShift i).sum_norm_conjExp_sub_vacuum_le
        hc hτ0 (fun e _ ↦ hex e)).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (pow_le_pow_right₀ hu (h.card_support_le i)) le_rfl) hc
    · rw [ite_eq_right he, mul_zero, zero_add, ite_eq_left he]
      unfold D w
      rw [off_site_eq (h.isShift i) he]
      exact (h.isShift i).blockNorm_excited_le hc hτ0 (fun e _ ↦ hex e)
        (h.card_support_le i) he
  refine h1.trans ((Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole,
    ← Finset.sum_filter, mul_comm (c * (u ^ k - 1)), ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_terms_le e) hc) hu')
    (mul_le_mul_of_nonneg_left (h.sum_near_avoiding_le_of_sub hκ hb e (hT e)) (by positivity))

/-- **A small solution from the first iterate.** The scalar hypothesis `hball` is
(2) of `docs/conjectures/compact_qed_gap.md`, §1, with the number of oriented
terms at a site and the number meeting a single shift left as parameters. -/
theorem exists_solution_of_first (h : IsShiftFamily o ε S A q Δ c k d m)
    (hκ : d * c ≤ Δ * (m * κ))
    (hb : ∀ j, ∀ e ∈ S j, ((meeting S (S j)).filter fun i ↦ e ∉ S i).card ≤ b)
    (hR : 0 ≤ R) (hτ0 : 0 ≤ τ) (hτ : m * κ + R ≤ m * τ)
    (hball : d * c * ((1 + τ * (1 + τ)) ^ k - 1) +
      c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) * (b * κ + d * R) ≤ Δ * R) :
    ∃ T ∈ neutralFunctions q, T o = 0 ∧ (∀ e, excitedSum o T e ≤ τ) ∧
      ∀ x ≠ o, (energy ε x : ℂ) * T x =
        -(conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) x) := by
  have hw := h.isWeakCoupling
  obtain ⟨T, hTq, hT0, hT, heq⟩ := hw.exists_cluster_solution_of_weight_sub (p := 1)
    (σ := .trivial o) (A := A) (neutralFunctions q) (fun _ ↦ h.neutral_step)
    (h.neutral_step (neutralFunctions q).zero_mem) (by simp [clusterStep, hw.energy_eq_zero])
    (w := fun e I ↦ if e ∈ I then (I.card : ℝ) else 0)
    one_pos (fun e I ↦ by split_ifs <;> positivity)
    (fun e I he ↦ by rw [ite_eq_left he]; exact_mod_cast Finset.card_pos.mpr ⟨e, he⟩)
    hR (fun T hTq hT e ↦ le_of_mul_le_mul_left
      ((h.siteNorm_step_sub_first_le hκ hb hτ0 hτ hTq hT e).trans hball) h.gap_pos)
  exact ⟨T, hTq, hT0, h.excitedSum_le_of_sub hκ hτ hTq hT, heq⟩

end IsShiftFamily

end LGT.ProductVacuum

end
