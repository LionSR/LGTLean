/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTorusOrder

/-!
# The energy of a closed seam where the finite criterion fails

The quantum Ising model on `(ℤ/L)²`, `L` even, with antiperiodic boundary conditions in one or both
directions. If the finite criterion fails at `(a, β)`, then for `a₂ > ρ a`, `ρ > 1`, there is
`σ > 0` such that at `(a₂, β/ρ)` for all large even `L` the lowest energy with antiperiodic boundary
conditions is at least `σ L` above that of the periodic model
(`LGT.Ising.exists_flux_tension`).

*Proof.* At `ρ a` all spins at one time are correlated, uniformly in the torus
(`LGT.Ising.exists_torus_order`), so also at all larger couplings. On every closed line around the
torus that crosses the seam the reversed sign costs at least `2 c²` for the derivative of the energy
in `a` (`LGT.Ising.two_mul_sq_le_sum_circuit`), and there are `L` such lines at each time. The
integral over the coupling from `ρ a` to `a₂` gives the bound (`LGT.Ising.signed_mul_exp_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2 TraceSpectrum

variable {l N : ℕ} [NeZero l] [NeZero N]

/-- The point `i` of a closed line in the direction `ν`. -/
def linePoint (ν : Fin 2) (r : ZMod l) (z : ZMod N) (i : ℕ) : Box (sides l N) :=
  columnEquiv l N (Function.update (fun _ ↦ r) ν (i : ZMod l), z)

theorem linePoint_succ (ν : Fin 2) (r : ZMod l) (z : ZMod N) (i : ℕ) :
    linePoint ν r z (i + 1) = linePoint (l := l) (N := N) ν r z i + Pi.single (some ν) 1 := by
  rw [linePoint, linePoint, columnEquiv_add_space]
  congr 2
  funext μ
  by_cases h : μ = ν
  · subst h
    rw [Function.update_self, Pi.add_apply, Function.update_self, Pi.single_eq_same]
    push_cast
    rfl
  · rw [Function.update_of_ne h, Pi.add_apply, Function.update_of_ne h, Pi.single_eq_of_ne h,
      add_zero]

/-- The energy that the reversed signs cost at a link. -/
def seamCost (t : Box (sides l N) × Option (Fin 2) → ℝ)
    (J : Box (sides l N) × Option (Fin 2) → ℤˣ) (e : Box (sides l N) × Option (Fin 2)) : ℝ :=
  coupledMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t (spin (symmDiff {bsrc _ e} {bdst _ e})) -
    sgnR (J e) * signedMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t J
      (spin (symmDiff {bsrc _ e} {bdst _ e}))

variable {t : Box (sides l N) × Option (Fin 2) → ℝ} {J : Box (sides l N) × Option (Fin 2) → ℤˣ}

theorem seamCost_eq (e : Box (sides l N) × Option (Fin 2)) : seamCost t J e =
    coupledMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t (pairSpin (bsrc _ e) (bdst _ e)) -
      sgnR (J e) * signedMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t J
        (pairSpin (bsrc _ e) (bdst _ e)) := by
  have h1 : pairSpin (bsrc _ e) (bdst _ e) = spin (symmDiff {bsrc _ e} {bdst _ e}) :=
    funext fun σ ↦ pairSpin_eq _ _ σ
  rw [h1, seamCost]

theorem seamCost_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (e : Box (sides l N) × Option (Fin 2)) : 0 ≤ seamCost t J e := by
  rw [seamCost_eq]
  exact (abs_nonneg _).trans (abs_sub_le_pairMean_sub (S := fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
    J ht ht1 (J e) (bsrc _ e) (bdst _ e) (bsrc _ e))

/-- The product of the signs along a closed line that crosses the seam. -/
theorem prod_line_sign {s : Fin 2 → ℤˣ} {ν : Fin 2} (hs : s ν = -1) (r : ZMod l) (z : ZMod N) :
    ∏ i ∈ range l, spaceSign N (torusSign s) (linePoint (l := l) ν r z i, some ν) = -1 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have h1 : ∀ i ∈ range l, spaceSign N (torusSign s) (linePoint (l := l) ν r z i, some ν) =
      if i = l - 1 then -1 else 1 := fun i hi ↦ by
    have hi' := mem_range.1 hi
    change (if s ν = -1 ∧ Function.update (fun _ ↦ r) ν (i : ZMod l) ν + 1 = 0 then (-1 : ℤˣ)
      else 1) = _
    rw [Function.update_self]
    have h2 : (i : ZMod l) + 1 = 0 ↔ i = l - 1 := by
      have h3 : (i : ZMod l) + 1 = ((i + 1 : ℕ) : ZMod l) := by push_cast; rfl
      rw [h3, ZMod.natCast_eq_zero_iff]
      constructor
      · intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      · rintro rfl
        rw [Nat.sub_add_cancel hl]
    simp only [hs, true_and, h2]
  rw [prod_congr rfl h1, prod_ite_eq' (range l), ite_eq_left (mem_range.2 (by omega))]

/-- **All closed lines at all times.** -/
theorem mul_sq_le_sum_seamCost (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) {s : Fin 2 → ℤˣ}
    {ν : Fin 2} (hs : s ν = -1) {c : ℝ} (hc : 0 < c)
    (horder : ∀ u v : Box (sides l N), u none = v none →
      c ≤ coupledMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t (pairSpin u v)) :
    N * l * (2 * c ^ 2) ≤ ∑ e ∈ spaceLinks l N, seamCost t (spaceSign N (torusSign s)) e := by
  classical
  set J := spaceSign N (torusSign (l := l) s) with hJ
  have hline : ∀ (r : ZMod l) (z : ZMod N), 2 * c ^ 2 ≤
      ∑ i ∈ range l, seamCost t J (linePoint ν r z i, some ν) := fun r z ↦ by
    have h1 := two_mul_sq_le_sum_circuit (S := fun e ↦ symmDiff {bsrc (sides l N) e} {bdst _ e})
      J ht ht1 (n := l) (k := fun i ↦ linePoint ν r z i)
      (by simp only [linePoint, ZMod.natCast_self, Nat.cast_zero])
      (j := fun i ↦ J (linePoint ν r z i, some ν)) (prod_line_sign hs r z) hc
      fun i _ ↦ horder _ _ rfl
    refine h1.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [seamCost_eq, linePoint_succ]
    rfl
  have h1 : (N * l * (2 * c ^ 2) : ℝ) ≤ ∑ q : ZMod l × ZMod N, ∑ i ∈ range l,
      seamCost t J (linePoint ν q.1 q.2 i, some ν) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun q _ ↦ hline q.1 q.2)
    rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  refine h1.trans ?_
  rw [← sum_product']
  have hinj : Set.InjOn (fun q : (ZMod l × ZMod N) × ℕ ↦
      ((linePoint ν q.1.1 q.1.2 q.2, some ν) : Box (sides l N) × Option (Fin 2)))
        ((univ ×ˢ range l : Finset ((ZMod l × ZMod N) × ℕ)) : Set _) := by
    rintro ⟨⟨r, z⟩, i⟩ hq ⟨⟨r', z'⟩, i'⟩ hq' h
    have hi := mem_range.1 (mem_product.1 (mem_coe.1 hq)).2
    have hi' := mem_range.1 (mem_product.1 (mem_coe.1 hq')).2
    have h2 := (columnEquiv l N).injective (Prod.mk.inj h).1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h5 := congrFun h3 ν
    have h6 := congrFun h3 (ν + 1)
    have hne : ν + 1 ≠ ν := (by decide : ∀ ν : Fin 2, ν + 1 ≠ ν) ν
    rw [Function.update_self, Function.update_self] at h5
    rw [Function.update_of_ne hne, Function.update_of_ne hne] at h6
    have h7 := Block.natCast_inj hi hi' h5
    exact Prod.ext (Prod.ext h6 h4) h7
  rw [← sum_image (f := fun e ↦ seamCost t J e) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ seamCost_nonneg ht ht1 e
  obtain ⟨q, -, rfl⟩ := mem_image.1 he
  exact mem_filter.2 ⟨mem_univ _, Option.some_ne_none _⟩

/-- **Reversed signs on a closed seam**, for the classical model. -/
theorem signedCircleSum_mul_exp_le {w K₁ K₂ : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hK₁ : 0 ≤ K₁)
    (hK : K₁ ≤ K₂) {s : Fin 2 → ℤˣ} {ν : Fin 2} (hs : s ν = -1) {c : ℝ} (hc : 0 < c)
    (horder : ∀ u v : Box (sides l N), u none = v none → c ≤ timePair l N w K₁ u v) :
    signedCircleSum l N (torusSign s) w K₂ * Real.exp ((K₂ - K₁) * (N * l * (2 * c ^ 2))) ≤
      circleSum l N w K₂ := by
  have h1 := signed_mul_exp_le (S := fun e ↦ symmDiff {bsrc (sides l N) e} {bdst _ e})
    (A := spaceLinks l N) (w := fun _ ↦ w) (fun _ ↦ hw) (fun _ ↦ hw1)
    (spaceSign N (torusSign s)) hK₁ hK (Γ := N * l * (2 * c ^ 2)) fun K hK' ↦ by
      have hK0 : 0 ≤ K := hK₁.trans hK'.1
      rw [← dirCoupling_spaceTime]
      refine mul_sq_le_sum_seamCost (fun e ↦ (spaceTime_mem hw hw1 hK0 e.2).1)
        (fun e ↦ (spaceTime_mem hw hw1 hK0 e.2).2) hs hc fun u v huv ↦ ?_
      refine (horder u v huv).trans ?_
      have h2 : pairSpin u v = fun σ ↦ spin {u} σ * spin {v} σ :=
        funext fun σ ↦ by simp [spin, pairSpin]
      rw [h2]
      refine mean_mono (fun e ↦ (spaceTime_mem hw hw1 hK₁ e.2).1) (fun e ↦ ?_)
        (fun e ↦ (spaceTime_mem hw hw1 hK0 e.2).2) ((isPositive_spin _).mul (isPositive_spin _))
      obtain ⟨v, i⟩ := e
      rcases i with - | i
      · exact le_refl w
      · exact tanh_mono hK'.1
  rw [← dirCoupling_spaceTime] at h1
  exact h1

/-! ### The energy of the seam -/

/-- **A closed seam costs energy** if all pairs of spins at equal times are correlated at a smaller
coupling `a₁`. The eigenvalues are those of `-H`. -/
theorem sectorEigenvalue_le_of_order (l : ℕ) [NeZero l] {a₁ a₂ b c : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : a₁ < a₂) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ᶠ T : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) [NeZero N], N = T * (m + 1) →
      ∀ u v : Box (sides l N), u none = v none →
        c ≤ timePair l N (stepTime b m) (a₁ / (m + 1)) u v) {Λ : ℝ}
    (hΛ : IsGreatest (Set.range (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a₂
      b).eigenvalues) Λ) {s : Fin 2 → ℤˣ} {ν : Fin 2} (hs : s ν = -1) (i) :
    sectorEigenvalue (L := l) a₂ b s i ≤ Λ - (a₂ - a₁) * (2 * c ^ 2) * l := by
  set σ := (a₂ - a₁) * (2 * c ^ 2) with hσ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h
  -- the traces
  have htr : ∀ T : ℕ, T₀ + 1 ≤ T → twistedTrace (l := l) (torusSign s) a₂ b T *
      Real.exp (σ * l * T) ≤ twistedTrace (l := l) (fun _ ↦ 1) a₂ b T := fun T hT ↦ by
    have : NeZero T := ⟨by omega⟩
    refine le_of_tendsto_of_tendsto ((tendsto_stepTrace (l := l) (torusSign s) a₂ b T).mul_const _)
      (tendsto_stepTrace (l := l) (fun _ ↦ 1) a₂ b T) ?_
    filter_upwards [hT₀ T (by omega)] with m hm
    have hm0 : (0 : ℝ) < m + 1 := by positivity
    have h1 := signedCircleSum_mul_exp_le (l := l) (N := T * (m + 1)) (stepTime_pos b m).le
      (stepTime_lt_one hb m) (div_nonneg ha₁ hm0.le)
      (div_le_div_of_nonneg_right ha₂.le hm0.le) hs hc (hm (T * (m + 1)) rfl)
    have h2 : (a₂ / ((m : ℝ) + 1) - a₁ / (m + 1)) * ((T * (m + 1) : ℕ) * l * (2 * c ^ 2)) =
        σ * l * T := by
      rw [hσ]
      push_cast
      field_simp
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1
      (pow_nonneg (stepFactor_pos (l := l) (a₂ / ((m : ℝ) + 1))).le (T * (m + 1)))
    rw [stepTrace, stepTrace, signedCircleSum_one, mul_assoc]
    exact h3
  obtain ⟨j, hj⟩ := exists_ge_of_trace_ge
    (μ := (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a₂ b).eigenvalues)
    (Λ := sectorEigenvalue (L := l) a₂ b s i + σ * l) (Δ := 0) (T₀ + 1) fun T hT ↦ by
      rw [zero_mul, neg_zero, Real.exp_zero, one_mul, ← twistedTrace_eq_sum]
      refine le_trans ?_ (htr T hT)
      rw [twistedTrace_eq_sum, mul_add, Real.exp_add]
      have h1 : (T : ℝ) * (σ * l) = σ * l * T := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i ↦ Real.exp (T *
        (isHermitian_twistedMatrix (l := l) (torusSign s) a₂ b).eigenvalues i))
          (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i)) (Real.exp_pos _).le
  have h1 := hΛ.2 ⟨j, rfl⟩
  linarith

/-- **A closed seam has an energy proportional to its length** where the finite criterion fails at
a smaller coupling. The eigenvalues are those of `-H`. -/
theorem exists_flux_tension {a β ρ a₂ : ℝ} (ha : 0 < a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hρ : 1 < ρ) (ha₂ : ρ * a < a₂) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) [NeZero l], Even l → L₀ ≤ l → ∀ Λ : ℝ,
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a₂
        (-(2 * (β / ρ)))).eigenvalues) Λ → ∀ (s : Fin 2 → ℤˣ) (ν : Fin 2), s ν = -1 → ∀ i,
          sectorEigenvalue (L := l) a₂ (-(2 * (β / ρ))) s i ≤ Λ - σ * l := by
  obtain ⟨c, hc, L₀, hL₀⟩ := exists_torus_order ha hβ hno hρ
  have hρ0 : 0 < ρ := by linarith
  set b := -(2 * (β / ρ)) with hbdef
  have hb : 0 < b := by
    have := div_neg_of_neg_of_pos hβ hρ0
    rw [hbdef]
    linarith
  have ha₁ : 0 < ρ * a := by positivity
  have ha₂0 : 0 < a₂ := ha₁.trans ha₂
  refine ⟨(a₂ - ρ * a) * (2 * c ^ 2), mul_pos (sub_pos.2 ha₂) (by positivity), L₀,
    fun l _ hl hlL Λ hΛ s ν hs i ↦ ?_⟩
  exact sectorEigenvalue_le_of_order l ha₁.le ha₂ hb hc (hL₀ l hl hlL) hΛ hs i

/-- **The energy of the seam above the critical value** `l₀` of the `ℤ₂` gauge theory. -/
theorem flux_tension_of_lt {l₀ : ℝ} (hl₀ : 0 < l₀) (h : ∀ {a β : ℝ}, 0 < a → β < 0 →
    l₀ * |β| < a → HasLinearEnergyLimit a β) {a β : ℝ} (hβ : β < 0)
    (hlt : l₀ * |β| < a) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) [NeZero l], Even l → L₀ ≤ l → ∀ Λ : ℝ,
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a
        (-(2 * β))).eigenvalues) Λ → ∀ (s : Fin 2 → ℤˣ) (ν : Fin 2), s ν = -1 → ∀ i,
          sectorEigenvalue (L := l) a (-(2 * β)) s i ≤ Λ - σ * l := by
  have hβ0 : 0 < |β| := abs_pos.2 hβ.ne
  -- `ρ² l₀ |β| < a`
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ * ρ * ρ * (l₀ * |β|) < a := by
    have hc : Continuous fun ρ : ℝ ↦ ρ * ρ * ρ * (l₀ * |β|) := by fun_prop
    have h1 : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Ioi 1), ρ * ρ * ρ * (l₀ * |β|) < a :=
      (hc.tendsto 1).eventually_lt_const (by linarith) |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h2⟩
  have hρ0 : 0 < ρ := by linarith
  set a₀ := ρ * ρ * (l₀ * |β|) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hβρ : ρ * β < 0 := mul_neg_of_pos_of_neg hρ0 hβ
  have hno : ¬ HasFiniteCriterion a₀ (ρ * β) := fun h1 ↦
    (h1.hasBoundedEnergy ha₀0.le hβρ).not_hasLinearEnergyLimit (h ha₀0 hβρ (by
      rw [abs_mul, abs_of_pos hρ0, ha₀]
      have h2 : 0 < ρ * (l₀ * |β|) := by positivity
      nlinarith))
  have h1 := exists_flux_tension (a₂ := a) ha₀0 hβρ hno hρ1 (by rw [ha₀]; linarith)
  rwa [mul_div_cancel_left₀ β hρ0.ne'] at h1

end LGT.Ising

end
