/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Splitting

/-!
# Locality and decay of correlations in a dressed product vacuum

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` be a weak perturbation of a product vacuum for `|c_i| ≤ 1`, and
let the couplings satisfy `|c_i| ≤ ρ < 1`. Then, uniformly in the number of sites,

* an expectation value depends on the terms at distance `n` or more from its support by at most a
  constant times `ρ^n` (`norm_expectation_sub_le`);
* the correlation of two operators at distance `n` or more is at most a constant times `ρ^n`
  (`norm_expectation_mul_sub_le`).

The distance is given by a function `lev` on the sites that varies by at most one on the support of
every term. The terms that connect `{lev ≤ j}` with its complement form the shell `j`, and every
term belongs to at most one shell.

*Proof.* Multiply the couplings of the shell `j` by a complex number `z_j`, `|z_j| < 1/ρ`, for `j <
n`. The expectation values are analytic in every `z_j` and bounded uniformly in the volume. When
some `z_j` vanishes, the region `{lev ≤ j}` does not interact with its complement, and both the
change of an expectation value by the terms outside `{lev ≤ j}` and the correlation vanish. The
Schwarz lemma in every variable `z_j` gives a factor `ρ |z_j|` for every shell, and the claim is the
case `z = 1`.

No expansion over connected sets of terms is used. This file mentions no gauge theory; it belongs in
QICLean.

## Main definitions

* `LGT.ProductVacuum.IsLevel` — a function of the sites that varies by at most one on every support.
* `LGT.ProductVacuum.shellCouplings` — the couplings with the shells multiplied by `z`.

## Main results

* `LGT.ProductVacuum.norm_le_mul_prod_of_shells` — the Schwarz lemma in several variables.
* `LGT.ProductVacuum.IsWeakPerturbationIn.norm_expectation_sub_le` — locality.
* `LGT.ProductVacuum.IsWeakPerturbationIn.norm_expectation_mul_sub_le` — decay of correlations.
-/

open ManyBody Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

/-- **The Schwarz lemma in several variables**: a function of `z` in a polydisc of radius `r` that
is analytic in every variable, bounded by `M`, and zero as soon as one variable is zero, is at most
`M ∏_j |z_j| / r`. -/
theorem norm_le_mul_prod_of_shells {κ : Type*} [Fintype κ] [DecidableEq κ] {G : (κ → ℂ) → ℂ}
    {r M : ℝ} (hr : 0 < r) (hb : ∀ z, (∀ j, ‖z j‖ < r) → ‖G z‖ ≤ M)
    (hd : ∀ z j, (∀ j, ‖z j‖ < r) →
      DifferentiableOn ℂ (fun w ↦ G (Function.update z j w)) (ball 0 r))
    (h0 : ∀ z j, (∀ j, ‖z j‖ < r) → z j = 0 → G z = 0) {z : κ → ℂ} (hz : ∀ j, ‖z j‖ < r) :
    ‖G z‖ ≤ M * ∏ j, (‖z j‖ / r) := by
  have key : ∀ (s : Finset κ) (z : κ → ℂ), (∀ j, ‖z j‖ < r) →
      ‖G z‖ ≤ M * ∏ j ∈ s, (‖z j‖ / r) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun z hz ↦ by simpa using hb z hz
    | insert a s ha ih =>
      intro z hz
      have hup : ∀ w ∈ ball (0 : ℂ) r, ∀ j, ‖Function.update z a w j‖ < r := fun w hw j ↦ by
        rcases eq_or_ne j a with rfl | hj
        · simpa using hw
        · simpa [hj] using hz j
      have hG0 : G (Function.update z a 0) = 0 :=
        h0 _ a (hup 0 (mem_ball_self hr)) (Function.update_self ..)
      have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M * ∏ j ∈ s, (‖z j‖ / r))
        (z := z a) (hd z a hz) (fun w hw ↦ ?_) (by simpa using hz a)
      · rw [Function.update_eq_self, hG0, dist_zero_right, dist_zero_right] at h1
        rw [Finset.prod_insert ha]
        exact h1.trans (le_of_eq (by ring))
      · rw [hG0, mem_closedBall_zero_iff]
        refine (ih _ (hup w hw)).trans (le_of_eq ?_)
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
  exact key Finset.univ z hz

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {lev : E → ℕ} {n : ℕ}

/-! ### Shells -/

/-- A function of the sites that varies by at most one on the support of every term, such as the
distance from a set of sites in the graph in which the sites of a term are adjacent. -/
abbrev IsLevel (S : ι → Finset E) (lev : E → ℕ) : Prop :=
  ∀ i, ∀ e ∈ S i, ∀ e' ∈ S i, lev e ≤ lev e' + 1

/-- The term `i` connects the sites of level at most `j` with the others. -/
abbrev InShell (S : ι → Finset E) (lev : E → ℕ) (j : ℕ) (i : ι) : Prop :=
  ∃ e ∈ S i, ∃ e' ∈ S i, lev e ≤ j ∧ j < lev e'

/-- The sites of level at most `j`. -/
abbrev levelRegion (lev : E → ℕ) (j : ℕ) : Finset E :=
  Finset.univ.filter fun e ↦ lev e ≤ j

omit [Fintype E] [DecidableEq E] [Fintype ι] in
/-- A term belongs to at most one shell. -/
theorem InShell.unique (hlev : IsLevel S lev) {i j j' : _} (h : InShell S lev j i)
    (h' : InShell S lev j' i) : j = j' := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h
  obtain ⟨a', ha', b', hb', h3, h4⟩ := h'
  have h5 := hlev i b hb a' ha'
  have h6 := hlev i b' hb' a ha
  omega

open Classical in
/-- The couplings with the terms of the shell `j < n` multiplied by `z_j`. -/
def shellCouplings (S : ι → Finset E) (lev : E → ℕ) (c : ι → ℂ) (z : Fin n → ℂ) (i : ι) : ℂ :=
  (∏ j : Fin n, if InShell S lev j i then z j else 1) * c i

omit [Fintype E] [DecidableEq E] [Fintype ι] in
theorem shellCouplings_one (c : ι → ℂ) : shellCouplings S lev c (fun _ : Fin n ↦ 1) = c := by
  funext i
  simp [shellCouplings]

omit [Fintype E] [DecidableEq E] in
/-- The multiplied couplings are of absolute value less than one, when `|c_i| ≤ ρ` and
`ρ |z_j| < 1`. -/
theorem norm_shellCouplings_lt (hlev : IsLevel S lev) {c : ι → ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hc : ‖c‖ ≤ ρ) {z : Fin n → ℂ} (hz : ∀ j, ‖z j‖ < ρ⁻¹) :
    ‖shellCouplings S lev c z‖ < 1 := by
  classical
  rw [pi_norm_lt_iff one_pos]
  intro i
  have hci : ‖c i‖ ≤ ρ := (norm_le_pi_norm c i).trans hc
  by_cases h : ∃ j : Fin n, InShell S lev j i
  · obtain ⟨j, hj⟩ := h
    have h1 : (∏ j' : Fin n, if InShell S lev j' i then z j' else 1) = z j := by
      rw [Finset.prod_eq_single j, ite_eq_left hj]
      · exact fun j' _ hne ↦ ite_eq_right fun h' ↦ hne (Fin.ext (h'.unique hlev hj))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [shellCouplings, h1, norm_mul]
    calc _ ≤ ‖z j‖ * ρ := by gcongr
      _ < ρ⁻¹ * ρ := by
          gcongr
          exact hz j
      _ = 1 := inv_mul_cancel₀ hρ0.ne'
  · have h1 : (∏ j' : Fin n, if InShell S lev j' i then z j' else 1) = 1 :=
      Finset.prod_eq_one fun j' _ ↦ ite_eq_right fun h' ↦ h ⟨j', h'⟩
    rw [shellCouplings, h1, one_mul]
    exact hci.trans_lt hρ

omit [Fintype E] [DecidableEq E] [Fintype ι] in
theorem differentiable_shellCouplings_update (c : ι → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ fun w ↦ shellCouplings S lev c (Function.update z j w) := by
  classical
  refine differentiable_pi.2 fun i ↦ ?_
  unfold shellCouplings
  refine Differentiable.mul_const ?_ _
  suffices h : ∀ s : Finset (Fin n), Differentiable ℂ fun w ↦
      ∏ j' ∈ s, if InShell S lev j' i then Function.update z j w j' else 1 from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j' s hj' ih =>
  simp only [Finset.prod_insert hj']
  refine Differentiable.fun_mul ?_ ih
  split_ifs
  · rcases eq_or_ne j' j with rfl | hj
    · simp only [Function.update_self]
      exact differentiable_id
    · simp only [Function.update_of_ne hj]
      exact differentiable_const _
  · exact differentiable_const _

omit [Fintype ι] in
/-- When the shell `j` is switched off, no term connects the levels up to `j` with the others. -/
theorem splitsAt_shellCouplings (c : ι → ℂ) {z : Fin n → ℂ} {j : Fin n} (hz : z j = 0) :
    SplitsAt S (shellCouplings S lev c z) (levelRegion lev j) := by
  classical
  intro i hi
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.1 h1
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.1 h2
  have hin : InShell S lev j i := ⟨a, ha, b, hb, by simpa using ha', by simpa using hb'⟩
  refine left_ne_zero_of_mul hi (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [ite_eq_left hin, hz]

namespace IsWeakPerturbationIn

/-- The expectation value as a function of the couplings, `⟨O⟩_c`. -/
def _root_.LGT.ProductVacuum.vacuumExpectation (o : Config X) (ε : ∀ e, X e → ℝ)
    (Φ : Interaction X S) (c : ι → ℂ) (O : Matrix (Config X) (Config X) ℂ) : ℂ :=
  expectation o ε (coupled Φ c) (dressing o ε Φ c) O

/-- The bound uniform in the volume. -/
theorem norm_vacuumExpectation_le (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ}
    (hc : ‖c‖ < 1) {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators X s) {w : ℝ} (hw : blockOpNorm p o (ofMatrix O) ≤ w) :
    ‖vacuumExpectation o ε Φ c O‖ ≤ 2 * (w * Real.exp (s.card / k)) :=
  (h.isClusterSolution_dressing hc).norm_expectation_le (h.withCouplings hc.le) hO hw

private theorem differentiableOn_shell (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hlev : IsLevel S lev) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ)
    (O : Matrix (Config X) (Config X) ℂ) {z : Fin n → ℂ} (j : Fin n) (hz : ∀ j, ‖z j‖ < ρ⁻¹) :
    DifferentiableOn ℂ (fun w ↦
      vacuumExpectation o ε Φ (shellCouplings S lev c (Function.update z j w)) O)
      (ball 0 ρ⁻¹) := by
  refine h.differentiableOn_expectation isOpen_ball
    (differentiable_shellCouplings_update c z j).differentiableOn (fun w hw ↦ ?_) O
  refine norm_shellCouplings_lt hlev hρ0 hρ hc fun j' ↦ ?_
  rcases eq_or_ne j' j with rfl | hj
  · simpa using hw
  · simpa [hj] using hz j'

private theorem prod_one_div (ρ : ℝ) : ∏ _j : Fin n, (‖(1 : ℂ)‖ / ρ⁻¹) = ρ ^ n := by
  simp

/-- **Locality of the expectation values.** Let `O` be supported on a set `s` of sites of level
zero, and let two sets of couplings of absolute value at most `ρ < 1` agree on the terms that act on
levels less than `n`. Then the expectation values of `O` differ by at most `4 w e^{|s|/k} ρ^n`, `w`
a bound of the norm of `O` for the block norm. The constant does not depend on the number of sites.
-/
theorem norm_expectation_sub_le (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hlev : IsLevel S lev)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c c' : ι → ℂ} (hc : ‖c‖ ≤ ρ) (hc' : ‖c'‖ ≤ ρ)
    (hcc : ∀ i, (∀ e ∈ S i, lev e < n) → c i = c' i) {O : Matrix (Config X) (Config X) ℂ}
    {s : Finset E} (hO : O ∈ supportedOperators X s) (hs : ∀ e ∈ s, lev e = 0) {w : ℝ}
    (hw : blockOpNorm p o (ofMatrix O) ≤ w) :
    ‖vacuumExpectation o ε Φ c O - vacuumExpectation o ε Φ c' O‖ ≤
      4 * (w * Real.exp (s.card / k)) * ρ ^ n := by
  classical
  have hr : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ
  have key := norm_le_mul_prod_of_shells (κ := Fin n) (r := ρ⁻¹)
    (M := 4 * (w * Real.exp (s.card / k)))
    (G := fun z ↦ vacuumExpectation o ε Φ (shellCouplings S lev c z) O -
      vacuumExpectation o ε Φ (shellCouplings S lev c' z) O) (inv_pos.2 hρ0) (fun z hz ↦ ?_)
    (fun z j hz ↦ (h.differentiableOn_shell hlev hρ0 hρ hc O j hz).sub
      (h.differentiableOn_shell hlev hρ0 hρ hc' O j hz)) (fun z j hz hj ↦ ?_)
    (z := fun _ ↦ 1) (fun j ↦ by simpa using hr)
  · simpa only [shellCouplings_one, prod_one_div] using key
  · refine (norm_sub_le _ _).trans ?_
    have h1 := h.norm_vacuumExpectation_le (norm_shellCouplings_lt hlev hρ0 hρ hc hz) hO hw
    have h2 := h.norm_vacuumExpectation_le (norm_shellCouplings_lt hlev hρ0 hρ hc' hz) hO hw
    linarith
  · refine sub_eq_zero.2 (h.expectation_eq_of_isSplit (A := levelRegion lev j)
      (norm_shellCouplings_lt hlev hρ0 hρ hc hz) (norm_shellCouplings_lt hlev hρ0 hρ hc' hz)
      (splitsAt_shellCouplings c hj) (splitsAt_shellCouplings c' hj) (fun i hi ↦ ?_)
      (supportedOperators_mono (fun e he ↦ by simp [hs e he]) hO))
    rw [shellCouplings, shellCouplings, hcc i fun e he ↦ ?_]
    exact (Finset.mem_filter.1 (hi he)).2.trans_lt j.isLt

/-- **Decay of correlations.** Let `O₁` be supported on a set `s₁` of sites of level zero and `O₂`
on a set `s₂` of sites of level at least `n`, and let the couplings be at most `ρ < 1` in absolute
value. Then `|⟨O₁ O₂⟩ - ⟨O₁⟩ ⟨O₂⟩| ≤ 6 w₁ w₂ e^{(|s₁| + |s₂|)/k} ρ^n`, with bounds `w₁`, `w₂` of the
norms for the block norm. The constant does not depend on the number of sites. -/
theorem norm_expectation_mul_sub_le (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hlev : IsLevel S lev) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ)
    {O₁ O₂ : Matrix (Config X) (Config X) ℂ} {s₁ s₂ : Finset E}
    (hO₁ : O₁ ∈ supportedOperators X s₁) (hO₂ : O₂ ∈ supportedOperators X s₂)
    (hs₁ : ∀ e ∈ s₁, lev e = 0) (hs₂ : ∀ e ∈ s₂, n ≤ lev e) {w₁ w₂ : ℝ}
    (hw₁ : blockOpNorm p o (ofMatrix O₁) ≤ w₁) (hw₂ : blockOpNorm p o (ofMatrix O₂) ≤ w₂) :
    ‖vacuumExpectation o ε Φ c (O₁ * O₂) -
        vacuumExpectation o ε Φ c O₁ * vacuumExpectation o ε Φ c O₂‖ ≤
      6 * (w₁ * w₂ * Real.exp ((s₁.card + s₂.card) / k)) * ρ ^ n := by
  classical
  have hr : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ
  have hw10 : 0 ≤ w₁ := (blockOpNorm_nonneg p o _).trans hw₁
  have hw20 : 0 ≤ w₂ := (blockOpNorm_nonneg p o _).trans hw₂
  have key := norm_le_mul_prod_of_shells (κ := Fin n) (r := ρ⁻¹)
    (M := 6 * (w₁ * w₂ * Real.exp ((s₁.card + s₂.card) / k)))
    (G := fun z ↦ vacuumExpectation o ε Φ (shellCouplings S lev c z) (O₁ * O₂) -
      vacuumExpectation o ε Φ (shellCouplings S lev c z) O₁ *
        vacuumExpectation o ε Φ (shellCouplings S lev c z) O₂) (inv_pos.2 hρ0) (fun z hz ↦ ?_)
    (fun z j hz ↦ (h.differentiableOn_shell hlev hρ0 hρ hc _ j hz).sub
      ((h.differentiableOn_shell hlev hρ0 hρ hc O₁ j hz).mul
        (h.differentiableOn_shell hlev hρ0 hρ hc O₂ j hz))) (fun z j hz hj ↦ ?_)
    (z := fun _ ↦ 1) (fun j ↦ by simpa using hr)
  · simpa only [shellCouplings_one, prod_one_div] using key
  · have hc1 := norm_shellCouplings_lt hlev hρ0 hρ hc hz
    have h1 := h.norm_vacuumExpectation_le hc1 hO₁ hw₁
    have h2 := h.norm_vacuumExpectation_le hc1 hO₂ hw₂
    have h12 : blockOpNorm p o (ofMatrix (O₁ * O₂)) ≤ w₁ * w₂ := by
      rw [ofMatrix_mul]
      exact (blockOpNorm_mul_le p o _ _).trans
        (mul_le_mul hw₁ hw₂ (blockOpNorm_nonneg p o _) hw10)
    have h3 := h.norm_vacuumExpectation_le hc1 (s := s₁ ∪ s₂)
      (mul_mem (supportedOperators_mono Finset.subset_union_left hO₁)
        (supportedOperators_mono Finset.subset_union_right hO₂)) h12
    have hcard : ((s₁ ∪ s₂).card : ℝ) / k ≤ (s₁.card + s₂.card) / k := by
      gcongr
      exact_mod_cast Finset.card_union_le s₁ s₂
    have h4 : w₁ * w₂ * Real.exp ((s₁ ∪ s₂).card / k) ≤
        w₁ * w₂ * Real.exp ((s₁.card + s₂.card) / k) := by gcongr
    have h5 : Real.exp ((s₁.card + s₂.card) / k) =
        Real.exp (s₁.card / k) * Real.exp (s₂.card / k) := by rw [add_div, Real.exp_add]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h6 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    rw [h5] at h4 ⊢
    nlinarith
  · refine sub_eq_zero.2 (h.expectation_mul_of_isSplit (A := levelRegion lev j)
      (norm_shellCouplings_lt hlev hρ0 hρ hc hz) (splitsAt_shellCouplings c hj)
      (supportedOperators_mono (fun e he ↦ by simp [hs₁ e he]) hO₁)
      (supportedOperators_mono (fun e he ↦ ?_) hO₂))
    simpa using j.isLt.trans_le (hs₂ e he)

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end
