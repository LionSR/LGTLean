/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.DiagonalConjugation
import LGTLean.Reduction.ProductVacuum.DressedOverlap
import LGTLean.Reduction.ProductVacuum.GroundVector
import LGTLean.Reduction.ProductVacuum.Locality

/-!
# A perimeter law in a weakly perturbed product vacuum

Let `H = Σ_e ε_e + Σ_i c_i V_i` be a weak perturbation of a product vacuum `|o⟩`, and let
`m(x) = ∏_e μ_e(x_e)` be a product of phases of the sites, equal to one on the vacuum states. Let
`B` be the set of the terms that do not commute with the diagonal matrix `m`. Then

`|⟨m⟩| ≥ exp(-(K/k) |B|)`

in the ground state (`LGT.ProductVacuum.exp_neg_card_le_norm_vacuumExpectation`), where `k` bounds
the number of sites of a term and `K` is a bound of the sums `Σ_e ρ^{dist(e, e')}`. For a symmetry
`∏_e μ_e` of all terms, restricted to a region, `B` consists of the terms that connect the region
with its complement. So the bound is exponential in the size of the boundary, not of the region. No
symmetry is assumed: every term that does not commute with `m` counts.

The hypotheses are that the column sums of the terms are at most `v` and that
`2 e (e^{2k} v) d (k + 1) ≤ Δ`, with at most `d` terms at a site, and that the couplings are at most
`ρ < 1`. The factor `e^{2k}` is the price for the decay of the dressing in the number of excited
sites. The column sums, that is, the `ℓ¹` norm, restrict the application to sites with finitely many
states and constants that depend on their number.

*Proof.* The ground vector is `e^{a†(T)} |o⟩`, and `m` maps it to `e^{a†(m T)} |o⟩`. The overlap of
the two is bounded below by `LGT.ProductVacuum.exp_neg_mul_le_norm_overlap` in terms of the sum of
`|T(x)| e^{2 |x|}` over the configurations with `m(x) ≠ 1`. Such an `x`, excited at `e`, has
`T(x) = 0` if the shells of terms around `e` are switched off before a term of `B` is reached, so
the Schwarz lemma gives the factor `ρ^n`, with `n` the distance of `e` from `B`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Metric
open scoped Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v ρ : ℝ} {k d : ℕ} {μ : ∀ e, X e → ℂ}

/-- The configurations excited at `e` have total weight at most `1/(2k)` in the dressing. -/
theorem IsWeakPerturbation.sum_norm_dressing_le (h : IsWeakPerturbation o ε Φ Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1) (e : E) : ∑ x with x e ≠ o e, ‖dressing o ε Φ c x‖ ≤ 1 / (2 * k) := by
  refine le_trans ?_ ((h.isWeakPerturbationIn.dressing_mem hc).2 e)
  rw [siteNorm, blockNorm_one_eq, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with hx
  · rw [weigh, ite_eq_left ((mem_excited o).2 hx), norm_mul, Complex.norm_real, Real.norm_natCast]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact_mod_cast one_le_card_excited o fun h ↦ hx (congrFun h e)
  · exact norm_nonneg _

open Classical in
/-- **The part of the dressing that does not commute with `m`** is small at the sites far from the
terms that do not commute with `m`. The function `lev` varies by at most one on every term and
vanishes at `e`, and every term that does not commute with `m` has a site of level at least `n`. -/
theorem IsWeakPerturbation.sum_norm_dressing_far_le (h : IsWeakPerturbation o ε Φ Δ v k d)
    (hμ : IsSiteFactor o μ) {lev : E → ℕ} (hlev : IsLevel S lev) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {c : ι → ℂ} (hc : ‖c‖ ≤ ρ) {e : E} (he : lev e = 0) {n : ℕ}
    (hB : ∀ i, (conjDiag hμ Φ).term i ≠ Φ.term i → ∃ e' ∈ S i, n ≤ lev e') :
    ∑ x with x e ≠ o e ∧ siteProd μ x ≠ 1, ‖dressing o ε Φ c x‖ ≤ 1 / (2 * k) * ρ ^ n := by
  have hw := h.isWeakPerturbationIn
  have hr : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ
  set t : Finset (Config X) := Finset.univ.filter fun x ↦ x e ≠ o e ∧ siteProd μ x ≠ 1
  -- the phases of the dressing
  let s : Config X → ℂ := fun x ↦
    star (dressing o ε Φ c x) * ((‖dressing o ε Φ c x‖⁻¹ : ℝ) : ℂ)
  have hs : ∀ x, ‖s x‖ ≤ 1 := fun x ↦ by
    simp only [s]
    rw [norm_mul, norm_star, Complex.norm_real, norm_inv, norm_norm]
    exact mul_inv_le_one
  have hs1 : ∀ x, s x * dressing o ε Φ c x = (‖dressing o ε Φ c x‖ : ℂ) := fun x ↦ by
    simp only [s]
    by_cases h0 : dressing o ε Φ c x = 0
    · simp [h0]
    · have h1 : (‖dressing o ε Φ c x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      rw [mul_right_comm, Complex.star_def, Complex.conj_mul']
      push_cast
      field_simp
  have key := norm_le_mul_prod_of_shells (κ := Fin n) (r := ρ⁻¹) (M := 1 / (2 * k))
    (G := fun z ↦ ∑ x ∈ t, s x * dressing o ε Φ (shellCouplings S lev c z) x) (inv_pos.2 hρ0)
    (fun z hz ↦ ?_) (fun z j hz ↦ ?_) (fun z j hz hj ↦ ?_) (z := fun _ ↦ 1)
    (fun j ↦ by simpa using hr)
  · have h1 : ∏ _j : Fin n, (‖(1 : ℂ)‖ / ρ⁻¹) = ρ ^ n := by simp
    simp only [shellCouplings_one, h1, hs1, ← Complex.ofReal_sum] at key
    rwa [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at key
  · refine le_trans (norm_sum_le_of_le _ fun x _ ↦ ?_)
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ norm_nonneg _).trans
        (h.sum_norm_dressing_le (norm_shellCouplings_lt hlev hρ0 hρ hc hz) e))
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hs x)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, (Finset.mem_filter.1 hx).2.1⟩
  · have h0 : ∀ w ∈ ball (0 : ℂ) ρ⁻¹, ‖shellCouplings S lev c (Function.update z j w)‖ < 1 :=
      fun w hw' ↦ norm_shellCouplings_lt hlev hρ0 hρ hc fun j' ↦ by
        rcases eq_or_ne j' j with rfl | hj
        · simpa using hw'
        · simpa [hj] using hz j'
    have h1 := hw.differentiableOn_dressing isOpen_ball
      (differentiable_shellCouplings_update c z j).differentiableOn h0
    exact DifferentiableOn.fun_sum fun x _ ↦
      ((differentiableOn_pi.1 h1 x).const_mul (s x))
  · -- the terms in the region of the levels up to `j` commute with `m`
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨-, hxe, hxμ⟩ := Finset.mem_filter.1 hx
    set c₁ := shellCouplings S lev c z
    have hc₁ : ‖c₁‖ < 1 := norm_shellCouplings_lt hlev hρ0 hρ hc hz
    have hsp : SplitsAt S c₁ (levelRegion lev j) := splitsAt_shellCouplings c hj
    by_contra h0
    have hx0 : dressing o ε Φ c₁ x ≠ 0 := right_ne_zero_of_mul h0
    have heA : e ∈ levelRegion lev j := Finset.mem_filter.2 ⟨Finset.mem_univ e, by omega⟩
    have hxA : excited o x ⊆ levelRegion lev j :=
      ((hw.isSplit_dressing hc₁ hsp).dressing x hx0).resolve_right fun h1 ↦
        Finset.mem_compl.1 (h1 ((mem_excited o).2 hxe)) heA
    let c₂ : ι → ℂ := fun i ↦ if S i ⊆ levelRegion lev j then c₁ i else 0
    have hc₂ : ‖c₂‖ < 1 := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg c₁)).2 fun i ↦ ?_) hc₁
      simp only [c₂]
      split_ifs
      · exact norm_le_pi_norm c₁ i
      · rw [norm_zero]
        exact norm_nonneg _
    have h2 := hw.dressing_eqOn hc₁ hc₂ hsp (fun i hi ↦ .inl (by_contra fun h3 ↦
      hi (ite_eq_right h3))) (fun i hi ↦ (ite_eq_left hi).symm) x hxA
    refine hx0 (h2.trans (dressing_eq_zero_of_commute hw hc₂ hμ (fun i hi ↦ ?_) hxμ))
    by_contra h3
    obtain ⟨e', he', h4⟩ := hB i h3
    have h5 : S i ⊆ levelRegion lev j := by_contra fun h6 ↦ hi (ite_eq_right h6)
    have h6 := (Finset.mem_filter.1 (h5 he')).2
    have := j.isLt
    omega

/-! ### The exponential weight -/

variable (o) in
/-- The function `e^t` of the excited states of a site. -/
def tiltFactor (t : ℝ) (e : E) (a : X e) : ℂ := if a = o e then 1 else (Real.exp t : ℂ)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem isSiteFactor_tiltFactor (t : ℝ) : IsSiteFactor o (tiltFactor o t) where
  vacuum e := ite_eq_left rfl
  ne_zero e a := by
    rw [tiltFactor]
    split_ifs
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem siteProd_tiltFactor (t : ℝ) (x : Config X) :
    siteProd (tiltFactor o t) x = (Real.exp (t * (excited o x).card) : ℂ) := by
  have h1 : ∀ e, tiltFactor o t e (x e) = if x e ≠ o e then (Real.exp t : ℂ) else 1 := fun e ↦ by
    rw [tiltFactor]
    split_ifs <;> simp_all
  rw [siteProd, Finset.prod_congr rfl fun e _ ↦ h1 e, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, ← Complex.ofReal_pow, ← Real.exp_natCast_mul, mul_comm, excited]

/-- The interaction conjugated by `e^{t |x|}` is weak, if the condition holds with `e^{t k} v` in
place of `v`. -/
theorem isWeakPerturbation_tilt {t : ℝ} (ht : 0 ≤ t)
    (hΦ : ∀ i y, ∑ x, ‖Φ.term i x y‖ ≤ v)
    (hw : IsWeakCoupling o ε S Δ (Real.exp (t * k) * v) k d) :
    IsWeakPerturbation o ε (conjDiag (isSiteFactor_tiltFactor (o := o) t) Φ) Δ
      (Real.exp (t * k) * v) k d where
  toIsWeakCoupling := hw
  column_sum_le i y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hΦ i y) (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h0 : Φ.term i x y = 0
    · rw [conjDiag_term, h0, mul_zero, norm_zero, mul_zero]
    rw [conjDiag_term, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [siteProd_tiltFactor, siteProd_tiltFactor, ← Complex.ofReal_div, ← Real.exp_sub,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ ht
    have h1 : excited o x ⊆ S i ∪ excited o y := fun e he ↦ by
      by_cases heS : e ∈ S i
      · exact Finset.mem_union_left _ heS
      · refine Finset.mem_union_right _ ?_
        have h2 : x e = y e := by_contra fun h3 ↦
          h0 ((mem_supportedOperators_iff.1 (Φ.mem i)).1 x y ⟨e, heS, h3⟩)
        rw [mem_excited, ← h2]
        exact (mem_excited o).1 he
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := hw.card_support_le i
    have h4 : (excited o x).card ≤ k + (excited o y).card := h2.trans (by omega)
    have h5 : ((excited o x).card : ℝ) ≤ k + (excited o y).card := by exact_mod_cast h4
    linarith

/-! ### The perimeter law -/

variable {lev : E → E → ℕ} {K : ℝ}

open Classical in
/-- **The perimeter law.** Let `H = Σ_e ε_e + Σ_i c_i V_i` be Hermitian, with terms of column sums
at most `v`, one-site energies with the gap `Δ`, and `2 e (e^{2k} v) d (k + 1) ≤ Δ`, where a term
has at most `k` sites and a site at most `d` terms, and let `|c_i| ≤ ρ < 1`. Let `m = ∏_e μ_e` be a
product of functions of the sites of modulus one, equal to one on the vacuum states. Let `lev e e'`
be a distance of the sites that varies in `e'` by at most one on every term, with
`Σ_e ρ^{lev e e'} ≤ K`. Then the expectation value of `m` in the ground state satisfies

`|⟨m⟩| ≥ exp(-(K/k) |B|)`, with `B` the set of the terms that do not commute with `m`. -/
theorem exp_neg_card_le_norm_vacuumExpectation (hΦ : ∀ i y, ∑ x, ‖Φ.term i x y‖ ≤ v)
    (hw : IsWeakCoupling o ε S Δ (Real.exp (2 * k) * v) k d) (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ}
    (hc : ‖c‖ ≤ ρ)
    (hH : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian).IsHermitian)
    (hμ : IsSiteFactor o μ) (hμ1 : ∀ e a, ‖μ e a‖ = 1) (hlev0 : ∀ e, lev e e = 0)
    (hlev : ∀ e, IsLevel S (lev e)) (hK : ∀ e', ∑ e, ρ ^ lev e e' ≤ K) :
    Real.exp (-(K / k * (Finset.univ.filter fun i ↦
        (conjDiag hμ Φ).term i ≠ Φ.term i).card)) ≤
      ‖vacuumExpectation o ε Φ c (Matrix.diagonal (siteProd μ))‖ := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hw.one_le
  have hc1 : ‖c‖ < 1 := hc.trans_lt hρ
  have h2 : (0 : ℝ) ≤ 2 := zero_le_two
  -- the conjugated interaction, and the interaction itself
  have htilt := isWeakPerturbation_tilt h2 hΦ hw
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_right hw.nonneg (Real.exp_pos _)
  have h0 : IsWeakPerturbation o ε Φ Δ (Real.exp (2 * k) * v) k d := ⟨hw, fun i y ↦
    (hΦ i y).trans (le_mul_of_one_le_left hv0 (Real.one_le_exp (by positivity)))⟩
  have hin := h0.isWeakPerturbationIn
  set T := dressing o ε Φ c with hT
  have hT0 : T o = 0 := (hin.dressing_mem hc1).1
  set B := Finset.univ.filter fun i ↦ (conjDiag hμ Φ).term i ≠ Φ.term i with hBdef
  have hTt : ∀ x, ‖dressing o ε (conjDiag (isSiteFactor_tiltFactor (o := o) 2) Φ) c x‖ =
      ‖T x‖ * Real.exp (2 * 1 * (excited o x).card) := fun x ↦ by
    rw [dressing_conjDiag _ Φ c (hin.summable_clusterIterate_sub hc1)]
    change ‖siteProd (tiltFactor o 2) x * T x‖ = _
    rw [siteProd_tiltFactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm, mul_one]
  have hnorm : ∀ x, ‖siteProd μ x‖ = 1 := fun x ↦ by
    rw [siteProd, norm_prod, Finset.prod_eq_one fun e _ ↦ hμ1 e (x e)]
  -- the configurations with `m x ≠ 1`
  have hsum : ∑ x with siteProd μ x * T x ≠ T x,
      ‖T x‖ * Real.exp (2 * 1 * (excited o x).card) ≤ 1 / (2 * k) * (K * B.card) := by
    have hBne : ∀ i ∈ B, (S i).Nonempty := fun i hi ↦
      nonempty_of_conjDiag_term_ne (Finset.mem_filter.1 hi).2
    rcases B.eq_empty_or_nonempty with hB0 | hB0
    · rw [Finset.sum_eq_zero, hB0]
      · simp
      · intro x hx
        have h3 := (Finset.mem_filter.1 hx).2
        have h4 : siteProd μ x ≠ 1 := fun h4 ↦ h3 (by rw [h4, one_mul])
        rw [hT, dressing_eq_zero_of_commute hin hc1 hμ (fun i _ ↦ ?_) h4, norm_zero, zero_mul]
        by_contra h5
        exact Finset.notMem_empty i (hB0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h5⟩)
    have : Nonempty E := let ⟨i, hi⟩ := hB0; ⟨(hBne i hi).choose⟩
    choose! r hr using hBne
    -- the distance of a site from the terms of `B`
    let n : E → ℕ := fun e ↦ B.inf' hB0 fun i ↦ lev e (r i)
    have hfar : ∀ e, ∑ x with x e ≠ o e ∧ siteProd μ x ≠ 1,
        ‖T x‖ * Real.exp (2 * 1 * (excited o x).card) ≤ 1 / (2 * k) * ρ ^ n e := fun e ↦ by
      have h3 := htilt.sum_norm_dressing_far_le hμ (hlev e) hρ0 hρ hc (hlev0 e) (n := n e)
        fun i hi ↦ ?_
      · rwa [Finset.sum_congr rfl fun x _ ↦ hTt x] at h3
      · have h4 : i ∈ B := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h4 ↦ hi (Matrix.ext fun x y ↦ ?_)⟩
          have h5 := congrFun (congrFun h4 x) y
          rw [conjDiag_term] at h5
          rw [conjDiag_term, conjDiag_term, mul_left_comm, h5]
        exact ⟨r i, hr i h4, Finset.inf'_le _ h4⟩
    calc _ ≤ ∑ e, ∑ x with x e ≠ o e ∧ siteProd μ x ≠ 1,
          ‖T x‖ * Real.exp (2 * 1 * (excited o x).card) := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h3 : ∀ e ∈ Finset.univ, (0 : ℝ) ≤ if x e ≠ o e ∧ siteProd μ x ≠ 1 then
              ‖T x‖ * Real.exp (2 * 1 * (excited o x).card) else 0 := fun e _ ↦ by
            split_ifs <;> positivity
          split_ifs with h4
          · have h5 : siteProd μ x ≠ 1 := fun h5 ↦ h4 (by rw [h5, one_mul])
            have h6 : x ≠ o := fun h6 ↦ h5 (h6 ▸ hμ.siteProd_vacuum)
            obtain ⟨e, he⟩ := Function.ne_iff.1 h6
            refine le_trans ?_ (Finset.single_le_sum h3 (Finset.mem_univ e))
            rw [ite_eq_left ⟨he, h5⟩]
          · exact Finset.sum_nonneg h3
      _ ≤ ∑ e, 1 / (2 * k) * ρ ^ n e := Finset.sum_le_sum fun e _ ↦ hfar e
      _ ≤ ∑ e, 1 / (2 * k) * ∑ i ∈ B, ρ ^ lev e (r i) := by
          refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨i, hi, h3⟩ := Finset.exists_mem_eq_inf' hB0 fun i ↦ lev e (r i)
          simp only [n, h3]
          exact Finset.single_le_sum (f := fun i ↦ ρ ^ lev e (r i))
            (fun _ _ ↦ pow_nonneg hρ0.le _) hi
      _ = 1 / (2 * k) * ∑ i ∈ B, ∑ e, ρ ^ lev e (r i) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 1 / (2 * k) * ∑ _i ∈ B, K := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hK (r i)) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm K]
  -- the overlap
  have key := exp_neg_mul_le_norm_overlap (T := T) (T' := fun x ↦ siteProd μ x * T x) hT0
    (fun x ↦ by rw [norm_mul, hnorm, one_mul]) (a := 1) zero_le_one fun e ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_congr rfl fun x _ ↦ hTt x]
      have h3 := htilt.sum_norm_dressing_le hc1 e
      have h4 : (1 : ℝ) / (2 * k) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith)
      linarith
  set ψ : Config X → ℂ := WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o)) with hψ
  simp only [hμ.dressed_siteProd_mul] at key
  have hexp := (hin.isClusterSolution_dressing hc1).expectation_eq_of_isHermitian
    (hin.withCouplings hc1.le) hH (Matrix.diagonal (siteProd μ))
  have h3 : star ψ ⬝ᵥ (Matrix.diagonal (siteProd μ) *ᵥ ψ) =
      ∑ z, star (ψ z) * (siteProd μ z * ψ z) :=
    Finset.sum_congr rfl fun z _ ↦ by rw [Matrix.mulVec_diagonal, Pi.star_apply]
  have h4 : star ψ ⬝ᵥ ψ = ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  have h5 : 0 < ∑ z, ‖ψ z‖ ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨o, Finset.mem_univ o, ?_⟩
    have h6 : ψ o = 1 := ((hin.isClusterSolution_dressing hc1).isDressing
      (hin.withCouplings hc1.le)).isDressedVacuum.apply_vacuum
    rw [h6, norm_one, one_pow]
    exact one_pos
  change _ ≤ ‖expectation o ε (coupled Φ c) T _‖
  have h6 : ‖∑ z, star (ψ z) * (siteProd μ z * ψ z)‖ =
      (∑ z, ‖ψ z‖ ^ 2) * ‖expectation o ε (coupled Φ c) T (Matrix.diagonal (siteProd μ))‖ := by
    rw [← h3, hexp, h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg h5.le]
  rw [h6, mul_comm] at key
  refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (le_of_mul_le_mul_left key h5)
  refine (mul_le_mul_of_nonneg_left hsum zero_le_two).trans_eq ?_
  field_simp

end ProductVacuum

end LGT

end
