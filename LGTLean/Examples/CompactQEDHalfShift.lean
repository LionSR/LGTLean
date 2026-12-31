/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDMagnetic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The phase of the half shift in the magnetic sum of compact QED

In the second form of the magnetic average `⟨(-1)^{N_p}⟩` the source shifts the integer vectors by
`½^p_k = (1/2L) e^{-ip·k}`. For real parameters this is the average at the plaquette `-p`
(`LGT.CompactQED.shiftedMean_printedHalfMode`). Here the two averages are shown to differ. For equal
parameters `γ_k = g` and `g → ∞` the vectors `N = δ_q - δ_{q'}` dominate, and the difference of the
averages at `p` and `-p` is `e^{-2πg} (|S - 2u_p|² - |S - 2u_{-p}|² + o(1))` up to a positive
factor, with `u_q = e^{2πiε_q}` and `S = Σ_q u_q` (`LGT.CompactQED.tendsto_sign_sub_sign`). For the
field `ε` of two opposite charges on neighbouring sites of the `3 × 3` torus the bracket is nonzero
at `p = (0, 1)`, so that the printed form is false there for all large `g`
(`LGT.CompactQED.eventually_printed_ne_linkShift`).

**Local fix (sign of the phase):** see `docs/paper-gaps/bezc20_half_shift_phase.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 313–315.
-/

open Complex Finset Filter Topology
open scoped Real ComplexConjugate

noncomputable section

open ManyBody.GaussianSum (ZeroSum)

namespace LGT

namespace ConstrainedTheta

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
/-- A nonzero integer vector of sum zero has a positive and a negative component. -/
theorem exists_pos_neg {N : P → ℤ} (h0 : ∑ p, N p = 0) (hN : N ≠ 0) :
    ∃ q q', 0 < N q ∧ N q' < 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hN
  have h1 : ∃ q, 0 < N q := by
    by_contra! h
    exact hp ((sum_eq_zero_iff_of_nonpos fun q _ ↦ h q).mp h0 p (mem_univ p))
  have h2 : ∃ q, N q < 0 := by
    by_contra! h
    exact hp ((sum_eq_zero_iff_of_nonneg fun q _ ↦ h q).mp h0 p (mem_univ p))
  exact ⟨_, _, h1.choose_spec, h2.choose_spec⟩

/-- The vector with the entries `1` at `q` and `-1` at `q'`. -/
def dipole (x : P × P) : P → ℤ :=
  Pi.single x.1 1 - Pi.single x.2 1

theorem sum_dipole (x : P × P) : ∑ p, dipole x p = 0 := by
  simp [dipole]

omit [DecidableEq P] in
theorem sq_add_sq_le {N : P → ℤ} {q q' : P} (h : q ≠ q') :
    N q ^ 2 + N q' ^ 2 ≤ ∑ p, N p ^ 2 := by
  classical
  rw [← sum_pair (f := fun p ↦ N p ^ 2) h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

omit [DecidableEq P] in
theorem two_le_sum_sq {N : P → ℤ} (h0 : ∑ p, N p = 0) (hN : N ≠ 0) : 2 ≤ ∑ p, N p ^ 2 := by
  obtain ⟨q, q', h1, h2⟩ := exists_pos_neg h0 hN
  have h3 := sq_add_sq_le (N := N) (q := q) (q' := q') (by rintro rfl; omega)
  nlinarith

/-- The integer vectors of sum zero and square length two are the dipoles. -/
theorem exists_eq_dipole {N : P → ℤ} (h0 : ∑ p, N p = 0) (h2 : ∑ p, N p ^ 2 = 2) :
    ∃ x : P × P, x.1 ≠ x.2 ∧ dipole x = N := by
  obtain ⟨q, q', h3, h4⟩ := exists_pos_neg h0 (by rintro rfl; simp at h2)
  have hq : q ≠ q' := by rintro rfl; omega
  have h5 := sq_add_sq_le (N := N) hq
  have h6 : N q = 1 := by nlinarith
  have h7 : N q' = -1 := by nlinarith
  refine ⟨(q, q'), hq, funext fun p ↦ ?_⟩
  simp only [dipole, Pi.sub_apply, Pi.single_apply]
  by_cases hp : p = q
  · subst hp; simp [hq, h6]
  by_cases hp' : p = q'
  · subst hp'; simp [hp, h7]
  have h8 : N q ^ 2 + (N q' ^ 2 + N p ^ 2) ≤ ∑ p, N p ^ 2 := by
    have h9 : ∑ p ∈ ({q, q', p} : Finset P), N p ^ 2 = N q ^ 2 + (N q' ^ 2 + N p ^ 2) := by
      rw [sum_insert (by simp [hq, Ne.symm hp]), sum_pair (Ne.symm hp')]
    rw [← h9]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have : N p = 0 := by nlinarith
  simp [hp, hp', this]

omit [Fintype P] in
theorem dipole_injOn : Set.InjOn (dipole (P := P)) {x | x.1 ≠ x.2} := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  simp only [ne_eq, Set.mem_ofPred_eq] at hab hcd
  have h1 := congrFun h a
  have h2 := congrFun h b
  simp only [dipole, Pi.sub_apply, Pi.single_apply, hab, Ne.symm hab, ite_true, ite_false] at h1 h2
  have h3 : a = c := by by_contra h4; simp only [h4, ite_false] at h1; split_ifs at h1 <;> omega
  have h4 : b = d := by by_contra h5; simp only [h5, ite_false] at h2; split_ifs at h2 <;> omega
  rw [h3, h4]

/-- **The leading term at large `g`** of a Gaussian sum over the integer vectors of sum zero with a
bounded coefficient that vanishes at `N = 0`. -/
theorem tendsto_exp_mul_tsum {a : (P → ℤ) → ℂ} {A : ℝ} (ha : ∀ N, ‖a N‖ ≤ A) (h0 : a 0 = 0) :
    Tendsto (fun g : ℝ ↦ ∑' N : ZeroSum P,
        a N * Real.exp (-π * g * (∑ p, ((N : P → ℤ) p : ℝ) ^ 2 - 2))) atTop
      (𝓝 (∑ x ∈ univ.filter fun x : P × P ↦ x.1 ≠ x.2, a (dipole x))) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  -- the pointwise limits
  let l : ZeroSum P → ℂ := fun N ↦ if ∑ p, (N : P → ℤ) p ^ 2 = 2 then a N else 0
  have hl : ∑' N, l N = ∑ x ∈ univ.filter fun x : P × P ↦ x.1 ≠ x.2, a (dipole x) := by
    let e : P × P → ZeroSum P := fun x ↦ ⟨dipole x, sum_dipole x⟩
    have he : Set.InjOn e {x | x.1 ≠ x.2} := fun x hx y hy h ↦
      dipole_injOn hx hy (congrArg Subtype.val h)
    rw [tsum_eq_sum (s := (univ.filter fun x : P × P ↦ x.1 ≠ x.2).image e), sum_image]
    · refine sum_congr rfl fun x hx ↦ ?_
      have hx' : x.1 ≠ x.2 := (mem_filter.mp hx).2
      have h2 : ∑ p, dipole x p ^ 2 = 2 := by
        have h3 : ∀ p, dipole x p ^ 2 = (if p = x.1 then 1 else 0) + if p = x.2 then 1 else 0 :=
          fun p ↦ by
            simp only [dipole, Pi.sub_apply, Pi.single_apply]
            split_ifs with h4 h5 <;> simp_all
        simp [h3, sum_add_distrib]
      exact ite_eq_left h2
    · intro x hx y hy h
      exact he (mem_filter.mp hx).2 (mem_filter.mp hy).2 h
    · intro N hN
      refine ite_eq_right fun h ↦ hN ?_
      obtain ⟨x, hx, h3⟩ := exists_eq_dipole N.property h
      exact mem_image.mpr ⟨x, by simpa using hx, Subtype.ext h3⟩
  rw [← hl]
  have hb := ((summable_majorant (P := P) Real.pi_pos 0).subtype
    fun N : P → ℤ ↦ ∑ p, N p = 0).mul_left (A * Real.exp (2 * π))
  refine tendsto_tsum_of_dominated_convergence hb (fun N ↦ ?_) ?_
  · by_cases hN : (N : P → ℤ) = 0
    · have : l N = 0 := by simp [l, hN]
      simp [hN, h0, this]
    have h2 := two_le_sum_sq N.property hN
    rcases h2.eq_or_lt with h3 | h3
    · have h4 : ∑ p, ((N : P → ℤ) p : ℝ) ^ 2 = 2 := by exact_mod_cast h3.symm
      simp [l, ← h3, h4]
    · have h4 : (0 : ℝ) < ∑ p, ((N : P → ℤ) p : ℝ) ^ 2 - 2 := by
        have : ((2 : ℤ) : ℝ) < ((∑ p, (N : P → ℤ) p ^ 2 : ℤ) : ℝ) := Int.cast_lt.mpr h3
        push_cast at this
        linarith
      have h5 : l N = 0 := ite_eq_right h3.ne'
      have h6 : Tendsto (fun g : ℝ ↦ Real.exp (-π * g * (∑ p, ((N : P → ℤ) p : ℝ) ^ 2 - 2))) atTop
          (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have := (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg
          (show -π * (∑ p, ((N : P → ℤ) p : ℝ) ^ 2 - 2) < 0 by nlinarith [Real.pi_pos])
        refine this.congr fun g ↦ ?_
        simp only [id]
        ring
      rw [h5]
      simpa using ((continuous_ofReal.tendsto 0).comp h6).const_mul (a N)
  · filter_upwards [eventually_ge_atTop 1] with g hg N
    by_cases hN : (N : P → ℤ) = 0
    · rw [hN, h0]
      simp only [zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
    have h2 : (0 : ℝ) ≤ ∑ p, ((N : P → ℤ) p : ℝ) ^ 2 - 2 := by
      have : ((2 : ℤ) : ℝ) ≤ ((∑ p, (N : P → ℤ) p ^ 2 : ℤ) : ℝ) :=
        Int.cast_le.mpr (two_le_sum_sq N.property hN)
      push_cast at this
      linarith
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Function.comp_apply, mul_assoc A,
      ← Real.exp_add]
    refine mul_le_mul (ha _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hA
    simp only [zero_mul, add_zero, ← mul_sum]
    nlinarith [Real.pi_pos, mul_nonneg (mul_nonneg Real.pi_pos.le h2) (sub_nonneg.mpr hg)]

end ConstrainedTheta

namespace CompactQED

open SquareTorus ConstrainedTheta

variable {L : ℕ} [NeZero L]

/-- The weight for equal parameters `γ_k = g`. -/
theorem weight_const (g : ℝ) (ε : ZMod L × ZMod L → ℝ) {N : ZMod L × ZMod L → ℤ}
    (hN : ∑ p, N p = 0) :
    weight (fun _ ↦ g) ε N =
      cexp (2 * π * I * ∑ p, ε p * N p) * Real.exp (-π * g * ∑ p, (N p : ℝ) ^ 2) := by
  rw [← high_ofReal fun _ ↦ rfl, high, ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [coeff, ← mul_sum]
  rw [isFrame_hartley.sum_dot_sq, show ∑ p, (N p : ℂ) = 0 by exact_mod_cast hN]
  push_cast
  ring

theorem signCosh_singleton (p : ZMod L × ZMod L) (N : ZMod L × ZMod L → ℤ) :
    signCosh {p} 0 N = (-1 : ℂ) ^ N p := by
  simp [signCosh]

theorem norm_signCosh_singleton (p : ZMod L × ZMod L) (N : ZMod L × ZMod L → ℤ) :
    ‖signCosh {p} 0 N‖ = 1 := by
  simp [signCosh_singleton, norm_zpow]

theorem norm_cexp_two_pi_mul (x : ℝ) : ‖cexp (2 * π * I * x)‖ = 1 := by
  rw [show (2 * π * I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

omit [NeZero L] in
theorem neg_one_zpow_dipole (p : ZMod L × ZMod L) {x : (ZMod L × ZMod L) × (ZMod L × ZMod L)}
    (hx : x.1 ≠ x.2) : (-1 : ℂ) ^ dipole x p =
      (if x.1 = p then -1 else 1) * if x.2 = p then -1 else 1 := by
  simp only [dipole, Pi.sub_apply, Pi.single_apply, @eq_comm _ p]
  split_ifs with h1 h2
  · exact absurd (h1.trans h2.symm) hx
  all_goals norm_num

theorem summable_weight_mul_sign {γ : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k)
    (h0 : ∀ k ≠ 0, 0 < γ k) (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) :
    Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ weight γ ε N * signCosh {p} 0 N := by
  have h := (summable_high (isFrame_hartley (L := L)) (γ := coeff γ) (fun k ↦ h0 _ k.property)
    (fun p ↦ (ε p : ℂ))).norm
  refine .of_norm_bounded h fun N ↦ ?_
  rw [norm_mul, norm_signCosh_singleton, mul_one, ← high_ofReal hγ]

/-- **The averages of `(-1)^{N_p}` at two plaquettes for large equal parameters `g`**: with
`u_q = e^{2πiε_q}` and `S = Σ_q u_q`, the difference of the numerators is
`e^{-2πg} (|S - 2u_p|² - |S - 2u_{p'}|² + o(1))`. -/
theorem tendsto_sign_sub_sign (ε : ZMod L × ZMod L → ℝ) (p p' : ZMod L × ZMod L) :
    Tendsto (fun g : ℝ ↦ Real.exp (2 * π * g) *
        (∑' N : ZeroSum (ZMod L × ZMod L), weight (fun _ ↦ g) ε N * signCosh {p} 0 N -
          ∑' N : ZeroSum (ZMod L × ZMod L), weight (fun _ ↦ g) ε N * signCosh {p'} 0 N)) atTop
      (𝓝 ((‖∑ q, cexp (2 * π * I * ε q) - 2 * cexp (2 * π * I * ε p)‖ ^ 2 -
        ‖∑ q, cexp (2 * π * I * ε q) - 2 * cexp (2 * π * I * ε p')‖ ^ 2 : ℝ) : ℂ)) := by
  let u : ZMod L × ZMod L → ℂ := fun q ↦ cexp (2 * π * I * ε q)
  let a : (ZMod L × ZMod L → ℤ) → ℂ := fun N ↦
    cexp (2 * π * I * ∑ p, ε p * N p) * (signCosh {p} 0 N - signCosh {p'} 0 N)
  have ha : ∀ N, ‖a N‖ ≤ 2 := fun N ↦ by
    simp only [a]
    rw [norm_mul, show (2 * π * I * ((∑ p, ε p * N p : ℝ) : ℂ)) =
      2 * π * I * ((∑ p, ε p * N p : ℝ) : ℂ) from rfl, norm_cexp_two_pi_mul, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_signCosh_singleton, norm_signCosh_singleton]
    norm_num
  have h0 : a 0 = 0 := by simp [a, signCosh_singleton]
  have h := tendsto_exp_mul_tsum ha h0
  have hu : ∀ q, u q * conj (u q) = 1 := fun q ↦ by
    rw [mul_conj, normSq_eq_norm_sq, norm_cexp_two_pi_mul]
    simp
  have hs : ∀ p q : ZMod L × ZMod L,
      conj (if q = p then (-1 : ℂ) else 1) = if q = p then -1 else 1 :=
    fun p q ↦ by split_ifs <;> simp
  -- the limit
  have h1 : ∀ p : ZMod L × ZMod L, ∑ q, (if q = p then -1 else 1) * u q = ∑ q, u q - 2 * u p :=
    fun p ↦ by
      have : ∀ q, (if q = p then -1 else 1) * u q = u q - if q = p then 2 * u q else 0 :=
        fun q ↦ by split_ifs <;> ring
      simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have h2 : ∀ x : (ZMod L × ZMod L) × (ZMod L × ZMod L), x.1 ≠ x.2 → a (dipole x) =
      ((if x.1 = p then -1 else 1) * u x.1) * conj ((if x.2 = p then -1 else 1) * u x.2) -
      ((if x.1 = p' then -1 else 1) * u x.1) * conj ((if x.2 = p' then -1 else 1) * u x.2) :=
    fun x hx ↦ by
      have h3 : cexp (2 * π * I * ((∑ p, ε p * dipole x p : ℝ) : ℂ)) = u x.1 * conj (u x.2) := by
        have h4 : ∑ p, ε p * (dipole x p : ℝ) = ε x.1 - ε x.2 := by
          simp [dipole, Pi.single_apply, mul_sub, sum_sub_distrib]
        have h5 : conj (u x.2) = cexp (-(2 * π * I * ε x.2)) := by
          simp only [u, ← exp_conj, map_mul, conj_I, conj_ofReal, map_ofNat]
          ring_nf
        rw [h4, h5, ← Complex.exp_add]
        push_cast
        ring_nf
      simp only [a]
      rw [h3, signCosh_singleton, signCosh_singleton, neg_one_zpow_dipole p hx,
        neg_one_zpow_dipole p' hx, map_mul, map_mul, hs, hs]
      ring
  have h6 : ∑ x ∈ univ.filter fun x : (ZMod L × ZMod L) × (ZMod L × ZMod L) ↦ x.1 ≠ x.2,
      a (dipole x) = ((‖∑ q, u q - 2 * u p‖ ^ 2 - ‖∑ q, u q - 2 * u p'‖ ^ 2 : ℝ) : ℂ) := by
    have h7 : ∀ p : ZMod L × ZMod L, ((‖∑ q, u q - 2 * u p‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : (ZMod L × ZMod L) × (ZMod L × ZMod L), ((if x.1 = p then -1 else 1) * u x.1) *
          conj ((if x.2 = p then -1 else 1) * u x.2) := fun p ↦ by
      rw [← normSq_eq_norm_sq, ← mul_conj, ← h1, map_sum, sum_mul_sum]
      exact (Fintype.sum_prod_type' _).symm
    rw [ofReal_sub, h7, h7, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x.1 = x.2
    · rw [ite_eq_right (not_not.mpr hx), ← hx]
      simp only [map_mul, hs]
      split_ifs <;> ring
    · rw [ite_eq_left hx]
      exact h2 x hx
  rw [h6] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with g hg
  rw [← (summable_weight_mul_sign (fun _ ↦ rfl) (fun _ _ ↦ hg) ε p).tsum_sub
    (summable_weight_mul_sign (fun _ ↦ rfl) (fun _ _ ↦ hg) ε p'), ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  rw [weight_const g ε N.property]
  have h8 : Real.exp (-π * g * (∑ p, ((N : ZMod L × ZMod L → ℤ) p : ℝ) ^ 2 - 2)) =
      Real.exp (2 * π * g) * Real.exp (-π * g * ∑ p, ((N : ZMod L × ZMod L → ℤ) p : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h8, ofReal_mul]
  simp only [a]
  ring

/-- If `|S - 2u_p| ≠ |S - 2u_{-p}|`, then the printed second form of the magnetic average at `p` is
false for all large equal parameters `γ_k = g`. Source of the printed form: arXiv:2006.10038v2,
lines 313–315. -/
theorem eventually_electricMean_sign_ne_printed {ε : ZMod L × ZMod L → ℝ} {p : ZMod L × ZMod L}
    (h : ‖∑ q, cexp (2 * π * I * ε q) - 2 * cexp (2 * π * I * ε p)‖ ^ 2 -
      ‖∑ q, cexp (2 * π * I * ε q) - 2 * cexp (2 * π * I * ε (-p))‖ ^ 2 ≠ 0) :
    ∀ᶠ g : ℝ in atTop, electricMean (fun _ ↦ g) ε (signCosh {p} 0) ≠
      ((shiftedMean (fun _ ↦ g) ε (printedHalfMode {p}) 0 fun A ↦
        Real.cos (angle (fun _ ↦ g) 0 A) : ℝ) : ℂ) := by
  have h1 := (tendsto_sign_sub_sign ε p (-p)).eventually_ne (ofReal_ne_zero.mpr h)
  filter_upwards [h1, eventually_gt_atTop 0] with g h2 hg h3
  rw [shiftedMean_printedHalfMode (fun _ ↦ rfl) (fun _ _ ↦ hg)] at h3
  refine h2 (mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_))
  obtain ⟨c, hc, hd⟩ := exists_sums (γ := fun _ : ZMod L × ZMod L ↦ g) (fun _ ↦ rfl) fun _ _ ↦ hg
  have h4 := (hd fun p ↦ (ε p : ℂ)).1
  simp only [high_ofReal (γ := fun _ : ZMod L × ZMod L ↦ g) fun _ ↦ rfl,
    low_ofReal (γ := fun _ : ZMod L × ZMod L ↦ g) fun _ ↦ rfl, ← ofReal_tsum, ← ofReal_mul] at h4
  have h5 := (tsum_dualWeight_pos (γ := fun _ : ZMod L × ZMod L ↦ g) (fun _ ↦ rfl)
    (fun _ _ ↦ hg) ε)
  rw [electricMean, electricMean, h4,
    div_left_inj₀ (ofReal_ne_zero.mpr (mul_pos hc h5).ne')] at h3
  exact h3

/-- The field `ε` on the plaquettes of the `3 × 3` torus for the charges `1` and `-1` at the ends of
the link from the origin in the direction `e₁`, in units of `1/18`. -/
def linkShiftInt (p : ZMod 3 × ZMod 3) : ℤ :=
  if p.2 = 0 then if p.1 = 0 then 4 else 1 else if p.2 = 1 then 0 else if p.1 = 0 then -4 else -1

/-- The field `ε` on the plaquettes of the `3 × 3` torus for two opposite charges on neighbouring
sites. -/
def linkShift (p : ZMod 3 × ZMod 3) : ℝ :=
  linkShiftInt p / 18

/-- `ε` solves the Poisson equation of the source, `-Δ ε = rot T`, for the unit flux `T` on one
link. Source: arXiv:2006.10038v2, lines 646–651. -/
theorem neg_laplacian_linkShift (v : ZMod 3 × ZMod 3) :
    -laplacian linkShift v = rot (Pi.single ((0, 0), false) 1) v := by
  have h : ∀ v : ZMod 3 × ZMod 3,
      -laplacian linkShiftInt v = 18 * rot (Pi.single ((0, 0), false) 1) v := by decide
  have h1 := congrArg (Int.cast : ℤ → ℝ) (h v)
  have h2 : ∀ e : (ZMod 3 × ZMod 3) × Bool, (((Pi.single ((0, 0), false) 1 :
      (ZMod 3 × ZMod 3) × Bool → ℤ) e : ℤ) : ℝ) =
      (Pi.single ((0, 0), false) (1 : ℝ) : (ZMod 3 × ZMod 3) × Bool → ℝ) e := fun e ↦ by
    simp only [Pi.single_apply]
    split_ifs <;> simp
  simp only [laplacian, rot] at h1 ⊢
  push_cast at h1
  simp only [h2] at h1
  simp only [linkShift]
  linarith

/-- **The printed phase of the half shift is wrong**: on the `3 × 3` torus with the charges `±1` on
two neighbouring sites the printed second form of `⟨(-1)^{N_p}⟩` is false at the plaquette
`p = (0, 1)` for all large equal parameters `γ_k = g`. Source of the printed form:
arXiv:2006.10038v2, lines 313–315. -/
theorem eventually_printed_ne_linkShift :
    ∀ᶠ g : ℝ in atTop, electricMean (fun _ ↦ g) linkShift (signCosh {(0, 1)} 0) ≠
      ((shiftedMean (fun _ ↦ g) linkShift (printedHalfMode {(0, 1)}) 0 fun A ↦
        Real.cos (angle (fun _ ↦ g) 0 A) : ℝ) : ℂ) := by
  refine eventually_electricMean_sign_ne_printed ?_
  set c := Real.cos (4 * π / 9) with hc
  set d := Real.cos (π / 9) with hd
  have hπ := Real.pi_pos
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd0 : 0 < d := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)
  have hu : ∀ n : ℤ, cexp (2 * π * I * ((n / 18 : ℝ) : ℂ)) =
      Real.cos (n * (π / 9)) + Real.sin (n * (π / 9)) * I := fun n ↦ by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I]
    congr 1
    push_cast
    ring
  have h4 : ((4 : ℤ) : ℝ) * (π / 9) = 4 * π / 9 := by push_cast; ring
  have h4' : ((-4 : ℤ) : ℝ) * (π / 9) = -(4 * π / 9) := by push_cast; ring
  have h1' : ((-1 : ℤ) : ℝ) * (π / 9) = -(π / 9) := by push_cast; ring
  have hS : ∑ q, cexp (2 * π * I * linkShift q) = ((3 + 2 * c + 4 * d : ℝ) : ℂ) := by
    have h : ∑ q, cexp (2 * π * I * linkShift q) =
        cexp (2 * π * I * (((4 : ℤ) / 18 : ℝ) : ℂ)) +
          3 * cexp (2 * π * I * (((0 : ℤ) / 18 : ℝ) : ℂ)) +
          cexp (2 * π * I * (((-4 : ℤ) / 18 : ℝ) : ℂ)) +
          2 * cexp (2 * π * I * (((1 : ℤ) / 18 : ℝ) : ℂ)) +
          2 * cexp (2 * π * I * (((-1 : ℤ) / 18 : ℝ) : ℂ)) := by
      rw [Fintype.sum_prod_type]
      have h3 : ∀ f : ZMod 3 → ℂ, ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three
      simp only [h3]
      have e1 : linkShift (0, 0) = ((4 : ℤ) / 18 : ℝ) := rfl
      have e2 : linkShift (0, 1) = ((0 : ℤ) / 18 : ℝ) := rfl
      have e3 : linkShift (0, 2) = ((-4 : ℤ) / 18 : ℝ) := rfl
      have e4 : linkShift (1, 0) = ((1 : ℤ) / 18 : ℝ) := rfl
      have e5 : linkShift (1, 1) = ((0 : ℤ) / 18 : ℝ) := rfl
      have e6 : linkShift (1, 2) = ((-1 : ℤ) / 18 : ℝ) := rfl
      have e7 : linkShift (2, 0) = ((1 : ℤ) / 18 : ℝ) := rfl
      have e8 : linkShift (2, 1) = ((0 : ℤ) / 18 : ℝ) := rfl
      have e9 : linkShift (2, 2) = ((-1 : ℤ) / 18 : ℝ) := rfl
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
      ring
    rw [h, hu, hu, hu, hu, hu, h4, h4', h1', Real.cos_neg, Real.sin_neg, Real.cos_neg,
      Real.sin_neg, ← hc, Int.cast_one, one_mul, ← hd]
    push_cast
    simp
    ring
  have e2 : linkShift (0, 1) = ((0 : ℤ) / 18 : ℝ) := rfl
  have e3 : linkShift (-(0, 1)) = ((-4 : ℤ) / 18 : ℝ) := rfl
  rw [hS, e2, e3, hu, hu, h4', Real.cos_neg, Real.sin_neg, ← hc, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  have h5 := Real.sin_sq_add_cos_sq (4 * π / 9)
  rw [← hc] at h5
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, add_re, add_im, I_re, I_im,
    re_ofNat, im_ofNat, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
  have h6 : 0 < (3 + 2 * c + 4 * d) * (1 - c) := by
    refine mul_pos (by positivity) (by linarith)
  intro h7
  nlinarith

end CompactQED

end LGT
