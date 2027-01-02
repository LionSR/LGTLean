/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Periods

/-!
# A finite counting inequality for a twisted orbit

A permutation T advancing a bounded order parameter by one step eventually
reverses its sign. Let v list the even states in an energy window of width
u starting at the ground energy. Only a quadratic form estimate on the
orthogonal complement of this window is needed.

If no Fourier coefficient at small momentum carries substantial weight,
products of two translates witness a large dimension of the window. The
entire contribution of large momenta is bounded by the first difference,
before estimating the number of levels. If a small nonzero momentum has large
weight, its first several even powers have distinct momenta and again
witness a large dimension.
-/

open Finset AddChar
open scoped InnerProductSpace BigOperators

noncomputable section

namespace LGT.Winding

variable {L N : ℕ} [NeZero N] {Ω ι J : Type*} [Fintype Ω] [Fintype ι] [Fintype J]
  {ψ : EuclideanSpace ℂ Ω} {T : Equiv.Perm Ω} {U : Ω → Ω}
  {B : ZMod N → Ω → ℂ} {τ : ι → Ω → Ω}
  {v : J → EuclideanSpace ℂ Ω} {b r e e' s d q u R : ℝ} {M : ℕ}

/-- The order parameter and its translates. The shift need not be faithful.
The last two estimates are the sums of squared changes on all single flips,
for a translate and for its mean absolute change over translations. -/
structure TwistedOrbit (ψ : EuclideanSpace ℂ Ω) (T : Equiv.Perm Ω) (U : Ω → Ω)
    (B : ZMod N → Ω → ℂ) (τ : ι → Ω → Ω) (L : ℕ) (r e e' s d : ℝ) : Prop where
  unit : ‖ψ‖ = 1
  invariant : ∀ x, ψ (T x) = ψ x
  twist : ∀ x, T^[L] x = U x
  translate : ∀ j x, B j (T x) = B (j + 1) x
  odd : ∀ j x, B j (U x) = - B j x
  bounded : ∀ j x, ‖B j x‖ ≤ 1
  ordered : d ≤ ‖trial ψ (B 0)‖ ^ 2
  step : ∀ j x, ‖B (j + 1) x - B j x‖ ≤ s
  flips : ∀ a, Function.Involutive (τ a)
  ratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖
  variation : ∀ j x, ∑ a, ‖B j (τ a x) - B j x‖ ^ 2 ≤ e
  average_variation : ∀ x, ∑ a, (𝔼 j, ‖B j (τ a x) - B j x‖) ^ 2 ≤ e'

/-- The lower estimate given by the spectral theorem. In the application,
v is an orthonormal basis of the even spectral subspace up to energy u
above the minimum. The counting argument only uses the two properties below. -/
structure WindowTest (ψ : EuclideanSpace ℂ Ω) (U : Ω → Ω) (τ : ι → Ω → Ω)
    (b u : ℝ) (v : J → EuclideanSpace ℂ Ω) : Prop where
  orthonormal : Orthonormal ℂ v
  lower : ∀ f : Ω → ℂ, (∀ x, f (U x) = f x) →
    u * (‖trial ψ f‖ ^ 2 - ∑ i, ‖⟪v i, trial ψ f⟫_ℂ‖ ^ 2) ≤ b * flipForm ψ τ f

theorem count_orthogonal {w : Fin M → EuclideanSpace ℂ Ω}
    (ho : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0)
    (hn : ∀ i, 0 < ‖w i‖ ^ 2) (hv : ∀ j, ‖v j‖ = 1)
    (h : ∀ i, ‖w i‖ ^ 2 ≤ 2 * ∑ j, ‖⟪v j, w i⟫_ℂ‖ ^ 2) :
    (M : ℝ) ≤ 2 * Fintype.card J := by
  let z (i : Fin M) := (‖w i‖ : ℂ)⁻¹ • w i
  have hn' (i) : ‖w i‖ ≠ 0 := fun h' ↦ (hn i).ne' (by simp [h'])
  have hz : Orthonormal ℂ z := by
    constructor
    · intro i
      rw [show z i = _ from rfl, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hn' _)]
    intro i j hij
    unfold z
    rw [inner_smul_left, inner_smul_right, ho hij, mul_zero, mul_zero]
  have hsum (i) : 1 ≤ 2 * ∑ j, ‖⟪z i, v j⟫_ℂ‖ ^ 2 := by
    simp only [z, inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow, inv_pow]
    simp_rw [norm_inner_symm (w i)]
    rw [← mul_sum, mul_left_comm, inv_mul_eq_div, one_le_div (hn i)]
    exact h i
  calc
    _ = ∑ _ : Fin M, (1 : ℝ) := by simp
    _ ≤ _ := (sum_le_sum (fun i _ ↦ hsum i)).trans (by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa [hv] using sum_le_sum (s := univ) (fun j _ ↦
        hz.sum_inner_products_le (s := univ) (v j)))


namespace TwistedOrbit

variable (P : TwistedOrbit ψ T U B τ L r e e' s d)

include P in
theorem ordered_translate (j : ZMod N) : d ≤ ‖trial ψ (B j)‖ ^ 2 := by
  suffices ∀ n : ℕ, d ≤ ‖trial ψ (B n)‖ ^ 2 by simpa using this j.val
  intro n
  induction n with
  | zero => simpa using P.ordered
  | succ n ih =>
    refine ih.trans_eq ?_
    rw [norm_trial_sq, norm_trial_sq, Nat.cast_succ]
    exact (Fintype.sum_equiv T _ _ (fun x ↦ by rw [P.invariant, P.translate])).symm

private theorem ordered_product {I : Type*} [Fintype I] [Nonempty I]
    {B : I → Ω → ℂ} (hunit : ‖ψ‖ = 1) (hordered : ∀ i, d ≤ ‖trial ψ (B i)‖ ^ 2)
    (hd : 0 ≤ d) :
    d ^ 2 ≤ 𝔼 i, 𝔼 j, ‖trial ψ (B i * B j)‖ ^ 2 := by
  let D (x : Ω) := 𝔼 i, ‖B i x‖ ^ 2
  have hn : (∑ x, ‖ψ x‖ ^ 2) = 1 := by rw [← EuclideanSpace.norm_sq_eq, hunit, one_pow]
  have hD : d ≤ ∑ x, ‖ψ x‖ ^ 2 * D x := by
    have h := le_expect univ_nonempty (fun i _ ↦ hordered i)
    simp only [norm_trial_sq, expect_sum_comm, ← mul_expect] at h
    exact h
  calc
    _ ≤ (∑ x, ‖ψ x‖ * (‖ψ x‖ * D x)) ^ 2 := by
      simp only [← mul_assoc, ← sq]
      exact pow_le_pow_left₀ hd hD _
    _ ≤ (∑ x, ‖ψ x‖ ^ 2) * ∑ x, (‖ψ x‖ * D x) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [hn, one_mul]
      simp only [norm_trial_sq, Pi.mul_apply, norm_mul, mul_pow, expect_sum_comm,
        ← mul_expect, ← expect_mul, D]
      simp only [sq]

/-- The product estimate only requires a covariance bound with a
controlled error. The set of translates may have any finite shape. -/
theorem product_count_of_inner_bound {I : Type*} [Fintype I] [Nonempty I]
    {B : I → Ω → ℂ} {step : I → I}
    (W : WindowTest ψ U τ b u v)
    (hunit : ‖ψ‖ = 1) (hordered : ∀ j, d ≤ ‖trial ψ (B j)‖ ^ 2)
    (hodd : ∀ j x, B j (U x) = -B j x) (hbounded : ∀ j x, ‖B j x‖ ≤ 1)
    (hstep : ∀ j x, ‖B (step j) x - B j x‖ ≤ s)
    (hratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖)
    (hvariation : ∀ j x, ∑ a, ‖B j (τ a x) - B j x‖ ^ 2 ≤ e)
    (hd : 0 ≤ d) (hu : 0 < u) (hb : 0 ≤ b) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hprod : b * (r * (4 * e)) ≤ u * d ^ 2 / 2)
    {R : ℝ} (hs : (R * s) ^ 2 ≤ d ^ 2 / 4)
    (hm : ∀ y : EuclideanSpace ℂ Ω,
      (𝔼 j, ‖⟪y, trial ψ (B j)⟫_ℂ‖ ^ 2) ≤ q * ‖y‖ ^ 2 +
        R ^ 2 * 𝔼 j, ‖⟪y, trial ψ (B (step j))⟫_ℂ - ⟪y, trial ψ (B j)⟫_ℂ‖ ^ 2) :
    d ^ 2 ≤ 4 * Fintype.card J * q := by
  let F (i j) := trial ψ (B i * B j)
  let A (i j) (k) := ⟪v k, F i j⟫_ℂ
  have hv (i : I) (k : J) :
      (𝔼 j, ‖A i j k‖ ^ 2) ≤ q + R ^ 2 * 𝔼 j, ‖A i (step j) k - A i j k‖ ^ 2 := by
    let y := trial (v k) (fun x ↦ star (B i x))
    have he (j) : ⟪v k, trial ψ (B i * B j)⟫_ℂ = ⟪y, trial ψ (B j)⟫_ℂ := by
      simp only [y, PiLp.inner_apply, RCLike.inner_apply, trial_apply, Pi.mul_apply,
        starRingEnd_apply, star_mul, star_star]
      exact sum_congr rfl fun x _ ↦ by ring
    have hy : ‖y‖ ^ 2 ≤ 1 := calc
      _ ≤ ‖v k‖ ^ 2 := by
        rw [show y = _ from rfl, norm_trial_sq, EuclideanSpace.norm_sq_eq]
        exact sum_le_sum fun x _ ↦ mul_le_of_le_one_right (sq_nonneg _)
          (by rw [norm_star]; exact pow_le_one₀ (norm_nonneg _) (hbounded i x))
      _ = _ := by rw [W.orthonormal.1, one_pow]
    unfold A F
    simp_rw [he]
    exact (hm y).trans
      (add_le_add_left (mul_le_of_le_one_right hq hy) _)
  have hdiff (i j) : ∑ k, ‖A i (step j) k - A i j k‖ ^ 2 ≤ s ^ 2 := by
    simp only [A, ← inner_sub_right]
    refine (W.orthonormal.sum_inner_products_le _).trans ?_
    have heq : F i (step j) - F i j = trial ψ (B i * (B (step j) - B j)) := by
      ext x
      simp only [F, PiLp.sub_apply, trial_apply, Pi.mul_apply, Pi.sub_apply, mul_sub, sub_mul]
    rw [heq, norm_trial_sq]
    calc
      _ ≤ ∑ x, ‖ψ x‖ ^ 2 * s ^ 2 := by
        refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [Pi.mul_apply, Pi.sub_apply, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_of_le_one_left (norm_nonneg _) (hbounded i x)).trans (hstep j x)) _
      _ = _ := by rw [← sum_mul, ← EuclideanSpace.norm_sq_eq, hunit, one_pow, one_mul]
  have hproj (i) : ∑ k, 𝔼 j, ‖A i j k‖ ^ 2 ≤ Fintype.card J * q + (R * s) ^ 2 := by
    refine (sum_le_sum (s := univ) (fun k _ ↦ hv i k)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← expect_sum_comm, mul_pow]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (expect_le univ_nonempty fun j _ ↦ hdiff i j) (sq_nonneg _)) _
  have he (i j) : ‖trial ψ (B i * B j)‖ ^ 2 ≤
      d ^ 2 / 2 + ∑ k, ‖⟪v k, trial ψ (B i * B j)⟫_ℂ‖ ^ 2 := by
    have h := W.lower (B i * B j) (fun x ↦ by simp only [Pi.mul_apply, hodd, neg_mul_neg])
    have h' := (h.trans (mul_le_mul_of_nonneg_left
      (flipForm_mul_le hunit hr hratio (hbounded i) (hbounded j)
        (hvariation i) (hvariation j)) hb)).trans hprod
    exact (mul_le_mul_iff_right₀ hu).mp (by linarith only [h'])
  have ht : d ^ 2 ≤ d ^ 2 / 2 + (Fintype.card J * q + (R * s) ^ 2) := by
    refine (ordered_product hunit hordered hd).trans (expect_le univ_nonempty fun i _ ↦ ?_)
    refine (expect_le_expect (fun j _ ↦ he i j)).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
    exact add_le_add_right (hproj i) _
  linarith

include P in
theorem momentum_twisted (p : ZMod N)
    (hpos : 0 < ‖trial ψ (mode B p)‖ ^ 2) : ZMod.stdAddChar p ^ L = -1 := by
  let f := mode B p
  have hi (n : ℕ) (x) : f (T^[n] x) = ZMod.stdAddChar p ^ n * f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', show f (T _) = ZMod.stdAddChar p * f _
        from mode_translate P.translate _ _, ih, pow_succ', mul_assoc]
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    change 0 < ‖trial ψ f‖ ^ 2 at hpos
    rw [norm_trial_sq] at hpos
    simp [h] at hpos
  have h := hi L x
  rw [P.twist, show f (U x) = -f x from mode_odd P.odd p x] at h
  exact mul_right_cancel₀ hx (by rw [← h, neg_one_mul])

include P in
/-- Each admissible even power has at least half its weight in the window. -/
theorem projected_power (W : WindowTest ψ U τ b u v)
    (hu : 0 < u) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e')
    (hpow : b * (2 * r * e' * (2 * (M : ℝ)) ^ 2) ≤ u * q / 2)
    (p : ZMod N) (hm : q ≤ ‖trial ψ (mode B p)‖ ^ 2) {t : ℕ} (ht : 0 < t) (ht' : t ≤ M) :
    ‖trial ψ (mode B p ^ (2 * t))‖ ^ 2 ≤
      2 * ∑ j, ‖⟪v j, trial ψ (mode B p ^ (2 * t))⟫_ℂ‖ ^ 2 := by
  let f := mode B p
  have hf (x) : ∑ a, ‖f (τ a x) - f x‖ ^ 2 ≤ e' :=
    (sum_le_sum (fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_mode_sub_le (B := B) p (τ a x) x) 2)).trans (P.average_variation x)
  have hU (x) : (f ^ (2 * t)) (U x) = (f ^ (2 * t)) x := by
    simp only [Pi.pow_apply, f, mode_odd P.odd, pow_mul, neg_sq]
  have hl := W.lower (f ^ (2 * t)) hU
  let k := 2 * t - 1
  have hk : 2 * t = k + 1 := by unfold k; omega
  have hk' : (k : ℝ) + 1 ≤ 2 * M := by
    exact_mod_cast show k + 1 ≤ 2 * M by unfold k; omega
  have hu' : b * flipForm ψ τ (f ^ (2 * t)) ≤ u * ‖trial ψ (f ^ (2 * t))‖ ^ 2 / 2 := by
    rw [hk]
    calc
      _ ≤ b * (2 * r * e' * (k + 1 : ℝ) ^ 2 * ‖trial ψ (f ^ k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (flipForm_pow_succ_le P.flips hr P.ratio hf k) hb
      _ ≤ b * (2 * r * e' * (2 * (M : ℝ)) ^ 2) * ‖trial ψ (f ^ k)‖ ^ 2 := by
        rw [← mul_assoc b]
        gcongr
      _ ≤ u * q / 2 * ‖trial ψ (f ^ k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = u * (q * ‖trial ψ (f ^ k)‖ ^ 2) / 2 := by ring
      _ ≤ _ := by
        have hq := (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans
          (moment_mul_le P.unit f k)
        gcongr
  apply (mul_le_mul_iff_right₀ hu).mp
  linarith only [hl, hu']

include P in
theorem power_count (W : WindowTest ψ U τ b u v)
    (hu : 0 < u) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e')
    (hq : 0 ≤ q) (hL : 0 < L) (hR : 0 ≤ R)
    (hsep : ∀ k : ℕ, k ∣ L → Odd (L / k) → 2 * R < k → M ≤ k)
    (hpow : b * (2 * r * e' * (2 * (M : ℝ)) ^ 2) ≤ u * q / 2)
    (p : ZMod N) (hz : R * ‖ZMod.stdAddChar p - 1‖ < 1)
    (hm : q < ‖trial ψ (mode B p)‖ ^ 2) :
    (M : ℝ) ≤ 2 * Fintype.card J := by
  let f := mode B p
  let z := ZMod.stdAddChar p
  have hpos : 0 < ‖trial ψ f‖ ^ 2 := hq.trans_lt hm
  have ht := P.momentum_twisted p hpos
  have hzn : ‖z‖ = 1 := AddChar.norm_apply _ _
  have hinj := powers_injective_of_period hL hzn ht hR hz hsep
  let m (i : Fin M) := 2 * (i.val + 1)
  let w (i : Fin M) := trial ψ (f ^ m i)
  have heig (i : Fin M) (x) : (f ^ m i) (T x) = z ^ m i * (f ^ m i) x := by
    simp only [Pi.pow_apply, f, mode_translate P.translate, mul_pow, z]
  have ho : Pairwise fun i j ↦ ⟪w i, w j⟫_ℂ = 0 := by
    intro i j hij
    exact inner_trial_eq_zero P.invariant (heig i) (heig j) (by rw [norm_pow, hzn, one_pow])
      (hinj.ne hij)
  refine count_orthogonal ho (fun i ↦ trial_pow_pos P.unit hpos _) W.orthonormal.1 fun i ↦ ?_
  exact P.projected_power W hu hb hr he hpow p hm.le (Nat.succ_pos i.val) i.isLt

include P in
/-- **The twisted-orbit counting inequality.** The product and power
energy estimates hold at the same window width u. Each of the two lower
bounds is independent of the dimension of the full configuration space. -/
theorem count (W : WindowTest ψ U τ b u v)
    (hd : 0 ≤ d) (hu : 0 < u) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e')
    (hq : 0 ≤ q) (hL : 0 < L) (hR : 0 ≤ R) (hs : (R * s) ^ 2 ≤ d ^ 2 / 4)
    (hsep : ∀ k : ℕ, k ∣ L → Odd (L / k) → 2 * R < k → M ≤ k)
    (hprod : b * (r * (4 * e)) ≤ u * d ^ 2 / 2)
    (hpow : b * (2 * r * e' * (2 * (M : ℝ)) ^ 2) ≤ u * q / 2) :
    d ^ 2 ≤ 4 * Fintype.card J * q ∨ (M : ℝ) ≤ 2 * Fintype.card J := by
  by_cases hm : ∀ p, R * ‖ZMod.stdAddChar p - 1‖ < 1 →
      ‖trial ψ (mode B p)‖ ^ 2 ≤ q
  · exact Or.inl (product_count_of_inner_bound (step := (· + 1)) W P.unit P.ordered_translate
      P.odd P.bounded P.step P.ratio P.variation hd hu hb hr hq hprod hs
      (mean_inner_sq_le P.invariant P.translate hq hm))
  push Not at hm
  obtain ⟨p, hz, hp⟩ := hm
  exact Or.inr (P.power_count W hu hb hr he hq hL hR hsep hpow p hz hp)

end TwistedOrbit

end LGT.Winding
