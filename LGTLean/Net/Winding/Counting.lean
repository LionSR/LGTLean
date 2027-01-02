/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Periods

/-!
# A lower bound for the number of low energy states of a twisted orbit

Let `Ω` be the finite set of configurations of a spin system, `U` the global spin flip, `T` a
translation with `T^L = U`, `τ_a` the flips of single spins, and `ψ ∈ ℓ²(Ω)` a unit vector with
`ψ ∘ T = ψ`. Let `B_j`, `j ∈ ℤ/N`, be functions bounded by one with `B_j ∘ T = B_{j+1}` and
`B_j ∘ U = -B_j`, the translates of an order parameter. The structure `TwistedOrbit` collects
these properties and the following bounds, for all `j`, `a`, `x`:

* `‖B_0 ψ‖² ≥ d`, `|B_{j+1} - B_j| ≤ s`, and `|ψ(τ_a x)| ≤ r |ψ(x)|`;
* `∑_a |B_j(τ_a x) - B_j(x)|² ≤ e`, and `∑_a (E_j |B_j(τ_a x) - B_j(x)|)² ≤ e'`, with `E_j` the
  mean over `j`.

Let `v_i`, `i ∈ J`, be an orthonormal family such that every `f` with `f ∘ U = f` satisfies
`u (‖f ψ‖² - ∑_i |⟨v_i, f ψ⟩|²) ≤ b flipForm ψ τ f` (`WindowTest`). For a Hamiltonian this holds
for an orthonormal basis of the eigenstates invariant under `U` with energy at most `u` above the
ground state. We prove lower bounds for the number `|J|`. If `q` is a threshold for the weight of
a Fourier mode, if `(R s)² ≤ d²/4`, if the energies of the trial states below are at most half of
`u`, and if every divisor `k > 2R` of `L` with `L/k` odd satisfies `M ≤ k`, then

`d² ≤ 4 |J| q` or `M ≤ 2 |J|`.

If no Fourier mode of small momentum `p`, `R |exp (2πi p / N) - 1| < 1`, has weight above `q`, the
products `B_i B_j ψ`, which are invariant under `U`, have small overlap with any fixed vector, and
the first alternative holds. If a mode `f` of small momentum has weight above `q`, its powers
`f², f⁴, …, f^{2M}` have different momenta, hence are orthogonal, and the second holds.

## Main definitions

* `LGT.Winding.TwistedOrbit`, `LGT.Winding.WindowTest`.

## Main results

* `LGT.Winding.TwistedOrbit.product_count_of_inner_bound`, `LGT.Winding.TwistedOrbit.power_count`:
  the two cases.
* `LGT.Winding.TwistedOrbit.count`: the alternative above.
-/

open Finset AddChar
open scoped InnerProductSpace BigOperators

noncomputable section

namespace LGT.Winding

variable {L N : ℕ} [NeZero N] {Ω ι J : Type*} [Fintype Ω] [Fintype ι] [Fintype J]
  {ψ : EuclideanSpace ℂ Ω} {T : Equiv.Perm Ω} {U : Ω → Ω}
  {B : ZMod N → Ω → ℂ} {τ : ι → Ω → Ω}
  {v : J → EuclideanSpace ℂ Ω} {b r e e' s d q u R : ℝ} {M : ℕ}

/-- A unit vector `ψ` invariant under the translation `T`, with `T^L` the global flip `U`, and a
family `B_j` of functions bounded by one, odd under `U` and permuted by `T`, with the bounds `r`,
`e`, `e'`, `s` and `d` listed in the fields. The period `N` of the index `j` need not be the order
of `T`. -/
structure TwistedOrbit (ψ : EuclideanSpace ℂ Ω) (T : Equiv.Perm Ω) (U : Ω → Ω)
    (B : ZMod N → Ω → ℂ) (τ : ι → Ω → Ω) (L : ℕ) (r e e' s d : ℝ) : Prop where
  /-- The vector `ψ` is normalized. -/
  unit : ‖ψ‖ = 1
  /-- The translation `T` leaves `ψ` invariant. -/
  invariant : ∀ x, ψ (T x) = ψ x
  /-- The `L`-th power of the translation is the global flip. -/
  twist : ∀ x, T^[L] x = U x
  /-- The translation maps `B_j` to `B_{j+1}`. -/
  translate : ∀ j x, B j (T x) = B (j + 1) x
  /-- Every `B_j` changes sign under the global flip. -/
  odd : ∀ j x, B j (U x) = - B j x
  /-- Every `B_j` is bounded by one. -/
  bounded : ∀ j x, ‖B j x‖ ≤ 1
  /-- The second moment of the order parameter is at least `d`. -/
  ordered : d ≤ ‖trial ψ (B 0)‖ ^ 2
  /-- Neighbouring translates differ by at most `s`. -/
  step : ∀ j x, ‖B (j + 1) x - B j x‖ ≤ s
  /-- Every flip is an involution. -/
  flips : ∀ a, Function.Involutive (τ a)
  /-- Amplitudes of `ψ` at configurations that differ by one flip have quotient at most `r`. -/
  ratio : ∀ a x, ‖ψ (τ a x)‖ ≤ r * ‖ψ x‖
  /-- The squared changes of each translate under all single flips add up to at most `e`. -/
  variation : ∀ j x, ∑ a, ‖B j (τ a x) - B j x‖ ^ 2 ≤ e
  /-- The same for the change averaged over the translates, with the bound `e'`. -/
  average_variation : ∀ x, ∑ a, (𝔼 j, ‖B j (τ a x) - B j x‖) ^ 2 ≤ e'

/-- An orthonormal family `v` such that every function `f` invariant under `U` satisfies
`u (‖f ψ‖² - ∑_i |⟨v_i, f ψ⟩|²) ≤ b flipForm ψ τ f`. By the spectral theorem this holds if `v` is
an orthonormal basis of the spectral subspace of a Hamiltonian, restricted to the vectors
invariant under `U`, for energies up to `u` above the ground state. -/
structure WindowTest (ψ : EuclideanSpace ℂ Ω) (U : Ω → Ω) (τ : ι → Ω → Ω)
    (b u : ℝ) (v : J → EuclideanSpace ℂ Ω) : Prop where
  /-- The family is orthonormal. -/
  orthonormal : Orthonormal ℂ v
  /-- For functions invariant under the global flip, the part of `f ψ` orthogonal to the family is
  bounded by the form `flipForm`. -/
  lower : ∀ f : Ω → ℂ, (∀ x, f (U x) = f x) →
    u * (‖trial ψ f‖ ^ 2 - ∑ i, ‖⟪v i, trial ψ f⟫_ℂ‖ ^ 2) ≤ b * flipForm ψ τ f

/-- Let `w_1, …, w_M` be nonzero orthogonal vectors and `v_i`, `i ∈ J`, unit vectors with
`‖w‖² ≤ 2 ∑_i |⟨v_i, w⟩|²` for each `w = w_j`. Then `M ≤ 2 |J|`. -/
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

/-- Every translate `B_j` of the order parameter has second moment at least `d`. -/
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

/-- The bound from products of two translates. Let the `B_i`, `i` in a finite set, be odd and
bounded by one with `‖B_i ψ‖² ≥ d`, let the energy of the products satisfy `4 b r e ≤ u d²/2`, and
suppose that the mean over `i` of `|⟨y, B_i ψ⟩|²` is at most `q ‖y‖²` plus `R²` times a mean
squared difference, for every `y`, with `(R s)² ≤ d²/4`. Then `d² ≤ 4 |J| q`. -/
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

/-- If the mode of momentum `p` does not vanish on `ψ`, then `exp (2πi p / N)^L = -1`. -/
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
/-- If the mode `f` of momentum `p` has `‖f ψ‖² ≥ q` and `8 b r e' M² ≤ u q / 2`, then for
`1 ≤ t ≤ M` at least half of the squared norm of `f^{2t} ψ` is carried by the span of the family
`v`. -/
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

/-- The bound from powers of one mode. Suppose that a mode of momentum `p` with
`R |exp (2πi p / N) - 1| < 1` has weight greater than `q`, that `8 b r e' M² ≤ u q / 2`, and that
every divisor `k > 2R` of `L` with odd cofactor satisfies `M ≤ k`. Then `M ≤ 2 |J|`. -/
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
/-- **Counting the states in a window.** Let `(R s)² ≤ d²/4`, `4 b r e ≤ u d²/2` and
`8 b r e' M² ≤ u q / 2`, and let every divisor `k > 2R` of `L` with odd cofactor satisfy `M ≤ k`.
Then `d² ≤ 4 |J| q` or `M ≤ 2 |J|`. The number of configurations does not enter. -/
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
