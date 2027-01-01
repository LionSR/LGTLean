/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InfiniteVolumeRegister
import LGTLean.Net.Leakage.DigitalSimulation

/-!
# The size of the register for potentials of finite range

An infinite system with on-site energies `E_x`, unbounded, and a potential `Φ` of finite range and
bounded strength evolves a local observable for the time `t`. This file bounds the size of the
finite register that reproduces the evolution (`LGTLean.Net.InfiniteVolumeRegister`) by the time
and the accuracy.

* `ManyBody.IsFiniteRange Φ ρ s q χ K`: the total norm of the terms at a site is at most `χ`, a term
  acts on at most `q` sites with distances `ρ` that differ by at most `s`, and
  `Σ_x 2^{-ρ(x)} ≤ K`. Such a potential has a dynamics
  (`ManyBody.IsFiniteRange.isDecayingPotential`).
* `ManyBody.IsFiniteRange.norm_inner_dynamics_sub_register_le`: for an observable at distance at
  most `r`, the register with the sites of the ball of radius `R` and `m` heights more than the
  initial states has the error `ManyBody.registerError`.
* `ManyBody.registerError_le`: the error is at most `ε` for all times up to `T` if `R` is larger
  than a linear function of `χT`, `r` and `log(1 + T/ε)`, and `m + 1` larger than `e² χT` and
  `log(8n/ε)`, `n` the number of sites of the ball.

The on-site energies do not enter, and neither does the number of sites of the system, which is
infinite. The weight of the Lieb–Robinson bound is `4^{r - ρ(x)}`.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp Nat

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} [DecidableEq 𝔼]

/-- **The error of the register** of `n` sites, the ball of radius `R`, and heights at most `k + m`:
`2 |t| e^{2·4^s q χ |t|} 4^r 2^s χ K 2^{-R}` for the sites outside the ball, and
`2 ManyBody.cutoffError n (χ|t|) m` for the heights larger than `k + m`. -/
def registerError (n s q : ℕ) (χ K : ℝ) (r R m : ℕ) (t : ℝ) : ℝ :=
  2 * |t| * Real.exp (2 * (4 ^ s * q * χ) * |t|) * (4 ^ r * 2 ^ s * (χ * K) * (1 / 2) ^ R) +
    2 * cutoffError n (χ * |t|) m

/-- **The size of the register for an accuracy `ε` up to the time `T`**: the radius
`R ≥ (2·4^s q χ T + log(1 + 4·4^r 2^s χ K T / ε)) / log 2` and the cutoff
`m + 1 ≥ e² χ T`, `m + 1 ≥ log(8 n / ε)`, `n` the number of sites of the ball, suffice. -/
theorem registerError_le {n s q : ℕ} {χ K : ℝ} (hχ : 0 ≤ χ) (hK : 0 ≤ K) {r R m : ℕ} {T ε : ℝ}
    (hε : 0 < ε)
    (hR : 2 * (4 ^ s * q * χ) * T + Real.log (1 + 4 * (4 ^ r * 2 ^ s * (χ * K)) * T / ε) ≤
      R * Real.log 2)
    (hm : Real.exp 2 * (χ * T) ≤ m + 1) (hm' : Real.log (8 * n / ε) ≤ m + 1)
    {t : ℝ} (ht : |t| ≤ T) :
    registerError n s q χ K r R m t ≤ ε := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set v := 2 * (4 ^ s * q * χ) with hv
  have hv0 : 0 ≤ v := by positivity
  set A := 4 ^ r * 2 ^ s * (χ * K) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpow : ((1 : ℝ) / 2) ^ R = Real.exp (-(R * Real.log 2)) := by
    rw [one_div, inv_pow, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]
  have h1 : 2 * |t| * Real.exp (v * |t|) * (A * (1 / 2) ^ R) ≤ ε / 2 := by
    have h2 : (1 / 2 : ℝ) ^ R ≤ Real.exp (-(v * T)) * (1 + 4 * A * T / ε)⁻¹ := by
      rw [hpow, ← Real.exp_log (by positivity : 0 < 1 + 4 * A * T / ε), ← Real.exp_neg,
        ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ 2 * T * Real.exp (v * T) * (A * (Real.exp (-(v * T)) * (1 + 4 * A * T / ε)⁻¹)) := by
          gcongr
      _ = 2 * T * A * (1 + 4 * A * T / ε)⁻¹ := by
          rw [show 2 * T * Real.exp (v * T) * (A * (Real.exp (-(v * T)) * (1 + 4 * A * T / ε)⁻¹)) =
            Real.exp (v * T) * Real.exp (-(v * T)) * (2 * T * A * (1 + 4 * A * T / ε)⁻¹) by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ ε / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have : ε / 2 * (4 * A * T / ε) = 2 * T * A := by field_simp; ring
          nlinarith
  have h3 : 2 * cutoffError n (χ * |t|) m ≤ ε / 2 := by
    have h5 : Real.exp 2 * (χ * |t|) ≤ Real.exp 2 * (χ * T) := by gcongr
    have h6 := truncation_bound_le (y := χ * |t|) (by positivity) (half_pos hε) n (h5.trans hm)
      (by rwa [show 4 * (n : ℝ) / (ε / 2) = 8 * n / ε by field_simp; ring])
    rw [cutoffError]
    linarith
  rw [registerError]
  linarith

/-- **A potential of finite range on an infinite set of sites.** The function `ρ` is a distance from
some place; the terms are self-adjoint and local, their total norm at every site is at most `χ`, a
term that does not vanish acts on at most `q` sites with values of `ρ` that differ by at most `s`,
and `Σ_x 2^{-ρ(x)} ≤ K`. -/
structure IsFiniteRange (Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ρ : 𝔼 → ℕ) (s q : ℕ)
    (χ K : ℝ) : Prop where
  /-- The terms are self-adjoint. -/
  star_eq : star Φ = Φ
  /-- The terms are local. -/
  isLocal : Potential.IsLocal (configNet 𝔼 κ) Φ
  /-- The strength is nonnegative. -/
  strength_nonneg : 0 ≤ χ
  /-- The strength at a site. -/
  sum_le : ∀ (Λ : Finset 𝔼) (x : 𝔼), ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ ≤ χ
  /-- The number of sites of a term. -/
  card_le : ∀ Z, Φ Z ≠ 0 → Z.card ≤ q
  /-- The extension of a term. -/
  range : ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, ρ x ≤ ρ y + s
  /-- The growth of the balls. -/
  sum_weight_le : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x ≤ K

namespace IsFiniteRange

variable {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ}
  (h : IsFiniteRange Φ ρ s q χ K)
include h

theorem growth_nonneg : 0 ≤ K := by simpa using h.sum_weight_le ∅

/-- The balls are finite. -/
theorem finite_ball (R : ℕ) : {x | ρ x ≤ R}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (K * 2 ^ R)
  obtain ⟨t, ht, hcard⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq n
  have h1 := h.sum_weight_le t
  have h2 : (n : ℝ) * (1 / 2) ^ R ≤ ∑ x ∈ t, (1 / 2 : ℝ) ^ ρ x := by
    rw [← hcard, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (ht hx)
  have h3 : (n : ℝ) ≤ K * 2 ^ R := by
    have h4 : (n : ℝ) = n * (1 / 2) ^ R * 2 ^ R := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)
  exact absurd h3 (not_le.2 hn)

/-- The sites at distance at most `R`. -/
def ball (R : ℕ) : Finset 𝔼 := (h.finite_ball R).toFinset

theorem mem_ball {R : ℕ} {x : 𝔼} : x ∈ h.ball R ↔ ρ x ≤ R := by simp [ball]

/-- The number of sites of a ball. -/
theorem card_ball_le (R : ℕ) : ((h.ball R).card : ℝ) ≤ K * 2 ^ R := by
  have h2 : ((h.ball R).card : ℝ) * (1 / 2) ^ R ≤ ∑ x ∈ h.ball R, (1 / 2 : ℝ) ^ ρ x := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (h.mem_ball.1 hx)
  have h4 : ((h.ball R).card : ℝ) = (h.ball R).card * (1 / 2) ^ R * 2 ^ R := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [h4]
  exact mul_le_mul_of_nonneg_right (h2.trans (h.sum_weight_le _)) (by positivity)

omit [DecidableEq 𝔼] h in
/-- The weight `4^{r - ρ(x)}`, at least one for `ρ(x) ≤ r`. -/
private theorem weight_eq (r : ℕ) (x : 𝔼) :
    (4 : ℝ) ^ r * (1 / 4) ^ ρ x = 4 ^ r * ((1 / 2) ^ ρ x * (1 / 2) ^ ρ x) := by
  rw [← mul_pow]; norm_num

/-- The condition of the Lieb–Robinson bound, with `J = 4^s q χ`. -/
theorem sum_mul_weight_le (r : ℕ) (Λ : Finset 𝔼) (x : 𝔼) :
    ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, (4 : ℝ) ^ r * (1 / 4) ^ ρ y ≤
      4 ^ s * q * χ * (4 ^ r * (1 / 4) ^ ρ x) := by
  have h1 : ∀ Y ∈ Λ.powerset.filter fun Y ↦ x ∈ Y,
      ‖Φ Y‖ * ∑ y ∈ Y, (4 : ℝ) ^ r * (1 / 4) ^ ρ y ≤
        ‖Φ Y‖ * (4 ^ s * q * (4 ^ r * (1 / 4) ^ ρ x)) := fun Y hY ↦ by
    by_cases h0 : Φ Y = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 : ∀ y ∈ Y, (4 : ℝ) ^ r * (1 / 4) ^ ρ y ≤ 4 ^ s * (4 ^ r * (1 / 4) ^ ρ x) :=
      fun y hy ↦ by
        have h3 := h.range Y h0 x (Finset.mem_filter.1 hY).2 y hy
        have h4 : ((1 : ℝ) / 4) ^ ρ y ≤ 4 ^ s * (1 / 4) ^ ρ x := by
          have h5 : ((1 : ℝ) / 4) ^ ρ y = 4 ^ s * (1 / 4) ^ (ρ y + s) := by
            rw [pow_add, mul_comm ((1 / 4 : ℝ) ^ ρ y), ← mul_assoc, ← mul_pow]; norm_num
          rw [h5]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3)
            (by positivity)
        calc _ ≤ (4 : ℝ) ^ r * (4 ^ s * (1 / 4) ^ ρ x) := by gcongr
          _ = _ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ (q : ℝ) * (4 ^ s * (4 ^ r * (1 / 4) ^ ρ x)) := by
          gcongr
          exact_mod_cast h.card_le Y h0
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  calc _ ≤ χ * (4 ^ s * q * (4 ^ r * (1 / 4) ^ ρ x)) := by
        gcongr
        exact h.sum_le Λ x
    _ = _ := by ring

/-- A sum over regions, site by site. -/
theorem sum_norm_mul_sum_le (𝒵 : Finset (Finset 𝔼)) :
    ∑ Z ∈ 𝒵, ‖Φ Z‖ * ∑ x ∈ Z, (1 / 2 : ℝ) ^ ρ x ≤ χ * K := by
  set Λ := 𝒵.sup id with hΛ
  have hsub : ∀ Z ∈ 𝒵, Z ⊆ Λ := fun Z hZ ↦ Finset.le_sup (f := id) hZ
  have h1 : ∑ Z ∈ 𝒵, ‖Φ Z‖ * ∑ x ∈ Z, (1 / 2 : ℝ) ^ ρ x =
      ∑ x ∈ Λ, (∑ Z ∈ 𝒵 with x ∈ Z, ‖Φ Z‖) * (1 / 2 : ℝ) ^ ρ x := by
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm' (t' := Λ) (s' := fun x ↦ 𝒵.filter fun Z ↦ x ∈ Z) (fun Z x ↦ by
      simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨⟨hx.1, hx.2⟩, hsub Z hx.1 hx.2⟩, fun hx ↦ hx.1⟩)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun Z _ ↦ by split_ifs <;> simp
  rw [h1]
  have h2 : ∀ x, ∑ Z ∈ 𝒵 with x ∈ Z, ‖Φ Z‖ ≤ χ := fun x ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ fun Z hZ ↦
      Finset.mem_powerset.2 (hsub Z hZ)) fun _ _ _ ↦ norm_nonneg _).trans (h.sum_le Λ x)
  calc _ ≤ ∑ x ∈ Λ, χ * (1 / 2 : ℝ) ^ ρ x := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (h2 x) (by positivity)
    _ = χ * ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.sum_weight_le Λ) h.strength_nonneg

/-- **The terms that are not in a ball** have a small weight. -/
theorem sum_not_subset_ball_le (r R : ℕ) (Λ' : Finset 𝔼) :
    ∑ Z ∈ Λ'.powerset \ (h.ball R).powerset, ‖Φ Z‖ * ∑ x ∈ Z, (4 : ℝ) ^ r * (1 / 4) ^ ρ x ≤
      4 ^ r * 2 ^ s * (χ * K) * (1 / 2) ^ R := by
  have h1 : ∀ Z ∈ Λ'.powerset \ (h.ball R).powerset,
      ‖Φ Z‖ * ∑ x ∈ Z, (4 : ℝ) ^ r * (1 / 4) ^ ρ x ≤
        4 ^ r * 2 ^ s * (1 / 2) ^ R * (‖Φ Z‖ * ∑ x ∈ Z, (1 / 2 : ℝ) ^ ρ x) := fun Z hZ ↦ by
    by_cases h0 : Φ Z = 0
    · simp [h0]
    obtain ⟨y, hy, hyR⟩ := Finset.not_subset.1
      (fun h' ↦ (Finset.mem_sdiff.1 hZ).2 (Finset.mem_powerset.2 h'))
    rw [h.mem_ball, not_le] at hyR
    have h2 : ∀ x ∈ Z, (4 : ℝ) ^ r * (1 / 4) ^ ρ x ≤
        4 ^ r * 2 ^ s * (1 / 2) ^ R * (1 / 2) ^ ρ x := fun x hx ↦ by
      have h3 : R ≤ ρ x + s := hyR.le.trans (h.range Z h0 y hy x hx)
      have h4 : ((1 : ℝ) / 2) ^ ρ x ≤ 2 ^ s * (1 / 2) ^ R := by
        have h5 : ((1 : ℝ) / 2) ^ ρ x = 2 ^ s * (1 / 2) ^ (ρ x + s) := by
          rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ ρ x), ← mul_assoc, ← mul_pow]; norm_num
        rw [h5]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3)
          (by positivity)
      rw [weight_eq]
      calc _ ≤ (4 : ℝ) ^ r * (2 ^ s * (1 / 2) ^ R * (1 / 2) ^ ρ x) := by gcongr
        _ = _ := by ring
    calc _ ≤ ‖Φ Z‖ * ∑ x ∈ Z, 4 ^ r * 2 ^ s * (1 / 2) ^ R * (1 / 2 : ℝ) ^ ρ x := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ 4 ^ r * 2 ^ s * (1 / 2) ^ R * (χ * K) := by
        gcongr
        exact h.sum_norm_mul_sum_le _
    _ = _ := by ring

omit [DecidableEq 𝔼] h in
theorem one_le_weight {r : ℕ} {x : 𝔼} (hx : ρ x ≤ r) : (1 : ℝ) ≤ 4 ^ r * (1 / 4) ^ ρ x := by
  have h1 : (4 : ℝ) ^ r * (1 / 4) ^ r = 1 := by rw [← mul_pow]; norm_num
  have h2 : (1 / 4 : ℝ) ^ r ≤ (1 / 4) ^ ρ x := pow_le_pow_of_le_one (by norm_num) (by norm_num) hx
  calc (1 : ℝ) = 4 ^ r * (1 / 4) ^ r := h1.symm
    _ ≤ _ := by gcongr

/-- **A potential of finite range is a decaying potential**, so that the infinite system has a
dynamics. -/
theorem isDecayingPotential : IsDecayingPotential Φ where
  star_eq := h.star_eq
  isLocal := h.isLocal
  exists_weight S₀ := by
    have hχ := h.strength_nonneg
    refine ⟨fun x ↦ 4 ^ S₀.sup ρ * (1 / 4) ^ ρ x, 4 ^ s * q * χ, fun x ↦ by positivity,
      by positivity, fun x hx ↦ one_le_weight (Finset.le_sup hx),
      fun Λ x ↦ ?_, ?_⟩
    · convert h.sum_mul_weight_le (S₀.sup ρ) Λ x
    refine summable_of_sum_le (c := 4 ^ S₀.sup ρ * (χ * K)) (fun Z ↦ by positivity) fun 𝒵 ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_norm_mul_sum_le 𝒵) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    calc _ ≤ ‖Φ Z‖ * ∑ x ∈ Z, 4 ^ S₀.sup ρ * (1 / 2 : ℝ) ^ ρ x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring

/-- **The dynamics of the infinite system on the ball of radius `R`.** For an observable `X` on
sites with `ρ ≤ r ≤ R` and states of height at most `k` in the ball, the register with the sites of
the ball and the heights at most `k + m` reproduces the matrix elements of `τ_t(X)` up to
`ManyBody.registerError ‖X‖`. -/
theorem norm_inner_dynamics_sub_register_le {f : 𝔼 → κ → ℕ} (hf : IsHeightStep f Φ)
    (E : 𝔼 → κ → ℝ) {S₀ : Finset 𝔼} {r R : ℕ} (hS : ∀ x ∈ S₀, ρ x ≤ r) (hrR : r ≤ R)
    {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) {k : ℕ}
    {ψ ψ' : ConfigL2 𝔼 κ} (hψ : ψ ∈ registerSpace f (h.ball R) k)
    (hψ' : ψ' ∈ registerSpace f (h.ball R) k) (m : ℕ) (t : ℝ) :
    ‖⟪ψ, (h.isDecayingPotential.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ'⟫_ℂ -
        ⟪registerFlow f E h.star_eq (h.ball R) (k + m) t ψ, (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (registerFlow f E h.star_eq (h.ball R) (k + m) t ψ')⟫_ℂ‖ ≤
      registerError (h.ball R).card s q χ K r R m t *
        ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * ‖ψ‖ * ‖ψ'‖ :=
  have hχ := h.strength_nonneg
  h.isDecayingPotential.norm_inner_dynamics_sub_register_le E hf hχ
    (fun x _ ↦ h.sum_le _ x) (fun x ↦ by positivity) (by positivity)
    (h.sum_mul_weight_le r (h.ball R)) (fun x hx ↦ one_le_weight (hS x hx))
    (fun x hx ↦ h.mem_ball.2 ((hS x hx).trans hrR))
    (fun Λ' _ ↦ h.sum_not_subset_ball_le r R Λ') hX hψ hψ' m t

end IsFiniteRange

/-- The part of `ManyBody.registerError` of the sites outside the ball of radius `R`. -/
def tailError (s q : ℕ) (χ K : ℝ) (r R : ℕ) (t : ℝ) : ℝ :=
  2 * |t| * Real.exp (2 * (4 ^ s * q * χ) * |t|) * (4 ^ r * 2 ^ s * (χ * K) * (1 / 2) ^ R)

namespace IsFiniteRange

variable {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ}
  (h : IsFiniteRange Φ ρ s q χ K) {Λ : Finset 𝔼} {r R : ℕ}
include h

/-- The terms that are not in a region that contains a ball have a small weight. -/
theorem sum_not_subset_le_of_ball_subset (hΛ : h.ball R ⊆ Λ) (Λ' : Finset 𝔼) :
    ∑ Z ∈ Λ'.powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, (4 : ℝ) ^ r * (1 / 4) ^ ρ x ≤
      4 ^ r * 2 ^ s * (χ * K) * (1 / 2) ^ R :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff subset_rfl
    (Finset.powerset_mono.2 hΛ)) fun _ _ _ ↦ by positivity).trans (h.sum_not_subset_ball_le r R Λ')

/-- **The dynamics of the infinite system in a region that contains the ball of radius `R`**, for an
observable `X` on sites with `ρ ≤ r ≤ R`. -/
theorem norm_dynamics_sub_conj_le (E : 𝔼 → κ → ℝ) (hΛ : h.ball R ⊆ Λ) {S₀ : Finset 𝔼}
    (hS : ∀ x ∈ S₀, ρ x ≤ r) (hrR : r ≤ R) {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) (t : ℝ) :
    ‖(h.isDecayingPotential.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) -
        (onSiteFlow E h.star_eq Λ).conj t (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ ≤
      tailError s q χ K r R t * ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ :=
  have hχ := h.strength_nonneg
  h.isDecayingPotential.norm_dynamics_sub_conj_le E (fun x ↦ by positivity) (by positivity)
    (h.sum_mul_weight_le r Λ) (fun x hx ↦ one_le_weight (hS x hx))
    (fun x hx ↦ hΛ (h.mem_ball.2 ((hS x hx).trans hrR)))
    (fun Λ' _ ↦ h.sum_not_subset_le_of_ball_subset hΛ Λ') hX t

/-- **The dynamics of the infinite system on a register** whose sites contain the ball of radius
`R`. -/
theorem norm_inner_dynamics_sub_register_le_of_ball_subset {f : 𝔼 → κ → ℕ} (hf : IsHeightStep f Φ)
    (E : 𝔼 → κ → ℝ) (hΛ : h.ball R ⊆ Λ) {S₀ : Finset 𝔼} (hS : ∀ x ∈ S₀, ρ x ≤ r) (hrR : r ≤ R)
    {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) {k : ℕ}
    {ψ ψ' : ConfigL2 𝔼 κ} (hψ : ψ ∈ registerSpace f Λ k) (hψ' : ψ' ∈ registerSpace f Λ k)
    (m : ℕ) (t : ℝ) :
    ‖⟪ψ, (h.isDecayingPotential.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ'⟫_ℂ -
        ⟪registerFlow f E h.star_eq Λ (k + m) t ψ, (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (registerFlow f E h.star_eq Λ (k + m) t ψ')⟫_ℂ‖ ≤
      (tailError s q χ K r R t + 2 * cutoffError Λ.card (χ * |t|) m) *
        ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * ‖ψ‖ * ‖ψ'‖ :=
  have hχ := h.strength_nonneg
  h.isDecayingPotential.norm_inner_dynamics_sub_register_le E hf hχ
    (fun x _ ↦ h.sum_le _ x) (fun x ↦ by positivity) (by positivity)
    (h.sum_mul_weight_le r Λ) (fun x hx ↦ one_le_weight (hS x hx))
    (fun x hx ↦ hΛ (h.mem_ball.2 ((hS x hx).trans hrR)))
    (fun Λ' _ ↦ h.sum_not_subset_le_of_ball_subset hΛ Λ') hX hψ hψ' m t

end IsFiniteRange

end ManyBody

end
