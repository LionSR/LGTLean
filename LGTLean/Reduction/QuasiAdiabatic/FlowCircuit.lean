/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.GateCircuit
import LGTLean.Reduction.QuasiAdiabatic.LocalFlow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The quasi-adiabatic flow as a circuit

Let `H(s) = W + Σ_v D_v + s Σ_k h_k`, `0 ≤ s ≤ 1`, have the gap `Δ`, as in
`LGTLean/Reduction/QuasiAdiabatic/LocalFlow.lean`.

* `ManyBody.LocalNet.Interaction.exists_gateCircuit` — a circuit of unitary gates on balls that
  carries the spectral subspace of `H(0)` into the one of `H(1)`, with an explicit error for every
  width of the filter, radius of the generators and radius of the gates.
* `ManyBody.LocalNet.Interaction.exists_gateCircuit_of_growth` — these parameters chosen: for every
  `ℓ ≥ 1` the error is at most `3 |K| e^{-ℓ}`, `|K|` the number of terms, for gates of the range
  `ManyBody.LocalNet.Interaction.flowRange`, which depends on `ℓ` and on the growth of the balls and
  not on the size of the system.

The gates commute with everything that commutes with all `D_v` and `h_k`. The constants are not
optimized.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Finset
open scoped NNReal

noncomputable section

namespace ManyBody

namespace LocalNet

namespace Interaction

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
  [DecidableEq K] {𝔄 : LocalNet ℂ V 𝒜} {S : K → Finset V} {D : V → 𝒜} {Φ : 𝔄.Interaction S}
  {n q : ℕ} {J Δ : ℝ} {E : ℝ → ℝ} {W : 𝒜}

omit [Fintype V] in
/-- The local generators are a family of local generators in the sense of
`ManyBody.LocalNet.IsLocalFamily`, on the balls of radius `R` and with the bound `σ J`. -/
theorem isLocalFamily_localGenerator (hΦ : Φ.IsUniform n q J) (hD : ∀ v, D v ∈ 𝔄.region {v})
    (hDs : ∀ v, IsSelfAdjoint (D v)) (hcl : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜)) (σ : ℝ≥0) (R : ℕ) :
    IsLocalFamily 𝔄 (fun k ↦ ballRegion S (S k) R) (Φ.localGenerator D σ R) (σ * J) where
  mem k s _ := localGenerator_mem hΦ.isSelfAdjoint_term hD hDs hcl σ R k s
  isSelfAdjoint k s _ := isSelfAdjoint_localGenerator hΦ.isSelfAdjoint_term hDs σ R k s
  continuousOn k := (continuous_localGenerator hΦ hDs σ R k).continuousOn
  bound_nonneg := mul_nonneg σ.property hΦ.bound_nonneg
  norm_le k s _ := (norm_localGenerator_le hΦ.isSelfAdjoint_term hDs σ R k s).trans
    (mul_le_mul_of_nonneg_left (hΦ.norm_term_le k) σ.property)

/-- **The flow as a circuit.** Let `H(s) = W + Σ_v D_v + s Σ_k h_k` have the gap `Δ` for
`0 ≤ s ≤ 1`, where the `h_k` are of finite range and `W`, for instance an energy for the violation
of a conservation law, commutes with all `D_v` and `h_k`. For every width `σ` of the filter, every
radius `R` of the local generators, every radius `r` of the gates and every `y > 0` there is a
circuit `C` of range `ρ = (2 R + 1)(r + 1)` with the following properties.

* Its depth is `m + 1`, if every ball of radius `ρ` meets at most `m` of these balls.
* Its gates commute with everything that commutes with all `D_v` and `h_k`.
* On the spectral subspace of the least point of `H(0)` it agrees with a unitary that carries
  this subspace into the one of `H(1)`, up to an error that is linear in the number of terms:

`|K| ((J/Δ) e^{-Δ² σ² / 2} + 4 a J² / y² (2 a² J / y)^R e^{y² σ² / 2}
  + 2 σ J b (2 b² σ J)^r / (r+1)!)`,
`a = q n`,

`b` a bound of the number of balls of radius `R` that meet a given one. -/
theorem exists_gateCircuit (hΦ : Φ.IsUniform n q J) (hD : ∀ v, D v ∈ 𝔄.region {v})
    (hDs : ∀ v, IsSelfAdjoint (D v)) (hcl : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜))
    (hst : ∀ Y, ∀ A ∈ 𝔄.region Y, star A ∈ 𝔄.region Y)
    (hWD : ∀ v, Commute W (D v)) (hWΦ : ∀ k, Commute W (Φ.term k))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasGapAbove (W + Φ.pathHamiltonian D s) (E s) Δ) (σ : ℝ≥0)
    {R r b m : ℕ}
    (hb : ∀ k, (univ.filter fun l ↦
      ¬Disjoint (ballRegion S (S k) R) (ballRegion S (S l) R)).card ≤ b)
    (hm : ∀ k, (univ.filter fun l ↦ ¬Disjoint (ballRegion S (S k) ((2 * R + 1) * (r + 1)))
      (ballRegion S (S l) ((2 * R + 1) * (r + 1)))).card ≤ m) {y : ℝ} (hy : 0 < y) :
    ∃ C : GateCircuit 𝔄 S ((2 * R + 1) * (r + 1)), C.depth = m + 1 ∧
      (∀ B, (∀ v, Commute B (D v)) → (∀ k, Commute B (Φ.term k)) → ∀ k, Commute B (C.gate k)) ∧
        ∃ Y ∈ unitary 𝒜, Y * gapProjection (W + Φ.pathHamiltonian D 0) (E 0) =
            gapProjection (W + Φ.pathHamiltonian D 1) (E 1) * Y ∧
          ‖(C.op - Y) * gapProjection (W + Φ.pathHamiltonian D 0) (E 0)‖ ≤
            Fintype.card K * (J / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) +
              4 * (q * n) * J ^ 2 / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
                Real.exp ((y * σ) ^ 2 / 2) +
              2 * (σ * J) * b * ((2 * (b ^ 2 * (σ * J))) ^ r / (r + 1).factorial)) := by
  have hΦs := hΦ.isSelfAdjoint_term
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfam := isLocalFamily_localGenerator hΦ hD hDs hcl σ R
  obtain ⟨U, hU⟩ := exists_isPropagator (K := fun s ↦ ∑ k, Φ.termGenerator D σ k s)
    (continuous_finsetSum _ fun k _ ↦ continuous_termGenerator hΦs hDs σ k).continuousOn
  have hU' := hfam.isPropagator univ
  have hnear : ∀ j, (near (fun k ↦ ballRegion S (S k) R) j).card ≤ b := fun j ↦
    (card_le_card fun l hl ↦ mem_filter.2 ⟨mem_univ l, mem_near.1 hl⟩).trans (hb j)
  obtain ⟨C, hC1, hC2, hC3⟩ := hfam.exists_gateCircuit (S := S) hcl hst hnear
    (fun k ↦ ballRegion_ballRegion_subset k r) hm hU'
  obtain ⟨Y, hY, hYP, hYU⟩ := exists_unitary_intertwining hΦ hDs hWD hWΦ hgap hU h1I
  refine ⟨C, hC1, fun B hBD hBΦ ↦ hC2 B fun k s _ ↦
    commute_localGenerator hΦs hDs hBD hBΦ σ R k s, Y, hY, hYP, ?_⟩
  have h1 := norm_propagator_sub_local_le hΦ hD hDs hU hU' h1I hy
  rw [mul_one] at h1 hYU
  set P := gapProjection (W + Φ.pathHamiltonian D 0) (E 0)
  have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le _
    (hgap 0 ⟨le_rfl, zero_le_one⟩).isStarProjection_gapProjection
  have h2 : ‖C.op - U 1‖ ≤ Fintype.card K * (2 * (σ * J) * b *
      ((2 * (b ^ 2 * (σ * J))) ^ r / (r + 1).factorial)) + Fintype.card K *
        (4 * (q * n) * J ^ 2 / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
          Real.exp ((y * σ) ^ 2 / 2)) := by
    rw [norm_sub_rev] at hC3 h1
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hC3 h1)
  calc ‖(C.op - Y) * P‖ = ‖(C.op - U 1) * P + (U 1 - Y) * P‖ := by
        rw [← add_mul, sub_add_sub_cancel]
    _ ≤ ‖C.op - U 1‖ * 1 + ‖(U 1 - Y) * P‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hP (norm_nonneg _))) le_rfl)
    _ ≤ _ := by
        rw [mul_one]
        refine (add_le_add h2 hYU).trans (le_of_eq ?_)
        ring

/-! ### The choice of the parameters -/

/-- **The range of the gates** for the accuracy `|K| e^{-ℓ}`, if `2 e a² J ≤ √κ Δ` and at most
`g(R)` balls of radius `R` meet a given one: `(2 R + 1)(21 g(R)² ℓ + 1)` with `R = (κ + 1) ℓ`. -/
def flowRange (κ : ℕ) (g : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  (2 * ((κ + 1) * ℓ) + 1) * (21 * g ((κ + 1) * ℓ) ^ 2 * ℓ + 1)

/-- `A^N / N! ≤ e^{-N}` for `e² A ≤ N`. -/
private theorem pow_div_factorial_le {A : ℝ} (hA : 0 ≤ A) {N : ℕ} (h : Real.exp 2 * A ≤ N) :
    A ^ N / N.factorial ≤ Real.exp (-N) := by
  have h1 := Real.pow_div_factorial_le_exp (Real.exp 2 * A) (by positivity) N
  have h2 : Real.exp (2 * N) * (A ^ N / N.factorial) ≤ Real.exp N := by
    calc _ = (Real.exp 2 * A) ^ N / N.factorial := by
          rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (2 : ℝ)]
          ring
      _ ≤ _ := h1.trans (Real.exp_le_exp.2 h)
  rw [show (-N : ℝ) = N - 2 * N by ring, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h2

private theorem exp_two_mul_sqrt_le : Real.exp 2 * (2 * √2) ≤ 21 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : √2 ≤ 1.41422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h4 : Real.exp 2 ≤ 7.38906 := by
    rw [h1]
    nlinarith [Real.exp_pos 1]
  nlinarith [Real.exp_pos 2, Real.sqrt_nonneg 2]

/-- **The ground states of a gapped path are connected by a circuit.** Let
`H(s) = W + Σ_v D_v + s Σ_k h_k` have the gap `Δ` for `0 ≤ s ≤ 1`, `W` commuting with all `D_v` and
`h_k`, with `‖h_k‖ ≤ J ≤ Δ` and `(2 e a² J)² ≤ κ Δ²`, `a = q n`, and let every ball of radius `R`
meet at most `g(R)` of the balls of radius `R`. For every `ℓ ≥ 1` there is a circuit of range
`ρ = flowRange κ g ℓ` and depth `g(ρ) + 1`, with gates that commute with everything that commutes
with all `D_v` and `h_k`, that carries the ground space of `H(0)` into the ground space of `H(1)` up
to the error `3 |K| e^{-ℓ}`. If `g` grows with a power, the range and the depth grow with a power of
`ℓ`, the logarithm of the number of terms and of the accuracy. -/
theorem exists_gateCircuit_of_growth (hΦ : Φ.IsUniform n q J) (hD : ∀ v, D v ∈ 𝔄.region {v})
    (hDs : ∀ v, IsSelfAdjoint (D v)) (hcl : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜))
    (hst : ∀ Y, ∀ A ∈ 𝔄.region Y, star A ∈ 𝔄.region Y) (hΔ : 0 < Δ)
    (hWD : ∀ v, Commute W (D v)) (hWΦ : ∀ k, Commute W (Φ.term k))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasGapAbove (W + Φ.pathHamiltonian D s) (E s) Δ)
    (hJΔ : J ≤ Δ)
    {κ : ℕ} (hκ1 : 1 ≤ κ) (hκ : (2 * Real.exp 1 * (q * n) ^ 2 * J) ^ 2 ≤ κ * Δ ^ 2) {g : ℕ → ℕ}
    (hg : ∀ R k, (univ.filter fun l ↦
      ¬Disjoint (ballRegion S (S k) R) (ballRegion S (S l) R)).card ≤ g R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : GateCircuit 𝔄 S (flowRange κ g ℓ), C.depth = g (flowRange κ g ℓ) + 1 ∧
      (∀ B, (∀ v, Commute B (D v)) → (∀ k, Commute B (Φ.term k)) → ∀ k, Commute B (C.gate k)) ∧
        ∃ Y ∈ unitary 𝒜, Y * gapProjection (W + Φ.pathHamiltonian D 0) (E 0) =
            gapProjection (W + Φ.pathHamiltonian D 1) (E 1) * Y ∧
          ‖(C.op - Y) * gapProjection (W + Φ.pathHamiltonian D 0) (E 0)‖ ≤
            3 * Fintype.card K * Real.exp (-ℓ) := by
  have hJ := hΦ.bound_nonneg
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ1
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set R := (κ + 1) * ℓ with hR
  set r := 21 * g R ^ 2 * ℓ with hr
  set σ : ℝ≥0 := ⟨√(2 * ℓ) / Δ, by positivity⟩ with hσ
  have hσ' : (σ : ℝ) = √(2 * ℓ) / Δ := rfl
  have hy : 0 < √κ * Δ := by positivity
  obtain ⟨C, h1, h2, Y, h3, h4, h5⟩ := exists_gateCircuit hΦ hD hDs hcl hst hWD hWΦ hgap σ (R := R)
    (r := r) (hg R) (hg ((2 * R + 1) * (r + 1))) hy
  refine ⟨C, h1, h2, Y, h3, h4, h5.trans ?_⟩
  have hs : √(2 * ℓ) ^ 2 = 2 * ℓ := Real.sq_sqrt (by positivity)
  -- the error of the filter
  have e1 : J / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) ≤ Real.exp (-ℓ) := by
    have h6 : -(Δ * σ) ^ 2 / 2 = -(ℓ : ℝ) := by
      rw [hσ', mul_div_cancel₀ _ hΔ.ne', hs]
      ring
    rw [h6]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hΔ).2 hJΔ)
  -- the error of the localization
  have e2 : 4 * (q * n) * J ^ 2 / (√κ * Δ) ^ 2 * (2 * (q * n) ^ 2 * J / (√κ * Δ)) ^ R *
      Real.exp ((√κ * Δ * σ) ^ 2 / 2) ≤ Real.exp (-ℓ) := by
    have h6 : (√κ * Δ * σ) ^ 2 / 2 = κ * ℓ := by
      rw [hσ', mul_assoc, mul_div_cancel₀ _ hΔ.ne', mul_pow, hs, Real.sq_sqrt hκ0.le]
      ring
    have h7 : 2 * Real.exp 1 * (q * n) ^ 2 * J ≤ √κ * Δ := by
      refine le_of_sq_le_sq (hκ.trans_eq ?_) hy.le
      rw [mul_pow, Real.sq_sqrt hκ0.le]
    have h8 : 2 * (q * n) ^ 2 * J / (√κ * Δ) ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hy, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
      linarith
    have h9 : 4 * (q * n) * J ^ 2 / (√κ * Δ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h7 2)
      have h10 : ((q * n : ℕ) : ℝ) ≤ ((q * n : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast Nat.le_self_pow (by norm_num) (q * n)
      have h11 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
      push_cast at h10
      calc 4 * ((q : ℝ) * n) * J ^ 2 ≤ 4 * ((q : ℝ) * n) ^ 4 * J ^ 2 := by gcongr
        _ ≤ Real.exp 1 ^ 2 * (4 * ((q : ℝ) * n) ^ 4 * J ^ 2) :=
            le_mul_of_one_le_left (by positivity) h11
        _ = _ := by ring
    calc _ ≤ 1 * Real.exp (-1) ^ R * Real.exp (κ * ℓ) := by
          rw [h6]
          gcongr
      _ = Real.exp (-ℓ) := by
          rw [one_mul, ← Real.exp_natCast_mul, ← Real.exp_add, hR]
          congr 1
          push_cast
          ring
  -- the error of the gates
  have e3 : 2 * (σ * J) * g R * ((2 * (g R ^ 2 * (σ * J))) ^ r / (r + 1).factorial) ≤
      Real.exp (-ℓ) := by
    rcases Nat.eq_zero_or_pos (g R) with h0 | h0
    · rw [h0]
      simpa using (Real.exp_pos _).le
    have h0' : (1 : ℝ) ≤ g R := by exact_mod_cast h0
    have hw : σ * J ≤ √2 * ℓ := by
      have h6 : √(ℓ : ℝ) ≤ ℓ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      rw [hσ', Real.sqrt_mul zero_le_two]
      calc √2 * √ℓ / Δ * J = √2 * √ℓ * (J / Δ) := by ring
        _ ≤ √2 * ℓ * 1 := by
            have := (div_le_one hΔ).2 hJΔ
            gcongr
        _ = _ := mul_one _
    have hw0 : 0 ≤ σ * J := mul_nonneg σ.property hJ
    have h6 : Real.exp 2 * (2 * (g R ^ 2 * (σ * J))) ≤ (r + 1 : ℕ) := by
      calc _ ≤ Real.exp 2 * (2 * (g R ^ 2 * (√2 * ℓ))) := by gcongr
        _ = Real.exp 2 * (2 * √2) * (g R ^ 2 * ℓ) := by ring
        _ ≤ 21 * (g R ^ 2 * ℓ) := by
            have := exp_two_mul_sqrt_le
            gcongr
        _ ≤ _ := by
            rw [hr]
            push_cast
            linarith
    calc _ ≤ (2 * (g R ^ 2 * (σ * J))) ^ (r + 1) / (r + 1).factorial := by
          rw [pow_succ' _ r, mul_div_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h7 : (g R : ℝ) ≤ g R ^ 2 := le_self_pow₀ h0' two_ne_zero
          calc _ = 2 * (g R * (σ * J)) := by ring
            _ ≤ _ := by gcongr
      _ ≤ Real.exp (-(r + 1 : ℕ)) := pow_div_factorial_le (by positivity) h6
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h7 : ℓ ≤ r + 1 := by
            have : 1 ≤ 21 * g R ^ 2 := by nlinarith [pow_pos h0 2]
            nlinarith
          exact_mod_cast h7
  calc _ ≤ Fintype.card K * (Real.exp (-ℓ) + Real.exp (-ℓ) + Real.exp (-ℓ)) := by gcongr
    _ = _ := by ring

end Interaction

end LocalNet

end ManyBody
