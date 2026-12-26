/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ChargeDecayTorus
import LGTLean.Examples.GaugeInvariantEigenbasis
import LGTLean.Examples.MagneticDeconfinement
import LGTLean.Examples.PhaseConfinement
import LGTLean.Gauge.Lattices.HypercubicTorusConnected
import LGTLean.Models.YangMills.ChargedBasis

/-!
# No deconfinement for `U(N)` in one and two dimensions

Pure `U(N)` gauge theory, `N ≥ 1`, or the theory of another compact group of `N × N` matrices that
contains all phases `e^{i θ} 1`, on the torus `(ℤ/L)^d`, without a cutoff of the links, with

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a > 0`,

for any finite set of loops `p` and magnetic couplings `β_p` of **any size and phase**. At **every**
temperature `T = 1/β₀`, for a static charge at `x` and an anticharge at `y` with the distance `r`:

* `d = 2`: `|Z_{xy}| ≤ N² (r + 1)^{-3 a/(128 N T)} Z`
  (`LGT.YangMills.IsPureThermal.norm_staticPartition_le_two`), so the free energy of the charges is
  at least `(3 a/(128 N)) log (r + 1) - T log N²`
  (`LGT.YangMills.IsPureThermal.le_staticFreeEnergy_two`);
* `d = 1`: `|Z_{xy}| ≤ N² e^{-3 a r/(32 N T)} Z`
  (`LGT.YangMills.IsPureThermal.norm_staticPartition_le_one`).

The bounds are uniform in `L`, and the coefficient of the logarithm does not depend on `T` or on the
magnetic couplings. For `SU(N)`, `N ≥ 2`, `d = 2`, the free energy is bounded at high temperature
(`LGT.YangMills.exists_electric_deconfinement`): the abelian factor makes the difference.

The constants are not optimal. The static charges are in the defining representation, and there is
no matter. With quarks in the defining representation the charges are screened.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

/-! ### A function of the distance -/

/-- **The energy of a function of the distance**: let `δ` change by at most one along a link, and
  let
at most `A k` links have their nearer end at `δ = k`. The function `θ = η Σ_{j < min δ ℓ} g_j` has
`Σ_e (θ_v - θ_w)² ≤ η² Σ_{k < ℓ} A_k g_k²`. -/
theorem sum_sq_profile_le {V E : Type*} [Fintype E] {src dst : E → V} {δ : V → ℕ}
    (hδ : ∀ e, δ (src e) ≤ δ (dst e) + 1 ∧ δ (dst e) ≤ δ (src e) + 1) {A : ℕ → ℝ}
    (hA : ∀ k, ((Finset.univ.filter fun e ↦ min (δ (src e)) (δ (dst e)) = k).card : ℝ) ≤ A k)
    (g : ℕ → ℝ) (η : ℝ) (ℓ : ℕ) :
    ∑ e, (η * ∑ j ∈ Finset.range (min (δ (src e)) ℓ), g j -
        η * ∑ j ∈ Finset.range (min (δ (dst e)) ℓ), g j) ^ 2 ≤
      η ^ 2 * ∑ k ∈ Finset.range ℓ, A k * g k ^ 2 := by
  classical
  set m : E → ℕ := fun e ↦ min (δ (src e)) (δ (dst e)) with hm
  have h1 : ∀ e, (η * ∑ j ∈ Finset.range (min (δ (src e)) ℓ), g j -
      η * ∑ j ∈ Finset.range (min (δ (dst e)) ℓ), g j) ^ 2 ≤
        if m e < ℓ then η ^ 2 * g (m e) ^ 2 else 0 := fun e ↦ by
    have hstep : ∀ p q : ℕ, p ≤ q → q ≤ p + 1 →
        (∑ j ∈ Finset.range (min q ℓ), g j - ∑ j ∈ Finset.range (min p ℓ), g j) ^ 2 ≤
          if p < ℓ then g p ^ 2 else 0 := fun p q hpq hqp ↦ by
      by_cases hp : p < ℓ
      · rw [ite_eq_left hp]
        rcases (by omega : q = p ∨ q = p + 1) with rfl | rfl
        · rw [sub_self]
          simpa using sq_nonneg (g q)
        · rw [min_eq_left hp, min_eq_left hp.le, Finset.sum_range_succ, add_sub_cancel_left]
      · rw [ite_eq_right hp, min_eq_right (by omega), min_eq_right (by omega), sub_self]
        simp
    have h2 : (η * ∑ j ∈ Finset.range (min (δ (src e)) ℓ), g j -
        η * ∑ j ∈ Finset.range (min (δ (dst e)) ℓ), g j) ^ 2 = η ^ 2 *
          (∑ j ∈ Finset.range (min (δ (src e)) ℓ), g j -
            ∑ j ∈ Finset.range (min (δ (dst e)) ℓ), g j) ^ 2 := by ring
    have h3 : (∑ j ∈ Finset.range (min (δ (src e)) ℓ), g j -
        ∑ j ∈ Finset.range (min (δ (dst e)) ℓ), g j) ^ 2 ≤
          if m e < ℓ then g (m e) ^ 2 else 0 := by
      rcases le_total (δ (src e)) (δ (dst e)) with h | h
      · have h4 := hstep _ _ h (hδ e).2
        rw [hm]
        beta_reduce
        rw [min_eq_left h, ← neg_sub, neg_sq]
        exact h4
      · have h4 := hstep _ _ h (hδ e).1
        rw [hm]
        beta_reduce
        rw [min_eq_right h]
        exact h4
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg η)).trans_eq ?_
    split_ifs
    · rfl
    · rw [mul_zero]
  refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  have h2 : ∀ e ∈ Finset.univ.filter (fun e ↦ m e < ℓ), m e ∈ Finset.range ℓ := fun e he ↦
    Finset.mem_range.2 (Finset.mem_filter.1 he).2
  rw [← Finset.sum_fiberwise_of_maps_to h2]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.1 he).2], Finset.sum_const,
    nsmul_eq_mul]
  have h3 : (((Finset.univ.filter fun e ↦ m e < ℓ).filter fun e ↦ m e = k).card : ℝ) ≤ A k :=
    (Nat.cast_le.2 (Finset.card_le_card fun e he ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩)).trans (hA k)
  calc _ ≤ A k * (η ^ 2 * g k ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
  {c₀ : ℝ} {hb : IsLinkBasis μ hD hU T b ev o c₀} {P η : Type*} [Fintype P]
  {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ}

/-- `|y|² = 2 N` for the coefficients `y` of the unit matrix in a colour basis. -/
theorem IsChargedBasis.sum_sq_eq (hq : IsChargedBasis b Q z q) (hT : IsColourBasis T) {y : ι → ℝ}
    (hy : Q = ∑ i, (y i : ℂ) • T i) : ∑ i, y i ^ 2 = 2 * (Fintype.card n : ℝ) := by
  have hv : Q.val = ∑ i, (y i : ℂ) • (T i).val := by
    rw [hy]
    simp
  have h1 : (Q.val * Q.val).trace = (Fintype.card n : ℂ) := by
    rw [hq.one, mul_one, trace_one]
  have h2 : (Q.val * Q.val).trace = ∑ i, (y i : ℂ) ^ 2 * (1 / 2) := by
    rw [hv, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, trace_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ i) h]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, hT.trace_mul, ite_eq_left rfl,
        smul_eq_mul, sq]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, hT.trace_mul,
        ite_eq_right (Ne.symm hj), smul_zero]
  have h3 : ((∑ i, y i ^ 2 : ℝ) : ℂ) = ((2 * (Fintype.card n : ℝ) : ℝ) : ℂ) := by
    rw [h1, ← Finset.sum_mul] at h2
    push_cast
    linear_combination -2 * h2
  exact_mod_cast h3

section Torus

variable [Nonempty n] [μ.IsOpenPosMeasure] {L d : ℕ} [NeZero L]
  {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ} {β : P → ℂ}
  {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z₁ : ℝ}

/-- **The bound of the static charges from a function of the distance.** Let the shells of the torus
have at most `S_k` points, and `K = 2 N / (3 a β₀)`. For all numbers `g_k` and `t`,

`|Z_{xy}| ≤ N² exp (-t Σ_{k < r} g_k + K t² Σ_{k < r} 2 d S_k g_k²) Z`,

`r` the distance of `x` and `y`. -/
theorem IsPureThermal.norm_staticPartition_le_profile
    (h : IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) β β₀ ψ lam p z₁)
    (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)
    (hq : IsChargedBasis b Q z q) (ha : 0 < a) (hβ₀ : 0 < β₀) {S : ℕ → ℕ}
    (hS : ∀ (w : Fin d → ZMod L) k, (Finset.univ.filter fun v ↦ latticeDist w v = k).card ≤ S k)
    (g : ℕ → ℝ) (t : ℝ) (x₀ y₀ : Fin d → ZMod L) :
    ‖staticPartition μ b (hypercubicTorus L d) β₀ ψ lam x₀ y₀‖ ≤ (Fintype.card n : ℝ) ^ 2 *
      Real.exp (-(t * ∑ k ∈ Finset.range (latticeDist x₀ y₀), g k) +
        2 * Fintype.card n / (3 * a * β₀) * (t ^ 2 * ∑ k ∈ Finset.range (latticeDist x₀ y₀),
          (2 * (d * S k) : ℝ) * g k ^ 2)) *
        (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ).re := by
  obtain ⟨y, hy⟩ := hq.exists_real_coeff hT hTh
  have hY := hq.sum_sq_eq hT hy
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨δ, h0, h1, h2, h3⟩ := exists_distance_torus (W := {x₀}) (Finset.singleton_nonempty x₀) hS
  set ℓ := latticeDist x₀ y₀ with hℓ
  have hδy : ℓ ≤ δ y₀ := h1 y₀ ℓ fun w hw ↦ by rw [Finset.mem_singleton.1 hw]
  have hδx : δ x₀ = 0 := h0 x₀ (Finset.mem_singleton_self _)
  set θ : (Fin d → ZMod L) → ℝ := fun v ↦ t * ∑ j ∈ Finset.range (min (δ v) ℓ), g j with hθ
  have h4 := h.norm_staticPartition_le_of_phases hT hTh hinj hq hy hY.symm (by positivity)
    (fun _ ↦ ha) hβ₀ θ x₀ y₀
  have hZ : 0 ≤ (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
      ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ).re := by
    have h5 : 0 ≤ ∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
        ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ :=
      integral_nonneg fun g ↦ h.loopPartition_nonneg hinj hT (fun _ ↦ ha.le) hβ₀ g
    exact (Complex.nonneg_iff.1 h5).1
  refine h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (add_le_add (le_of_eq ?_) ?_)) (by positivity)) hZ)
  · rw [hθ]
    beta_reduce
    rw [hδx, min_eq_right hδy]
    simp
  · have h5 := sum_sq_profile_le h2 (A := fun k ↦ (2 * (d * S k) : ℝ)) (fun k ↦ by
      have h6 := h3 k
      rw [Finset.card_singleton, one_mul] at h6
      exact_mod_cast h6) g t ℓ
    have h6 : ∑ e, 2 * (Fintype.card n : ℝ) * (θ ((hypercubicTorus L d).src e) -
        θ ((hypercubicTorus L d).dst e)) ^ 2 / (3 * a * β₀) =
        2 * Fintype.card n / (3 * a * β₀) * ∑ e, (θ ((hypercubicTorus L d).src e) -
          θ ((hypercubicTorus L d).dst e)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h6]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- **No deconfinement in two dimensions**, at every temperature and every magnetic coupling: for a
gauge group of `N × N` matrices that contains all phases, on the torus `(ℤ/L)²`,
`|Z_{xy}| ≤ N² (r + 1)^{-3 a β₀ / (128 N)} Z` with the distance `r` of `x` and `y`. -/
theorem IsPureThermal.norm_staticPartition_le_two
    {plaq : P → Σ x : Fin 2 → ZMod L, (hypercubicTorus L 2).Path x x}
    {ψ : η → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}
    (h : IsPureThermal hb (hypercubicTorus L 2) plaq (fun _ ↦ a) β β₀ ψ lam p z₁)
    (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)
    (hq : IsChargedBasis b Q z q) (ha : 0 < a) (hβ₀ : 0 < β₀) (x₀ y₀ : Fin 2 → ZMod L) :
    ‖staticPartition μ b (hypercubicTorus L 2) β₀ ψ lam x₀ y₀‖ ≤ (Fintype.card n : ℝ) ^ 2 *
      ((latticeDist x₀ y₀ : ℝ) + 1) ^ (-(3 * a * β₀ / (128 * Fintype.card n))) *
        (∫ g, loopPartition b (hypercubicTorus L 2) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin 2 → ZMod L ↦ μ).re := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set K := 2 * (Fintype.card n : ℝ) / (3 * a * β₀) with hK
  have hK0 : 0 < K := by positivity
  have h1 := h.norm_staticPartition_le_profile hT hTh hinj hq ha hβ₀ (S := fun k ↦ 4 * (k + 1))
    card_shell_two_le (fun k ↦ ((k : ℝ) + 1)⁻¹) (1 / (32 * K)) x₀ y₀
  set r := latticeDist x₀ y₀ with hr
  set H := ∑ k ∈ Finset.range r, ((k : ℝ) + 1)⁻¹ with hH
  have h2 : ∑ k ∈ Finset.range r, (2 * ((2 : ℕ) * (4 * (k + 1) : ℕ)) : ℝ) * ((k : ℝ) + 1)⁻¹ ^ 2 =
      16 * H := by
    rw [hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [h2, ← hK] at h1
  have h3 : -(1 / (32 * K) * H) + K * ((1 / (32 * K)) ^ 2 * (16 * H)) =
      -(3 * a * β₀ / (128 * Fintype.card n)) * H := by
    rw [hK]
    field_simp
    ring
  rw [h3] at h1
  have hZ : 0 ≤ (∫ g, loopPartition b (hypercubicTorus L 2) β₀ ψ lam g
      ∂Measure.pi fun _ : Fin 2 → ZMod L ↦ μ).re := by
    have h5 : 0 ≤ ∫ g, loopPartition b (hypercubicTorus L 2) β₀ ψ lam g
        ∂Measure.pi fun _ : Fin 2 → ZMod L ↦ μ :=
      integral_nonneg fun g ↦ h.loopPartition_nonneg hinj hT (fun _ ↦ ha.le) hβ₀ g
    exact (Complex.nonneg_iff.1 h5).1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hZ)
  have h4 : Real.log ((r : ℝ) + 1) ≤ H := by
    have h8 := log_add_one_le_harmonic r
    rw [harmonic] at h8
    push_cast at h8
    exact h8
  rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _), Real.exp_le_exp, neg_mul,
    neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h4 (by positivity))

/-- **Linear confinement in one dimension**, at every temperature: for a gauge group of `N × N`
matrices that contains all phases, on the cycle of length `L`,
`|Z_{xy}| ≤ N² e^{-3 a β₀ r / (32 N)} Z` with the distance `r` of `x` and `y`. -/
theorem IsPureThermal.norm_staticPartition_le_one
    {plaq : P → Σ x : Fin 1 → ZMod L, (hypercubicTorus L 1).Path x x}
    {ψ : η → ConfigL2 ((Fin 1 → ZMod L) × Fin 1) κ}
    (h : IsPureThermal hb (hypercubicTorus L 1) plaq (fun _ ↦ a) β β₀ ψ lam p z₁)
    (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)
    (hq : IsChargedBasis b Q z q) (ha : 0 < a) (hβ₀ : 0 < β₀) (x₀ y₀ : Fin 1 → ZMod L) :
    ‖staticPartition μ b (hypercubicTorus L 1) β₀ ψ lam x₀ y₀‖ ≤ (Fintype.card n : ℝ) ^ 2 *
      Real.exp (-(3 * a * β₀ / (32 * Fintype.card n) * latticeDist x₀ y₀)) *
        (∫ g, loopPartition b (hypercubicTorus L 1) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin 1 → ZMod L ↦ μ).re := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set K := 2 * (Fintype.card n : ℝ) / (3 * a * β₀) with hK
  have hK0 : 0 < K := by positivity
  have h1 := h.norm_staticPartition_le_profile hT hTh hinj hq ha hβ₀ (S := fun _ ↦ 2)
    card_shell_one_le (fun _ ↦ 1) (1 / (8 * K)) x₀ y₀
  refine h1.trans_eq ?_
  congr 3
  rw [← hK]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hK]
  push_cast
  field_simp
  ring

/-- **The free energy of static charges from a bound of their partition function**: if
`0 < Z_{xy} ≤ N² X Z`, then `F(x, y) ≥ -T log X - T log N²`. -/
theorem le_staticFreeEnergy_of_norm_le
    {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} (hβ₀ : 0 < β₀) {x₀ y₀ : Fin d → ZMod L} {X : ℝ}
    (hX : 0 < X)
    (hZ : 0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
      ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ).re)
    (hpos : 0 < (staticPartition μ b (hypercubicTorus L d) β₀ ψ lam x₀ y₀).re)
    (h : ‖staticPartition μ b (hypercubicTorus L d) β₀ ψ lam x₀ y₀‖ ≤ (Fintype.card n : ℝ) ^ 2 *
      X * (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
        ∂Measure.pi fun _ : Fin d → ZMod L ↦ μ).re) :
    -(1 / β₀) * Real.log X - 1 / β₀ * Real.log ((Fintype.card n : ℝ) ^ 2) ≤
      staticFreeEnergy μ b (hypercubicTorus L d) β₀ ψ lam x₀ y₀ := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h1 := Real.log_le_log (div_pos hpos hZ)
    ((div_le_iff₀ hZ).2 ((Complex.re_le_norm _).trans h))
  rw [Real.log_mul (by positivity) hX.ne'] at h1
  rw [staticFreeEnergy]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / β₀)
  linarith

/-- **The free energy of static charges grows at least logarithmically in two dimensions**, at every
temperature `T = 1/β₀` and every magnetic coupling, for a gauge group of `N × N` matrices that
contains all phases: `F(x, y) ≥ (3 a / (128 N)) log (r + 1) - T log N²` for `x ≠ y`. -/
theorem IsPureThermal.le_staticFreeEnergy_two
    {plaq : P → Σ x : Fin 2 → ZMod L, (hypercubicTorus L 2).Path x x}
    {ψ : η → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}
    (h : IsPureThermal hb (hypercubicTorus L 2) plaq (fun _ ↦ a) β β₀ ψ lam p z₁)
    (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)
    (hq : IsChargedBasis b Q z q) (hc : 0 < c₀) (ha : 0 < a) (hβ₀ : 0 < β₀)
    {x₀ y₀ : Fin 2 → ZMod L} (hxy : x₀ ≠ y₀) :
    3 * a / (128 * Fintype.card n) * Real.log ((latticeDist x₀ y₀ : ℝ) + 1) -
        1 / β₀ * Real.log ((Fintype.card n : ℝ) ^ 2) ≤
      staticFreeEnergy μ b (hypercubicTorus L 2) β₀ ψ lam x₀ y₀ := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨l⟩ := hypercubicTorus_connected x₀ y₀
  have hpos := (h.staticPartition_pos hT hc (fun _ ↦ ha) hxy l).1
  refine le_trans (le_of_eq ?_) (le_staticFreeEnergy_of_norm_le hβ₀ (by positivity)
    (h.integral_loopPartition_pos hT hc fun _ ↦ ha).1 hpos
    (h.norm_staticPartition_le_two hT hTh hinj hq ha hβ₀ x₀ y₀))
  rw [Real.log_rpow (by positivity)]
  field_simp

end Torus

/-! ### The unitary group -/

/-- **No deconfinement for `U(N)` in two dimensions.** Let `N ≥ 1`. There is a link basis such that
for `H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a > 0`, on the torus `(ℤ/L)²` of any size `L`, with
any finite set of loops `p`, any couplings `β_p`, and at any inverse temperature `β₀ > 0`: the Gibbs
state exists, and for each of its eigenbases `Z > 0` and
`|Z_{xy}| ≤ N² (r + 1)^{-3 a β₀ / (128 N)} Z` for all vertices `x`, `y` at the distance `r`. -/
theorem exists_unitary_no_deconfinement [Nonempty n] [MeasurableSpace (unitaryGroup n ℂ)]
    [BorelSpace (unitaryGroup n ℂ)] (ν : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (unitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis ν continuous_unitaryHom unitaryHom_mem_unitaryGroup T b ev o
        ((Fintype.card n : ℝ) / 2)),
      ∀ (L : ℕ) [NeZero L] {P : Type*} [Fintype P]
        (plaq : P → Σ x : Fin 2 → ZMod L, (hypercubicTorus L 2).Path x x) (β : P → ℂ) {a β₀ : ℝ},
        0 < a → 0 < β₀ →
        (∃ (η : Type) (ψ : η → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ) (lam p : η → ℝ) (z : ℝ),
          IsPureThermal hb (hypercubicTorus L 2) plaq (fun _ ↦ a) β β₀ ψ lam p z) ∧
        ∀ {η : Type*} {ψ : η → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ} {lam p : η → ℝ} {z : ℝ},
          IsPureThermal hb (hypercubicTorus L 2) plaq (fun _ ↦ a) β β₀ ψ lam p z →
          0 < (∫ g, loopPartition b (hypercubicTorus L 2) β₀ ψ lam g
            ∂Measure.pi fun _ : Fin 2 → ZMod L ↦ ν).re ∧
          ∀ x y : Fin 2 → ZMod L,
            ‖staticPartition ν b (hypercubicTorus L 2) β₀ ψ lam x y‖ ≤ (Fintype.card n : ℝ) ^ 2 *
              ((latticeDist x y : ℝ) + 1) ^ (-(3 * a * β₀ / (128 * Fintype.card n))) *
                (∫ g, loopPartition b (hypercubicTorus L 2) β₀ ψ lam g
                  ∂Measure.pi fun _ : Fin 2 → ZMod L ↦ ν).re := by
  have := secondCountableTopology (continuous_unitaryHom (n := n)) Subtype.val_injective
  obtain ⟨Q, κ, b, ev, o, q, hb, hq⟩ := exists_isLinkBasis_charged_unitary ν hT
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨κ, b, ev, o, hb, fun L _ P _ plaq β a β₀ ha hβ₀ ↦
    ⟨hb.exists_isPureThermal hT _ plaq (fun _ ↦ ha) β hβ₀, fun {η ψ lam p z} h ↦
      ⟨(h.integral_loopPartition_pos hT (by positivity) fun _ ↦ ha).1, fun x y ↦
        h.norm_staticPartition_le_two hT hTh Subtype.val_injective hq ha hβ₀ x y⟩⟩⟩

end YangMills

end LGT
