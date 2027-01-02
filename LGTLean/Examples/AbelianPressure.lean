/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianStringTension
import LGTLean.Examples.HistoryWindow
import LGTLean.Examples.LargeAbelianGap
import LGTLean.Examples.CriticalTwists
import LGTLean.Net.PhasePressure

/-!
# The pressure of the dual Potts model from the ground-state energy of the gauge theory

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on the `M × M` torus, with the projections `P_e` on zero
electric flux and `Q_p` on trivial holonomy. Let `E` be its gauge-invariant ground-state energy.
By duality the largest eigenvalue of the Potts matrix `S` (`pottsMatrix`, spins in the dual group)
is `(2 a + b) M² - E`.

Hence the pressure `P_M(a, b) = M⁻³ log tr e^{M S}` (`cellPressure`) satisfies, for `a > 0` and
`b, c ≥ 0`,

    0 ≤ P_M(c a, c b) - c (2 a + b - E / M²) ≤ log q / M.

Let `e(b)` be the limit of the energy per plaquette (`IsBulkEnergy`). Then `P_M(c a e^t, c b)`
converges to `c e^t (2 a + b e^{-t} - e(b e^{-t}))` uniformly in `t ∈ ℝ`, with an error at most
`(2 c b + log q) / M`. The limit is continuous in `t`, also at a corner of `e`.

## Main definitions

* `LGT.AbelianPotts.electricPressure`: the limit.

## Main results

* `LGT.AbelianPotts.isGreatest_spin_of_ground`, `LGT.AbelianPotts.cellPressure_mem_of_ground`,
  `LGT.AbelianPotts.abs_cellPressure_sub_le`, `LGT.AbelianPotts.tendstoUniformly_cellPressure`.
-/

open Filter Topology Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianDuality GroupElement TwistedPotts

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {M : ℕ} [NeZero M]
  {a b E c : ℝ} {φ : TorusState G M M} {e : ℝ → ℝ}

/-- If `E` is the gauge-invariant ground-state energy on the `M × M` torus at the couplings `a > 0`,
`b ≥ 0`, then the largest eigenvalue of the untwisted Potts matrix is `(2 a + b) M² - E`. -/
theorem isGreatest_spin_of_ground (ha : 0 < a) (hb : 0 ≤ b)
    (h : IsGroundState a b E φ) :
    IsGreatest (Set.range (isHermitian_pottsMatrix (M := M)
      (1 : Fin 2 → Dual G) a b).eigenvalues) ((2 * a + b) * M ^ 2 - E) := by
  constructor
  · have hφ := mem_trivialSector_of_centerInvariant h.mem (h.isCenterInvariant ha)
    have hn : groupFun G _ _ φ ≠ 0 := fun hz ↦ h.ne_zero ((LinearEquiv.map_eq_zero_iff _).mp hz)
    have he : gaugeHamiltonian (a : ℂ) (b : ℂ) (groupFun G _ _ φ) =
        (E : ℂ) • groupFun G _ _ φ := by
      rw [← groupFun_projectionHamiltonian]
      exact (congrArg (groupFun G _ _) h.energy).trans (map_smul _ _ _)
    obtain ⟨i, hi⟩ := exists_eigenvalue_of_fluxSector hφ hn he
    rw [spaceTwists_eq_one.mpr rfl, Complex.ofReal_inj] at hi
    exact ⟨i, by rw [hi, sub_sub_cancel]⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hmax, ψ, hψ, hm, he⟩ := exists_lowest_without_flux (G := G) M a hb
    obtain ⟨x, hx, hx'⟩ := h.lowest ψ (mem_torusPhysical_iff.mpr hm.1) hψ _ he
    rw [Complex.ofReal_inj] at hx
    exact (hmax i).trans (by linarith only [hx, hx'])

/-- With the same `E` and `c ≥ 0`, put `p = c (2 a + b - E / M²)`. The pressure at the couplings
`c a`, `c b` lies between `p` and `p + log q / M`. -/
theorem cellPressure_mem_of_ground (ha : 0 < a) (hb : 0 ≤ b)
    (h : IsGroundState a b E φ) (hc : 0 ≤ c) :
    let p := c * (2 * a + b - E / M ^ 2)
    cellPressure (Dual G) M (c * a) (c * b) ∈ Set.Icc p (p + Real.log (Fintype.card G) / M) := by
  intro p
  let H := isHermitian_pottsMatrix (M := M) (1 : Fin 2 → Dual G) a b
  let Z := fun i ↦ Real.exp ((M * c : ℝ) * H.eigenvalues i)
  have ht : pottsMatrix (M := M) (1 : Fin 2 → Dual G) (c * a) (c * b) =
      c • pottsMatrix (M := M) (1 : Fin 2 → Dual G) a b := by
    simp only [pottsMatrix, smul_add, smul_smul]
  have hM := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos M)
  have he : M ^ 3 * p = M * c * ((2 * a + b) * M ^ 2 - E) := by
    unfold p
    field_simp
  obtain ⟨⟨i, hi⟩, hmax⟩ := isGreatest_spin_of_ground ha hb h
  have hlo : Real.exp (M ^ 3 * p) ≤ ∑ j, Z j := by
    rw [he, ← hi]
    exact single_le_sum (f := Z) (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i)
  have hup : ∑ j, Z j ≤ (Fintype.card G : ℝ) ^ (M ^ 2) * Real.exp (M ^ 3 * p) := by
    have h' : ∀ j, Z j ≤ Real.exp (M ^ 3 * p) := fun j ↦ by
      rw [he]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax ⟨j, rfl⟩) (by positivity))
    refine (sum_le_card_nsmul _ _ _ (fun j _ ↦ h' j)).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_fun, card_dual, card_space, Nat.cast_pow]
  rw [cellPressure, twistedTrace_one, spinTrace, ht, smul_smul, H.trace_exp_smul]
  have h₁ := Real.log_le_log (Real.exp_pos _) hlo
  have h₂ := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hup
  rw [Real.log_exp] at h₁
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h₂
  push_cast at h₂
  rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  refine ⟨by rwa [mul_comm], h₂.trans_eq ?_⟩
  field_simp
  ring

/-- The limit `c e^t (2 a + b e^{-t} - e(b e^{-t}))` of the pressure at the couplings `c a e^t` and
`c b`, where `e` is the energy per plaquette at the electric coupling `a`. -/
def electricPressure (a b c : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  c * Real.exp t * (2 * a + b / Real.exp t - e (b / Real.exp t))

@[simp] theorem electricPressure_zero (a b c : ℝ) (e : ℝ → ℝ) :
    electricPressure a b c e 0 = c * (2 * a + b - e b) := by
  simp [electricPressure]

/-- For `M ≥ 2`, `a > 0`, `b, c ≥ 0` and all `t`, the pressure at `c a e^t`, `c b` differs from its
limit by at most `(2 c b + log q) / M`. -/
theorem abs_cellPressure_sub_le (h : IsBulkEnergy G a e) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hM : 2 ≤ M) (t : ℝ) :
    |cellPressure (Dual G) M (c * a * Real.exp t) (c * b) - electricPressure a b c e t| ≤
      (2 * c * b + Real.log (Fintype.card G)) / M := by
  let x := b / Real.exp t
  let u := c * Real.exp t
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u * x = c * b := by unfold x u; field_simp
  obtain ⟨E₀, hE⟩ := exists_groundEnergies G a
  obtain ⟨ψ, hψ⟩ := hE x M
  have h1 := cellPressure_mem_of_ground ha hx hψ hu
  rw [show u * a = c * a * Real.exp t by unfold u; ring, hu'] at h1
  have h2 := abs_energy_sub_le_of_tendsto ha hx (fun L _ _ ↦ hE x L)
    (h x hx _ (fun L _ _ ↦ hE x L)) hM
  have h3 : |u * (2 * a + x - E₀ x M / M ^ 2) - electricPressure a b c e t| ≤
      2 * c * b / M := by
    rw [show electricPressure a b c e t = u * (2 * a + x - e x) from rfl,
      ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_nonneg hu, abs_sub_comm,
      div_sub' (by positivity : (M : ℝ) ^ 2 ≠ 0), abs_div,
      abs_of_pos (by positivity : 0 < (M : ℝ) ^ 2)]
    rw [mul_comm ((M : ℝ) ^ 2) (e x)]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hx))
      (sq_nonneg (M : ℝ)))
      hu).trans_eq ?_
    rw [← mul_div_assoc, ← mul_assoc, hu']
    field_simp
  have h4 := Real.log_nonneg (show 1 ≤ (Fintype.card G : ℝ) by exact_mod_cast Fintype.card_pos)
  rw [add_div, abs_le]
  obtain ⟨h₁, h₂⟩ := h1
  constructor <;> linarith only [h₁, h₂, (abs_le.mp h3).1, (abs_le.mp h3).2,
    div_nonneg h4 (Nat.cast_nonneg M)]

/-- Along any sides `L n → ∞` the pressure at `c a e^t`, `c b` converges to
`electricPressure a b c e t` uniformly in `t ∈ ℝ`. -/
theorem tendstoUniformly_cellPressure (h : IsBulkEnergy G a e) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) :
    TendstoUniformly (fun n t ↦ cellPressure (Dual G) (L n) (c * a * Real.exp t) (c * b))
      (electricPressure a b c e) atTop := by
  have ht := (tendsto_const_nhds (x := 2 * c * b + Real.log (Fintype.card G))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hL)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hL.eventually (eventually_ge_atTop 2), ht.eventually (gt_mem_nhds hε)]
    with n hn h₁ t
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_cellPressure_sub_le h ha hb hc hn t).trans_lt h₁

/-- The limiting pressure is continuous in `t`. Differentiability of the energy `e` is not assumed.
-/
theorem continuous_electricPressure (h : IsBulkEnergy G a e) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : Continuous (electricPressure a b c e) := by
  apply (tendstoUniformly_cellPressure h ha hb hc (tendsto_add_atTop_nat 1)).continuous
  refine (Eventually.of_forall fun n ↦ continuous_iff_continuousAt.mpr fun t ↦ ?_).frequently
  have hd := hasDerivAt_phaseTrace (n + 1) (1 : Fin 2 → Dual G) 1 true (c * a) (c * b) t
  exact (hd.continuousAt.log (phaseTrace_one_pos _ _ _ _ _).ne').div_const _

end LGT.AbelianPotts

end
