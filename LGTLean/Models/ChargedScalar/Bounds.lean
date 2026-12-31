/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.Defs
import LGTLean.Models.PureFlux.StrongCoupling
import LGTLean.Net.SchriefferWolff.RelativeDiagonal

/-!
# Relative bounds for the terms of a charged scalar field

In the abelian gauge theory with a charged scalar field `φ = a + b†`
(`LGTLean/Models/ChargedScalar/Defs.lean`), the hopping and the pair terms are not bounded: their
coefficients grow like the occupations. The electric and on-site energies `H₀` control them if the
electric energies have their minimum at the flux `0`, and the on-site energies grow at least
linearly with the number of particles and antiparticles,

`W_v(m, n) ≥ W_v(0, 0) + μ (m + n)`, `μ > 0`.

With `e₀` the least value of `H₀`, the sum `V` of the other terms satisfies

`‖V x‖ ≤ (5 Σ_e |t_e| + Σ_v |r_v| + 2 Σ_p |β_p|) ‖x‖
  + μ⁻¹ (2 Σ_e |t_e| + Σ_v |r_v|) ‖(H₀ - e₀) x‖`

(`LGT.ChargedScalar.isRelL2Bounded_flowTerms`). The eight monomials of a link are estimated
together, by the Schur test `ManyBody.IsRelL2Bounded.of_family`: the sum of their coefficients at a
configuration with `N` particles and antiparticles at the ends of the link is at most `2 N + 4`, and
the test gives the bound `2 N + 5`. The sum of the bounds of the four adjoint pairs would give
`4 |t_e| / μ` instead of `2 |t_e| / μ`. The constants are not optimal.

A term `(φ†_v φ_v)²` is not covered: only its diagonal part can be included in `W_v`, and the rest
is quadratic in the occupations. The statements are not taken from a source.

## Main results

* `LGT.ChargedScalar.sum_norm_hopAmp_mul_le` — the Schur test for the monomials of a link.
* `LGT.ChargedScalar.isRelL2Bounded_hopping`, `LGT.ChargedScalar.isRelL2Bounded_pair`,
  `LGT.ChargedScalar.isRelL2Bounded_flowTerms` — the relative bounds.
* `LGT.ChargedScalar.flowTerms_symm` — the terms are symmetric.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ)

/-- The state without flux, particles and antiparticles. -/
def groundConfig : Config Bool F V E := (0, 0)

/-! ### The coefficients of a link -/

section Link

theorem occ_nonneg (n : Bool → ℕ) : 0 ≤ Boson.level n := by unfold Boson.level; positivity

/-- The square of the coefficient of `create σ`. -/
def upSq : Bool → (Bool → ℕ) → ℝ
  | true, n => n true + 1
  | false, n => n false

/-- The square of the coefficient of `destroy σ`. -/
def downSq : Bool → (Bool → ℕ) → ℝ
  | true, n => n true
  | false, n => n false + 1

theorem upSq_nonneg (σ : Bool) (n : Bool → ℕ) : 0 ≤ upSq σ n := by
  cases σ <;> · unfold upSq; positivity

theorem downSq_nonneg (σ : Bool) (n : Bool → ℕ) : 0 ≤ downSq σ n := by
  cases σ <;> · unfold downSq; positivity

theorem norm_bosonSq (k : ℕ) : ‖Boson.sq k‖ = √k := by
  rw [Boson.sq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_upAmp (σ : Bool) (n : Bool → ℕ) : ‖upAmp σ n‖ = √(upSq σ n) := by
  cases σ <;> simp [upAmp, upSq, norm_bosonSq]

theorem norm_downAmp (σ : Bool) (n : Bool → ℕ) : ‖downAmp σ n‖ = √(downSq σ n) := by
  cases σ <;> simp [downAmp, downSq, norm_bosonSq]

/-- The change of the number of particles and antiparticles under `create σ`. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

theorem occ_up {σ : Bool} {n : Bool → ℕ} (h : upAmp σ n ≠ 0) : Boson.level (up σ n) = Boson.level n
    + sgn σ := by
  cases σ
  · have h1 : n false ≠ 0 := fun h1 ↦ h (by simp [upAmp, h1])
    have h2 : 1 ≤ n false := Nat.one_le_iff_ne_zero.mpr h1
    simp [Boson.level, up, sgn, Nat.cast_sub h2]
    ring
  · simp [Boson.level, up, sgn]
    ring

theorem occ_down {σ : Bool} {n : Bool → ℕ} (h : downAmp σ n ≠ 0) :
    Boson.level (down σ n) = Boson.level n - sgn σ := by
  cases σ
  · simp [Boson.level, down, sgn]
    ring
  · have h1 : n true ≠ 0 := fun h1 ↦ h (by simp [downAmp, h1])
    have h2 : 1 ≤ n true := Nat.one_le_iff_ne_zero.mpr h1
    simp [Boson.level, down, sgn, Nat.cast_sub h2]
    ring

/-- The number of particles and antiparticles at the two ends of a link. -/
def linkOcc (e : E) (q : Config Bool F V E) : ℝ :=
  Boson.level (q.1 (Λ.src e)) + Boson.level (q.1 (Λ.dst e))

omit [AddCommGroup F] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem linkOcc_eq (e : E) (d : Bool) (q : Config Bool F V E) :
    linkOcc Λ e q = Boson.level (q.1 (headVertex Λ e d)) + Boson.level (q.1 (headVertex Λ e !d)) :=
        by
  cases d
  · exact add_comm _ _
  · rfl

omit [AddCommGroup F] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem linkOcc_nonneg (e : E) (q : Config Bool F V E) : 0 ≤ linkOcc Λ e q :=
  add_nonneg (occ_nonneg _) (occ_nonneg _)

omit [Fintype V] [Fintype E] in
theorem linkOcc_hopCfg {e : E} (he : Λ.src e ≠ Λ.dst e) {j : Bool × Bool × Bool}
    {q : Config Bool F V E} (h : hopAmp Λ e j q ≠ 0) :
    linkOcc Λ e (hopCfg u Λ e j q) = linkOcc Λ e q + (sgn j.2.1 - sgn j.2.2) := by
  have hxy := headVertex_ne Λ he j.1
  rw [linkOcc_eq Λ e j.1, linkOcc_eq Λ e j.1 q]
  simp only [hopCfg, Function.update_self, Function.update_of_ne hxy.symm]
  rw [occ_up (right_ne_zero_of_mul h), occ_down (left_ne_zero_of_mul h)]
  ring

omit [AddCommGroup F] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The coefficient of a monomial of a link is at most the mean of the two occupations. -/
theorem norm_hopAmp_le (e : E) (j : Bool × Bool × Bool) (q : Config Bool F V E) :
    ‖hopAmp Λ e j q‖ ≤
      (upSq j.2.1 (q.1 (headVertex Λ e j.1)) + downSq j.2.2 (q.1 (headVertex Λ e !j.1))) / 2 := by
  rw [hopAmp, norm_mul, norm_upAmp, norm_downAmp]
  have h1 := Real.sq_sqrt (upSq_nonneg j.2.1 (q.1 (headVertex Λ e j.1)))
  have h2 := Real.sq_sqrt (downSq_nonneg j.2.2 (q.1 (headVertex Λ e !j.1)))
  nlinarith [sq_nonneg (√(upSq j.2.1 (q.1 (headVertex Λ e j.1))) -
    √(downSq j.2.2 (q.1 (headVertex Λ e !j.1))))]

omit [AddCommGroup F] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The sum of the coefficients of the eight monomials of a link. -/
theorem sum_norm_hopAmp_le (e : E) (q : Config Bool F V E) :
    ∑ j, ‖hopAmp Λ e j q‖ ≤ 2 * linkOcc Λ e q + 4 := by
  refine (Finset.sum_le_sum fun j _ ↦ norm_hopAmp_le Λ e j q).trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, headVertex, Bool.not_true, Bool.not_false,
    upSq, downSq, linkOcc, Boson.level]
  ring

omit [Fintype V] [Fintype E] in
/-- **The Schur test for the monomials of a link**: with `N` the number of particles and
antiparticles at its ends, the sum over the monomials of their coefficient, times the sum of all
coefficients at the configuration reached, is at most `(2 N + 5)²`. -/
theorem sum_norm_hopAmp_mul_le {e : E} (he : Λ.src e ≠ Λ.dst e) (q : Config Bool F V E) :
    ∑ j, ‖hopAmp Λ e j q‖ * ∑ i, ‖hopAmp Λ e i (hopCfg u Λ e j q)‖ ≤
      (2 * linkOcc Λ e q + 5) ^ 2 := by
  have h0 := linkOcc_nonneg Λ e q
  have h1 : ∀ j, ‖hopAmp Λ e j q‖ * ∑ i, ‖hopAmp Λ e i (hopCfg u Λ e j q)‖ ≤
      (upSq j.2.1 (q.1 (headVertex Λ e j.1)) + downSq j.2.2 (q.1 (headVertex Λ e !j.1))) / 2 *
        (2 * (linkOcc Λ e q + (sgn j.2.1 - sgn j.2.2)) + 4) := fun j ↦ by
    have h2 : 0 ≤ 2 * (linkOcc Λ e q + (sgn j.2.1 - sgn j.2.2)) + 4 := by
      obtain ⟨d, σ, τ⟩ := j
      cases σ <;> cases τ <;> simp only [sgn] <;> linarith
    by_cases h : hopAmp Λ e j q = 0
    · rw [h, norm_zero, zero_mul]
      exact mul_nonneg (div_nonneg (add_nonneg (upSq_nonneg _ _) (downSq_nonneg _ _)) two_pos.le) h2
    · refine mul_le_mul (norm_hopAmp_le Λ e j q) ?_ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
        (div_nonneg (add_nonneg (upSq_nonneg _ _) (downSq_nonneg _ _)) two_pos.le)
      rw [← linkOcc_hopCfg u Λ he h]
      exact sum_norm_hopAmp_le Λ e _
  refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
  have h2 : ∑ j : Bool × Bool × Bool, (upSq j.2.1 (q.1 (headVertex Λ e j.1)) +
      downSq j.2.2 (q.1 (headVertex Λ e !j.1))) / 2 *
        (2 * (linkOcc Λ e q + (sgn j.2.1 - sgn j.2.2)) + 4) =
      4 * (linkOcc Λ e q + 2) ^ 2 + 8 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, headVertex, Bool.not_true, Bool.not_false,
      upSq, downSq, linkOcc, Boson.level, sgn]
    ring
  rw [h2]
  nlinarith

end Link

variable {f W} {μ : ℝ}

section Energy

omit [DecidableEq V] [DecidableEq E]

/-- The energy above that of the state without flux and particles is at least the electric energy
plus `μ` times the number of particles and antiparticles. -/
theorem le_diagEnergy_sub (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n)
    (q : Config Bool F V E) :
    ∑ e, (f e (q.2 e) - f e 0) + μ * ∑ v, Boson.level (q.1 v) ≤
      diagEnergy f W q - diagEnergy f W groundConfig := by
  have h1 : ∑ v, (W v 0 0 + μ * Boson.level (q.1 v)) ≤ ∑ v, W v (q.1 v true) (q.1 v false) :=
    Finset.sum_le_sum fun v _ ↦ hW v _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  change _ ≤ (∑ e, f e (q.2 e) + ∑ v, W v (q.1 v true) (q.1 v false)) -
    (∑ e, f e 0 + ∑ v, W v 0 0)
  rw [Finset.sum_sub_distrib]
  linarith

variable (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
  (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n)
include hf hμ hW

/-- The occupation of a set of vertices is bounded by the energy. -/
theorem sum_occ_le_energy (S : Finset V) (q : Config Bool F V E) :
    ∑ v ∈ S, Boson.level (q.1 v) ≤ μ⁻¹ * |diagEnergy f W q - diagEnergy f W groundConfig| := by
  have h1 := le_diagEnergy_sub (E := E) (f := f) hW q
  have h2 : 0 ≤ ∑ e, (f e (q.2 e) - f e 0) :=
    Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hf e _)
  have h3 : ∑ v ∈ S, Boson.level (q.1 v) ≤ ∑ v, Boson.level (q.1 v) :=
    Finset.sum_le_univ_sum_of_nonneg fun v ↦ occ_nonneg _
  rw [inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]
  linarith [mul_le_mul_of_nonneg_left h3 hμ.le,
    le_abs_self (diagEnergy f W q - diagEnergy f W groundConfig)]

end Energy

/-! ### The relative bound -/

section Bound

theorem orient_not (z : ℂ) (d : Bool) : orient z (!d) = star (orient z d) := by
  cases d <;> simp [orient]

omit [Fintype V] [Fintype E] in
/-- The monomials of a link with their couplings are adjoint to each other in pairs. -/
theorem isAdjointPair_orient_hopTerm [Finite V] [Finite E] {e : E} (he : Λ.src e ≠ Λ.dst e) (z : ℂ)
    (j : Bool × Bool × Bool) :
    IsAdjointPair (configBasis Bool F V E) (orient z j.1 • hopTerm χ u hc Λ s e j)
      (orient z (hopAdjoint j).1 • hopTerm χ u hc Λ s e (hopAdjoint j))
      (fun q ↦ orient z j.1 * hopAmp Λ e j q)
      (fun q ↦ orient z (hopAdjoint j).1 * hopAmp Λ e (hopAdjoint j) q)
      (hopCfg u Λ e j) (hopCfg u Λ e (hopAdjoint j)) := by
  rw [show (hopAdjoint j).1 = !j.1 from rfl, orient_not]
  exact (isAdjointPair_hopTerm χ u hc Λ s he j).smul (orient z j.1)

omit [Fintype V] [Fintype E] in
/-- The two pair terms of a vertex are adjoint. -/
theorem isAdjointPair_matterEmb_pair [Finite V] [Finite E] (v : V) (z : ℂ) :
    IsAdjointPair (configBasis Bool F V E)
      (z • (system χ u hc Λ s).matterEmb v (Boson.cr true * Boson.cr false))
      (star z • (system χ u hc Λ s).matterEmb v (Boson.an false * Boson.an true))
      (fun q ↦ z * (Boson.sq (q.1 v false + 1) * Boson.sq (q.1 v true + 1)))
      (fun q ↦ star z * (Boson.sq (q.1 v true) * Boson.sq (q.1 v false)))
      (fun q ↦ (Function.update q.1 v (q.1 v + Boson.e false + Boson.e true), q.2))
      (fun q ↦ (Function.update q.1 v (q.1 v - Boson.e true - Boson.e false), q.2)) :=
  (GaugeSystem.isAdjointPair_tensor_matterEmb Λ (fun _ : E ↦ gaugeLink χ u hc)
    (fun v ↦ matter c (s v)) v isAdjointPair_pair).smul z

variable (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
  (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n)

include hf hμ hW in
/-- **The hopping term of a link** is bounded relative to the electric and on-site energies with the
constants `5 |t_e|` and `2 |t_e| / μ`. -/
theorem isRelL2Bounded_hopping {e : E} (he : Λ.src e ≠ Λ.dst e) (z : ℂ) :
    IsRelL2Bounded (configBasis Bool F V E) (diagEnergy f W) (diagEnergy f W groundConfig)
      (∑ j, orient z j.1 • hopTerm χ u hc Λ s e j) (5 * ‖z‖) (2 * ‖z‖ / μ) := by
  refine IsRelL2Bounded.of_family hopAdjoint_involutive.bijective
    (isAdjointPair_orient_hopTerm χ u hc Λ s he z) (by positivity) (by positivity) fun q ↦ ?_
  have h1 : ∀ d, ‖orient z d‖ = ‖z‖ := fun d ↦ by cases d <;> simp [orient]
  have h2 : linkOcc Λ e q ≤ μ⁻¹ * |diagEnergy f W q - diagEnergy f W groundConfig| := by
    refine le_of_eq_of_le ?_ (sum_occ_le_energy hf hμ hW {Λ.src e, Λ.dst e} q)
    rw [Finset.sum_pair he]
    rfl
  simp only [norm_mul, h1, ← Finset.mul_sum, mul_mul_mul_comm ‖z‖]
  refine (mul_le_mul_of_nonneg_left (sum_norm_hopAmp_mul_le u Λ he q) (by positivity)).trans ?_
  rw [← sq, ← mul_pow]
  have h3 := linkOcc_nonneg Λ e q
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  calc ‖z‖ * (2 * linkOcc Λ e q + 5)
      ≤ ‖z‖ * (2 * (μ⁻¹ * |diagEnergy f W q - diagEnergy f W groundConfig|) + 5) := by gcongr
    _ = _ := by ring

include hf hμ hW in
/-- **The pair term of a vertex** is bounded relative to the electric and on-site energies with the
constants `|r_v|` and `|r_v| / μ`. -/
theorem isRelL2Bounded_pair (v : V) (z : ℂ) :
    IsRelL2Bounded (configBasis Bool F V E) (diagEnergy f W) (diagEnergy f W groundConfig)
      (z • (system χ u hc Λ s).matterEmb v (Boson.cr true * Boson.cr false) +
        star z • (system χ u hc Λ s).matterEmb v (Boson.an false * Boson.an true)) ‖z‖
      (‖z‖ / μ) := by
  have h := isAdjointPair_matterEmb_pair χ u hc Λ s v z
  have h0 : ∀ q : Config Bool F V E, Boson.level (q.1 v) ≤
      μ⁻¹ * |diagEnergy f W q - diagEnergy f W groundConfig| := fun q ↦ by
    simpa using sum_occ_le_energy hf hμ hW {v} q
  have h1 := IsRelL2Bounded.of_basis (ω := diagEnergy f W) (c := diagEnergy f W groundConfig)
    (α := ‖z‖) (β := ‖z‖ * (2 * μ)⁻¹) h.left h.injOn (norm_nonneg _) (by positivity) fun q ↦ by
      have h2 := norm_downAmp false (q.1 v)
      have h3 := norm_upAmp true (q.1 v)
      simp only [downAmp, upAmp, downSq, upSq] at h2 h3
      rw [norm_mul, norm_mul, h2, h3, mul_assoc, ← mul_one_add]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h4 := h0 q
      rw [Boson.level] at h4
      have h5 := Real.sq_sqrt (x := (q.1 v false : ℝ) + 1) (by positivity)
      have h6 := Real.sq_sqrt (x := (q.1 v true : ℝ) + 1) (by positivity)
      rw [mul_inv, mul_assoc]
      nlinarith [sq_nonneg (√((q.1 v false : ℝ) + 1) - √((q.1 v true : ℝ) + 1))]
  have h1' := IsRelL2Bounded.of_basis (ω := diagEnergy f W) (c := diagEnergy f W groundConfig)
    (α := 0) (β := ‖z‖ * (2 * μ)⁻¹) h.right h.symm.injOn le_rfl (by positivity) fun q ↦ by
      have h2 := norm_downAmp true (q.1 v)
      have h3 := norm_upAmp false (q.1 v)
      simp only [downAmp, upAmp, downSq, upSq] at h2 h3
      rw [norm_mul, norm_mul, h2, h3, mul_assoc, zero_add, norm_star]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h4 := h0 q
      rw [Boson.level] at h4
      have h5 := Real.sq_sqrt (x := (q.1 v false : ℝ)) (by positivity)
      have h6 := Real.sq_sqrt (x := (q.1 v true : ℝ)) (by positivity)
      rw [mul_inv, mul_assoc]
      nlinarith [sq_nonneg (√(q.1 v false : ℝ) - √(q.1 v true : ℝ))]
  have h2 := h1.add h1'
  rwa [add_zero, show ‖z‖ * (2 * μ)⁻¹ + ‖z‖ * (2 * μ)⁻¹ = ‖z‖ / μ by field_simp; ring] at h2

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
include hloop

include hf hμ hW in
/-- **The hopping, pair and magnetic terms are bounded relative to the electric and on-site
energies**, with the constants `5 Σ_e |t_e| + Σ_v |r_v| + 2 Σ_p |β_p|` and
`(2 Σ_e |t_e| + Σ_v |r_v|) / μ`. -/
theorem isRelL2Bounded_flowTerms :
    IsRelL2Bounded (configBasis Bool F V E) (diagEnergy f W) (diagEnergy f W groundConfig)
      (∑ a, flowTerms χ u hc Λ s plaq β r t a)
      (5 * ∑ e, ‖t e‖ + ∑ v, |r v| + 2 * ∑ p, ‖β p‖) ((2 * ∑ e, ‖t e‖ + ∑ v, |r v|) / μ) := by
  have h1 := IsRelL2Bounded.sum Finset.univ fun e _ ↦
    isRelL2Bounded_hopping χ u hc Λ s hf hμ hW (hloop e) (t e)
  have h2 := IsRelL2Bounded.sum Finset.univ fun v _ ↦
    isRelL2Bounded_pair χ u hc Λ s hf hμ hW v (r v : ℂ)
  have h3 := IsRelL2Bounded.sum Finset.univ fun p (_ : p ∈ Finset.univ) ↦
    IsRelL2Bounded.of_isL2Bounded (ω := diagEnergy f W) (c := diagEnergy f W groundConfig)
      (((isAdjointPair_wilsonLoop χ u hc Λ (fun v ↦ matter c (s v)) (plaq p).2).smul
        (β p)).isL2Bounded_add_two (C := ‖β p‖) (norm_nonneg _) fun q ↦ by simp)
  have h4 := h1.add (h2.add h3)
  simp only [Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const_zero, add_zero] at h4
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc, add_div]
  exact h4

/-- The hopping, pair and magnetic terms are symmetric. -/
theorem flowTerms_symm (x y : StateSpace Bool F V E) :
    basisInner (configBasis Bool F V E) ((∑ a, flowTerms χ u hc Λ s plaq β r t a) x) y =
      basisInner (configBasis Bool F V E) x ((∑ a, flowTerms χ u hc Λ s plaq β r t a) y) := by
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  rintro (e | v | p) -
  · simp only [flowTerms, LinearMap.sum_apply, map_sum]
    rw [← hopAdjoint_involutive.bijective.sum_comp
      (fun j ↦ basisInner (configBasis Bool F V E) x
        ((orient (t e) j.1 • hopTerm χ u hc Λ s e j) y))]
    exact Finset.sum_congr rfl fun j _ ↦
      (isAdjointPair_orient_hopTerm χ u hc Λ s (hloop e) (t e) j).basisInner_apply x y
  · exact (isAdjointPair_matterEmb_pair χ u hc Λ s v (r v : ℂ)).basisInner_add_apply x y
  · exact ((isAdjointPair_wilsonLoop χ u hc Λ
      (fun v ↦ matter c (s v)) (plaq p).2).smul (β p)).basisInner_add_apply x y

end Bound

end ChargedScalar

end LGT

end
