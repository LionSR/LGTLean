/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BootstrapScales
import LGTLean.States.ScanStatement

/-!
# The scales of the scan of a collar

The scan `LGT.AreaLawInterface.scanOf` at the scale `n` has the lengths `L = ⌊n^(1-ℓ)⌋`,
`m = ⌊n^μ⌋`, `D = ⌈n^κ⌉`, `K = L / (8 m)` and a radius `r₀ ≤ B₀ (log n)^b`. For large `n` they are
separated as the lemmas on the geometry of the scan require
(`LGT.AreaLawInterface.eventually_scanOf_scales`). The threshold depends on the exponents and on
`B₀`, `b` only.

The other lemmas translate the hypotheses `LGT.AreaLawInterface.ScanInputs` to the scan.
-/

open Matrix ManyBody Filter TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open LGT.BootstrapScales

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- **The scales are separated**, from a threshold on that depends on the exponents and on the bound
`B₀ (log n)^b` of the radius only. -/
theorem eventually_scanOf_scales (F : ScannerExponents) (B₀ : ℝ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ScaleFacts F n 32 ∧ 1 ≤ Real.log n ∧
      ∀ r₀ : ℕ, (r₀ : ℝ) ≤ B₀ * Real.log n ^ b →
        2 * r₀ ≤ F.D n ∧ 4 * (F.D n + 2 * r₀) ≤ F.m n ∧ 8 * F.K n * F.m n ≤ F.L n := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  have hpl : PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ 2 * (B₀ * Real.log n ^ b) :=
    ⟨|2 * B₀|, b, abs_nonneg _, Eventually.of_forall fun n ↦ by
      dsimp only
      rw [← mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) b)]⟩
  have h24 : PolyLog atTop (fun n : ℕ ↦ n) fun _ ↦ (24 : ℝ) := PolyLog.const hN 24
  filter_upwards [eventually_ge_atTop F.scaleFactsThreshold, eventually_one_le_log hN,
    hpl.eventually_le_rpow hN F.kappa_pos,
    h24.eventually_le_rpow hN (sub_pos.2 F.kappa_lt_mu),
    eventually_ge_atTop (Real.natRpowThreshold F.mu 2)] with n hn hlog hr h24n hm2
  have hF := scaleFacts_of_scaleFactsThreshold_le F hn
  have hn0 : (0 : ℝ) < n := by
    have := hF.two_le_n
    exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := hF.two_le_n; omega : 1 ≤ n)
  refine ⟨hF, hlog, fun r₀ hr₀ ↦ ?_⟩
  have hD : (n : ℝ) ^ F.kappa ≤ F.D n := Nat.le_ceil _
  have hD' : (F.D n : ℝ) < (n : ℝ) ^ F.kappa + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2r : (2 * r₀ : ℝ) ≤ (n : ℝ) ^ F.kappa := by linarith [(le_abs_self _).trans hr]
  have hm : (n : ℝ) ^ F.mu / 2 ≤ F.m n :=
    half_le_floor
      (Real.le_natCast_rpow_of_natRpowThreshold_le (F.kappa_pos.trans F.kappa_lt_mu) hm2)
  have hκ1 : (1 : ℝ) ≤ (n : ℝ) ^ F.kappa := Real.one_le_rpow hn1 F.kappa_pos.le
  have hsplit : (n : ℝ) ^ F.mu = (n : ℝ) ^ (F.mu - F.kappa) * (n : ℝ) ^ F.kappa := by
    rw [← Real.rpow_add hn0]; ring_nf
  have h3 : 24 * (n : ℝ) ^ F.kappa ≤ (n : ℝ) ^ F.mu := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h24n) (by positivity)
  refine ⟨by exact_mod_cast h2r.trans hD, ?_, ?_⟩
  · have : (4 * (F.D n + 2 * r₀) : ℝ) ≤ F.m n := by linarith
    exact_mod_cast this
  · calc 8 * F.K n * F.m n = F.K n * (8 * F.m n) := by ring
      _ ≤ F.L n := Nat.div_mul_le_self _ _

/-- A site carries at least one state if there is a unit vector. -/
theorem neZero_of_norm_eq_one {V : Type*} [Fintype V] [DecidableEq V] {q : V → ℕ}
    {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΨ : ‖Ψ‖ = 1) (v : V) : NeZero (q v) := by
  refine ⟨fun h ↦ ?_⟩
  have : IsEmpty (∀ v, Fin (q v)) := ⟨fun σ ↦ by have := (σ v).isLt; omega⟩
  rw [Subsingleton.elim Ψ 0, norm_zero] at hΨ
  exact zero_ne_one hΨ

/-- A set of eigenvectors with positive weight is not empty. -/
theorem card_ne_zero_of_mass_pos {V : Type*} [Fintype V] [DecidableEq V] {β : V → Type*}
    [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] {Ψ : EuclideanSpace ℂ (∀ v, β v)} {X : Finset V}
    {E : Finset (RegionConfig β X)}
    (hz : 0 < (regionState_isHermitian X Ψ).spectralRestrictionMass E) : NeZero E.card := by
  refine ⟨fun h ↦ ?_⟩
  simp [Finset.card_eq_zero.1 h, Matrix.IsHermitian.spectralRestrictionMass] at hz

section Scan

variable {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty) (A : Finset ↥Λ) {κ : Type} (anchor : κ → ↥Λ)
  (F : ScannerExponents) (n r₀ μ₀ : ℕ)

/-- The compact set of the scan is the part of `A` within distance `L` of `T`. -/
theorem truncationSet_scanOf (L : ℕ) : (scanOf hT A anchor F n r₀ μ₀).truncationSet L =
    A.filter fun x ↦ x.val ∈ ambientDilation T L := by
  unfold CollarScan.truncationSet
  exact Finset.filter_congr fun x _ ↦ ambientDepth_le_iff_mem_ambientDilation T hT x.val L

/-- The scan has a positive number of slots for a charge. -/
theorem scanOf_M_pos (hμ₀ : 1 ≤ μ₀) (hn : 0 < n) (hD : 1 ≤ F.D n) :
    0 < (scanOf hT A anchor F n r₀ μ₀).M := by
  refine chargeSlotCount_pos ?_ hn hD
  have : (1 : ℝ) ≤ μ₀ := by exact_mod_cast hμ₀
  change (0 : ℝ) < 3 * μ₀
  linarith

end Scan

end AreaLawInterface

end LGT

end
