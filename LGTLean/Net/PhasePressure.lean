/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseTraceRates
import LGTLean.Net.PhaseNormalization

/-!
# Comparing twisted Potts traces with the pressure on another torus

The setting is the quantum Potts model with spins in a finite commutative group `K` on `(ℤ/M)²`, at
the couplings `(a e^t, b)` and the inverse temperature `M`. For a twist `(γ, k)`, `D(t)` is the
trace with this twist and `A(t)` the trace without twist minus `D(t)` (`LGT.SpaceTime.phaseTrace`
with `u = true` and `u = false`). Let `Z_N(t)` be the trace without twist on the torus of side `N`
and `p_N = log Z_N / N³` (`LGT.SpaceTime.cellPressure`). This file multiplies `D` and `A` by
`e^{-M³ p_N(t)}` (`LGT.SpaceTime.normalizedPhase`) and bounds their derivatives.

By `LGTLean/Net/PhaseTraceRates.lean` there are numbers `F` and `W` for the free and the wired
boundary with `D' ≈ M³ F D` and `A' ≈ M³ W A` on every large torus, and `M³ F ≤ (log Z_M)' ≤ M³ W`
(`LGT.SpaceTime.ReferenceRate`). So the normalized `D` is nearly nonincreasing and the normalized
`A` nearly nondecreasing, also where the two boundary conditions have different rates. If, in
addition, the torus of side `N` has nearly the rate of the corresponding box
(`LGT.SpaceTime.NearBoxRate`), the normalized trace is nearly constant.

## Main results

* `LGT.SpaceTime.hasDerivAt_normalizedPhase`: the derivative of a normalized trace.
* `LGT.SpaceTime.ReferenceRate.slope`: the comparison of `p_N'` with the numbers `F` and `W`.
* `LGT.SpaceTime.normalizedPhase_deriv`: with `δ = 2 M³ η (D + A)` for the normalized traces,
  `D' ≤ δ` and `A' ≥ -δ`; under the additional hypothesis `|D'| ≤ δ`, respectively `|A'| ≤ δ`.
-/

open Filter Topology Finset LGT.Clusters LGT.HomogeneousClusters LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open PottsTrace

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
  {M N R : ℕ} [NeZero M] [NeZero N] {a b η : ℝ} {γ : Fin 2 → K} {k : K}

/-- The trace at the parameter `t + h` is the trace at the parameter `h` with `a e^t` in place of
`a`. -/
theorem phaseTrace_shift (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K)
    (u : Bool) (a b t h : ℝ) :
    phaseTrace M γ k u a b (t + h) = phaseTrace M γ k u (a * Real.exp t) b h := by
  simp only [phaseTrace, Real.exp_add, mul_assoc]

/-- The derivative of the trace at `t` is its derivative at zero with `a e^t` in place of `a`. -/
theorem hasDerivAt_phaseTrace (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K)
    (u : Bool) (a b t : ℝ) :
    HasDerivAt (phaseTrace M γ k u a b)
      (deriv (phaseTrace M γ k u (a * Real.exp t) b) 0) t := by
  have H := (differentiableAt_phaseTrace M γ k u (a * Real.exp t) b).hasDerivAt
  rw [← sub_self t] at H
  have h := H.comp (h := fun z ↦ z - t) t ((hasDerivAt_id' t).sub_const t)
  have he : phaseTrace M γ k u (a * Real.exp t) b ∘ (fun z ↦ z - t) =
      phaseTrace M γ k u a b := funext fun z ↦ by
    rw [Function.comp_apply, ← phaseTrace_shift, show t + (z - t) = z by ring]
  simpa only [he, mul_one, sub_self] using h

/-- For `a, b > 0`, the trace with a twist and the trace without twist minus the trace with a twist
are nonnegative. -/
theorem phaseTrace_nonneg (M : ℕ) [NeZero M] (γ : Fin 2 → K) (k : K)
    (u : Bool) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 ≤ phaseTrace M γ k u a b t := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  refine ge_of_tendsto (tendsto_meshPhase M γ k u a hb t) (Eventually.of_forall fun m ↦ ?_)
  refine mul_nonneg (meshFactor_pos _ _ hq hb).le (sum_nonneg fun O _ ↦ ?_)
  split
  · exact (clusterWeight_pos (odds_pos hq (by positivity) hb (by positivity)) ∅ _).le
  · exact le_rfl

/-- The trace without twist is positive. -/
theorem phaseTrace_one_pos (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (M : ℕ) [NeZero M] (a b t : ℝ) : 0 < phaseTrace M (1 : Fin 2 → K) 1 true a b t := by
  have hu : shiftOperator (fun _ ↦ 1) (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 := by
    ext x y
    simp [shiftOperator, Matrix.one_apply, show (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 from rfl]
  simp only [phaseTrace, ite_true, twistedTrace, hu, one_mul]
  exact trace_exp_pottsMatrix_pos _ _ _ _

/-- The pressure of the torus of side `N` for each of the `N³` cells of space and time:
`log Z_N(a, b) / N³`, where `Z_N` is the trace without twist. -/
def cellPressure (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (N : ℕ) [NeZero N] (a b : ℝ) : ℝ :=
  Real.log (twistedTrace N (1 : Fin 2 → K) 1 a b) / N ^ 3

/-- The trace `phaseTrace M γ k u a b t` times `e^{-M³ p_N}`, where `p_N` is the pressure of the
torus of side `N` at the couplings `(a e^t, b)`. -/
def normalizedPhase (M N : ℕ) [NeZero M] [NeZero N] (γ : Fin 2 → K) (k : K)
    (u : Bool) (a b t : ℝ) : ℝ :=
  Real.exp (-((M : ℝ) ^ 3) * cellPressure K N (a * Real.exp t) b) * phaseTrace M γ k u a b t

/-- The derivative of the pressure of the torus of side `N` with respect to `log a`. -/
def referenceSlope (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (N : ℕ) [NeZero N] (a b : ℝ) : ℝ :=
  let T := phaseTrace N (1 : Fin 2 → K) 1 true a b
  deriv T 0 / (N ^ 3 * T 0)

/-- The derivative of the normalized trace: with `a' = a e^t`, it is `e^{-M³ p_N} (D' - M³ p_N' D)`,
where `D` is the trace and the derivatives are with respect to `log a'`. -/
theorem hasDerivAt_normalizedPhase (M N : ℕ) [NeZero M] [NeZero N]
    (γ : Fin 2 → K) (k : K) (u : Bool) (a b t : ℝ) :
    let a' := a * Real.exp t
    let D := phaseTrace M γ k u a' b
    let z := Real.exp (-((M : ℝ) ^ 3) * cellPressure K N a' b)
    HasDerivAt (normalizedPhase M N γ k u a b)
      (z * (deriv D 0 - (M : ℝ) ^ 3 * referenceSlope K N a' b * D 0)) t := by
  intro a' D z
  have h := hasDerivAt_phaseTrace N (1 : Fin 2 → K) 1 true a b t
  have hz := (((h.log (phaseTrace_one_pos K N a b t).ne').div_const ((N : ℝ) ^ 3)).const_mul
    (-((M : ℝ) ^ 3))).exp
  have hd := hz.mul (hasDerivAt_phaseTrace M γ k u a b t)
  refine hd.congr_deriv ?_
  simp only [D, z, cellPressure, referenceSlope, phaseTrace, Real.exp_zero, mul_one, a', ite_true]
  ring

/-- Let `F` be a rate for the free boundary (`u = true`) or the wired boundary (`u = false`) in the
sense of `LGT.SpaceTime.ReferenceRate`, and `N > 2 (R + 1)`. Then the derivative of the pressure of
the torus of side `N` is at least `F`, respectively at most `F`. It is within `ε` of `F` if the
torus has the rate of the box up to `ε`. -/
theorem ReferenceRate.slope {u : Bool} {F : ℝ} (H : ReferenceRate K a b R u F)
    (hN : 2 * (R + 1) < N) :
    (if u then F ≤ referenceSlope K N a b else referenceSlope K N a b ≤ F) ∧
    ∀ ε, NearBoxRate K N a b R u ε → |referenceSlope K N a b - F| ≤ ε := by
  let T := phaseTrace N (1 : Fin 2 → K) 1 true a b
  have ht : 0 < T 0 := phaseTrace_one_pos _ _ _ _ _
  have hn : 0 < (N : ℝ) ^ 3 * T 0 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _) ht
  obtain ⟨hl, hr⟩ := H N hN
  change (if u then F ≤ deriv T 0 / _ else deriv T 0 / _ ≤ F) ∧
    ∀ ε, NearBoxRate K N a b R u ε → |deriv T 0 / _ - F| ≤ ε
  constructor
  · split_ifs at hl ⊢
    · rw [le_div_iff₀ hn]
      simpa only [mul_assoc, mul_comm, mul_left_comm, T] using hl
    · rw [div_le_iff₀ hn]
      simpa only [mul_assoc, mul_comm, mul_left_comm, T] using hl
  intro ε hε
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn]
  simpa only [mul_assoc, mul_comm, mul_left_comm, T] using hr ε hε

private theorem scale_error {E D Z P B F S η ε : ℝ}
    (hD : 0 ≤ D) (hZ : D ≤ Z) (hP : 0 < P) (hB : 0 < B)
    (hE : |E - B * F * D| ≤ η * Z) (hη : η + B * ε ≤ 2 * η) (hε : 0 ≤ ε) :
    (F - S ≤ ε → P * (E - B * S * D) ≤ 2 * η * (P * Z)) ∧
    (S - F ≤ ε → -(2 * η * (P * Z)) ≤ P * (E - B * S * D)) := by
  have h (x : ℝ) (hx : x ≤ ε) : B * x * D ≤ B * ε * Z :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hB.le) hD).trans
      (mul_le_mul_of_nonneg_left hZ (by positivity))
  rw [mul_left_comm (2 * η), ← mul_neg]
  have h1 := mul_le_mul_of_nonneg_right hη (hD.trans hZ)
  constructor
  · intro hx
    exact mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp hE).2, h1, h _ hx]) hP.le
  · intro hx
    exact mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp hE).1, h1, h _ hx]) hP.le

/-- Let `a, b > 0`, `η ≥ 0`, `R > 3` and `M, N > 2 (R + 1)`. Let `D` and `A` be the normalized
traces with a twist `(γ, k) ≠ 1` and with its complement, and `δ = 2 M³ η (D + A)`. If the
inequalities `PhaseRates` hold for all large numbers of time steps with the error `M³ η`, then
`D' ≤ δ` and `A' ≥ -δ`. If the torus of side `N` has the rate of the free, respectively the wired
box up to `η`, then `|D'| ≤ δ`, respectively `|A'| ≤ δ`. -/
theorem normalizedPhase_deriv (ha : 0 < a) (hb : 0 < b) (t : ℝ)
    (hM : 2 * (R + 1) < M) (hN : 2 * (R + 1) < N) (hR : 3 < R)
    (h : γ ≠ 1 ∨ k ≠ 1) (u : Bool) (hη : 0 ≤ η)
    (hmesh : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], PhaseRates K M r (Fintype.card K)
      (a * Real.exp t) b R (M ^ 3 * η)) :
    let D := normalizedPhase M N γ k true a b
    let A := normalizedPhase M N γ k false a b
    let E := deriv (normalizedPhase M N γ k u a b) t
    let δ := 2 * (M ^ 3 * η) * (D t + A t)
    (if u then E ≤ δ else -δ ≤ E) ∧
      (NearBoxRate K N (a * Real.exp t) b R u η → |E| ≤ δ) := by
  intro D A E δ
  let a' := a * Real.exp t
  let Y := phaseTrace M γ k u a' b
  let P := Real.exp (-((M : ℝ) ^ 3) * cellPressure K N a' b)
  let Z := twistedTrace M (1 : Fin 2 → K) 1 a' b
  have ha' : 0 < a' := by unfold a'; positivity
  obtain ⟨F, -, hF, hf⟩ := exists_trace_coefficient K ha' hb hR u
  obtain ⟨hle, hclose⟩ := hF.slope hN
  have hsum : D t + A t = P * Z := by
    simp only [D, A, normalizedPhase, phaseTrace, ite_true, Bool.false_eq_true, ite_false,
      P, Z, a', ← mul_add, add_sub_cancel]
  have hy : 0 ≤ Y 0 := phaseTrace_nonneg M γ k u ha' hb 0
  have hy' : Y 0 ≤ Z := by
    have h' := phaseTrace_nonneg M γ k (!u) ha' hb 0
    cases u <;> simp only [Y, Z, phaseTrace, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Real.exp_zero, mul_one] at h' ⊢ <;> linarith
  have hsc := scale_error (S := referenceSlope K N a' b) hy hy' (show 0 < P from Real.exp_pos _)
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _ : 0 < (M : ℝ) ^ 3)
    (hf M hM _ hmesh γ k h) (by linarith) hη
  have he : E = P * (deriv Y 0 - M ^ 3 * referenceSlope K N a' b * Y 0) :=
    (hasDerivAt_normalizedPhase M N γ k u a b t).deriv
  unfold δ
  rw [hsum, he]
  constructor
  · split_ifs at hle ⊢
    · exact hsc.1 ((sub_nonpos.mpr hle).trans hη)
    · exact hsc.2 ((sub_nonpos.mpr hle).trans hη)
  intro hbox
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (hclose η hbox)
  exact abs_le.mpr ⟨hsc.2 h₁, hsc.1 h₂⟩

end LGT.SpaceTime

end
