/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.OrderedInvariantLevel
import LGTLean.Net.TwistedPottsLevels
import LGTLean.Net.UniformBadDecay

/-!
# The traces over the invariant functions on the ordered side of the quantum Potts model

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`,
`d ≥ 2`, `X_γ = α Σ_e δ_γ(e) + β Σ_y E_y` with twists `γ` (`LGT.SpaceTime.pottsMatrix`). `P` is the
projection on the functions that are invariant under the global group.

* `LGT.SpaceTime.exists_invariant_traces`: **let bad chains decay at the couplings `α'`, `β`
  (`LGT.SpaceTime.BadDecaysWith`), and let the ends of a bond in time be joined by the other bonds
  with nearly the same probability for `M` and for `k M` units of time, `k ≤ 3`
  (`LGT.SpaceTime.RejoinedAgree`). Then for all large `M` and all `α' ≤ α ≤ ρ α'` there is `E` with
  `tr P e^{k M X_1} = e^{k M E}` up to a factor `exp(± A M e^{-c' M})`, `k = 1, 2, 3`, and the
  traces with a twist `γ ≠ 1` are at most `q e^{-c' M}` times this.** The constants do not depend
  on `α`.

So the traces are those of one level, and the twisted ones do not matter.

*Proof.* `X(α, β) = r X(α', β / r)` with `r = α / α' ≥ 1`, and the levels of `X(α', β')` are known
for all `β' ≤ β` at the same time (`LGT.SpaceTime.RejoinedAgree.exists_levels`): `q` levels near
`E`, whose traces are `q e^{k M E}`, of which the invariant functions have the share `1/q`
(`LGT.SpaceTime.exists_trace_globalSum_le_uniform`). The traces with a twist are bounded in
`LGTLean/Net/UniformBadDecay.lean`.
-/

open Finset Filter Matrix LGT.PottsTrace LGT.RandomCluster
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

/-- **Sums of exponentials with `N` levels near `E`** and a gap: `f` is the sum at the time `t`,
and `g` one with weights of at most `N`. -/
theorem sums_of_levels {ι : Type*} [Fintype ι] {μ w : ι → ℝ} {S : Finset ι} {N E x y L T : ℝ}
    (hN : 1 ≤ N) (hS : (S.card : ℝ) = N) (hx : 0 ≤ x) (hL : 1 ≤ L) (hT : L ≤ T)
    (hnear : ∀ i ∈ S, |μ i - E| ≤ x) (hfar : ∀ i ∉ S, μ i ≤ E)
    (hsum : ∑ i, Real.exp (L * (μ i - E)) ≤ N + x) (hw : ∀ i, 0 ≤ w i)
    (hshare : ∑ i, Real.exp (T * μ i) * w i ≤ (1 + y) * ∑ i, Real.exp (T * μ i)) (hy : 0 ≤ y)
    {k : ℕ} (hk : 1 ≤ k) :
    N * Real.exp (k * T * (E - x)) ≤ ∑ i, Real.exp (k * T * μ i) ∧
      ∑ i, Real.exp (k * T * μ i) ≤ N * (1 + 2 * L * x) * Real.exp (k * T * (E + x)) ∧
        ∑ i, Real.exp (k * T * μ i) * w i ≤
          (1 + y) * (N * (1 + 2 * L * x)) * Real.exp (k * T * (E + x)) := by
  classical
  have hT0 : 0 ≤ T := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : ∀ i, μ i ≤ E + x := fun i ↦ by
    by_cases h : i ∈ S
    · linarith [(abs_le.1 (hnear i h)).2]
    · linarith [hfar i h]
  -- the sum at the time `T`
  have h1 : ∑ i, Real.exp (T * μ i) ≤ N * (1 + 2 * L * x) * Real.exp (T * (E + x)) := by
    have h2 : ∑ i ∈ S, Real.exp (T * μ i) ≤ N * Real.exp (T * (E + x)) := by
      rw [← hS, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i _ ↦
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle i) hT0)
    have h3 : N * (1 - L * x) ≤ ∑ i ∈ S, Real.exp (L * (μ i - E)) := by
      rw [← hS, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun i hi ↦ ?_
      have h4 := (abs_le.1 (hnear i hi)).1
      have h5 := Real.add_one_le_exp (L * (μ i - E))
      nlinarith
    have h4 : ∑ i ∈ Sᶜ, Real.exp (L * (μ i - E)) ≤ x + N * (L * x) := by
      have := sum_add_sum_compl S fun i ↦ Real.exp (L * (μ i - E))
      linarith
    have h5 : ∑ i ∈ Sᶜ, Real.exp (T * μ i) ≤
        Real.exp (T * E) * ∑ i ∈ Sᶜ, Real.exp (L * (μ i - E)) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := hfar i (mem_compl.1 hi)
      nlinarith
    have h6 : Real.exp (T * E) ≤ Real.exp (T * (E + x)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hT0)
    have h7 : x + N * (L * x) ≤ N * (2 * L * x) := by
      have : x ≤ L * x := le_mul_of_one_le_left hx hL
      nlinarith [mul_nonneg (by linarith : 0 ≤ L) hx]
    have h8 : 0 ≤ x + N * (L * x) := by
      have := mul_nonneg (by linarith : 0 ≤ L) hx
      nlinarith
    rw [← sum_add_sum_compl S fun i ↦ Real.exp (T * μ i)]
    calc _ ≤ N * Real.exp (T * (E + x)) + Real.exp (T * (E + x)) * (N * (2 * L * x)) :=
          add_le_add h2 (h5.trans (mul_le_mul h6 (h4.trans h7) (sum_nonneg fun _ _ ↦
            (Real.exp_pos _).le) (Real.exp_pos _).le))
      _ = _ := by ring
  -- the later times
  have h2 : ∀ i, Real.exp (k * T * μ i) ≤
      Real.exp ((k - 1) * T * (E + x)) * Real.exp (T * μ i) := fun i ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hle i) (mul_nonneg (sub_nonneg.2 hk1) hT0)
    linarith
  have h3 : Real.exp ((k - 1) * T * (E + x)) * Real.exp (T * (E + x)) =
      Real.exp (k * T * (E + x)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun _ _ _ ↦ (Real.exp_pos _).le)
    rw [← hS, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun i hi ↦ Real.exp_le_exp.2 ?_
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hnear i hi)).1]) (by positivity)
  · calc _ ≤ Real.exp ((k - 1) * T * (E + x)) * ∑ i, Real.exp (T * μ i) := by
          rw [mul_sum]; exact sum_le_sum fun i _ ↦ h2 i
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by rw [← h3]; ring
  · calc _ ≤ Real.exp ((k - 1) * T * (E + x)) * ∑ i, Real.exp (T * μ i) * w i := by
          rw [mul_sum]
          refine sum_le_sum fun i _ ↦ ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h2 i) (hw i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hshare.trans (mul_le_mul_of_nonneg_left h1
          (by linarith))) (Real.exp_pos _).le
      _ = _ := by rw [← h3]; ring

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d M : ℕ} [NeZero M]

/-- The trace over the invariant functions has at least the share `1/q`. -/
theorem trace_le_trace_globalSum (γ : Fin d → K) {α β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    (NormedSpace.exp (u • pottsMatrix (M := M) γ α β)).trace ≤
      (globalSum d M K * NormedSpace.exp (u • pottsMatrix (M := M) γ α β)).trace := by
  have h0 : ∀ s s', 0 ≤ NormedSpace.exp (u • pottsMatrix (M := M) γ α β) s s' := fun s s' ↦
    ClassHeat.exp_apply_nonneg _ (fun s s' h ↦ mul_nonneg hu
      (TwistedPotts.linkMatrix_nonneg (spaceTwist γ) hβ h)) s s'
  have h1 : ∀ s s', (1 : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ) s s' ≤
      globalSum d M K s s' := fun s s' ↦ by
    rw [globalSum, Matrix.sum_apply]
    refine le_trans ?_ (single_le_sum (f := fun k : K ↦ shiftOperator (fun _ ↦ 1) (fun _ ↦ k) s s')
      (fun k _ ↦ ?_) (mem_univ (1 : K)))
    · have h2 : (fun _ ↦ 1 : (Fin d → ZMod M) → K) = 1 := rfl
      simp only [shiftOperator, of_apply, Matrix.one_apply, h2, mul_one]
      exact le_rfl
    · simp only [shiftOperator, of_apply]
      split_ifs <;> norm_num
  conv_lhs => rw [← one_mul (NormedSpace.exp _)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_right (h1 s s') (h0 _ _)

/-- The sum over the global shifts is at most `|K|` times a projection, hence the bound of the
traces. -/
theorem trace_globalSum_mul_exp_le (γ : Fin d → K) (α β u : ℝ) :
    (globalSum d M K * NormedSpace.exp (u • pottsMatrix (M := M) γ α β)).trace ≤
      Fintype.card K * (NormedSpace.exp (u • pottsMatrix (M := M) γ α β)).trace := by
  have hγh := isHermitian_pottsMatrix (M := M) γ α β
  rw [hγh.trace_mul_exp_smul, hγh.trace_exp_smul, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (Fintype.card K : ℝ)]
  exact mul_le_mul_of_nonneg_left (hγh.element_le (isHermitian_globalSum (d := d) (M := M) (K := K))
    globalSum_mul_self (Nat.cast_pos.2 Fintype.card_pos) i) (Real.exp_pos _).le

/-- A common factor of the couplings of the transfer matrix. -/
theorem pottsMatrix_eq_smul (γ : Fin d → K) {α r : ℝ} (β : ℝ) (hr : r ≠ 0) :
    pottsMatrix (M := M) γ α β = r • pottsMatrix γ (α / r) (β / r) := by
  rw [pottsMatrix, pottsMatrix, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr,
    mul_div_cancel₀ _ hr]

/-- The errors of `LGT.SpaceTime.exists_invariant_traces` in the exponent. -/
theorem one_add_mul_exp_le {ρ k M r E x : ℝ} (hM : 1 ≤ M) (hx : 0 < x) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hk : k ≤ 3) : k * (M * r) * x ≤ 3 * ρ * (M * x) ∧
      (1 + 2 * M * x) * Real.exp (k * (M * r) * (E + x)) ≤
        Real.exp (k * M * (r * E) + (3 * ρ * (M * x) + 2 * (M * x))) ∧
      (1 + x) * ((1 + 2 * M * x) * Real.exp (k * (M * r) * (E + x))) ≤
        Real.exp (k * M * (r * E) + (3 * ρ * (M * x) + 2 * (M * x) + M * x)) := by
  have hMx : 0 ≤ M * x := by positivity
  have hxM : x ≤ M * x := le_mul_of_one_le_left hx.le hM
  have herr : k * (M * r) * x ≤ 3 * ρ * (M * x) := by
    have : k * r ≤ 3 * ρ := mul_le_mul hk hrρ hr.le (by norm_num)
    calc _ = (k * r) * (M * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hMx
  have hup : (1 + 2 * M * x) * Real.exp (k * (M * r) * (E + x)) ≤
      Real.exp (k * M * (r * E) + (3 * ρ * (M * x) + 2 * (M * x))) := by
    have h5 := Real.add_one_le_exp (2 * (M * x))
    calc _ ≤ Real.exp (2 * (M * x)) * Real.exp (k * (M * r) * (E + x)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (2 * (M * x) + k * (M * r) * (E + x)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine ⟨herr, hup, ?_⟩
  have h5 := Real.add_one_le_exp x
  calc _ ≤ Real.exp x * Real.exp (k * M * (r * E) + (3 * ρ * (M * x) + 2 * (M * x))) :=
        mul_le_mul (by linarith) hup (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

/-- **The traces over the invariant functions are those of one level.** See the module docstring. -/
theorem exists_invariant_traces (hd : 2 ≤ d) {α' β C c ρ : ℝ} {R : ℕ} (hc : 0 < c) (hα' : 0 < α')
    (hβ : 0 < β) (hρ : 1 ≤ ρ) (H : BadDecaysWith K d (Fintype.card K) α' β C c R)
    (HR : RejoinedAgree K d α' β) : ∃ A c' : ℝ, 0 ≤ A ∧ 0 < c' ∧ ∃ M₀ : ℕ,
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ α ∈ Set.Icc α' (ρ * α'), ∃ E : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        Real.exp (k * M * E - A * M * Real.exp (-(c' * M))) ≤ (Fintype.card K : ℝ)⁻¹ *
          (globalSum d M K * NormedSpace.exp ((k * M : ℝ) •
            pottsMatrix (1 : Fin d → K) α β)).trace ∧
        (Fintype.card K : ℝ)⁻¹ * (globalSum d M K * NormedSpace.exp ((k * M : ℝ) •
          pottsMatrix (1 : Fin d → K) α β)).trace ≤
            Real.exp (k * M * E + A * M * Real.exp (-(c' * M))) ∧
        ∀ γ : Fin d → K, γ ≠ 1 → (Fintype.card K : ℝ)⁻¹ *
          (globalSum d M K * NormedSpace.exp ((k * M : ℝ) • pottsMatrix γ α β)).trace ≤
            Fintype.card K * Real.exp (-(c' * M)) *
              Real.exp (k * M * E + A * M * Real.exp (-(c' * M))) := by
  obtain ⟨Δ, c₁, hΔ, hc₁, M₁, hlev⟩ := HR.exists_levels hα'
  obtain ⟨c₂, hc₂, M₂, hshare⟩ := exists_trace_globalSum_le_uniform (K := K) (d := d) (by omega)
    hc C R
  obtain ⟨c₃, hc₃, M₃, htw⟩ := exists_trace_twist_le (K := K) hd hc C R
  set q : ℝ := (Fintype.card K : ℝ) with hq
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have hq0 : 0 < q := by linarith
  set c' := min c₁ (min c₂ c₃) with hc'
  have hc'0 : 0 < c' := lt_min hc₁ (lt_min hc₂ hc₃)
  refine ⟨3 * ρ + 3, c', by positivity, hc'0, max M₁ (max M₂ M₃), fun M _ hM α ⟨hα1, hα2⟩ ↦ ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨hM1, hM2, hM3⟩ := hM
  have hα : 0 < α := hα'.trans_le hα1
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le (n := M)
  have hM0 : (0 : ℝ) ≤ M := by linarith
  set r := α / α' with hr
  have hr1 : 1 ≤ r := (one_le_div hα').2 hα1
  have hrρ : r ≤ ρ := (div_le_iff₀ hα').2 hα2
  have hr0 : 0 < r := by linarith
  have hβr : β / r ∈ Set.Ioc 0 β := ⟨by positivity, div_le_self hβ.le hr1⟩
  -- the model with the coupling `α'`
  set X := pottsMatrix (M := M) (1 : Fin d → K) α' (β / r) with hX
  set hXh := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α' (β / r) with hXhdef
  obtain ⟨E, S, hcard, hnear, hfar, hsum⟩ := hlev M hM1 (β / r) hβr
  have hexp : ∀ t : ℝ, t • pottsMatrix (M := M) (1 : Fin d → K) α β = (t * r) • X := fun t ↦ by
    rw [pottsMatrix_eq_smul _ _ hr0.ne', smul_smul, hr, div_div_cancel₀ hα.ne']
  set μ := hXh.eigenvalues with hμ
  set x := Real.exp (-(c' * M)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hexple : ∀ {κ : ℝ}, c' ≤ κ → Real.exp (-(κ * M)) ≤ x := fun h ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hM0))
  have hP := isHermitian_globalSum (d := d) (M := M) (K := K)
  have hP2 : globalSum d M K * globalSum d M K = q • globalSum d M K := globalSum_mul_self
  have hdecay : BadDecaysWith K d (Fintype.card K) α β C c R := H.mono hq0 hα' hα1 hβ le_rfl
  have h1 := hshare α β hα hβ hdecay M hM2
  rw [hexp, hXh.trace_mul_exp_smul, hXh.trace_exp_smul] at h1
  have hlevels := fun {k : ℕ} (hk : 1 ≤ k) ↦ sums_of_levels (μ := μ)
    (w := fun i ↦ hXh.element (globalSum d M K) i i) (S := S) (N := q) (E := E) (x := x)
    (y := x) (L := M) (T := M * r) hq1 (by rw [hcard]) hx0.le hMr (le_mul_of_one_le_right hM0 hr1)
    (fun i hi ↦ (hnear i hi).trans (hexple (min_le_left _ _)))
    (fun i hi ↦ (hfar i hi).trans (by linarith))
    (hsum.trans (add_le_add_right (hexple (min_le_left _ _)) _))
    (fun i ↦ hXh.element_nonneg hP hP2 hq0 i)
    (h1.trans (mul_le_mul_of_nonneg_right (add_le_add_right
      (hexple ((min_le_right _ _).trans (min_le_left _ _))) _)
        (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))) hx0.le hk
  refine ⟨r * E, fun k hk1 hk3 ↦ ?_⟩
  obtain ⟨h2, h3, h4⟩ := hlevels hk1
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk3r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hkM : (0 : ℝ) ≤ k * M := by positivity
  have hTr1 : (NormedSpace.exp ((k * M : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace =
      ∑ i, Real.exp (k * (M * r) * μ i) := by
    rw [hexp, hXh.trace_exp_smul, mul_assoc]
  have hTr2 : (globalSum d M K * NormedSpace.exp ((k * M : ℝ) •
      pottsMatrix (M := M) (1 : Fin d → K) α β)).trace =
        ∑ i, Real.exp (k * (M * r) * μ i) * hXh.element (globalSum d M K) i i := by
    rw [hexp, hXh.trace_mul_exp_smul, mul_assoc]
  have hMx : 0 ≤ M * x := by positivity
  obtain ⟨herr, hup, hup2⟩ := one_add_mul_exp_le (k := k) (E := E) hMr hx0 hr0 hrρ hk3r
  have hinv : ∀ {y z : ℝ}, y ≤ q * z → q⁻¹ * y ≤ z := fun h ↦ by
    rwa [inv_mul_le_iff₀ hq0]
  have hA : (3 * ρ + 3) * M * x = 3 * ρ * (M * x) + 2 * (M * x) + M * x := by ring
  rw [hA]
  refine ⟨?_, ?_, fun γ hγ ↦ ?_⟩
  · have h5 := trace_le_trace_globalSum (M := M) (1 : Fin d → K) (α := α) (u := k * M) hβ.le hkM
    rw [hTr1] at h5
    rw [inv_mul_eq_div, le_div_iff₀ hq0, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq0.le) (h2.trans h5)
    linarith
  · rw [hTr2]
    refine hinv (h4.trans ?_)
    calc _ = q * ((1 + x) * ((1 + 2 * M * x) * Real.exp (k * (M * r) * (E + x)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hup2 hq0.le
  · have h5 := htw α β hα hβ hdecay M hM3 γ hγ k hk1
    push_cast at h5
    rw [hTr1] at h5
    refine hinv ((trace_globalSum_mul_exp_le γ α β _).trans
      (mul_le_mul_of_nonneg_left (h5.trans ?_) hq0.le))
    calc _ ≤ x * (q * (1 + 2 * M * x) * Real.exp (k * (M * r) * (E + x))) :=
          mul_le_mul (hexple ((min_le_right _ _).trans (min_le_right _ _))) h3
            (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hx0.le
      _ = q * x * ((1 + 2 * M * x) * Real.exp (k * (M * r) * (E + x))) := by ring
      _ ≤ q * x * Real.exp (k * M * (r * E) + (3 * ρ * (M * x) + 2 * (M * x))) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

end LGT.SpaceTime
