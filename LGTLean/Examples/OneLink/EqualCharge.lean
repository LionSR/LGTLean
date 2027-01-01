/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.GroupComparison

/-!
# `SU(N)` and `U(N)` have the same limit at `μ = 0`, for every `h`

At `A = B = 1` the one-link integrals of arXiv:2008.00773 over `SU(N)` and `U(N)` have the same
limit of `N⁻² log Z` for every `h ≥ 0` (`LGT.OneLink.tendsto_log_sunSeries_sub_of_zero`). The
charge-`q` term `T(q)` is at most `T(0)` (`LGT.OneLink.sunTerm_le_unValue`): in terms of the
partitions `T(q) = Σ_λ w(λ) w(λ + q^N)`, and `λ ↦ λ + q^N` is injective, so that
`2 T(q) ≤ Σ_λ w(λ)² + Σ_λ w(λ + q^N)² ≤ 2 T(0)`. Charges above a multiple of `N` are negligible.

**The conjecture on `Re A = Re B`.** The source states that "probably, there is only one such case
when integrals are equal for all values of `h`, namely `Re A = Re B`" (Introduction), and
conjectures in the Summary that the "limit differs for two groups unless `Re A = Re B`".
For `A = e^μ C`, `B = e^{-μ} C⁻¹`, `C` with positive eigenvalues `c_i`, the source finds that the
integral depends on `C` only through `μ + N⁻¹ Σ_i log c_i` (text before equation `SUN_integral`;
`LGT.OneLink.sunSeriesDiag`). At `μ = 0` and `det C = 1` the integral is therefore that of
`A = B = 1`, and the two limits agree for every `h`
(`LGT.OneLink.tendsto_log_sunSeriesDiag_sub`), although `Re A = C ≠ C⁻¹ = Re B`, for
instance for `C = diag(2, 1/2, 2, 1/2, …)` (`LGT.OneLink.altEigenvalue`). So `Re A = Re B` is not
the only case. The source's formula is taken as the definition of the integral here; it is derived
from the Haar measure in `LGTLean.Examples.OneLink.HaarSource`.
-/

open Finset PowerSeries Filter

open scoped Nat Topology

namespace LGT.OneLink

/-! ### The sum over partitions -/

/-- The weight `w(λ) = det 1/(λ_i + i - j)! · s^{|λ|}` of a partition, `λ` in increasing order. -/
private noncomputable def wt (N : ℕ) (s : ℝ) (k : {k : Fin N → ℕ // Monotone k}) : ℝ :=
  detA N k.1 * s ^ ∑ i, k.1 i

private theorem detA_nonneg {N : ℕ} {k : Fin N → ℕ} (hk : Monotone k) : 0 ≤ detA N k := by
  have h1 : 0 ≤ dimSym fun i ↦ k i.rev :=
    dimSym_nonneg fun _ _ hij ↦ hk (Fin.rev_le_rev.mpr hij)
  rw [dimSym_eq] at h1
  simp only [Fin.rev_rev] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

private def addCharge (N q : ℕ) (k : {k : Fin N → ℕ // Monotone k}) :
    {k : Fin N → ℕ // Monotone k} :=
  ⟨fun i ↦ k.1 i + q, fun _ _ h ↦ Nat.add_le_add_right (k.2 h) q⟩

private theorem addCharge_injective (N q : ℕ) : Function.Injective (addCharge N q) := by
  intro a b h
  ext i
  have := congrFun (congrArg Subtype.val h) i
  simpa [addCharge] using this

private theorem coeffA_mul_coeffB (N r q : ℕ) :
    open Classical in
    coeffA N q * coeffB N r q / r ! =
      ∑ k ∈ (piAntidiag (univ : Finset (Fin N)) r).filter Monotone,
        detA N k * detA N fun i ↦ k i + q := by
  classical
  rw [coeffB_eq_sum, mul_sum, sum_div]
  refine sum_nbij' (fun lam i ↦ lam i.rev) (fun k i ↦ k i.rev) ?_ ?_ ?_ ?_ ?_
  · intro lam h
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h ⊢
    exact ⟨by rw [← h.1]; exact Equiv.sum_comp Fin.revPerm lam,
      fun i j hij ↦ h.2 (Fin.rev_le_rev.mpr hij)⟩
  · intro lam h
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h ⊢
    exact ⟨by rw [← h.1]; exact Equiv.sum_comp Fin.revPerm lam,
      fun i j hij ↦ h.2 (Fin.rev_le_rev.mpr hij)⟩
  · intro lam _; simp
  · intro lam _; simp
  · intro lam h
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at h
    have h2 := coeffA_ne_zero N q
    have h3 : (r ! : ℝ) ≠ 0 := by positivity
    rw [dimSym_eq, h.1]
    field_simp

/-- `T(q) = Σ_λ w(λ) w(λ + q^N)`, `s = N h / 2`. -/
private theorem hasSum_wt (N q : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun k ↦ wt N s k * wt N s (addCharge N q k))
      (s ^ (q * N) * coeffA N q * realH N q (s ^ 2)) := by
  classical
  let f : {k : Fin N → ℕ // Monotone k} → ℝ := fun k ↦ wt N s k * wt N s (addCharge N q k)
  let deg : {k : Fin N → ℕ // Monotone k} → ℕ := fun k ↦ ∑ i, k.1 i
  have hf0 (k) : 0 ≤ f k := mul_nonneg (mul_nonneg (detA_nonneg k.2) (by positivity))
    (mul_nonneg (detA_nonneg (addCharge N q k).2) (by positivity))
  have hfib (r : ℕ) : HasSum (fun k : deg ⁻¹' {r} ↦ f k)
      (s ^ (q * N) * coeffA N q * (coeff r (seriesHt N q) * (s ^ 2) ^ r)) := by
    let S : Finset {k : Fin N → ℕ // Monotone k} :=
      ((piAntidiag (univ : Finset (Fin N)) r).filter Monotone).subtype _
    have hS : ∀ k, k ∈ S ↔ k ∈ deg ⁻¹' {r} := by
      intro k
      simp [S, deg, mem_piAntidiag, k.2]
    have e1 : ∑ k ∈ S, f k =
        s ^ (q * N) * coeffA N q * (coeff r (seriesHt N q) * (s ^ 2) ^ r) := by
      have e2 := coeffA_mul_coeffB N r q
      rw [seriesHt, coeff_mk]
      have e3 : s ^ (q * N) * coeffA N q * (coeffB N r q / r ! * (s ^ 2) ^ r) =
          (coeffA N q * coeffB N r q / r !) * (s ^ (q * N) * (s ^ 2) ^ r) := by ring
      rw [e3, e2, sum_mul]
      symm
      refine sum_bij (fun k hk ↦ ⟨k, (mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k hk; simpa [S] using hk
      · intro a _ b _ h; simpa using h
      · intro k hk; exact ⟨k.1, by simpa [S] using hk, rfl⟩
      · intro k hk
        simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hk
        simp only [f, wt, addCharge, sum_add_distrib, hk.1, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul]
        ring
    rw [← e1]
    have h2 : HasSum (fun k : {k // k ∈ S} ↦ f k) (∑ k ∈ S, f k) := by
      rw [← S.sum_coe_sort]; exact hasSum_fintype _
    exact (Equiv.hasSum_iff (Equiv.subtypeEquivRight hS)
      (f := fun k : deg ⁻¹' {r} ↦ f k)).mp h2
  have htot : HasSum (fun r ↦ s ^ (q * N) * coeffA N q * (coeff r (seriesHt N q) * (s ^ 2) ^ r))
      (s ^ (q * N) * coeffA N q * realH N q (s ^ 2)) :=
    (seriesHt_mem_entire N q (s ^ 2)).of_norm.hasSum.mul_left _
  have hsig : HasSum (fun p : Σ r : ℕ, deg ⁻¹' {r} ↦ f p.2)
      (s ^ (q * N) * coeffA N q * realH N q (s ^ 2)) := by
    have hsum : Summable fun p : Σ r : ℕ, deg ⁻¹' {r} ↦ f p.2 := by
      refine (summable_sigma_of_nonneg fun p ↦ hf0 _).mpr
        ⟨fun r ↦ (hfib r).summable, htot.summable.congr fun r ↦ ((hfib r).tsum_eq).symm⟩
    have h2 := hsum.hasSum.sigma hfib
    rw [← h2.unique htot]
    exact hsum.hasSum
  exact (Equiv.hasSum_iff (Equiv.sigmaFiberEquiv deg)).mp hsig

/-- The term of charge `q` at `μ = 0` is at most the `U(N)` integral, for every `h ≥ 0`. -/
theorem sunTerm_le_unValue (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (q : ℤ) :
    sunTerm N h 0 q ≤ unValue N h := by
  have hs : 0 ≤ (N : ℝ) * h / 2 := by positivity
  have e : ((N : ℝ) * h / 2) ^ 2 = (N : ℝ) ^ 2 * (h ^ 2 / 4) := by ring
  have h0 := hasSum_wt N 0 hs
  have hq := hasSum_wt N q.natAbs hs
  have hA : coeffA N 0 = 1 := by
    rw [coeffA_eq]
    exact prod_eq_one fun i _ ↦ by rw [zero_add]; exact div_self (by positivity)
  have hid (k) : addCharge N 0 k = k := by ext i; simp [addCharge]
  simp only [hid] at h0
  rw [zero_mul, pow_zero, hA, one_mul, one_mul, e, ← evalR_seriesH] at h0
  rw [e, ← evalR_seriesH] at hq
  have h1 : sunTerm N h 0 q = (N * h / 2) ^ (q.natAbs * N) * coeffA N q.natAbs *
      evalR (seriesH N q.natAbs) h := by simp [sunTerm]
  rw [h1, unValue]
  have hinj := addCharge_injective N q.natAbs
  have hs2 : Summable fun k ↦ wt N (N * h / 2) (addCharge N q.natAbs k) *
      wt N (N * h / 2) (addCharge N q.natAbs k) := h0.summable.comp_injective hinj
  have h3 : ∑' k, wt N (N * h / 2) (addCharge N q.natAbs k) *
      wt N (N * h / 2) (addCharge N q.natAbs k) ≤ evalR (seriesH N 0) h := by
    rw [← h0.tsum_eq]
    exact Summable.tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ mul_self_nonneg _) (fun _ ↦ le_rfl) hs2
      h0.summable
  have h4 := hasSum_le (fun k ↦ (by
    nlinarith [sq_nonneg (wt N (N * h / 2) k - wt N (N * h / 2) (addCharge N q.natAbs k))] :
      wt N (N * h / 2) k * wt N (N * h / 2) (addCharge N q.natAbs k) ≤
      (wt N (N * h / 2) k * wt N (N * h / 2) k + wt N (N * h / 2) (addCharge N q.natAbs k) *
        wt N (N * h / 2) (addCharge N q.natAbs k)) * (1 / 2))) hq
    ((h0.add hs2.hasSum).mul_right (1 / 2))
  linarith

/-! ### Large charges -/

/-- `q^{q N} A_N(q) ≤ e^{q N}`. -/
theorem coeffA_le' (N q : ℕ) : (q : ℝ) ^ (q * N) * coeffA N q ≤ Real.exp q ^ N := by
  have h1 : coeffA N q ≤ ((q ! : ℝ) ^ N)⁻¹ := by
    rw [coeffA_eq, ← inv_pow, ← card_range N, ← prod_const]
    simp only [card_range]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add q i)
  have h2 : (q : ℝ) ^ q / q ! ≤ Real.exp q := Real.pow_div_factorial_le_exp _ (by positivity) q
  calc (q : ℝ) ^ (q * N) * coeffA N q ≤ (q : ℝ) ^ (q * N) * ((q ! : ℝ) ^ N)⁻¹ := by gcongr
    _ = ((q : ℝ) ^ q / q !) ^ N := by rw [div_pow, div_eq_mul_inv, pow_mul]
    _ ≤ _ := by gcongr

/-- Charges `|q| ≥ e h N` are negligible. -/
theorem sunTerm_le_of_large (N : ℕ) (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h) (q : ℤ)
    (hq : Real.exp 1 * h * N ≤ q.natAbs) :
    sunTerm N h 0 q ≤ (1 / 2 : ℝ) ^ q.natAbs * unValue N h := by
  rcases Nat.eq_zero_or_pos q.natAbs with h0 | h0
  · have : q = 0 := Int.natAbs_eq_zero.mp h0
    subst this
    simp [sunTerm_zero]
  have hq0 : (0 : ℝ) < q.natAbs := by exact_mod_cast h0
  have h1 : evalR (seriesH N q.natAbs) h ≤ unValue N h := by
    rw [unValue, evalR_seriesH, evalR_seriesH]
    exact realH_le N _ (by positivity)
  have hA := (coeffA_pos N q.natAbs).le
  have h2 := coeffA_le' N q.natAbs
  have hu := (unValue_pos N h).le
  have h3 : (N * h / 2 : ℝ) ^ (q.natAbs * N) * coeffA N q.natAbs ≤ (1 / 2) ^ q.natAbs := by
    have e1 : (N * h / 2 : ℝ) * Real.exp 1 ≤ 1 / 2 * q.natAbs := by linarith
    have e2 : Real.exp q.natAbs ^ N = Real.exp 1 ^ (q.natAbs * N) := by
      rw [pow_mul, ← Real.exp_natCast_mul _ 1, mul_one]
    rw [e2] at h2
    have hpos : (0 : ℝ) < (q.natAbs : ℝ) ^ (q.natAbs * N) := by positivity
    have e3 : (N * h / 2 : ℝ) ^ (q.natAbs * N) * coeffA N q.natAbs *
        (q.natAbs : ℝ) ^ (q.natAbs * N) ≤
        (1 / 2) ^ (q.natAbs * N) * (q.natAbs : ℝ) ^ (q.natAbs * N) := by
      calc _ = (N * h / 2 : ℝ) ^ (q.natAbs * N) *
            ((q.natAbs : ℝ) ^ (q.natAbs * N) * coeffA N q.natAbs) := by ring
        _ ≤ (N * h / 2 : ℝ) ^ (q.natAbs * N) * Real.exp 1 ^ (q.natAbs * N) := by gcongr
        _ = ((N * h / 2 : ℝ) * Real.exp 1) ^ (q.natAbs * N) := by rw [mul_pow]
        _ ≤ (1 / 2 * q.natAbs) ^ (q.natAbs * N) := by gcongr
        _ = _ := by rw [mul_pow]
    refine (le_of_mul_le_mul_right e3 hpos).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right _ hN)
  have h4 : sunTerm N h 0 q = (N * h / 2) ^ (q.natAbs * N) * coeffA N q.natAbs *
      evalR (seriesH N q.natAbs) h := by simp [sunTerm]
  have hv : 0 ≤ evalR (seriesH N q.natAbs) h := by
    rw [evalR_seriesH]; exact (realH_pos _ _ (by positivity)).le
  rw [h4]
  gcongr

/-! ### The limit at `μ = 0` -/

private theorem summable_half_natAbs : Summable fun q : ℤ ↦ (1 / 2 : ℝ) ^ q.natAbs := by
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- At `A = B = 1` the `SU(N)` integral is between the `U(N)` integral and a multiple of it that
grows at most linearly in `N`. -/
theorem sunSeries_bounds {h : ℝ} (hh : 0 ≤ h) : ∃ C : ℝ, ∀ N : ℕ, 0 < N →
    unValue N h ≤ sunSeries N h 0 ∧ sunSeries N h 0 ≤ C * N * unValue N h := by
  let S : ℝ := ∑' q : ℤ, (1 / 2 : ℝ) ^ q.natAbs
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 * (Real.exp 1 * h + 1) + 1 + S, fun N hN ↦ ?_⟩
  have hu := unValue_pos N h
  let M : ℕ := ⌈Real.exp 1 * h * N⌉₊
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- a summable majorant
  let g : ℤ → ℝ := fun q ↦ (if q ∈ I then unValue N h else 0) + (1 / 2) ^ q.natAbs * unValue N h
  have hI : HasSum (fun q : ℤ ↦ if q ∈ I then unValue N h else 0) (#I * unValue N h) := by
    have h2 : HasSum (fun q : ℤ ↦ if q ∈ I then unValue N h else 0)
        (∑ q ∈ I, if q ∈ I then unValue N h else 0) :=
      hasSum_sum_of_ne_finset_zero fun q hq ↦ by simp [hq]
    simpa [sum_ite_mem] using h2
  have hg : HasSum g (#I * unValue N h + S * unValue N h) :=
    hI.add (summable_half_natAbs.hasSum.mul_right _)
  have hle (q : ℤ) : sunTerm N h 0 q ≤ g q := by
    by_cases hq : q ∈ I
    · have h2 := sunTerm_le_unValue N hh q
      have h3 : 0 ≤ (1 / 2 : ℝ) ^ q.natAbs * unValue N h := by positivity
      simp only [g, hq, ite_true]
      linarith
    · have h2 : M ≤ q.natAbs := by
        by_contra hlt
        exact hq (Finset.mem_Icc.mpr (by omega))
      have h3 : Real.exp 1 * h * N ≤ q.natAbs := (Nat.le_ceil _).trans (by exact_mod_cast h2)
      simpa only [g, hq, ite_false, zero_add] using sunTerm_le_of_large N hN hh q h3
  have hsum : Summable (sunTerm N h 0) :=
    Summable.of_nonneg_of_le (sunTerm_nonneg N hh 0) hle hg.summable
  constructor
  · rw [← sunTerm_zero N h 0]
    exact hsum.le_tsum 0 fun q _ ↦ sunTerm_nonneg N hh 0 q
  · have h2 : sunSeries N h 0 ≤ #I * unValue N h + S * unValue N h := by
      rw [← hg.tsum_eq]; exact hsum.tsum_le_tsum hle hg.summable
    refine h2.trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hu.le
    have hcard : #I = 2 * M + 1 := by simp only [I, Int.card_Icc]; omega
    have hM : (M : ℝ) ≤ Real.exp 1 * h * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : S ≤ S * N := le_mul_of_one_le_right hS hN1
    rw [hcard]
    push_cast
    nlinarith

/-- **`SU(N)` and `U(N)` have the same limit at `A = B = 1`, for every `h ≥ 0`.** -/
theorem tendsto_log_sunSeries_sub_of_zero {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ ↦ Real.log (sunSeries N h 0) / (N : ℝ) ^ 2 -
      Real.log (unValue N h) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := sunSeries_bounds hh
  have hCpos (N : ℕ) (hN : 0 < N) : 1 ≤ C * N := by
    have h1 := (hC N hN).1.trans (hC N hN).2
    exact (le_mul_iff_one_le_left (unValue_pos N h)).mp h1
  have hlim : Tendsto (fun N : ℕ ↦ C * N / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop |>.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with N hN
    obtain ⟨h1, h2⟩ := hC N hN
    have hu := unValue_pos N h
    have hs : 0 < sunSeries N h 0 := hu.trans_le h1
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [← sub_div]
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hu h1)) hNpos.le
  · refine div_le_div_of_nonneg_right ?_ hNpos.le
    have h3 := Real.log_le_log hs h2
    rw [Real.log_mul (by linarith [hCpos N hN]) hu.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos (by linarith [hCpos N hN] : 0 < C * N)
    linarith

/-! ### The case `A = C`, `B = C⁻¹` -/

/-- The `SU(N)` one-link integral at `A = e^μ C`, `B = e^{-μ} C⁻¹`, `C` with positive eigenvalues
`c`: by the text before equation `SUN_integral` of arXiv:2008.00773 it is the integral at `C = 1`
with `e^μ` replaced by `e^μ (∏_i c_i)^{1/N}`. -/
noncomputable def sunSeriesDiag (N : ℕ) (h μ : ℝ) (c : Fin N → ℝ) : ℝ :=
  sunSeries N h (μ + (∑ i, Real.log (c i)) / N)

/-- For `A = C`, `B = C⁻¹` with `det C = 1` the limits for `SU(N)` and `U(N)` agree for every
`h ≥ 0`, whether or not `Re A = Re B`. The `U(N)` integral depends on `A B = 1` only. -/
theorem tendsto_log_sunSeriesDiag_sub {h : ℝ} (hh : 0 ≤ h) (c : (N : ℕ) → Fin N → ℝ)
    (hc : ∀ N i, 0 < c N i) (hdet : ∀ᶠ N in atTop, ∏ i, c N i = 1) :
    Tendsto (fun N : ℕ ↦ Real.log (sunSeriesDiag N h 0 (c N)) / (N : ℝ) ^ 2 -
      Real.log (unValue N h) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  refine (tendsto_log_sunSeries_sub_of_zero hh).congr' ?_
  filter_upwards [hdet] with N hN
  have : ∑ i, Real.log (c N i) = 0 := by
    rw [← Real.log_prod fun i _ ↦ (hc N i).ne', hN, Real.log_one]
  rw [sunSeriesDiag, this, zero_div, add_zero]

/-- The eigenvalues `2, 1/2, 2, 1/2, …`, of `C ≠ C⁻¹` with determinant one for even `N`. -/
noncomputable def altEigenvalue (i : ℕ) : ℝ := if Even i then 2 else 1 / 2

theorem prod_altEigenvalue (m : ℕ) : ∏ i : Fin (2 * m), altEigenvalue i = 1 := by
  rw [← Finset.prod_range fun i ↦ altEigenvalue i]
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, prod_range_succ, prod_range_succ, ih]
    simp [altEigenvalue]

theorem altEigenvalue_ne_inv (i : ℕ) : altEigenvalue i ≠ (altEigenvalue i)⁻¹ := by
  rw [altEigenvalue]; split_ifs <;> norm_num

/-- **`Re A = Re B` is not necessary.** For `A = diag(2, 1/2, 2, 1/2, …)` and `B = A⁻¹`, `N = 2 m`,
the limits of `N⁻² log Z` for `SU(N)` and `U(N)` agree for every `h ≥ 0`. -/
theorem tendsto_log_sunSeriesDiag_alt {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun m : ℕ ↦
      Real.log (sunSeriesDiag (2 * m) h 0 fun i ↦ altEigenvalue i) / ((2 * m : ℕ) : ℝ) ^ 2 -
        Real.log (unValue (2 * m) h) / ((2 * m : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  have h2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  refine ((tendsto_log_sunSeries_sub_of_zero hh).comp h2).congr fun m ↦ ?_
  have hpos (i : ℕ) : 0 < altEigenvalue i := by rw [altEigenvalue]; split_ifs <;> norm_num
  have : ∑ i : Fin (2 * m), Real.log (altEigenvalue i) = 0 := by
    rw [← Real.log_prod (s := univ) (f := fun i : Fin (2 * m) ↦ altEigenvalue i)
      fun i _ ↦ (hpos i).ne', prod_altEigenvalue, Real.log_one]
  rw [Function.comp_apply, sunSeriesDiag, this, zero_div, add_zero]

end LGT.OneLink
