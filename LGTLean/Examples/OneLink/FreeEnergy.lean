/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.ChargeConcavity
import LGTLean.Examples.OneLink.ChargeWeight

/-!
# The large-`N` free energy of the `SU(N)` one-link integral as a supremum

Section 3 of arXiv:2008.00773 replaces the sum over the charge in equation `SUN_integral_2` by
its largest term, `F(h, μ) = F(h, μ, x₀)` (equation `Fren_sun2`). For `h > 0` and every real `μ`
this file proves
`N⁻² log Z_{SU(N)}(h, μ) → sup_{x > 0} (|μ| x + x log (h/2) + f(x) + Φ(h, x))`
(`LGT.OneLink.tendsto_log_sunSeries`), with `f` of equation `fx_as` (`LGT.OneLink.weightF`) and
`Φ(h, x)` the limit of `N⁻² log H_N(h, q)` (`LGT.OneLink.chargeF`), equal to `h² / 4 - P(x)` at
small `h` by `LGT.OneLink.tendsto_log_seriesH_rpow`. The `U(N)` limit is the supremum at `μ = 0`
(`LGT.OneLink.tendsto_log_unValue`).

The limit of a single term is only available for `x > 0`. Charges with `q / N → 0` are controlled by
the concavity of `log T_N(q)` in `q`: `log T_N(0) ≤ 2 log T_N(p) - log T_N(2 p)`
(`LGT.OneLink.logTerm_zero_le`).

That the supremum is the limit `x → 0` exactly up to the critical line `critical_line` of the source
is in `LGTLean.Examples.OneLink.CriticalLine`, the order of the transition in
`LGTLean.Examples.OneLink.TransitionOrder`.
-/

open Finset PowerSeries Filter

open scoped Topology

namespace LGT.OneLink

/-- The parameter `K` of the coupling `h² / 4` at `x > 0`. -/
noncomputable def paramK (h x : ℝ) : ℝ :=
  open Classical in
  if hx : 0 < x then (exists_couplingK hx (by positivity : 0 ≤ h ^ 2 / 4)).choose else 0

theorem paramK_spec (h : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ paramK h x ∧ paramK h x < 1 ∧ couplingK x (paramK h x) = h ^ 2 / 4 := by
  rw [paramK, dite_eq_left hx]
  exact (exists_couplingK hx (by positivity : 0 ≤ h ^ 2 / 4)).choose_spec

/-- The limit of `N⁻² log T_N(q)`, `q / N → x > 0`: `x log (h/2) + f(x) + Φ(h, x)`. -/
noncomputable def chargeF (h x : ℝ) : ℝ :=
  x * Real.log (h / 2) + weightF x + limitF x (paramK h x)

variable {h : ℝ}

theorem tendsto_logTerm {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N q : ι → ℕ} {x : ℝ}
    (hh : 0 < h) (hx : 0 < x) (hN : Tendsto N l atTop)
    (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x)) :
    Tendsto (fun i ↦ logTerm (N i) h (q i) / (N i : ℝ) ^ 2) l (𝓝 (chargeF h x)) := by
  obtain ⟨k0, k1, hk⟩ := paramK_spec h hx
  have h1 := tendsto_log_realH hx hN hq k0 k1
  have h2 := ((hq.mul_const (Real.log (h / 2))).add (tendsto_log_coeffA hx hN hq)).add h1
  refine h2.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  have hi' : (0 : ℝ) < N i := by exact_mod_cast hi
  have a1 := (coeffA_pos (N i) (q i)).ne'
  have a2 := (realH_pos (N i) (q i) (by positivity : 0 ≤ (N i : ℝ) ^ 2 * (h ^ 2 / 4))).ne'
  have a3 : (N i * h / 2 : ℝ) ^ (q i * N i) ≠ 0 := by positivity
  have a4 : Real.log (N i * h / 2) = Real.log (N i) + Real.log (h / 2) := by
    rw [mul_div_assoc, Real.log_mul hi'.ne' (by positivity)]
  rw [hk, logTerm, chargeTerm_eq, Real.log_mul (mul_ne_zero a3 a1) a2, Real.log_mul a3 a1,
    Real.log_pow, a4]
  push_cast
  field_simp
  ring

private theorem tendsto_floor {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ ↦ ((⌊x * N⌋₊ : ℕ) : ℝ) / N) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

theorem chargeF_antitone (hh : 0 < h) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    chargeF h y ≤ chargeF h x := by
  have h1 := tendsto_logTerm hh hx tendsto_id (tendsto_floor hx.le)
  have h2 := tendsto_logTerm hh (hx.trans_le hxy) tendsto_id (tendsto_floor (hx.trans_le hxy).le)
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine div_le_div_of_nonneg_right (logTerm_antitone hN hh ?_) (by positivity)
  exact Nat.floor_mono (by gcongr)

/-- An upper bound for the limits of all charges. -/
theorem chargeF_le (hh : 0 < h) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chargeF h x ≤ 2 * chargeF h y - chargeF h (2 * y) := by
  have h1 := tendsto_logTerm hh hx tendsto_id (tendsto_floor hx.le)
  have hq := tendsto_floor hy.le
  have h2 := tendsto_logTerm hh hy tendsto_id hq
  have h3 := tendsto_logTerm hh (by positivity : 0 < 2 * y) tendsto_id
    (q := fun N : ℕ ↦ 2 * ⌊y * N⌋₊)
    ((hq.const_mul 2).congr fun N ↦ by simp only [id]; push_cast; ring)
  refine le_of_tendsto_of_tendsto h1 ((h2.const_mul 2).sub h3) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h4 := (logTerm_antitone hN hh (Nat.zero_le ⌊x * N⌋₊)).trans
    (logTerm_zero_le hN hh ⌊y * N⌋₊)
  simp only [id]
  rw [← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right h4 (by positivity)

/-! ### Large charges at `μ ≠ 0` -/

/-- Beyond `x = e^{1 + |μ|} h` the charges are negligible also at `μ ≠ 0`. -/
theorem exp_mul_chargeTerm_le {N : ℕ} (hN : 0 < N) (hh : 0 < h) (m : ℝ) (q : ℕ)
    (hq : Real.exp (1 + m) * h * N ≤ q) :
    Real.exp (N * m * q) * chargeTerm N h q ≤ (1 / 2 : ℝ) ^ q * chargeTerm N h 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have h1 := realH_le N q (by positivity : 0 ≤ (N : ℝ) ^ 2 * (h ^ 2 / 4))
  have h2 := coeffA_le' N q
  have hA := (coeffA_pos N q).le
  have h0 : chargeTerm N h 0 = realH N 0 ((N : ℝ) ^ 2 * (h ^ 2 / 4)) := by
    rw [chargeTerm_zero, unValue, evalR_seriesH]
  have hu : 0 ≤ realH N 0 ((N : ℝ) ^ 2 * (h ^ 2 / 4)) := (realH_pos _ _ (by positivity)).le
  have e2 : Real.exp q ^ N = Real.exp 1 ^ (q * N) := by
    rw [pow_mul, ← Real.exp_natCast_mul _ 1, mul_one]
  have e3 : Real.exp (N * m * q) = Real.exp m ^ (q * N) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e2] at h2
  have hpos : (0 : ℝ) < (q : ℝ) ^ (q * N) := by positivity
  have h3 : Real.exp m ^ (q * N) * ((N * h / 2 : ℝ) ^ (q * N) * coeffA N q) ≤
      (1 / 2) ^ (q * N) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc _ = (Real.exp m * (N * h / 2)) ^ (q * N) * ((q : ℝ) ^ (q * N) * coeffA N q) := by
          rw [mul_pow]; ring
      _ ≤ (Real.exp m * (N * h / 2)) ^ (q * N) * Real.exp 1 ^ (q * N) := by gcongr
      _ = (Real.exp (1 + m) * h * N * (1 / 2)) ^ (q * N) := by
          rw [← mul_pow, Real.exp_add]; congr 1; ring
      _ ≤ (q * (1 / 2)) ^ (q * N) := by gcongr
      _ = _ := by rw [mul_pow, mul_comm]
  have h4 : ((1 / 2 : ℝ)) ^ (q * N) ≤ (1 / 2) ^ q :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right _ hN)
  rw [h0, chargeTerm_eq, e3]
  calc _ = Real.exp m ^ (q * N) * ((N * h / 2 : ℝ) ^ (q * N) * coeffA N q) *
        realH N q ((N : ℝ) ^ 2 * (h ^ 2 / 4)) := by ring
    _ ≤ (1 / 2) ^ q * realH N 0 ((N : ℝ) ^ 2 * (h ^ 2 / 4)) :=
        mul_le_mul (h3.trans h4) h1 (realH_pos _ _ (by positivity)).le (by positivity)

/-! ### The supremum -/

/-- The large-`N` free energy `sup_{x > 0} (|μ| x + x log (h/2) + f(x) + Φ(h, x))`. -/
noncomputable def freeEnergy (h μ : ℝ) : ℝ :=
  ⨆ x : Set.Ioi (0 : ℝ), (|μ| * x + chargeF h x)

theorem bddAbove_freeEnergy (hh : 0 < h) (μ : ℝ) :
    BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦ |μ| * x + chargeF h x) := by
  let X₀ : ℝ := Real.exp (1 + |μ|) * h
  let B : ℝ := 2 * chargeF h 1 - chargeF h (2 * 1)
  have hX : 0 < X₀ := by positivity
  refine ⟨|μ| * X₀ + B, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hx' : 0 < x := hx
  have hB := chargeF_le hh hx' one_pos
  dsimp only
  rcases le_or_gt x X₀ with h1 | h1
  · have : |μ| * x ≤ |μ| * X₀ := by gcongr
    linarith
  · -- a limit of the bound for large charges
    have hq := tendsto_floor hx'.le
    have h2 := (hq.const_mul |μ|).add (tendsto_logTerm hh hx' tendsto_id hq)
    have hq1 := tendsto_floor zero_le_one
    have h3 := tendsto_logTerm hh one_pos tendsto_id hq1
    have h4 := tendsto_logTerm hh (by positivity : (0 : ℝ) < 2 * 1) tendsto_id
      (q := fun N : ℕ ↦ 2 * ⌊1 * (N : ℝ)⌋₊)
      ((hq1.const_mul 2).congr fun N ↦ by simp only [id]; push_cast; ring)
    have h5 : |μ| * x + chargeF h x ≤ B := by
      refine le_of_tendsto_of_tendsto h2 ((h3.const_mul 2).sub h4) ?_
      filter_upwards [eventually_gt_atTop 0, hq.eventually_const_lt h1] with N hN hlarge
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      set q := ⌊x * N⌋₊
      rw [lt_div_iff₀ hNr] at hlarge
      have h6 := exp_mul_chargeTerm_le hN hh |μ| q hlarge.le
      have h7 : Real.exp (N * |μ| * q) * chargeTerm N h q ≤ chargeTerm N h 0 :=
        h6.trans (mul_le_of_le_one_left (chargeTerm_pos hN hh 0).le
          (pow_le_one₀ (by norm_num) (by norm_num)))
      have h8 := Real.log_le_log (mul_pos (Real.exp_pos _) (chargeTerm_pos hN hh q)) h7
      rw [Real.log_mul (Real.exp_ne_zero _) (chargeTerm_pos hN hh q).ne', Real.log_exp] at h8
      have h9 := logTerm_zero_le hN hh ⌊1 * (N : ℝ)⌋₊
      simp only [id]
      have e1 : |μ| * ((q : ℝ) / N) + logTerm N h q / (N : ℝ) ^ 2 =
          (N * |μ| * q + logTerm N h q) / (N : ℝ) ^ 2 := by field_simp
      rw [e1, ← mul_div_assoc, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [logTerm] at h9 ⊢
      linarith
    have : 0 ≤ |μ| * X₀ := by positivity
    linarith

theorem le_freeEnergy (hh : 0 < h) (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    |μ| * x + chargeF h x ≤ freeEnergy h μ :=
  le_ciSup (bddAbove_freeEnergy hh μ) (⟨x, hx⟩ : Set.Ioi (0 : ℝ))

/-- The exponents of all charges up to a multiple of `N` are asymptotically at most the
supremum. -/
theorem eventually_exponent_le (hh : 0 < h) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) (X : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ X * N →
      (N * |μ| * q + logTerm N h q) / (N : ℝ) ^ 2 ≤ freeEnergy h μ + ε := by
  by_contra hcon
  have hfreq : ∃ᶠ N : ℕ in atTop, ∃ q : ℕ, (q : ℝ) ≤ X * N ∧
      freeEnergy h μ + ε < (N * |μ| * q + logTerm N h q) / (N : ℝ) ^ 2 := by
    refine (not_eventually.mp hcon).mono fun N h ↦ ?_
    push Not at h
    exact h
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop
    (hfreq.and_eventually (eventually_gt_atTop 0))
  have hP1 (k) := (hP k).1
  have hP2 (k) : 0 < φ k := (hP k).2
  choose q hqX hq using hP1
  have hφr (k) : (0 : ℝ) < φ k := by exact_mod_cast hP2 k
  have hmem (k) : (q k : ℝ) / φ k ∈ Set.Icc 0 X :=
    ⟨by positivity, (div_le_iff₀ (hφr k)).mpr (hqX k)⟩
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hN : Tendsto (fun k ↦ φ (ψ k)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hlim' : Tendsto (fun k ↦ (q (ψ k) : ℝ) / φ (ψ k)) atTop (𝓝 x) := hlim
  have e (k) : (φ (ψ k) * |μ| * q (ψ k) + logTerm (φ (ψ k)) h (q (ψ k))) / (φ (ψ k) : ℝ) ^ 2 =
      |μ| * ((q (ψ k) : ℝ) / φ (ψ k)) +
        logTerm (φ (ψ k)) h (q (ψ k)) / (φ (ψ k) : ℝ) ^ 2 := by
    have := (hφr (ψ k)).ne'
    field_simp
  rcases hx.1.eq_or_lt with h0 | h0
  · -- charges `o(N)`
    subst h0
    let L : ℝ := freeEnergy h μ
    have hL (y : ℝ) (hy : 0 < y) : chargeF h y ≤ L := by
      have := le_freeEnergy hh μ hy
      have : 0 ≤ |μ| * y := by positivity
      simp only [L]; linarith
    -- a value of `chargeF` close to its supremum
    obtain ⟨y, hy, hyL⟩ : ∃ y, 0 < y ∧ 2 * chargeF h y - chargeF h (2 * y) < L + ε := by
      let S : ℝ := ⨆ y : Set.Ioi (0 : ℝ), chargeF h y
      have hbdd : BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) ↦ chargeF h y) :=
        ⟨L, by rintro _ ⟨y, rfl⟩; exact hL y y.2⟩
      have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
      have hSL : S ≤ L := ciSup_le fun y ↦ hL y y.2
      obtain ⟨⟨z, hz⟩, hz'⟩ := exists_lt_of_lt_ciSup (by linarith : S - ε < S)
      have hz0 : 0 < z := hz
      refine ⟨z / 2, by positivity, ?_⟩
      have h1 : chargeF h (z / 2) ≤ S := le_ciSup hbdd ⟨z / 2, by simpa using hz0⟩
      have h2 : 2 * (z / 2) = z := by ring
      rw [h2]
      dsimp only at hz'
      linarith
    have hqy := (tendsto_floor hy.le).comp hN
    have h1 := tendsto_logTerm hh hy hN hqy
    have h2 := tendsto_logTerm hh (by positivity : 0 < 2 * y) hN
      (q := fun k ↦ 2 * ⌊y * (φ (ψ k) : ℝ)⌋₊)
      ((hqy.const_mul 2).congr fun k ↦ by rw [Function.comp_apply]; push_cast; ring)
    have h3 := (hlim'.const_mul |μ|).add ((h1.const_mul 2).sub h2)
    rw [mul_zero, zero_add] at h3
    have h4 : L + ε ≤ 2 * chargeF h y - chargeF h (2 * y) := by
      refine ge_of_tendsto h3 (Eventually.of_forall fun k ↦ ?_)
      refine (hq (ψ k)).le.trans ?_
      rw [e]
      have h5 := (logTerm_antitone (hP2 (ψ k)) hh (Nat.zero_le (q (ψ k)))).trans
        (logTerm_zero_le (hP2 (ψ k)) hh ⌊y * (φ (ψ k) : ℝ)⌋₊)
      have h6 := div_le_div_of_nonneg_right h5 (sq_nonneg (φ (ψ k) : ℝ))
      rw [sub_div, mul_div_assoc] at h6
      simp only
      linarith
    linarith
  · -- charges of order `N`
    have h1 := (hlim'.const_mul |μ|).add (tendsto_logTerm hh h0 hN hlim')
    have h2 : freeEnergy h μ + ε ≤ |μ| * x + chargeF h x := by
      refine ge_of_tendsto h1 (Eventually.of_forall fun k ↦ ?_)
      rw [← e]
      exact (hq (ψ k)).le
    linarith [le_freeEnergy hh μ h0]

/-- **The large-`N` free energy of the `SU(N)` one-link integral**, equations `SUN_integral_2` and
`Fren_sun2` of arXiv:2008.00773: for `h > 0` and real `μ`,
`N⁻² log Z_{SU(N)}(h, μ) → sup_{x > 0} (|μ| x + x log (h/2) + f(x) + Φ(h, x))`. -/
theorem tendsto_log_sunSeries (hh : 0 < h) (μ : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.log (sunSeries N h μ) / (N : ℝ) ^ 2) atTop
      (𝓝 (freeEnergy h μ)) := by
  let X : ℝ := Real.exp (1 + |μ|) * h
  let S : ℝ := ∑' q : ℤ, (1 / 2 : ℝ) ^ q.natAbs
  have hsumS : Summable fun q : ℤ ↦ (1 / 2 : ℝ) ^ q.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_ <;>
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  -- every term against the exponent
  have hterm (N : ℕ) (hN : 0 < N) (q : ℤ) : sunTerm N h μ q ≤
      Real.exp (N * |μ| * q.natAbs) * chargeTerm N h q.natAbs := by
    rw [sunTerm_eq]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (chargeTerm_pos hN hh _).le
    have h4 : (q.natAbs : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h4, mul_assoc, mul_assoc, ← abs_mul]
    gcongr
    exact le_abs_self _
  -- summability and the upper bound
  have hupper (N : ℕ) (hN : 0 < N) (E : ℝ)
      (hE : ∀ q : ℕ, (q : ℝ) ≤ (X + 1) * N → N * |μ| * q + logTerm N h q ≤ E) :
      Summable (sunTerm N h μ) ∧
        sunSeries N h μ ≤ (2 * (X + 1) + 1 + S) * N * Real.exp E := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hXpos : 0 < X := by positivity
    let M : ℕ := ⌈X * N⌉₊
    have hMle : (M : ℝ) ≤ (X + 1) * N := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ X * N)).le
      simp only [M]; linarith
    let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    have hexp (q : ℕ) (hq : (q : ℝ) ≤ (X + 1) * N) :
        Real.exp (N * |μ| * q) * chargeTerm N h q ≤ Real.exp E := by
      rw [← Real.exp_log (chargeTerm_pos hN hh q), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hE q hq)
    have h00 : chargeTerm N h 0 ≤ Real.exp E := by
      have := hexp 0 (by push_cast; positivity)
      simpa using this
    let g : ℤ → ℝ := fun q ↦ (if q ∈ I then Real.exp E else 0) + (1 / 2) ^ q.natAbs * Real.exp E
    have hI : HasSum (fun q : ℤ ↦ if q ∈ I then Real.exp E else 0) (#I * Real.exp E) := by
      have h2 : HasSum (fun q : ℤ ↦ if q ∈ I then Real.exp E else 0)
          (∑ q ∈ I, if q ∈ I then Real.exp E else 0) :=
        hasSum_sum_of_ne_finset_zero fun q hq ↦ by simp [hq]
      simpa [sum_ite_mem] using h2
    have hg : HasSum g (#I * Real.exp E + S * Real.exp E) := hI.add (hsumS.hasSum.mul_right _)
    have hle (q : ℤ) : sunTerm N h μ q ≤ g q := by
      refine (hterm N hN q).trans ?_
      by_cases hq : q ∈ I
      · have h2 : q.natAbs ≤ M := by have := Finset.mem_Icc.mp hq; omega
        have h3 := hexp q.natAbs ((by exact_mod_cast h2 : (q.natAbs : ℝ) ≤ M).trans hMle)
        have h4 : 0 ≤ (1 / 2 : ℝ) ^ q.natAbs * Real.exp E := by positivity
        simp only [g, hq, ite_true]
        linarith
      · have h2 : M ≤ q.natAbs := by
          by_contra hlt
          exact hq (Finset.mem_Icc.mpr (by omega))
        have h3 : Real.exp (1 + |μ|) * h * N ≤ q.natAbs :=
          (Nat.le_ceil _).trans (by exact_mod_cast h2)
        have h4 := exp_mul_chargeTerm_le hN hh |μ| q.natAbs h3
        simp only [g, hq, ite_false, zero_add]
        exact h4.trans (by gcongr)
    have hsum : Summable (sunTerm N h μ) :=
      Summable.of_nonneg_of_le (sunTerm_nonneg N hh.le μ) hle hg.summable
    refine ⟨hsum, ?_⟩
    have h2 : sunSeries N h μ ≤ #I * Real.exp E + S * Real.exp E := by
      rw [← hg.tsum_eq]; exact hsum.tsum_le_tsum hle hg.summable
    refine h2.trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hcard : #I = 2 * M + 1 := by simp only [I, Int.card_Icc]; omega
    have h3 : S ≤ S * N := le_mul_of_one_le_right hS hNr
    rw [hcard]
    push_cast
    nlinarith
  have hev (ε : ℝ) (hε : 0 < ε) := eventually_exponent_le hh μ hε (X + 1)
  -- the bounds for a given `ε`
  have hE (N : ℕ) (hN : 0 < N) (ε : ℝ) (h1 : ∀ q : ℕ, (q : ℝ) ≤ (X + 1) * N →
      (N * |μ| * q + logTerm N h q) / (N : ℝ) ^ 2 ≤ freeEnergy h μ + ε) (q : ℕ)
      (hq : (q : ℝ) ≤ (X + 1) * N) :
      N * |μ| * q + logTerm N h q ≤ (freeEnergy h μ + ε) * (N : ℝ) ^ 2 := by
    have hNr : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hNr).mp (h1 q hq)
  have hpos (N : ℕ) (hN : 0 < N) (hs : Summable (sunTerm N h μ)) (q : ℕ) :
      Real.exp (N * |μ| * q) * chargeTerm N h q ≤ sunSeries N h μ := by
    -- the charge with the sign of `μ`
    let q' : ℤ := if 0 ≤ μ then q else -q
    have h1 : q'.natAbs = q := by simp only [q']; split_ifs <;> simp
    have h2 : μ * q' = |μ| * q := by
      simp only [q']
      split_ifs with h
      · rw [abs_of_nonneg h]; push_cast; ring
      · rw [abs_of_neg (not_le.mp h)]; push_cast; ring
    have h3 := hs.le_tsum q' fun q _ ↦ sunTerm_nonneg N hh.le μ q
    rw [sunTerm_eq, h1, mul_assoc, h2, ← mul_assoc] at h3
    exact h3
  let D : ℝ := 2 * (X + 1) + 1 + S
  have hD : 0 < D := by have : 0 < X := by positivity
                        simp only [D]; linarith
  have hlogN : Tendsto (fun N : ℕ ↦ (D * N) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := D)).div_atTop tendsto_natCast_atTop_atTop |>.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  rw [tendsto_order]
  constructor
  · intro a ha
    have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
    obtain ⟨⟨x, hx⟩, hxa⟩ := exists_lt_of_lt_ciSup ha
    have hx' : 0 < x := hx
    have hq := tendsto_floor hx'.le
    have h1 := (hq.const_mul |μ|).add (tendsto_logTerm hh hx' tendsto_id hq)
    filter_upwards [h1.eventually_const_lt hxa, eventually_gt_atTop 0, hev 1 one_pos]
      with N hN1 hN hN2
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨hs, -⟩ := hupper N hN _ (hE N hN 1 hN2)
    refine hN1.trans_le ?_
    have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) (chargeTerm_pos hN hh _))
      (hpos N hN hs ⌊x * N⌋₊)
    rw [Real.log_mul (Real.exp_ne_zero _) (chargeTerm_pos hN hh _).ne', Real.log_exp] at h3
    have e1 : |μ| * (((⌊x * N⌋₊ : ℕ) : ℝ) / N) + logTerm N h ⌊x * N⌋₊ / (N : ℝ) ^ 2 =
        (N * |μ| * (⌊x * N⌋₊ : ℕ) + logTerm N h ⌊x * N⌋₊) / (N : ℝ) ^ 2 := by field_simp
    simp only [id]
    rw [e1]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  · intro b hb
    let ε : ℝ := (b - freeEnergy h μ) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    filter_upwards [hev ε hε, eventually_gt_atTop 0, hlogN.eventually_lt_const hε]
      with N hN1 hN hN2
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨hs, hle⟩ := hupper N hN _ (hE N hN ε hN1)
    have h0 : 0 < sunSeries N h μ :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) (chargeTerm_pos hN hh 0)) (hpos N hN hs 0)
    have h3 := Real.log_le_log h0 hle
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h3
    have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < D * N)
    rw [div_lt_iff₀ (by positivity)] at hN2 ⊢
    have h5 : freeEnergy h μ + ε + ε = b := by simp only [ε]; ring
    calc Real.log (sunSeries N h μ) ≤ Real.log (D * N) + (freeEnergy h μ + ε) * (N : ℝ) ^ 2 := h3
      _ < ε * (N : ℝ) ^ 2 + (freeEnergy h μ + ε) * (N : ℝ) ^ 2 := by linarith
      _ = b * (N : ℝ) ^ 2 := by rw [← h5]; ring

/-- The `U(N)` free energy is the supremum at `μ = 0`. -/
theorem tendsto_log_unValue (hh : 0 < h) :
    Tendsto (fun N : ℕ ↦ Real.log (unValue N h) / (N : ℝ) ^ 2) atTop (𝓝 (freeEnergy h 0)) := by
  have h1 := (tendsto_log_sunSeries hh 0).sub (tendsto_log_sunSeries_sub_of_zero hh.le)
  rw [sub_zero] at h1
  exact h1.congr fun N ↦ by ring

end LGT.OneLink
