/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.CriticalLine
import LGTLean.Examples.OneLink.HaarIntegral
import LGTLean.Examples.OneLink.LatticeLimit
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The `U(N)` and `SU(N)` Polyakov-loop models at `μ = 0` on a finite lattice, at large `N`

The model of arXiv:2111.00474, equation `PL_action`, on a finite set `Λ` of sites, with the action
`Σ_{x,y} J_{xy} Re(Tr U_x conj Tr U_y) + N α Σ_x Re Tr U_x`, `J ≥ 0` with row and column sums `b`,
so that constant configurations have the action `N² |Λ| (b ρ² + α ρ cos ω)`. For the Haar measures
and every `b ≥ 0`, `α > 0`, both groups have the limit

`N⁻² log Z → |Λ| sup_{0 ≤ v ≤ 1} (F(α + 2 b v) - b v²)`

(`LGT.OneLink.tendsto_log_polyakov_SU`, `LGT.OneLink.tendsto_log_polyakov_U`), with `F(h)` the
Gross–Witten–Wadia free energy: the mean-field value is the free energy of the lattice model, for
every finite lattice. For `α < 1 - b` it is `|Λ| α² / (4 (1 - b))`
(`LGT.OneLink.meanFieldSup_of_lt`). Nearest-neighbour couplings on a regular graph are the case
`LGT.OneLink.tendsto_log_polyakov_SU_graph`.

**Scope restriction (real action):** the chemical potential is `μ = 0`. For `μ ≠ 0` the integrand is
complex and neither bound applies as it stands; see
`docs/paper-gaps/bcv21_polyakov_real_action.tex` and
`docs/conjectures/polyakov_no_further_transition.md`.
-/

open Finset Matrix MeasureTheory Filter

open scoped Topology ComplexConjugate Nat

namespace LGT.OneLink

theorem coeffQ_nonneg (N r q : ℕ) : 0 ≤ coeffQ N r q := by
  classical
  exact sum_nonneg fun lam h ↦ mul_nonneg (dimSym_nonneg (mem_filter.mp h).2)
    (dimSym_nonneg fun _ _ hij ↦ Nat.add_le_add_right ((mem_filter.mp h).2 hij) q)

/-! ### Complex sources -/

section Source

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- If all moments `∫ f^a conj f^b` are nonnegative, a complex source is dominated by a real one. -/
theorem integral_exp_source_le {f : G → ℂ} (hf : Continuous f)
    (hM : ∀ a b : ℕ, ∃ m : ℝ, 0 ≤ m ∧ ∫ g, f g ^ a * star (f g) ^ b ∂μ = m) (n : ℕ) {a : ℂ} {h : ℝ}
    (hah : ‖a‖ ≤ h) :
    ∫ g, Real.exp (n * (a * f g).re) ∂μ ≤ ∫ g, Real.exp (n * h * (f g).re) ∂μ := by
  have hh : 0 ≤ h := (norm_nonneg _).trans hah
  choose m hm0 hm using hM
  have key (c : ℂ) : HasSum (fun p : ℕ × ℕ ↦ (n * c / 2) ^ p.1 * (n * conj c / 2) ^ p.2 /
      (p.1 ! * p.2 !) * (m p.1 p.2 : ℂ)) ((∫ g, Real.exp (n * (c * f g).re) ∂μ : ℝ) : ℂ) := by
    have h1 := hasSum_integral_exp μ hf (k := fun g ↦ star (f g)) (continuous_star.comp hf)
      (n * c / 2) (n * conj c / 2)
    simp only [hm] at h1
    convert h1 using 1
    rw [← integral_complex_ofReal]
    congr 1
    funext g
    rw [Complex.ofReal_exp]
    congr 1
    have h2 : (((c * f g).re : ℝ) : ℂ) = (c * f g + conj (c * f g)) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    rw [Complex.ofReal_mul, h2, map_mul, Complex.ofReal_natCast]
    change _ = _ + n * conj c / 2 * conj (f g)
    ring
  have h1 := key a
  have h2 := key (h : ℂ)
  have e2 (p : ℕ × ℕ) : (n * (h : ℂ) / 2) ^ p.1 * (n * conj (h : ℂ) / 2) ^ p.2 /
      (p.1 ! * p.2 !) * (m p.1 p.2 : ℂ) =
      (((n * h / 2) ^ p.1 * (n * h / 2) ^ p.2 / (p.1 ! * p.2 !) * m p.1 p.2 : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal]; push_cast; ring
  simp only [e2] at h2
  have h3 := Complex.hasSum_ofReal.mp h2
  have h4 := tsum_of_norm_bounded h3 (f := fun p : ℕ × ℕ ↦ (n * a / 2) ^ p.1 *
    (n * conj a / 2) ^ p.2 / (p.1 ! * p.2 !) * (m p.1 p.2 : ℂ)) fun p ↦ by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_conj,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (hm0 p.1 p.2)]
      have := hm0 p.1 p.2
      gcongr
  rw [h1.tsum_eq, Complex.norm_real] at h4
  have h5 := (le_abs_self _).trans h4
  refine h5.trans (le_of_eq ?_)
  congr 1
  funext g
  rw [Complex.re_ofReal_mul]; ring_nf

end Source

/-! ### The closed form below the transition -/

/-- `h - ½ log h - ¾ ≤ h² / 4` for `h ≥ 1`. -/
private theorem weak_le {h : ℝ} (h1 : 1 ≤ h) : h - Real.log h / 2 - 3 / 4 ≤ h ^ 2 / 4 := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x ↦ x ^ 2 / 4 - x + Real.log x / 2)
      ((x - 1) ^ 2 / (2 * x)) x := by
    have := (((hasDerivAt_id x).pow 2).div_const 4).sub (hasDerivAt_id x) |>.add
      ((Real.hasDerivAt_log hx.ne').div_const 2)
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hm : MonotoneOn (fun x : ℝ ↦ x ^ 2 / 4 - x + Real.log x / 2) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun x hx ↦
      (hd x (one_pos.trans_le hx)).continuousAt.continuousWithinAt) (fun x hx ↦
        (hd x (one_pos.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
    have hx0 : (0 : ℝ) < x := one_pos.trans_le (interior_subset hx)
    rw [(hd x hx0).deriv]; positivity
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h1) h1
  simp only [Real.log_one] at this
  linarith

theorem freeEnergy_zero_le_sq {h : ℝ} (hh : 0 < h) : freeEnergy h 0 ≤ h ^ 2 / 4 := by
  rcases lt_or_ge h 1 with h1 | h1
  · exact (freeEnergy_zero_of_lt hh h1).le
  · rw [freeEnergy_zero_of_ge h1]; exact weak_le h1

/-- **The strong-coupling regime** `α + b < 1`: the mean-field value is `α² / (4 (1 - b))`. -/
theorem meanFieldSup_of_lt {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (h1 : α < 1 - b) :
    meanFieldSup (fun h ↦ freeEnergy h 0) b α = α ^ 2 / (4 * (1 - b)) := by
  have hb1 : 0 < 1 - b := hα.trans h1
  have hle (v : Set.Icc (0 : ℝ) 1) :
      freeEnergy (α + 2 * b * v) 0 - b * (v : ℝ) ^ 2 ≤ α ^ 2 / (4 * (1 - b)) := by
    obtain ⟨v, v0, v1⟩ := v
    have h2 := freeEnergy_zero_le_sq (show 0 < α + 2 * b * v by positivity)
    have h3 : (α + 2 * b * v) ^ 2 / 4 - b * v ^ 2 ≤ α ^ 2 / (4 * (1 - b)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hb (sq_nonneg (2 * (1 - b) * v - α))]
    change freeEnergy (α + 2 * b * v) 0 - b * v ^ 2 ≤ _
    linarith
  refine le_antisymm (ciSup_le hle) ?_
  have hv1 : α / (2 * (1 - b)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨_, Set.forall_mem_range.mpr hle⟩
    ⟨α / (2 * (1 - b)), by positivity, hv1⟩)
  have h2 : α + 2 * b * (α / (2 * (1 - b))) = α / (1 - b) := by field_simp; ring
  change _ = freeEnergy (α + 2 * b * (α / (2 * (1 - b)))) 0 - b * (α / (2 * (1 - b))) ^ 2
  rw [h2, freeEnergy_zero_of_lt (by positivity) ((div_lt_one hb1).mpr h1)]
  field_simp
  ring

/-! ### The two groups -/

theorem norm_trace_le {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    ‖U.trace‖ ≤ N := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦
    entry_norm_bound_of_unitary hU i i).trans (by simp))

section Groups

variable {Λ : Type*} [Fintype Λ] [Nonempty Λ] {J : Λ → Λ → ℝ} {b α : ℝ}

/-- **The `SU(N)` Polyakov-loop model at `μ = 0`** on a finite lattice, at large `N`. -/
theorem tendsto_log_polyakov_SU [∀ N, MeasurableSpace (SUN N)] [∀ N, BorelSpace (SUN N)]
    (μ : ∀ N, Measure (SUN N)) [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, (μ N).IsMulLeftInvariant] (hJ : ∀ x y, 0 ≤ J x y) (h1 : ∀ x, ∑ y, J x y = b)
    (h2 : ∀ y, ∑ x, J x y = b) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ Real.log (latticeZ (μ N) J α N fun g ↦ (incl N g).trace) / (N : ℝ) ^ 2)
      atTop (𝓝 (Fintype.card Λ * meanFieldSup (fun h ↦ freeEnergy h 0) b α)) := by
  have hc (N : ℕ) : Continuous fun g : SUN N ↦ (incl N g).trace := continuous_incl.matrix_trace
  refine tendsto_log_lattice μ (fun N ↦ (hc N).measurable) (fun N g ↦ norm_trace_le (incl_mem g))
    (fun h hh ↦ ?_) (fun N a h hah ↦ ?_) hJ h1 h2 hα
  · refine (tendsto_log_sunSeries hh 0).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [sourceZ, integral_exp_re_eq_sunSeries (μ N) hN]
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [sourceZ]
    refine integral_exp_source_le (μ N) (hc N) (fun p q ↦ ?_) N hah
    simp only [← star_pow]
    by_cases hpq : p ≡ q [MOD N]
    · rcases le_total q p with hle | hle
      · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hpq.symm
        obtain rfl : p = q + k * N := by rw [mul_comm]; omega
        exact ⟨_, coeffQ_nonneg N q k, integral_trace_pow (μ N) hN q k⟩
      · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hpq
        obtain rfl : q = p + k * N := by rw [mul_comm]; omega
        refine ⟨_, coeffQ_nonneg N p k, ?_⟩
        have h3 := congrArg star (integral_trace_pow (μ N) hN p k)
        rw [Complex.star_def, ← integral_conj, Complex.conj_ofReal] at h3
        rw [← h3]
        congr 1
        funext g
        simp only [map_mul, Complex.star_def, Complex.conj_conj]
        exact mul_comm _ _
    · exact ⟨0, le_rfl, by rw [integral_trace_pow_eq_zero (μ N) hN hpq, Complex.ofReal_zero]⟩

/-- **The `U(N)` Polyakov-loop model** on a finite lattice, at large `N`: the same limit. -/
theorem tendsto_log_polyakov_U (μ : ∀ N, Measure (unitaryGroup (Fin N) ℂ))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] (hJ : ∀ x y, 0 ≤ J x y)
    (h1 : ∀ x, ∑ y, J x y = b) (h2 : ∀ y, ∑ x, J x y = b) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ Real.log (latticeZ (μ N) J α N fun g ↦ (inclU N g).trace) / (N : ℝ) ^ 2)
      atTop (𝓝 (Fintype.card Λ * meanFieldSup (fun h ↦ freeEnergy h 0) b α)) := by
  have hc (N : ℕ) : Continuous fun g ↦ (inclU N g).trace :=
    (continuous_inclU (N := N)).matrix_trace
  refine tendsto_log_lattice μ (fun N ↦ (hc N).measurable) (fun N g ↦ norm_trace_le (inclU_mem g))
    (fun h hh ↦ tendsto_log_integral_U hh μ) (fun N a h hah ↦ ?_) hJ h1 h2 hα
  refine integral_exp_source_le (μ N) (hc N) (fun p q ↦ ?_) N hah
  have htr (c g) (ζ : ℂ) (h : inclU N c = ζ • 1) :
      (inclU N (c * g)).trace = ζ * (inclU N g).trace := by
    rw [map_mul, h, smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    refine ⟨_, coeffQ_nonneg N p 0, ?_⟩
    have h3 := integral_trace_pow_of (μ N) continuous_inclU inclU_mem hasFullCommutant_inclU p 0
      fun g ↦ pow_zero _
    rw [zero_mul, add_zero] at h3
    simpa only [star_pow] using h3
  · exact ⟨0, le_rfl, by
      rw [Complex.ofReal_zero]
      exact integral_pow_mul_pow_U_eq_zero (μ N) htr (k := fun g ↦ star (inclU N g).trace)
        (fun c g ζ h ↦ by rw [htr c g ζ h, star_mul']) hpq⟩

/-- Nearest-neighbour couplings `b / d` on a finite graph in which every site has `d > 0`
neighbours. -/
theorem tendsto_log_polyakov_SU_graph [DecidableEq Λ] (Γ : SimpleGraph Λ) [DecidableRel Γ.Adj]
    {d : ℕ} (hd : 0 < d) (hΓ : Γ.IsRegularOfDegree d) (hb : 0 ≤ b) (hα : 0 < α)
    [∀ N, MeasurableSpace (SUN N)] [∀ N, BorelSpace (SUN N)] (μ : ∀ N, Measure (SUN N))
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, (μ N).IsMulLeftInvariant] :
    Tendsto (fun N : ℕ ↦ Real.log (latticeZ (μ N) (fun x y ↦ if Γ.Adj x y then b / d else 0) α N
      fun g ↦ (incl N g).trace) / (N : ℝ) ^ 2)
      atTop (𝓝 (Fintype.card Λ * meanFieldSup (fun h ↦ freeEnergy h 0) b α)) := by
  have h1 (x : Λ) : ∑ y, (if Γ.Adj x y then b / d else 0) = b := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [← sum_filter, sum_const, ← Γ.neighborFinset_eq_filter, Γ.card_neighborFinset_eq_degree,
      hΓ x, nsmul_eq_mul]
    field_simp
  refine tendsto_log_polyakov_SU μ (fun x y ↦ ?_) h1 (fun y ↦ ?_) hα
  · split_ifs <;> positivity
  · simp only [Γ.adj_comm _ y]; exact h1 y

end Groups

end LGT.OneLink
