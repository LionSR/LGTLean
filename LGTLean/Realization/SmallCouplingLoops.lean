/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FibreOperator
import LGTLean.Realization.HaarHolonomy
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Wilson loops of a state close to the strong-coupling vacuum

Let `ψ_z(g)` be a family of wave functions of the gauge field with values in the matter space, with
`ψ_z(g) = (1 + c z^k Σ_i (χ(hol p_i) + χ(hol p_i)^*)) Ω + O(z^{k+1})` uniformly in the
configuration `g`, for finitely many loops `p_i`, the character `χ` of a nontrivial irreducible
representation of a compact group, and a unit vector `Ω`. This is the form of the first order in the
plaquettes of a gauged tensor network state with a small link parameter.

If, of any two of the loops, one follows a link exactly once that the other does not follow, and
every loop follows some link exactly once, then the expectation values of the Wilson loops are

  `⟨W(p_i)⟩ = 2 Re(c z^k) (1 + ∫ χ²) + O(z^{k+1})`

(`LGT.CompactGroup.isBigO_integral_trace_holonomy_density`), where `∫ χ²` is `1` if the character
is real and `0` otherwise.

## Main results

* `LGT.norm_integral_div_sub_le` — first-order perturbation theory of an average.
* `LGT.CompactGroup.integral_trace_holonomy_mul_sum` — the first-order term, by the orthogonality of
  the loops.
* `LGT.CompactGroup.isBigO_integral_trace_holonomy_density` — the expansion of the Wilson loops.

## References

* E. Zohar, T. B. Wahl, M. Burrello, J. I. Cirac, arXiv:1607.08115, lines 1572–1583.
-/

open Matrix MeasureTheory Asymptotics Topology
open ManyBody.FibreL2
open scoped ComplexConjugate

noncomputable section

namespace LGT

/-- **First-order perturbation theory of an average**: if `f = 1 + T + O(δ)` with `|T| ≤ t`, and
`W` has average zero, then `∫ W f / ∫ f = ∫ W T + O(δ + t²)`. -/
theorem norm_integral_div_sub_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {W f T : Ω → ℂ} {A t δ : ℝ} (hWm : AEStronglyMeasurable W ν)
    (hfm : AEStronglyMeasurable f ν) (hTm : AEStronglyMeasurable T ν) (hW : ∀ ω, ‖W ω‖ ≤ A)
    (hT : ∀ ω, ‖T ω‖ ≤ t) (hf : ∀ ω, ‖f ω - (1 + T ω)‖ ≤ δ) (h : t + δ ≤ 1 / 2)
    (hW0 : ∫ ω, W ω ∂ν = 0) :
    ‖(∫ ω, W ω * f ω ∂ν) / (∫ ω, f ω ∂ν) - ∫ ω, W ω * T ω ∂ν‖ ≤ 2 * A * (δ + t * (t + δ)) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  have hA : 0 ≤ A := (norm_nonneg _).trans (hW ω₀)
  have ht : 0 ≤ t := (norm_nonneg _).trans (hT ω₀)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hf ω₀)
  have bound : ∀ {F : Ω → ℂ} {C : ℝ}, (∀ ω, ‖F ω‖ ≤ C) → ‖∫ ω, F ω ∂ν‖ ≤ C := fun hF ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hF)
  have hTi : Integrable T ν := .of_bound hTm t (.of_forall hT)
  have hf1 : ∀ ω, ‖f ω - 1‖ ≤ t + δ := fun ω ↦ by
    rw [show f ω - 1 = T ω + (f ω - (1 + T ω)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (hT ω) (hf ω))
  have hfi : Integrable f ν := .of_bound hfm (1 + (t + δ)) (.of_forall fun ω ↦ by
    rw [show f ω = 1 + (f ω - 1) by ring]
    exact (norm_add_le _ _).trans (by simpa using hf1 ω))
  have hWi : Integrable W ν := .of_bound hWm A (.of_forall hW)
  have hWf : Integrable (fun ω ↦ W ω * f ω) ν := hfi.bdd_mul hWm (.of_forall hW)
  have hWT : Integrable (fun ω ↦ W ω * T ω) ν := hTi.bdd_mul hWm (.of_forall hW)
  set N := ∫ ω, f ω ∂ν with hN
  set M := ∫ ω, W ω * T ω ∂ν with hM
  have h1 : ‖N - 1‖ ≤ t + δ := by
    have h2 : N - 1 = ∫ ω, f ω - 1 ∂ν := by
      rw [integral_sub hfi (integrable_const _)]
      simp [hN]
    rw [h2]
    exact bound hf1
  have h2 : ‖(∫ ω, W ω * f ω ∂ν) - M‖ ≤ A * δ := by
    have h3 : (∫ ω, W ω * f ω ∂ν) - M = ∫ ω, W ω * (f ω - (1 + T ω)) ∂ν := by
      have h4 : ∀ ω, W ω * (f ω - (1 + T ω)) = W ω * f ω - W ω * T ω - W ω := fun ω ↦ by ring
      simp only [h4]
      rw [integral_sub (f := fun ω ↦ W ω * f ω - W ω * T ω) (hWf.sub hWT) hWi,
        integral_sub hWf hWT, hW0, sub_zero]
    rw [h3]
    exact bound fun ω ↦ by
      rw [norm_mul]
      exact mul_le_mul (hW ω) (hf ω) (norm_nonneg _) hA
  have h3 : ‖M‖ ≤ A * t := bound fun ω ↦ by
    rw [norm_mul]
    exact mul_le_mul (hW ω) (hT ω) (norm_nonneg _) hA
  have h4 : 1 / 2 ≤ ‖N‖ := by
    have h5 := norm_sub_norm_le (1 : ℂ) (1 - N)
    rw [norm_one, norm_sub_rev 1 N, sub_sub_cancel] at h5
    linarith
  have hN0 : N ≠ 0 := norm_pos_iff.mp (by linarith)
  have h5 : (∫ ω, W ω * f ω ∂ν) / N - M = ((∫ ω, W ω * f ω ∂ν) - M - M * (N - 1)) / N := by
    field_simp
    ring
  rw [h5, norm_div, div_le_iff₀ (by linarith)]
  calc _ ≤ A * δ + A * t * (t + δ) := (norm_sub_le _ _).trans (add_le_add h2 (by
          rw [norm_mul]
          exact mul_le_mul h3 h1 (norm_nonneg _) (by positivity)))
    _ = 2 * A * (δ + t * (t + δ)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The squared norm of a vector close to `(1 + s) Ω`: `‖ψ‖² = 1 + 2 Re s + O(ε + |s|²)`. -/
theorem norm_norm_sq_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ψ Ω : H}
    (hΩ : ‖Ω‖ = 1) {s : ℂ} {ε : ℝ} (h : ‖ψ - (1 + s) • Ω‖ ≤ ε) :
    ‖((‖ψ‖ ^ 2 : ℝ) : ℂ) - (1 + (s + conj s))‖ ≤ ε * (2 * ‖1 + s‖ + ε) + ‖s‖ ^ 2 := by
  have h2 : (1 + (s + conj s) : ℂ) = ((‖1 + s‖ ^ 2 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    simp only [map_add, map_one]
    ring
  rw [h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |‖ψ‖ - ‖1 + s‖| ≤ ε := by
    have h4 := (abs_norm_sub_norm_le ψ ((1 + s) • Ω)).trans h
    rwa [norm_smul, hΩ, mul_one] at h4
  have h5 : ‖ψ‖ + ‖1 + s‖ ≤ 2 * ‖1 + s‖ + ε := by linarith [(le_abs_self _).trans h3]
  have h6 : 0 ≤ ε := (abs_nonneg _).trans h3
  calc _ = |(‖ψ‖ - ‖1 + s‖) * (‖ψ‖ + ‖1 + s‖) + ‖s‖ ^ 2| := by congr 1; ring
    _ ≤ |‖ψ‖ - ‖1 + s‖| * (‖ψ‖ + ‖1 + s‖) + ‖s‖ ^ 2 := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ψ‖ + ‖1 + s‖),
        abs_of_nonneg (sq_nonneg ‖s‖)]
    _ ≤ _ := by gcongr

/-- **The average of a function `W` in the probability density of a family close to a unit vector**:
if `ψ = (1 + s) Ω + O(ε)` with `|s| ≤ σ`, and `W` has average zero for the reference measure, then
its average for the density `‖ψ‖² / ∫ ‖ψ‖²` is `∫ W 2 Re s`, up to terms of the order `ε + σ²`. -/
theorem norm_integral_mul_density_sub_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ ν) {Ω : H} (hΩ : ‖Ω‖ = 1) {W s : X → ℂ} {A σ ε δ : ℝ}
    (hWm : AEStronglyMeasurable W ν) (hsm : AEStronglyMeasurable s ν) (hW : ∀ x, ‖W x‖ ≤ A)
    (hs : ∀ x, ‖s x‖ ≤ σ) (h : ∀ x, ‖ψ x - (1 + s x) • Ω‖ ≤ ε)
    (hδ : ε * (2 * (1 + σ) + ε) + σ ^ 2 ≤ δ) (h2 : 2 * σ + δ ≤ 1 / 2) (hW0 : ∫ x, W x ∂ν = 0) :
    ‖∫ x, W x * (density ν ψ x : ℂ) ∂ν - ∫ x, W x * (s x + conj (s x)) ∂ν‖ ≤
      2 * A * (δ + 2 * σ * (2 * σ + δ)) := by
  have hdens : ∫ x, W x * (density ν ψ x : ℂ) ∂ν =
      (∫ x, W x * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) ∂ν) / ∫ x, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    rw [← integral_div, integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [density, Complex.ofReal_div, mul_div_assoc]
  rw [hdens]
  refine norm_integral_div_sub_le hWm
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hψ.norm.pow 2)) (hsm.add hsm.star) hW
    (fun x ↦ ?_) (fun x ↦ (norm_norm_sq_sub_le hΩ (h x)).trans (le_trans ?_ hδ)) h2 hW0
  · refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    linarith [hs x]
  · have h3 : 0 ≤ ε := (norm_nonneg _).trans (h x)
    have h4 : ‖1 + s x‖ ≤ 1 + σ := (norm_add_le _ _).trans (by simpa using hs x)
    gcongr
    exact hs x

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} [Fintype ι] {x : ι → V}

/-- **The first-order term of a Wilson loop**: in the sum `Σ_j (χ(hol p_j) + χ(hol p_j)^*)` only the
loop itself contributes, `∫ χ(hol p_i) Σ_j (χ(hol p_j) + χ(hol p_j)^*) = 1 + ∫ χ²`. -/
theorem integral_trace_holonomy_mul_sum [Nonempty n] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ h, D h * X = X * D h) → X ∈ Set.range (scalar n))
    (h1 : ∃ g, D g ≠ 1) (p : ∀ i, Λ.Path (x i) (x i))
    (hself : ∀ i, ∃ e, (p i).linkList.count e = 1)
    (hsep : ∀ i j, i ≠ j → ∃ e, ((p i).linkList.count e = 1 ∧ e ∉ (p j).linkList) ∨
      ((p j).linkList.count e = 1 ∧ e ∉ (p i).linkList)) (i : ι) :
    ∫ g, (D ((p i).holonomy g)).trace * ∑ j, ((D ((p j).holonomy g)).trace +
        conj (D ((p j).holonomy g)).trace) ∂Measure.pi (fun _ : E ↦ μ) =
      1 + ∫ h, (D h).trace * (D h).trace ∂μ := by
  classical
  have h0 := eq_zero_of_forall_mulVec_eq hU hcomm h1
  have hm := fun j ↦ memLp_trace_holonomy μ hD (p j)
  have hi1 : ∀ j, Integrable (fun g ↦ (D ((p i).holonomy g)).trace * (D ((p j).holonomy g)).trace)
      (Measure.pi fun _ : E ↦ μ) := fun j ↦ (memLp_top_mul (hm i) (hm j)).integrable le_top
  have hi2 : ∀ j, Integrable (fun g ↦ (D ((p i).holonomy g)).trace *
      star (D ((p j).holonomy g)).trace) (Measure.pi fun _ : E ↦ μ) := fun j ↦
    (memLp_top_mul (hm i) (hm j).star).integrable le_top
  simp only [Finset.mul_sum, mul_add, ← starRingEnd_apply] at hi2 ⊢
  rw [integral_finsetSum _ fun j _ ↦ by exact (hi1 j).add (hi2 j)]
  simp only [integral_add (hi1 _) (hi2 _)]
  rw [Finset.sum_eq_single i]
  · obtain ⟨e, he⟩ := hself i
    rw [integral_trace_holonomy_mul_self μ hD (p i) he, add_comm]
    congr 1
    exact integral_trace_holonomy_mul_star_self μ hD hU hcomm (p i) he
  · intro j _ hj
    obtain ⟨e, ⟨he, hq⟩ | ⟨he, hq⟩⟩ := hsep i j hj.symm
    · rw [integral_trace_holonomy_mul_eq_zero μ hD h0 (p i) (p j) he hq, zero_add]
      exact integral_trace_holonomy_mul_star_eq_zero μ hD h0 (p i) (p j) he hq
    · have h2 := integral_trace_holonomy_mul_eq_zero μ hD h0 (p j) (p i) he hq
      have h3 := congrArg star (integral_trace_holonomy_mul_star_eq_zero μ hD h0 (p j) (p i) he hq)
      rw [star_zero, ← starRingEnd_apply, ← integral_conj] at h3
      simp only [map_mul, starRingEnd_apply, star_star] at h3 ⊢
      simp only [mul_comm (D ((p i).holonomy _)).trace]
      rw [h2, h3, add_zero]
  · simp

/-- **The Wilson loops of a state close to the strong-coupling vacuum**: if
`ψ_z(g) = (1 + c z^k Σ_j (χ(hol p_j) + χ(hol p_j)^*)) Ω + O(z^{k+1})` uniformly in `g`, then
`⟨W(p_i)⟩ = 2 Re(c z^k) (1 + ∫ χ²) + O(z^{k+1})`. This is the step from the amplitudes to
the expectation value in arXiv:1607.08115, lines 1572–1583, for any lattice, any compact group and
any family of loops of which, for any two, one follows a link once that the other avoids. -/
theorem isBigO_integral_trace_holonomy_density [Nonempty n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ h, D h * X = X * D h) → X ∈ Set.range (scalar n))
    (h1 : ∃ g, D g ≠ 1) (p : ∀ i, Λ.Path (x i) (x i))
    (hself : ∀ i, ∃ e, (p i).linkList.count e = 1)
    (hsep : ∀ i j, i ≠ j → ∃ e, ((p i).linkList.count e = 1 ∧ e ∉ (p j).linkList) ∨
      ((p j).linkList.count e = 1 ∧ e ∉ (p i).linkList))
    {ψ : ℂ → (E → G) → H} (hψ : ∀ z, AEStronglyMeasurable (ψ z) (Measure.pi fun _ : E ↦ μ))
    {Ω : H} (hΩ : ‖Ω‖ = 1) {c : ℂ} {k : ℕ} (hk : k ≠ 0) {C : ℝ}
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ g, ‖ψ z g - (1 + c * z ^ k * ∑ j, ((D ((p j).holonomy g)).trace +
      conj (D ((p j).holonomy g)).trace)) • Ω‖ ≤ C * ‖z‖ ^ (k + 1)) (i : ι) :
    (fun z : ℂ ↦ ∫ g, (D ((p i).holonomy g)).trace *
        (density (Measure.pi fun _ : E ↦ μ) (ψ z) g : ℂ) ∂Measure.pi (fun _ : E ↦ μ) -
      2 * ((c * z ^ k).re : ℂ) * (1 + ∫ h, (D h).trace * (D h).trace ∂μ))
      =O[𝓝 0] fun z ↦ ‖z‖ ^ (k + 1) := by
  set ν := Measure.pi fun _ : E ↦ μ
  set S : (E → G) → ℂ := fun g ↦ ∑ j, ((D ((p j).holonomy g)).trace +
    conj (D ((p j).holonomy g)).trace) with hS
  obtain ⟨b, hb⟩ := (isCompact_range (Continuous.matrix_trace hD).norm).bddAbove
  have hb : ∀ h, ‖(D h).trace‖ ≤ b := fun h ↦ hb ⟨h, rfl⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1)
  have hSb : ∀ g, ‖S g‖ ≤ Fintype.card ι * (b + b) := fun g ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (b + b) fun j _ ↦
      (norm_add_le _ _).trans (add_le_add (hb _) ?_)).trans_eq (by simp; ring))
    rw [RCLike.norm_conj]
    exact hb _
  have hSr : ∀ g, conj (S g) = S g := fun g ↦ by
    simp only [hS, map_sum, map_add, Complex.conj_conj, add_comm]
  have hSm : AEStronglyMeasurable S ν := by
    have hj := fun j ↦ (memLp_trace_holonomy μ hD (p j)).aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hj j).add (hj j).star
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 1 (by simp) 1)
  set B := ‖c‖ * (Fintype.card ι * (b + b)) with hB
  have hB0 : 0 ≤ B := by positivity
  set K := C * (2 * (1 + B) + C) + B ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 ∧ 2 * B * ‖z‖ ^ k + K * ‖z‖ ^ (k + 1) ≤ 1 / 2 := by
    refine .and ?_ ?_
    · exact (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually_le_const one_pos
    · refine Filter.Tendsto.eventually_le_const (v := 0) (by norm_num)
        ((by fun_prop : Continuous fun z : ℂ ↦ 2 * B * ‖z‖ ^ k + K * ‖z‖ ^ (k + 1)).tendsto' _ _
          (by simp [hk]))
  refine IsBigO.of_bound (2 * b * (K + 2 * B * (2 * B + K))) (hsmall.mono fun z ⟨hz, hz'⟩ ↦ ?_)
  have hr0 := norm_nonneg z
  have hpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ hr0 hz
  have hpow2 : ‖z‖ ^ k * ‖z‖ ^ k ≤ ‖z‖ ^ (k + 1) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr0 hz (by omega)
  have hpow1 : ‖z‖ ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hz
  have hsb : ∀ g, ‖c * z ^ k * S g‖ ≤ B * ‖z‖ ^ k := fun g ↦ by
    rw [norm_mul, norm_mul, norm_pow, hB, mul_right_comm]
    gcongr
    exact hSb g
  have hT : ∫ g, (D ((p i).holonomy g)).trace * (c * z ^ k * S g + conj (c * z ^ k * S g)) ∂ν =
      2 * ((c * z ^ k).re : ℂ) * (1 + ∫ h, (D h).trace * (D h).trace ∂μ) := by
    rw [← integral_trace_holonomy_mul_sum μ hD hU hcomm h1 p hself hsep i, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only
    rw [map_mul, hSr, ← add_mul, Complex.add_conj]
    push_cast
    ring
  rw [← hT, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
  obtain ⟨e, he⟩ := hself i
  refine (norm_integral_mul_density_sub_le (hψ z) hΩ (W := fun g ↦ (D ((p i).holonomy g)).trace)
    (memLp_trace_holonomy μ hD (p i)).aestronglyMeasurable (hSm.const_mul _) (fun g ↦ hb _) hsb
    (h z hz) (δ := K * ‖z‖ ^ (k + 1)) ?_ (by linarith)
    (integral_trace_holonomy_eq_zero μ hD (eq_zero_of_forall_mulVec_eq hU hcomm h1) (p i)
      he)).trans ?_
  · have h6 : B * ‖z‖ ^ k ≤ B := mul_le_of_le_one_right hB0 hpow
    have h7 : C * ‖z‖ ^ (k + 1) ≤ C := mul_le_of_le_one_right hC hpow1
    calc _ ≤ C * ‖z‖ ^ (k + 1) * (2 * (1 + B) + C) + B ^ 2 * (‖z‖ ^ k * ‖z‖ ^ k) := by
          rw [mul_pow, ← sq (‖z‖ ^ k)]
          gcongr
      _ ≤ C * ‖z‖ ^ (k + 1) * (2 * (1 + B) + C) + B ^ 2 * ‖z‖ ^ (k + 1) := by gcongr
      _ = _ := by rw [hK]; ring
  · calc _ = 2 * b * (K * ‖z‖ ^ (k + 1) + 2 * B * (2 * B * (‖z‖ ^ k * ‖z‖ ^ k) +
          K * (‖z‖ ^ k * ‖z‖ ^ (k + 1)))) := by ring
      _ ≤ 2 * b * (K * ‖z‖ ^ (k + 1) + 2 * B * (2 * B * ‖z‖ ^ (k + 1) + K * ‖z‖ ^ (k + 1))) := by
        gcongr
        exact mul_le_of_le_one_left (by positivity) hpow
      _ = _ := by ring

end CompactGroup

end LGT

end
