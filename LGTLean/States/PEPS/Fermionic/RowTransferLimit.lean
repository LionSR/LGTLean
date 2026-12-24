/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LineInsertion
import LGTLean.States.PEPS.Fermionic.RowTransfer

/-!
# Long rectangular Wilson loops on a cylinder of fixed width

Consider the gauged fermionic projected entangled pair state on the cyclic cover of a lattice `Γ`
with equal layers, for example a state on the torus with rows `Γ`, and a rectangular Wilson loop of
height `t + 1` with vertical lines along the links `e₁` and `e₂` of the cut, a distance `R` apart.
Its expectation value is a quotient of powers of the averaged row operator `Φ̄` and of the row
operator `𝕋` with the two lines (`LGTLean/States/PEPS/Fermionic/RowTransfer.lean`). The width of the
rows is fixed, so `Φ̄` and `𝕋` are linear maps on finite-dimensional spaces, and the behaviour of
long loops follows from the spectra of the two maps (`LGTLean/Net/LineInsertion.lean`).

**Hypothesis on `Φ̄`.** `Φ̄` has a simple dominant eigenvalue `λ₀`, with the right and left
eigenvectors `v` and `u`, `u(v) = 1` (`Module.End.IsDominantPair`, which follows from
`Module.End.IsSimpleDominant`). Then

* `λ₀ > 0`, and `v` is even (`LGT.FermionicPEPS.averagedRow_eigenvalue_pos`);
* the expectation value converges for an infinite number of layers to
  `w(t) = ⟨α, 𝕋^t β⟩ / λ₀^{t+2}` (`LGT.FermionicPEPS.tendsto_expect_rectangle`), with
  `|w(t)| ≤ dim D` for a unitary representation `D` (`LGT.FermionicPEPS.norm_rectangleLimit_le`);
* `|w(t)| ≤ C (r / λ₀)^t` for every `r` larger than the moduli of the eigenvalues of `𝕋`
  (`LGT.FermionicPEPS.exists_norm_rectangleLimit_le`).

**Hypothesis on `𝕋`.** Let in addition `𝕋` have a semisimple dominant eigenvalue `λ_R`, of any
multiplicity, with the spectral projection `Q`, and let the overlap `⟨α, Q β⟩` with the two
horizontal ends of the loop not vanish. Then
`-log |w(t)| / t → V(R) = -log (|λ_R| / λ₀) ≥ 0`
(`LGT.FermionicPEPS.tendsto_neg_log_rectangleLimit`, `LGT.FermionicPEPS.norm_lineEigenvalue_le`).
The multiplicity must be allowed: the source finds degenerate leading eigenvalues for the operator
with one line (lines 1404–1406 and the caption in line 1686).

**Corrected (local-correction, the rate of a Wilson line).** The source writes the decay of a
vertical Wilson line of length `y' - y` as `(λ₁'/λ₀')^{(y'-y-1)/2}`, "where `λ₀'` and `λ₁'` are the
two largest eigenvalues of" the operator of two rows with the line (line 1400), and adds that the
relation "is not established rigorously" (line 1404). The rate is the ratio of the leading
eigenvalue of the operator with the line to the leading eigenvalue of the operator without the line;
the ratio of the source bounds only the corrections to the leading exponential
(`LGT.FermionicPEPS.isDominantExp_rectangleLimit`). See
`docs/paper-gaps/zwbc16_wilson_line_rate.tex`.

**What is not proved.** The hypotheses are statements on the spectra of two finite matrices for a
given state and width; the source computes such spectra numerically. The dependence of `λ_R / λ₀` on
the distance `R`, that is, whether `V(R)` grows linearly (an area law) or stays bounded (a perimeter
law), needs a uniform control in `R` and in the width, which no statement here gives. In the source
this part consists of numerical results on cylinders of circumference up to `8` and of estimates for
small and for large parameters (lines 1281–1295 and 1516–1627).

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 1255–1271 (long
cylinders and the leading eigenvalue), 1389–1404 (Wilson lines) and 1516–1541 (Wilson loops).
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2 Filter Topology Module.End
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

open scoped FermionFock

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {n : X → Type*} {r s : E → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
  [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]
  {G : Type*} [Group G] {Γ : Lattice X E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {C : Set E} [DecidablePred (· ∈ C)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (T : FermionicPEPS Γ Dm Dout Din) (μ : Measure G) [IsProbabilityMeasure μ]

/-- **The averaged row operator preserves the fermionic parity.** -/
theorem commute_parityConj_averagedRow (hDout : ∀ e, Continuous (Dout e))
    (O : ∀ x, vertexAlgebra n r s x) :
    Commute (parityConj (Mode n r s)) (T.averagedRow C O μ) := by
  have hi := (T.coordBounded_rowTransfer C O hDout).coordIntegrable
    (μ := Measure.pi fun _ : E ↦ μ)
  refine (map_vectorIntegral hi (LinearMap.mulLeft ℂ (parityConj (Mode n r s)))).trans
    (Eq.trans ?_ (map_vectorIntegral hi (LinearMap.mulRight ℂ (parityConj (Mode n r s)))).symm)
  exact congrArg _ (funext fun g ↦ (commute_parityConj_cellTransfer
    (disjoint_cutSource_cutTarget C) (T.rowBond_mem g)
      (mem_evenModeAlgebra_iff.mp (T.rowCell_mem O g)).2).eq)

/-- **The supertraces of the powers of the averaged row operator are nonnegative**, as squared norms
of the gauged states on the cyclic covers. -/
theorem trace_averagedRow_pow_nonneg (hDout : ∀ e, Continuous (Dout e)) (N : ℕ) [NeZero N] :
    0 ≤ LinearMap.trace ℂ _ (parityConj (Mode n r s) *
      T.averagedRow C (noObservable n r s) μ ^ N) := by
  have h := integral_fockInner_unroll (C := C) (fun _ : ZMod N ↦ T) μ hDout
    fun _ ↦ noObservable n r s
  rw [List.map_const', List.length_range, List.prod_replicate, unrollObservable_noObservable] at h
  have h1 : 0 ≤ ∫ g, fockInner _ ((unroll C fun _ : ZMod N ↦ T).backgroundState g)
      (vertexObservable (noObservable (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1)
        (fun e : E × ZMod N ↦ s e.1)) ((unroll C fun _ : ZMod N ↦ T).backgroundState g))
          ∂(Measure.pi fun _ : E × ZMod N ↦ μ) := by
    have hn : ∀ g, fockInner _ ((unroll C fun _ : ZMod N ↦ T).backgroundState g)
        (vertexObservable (noObservable (fun x : X × ZMod N ↦ n x.1)
          (fun e : E × ZMod N ↦ r e.1) (fun e : E × ZMod N ↦ s e.1))
            ((unroll C fun _ : ZMod N ↦ T).backgroundState g)) =
        ((‖(unroll C fun _ : ZMod N ↦ T).backgroundState g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
      rw [vertexObservable_noObservable, one_apply_eq_self, Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((unroll C fun _ : ZMod N ↦ T).backgroundState g)
    simp only [hn]
    rw [integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ by positivity)
  rw [h] at h1
  have h2 := mul_nonneg (inv_nonneg.mpr (pow_nonneg (zero_le_two (α := ℂ))
    (N * Fintype.card (Mode n r s)))) h1
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2

/-- **The dominant eigenvalue of the averaged row operator is positive, and its right eigenvector is
even.** -/
theorem averagedRow_eigenvalue_pos (hDout : ∀ e, Continuous (Dout e)) {l₀ : ℂ}
    {v : Module.End ℂ (Fock (Mode n r s))} {u : Module.Dual ℂ (Module.End ℂ (Fock (Mode n r s)))}
    (h : (T.averagedRow C (noObservable n r s) μ).IsDominantPair l₀ v u) :
    0 < l₀ ∧ parityConj (Mode n r s) v = v := by
  obtain ⟨ε, hε, hv, hu⟩ := exists_sign parityConj_mul_self
    (T.commute_parityConj_averagedRow (C := C) μ hDout _) h
  have h1 := h.isDominantExp (LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ (parityConj (Mode n r s)))
  have h2 : (LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ (parityConj (Mode n r s)))
      (rankOne v u) = ε := by
    refine (trace_mul_rankOne _ v u).trans ?_
    rw [hv, map_smul, h.apply_one, smul_eq_mul, mul_one]
  rw [h2] at h1
  have h3 := h1.pos (fun h0 ↦ by simp [h0] at hε) (by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    exact T.trace_averagedRow_pow_nonneg (C := C) μ hDout N)
  refine ⟨h3.1, ?_⟩
  have h4 : ε = 1 := by
    rcases mul_self_eq_one_iff.mp hε with h5 | h5
    · exact h5
    · rw [h5] at h3
      exact absurd (neg_pos.mp h3.2) (not_lt_of_gt zero_lt_one)
  rw [hv, h4, one_smul]

/-! ### Rectangles -/

section Rectangle

variable {l : Type*} [Fintype l] [DecidableEq l] {D : G →* Matrix l l ℂ}
  {e₁ e₂ : E} (he₁ : e₁ ∈ C) (c₁ : Γ.Path (Γ.dst e₁) (Γ.src e₁))
  (hc₁ : ∀ i ∈ c₁.steps, i.1 ∉ C) (he₂ : e₂ ∈ C) (c₂ : Γ.Path (Γ.dst e₂) (Γ.src e₂))
  (hc₂ : ∀ i ∈ c₂.steps, i.1 ∉ C) (p q : Γ.Path (Γ.src e₁) (Γ.src e₂))
  (hp : ∀ i ∈ p.steps, i.1 ∉ C) (hq : ∀ i ∈ q.steps, i.1 ∉ C)

variable (C D) in
/-- **The row operator with the two vertical lines** along `e₁` and `e₂`, as a linear map on the
operators of a row with the indices of the lines adjoined. -/
def lineOperator : Module.End ℂ (l × l → Module.End ℂ (Fock (Mode n r s))) :=
  lineMap (T.lineRow C (noObservable n r s) μ D (.forward e₁ c₁) (.forward e₂ c₂))

variable (C D) in
/-- The row operators of the layer with the lower horizontal path. -/
def lowerEnd (y : l × l) : Module.End ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  T.weightedRow C (noObservable n r s) μ fun g ↦ D (p.holonomy g) y.2 y.1

variable (C D) in
/-- The row operators of the layer with the upper horizontal path. -/
def upperEnd (z : l × l) : Module.End ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  T.weightedRow C (noObservable n r s) μ fun g ↦
    D ((Lattice.Path.forward e₂ c₂).holonomy g * (q.holonomy g)⁻¹ *
      ((Lattice.Path.forward e₁ c₁).holonomy g)⁻¹) z.1 z.2

variable (C D) in
/-- **The Wilson loop of height `t + 1` for an infinite number of layers**,
`w(t) = ⟨α, 𝕋^t β⟩ / λ₀^{t+2}`. -/
def rectangleLimit (l₀ : ℂ) (v : Module.End ℂ (Fock (Mode n r s)))
    (u : Module.Dual ℂ (Module.End ℂ (Fock (Mode n r s)))) (t : ℕ) : ℂ :=
  lineLimit l₀ v u (T.lineRow C (noObservable n r s) μ D (.forward e₁ c₁) (.forward e₂ c₂))
    (T.lowerEnd C μ D p) (T.upperEnd C μ D c₁ c₂ q) t

/-- The expectation value of the rectangle of height `t + 1` on `t + 2 + s` layers. -/
def rectangleExpect [μ.IsMulLeftInvariant] (hD : Continuous D) (hDout : ∀ e, Continuous (Dout e))
    (t s' : ℕ) : ℂ :=
  expect ((compactSystem (fun e : E × ZMod (t + 2 + s') ↦ r e.1)
    (fun e : E × ZMod (t + 2 + s') ↦ s e.1) (Γ.cyclicCover C (t + 2 + s'))
    (fun x : X × ZMod (t + 2 + s') ↦ Dm x.1) μ hD).wilsonLoop
    (Lattice.Path.rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq (t + 2 + s') (t + 1)))
    ((unroll C fun _ ↦ T).gaugedStateL2 μ fun e ↦ hDout e.1)

/-- **The Wilson loop for an infinite number of layers**, for a simple dominant eigenvalue of the
averaged row operator. Source: arXiv:1607.08115, lines 1255–1271, for
correlation functions of two rows. -/
theorem tendsto_expect_rectangle [μ.IsMulLeftInvariant] (hD : Continuous D)
    (hDout : ∀ e, Continuous (Dout e)) {l₀ : ℂ} {v : Module.End ℂ (Fock (Mode n r s))}
    {u : Module.Dual ℂ (Module.End ℂ (Fock (Mode n r s)))}
    (h : (T.averagedRow C (noObservable n r s) μ).IsDominantPair l₀ v u) (t : ℕ) :
    Tendsto (T.rectangleExpect μ he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq hD hDout t) atTop
      (𝓝 (T.rectangleLimit C μ D c₁ c₂ p q l₀ v u t)) :=
  (tendsto_lineQuotient parityConj_mul_self
    (T.commute_parityConj_averagedRow (C := C) μ hDout _) h _ _ _ t).congr fun s' ↦
      (expect_rectangle_translationInvariant he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq μ hD hDout t s' T).symm

/-- **A Wilson loop of a unitary representation is bounded by the dimension**, in a gauged state. -/
theorem norm_expect_wilsonLoop_le {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {n : V → Type*} {r s : E → Type*} [∀ x, Fintype (n x)]
    [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
    [∀ e, DecidableEq (s e)] {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
    {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
    (T : FermionicPEPS Λ Dm Dout Din) [μ.IsMulLeftInvariant] (hD : Continuous D)
    (hDout : ∀ e, Continuous (Dout e)) (hU : ∀ g, D g ∈ unitaryGroup l ℂ) {x : V}
    (p : Λ.Path x x) :
    ‖expect ((compactSystem r s Λ Dm μ hD).wilsonLoop p) (T.gaugedStateL2 μ hDout)‖ ≤
      Fintype.card l := by
  rw [T.expect_wilsonLoop]
  have h1 : ∫ g, density (Measure.pi fun _ : E ↦ μ) T.backgroundState g
      ∂(Measure.pi fun _ : E ↦ μ) ≤ 1 := by
    simp only [density]
    rw [integral_div]
    exact div_self_le_one _
  refine (norm_integral_le_of_norm_le (((integrable_density
    (T.memLp_backgroundState μ hDout 2)).const_mul (Fintype.card l : ℝ)))
      (.of_forall fun g ↦ ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (density_nonneg _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (density_nonneg _ _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦
      entry_norm_bound_of_unitary (hU _) i i).trans (by simp))
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1

section Bounds

variable {l₀ : ℂ} {v : Module.End ℂ (Fock (Mode n r s))}
  {u : Module.Dual ℂ (Module.End ℂ (Fock (Mode n r s)))}

include he₁ hc₁ he₂ hc₂ hp hq in
theorem norm_rectangleLimit_le [μ.IsMulLeftInvariant] (hD : Continuous D)
    (hDout : ∀ e, Continuous (Dout e)) (hU : ∀ g, D g ∈ unitaryGroup l ℂ)
    (h : (T.averagedRow C (noObservable n r s) μ).IsDominantPair l₀ v u) (t : ℕ) :
    ‖T.rectangleLimit C μ D c₁ c₂ p q l₀ v u t‖ ≤ Fintype.card l :=
  le_of_tendsto (T.tendsto_expect_rectangle μ he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq hD hDout h t).norm
    (.of_forall fun _ ↦ norm_expect_wilsonLoop_le μ _ hD _ hU _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] in
/-- **Decay of a long Wilson loop without hypotheses on overlaps**: `|w(t)| ≤ C (r / |λ₀|)^t` for
every `r` larger than the moduli of the eigenvalues of the row operator with the two lines. -/
theorem exists_norm_rectangleLimit_le (hl : l₀ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ k, (T.lineOperator C μ D c₁ c₂).HasEigenvalue k → ‖k‖ < ρ) :
    ∃ K : ℝ, ∀ t, ‖T.rectangleLimit C μ D c₁ c₂ p q l₀ v u t‖ ≤ K * (ρ / ‖l₀‖) ^ t :=
  exists_norm_lineLimit_le hl _ _ _ hρ h

variable {k : ℂ} {Q : Module.End ℂ (l × l → Module.End ℂ (Fock (Mode n r s)))}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] in
/-- **A long Wilson loop is a dominant exponential**: `w(t) = (λ_R / λ₀)^t (c + O(q^t))` with
`c = ⟨α, Q β⟩ / λ₀²`, if `λ_R` is a semisimple dominant eigenvalue of the row operator with the two
lines and `Q` its spectral projection. -/
theorem isDominantExp_rectangleLimit (hl : l₀ ≠ 0)
    (hK : (T.lineOperator C μ D c₁ c₂).IsDominantProjection k Q) :
    IsDominantExp (T.rectangleLimit C μ D c₁ c₂ p q l₀ v u) (k / l₀)
      (lineBra u (T.lowerEnd C μ D p) (Q fun z ↦ T.upperEnd C μ D c₁ c₂ q z v) / l₀ ^ 2) :=
  isDominantExp_lineLimit hl _ _ hK

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] in
/-- **The rate of decay of a long Wilson loop at fixed width**: if the overlap with the two
horizontal ends of the loop does not vanish, then `-log |w(t)| / t → -log (|λ_R| / |λ₀|)`. For the
relation to arXiv:1607.08115, line 1400, see the module docstring. -/
theorem tendsto_neg_log_rectangleLimit (hl : l₀ ≠ 0)
    (hK : (T.lineOperator C μ D c₁ c₂).IsDominantProjection k Q)
    (hab : lineBra u (T.lowerEnd C μ D p) (Q fun z ↦ T.upperEnd C μ D c₁ c₂ q z v) ≠ 0) :
    Tendsto (fun t : ℕ ↦ -Real.log ‖T.rectangleLimit C μ D c₁ c₂ p q l₀ v u t‖ / t) atTop
      (𝓝 (-Real.log (‖k‖ / ‖l₀‖))) :=
  tendsto_neg_log_lineLimit hl _ _ hK hab

include he₁ hc₁ he₂ hc₂ hp hq in
/-- **The rate is nonnegative**: `|λ_R| ≤ |λ₀|` for a unitary representation, if the overlap does
not vanish. -/
theorem norm_lineEigenvalue_le [μ.IsMulLeftInvariant] (hD : Continuous D)
    (hDout : ∀ e, Continuous (Dout e)) (hU : ∀ g, D g ∈ unitaryGroup l ℂ)
    (h : (T.averagedRow C (noObservable n r s) μ).IsDominantPair l₀ v u)
    (hK : (T.lineOperator C μ D c₁ c₂).IsDominantProjection k Q)
    (hab : lineBra u (T.lowerEnd C μ D p) (Q fun z ↦ T.upperEnd C μ D c₁ c₂ q z v) ≠ 0) :
    ‖k‖ ≤ ‖l₀‖ := by
  have hl : l₀ ≠ 0 := (h.isDominantExp 0).1
  have h1 := (T.isDominantExp_rectangleLimit μ c₁ c₂ p q (v := v) (u := u) hl hK).norm_le
    (div_ne_zero hab (pow_ne_zero 2 hl)) one_pos (K := Fintype.card l) fun t ↦ by
      rw [one_pow, mul_one]
      exact T.norm_rectangleLimit_le μ he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq hD hDout hU h t
  rwa [norm_div, div_le_one (norm_pos_iff.mpr hl)] at h1

end Bounds

end Rectangle

end FermionicPEPS

end LGT

end
