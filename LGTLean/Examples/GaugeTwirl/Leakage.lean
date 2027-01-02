/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gauge transformations between Trotter layers and the leakage out of the physical space

arXiv:2606.20242, `CTEM.tex`, inserts gauge transformations `e^{-i G·a}` between the layers of a
Trotter circuit and averages the measured values over the angles `a`. It states: "a carefully chosen
minimal set of discrete angles is sufficient to exactly evaluate the integral. This efficient
averaging effectively projects out the gauge-violating Trotter errors layer-by-layer" (line 334);
the gauge violation is improved from `O(t^{4.5})` to `O(t^{6.9–7.1})` (line 384); "Because the
post-processing strictly eliminates inter-irrep contributions, it prevents the wavefunction from
leaking into unphysical irrep subspaces at any time scale" (line 417).

**Corrected (false-source, leakage):** see `docs/paper-gaps/lc26_gauge_twirl.tex`. This file
considers the exact average over the gauge group `U(1)ⁿ` at each insertion.

* `LGT.GaugeTwirl.Sectors.average_leak`: the averaged probability of leaving the physical sector
  is the sum of the probabilities over all sequences of sectors.
* `LGT.GaugeTwirl.Sectors.average_leak_eq_zero_iff`: it vanishes only if no choice of the angles
  gives any leakage. So the average does not prevent leakage.
* `LGT.GaugeTwirl.Sectors.plainLeak_le`: the leakage without insertions is at most `K ^ m` times
  the average, for `K` sectors and `m` insertions, that is `m + 1` layers.
* `LGT.GaugeTwirl.Sectors.plainLeak_isBigO`: so the average is never of higher order in the time
  than the leakage without insertions.

`LGTLean.Examples.GaugeTwirl.Angles` treats the discrete set of angles.
-/

open Finset MeasureTheory
open scoped InnerProductSpace

namespace LGT.GaugeTwirl

variable {n : ℕ}

/-- The gauge angles at one insertion, divided by `2π`. The volume is the normalized Haar
measure of `U(1)ⁿ`. -/
abbrev Angles (n : ℕ) : Type := Fin n → UnitAddCircle

/-- The character `e^{-i s·a}` for `a = 2πx`. -/
noncomputable def phase (s : Fin n → ℤ) (x : Angles n) : ℂ := ∏ i, AddCircle.fourier (-s i) (x i)

/-- The joint eigenspaces of commuting Gauss operators `G_1, …, G_n` with integer eigenvalues:
orthogonal projections `proj k` with sum one, on which `G_i` has the value `charge k i`. -/
structure Sectors (n : ℕ) (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- The projection on a sector. -/
  proj : ι → Module.End ℂ E
  /-- The eigenvalues of the Gauss operators. -/
  charge : ι → Fin n → ℤ
  isSymmetricProjection : ∀ k, (proj k).IsSymmetricProjection
  proj_mul : ∀ k l, k ≠ l → proj k * proj l = 0
  sum_proj : ∑ k, proj k = 1
  charge_injective : Function.Injective charge

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The gauge transformation `e^{-i G·a}`, `a = 2πx`. -/
noncomputable def Sectors.gauge (S : Sectors n ι E) (x : Angles n) : Module.End ℂ E :=
  ∑ k, phase (S.charge k) x • S.proj k

/-- The circuit `V₀ ∏_j (W_j V_j)` with the operators `W_j` inserted between the layers;
arXiv:2606.20242, the display after line 326, where all layers are equal. -/
def circuit {m : ℕ} (V₀ : Module.End ℂ E) (V W : Fin m → Module.End ℂ E) : Module.End ℂ E :=
  V₀ * (List.ofFn fun j ↦ W j * V j).prod

/-- The probability of finding the state outside the sector `p`. -/
noncomputable def Sectors.outside (S : Sectors n ι E) (p : ι) (φ : E) : ℝ :=
  ‖(1 - S.proj p) φ‖ ^ 2

/-- The leakage out of the sector `p` for given angles. -/
noncomputable def Sectors.leak (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) (x : Fin m → Angles n) : ℝ :=
  S.outside p (circuit V₀ V (fun j ↦ S.gauge (x j)) ψ)

/-- The leakage of the circuit without insertions. -/
noncomputable def Sectors.plainLeak (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) : ℝ := S.outside p (circuit V₀ V 1 ψ)

/-- The leakage averaged over the gauge group at each insertion. -/
noncomputable def Sectors.averageLeak (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) : ℝ := ∫ x : Fin m → Angles n, S.leak p V₀ V ψ x

/-! ### Characters -/

lemma phase_zero (s : Fin n → ℤ) : phase s 0 = 1 := by simp [phase]

lemma phase_zero_left (x : Angles n) : phase 0 x = 1 := by simp [phase]

lemma phase_add (s : Fin n → ℤ) (x y : Angles n) : phase s (x + y) = phase s x * phase s y := by
  simp [phase, ← prod_mul_distrib, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add]

lemma star_phase_mul (s t : Fin n → ℤ) (x : Angles n) :
    (starRingEnd ℂ) (phase s x) * phase t x = phase (t - s) x := by
  simp only [phase, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add]
  congr 2; simp [sub_eq_add_neg]

lemma continuous_phase (s : Fin n → ℤ) : Continuous (phase s) :=
  continuous_finsetProd _ fun i _ ↦ (AddCircle.fourier (-s i)).continuous.comp (continuous_apply i)

lemma integral_fourier (k : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier k x = if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [measureReal_def]
  · exact integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index h one_pos)

/-- The average of a character over the gauge group. -/
lemma integral_phase (s : Fin n → ℤ) : ∫ x, phase s x = if s = 0 then 1 else 0 := by
  simp only [phase]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i (x : UnitAddCircle) ↦ (AddCircle.fourier (-s i) x : ℂ))]
  simp only [integral_fourier, neg_eq_zero, prod_ite_zero, prod_const_one, mem_univ, true_implies,
    funext_iff, Pi.zero_apply]

/-- `e^{-i G·a}` is a representation of `U(1)ⁿ`. -/
lemma Sectors.gauge_zero (S : Sectors n ι E) : S.gauge 0 = 1 := by
  simp [Sectors.gauge, phase_zero, S.sum_proj]

lemma Sectors.gauge_add (S : Sectors n ι E) (x y : Angles n) :
    S.gauge (x + y) = S.gauge x * S.gauge y := by
  classical
  simp only [Sectors.gauge, sum_mul_sum, smul_mul_smul_comm, phase_add]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_eq_single k (fun l _ hl ↦ by rw [S.proj_mul k l hl.symm, smul_zero]) (by simp),
    (S.isSymmetricProjection k).isIdempotentElem.eq]

/-! ### The expansion in sequences of sectors -/

/-- The circuit is linear in each inserted operator. -/
noncomputable def circuitMap {m : ℕ} (V₀ : Module.End ℂ E) (V : Fin m → Module.End ℂ E) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ Module.End ℂ E) (Module.End ℂ E) :=
  (LinearMap.mulLeft ℂ V₀).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ m (Module.End ℂ E)).compLinearMap
      fun j ↦ LinearMap.mulRight ℂ (V j))

lemma circuitMap_apply {m : ℕ} (V₀ : Module.End ℂ E) (V W : Fin m → Module.End ℂ E) :
    circuitMap V₀ V W = circuit V₀ V W := by
  simp [circuitMap, circuit]

/-- The part of the final state outside the sector `p` which has passed through the sectors
`k 0, …, k (m - 1)` at the insertions. -/
noncomputable def Sectors.part (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) (k : Fin m → ι) : E :=
  (1 - S.proj p) (circuit V₀ V (fun j ↦ S.proj (k j)) ψ)

lemma Sectors.expansion (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) (x : Fin m → Angles n) :
    (1 - S.proj p) (circuit V₀ V (fun j ↦ S.gauge (x j)) ψ) =
      ∑ k : Fin m → ι, (∏ j, phase (S.charge (k j)) (x j)) • S.part p V₀ V ψ k := by
  classical
  have h : circuit V₀ V (fun j ↦ S.gauge (x j)) =
      ∑ k : Fin m → ι, (∏ j, phase (S.charge (k j)) (x j)) •
        circuit V₀ V (fun j ↦ S.proj (k j)) := by
    simp only [← circuitMap_apply, Sectors.gauge]
    rw [MultilinearMap.map_sum]
    exact sum_congr rfl fun k _ ↦ MultilinearMap.map_smul_univ _ _ _
  rw [h, LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun k _ ↦ by rw [LinearMap.smul_apply, map_smul]; rfl

lemma Sectors.plain_expansion (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) :
    (1 - S.proj p) (circuit V₀ V 1 ψ) = ∑ k : Fin m → ι, S.part p V₀ V ψ k := by
  have h := S.expansion p V₀ V ψ 0
  simpa [S.gauge_zero, phase_zero, Pi.one_def] using h

/-- The circuit with all angles zero is the one without insertions. -/
lemma Sectors.leak_zero (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) : S.leak p V₀ V ψ 0 = S.plainLeak p V₀ V ψ := by
  simp [Sectors.leak, Sectors.plainLeak, S.gauge_zero, Pi.one_def]

/-- The average of a product of characters at the different insertions. -/
lemma integral_prod_phase {m : ℕ} (s : Fin m → Fin n → ℤ) :
    ∫ x : Fin m → Angles n, ∏ j, phase (s j) (x j) = if s = 0 then 1 else 0 := by
  rw [integral_fintype_prod_volume_eq_prod (fun j (x : Angles n) ↦ phase (s j) x)]
  simp only [integral_phase, prod_ite_zero, prod_const_one, mem_univ, true_implies, funext_iff,
    Pi.zero_apply]

/-- **The averaged leakage** is the sum over the sequences of sectors; compare the plain circuit,
where the same vectors are added before the norm is taken. -/
theorem Sectors.average_leak (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) :
    S.averageLeak p V₀ V ψ = ∑ k : Fin m → ι, ‖S.part p V₀ V ψ k‖ ^ 2 := by
  classical
  set w := S.part p V₀ V ψ with hw
  have h1 (x : Fin m → Angles n) : ((S.leak p V₀ V ψ x : ℝ) : ℂ) =
      ∑ k : Fin m → ι, ∑ l : Fin m → ι,
        (∏ j, phase (S.charge (l j) - S.charge (k j)) (x j)) * ⟪w k, w l⟫_ℂ := by
    rw [Sectors.leak, Sectors.outside, S.expansion, Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ k : Fin m → ι,
      (∏ j, phase (S.charge (k j)) (x j)) • w k)).symm.trans ?_
    rw [sum_inner]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, map_prod, ← prod_mul_distrib]
    simp only [star_phase_mul]
  have hint (k l : Fin m → ι) : Integrable fun x : Fin m → Angles n ↦
      (∏ j, phase (S.charge (l j) - S.charge (k j)) (x j)) * ⟪w k, w l⟫_ℂ :=
    (Continuous.mul (continuous_finsetProd _ fun j _ ↦
      (continuous_phase _).comp (continuous_apply j)) continuous_const
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : ((S.averageLeak p V₀ V ψ : ℝ) : ℂ) = ((∑ k, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Sectors.averageLeak, ← integral_complex_ofReal]
    simp only [h1]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l,
      Complex.ofReal_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint k l]
    simp only [integral_mul_const]
    have h3 (l : Fin m → ι) : ((fun j ↦ S.charge (l j) - S.charge (k j)) = 0) ↔ l = k := by
      simp only [funext_iff, Pi.zero_apply, sub_eq_zero]
      exact forall_congr' fun j ↦ ⟨fun h ↦ S.charge_injective (funext h), fun h i ↦ by rw [h]⟩
    simp only [integral_prod_phase (fun j ↦ S.charge (_ : ι) - S.charge _), h3, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  exact_mod_cast h2

lemma Sectors.average_nonneg (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) : 0 ≤ S.averageLeak p V₀ V ψ := by
  rw [S.average_leak]; positivity

/-- **The average does not prevent leakage**: it vanishes only if the circuit has no leakage for
any choice of the angles, in particular none without insertions (`Sectors.leak_zero`). -/
theorem Sectors.average_leak_eq_zero_iff (S : Sectors n ι E) (p : ι) {m : ℕ}
    (V₀ : Module.End ℂ E) (V : Fin m → Module.End ℂ E) (ψ : E) :
    S.averageLeak p V₀ V ψ = 0 ↔ ∀ x, S.leak p V₀ V ψ x = 0 := by
  constructor
  · intro h x
    rw [S.average_leak, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    have h0 (k : Fin m → ι) : S.part p V₀ V ψ k = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h k (mem_univ k)))
    rw [Sectors.leak, Sectors.outside, S.expansion]
    simp [h0]
  · intro h
    simp [Sectors.averageLeak, h]

/-- **The leakage without insertions is at most `K ^ m` times the average**, for `K` sectors and
`m` insertions. -/
theorem Sectors.plainLeak_le (S : Sectors n ι E) (p : ι) {m : ℕ} (V₀ : Module.End ℂ E)
    (V : Fin m → Module.End ℂ E) (ψ : E) :
    S.plainLeak p V₀ V ψ ≤ (Fintype.card ι : ℝ) ^ m * S.averageLeak p V₀ V ψ := by
  classical
  rw [Sectors.plainLeak, Sectors.outside, S.plain_expansion, S.average_leak]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (S.part p V₀ V ψ)) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k ↦ ‖S.part p V₀ V ψ k‖)
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl

/-- **No gain in the order in the time**: for circuits and states depending on a parameter, the
leakage without insertions is `O` of the average. So if the average is `O(t^k)`, so is the
leakage without insertions. -/
theorem Sectors.plainLeak_isBigO {T : Type*} (l : Filter T) (S : Sectors n ι E) (p : ι) {m : ℕ}
    (V₀ : T → Module.End ℂ E) (V : T → Fin m → Module.End ℂ E) (ψ : T → E) :
    (fun t ↦ S.plainLeak p (V₀ t) (V t) (ψ t)) =O[l]
      fun t ↦ S.averageLeak p (V₀ t) (V t) (ψ t) := by
  refine Asymptotics.IsBigO.of_bound ((Fintype.card ι : ℝ) ^ m) (Filter.Eventually.of_forall ?_)
  intro t
  have h0 : 0 ≤ S.plainLeak p (V₀ t) (V t) (ψ t) := sq_nonneg _
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (S.average_nonneg p _ _ _)]
  exact S.plainLeak_le p _ _ _

end LGT.GaugeTwirl
