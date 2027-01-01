/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowComparison
import LGTLean.Net.QuasiLocal
import LGTLean.Net.TrotterLocal
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Propagation measured by the distance to a commutant

Let `G = ∑_b T_b` be a finite sum of self-adjoint elements of a C*-algebra and
`τ_t(O) = e^{itG} O e^{-itG}`. For every term `a` let `S_a` be a set of elements, for example the
term `T_a` and the functions of the on-site degrees of freedom that `T_a` changes, such that `T_b`
commutes with `S_a` unless `b` is one of the finitely many terms `rel a` related to `a`. More
generally, the terms `T_b` not related to `a` need only preserve the commutant of `S_a` by their
commutators, such as the on-site terms if `S_a` is the algebra of a region: these terms, of any
size, do not enter the rate of propagation. The influence of the term `a` on `O` is measured by the
distance of `O` from the commutant of `S_a`,

`L_a(O) = inf {‖O - C‖ : C commutes with S_a}`      (`ManyBody.commutantDist`).

* `‖[T, O]‖ ≤ 2 ‖T‖ L_a(O)` if `T` commutes with the commutant of `S_a`
  (`ManyBody.norm_lie_le_commutantDist`).
* `L_a(τ_t(O)) ≤ L_a(O) + 2 ∫_0^t ∑_{b ∈ rel a} ‖T_b‖ L_b(τ_s(O)) ds`, in the form
  `ManyBody.IsEvolution.commutantDist_conj_le_of_deriv`.
* If `L_a(O) ≤ K ω_a` with `ω_a ≥ 0` and `∑_{b ∈ rel a} ‖T_b‖ ω_b ≤ J ω_a` for every `a`, then
  `L_a(τ_t(O)) ≤ K e^{2J|t|} ω_a` (`ManyBody.commutantDist_flow_le`).

The last two are proved for the evolution `V(t) O V(t)*` of a bounded measurable time-dependent
generator `∑_b T_b(s)`, with bounds `c_b` of the terms in place of the norms
(`ManyBody.IsEvolution.commutantDist_conj_le`); the rate is the same.

The hypothesis and the conclusion of the last statement have the same form, so that it can be
iterated over the steps of a product formula. `L_a` does not change under automorphisms that
preserve the commutant of `S_a`, such as the evolution of on-site terms of any size, bounded or not
(`ManyBody.commutantDist_map_le`). With `ω_a = μ^{-d_a}`, `d_a` the distance of the term `a` from
the support of `O`, this is a Lieb–Robinson bound.

Compared with the largest commutator `sup ‖[B, O]‖` over the elements `B` with the locality of `a`,
used in `LGTLean.Net.OnSitePropagation`, the distance from the commutant is an upper bound of the
commutators with unbounded operators affiliated with `S_a` as well, on the vectors where these are
defined (`LGTLean.Net.ProductFormula.LocalUnbounded`).

These statements mention no gauge theory and belong in QICLean.

*Source.* Lieb and Robinson, Commun. Math. Phys. 28, 251 (1972). The form with weights follows
`LGTLean.Net.LiebRobinson`; compare Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942,
`main_quantum.tex`, section `sec:LR_veclocity_on_site`, for the independence of the velocity of the
on-site terms.
-/

open Finset LGT.PeriodicAverage

noncomputable section

namespace ManyBody

/-! ### The distance to a commutant -/

section Dist

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The distance of `O` from the commutant of `S`. -/
def commutantDist (S : Set A) (O : A) : ℝ :=
  Metric.infDist O (Subalgebra.centralizer ℂ S : Set A)

variable {S : Set A} {O : A}

theorem commutantDist_nonneg (S : Set A) (O : A) : 0 ≤ commutantDist S O := Metric.infDist_nonneg

theorem commutantDist_le {C : A} (hC : C ∈ Subalgebra.centralizer ℂ S) :
    commutantDist S O ≤ ‖O - C‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hC

theorem commutantDist_le_norm (S : Set A) (O : A) : commutantDist S O ≤ ‖O‖ := by
  simpa using commutantDist_le (O := O) (S := S) (zero_mem _)

theorem commutantDist_eq_zero (hO : O ∈ Subalgebra.centralizer ℂ S) : commutantDist S O = 0 :=
  Metric.infDist_zero_of_mem hO

/-- A bound that is a continuous function of the distance from the elements of the commutant is a
bound in terms of the distance from the commutant. -/
theorem le_mul_commutantDist {x K : ℝ} (hK : 0 ≤ K)
    (h : ∀ C ∈ Subalgebra.centralizer ℂ S, x ≤ K * ‖O - C‖) : x ≤ K * commutantDist S O := by
  rcases hK.eq_or_lt with rfl | hK
  · simpa using h 0 (zero_mem _)
  rw [← div_le_iff₀' hK]
  refine (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun C hC ↦ ?_
  rw [div_le_iff₀' hK, dist_eq_norm]
  exact h C hC

/-- **Commutators in terms of the distance from the commutant.** The element `T` need only commute
with the commutant of `S`, for example `T ∈ S`. -/
theorem norm_lie_le_commutantDist {T : A}
    (hT : ∀ C ∈ Subalgebra.centralizer ℂ S, Commute T C) :
    ‖⁅T, O⁆‖ ≤ 2 * ‖T‖ * commutantDist S O := by
  refine le_mul_commutantDist (by positivity) fun C hC ↦ ?_
  have h1 : ⁅T, O⁆ = T * (O - C) - (O - C) * T := by
    rw [Ring.lie_def, mul_sub, sub_mul, (hT C hC).eq]
    abel
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

/-- An additive map that does not increase the norm and preserves the commutant does not increase
the distance from it. -/
theorem commutantDist_map_le (φ : A →+ A) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖)
    (hS : ∀ C ∈ Subalgebra.centralizer ℂ S, φ C ∈ Subalgebra.centralizer ℂ S) (O : A) :
    commutantDist S (φ O) ≤ commutantDist S O := by
  rw [← one_mul (commutantDist S O)]
  refine le_mul_commutantDist zero_le_one fun C hC ↦ ?_
  rw [one_mul]
  refine (commutantDist_le (hS C hC)).trans ?_
  rw [← map_sub]
  exact hφ _

/-- An element of the commutant preserves the commutant by commutators. -/
theorem lie_mem_centralizer {X C : A} (hX : X ∈ Subalgebra.centralizer ℂ S)
    (hC : C ∈ Subalgebra.centralizer ℂ S) : ⁅X, C⁆ ∈ Subalgebra.centralizer ℂ S := by
  rw [Ring.lie_def]
  exact sub_mem (mul_mem hX hC) (mul_mem hC hX)

/-- If the commutators with `X` preserve the elements of `S`, they preserve the commutant. This is
the case of an on-site term `X` and the algebra `S` of a region. -/
theorem lie_mem_centralizer_of_lie_mem {X C : A} (hX : ∀ Y ∈ S, ⁅X, Y⁆ ∈ S)
    (hC : C ∈ Subalgebra.centralizer ℂ S) : ⁅X, C⁆ ∈ Subalgebra.centralizer ℂ S := by
  rw [Subalgebra.mem_centralizer_iff] at hC ⊢
  intro Y hY
  have h1 := hC Y hY
  have h2 := hC _ (hX Y hY)
  rw [Ring.lie_def] at h2 ⊢
  have h3 : Y * (X * C - C * X) - (X * C - C * X) * Y =
      X * (Y * C) - (X * Y - Y * X) * C - Y * C * X - (X * (C * Y) - C * X * Y) := by
    noncomm_ring
  rw [← sub_eq_zero, h3, h2, h1]
  noncomm_ring

end Dist

/-! ### The evolution of a time-dependent generator -/

section Evolution

open MeasureTheory

variable {A : Type*} [CStarAlgebra A]

section Two

variable {K K' V V' : ℝ → A} {M M' : ℝ} (hK : AEStronglyMeasurable K volume)
  (hM : ∀ s, ‖K s‖ ≤ M) (hs : ∀ s, IsSelfAdjoint (K s)) (hK' : AEStronglyMeasurable K' volume)
  (hM' : ∀ s, ‖K' s‖ ≤ M') (hs' : ∀ s, IsSelfAdjoint (K' s)) (hV : IsEvolution K V)
  (hV' : IsEvolution K' V')
include hK hM hs hK' hM' hs' hV hV'

/-- **The interaction picture**: `V'(t)* Z(t) V'(t) - X = -i ∫₀ᵗ V'* [K - K', Z] V'` for
`Z(s) = V(s) X V(s)*` and two evolutions `V`, `V'` of `K`, `K'`. -/
theorem IsEvolution.star_conj_conj_sub_eq (X : A) (t : ℝ) :
    star (V' t) * (V t * X * star (V t)) * V' t - X = ∫ s in (0 : ℝ)..t,
      -(Complex.I • (star (V' s) * ⁅K s - K' s, V s * X * star (V s)⁆ * V' s)) := by
  have hu := hV.mem_unitary hK hM hs
  have hu' := hV'.mem_unitary hK' hM' hs'
  have hVl := hV.locallyLipschitz hK hM
  have hVl' := hV'.locallyLipschitz hK' hM'
  have hst := fun {W : ℝ → A} (hW : LocallyLipschitz W) ↦
    (star_isometry.lipschitzWith.locallyLipschitz (α := A)).comp hW
  have hZl := (hVl.mul_of_normedRing (LocallyLipschitz.const X)).mul_of_normedRing (hst hVl)
  have hZm := hZl.continuous.aestronglyMeasurable (μ := (volume : Measure ℝ))
  have hD : AEStronglyMeasurable (fun s ↦ K s - K' s) volume := hK.sub hK'
  have hC : AEStronglyMeasurable (fun s ↦ ⁅K s - K' s, V s * X * star (V s)⁆) volume :=
    (hD.mul hZm).sub (hZm.mul hD)
  have h := sub_eq_integral_of_ae_hasDerivAt (u := fun _ ↦ 2 * ((M + M') * ‖X‖))
    (g := fun s ↦ -(Complex.I • (star (V' s) * ⁅K s - K' s, V s * X * star (V s)⁆ * V' s)))
    (((hst hVl').mul_of_normedRing hZl).mul_of_normedRing hVl')
    ((((hV'.continuous.star.aestronglyMeasurable.mul hC).mul
      hV'.continuous.aestronglyMeasurable).const_smul Complex.I).neg) continuous_const
    (fun s ↦ ?_) ?_ 0 t
  · simpa [hV.zero, hV'.zero] using h
  · rw [norm_neg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hu' s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu' s))]
    refine (ProductFormula.norm_lie_le_of_le le_rfl le_rfl).trans ?_
    rw [norm_unitary_conj_eq (hu s), mul_assoc]
    have := (norm_sub_le (K s) (K' s)).trans (add_le_add (hM s) (hM' s))
    gcongr
  · filter_upwards [hV.ae_hasDerivAt hK hM, hV'.ae_hasDerivAt hK' hM'] with s h1 h2
    refine ((h2.star.fun_mul ((h1.mul_const X).fun_mul h1.star)).fun_mul h2).congr_deriv ?_
    rw [star_neg, star_smul, star_mul, (hs' s).star_eq, star_neg, star_smul, star_mul,
      (hs s).star_eq, Complex.star_def, Complex.conj_I, Ring.lie_def]
    simp only [neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc,
      mul_neg, neg_mul, smul_sub, add_mul, mul_add]
    abel

/-- **Two evolutions of one element**: if `‖[K(s) - K'(s), V(s) X V(s)*]‖ ≤ C` for `0 < s ≤ t`,
then `‖V(t) X V(t)* - V'(t) X V'(t)*‖ ≤ C t`. -/
theorem IsEvolution.norm_conj_sub_conj_le (X : A) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ s ∈ Set.Ioc 0 t, ‖⁅K s - K' s, V s * X * star (V s)⁆‖ ≤ C) :
    ‖V t * X * star (V t) - V' t * X * star (V' t)‖ ≤ C * t := by
  have hu' := hV'.mem_unitary hK' hM' hs'
  have h1 : V t * X * star (V t) - V' t * X * star (V' t) =
      V' t * (star (V' t) * (V t * X * star (V t)) * V' t - X) * star (V' t) := by
    have h4 : ∀ X, V' t * (star (V' t) * X) = X := fun X ↦ by
      rw [← mul_assoc, (Unitary.mem_iff.mp (hu' t)).2, one_mul]
    simp only [mul_sub, sub_mul, mul_assoc, h4, (Unitary.mem_iff.mp (hu' t)).2, mul_one]
  rw [h1, norm_unitary_conj_eq (hu' t),
    hV.star_conj_conj_sub_eq hK hM hs hK' hM' hs' hV' X t]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg ht])
  rw [Set.uIoc_of_le ht] at hs
  rw [norm_neg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hu' s),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu' s))]
  exact hC s hs

end Two

section One

variable {K V : ℝ → A} {M : ℝ} (hK : AEStronglyMeasurable K volume) (hM : ∀ s, ‖K s‖ ≤ M)
  (hs : ∀ s, IsSelfAdjoint (K s)) (hV : IsEvolution K V)
include hK hM hs hV

/-- The backward evolution. -/
theorem IsEvolution.comp_neg : IsEvolution (fun s ↦ -K (-s)) fun s ↦ V (-s) := by
  simpa [hV.zero] using hV.comp_affine hK hM hs 0 (-1)

/-- The conjugation by the evolution preserves a closed subspace that is preserved by the
commutators with the generator. -/
theorem IsEvolution.conj_star_mem {W : Submodule ℂ A} (hW : IsClosed (W : Set A))
    (h : ∀ s, ∀ X ∈ W, ⁅K s, X⁆ ∈ W) {X : A} (hX : X ∈ W) (t : ℝ) :
    V t * X * star (V t) ∈ W := by
  wlog ht : 0 ≤ t generalizing K V t
  · have hm := aestronglyMeasurable_comp_affine hK 0 (-1)
    simp only [zero_add, neg_one_mul] at hm
    have h1 := this (K := fun s ↦ -K (-s)) (V := fun s ↦ V (-s)) hm.neg
      (fun s ↦ by simpa using hM (-s)) (fun s ↦ (hs (-s)).neg) (hV.comp_neg hK hM hs)
      (fun s X hX ↦ by
        have h2 : ⁅-K (-s), X⁆ = -⁅K (-s), X⁆ := by simp only [Ring.lie_def]; noncomm_ring
        rw [h2]
        exact neg_mem (h _ X hX)) (-t) (by linarith)
    simpa using h1
  have hu := hV.mem_unitary hK hM hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set Z : ℝ → A := fun s ↦ V s * X * star (V s) with hZ
  have hZc : Continuous Z := by have := hV.continuous; fun_prop
  -- the class of `Z` in the quotient satisfies a linear integral inequality
  let W' : Submodule ℝ A := W.restrictScalars ℝ
  have hW' : IsClosed (W' : Set A) := hW
  set d : ℝ → ℝ := fun s ↦ ‖W'.mkQL (Z s)‖ with hd
  have hdc : Continuous d := (W'.mkQL.continuous.comp hZc).norm
  have hlie : ∀ s, ‖W'.mkQL (-(Complex.I • ⁅K s, Z s⁆))‖ ≤ 2 * M * d s := fun s ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm, hm2⟩ := QuotientAddGroup.norm_lt_iff.mp
      (show d s < d s + ε / (2 * M + 1) by simp only [lt_add_iff_pos_right]; positivity)
    have h1 : Z s - m ∈ W' := (Submodule.Quotient.eq W').mp hm.symm
    have h2 : W'.mkQL (-(Complex.I • ⁅K s, Z s⁆)) = W'.mkQL (-(Complex.I • ⁅K s, m⁆)) :=
      (Submodule.Quotient.eq W').mpr (by
        have h3 : -(Complex.I • ⁅K s, Z s⁆) - -(Complex.I • ⁅K s, m⁆) =
            -(Complex.I • ⁅K s, Z s - m⁆) := by
          simp only [Ring.lie_def, mul_sub, sub_mul, smul_sub]
          abel
        rw [h3]
        exact W.neg_mem (W.smul_mem _ (h s _ h1)))
    rw [h2]
    refine (Submodule.Quotient.norm_mk_le W' _).trans ?_
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine (ProductFormula.norm_lie_le_of_le le_rfl le_rfl).trans ?_
    have h3 : 2 * M * (ε / (2 * M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : ‖K s‖ * ‖m‖ ≤ M * (d s + ε / (2 * M + 1)) :=
      mul_le_mul (hM s) hm2.le (norm_nonneg _) hM0
    linarith
  have hint : ∀ r, 0 ≤ r → d r ≤ 2 * M * ∫ s in (0 : ℝ)..r, d s := fun r hr ↦ by
    have h0 : IsEvolution (fun _ ↦ (0 : A)) fun _ ↦ 1 := ⟨continuous_const, fun t ↦ by simp⟩
    have h1 := hV.star_conj_conj_sub_eq hK hM hs aestronglyMeasurable_const
      (M' := 0) (fun _ ↦ by simp) (fun _ ↦ .zero A) h0 X r
    simp only [star_one, one_mul, mul_one, sub_zero] at h1
    have hZm := hZc.aestronglyMeasurable (μ := (volume : Measure ℝ))
    have hi : IntervalIntegrable (fun s ↦ -(Complex.I • ⁅K s, Z s⁆)) volume 0 r := by
      refine intervalIntegrable_of_norm_le (u := fun _ ↦ 2 * (M * ‖X‖))
        (((hK.mul hZm).sub (hZm.mul hK)).const_smul Complex.I).neg continuous_const
        (fun s ↦ ?_) _ _
      change ‖-(Complex.I • ⁅K s, Z s⁆)‖ ≤ _
      rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
      refine (ProductFormula.norm_lie_le_of_le le_rfl le_rfl).trans ?_
      rw [hZ, norm_unitary_conj_eq (hu s), mul_assoc]
      have := hM s
      gcongr
    have h2 : W'.mkQL (Z r) = ∫ s in (0 : ℝ)..r, W'.mkQL (-(Complex.I • ⁅K s, Z s⁆)) := by
      rw [W'.mkQL.intervalIntegral_comp_comm hi, ← h1]
      exact (Submodule.Quotient.eq W').mpr (by
        rw [hZ, sub_sub_cancel]
        exact hX)
    rw [hd]
    dsimp only
    rw [h2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hr (.of_forall fun s _ ↦ hlie s)
      ((hdc.const_mul _).intervalIntegrable _ _)
  -- Grönwall's inequality
  have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r ↦ ∫ s in (0 : ℝ)..r, d s)
    (f' := d) (δ := 0) (K := 2 * M) (ε := 0) (a := 0) (b := t)
    (intervalIntegral.continuous_primitive (fun a b ↦ hdc.intervalIntegrable a b) 0).continuousOn
    (fun r _ ↦ (hdc.integral_hasStrictDerivAt 0 r).hasDerivAt.hasDerivWithinAt) (by simp)
    (fun r hr ↦ by
      have h3 := hint r hr.1
      rw [add_zero, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg hr.1 fun s _ ↦ norm_nonneg _)]
      exact h3) t (Set.right_mem_Icc.mpr ht)
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h2
  have h3 := hint t ht
  rw [h2, mul_zero] at h3
  exact (Submodule.Quotient.mk_eq_zero W').mp (norm_le_zero_iff.mp h3)

end One

variable {τ : Type*} [Fintype τ] {S : τ → Set A} {T : τ → ℝ → A} {rel : τ → Finset τ} {c : τ → ℝ}
  (hm : ∀ a, AEStronglyMeasurable (T a) volume) (hc : ∀ a s, ‖T a s‖ ≤ c a)
  (hT : ∀ a s, IsSelfAdjoint (T a s))
  (hTS : ∀ a s, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (T a s) C)
  (hrel : ∀ a, ∀ b ∉ rel a, ∀ s, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
    ⁅T b s, C⁆ ∈ Subalgebra.centralizer ℂ (S a))
include hm hc hT hTS hrel

/-- **The influence of one term.** Let `V` be the evolution of `∑_b T_b(s)` and
`Z(s) = V(s) O V(s)*`. If `2 ∑_{b ∈ rel a} c_b L_b(Z(s)) ≤ β'(s)` for `0 ≤ s ≤ t`, where
`‖T_b(s)‖ ≤ c_b`, and `L_a(O) ≤ β(0)`, then `L_a(Z(t)) ≤ β(t)`. -/
theorem IsEvolution.commutantDist_conj_le_of_deriv {V : ℝ → A}
    (hV : IsEvolution (fun s ↦ ∑ b, T b s) V) (O : A) (a : τ) {β β' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h0 : commutantDist (S a) O ≤ β 0) (hβ : ∀ s, HasDerivAt β (β' s) s)
    (hβc : Continuous β') (hb : ∀ s ∈ Set.Ioc 0 t, 2 * ∑ b ∈ rel a, c b *
      commutantDist (S b) (V s * O * star (V s)) ≤ β' s) :
    commutantDist (S a) (V t * O * star (V t)) ≤ β t := by
  classical
  have hsm : ∀ s : Finset τ, AEStronglyMeasurable (fun r ↦ ∑ b ∈ s, T b r) volume := fun s ↦
    Finset.aestronglyMeasurable_fun_sum s fun b _ ↦ hm b
  have hsM : ∀ (s : Finset τ) (r : ℝ), ‖∑ b ∈ s, T b r‖ ≤ ∑ b ∈ s, c b := fun s r ↦
    norm_sum_le_of_le _ fun b _ ↦ hc b r
  have hss : ∀ (s : Finset τ) (r : ℝ), IsSelfAdjoint (∑ b ∈ s, T b r) := fun s r ↦
    isSelfAdjoint_sum _ fun b _ ↦ hT b r
  obtain ⟨V', hV'⟩ := exists_isEvolution (hsm (rel a)ᶜ) (hsM _)
  have hu' := hV'.mem_unitary (hsm _) (hsM _) (hss _)
  have hcl : IsClosed (Subalgebra.centralizer ℂ (S a) : Set A) := by
    rw [Subalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  have hsub : ∀ s, ∑ b, T b s - ∑ b ∈ (rel a)ᶜ, T b s = ∑ b ∈ rel a, T b s := fun s ↦ by
    rw [← Finset.sum_add_sum_compl (rel a) fun b ↦ T b s, add_sub_cancel_right]
  have hlie : ∀ (s : Finset τ) (r : ℝ) (C : A), ⁅∑ b ∈ s, T b r, C⁆ = ∑ b ∈ s, ⁅T b r, C⁆ :=
    fun s r C ↦ by simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  have key := hV.star_conj_conj_sub_eq (hsm _) (hsM _) (hss _) (hsm (rel a)ᶜ) (hsM _) (hss _)
    hV' O t
  have h1 : ‖star (V' t) * (V t * O * star (V t)) * V' t - O‖ ≤ β t - β 0 := by
    rw [key, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hβ s)
      (hβc.intervalIntegrable _ _)]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs ↦ ?_)
      (hβc.intervalIntegrable _ _)
    refine le_trans ?_ (hb s hs)
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hu' s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu' s)), hsub, hlie, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
      (norm_lie_le_commutantDist (hTS b s)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hc b s) (commutantDist_nonneg _ _)) zero_le_two
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC, hCε⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem _⟩).1
    (show commutantDist (S a) O < β 0 + ε by linarith)
  rw [dist_eq_norm] at hCε
  have h2 := hV'.conj_star_mem (hsm _) (hsM _) (hss _)
    (W := Subalgebra.toSubmodule (Subalgebra.centralizer ℂ (S a))) hcl (fun s X hX ↦ by
      rw [hlie]
      exact Submodule.sum_mem _ fun b hb ↦ hrel a b (Finset.mem_compl.1 hb) s X hX) hC t
  refine (commutantDist_le h2).trans ?_
  have h3 : V t * O * star (V t) - V' t * C * star (V' t) =
      V' t * (star (V' t) * (V t * O * star (V t)) * V' t - C) * star (V' t) := by
    have h4 : ∀ X, V' t * (star (V' t) * X) = X := fun X ↦ by
      rw [← mul_assoc, (Unitary.mem_iff.mp (hu' t)).2, one_mul]
    simp only [mul_sub, sub_mul, mul_assoc, h4, (Unitary.mem_iff.mp (hu' t)).2, mul_one]
  rw [h3, norm_unitary_conj_eq (hu' t)]
  have h4 := norm_sub_le_norm_sub_add_norm_sub
    (star (V' t) * (V t * O * star (V t)) * V' t) O C
  linarith

/-- **Propagation with weights, for a time-dependent generator.** Let `V` be the evolution of
`∑_b T_b(s)`, with measurable self-adjoint terms, `‖T_b(s)‖ ≤ c_b`, and let `ω_a ≥ 0` satisfy
`∑_{b ∈ rel a} c_b ω_b ≤ J ω_a` for every term. If `L_a(O) ≤ K ω_a` for every `a`, then
`L_a(V(t) O V(t)*) ≤ K e^{2J|t|} ω_a` for every `a`. The dependence on the time does not change the
rate, and the statement can be iterated over the steps of a product formula. -/
theorem IsEvolution.commutantDist_conj_le {V : ℝ → A}
    (hV : IsEvolution (fun s ↦ ∑ b, T b s) V) {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) {J K : ℝ}
    (hK : 0 ≤ K) (hJω : ∀ a, ∑ b ∈ rel a, c b * ω b ≤ J * ω a) {O : A}
    (hO : ∀ a, commutantDist (S a) O ≤ K * ω a) (a : τ) (t : ℝ) :
    commutantDist (S a) (V t * O * star (V t)) ≤ K * Real.exp (2 * J * |t|) * ω a := by
  have hsm : AEStronglyMeasurable (fun r ↦ ∑ b, T b r) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun b _ ↦ hm b
  have hsM : ∀ r : ℝ, ‖∑ b, T b r‖ ≤ ∑ b, c b := fun r ↦ norm_sum_le_of_le _ fun b _ ↦ hc b r
  have hss : ∀ r : ℝ, IsSelfAdjoint (∑ b, T b r) := fun r ↦ isSelfAdjoint_sum _ fun b _ ↦ hT b r
  wlog ht : 0 ≤ t generalizing T V t
  · have h1 := this (T := fun b s ↦ -T b (-s)) (V := fun s ↦ V (-s)) (t := -t)
      (fun b ↦ (by simpa using aestronglyMeasurable_comp_affine (hm b) 0 (-1) :
        AEStronglyMeasurable (fun s ↦ T b (-s)) volume).neg)
      (fun b s ↦ by simpa using hc b (-s)) (fun b s ↦ (hT b (-s)).neg)
      (fun b s C hC ↦ (hTS b (-s) C hC).neg_left)
      (fun b b' hb s C hC ↦ by
        have h1 : ⁅-T b' (-s), C⁆ = -⁅T b' (-s), C⁆ := by simp only [Ring.lie_def]; noncomm_ring
        rw [h1]
        exact neg_mem (hrel b b' hb (-s) C hC))
      (by simpa only [Finset.sum_neg_distrib] using hV.comp_neg hsm hsM hss)
      (by
        simp only [Finset.sum_neg_distrib]
        exact (by simpa using aestronglyMeasurable_comp_affine hsm 0 (-1) :
          AEStronglyMeasurable (fun s ↦ ∑ b, T b (-s)) volume).neg)
      (fun r ↦ by simpa using hsM (-r)) (fun r ↦ by simpa using (hss (-r)).neg) (by linarith)
    simpa using h1
  rw [abs_of_nonneg ht]
  have hu := hV.mem_unitary hsm hsM hss
  have hc0 : ∀ b, 0 ≤ c b := fun b ↦ (norm_nonneg _).trans (hc b 0)
  set M := ‖O‖ with hM
  set g := ∑ b, c b with hg
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun b _ ↦ hc0 b
  have key : ∀ (n : ℕ) (a : τ) (t : ℝ), 0 ≤ t → commutantDist (S a) (V t * O * star (V t)) ≤
      K * Real.exp (2 * J * t) * ω a + M * ((2 * g * t) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero =>
      intro a t ht
      have h5 : 0 ≤ K * Real.exp (2 * J * t) * ω a :=
        mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (hω a)
      have h6 := (commutantDist_le_norm (S a) (V t * O * star (V t))).trans_eq
        (norm_unitary_conj_eq (hu t) O)
      simpa using h6.trans (le_add_of_nonneg_left h5)
    | succ n ih =>
      intro a t ht
      refine hV.commutantDist_conj_le_of_deriv hm hc hT hTS hrel O a
        (β := fun t ↦ K * Real.exp (2 * J * t) * ω a +
          M * ((2 * g * t) ^ (n + 1) / (n + 1).factorial))
        (β' := fun t ↦ K * (Real.exp (2 * J * t) * (2 * J)) * ω a +
          M * (2 * g * ((2 * g * t) ^ n / n.factorial))) ht
        (by simpa using hO a) (fun s ↦ ?_) (by fun_prop) fun s hs ↦ ?_
      · have h5 : HasDerivAt (fun s : ℝ ↦ 2 * J * s) (2 * J) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * J)
        have h6 : HasDerivAt (fun s : ℝ ↦ 2 * g * s) (2 * g) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * g)
        refine (((h5.exp.const_mul K).mul_const (ω a)).add
          (((h6.pow (n + 1)).div_const _).const_mul M)).congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      · set R := M * ((2 * g * s) ^ n / n.factorial) with hR
        have hR0 : 0 ≤ R := by have := hs.1; positivity
        have h5 : ∑ b ∈ rel a, c b ≤ g := Finset.sum_le_univ_sum_of_nonneg hc0
        calc _ ≤ 2 * ∑ b ∈ rel a, c b * (K * Real.exp (2 * J * s) * ω b + R) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_left (ih b s hs.1.le) (hc0 b)) zero_le_two
          _ = 2 * (K * Real.exp (2 * J * s) * ∑ b ∈ rel a, c b * ω b +
                (∑ b ∈ rel a, c b) * R) := by
              rw [Finset.mul_sum (rel a) _ (K * _), Finset.sum_mul, ← Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ ≤ 2 * (K * Real.exp (2 * J * s) * (J * ω a) + g * R) := by gcongr; exact hJω a
          _ = _ := by rw [hR]; ring
  -- the remainder tends to zero
  have h5 := ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * g * t)).const_mul M).const_add
    (K * Real.exp (2 * J * t) * ω a)
  rw [mul_zero, add_zero] at h5
  exact ge_of_tendsto' h5 fun n ↦ key n a t ht

end Evolution

/-! ### The evolution of a time-independent generator -/

section Flow

/-- The evolution generated by `N` preserves a closed subspace that is preserved by the commutators
with `N`. -/
theorem flow_mem_of_lie_mem {A : Type*} [CStarAlgebra A]
    {W : Submodule ℂ A} (hW : IsClosed (W : Set A)) {N : A}
    (h : ∀ X ∈ W, ⁅N, X⁆ ∈ W) {X : A} (hX : X ∈ W) (t : ℝ) : flow N t X ∈ W := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hc : ∀ u : ℝ, u • Complex.I • N = (u * Complex.I : ℂ) • N := fun u ↦ by
    rw [← Complex.coe_smul, smul_smul]
  rw [flow, neg_smul, exp_mul_mul_exp_neg_eq_tsum, hc]
  refine tsum_mem hW fun m ↦ ?_
  rw [← Complex.coe_smul]
  refine W.smul_mem _ ?_
  induction m with
  | zero => exact hX
  | succ m ih =>
    rw [Function.iterate_succ_apply', smul_lie']
    exact W.smul_mem _ (h _ ih)

/-- `τ_t(X) = V(t) X V(t)*` for the evolution `V` of the generator `-N`. -/
theorem exists_isEvolution_flow_eq {A : Type*} [CStarAlgebra A] {N : A} (hN : IsSelfAdjoint N) :
    ∃ V, IsEvolution (fun _ ↦ -N) V ∧ ∀ t X, flow N t X = V t * X * star (V t) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  refine ⟨_, isEvolution_exp (-N), fun t X ↦ ?_⟩
  rw [NormedSpace.star_exp, star_smul, star_smul, star_neg (R := A), hN.star_eq,
    star_trivial, Complex.star_def, Complex.conj_I, flow]
  simp only [smul_neg, neg_smul, neg_neg]

/-- **Propagation with weights.** Let `T_a` be self-adjoint and commute with the commutant of `S_a`,
let the commutators with `T_b`, `b ∉ rel a`, preserve this commutant, and let `ω_a ≥ 0` with
`∑_{b ∈ rel a} ‖T_b‖ ω_b ≤ J ω_a` for every term. If `L_a(O) ≤ K ω_a` for every `a`, then
`L_a(τ_t(O)) ≤ K e^{2J|t|} ω_a` for every `a`. The statement can be iterated over the steps of a
product formula. This is `ManyBody.IsEvolution.commutantDist_conj_le` for a constant generator. -/
theorem commutantDist_flow_le {A τ : Type*} [CStarAlgebra A] [Fintype τ] {S : τ → Set A}
    {T : τ → A} {rel : τ → Finset τ} (hT : ∀ a, IsSelfAdjoint (T a))
    (hTS : ∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (T a) C)
    (hrel : ∀ a, ∀ b ∉ rel a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
      ⁅T b, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) {J K : ℝ}
    (hK : 0 ≤ K) (hJω : ∀ a, ∑ b ∈ rel a, ‖T b‖ * ω b ≤ J * ω a) {O : A}
    (hO : ∀ a, commutantDist (S a) O ≤ K * ω a) (a : τ) (t : ℝ) :
    commutantDist (S a) (flow (∑ b, T b) t O) ≤ K * Real.exp (2 * J * |t|) * ω a := by
  obtain ⟨V, hV, h⟩ := exists_isEvolution_flow_eq (isSelfAdjoint_sum univ fun b _ ↦ hT b)
  rw [h]
  simp only [← Finset.sum_neg_distrib] at hV
  exact hV.commutantDist_conj_le (T := fun b _ ↦ -T b) (c := fun b ↦ ‖T b‖)
    (fun _ ↦ MeasureTheory.aestronglyMeasurable_const) (fun b _ ↦ (norm_neg _).le)
    (fun b _ ↦ (hT b).neg) (fun b _ C hC ↦ (hTS b C hC).neg_left)
    (fun b b' hb _ C hC ↦ by
      have h1 : ⁅-T b', C⁆ = -⁅T b', C⁆ := by simp only [Ring.lie_def]; noncomm_ring
      rw [h1]
      exact neg_mem (hrel b b' hb C hC)) hω hK hJω hO a t

end Flow

end ManyBody
