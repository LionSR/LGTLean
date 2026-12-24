/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowComparison
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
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
  `ManyBody.commutantDist_flow_le_of_deriv`.
* If `L_a(O) ≤ K ω_a` with `ω_a ≥ 0` and `∑_{b ∈ rel a} ‖T_b‖ ω_b ≤ J ω_a` for every `a`, then
  `L_a(τ_t(O)) ≤ K e^{2J|t|} ω_a` (`ManyBody.commutantDist_flow_le`).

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

/-! ### The evolution -/

section Flow

variable {A τ : Type*} [CStarAlgebra A] [Fintype τ] {S : τ → Set A} {T : τ → A}
  {rel : τ → Finset τ} (hT : ∀ a, IsSelfAdjoint (T a))
  (hTS : ∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (T a) C)
  (hrel : ∀ a, ∀ b ∉ rel a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
    ⁅T b, C⁆ ∈ Subalgebra.centralizer ℂ (S a))

/-- The evolution generated by `N` preserves a closed subspace that is preserved by the commutators
with `N`. -/
theorem flow_mem_of_lie_mem {W : Submodule ℂ A} (hW : IsClosed (W : Set A)) {N : A}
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

include hT hTS hrel

/-- **The influence of one term.** If `2 ∑_{b ∈ rel a} ‖T_b‖ L_b(τ_s(O)) ≤ β'(s)` for `0 ≤ s < t`
and `L_a(O) ≤ β(0)`, then `L_a(τ_t(O)) ≤ β(t)`. -/
theorem commutantDist_flow_le_of_deriv (O : A) (a : τ) {β β' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h0 : commutantDist (S a) O ≤ β 0) (hβ : ∀ s, HasDerivAt β (β' s) s)
    (hb : ∀ s ∈ Set.Ico 0 t, 2 * ∑ b ∈ rel a, ‖T b‖ *
      commutantDist (S b) (flow (∑ b, T b) s O) ≤ β' s) :
    commutantDist (S a) (flow (∑ b, T b) t O) ≤ β t := by
  classical
  set G := ∑ b, T b with hG
  set G' := ∑ b ∈ (rel a)ᶜ, T b with hG'
  have hGs : IsSelfAdjoint G := isSelfAdjoint_sum _ fun b _ ↦ hT b
  have hG's : IsSelfAdjoint G' := isSelfAdjoint_sum _ fun b _ ↦ hT b
  have hsub : G - G' = ∑ b ∈ rel a, T b := by
    rw [hG, hG', ← Finset.sum_add_sum_compl (rel a) T, add_sub_cancel_right]
  have hG'C : ∀ C ∈ Subalgebra.centralizer ℂ (S a), ⁅G', C⁆ ∈ Subalgebra.centralizer ℂ (S a) :=
    fun C hC ↦ by
      have h1 : ⁅G', C⁆ = ∑ b ∈ (rel a)ᶜ, ⁅T b, C⁆ := by
        simp only [hG', Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1]
      exact Subalgebra.sum_mem _ fun b hb ↦ hrel a b (Finset.mem_compl.1 hb) C hC
  have hcl : IsClosed (Subalgebra.centralizer ℂ (S a) : Set A) := by
    rw [Subalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  set f : ℝ → A := fun s ↦ flow G' (-s) (flow G s O) with hf
  have hd : ∀ s, HasDerivAt f (flow G' (-s) (Complex.I • ⁅G - G', flow G s O⁆)) s := fun s ↦ by
    refine (hasDerivAt_flow_comp G' (hasDerivAt_neg s) (hasDerivAt_flow G O s)).congr_deriv ?_
    rw [lie_smul_flow, neg_one_smul, ← flow_neg_apply, ← flow_add]
    congr 1
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub]
    abel
  have hflow : ∀ X, flow G' t (flow G' (-t) X) = X := fun X ↦ by
    have h1 : ∀ s, HasDerivAt (fun s ↦ flow G' s (flow G' (-s) X)) 0 s := fun s ↦ by
      refine (hasDerivAt_flow_comp G' (hasDerivAt_id s) (hasDerivAt_flow_comp G'
        (hasDerivAt_neg s) (hasDerivAt_const s X))).congr_deriv ?_
      have h0 : flow G' (-s) (0 : A) = 0 := by simp [flow]
      rw [h0, add_zero, one_smul, neg_one_smul, flow_neg_apply, lie_smul_flow]
      simp
    have h2 := is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt)
      (fun s ↦ (h1 s).deriv) t 0
    simpa using h2
  rw [← one_mul (commutantDist (S a) _)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC, hCε⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem _⟩).1
    (show commutantDist (S a) O < β 0 + ε by linarith)
  rw [dist_eq_norm] at hCε
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s ↦ f s - C) (B := fun s ↦ β s + ε) (B' := β')
    (fun s _ ↦ ((hd s).sub_const C).continuousAt.continuousWithinAt)
    (fun s _ ↦ ((hd s).sub_const C).hasDerivWithinAt) (by simpa [hf] using hCε.le)
    (fun s ↦ (hβ s).add_const ε) (fun s hs ↦ by
      refine le_trans ?_ (hb s hs)
      rw [norm_flow_eq hG's, norm_smul, Complex.norm_I, one_mul, hsub, Finset.mul_sum]
      have h2 : ⁅∑ b ∈ rel a, T b, flow G s O⁆ = ∑ b ∈ rel a, ⁅T b, flow G s O⁆ := by
        simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h2]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
        (norm_lie_le_commutantDist (hTS b)).trans_eq (by ring)))
    (Set.right_mem_Icc.2 ht)
  rw [one_mul]
  refine (commutantDist_le (flow_mem_of_lie_mem
    (W := Subalgebra.toSubmodule (Subalgebra.centralizer ℂ (S a))) hcl hG'C hC t)).trans
    (le_trans (le_of_eq ?_) h1)
  rw [← norm_flow_eq hG's t (f t - C), flow_sub, hflow]

/-- **Propagation with weights.** Let `ω_a ≥ 0` with `∑_{b ∈ rel a} ‖T_b‖ ω_b ≤ J ω_a` for every
term. If `L_a(O) ≤ K ω_a` for every `a`, then `L_a(τ_t(O)) ≤ K e^{2J|t|} ω_a` for every `a`. The
statement can be iterated over the steps of a product formula. -/
theorem commutantDist_flow_le {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) {J K : ℝ} (hK : 0 ≤ K)
    (hJω : ∀ a, ∑ b ∈ rel a, ‖T b‖ * ω b ≤ J * ω a) {O : A}
    (hO : ∀ a, commutantDist (S a) O ≤ K * ω a) (a : τ) (t : ℝ) :
    commutantDist (S a) (flow (∑ b, T b) t O) ≤ K * Real.exp (2 * J * |t|) * ω a := by
  set M := ‖O‖ with hM
  set g := ∑ b, ‖T b‖ with hg
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun b _ ↦ norm_nonneg _
  -- for either sign of the time
  have key : ∀ T' : τ → A, (∀ a, IsSelfAdjoint (T' a)) →
      (∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (T' a) C) →
      (∀ a, ∀ b ∉ rel a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
        ⁅T' b, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) → (∀ a, ‖T' a‖ = ‖T a‖) →
      ∀ (n : ℕ) (a : τ) (t : ℝ), 0 ≤ t → commutantDist (S a) (flow (∑ b, T' b) t O) ≤
        K * Real.exp (2 * J * t) * ω a + M * ((2 * g * t) ^ n / n.factorial) := by
    intro T' h1 h2 h3 h4 n
    induction n with
    | zero =>
      intro a t ht
      have h5 : 0 ≤ K * Real.exp (2 * J * t) * ω a :=
        mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (hω a)
      have h6 := (commutantDist_le_norm (S a) (flow (∑ b, T' b) t O)).trans_eq
        (norm_flow_eq (isSelfAdjoint_sum _ fun b _ ↦ h1 b) t O)
      simpa using h6.trans (le_add_of_nonneg_left h5)
    | succ n ih =>
      intro a t ht
      refine commutantDist_flow_le_of_deriv h1 h2 h3 O a
        (β := fun t ↦ K * Real.exp (2 * J * t) * ω a +
          M * ((2 * g * t) ^ (n + 1) / (n + 1).factorial))
        (β' := fun t ↦ K * (Real.exp (2 * J * t) * (2 * J)) * ω a +
          M * (2 * g * ((2 * g * t) ^ n / n.factorial))) ht
        (by simpa using hO a) (fun s ↦ ?_) fun s hs ↦ ?_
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
        have h5 : ∑ b ∈ rel a, ‖T b‖ ≤ g :=
          Finset.sum_le_univ_sum_of_nonneg fun b ↦ norm_nonneg _
        calc _ ≤ 2 * ∑ b ∈ rel a, ‖T b‖ * (K * Real.exp (2 * J * s) * ω b + R) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) zero_le_two
              rw [h4]
              exact mul_le_mul_of_nonneg_left (ih b s hs.1) (norm_nonneg _)
          _ = 2 * (K * Real.exp (2 * J * s) * ∑ b ∈ rel a, ‖T b‖ * ω b +
                (∑ b ∈ rel a, ‖T b‖) * R) := by
              rw [Finset.mul_sum (rel a) _ (K * _), Finset.sum_mul, ← Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ ≤ 2 * (K * Real.exp (2 * J * s) * (J * ω a) + g * R) := by gcongr; exact hJω a
          _ = _ := by rw [hR]; ring
  -- the remainder tends to zero
  have key2 : ∀ T' : τ → A, (∀ a, IsSelfAdjoint (T' a)) →
      (∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (T' a) C) →
      (∀ a, ∀ b ∉ rel a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
        ⁅T' b, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) → (∀ a, ‖T' a‖ = ‖T a‖) →
      ∀ t : ℝ, 0 ≤ t → commutantDist (S a) (flow (∑ b, T' b) t O) ≤
        K * Real.exp (2 * J * t) * ω a := fun T' h1 h2 h3 h4 t ht ↦ by
    have h5 := ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * g * t)).const_mul M).const_add
      (K * Real.exp (2 * J * t) * ω a)
    rw [mul_zero, add_zero] at h5
    exact ge_of_tendsto' h5 fun n ↦ key T' h1 h2 h3 h4 n a t ht
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact key2 T hT hTS hrel (fun _ ↦ rfl) t ht
  · rw [abs_of_nonpos ht]
    have h1 := key2 (fun b ↦ -T b) (fun b ↦ (hT b).neg) (fun b C hC ↦ (hTS b C hC).neg_left)
      (fun b b' hb C hC ↦ by
        have h1 : ⁅-T b', C⁆ = -⁅T b', C⁆ := by simp only [Ring.lie_def]; noncomm_ring
        rw [h1]
        exact neg_mem (hrel b b' hb C hC)) (fun b ↦ norm_neg _) (-t) (neg_nonneg.2 ht)
    rwa [Finset.sum_neg_distrib, flow_neg_generator, neg_neg] at h1

end Flow

end ManyBody
