/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.LocalMeasurement
import LGTLean.Net.GroundStateClustering
import LGTLean.Net.MatrixNet
import QICLean.ManyBody.Dynamics.TruncatedEvolution

/-!
# Local dynamics for measurements in a band

For a sum of local interactions, restrict to those terms contained in a
specified region. The discrepancy on a smaller region is controlled by a
Lieb–Robinson bound. This gives a test for local indistinguishability
directly from the geometry of the terms.

The argument combines the propagation estimate of the lattice library
with the Gaussian filter in Hastings, arXiv:cond-mat/0508554,
Appendix B, (B1)–(B2). The bound on distinguishability is a consequence
of the readout inequality in this library.
-/

open Matrix ManyBody Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
  {h : ι → Matrix (Config σ) (Config σ) ℂ} {S : ι → Finset V}
  {X Y : Finset V} {d : V → ℕ} {r : ℕ} {b : ℝ}

namespace ManyBody

/-- Evolution inside a buffer. The distance function need only increase by at
most one across a term. The factor involving the sum of norms is convenient
on tori of polynomial volume. The estimate is simultaneous for all
observables on the inner region. -/
theorem exists_truncation_on_buffer
    (hs : ∀ i, h i ∈ supportedOperators σ (S i)) (hh : ∀ i, (h i).IsHermitian)
    (hb : 0 < b) (hnear : ∀ j, ∑ i ∈ near S j, ‖h i‖ ≤ b)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, d x ≤ d y + 1)
    (hX : ∀ x ∈ X, d x = 0) (hr : 1 ≤ r) (hY : ∀ x, d x ≤ r → x ∈ Y) :
    ∃ K : Matrix (Config σ) (Config σ) ℂ, K.IsHermitian ∧ K ∈ supportedOperators σ Y ∧
      ∀ A ∈ supportedOperators σ X, ∀ T : ℝ, ∀ t : ℝ, |t| ≤ T →
        ‖heisenbergEvolution (∑ i, h i) t A - heisenbergEvolution K t A‖ ≤
          2 * (∑ i, ‖h i‖) * ‖A‖ * Fintype.card V *
            Real.exp (2 * Real.exp 1 * b * T - r) * T := by
  let K := ∑ i : ι with S i ⊆ Y, h i
  let F := ∑ i : ι with ¬ S i ⊆ Y, h i
  let Z := univ.filter (fun x ↦ r ≤ d x)
  have hK : K.IsHermitian := isSelfAdjoint_sum _ fun i _ ↦ (hh i).isSelfAdjoint
  have hKY : K ∈ supportedOperators σ Y := by
    exact sum_mem fun i hi ↦ supportedOperators_mono (mem_filter.mp hi).2 (hs i)
  have hF : F ∈ supportedOperators σ Z := by
    refine sum_mem fun i hi ↦ supportedOperators_mono ?_ (hs i)
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! hlt
    apply (mem_filter.mp hi).2
    intro y hy
    exact hY y ((hd i y hy x hx).trans hlt)
  have hFK : (∑ i, h i) - K = F := by
    exact sub_eq_of_eq_add' (sum_filter_add_sum_filter_not univ (fun i ↦ S i ⊆ Y) h).symm
  have hFn : ‖F‖ ≤ ∑ i, ‖h i‖ :=
    (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun i _ _ ↦ norm_nonneg _)
  refine ⟨K, hK, hKY, ?_⟩
  intro A hA T t ht
  let c := 2 * (∑ i, ‖h i‖) * ‖A‖ * Fintype.card V *
    Real.exp (2 * Real.exp 1 * b * T - r)
  have hc : 0 ≤ c := by unfold c; positivity
  refine le_trans (b := c * |t|) ?_ (mul_le_mul_of_nonneg_left ht hc)
  apply norm_heisenbergEvolution_sub_le_of_commutator_bound hK
  intro s hst
  have hst' : |s| ≤ T := by
    have := Set.abs_sub_left_of_mem_uIcc hst
    simp only [sub_zero] at this
    exact this.trans ht
  rw [hFK, norm_sub_rev]
  have hprop := norm_heisenberg_commutator_le_onsite (𝔄 := matrixNet σ)
    (D := fun _ ↦ 0) (fun _ ↦ zero_mem _) (fun _ ↦ isHermitian_zero)
    hs hh hb hnear hd hX hr (Z := Z) (fun z hz ↦ (mem_filter.mp hz).2) hA hF s
  simp only [sum_const_zero, zero_add] at hprop
  refine hprop.trans ?_
  unfold c
  conv_rhs => rw [sub_eq_neg_add, Real.exp_add, ← mul_assoc]
  have ht' : Real.exp (2 * Real.exp 1 * b * |s|) - 1 ≤ Real.exp (2 * Real.exp 1 * b * T) :=
    (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst' (by positivity)))
  have ht0 : 0 ≤ Real.exp (2 * Real.exp 1 * b * |s|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hz : (Z.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ Z
  gcongr

end ManyBody

namespace LGT.IsGappedVacua

/-- A weak estimate on all measurements in `Y` improves on `X` as a
function of the buffer width `r` and the spectral separation `Δ`. The
bound is independent of the dimension of the low subspace and of the
dimensions of the local Hilbert spaces. -/
theorem distinguishability_le_of_buffer
    {J : Type*} [Nonempty J] {v : J → EuclideanSpace ℂ (Config σ)}
    {E δ Δ T η : ℝ} (hg : IsGappedVacua (∑ i, h i) v E δ Δ)
    (hδ : 0 ≤ δ) (hsep : δ < Δ)
    (hs : ∀ i, h i ∈ supportedOperators σ (S i)) (hh : ∀ i, (h i).IsHermitian)
    (hb : 0 < b) (hnear : ∀ j, ∑ i ∈ near S j, ‖h i‖ ≤ b)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, d x ≤ d y + 1)
    (hX : ∀ x ∈ X, d x = 0) (hr : 1 ≤ r) (hY : ∀ x, d x ≤ r → x ∈ Y)
    (hT : 0 < T) (hη : η < 1)
    (hvis : HasDistinguishabilityLE (Submodule.span ℂ (Set.range v))
      (supportedOperators σ Y) η) :
    HasDistinguishabilityLE (Submodule.span ℂ (Set.range v)) (supportedOperators σ X)
      ((2 * (∑ i, ‖h i‖) * Fintype.card V * Real.exp (2 * Real.exp 1 * b * T - r) * T
        + 2 * T * δ + 3 * Real.exp (-(T * Δ) / 2)) / Real.sqrt (1 - η)) := by
  obtain ⟨K, hK, hKY, hprop⟩ :=
    exists_truncation_on_buffer hs hh hb hnear hd hX hr hY
  have hXY : X ⊆ Y := fun x hx ↦ hY x ((hX _ hx).le.trans (Nat.zero_le _))
  refine hg.distinguishability_le hδ hsep hXY hK hKY hT (by positivity) hη ?_ hvis
  intro A hA _ hAn t ht
  apply (hprop A hA T t ht).trans
  gcongr ?_ * _ * _ * _
  exact mul_le_of_le_one_right (by positivity) hAn

end LGT.IsGappedVacua
