/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalPolymerSum
import LGTLean.Reduction.ProductVacuum.GasCorrelation
import LGTLean.Reduction.ProductVacuum.PolymerGas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Decay of correlations at high temperature with local projections

For the finite systems of `LGTLean.Net.ThermalPolymers`, with Hamiltonian `H` and the product `P` of
the operators of the cells, put `E(O) = Tr (P e^{-βH} O)`. If the bounds of the polymers are small,

`∑_{γ ∋ w} v γ e^{4 n_γ} ≤ 1/32` for every cell `w`, with `n_γ` the number of cells of `γ`,

then `E(1) ≠ 0` and for operators `A`, `B` of disjoint regions

`|E(A B) E(1) - E(A) E(B)| ≤ C ‖A‖ ‖B‖ e^{-ℓ} |E(1)|²`,

where `ℓ` is the distance of the cells of the two regions and `C` depends on the regions of `A` and
`B` only.

* `ManyBody.IsGaussSystem.norm_covariance_le`.

The module contains no gauge theory and belongs in QICLean; it is stated here while its interface
is unsettled.
-/

open Finset Matrix NormedSpace ClusterExpansion LGT.ProductVacuum
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### Functions without gaps -/

section Gapless

variable {W Γ : Type*} [DecidableEq W] [DecidableEq Γ] {d : W → ℕ}

/-- The values of the function `d` on the set `J` form an interval. -/
def IsGapless (d : W → ℕ) (J : Finset W) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, ∀ n, d x ≤ n → n ≤ d y → ∃ w ∈ J, d w = n

theorem IsGapless.le_add_card {J : Finset W} (h : IsGapless d J) {x y : W} (hx : x ∈ J)
    (hy : y ∈ J) : d x ≤ d y + #J := by
  by_contra! hlt
  have h1 : Icc (d y) (d x) ⊆ J.image d := fun n hn ↦ by
    obtain ⟨w, hw, h2⟩ := h y hy x hx n (mem_Icc.1 hn).1 (mem_Icc.1 hn).2
    exact mem_image.2 ⟨w, hw, h2⟩
  have h2 := (card_le_card h1).trans card_image_le
  rw [Nat.card_Icc] at h2
  omega

/-- A connected union of sets without gaps has no gap. -/
theorem IsConnectedFamily.isGapless {J : Γ → Finset W} {C : Finset Γ}
    (hC : IsConnectedFamily J C) (h : ∀ γ ∈ C, IsGapless d (J γ)) :
    IsGapless d (C.biUnion J) := fun x hx y hy n hxn hny ↦ by
  by_contra! hno
  set U := C.filter fun γ ↦ ∃ w ∈ J γ, d w < n with hU
  obtain ⟨γ, hγ, hxγ⟩ := mem_biUnion.1 hx
  obtain ⟨δ, hδ, hyδ⟩ := mem_biUnion.1 hy
  have hlow : ∀ γ ∈ U, ∀ w ∈ J γ, d w < n := fun γ hγ w hw ↦ by
    obtain ⟨hγC, w', hw', h1⟩ := mem_filter.1 hγ
    by_contra! h2
    obtain ⟨v, hv, h3⟩ := h γ hγC w' hw' w hw n h1.le h2
    exact hno v (mem_biUnion.2 ⟨γ, hγC, hv⟩) h3
  have h1 : γ ∈ U := mem_filter.2 ⟨hγ, x, hxγ, lt_of_le_of_ne hxn (hno x hx)⟩
  have h2 : δ ∉ U := fun h3 ↦ absurd (hlow δ h3 y hyδ) (not_lt.2 hny)
  obtain ⟨α, hα, h3⟩ := hC.2 U (filter_subset _ _) ⟨γ, h1⟩ fun h4 ↦ h2 (h4 ▸ hδ)
  obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 h3
  obtain ⟨η, hη, hwη⟩ := mem_biUnion.1 hw'
  exact (mem_sdiff.1 hη).2 (mem_filter.2 ⟨(mem_sdiff.1 hη).1, w, hwη, hlow α hα w hw⟩)

end Gapless

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {X : V → Type*}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {K : Type*} [DecidableEq K]

/-- A sum over the sets of polymers as a sum over sets of terms, links and sources. -/
theorem sum_finset_polymers [Fintype K] {M : Type*} [AddCommMonoid M]
    (f : Finset (K ⊕ (V ⊕ Fin 2)) → M) :
    ∑ C, f C = ∑ I : Finset (Fin 2), ∑ S : Finset K, ∑ D : Finset V,
      f (S.disjSum (D.disjSum I)) := by
  have h1 : ∑ C, f C = ∑ p : Finset K × Finset (V ⊕ Fin 2), f (p.1.disjSum p.2) :=
    (Equiv.sum_comp (sumEquiv (α := K) (β := V ⊕ Fin 2)).symm.toEquiv f).symm
  have h2 : ∀ S : Finset K, ∑ D : Finset (V ⊕ Fin 2), f (S.disjSum D) =
      ∑ p : Finset V × Finset (Fin 2), f (S.disjSum (p.1.disjSum p.2)) := fun S ↦
    (Equiv.sum_comp (sumEquiv (α := V) (β := Fin 2)).symm.toEquiv fun D ↦ f (S.disjSum D)).symm
  rw [h1, Fintype.sum_prod_type]
  refine (sum_congr rfl fun S _ ↦ ?_).trans sum_comm
  rw [h2, Fintype.sum_prod_type]
  exact sum_comm

namespace IsGaussSystem

variable {𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)} {r : ∀ s, X s} {u : ∀ s, X s → ℝ}
  {h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ} {T : K → Finset V} {β : ℝ} {ends : V → Finset W}
  {Lk : Finset V} {gp : W → Finset V → Matrix (∀ s, X s) (∀ s, X s) ℂ} {z : W → ℂ} {m₀ ε : ℝ}
  (hG : IsGaussSystem 𝔅 r u h T β ends Lk gp z m₀ ε)
  {A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ} {R : Fin 2 → Finset V}
  (hA : ∀ i, A i ∈ 𝔅.region (R i)) (hR : Disjoint (R 0) (R 1)) (hR0 : ∀ i, (R i).Nonempty)

/-- **The trace with the projections and the Gibbs operator.** -/
def gaussTrace [Fintype K] (hG : IsGaussSystem 𝔅 r u h T β ends Lk gp z m₀ ε)
    (O : Matrix (∀ s, X s) (∀ s, X s) ℂ) : ℂ :=
  (cellProduct gp hG.gauss_commute univ univ *
    (exp (-(β • (siteEnergyMatrix u univ + ∑ k, h k))) * O)).trace

include hG

theorem nonempty_polymerCells (hR0 : ∀ i, (R i).Nonempty) (γ : K ⊕ (V ⊕ Fin 2)) :
    (polymerCells ends T R γ).Nonempty := by
  have h1 : ∀ S : Finset V, S.Nonempty → (S.biUnion ends).Nonempty := fun S ⟨s, hs⟩ ↦ by
    obtain ⟨w, hw⟩ := hG.nonempty_ends s
    exact ⟨w, mem_biUnion.2 ⟨s, hs, hw⟩⟩
  rcases γ with k | e | i
  exacts [h1 _ (hG.nonempty_term k), hG.nonempty_ends e, h1 _ (hR0 i)]

theorem activity_empty : hG.activity A R ∅ = 1 := by
  have h1 : IsAdmissibleSet Lk T R (∅ : Finset (K ⊕ (V ⊕ Fin 2))) :=
    ⟨empty_subset _, disjoint_empty_left _⟩
  rw [activity, ite_eq_left h1, biUnion_empty, prod_empty, div_one, hG.cellWeight_empty_empty]

include hA hR hR0 in
/-- **The activities are multiplicative.** -/
theorem activity_union {C C' : Finset (K ⊕ (V ⊕ Fin 2))}
    (hC : Disjoint (C.biUnion (polymerCells ends T R)) (C'.biUnion (polymerCells ends T R))) :
    hG.activity A R (C ∪ C') = hG.activity A R C * hG.activity A R C' := by
  have hact : Disjoint (activeSites T R C) (activeSites T R C') := disjoint_left.2 fun s hs hs' ↦ by
    obtain ⟨w, hw⟩ := hG.nonempty_ends s
    exact disjoint_left.1 hC (ends_subset_of_mem_activeSites hs hw)
      (ends_subset_of_mem_activeSites hs' hw)
  have hadm : IsAdmissibleSet Lk T R (C ∪ C') ↔
      IsAdmissibleSet Lk T R C ∧ IsAdmissibleSet Lk T R C' := by
    have h1 : Disjoint C.toRight.toLeft (heavySites T R C') :=
      hact.mono subset_union_right subset_union_left
    have h2 : Disjoint C'.toRight.toLeft (heavySites T R C) :=
      hact.symm.mono subset_union_right subset_union_left
    rw [IsAdmissibleSet, heavySites_union, toRight_union, toLeft_union, union_subset_iff,
      disjoint_union_left, disjoint_union_right, disjoint_union_right, IsAdmissibleSet,
      IsAdmissibleSet]
    tauto
  rw [activity, activity, activity]
  by_cases h1 : IsAdmissibleSet Lk T R C
  swap
  · rw [ite_eq_right fun h2 ↦ h1 (hadm.1 h2).1, ite_eq_right h1, zero_mul]
  by_cases h2 : IsAdmissibleSet Lk T R C'
  swap
  · rw [ite_eq_right fun h3 ↦ h2 (hadm.1 h3).2, ite_eq_right h2, mul_zero]
  rw [ite_eq_left (hadm.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, union_biUnion,
    hG.cellWeight_union hA hR hR0 hC subset_rfl subset_rfl, prod_union hC, mul_div_mul_comm]

include hA hR hR0 in
theorem prod_mul_activity (C : Finset (K ⊕ (V ⊕ Fin 2))) :
    (∏ w, z w) * hG.activity A R C = if IsAdmissibleSet Lk T R C then
      cellWeight r u h T β ends Lk gp hG.gauss_commute A R univ C else 0 := by
  rw [activity]
  split_ifs with h1
  · have h2 : ∏ w ∈ C.biUnion (polymerCells ends T R), z w ≠ 0 :=
      prod_ne_zero_iff.2 fun w _ ↦ hG.z_ne_zero w
    rw [hG.cellWeight_univ hA hR hR0, ← prod_mul_prod_compl (C.biUnion (polymerCells ends T R))]
    field_simp
  · rw [mul_zero]

variable [Fintype K]

include hA hR hR0 in
/-- The sum over the sets of polymers with sources in `I`. -/
theorem sum_activity (I : Finset (Fin 2)) :
    (∏ w, z w) * ∑ C : Finset (K ⊕ (V ⊕ Fin 2)),
      (if C.toRight.toRight ⊆ I then hG.activity A R C else 0) =
        ∑ I' ∈ I.powerset, hG.gaussTrace (sourceOp A I') := by
  rw [mul_sum, sum_finset_polymers]
  have h1 : ∀ I' : Finset (Fin 2), (∑ S : Finset K, ∑ D : Finset V, (∏ w, z w) *
      if (S.disjSum (D.disjSum I')).toRight.toRight ⊆ I then
        hG.activity A R (S.disjSum (D.disjSum I')) else 0) =
      if I' ∈ I.powerset then hG.gaussTrace (sourceOp A I') else 0 := fun I' ↦ by
    split_ifs with h2
    · rw [gaussTrace, ← hG.sum_cellWeight hA]
      refine sum_congr rfl fun S _ ↦ sum_congr rfl fun D _ ↦ ?_
      rw [toRight_disjSum, toRight_disjSum, ite_eq_left (mem_powerset.1 h2),
        hG.prod_mul_activity hA hR hR0]
    · refine sum_eq_zero fun S _ ↦ sum_eq_zero fun D _ ↦ ?_
      rw [toRight_disjSum, toRight_disjSum, ite_eq_right fun h3 ↦ h2 (mem_powerset.2 h3), mul_zero]
  rw [sum_congr rfl fun I' _ ↦ h1 I', sum_ite_mem, univ_inter]

/-! ### The gas -/

/-- The activities of the sets of polymers with sources in `I`. -/
def sourceActivity (A : Fin 2 → Matrix (∀ s, X s) (∀ s, X s) ℂ) (R : Fin 2 → Finset V)
    (I : Finset (Fin 2)) (C : Finset (K ⊕ (V ⊕ Fin 2))) : ℂ :=
  if C.toRight.toRight ⊆ I then hG.activity A R C else 0

include hA hR hR0 in
/-- The traces are partition functions of a gas of disjoint sets of cells. -/
theorem prod_mul_gasPartition (I : Finset (Fin 2)) :
    (∏ w, z w) * gasPartition (polymerWeight (polymerCells ends T R) univ
      (hG.sourceActivity A R I)) univ = ∑ I' ∈ I.powerset, hG.gaussTrace (sourceOp A I') := by
  rw [← hG.sum_activity hA hR hR0 I, ← polymerSum_eq_gasPartition
    (fun γ _ ↦ hG.nonempty_polymerCells hR0 γ), polymerSum]
  · congr 1
    refine sum_congr ?_ fun C _ ↦ rfl
    ext C
    simp
  · exact (ite_eq_left (empty_subset I)).trans hG.activity_empty
  · intro C _ C' _ hC
    have h1 : (C ∪ C').toRight.toRight ⊆ I ↔ C.toRight.toRight ⊆ I ∧ C'.toRight.toRight ⊆ I := by
      rw [toRight_union, toRight_union, union_subset_iff]
    rw [sourceActivity, sourceActivity, sourceActivity, hG.activity_union hA hR hR0 hC]
    by_cases h2 : C.toRight.toRight ⊆ I
    · by_cases h3 : C'.toRight.toRight ⊆ I
      · rw [ite_eq_left (h1.2 ⟨h2, h3⟩), ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right fun h4 ↦ h3 (h1.1 h4).2, ite_eq_right h3, mul_zero]
    · rw [ite_eq_right fun h4 ↦ h2 (h1.1 h4).1, ite_eq_right h2, zero_mul]

omit hG [Fintype V] [Fintype K] in
/-- The sums over connected sets, with the factors of the gas estimate. -/
theorem _root_.ManyBody.sum_polymerWeight_mul_le {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    {J : Γ → Finset W} {v : Γ → ℝ} (hv : ∀ γ, 0 ≤ v γ)
    (hsmall : ∀ w, ∑ γ with w ∈ J γ, v γ * Real.exp (4 * #(J γ)) ≤ 1 / 16) (e : W) :
    ∑ I ∈ (univ : Finset W).powerset.filter (e ∈ ·),
      polymerWeight J univ (fun C ↦ ∏ γ ∈ C, v γ) I * #I * Real.exp ((1 + 1) * #I) ≤
        Real.exp (-(2 * 1)) / 2 := by
  classical
  set v' : Γ → ℝ := fun γ ↦ v γ * Real.exp (3 * #(J γ)) with hv'
  have hv0 : ∀ γ, 0 ≤ v' γ := fun γ ↦ mul_nonneg (hv γ) (Real.exp_pos _).le
  have h1 := sum_connected_prod_le (s := univ) (J := J) (v := v') (β := 1 / 16)
    (fun γ _ ↦ hv0 γ) (fun w ↦ (sum_le_sum fun γ _ ↦ ?_).trans (hsmall w)) e
  swap
  · rw [hv']
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hv γ)
    have : (0 : ℝ) ≤ #(J γ) := Nat.cast_nonneg _
    linarith
  set t := (univ : Finset Γ).powerset.filter fun C ↦ IsConnectedFamily J C ∧ e ∈ C.biUnion J
  have h2 : ∀ C : Finset Γ, (∏ γ ∈ C, v γ) * #(C.biUnion J) * Real.exp ((1 + 1) * #(C.biUnion J)) ≤
      ∏ γ ∈ C, v' γ := fun C ↦ by
    have h3 : (#(C.biUnion J) : ℝ) ≤ Real.exp #(C.biUnion J) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h4 : (#(C.biUnion J) : ℝ) ≤ ∑ γ ∈ C, (#(J γ) : ℝ) := by exact_mod_cast card_biUnion_le
    have h5 : 0 ≤ ∏ γ ∈ C, v γ := prod_nonneg fun γ _ ↦ hv γ
    calc _ ≤ (∏ γ ∈ C, v γ) * Real.exp #(C.biUnion J) * Real.exp ((1 + 1) * #(C.biUnion J)) := by
          gcongr
      _ = (∏ γ ∈ C, v γ) * Real.exp (3 * #(C.biUnion J)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ (∏ γ ∈ C, v γ) * Real.exp (3 * ∑ γ ∈ C, (#(J γ) : ℝ)) := by gcongr
      _ = _ := by rw [hv', prod_mul_distrib, ← Real.exp_sum, mul_sum]
  calc _ = ∑ I ∈ (univ : Finset W).powerset.filter (e ∈ ·),
      ∑ C ∈ t.filter (fun C ↦ C.biUnion J = I),
        (∏ γ ∈ C, v γ) * #(C.biUnion J) * Real.exp ((1 + 1) * #(C.biUnion J)) := by
        refine sum_congr rfl fun I hI ↦ ?_
        rw [polymerWeight, sum_mul, sum_mul]
        refine sum_congr ?_ fun C hC ↦ ?_
        · ext C
          simp only [t, mem_filter]
          constructor
          · rintro ⟨h3, h4, rfl⟩
            exact ⟨⟨h3, h4, (mem_filter.1 hI).2⟩, rfl⟩
          · rintro ⟨⟨h3, h4, -⟩, h5⟩
            exact ⟨h3, h4, h5⟩
        · rw [(mem_filter.1 hC).2]
    _ ≤ ∑ C ∈ t, (∏ γ ∈ C, v γ) * #(C.biUnion J) * Real.exp ((1 + 1) * #(C.biUnion J)) := by
        refine sum_fiberwise_le_sum_of_sum_fiber_nonneg fun I _ ↦ sum_nonneg fun C _ ↦ ?_
        have : 0 ≤ ∏ γ ∈ C, v γ := prod_nonneg fun γ _ ↦ hv γ
        positivity
    _ ≤ ∑ C ∈ t, ∏ γ ∈ C, v' γ := sum_le_sum fun C _ ↦ h2 C
    _ ≤ Real.exp (1 / 16) - 1 := h1
    _ ≤ _ := by
        have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
        have h4 : (7.5 : ℝ)⁻¹ ≤ Real.exp (-(2 * 1)) := by
          rw [Real.exp_neg]
          refine inv_anti₀ (Real.exp_pos _) ?_
          have h5 := Real.exp_one_lt_d9
          rw [two_mul, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        norm_num at h3 h4 ⊢
        linarith

/-- A source changes only the activities of the sets that contain its cells. -/
theorem subset_of_polymerWeight_ne {I : Finset (Fin 2)} {i : Fin 2} {J : Finset W}
    (hne : polymerWeight (polymerCells ends T R) univ (hG.sourceActivity A R (insert i I)) J ≠
      polymerWeight (polymerCells ends T R) univ (hG.sourceActivity A R I) J) :
    (R i).biUnion ends ⊆ J := by
  classical
  by_contra hJ
  refine hne ?_
  rw [polymerWeight, polymerWeight]
  refine sum_congr rfl fun C hC ↦ ?_
  have h1 : i ∉ C.toRight.toRight := fun h2 ↦ hJ (by
    rw [← (mem_filter.1 hC).2.2]
    exact subset_biUnion_of_mem (polymerCells ends T R) (mem_toRight.1 (mem_toRight.1 h2)))
  rw [sourceActivity, sourceActivity]
  simp only [subset_insert_iff_of_notMem h1]

include hA hR hR0 in
/-- **Decay of the correlations** of sources with small bounds. -/
theorem norm_covariance_le_of_small (hε : 0 ≤ ε) {α : Fin 2 → ℝ} (hα : ∀ i, ‖A i‖ ≤ α i)
    (hsmall : ∀ w, ∑ γ with w ∈ polymerCells ends T R γ, polymerBound h T β ends m₀ ε R α γ *
      Real.exp (4 * #(polymerCells ends T R γ)) ≤ 1 / 16)
    {d : W → ℕ} {ℓ : ℕ} (hd : ∀ γ, IsGapless d (polymerCells ends T R γ))
    (hd0 : ∀ w ∈ (R 1).biUnion ends, d w = 0) (hd1 : ∀ w ∈ (R 0).biUnion ends, ℓ ≤ d w) :
    hG.gaussTrace 1 ≠ 0 ∧
    ‖hG.gaussTrace (A 0 * A 1) * hG.gaussTrace 1 - hG.gaussTrace (A 0) * hG.gaussTrace (A 1)‖ ≤
      4 * #((R 0).biUnion ends) * 8 ^ #((R 0).biUnion ends) *
        Real.exp (3 * #((R 0).biUnion ends)) * Real.exp (-ℓ) *
          (2 ^ #((R 1).biUnion ends) * Real.exp #((R 1).biUnion ends)) *
            ‖hG.gaussTrace 1‖ ^ 2 := by
  classical
  set J := polymerCells ends T R with hJ
  set v := polymerBound h T β ends m₀ ε R α with hv
  set w : Finset (Fin 2) → Finset W → ℂ := fun I ↦
    polymerWeight J univ (hG.sourceActivity A R I) with hw
  set Z : Finset (Fin 2) → ℂ := fun I ↦ gasPartition (w I) univ with hZ
  set p := ∏ w, z w with hp
  have hp0 : p ≠ 0 := prod_ne_zero_iff.2 fun w _ ↦ hG.z_ne_zero w
  have hv0 : ∀ γ, 0 ≤ v γ := fun γ ↦ by
    refine mul_nonneg ?_ (pow_nonneg (zero_le_one.trans hG.one_le) _)
    rcases γ with k | e | i
    · exact mul_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hG.beta_nonneg
        (norm_nonneg _)))) (by positivity)
    · exact hε
    · exact mul_nonneg ((norm_nonneg _).trans (hα i)) (by positivity)
  set U : Finset W → ℝ := polymerWeight J univ fun C ↦ ∏ γ ∈ C, v γ with hU
  have hU0 : IsSmallActivity U 1 univ := isSmallActivity_polymerWeight (fun γ _ ↦ hv0 γ)
    zero_le_one (fun e ↦ (sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      have : (0 : ℝ) ≤ #(J γ) := Nat.cast_nonneg _
      linarith)) (hv0 γ)).trans ((hsmall e).trans (by norm_num))) univ
  have hwU : ∀ I J', ‖w I J'‖ ≤ U J' := fun I J' ↦ by
    refine norm_polymerWeight_le (fun C _ ↦ ?_) J'
    rw [sourceActivity]
    split_ifs
    · exact hG.norm_activity_le hA hε hα C
    · rw [norm_zero]
      exact prod_nonneg fun γ _ ↦ hv0 γ
  have hZt : ∀ I, p * Z I = ∑ I' ∈ I.powerset, hG.gaussTrace (sourceOp A I') := fun I ↦
    hG.prod_mul_gasPartition hA hR hR0 I
  have e0 : p * Z ∅ = hG.gaussTrace 1 := by
    rw [hZt, powerset_empty, sum_singleton]
    simp [sourceOp]
  have e1 : p * Z (insert 0 ∅) = hG.gaussTrace 1 + hG.gaussTrace (A 0) := by
    rw [hZt, show (insert 0 ∅ : Finset (Fin 2)).powerset = {∅, {0}} from by decide,
      sum_pair (by decide)]
    simp [sourceOp]
  have e2 : p * Z (insert 1 ∅) = hG.gaussTrace 1 + hG.gaussTrace (A 1) := by
    rw [hZt, show (insert 1 ∅ : Finset (Fin 2)).powerset = {∅, {1}} from by decide,
      sum_pair (by decide)]
    simp [sourceOp]
  have e3 : p * Z (insert 0 (insert 1 ∅)) = hG.gaussTrace 1 + hG.gaussTrace (A 0) +
      hG.gaussTrace (A 1) + hG.gaussTrace (A 0 * A 1) := by
    rw [hZt, show (insert 0 (insert 1 ∅) : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} from
      by decide, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    simp [sourceOp]
    ring
  have hcov : hG.gaussTrace (A 0 * A 1) * hG.gaussTrace 1 -
      hG.gaussTrace (A 0) * hG.gaussTrace (A 1) =
        p ^ 2 * (Z (insert 0 (insert 1 ∅)) * Z ∅ - Z (insert 0 ∅) * Z (insert 1 ∅)) := by
    linear_combination (-(p * Z ∅)) * e3 - (hG.gaussTrace 1 + hG.gaussTrace (A 0) +
      hG.gaussTrace (A 1) + hG.gaussTrace (A 0 * A 1)) * e0 + (p * Z (insert 1 ∅)) * e1 +
        (hG.gaussTrace 1 + hG.gaussTrace (A 0)) * e2
  have hdis : ∀ {I : Finset (Fin 2)} {i : Fin 2} {J' : Finset W},
      Disjoint J' ((R i).biUnion ends) → w (insert i I) J' = w I J' := fun {I i J'} hd ↦ by
    by_contra h1
    obtain ⟨x, hx⟩ := hG.nonempty_polymerCells hR0 (Sum.inr (Sum.inr i))
    exact disjoint_left.1 hd (hG.subset_of_polymerWeight_ne h1 hx) hx
  have hone : ∀ {I : Finset (Fin 2)} {J' : Finset W}, w (insert 1 I) J' ≠ w I J' →
      ∃ x ∈ J', (d x : ℝ) ≤ 0 := fun {I J'} h1 ↦ by
    obtain ⟨x, hx⟩ := hG.nonempty_polymerCells hR0 (Sum.inr (Sum.inr 1))
    exact ⟨x, hG.subset_of_polymerWeight_ne h1 hx, by rw [hd0 x hx, Nat.cast_zero]⟩
  have hswap : (insert 0 (insert 1 ∅) : Finset (Fin 2)) = insert 1 (insert 0 ∅) := by decide
  have main := hU0.norm_mul_sub_mul_le (d := fun x ↦ (d x : ℝ)) zero_le_one zero_le_one
    (fun e _ ↦ sum_polymerWeight_mul_le hv0 hsmall e)
    (fun J' _ hJ' x hx y hy ↦ by
      obtain ⟨C, hC, -⟩ := exists_ne_zero_of_sum_ne_zero hJ'
      obtain ⟨-, h1, rfl⟩ := mem_filter.1 hC
      exact_mod_cast (h1.isGapless fun γ _ ↦ hd γ).le_add_card hx hy)
    (hwU ∅) (hwU (insert 0 ∅)) (hwU (insert 1 ∅)) (hwU (insert 0 (insert 1 ∅)))
    (A := (R 0).biUnion ends) (subset_univ _) (fun J' h1 ↦ hdis h1) (fun J' h1 ↦ hdis h1)
    (fun J' _ h1 ↦ hone h1) (fun J' _ h1 ↦ hone (I := insert 0 ∅) (by rwa [← hswap]))
    (l := ℓ) fun x hx ↦ by exact_mod_cast hd1 x hx
  have hZ0 : Z ∅ ≠ 0 := hU0.gasPartition_ne_zero (hwU ∅)
  refine ⟨e0 ▸ mul_ne_zero hp0 hZ0, ?_⟩
  have h01 : ‖Z (insert 1 ∅)‖ ≤ 2 ^ #((R 1).biUnion ends) * Real.exp #((R 1).biUnion ends) *
      ‖Z ∅‖ := by
    have h1 := hU0.norm_gasPartition_le_two_pow_mul_sdiff (hwU (insert 1 ∅))
      (subset_univ ((R 1).biUnion ends))
    have h2 := hU0.norm_gasPartition_sdiff_le (hwU ∅) (subset_univ ((R 1).biUnion ends))
    rw [one_mul] at h2
    rw [gasPartition_congr (w' := w ∅) fun J' hJ' ↦ hdis (subset_sdiff.1 hJ').2] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [hcov, norm_mul, norm_pow, ← e0, norm_mul, mul_pow]
  rw [one_mul, mul_one] at main
  calc ‖p‖ ^ 2 * ‖Z (insert 0 (insert 1 ∅)) * Z ∅ - Z (insert 0 ∅) * Z (insert 1 ∅)‖
      ≤ ‖p‖ ^ 2 * (4 * #((R 0).biUnion ends) * 8 ^ #((R 0).biUnion ends) *
        Real.exp (3 * #((R 0).biUnion ends)) * Real.exp (-ℓ) * (‖Z ∅‖ *
          (2 ^ #((R 1).biUnion ends) * Real.exp #((R 1).biUnion ends) * ‖Z ∅‖))) := by
        gcongr
        exact main.trans (by gcongr)
    _ = _ := by ring

omit hG [Fintype V] [Fintype W] [Fintype K] [DecidableEq K] in
/-- The factor by which a source with `r` sites and `n` cells has to be small. -/
def _root_.ManyBody.sourceCost (m₀ : ℝ) (r n : ℕ) : ℝ := 64 * 2 ^ r * m₀ ^ n * Real.exp (4 * n)

/-- **The constant of the decay of correlations**, for operators on `r`, `r'` sites that belong to
`n`, `n'` cells. -/
def _root_.ManyBody.covarianceConst (m₀ : ℝ) (r n r' n' : ℕ) : ℝ :=
  sourceCost m₀ r n * sourceCost m₀ r' n' *
    (4 * n * 8 ^ n * Real.exp (3 * n) * (2 ^ n' * Real.exp n'))

include hA hR hR0 in
/-- **Decay of correlations at high temperature.** If the bounds of the terms and of the excited
links are small, the trace `E(1)` does not vanish, and the correlation of operators of two regions
decays exponentially with the distance `ℓ` of their cells. The constant does not depend on the
number of sites. The function `d` stands for the distance to the cells of the second operator. -/
theorem norm_covariance_le (hε : 0 ≤ ε)
    (hK : ∀ w, ∑ k with w ∈ (T k).biUnion ends, (Real.exp (β * ‖h k‖) - 1) * 2 ^ #(T k) *
      m₀ ^ #((T k).biUnion ends) * Real.exp (4 * #((T k).biUnion ends)) ≤ 1 / 64)
    (hV : ∀ w, ∑ e with w ∈ ends e, ε * m₀ ^ #(ends e) * Real.exp (4 * #(ends e)) ≤ 1 / 64)
    {d : W → ℕ} {ℓ : ℕ} (hd : ∀ γ, IsGapless d (polymerCells ends T R γ))
    (hd0 : ∀ w ∈ (R 1).biUnion ends, d w = 0) (hd1 : ∀ w ∈ (R 0).biUnion ends, ℓ ≤ d w) :
    hG.gaussTrace 1 ≠ 0 ∧
    ‖hG.gaussTrace (A 0 * A 1) * hG.gaussTrace 1 - hG.gaussTrace (A 0) * hG.gaussTrace (A 1)‖ ≤
      covarianceConst m₀ #(R 0) #((R 0).biUnion ends) #(R 1) #((R 1).biUnion ends) *
        ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) * ‖hG.gaussTrace 1‖ ^ 2 := by
  have hm : 0 < m₀ := zero_lt_one.trans_le hG.one_le
  set c : Fin 2 → ℝ := fun i ↦ sourceCost m₀ #(R i) #((R i).biUnion ends) with hc
  have hc0 : ∀ i, 0 < c i := fun i ↦ by rw [hc]; dsimp only; rw [sourceCost]; positivity
  have hsmall : ∀ w, ∑ γ with w ∈ polymerCells ends T R γ,
      polymerBound h T β ends m₀ ε R (fun i ↦ (c i)⁻¹) γ *
        Real.exp (4 * #(polymerCells ends T R γ)) ≤ 1 / 16 := fun w ↦ by
    rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_filter, ← sum_filter,
      ← sum_filter]
    have h1 : ∀ i : Fin 2, polymerBound h T β ends m₀ ε R (fun i ↦ (c i)⁻¹) (Sum.inr (Sum.inr i)) *
        Real.exp (4 * #(polymerCells ends T R (Sum.inr (Sum.inr i)))) = 1 / 64 := fun i ↦ by
      change (c i)⁻¹ * 2 ^ #(R i) * m₀ ^ #((R i).biUnion ends) *
        Real.exp (4 * #((R i).biUnion ends)) = 1 / 64
      rw [hc]
      dsimp only
      rw [sourceCost]
      field_simp
    have h2 : ∑ i : Fin 2 with w ∈ polymerCells ends T R (Sum.inr (Sum.inr i)),
        polymerBound h T β ends m₀ ε R (fun i ↦ (c i)⁻¹) (Sum.inr (Sum.inr i)) *
          Real.exp (4 * #(polymerCells ends T R (Sum.inr (Sum.inr i)))) ≤ 1 / 32 := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ by
        rw [h1]; norm_num).trans ?_
      rw [Fin.sum_univ_two, h1, h1]
      norm_num
    have h3 := hK w
    have h4 := hV w
    refine (add_le_add h3 (add_le_add h4 h2)).trans (by norm_num)
  have hzero : hG.gaussTrace 0 = 0 := by rw [gaussTrace, mul_zero, mul_zero, trace_zero]
  have hne : hG.gaussTrace 1 ≠ 0 := by
    refine (hG.norm_covariance_le_of_small (A := fun _ ↦ 0) (fun i ↦ zero_mem _) hR hR0 hε
      (α := fun i ↦ (c i)⁻¹) (fun i ↦ ?_) hsmall hd hd0 hd1).1
    rw [norm_zero]
    exact (inv_pos.2 (hc0 i)).le
  refine ⟨hne, ?_⟩
  have hrhs : 0 ≤ covarianceConst m₀ #(R 0) #((R 0).biUnion ends) #(R 1) #((R 1).biUnion ends) *
        ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) * ‖hG.gaussTrace 1‖ ^ 2 := by
    rw [covarianceConst, sourceCost, sourceCost]
    positivity
  by_cases hA0 : A 0 = 0
  · rw [hA0, zero_mul, hzero, zero_mul, zero_mul, sub_zero, norm_zero, ← hA0]
    exact hrhs
  by_cases hA1 : A 1 = 0
  · rw [hA1, mul_zero, hzero, zero_mul, mul_zero, sub_zero, norm_zero, ← hA1]
    exact hrhs
  set t : Fin 2 → ℝ := fun i ↦ (c i)⁻¹ * ‖A i‖⁻¹ with ht
  have hn : ∀ i, 0 < ‖A i‖ := fun i ↦ by
    fin_cases i
    exacts [norm_pos_iff.2 hA0, norm_pos_iff.2 hA1]
  have ht0 : ∀ i, 0 < t i := fun i ↦ mul_pos (inv_pos.2 (hc0 i)) (inv_pos.2 (hn i))
  have h1 := (hG.norm_covariance_le_of_small (A := fun i ↦ (t i : ℂ) • A i)
    (fun i ↦ (𝔅.region (R i)).smul_mem (hA i) _) hR hR0 hε (α := fun i ↦ (c i)⁻¹) (fun i ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht0 i).le, ht]
      dsimp only
      rw [mul_assoc, inv_mul_cancel₀ (hn i).ne', mul_one]) hsmall hd hd0 hd1).2
  have hsm : ∀ (a : ℂ) O, hG.gaussTrace (a • O) = a * hG.gaussTrace O := fun a O ↦ by
    rw [gaussTrace, gaussTrace, mul_smul_comm, mul_smul_comm, trace_smul, smul_eq_mul]
  rw [smul_mul_smul_comm, hsm, hsm, hsm,
    show ∀ a b x y y' o : ℂ, a * b * x * o - a * y * (b * y') = a * b * (x * o - y * y') from
      fun a b x y y' o ↦ by ring, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (ht0 0).le, Real.norm_of_nonneg (ht0 1).le] at h1
  rw [← le_div_iff₀' (mul_pos (ht0 0) (ht0 1))] at h1
  refine h1.trans (le_of_eq ?_)
  have e0 : (t 0)⁻¹ = c 0 * ‖A 0‖ := by rw [ht]; simp [mul_comm]
  have e1 : (t 1)⁻¹ = c 1 * ‖A 1‖ := by rw [ht]; simp [mul_comm]
  rw [div_eq_mul_inv, mul_inv, e0, e1, covarianceConst]
  ring

end IsGaussSystem

end ManyBody

end
