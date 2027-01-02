/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.WilsonExpansion
import LGTLean.Reduction.PathPolymers

/-!
# Inserting an isolated local configuration into the Wilson expansion

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links. An occupation `m` is a function on the oriented plaquettes,
`taylor t m = ∏_q t^{m_q} / m_q!`, and `splitWeight N R m` is the variant of the weight in which a
second field is used on the links of a set `R` (`LGTLean/Models/DualWeights/WilsonFields.lean`).
Call the links of the plaquettes with `m_q ≠ 0` *occupied*, and let
`activity N t R m = taylor t m · splitWeight N R m`.

Let `n` be an occupation that agrees with `m` on all plaquettes with a side among the occupied
links of `m`. Then the two sets of occupied links of `m` and `n - m` are disjoint, and the
integral factors. The sum of the terms of the Wilson expansion over all such `n` is therefore

`activity N t R m · Z(C)`,

with `Z(C)` the Wilson partition function in which the set `C` of plaquettes incident to the
occupied links of `m` is omitted. Several occupations can be inserted if their sets of occupied
links are pairwise disjoint; their sets `C` may overlap.

## Main definitions

* `LGT.DualWeights.occupiedLinks`, `LGT.DualWeights.incident`, `LGT.DualWeights.activity`

## Main results

* `LGT.DualWeights.activity_sum`, `LGT.DualWeights.WilsonSeries.hasSum_isolated`
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

/-- The links that are a side of a plaquette with `n_q ≠ 0`. -/
def occupiedLinks (n : Occupations d L) : Finset (Link d L) :=
  (univ.filter fun q ↦ n q ≠ 0).biUnion fun q ↦ univ.image (side q.1)

/-- The plaquettes with a side in the set `E` of links. -/
def incident (E : Finset (Link d L)) : Finset (Plaquette d L) :=
  univ.filter fun p ↦ ∃ k, side p k ∈ E

theorem mem_occupiedLinks {n : Occupations d L} {e : Link d L} :
    e ∈ occupiedLinks n ↔ ∃ q, n q ≠ 0 ∧ ∃ k, side q.1 k = e := by
  simp [occupiedLinks]

theorem side_mem_occupiedLinks {n : Occupations d L} {q : Oriented d L} (hq : n q ≠ 0)
    (k : Fin 4) : side q.1 k ∈ occupiedLinks n := mem_occupiedLinks.mpr ⟨q, hq, k, rfl⟩

theorem mem_incident {E : Finset (Link d L)} {p : Plaquette d L} :
    p ∈ incident E ↔ ∃ k, side p k ∈ E := by simp [incident]

theorem incident_union (E F : Finset (Link d L)) :
    incident (E ∪ F) = incident E ∪ incident F := by
  ext p
  simp only [mem_incident, mem_union, exists_or]

theorem occupiedLinks_add (m n : Occupations d L) :
    occupiedLinks (m + n) = occupiedLinks m ∪ occupiedLinks n := by
  ext e
  simp only [mem_occupiedLinks, mem_union, Pi.add_apply, ne_eq, Nat.add_eq_zero_iff,
    not_and_or, or_and_right, exists_or]

theorem occupiedLinks_sum {ι : Type*} (s : Finset ι) (m : ι → Occupations d L) :
    occupiedLinks (∑ i ∈ s, m i) = s.biUnion (fun i ↦ occupiedLinks (m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [occupiedLinks]
  | @insert i s hi ih => rw [sum_insert hi, occupiedLinks_add, ih, biUnion_insert]

/-- Given a link and the position on the plaquette, only one direction is free. -/
private theorem card_side_le (e : Link d L) (k : Fin 4) :
    #(univ.filter fun p : Plaquette d L ↦ side p k = e) ≤ d := by
  let other (p : Plaquette d L) := if k = 0 ∨ k = 2 then p.2.val.2 else p.2.val.1
  refine le_trans ?_ (show #(univ : Finset (Fin d)) ≤ d by simp)
  refine card_le_card_of_injOn other (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨x, ⟨⟨i, j⟩, h⟩⟩ hp ⟨y, ⟨⟨u, v⟩, h'⟩⟩ hp' he
  have hh := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
  fin_cases k <;> simp [other, side] at he hh <;> grind

/-- At most `4 d |E|` plaquettes have a side in `E`. -/
theorem card_incident_le (E : Finset (Link d L)) : #(incident E) ≤ #E * (4 * d) := by
  have h : incident E = E.biUnion fun e ↦
      univ.biUnion fun k : Fin 4 ↦ univ.filter fun p : Plaquette d L ↦ side p k = e := by
    ext p
    simp only [mem_incident, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk, k, rfl⟩, fun ⟨_, he, k, hk⟩ ↦ ⟨k, hk ▸ he⟩⟩
  rw [h]
  refine card_biUnion_le_card_mul _ _ _ fun e _ ↦ ?_
  simpa using card_biUnion_le_card_mul univ
    (fun k ↦ univ.filter fun p : Plaquette d L ↦ side p k = e) d (fun k _ ↦ card_side_le e k)

/-- If the occupied links of `m` and `n` are disjoint, then `n` vanishes on the plaquettes
incident to the occupied links of `m`. -/
theorem zero_of_disjoint {m n : Occupations d L}
    (h : Disjoint (occupiedLinks m) (occupiedLinks n)) {p : Plaquette d L}
    (hp : p ∈ incident (occupiedLinks m)) (b : Bool) : n (p, b) = 0 := by
  obtain ⟨k, hk⟩ := mem_incident.mp hp
  exact by_contra fun hn ↦ disjoint_left.mp h hk (side_mem_occupiedLinks hn k)

/-- Let the occupied links of the `m_i`, `i ∈ s`, be pairwise disjoint. Then `n` agrees with
`∑ m_i` on the plaquettes incident to the occupied links of the sum if and only if it agrees with
every `m_i` on those incident to the occupied links of `m_i`. -/
theorem prescribed_sum_iff {ι : Type*} {s : Finset ι} {m : ι → Occupations d L}
    (h : (s : Set ι).PairwiseDisjoint (fun i ↦ occupiedLinks (m i))) (n : Occupations d L) :
    Prescribed (incident (occupiedLinks (∑ i ∈ s, m i))) (∑ i ∈ s, m i) n ↔
      ∀ i ∈ s, Prescribed (incident (occupiedLinks (m i))) (m i) n := by
  have he (i) (hi : i ∈ s) (q : Oriented d L) (hq : q.1 ∈ incident (occupiedLinks (m i))) :
      (∑ j ∈ s, m j) q = m i q := by
    rw [Finset.sum_apply q s m, sum_eq_single_of_mem i hi]
    exact fun j hj hji ↦ zero_of_disjoint (h hi hj hji.symm) hq q.2
  rw [occupiedLinks_sum]
  constructor
  · intro h' i hi q hq
    obtain ⟨k, hk⟩ := mem_incident.mp hq
    exact (h' q (mem_incident.mpr ⟨k, mem_biUnion.mpr ⟨i, hi, hk⟩⟩)).trans (he i hi q hq)
  · intro h' q hq
    obtain ⟨k, hk⟩ := mem_incident.mp hq
    obtain ⟨i, hi, hki⟩ := mem_biUnion.mp hk
    have hq' := (mem_incident (p := q.1)).mpr ⟨k, hki⟩
    exact (h' i hi q hq').trans (he i hi q hq').symm

theorem traceProduct_congr {m : Occupations d L} {R R' : Finset (Link d L)}
    (hR : ∀ e ∈ occupiedLinks m, e ∈ R ↔ e ∈ R') {W W' : Fields N d L}
    (hW : ∀ e ∈ (occupiedLinks m).disjSum (occupiedLinks m), W e = W' e) :
    traceProduct R m W = traceProduct R' m W' := by
  refine prod_congr rfl fun q _ ↦ ?_
  by_cases hq : m q = 0
  · simp [hq]
  have he (k : Fin 4) := side_mem_occupiedLinks hq k
  have h1 (k) := hW _ (inl_mem_disjSum.mpr (he k))
  have h2 (k) := hW _ (inr_mem_disjSum.mpr (he k))
  simp only [splitTrace_eq, forwardField, hR _ (he _), h1, h2]

/-- For `R` contained in the occupied links of `m`, the integrand of `splitWeight N R m` depends
only on the two fields on the occupied links. -/
theorem selectedProduct_congr {m : Occupations d L} {R : Finset (Link d L)}
    (hR : R ⊆ occupiedLinks m) {W W' : Fields N d L}
    (hW : ∀ e ∈ (occupiedLinks m).disjSum (occupiedLinks m), W e = W' e) :
    selectedProduct R m W = selectedProduct R m W' := by
  refine congrArg₂ (· * ·) ?_ (traceProduct_congr (fun _ _ ↦ Iff.rfl) hW)
  exact prod_congr rfl fun _ he ↦ congrArg₂ (linkKernel _)
    (hW _ (inl_mem_disjSum.mpr (hR he))) (hW _ (inr_mem_disjSum.mpr (hR he)))

private theorem kernelProduct_add {m n : Occupations d L} {R : Finset (Link d L)}
    (hR : R ⊆ occupiedLinks m) (hd : Disjoint (occupiedLinks m) (occupiedLinks n))
    (W : Fields N d L) : kernelProduct R (m + n) W = kernelProduct R m W := by
  refine kernel_prescribed (C := incident (occupiedLinks m)) ?_ ?_ W
  · intro q hq
    simp only [Pi.add_apply, zero_of_disjoint hd hq q.2, add_zero]
  · exact fun _ hp k hk ↦ hp (mem_incident.mpr ⟨k, hR hk⟩)

/-- The weight of the occupation `n` with its coefficient in the Wilson expansion:
`∏_q t^{n_q} / n_q!` times `splitWeight N R n`. -/
def activity (N : ℕ) (t : ℝ) (R : Finset (Link d L)) (n : Occupations d L) : ℂ :=
  taylor t n * splitWeight N R n

/-- The activity of the sum of two occupations with disjoint sets of occupied links is the product
of the activities. -/
theorem activity_add (N : ℕ) (t : ℝ) {m n : Occupations d L}
    {R T : Finset (Link d L)} (hR : R ⊆ occupiedLinks m) (hT : T ⊆ occupiedLinks n)
    (hd : Disjoint (occupiedLinks m) (occupiedLinks n)) :
    activity N t (R ∪ T) (m + n) = activity N t R m * activity N t T n := by
  have hc : taylor t (m + n) = taylor t m * taylor t n := by
    rw [taylor, taylor, taylor, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ ↦ ?_
    by_cases hq : m q = 0
    · simp [hq]
    have hn : n q = 0 := zero_of_disjoint hd
      (mem_incident.mpr ⟨0, side_mem_occupiedLinks hq 0⟩) q.2
    simp [hn]
  have hp (W : Fields N d L) : traceProduct (R ∪ T) (m + n) W =
      traceProduct R m W * traceProduct T n W := by
    have hm : traceProduct (R ∪ T) m W = traceProduct R m W :=
      traceProduct_congr (fun e he ↦ by
        simp [show e ∉ T from fun h ↦ disjoint_left.mp hd he (hT h)]) (fun _ _ ↦ rfl)
    have hn : traceProduct (R ∪ T) n W = traceProduct T n W :=
      traceProduct_congr (fun e he ↦ by
        simp [show e ∉ R from fun h ↦ disjoint_left.mp hd.symm he (hR h)]) (fun _ _ ↦ rfl)
    rw [← hm, ← hn]
    simp only [traceProduct, Pi.add_apply, pow_add, prod_mul_distrib]
  have hd' : Disjoint ((occupiedLinks m).disjSum (occupiedLinks m))
      ((occupiedLinks n).disjSum (occupiedLinks n)) := by
    refine disjoint_left.mpr ?_
    rintro (e | e) <;> simp only [inl_mem_disjSum, inr_mem_disjSum] <;>
      exact fun he ↦ disjoint_left.mp hd he
  have he : splitWeight N (R ∪ T) (m + n) = splitWeight N R m * splitWeight N T n := by
    have hk (W : Fields N d L) : kernelProduct (R ∪ T) (m + n) W =
        kernelProduct R m W * kernelProduct T n W := by
      rw [kernelProduct, prod_union (hd.mono hR hT)]
      exact congrArg₂ (· * ·) (kernelProduct_add hR hd W)
        ((congrArg (fun a ↦ kernelProduct T a W) (add_comm m n)).trans
          (kernelProduct_add hT hd.symm W))
    have hs (W : Fields N d L) : selectedProduct (R ∪ T) (m + n) W =
        selectedProduct R m W * selectedProduct T n W := by
      simp only [selectedProduct, hp, hk, mul_mul_mul_comm]
    simp only [splitWeight, hs]
    exact integral_mul_of_disjoint (μ := haar N) hd' (continuous_selectedProduct _ _).measurable
      (continuous_selectedProduct _ _).measurable (fun _ _ ↦ selectedProduct_congr hR)
      (fun _ _ ↦ selectedProduct_congr hT)
  rw [activity, activity, activity, hc, Complex.ofReal_mul, he, mul_mul_mul_comm]

/-- The activity of a sum of occupations with pairwise disjoint sets of occupied links is the
product of the activities. -/
theorem activity_sum (N : ℕ) (t : ℝ) {ι : Type*} {s : Finset ι} {m : ι → Occupations d L}
    {R : ι → Finset (Link d L)} (hR : ∀ i, R i ⊆ occupiedLinks (m i))
    (h : (s : Set ι).PairwiseDisjoint (fun i ↦ occupiedLinks (m i))) :
    activity N t (s.biUnion R) (∑ i ∈ s, m i) = ∏ i ∈ s, activity N t (R i) (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [activity, taylor, splitWeight, selectedProduct, kernelProduct, traceProduct]
  | @insert i s hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert] at h
    rw [biUnion_insert, sum_insert hi, prod_insert hi, ← ih h.1, activity_add N t (hR i)]
    · rw [occupiedLinks_sum]
      exact biUnion_mono fun j _ ↦ hR j
    · rw [occupiedLinks_sum, disjoint_biUnion_right]
      exact fun j hj ↦ h.2 j hj (fun he ↦ hi (he ▸ hj))

/-- **Insertion of an isolated configuration.** Let `R` be a set of occupied links of `m`, and let
the factor of the series satisfy `a(m + n) = a(n)`. The terms of the occupations `n` that agree
with `m` on the plaquettes incident to its occupied links sum to `activity N t R m` times the
partition function with these plaquettes omitted. -/
theorem WilsonSeries.hasSum_isolated {t : ℝ} (A : WilsonSeries N d L t)
    (m : Occupations d L) {R : Finset (Link d L)} (hR : R ⊆ occupiedLinks m)
    (hA : ∀ n, A.factor (m + n) = A.factor n) :
    HasSum (fun n ↦ if Prescribed (incident (occupiedLinks m)) m n then
        (taylor t n : ℂ) * (A.factor n * splitWeight N R n) else 0)
      (activity N t R m * A.Z (incident (occupiedLinks m))) := by
  let C := incident (occupiedLinks m)
  have hr (n : Occupations d L) (hn : Prescribed C m n) :
      n ∈ Set.range (fun x ↦ m + x) := by
    refine ⟨n - m, funext fun q ↦ ?_⟩
    change m q + (n q - m q) = n q
    apply Nat.add_sub_of_le
    by_cases hq : m q = 0
    · simp [hq]
    · exact (hn q (mem_incident.mpr ⟨0, side_mem_occupiedLinks hq 0⟩)).ge
  refine ((add_right_injective m).hasSum_iff
    (fun n hn ↦ ite_eq_right (mt (hr n) hn))).mp ?_
  refine ((A.expansion C).mul_left (activity N t R m)).congr_fun fun n ↦ ?_
  have he : Prescribed C m (m + n) ↔ Prescribed C 0 n := by
    simp [Prescribed]
  simp only [Function.comp_apply, he]
  by_cases hn : Prescribed C 0 n
  · have hd : Disjoint (occupiedLinks m) (occupiedLinks n) := by
      refine disjoint_left.mpr ?_
      intro e hem hen
      obtain ⟨q, hq, k, rfl⟩ := mem_occupiedLinks.mp hen
      exact hq (hn q (mem_incident.mpr ⟨k, hem⟩))
    have h := activity_add N t hR (empty_subset _) hd
    simp only [union_empty, activity, splitWeight_empty] at h
    rw [ite_eq_left hn, ite_eq_left hn, hA, mul_left_comm (taylor t (m + n) : ℂ),
      h]
    unfold activity
    ring
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

end LGT.DualWeights
