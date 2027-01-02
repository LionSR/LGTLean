/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Sparse
import LGTLean.Net.SpectralFlow.PairBound

/-!
# Indistinguishability with an error proportional to the number of links

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in
the row `z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of
the base point of `e` from that column and that row. `ScalarCompression W O ε` means that there is a
number `m` with `|⟨x, O y⟩ - m ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖` for all `x, y ∈ W`.

`HasRayGap w a b J h s` means that `twoFieldMatrix G L a b J h` has the low-energy band spanned by
the `|G| ^ 2` orthonormal vectors `w i`, and that for `0 < t < 1` the Hamiltonian with the couplings
`(t a, b, J, t h)` has some band of `|G| ^ 2` levels. Each band is contained in an interval
`[e, e + s]`, and the energies on its orthogonal complement are at least `e + 4 s`. Nothing is
assumed about a gap at `t = 0`. Assume this with `s > 0` and `|a| + |b| + |J| + |h| ≤ M`, let
`p ≥ 1`, and let `W` be the span of the `w i`. If `R` is a set of links and `4 |R| (2 r - 1) ≤ L`,
then every operator `O` supported on `R` satisfies

    ScalarCompression W O (A (|R| / L) exp (-κ r ^ (p / (p + 1))) ‖O‖)

with `A = 4 · localizationCost p s 8 2 M` and `κ = rate p s 8 2 M / 2`
(`HasSparseOrder W A κ (p / (p + 1))`). For `r = 0` there is no condition on `R`, and the error is
at most `A |R| / L`.

The bound for a single cross has the factor `L` instead of `|R| / L`. The improvement comes from
averaging over the crosses at `(z, z)`, `z ∈ ℤ_L`: every link belongs to at most two of them, and at
least half of them have clearance `r` from `R`.

## Main definitions

* `LGT.AbelianFields.HasSparseOrder`: the estimate, for given constants.

## Main results

* `LGT.AbelianDuality.exists_cut_weight_le`: a cross with a small sum of weights.
* `LGT.AbelianFields.HasRayGap.sparseOrder`: the estimate for a band with a gap along the ray.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianDuality

variable {L : ℕ} [NeZero L] {R : Finset (TorusLink L L)} {r : ℕ}

private theorem exists_many_cuts (h : 4 * (R.card * (2 * r - 1)) ≤ L) :
    ∃ T : Finset (ZMod L), L ≤ 2 * T.card ∧ ∀ z ∈ T, ∀ e ∈ R, r ≤ clearance (z, z) e := by
  let B := fun f : TorusLink L L → ZMod L ↦
    R.biUnion (fun e ↦ univ.filter fun z ↦ cycleDist (f e) z < r)
  have h1 (f) : (B f).card ≤ R.card * (2 * r - 1) :=
    card_biUnion_le_card_mul _ _ _ fun _ _ ↦ card_cycleDist_lt_le _ _
  let S := B (fun e ↦ e.1.1) ∪ B (fun e ↦ e.1.2)
  have h2 : S.card ≤ R.card * (2 * r - 1) + R.card * (2 * r - 1) :=
    (card_union_le _ _).trans (Nat.add_le_add (h1 _) (h1 _))
  refine ⟨Sᶜ, ?_, fun z hz e he ↦ ?_⟩
  · rw [card_compl, ZMod.card]
    omega
  · have h3 (f) (hf : z ∉ B f) : r ≤ cycleDist (f e) z :=
      le_of_not_gt fun hlt ↦ hf (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, hlt⟩⟩)
    simp only [mem_compl, S, mem_union, not_or] at hz
    exact le_min (h3 _ hz.1) (h3 _ hz.2)

private theorem sum_cuts_le (T : Finset (ZMod L)) (F : TorusLink L L → ℝ)
    (hF : ∀ y, 0 ≤ F y) :
    ∑ z ∈ T, ∑ y ∈ windingCuts (z, z), F y ≤
      2 * ∑ y ∈ T.biUnion (fun z ↦ windingCuts (z, z)), F y := by
  let K := T.biUnion fun z ↦ windingCuts (z, z)
  have h1 (z) (hz : z ∈ T) : K.filter (fun y ↦ y ∈ windingCuts (z, z)) = windingCuts (z, z) := by
    ext y
    exact mem_filter.trans ⟨And.right, fun hy ↦ ⟨mem_biUnion.2 ⟨z, hz, hy⟩, hy⟩⟩
  have h2 (z) (hz : z ∈ T) : ∑ y ∈ windingCuts (z, z), F y =
      ∑ y ∈ K, if y ∈ windingCuts (z, z) then F y else 0 := by
    rw [← sum_filter, h1 z hz]
  rw [sum_congr rfl h2, sum_comm, mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h3 : (T.filter fun z ↦ y ∈ windingCuts (z, z)) ⊆ {y.1.1, y.1.2} := by
    intro z hz
    have hy := mem_windingCuts.1 (mem_filter.1 hz).2
    simpa only [mem_insert, mem_singleton, eq_comm] using hy
  have h4 : ({y.1.1, y.1.2} : Finset (ZMod L)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card h3).trans h4) (hF y)

/-- **A cross with a small total weight.** Let `a, α > 0` and `4 |R| (2 r - 1) ≤ L`. There is a `z`
such that all links of `R` have clearance at least `r` from the cross at `(z, z)`, and the sum over
the links `y` of this cross and `x ∈ R` of `exp (-a (dist y x) ^ α)` is at most
`4 (|R| / L) · weightMass 8 2 (a / 2) α · exp (-(a / 2) r ^ α)`. -/
theorem exists_cut_weight_le {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (h : 4 * (R.card * (2 * r - 1)) ≤ L) :
    ∃ z : ZMod L, (∀ e ∈ R, r ≤ clearance (z, z) e) ∧
      ∑ y ∈ windingCuts (z, z), ∑ x ∈ R, weight ((linkGeometry L).dist y) a α x ≤
      4 * (R.card / (L : ℝ)) *
        (weightMass 8 2 (a / 2) α * Real.exp (-(a / 2 * (r : ℝ) ^ α))) := by
  obtain ⟨T, hT, hgood⟩ := exists_many_cuts h
  have hL := NeZero.pos L
  have hne : T.Nonempty := card_pos.1 (by omega)
  let g := linkGeometry L
  let F := fun y ↦ ∑ x ∈ R, weight (g.dist y) a α x
  let S := fun z : ZMod L ↦ ∑ y ∈ windingCuts (z, z), F y
  let K := T.biUnion fun z ↦ windingCuts (z, z)
  have hF (y) : 0 ≤ F y := sum_nonneg fun _ _ ↦ weight_nonneg ..
  have hsep (x) (hx : x ∈ R) (y) (hy : y ∈ K) : (r : ℝ) ≤ g.dist x y := by
    obtain ⟨z, hz, hy⟩ := mem_biUnion.1 hy
    have h1 := hgood z hz x hx
    rw [clearance, le_min_iff] at h1
    apply Nat.cast_le.2
    change r ≤ cycleDist x.1.1 y.1.1 + cycleDist x.1.2 y.1.2
    rcases mem_windingCuts.1 hy with he | he
    · rw [he]
      exact h1.1.trans (Nat.le_add_right ..)
    · rw [he]
      exact h1.2.trans (Nat.le_add_left ..)
  obtain ⟨z, hz, hmin⟩ := exists_min_image T S hne
  refine ⟨z, hgood z hz, ?_⟩
  have h1 : (T.card : ℝ) * S z ≤ ∑ u ∈ T, S u := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun u hu ↦ hmin u hu)
  have h2 := h1.trans ((sum_cuts_le T F hF).trans (mul_le_mul_of_nonneg_left
    (g.sum_weight_tail_le (by norm_num) ha hα (Nat.cast_nonneg r) R K hsep) (by norm_num)))
  have h3 : (L : ℝ) * S z ≤ 2 * (T.card * S z) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sum_nonneg fun _ _ ↦ hF _)
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (L : ℝ)]
  exact h3.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

end LGT.AbelianDuality

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- For every set `R` of links with `4 |R| (2 r - 1) ≤ L`, every operator `O` supported on `R` is
scalar on `W` up to the error `A (|R| / L) exp (-c r ^ α) ‖O‖`. -/
def HasSparseOrder (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (R : Finset (TorusLink L L)) (r : ℕ), 4 * (R.card * (2 * r - 1)) ≤ L →
    ∀ O ∈ (linkNet G L).region R, ScalarCompression W O
      (A * (R.card / (L : ℝ)) * Real.exp (-(c * (r : ℝ) ^ α)) * ‖O‖)

/-- **Error proportional to the number of links.** Let `HasRayGap w a b J h s` hold with `s > 0` and
`|a| + |b| + |J| + |h| ≤ M`, and let `p ≥ 1`. Then the span of the `w i` has the property
`HasSparseOrder` with the constants `A = 4 · localizationCost p s 8 2 M`, `c = rate p s 8 2 M / 2`
and `α = p / (p + 1)`. -/
theorem HasRayGap.sparseOrder [CommGroup G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasSparseOrder (Submodule.span ℂ (Set.range w)) (4 * localizationCost p s 8 2 M)
      (rate p s 8 2 M / 2) (kernelExponent p) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  obtain ⟨H, B, U, e, x, hH, hT, hB, hU, hx0, hx, hmap⟩ := hgap.exists_transport hp hs hM
  obtain ⟨e', hw⟩ := hgap.1
  intro R r hR O hO
  obtain ⟨z, -, hz⟩ := exists_cut_weight_le (rate_pos hp hs 8 2 hM0) (kernelExponent_pos hp) hR
  obtain ⟨v, hv, hv0, hc⟩ := exists_zeroField_orbit (z, z) hx0
    (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))
  have hspan := map_span_eq_of_card hU.1 hv hw.orthonormal
    (by simp [Fintype.card_prod, sq]) (fun i ↦ hmap (hv0 i))
  rw [← hspan]
  have h1 := hU.norm_sub_le_pairs hp hs (by norm_num) hM0 hH hT hB
    (mem_matrixNet_region.1 hO) (windingCuts (z, z))
  refine (hc _ (regionExpectation_mem_supportedOperators _ (star U * O * U))).map_unitary hU.1
    (h1.trans ?_)
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by unfold localizationCost; ring)

end LGT.AbelianFields

end
