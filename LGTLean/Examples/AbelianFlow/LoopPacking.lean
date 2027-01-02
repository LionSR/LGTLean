/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Crossing
import LGTLean.Net.SpectralFlow.Dyadic

/-!
# Short-range correlated states have small overlap with the eigenspaces at zero field

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. Let `S` be an eigenspace of the Hamiltonian at
zero fields, `twoFieldMatrix G L 0 b J 0`, which contains only the plaquette and the vertex terms.
The signs of the couplings are arbitrary. `ClustersAt (linkGeometry L) x d η` means
`|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all contractions `A`, `B` supported in regions at
distance more than `d`, where the distance `linkGeometry L` of two links is the sum of the two
cyclic distances of their base points.

* If the unit vector `x` satisfies `ClustersAt (linkGeometry L) x d η`, `η ≥ 0`, and
  `k (d + 1) ≤ L`, then for every unit vector `y ∈ S`

      |⟨x, y⟩| ^ 2 ≤ dim S · ((9 / 10) ^ k + 5 η).

* Let `D n` be a sequence of distances such that the correlations of `x` beyond distance `D n` are
  at most `dyadicError n` for all `n < l`, and let twice the width of the hierarchy of level `l`
  with the separations `D n` be at most `L` (`dyadicWidth D l`). Then
  `|⟨x, y⟩| ^ 2 ≤ dim S · dyadicLoss l`, where `dyadicLoss l = (19 / 20) exp (-2 ^ l / 20)`.

In both cases one of two families of parallel loop operators, which preserve `S`, has expectation
values of modulus at most `4 / 5` in `x` (`exists_parallel_loops_map`). Loops at a distance larger
than the correlation range are nearly independent, and each of them contributes a constant factor to
the bound.

## Main results

* `LGT.AbelianFields.exists_parallel_loops_map`: the loop operators.
* `LGT.AbelianFields.zeroField_overlap`: equally spaced loops.
* `LGT.AbelianFields.zeroField_dyadic`: loops in a hierarchy of separations.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianDuality

/-- If `k (d + 1) ≤ L`, there are `k` points on the cycle `ℤ_L` with pairwise distances larger than
`d`. -/
theorem exists_cycle_packing {L d k : ℕ} (hk : k * (d + 1) ≤ L) :
    ∃ z : ℕ → ZMod L, ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j → d < cycleDist (z i) (z j) := by
  let z := fun i : ℕ ↦ ((i * (d + 1) : ℕ) : ZMod L)
  have h1 (i j : ℕ) (hi : i < k) (hj : j < i) : d < cycleDist (z i) (z j) := by
    let t := i * (d + 1) - j * (d + 1)
    have h2 := Nat.mul_le_mul_right (d + 1) hi
    have h3 := Nat.mul_le_mul_right (d + 1) hj
    rw [Nat.succ_mul] at h2 h3
    have ht : d < t ∧ t + d + 1 ≤ L := by unfold t; omega
    have he : z i - z j = (t : ZMod L) := by
      unfold z t
      rw [Nat.cast_sub (by omega : j * (d + 1) ≤ i * (d + 1))]
    rw [cycleDist, he]
    rcases le_or_gt t (L / 2) with ht' | ht'
    · rw [ZMod.valMinAbs_natCast_of_le_half ht']
      exact ht.1
    · rw [ZMod.valMinAbs_natCast_of_half_lt ht' (by omega)]
      omega
  refine ⟨z, fun i hi j hj hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · rw [cycleDist_comm]
    exact h1 j i (mem_range.1 hj) h
  · exact h1 i j (mem_range.1 hi) h

end LGT.AbelianDuality

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {x y : EuclideanSpace ℂ (TorusLink L L → G)}
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {η : ℝ} {k d : ℕ}

private theorem overlap_of_parallel_loops (R : ZMod L → Finset (TorusLink L L))
    (U : ZMod L → LinkMatrix G L) (hu : ∀ i, U i ∈ unitary (LinkMatrix G L))
    (hw : ∀ i, W ≤ W.comap (toEuclideanLin (U i))) (hs : ∀ i, U i ∈ (linkNet G L).region (R i))
    (he : ∀ i, ‖expect x (U i)‖ ≤ 4 / 5)
    (hd : ∀ i j, ∀ u ∈ R i, ∀ v ∈ R j, cycleDist i j ≤ (linkGeometry L).dist u v)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1) (hc : ClustersAt (X := fun _ ↦ G)
      (linkGeometry L) x d η) (hη : 0 ≤ η) (hk : k * (d + 1) ≤ L) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * ((9 / 10 : ℝ) ^ k + 5 * η) := by
  obtain ⟨z, hz⟩ := exists_cycle_packing hk
  have h1 (i) (hi : i ∈ range k) (S : Finset ℕ) (hS : S ⊆ range k) (hi' : i ∉ S) :
      ∀ u ∈ R (z i), ∀ v ∈ S.biUnion (R ∘ z), d < (linkGeometry L).dist u v := by
    intro u hu v hv
    obtain ⟨j, hj, hv⟩ := mem_biUnion.1 hv
    exact (hz i hi j (hS hj) (by rintro rfl; contradiction)).trans_le (hd _ _ u hu v hv)
  rw [show (9 / 10 : ℝ) = (1 + 4 / 5) / 2 by norm_num, ← card_range k]
  refine overlap_le_of_symmetries (X := fun _ ↦ G) (δ := η) (range k) (R ∘ z) (U ∘ z)
    (fun i _ ↦ hu (z i)) (fun i _ ↦ hw (z i)) (fun i _ ↦ hs (z i)) (fun i _ ↦ he (z i))
    ?_ (by positivity) (by linarith) hx hy hy'
  intro i hi S hS hi'
  have h := h1 i hi S hS hi'
  refine ⟨disjoint_left.2 fun u hu hv ↦ ?_, hc _ _ h⟩
  exact (Nat.not_lt_zero d) ((h u hu u hv).trans_eq ((linkGeometry L).refl _))

/-- Let `G` be nontrivial and let `π` be a unital *-representation of the link operators on `ℂⁿ`
with a unit vector `z`. For every eigenspace `S` at zero fields there are unitaries `U i`,
`i ∈ ℤ_L`, preserving `S` and supported on sets `R i` of links, such that `|⟨z, π (U i) z⟩| ≤ 4 / 5`
for all `i`, and such that links of `R i` and `R j` have distance at least the cyclic distance of
`i` and `j`. -/
theorem exists_parallel_loops_map [CommGroup G] [Nontrivial G] {n : Type*}
    [Fintype n] [DecidableEq n] (π : LinkMatrix G L →⋆ₐ[ℂ] Matrix n n ℂ)
    (b J E : ℝ) {z : EuclideanSpace ℂ n} (hz : ‖z‖ = 1) :
    let S := groundSpace (twoFieldMatrix G L 0 b J 0) E
    ∃ (R : ZMod L → Finset (TorusLink L L)) (U : ZMod L → LinkMatrix G L),
      (∀ i, U i ∈ unitary (LinkMatrix G L)) ∧ (∀ i, S ≤ S.comap (toEuclideanLin (U i))) ∧
      (∀ i, U i ∈ (linkNet G L).region (R i)) ∧ (∀ i, ‖expect z (π (U i))‖ ≤ 4 / 5) ∧
      ∀ i j, ∀ u ∈ R i, ∀ v ∈ R j, cycleDist i j ≤ (linkGeometry L).dist u v := by
  dsimp only
  rcases parallel_loop_dichotomy_map π hz with ⟨χ, hχ⟩ | ⟨a, ha⟩
  · refine ⟨windingRow, (fun i ↦ rowCharacter i χ),
      (fun i ↦ rowCharacter_unitary i χ), (fun i _ hi ↦
        mem_groundSpace_apply_of_commute (commute_zeroField_rowCharacter b J i χ) hi),
      (fun i ↦ rowCharacter_mem i χ), hχ, ?_⟩
    intro i j u hu v hv
    obtain ⟨_, -, rfl⟩ := mem_image.1 hu
    obtain ⟨_, -, rfl⟩ := mem_image.1 hv
    exact Nat.le_add_left ..
  · refine ⟨windingColumn, (fun i ↦ windingShift (i, 0) (a, 1)),
      (fun i ↦ regularRep_mem_unitaryGroup _ (windingLoop i 0 a 1)), (fun i _ hi ↦
        mem_groundSpace_apply_of_commute (commute_zeroField_windingShift b J (i, 0) (a, 1)) hi),
      (fun i ↦ windingShift_mem_column i a), ha, ?_⟩
    intro i j u hu v hv
    obtain ⟨_, -, rfl⟩ := mem_image.1 hu
    obtain ⟨_, -, rfl⟩ := mem_image.1 hv
    exact Nat.le_add_right ..

/-- **Overlap and correlation range.** Let `G` be nontrivial and let the unit vector `x` have
correlations at most `η ≥ 0` beyond distance `d`. If `k (d + 1) ≤ L`, then every unit vector `y` of
an eigenspace `S` at zero fields satisfies `|⟨x, y⟩| ^ 2 ≤ dim S · ((9 / 10) ^ k + 5 η)`. -/
theorem zeroField_overlap [CommGroup G] [Nontrivial G] {b J E : ℝ}
    (hx : ‖x‖ = 1) (hy : y ∈ groundSpace (twoFieldMatrix G L 0 b J 0) E)
    (hy' : ‖y‖ = 1) (hc : ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d η)
    (hη : 0 ≤ η) (hk : k * (d + 1) ≤ L) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) E) *
      ((9 / 10 : ℝ) ^ k + 5 * η) := by
  obtain ⟨R, U, hu, hw, hs, he, hd⟩ :=
    exists_parallel_loops_map (StarAlgHom.id ℂ (LinkMatrix G L)) b J E hx
  exact overlap_of_parallel_loops R U hu hw hs he hd hx hy hy' hc hη hk

/-- Let `U i`, `i ∈ ℤ_L`, be unitaries that map a subspace `W` into itself and are supported on sets
`R i` of links whose distances are at least the cyclic distances of the indices, and let
`|⟨x, U i x⟩| ≤ 4 / 5` for the unit vector `x`. The links may carry arbitrary finite sets of basis
labels. If the correlations of `x` beyond distance `D n` are at most `dyadicError n` for `n < l`,
and `2 · dyadicWidth D l ≤ L`, then `|⟨x, y⟩| ^ 2 ≤ dim W · dyadicLoss l` for every unit vector
`y ∈ W`. -/
theorem dyadic_overlap_of_parallel_loops {Z : TorusLink L L → Type*}
    [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
    {W : Submodule ℂ (EuclideanSpace ℂ (Config Z))}
    {x y : EuclideanSpace ℂ (Config Z)} {l : ℕ} {D : ℕ → ℕ}
    (R : ZMod L → Finset (TorusLink L L)) (U : ZMod L → Matrix (Config Z) (Config Z) ℂ)
    (hu : ∀ i, U i ∈ unitary _) (hw : ∀ i, W ≤ W.comap (toEuclideanLin (U i)))
    (hs : ∀ i, U i ∈ supportedOperators Z (R i)) (he : ∀ i, ‖expect x (U i)‖ ≤ 4 / 5)
    (hd : ∀ i j, ∀ u ∈ R i, ∀ v ∈ R j, cycleDist i j ≤ (linkGeometry L).dist u v)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hc : ∀ n < l, ClustersAt (X := Z) (linkGeometry L) x (D n) (dyadicError n))
    (hL : 2 * dyadicWidth D l ≤ L) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * dyadicLoss l := by
  refine dyadic_overlap (X := Z) (fun i ↦ R i) (fun i ↦ U i) (fun i ↦ hu i)
    (fun i ↦ hw i) (fun i ↦ hs i) (fun i ↦ he i) ?_ hx hc le_rfl hy hy'
  intro i j hij hj u h1 v h2
  refine le_trans (le_of_eq ?_) (hd _ _ u h1 v h2)
  rw [cycleDist_comm, ← cycleDist_add_nat (L := L) (i : ZMod L)
    (by omega : 2 * (j - i) ≤ L), Nat.cast_sub hij, add_sub_cancel]

/-- **Overlap bound from a hierarchy of separations.** Let `G` be nontrivial and let the unit vector
`x` have correlations at most `dyadicError n` beyond distance `D n` for every `n < l`. If
`2 · dyadicWidth D l ≤ L`, then every unit vector `y` of an eigenspace `S` at zero fields satisfies
`|⟨x, y⟩| ^ 2 ≤ dim S · dyadicLoss l`. -/
theorem zeroField_dyadic [CommGroup G] [Nontrivial G] {b J E : ℝ} {l : ℕ} {D : ℕ → ℕ}
    (hx : ‖x‖ = 1) (hy : y ∈ groundSpace (twoFieldMatrix G L 0 b J 0) E)
    (hy' : ‖y‖ = 1) (hc : ∀ n < l, ClustersAt (X := fun _ ↦ G)
      (linkGeometry L) x (D n) (dyadicError n)) (hL : 2 * dyadicWidth D l ≤ L) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) E) *
      dyadicLoss l := by
  obtain ⟨R, U, hu, hw, hs, he, hd⟩ :=
    exists_parallel_loops_map (StarAlgHom.id ℂ (LinkMatrix G L)) b J E hx
  exact dyadic_overlap_of_parallel_loops (Z := fun _ ↦ G) R U hu hw hs he hd hx hy hy' hc hL

end LGT.AbelianFields

end
