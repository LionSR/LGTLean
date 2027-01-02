/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Decoder
import LGTLean.Net.SpectralFlow.SectorOrbit

/-!
# Decoding a label after a transport that factorizes

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Let configurations carry a label `q` in a finite
group `ι`. Let the projections `P_a = labelTest q a` onto the label `a`, and unitaries `A i`
shifting the label by `i` (`P_{i a} A i = A i P_a`), be supported in a region `S` and commute with
`H`. An eigenspace of `H` that is not zero contains vectors `A i y`, orthonormal for `i ∈ ι`, where
`y` has the label `a`.

Let the unitary `U` map this eigenspace into a subspace `W` of dimension at most `|ι|`, and let
`‖U - B F‖ ≤ ε` with unitaries `B` supported in `K ⊇ S` and `F` supported outside `S`. Then the
matrices

    D i = (A i)* P_{i a} B*

recover the label from the vectors `w i = U A i y`, which form an orthonormal basis of `W`: they
satisfy `∑ i, (D i)* D i = 1` and, with the unit vector `z = F y`, for all coefficients `c`

    ∑ i, ‖D i (∑ j, c j • w j) - c i • z‖ ^ 2 ≤ ε ^ 2 ∑ j, |c j| ^ 2.

Indeed `B*` undoes the first factor, and `F` commutes with `P_a` and `A i`. All `D i` are supported
in `K`. The existence of such `w`, `D` and `z` is the property `HasDecoder X ι W K ε`: `W` has a
coherent decoder on `K` with error `ε`.

## Main definitions

* `ManyBody.SpectralFlow.sectorRow`: the matrices `D i`.

## Main results

* `ManyBody.SpectralFlow.sectorRow_isTP`: `∑ i, (D i)* D i = 1`.
* `ManyBody.SpectralFlow.hasDecoder_of_factor`: the decoder.
-/

open Finset Matrix LGT
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Group ι]
  {q : n → ι} {A : ι → Matrix n n ℂ} {U B F : Matrix n n ℂ} {a : ι}

/-- The matrix `(A i)* P_{i a} B*`. For unitary `B` and unitary `A i` that shift the label by `i`,
it undoes `B`, projects onto the label `i a`, and shifts the label back to `a`. -/
def sectorRow (q : n → ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) (a i : ι) :=
  star (A i) * labelTest q (i * a) * star B

omit [Group ι] [Fintype n] in
/-- The label projections add up to the identity. -/
theorem sum_labelTest (q : n → ι) : ∑ i, labelTest q i = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst y
    simp [labelTest]
  · simp [labelTest, diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

/-- For unitary `A i` and `B`, the matrices `D i = sectorRow q A B a i` satisfy
`∑ i, (D i)* D i = 1`. -/
theorem sectorRow_isTP (q : n → ι) (a : ι)
    (hu : ∀ i, A i ∈ unitary (Matrix n n ℂ)) (hB : B ∈ unitary (Matrix n n ℂ)) :
    Kraus.IsTP (sectorRow q A B a) := by
  have he (i) : (sectorRow q A B a i)ᴴ * sectorRow q A B a i =
      B * labelTest q (i * a) * star B := by
    have h := labelTest_projection q (i * a)
    rw [← star_eq_conjTranspose, sectorRow, star_mul, star_mul, star_star, star_star,
      h.isSelfAdjoint.star_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A i), Unitary.mul_star_self_of_mem (hu i), Matrix.one_mul,
      ← Matrix.mul_assoc (labelTest q _), h.isIdempotentElem.eq]
  have ht : ∑ i, labelTest q (i * a) = 1 := (Equiv.sum_comp (Equiv.mulRight a)
    (labelTest q)).trans (sum_labelTest q)
  unfold Kraus.IsTP
  simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum, ht, Matrix.mul_one,
    Unitary.mul_star_self_of_mem hB]

omit [Fintype ι] in
/-- Let the unitaries `A i` shift the label by `i`, and let `B` be unitary. Let `F` commute with the
`A j` and with the projection onto the label `a`, and let `y` have the label `a`. Then
`D i (B F (A j y))` is `F y` if `i = j`, and zero otherwise. -/
theorem sectorRow_apply (hu : ∀ i, A i ∈ unitary (Matrix n n ℂ))
    (hshift : ∀ i b, labelTest q (i * b) * A i = A i * labelTest q b)
    (hB : B ∈ unitary (Matrix n n ℂ)) (hc : ∀ j, Commute F (A j))
    (hc' : Commute F (labelTest q a)) {y : EuclideanSpace ℂ n}
    (hy : toEuclideanLin (labelTest q a) y = y) (i j : ι) :
    toEuclideanLin (sectorRow q A B a i) (toEuclideanLin (B * F) (toEuclideanLin (A j) y)) =
      if i = j then toEuclideanLin F y else 0 := by
  have h1 : toEuclideanLin (labelTest q (j * a)) (toEuclideanLin (A j) (toEuclideanLin F y)) =
      toEuclideanLin (A j) (toEuclideanLin F y) := by
    rw [← toEuclideanLin_mul_apply, hshift, toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply (labelTest q a), ← hc'.eq, toEuclideanLin_mul_apply, hy]
  have he : sectorRow q A B a i * (B * F) =
      star (A i) * labelTest q (i * a) * F := by
    rw [sectorRow, Matrix.mul_assoc _ (star B), ← Matrix.mul_assoc (star B),
      Unitary.star_mul_self_of_mem hB, Matrix.one_mul]
  rw [← toEuclideanLin_mul_apply, he, toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply F, (hc j).eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  split_ifs with hij
  · subst i
    rw [h1, ← toEuclideanLin_mul_apply, Unitary.star_mul_self_of_mem (hu j)]
    exact WithLp.ofLp_injective 2 (one_mulVec _)
  · have hne : i * a ≠ j * a := fun h ↦ hij (mul_right_cancel h)
    rw [← h1, ← toEuclideanLin_mul_apply (labelTest q (i * a)), labelTest_mul_eq_zero q hne,
      map_zero, LinearMap.zero_apply, map_zero]

section Local

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S K : Finset V} {H U B F : Matrix (Config X) (Config X) ℂ} {e ε : ℝ}
  {q : Config X → ι} {A : ι → Matrix (Config X) (Config X) ℂ}
  {x : EuclideanSpace ℂ (Config X)} {w : κ → EuclideanSpace ℂ (Config X)}

/-- **A local decoder from a factorization.** Let the label projections and the unitary shifts
`A i`, supported in `S`, commute with `H`, and let the eigenspace of `H` at `e` be nonzero. Let the
unitary `U` map this eigenspace into the span `W` of an orthonormal family with at most `|ι|`
members, and let `‖U - B F‖ ≤ ε` with unitaries `B` supported in `K ⊇ S` and `F` supported outside
`S`. Then `W` has a coherent decoder supported in `K`, with the label group `ι` and the error
`ε`. -/
theorem hasDecoder_of_factor (hQ : ∀ a, Commute H (labelTest q a))
    (hA : ∀ i, Commute H (A i)) (hu : ∀ i, A i ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (hshift : ∀ i a, labelTest q (i * a) * A i = A i * labelTest q a)
    (hq : ∀ i, labelTest q i ∈ supportedOperators X S) (ha : ∀ i, A i ∈ supportedOperators X S)
    (hx : x ∈ groundSpace H e) (hne : x ≠ 0) (hw : Orthonormal ℂ w)
    (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hU : U ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (hm : groundSpace H e ≤ (Submodule.span ℂ (Set.range w)).comap (toEuclideanLin U))
    (hSK : S ⊆ K) (hb : B ∈ supportedOperators X K) (hf : F ∈ supportedOperators X Sᶜ)
    (hB : B ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (hF : F ∈ unitary (Matrix (Config X) (Config X) ℂ)) (he : ‖U - B * F‖ ≤ ε) :
    HasDecoder X ι (Submodule.span ℂ (Set.range w)) K ε := by
  obtain ⟨a, y, hy, hy1, hya⟩ := exists_definite_label hQ hx hne
  have hv := orthonormal_sector_orbit hu hshift hy1 hya
  have hspan := map_span_eq_of_card hU hv hw hcard
    (fun i ↦ hm (mem_groundSpace_apply_of_commute (hA i) hy))
  rw [Submodule.map_span, ← Set.range_comp] at hspan
  have hc (j) := commute_of_mem_supportedOperators_of_disjoint hf (ha j) disjoint_compl_left
  have hc' := commute_of_mem_supportedOperators_of_disjoint hf (hq a) disjoint_compl_left
  refine ⟨_, sectorRow q A B a, toEuclideanLin F y, hspan, fun i ↦ ?_,
    .of_approx hv ((norm_toEuclideanLin_of_unitary hF _).trans hy1) (sectorRow_isTP _ _ hu hB) hU he
      (sectorRow_apply hu hshift hB hc hc' hya)⟩
  exact mul_mem (supportedOperators_mono hSK (mul_mem (star_mem (ha i)) (hq (i * a)))) (star_mem hb)

end Local

end ManyBody.SpectralFlow

end
