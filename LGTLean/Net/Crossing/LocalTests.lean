/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.ManyTests
import LGTLean.Net.Crossing.PureBlock

/-!
# Crossing symmetries limit the overlap with locally pure states

Let `W` be a subspace of the Hilbert space of a finite system with sites `V`, and `B₀ i`, `i ∈ ι`,
pairwise disjoint regions. Suppose that for every `i` there are unitaries `A`, `B` commuting with
the projection onto `W` such that

* `A B = z B A` with `|1 - z| ≥ 1`;
* `A` and `B` are within `1/32` of contractions on regions that meet only inside `B₀ i`;
* in every nonempty finite set `J` of other indices there is a `j` such that `A` has commutator of
  norm at most `4^(-|J|) / 64` with every contraction on `B₀ j`, and likewise for `B`.

This is the structure `HasCrossings X W B₀`. An example is a topologically ordered subspace with
two string operators crossing in each region. If `x` is a unit vector fixed, for every `i`, by a
pinning projection of `B₀ i` (`ManyBody.Crossing.Pinned`; a vector that is a product between
`B₀ i` and the rest is an example), then for every unit vector `y ∈ W`

    |⟨x, y⟩|² ≤ dim W · (127/128) ^ (2 |ι|).

The pinning projections commute because the regions are disjoint, and each makes the compressions
of the two approximations commute, so `ManyBody.Crossing.Tests.HasWitnesses.overlap` applies.

## Main definitions

* `ManyBody.Crossing.Crosses`, `ManyBody.Crossing.Avoids`, `ManyBody.Crossing.HasCrossings`.

## Main results

* `ManyBody.Crossing.HasCrossings.overlap`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {ι : Type*}
variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S T : Finset V}
  {P U A B : Matrix (Config X) (Config X) ℂ}
  {R : Matrix (Config X) (Config X) ℂ} {B₀ : ι → Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}

/-- Two unitaries `A`, `B` that commute with `R`, commute with each other up to a factor `z` with
`|1 - z| ≥ 1`, and are within `1/32` of contractions supported on regions whose intersection lies
in `D`. -/
structure Crosses (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (R : Matrix (Config X) (Config X) ℂ) (D : Finset V)
    (A B : Matrix (Config X) (Config X) ℂ) : Prop where
  /-- `A` is unitary. -/
  left : A ∈ unitary (Matrix (Config X) (Config X) ℂ)
  /-- `B` is unitary. -/
  right : B ∈ unitary (Matrix (Config X) (Config X) ℂ)
  /-- `A` commutes with `R`. -/
  stable_left : Commute R A
  /-- `B` commutes with `R`. -/
  stable_right : Commute R B
  /-- `A B = z B A` with `|1 - z| ≥ 1`. -/
  phase : ∃ z : ℂ, 1 ≤ ‖1 - z‖ ∧ A * B = z • (B * A)
  /-- `A` and `B` are within `1/32` of contractions on regions `S` and `T` with `S ∩ T ⊆ D`. -/
  approx : ∃ S T, S ∩ T ⊆ D ∧
    (∃ Y ∈ supportedOperators X S, ‖Y‖ ≤ 1 ∧ ‖A - Y‖ ≤ 1 / 32) ∧
    (∃ Z ∈ supportedOperators X T, ‖Z‖ ≤ 1 ∧ ‖B - Z‖ ≤ 1 / 32)

/-- If `A`, `B` cross in `D` and `P` is a pinning projection for `D`, then the compressions of the
approximations by `P` commute, and `Witness R P A B` holds. -/
theorem Crosses.witness (h : Crosses X R D A B) (hp : IsPin X D P) : Witness R P A B := by
  obtain ⟨S, T, he, ⟨Y, hY, hy, h1⟩, Z, hZ, hz, h2⟩ := h.approx
  exact ⟨h.left, h.right, h.stable_left, h.stable_right, h.phase, Y, Z, hy, hz, h1, h2,
    hp.commute hY hZ he⟩

/-- Every nonempty finite set `J` of indices different from `i` contains a `j` such that
`‖[P, U]‖ ≤ 4^(-|J|) / 64` for all operators `P` on `B₀ j` of norm at most one. -/
def Avoids (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (B₀ : ι → Finset V) (i : ι) (U : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∀ J : Finset ι, i ∉ J → J.Nonempty → ∃ j ∈ J,
    ∀ P ∈ supportedOperators X (B₀ j), ‖P‖ ≤ 1 →
      ‖P * U - U * P‖ ≤ (1 / 4 : ℝ) ^ J.card / 64

/-- The regions `B₀ i` are pairwise disjoint, and for every `i` there are two unitaries that cross
in `B₀ i`, commute with the projection onto `W`, and nearly commute with operators on the other
regions in the sense of `Avoids`. -/
structure HasCrossings (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (B₀ : ι → Finset V) : Prop where
  /-- The regions are pairwise disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (B₀ i) (B₀ j)
  /-- In every region two symmetries of `W` cross, both satisfying `Avoids`. -/
  crosses : ∀ i, ∃ A B, Crosses X W.starProjectionMatrix (B₀ i) A B ∧
    Avoids X B₀ i A ∧ Avoids X B₀ i B

/-- If `U` satisfies `Avoids` and the projections `P j` are pinning for the regions `B₀ j`, then
`p.Decays U I` for every finite set `I` not containing `i`. -/
theorem Avoids.decays {p : Tests ι (Config X)} (hp : ∀ j, IsPin X (B₀ j) (p.P j))
    {i : ι} (h : Avoids X B₀ i U) {I : Finset ι} (hi : i ∉ I) : p.Decays U I := by
  intro J hJ hj
  obtain ⟨j, hj', h'⟩ := h J (fun h ↦ hi (hJ h)) hj
  exact ⟨j, hj', h' _ (hp j).mem (hp j).proj.norm_le⟩

/-- Let `HasCrossings X W B₀` with a finite index set `ι`. If `x` is a unit vector fixed by a
pinning projection of every region `B₀ i`, and `y ∈ W` is a unit vector, then
`|⟨x, y⟩|² ≤ dim W · (σ²) ^ |ι|` with `σ = 127/128`. -/
theorem HasCrossings.overlap [Fintype ι] (h : HasCrossings X W B₀)
    {x y : EuclideanSpace ℂ (Config X)} (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hp : ∀ i, Pinned X (B₀ i) x.ofLp) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * (survival ^ 2) ^ Fintype.card ι := by
  choose P hP hfix using hp
  let p : Tests ι (Config X) :=
    ⟨P, fun i ↦ (hP i).proj, fun i j ↦ by
      by_cases he : i = j
      · rw [he]
      exact commute_of_mem_supportedOperators_of_disjoint (hP i).mem (hP j).mem
        (h.disjoint i j he)⟩
  have hw : p.HasWitnesses W.starProjectionMatrix := by
    intro i
    obtain ⟨A, B, hc, ha, hb⟩ := h.crosses i
    exact ⟨A, B, hc.witness (hP i), fun I hi ↦
      ⟨ha.decays (p := p) hP hi, hb.decays (p := p) hP hi⟩⟩
  simpa only [card_univ] using hw.overlap univ hx hy hy'
    (fun i _ ↦ WithLp.ofLp_injective 2 (hfix i))

end ManyBody.Crossing

end
