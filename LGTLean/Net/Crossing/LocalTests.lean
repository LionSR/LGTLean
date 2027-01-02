/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.ManyTests
import LGTLean.Net.Crossing.PureBlock

/-!
# A geometric obstruction to local purity

A pair of symmetries crossing inside each of several disjoint blocks
makes the joint probability of pure local outcomes exponentially small.
It suffices to find one well-separated block in each group of candidates.

This belongs with the finite-dimensional subspace tools in QICLean.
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

/-- Two symmetries with nontrivial phase and local approximations whose
supports intersect only in the indicated block. -/
structure Crosses (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (R : Matrix (Config X) (Config X) ℂ) (D : Finset V)
    (A B : Matrix (Config X) (Config X) ℂ) : Prop where
  left : A ∈ unitary (Matrix (Config X) (Config X) ℂ)
  right : B ∈ unitary (Matrix (Config X) (Config X) ℂ)
  stable_left : Commute R A
  stable_right : Commute R B
  phase : ∃ z : ℂ, 1 ≤ ‖1 - z‖ ∧ A * B = z • (B * A)
  approx : ∃ S T, S ∩ T ⊆ D ∧
    (∃ Y ∈ supportedOperators X S, ‖Y‖ ≤ 1 ∧ ‖A - Y‖ ≤ 1 / 32) ∧
    (∃ Z ∈ supportedOperators X T, ‖Z‖ ≤ 1 ∧ ‖B - Z‖ ≤ 1 / 32)

theorem Crosses.witness (h : Crosses X R D A B) (hp : IsPin X D P) : Witness R P A B := by
  obtain ⟨S, T, he, ⟨Y, hY, hy, h1⟩, Z, hZ, hz, h2⟩ := h.approx
  exact ⟨h.left, h.right, h.stable_left, h.stable_right, h.phase, Y, Z, hy, hz, h1, h2,
    hp.commute hY hZ he⟩

/-- Decay assessed by testing arbitrary contractions on the other blocks. -/
def Avoids (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (B₀ : ι → Finset V) (i : ι) (U : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∀ J : Finset ι, i ∉ J → J.Nonempty → ∃ j ∈ J,
    ∀ P ∈ supportedOperators X (B₀ j), ‖P‖ ≤ 1 →
      ‖P * U - U * P‖ ≤ (1 / 4 : ℝ) ^ J.card / 64

/-- A disjoint family of blocks, each admitting a crossing whose two
symmetries have rapidly decaying action on the rest. -/
structure HasCrossings (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (B₀ : ι → Finset V) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (B₀ i) (B₀ j)
  crosses : ∀ i, ∃ A B, Crosses X W.starProjectionMatrix (B₀ i) A B ∧
    Avoids X B₀ i A ∧ Avoids X B₀ i B

theorem Avoids.decays {p : Tests ι (Config X)} (hp : ∀ j, IsPin X (B₀ j) (p.P j))
    {i : ι} (h : Avoids X B₀ i U) {I : Finset ι} (hi : i ∉ I) : p.Decays U I := by
  intro J hJ hj
  obtain ⟨j, hj', h'⟩ := h J (fun h ↦ hi (hJ h)) hj
  exact ⟨j, hj', h' _ (hp j).mem (hp j).proj.norm_le⟩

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
