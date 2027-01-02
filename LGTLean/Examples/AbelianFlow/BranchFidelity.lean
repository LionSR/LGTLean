/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Coverage
import LGTLean.Examples.AbelianFlow.CircuitSupport

/-!
# States produced along one branch of an adaptive circuit

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`. A vector `u` is pinned on a set `D` of links (`Pinned X D u`) if
`P u = u` for a projection `P` supported in `D` such that, for every operator `A` supported in `S`,
`P A P = Y P` with some `Y` supported in `S \ D`. This holds if `u` is a product of a vector on `D`
and one on the complement.

`PureExcept u r n` says that `u` is pinned on the ball of radius `r` about every link, with at most
`n` exceptions. In an adaptive circuit the later gates may depend on earlier measurement outcomes. A
branch is a sequence `z` of outcomes, and it acts by the Kraus operator `c.kraus ev z`. Applied to a
vector `w`, it gives a multiple of a vector `u`. If `w` is a product across the boundary of every
ball except those about the links of a set `E`, then `PureExcept u r n` holds with
`n = |E| + (number of balls cut by a gate of the branch)`.

Let `HasDressedCode W a b J h g M`, `r ≥ testRadius (g / 4) M`, and let `u`, `v ∈ W` be unit vectors
with `PureExcept u r n`. If `x ≥ 0` and `n + packingCost (g / 4) M r * L x ≤ 2 L ^ 2`, then
`|⟨u, v⟩| ^ 2 ≤ crossingLoss |G| x`. If `|⟨u, v⟩| ^ 2 ≥ F > 0`, then
`2 L ^ 2 < n + purityBudget |G| (g / 4) M r F * L`: nearly all of the `2 L ^ 2` balls must be cut.
The probability of the branch does not enter.

## Main definitions

* `LGT.AbelianFields.PureExcept`: a state pinned on all balls with a bounded number of exceptions.

## Main results

* `LGT.AbelianFields.pureExcept_branch`, `LGT.AbelianFields.pureExcept_product_branch`: the output
  of a branch.
* `LGT.AbelianFields.PureExcept.overlap`, `LGT.AbelianFields.PureExcept.necessary`: the bounds.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality Crossing QuantumCircuit.Cut

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M s x : ℝ} {p r n t : ℕ} {I : Finset (TorusLink L L)}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

variable {Γ : QuantumCircuit.Geometry (TorusLink L L)}
  {K : Finset (TorusLink L L) → (TorusLink L L → Type) → (TorusLink L L → Type) → Type 1}
  [QuantumCircuit.GateFamily K] {X : TorusLink L L → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {u v : EuclideanSpace ℂ (TorusLink L L → G)} {F : ℝ}
  {w : Config X → ℂ} {E : Finset (TorusLink L L)}

/-- The state `u` is pinned on the ball of radius `r` about every link outside a set of at most `n`
links. -/
def PureExcept (u : 𝓚) (r n : ℕ) : Prop :=
  ∃ S : Finset (TorusLink L L), S.card ≤ n ∧
    ∀ o ∉ S, Pinned (fun _ ↦ G) (testBlock L r o) u.ofLp

omit [CommGroup G] in
/-- The bound `n` on the number of exceptions may be increased. -/
theorem PureExcept.mono {n' : ℕ} (hu : PureExcept u r n) (h : n ≤ n') :
    PureExcept u r n' := by
  obtain ⟨S, hs, he⟩ := hu
  exact ⟨S, hs.trans h, he⟩

/-- Let `u` be a multiple of the vector obtained from `w` along the branch `z` of an adaptive
circuit, where `w` is a product across the boundary of the ball of radius `r` about every link
outside `E`. Then `u` is pinned on all balls of radius `r`, with at most `|E|` plus the number of
balls cut by the gates of the branch as exceptions. -/
theorem pureExcept_branch (ev : QuantumCircuit.Interpretation K)
    (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G)) (z : c.Index) (a : ℂ)
    (hu : u.ofLp = a • (c.kraus ev z *ᵥ w))
    (hE : ∀ o ∉ E, Factors X (testBlock L r o) w) :
    PureExcept u r (E.card + (covered (testBlock L r) c z).card) := by
  refine ⟨E ∪ covered (testBlock L r) c z, card_union_le _ _, fun o ho ↦ ?_⟩
  rw [hu]
  exact pinned_branch ev c z (fun h ↦ ho (mem_union_right E h))
    (hE o (fun h ↦ ho (mem_union_left _ h))) a

/-- For a product input the exceptions are at most as many as the balls cut by the gates of the
branch. -/
theorem pureExcept_product_branch (ev : QuantumCircuit.Interpretation K)
    (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G)) (z : c.Index) (a : ℂ)
    (f : ∀ i, X i → ℂ) (hu : u.ofLp = a • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (r : ℕ) :
    PureExcept u r (covered (testBlock L r) c z).card := by
  simpa only [card_empty, zero_add] using pureExcept_branch ev c z a hu
    (E := ∅) (r := r) (fun _ _ ↦ factors_product _ _)

variable [Nontrivial G]

/-- **Overlap of a state pinned on most balls.** Let `G` be nontrivial,
`HasDressedCode W a b J h g M`, `r ≥ testRadius (g / 4) M`, `x ≥ 0` and
`n + packingCost (g / 4) M r * L * x ≤ 2 L ^ 2`. If the unit vector `u` satisfies
`PureExcept u r n`, then `|⟨u, v⟩| ^ 2 ≤ crossingLoss |G| x` for every unit vector `v ∈ W`. -/
theorem PureExcept.overlap (hP : PureExcept u r n) (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hx : 0 ≤ x)
    (hc : (n : ℝ) + packingCost (g / 4) M r * (L : ℝ) * x ≤ 2 * (L : ℝ) ^ 2)
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ crossingLoss (Fintype.card G) x := by
  obtain ⟨S, hS, he⟩ := hP
  refine H.purity hr hx (I := Sᶜ) ?_ hu hv hv' (fun o ho ↦ he o (mem_compl.1 ho))
  have hh : (S.card : ℝ) + (Sᶜ.card : ℝ) = 2 * (L : ℝ) ^ 2 := by
    exact_mod_cast (card_add_card_compl S).trans (link_card L)
  linarith only [hh, hc, show (S.card : ℝ) ≤ n from Nat.cast_le.2 hS]

/-- **Nearly all balls must be exceptional.** Let `G` be nontrivial, `HasDressedCode W a b J h g M`
and `r ≥ testRadius (g / 4) M`. If the unit vector `u` satisfies `PureExcept u r n` and
`|⟨u, v⟩| ^ 2 ≥ F > 0` for some unit vector `v ∈ W`, then
`2 L ^ 2 < n + purityBudget |G| (g / 4) M r F * L`. -/
theorem PureExcept.necessary (hP : PureExcept u r n) (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (hF : 0 < F) (he : F ≤ ‖⟪u, v⟫_ℂ‖ ^ 2) :
    2 * L ^ 2 < n + purityBudget (Fintype.card G) (g / 4) M r F * L := by
  obtain ⟨S, hS, ht⟩ := hP
  have h1 := H.few_pure hr hu hv hv' hF he (I := Sᶜ) (fun o ho ↦ ht o (mem_compl.1 ho))
  rw [← link_card, ← card_add_card_compl S]
  exact Nat.add_lt_add_of_le_of_lt hS h1

end LGT.AbelianFields

end
