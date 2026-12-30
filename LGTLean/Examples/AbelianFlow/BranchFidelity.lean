/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Coverage
import LGTLean.Examples.AbelianFlow.CircuitSupport

/-!
# A test of purity for a branch of an adaptive circuit

In each region crossing no chosen gate we may retain the factorization
of the input state. Allow a separate budget of exceptional centres for
already entangled inputs. No assumption on the probability of the
selected outcome enters any bound.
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

/-- At most n centres fail to have a pinning test at this radius. -/
def PureExcept (u : 𝓚) (r n : ℕ) : Prop :=
  ∃ S : Finset (TorusLink L L), S.card ≤ n ∧
    ∀ o ∉ S, Pinned (fun _ ↦ G) (testBlock L r o) u.ofLp

omit [CommGroup G] in
theorem PureExcept.mono {n' : ℕ} (hu : PureExcept u r n) (h : n ≤ n') :
    PureExcept u r n' := by
  obtain ⟨S, hs, he⟩ := hu
  exact ⟨S, hs.trans h, he⟩

theorem pureExcept_branch (ev : QuantumCircuit.Interpretation K)
    (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G)) (z : c.Index) (a : ℂ)
    (hu : u.ofLp = a • (c.kraus ev z *ᵥ w))
    (hE : ∀ o ∉ E, Factors X (testBlock L r o) w) :
    PureExcept u r (E.card + (covered (testBlock L r) c z).card) := by
  refine ⟨E ∪ covered (testBlock L r) c z, card_union_le _ _, fun o ho ↦ ?_⟩
  rw [hu]
  exact pinned_branch ev c z (fun h ↦ ho (mem_union_right E h))
    (hE o (fun h ↦ ho (mem_union_left _ h))) a

theorem pureExcept_product_branch (ev : QuantumCircuit.Interpretation K)
    (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G)) (z : c.Index) (a : ℂ)
    (f : ∀ i, X i → ℂ) (hu : u.ofLp = a • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i))) (r : ℕ) :
    PureExcept u r (covered (testBlock L r) c z).card := by
  simpa only [card_empty, zero_add] using pureExcept_branch ev c z a hu
    (E := ∅) (r := r) (fun _ _ ↦ factors_product _ _)

variable [Nontrivial G]

/-- **Fidelity loss at finite volume.** Choose x as large as allowed by the
available centres. For instance a fixed density of centres permits x linear in L. -/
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

/-- **Almost all centres must be affected** at every fixed positive
squared overlap. The deficit term is linear in the side length. -/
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
