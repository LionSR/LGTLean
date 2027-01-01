/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OperatorNetwork
import TNLean.Network.DependentBond.DependentDiagonalContraction

/-!
# Operators that are tensor networks, as networks of TNLean

`ManyBody.HasOperatorNetwork inc d ρ` (`LGTLean/Net/OperatorNetwork.lean`) is stated without TNLean,
for any relation between sites and bonds. Let the bonds be the edges of a graph, with the ends
`tail b` and `head b`. Then such a `ρ` is the contraction of a network of TNLean
(`TNLean.Network.DependentBondNetwork.network`) on this graph, with the pairs of states of a site as
physical index, the same bond dimensions and the identity on the edges
(`ManyBody.HasOperatorNetwork.exists_network`).
-/

open TNLean.Network.DependentBondNetwork

noncomputable section

namespace ManyBody

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B] {X Y : S → Type*}
  {tail head : B → S} {d : B → ℕ}

open Classical in
/-- The labels of all bonds from those at a site, with arbitrary labels elsewhere. -/
def extendLabels (h : ∀ b, Nonempty (Fin (d b))) (s : S)
    (η : LocalConfig tail head (fun b ↦ Fin (d b)) s) (b : B) : Fin (d b) :=
  if h₁ : endpointVertex tail head (b, true) = s then η ⟨(b, true), h₁⟩
  else if h₂ : endpointVertex tail head (b, false) = s then η ⟨(b, false), h₂⟩
  else (h b).some

/-- **An operator that is a tensor network on a graph is a network of TNLean**, with the same bond
dimensions and the identity on the edges. -/
theorem HasOperatorNetwork.exists_network {ρ : Matrix (∀ s, X s) (∀ s, Y s) ℂ}
    (h : HasOperatorNetwork (fun s b ↦ tail b = s ∨ head b = s) d ρ) :
    ∃ A : (s : S) → LocalConfig tail head (fun b ↦ Fin (d b)) s → X s × Y s → ℂ,
      ∀ u v, ρ u v =
        network tail head (fun b ↦ Fin (d b)) A (fun _ ↦ 1) fun s ↦ (u s, v s) := by
  classical
  obtain ⟨A, hA, hρ⟩ := h
  by_cases hd : ∀ b, Nonempty (Fin (d b))
  · refine ⟨fun s η x ↦ A s (extendLabels hd s η) x.1 x.2, fun u v ↦ ?_⟩
    rw [hρ]
    symm
    refine (sum_identityWeight_mul (fun b ↦ Fin (d b)) _).trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_)
    refine congrFun (congrFun (hA s _ _ fun b hb ↦ ?_) _) _
    unfold extendLabels
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · exact (hb.elim h₂ h₁).elim
  · refine ⟨fun _ _ _ ↦ 0, fun u v ↦ ?_⟩
    push Not at hd
    obtain ⟨b, hb⟩ := hd
    rw [hρ]
    have h1 : IsEmpty ((b : B) → Fin (d b)) := ⟨fun i ↦ hb.false (i b)⟩
    have h2 : IsEmpty (EndpointConfig fun b ↦ Fin (d b)) := ⟨fun i ↦ hb.false (i (b, true))⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (Finset.sum_of_isEmpty _).symm

end ManyBody

end
