/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Scan

/-!
# Recognizing a chain computation

Check the result once per target and prove that every other wire is
idle. This avoids building an explicit global inverse address map.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible.Chain

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {a : I → ℕ → V} {m : I → ℕ} {T : I → Finset ℕ}
  {F H K : Config (fun _ : V ↦ G) →
  Config (fun _ : V ↦ G)} {f : I → ℕ → G → G → G}

theorem Segments.refine_cost (hfit : Segments a m k A) (hn : ∀ i, m i ≤ n)
    (hΓ : HasBlocks Γ (Pair A))
    (D : Difference G) (B : I → G → G)
    (hs : ∀ x i j, j < m i →
      F x (a i (j + 1)) = D.edge B i j (x (a i j)) (x (a i (j + 1))))
    (hk : ∀ x v, (∀ i j, j < m i → v ≠ a i (j + 1)) → F x v = x v) :
    Costed Γ (depth n k) (∑ i, work (m i) k) F := by
  obtain ⟨H, hc, he⟩ := hfit.parallel hn hΓ D B
  suffices h : H = F by rwa [h] at hc
  funext x v
  by_cases h : ∀ i j, j < m i → v ≠ a i (j + 1)
  · rw [he.keep x v (fun i j hj ↦ h i j (mem_range.1 hj)), hk x v h]
  push Not at h
  obtain ⟨i, j, hj, rfl⟩ := h
  rw [he.set _ _ _ (mem_range.2 hj), hs _ _ _ hj]

theorem Fits.cost (hfit : Fits a n k A) (hΓ : HasBlocks Γ (Pair A))
    (D : Difference G) (B : I → G → G)
    (hs : ∀ x i j, j < n →
      F x (a i (j + 1)) = D.edge B i j (x (a i j)) (x (a i (j + 1))))
    (hk : ∀ x v, (∀ i j, j < n → v ≠ a i (j + 1)) → F x v = x v) :
    Costed Γ (depth n k) (Fintype.card I * work n k) F := by
  simpa only [sum_const, card_univ, smul_eq_mul] using
    hfit.refine_cost (n := n) (fun _ ↦ le_rfl) hΓ D B (F := F) hs hk

end ManyBody.Reversible.Chain

end
