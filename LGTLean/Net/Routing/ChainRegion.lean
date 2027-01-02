/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Supported
import LGTLean.Net.Routing.Scan

/-!
# Regional support certificates for parallel operations

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {S : Finset V}

theorem local_stream {J : Type} (hΓ : HasBlocks Γ (Pair A)) (T : Finset J) (s t : J → V)
    (f : J → G → G → G) (hs : Set.InjOn s T) (ht : Set.InjOn t T)
    (ha : ∀ i ∈ T, A (t i) (s i))
    (ho : ∀ i ∈ T, ∀ j ∈ T, s i ≠ t j)
    (hf : ∀ i ∈ T, ∀ x, Function.Injective (f i x))
    (hR : ∀ i ∈ T, s i ∈ S ∧ t i ∈ S) :
    ∃ F : Config 𝕏 → Config 𝕏, Localized Γ S 1 T.card F ∧
      (∀ x i, i ∈ T → F x (t i) = f i (x (s i)) (x (t i))) ∧
      ∀ x v, (∀ i ∈ T, v ≠ t i) → F x v = x v := by
  obtain ⟨F, hc, he, hk⟩ := stream (d := 1) hΓ T s t (fun _ ↦ 0) f hs ht ha
    (fun _ _ ↦ by decide) (fun i hi j hj h ↦ (ho i hi j hj h).elim) hf
  refine ⟨F, hc.localize ?_ ?_, he, hk⟩
  · exact fun v hv x ↦ hk x v fun i hi h ↦ hv (h.symm ▸ (hR i hi).2)
  intro v hv x y eq
  by_cases hh : ∀ i ∈ T, v ≠ t i
  · rw [hk x _ hh, hk y _ hh, eq v hv]
  push Not at hh
  obtain ⟨i, hi, rfl⟩ := hh
  rw [he x i hi, he y i hi, eq _ hv, eq _ (hR i hi).1]

theorem Chain.Fits.localized {a : I → ℕ → V} (hfit : Chain.Fits a n k A)
    (hΓ : HasBlocks Γ (Pair A)) (D : Chain.Difference G) (B : I → G → G)
    (hR : ∀ i j, j ≤ n → a i j ∈ S) :
    ∃ F : Config 𝕏 → Config 𝕏,
      Localized Γ S (Chain.depth n k) (Fintype.card I * Chain.work n k) F ∧
      Chain.Writes a (range n) (D.edge B) F := by
  obtain ⟨F, hc, he⟩ := hfit.scan hΓ D B
  refine ⟨F, hc.localize ?_ ?_, he⟩
  · exact fun v hv x ↦ he.keep x v fun i j hj h ↦ hv (h.symm ▸ hR i _ (mem_range.1 hj))
  intro v hv x y eq
  by_cases hh : ∀ i j, j ∈ range n → v ≠ a i (j + 1)
  · rw [he.keep x _ hh, he.keep y _ hh, eq v hv]
  push Not at hh
  obtain ⟨i, j, hj, rfl⟩ := hh
  rw [he.set x i j hj, he.set y i j hj, eq _ hv, eq _ (hR _ _ (mem_range.1 hj).le)]

end ManyBody.Reversible

end
