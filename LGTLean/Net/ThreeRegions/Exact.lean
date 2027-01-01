/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Supported
import LGTLean.Net.ThreeRegions.Obstruction

/-!
# From geometric separation to a channel bound

For each patch the two routes may overlap one another. Only their
common overlap must miss the measurement, after taking neighborhoods.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Visibility ManyBody.Visibility.Dilation
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type} [Fintype V] [DecidableEq V] {X F : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)
local notation "𝕋" => Config (fun i ↦ X i × F i)

variable {Γ : QuantumCircuit.Geometry V} {B : V → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {m d t : ℕ} {D : ℝ} {g : ManyBody.SpectralFlow.Geometry V D m}

local notation "𝔹" => Config B
local notation "ℰ" => EuclideanSpace ℂ 𝕋
local notation "𝒟" => Circuit Γ KrausGate B (fun i ↦ X i × F i)

variable {Y : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
  {ρ : Matrix (Config B) (Config B) ℂ} {b f : ℝ}

variable {I : Type*} {A : I → Finset V} {r : ℕ}

/-- A patch inside a given envelope with the local obstruction
visible up to radius `r`. -/
def Patch (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (g : ManyBody.SpectralFlow.Geometry V D m) (W : Submodule ℂ (EuclideanSpace ℂ (Config X)))
    (r : ℕ) (S : Finset V) : Prop :=
  ∃ M ⊆ S, ∃ N ⊆ S, ∃ K ⊆ S, Clear g r M N K ∧ Realizes X W M N K

theorem Patch.mono {s : ℕ} (h : Patch X g W r S) (hs : s ≤ r) (hK : S ⊆ K) :
    Patch X g W s K := by
  obtain ⟨M, hm, N, hn, T, ht, hc, hw⟩ := h
  exact ⟨M, hm.trans hK, N, hn.trans hK, T, ht.trans hK, hc.mono hs, hw⟩

theorem separated (hp : ∀ i, Patch X g W r (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (reach g r (A i)) (reach g r (A j))) :
    ∃ K : I → Finset V, Obstruction X g W r K 0 := by
  choose M hm N hn T ht hc hw using hp
  refine ⟨fun i ↦ reach g r (T i), fun i ↦ ?_⟩
  obtain ⟨p, hl, hv⟩ := hw i
  rw [mul_zero]
  refine ⟨p, hv, ⟨_, Subset.rfl, Near.exact hl.check⟩, ⟨_, _, hc i, ⟨_, Subset.rfl,
    Near.exact hl.first⟩, ⟨_, Subset.rfl, Near.exact hl.second⟩⟩, ?_⟩
  have avoid (O : Matrix 𝓧 𝓧 ℂ) (hO : O ∈ supportedOperators X (A i) ∧ ‖O‖ ≤ 1) :
      Avoids X g r (fun j ↦ reach g r (T j)) i 0 O := by
    rintro H hi ⟨j, hj⟩
    have hh : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    refine ⟨j, hj, A i, (hd i j hh).mono_right (reach_mono le_rfl (ht j)), ?_⟩
    rw [zero_div, zero_mul]
    exact Near.exact hO.1
  obtain ⟨ha, hb, hk, hf⟩ := hl.controls (hm i) (hn i) (ht i)
  exact ⟨avoid _ ha, avoid _ hb, avoid _ hk, avoid _ hf⟩

/-- **Exponential cost of a packing of exact patches.** -/
theorem patch_bound [Fintype I] (hΓ : RangeBound Γ g t) (hY : Y ≤ W)
    (hp : ∀ i, Patch X g W (t * d) (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (reach g (t * d) (A i)) (reach g (t * d) (A j)))
    (h : Achieves Γ X Y f d) : f ≤ (2 / 3 : ℝ) ^ Fintype.card I := by
  obtain ⟨K, ho⟩ := separated hp hd
  simpa only [mul_zero, add_zero] using ho.bound le_rfl hΓ hY h

end ManyBody.ThreeRegions

end
