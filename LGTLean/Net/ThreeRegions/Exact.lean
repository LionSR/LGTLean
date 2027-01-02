/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Supported
import LGTLean.Net.ThreeRegions.Obstruction

/-!
# The preparation bound for disjoint patches with exact path operators

Let `W` be a subspace of the Hilbert space of a finite system on a metric space of sites. A region
`S` is a patch of radius `r` (`Patch X g W r S`) if it contains regions `M`, `N`, `K` such that no
site is within `r` of all three, and there are unitaries `U₁` on `M`, `U₂` on `N` and a projection
`Q` on `K` with

    Q z = z,    U₂ z = U₁ z,    Q U₁ z = 0    for all z ∈ W.

The regions `M` and `N` may overlap. Let `A i`, `i ∈ I`, be patches of radius `t d` whose
neighborhoods of radius `t d` are pairwise disjoint. A channel without feedforward, of depth at
most `d` and with gates of range `t`, applied to a mixture of product states then has weight

    f ≤ (2/3) ^ |I|

on any subspace `Y ≤ W`. This is the case `ε = 0` of `ManyBody.ThreeRegions.Obstruction.bound`:
the operators of one patch commute exactly with everything in the others.

## Main definitions

* `ManyBody.ThreeRegions.Patch`.

## Main results

* `ManyBody.ThreeRegions.separated`: disjoint patches satisfy `Obstruction` with error zero.
* `ManyBody.ThreeRegions.patch_bound`: the bound on the weight.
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

/-- The region `S` contains regions `M`, `N`, `K`, with no site within `r` of all three, and there
are unitaries on `M` and `N` and a projection on `K` satisfying the identities `Q z = z`,
`U₂ z = U₁ z`, `Q U₁ z = 0` for all `z ∈ W`. -/
def Patch (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (g : ManyBody.SpectralFlow.Geometry V D m) (W : Submodule ℂ (EuclideanSpace ℂ (Config X)))
    (r : ℕ) (S : Finset V) : Prop :=
  ∃ M ⊆ S, ∃ N ⊆ S, ∃ K ⊆ S, Clear g r M N K ∧ Realizes X W M N K

/-- A patch stays a patch when the radius is decreased and the region enlarged. -/
theorem Patch.mono {s : ℕ} (h : Patch X g W r S) (hs : s ≤ r) (hK : S ⊆ K) :
    Patch X g W s K := by
  obtain ⟨M, hm, N, hn, T, ht, hc, hw⟩ := h
  exact ⟨M, hm.trans hK, N, hn.trans hK, T, ht.trans hK, hc.mono hs, hw⟩

/-- If the regions `A i` are patches of radius `r` and their `r`-neighborhoods are pairwise
disjoint, then `W` satisfies `Obstruction` with radius `r`, error `0` and some family of regions
indexed by the same set. -/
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

/-- **Exponential bound for disjoint patches.** Let `A i`, `i ∈ I`, be patches of radius `t d` for
the subspace `W`, with pairwise disjoint `t d`-neighborhoods. If a channel of depth at most `d`,
with gates of range `t` and no feedforward, applied to a normalized mixture of product states has
weight at least `f` on a subspace `Y ≤ W`, then `f ≤ (2/3) ^ |I|`. -/
theorem patch_bound [Fintype I] (hΓ : RangeBound Γ g t) (hY : Y ≤ W)
    (hp : ∀ i, Patch X g W (t * d) (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (reach g (t * d) (A i)) (reach g (t * d) (A j)))
    (h : Achieves Γ X Y f d) : f ≤ (2 / 3 : ℝ) ^ Fintype.card I := by
  obtain ⟨K, ho⟩ := separated hp hd
  simpa only [mul_zero, add_zero] using ho.bound le_rfl hΓ hY h

end ManyBody.ThreeRegions

end
