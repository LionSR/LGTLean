/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Family

/-!
# Path operators with exact supports

Let `W` be a subspace of the Hilbert space of a finite system. `Realizes X W M N K` says that
there are unitaries `U₁` on the region `M`, `U₂` on the region `N` and an orthogonal projection
`Q` on the region `K`, exactly supported there, with

    Q z = z,    U₂ z = U₁ z,    Q U₁ z = 0    for all z ∈ W.

`Clear g r M N K` says that no site is within distance `r` of all three regions. These two
conditions are the exact version of `ManyBody.ThreeRegions.Obstruction` for one region; they can
be verified in models with commuting terms. If one region `S` contains `M`, `N` and `K`, then
`U₁`, `U₂`, `Q` and `Q U₁` are contractions on `S`, and commute with everything disjoint from `S`.

## Main definitions

* `ManyBody.ThreeRegions.Localized`, `ManyBody.ThreeRegions.Realizes`,
  `ManyBody.ThreeRegions.Clear`.

## Main results

* `ManyBody.ThreeRegions.Localized.controls`: the four operators are contractions on `S`.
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

/-- The two unitaries of `p` act on the regions `M` and `N`, and the projection on the region
`K`. -/
structure Localized (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : Paths (Config X)) (M N K : Finset V) : Prop where
  /-- The first unitary acts on `M`. -/
  first : p.first ∈ supportedOperators X M
  /-- The second unitary acts on `N`. -/
  second : p.second ∈ supportedOperators X N
  /-- The projection acts on `K`. -/
  check : p.check ∈ supportedOperators X K

/-- There are unitaries on `M` and `N` and a projection on `K` satisfying the three identities of
`Paths.Valid` at every vector of the subspace `W`. -/
def Realizes (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (M N K : Finset V) : Prop :=
  ∃ p : Paths (Config X), Localized X p M N K ∧ ∀ z ∈ W, p.Valid z

variable {M N : Finset V} {p : Paths (Config X)}

/-- A unitary matrix has operator norm at most one. -/
theorem unitary_le {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (h : U ∈ unitary _) : ‖U‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self U
  rw [show Uᴴ * U = 1 from h.1] at he
  have h1 : IsStarProjection (1 : Matrix n n ℂ) := .one _
  nlinarith [h1.norm_le]

/-- If `M`, `N`, `K` are contained in `S`, the operators `U₁`, `U₂`, `Q` and `Q U₁` act on `S` and
have norm at most one. -/
theorem Localized.controls (hl : Localized X p M N K)
    (hm : M ⊆ S) (hn : N ⊆ S) (hk : K ⊆ S) :
    p.Controls (fun O ↦ O ∈ supportedOperators X S ∧ ‖O‖ ≤ 1) := by
  have ha := supportedOperators_mono hm hl.first
  have hb := supportedOperators_mono hn hl.second
  have hc := supportedOperators_mono hk hl.check
  have hu := unitary_le p.left
  have hv := p.measurement.norm_le
  exact ⟨⟨ha, hu⟩, ⟨hb, unitary_le p.right⟩, ⟨hc, hv⟩,
    (supportedOperators X S).mul_mem hc ha, (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hv)⟩

/-- No site is within distance `r` of each of the regions `M`, `N` and `K`. -/
def Clear (g : ManyBody.SpectralFlow.Geometry V D m) (r : ℕ) (M N K : Finset V) :=
  Disjoint (reach g r M ∩ reach g r N) (reach g r K)

/-- The condition `Clear` persists when the radius is decreased. -/
theorem Clear.mono {s : ℕ} (h : Clear g r M N K) (hs : s ≤ r) : Clear g s M N K :=
  Disjoint.mono (inter_subset_inter (reach_mono hs Subset.rfl) (reach_mono hs Subset.rfl))
    (reach_mono hs Subset.rfl) h

end ManyBody.ThreeRegions

end
