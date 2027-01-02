/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Pullback
import LGTLean.Net.ThreeRegions.Amplify

/-!
# Conditions on the output system alone

Each physical witness must have empty triple intersection after
propagation and small tails on the other tests. These estimates do
not mention any input alphabet or dilation.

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

/-- An approximant that pulls back inside the given region. -/
def Inside (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (g : ManyBody.SpectralFlow.Geometry V D m) (r : ℕ) (K : Finset V)
    (O : Matrix (Config X) (Config X) ℂ) (ε : ℝ) : Prop :=
  ∃ S, reach g r S ⊆ K ∧ Near X S O ε

/-- In every group of other tests one can be avoided by an
approximant with small error even after propagation by `r`. -/
def Avoids (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (g : ManyBody.SpectralFlow.Geometry V D m) (r : ℕ) (A : I → Finset V)
    (i : I) (ε : ℝ) (O : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∀ H : Finset I, i ∉ H → H.Nonempty → ∃ j ∈ H, ∃ S,
    Disjoint (reach g r S) (A j) ∧ Near X S O (ε / 2 * (1 / 4) ^ H.card)

/-- A sufficient physical criterion for exponential suppression of
the weight in the subspace. The measurement area at input is `A i`. -/
def Obstruction (X : V → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (g : ManyBody.SpectralFlow.Geometry V D m) (W : Submodule ℂ (EuclideanSpace ℂ (Config X)))
    (r : ℕ) (A : I → Finset V) (ε : ℝ) : Prop :=
  ∀ i, ∃ p : Paths (Config X), (∀ z ∈ W, p.Valid z) ∧ Inside X g r (A i) p.check (2 * ε) ∧
    (∃ M N, Disjoint (M ∩ N) (A i) ∧ Inside X g r M p.first (2 * ε) ∧
      Inside X g r N p.second (2 * ε)) ∧ p.Controls (Avoids X g r A i ε)

theorem Obstruction.packing (ho : Obstruction X g W (t * d) A ε) (hΓ : RangeBound Γ g t)
    (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hb : c.IsUnbranched) (hd : c.depth ≤ d) (p : c.Index) (a : 𝔹) {v : ℰ}
    (hv : ∀ k, slice (pair X F) v k ∈ W) :
    Packing A a (toEuclideanLin (c.kraus KrausGate.ev p)ᴴ v) ε := by
  intro i
  obtain ⟨P, hw, hc, ⟨M, N, hmn, hm, hn⟩, ha⟩ := ho i
  have hl (O : Matrix 𝓧 𝓧 ℂ) (K : Finset V) (hh : Inside X g (t * d) K O (2 * ε)) :
      Near B K (observe c h p O) (2 * ε) := by
    obtain ⟨S, hs, he⟩ := hh
    exact (observe_near hΓ _ h hb hd p he).mono hs
  refine ⟨P.map (observe c h p), observe_valid c h p P (fun k ↦ hw _ (hv k)),
    ⟨hl _ _ hc, M, N, hmn, hl _ _ hm, hl _ _ hn⟩, Paths.map_controls ha (observe c h p) ?_⟩
  intro O hO
  apply Remote.of_near
  intro H hi hH
  obtain ⟨j, hj, S, hs, he⟩ := hO H hi hH
  exact ⟨j, hj, _, hs, observe_near hΓ _ h hb hd p he⟩

end ManyBody.ThreeRegions

end
