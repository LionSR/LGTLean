/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Conjugation
import LGTLean.Net.ThreeRegions.Backward
import LGTLean.Net.Visibility.Dilation.Unitary

/-!
# Pulling a physical measurement to the input of a dilation

Extension by a local identity preserves support. Changing local
dimensions in a layer and discarding arbitrarily many registers
at the output cost no factor in the operator norm.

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

theorem extend_mem {O : Matrix 𝓧 𝓧 ℂ} (h : O ∈ supportedOperators X S) :
    extend (pair X F) O ∈ supportedOperators (fun i ↦ X i × F i) S := by
  have he := reindex_kronecker_mem_supportedOperators h (one_mem (supportedOperators F S))
  rw [Finset.union_self] at he
  exact he

/-- Pull back along the unitary dilation, retaining the environment. -/
def observe (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary) (p : c.Index) :
    Matrix 𝓧 𝓧 ℂ →⋆ₐ[ℂ] Matrix 𝔹 𝔹 ℂ :=
  (pull _ (isometry c h p) (coisometry c h p)).comp (extend (pair X F))

theorem observe_mem (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hb : c.IsUnbranched) (p : c.Index) {O : Matrix 𝓧 𝓧 ℂ} (hO : O ∈ supportedOperators X S) :
    observe c h p O ∈ supportedOperators B (c.lightCone S) := by
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (h.mono fun _ k ↦ k.1)
  have he := c.dual_mem_supportedOperators_lightCone KrausGate.ev hb
    (h.mono fun _ k ↦ k.isTP) (extend_mem (F := F) hO)
  rw [Circuit.dual_eq_of_subsingleton _ _ p] at he
  exact he

theorem observe_near (hΓ : RangeBound Γ g t) (c : 𝒟)
    (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hb : c.IsUnbranched) (hd : c.depth ≤ d) (p : c.Index)
    {O : Matrix 𝓧 𝓧 ℂ} (hO : Near X S O ε) :
    Near B (reach g (t * d) S) (observe c h p O) ε := by
  obtain ⟨A, ha, he⟩ := hO
  refine ⟨observe c h p A, supportedOperators_mono ((backward_range hΓ c S).trans
    (reach_mono (Nat.mul_le_mul_left _ hd) Subset.rfl)) (observe_mem _ h hb _ ha), ?_⟩
  rw [← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans he

theorem observe_valid (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (p : c.Index) (P : Paths 𝓧) {v : ℰ} (hv : ∀ r, P.Valid (slice (pair X F) v r)) :
    (P.map (observe c h p)).Valid (toEuclideanLin (c.kraus KrausGate.ev p)ᴴ v) :=
  (Paths.Valid.extend hv).pullback (isometry c h p) (coisometry c h p)

end ManyBody.ThreeRegions

end
