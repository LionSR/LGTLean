/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Conjugation
import LGTLean.Net.ThreeRegions.Backward
import LGTLean.Net.Visibility.Dilation.Unitary

/-!
# Observables on the output of a unitary circuit, pulled back to its input

Let `c` be a circuit from a system with local spaces `B v` to one with local spaces `X v ⊗ F v`,
all of whose gates are unitary. The factor `X` is the physical output and `F` a register that is
later discarded. Such a circuit has one branch `p`, whose matrix `W` is unitary, although the
local dimensions may change from layer to layer. An observable `O` of the physical output is
pulled back to the input by

    observe c h p : O ↦ W* (O ⊗ 1) W,

a unital star algebra homomorphism, hence contractive. The dimensions of `F` and `B` enter none of
the estimates.

If `O` is within `ε` of an operator on a region `S`, the circuit has depth at most `d`, and each
gate acts on a set of diameter at most `t`, then the pulled back operator is within `ε` of an
operator on the neighborhood of `S` of radius `t d`. If two unitaries and a projection satisfy the
identities of `ManyBody.ThreeRegions.Paths.Valid` on every slice of a vector `v` of the output
along `F`, their pullbacks satisfy them at `W* v`.

## Main definitions

* `ManyBody.ThreeRegions.observe`: the pullback of observables.

## Main results

* `ManyBody.ThreeRegions.observe_mem`: the pullback of an operator on `S` acts on the backward
  light cone of `S`.
* `ManyBody.ThreeRegions.observe_near`: the approximate form, with a metric neighborhood.
* `ManyBody.ThreeRegions.observe_valid`: the identities for the pulled back operators.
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

/-- If `O` acts on the region `S` of the system `X`, then `O ⊗ 1` acts on the same region of the
system with local spaces `X v ⊗ F v`. -/
theorem extend_mem {O : Matrix 𝓧 𝓧 ℂ} (h : O ∈ supportedOperators X S) :
    extend (pair X F) O ∈ supportedOperators (fun i ↦ X i × F i) S := by
  have he := reindex_kronecker_mem_supportedOperators h (one_mem (supportedOperators F S))
  rw [Finset.union_self] at he
  exact he

/-- The homomorphism `O ↦ W* (O ⊗ 1) W`, where `W` is the unitary matrix of the branch `p` of a
circuit `c` of unitary gates from the system `B` to the system `X ⊗ F`. -/
def observe (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary) (p : c.Index) :
    Matrix 𝓧 𝓧 ℂ →⋆ₐ[ℂ] Matrix 𝔹 𝔹 ℂ :=
  (pull _ (isometry c h p) (coisometry c h p)).comp (extend (pair X F))

/-- For an unbranched circuit of unitary gates, the pullback of an operator on `S` acts on the
backward light cone of `S`. -/
theorem observe_mem (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hb : c.IsUnbranched) (p : c.Index) {O : Matrix 𝓧 𝓧 ℂ} (hO : O ∈ supportedOperators X S) :
    observe c h p O ∈ supportedOperators B (c.lightCone S) := by
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (h.mono fun _ k ↦ k.1)
  have he := c.dual_mem_supportedOperators_lightCone KrausGate.ev hb
    (h.mono fun _ k ↦ k.isTP) (extend_mem (F := F) hO)
  rw [Circuit.dual_eq_of_subsingleton _ _ p] at he
  exact he

/-- Let the gates act on sets of diameter at most `t` and the circuit be unbranched of depth at
most `d`. If `O` is within `ε` of an operator on `S`, its pullback is within `ε` of an operator on
the neighborhood of `S` of radius `t d`. -/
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

/-- If the three identities of `Paths.Valid` hold for `P` at every slice of `v` along the
discarded register, they hold for the pullback of `P` at `W* v`. -/
theorem observe_valid (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (p : c.Index) (P : Paths 𝓧) {v : ℰ} (hv : ∀ r, P.Valid (slice (pair X F) v r)) :
    (P.map (observe c h p)).Valid (toEuclideanLin (c.kraus KrausGate.ev p)ᴴ v) :=
  (Paths.Valid.extend hv).pullback (isometry c h p) (coisometry c h p)

end ManyBody.ThreeRegions

end
