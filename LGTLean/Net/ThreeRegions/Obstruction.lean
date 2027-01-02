/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Family
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# An exponential bound for preparation by circuits without feedforward

Let `W` be a subspace of the Hilbert space of a finite system which satisfies
`ManyBody.ThreeRegions.Obstruction` for the radius `t d`, the error `ε ≥ 0` and a finite family of
regions `A i`, `i ∈ I`. This means that for each `i` there are two unitaries agreeing on `W` and a
projection that fixes `W` and annihilates its image under the unitaries. After enlarging supports by
`t d`, the projection is within `2ε` of an operator on `A i`, and the unitaries are within `2ε` of
operators on two regions whose intersection misses `A i`. Moreover, for each of these operators and
the product of the projection with the first unitary, every nonempty finite set `H` of other indices
contains a `j` such that the operator is within `(ε / 2) 4^(-|H|)` of one whose enlarged support
misses `A j`.

Let `f` be the weight on a subspace `Y ≤ W` reached by a preparation of depth at most `d`,

    f ≤ Tr(P_Y Φ(ρ)),

where `ρ` is a normalized finite mixture of product states of arbitrary finite registers and `Φ` a
channel given by a circuit of depth at most `d` with trace-preserving gates of range `t`, no gate
depending on the outcome of another (`ManyBody.Visibility.Dilation.Achieves`). Then

    f ≤ (2/3 + 12ε) ^ |I|.

Neither the dimension of `W` nor the dimensions of the registers enter.

The channel is dilated to a unitary circuit and the mixture reduced to one basis state `e_a`. The
weight on `W` of the output is the squared overlap `|⟨e_a, U* v⟩|²` for a unit vector `v` whose
slices along the discarded registers lie in `W`, and this is at most the stated power by
`ManyBody.ThreeRegions.Packing.bound` applied at the input.

## Main results

* `ManyBody.ThreeRegions.Obstruction.weight`: the bound for a unitary circuit and a basis state.
* `ManyBody.ThreeRegions.Obstruction.basis`: the bound for a channel and a basis state.
* `ManyBody.ThreeRegions.Obstruction.bound`: the bound for a channel and a mixture.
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

variable [Fintype I]

omit [∀ i, DecidableEq (F i)] in
/-- Let `c` be an unbranched circuit of unitary gates of range `t` and depth at most `d`, and let
`W` satisfy `Obstruction` with radius `t d` and `0 ≤ ε`. The total weight on `W` of the slices of
the output from a basis state is at most `(2/3 + 12ε) ^ |I|`. -/
theorem Obstruction.weight (ho : Obstruction X g W (t * d) A ε) (hε : 0 ≤ ε)
    (hΓ : RangeBound Γ g t) (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (hb : c.IsUnbranched) (hd : c.depth ≤ d) (p : c.Index) (a : 𝔹) :
    mass (pair X F) W (toEuclideanLin (c.kraus KrausGate.ev p) (EuclideanSpace.single a (1 : ℂ))) ≤
      (2 / 3 + 12 * ε) ^ Fintype.card I := by
  classical
  let U := c.kraus KrausGate.ev p
  let u := toEuclideanLin U (EuclideanSpace.single a (1 : ℂ))
  rcases le_or_gt (mass (pair X F) W u) 0 with hn | hn
  · exact hn.trans (by positivity)
  obtain ⟨v, hv, hv', he, _⟩ := maximizer hn
  have hu : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact coisometry c h p
  unfold u at he
  rw [Dilation.coordinate] at he
  rw [← he]
  exact (ho.packing hΓ c h hb hd p a hv).bound ((norm_apply hu v).trans hv').le hε

/-- Let `Φ` be a channel of depth at most `d` with gates of range `t` and no feedforward, and
`Y ≤ W`. Then `Tr(P_Y Φ(|a⟩⟨a|)) ≤ (2/3 + 12ε) ^ |I|` for every input configuration `a`. -/
theorem Obstruction.basis [∀ i, Nonempty (B i)] (ho : Obstruction X g W (t * d) A ε)
    (hε : 0 ≤ ε) (hΓ : RangeBound Γ g t) (hY : Y ≤ W) (h : IsProtocol Γ d Φ) (a : 𝔹) :
    (Y.starProjectionMatrix * Φ (atom a)).trace.re ≤
      (2 / 3 + 12 * ε) ^ Fintype.card I := by
  obtain ⟨E, F, _, _, _, _, e, c, _, _, hu, hb, hd, rfl⟩ := h.isUnitaryDilation
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ g ↦ g.1)
  let b := pair B E (a, e)
  let U := c.kraus KrausGate.ev default
  let v := toEuclideanLin U (EuclideanSpace.single b (1 : ℂ))
  have he : c.map KrausGate.ev (atom b) = vecMulVec v.ofLp (star v.ofLp) := by
    rw [Circuit.map_eq_of_subsingleton _ _ default, atom, mul_vecMulVec, vecMulVec_mul,
      ← star_mulVec]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, atom_prepare, he, mass_eq]
  exact (mass_mono hY v).trans (ho.weight hε hΓ c hu hb hd default b)

/-- **Exponential bound on the preparation of a subspace.** Let `W` satisfy `Obstruction` with
radius `t d` and error `0 ≤ ε`, for regions indexed by the finite set `I`. If a channel of depth
at most `d`, with gates of range `t` and no feedforward, applied to a normalized mixture of
product states has weight at least `f` on a subspace `Y ≤ W`, then `f ≤ (2/3 + 12ε) ^ |I|`. -/
theorem Obstruction.bound (ho : Obstruction X g W (t * d) A ε) (hε : 0 ≤ ε)
    (hΓ : RangeBound Γ g t) (hY : Y ≤ W) (hp : Achieves Γ X Y f d) :
    f ≤ (2 / 3 + 12 * ε) ^ Fintype.card I := by
  cases hp with
  | protocol h hρ hn hf =>
    exact hf.trans (basis_to_mixture h hρ hn (fun _ hu a ↦ ho.basis hε hΓ hY hu a))

end ManyBody.ThreeRegions

end
