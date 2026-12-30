/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Family
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# An exponential bound for nonadaptive preparation

The exponent counts disjoint tests, with no cost for the rank of the
physical subspace. Arbitrary finite local registers, arbitrary separable
inputs and discarded outputs are allowed.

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

variable [Fintype I]

omit [∀ i, DecidableEq (F i)] in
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

/-- **Exponential suppression of arbitrary channel preparation.**
All the band information is in the path identities. Geometry enters
through the radius and the number of witnesses. -/
theorem Obstruction.bound (ho : Obstruction X g W (t * d) A ε) (hε : 0 ≤ ε)
    (hΓ : RangeBound Γ g t) (hY : Y ≤ W) (hp : Achieves Γ X Y f d) :
    f ≤ (2 / 3 + 12 * ε) ^ Fintype.card I := by
  cases hp with
  | protocol h hρ hn hf =>
    exact hf.trans (basis_to_mixture h hρ hn (fun _ hu a ↦ ho.basis hε hΓ hY hu a))

end ManyBody.ThreeRegions

end
