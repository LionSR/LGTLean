/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Cycles
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# A sign test using one winding

The distinction between trivial and nontrivial holonomy is invariant
under conjugation, including for a group with trivial center and no
nontrivial one-dimensional representations.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G]

/-- A diagonal unitary checking a single holonomy. -/
def sign (b : Bool) (a : ZMod L) (x : 𝕐) : ℂ := if loop b a x = 1 then 1 else -1

def test (G : Type) [Group G] [DecidableEq G] (b : Bool) (a : ZMod L) :
    Matrix (ℰ → G) (ℰ → G) ℂ := diagonal (sign b a)

omit [Fintype G] [NeZero L] in
theorem sign_gauge (b : Bool) (a : ZMod L) (x : 𝕐) (u : 𝒱 → G) :
    sign b a (gaugeAct (Λ := squareTorus L) u x) = sign b a x := by
  simp only [sign, loop_gauge, mul_inv_eq_one, mul_eq_left]

variable (G) in
theorem test_mem (b : Bool) (a : ZMod L) :
    test G b a ∈ supportedOperators (fun _ : ℰ ↦ G) (cycle b a) := by
  refine diagonal_mem_supportedOperators fun x y he ↦ ?_
  rw [sign, sign, loop_local b a x y he]

variable (G) in
theorem test_unitary (b : Bool) (a : ZMod L) : test G b a ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, test, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  change sign b a x * (starRingEnd ℂ) (sign b a x) = 1
  rw [sign]
  split <;> simp

open scoped Classical in
/-- The wave with constant amplitude on one test outcome. -/
def sector (G : Type) [Group G] [DecidableEq G] (b : Bool) (a : ZMod L) (s : ℂ) :
    EuclideanSpace ℂ (ℰ → G) :=
  WithLp.toLp 2 fun x ↦ if IsFlat (squareTorusPlaquettes L) x ∧ sign b a x = s then 1 else 0

variable (G) in
theorem sector_mem (b : Bool) (a : ZMod L) (s : ℂ) : sector G b a s ∈ 𝓦 := by
  classical
  rw [mem_doubleCode]
  refine ⟨fun x hx ↦ Classical.byContradiction fun h ↦ hx (ite_eq_right fun he ↦ h he.1),
    fun u x ↦ ?_⟩
  simp only [sector, WithLp.ofLp_toLp]
  exact if_congr (and_congr (isFlat_gaugeAct_iff _ u x)
    (by rw [sign_gauge])) rfl rfl

variable (G) in
theorem sector_eigen (b : Bool) (a : ZMod L) (s : ℂ) :
    toEuclideanLin (test G b a) (sector G b a s) = s • sector G b a s := by
  apply WithLp.ofLp_injective 2
  change diagonal (sign b a) *ᵥ (sector G b a s).ofLp = _
  funext x
  rw [mulVec_diagonal]
  simp only [sector, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i h
    rw [h.2]
  simp

omit [Fintype G] in
theorem sector_ne (b : Bool) (a : ZMod L) (s : ℂ) (g : G)
    (hs : (if g = 1 then (1 : ℂ) else -1) = s) : sector G b a s ≠ 0 := by
  let i : Bool → G := fun _ ↦ g
  let x := seed (origin a) i
  have hf : IsFlat (squareTorusPlaquettes L) x := by
    rw [← shift_flat_iff (r := origin a), show x = seed (origin a) i from rfl, shift_seed]
    exact isFlat_windingConfig (Commute.refl g)
  have hh : sign b a x = s := by rw [sign, loop_seed]; exact hs
  have h1 : sector G b a s x = 1 := ite_eq_left ⟨hf, hh⟩
  intro he
  simp [he] at h1

end LGT.QuantumDouble.Cross

end
