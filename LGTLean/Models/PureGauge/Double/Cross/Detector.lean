/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Cycles
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# The sign of a holonomy as an operator on the ground space

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `loop b a x` be the product of the configuration `x` along the vertical links of the column `a`
for `b = true`, and along the horizontal links of the row `a` for `b = false`, starting at `(a, a)`.
The diagonal operator `test G b a` multiplies the basis vector of `x` by `1` if `loop b a x = 1` and
by `-1` otherwise. It is unitary and acts only on the `L` links of this cycle. Since a gauge
transformation conjugates the holonomy, the sign is gauge invariant for every finite group, also for
a noncommutative one.

For a sign `s`, the function `sector G b a s` that is `1` on the flat configurations with the sign
`s` and `0` elsewhere is a ground state and an eigenvector with the eigenvalue `s`. For `s = 1`, and
for `s = -1` if the group is not trivial, it is not zero. So the operator `test G b a` is not a
multiple of the identity on the ground space of a nontrivial group.

## Main definitions

* `LGT.QuantumDouble.Cross.sign`, `LGT.QuantumDouble.Cross.test`, `LGT.QuantumDouble.Cross.sector`.

## Main results

* `LGT.QuantumDouble.Cross.test_mem`, `LGT.QuantumDouble.Cross.test_unitary`: support and unitarity.
* `LGT.QuantumDouble.Cross.sector_mem`, `LGT.QuantumDouble.Cross.sector_eigen`,
  `LGT.QuantumDouble.Cross.sector_ne`: the eigenvectors.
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

/-- The sign `1` if the holonomy of `x` along the cycle `b`, `a` is trivial, and `-1` otherwise. -/
def sign (b : Bool) (a : ZMod L) (x : 𝕐) : ℂ := if loop b a x = 1 then 1 else -1

/-- The diagonal matrix with the entries `sign b a x`. -/
def test (G : Type) [Group G] [DecidableEq G] (b : Bool) (a : ZMod L) :
    Matrix (ℰ → G) (ℰ → G) ℂ := diagonal (sign b a)

omit [Fintype G] [NeZero L] in
/-- The sign of a holonomy is gauge invariant. -/
theorem sign_gauge (b : Bool) (a : ZMod L) (x : 𝕐) (u : 𝒱 → G) :
    sign b a (gaugeAct (Λ := squareTorus L) u x) = sign b a x := by
  simp only [sign, loop_gauge, mul_inv_eq_one, mul_eq_left]

variable (G) in
/-- The matrix `test G b a` acts only on the links of the cycle `cycle b a`. -/
theorem test_mem (b : Bool) (a : ZMod L) :
    test G b a ∈ supportedOperators (fun _ : ℰ ↦ G) (cycle b a) := by
  refine diagonal_mem_supportedOperators fun x y he ↦ ?_
  rw [sign, sign, loop_local b a x y he]

variable (G) in
/-- The matrix `test G b a` is unitary. -/
theorem test_unitary (b : Bool) (a : ZMod L) : test G b a ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, test, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  change sign b a x * (starRingEnd ℂ) (sign b a x) = 1
  rw [sign]
  split <;> simp

open scoped Classical in
/-- The indicator function of the flat configurations with the sign `s`, as a vector. -/
def sector (G : Type) [Group G] [DecidableEq G] (b : Bool) (a : ZMod L) (s : ℂ) :
    EuclideanSpace ℂ (ℰ → G) :=
  WithLp.toLp 2 fun x ↦ if IsFlat (squareTorusPlaquettes L) x ∧ sign b a x = s then 1 else 0

variable (G) in
/-- The vector `sector G b a s` is in the ground space. -/
theorem sector_mem (b : Bool) (a : ZMod L) (s : ℂ) : sector G b a s ∈ 𝓦 := by
  classical
  rw [mem_doubleCode]
  refine ⟨fun x hx ↦ Classical.byContradiction fun h ↦ hx (ite_eq_right fun he ↦ h he.1),
    fun u x ↦ ?_⟩
  simp only [sector, WithLp.ofLp_toLp]
  exact if_congr (and_congr (isFlat_gaugeAct_iff _ u x)
    (by rw [sign_gauge])) rfl rfl

variable (G) in
/-- The vector `sector G b a s` is an eigenvector of `test G b a` with eigenvalue `s`, if it is not
zero. -/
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
/-- If `s` is the sign of some group element `g`, which is `1` for `g = 1` and `-1` otherwise, then
`sector G b a s` is not zero. -/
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
