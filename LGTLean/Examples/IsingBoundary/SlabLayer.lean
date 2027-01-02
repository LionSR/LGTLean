/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Slab
import LGTLean.Examples.IsingBoundary.LayerStatistics

/-!
# The slab as a cycle of layers

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`.

Number the layers by the first spatial coordinate, `x₁ ∈ ℤ/L`. The spins of a layer are then
numbered by the second spatial coordinate and the time, `(x₂, s) ∈ ℤ/L × ℤ/N`, and the weight of the
slab is `∏_j d(u_j) ∏_i (1 + τ u_j(i) u_{j+1}(i))`, where `d(u_j)` is the weight of the bonds inside
the layer `j`. So the layers form a cycle, although the time direction is open, and infrared bounds
for cycles apply.

## Main definitions

* `LGT.Ising.Boundary.layerSite`, `LGT.Ising.Boundary.layerSpins`: vertices and configurations in
  terms of layers.
* `LGT.Ising.Boundary.layerWeight`: the weight of the bonds inside a layer.

## Main results

* `LGT.Ising.Boundary.weight_layers`: the factorization of the weight of the slab.
-/

open LGT.GroupElement (sgn)
open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝕀" => ZMod L × ZMod N

/-- The vertex of the slab with the coordinates `(x₁, (x₂, s))`, where `x₁` numbers the layers, as a
bijection. -/
def layerSite (L N : ℕ) : ZMod L × (ZMod L × ZMod N) ≃ Box (sides L N) where
  toFun p := pt L N ![p.1, p.2.1] p.2.2
  invFun v := (v (some 0), v (some 1), v none)
  left_inv _ := rfl
  right_inv v := by
    funext i
    rcases i with _ | i
    · rfl
    fin_cases i <;> rfl

/-- The spin configurations of the slab as families of configurations of the layers. -/
def layerSpins (L N : ℕ) :
    (ZMod L → ZMod L × ZMod N → ℤˣ) ≃ (Box (sides L N) → ℤˣ) where
  toFun u v := u ((layerSite L N).symm v).1 ((layerSite L N).symm v).2
  invFun σ j i := σ (layerSite L N (j, i))
  left_inv _ := rfl
  right_inv σ := by
    funext v
    exact congrArg σ ((layerSite L N).apply_symm_apply v)

omit [NeZero L] [NeZero N] in
/-- A step in the first spatial direction leads to the next layer, a step in the second one stays in
the layer. -/
theorem layer_adjacent (x y : ZMod L) :
    (![x, y] : 𝕍) + Pi.single 0 1 = ![x + 1, y] ∧
    (![x, y] : 𝕍) + Pi.single 1 1 = ![x, y + 1] := by
  constructor <;> funext i <;> fin_cases i <;> simp

/-- The weight of the bonds inside one layer: the temporal bonds, with parameter `openTime w`, and
the spatial bonds in the second direction, with parameter `τ`. -/
def layerWeight (w τ : ℝ) (u : 𝕀 → ℤˣ) :=
  ∏ i : 𝕀, (1 + openTime w i.2 * (((u i : ℤ) : ℝ) * ((u (i.1, i.2 + 1) : ℤ) : ℝ))) *
    (1 + τ * (((u i : ℤ) : ℝ) * ((u (i.1 + 1, i.2) : ℤ) : ℝ)))

omit [NeZero L] [NeZero N] in
private theorem factor_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (u v : ℤˣ) :
    0 ≤ 1 + c * (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ)) := by
  have he (z : ℤˣ) : ((z : ℤ) : ℝ) = 1 ∨ ((z : ℤ) : ℝ) = -1 := by
    simpa [sgn] using GroupElement.sgn_eq (GroupElement.signEquiv.symm z)
  rcases he u with h | h <;> rcases he v with h' | h' <;> rw [h, h'] <;> linarith

theorem layerWeight_nonneg (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    (u : 𝕀 → ℤˣ) : 0 ≤ layerWeight w τ u :=
  prod_nonneg fun i _ ↦ mul_nonneg
    (factor_nonneg (openTime_bounds hw hw' i.2).1 (openTime_bounds hw hw' i.2).2 _ _)
    (factor_nonneg ht ht' _ _)

/-- The weight of the slab is the product of the weights of the layers and of the factors
`1 + τ u_j(i) u_{j+1}(i)` for the bonds between neighbouring layers. -/
theorem weight_layers (u : ZMod L → 𝕀 → ℤˣ) :
    weight (bsrc _) (bdst _) (slabCoupling L N w τ) (layerSpins L N u) =
    ∏ j, layerWeight w τ (u j) *
      ∏ i, (1 + τ * (((u j i : ℤ) : ℝ) * ((u (j + 1) i : ℤ) : ℝ))) := by
  rw [weight_apply, Fintype.prod_prod_type, ← Equiv.prod_comp (layerSite L N),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ ↦ ?_
  unfold layerWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.prod_option, Fin.prod_univ_two]
  simp only [bond_apply, bsrc, bdst]
  have hv : layerSite L N (j, i) + Pi.single none 1 = layerSite L N (j, i.1, i.2 + 1) :=
    columnEquiv_add_time _ _
  have hx : layerSite L N (j, i) + Pi.single (some 0) 1 = layerSite L N (j + 1, i) := by
    exact (columnEquiv_add_space ![j, i.1] i.2 0).trans
      (congrArg (fun p ↦ pt L N p i.2) (layer_adjacent j i.1).1)
  have hy : layerSite L N (j, i) + Pi.single (some 1) 1 = layerSite L N (j, i.1 + 1, i.2) := by
    exact (columnEquiv_add_space ![j, i.1] i.2 1).trans
      (congrArg (fun p ↦ pt L N p i.2) (layer_adjacent j i.1).2)
  rw [hv, hx, hy, ← mul_assoc, mul_right_comm]
  rfl

end LGT.Ising.Boundary
