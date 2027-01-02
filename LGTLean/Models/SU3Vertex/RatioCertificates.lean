/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingGrid
import LGTLean.Net.Krylov.RatioSolution
import LGTLean.Models.SU3Vertex.ZeroRows

/-!
# Polynomial bounds on the shape of the zero mode

Two consecutive rows have count pairs `(x,y+1)` and `(x+1,y)`.
The ratios of the nearest coefficients vary slowly. Subtracting
a sum of three squares before the coefficient test takes care of
the mixed monomials of degree eight with negative coefficients.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Ratios

open ManyBody.PolynomialCertificate ManyBody.FourTerm

section Tests

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (x y : Fin 3 → R) (t : R)

def start := near (factors (y + 1) x (t + 2)) (y + 1 + 1) x

def finish := near (factors y (x + 1) (t + 2)) (y + 1) (x + 1)

def gain := finish x y t - start x y t

def compare :=
  volume (x + 1) * start x y t - volume x * finish x y t

def margin :=
  let four := (2 + 2 : R)
  finish x y t * start x y t - (four * four) * (volume (x + 1) * finish y x t)

def change (u U p P q L H k : R) :=
  k * (H - L) * (p * p + 2 * u * q) -
    (2 + 2 : R) * (H + L) * ((P - p) * p + 2 * (U - u) * q)

def spread :=
  let sq := fun a : R ↦ a * a
  sq (volume x) * (sq (x 0 - x 1) + sq (x 1 - x 2) + sq (x 0 - x 2))

def increase :=
  change (volume x) (volume (x + 1)) (start x y t) (finish x y t) (finish y x t)
    (volume (x + 1)) (volume (x + 1 + 1)) (2 + 1 : R) -
      ((2 + 1) * (2 + 2) : R) * spread x

def decrease :=
  change (volume y) (volume (y + 1)) (start y x t) (finish y x t) (finish x y t)
    (volume (x + 1)) (volume (x + 1 + 1)) (2 + 2 + 1 : R) - spread x

end Tests

private def grid : Grid 7 where
  w := ![9786, 33167, 3795, 38121, 2699, 34696, 39216]
  top := 39216
  degree := 9
  height := 39

private theorem grid_good : grid.good = true := by decide +kernel

open Shooting

private theorem gain_ok : short.input (gain inputX inputY inputT - 1) = true := by
  decide +kernel

private theorem compare_ok : short.input (compare inputX inputY inputT) = true := by
  decide +kernel

private theorem margin_ok : short.input (margin inputX inputY inputT) = true := by
  decide +kernel

set_option Elab.async false

private theorem increase_ok : grid.input (increase inputX inputY inputT) = true := by
  decide +kernel

private theorem decrease_ok : grid.input (decrease inputX inputY inputT) = true := by
  decide +kernel

variable {x y : Fin 3 → ℝ} {t : ℝ}

theorem data (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    start x y t < finish x y t ∧
    volume x * finish x y t ≤ volume (x + 1) * start x y t ∧
    16 * (volume (x + 1) * finish y x t) ≤ finish x y t * start x y t := by
  have hz := inputs_nonneg hx hy ht
  have eh₁ : (gain inputX inputY inputT).value (inputs x y t) = gain x y t := by rfl
  have h₁ := Grid.pos short_good gain_ok _ hz
  rw [eh₁] at h₁
  have eh₂ : (compare inputX inputY inputT).value (inputs x y t) = compare x y t := by rfl
  have h₂ := Grid.nonneg short_good compare_ok _ hz
  rw [eh₂] at h₂
  have eh₃ : (margin inputX inputY inputT).value (inputs x y t) = margin x y t := by rfl
  have h₃ := Grid.nonneg short_good margin_ok _ hz
  rw [eh₃] at h₃
  unfold margin at h₃
  norm_num only [sub_nonneg] at h₃
  exact ⟨sub_pos.mp h₁, sub_nonneg.mp h₂, h₃⟩

theorem spread_nonneg (x : Fin 3 → ℝ) : 0 ≤ spread x := by
  simp only [spread, ← sq]
  positivity

theorem slopes (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    Slope (volume x) (volume (x + 1)) (start x y t) (finish x y t) (finish y x t)
      (volume (x + 1)) (volume (x + 1 + 1)) 3 ∧
    Slope (volume y) (volume (y + 1)) (start y x t) (finish y x t) (finish x y t)
      (volume (x + 1)) (volume (x + 1 + 1)) 5 := by
  have hz := inputs_nonneg hx hy ht
  have eh₁ : (increase inputX inputY inputT).value (inputs x y t) = increase x y t := by rfl
  have h₁ := Grid.nonneg grid_good increase_ok _ hz
  rw [eh₁] at h₁
  have eh₂ : (decrease inputX inputY inputT).value (inputs x y t) = decrease x y t := by rfl
  have h₂ := Grid.nonneg grid_good decrease_ok _ hz
  rw [eh₂] at h₂
  have hp := spread_nonneg x
  unfold increase change at h₁
  unfold decrease change at h₂
  unfold Slope
  exact ⟨by linarith only [h₁, hp], by linarith only [h₂, hp]⟩

end LGT.SU3Vertex.LoopChart.Ratios

end
