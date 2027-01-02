/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingGrid
import LGTLean.Models.SU3Vertex.ScaleEstimates

/-!
# Column dominance and the first two steps

All three estimates apply to both factors with arbitrary nonnegative
labels. The sharper edge comparison is stated on ordered triples.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

section Tests

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

/-- Lower bound on the signed column sum. -/
def loss := 2 * siteValue s x y t - colMass s x y t

def initial :=
  let h := unitScale x (y + 1 + 1) t
  (2 + 2 : R) * (edgeValue s (x + 1 + 1) y t * edgeValue (!s) (x + 1) (y + 1) t -
    siteValue (!s) x (y + 1 + 1) t) - h * h

def margin :=
  2 * (2 + 2 : R) * edgeValue s x y t - (2 + 2 + 2 + 1 : R) * unitScale x y t

end Tests

variable (s : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

theorem loss_check :
    short.input (loss s inputX inputY inputT - 1) = true := by
  cases s <;> decide +kernel

theorem initial_check :
    short.input (initial s inputX inputY inputT - 1) = true := by
  cases s <;> decide +kernel

theorem margin_check :
    short.input (margin s (stages inputX) (stages inputY) inputT - 1) = true := by
  cases s <;> decide +kernel

theorem loss_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colMass s x y t < 2 * siteValue s x y t := by
  have he : (loss s inputX inputY inputT).value (inputs x y t) = loss s x y t := by
    cases s <;> rfl
  exact sub_pos.mp (he ▸ Grid.pos short_good (loss_check s) _ (inputs_nonneg hx hy ht) :
    0 < loss s x y t)

theorem initial_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    siteValue (!s) x (y + 1 + 1) t + (unitScale x (y + 1 + 1) t / 2) ^ 2 <
      edgeValue s (x + 1 + 1) y t * edgeValue (!s) (x + 1) (y + 1) t := by
  have he : (initial s inputX inputY inputT).value (inputs x y t) = initial s x y t := by
    cases s <;> rfl
  have hm := Grid.pos short_good (initial_check s) _ (inputs_nonneg hx hy ht)
  rw [he, initial] at hm
  dsimp only at hm
  linarith only [hm]

theorem edge_margin (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ho : InOrder x) (ho' : InOrder y) :
    7 * unitScale x y t < 8 * edgeValue s x y t := by
  obtain ⟨a, ha, rfl⟩ := ho.exists_stages hx
  obtain ⟨b, hb, rfl⟩ := ho'.exists_stages hy
  have he : (margin s (stages inputX) (stages inputY) inputT).value (inputs a b t) =
      margin s (stages a) (stages b) t := by cases s <;> rfl
  have hm := Grid.pos short_good (margin_check s) _ (inputs_nonneg ha hb ht)
  rw [he, margin] at hm
  linarith only [hm]

end LGT.SU3Vertex.LoopChart.Shooting

end
