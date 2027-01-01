/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicCentre
import LGTLean.Net.CommutingPencil.CubicPair

/-!
# A commuting pencil in the cubic eigenbasis

The centred cubic `H` and an explicit quadratic expression `J` in `H` and
the position `K` satisfy a double commutator of the form of
arXiv:2110.03521v1, equation (51b). Thus after changing to the ordered
eigenbasis and shifting a diagonal we get the commuting pencil from
`Net/CommutingPencil/Order.lean`. We make no identification of `J` with
a particular quartic in the enveloping algebra.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- Position along the chain, with the six roots centred. -/
def K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagonal (grid n (s.origin n))

/-- The centred cubic. -/
def H (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  s.cubic n 1 (s.rho n t) - s.scalar n t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- The companion. Its two ratios to the cubic across an edge have the same slope. -/
def J (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  ((1 + s.ratioGap n t) / 2) • (s.K n * s.H n t) +
    ((1 - s.ratioGap n t) / 2) • (s.H n t * s.K n) +
    ((s.ratioGap n t ^ 2 - 1) / 2) • (s.K n * s.K n) + s.bias n • s.K n

/-- Entries taking a step to the left or to the right in the centred variable. -/
def left (x : ℝ) : ℝ := -s.A (x - s.origin n)

def right (x : ℝ) : ℝ := s.B n (x - s.origin n)

theorem K_acts : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.K n)
    (fun z x ↦ x * z x) :=
  acts_diagonal _ id

theorem H_acts (t : ℝ) : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.H n t)
    ((s.edge n t).act (s.left n) (s.right n)) := by
  let d := fun x ↦ s.diagonalAt n 1 (s.rho n t) (x - s.origin n)
  have he : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.cubic n 1 (s.rho n t))
      (fun z x ↦ s.left n x * z (x - 1) + d x * z x + s.right n x * z (x + 1)) := by
    have hh := acts_tri n (s.origin n) (s.right n) d (s.left n)
      (by simp [right, B_last]) (by simp [left, A_zero])
    simpa [left, right, d, cubic, add_assoc] using hh
  refine (he.sub ((acts_one _).smul (s.scalar n t))).congr ?_
  intro z x
  simp only [d, Sextic.act, ← s.edge_diagonal]
  ring

theorem J_acts (t : ℝ) : Acts (grid n (s.origin n)) (grid n (s.origin n)) (s.J n t)
    ((s.edge n t).companion (s.left n) (s.right n)) := by
  have hk := s.K_acts n
  have hh := s.H_acts n t
  refine (((((hk.mul hh).smul ((1 + s.ratioGap n t) / 2)).add
    ((hh.mul hk).smul ((1 - s.ratioGap n t) / 2))).add
    ((hk.mul hk).smul ((s.ratioGap n t ^ 2 - 1) / 2))).add (hk.smul (s.bias n))).congr ?_
  intro z x
  simp only [Sextic.act, Sextic.companion, Sextic.g, Sextic.up, Sextic.down,
    show (s.edge n t).u = s.ratioGap n t from rfl, show (s.edge n t).b = s.bias n from rfl]
  ring

theorem cubicPair (t : ℝ) : IsCubicPair (s.H n t) (s.J n t) (s.edge n t).a :=
  Sextic.isCubicPair (s.edge_product n t) (s.H_acts n t) (s.J_acts n t)

/-- Centred eigenvalues in decreasing order. -/
def spectrum (t : ℝ) (i : Fin (n + 1)) : ℝ :=
  s.values n 1 (s.rho n t) i - s.scalar n t

theorem spectrum_strictAnti {t : ℝ} (ht : 0 ≤ t) : StrictAnti (s.spectrum n t) :=
  fun _ _ h ↦ sub_lt_sub_right (s.values_strictAnti n zero_le_one (s.rho_pos n ht) h) _

theorem H_basis {t : ℝ} (ht : 0 ≤ t) :
    s.H n t * s.basis n 1 (s.rho n t) =
      s.basis n 1 (s.rho n t) * diagonal (s.spectrum n t) := by
  rw [H, Matrix.sub_mul, s.cubic_basis n zero_le_one (s.rho_pos n ht), Matrix.smul_mul, one_mul]
  ext i j
  rw [Matrix.sub_apply, mul_diagonal, mul_diagonal, Matrix.smul_apply, smul_eq_mul, spectrum]
  ring

/-- Companion expressed in the ordered cubic basis. -/
def partner (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  coordinates (s.basis n 1 (s.rho n t)) (s.basis n 1 (s.rho n t)) (s.J n t)

theorem diagonal_pair {t : ℝ} (ht : 0 ≤ t) :
    IsCubicPair (diagonal (s.spectrum n t)) (s.partner n t) (s.edge n t).a :=
  (s.cubicPair n t).change (s.basis_isUnit n zero_le_one (s.rho_pos n ht)) (s.H_basis n ht)

theorem quadratic {t : ℝ} (ht : 0 ≤ t) :
    IsQuadratic (pencil (s.spectrum n t) (s.partner n t) (s.edge n t).a)
      (s.spectrum n t) (fun i ↦ -2 * s.spectrum n t i ^ 3) :=
  (s.diagonal_pair n ht).isQuadratic

end LGT.SU3Vertex.Excess
