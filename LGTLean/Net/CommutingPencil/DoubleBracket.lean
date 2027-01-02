/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.Sextic
import LGTLean.Net.Krylov.GridAction

/-!
# A double commutator on a finite chain

In the setting of `Sextic.lean` the two tridiagonal matrices obey the
quadratic relation of arXiv:2110.03521v1, equation (51b), after translation
and a sign change. The hypotheses here are on the entries, with no
representation or integrality conditions. We require the edge products to
hold on the real line, and the two outward entries at the ends to vanish.
This suffices for arbitrary finite lengths, including one and two sites.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace ManyBody.CommutingPencil

/-- A quadratic double commutator with `a` the coefficient of the
linear term in the second matrix. -/
def IsCubicPair {ι : Type*} [Fintype ι] [DecidableEq ι] (H Y : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  ∃ p v f : ℝ, H * (H * Y - Y * H) - (H * Y - Y * H) * H =
    (6 : ℝ) • (Y * Y) + p • (H * H) + a • Y + v • H + f • (1 : Matrix ι ι ℝ)

namespace Sextic

variable (s : Sextic)

/-- The tridiagonal action on a test function. The labels `l,r` give the
steps to smaller and larger coordinates, respectively. -/
def act (l r z : Test) (x : ℝ) : ℝ :=
  l x * z (x - 1) + s.d x * z x + r x * z (x + 1)

/-- The companion acting on the same test function. -/
def companion (l r z : Test) (x : ℝ) : ℝ :=
  l x * s.down x * z (x - 1) + s.g x * z x + r x * s.up x * z (x + 1)

private def bracket (l r z : Test) (x : ℝ) : ℝ :=
  l x * l (x - 1) * z (x - 2) + l x * s.fall x * z (x - 1) +
    s.centre x * z x + r x * s.rise x * z (x + 1) - r x * r (x + 1) * z (x + 2)

variable {s} {l r : Test} (he : ∀ x, r x * l (x + 1) = s.W (x + 1 / 2))

include he

private theorem left_edge (x : ℝ) : r (x - 1) * l x = s.W (x - 1 / 2) := by
  simpa only [sub_add_cancel, show x - 1 + 1 / 2 = x - 1 / 2 by ring] using he (x - 1)

set_option maxHeartbeats 600000 in
-- Collect terms at the five displacements in the commutator.
private theorem first_bracket (z : Test) (x : ℝ) :
    s.companion l r (s.act l r z) x - s.act l r (s.companion l r z) x =
      s.bracket l r z x := by
  simp only [companion, act, bracket, rise, fall, centre, down, up, sub_add_cancel,
    add_sub_cancel_right, show x + 1 + 1 = x + 2 by ring, show x - 1 - 1 = x - 2 by ring,
    ← he x, ← left_edge he x]
  ring

set_option maxHeartbeats 1600000 in
-- Seven possible displacements. The two outer ones cancel identically.
private theorem second_bracket (z : Test) (x : ℝ) :
    s.bracket l r (s.act l r z) x - s.act l r (s.bracket l r z) x =
      6 * s.companion l r (s.companion l r z) x + s.p * s.act l r (s.act l r z) x +
      s.a * s.companion l r z x + s.v * s.act l r z x + s.f * z x := by
  have hp := s.first_up x
  have hm := s.first_down x
  have h0 := s.central x
  have hr : r (x + 1) * l (x + 2) = s.W (x + 3 / 2) := by
    simpa only [show x + 1 + 1 = x + 2 by ring,
      show x + 1 + 1 / 2 = x + 3 / 2 by ring] using he (x + 1)
  have hl : r (x - 2) * l (x - 1) = s.W (x - 3 / 2) := by
    simpa only [show x - 2 + 1 = x - 1 by ring,
      show x - 2 + 1 / 2 = x - 3 / 2 by ring] using he (x - 2)
  rw [← hr, ← left_edge he x] at hp
  rw [← hl, ← he x] at hm
  rw [← he x, ← left_edge he x] at h0
  simp only [bracket, act, companion, sub_add_cancel, add_sub_cancel_right,
    show x + 1 + 1 = x + 2 by ring, show x - 1 - 1 = x - 2 by ring,
    show x + 2 - 1 = x + 1 by ring, show x - 2 + 1 = x - 1 by ring,
    show x + 1 - 2 = x - 1 by ring, show x - 1 + 2 = x + 1 by ring,
    show x + 1 + 2 = x + 2 + 1 by ring, show x - 1 - 2 = x - 2 - 1 by ring]
  linear_combination
    r x * r (x + 1) * z (x + 2) * s.second_up x +
    l x * l (x - 1) * z (x - 2) * s.second_down x +
    r x * z (x + 1) * hp + l x * z (x - 1) * hm + z x * h0

/-- The first defining commutator on an arbitrary finite interval. -/
theorem isCubicPair {n : ℕ} {p : ℝ} {H Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hH : Acts (grid n p) (grid n p) H (s.act l r))
    (hY : Acts (grid n p) (grid n p) Y (s.companion l r)) : IsCubicPair H Y s.a := by
  have hZ : Acts (grid n p) (grid n p) (H * Y - Y * H) (s.bracket l r) :=
    ((hH.mul hY).sub (hY.mul hH)).congr (first_bracket he)
  refine ⟨s.p, s.v, s.f, ?_⟩
  have hR := (((((hY.mul hY).smul 6).add ((hH.mul hH).smul s.p)).add
    (hY.smul s.a)).add (hH.smul s.v)).add ((acts_one (grid n p)).smul s.f)
  exact ((hH.mul hZ).sub (hZ.mul hH)).ext hR (grid_injective _ _) (second_bracket he)

end Sextic
end ManyBody.CommutingPencil
