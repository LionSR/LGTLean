/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.SecondReduction

/-!
# Three consecutive simple levels and convex ratio data

The two eigenvectors above the bottom give plane coordinates after
division by the strictly positive bottom vector. In these coordinates
the first coordinate increases and the slopes strictly increase.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {N : Matrix (Fin n) (Fin n) ℝ} {v x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
  {l r : ℝ}

theorem Deflation.two_above [Nonempty (Fin n)] (h : Deflation M l v N) {s : ℝ}
    {z : Fin n → ℝ} (hy : IsBottom N r y) (hz : IsNext N r s z) (hm : StrictMono (z / y)) :
    ∃ p q, IsNext M l (r * l) p ∧ IsNext M (r * l) (s * l) q ∧
      StrictMono (p / v) ∧ StrictMono (project v q / project v p) := by
  obtain ⟨p, hp, hp', hp''⟩ := h.second hy
  obtain ⟨q, hq, hq'⟩ := h.next_level hy.pos.le hz
  rw [max_eq_right hp'.lt.le] at hq'
  exact ⟨p, q, hp', hq', hp'', by rwa [hp, hq]⟩

variable {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}

/-- Three positive simple levels from local tests on consecutive
triples and quadruples, in both directions and factor orders. -/
theorem Pair.three [Nonempty (Fin n)] (h : Pair A B)
    (pf : ∀ k : ℕ, [Nonempty (Fin k)] → PerronFor (Fin k))
    {v : Fin (n + 2) → ℝ} (hg : IsBottom (A * B) l v)
    (h₁ : Cross A B) (h₂ : Cross B A) (h₃ : LongCross A B) (h₄ : LongCross B A) :
    ∃ r s p q, IsNext (A * B) l r p ∧ IsNext (A * B) r s q ∧
      StrictMono (p / v) ∧ StrictMono (project v q / project v p) := by
  obtain ⟨U, V, h', hd, ha, hb⟩ := h.second_test (pf _) hg h₁ h₂ h₃ h₄
  obtain ⟨r, y, hy⟩ := h'.bottom (pf _)
  obtain ⟨s, z, hz, hm⟩ := h'.second (pf _) (pf _) hy ha hb
  exact ⟨r * l, s * l, hd.two_above hy hz hm⟩

end ManyBody.InversePositive

end
