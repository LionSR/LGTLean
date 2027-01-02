/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.SecondReduction

/-!
# The three smallest positive eigenvalues of a product of five-diagonal matrices

Let `A` and `B` be five-diagonal Z-matrices of order at least three, with positive real eigenvalues
(`Pair A B`), such that for consecutive indices `i, j, k, l` in either order

  `0 < A i j * B j k + A i i * B i k`   (`Cross A B`),
  `B i i * (A i k * B k l + A i j * B j l) < (A j k * B k l + A j j * B j l) * (-B i j)`
  (`LongCross A B`),

and the same holds with `A` and `B` exchanged. Let `l` be the smallest positive eigenvalue of
`A * B` and `v` its positive eigenvector. Then the next two real eigenvalues `r < s` of `A * B` have
one-dimensional eigenspaces. Their eigenvectors `p` and `q` can be chosen such that in the plane the
points `(p i / v i, q i / v i)` have strictly increasing first coordinates, and the slopes of the
segments between consecutive points strictly increase: they lie on a strictly convex curve.

The proof applies the reduction by the smallest eigenvalue twice. The Perron–Frobenius theorem
enters as the hypothesis `PerronFor`.

## Main results

* `ManyBody.InversePositive.Deflation.two_above`: the statement for a matrix with a reduction.
* `ManyBody.InversePositive.Pair.three`: products of five-diagonal matrices.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {N : Matrix (Fin n) (Fin n) ℝ} {v x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
  {l r : ℝ}

/-- Let `N` be the reduction of `M` by its smallest positive eigenvalue `l`. If `r < s` are the two
smallest positive eigenvalues of `N`, with one-dimensional eigenspaces and eigenvectors `y > 0` and
`z` such that `z / y` strictly increases, then `l < r l < s l` are consecutive eigenvalues of `M`,
with one-dimensional eigenspaces, and the eigenvectors `p`, `q` have strictly increasing ratios
`p / v` and increasing slopes `project v q / project v p`. -/
theorem Deflation.two_above [Nonempty (Fin n)] (h : Deflation M l v N) {s : ℝ}
    {z : Fin n → ℝ} (hy : IsBottom N r y) (hz : IsNext N r s z) (hm : StrictMono (z / y)) :
    ∃ p q, IsNext M l (r * l) p ∧ IsNext M (r * l) (s * l) q ∧
      StrictMono (p / v) ∧ StrictMono (project v q / project v p) := by
  obtain ⟨p, hp, hp', hp''⟩ := h.second hy
  obtain ⟨q, hq, hq'⟩ := h.next_level hy.pos.le hz
  rw [max_eq_right hp'.lt.le] at hq'
  exact ⟨p, q, hp', hq', hp'', by rwa [hp, hq]⟩

variable {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}

/-- If the conditions `Cross` and `LongCross` hold in both orders of the factors, the two real
eigenvalues of `A * B` following the smallest positive one have one-dimensional eigenspaces. Their
eigenvectors `p`, `q` have strictly increasing ratios `p / v` and strictly increasing slopes
`project v q / project v p`. -/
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
