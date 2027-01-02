/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.LongComparison
import LGTLean.Net.InversePositive.DifferenceEntries
import LGTLean.Net.InversePositive.Pair

/-!
# The conditions on off-diagonal entries after one reduction

Let `A` and `B` be five-diagonal Z-matrices with positive real eigenvalues (`Pair A B`). If for
consecutive indices `i, j, k` in either order

  `0 < A i j * B j k + A i i * B i k`   (`Cross A B`),

and the same holds with `A` and `B` exchanged, removing the smallest eigenvalue of `A * B` leads to
a product `U * V` of two matrices of the same kind, of order smaller by one. If moreover

  `B i i * (A i k * B k l + A i j * B j l) < (A j k * B k l + A j j * B j l) * (-B i j)`

for four consecutive indices `i, j, k, l` in either order (`LongCross A B`), and `LongCross B A`
holds as well, then `U` and `V` satisfy `Cross U V` and `Cross V U`, so that the reduction can be
applied a second time.

The main step is for matrices with row sums one: the entries of `derivative A` and `derivative B`,
their actions on differences, are differences of entries of `A` and `B`, and the inequality `Cross`
for them follows from `LongCross A B` and `Cross B A`. The Perron–Frobenius theorem enters as the
hypothesis `PerronFor`.

## Main results

* `ManyBody.InversePositive.LongCross.derivative`: the condition for the actions on differences.
* `ManyBody.InversePositive.Pair.second_test`: the reduced pair.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

private theorem cancel_center {u v d p q r s : ℝ}
    (hu : u < 0) (hu' : u ≤ p) (hv : v ≤ q - s) (hq : q ≤ 0)
    (hd : d - u = r) (h : 0 < p * q + r * s) : 0 < u * v + d * s := by
  have h₁ := mul_le_mul_of_nonpos_left hv hu.le
  have h₂ := mul_le_mul_of_nonpos_right hu' hq
  rw [← hd] at h
  linarith only [h, h₁, h₂]

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- For five-diagonal Z-matrices `A`, `B` with row sums one, `LongCross A B` and `Cross B A` imply
`Cross (derivative A) (derivative B)`. -/
theorem LongCross.derivative (h : LongCross A B) (hA : FiveZ A) (hB : FiveZ B)
    (h₁ : A *ᵥ 1 = 1) (h₂ : B *ᵥ 1 = 1) (hc : Cross B A) :
    Cross (InversePositive.derivative A) (InversePositive.derivative B) := by
  intro i j k hr
  have hed := (hc.derivative hB hA h₂ h₁).edge i j (by unfold Run at hr; omega)
  rcases hr with ⟨hij, hjk⟩ | ⟨hkj, hji⟩
  · have e : i.succ = j.castSucc := Fin.ext hij
    have hp : Path i.castSucc i.succ j.succ k.succ :=
      Or.inl ⟨rfl, by simp [hij], by simp [hjk]⟩
    have hv := hB.right_bound j k (by omega)
    rw [← e] at hv
    rw [hB.right_outer i k (by omega)]
    exact cancel_center hed (hA.right_bound i j (by omega)) hv
      (hB.off _ _ (by simp; omega)) (derivative_adjacent A i j hij).1
      (h.step hA hB h₂ _ _ _ _ hp)
  · have e : j.succ = i.castSucc := Fin.ext hji
    have hp : Path i.succ i.castSucc j.castSucc k.castSucc := Or.inr ⟨hkj, hji, rfl⟩
    have hv := hB.left_bound h₂ j k (by omega)
    rw [e] at hv
    rw [hB.left_outer h₂ i k (by omega)]
    exact cancel_center hed (hA.left_bound h₁ i j (by omega)) hv
      (hB.off _ _ (by simp; omega)) (derivative_adjacent A j i hji).2
      (h.step hA hB h₂ _ _ _ _ hp)

/-- If the conditions `Cross` and `LongCross` hold in both orders of the factors, the product
`A * B` has a reduction `U * V` with `Pair U V`, `Cross U V` and `Cross V U`. -/
theorem Pair.second_test (h : Pair A B) (pf : PerronFor (Fin (n + 1)))
    {l : ℝ} {v : Fin (n + 1) → ℝ} (hg : IsBottom (A * B) l v) (h₁ : Cross A B)
    (h₂ : Cross B A) (h₃ : LongCross A B) (h₄ : LongCross B A) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ, Pair U V ∧ Deflation (A * B) l v (U * V) ∧
      Cross U V ∧ Cross V U := by
  obtain ⟨hp, hd⟩ := h.deflate pf hg h₁ h₂
  have hw := h.middle pf hg
  have hu : normalize A l v (B *ᵥ v) *ᵥ 1 = 1 :=
    normalize_one ((mulVec_mulVec _ _ _).trans hg.eigen) hg.pos hg.strict
  have hv : normalize B 1 (B *ᵥ v) v *ᵥ 1 = 1 := normalize_one (one_smul ℝ _).symm one_pos hw
  have hU := h.left.normalize hg.pos hg.strict hw
  have hV := h.right.normalize one_pos hw hg.strict
  exact ⟨_, _, hp, hd,
    (h₃.normalize hg.pos one_pos hg.strict hw).derivative hU hV hu hv
      (h₂.normalize one_pos hg.pos hw hg.strict),
    (h₄.normalize one_pos hg.pos hw hg.strict).derivative hV hU hv hu
      (h₁.normalize hg.pos one_pos hg.strict hw)⟩

end ManyBody.InversePositive

end
