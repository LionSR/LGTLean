/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.DifferenceSigns
import LGTLean.Net.InversePositive.NextLevel

/-!
# The two smallest positive eigenvalues of a product of five-diagonal matrices

Let `A` and `B` be five-diagonal Z-matrices (`FiveZ`: nonpositive off-diagonal entries, negative
ones at distance one from the diagonal, zero ones at distance more than two) of order at least two
whose real eigenvalues are positive; this is the structure `Pair A B`. Then `A * B` has a smallest
positive eigenvalue `l` with a strictly positive eigenvector `v`. Assume in addition the
inequalities `Cross A B` and `Cross B A` for the entries at distance one and two from the diagonal:

  `0 < A i j * B j k + A i i * B i k`   for consecutive `i, j, k` in either order,

and the same with `A` and `B` exchanged. Then the next real eigenvalue of `A * B` has a
one-dimensional eigenspace, spanned by a vector `x` whose ratios `x i / v i` strictly increase.

For the proof rescale the bases by `v` and by the positive vector `B v`, so that both factors have
row sums one. Their actions on differences, `U` and `V`, are again five-diagonal Z-matrices with
positive real eigenvalues, and `U * V` is the reduced matrix of `A * B`. The hypotheses concern only
entries of `A` and `B`; the vector `v` need not be known. The Perron–Frobenius theorem enters as the
hypothesis `PerronFor`.

## Main definitions

* `ManyBody.InversePositive.Pair`.

## Main results

* `ManyBody.InversePositive.Pair.deflate`: the pair `U`, `V`.
* `ManyBody.InversePositive.Pair.second`: the second eigenvalue.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- Two five-diagonal Z-matrices whose real eigenvalues are all positive. -/
structure Pair (A B : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The sign pattern of `A`. -/
  left : FiveZ A
  /-- The sign pattern of `B`. -/
  right : FiveZ B
  /-- The real eigenvalues of `A` are positive. -/
  left_pos : PositiveRoots A
  /-- The real eigenvalues of `B` are positive. -/
  right_pos : PositiveRoots B

/-- The product `A * B` has a smallest positive eigenvalue, with a one-dimensional eigenspace
spanned by a strictly positive vector. -/
theorem Pair.bottom [Nonempty (Fin n)] (h : Pair A B) (pf : PerronFor (Fin n)) :
    ∃ l v, IsBottom (A * B) l v :=
  h.left.connected.product h.right.connected h.left_pos h.right_pos pf

/-- If `v` is the positive eigenvector of `A * B` at its smallest positive eigenvalue, then `B v`
is strictly positive. -/
theorem Pair.middle [Nonempty (Fin n)] (h : Pair A B) (pf : PerronFor (Fin n))
    {l : ℝ} {v : Fin n → ℝ} (hg : IsBottom (A * B) l v) : ∀ i, 0 < (B *ᵥ v) i := by
  have hn : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact fun e ↦ (hg.strict i).ne' (congrFun e i)
  have he : B *ᵥ v = l • (A⁻¹ *ᵥ v) := by
    rw [← mulVec_smul, ← hg.eigen, ← mulVec_mulVec, mulVec_mulVec,
      nonsing_inv_mul _ h.left_pos.unit, one_mulVec]
  intro i
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact mul_pos hg.pos (mulVec_pos (h.left.connected.inv_pos h.left_pos pf)
    (fun j ↦ (hg.strict j).le) hn i)

/-- Rescaling a product by `l` and `v` is the product of the rescaled factors, with any positive
scale `w` between them. -/
theorem normalize_mul (A B : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    normalize (A * B) l v v = normalize A l v w * normalize B 1 w v := by
  ext i j
  simp only [normalize, Matrix.of_apply, Matrix.mul_apply, div_eq_mul_inv, sum_mul, one_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := (hw k).ne'
  field_simp

section Reduction

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}
variable {l : ℝ} {v : Fin (n + 1) → ℝ}

/-- If `Cross A B` and `Cross B A` hold, the actions on differences of the two rescaled factors
form again a `Pair`, and their product is the reduced matrix of `A * B`. -/
theorem Pair.deflate (h : Pair A B) (pf : PerronFor (Fin (n + 1)))
    (hg : IsBottom (A * B) l v) (h₁ : Cross A B) (h₂ : Cross B A) :
    let U := normalize A l v (B *ᵥ v)
    let V := normalize B 1 (B *ᵥ v) v
    Pair (derivative U) (derivative V) ∧
      Deflation (A * B) l v (derivative U * derivative V) := by
  intro U V
  have hw := h.middle pf hg
  have hu : U *ᵥ 1 = 1 :=
    normalize_one ((mulVec_mulVec _ _ _).trans hg.eigen) hg.pos hg.strict
  have hv : V *ᵥ 1 = 1 := normalize_one (one_smul ℝ _).symm one_pos hw
  have hU : FiveZ U := h.left.normalize hg.pos hg.strict hw
  have hV : FiveZ V := h.right.normalize one_pos hw hg.strict
  refine ⟨⟨(h₂.normalize one_pos hg.pos hw hg.strict).derivative hV hU hv hu,
    (h₁.normalize hg.pos one_pos hg.strict hw).derivative hU hV hu hv,
    hU.connected.derivative_roots hu, hV.connected.derivative_roots hv⟩, hg, ?_, ?_⟩
  · rw [normalize_mul A B l v _ hw, derivative_mul hu]
  · intro z hz he
    apply hU.connected.no_resonance hV.connected hu hv hz (r := 1) _ rfl
    rw [derivative_mul hu, one_smul, he]

/-- If `Cross A B` and `Cross B A` hold, the next real eigenvalue of `A * B` after the smallest
positive one has a one-dimensional eigenspace, spanned by a vector `x` with strictly increasing
ratios `x i / v i`. -/
theorem Pair.second [Nonempty (Fin n)] (h : Pair A B) (pf : PerronFor (Fin (n + 1)))
    (pf' : PerronFor (Fin n)) (hg : IsBottom (A * B) l v)
    (h₁ : Cross A B) (h₂ : Cross B A) :
    ∃ r x, IsNext (A * B) l r x ∧ StrictMono (x / v) := by
  obtain ⟨h', hd⟩ := h.deflate pf hg h₁ h₂
  obtain ⟨r, y, hy⟩ := h'.bottom pf'
  obtain ⟨x, _, hx⟩ := hd.second hy
  exact ⟨r * l, x, hx⟩

end Reduction

end ManyBody.InversePositive

end
