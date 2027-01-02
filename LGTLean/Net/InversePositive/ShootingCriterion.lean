/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.EndpointSection

/-!
# Excluding solutions with given boundary values

Let `A`, `B` be five-diagonal Z-matrices with the hypotheses `ShootingPair A B w v p q T`: positive
column sums, entries `-v j p j`, `-v j q j` at distance one and `-v j v (j-1)` at distance two above
the diagonal in column `j`, and an energy estimate with the constant `T²` after rescaling by `w`.
Let `0 < σ ≤ T²`. The theorem `ShootingPair.no_pair` shows that the equations

  `A x + σ y = 0`,  `B y + σ x = 0`   at all sites,  `x 0 = 1`, `y 0 = b`

have no solution for `0 ≤ b ≤ 1`, under conditions on the entries of the matrices. Each solution
would give an eigenvector of `A * B` at `σ²`.

The conditions are `StartBound A p q σ 1 b`, that is, `b = 1` or `σ² ≤ p 2 * q 1 * A 0 0`, and
`Stops` in both orders of the factors. The latter says that `B 0 0 + σ < p 2 * q 1`, and that at
every site `j ≥ 2` with a right neighbour either the inequalities of a first zero (`Contact`) have
no solution for a coupling up to `σ`, or `j` is an admissible cut (`EndCut`): `15 v ≤ 2 T` at `j`
and `j + 1`, and the absolute column sums of `A` and `B` over the rows from `j` on are at most
`9 σ / 20`, and half of this in the two columns before `j`. The last site is an admissible cut too.

For the proof let `k` be the first admissible cut. Before `k` first zeros are excluded, so the
equations on the sites up to `k` have a nonnegative solution with the same boundary values. Its
difference to a solution on all sites has zero boundary values and hence decays from the cut towards
the left end, which contradicts the balance of the sums after the cut (`impossible_tail`).

## Main definitions

* `ManyBody.InversePositive.EndCut`, `ManyBody.InversePositive.Stops`.

## Main results

* `ManyBody.InversePositive.ShootingPair.no_pair`, `ManyBody.InversePositive.ShootingPair.no_equal`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T : ℝ}

/-- The site `k` is the last one, or `k ≥ 2`, the factors `v` at `k` and `k + 1` are at most
`2 T / 15`, and the column sums of `A` and `B` over the rows from `k` on are at most `9 σ / 20`, and
half of this in the two columns before `k` (`TailBudget`). -/
def EndCut (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) (T σ : ℝ) (k : Fin (n + 1)) : Prop :=
  k.val = n ∨ (2 ≤ k.val ∧ ∃ j : Fin (n + 1), k.val + 1 = j.val ∧
    15 * v k ≤ 2 * T ∧ 15 * v j ≤ 2 * T ∧
    TailBudget A k (9 * σ / 20) ∧ TailBudget B k (9 * σ / 20))

/-- The condition is symmetric in the two matrices. -/
theorem EndCut.flip (h : EndCut A B v T σ k) : EndCut B A v T σ k := by
  rcases h with h | ⟨hk, j, hj, h₁, h₂, h₃, h₄⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk, j, hj, h₁, h₂, h₄, h₃⟩

/-- Conditions on the coefficients under which a first zero can occur only at an admissible cut. -/
structure Stops (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v p q : Fin (n + 1) → ℝ) (T σ : ℝ) : Prop where
  /-- The condition for a zero at the site `1`, used together with `StartBound`. -/
  start : ∀ j l : Fin (n + 1), 1 = j.val → j.val + 1 = l.val → B 0 0 + σ < p l * q j
  /-- If the inequalities of a first zero at `j` have a solution for some `r ≤ σ²`, then `j` is an
  admissible cut. -/
  inner : ∀ o i j l : Fin (n + 1), o.val + 1 = i.val → i.val + 1 = j.val →
    j.val + 1 = l.val → ∀ t ≤ σ ^ 2, ∀ a b c d e,
    Contact (p l) (q j) (p i) (q i + v o) (A i i) (B i i) (A o o) (v i) (v o)
      (B o o - backwardMass B o) t a b c d e → EndCut A B v T σ j

/-- If no admissible cut lies before `k`, first zeros before `k` are excluded. -/
theorem Stops.excludes (h : Stops A B v p q T σ)
    (hk : ∀ j, EndCut A B v T σ j → k ≤ j) :
    Excludes A B v p q k σ := by
  refine ⟨h.start, ?_⟩
  intro o i j l h₀ h₁ h₂ hl t ht a b c d e h'
  have := hk j (h.inner o i j l h₀ h₁ h₂ t ht a b c d e h')
  omega

/-- The coupled equations at all sites have no solution with boundary values `1` and `b ∈ [0, 1]`,
if `ShootingPair A B w v p q T`, `0 < σ ≤ T²`, `Stops` in both orders of the matrices, and
`StartBound A p q σ 1 b` hold. -/
theorem ShootingPair.no_pair {b : ℝ} (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hd : StartBound A p q σ 1 b)
    (hx : x 0 = 1) (hy : y 0 = b)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, (B *ᵥ y) i + σ * x i = 0) : False := by
  classical
  let s := univ.filter (EndCut A B v T σ)
  have hs' : s.Nonempty := ⟨Fin.last n, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  let k := s.min' hs'
  have hmin (j) (hj : EndCut A B v T σ j) : k ≤ j :=
    s.min'_le _ (mem_filter.mpr ⟨mem_univ _, hj⟩)
  obtain ⟨u, z, hu, hz, hn, hn'⟩ := h.nonneg_section hs.le hr
    (hA.excludes hmin) (hB.excludes fun j hj ↦ hmin j hj.flip) hb hd
  have h₀ : (x - u) 0 = 0 := sub_eq_zero.mpr (hx.trans hu.initial.symm)
  have h₁ : (y - z) 0 = 0 := sub_eq_zero.mpr (hy.trans hz.initial.symm)
  have hf (i) (hi : i < k) := hu.difference he hi
  have hf' (i) (hi : i < k) := hz.difference he' hi
  have hc : EndCut A B v T σ k := (mem_filter.mp (s.min'_mem hs')).2
  rcases hc with hk | ⟨hk, j, hj, h₂, h₃, h₄, h₅⟩
  · have hl : ∀ i : Fin (n + 1), k < i → False := by intro i hi; omega
    have hp := section_zero h.weight h.pos h.first h.second hs.le hr (k := k)
      (x := x - u) (y := y - z) ⟨h₀, fun i hi ↦ (hl i hi).elim, hf⟩
      ⟨h₁, fun i hi ↦ (hl i hi).elim, hf'⟩
    obtain ⟨i, _, hi⟩ := h.left.positive_somewhere (x := x) ⟨0, hx ▸ one_pos⟩
    have hv : 0 ≤ y := (sub_eq_zero.mp hp.2).symm ▸ hn'
    exact (add_pos_of_pos_of_nonneg hi (mul_nonneg hs.le (hv i))).ne' (he i)
  · exact impossible_tail h.left.toColumnZ h.right.toColumnZ hs hu hz hn hn' (Or.inl one_pos)
      he he' h₄ h₅ (h.fades hs.le hr h₀ h₁ (hf) (hf') hk hj h₂ h₃)

/-- The coupled equations at all sites have no solution with both boundary values equal to `1`,
under the same hypotheses; here `StartBound` holds automatically. -/
theorem ShootingPair.no_equal (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ)
    (hx : x 0 = 1) (hy : y 0 = 1)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, (B *ᵥ y) i + σ * x i = 0) : False := by
  exact h.no_pair hs hr hA hB ⟨zero_le_one, le_rfl⟩ (Or.inl le_rfl) hx hy he he'

end ManyBody.InversePositive

end
