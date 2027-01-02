/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.EndpointSection

/-!
# A simplicity criterion for products of two five-diagonal matrices

Choose the first cut with a sufficiently weak tail, or the last
site if there is no such cut. Before it, the local bounds rule
out zeros of the two solutions with positive left boundary values.
At the cut the transmission estimate controls their difference
from a hypothetical full solution with those values.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}
variable {v p q : Fin (n + 1) → ℝ} {o i j l : Fin (n + 1)}
variable {T : ℝ}

/-- A cut certified either by reaching the end or by tail bounds. -/
def EndCut (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) (T σ : ℝ) (k : Fin (n + 1)) : Prop :=
  k.val = n ∨ (2 ≤ k.val ∧ ∃ j : Fin (n + 1), k.val + 1 = j.val ∧
    15 * v k ≤ 2 * T ∧ 15 * v j ≤ 2 * T ∧
    TailBudget A k (9 * σ / 20) ∧ TailBudget B k (9 * σ / 20))

theorem EndCut.flip (h : EndCut A B v T σ k) : EndCut B A v T σ k := by
  rcases h with h | ⟨hk, j, hj, h₁, h₂, h₃, h₄⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk, j, hj, h₁, h₂, h₄, h₃⟩

/-- The local contact inequalities need only imply a weak tail.
They need not rule out every contact on the whole chain. -/
structure Stops (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v p q : Fin (n + 1) → ℝ) (T σ : ℝ) : Prop where
  start : ∀ j l : Fin (n + 1), 1 = j.val → j.val + 1 = l.val → B 0 0 + σ < p l * q j
  inner : ∀ o i j l : Fin (n + 1), o.val + 1 = i.val → i.val + 1 = j.val →
    j.val + 1 = l.val → ∀ t ≤ σ ^ 2, ∀ a b c d e,
    Contact (p l) (q j) (p i) (q i + v o) (A i i) (B i i) (A o o) (v i) (v o)
      (B o o - backwardMass B o) t a b c d e → EndCut A B v T σ j

theorem Stops.excludes (h : Stops A B v p q T σ)
    (hk : ∀ j, EndCut A B v T σ j → k ≤ j) :
    Excludes A B v p q k σ := by
  refine ⟨h.start, ?_⟩
  intro o i j l h₀ h₁ h₂ hl t ht a b c d e h'
  have := hk j (h.inner o i j l h₀ h₁ h₂ t ht a b c d e h')
  omega

/-- No solution with boundary ratio in the excluded interval. -/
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

/-- No coupled solution with equal unit boundary data. Consequently
one linear sample suffices on a product eigenspace. -/
theorem ShootingPair.no_equal (h : ShootingPair A B w v p q T)
    (hs : 0 < σ) (hr : σ ≤ T ^ 2)
    (hA : Stops A B v p q T σ) (hB : Stops B A v q p T σ)
    (hx : x 0 = 1) (hy : y 0 = 1)
    (he : ∀ i, (A *ᵥ x) i + σ * y i = 0)
    (he' : ∀ i, (B *ᵥ y) i + σ * x i = 0) : False := by
  exact h.no_pair hs hr hA hB ⟨zero_le_one, le_rfl⟩ (Or.inl le_rfl) hx hy he he'

end ManyBody.InversePositive

end
