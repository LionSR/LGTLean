/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ContourSea

/-!
# Chains of cells with a common face or a common edge

`LGT.ContourField.IsTwoPhase.square_chain_le`: `LGT.ContourField.IsTwoPhase.chain_le` for chains of
cells outside of `A` where each cell belongs to one square of four cells with the next one, so that
they have a common face or only a common edge. These are the chains that separate the parts of `A`.

*Proof.* The potential of a contour has the same value in two cells of a square that are both
outside of `A` (`LGT.ContourField.potential_eq_of_square`): if the other two cells are in `A`, the
two faces on the way belong to one contour, so they both change the value or both do not.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.ContourField

variable {L : ℕ} [NeZero L] {X : Set (TorusSite 3 L)} {γ : Finset (Face L)}

/-- Two faces at one square, both in the boundary, belong to the same contour. -/
theorem mem_iff_of_square (hγ : γ ∈ contours X) {a b : Face L} (ha : a ∈ boundary X)
    (hb : b ∈ boundary X) {z : TorusSite 3 L} {i j : Fin 3} (ha' : a ∈ square z i j)
    (hb' : b ∈ square z i j) : a ∈ γ ↔ b ∈ γ := by
  have key : ∀ a b : Face L, a ∈ boundary X → b ∈ boundary X → a ∈ square z i j →
      b ∈ square z i j → a ∈ γ → b ∈ γ := fun a b _ hb ha' hb' h ↦ by
    by_cases hab : a = b
    · rwa [← hab]
    rw [eq_contourAt hγ h]
    exact mem_contourAt.2 ⟨hb, .single ⟨⟨hab, z, i, j, ha', hb'⟩, hb⟩⟩
  exact ⟨key a b ha hb ha' hb', key b a hb ha hb' ha'⟩

/-- The two cells belong to the square with the corner `z` and the directions `i`, `j`. -/
def InSquare (z : TorusSite 3 L) (i j : Fin 3) (x : TorusSite 3 L) : Prop :=
  x = z ∨ x = z + torusUnit i ∨ x = z + torusUnit j ∨ x = z + torusUnit i + torusUnit j

/-- **The potential of a contour has one value in the cells of a square outside of `X`.** -/
theorem potential_eq_of_square (hγ : γ ∈ contours X) (hL : 2 * #γ ≤ L) {z x y : TorusSite 3 L}
    {i j : Fin 3} (hx : InSquare z i j x) (hy : InSquare z i j y) (hxX : x ∉ X) (hyX : y ∉ X) :
    potential γ x = potential γ y := by
  obtain ⟨h5, -⟩ := potential_spec hγ hL
  set ψ := potential γ with hψ
  have hgrad : ∀ u k, ψ u + ψ (u + torusUnit k) = fieldOf γ (u, k) := fun u k ↦ congrFun h5 (u, k)
  -- a step outside of `X`
  have hstep : ∀ u k, u ∉ X → u + torusUnit k ∉ X → ψ u = ψ (u + torusUnit k) := fun u k hu hu' ↦ by
    have h1 := hgrad u k
    have h2 : fieldOf γ (u, k) = 0 := ite_eq_right fun h ↦
      (mem_boundary.1 (subset_boundary hγ h)) (iff_of_false hu hu')
    rw [h2] at h1
    exact CharTwo.add_eq_zero.1 h1
  -- two steps through a cell of `X`
  have hfield : ∀ a b : Face L, a ∈ boundary X → b ∈ boundary X → a ∈ square z i j →
      b ∈ square z i j → fieldOf γ a = fieldOf γ b := fun a b ha hb ha' hb' ↦ by
    simp only [fieldOf, mem_iff_of_square hγ ha hb ha' hb']
  have hcomm : z + torusUnit j + torusUnit i = z + torusUnit i + torusUnit j := add_right_comm _ _ _
  have s1 : (z, i) ∈ square z i j := by simp [square]
  have s2 : (z, j) ∈ square z i j := by simp [square]
  have s3 : (z + torusUnit i, j) ∈ square z i j := by simp [square]
  have s4 : (z + torusUnit j, i) ∈ square z i j := by simp [square]
  have hdiag : z ∉ X → z + torusUnit i + torusUnit j ∉ X →
      ψ z = ψ (z + torusUnit i + torusUnit j) := fun h1 h2 ↦ by
    by_cases h3 : z + torusUnit i ∈ X
    · have h4 := hfield (z, i) (z + torusUnit i, j) (mem_boundary.2 fun h ↦ h1 (h.2 h3))
        (mem_boundary.2 fun h ↦ h2 (h.1 h3)) s1 s3
      rw [← hgrad, ← hgrad, add_comm (ψ z)] at h4
      exact add_left_cancel h4
    · exact (hstep z i h1 h3).trans (hstep _ j h3 h2)
  have hdiag' : z + torusUnit i ∉ X → z + torusUnit j ∉ X →
      ψ (z + torusUnit i) = ψ (z + torusUnit j) := fun h1 h2 ↦ by
    by_cases h3 : z ∈ X
    · have h4 := hfield (z, i) (z, j) (mem_boundary.2 fun h ↦ h1 (h.1 h3))
        (mem_boundary.2 fun h ↦ h2 (h.1 h3)) s1 s2
      rw [← hgrad, ← hgrad] at h4
      exact add_left_cancel h4
    · exact (hstep z i h3 h1).symm.trans (hstep z j h3 h2)
  have h24 : z + torusUnit j ∉ X → z + torusUnit i + torusUnit j ∉ X →
      ψ (z + torusUnit j) = ψ (z + torusUnit i + torusUnit j) :=
    fun h1 h2 ↦ by
      rw [← hcomm] at h2 ⊢
      exact hstep _ i h1 h2
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · rfl
  · exact hstep _ i hxX hyX
  · exact hstep _ j hxX hyX
  · exact hdiag hxX hyX
  · exact (hstep _ i hyX hxX).symm
  · rfl
  · exact hdiag' hxX hyX
  · exact hstep _ j hxX hyX
  · exact (hstep _ j hyX hxX).symm
  · exact (hdiag' hyX hxX).symm
  · rfl
  · exact h24 hxX hyX
  · exact (hdiag hyX hxX).symm
  · exact (hstep _ j hyX hxX).symm
  · exact (h24 hyX hxX).symm
  · rfl

/-- A long chain in the complement of a sea forces a large contour, even if consecutive
cells of the chain only share an edge. -/
theorem IsSea.exists_contour_of_square_chain {K m : ℕ} (h : IsSea K X)
    (hKL : 2 * K ≤ L) {b : TorusSite 3 L}
    (hc : b ∉ X ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∉ X ∧ y ∉ X ∧ ∃ z i j, InSquare z i j x ∧ InSquare z i j y) b b' ∧
        ∃ i, 4 * m ≤ (b' i - b i).valMinAbs.natAbs) :
    ∃ γ ∈ contours X, m ≤ #γ ∧ ∃ a ∈ γ, ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * #γ := by
  classical
  obtain ⟨hb, b', hchain, i, hi⟩ := hc
  have h3 := h.2 b
  rw [indicator, ite_eq_right hb] at h3
  obtain ⟨γ, hγ, h4⟩ : ∃ γ ∈ contours X, potential γ b ≠ 0 := by
    by_contra! h5
    rw [sum_eq_zero h5, add_zero] at h3
    exact zero_ne_one h3
  have hsmall := (Nat.mul_le_mul_left 2 (h.1 γ hγ)).trans hKL
  obtain ⟨-, h6⟩ := potential_spec hγ hsmall
  have h7 : potential γ b' = potential γ b := by
    clear hi
    induction hchain with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, z, i, j, h8, h9⟩ := hxy
      exact (potential_eq_of_square hγ hsmall h9 h8 hy hx).trans ih
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (IsConnectedSet.card_pos (connected_of_mem_contours hγ))
  have h8 : ∀ x, potential γ x ≠ 0 → ∀ i, (a.1 i - x i).valMinAbs.natAbs ≤ 2 * #γ := fun x hx i ↦ by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact h6 x hx a ha i
  refine ⟨γ, hγ, ?_, a, ha, h8 b h4⟩
  have h9 := h6 b' (by rwa [h7]) a ha i
  have h10 := h8 b h4 i
  have h12 := (ZMod.natAbs_valMinAbs_add_le (b' i - a.1 i) (a.1 i - b i)).trans
    (Int.natAbs_add_le _ _)
  rw [sub_add_sub_cancel] at h12
  omega

variable {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} {A B : Ω → Set (TorusSite 3 L)} {v : ℝ}

/-- **Chains of cells outside of `A` are short, unless `B` has the part `3/4` of the cells**, also
if two cells of the chain have only an edge in common. -/
theorem IsTwoPhase.square_chain_le (H : IsTwoPhase ρ A B v) (hv : 0 ≤ v)
    (hw : 13122 * v ≤ 1 / 192000) {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K
        ≤ L) (b : TorusSite 3 L) (m : ℕ) :
    eventWeight ρ {ω | b ∉ A ω ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∉ A ω ∧ y ∉ A ω ∧ ∃ z i j, InSquare z i j x ∧ InSquare z i j y) b b' ∧
        ∃ i, 4 * m ≤ (b' i - b i).valMinAbs.natAbs} ≤
      eventWeight ρ {ω | 3 * L ^ 3 ≤ 4 * Set.ncard (B ω)} + ((1 / 4) ^ L ^ 3 +
        6 * L ^ 3 * (13122 * v) ^ (K + 1) + Real.exp (-(L ^ 3 / (4000 * K ^ 3)))) +
          750 * (104976 * v) ^ m := by
  classical
  refine le_trans (eventWeight_mono H.nonneg (T := {ω | ¬ IsSea K (A ω)} ∪
    {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ m ≤ #γ ∧
      ∃ a ∈ γ, ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * #γ}) fun ω hω ↦ ?_)
    ((eventWeight_union_le H.nonneg _ _).trans
      (add_le_add (H.not_sea_le hv hw hK hKL) (H.near_le hv hw b m)))
  by_cases h : IsSea K (A ω)
  swap
  · exact .inl h
  obtain ⟨γ, hγ, hm, ha⟩ := h.exists_contour_of_square_chain hKL hω
  exact .inr ⟨γ, connected_of_mem_contours hγ, subset_boundary hγ, hm, ha⟩

end LGT.ContourField

end
