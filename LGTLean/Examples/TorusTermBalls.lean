/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTorus
import LGTLean.Net.LocalNetPropagation

/-!
# The growth of the balls of the terms on the hypercubic torus

The plaquettes and the hopping terms on the torus `(ℤ/L)^D` act on links and vertices whose
coordinates differ by at most one. So the terms that are reached from a set `Y` of links and
vertices in fewer than `R` steps through overlapping supports act on at most
`|Y| (D + 1) 2^D (R + 1)^D` links and vertices, for every side `L`
(`LGT.YangMills.MatterSites.card_union_ball_hypercubicTorus_le`).
-/

open ManyBody

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {L D : ℕ}

/-- The vertex of a site: a vertex itself, or the vertex where a link begins. -/
def torusBase : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → Fin D → ZMod L :=
  Sum.elim Prod.fst id

/-- Two vertices of the torus whose coordinates differ by at most `R`. -/
def IsNearVertex (R : ℕ) (x y : Fin D → ZMod L) : Prop :=
  ∃ z : Fin D → ℤ, (∀ i, z i ∈ Finset.Icc (-(R : ℤ)) R) ∧ ∀ i, y i = x i + (z i : ZMod L)

theorem IsNearVertex.trans {R R' : ℕ} {x y w : Fin D → ZMod L} (h : IsNearVertex R x y)
    (h' : IsNearVertex R' y w) : IsNearVertex (R + R') x w := by
  obtain ⟨z, hz, hy⟩ := h
  obtain ⟨z', hz', hw⟩ := h'
  refine ⟨fun i ↦ z i + z' i, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := Finset.mem_Icc.1 (hz i)
    have h2 := Finset.mem_Icc.1 (hz' i)
    rw [Finset.mem_Icc]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [hw, hy]; push_cast; ring

theorem IsNearVertex.refl (R : ℕ) (x : Fin D → ZMod L) : IsNearVertex R x x :=
  ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Vertices whose coordinates are those of `x` or larger by one are near each other. -/
theorem isNearVertex_of_eq_or {x y y' : Fin D → ZMod L} (h : ∀ i, y i = x i ∨ y i = x i + 1)
    (h' : ∀ i, y' i = x i ∨ y' i = x i + 1) : IsNearVertex 1 y y' := by
  classical
  have h1 : ∀ i, ∃ z : ℤ, z ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) ∧ y' i = y i + (z : ZMod L) := by
    intro i
    rcases h i with h1 | h1 <;> rcases h' i with h2 | h2
    · exact ⟨0, by simp, by rw [h1, h2]; simp⟩
    · exact ⟨1, by simp, by rw [h1, h2]; simp⟩
    · exact ⟨-1, by simp, by rw [h1, h2]; simp⟩
    · exact ⟨0, by simp, by rw [h1, h2]; simp⟩
  choose z hz hy using h1
  exact ⟨z, hz, hy⟩

variable [NeZero L]

/-- The coordinates of the sites of a term. -/
theorem torusBase_eq_or (i : ((Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}) ⊕
      ((Fin D → ZMod L) × Fin D)) : ∃ x : Fin D → ZMod L,
    ∀ s ∈ fermionSites (hypercubicSquares L D) i, ∀ l, torusBase s l = x l ∨
      torusBase s l = x l + 1 := by
  classical
  have hstep : ∀ (x : Fin D → ZMod L) (μ l : Fin D), (x + Pi.single μ 1 : Fin D → ZMod L) l = x l ∨
      (x + Pi.single μ 1 : Fin D → ZMod L) l = x l + 1 := fun x μ l ↦ by
    by_cases h : l = μ
    · subst h; exact .inr (by simp)
    · exact .inl (by simp [h])
  rcases i with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ | ⟨x, μ⟩
  · refine ⟨x, fun s hs l ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
    change e ∈ (hypercubicPlaquette x μ ν).links at he
    rw [links_hypercubicPlaquette] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact hstep x _ l
    · exact hstep x _ l
    · exact .inl rfl
  · refine ⟨x, fun s hs l ↦ ?_⟩
    change s ∈ hopSites (hypercubicTorus L D) (x, μ) at hs
    simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact hstep x _ l

/-- The sites of one term are near each other. -/
theorem isNearVertex_of_mem {i : ((Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}) ⊕
      ((Fin D → ZMod L) × Fin D)} {s s' : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)}
    (hs : s ∈ fermionSites (hypercubicSquares L D) i)
    (hs' : s' ∈ fermionSites (hypercubicSquares L D) i) :
    IsNearVertex 1 (torusBase s) (torusBase s') := by
  obtain ⟨x, hx⟩ := torusBase_eq_or i
  exact isNearVertex_of_eq_or (hx s hs) (hx s' hs')

/-- The sites of a term reached in `r` steps. -/
theorem exists_isNearVertex_of_mem_reach
    {Y : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))} (r : ℕ) :
    ∀ i ∈ reach (fermionSites (hypercubicSquares L D)) Y r,
      ∀ s ∈ fermionSites (hypercubicSquares L D) i,
        ∃ y ∈ Y, IsNearVertex (r + 1) (torusBase y) (torusBase s) := by
  induction r with
  | zero =>
    intro i hi s hs
    obtain ⟨y, hy, hyY⟩ := Finset.not_disjoint_iff.1 (mem_reach_zero.1 hi)
    exact ⟨y, hyY, by simpa using isNearVertex_of_mem hy hs⟩
  | succ r ih =>
    intro i hi s hs
    obtain ⟨j, hj, hij⟩ := mem_reach_succ.1 hi
    obtain ⟨s', hs'j, hs'i⟩ := Finset.not_disjoint_iff.1 (mem_near.1 hij)
    obtain ⟨y, hy, h1⟩ := ih j hj s' hs'j
    exact ⟨y, hy, h1.trans (isNearVertex_of_mem hs'i hs)⟩

/-- **The growth of the balls.** -/
theorem card_union_ball_hypercubicTorus_le
    (Y : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))) (R : ℕ) :
    ((Y ∪ (ball (fermionSites (hypercubicSquares L D)) Y R).biUnion
      (fermionSites (hypercubicSquares L D))).card : ℝ) ≤
        Y.card * ((D + 1) * 2 ^ D) * ((R : ℝ) + 1) ^ D := by
  classical
  set U := Y ∪ (ball (fermionSites (hypercubicSquares L D)) Y R).biUnion
    (fermionSites (hypercubicSquares L D)) with hU
  -- every site of `U` is near a site of `Y`
  have h1 : ∀ s ∈ U, ∃ y ∈ Y, IsNearVertex R (torusBase y) (torusBase s) := fun s hs ↦ by
    rcases Finset.mem_union.1 hs with h | h
    · exact ⟨s, h, .refl _ _⟩
    · obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.1 h
      obtain ⟨r, hr, hi⟩ := mem_ball.1 hi
      obtain ⟨y, hy, z, hz, h2⟩ := exists_isNearVertex_of_mem_reach r i hi s hsi
      refine ⟨y, hy, z, fun l ↦ ?_, h2⟩
      have h3 := Finset.mem_Icc.1 (hz l)
      have h4 : ((r + 1 : ℕ) : ℤ) ≤ R := by exact_mod_cast hr
      exact Finset.mem_Icc.2 ⟨by linarith [h3.1], h3.2.trans h4⟩
  let Z : Finset (Fin D → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(R : ℤ)) R
  let site : (Fin D → ZMod L) → Option (Fin D) → ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) :=
    fun x o ↦ o.elim (.inr x) fun μ ↦ .inl (x, μ)
  have h2 : U ⊆ ((Y ×ˢ Z) ×ˢ (Finset.univ : Finset (Option (Fin D)))).image
      fun q ↦ site (fun l ↦ torusBase q.1.1 l + (q.1.2 l : ZMod L)) q.2 := fun s hs ↦ by
    obtain ⟨y, hy, z, hz, h3⟩ := h1 s hs
    have h4 : (fun l ↦ torusBase y l + (z l : ZMod L)) = torusBase s :=
      funext fun l ↦ (h3 l).symm
    have h5 : (y, z) ∈ Y ×ˢ Z := Finset.mem_product.2 ⟨hy, Fintype.mem_piFinset.2 hz⟩
    rcases s with ⟨x, μ⟩ | x
    · exact Finset.mem_image.2 ⟨((y, z), some μ), Finset.mem_product.2 ⟨h5, Finset.mem_univ _⟩, by
        simp only [h4]; rfl⟩
    · exact Finset.mem_image.2 ⟨((y, z), none), Finset.mem_product.2 ⟨h5, Finset.mem_univ _⟩, by
        simp only [h4]; rfl⟩
  have h3 : Z.card = (2 * R + 1) ^ D := by
    simp only [Z, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have h4 := (Finset.card_le_card h2).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_product, h3, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin] at h4
  have h5 : ((2 * R + 1 : ℕ) : ℝ) ^ D ≤ 2 ^ D * ((R : ℝ) + 1) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) D
  calc (U.card : ℝ) ≤ ((Y.card * (2 * R + 1) ^ D * (D + 1) : ℕ) : ℝ) := by exact_mod_cast h4
    _ = Y.card * ((2 * R + 1 : ℕ) : ℝ) ^ D * (D + 1) := by push_cast; ring
    _ ≤ Y.card * (2 ^ D * ((R : ℝ) + 1) ^ D) * (D + 1) := by gcongr
    _ = _ := by ring

end MatterSites

end YangMills

end LGT

end
