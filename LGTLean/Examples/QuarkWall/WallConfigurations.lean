/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexOneWall

/-!
# Fillings of a ring with one defect

Consider a ring whose vertices are divided into two alternating sublattices. The vertices with
`s v = true` are always full. Those with `s v = false`, called free, are full or empty, and `σ`
maps a free vertex to the next one. Let `m` be the number of free vertices, which equals the
number of full ones, and let `m` be odd. The classical energy of a filling `ν` of the free
vertices is the sum over the bonds `(v, σ v)` of

`h/2` if both ends are empty, `0` if exactly one is full, `W - h/2` if both are full

(`wallSum`). For `0 < h < 2W` it is lowest for alternating fillings. Since `m` is odd, there is at
least one exceptional bond, or wall, where two neighbours are both empty or both full.

For `0 < h < W` or `W < h < 2W` the fillings of lowest energy `min (h/2, W - h/2)` have exactly
one wall, of the cheaper kind: empty for `h < W` and full for `h > W`. There is one for each free
vertex `v`, with the wall at `(v, σ v)`, and every other filling has an energy greater by at least
`D`, with `D = min (h, W - h)` in the first case and `D = min (h - W, 2W - h)` in the second.

## Main definitions

* `LGT.YangMills.MatterSites.IsOneWallFamily`: a family of these fillings, labelled by the
  position of the wall.

## Main results

* `LGT.YangMills.MatterSites.IsWallRing.exists_one_wall_family`: its existence.
-/

namespace LGT.YangMills.MatterSites

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {s : V → Bool} {σ : Equiv.Perm V} {e₁ e₂ : V → E}

/-- The fillings `p i` of lowest classical energy on a ring, one for each free vertex `i`:
alternating except at the bond from `i` to `σ i`, whose ends are both empty for `h < W` and both
full for `h > W`. They have the same number `M` of full vertices, and all other fillings have an
energy greater by at least `D`. -/
structure IsOneWallFamily (Λ : Lattice V E) (s : V → Bool) (σ : Equiv.Perm V)
    (h W D : ℝ) (M : ℕ) (p : {v // s v = false} → V → Bool) : Prop where
  /-- Every filling of the family has `M` full vertices, with those of the full sublattice. -/
  number : ∀ i, fullNumber s (p i) = M
  /-- The number of full vertices for an empty wall. -/
  below : h < W → 2 * M + 1 = 3 * (Finset.univ.filter fun v ↦ s v = true).card
  /-- The number of full vertices for a full wall. -/
  above : W < h → 2 * M = 3 * (Finset.univ.filter fun v ↦ s v = true).card + 1
  /-- The ends of the bond `i` are both empty for `h < W` and both full for `h > W`. -/
  wall : ∀ i, p i i = decide (W < h) ∧ p i (σ i) = decide (W < h)
  /-- At every other bond exactly one end is full. -/
  alternating : ∀ i v, s v = false → v ≠ i.val → p i (σ v) = !p i v
  /-- The energy of every filling of the family is `min (h/2, W - h/2)`. -/
  energy : ∀ i, wallSum Λ s h W (p i) = min (h / 2) (W - h / 2)
  /-- Different labels belong to different fillings. -/
  distinct : ∀ i j, (∀ v, s v = false → p i v = p j v) → i = j
  /-- A filling that is not in the family has an energy greater by at least `D`. -/
  gap : ∀ ν : V → Bool, (∃ i, ∀ v, s v = false → p i v = ν v) ∨
    min (h / 2) (W - h / 2) + D ≤ wallSum Λ s h W ν

omit [Fintype V] [DecidableEq V] in
/-- Two lists of ground configurations of the same length agree up to a permutation
of their labels, provided the first list has no repetitions and the second exhausts
the ground configurations. -/
private theorem relabelWallTable {α : Type*} [Finite α] {p p' : α → V → Bool}
    {d : (V → Bool) → ℝ} {e D : ℝ} (hD : 0 < D)
    (hi : ∀ i j, (∀ v, s v = false → p i v = p j v) → i = j) (he : ∀ i, d (p i) = e)
    (hg : ∀ ν, (∃ i, ∀ v, s v = false → p' i v = ν v) ∨ e + D ≤ d ν) :
    (∀ i, ∃ j, ∀ v, s v = false → p' j v = p i v) ∧
    ∀ ν, (∃ i, ∀ v, s v = false → p i v = ν v) ∨ e + D ≤ d ν := by
  have ht : ∀ i, ∃ j, ∀ v, s v = false → p' j v = p i v := fun i ↦
    (hg (p i)).resolve_right (by rw [he]; linarith)
  refine ⟨ht, ?_⟩
  choose t h using ht
  have hi' : Function.Injective t := fun i j h' ↦
    hi i j fun v hv ↦ by rw [← h i v hv, ← h j v hv, h']
  intro ν
  refine (hg ν).imp (fun ⟨j, hj⟩ ↦ ?_) id
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hi' j
  exact ⟨i, fun v hv ↦ (h i v hv).symm.trans (hj v hv)⟩

/-- On a ring with an odd number of free vertices let `0 < D`, and either `h < W` and
`D = min (h, W - h)`, or `W < h` and `D = min (h - W, 2W - h)`. Then there are a number `M` and a
family of fillings with one wall at each position which have the lowest energy, while all others
have an energy greater by at least `D`. -/
theorem IsWallRing.exists_one_wall_family (hR : IsWallRing Λ s σ e₁ e₂)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = 2)
    (hodd : (Finset.univ.filter fun v ↦ s v = true).card % 2 = 1)
    {h W D : ℝ} (hD : 0 < D)
    (hd : h < W ∧ D = min h (W - h) ∨ W < h ∧ D = min (h - W) (2 * W - h)) :
    ∃ M p, IsOneWallFamily Λ s σ h W D M p := by
  classical
  obtain ⟨p, hcount, hw, hi, -⟩ := exists_empty_walls hR hs hq hodd
  let ℓ := (Finset.univ.filter fun v ↦ s v = true).card
  have hpos : 0 < h ∧ h < 2 * W := by
    rcases hd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rw [lt_min_iff] at hD <;> constructor <;> linarith
  have h0 : ∀ i, p i i = false ∧ p i (σ i) = false := fun i ↦ by
    have hc := (hw i).1
    rw [hR.fullNeighbours_eq _ i.property] at hc
    cases h1 : p i i <;> cases h2 : p i (σ i) <;> simp [h1, h2] at hc ⊢
  have h1 : ∀ i v, s v = false → v ≠ i.val → p i (σ v) = !p i v := fun i v hv hne ↦ by
    have hc := (hw i).2 _ (s_fullEnd hs (e₁ v)) fun h ↦ hne (hR.injective _ _ hv i.property h)
    rw [hR.fullNeighbours_eq _ hv] at hc
    cases h1 : p i v <;> cases h2 : p i (σ v) <;> simp [h1, h2] at hc ⊢
  have he : ∀ i a, wallSum Λ s a W (p i) = a / 2 := fun i a ↦ by
    rw [wallSum, Finset.sum_eq_single (fullEnd Λ s (e₁ i)) (fun z _ hne ↦ ?_)
      (by simp), ite_eq_left (s_fullEnd hs _), (hw i).1]
    · rfl
    · split_ifs with hz
      · rw [(hw i).2 _ hz hne]
        rfl
      · rfl
  rcases hd with ⟨hl, rfl⟩ | ⟨hu, rfl⟩
  · obtain ⟨p', -, -, -, hg⟩ := exists_empty_wall_states hR hs hq hodd hpos.1.le hpos.2.le
    have hgap := (relabelWallTable hD hi (fun i ↦ he i h) hg).2
    have hmin : min (h / 2) (W - h / 2) = h / 2 := min_eq_left (by linarith)
    refine ⟨ℓ + (ℓ - 1) / 2, p, fun i ↦ ?_, fun _ ↦ by unfold ℓ; omega, fun _ ↦ by linarith,
      fun i ↦ ?_, h1, fun i ↦ by rw [hmin, he], hi, by rwa [hmin]⟩
    · rw [fullNumber_eq]
      have := hcount i
      unfold ℓ
      omega
    · simpa only [decide_eq_false (not_lt_of_ge hl.le)] using h0 i
  · let r := fun i v ↦ !p i v
    have hir : ∀ i j, (∀ v, s v = false → r i v = r j v) → i = j :=
      fun i j hh ↦ hi i j fun v hv ↦ Bool.not_inj (hh v hv)
    have her : ∀ i, wallSum Λ s h W (r i) = W - h / 2 := fun i ↦ by
      unfold r
      rw [hR.wallSum_not, he]
      ring
    obtain ⟨p', hc, -, -, hg⟩ := exists_full_wall_states hR hs hq hodd hpos.1.le hpos.2.le
    obtain ⟨ht, hgap⟩ := relabelWallTable hD hir her hg
    have hmin : min (h / 2) (W - h / 2) = W - h / 2 := min_eq_right (by linarith)
    refine ⟨ℓ + (ℓ + 1) / 2, r, fun i ↦ ?_, fun _ ↦ by linarith, fun _ ↦ by unfold ℓ; omega,
      fun i ↦ ?_, fun i v hv hne ↦ ?_, fun i ↦ by rw [hmin, her], hir, by rwa [hmin]⟩
    · obtain ⟨j, hj⟩ := ht i
      have hfr : freeNumber s (r i) = freeNumber s (p' j) :=
        congrArg Finset.card (Finset.filter_congr fun v _ ↦ and_congr_right fun hv ↦ by
          rw [hj v hv])
      rw [fullNumber_eq, hfr]
      have := hc j
      unfold ℓ
      omega
    · simp [r, (h0 i).1, (h0 i).2, hu]
    · simp [r, h1 i v hv hne]

end LGT.YangMills.MatterSites
