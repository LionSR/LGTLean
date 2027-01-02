/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterMoments
import LGTLean.Net.TorusPotential

/-!
# Two phases on the torus `(ℤ/L)^d`: the part of a component in the change of the phase

Let `K` be a set of cells of the torus `(ℤ/L)^d`, and let the other cells be of two kinds, such that
two of them in one cube of `2 ^ d` cells are of the same kind. Take the change of the kind from a
cell to its neighbour, as an element of `ℤ/2`. Each connected component of `K` has its own part of
this field, the changes at its cells.

* `LGT.TorusClusters.part_fluxFree`: a part has no flux, since in a square there are cells of at
  most one component.
* `LGT.TorusClusters.sum_part`: the parts add up to the whole change.
* `LGT.TorusClusters.exists_line`: a component with less than `L ^ (d - 1)` cells misses a line in
  each direction, so its part is the gradient of a potential with values in `ℤ/2`
  (`LGT.TorusPotential.exists_potential`).

The estimates from it are in `LGTLean/Net/SliceClusters.lean`. For `d = 2` see also
`LGTLean/Net/PlanarClusters.lean`.
-/

open Finset Function

noncomputable section

namespace LGT.TorusClusters

open RandomClusters TorusPotential

variable {L d : ℕ}

/-- The cells of a cube. -/
def InBox (p a : Fin d → ZMod L) : Prop := ∀ i, a i = p i ∨ a i = p i + 1

/-- Two cells are neighbours if they belong to one cube. -/
def boxGraph (L d : ℕ) : SimpleGraph (Fin d → ZMod L) where
  Adj a b := a ≠ b ∧ ∃ p, InBox p a ∧ InBox p b
  symm := ⟨fun _ _ ⟨h, p, h1, h2⟩ ↦ ⟨h.symm, p, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem inBox_self (p : Fin d → ZMod L) : InBox p p := fun _ ↦ .inl rfl

theorem inBox_step (p : Fin d → ZMod L) (i : Fin d) : InBox p (p + step L i) := fun j ↦ by
  by_cases h : j = i
  · subst h
    exact .inr (by simp)
  · exact .inl (by simp [step_ne h])

theorem inBox_step_step (p : Fin d → ZMod L) {i j : Fin d} (hij : i ≠ j) :
    InBox p (p + step L i + step L j) := fun k ↦ by
  by_cases h : k = i
  · subst h
    exact .inr (by simp [step_ne hij])
  · by_cases h' : k = j
    · subst h'
      exact .inr (by simp [step_ne h])
    · exact .inl (by simp [step_ne h, step_ne h'])

open scoped Classical in
/-- The number of the neighbours. -/
theorem degree_boxGraph_le [NeZero L] (a : Fin d → ZMod L) : (boxGraph L d).degree a ≤ 3 ^ d := by
  set φ : (Fin d → Fin 3) → Fin d → ZMod L := fun z i ↦ a i + ((z i : ℕ) : ZMod L) - 1 with hφ
  have h1 : (boxGraph L d).neighborFinset a ⊆ univ.image φ := fun b hb ↦ by
    have hadj : (boxGraph L d).Adj a b := by simpa using hb
    obtain ⟨-, p, h1, h2⟩ := hadj
    have h3 : ∀ i, ∃ z : Fin 3, b i = a i + ((z : ℕ) : ZMod L) - 1 := fun i ↦ by
      rcases h1 i with h1 | h1 <;> rcases h2 i with h2 | h2 <;> rw [h1, h2]
      · exact ⟨1, by simp⟩
      · refine ⟨2, ?_⟩
        change p i + 1 = p i + ((2 : ℕ) : ZMod L) - 1
        push_cast
        ring
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    choose z hz using h3
    exact mem_image.2 ⟨z, mem_univ _, funext fun i ↦ (hz i).symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (card_le_card h1).trans (card_image_le.trans (by simp))

/-! ### The part of a component -/

variable {K : Finset (Fin d → ZMod L)} {κ : (Fin d → ZMod L) → ZMod 2}

/-- The part of the change at the cells of `γ`. -/
def part (κ : (Fin d → ZMod L) → ZMod 2) (γ : Finset (Fin d → ZMod L)) (x : Fin d → ZMod L)
    (i : Fin d) : ZMod 2 := if x ∈ γ ∨ x + step L i ∈ γ then grad κ x i else 0

/-- In a cube with a cell of a component the part is the whole change. -/
theorem part_eq_grad (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (Fin d → ZMod L)} (hγ : γ ∈ clusters (boxGraph L d) K) {p c x : Fin d → ZMod L}
    (hc : InBox p c) (hcγ : c ∈ γ) {i : Fin d} (hx : InBox p x) (hx' : InBox p (x + step L i)) :
    part κ γ x i = grad κ x i := by
  have h1 : ∀ a, InBox p a → a ∈ K → a ∈ γ := fun a ha haK ↦ by
    by_cases h : c = a
    · exact h ▸ hcγ
    · exact mem_of_adj hγ hcγ haK ⟨h, p, hc, ha⟩
  unfold part
  split_ifs with h
  · rfl
  · push Not at h
    rw [grad, hκ p x _ hx hx' (fun h2 ↦ h.1 (h1 _ hx h2)) fun h2 ↦ h.2 (h1 _ hx' h2)]
    exact (CharTwo.add_self_eq_zero _).symm

/-- **The part of a component has no flux.** -/
theorem part_fluxFree (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (Fin d → ZMod L)} (hγ : γ ∈ clusters (boxGraph L d) K) : FluxFree (part κ γ) :=
  fun x i j ↦ by
    by_cases hij : i = j
    · rw [hij]
    have b0 := inBox_self x
    have b1 := inBox_step x i
    have b2 := inBox_step x j
    have b3 := inBox_step_step x hij
    have b4 := inBox_step_step x (Ne.symm hij)
    by_cases h : ∃ c, InBox x c ∧ c ∈ γ
    · obtain ⟨c, hc, hcγ⟩ := h
      rw [part_eq_grad hκ hγ hc hcγ b0 b1, part_eq_grad hκ hγ hc hcγ b1 b3,
        part_eq_grad hκ hγ hc hcγ b0 b2, part_eq_grad hκ hγ hc hcγ b2 b4]
      exact fluxFree_grad κ x i j
    · push Not at h
      have h1 : ∀ a i, InBox x a → InBox x (a + step L i) → part κ γ a i = 0 := fun a i ha hb ↦
        ite_eq_right fun h2 ↦ h2.elim (h a ha) (h _ hb)
      rw [h1 _ _ b0 b1, h1 _ _ b1 b3, h1 _ _ b0 b2, h1 _ _ b2 b4]

/-- **The parts add up to the whole change.** -/
theorem sum_part (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    (x : Fin d → ZMod L) (i : Fin d) :
    ∑ γ ∈ clusters (boxGraph L d) K, part κ γ x i = grad κ x i := by
  have hp1 := inBox_self x
  have hp2 := inBox_step x i
  by_cases h : ∃ c, InBox x c ∧ c ∈ K ∧ (c = x ∨ c = x + step L i)
  · obtain ⟨c, hc, hcK, -⟩ := h
    have h1 := clusterAt_mem (G := boxGraph L d) hcK
    have h2 := self_mem_clusterAt (G := boxGraph L d) hcK
    have h3 : ∀ γ ∈ clusters (boxGraph L d) K, γ ≠ clusterAt (boxGraph L d) K c →
        part κ γ x i = 0 := fun γ hγ hne ↦ by
      have h4 : ∀ a, InBox x a → a ∈ γ → False := fun a ha haγ ↦ by
        have h5 : c ∈ γ := by
          by_cases h6 : a = c
          · exact h6 ▸ haγ
          · exact mem_of_adj hγ haγ hcK ⟨h6, x, ha, hc⟩
        exact disjoint_left.1 (disjoint_clusters hγ h1 hne) h5 h2
      exact ite_eq_right fun h3 ↦ h3.elim (h4 _ hp1) (h4 _ hp2)
    rw [sum_eq_single_of_mem _ h1 h3]
    exact part_eq_grad hκ h1 hc h2 hp1 hp2
  · push Not at h
    have h1 : x ∉ K := fun hK ↦ (h x hp1 hK).1 rfl
    have h2 : x + step L i ∉ K := fun hK ↦ (h _ hp2 hK).2 rfl
    rw [grad, hκ x x _ hp1 hp2 h1 h2, CharTwo.add_self_eq_zero]
    refine sum_eq_zero fun γ hγ ↦ ite_eq_right fun h3 ↦ ?_
    exact h3.elim (fun h4 ↦ h1 (subset_of_mem_clusters hγ h4))
      fun h4 ↦ h2 (subset_of_mem_clusters hγ h4)

/-! ### Lines without cells of a component -/

variable [NeZero L]

/-- Few cells miss a line in each direction. -/
theorem exists_line {γ : Finset (Fin d → ZMod L)} (hγ : L * #γ < L ^ d) (i : Fin d) :
    ∃ x, ∀ n : ℕ, x + n • step L i ∉ γ := by
  by_contra! h
  have h1 : (univ : Finset (Fin d → ZMod L)) ⊆ (range L ×ˢ γ).image fun q ↦ q.2 - q.1 • step L i :=
    fun x _ ↦ by
      obtain ⟨n, hn⟩ := h x
      have h2 : (n % L) • step L i = n • step L i := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [step_ne hj]
      refine mem_image.2 ⟨(n % L, x + n • step L i), mem_product.2
        ⟨mem_range.2 (Nat.mod_lt _ (NeZero.pos L)), hn⟩, ?_⟩
      simp only [h2]
      ring
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, card_product, card_range] at h2
  omega

end LGT.TorusClusters

end
