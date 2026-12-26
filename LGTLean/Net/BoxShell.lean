/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells

/-!
# What an inner box sees of the open elements outside

Let `Λ_s` be a sub-box of the box. The random clusters outside of it are seen in `Λ_s` only through
the space `U` of the chains on the links of `Λ_s` that are in the span of the open plaquettes and
links outside. If a shell around `Λ_s` separates it from the rest, then `U` depends only on the open
elements in the shell.

* `LGT.CubicCells.openSpan_inf_le`: **the shell.** Let `R` be a set of cubes such that a closed
  plaquette with one side in `R` has both sides in `R`, and let the open links be of two kinds
  without common vertices: those whose cycles, together with links of `Λ_s`, bound surfaces with
  closed plaquettes at `R` only, and those whose cycles bound surfaces without closed plaquettes at
  `R`. If a second set of open elements has the same closed plaquettes at `R` and the same links of
  the first kind, it spans all chains on the links of `Λ_s` that the first one spans.
* `LGT.CubicCells.exists_surface_of_attached`: the surfaces for cycles of links in `Λ_s` and in
  clusters in sub-boxes.

No linking number is needed. The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open Linking

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-- The plaquettes with a side in the set `R` of cubes. -/
def touching (R : Set (Option (BoxCube n))) : Set (BoxPlaq n) := {p | plaqSrc p ∈ R ∨ plaqDst p ∈ R}

/-- The vertices of a sub-box. -/
def verticesIn (lo hi : Fin 3 → ℕ) : Set (BoxVertex n) :=
  {x | ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j}

theorem ends_linksIn_subset {lo hi : Fin 3 → ℕ} {E : Set (BoxLink n)} (h : E ⊆ linksIn lo hi) :
    ends linkSrc linkDst E ⊆ verticesIn lo hi := by
  rintro x ⟨l, hl, rfl | rfl⟩ j
  exacts [(mem_linksIn_ends (h hl) j).1, (mem_linksIn_ends (h hl) j).2]

/-- The surfaces of chains in a union of sub-boxes. -/
theorem mem_iSup_map {ι : Type*} {J : Finset ι} {E : ι → Set (BoxLink n)} {A : ι → Set (BoxPlaq n)}
    {T : Set (BoxPlaq n)} (h : ∀ j ∈ J, A j ⊆ T)
    (hE : ∀ j ∈ J, cycles 𝔽 linkSrc linkDst (E j) ≤ (supportedOn 𝔽 (A j)).map (boxBoundary n)) :
    ⨆ j ∈ J, cycles 𝔽 linkSrc linkDst (E j) ≤ (supportedOn 𝔽 T).map (boxBoundary n) :=
  iSup₂_le fun j hj ↦ (hE j hj).trans (Submodule.map_mono (supportedOn_mono (h j hj)))

theorem cycles_linksIn_le (lo hi : Fin 3 → ℕ) : cycles 𝔽 linkSrc linkDst (linksIn (n := n) lo hi) ≤
    (supportedOn 𝔽 (plaqsIn lo hi)).map (boxBoundary n) := fun _ hc ↦ by
  obtain ⟨S, hS, h⟩ := exists_boxBoundary_eq hc
  exact ⟨S, hS, h⟩

/-- **Clusters in sub-boxes that may be attached to `Λ_s`**: a cycle of these links and the links of
`Λ_s` bounds a surface in the union of `Λ_s` and the sub-boxes. -/
theorem exists_surface_of_attached {ι : Type*} (J : Finset ι) {lo hi : Fin 3 → ℕ}
    {E : ι → Set (BoxLink n)} {lo' hi' : ι → Fin 3 → ℕ}
    (hE : ∀ j ∈ J, E j ⊆ linksIn (lo' j) (hi' j))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      Disjoint (ends linkSrc linkDst (E i)) (ends linkSrc linkDst (E j)))
    {T : Set (BoxPlaq n)} (hT : plaqsIn lo hi ⊆ T) (hT' : ∀ j ∈ J, plaqsIn (lo' j) (hi' j) ⊆ T) :
    cycles 𝔽 linkSrc linkDst (linksIn lo hi ∪ ⋃ j ∈ J, E j) ≤
      (supportedOn 𝔽 T).map (boxBoundary n) := by
  refine (cycles_attached_le _ _ J _ (D := fun j ↦ linksIn (lo' j) (hi' j)) hE hd
    fun j hj x hx y hy ↦ ?_).trans (sup_le ((cycles_linksIn_le lo hi).trans
      (Submodule.map_mono (supportedOn_mono hT)))
        (mem_iSup_map hT' fun j _ ↦ cycles_linksIn_le _ _))
  -- the common part of two sub-boxes is a sub-box
  have h1 : ∀ x ∈ ends linkSrc linkDst (linksIn (n := n) lo hi) ∩ ends linkSrc linkDst (E j), ∀ i,
      max (lo i) (lo' j i) ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ min (hi i) (hi' j i) := fun x hx i ↦ by
    have h2 := ends_linksIn_subset subset_rfl hx.1 i
    have h3 := ends_linksIn_subset (hE j hj) hx.2 i
    omega
  have h2 : linksIn (n := n) (fun i ↦ max (lo i) (lo' j i)) (fun i ↦ min (hi i) (hi' j i)) ⊆
      linksIn lo hi ∩ linksIn (lo' j) (hi' j) := fun l hl ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> have := hl i <;> dsimp only at this <;> omega
  exact Relation.ReflTransGen.mono (fun _ _ h ↦ h.mono h2) _ _ (box_connected (h1 x hx) (h1 y hy))

/-- **The shell.** `lo`, `hi` are the corners of `Λ_s`, `lo'`, `hi'` those of a larger sub-box
`Λ_ρ`. `ω` and `E` are the closed plaquettes and the open links, `ω'` and `E'` those of a second set
of elements, and `R` is a set of cubes.

* `E` consists of links `N` and `M` without a common vertex, and `M` has no vertex in `Λ_s`;
* a cycle of links of `Λ_s` and `N` bounds a surface without a plaquette of `ω'` away from `R`;
* a cycle of `M` is, at the links in the interior of `Λ_ρ`, the boundary of a surface without a
  plaquette of `ω` at `R`;
* a plaquette of `ω'` with a side in `R` is in `ω` and in the interior of `Λ_ρ`, and has both sides
  in `R`; and `N ⊆ E'`.

Then a chain on the links of `Λ_s` that is spanned by the first set of open elements is spanned by
the second one. -/
theorem openSpan_inf_le {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    {ω ω' : Set (BoxPlaq n)} {E E' N M : Set (BoxLink n)} {R : Set (Option (BoxCube n))}
    (hE : E ⊆ N ∪ M) (hNM : Disjoint (ends linkSrc linkDst N) (ends linkSrc linkDst M))
    (hs : Disjoint (verticesIn lo hi) (ends linkSrc linkDst M))
    (hN : cycles 𝔽 linkSrc linkDst (linksIn lo hi ∪ N) ≤
      (supportedOn 𝔽 (ω' \ touching R)ᶜ).map (boxBoundary n))
    (hM : cycles 𝔽 linkSrc linkDst M ≤ (supportedOn 𝔽 (ω ∩ touching R)ᶜ).map (boxBoundary n) ⊔
      supportedOn 𝔽 {l | ¬InnerLink lo' hi' l})
    (hω' : ∀ p ∈ ω', p ∈ touching R →
      p ∈ ω ∧ plaqSrc p ∈ R ∧ plaqDst p ∈ R ∧ InnerPlaq lo' hi' p) (hE' : N ⊆ E') :
    openSpan (boxBoundary n) ωᶜ E ⊓ supportedOn 𝔽 (linksIn lo hi) ≤
      openSpan (boxBoundary n) ω'ᶜ E' := by
  classical
  rintro γ ⟨hγ, hγs⟩
  obtain ⟨_, ⟨S, hS, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.1 hγ
  have he' := supportedOn_mono hE he
  have hdis : ∀ {A B : Set (BoxLink n)}, Disjoint (ends linkSrc linkDst A)
      (ends linkSrc linkDst B) → Disjoint A B := fun h ↦ Set.disjoint_left.2 fun l h1 h2 ↦
    Set.disjoint_left.1 h ⟨l, h1, .inl rfl⟩ ⟨l, h2, .inl rfl⟩
  have hsN : Disjoint (ends linkSrc linkDst (linksIn lo hi ∪ N))
      (ends linkSrc linkDst M) := by
    refine Set.disjoint_left.2 fun x hx h ↦ ?_
    obtain ⟨l, hl | hl, h1⟩ := hx
    · exact Set.disjoint_left.1 hs (ends_linksIn_subset subset_rfl ⟨l, hl, h1⟩) h
    · exact Set.disjoint_left.1 hNM ⟨l, hl, h1⟩ h
  have key : ∀ u : BoxLink n → 𝔽, u + u = 0 := fun u ↦ funext fun l ↦ CharTwo.add_self_eq_zero _
  set eN := cut N e with heN
  set eO := cut M e with heO
  have hsum : eN + eO = e := cut_add_cut (hdis hNM) he'
  -- the boundary of `S` is a cycle, in two parts without a common vertex
  have hcyc : boxBoundary n S ∈ cycles 𝔽 linkSrc linkDst ((linksIn lo hi ∪ N) ∪ M) := by
    have h1 : boxBoundary n S ∈ cycles 𝔽 linkSrc linkDst (Set.univ : Set (BoxLink n)) := by
      rw [← range_boxBoundary]
      exact ⟨S, rfl⟩
    refine ⟨?_, h1.2⟩
    rw [← add_zero (boxBoundary n S), ← key e, ← add_assoc]
    refine add_mem (supportedOn_mono ?_ hγs) (supportedOn_mono ?_ he')
    · exact fun l hl ↦ .inl (.inl hl)
    · exact fun l hl ↦ hl.elim (fun h ↦ .inl (.inr h)) .inr
  have hc₁ := cut_mem_cycles _ _ hsN hcyc
  have hc₂ := cut_mem_cycles _ _ hsN.symm (by rwa [Set.union_comm])
  have hcs := cut_add_cut (hdis hsN) hcyc.1
  -- the outer part is `eO`
  have hO : cut M (boxBoundary n S) = eO := by
    funext l
    by_cases hl : l ∈ M
    · have h1 : (boxBoundary n S + e) l = 0 := hγs l fun h ↦ Set.disjoint_left.1 hs
        (ends_linksIn_subset subset_rfl ⟨l, h, .inl rfl⟩) ⟨l, hl, .inl rfl⟩
      rw [heO, cut_of_mem _ hl, cut_of_mem _ hl]
      exact CharTwo.add_eq_zero.1 h1
    · rw [heO, cut_of_notMem _ hl, cut_of_notMem _ hl]
  rw [hO] at hc₂ hcs
  set c₁ := cut (linksIn lo hi ∪ N) (boxBoundary n S) with hc₁'
  obtain ⟨S₁, hS₁, hS₁c⟩ := hN hc₁
  obtain ⟨_, ⟨S₂, hS₂, rfl⟩, f, hf, hS₂c⟩ := Submodule.mem_sup.1 (hM hc₂)
  -- the sum has no boundary at the links in the interior of `Λ_ρ`
  have hA : boxBoundary n (S + S₁ + S₂) = f := by
    rw [map_add, map_add, hS₁c, ← hcs, ← hS₂c]
    linear_combination key c₁ + key (boxBoundary n S₂)
  obtain ⟨g, -, -, hg⟩ := exists_cubes_eq (lo := lo') hn (S := S + S₁ + S₂) fun l hl ↦ by
    rw [hA]
    exact hf l (not_not.2 hl)
  let g' : Option (BoxCube n) → 𝔽 := fun q ↦ if q ∈ R then g q else 0
  have hker : boxBoundary n (diff plaqSrc plaqDst g') = 0 :=
    LinearMap.mem_ker.1 (ker_boxBoundary (n := n) ▸ ⟨g', rfl⟩)
  refine Submodule.mem_sup.2 ⟨_, ⟨S₁ + diff plaqSrc plaqDst g', fun p hp ↦ ?_, rfl⟩, eN,
    supportedOn_mono hE' (cut_mem _ _), ?_⟩
  · have hp : p ∈ ω' := not_not.1 hp
    by_cases hpR : p ∈ touching R
    · obtain ⟨hpω, h1, h2, hpi⟩ := hω' p hp hpR
      have h3 := hg p hpi
      rw [Pi.add_apply, Pi.add_apply, hS p (not_not.2 hpω), hS₂ p (not_not.2 ⟨hpω, hpR⟩), zero_add,
        add_zero, diff_apply] at h3
      have h4 : g' (plaqSrc p) = g (plaqSrc p) := ite_eq_left h1
      have h5 : g' (plaqDst p) = g (plaqDst p) := ite_eq_left h2
      rw [Pi.add_apply, diff_apply, h4, h5, h3]
      exact CharTwo.add_self_eq_zero _
    · have h1 : plaqSrc p ∉ R := fun h ↦ hpR (.inl h)
      have h2 : plaqDst p ∉ R := fun h ↦ hpR (.inr h)
      have h3 : g' (plaqSrc p) = 0 := ite_eq_right h1
      have h4 : g' (plaqDst p) = 0 := ite_eq_right h2
      rw [Pi.add_apply, hS₁ p (not_not.2 ⟨hp, hpR⟩), diff_apply, h3, h4, sub_zero, add_zero]
  · rw [map_add, hker, add_zero, hS₁c, ← hsum, ← hcs]
    linear_combination -key eO

end LGT.CubicCells
