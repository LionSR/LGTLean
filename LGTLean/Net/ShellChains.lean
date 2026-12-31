/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GoodShell
import LGTLean.Net.ShellBlocks

/-!
# A shell that is not good is bad

The combined cluster of `LGTLean/Net/GoodShell.lean` and the event `LGT.Clusters.IsBad` of
`LGTLean/Net/BadShell.lean`, for two sub-boxes `K ⊂ K'` of the box. The blocks have `m` steps in the
time direction `τ` and one step in space. The first kind of elements are the closed plaquettes as
bonds between cubes, the second kind the open links.

* `LGT.CubicCells.IsBadShell`: the event `LGT.Clusters.IsBad` with the data of
  `LGTLean/Net/ShellBlocks.lean`, the cubes `LGT.CubicCells.outside` of `K'`, and the blocks
  `LGT.CubicCells.nearBlocks` near `K`.
* `LGT.CubicCells.isGood_of_not_isBad`: **if the shell is not bad, it is good**, when the distance
  of `K` and the surface of `K'` is at least `2 R + 2 ρ + 4` blocks in every direction. Here `ρ` is
  the length from which a cluster of links is long, and `R` the length of a chain.
* `LGT.CubicCells.isBadShell_of_notMem_goodShells`: the same for `LGT.CubicCells.goodShells`.
* `LGT.CubicCells.eq_zero_of_mem_cycles_time`: a cycle contains a link in space.

*Proof.* Every cube of the combined cluster is joined by closed plaquettes with a cube of the last
block of a chain that begins near `K`, and every cluster of links that is reached is near `K`, or
contains a cycle and has such a cube at its hull. A cluster that comes to the surface of `K'` is
never reached, since chains and clusters are short.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

open Linking Relation Clusters

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-! ### The data -/

open scoped Classical in
/-- The cubes outside of a sub-box, and the exterior. -/
def outside (lo hi : Fin 3 → ℕ) : Finset (Option (BoxCube n)) :=
  {q | ¬∃ c, q = some c ∧ ∀ j, lo j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi j}

/-- The blocks at a distance of at most `a` from a sub-box. -/
def nearBlocks (τ : Fin 3) (m : ℕ) (lo hi : Fin 3 → ℕ) (a : ℕ) : Finset (BoxVertex n) :=
  {x | ∀ j, lo j / blockSide τ m j ≤ x j + a ∧ (x j : ℕ) ≤ hi j / blockSide τ m j + a}

theorem blockDist_lt_iff {x y : BoxVertex n} {R : ℕ} (hR : 0 < R) :
    blockDist x y < R ↔ ∀ j, (x j : ℕ) < y j + R ∧ (y j : ℕ) < x j + R := by
  rw [blockDist, dist_pi_lt_iff (Nat.cast_pos.2 hR)]
  refine forall_congr' fun j ↦ ?_
  rw [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_iff_lt_add']
  simp only [blockPos]
  norm_cast

/-! ### Cycles and links in space -/

/-- **A cycle of links in time is zero.** -/
theorem eq_zero_of_mem_cycles_time {τ : Fin 3} {E : Set (BoxLink n)}
    (hE : ∀ l ∈ E, l.val.2 = τ) {c : BoxLink n → 𝔽} (hc : c ∈ cycles 𝔽 linkSrc linkDst E) :
    c = 0 := by
  classical
  rw [mem_cycles] at hc
  funext l
  by_contra hl
  have hlE : l ∈ E := by
    by_contra h
    exact hl (hc.1 l h)
  -- the vertices above the lower end of `l`
  let g : BoxVertex n → 𝔽 := fun x ↦
    if (∀ j, j ≠ τ → x j = linkSrc l j) ∧ (linkSrc l τ : ℕ) < x τ then 1 else 0
  have h1 := hc.2 g
  rw [dotProduct, sum_eq_single l] at h1
  · have hτ := hE l hlE
    have h2 : g (linkDst l) = 1 := ite_eq_left ⟨fun j hj ↦ Function.update_of_ne (hτ ▸ hj) _ _, by
      subst hτ
      simp [linkDst, linkSrc, boxShift]⟩
    have h3 : g (linkSrc l) = 0 := ite_eq_right fun h ↦ (lt_irrefl _ h.2).elim
    rw [diff_apply, h2, h3, sub_zero, one_mul] at h1
    exact hl h1
  · intro l' _ hne
    by_cases hl' : l' ∈ E
    · have hτ := hE l' hl'
      have e1 : ∀ j, j ≠ τ → linkDst l' j = linkSrc l' j := fun j hj ↦
        Function.update_of_ne (hτ ▸ hj) _ _
      have e2 : (linkDst l' τ : ℕ) = linkSrc l' τ + 1 := by
        subst hτ
        simp [linkDst, linkSrc, boxShift]
      have h2 : g (linkDst l') = g (linkSrc l') := by
        refine if_congr ?_ rfl rfl
        by_cases h3 : ∀ j, j ≠ τ → linkSrc l' j = linkSrc l j
        · have h4 : (linkSrc l' τ : ℕ) ≠ linkSrc l τ := fun h4 ↦ hne (Subtype.ext (Prod.ext
            (funext fun j ↦ by
              by_cases hj : j = τ
              · subst hj; exact Fin.ext h4
              · exact h3 j hj) (hτ.trans (hE l hlE).symm)))
          refine and_congr (forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [e1 j hj]) ?_
          omega
        · exact iff_of_false (fun h ↦ h3 fun j hj ↦ (e1 j hj).symm.trans (h.1 j hj))
            fun h ↦ h3 h.1
      rw [diff_apply, h2, sub_self, zero_mul]
    · rw [hc.1 l' hl', mul_zero]
  · exact fun h ↦ (h (mem_univ l)).elim

theorem IsCyclic.exists_space {E : Set (BoxLink n)} (h : IsCyclic E) (τ : Fin 3) :
    ∃ l ∈ E, l ∈ spaceLinkSet n τ := by
  by_contra h1
  push Not at h1
  exact h ((Submodule.eq_bot_iff _).2 fun c hc ↦
    eq_zero_of_mem_cycles_time (fun l hl ↦ not_not.1 (h1 l hl)) hc)

/-! ### Clusters -/

theorem reach_linkEnds_iff {O : Finset (BoxLink n)} {x y : BoxVertex n} :
    Reach linkEnds O {x} y ↔ ReflTransGen (Joined linkSrc linkDst (O : Set (BoxLink n))) x y := by
  constructor
  · intro h
    induction h with
    | start h => rw [mem_singleton.1 h]
    | step _ he hu hv ih =>
      simp only [linkEnds, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ih
      · exact ih.tail ⟨_, he, .inl ⟨rfl, rfl⟩⟩
      · exact ih.tail ⟨_, he, .inr ⟨rfl, rfl⟩⟩
      · exact ih
  · intro h
    induction h with
    | refl => exact .start (mem_singleton_self x)
    | tail _ h ih =>
      obtain ⟨l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact .step ih hl (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      · exact .step ih hl (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)

theorem mem_cluster_iff {O : Finset (BoxLink n)} {x : BoxVertex n} {l : BoxLink n} :
    l ∈ Clusters.cluster linkEnds O {x} ↔ l ∈ linkCluster (O : Set (BoxLink n)) x := by
  rw [Clusters.mem_cluster]
  refine and_congr_right fun hl ↦ ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun h ↦
    ⟨linkSrc l, mem_insert_self _ _, reach_linkEnds_iff.2 h⟩⟩
  rw [reach_linkEnds_iff] at h
  simp only [linkEnds, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact h
  · exact h.tail ⟨l, hl, .inr ⟨rfl, rfl⟩⟩

/-- All vertices that are connected with a cluster of links that is not empty are vertices of its
links. -/
theorem mem_ends_of_connected {A : Set (BoxLink n)} {x y : BoxVertex n}
    (h : ReflTransGen (Joined linkSrc linkDst A) x y) (hne : (linkCluster A x).Nonempty) :
    y ∈ ends linkSrc linkDst (linkCluster A x) := by
  rw [linkCluster_eq h] at hne ⊢
  obtain ⟨l, hl, h1⟩ := hne
  rcases h1.cases_head with h2 | ⟨z, ⟨l', hl', h3⟩, -⟩
  · exact ⟨l, ⟨hl, h1⟩, .inl h2.symm⟩
  · rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨l', ⟨hl', h3 ▸ .refl⟩, .inl h3⟩
    · exact ⟨l', ⟨hl', .single ⟨l', hl', .inr ⟨rfl, h4⟩⟩⟩, .inr h4⟩

theorem mem_ends_self {A : Set (BoxLink n)} {x : BoxVertex n} (hx : x ∈ ends linkSrc linkDst A) :
    x ∈ ends linkSrc linkDst (linkCluster A x) := by
  obtain ⟨l, hl, rfl | rfl⟩ := hx
  · exact ⟨l, ⟨hl, .refl⟩, .inl rfl⟩
  · exact ⟨l, ⟨hl, .single ⟨l, hl, .inr ⟨rfl, rfl⟩⟩⟩, .inr rfl⟩

theorem nonempty_of_mem_hullPlaqs {E : Set (BoxLink n)} {p : BoxPlaq n} (h : p ∈ hullPlaqs E) :
    E.Nonempty := by
  by_contra h0
  rw [Set.not_nonempty_iff_eq_empty] at h0
  have h2 := h (fun _ ↦ 1) (fun _ ↦ 0) (h0 ▸ Set.empty_subset _) 0
  dsimp only at h2
  omega

/-- A plaquette in the hull is between two vertices, in every direction. -/
theorem exists_between {E : Set (BoxLink n)} {p : BoxPlaq n} (h : p ∈ hullPlaqs E) (j : Fin 3) :
    (∃ u ∈ ends linkSrc linkDst E, (u j : ℕ) ≤ p.val.1 j) ∧
      ∃ v ∈ ends linkSrc linkDst E, (p.val.1 j : ℕ) ≤ v j := by
  obtain ⟨a, b, h1, -, h3⟩ := exists_hull E
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := h3 (nonempty_of_mem_hullPlaqs h) j
  have h4 := h a b h1 j
  exact ⟨⟨u, hu, by omega⟩, v, hv, by omega⟩

/-- A plaquette that is not in the lowest layer has a cube below. -/
theorem exists_plaqSrc_eq {p : BoxPlaq n} (h : 0 < (p.val.1 p.val.2 : ℕ)) :
    ∃ c : BoxCube n, plaqSrc p = some c ∧
      ∀ j, (p.val.1 j : ℕ) = c j + if j = p.val.2 then 1 else 0 := by
  have h1 : ∀ j, (p.val.1 j : ℕ) - (if j = p.val.2 then 1 else 0) < n j := fun j ↦ by
    have h2 := (p.val.1 j).isLt
    have h3 := p.property.1
    have h4 := p.property.2
    rcases fin_cases_of p.val.2 j with rfl | rfl | rfl
    · rw [ite_eq_left rfl]; omega
    · omega
    · omega
  have h2 : ∀ j, (p.val.1 j : ℕ) =
      (p.val.1 j : ℕ) - (if j = p.val.2 then 1 else 0) + if j = p.val.2 then 1 else 0 := fun j ↦ by
    by_cases hj : j = p.val.2
    · rw [ite_eq_left hj, hj]; omega
    · rw [ite_eq_right hj]; omega
  exact ⟨fun j ↦ ⟨_, h1 j⟩, side_eq_some.1.2 h2, h2⟩

theorem exists_plaqDst_eq {p : BoxPlaq n} (h : ∀ j, (p.val.1 j : ℕ) < n j) :
    ∃ c : BoxCube n, plaqDst p = some c ∧ ∀ j, (c j : ℕ) = p.val.1 j :=
  ⟨fun j ↦ ⟨_, h j⟩, side_eq_some.2.2 fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Chains -/

section

variable {ι V₁ E₁ V₂ E₂ : Type*} {S₁ : E₁ → Finset V₁} {S₂ : E₂ → Finset V₂} {b : ι → Finset V₁}
  {T : Finset E₁ → Set ι} {L : Set E₂} {H : Finset E₂ → Set ι}

/-- One more step at the end of a chain. -/
theorem isChain_append {O₁ : Finset E₁} {O₂ : Finset E₂} {x y z : ι} {ℓ : E₂}
    {l : List (ι × E₂ × ι)} (hl : IsChain S₁ S₂ b T L H O₁ O₂ x l)
    (h : IsChain S₁ S₂ b T L H O₁ O₂ (lastBlock x l) [(y, ℓ, z)]) :
    IsChain S₁ S₂ b T L H O₁ O₂ x (l ++ [(y, ℓ, z)]) ∧ lastBlock x (l ++ [(y, ℓ, z)]) = z := by
  induction l generalizing x with
  | nil => exact ⟨h, rfl⟩
  | cons t l ih =>
    obtain ⟨y', ℓ', z'⟩ := t
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h4, h5⟩ := ih h3 h
    exact ⟨⟨h1, h2, h4⟩, h5⟩

end

/-! ### The implication -/

section

variable {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ} {O₁ : Finset (BoxPlaq n)}
  {O₂ : Finset (BoxLink n)}

variable (τ m ρ R lo hi lo' hi' O₁ O₂) in
/-- The event of `LGTLean/Net/BadShell.lean` for the shell between two sub-boxes. -/
def IsBadShell : Prop :=
  IsBad plaqEnds linkEnds (blockCubes τ m) (plaqBlocks τ m) (spaceLinkSet n τ) (hullBlocks τ m)
    (IsLong τ m ρ) (outside lo' hi') (nearBlocks τ m lo hi (ρ + 2))
      (nearBlocks τ m lo hi (ρ + 2 + R)) blockDist R O₁ O₂

variable (τ m ρ lo hi O₁ O₂) in
/-- A cube that is joined by closed plaquettes with the last block of a chain from `K`. -/
def ChainReached (q : Option (BoxCube n)) : Prop :=
  ∃ x ∈ nearBlocks τ m lo hi (ρ + 2), ∃ l, IsChain plaqEnds linkEnds (blockCubes τ m)
    (plaqBlocks τ m) (spaceLinkSet n τ) (hullBlocks τ m) O₁ O₂ x l ∧
      ∃ v ∈ blockCubes τ m (lastBlock x l), Reach plaqEnds O₁ {v} q

theorem mem_nearBlocks {a : ℕ} {x : BoxVertex n} : x ∈ nearBlocks τ m lo hi a ↔
    ∀ j, lo j / blockSide τ m j ≤ x j + a ∧ (x j : ℕ) ≤ hi j / blockSide τ m j + a := by
  simp [nearBlocks]

theorem mem_blockCubes {x : BoxVertex n} {q : Option (BoxCube n)} :
    q ∈ blockCubes τ m x ↔ ∃ c, cubeBlock τ m c = x ∧ some c = q := by
  classical
  rw [blockCubes, mem_filter]
  exact ⟨fun ⟨_, c, h1, h2⟩ ↦ ⟨c, h2, h1.symm⟩, fun ⟨c, h1, h2⟩ ↦ ⟨mem_univ _, c, h2.symm, h1⟩⟩

/-- The last block of a chain is near `K`. -/
theorem lastBlock_near (hR : 0 < R) (hbad : ¬IsBadShell τ m ρ R lo hi lo' hi' O₁ O₂)
    {x : BoxVertex n} (hx : x ∈ nearBlocks τ m lo hi (ρ + 2)) {l : List _}
    (hl : IsChain plaqEnds linkEnds (blockCubes τ m) (plaqBlocks τ m)
      (spaceLinkSet n τ) (hullBlocks τ m) O₁ O₂ x l) :
    lastBlock x l ∈ nearBlocks τ m lo hi (ρ + 2 + R) := by
  have h1 : blockDist x (lastBlock x l) < R := by
    by_contra h
    exact hbad (.inr (.inr (.inr ⟨x, hx, l, hl, not_lt.1 h⟩)))
  rw [blockDist_lt_iff hR] at h1
  rw [mem_nearBlocks] at hx ⊢
  intro j
  have := hx j
  have := h1 j
  omega

/-- A cube that is reached by a chain is in `K'`. -/
theorem ChainReached.exists_cube (hR : 0 < R) (hbad : ¬IsBadShell τ m ρ R lo hi lo' hi' O₁ O₂)
    {q : Option (BoxCube n)} (hq : ChainReached τ m ρ lo hi O₁ O₂ q) :
    ∃ c, q = some c ∧ ∀ j, lo' j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi' j := by
  classical
  obtain ⟨x, hx, l, hl, v, hv, h⟩ := hq
  by_contra h1
  have h2 : q ∈ outside lo' hi' := mem_filter.2 ⟨mem_univ q, h1⟩
  have h3 : Reach plaqEnds O₁ (outside lo' hi') v :=
    (Reach.start (S := plaqEnds) (O := O₁) h2).trans h.symm
  exact hbad (.inr (.inl ⟨_, lastBlock_near hR hbad hx hl, v, hv, h3⟩))

/-- A cube at a closed plaquette that is reached by a chain is near `K`. -/
theorem ChainReached.near (hR : 0 < R) (hbad : ¬IsBadShell τ m ρ R lo hi lo' hi' O₁ O₂)
    {c : BoxCube n} (hq : ChainReached τ m ρ lo hi O₁ O₂ (some c)) {p : BoxPlaq n} (hp : p ∈ O₁)
    (hpc : some c ∈ plaqEnds p) : cubeBlock τ m c ∈ nearBlocks τ m lo hi (ρ + 2 + 2 * R) := by
  obtain ⟨x, hx, l, hl, v, hv, h⟩ := hq
  have h0 := lastBlock_near hR hbad hx hl
  have h1 : blockDist (lastBlock x l) (cubeBlock τ m c) < R := by
    by_contra h1
    exact hbad (.inr (.inr (.inl ⟨_, h0, _, not_lt.1 h1, v, hv, p,
      Clusters.mem_cluster.2 ⟨hp, _, hpc, h⟩, c, hpc, rfl⟩)))
  rw [blockDist_lt_iff hR] at h1
  rw [mem_nearBlocks] at h0 ⊢
  intro j
  have := h0 j
  have := h1 j
  omega

/-- A chain can begin near `K`. -/
theorem ChainReached.of_near {c : BoxCube n} (h : cubeBlock τ m c ∈ nearBlocks τ m lo hi (ρ + 2)) :
    ChainReached τ m ρ lo hi O₁ O₂ (some c) :=
  ⟨_, h, [], trivial, some c, mem_blockCubes.2 ⟨c, rfl, rfl⟩, .start (mem_singleton_self _)⟩

theorem isEnd_cluster {x u : BoxVertex n}
    (hu : u ∈ ends linkSrc linkDst (linkCluster (O₂ : Set (BoxLink n)) x)) :
    IsEnd (Clusters.cluster linkEnds O₂ {x}) u := by
  obtain ⟨l, hl, h1⟩ := hu
  refine ⟨l, mem_cluster_iff.2 hl, ?_⟩
  rcases h1 with rfl | rfl <;> simp [linkEnds]

/-- The vertices of a cluster of links that is not long are close to each other. -/
theorem lt_of_not_isLong (hm : 0 < m) (hbad : ¬IsBadShell τ m ρ R lo hi lo' hi' O₁ O₂)
    {x u v : BoxVertex n} (hu : u ∈ ends linkSrc linkDst (linkCluster (O₂ : Set (BoxLink n)) x))
    (hv : v ∈ ends linkSrc linkDst (linkCluster (O₂ : Set (BoxLink n)) x)) (j : Fin 3) :
    (v j : ℕ) / blockSide τ m j < (u j : ℕ) / blockSide τ m j + (ρ + 1) := by
  have h1 : dist (vertexPos τ m v) (vertexPos τ m u) < ρ := by
    by_contra h
    exact hbad (.inl ⟨x, v, u, isEnd_cluster hv, isEnd_cluster hu, not_lt.1 h⟩)
  have h2 := (dist_le_pi_dist (vertexPos τ m v) (vertexPos τ m u) j).trans_lt h1
  rw [Real.dist_eq] at h2
  have h3 := (le_abs_self _).trans_lt h2
  have h4 := (vertexPos_mem (τ := τ) hm v j).1
  have h5 := (vertexPos_mem (τ := τ) hm u j).2
  have h6 : (((v j : ℕ) / blockSide τ m j : ℕ) : ℝ) <
      (((u j : ℕ) / blockSide τ m j + (ρ + 1) : ℕ) : ℝ) := by
    change blockPos (vertexBlock τ m v) j < _
    have h7 : (((u j : ℕ) / blockSide τ m j : ℕ) : ℝ) = blockPos (vertexBlock τ m u) j := rfl
    rw [Nat.cast_add, h7]
    push_cast
    linarith
  exact_mod_cast h6

/-- The coordinates of a plaquette and of the cube below it, in blocks of the sides `s`. -/
theorem block_below {s : Fin 3 → ℕ} (hs : ∀ j, 0 < s j) {p : BoxPlaq n} {c : BoxCube n}
    (h : plaqSrc p = some c) (j : Fin 3) :
    (c j : ℕ) / s j ≤ (p.val.1 j : ℕ) / s j ∧ (p.val.1 j : ℕ) / s j ≤ (c j : ℕ) / s j + 1 := by
  have h1 := side_eq_some.1.1 h j
  split_ifs at h1
  · rw [h1]
    refine ⟨Nat.div_le_div_right (Nat.le_succ _),
      (Nat.div_le_div_right (Nat.add_le_add_left (hs j) (c j : ℕ))).trans ?_⟩
    rw [Nat.add_div_right _ (hs j)]
  · rw [h1, add_zero]
    exact ⟨le_rfl, Nat.le_succ _⟩

/-- The two cubes at a closed plaquette are reached by chains together. -/
theorem chainReached_across {p : BoxPlaq n} (hp : p ∈ O₁) :
    ChainReached τ m ρ lo hi O₁ O₂ (plaqSrc p) ↔ ChainReached τ m ρ lo hi O₁ O₂ (plaqDst p) := by
  constructor <;> rintro ⟨x, hx, l, hl, v, hv, h⟩ <;>
    exact ⟨x, hx, l, hl, v, hv, .step h hp (by simp [plaqEnds]) (by simp [plaqEnds])⟩

/-- **A shell that is not bad is good.** `K = [lo, hi]` and `K' = [lo', hi']`, with a distance of at
least `2 R + 2 ρ + 4` blocks between `K` and the surface of `K'` in every direction. -/
theorem isGood_of_not_isBad (hm : 0 < m) (hR : 0 < R) (hK : ∀ j, lo j ≤ hi j)
    (hn : ∀ j, hi' j ≤ n j)
    (hlo : ∀ j, lo' j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ lo j / blockSide τ m j)
    (hhi : ∀ j, hi j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ hi' j / blockSide τ m j)
    (hbad : ¬IsBadShell τ m ρ R lo hi lo' hi' O₁ O₂) :
    IsGood lo hi lo' hi' (O₂ : Set (BoxLink n)) (O₁ : Set (BoxPlaq n)) := by
  classical
  set A : Set (BoxLink n) := (O₂ : Set (BoxLink n)) with hA
  obtain ⟨s, hs⟩ : ∃ s, s = blockSide τ m := ⟨_, rfl⟩
  have hlong := fun {x u v : BoxVertex n} (hu : u ∈ ends linkSrc linkDst (linkCluster A x)) hv ↦
    lt_of_not_isLong (v := v) hm hbad hu hv
  rw [← hs] at hlo hhi hlong
  have hs0 : ∀ j, 0 < s j := hs ▸ blockSide_pos hm
  have hmono : ∀ j {a b : ℕ}, a ≤ b → a / s j ≤ b / s j := fun j a b h ↦ Nat.div_le_div_right h
  have hord : ∀ j, lo j / s j ≤ hi j / s j := fun j ↦ hmono j (hK j)
  -- two points of one hull, and a point of the hull and a vertex
  have hpp : ∀ {x : BoxVertex n} {p p' : BoxPlaq n}, p ∈ hullPlaqs (linkCluster A x) →
      p' ∈ hullPlaqs (linkCluster A x) → ∀ j,
        (p'.val.1 j : ℕ) / s j < (p.val.1 j : ℕ) / s j + (ρ + 1) := fun hp hp' j ↦ by
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := exists_between hp j
    obtain ⟨-, v, hv, hv'⟩ := exists_between hp' j
    exact (hmono j hv').trans_lt ((hlong hu hv j).trans_le (Nat.add_le_add_right (hmono j hu') _))
  have hpv : ∀ {x w : BoxVertex n} {p : BoxPlaq n}, p ∈ hullPlaqs (linkCluster A x) →
      w ∈ ends linkSrc linkDst (linkCluster A x) → ∀ j,
        (p.val.1 j : ℕ) / s j < (w j : ℕ) / s j + (ρ + 1) ∧
          (w j : ℕ) / s j < (p.val.1 j : ℕ) / s j + (ρ + 1) := fun {x w p} hp hw j ↦ by
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := exists_between hp j
    have h1 := hlong hu hw j
    have h2 := hlong hw hv j
    have h3 := hmono j hu'
    have h4 := hmono j hv'
    omega
  have hbelow := fun {p : BoxPlaq n} {c : BoxCube n} (h : plaqSrc p = some c) ↦ block_below hs0 h
  have hsrc : ∀ {p : BoxPlaq n} {a : ℕ}, a < 2 * R + 2 * ρ + 4 →
      (∀ j, lo j / s j ≤ (p.val.1 j : ℕ) / s j + a) → ∃ c : BoxCube n, plaqSrc p = some c :=
    fun {p a} ha h ↦ by
      have h1 : 0 < (p.val.1 p.val.2 : ℕ) := by
        by_contra h0
        have h2 := h p.val.2
        have h3 := hlo p.val.2
        rw [Nat.eq_zero_of_not_pos h0, Nat.zero_div, zero_add] at h2
        exact absurd ((Nat.le_add_left _ _).trans (h3.trans h2)) (not_le.2 ha)
      obtain ⟨c, hc, -⟩ := exists_plaqSrc_eq h1
      exact ⟨c, hc⟩
  have hdst : ∀ {p : BoxPlaq n} {a : ℕ}, a < 2 * R + 2 * ρ + 4 →
      (∀ j, (p.val.1 j : ℕ) / s j ≤ hi j / s j + a) →
        ∃ c : BoxCube n, plaqDst p = some c ∧ ∀ j, (c j : ℕ) = p.val.1 j := fun {p a} ha h ↦
    exists_plaqDst_eq fun j ↦ by
      by_contra h0
      have h2 := hmono j ((hn j).trans (not_lt.1 h0))
      have h3 := h j
      have h4 := hhi j
      omega
  -- a plaquette near `K`
  have hplaqK : ∀ {p : BoxPlaq n}, p ∈ plaqsIn lo hi → ∀ j,
      lo j / s j ≤ (p.val.1 j : ℕ) / s j ∧ (p.val.1 j : ℕ) / s j ≤ hi j / s j := fun hp j ↦
    ⟨hmono j (hp j).1, hmono j ((Nat.le_add_right _ _).trans (hp j).2)⟩
  have hnear : ∀ {p : BoxPlaq n} {c : BoxCube n}, (∀ j, (c j : ℕ) = p.val.1 j) → (∀ j,
      lo j / s j ≤ (p.val.1 j : ℕ) / s j + (ρ + 1) ∧ (p.val.1 j : ℕ) / s j ≤ hi j / s j + (ρ + 1)) →
        ChainReached τ m ρ lo hi O₁ O₂ (some c) := fun {p c} hc h ↦ by
    refine .of_near (mem_nearBlocks.2 fun j ↦ ?_)
    have h1 := h j
    rw [← hs]
    change lo j / s j ≤ (c j : ℕ) / blockSide τ m j + _ ∧ (c j : ℕ) / blockSide τ m j ≤ _
    rw [← hs, hc j]
    omega
  have hacross := fun {p : BoxPlaq n} (hp : p ∈ O₁) ↦
    chainReached_across (τ := τ) (m := m) (ρ := ρ) (lo := lo) (hi := hi) (O₂ := O₂) hp
  -- a closed plaquette with a cube that is reached by a chain
  have hfar : ∀ {p : BoxPlaq n}, p ∈ O₁ → ChainReached τ m ρ lo hi O₁ O₂ (plaqSrc p) → ∀ j,
      lo j / s j ≤ (p.val.1 j : ℕ) / s j + (ρ + 2 + 2 * R) ∧
        (p.val.1 j : ℕ) / s j ≤ hi j / s j + (ρ + 2 + 2 * R) := fun {p} hp h j ↦ by
    rw [hacross hp] at h
    obtain ⟨c, hc, -⟩ := h.exists_cube hR hbad
    rw [hc] at h
    have h1 := mem_nearBlocks.1 (h.near hR hbad hp (by simp [plaqEnds, hc])) j
    change _ ≤ (c j : ℕ) / blockSide τ m j + _ ∧ (c j : ℕ) / blockSide τ m j ≤ _ at h1
    rwa [← hs, ← side_eq_some.2.1 hc j] at h1
  -- an outer cluster has no such plaquette in its hull
  have hout : ∀ {x : BoxVertex n} {p : BoxPlaq n}, p ∈ O₁ → p ∈ hullPlaqs (linkCluster A x) →
      ChainReached τ m ρ lo hi O₁ O₂ (plaqSrc p) → ¬IsOuter lo' hi' (linkCluster A x) := by
    rintro x p hp hp' h ⟨u, hu, j, hj⟩
    have h1 := hfar hp h j
    have h2 := hpv hp' hu j
    have h3 := hlo j
    have h4 := hhi j
    rcases hj with hj | hj <;> rw [hj] at h2 <;> omega
  -- a cluster near `K`
  let Near : BoxVertex n → Prop := fun x ↦ ∃ u, ReflTransGen (Joined linkSrc linkDst A) x u ∧
    (u ∈ verticesIn lo hi ∨ ∃ p ∈ plaqsIn lo hi, p ∈ hullPlaqs (linkCluster A x))
  have hNp : ∀ {x : BoxVertex n} {p : BoxPlaq n}, Near x → p ∈ hullPlaqs (linkCluster A x) → ∀ j,
      lo j / s j ≤ (p.val.1 j : ℕ) / s j + (ρ + 1) ∧
        (p.val.1 j : ℕ) / s j ≤ hi j / s j + (ρ + 1) := by
    rintro x p ⟨u, hu, h | ⟨p', h, h'⟩⟩ hp j
    · have h1 := hpv hp (mem_ends_of_connected hu (nonempty_of_mem_hullPlaqs hp)) j
      have h2 := hmono j (h j).1
      have h3 := hmono j (h j).2
      omega
    · have h1 := hpp h' hp j
      have h2 := hpp hp h' j
      have h3 := hplaqK h j
      omega
  have key : ∀ z : BoxVertex n ⊕ Option (BoxCube n), Reached lo hi lo' hi' A (O₁ : Set _) z →
      z.elim (fun x ↦ Near x ∨ IsCyclic (linkCluster A x) ∧ ∃ p ∈ O₁,
        p ∈ hullPlaqs (linkCluster A x) ∧ ChainReached τ m ρ lo hi O₁ O₂ (plaqSrc p))
          (ChainReached τ m ρ lo hi O₁ O₂) := fun z hz ↦ by
    induction hz with
    | @vertex x h => exact .inl ⟨x, .refl, .inl h⟩
    | @cube p q hp h =>
      have h1 := hplaqK hp
      rcases h with rfl | rfl
      · obtain ⟨c, hc⟩ := hsrc (p := p) (a := 0) (by omega) fun j ↦ (h1 j).1
        rw [hc]
        refine .of_near (mem_nearBlocks.2 fun j ↦ ?_)
        have h2 := hbelow hc j
        have h3 := h1 j
        rw [← hs]
        change lo j / s j ≤ (c j : ℕ) / blockSide τ m j + _ ∧ (c j : ℕ) / blockSide τ m j ≤ _
        rw [← hs]
        omega
      · obtain ⟨c, hc, hcp⟩ := hdst (p := p) (a := 0) (by omega) fun j ↦ (h1 j).2
        rw [hc]
        exact hnear hcp fun j ↦ by have := h1 j; omega
    | @link x y _ h ih =>
      have h1 : ReflTransGen (Joined linkSrc linkDst A) x y := .single h
      have h2 := linkCluster_eq h1
      change _ ∨ _ at ih ⊢
      rw [← h2]
      refine ih.imp (fun ⟨u, hu, h3⟩ ↦ ⟨u, (reflTransGen_symm h1).trans hu, ?_⟩) id
      rwa [← h2]
    | @plaq q q' _ h ih =>
      obtain ⟨x, hx, l, hl, v, hv, h1⟩ := ih
      obtain ⟨p, hp, h2⟩ := h
      refine ⟨x, hx, l, hl, v, hv, .step h1 hp ?_ ?_⟩ <;>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [plaqEnds]
    | @hull x p' _ hp' h ih =>
      change ChainReached τ m ρ lo hi O₁ O₂ (plaqSrc p')
      rw [hacross hp']
      rcases ih with ih | ⟨hcyc, p, hp, hph, hpc⟩
      · have h1 := hNp ih h
        obtain ⟨c, hc, hcp⟩ := hdst (p := p') (a := ρ + 1) (by omega) fun j ↦ (h1 j).2
        rw [hc]
        exact hnear hcp h1
      · -- one more step of the chain
        have h1 := hfar hp hpc
        obtain ⟨c', hc', hcp'⟩ := hdst (p := p') (a := 2 * ρ + 2 + 2 * R) (by omega) fun j ↦ by
          have := (h1 j).2
          have := hpp hph h j
          omega
        rw [hacross hp] at hpc
        obtain ⟨c, hc, -⟩ := hpc.exists_cube hR hbad
        have hcp := fun j ↦ (side_eq_some.2.1 hc j).symm
        rw [hc] at hpc
        rw [hc']
        obtain ⟨x₀, hx₀, l, hl, v, hv, h2⟩ := hpc
        obtain ⟨ℓ, hℓ, hℓs⟩ := hcyc.exists_space τ
        have hsub : ∀ {u}, u ∈ ends linkSrc linkDst (linkCluster A x) →
            IsEnd (Clusters.cluster linkEnds O₂ {linkSrc ℓ}) u := fun hu ↦
          isEnd_cluster (linkCluster_eq hℓ.2 ▸ hu)
        have hH : ∀ {p : BoxPlaq n} {c : BoxCube n}, p ∈ hullPlaqs (linkCluster A x) →
            (∀ j, (c j : ℕ) = p.val.1 j) → cubeBlock τ m c ∈
              hullBlocks τ m (Clusters.cluster linkEnds O₂ {linkSrc ℓ}) := fun {p c} hp hc j ↦ by
          obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ := exists_between hp j
          rw [← hc j] at hu' hw'
          exact ⟨⟨u, hsub hu, Nat.div_le_div_right hu'⟩, w, hsub hw, Nat.div_le_div_right hw'⟩
        have h3 := isChain_append (y := cubeBlock τ m c) (ℓ := ℓ) (z := cubeBlock τ m c') hl
          ⟨⟨v, hv, p, Clusters.mem_cluster.2 ⟨hp, some c, by simp [plaqEnds, hc], h2⟩, c,
            by simp [plaqEnds, hc], rfl⟩, ⟨linkSrc ℓ, mem_linkEnds.2 (.inl rfl),
              mem_cluster_iff.2 (linkCluster_eq hℓ.2 ▸ hℓ), hℓs, hH hph hcp, hH h hcp'⟩, trivial⟩
        exact ⟨x₀, hx₀, _, h3.1, some c', h3.2.symm ▸ mem_blockCubes.2 ⟨c', rfl, rfl⟩,
          .start (mem_singleton_self _)⟩
    | @ring x p _ hp h => exact .inl ⟨x, .refl, .inr ⟨p, hp, h⟩⟩
    | @met x p hx hp _ h ih =>
      have hc : IsCyclic (linkCluster A x) := hx.resolve_right (hout hp h ih)
      exact .inr ⟨hc, p, hp, h, ih⟩
  refine ⟨fun x hx hr hf ↦ ?_, fun q hq ↦ (key _ hq).exists_cube hR hbad, fun x j ⟨⟨u, hu, h1⟩, v,
    hv, h2⟩ ↦ ?_⟩
  · -- a vertex at the surface of `K'` is not reached
    have hxT := mem_ends_self hx
    rcases key _ hr with h | ⟨-, p, hp, hp', h⟩
    · obtain ⟨j, hj⟩ := hf
      have h3 := hlo j
      have h4 := hhi j
      have h5 := hord j
      have hx' : lo j / s j ≤ (x j : ℕ) / s j + ρ ∧
          (x j : ℕ) / s j ≤ hi j / s j + ρ := by
        obtain ⟨u, hu, h | ⟨p, h, h'⟩⟩ := h
        · obtain ⟨l, hl, -⟩ := id hxT
          have huT := mem_ends_of_connected hu ⟨l, hl⟩
          have h6 := hlong huT hxT j
          have h7 := hlong hxT huT j
          have h8 := hmono j (h j).1
          have h9 := hmono j (h j).2
          omega
        · have h6 := hpv h' hxT j
          have h7 := hplaqK h j
          omega
      rcases hj with hj | hj <;> rw [hj] at hx' <;> omega
    · exact hout hp hp' h ⟨x, hxT, hf⟩
  · have h3 := hlong hu hv j
    have h4 := hlo j
    have h5 := hhi j
    have h6 := hord j
    rw [h1, h2] at h3
    omega

end

/-! ### The event as a set of configurations of the shell -/

open scoped Classical in
/-- The closed plaquettes of the shell between two sub-boxes, as a finite set. -/
def closedFinset (lo hi lo' hi' : Fin 3 → ℕ) (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    Finset (BoxPlaq n) := {p | p ∈ closedPlaqs lo hi lo' hi' η}

open scoped Classical in
/-- The open links in a set of open elements, as a finite set. -/
def linkFinset (η : Finset (BoxPlaq n ⊕ BoxLink n)) : Finset (BoxLink n) := {l | .inr l ∈ η}

/-- **A configuration of the shell that is not good is bad.** -/
theorem isBadShell_of_notMem_goodShells {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hm : 0 < m) (hR : 0 < R) (hK : ∀ j, lo j ≤ hi j) (hn : ∀ j, hi' j ≤ n j)
    (hlo : ∀ j, lo' j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ lo j / blockSide τ m j)
    (hhi : ∀ j, hi j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ hi' j / blockSide τ m j)
    {η : Finset (BoxPlaq n ⊕ BoxLink n)} (hη : η ∉ goodShells lo hi lo' hi') :
    IsBadShell τ m ρ R lo hi lo' hi' (closedFinset lo hi lo' hi' η) (linkFinset η) := by
  by_contra h
  have h1 := isGood_of_not_isBad hm hR hK hn hlo hhi h
  have h2 : ((linkFinset η : Finset (BoxLink n)) : Set (BoxLink n)) = openLinks η := by
    ext l
    simp [linkFinset, openLinks]
  have h3 : ((closedFinset lo hi lo' hi' η : Finset (BoxPlaq n)) : Set (BoxPlaq n)) =
      closedPlaqs lo hi lo' hi' η := by
    ext p
    simp [closedFinset]
  rw [h2, h3] at h1
  exact hη h1

end LGT.CubicCells
