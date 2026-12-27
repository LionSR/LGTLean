/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrientedShell
import LGTLean.Net.OuterChains

/-!
# A good shell decouples a box from the outside

Two sub-boxes `K ⊂ K'` of the box, `A` the open links and `D` the closed plaquettes in the shell
`K' \ K`, as in Lemma 14 of `docs/conjectures/z2_phase_diagram.md`.

* `LGT.CubicCells.Reached`: the vertices and the cubes of the combined cluster of `K`. It contains
  the clusters of links and of closed plaquettes that are attached to `K`; the clusters of closed
  plaquettes with a plaquette in the hull of a cluster of links that is reached; and a cluster of
  links that contains a cycle or a vertex in the surface of `K'`, if its hull contains a plaquette
  of `K` or a closed plaquette that is reached.
* `LGT.CubicCells.IsGood`: the combined cluster does not come to the surface of `K'`, and no cluster
  of links in the shell joins two opposite faces of `K'`.
* `LGT.CubicCells.groupSpan_inf_eq_of_isGood`: **if the shell is good, the chains on the links of
  `K` that are spanned by the open elements outside `K` do not depend on the elements outside `K'`,
  for coefficients in any abelian group**; `LGT.CubicCells.openSpan_inf_eq_of_isGood` is the case of
  the field with two elements.
* `LGT.CubicCells.mean_congr_of_isGood`, `LGT.CubicCells.openProb_congr_of_isGood`: **so the
  conditional law in `K`, given all elements outside, is determined by a good shell.**
* `LGT.CubicCells.IsGood.mono`: a shell with less open links and less closed plaquettes than a good
  one is good; `LGT.CubicCells.isGood_empty`: the empty shell is good.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

open Linking Relation

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-! ### Clusters of links and their hulls -/

/-- The links of the cluster of the vertex `x`, for the open links `A`. -/
def linkCluster (A : Set (BoxLink n)) (x : BoxVertex n) : Set (BoxLink n) :=
  {l | l ∈ A ∧ ReflTransGen (Joined linkSrc linkDst A) x (linkSrc l)}

/-- The plaquettes in the hull of a set of links, that is in all sub-boxes that contain it. -/
def hullPlaqs (E : Set (BoxLink n)) : Set (BoxPlaq n) :=
  {p | ∀ lo hi, E ⊆ linksIn lo hi → p ∈ plaqsIn lo hi}

theorem hullPlaqs_mono {E E' : Set (BoxLink n)} (h : E ⊆ E') : hullPlaqs E ⊆ hullPlaqs E' :=
  fun _ hp lo hi h' ↦ hp lo hi (h.trans h')

/-- **The hull is a sub-box**, with a vertex of the links in each face. -/
theorem exists_hull (E : Set (BoxLink n)) : ∃ lo hi : Fin 3 → ℕ, E ⊆ linksIn lo hi ∧
    plaqsIn lo hi ⊆ hullPlaqs E ∧ (E.Nonempty → ∀ j,
      (∃ y ∈ ends linkSrc linkDst E, (y j : ℕ) = lo j) ∧
        ∃ y ∈ ends linkSrc linkDst E, (y j : ℕ) = hi j) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ 0, Set.empty_subset _, fun p hp ↦ ?_, fun h ↦ (h.ne_empty rfl).elim⟩
    have h := hp 0
    dsimp only at h
    omega
  · let Y : Finset (BoxVertex n) := {x | x ∈ ends linkSrc linkDst E}
    have hY : Y.Nonempty := ⟨linkSrc l₀, mem_filter.2 ⟨mem_univ _, l₀, hl₀, .inl rfl⟩⟩
    have h1 := fun j : Fin 3 ↦ exists_min_image Y (fun x ↦ (x j : ℕ)) hY
    have h2 := fun j : Fin 3 ↦ exists_max_image Y (fun x ↦ (x j : ℕ)) hY
    choose a ha ha' using h1
    choose b hb hb' using h2
    have ha0 := fun j ↦ (mem_filter.1 (ha j)).2
    have hb0 := fun j ↦ (mem_filter.1 (hb j)).2
    refine ⟨fun j ↦ a j j, fun j ↦ b j j, fun l hl j ↦ ?_, fun p hp lo hi h j ↦ ?_,
      fun _ j ↦ ⟨⟨a j, ha0 j, rfl⟩, b j, hb0 j, rfl⟩⟩
    · have h3 := ha' j (linkSrc l) (mem_filter.2 ⟨mem_univ _, l, hl, .inl rfl⟩)
      have h4 := hb' j (linkSrc l) (mem_filter.2 ⟨mem_univ _, l, hl, .inl rfl⟩)
      have h5 := hb' j (linkDst l) (mem_filter.2 ⟨mem_univ _, l, hl, .inr rfl⟩)
      refine ⟨h3, ?_⟩
      by_cases hj : j = l.val.2
      · subst hj
        rw [ite_eq_left rfl]
        rw [linkDst, boxShift, Function.update_self] at h5
        exact h5
      · rw [ite_eq_right hj]
        exact h4
    · have h3 := hp j
      have h4 := ends_linksIn_subset h (ha0 j) j
      have h5 := ends_linksIn_subset h (hb0 j) j
      dsimp only at h3
      omega

theorem reflTransGen_joined_symm {A : Set (BoxLink n)} {x y : BoxVertex n}
    (h : ReflTransGen (Joined linkSrc linkDst A) x y) :
    ReflTransGen (Joined linkSrc linkDst A) y x := reflTransGen_symm h

theorem connected_of_mem_ends {A : Set (BoxLink n)} {x y : BoxVertex n}
    (h : y ∈ ends linkSrc linkDst (linkCluster A x)) :
    ReflTransGen (Joined linkSrc linkDst A) x y := by
  obtain ⟨l, ⟨hl, h1⟩, rfl | rfl⟩ := h
  · exact h1
  · exact h1.tail ⟨l, hl, .inl ⟨rfl, rfl⟩⟩

theorem linkCluster_eq {A : Set (BoxLink n)} {x y : BoxVertex n}
    (h : ReflTransGen (Joined linkSrc linkDst A) x y) : linkCluster A x = linkCluster A y :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨(reflTransGen_joined_symm h).trans, h.trans⟩

/-- Two clusters are equal or have no common vertex. -/
theorem linkCluster_disjoint {A : Set (BoxLink n)} {x y : BoxVertex n}
    (h : linkCluster A x ≠ linkCluster A y) :
    Disjoint (ends linkSrc linkDst (linkCluster A x)) (ends linkSrc linkDst (linkCluster A y)) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ h ((linkCluster_eq (connected_of_mem_ends h1)).trans
    (linkCluster_eq (connected_of_mem_ends h2)).symm)

theorem linkCluster_mono {A A' : Set (BoxLink n)} (h : A ⊆ A') (x : BoxVertex n) :
    linkCluster A x ⊆ linkCluster A' x := fun _ hl ↦
  ⟨h hl.1, ReflTransGen.mono (fun _ _ g ↦ g.mono h) _ _ hl.2⟩

/-- The set of links contains a cycle. -/
def IsCyclic (E : Set (BoxLink n)) : Prop := cycles 𝔽 linkSrc linkDst E ≠ ⊥

/-- A vertex with a coordinate at a face of a sub-box. -/
def AtFace (lo hi : Fin 3 → ℕ) (x : BoxVertex n) : Prop := ∃ j, (x j : ℕ) = lo j ∨ (x j : ℕ) = hi j

/-- The set of links comes to the surface of a sub-box. -/
def IsOuter (lo hi : Fin 3 → ℕ) (E : Set (BoxLink n)) : Prop :=
  ∃ x ∈ ends linkSrc linkDst E, AtFace lo hi x

theorem IsCyclic.mono {E E' : Set (BoxLink n)} (h : E ⊆ E') (hE : IsCyclic E) : IsCyclic E' :=
  fun h' ↦ hE (le_bot_iff.1 (h' ▸ cycles_mono _ _ h))

theorem ends_mono {E E' : Set (BoxLink n)} (h : E ⊆ E') :
    ends linkSrc linkDst E ⊆ ends linkSrc linkDst E' := fun _ ⟨l, hl, h1⟩ ↦ ⟨l, h hl, h1⟩

theorem IsOuter.mono {lo hi : Fin 3 → ℕ} {E E' : Set (BoxLink n)} (h : E ⊆ E')
    (hE : IsOuter lo hi E) : IsOuter lo hi E' := by
  obtain ⟨x, hx, h1⟩ := hE
  exact ⟨x, ends_mono h hx, h1⟩

/-! ### The combined cluster -/

section

variable (lo hi lo' hi' : Fin 3 → ℕ) (A : Set (BoxLink n)) (D : Set (BoxPlaq n))

/-- **The combined cluster** of the sub-box with the corners `lo` and `hi`, for the open links `A`
and the closed plaquettes `D`: its vertices and its cubes. -/
inductive Reached : BoxVertex n ⊕ Option (BoxCube n) → Prop
  | vertex {x : BoxVertex n} (h : x ∈ verticesIn lo hi) : Reached (.inl x)
  | cube {p : BoxPlaq n} {q : Option (BoxCube n)} (hp : p ∈ plaqsIn lo hi)
      (h : plaqSrc p = q ∨ plaqDst p = q) : Reached (.inr q)
  | link {x y : BoxVertex n} (hx : Reached (.inl x)) (h : Joined linkSrc linkDst A x y) :
      Reached (.inl y)
  | plaq {q q' : Option (BoxCube n)} (hq : Reached (.inr q)) (h : Joined plaqSrc plaqDst D q q') :
      Reached (.inr q')
  | hull {x : BoxVertex n} {p : BoxPlaq n} (hx : Reached (.inl x)) (hp : p ∈ D)
      (h : p ∈ hullPlaqs (linkCluster A x)) : Reached (.inr (plaqSrc p))
  | ring {x : BoxVertex n} {p : BoxPlaq n}
      (hx : IsCyclic (linkCluster A x) ∨ IsOuter lo' hi' (linkCluster A x))
      (hp : p ∈ plaqsIn lo hi) (h : p ∈ hullPlaqs (linkCluster A x)) : Reached (.inl x)
  | met {x : BoxVertex n} {p : BoxPlaq n}
      (hx : IsCyclic (linkCluster A x) ∨ IsOuter lo' hi' (linkCluster A x)) (hp : p ∈ D)
      (hq : Reached (.inr (plaqSrc p))) (h : p ∈ hullPlaqs (linkCluster A x)) : Reached (.inl x)

/-- **A good shell**: no cluster of the combined cluster comes to the surface of the larger sub-box,
and no cluster of links joins two of its opposite faces. -/
structure IsGood : Prop where
  link : ∀ x ∈ ends linkSrc linkDst A, Reached lo hi lo' hi' A D (.inl x) → ¬AtFace lo' hi' x
  cube : ∀ q, Reached lo hi lo' hi' A D (.inr q) →
    ∃ c : BoxCube n, q = some c ∧ ∀ j, lo' j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi' j
  wide : ∀ x j, ¬((∃ y ∈ ends linkSrc linkDst (linkCluster A x), (y j : ℕ) = lo' j) ∧
    ∃ y ∈ ends linkSrc linkDst (linkCluster A x), (y j : ℕ) = hi' j)

variable {lo hi lo' hi' A D}

theorem Reached.mono {A' : Set (BoxLink n)} {D' : Set (BoxPlaq n)} (hA : A ⊆ A') (hD : D ⊆ D')
    {z : BoxVertex n ⊕ Option (BoxCube n)} (h : Reached lo hi lo' hi' A D z) :
    Reached lo hi lo' hi' A' D' z := by
  induction h with
  | vertex h => exact .vertex h
  | cube hp h => exact .cube hp h
  | link _ h ih => exact .link ih (h.mono hA)
  | plaq _ h ih => exact .plaq ih (h.mono hD)
  | hull _ hp h ih => exact .hull ih (hD hp) (hullPlaqs_mono (linkCluster_mono hA _) h)
  | ring hx hp h => exact .ring (hx.imp (IsCyclic.mono (linkCluster_mono hA _))
      (IsOuter.mono (linkCluster_mono hA _))) hp (hullPlaqs_mono (linkCluster_mono hA _) h)
  | met hx hp _ h ih =>
    exact .met (hx.imp (IsCyclic.mono (linkCluster_mono hA _))
      (IsOuter.mono (linkCluster_mono hA _))) (hD hp) ih (hullPlaqs_mono (linkCluster_mono hA _) h)

/-- **"Not good" is increasing in the open links and in the closed plaquettes.** -/
theorem IsGood.mono {A' : Set (BoxLink n)} {D' : Set (BoxPlaq n)} (hA : A ⊆ A') (hD : D ⊆ D')
    (h : IsGood lo hi lo' hi' A' D') : IsGood lo hi lo' hi' A D where
  link x hx hr := h.link x (ends_mono hA hx) (hr.mono hA hD)
  cube q hr := h.cube q (hr.mono hA hD)
  wide x j := fun ⟨⟨y, hy, h1⟩, z, hz, h2⟩ ↦ h.wide x j
    ⟨⟨y, ends_mono (linkCluster_mono hA x) hy, h1⟩, z, ends_mono (linkCluster_mono hA x) hz, h2⟩

theorem Reached.of_connected {x y : BoxVertex n} (hx : Reached lo hi lo' hi' A D (.inl x))
    (h : ReflTransGen (Joined linkSrc linkDst A) x y) : Reached lo hi lo' hi' A D (.inl y) := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact .link ih h

end

/-! ### Geometry of the surface of a sub-box -/

/-- A link that is not in a sub-box has its vertices in this sub-box at a face. -/
theorem atFace_of_notMem_linksIn {lo hi : Fin 3 → ℕ} {l : BoxLink n} (h : l ∉ linksIn lo hi)
    {x : BoxVertex n} (hx : linkSrc l = x ∨ linkDst l = x) (hxv : x ∈ verticesIn lo hi) :
    AtFace lo hi x := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  have h1 := hxv j
  by_cases hd : j = l.val.2
  · refine ⟨j, ?_⟩
    rw [ite_eq_left hd] at hj
    rcases hx with rfl | rfl
    · simp only [linkSrc] at h1 ⊢
      omega
    · subst hd
      simp only [linkDst, boxShift, Function.update_self] at h1 ⊢
      omega
  · refine (hj ?_).elim
    rw [ite_eq_right hd]
    rcases hx with rfl | rfl
    · simpa only [linkSrc, add_zero] using h1
    · simpa only [linkDst, boxShift, Function.update_of_ne hd, add_zero] using h1

/-- A link that is not in the interior of a sub-box has its vertices in this sub-box at a face. -/
theorem atFace_of_not_innerLink {lo hi : Fin 3 → ℕ} {l : BoxLink n} (h : ¬InnerLink lo hi l)
    {x : BoxVertex n} (hx : linkSrc l = x ∨ linkDst l = x) (hxv : x ∈ verticesIn lo hi) :
    AtFace lo hi x := by
  by_cases hl : l ∈ linksIn lo hi
  · obtain ⟨j, hj⟩ : ∃ j, ¬(j ≠ l.val.2 → lo j < (l.val.1 j : ℕ) ∧ (l.val.1 j : ℕ) < hi j) := by
      by_contra g
      push Not at g
      exact h ⟨hl, g⟩
    rw [Classical.not_imp] at hj
    obtain ⟨hd, hj⟩ := hj
    have h1 := hl j
    rw [ite_eq_right hd] at h1
    refine ⟨j, ?_⟩
    rcases hx with rfl | rfl
    · simp only [linkSrc]
      omega
    · simp only [linkDst, boxShift, Function.update_of_ne hd]
      omega
  · exact atFace_of_notMem_linksIn hl hx hxv

theorem not_innerLink_of_isSurfaceLink {lo hi : Fin 3 → ℕ} {l : BoxLink n}
    (h : IsSurfaceLink lo hi l) : ¬InnerLink lo hi l := fun g ↦ by
  obtain ⟨j, hj, h⟩ := h
  have := g.2 j hj
  omega

/-- The two sides of a plaquette in coordinates. -/
theorem side_eq_some {p : BoxPlaq n} {c : BoxCube n} :
    (plaqSrc p = some c ↔ ∀ j, (p.val.1 j : ℕ) = c j + if j = p.val.2 then 1 else 0) ∧
      (plaqDst p = some c ↔ ∀ j, (p.val.1 j : ℕ) = c j) := by
  constructor
  · rw [plaqSrc, cubeAt_eq_some]
    refine forall_congr' fun j ↦ ?_
    have h1 : unit p.val.2 j = if j = p.val.2 then 1 else 0 := Pi.single_apply _ _ _
    rw [Pi.sub_apply, h1]
    simp only [cellPoint]
    split_ifs <;> omega
  · rw [plaqDst, cubeAt_eq_some]
    refine forall_congr' fun j ↦ ?_
    simp only [cellPoint]
    omega

/-- A plaquette with a side in a sub-box is in the sub-box. -/
theorem mem_plaqsIn_of_side {lo hi : Fin 3 → ℕ} {p : BoxPlaq n} {c : BoxCube n}
    (h : plaqSrc p = some c ∨ plaqDst p = some c)
    (hc : ∀ j, lo j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi j) : p ∈ plaqsIn lo hi := fun j ↦ by
  have h1 := hc j
  rcases h with h | h
  · have := side_eq_some.1.1 h j
    split_ifs at this ⊢ <;> omega
  · have := side_eq_some.2.1 h j
    split_ifs <;> omega

/-- A plaquette with both sides in a sub-box is in its interior. -/
theorem innerPlaq_of_sides {lo hi : Fin 3 → ℕ} {p : BoxPlaq n} {c c' : BoxCube n}
    (h : plaqSrc p = some c) (h' : plaqDst p = some c')
    (hc : ∀ j, lo j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi j)
    (hc' : ∀ j, lo j ≤ (c' j : ℕ) ∧ (c' j : ℕ) < hi j) : InnerPlaq lo hi p := by
  refine ⟨mem_plaqsIn_of_side (.inl h) hc, ?_⟩
  have h1 := side_eq_some.1.1 h p.val.2
  have h2 := side_eq_some.2.1 h' p.val.2
  have h3 := hc p.val.2
  have h4 := hc' p.val.2
  rw [ite_eq_left rfl] at h1
  omega

/-- **The shell without open links and closed plaquettes is good.** -/
theorem isGood_empty {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) :
    IsGood (n := n) lo hi lo' hi' ∅ ∅ where
  link x hx := by
    obtain ⟨l, hl, -⟩ := hx
    exact hl.elim
  wide x j := fun ⟨⟨_, ⟨_, hl, _⟩, _⟩, _⟩ ↦ hl.1.elim
  cube q hq := by
    have key : ∀ z : BoxVertex n ⊕ Option (BoxCube n), Reached lo hi lo' hi' ∅ ∅ z →
        ∀ q, z = .inr q → ∃ c : BoxCube n, q = some c ∧
          ∀ j, lo' j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi' j := fun z hz ↦ by
      induction hz with
      | vertex h => exact fun q h ↦ by cases h
      | link _ h ih => exact fun q h ↦ by cases h
      | ring _ _ h => exact fun q h ↦ by cases h
      | met _ hp => exact hp.elim
      | hull _ hp => exact hp.elim
      | plaq _ h =>
        obtain ⟨p, hp, -⟩ := h
        exact hp.elim
      | @cube p q hp h =>
        rintro q' h'
        obtain rfl := Sum.inr.inj h'
        have hb : ∀ j, lo j ≤ (p.val.1 j : ℕ) ∧ (p.val.1 j : ℕ) ≤ hi j := fun j ↦ by
          have := hp j
          split_ifs at this <;> omega
        rcases h with rfl | rfl
        · have h1 : ∀ j, (p.val.1 j : ℕ) - (if j = p.val.2 then 1 else 0) < n j := fun j ↦ by
            have := hb j; have := hK j; have := hn j; omega
          refine ⟨fun j ↦ ⟨_, h1 j⟩, side_eq_some.1.2 fun j ↦ ?_, fun j ↦ ?_⟩ <;>
            have := hb j <;> have := hK j <;> dsimp only <;> split_ifs <;> omega
        · have h1 : ∀ j, (p.val.1 j : ℕ) < n j := fun j ↦ by
            have := hb j; have := hK j; have := hn j; omega
          refine ⟨fun j ↦ ⟨_, h1 j⟩, side_eq_some.2.2 fun j ↦ rfl, fun j ↦ ?_⟩
          have := hb j; have := hK j
          dsimp only
          omega
    exact key _ hq q rfl

/-! ### The decoupling -/

/-- **One direction.** `ω`, `E` and `ω'`, `E'` are the closed plaquettes and the open links of two
configurations outside `K`, with all plaquettes of `K` closed; they agree in the shell. -/
theorem groupSpan_inf_le_of_isGood (G : Type*) [AddCommGroup G]
    {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) {ω ω' D : Set (BoxPlaq n)} {E E' A : Set (BoxLink n)}
    (hω : plaqsIn lo hi ⊆ ω) (hωD : ∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ ω ↔ p ∈ D))
    (hωD' : ∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ ω' ↔ p ∈ D))
    (hEA : E ∩ linksIn lo' hi' = A) (hEA' : E' ∩ linksIn lo' hi' = A)
    (hG : IsGood lo hi lo' hi' A D) :
    GroupChains.openSpan (OrientedCells.boundary n G) ωᶜ E ⊓
        GroupChains.supportedOn G (linksIn lo hi) ≤
      GroupChains.openSpan (OrientedCells.boundary n G) ω'ᶜ E' := by
  classical
  have hAK : A ⊆ linksIn lo' hi' := hEA ▸ Set.inter_subset_right
  let R : Set (Option (BoxCube n)) := {q | Reached lo hi lo' hi' A D (.inr q)}
  let N : Set (BoxLink n) := {l | l ∈ A ∧ Reached lo hi lo' hi' A D (.inl (linkSrc l))}
  have hKR : ∀ p ∈ plaqsIn (n := n) lo hi, p ∈ touching R := fun p hp ↦ .inl (.cube hp (.inl rfl))
  have hreach : ∀ {x y : BoxVertex n}, y ∈ ends linkSrc linkDst (linkCluster A x) →
      (Reached lo hi lo' hi' A D (.inl x) ↔ Reached lo hi lo' hi' A D (.inl y)) := fun h ↦
    ⟨fun g ↦ g.of_connected (connected_of_mem_ends h),
      fun g ↦ g.of_connected (reflTransGen_joined_symm (connected_of_mem_ends h))⟩
  have hTA : ∀ x, linkCluster A x ⊆ A := fun x l hl ↦ hl.1
  have hself : ∀ l ∈ A, l ∈ linkCluster A (linkSrc l) := fun l hl ↦ ⟨hl, .refl⟩
  have hNr : ∀ x ∈ ends linkSrc linkDst N, Reached lo hi lo' hi' A D (.inl x) := by
    rintro x ⟨l, hl, h⟩
    exact (hreach ⟨l, hself l hl.1, h⟩).1 hl.2
  have hKv : ∀ x : BoxVertex n, x ∈ verticesIn lo hi → x ∈ verticesIn lo' hi' ∧ ¬AtFace lo' hi' x :=
    fun x hx ↦ ⟨fun j ↦ by have := hx j; have := hK j; omega, fun ⟨j, hj⟩ ↦ by
      have := hx j; have := hK j; omega⟩
  have hAv : ∀ x ∈ ends linkSrc linkDst A, x ∈ verticesIn lo' hi' := ends_linksIn_subset hAK
  -- a link of `E` that is not in `N` and has a vertex that is reached or in `K`
  have hsep : ∀ x : BoxVertex n, Reached lo hi lo' hi' A D (.inl x) → x ∈ verticesIn lo' hi' →
      ¬AtFace lo' hi' x → x ∉ ends linkSrc linkDst (E \ N) := by
    rintro x hx hxv hxf ⟨l, ⟨hlE, hlN⟩, h⟩
    by_cases hl : l ∈ linksIn lo' hi'
    · have hlA : l ∈ A := hEA ▸ ⟨hlE, hl⟩
      exact hlN ⟨hlA, (hreach ⟨l, hself l hlA, h⟩).2 hx⟩
    · exact hxf (atFace_of_notMem_linksIn hl h hxv)
  choose a b hab hab' hab'' using fun T : Set (BoxLink n) ↦ exists_hull T
  have hhullK : ∀ x, hullPlaqs (linkCluster A x) ⊆ plaqsIn lo' hi' := fun x p hp ↦
    hp _ _ ((hTA x).trans hAK)
  let J : Finset (Set (BoxLink n)) := (univ : Finset (BoxVertex n)).image (linkCluster A)
  have hJd : ∀ T ∈ J, ∀ T' ∈ J, T ≠ T' →
      Disjoint (ends linkSrc linkDst T) (ends linkSrc linkDst T') := fun T hT T' hT' h ↦ by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hT
    obtain ⟨y, -, rfl⟩ := mem_image.1 hT'
    exact linkCluster_disjoint h
  refine OrientedCells.openSpan_inf_le (lo' := lo') (hi' := hi') (R := R) (N := N) (M := E \ N) hn
    (fun l hl ↦ ?_) (Set.disjoint_left.2 fun x hx ↦ ?_) (Set.disjoint_left.2 fun x hx ↦ ?_)
    ?_ ?_ (fun p hp hpR ↦ ?_) fun l hl ↦ ?_
  · by_cases h : l ∈ N
    exacts [.inl h, .inr ⟨hl, h⟩]
  · have hxA : x ∈ ends linkSrc linkDst A := ends_mono (fun l (hl : l ∈ N) ↦ hl.1) hx
    exact hsep x (hNr x hx) (hAv x hxA) (hG.link x hxA (hNr x hx))
  · exact hsep x (.vertex hx) (hKv x hx).1 (hKv x hx).2
  · -- the clusters that are reached
    let J' := J.filter fun T ↦ T ⊆ N
    have h1 : linksIn lo hi ∪ N ⊆ linksIn lo hi ∪ ⋃ T ∈ J', T := by
      refine Set.union_subset_union_right _ fun l hl ↦ ?_
      simp only [Set.mem_iUnion]
      refine ⟨linkCluster A (linkSrc l), mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _),
        fun l' hl' ↦ ⟨hl'.1, hl.2.of_connected hl'.2⟩⟩, hself l hl.1⟩
    refine (GroupChains.cycles_mono _ _ h1).trans
      (OrientedCells.exists_surface_of_attached J' (lo' := a) (hi' := b)
      (fun T _ ↦ hab T) (fun T hT T' hT' ↦ hJd T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1)
        (fun p hp h ↦ h.2 (hKR p hp)) fun T hT p hp h ↦ h.2 ?_)
    obtain ⟨hT, hTN⟩ := mem_filter.1 hT
    obtain ⟨x, -, rfl⟩ := mem_image.1 hT
    have hp' := hab' _ hp
    by_cases hpK : p ∈ plaqsIn lo hi
    · exact hKR p hpK
    · have hpD := (hωD' p (hhullK x hp') hpK).1 h.1
      refine .inl (.hull (x := x) ?_ hpD hp')
      by_contra hx
      -- the cluster is not empty, since its hull is not
      rcases (linkCluster A x).eq_empty_or_nonempty with h0 | ⟨l, hl⟩
      · have h2 := hp' (fun _ ↦ 1) (fun _ ↦ 0) (h0 ▸ Set.empty_subset _) 0
        dsimp only at h2
        omega
      · exact hx ((hreach ⟨l, hl, .inl rfl⟩).2 (hTN hl).2)
  · -- the other clusters
    let J' := J.filter fun T ↦ Disjoint T N
    let Dh : Set (BoxLink n) → Set (BoxLink n) := fun T ↦
      if IsCyclic T ∨ IsOuter lo' hi' T then linksIn (a T) (b T) else T
    have h1 : E \ N ⊆ {l | ¬InnerLink lo' hi' l} ∪ ⋃ T ∈ J', T := fun l hl ↦ by
      by_cases hlK : l ∈ linksIn lo' hi'
      · have hlA : l ∈ A := hEA ▸ ⟨hl.1, hlK⟩
        refine .inr ?_
        simp only [Set.mem_iUnion]
        refine ⟨linkCluster A (linkSrc l), mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _),
          Set.disjoint_left.2 fun l' hl' h ↦ hl.2 ⟨hlA, ?_⟩⟩, hself l hlA⟩
        exact h.2.of_connected (reflTransGen_joined_symm hl'.2)
      · exact .inl fun h ↦ hlK h.1
    refine (GroupChains.cycles_mono _ _ h1).trans
      ((GroupChains.cycles_attached_le _ _ J' _ (D := Dh) (fun T _ ↦ ?_)
      (fun T hT T' hT' ↦ hJd T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1)
        fun T hT x hx y hy ↦ ?_).trans (sup_le (fun c hc ↦ AddSubgroup.mem_sup_right
          ((GroupChains.mem_cycles _ _).1 hc).1) (iSup₂_le fun T hT ↦ ?_)))
    · dsimp only [Dh]
      split_ifs
      exacts [hab T, subset_rfl]
    · -- the vertices at the surface are connected in the hull
      obtain ⟨hT, -⟩ := mem_filter.1 hT
      obtain ⟨z, -, rfl⟩ := mem_image.1 hT
      have h2 : ∀ x ∈ ends linkSrc linkDst {l : BoxLink n | ¬InnerLink lo' hi' l} ∩
          ends linkSrc linkDst (linkCluster A z), AtFace lo' hi' x := by
        rintro x ⟨⟨l, hl, h⟩, hx⟩
        exact atFace_of_not_innerLink hl h (hAv x (ends_mono (hTA z) hx))
      have hDh : Dh (linkCluster A z) = linksIn (a (linkCluster A z)) (b (linkCluster A z)) :=
        ite_eq_left (.inr ⟨x, hx.2, h2 x hx⟩)
      rw [hDh]
      have hne : (linkCluster A z).Nonempty := by
        obtain ⟨l, hl, -⟩ := hx.2
        exact ⟨l, hl⟩
      have hsub : {l : BoxLink n | IsSurfaceLink lo' hi' l ∧
          l ∈ linksIn (a (linkCluster A z)) (b (linkCluster A z))} ⊆
            {l | ¬InnerLink lo' hi' l} ∩ linksIn (a (linkCluster A z)) (b (linkCluster A z)) :=
        fun l hl ↦ ⟨not_innerLink_of_isSurfaceLink hl.1, hl.2⟩
      refine ReflTransGen.mono (fun _ _ h ↦ h.mono hsub) _ _ (subsurface_connected
          (lo' := lo') (hi' := hi') (fun j hj ↦ hG.wide z j ?_)
            (ends_linksIn_subset (hab _) hx.2) (ends_linksIn_subset (hab _) hy.2)
              (h2 x hx) (h2 y hy))
      obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hab'' _ hne j
      have h3 := hAv u (ends_mono (hTA z) hu) j
      have h4 := hAv v (ends_mono (hTA z) hv) j
      exact ⟨⟨u, hu, by omega⟩, v, hv, by omega⟩
    · obtain ⟨hT, hTN⟩ := mem_filter.1 hT
      obtain ⟨z, -, rfl⟩ := mem_image.1 hT
      by_cases hc : IsCyclic (linkCluster A z) ∨ IsOuter lo' hi' (linkCluster A z)
      · have hDh : Dh (linkCluster A z) = linksIn (a (linkCluster A z)) (b (linkCluster A z)) :=
          ite_eq_left hc
        rw [hDh]
        have hsub : plaqsIn (a (linkCluster A z)) (b (linkCluster A z)) ⊆ (ω ∩ touching R)ᶜ := ?_
        · exact ((OrientedCells.cycles_linksIn_le _ _).trans (AddSubgroup.map_mono
            (GroupChains.supportedOn_mono hsub))).trans le_sup_left
        intro p hp h
        have hp' := hab' _ hp
        -- the cluster would be reached
        have hz : Reached lo hi lo' hi' A D (.inl z) := by
          by_cases hpK : p ∈ plaqsIn lo hi
          · exact .ring hc hpK hp'
          · have hpD := (hωD p (hhullK z hp') hpK).1 h.1
            refine .met hc hpD ?_ hp'
            rcases h.2 with h | h
            · exact h
            · exact .plaq h ⟨p, hpD, .inr ⟨rfl, rfl⟩⟩
        rcases (linkCluster A z).eq_empty_or_nonempty with h0 | ⟨l, hl⟩
        · have h2 := hp' (fun _ ↦ 1) (fun _ ↦ 0) (h0 ▸ Set.empty_subset _) 0
          dsimp only at h2
          omega
        · exact Set.disjoint_left.1 hTN hl ⟨hl.1, (hreach ⟨l, hl, .inl rfl⟩).1 hz⟩
      · have hDh : Dh (linkCluster A z) = linkCluster A z := ite_eq_right hc
        rw [hDh, GroupChains.cycles_eq_bot _ _ (not_not.1 fun h ↦ hc (.inl h))]
        exact bot_le
  · -- the closed plaquettes that are reached
    have hside : ∃ c : BoxCube n, (plaqSrc p = some c ∨ plaqDst p = some c) ∧
        ∀ j, lo' j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi' j := by
      rcases hpR with h | h
      · obtain ⟨c, hc, h1⟩ := hG.cube _ h
        exact ⟨c, .inl hc, h1⟩
      · obtain ⟨c, hc, h1⟩ := hG.cube _ h
        exact ⟨c, .inr hc, h1⟩
    obtain ⟨c, hc, hc'⟩ := hside
    have hpK' := mem_plaqsIn_of_side hc hc'
    have h1 : p ∈ ω ∧ plaqSrc p ∈ R ∧ plaqDst p ∈ R := by
      by_cases hpK : p ∈ plaqsIn lo hi
      · exact ⟨hω hpK, .cube hpK (.inl rfl), .cube hpK (.inr rfl)⟩
      · have hpD := (hωD' p hpK' hpK).1 hp
        refine ⟨(hωD p hpK' hpK).2 hpD, ?_⟩
        rcases hpR with h | h
        · exact ⟨h, .plaq h ⟨p, hpD, .inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨.plaq h ⟨p, hpD, .inr ⟨rfl, rfl⟩⟩, h⟩
    obtain ⟨c₁, h2, h3⟩ := hG.cube _ h1.2.1
    obtain ⟨c₂, h4, h5⟩ := hG.cube _ h1.2.2
    exact ⟨h1.1, h1.2.1, h1.2.2, innerPlaq_of_sides h2 h4 h3 h5⟩
  · exact (hEA' ▸ hl.1 : l ∈ E' ∩ linksIn lo' hi').1

/-- **A good shell decouples.** The chains on the links of `K` that are spanned by the open elements
outside `K` are the same for two configurations that agree in a good shell, for coefficients in
any abelian group `G`. -/
theorem groupSpan_inf_eq_of_isGood (G : Type*) [AddCommGroup G]
    {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) {ω ω' D : Set (BoxPlaq n)} {E E' A : Set (BoxLink n)}
    (hω : plaqsIn lo hi ⊆ ω) (hω' : plaqsIn lo hi ⊆ ω')
    (hωD : ∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ ω ↔ p ∈ D))
    (hωD' : ∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ ω' ↔ p ∈ D))
    (hEA : E ∩ linksIn lo' hi' = A) (hEA' : E' ∩ linksIn lo' hi' = A)
    (hG : IsGood lo hi lo' hi' A D) :
    GroupChains.openSpan (OrientedCells.boundary n G) ωᶜ E ⊓
        GroupChains.supportedOn G (linksIn lo hi) =
      GroupChains.openSpan (OrientedCells.boundary n G) ω'ᶜ E' ⊓
        GroupChains.supportedOn G (linksIn lo hi) :=
  le_antisymm
    (le_inf (groupSpan_inf_le_of_isGood G hn hK hω hωD hωD' hEA hEA' hG) inf_le_right)
    (le_inf (groupSpan_inf_le_of_isGood G hn hK hω' hωD' hωD hEA' hEA hG) inf_le_right)

/-- Modulo two the orientations do not matter. -/
theorem boundary_eq_boxBoundary (S : BoxPlaq n → 𝔽) :
    OrientedCells.boundary n 𝔽 S = boxBoundary n S := by
  refine coeff_injective (funext fun ⟨x, i⟩ ↦ ?_)
  rw [OrientedCells.coeff_boundary, coeff_boxBoundary]
  have h : ∀ u v w y : 𝔽, u - v + (w - y) = u + (w + (v + y)) := by decide
  exact h _ _ _ _

theorem mem_openSpan_iff_mem_groupSpan {P : Set (BoxPlaq n)} {E : Set (BoxLink n)}
    {c : BoxLink n → 𝔽} : c ∈ openSpan (boxBoundary n) P E ↔
      c ∈ GroupChains.openSpan (OrientedCells.boundary n 𝔽) P E := by
  rw [openSpan, GroupChains.openSpan, Submodule.mem_sup, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, e, he, rfl⟩
    exact ⟨_, ⟨S, hS, boundary_eq_boxBoundary S⟩, e, he, rfl⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, e, he, rfl⟩
    exact ⟨_, ⟨S, hS, (boundary_eq_boxBoundary S).symm⟩, e, he, rfl⟩

/-- **A good shell decouples**, modulo two. The chains on the links of `K` that are spanned by
the open elements outside `K` are the same for two configurations that agree in a good shell. -/
theorem openSpan_inf_eq_of_isGood {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) {ω ω' D : Set (BoxPlaq n)} {E E' A : Set (BoxLink n)}
    (hω : plaqsIn lo hi ⊆ ω) (hω' : plaqsIn lo hi ⊆ ω')
    (hωD : ∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ ω ↔ p ∈ D))
    (hωD' : ∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ ω' ↔ p ∈ D))
    (hEA : E ∩ linksIn lo' hi' = A) (hEA' : E' ∩ linksIn lo' hi' = A)
    (hG : IsGood lo hi lo' hi' A D) :
    openSpan (boxBoundary n) ωᶜ E ⊓ supportedOn 𝔽 (linksIn lo hi) =
      openSpan (boxBoundary n) ω'ᶜ E' ⊓ supportedOn 𝔽 (linksIn lo hi) := by
  ext c
  rw [Submodule.mem_inf, Submodule.mem_inf, mem_openSpan_iff_mem_groupSpan,
    mem_openSpan_iff_mem_groupSpan]
  exact SetLike.ext_iff.1 (groupSpan_inf_eq_of_isGood 𝔽 hn hK hω hω' hωD hωD' hEA hEA' hG) c

/-! ### The conditional law -/

open scoped Classical in
/-- The plaquettes and the links of a sub-box. -/
def cellsIn (lo hi : Fin 3 → ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  {e | e.elim (· ∈ plaqsIn lo hi) (· ∈ linksIn lo hi)}

theorem mem_cellsIn_inl {lo hi : Fin 3 → ℕ} {p : BoxPlaq n} :
    .inl p ∈ cellsIn (n := n) lo hi ↔ p ∈ plaqsIn lo hi := by simp [cellsIn]

theorem mem_cellsIn_inr {lo hi : Fin 3 → ℕ} {l : BoxLink n} :
    .inr l ∈ cellsIn (n := n) lo hi ↔ l ∈ linksIn lo hi := by simp [cellsIn]

/-- The open links in a set of open elements. -/
def openLinks (η : Finset (BoxPlaq n ⊕ BoxLink n)) : Set (BoxLink n) := {l | .inr l ∈ η}

/-- The closed plaquettes in the shell between two sub-boxes. -/
def closedPlaqs (lo hi lo' hi' : Fin 3 → ℕ) (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    Set (BoxPlaq n) := {p | .inl p ∈ cellsIn lo' hi' \ cellsIn lo hi ∧ .inl p ∉ η}

/-- The good configurations of the shell between two sub-boxes. -/
def goodShells (lo hi lo' hi' : Fin 3 → ℕ) : Set (Finset (BoxPlaq n ⊕ BoxLink n)) :=
  {η | IsGood lo hi lo' hi' (openLinks η) (closedPlaqs lo hi lo' hi' η)}

theorem links_subset_linksIn {lo hi : Fin 3 → ℕ} : ∀ e ∈ cellsIn (n := n) lo hi,
    ∀ l ∈ boxSet n e, l ∈ linksIn lo hi := by
  rintro (p | l) he l' hl'
  · have hp := mem_cellsIn_inl.1 he
    obtain ⟨h1, h2, h3⟩ := fin_ne p.val.2
    have hl : l' ∈ ({plaqLinkA p, plaqLinkB p, plaqLinkC p, plaqLinkD p} : Finset (BoxLink n)) :=
      hl'
    simp only [mem_insert, mem_singleton] at hl
    intro j
    have e0 := hp j
    rcases fin_cases_of p.val.2 j with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
      simp [plaqLinkA, plaqLinkB, plaqLinkC, plaqLinkD, boxShift, h1, h2, h3, h1.symm, h2.symm,
        h3.symm] at e0 ⊢ <;> omega
  · have h1 : l' ∈ ({l} : Finset (BoxLink n)) := hl'
    rw [mem_singleton.1 h1]
    exact mem_cellsIn_inr.1 he

/-- The chains spanned outside a sub-box, by the plaquettes and the links. -/
theorem outerChains_eq (lo hi : Fin 3 → ℕ) (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    SpinClusters.outerChains (boxSet n) (cellsIn lo hi) (linksIn lo hi) η =
      openSpan (boxBoundary n) {p | .inl p ∉ η ∨ p ∈ plaqsIn lo hi}ᶜ
        {l | .inr l ∈ η ∧ l ∉ linksIn lo hi} ⊓ supportedOn 𝔽 (linksIn lo hi) := by
  classical
  have h1 : η \ cellsIn lo hi = openCells (univ.filter fun p : BoxPlaq n ↦
      .inl p ∉ η ∨ p ∈ plaqsIn lo hi) (univ.filter fun l : BoxLink n ↦
        .inr l ∈ η ∧ l ∉ linksIn lo hi) := by
    ext e
    rcases e with p | l
    · rw [inl_mem_openCells, mem_sdiff, mem_cellsIn_inl]
      simp only [mem_filter, mem_univ, true_and, not_or, not_not]
    · rw [inr_mem_openCells, mem_sdiff, mem_cellsIn_inr]
      simp only [mem_filter, mem_univ, true_and]
  rw [SpinClusters.outerChains, h1, openSpan_eq (S := boxSet n) (fun _ ↦ rfl) boxBoundary_single]
  simp only [coe_filter, mem_univ, true_and]

/-- The closed plaquettes and the open links outside `K` in the shell. -/
theorem shell_elements {lo hi lo' hi' : Fin 3 → ℕ} {η ζ : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hζ : ζ ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    (∀ p ∈ plaqsIn lo' hi', p ∉ plaqsIn lo hi → (p ∈ {p | .inl p ∉ ζ ∨ p ∈ plaqsIn lo hi} ↔
      p ∈ closedPlaqs lo hi lo' hi' (η ∩ (cellsIn lo' hi' \ cellsIn lo hi)))) ∧
    {l | .inr l ∈ ζ ∧ l ∉ linksIn lo hi} ∩ linksIn lo' hi' =
      openLinks (η ∩ (cellsIn lo' hi' \ cellsIn lo hi)) := by
  set Q := cellsIn (n := n) lo' hi' \ cellsIn lo hi with hQ
  refine ⟨fun p hp hp' ↦ ?_, Set.ext fun l ↦ ?_⟩
  · have h1 : .inl p ∈ Q := mem_sdiff.2 ⟨mem_cellsIn_inl.2 hp, fun g ↦ hp' (mem_cellsIn_inl.1 g)⟩
    have h2 : (.inl p ∈ ζ ∩ Q) ↔ .inl p ∈ ζ := by rw [mem_inter]; exact and_iff_left h1
    rw [hζ] at h2
    simp only [closedPlaqs, Set.mem_ofPred_eq, ← hQ, h1, true_and, h2, hp', or_false]
  · rw [← hζ]
    simp only [openLinks, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_inter, hQ, mem_sdiff,
      mem_cellsIn_inr]
    tauto

/-- **The chains that the outside spans on `K` depend on a good shell only.** -/
theorem outerChains_congr_of_isGood {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j)
    {η η' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hη : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    SpinClusters.outerChains (boxSet n) (cellsIn lo hi) (linksIn lo hi) η =
      SpinClusters.outerChains (boxSet n) (cellsIn lo hi) (linksIn lo hi) η' := by
  rw [outerChains_eq, outerChains_eq]
  obtain ⟨h1, h2⟩ := shell_elements (η := η) rfl
  obtain ⟨h3, h4⟩ := shell_elements h.symm
  exact openSpan_inf_eq_of_isGood hn hK (fun p hp ↦ .inr hp) (fun p hp ↦ .inr hp) h1 h3 h2 h4 hη

/-- **The conditional law in a sub-box is determined by a good shell.** `p` are any probabilities,
`η` and `η'` two sets of open elements that agree in the shell `K' \ K`. If the shell is good, the
conditional means of a function of the elements of `K`, given all elements outside, are the same. -/
theorem mean_congr_of_isGood {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) (p : BoxPlaq n ⊕ BoxLink n → ℝ)
    {F : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ}
    (hF : ∀ O O', O ∩ cellsIn lo hi = O' ∩ cellsIn lo hi → F O = F O')
    {η η' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hη : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    SpinClusters.mean (boxSet n) (SpinClusters.outerValues (cellsIn lo hi) p η) F =
      SpinClusters.mean (boxSet n) (SpinClusters.outerValues (cellsIn lo hi) p η') F := by
  exact SpinClusters.mean_outerValues_congr links_subset_linksIn hF
    (outerChains_congr_of_isGood hn hK hη h)

/-- The same for the probability that an element of `K` is open: the hypothesis `hgood` of
`LGT.SpinClusters.openProb_sub_le_exp`. -/
theorem openProb_congr_of_isGood {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) (p : BoxPlaq n ⊕ BoxLink n → ℝ)
    {i : BoxPlaq n ⊕ BoxLink n} (hi₀ : i ∈ cellsIn lo hi) {η η' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hη : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    SpinClusters.openProb (boxSet n) (SpinClusters.outerValues (cellsIn lo hi) p η) i =
      SpinClusters.openProb (boxSet n) (SpinClusters.outerValues (cellsIn lo hi) p η') i :=
  mean_congr_of_isGood hn hK p (fun _ _ hO ↦ if_congr
    ⟨fun h ↦ (mem_inter.1 (hO ▸ mem_inter.2 ⟨h, hi₀⟩)).1,
      fun h ↦ (mem_inter.1 (hO.symm ▸ mem_inter.2 ⟨h, hi₀⟩)).1⟩ rfl rfl) hη h

end LGT.CubicCells
