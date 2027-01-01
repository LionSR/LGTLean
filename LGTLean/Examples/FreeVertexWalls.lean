/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexStars
import LGTLean.Examples.FreeVertexTwoScales

/-!
# Walls on a ring

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, on a ring: every
vertex `z` of the other sublattice `B` lies between two vertices of `A`
(`LGT.YangMills.MatterSites.IsRing`). With `n_z ∈ {0, 1, 2}` the number of the neighbours of `z` in
`A` that are not empty, the energies of the second scale
(`LGT.YangMills.MatterSites.wallEnergy`) are

* `h / 2`, `0`, `W - h / 2` for `n_z = 0, 1, 2`, the energy of a wall;
* `D₀` for a vertex of `A` that is neither empty nor full.

The configurations without energy are the two alternating fillings of `A`, and the translation by
one vertex of `A` exchanges them. The local operators on connected unions of stars satisfy the
hypotheses of `LGTLean/Reduction/PatternBalance.lean`
(`LGT.YangMills.MatterSites.IsRing.isBalancedPair`): the functions of the cells are `± 1` for a
vertex of `A` that is not empty or empty, and their sum is `∑_z (n_z - 1)`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {Ji m₀ : ℝ} {s : V → Bool} {D₀ h W J₂ : ℝ}
  {x y : E ⊕ V → κ × Finset n} {X : Finset (E ⊕ V)}

/-! ### The energies -/

/-- The energy of a wall with `k` neighbours that are not empty. -/
def wallValue (h W : ℝ) : ℕ → ℝ
  | 0 => h / 2
  | 1 => 0
  | _ => W - h / 2

variable (Λ s D₀ h W) in
/-- **The energies of the second scale on a ring.** -/
def wallEnergy : V ⊕ V → (E ⊕ V → κ × Finset n) → ℝ
  | .inl v, x => if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
      then D₀ else 0
  | .inr z, x => if s z = true then wallValue h W (fullNeighbours Λ s (isOff false x) z) else 0

omit [Fintype V] [LinearOrder n] in
/-- The energies are functions of the numbers of the fermions on their supports. -/
theorem wallEnergy_congr (i : V ⊕ V)
    (hxy : ∀ v, .inr v ∈ scaleSupport Λ s i → (x (.inr v)).2.card = (y (.inr v)).2.card) :
    wallEnergy Λ s D₀ h W i x = wallEnergy Λ s D₀ h W i y := by
  rcases i with v | z
  · simp only [wallEnergy, hxy v (Finset.mem_singleton_self _)]
  · have h1 : fullNeighbours Λ s (isOff false x) z = fullNeighbours Λ s (isOff false y) z := by
      refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ and_congr_right fun he ↦ ?_)
      rw [isOff, isOff, hxy (freeEnd Λ s e) (inr_mem_scaleStar.2 (.inr ⟨e, he, rfl⟩))]
    simp only [wallEnergy, h1]

theorem wallValue_eq_zero_or_le (hh : J₂ ≤ h / 2) (hW : J₂ ≤ W - h / 2) (k : ℕ) :
    wallValue h W k = 0 ∨ J₂ ≤ wallValue h W k := by
  rcases k with _ | _ | k
  exacts [.inr hh, .inl rfl, .inr hW]

omit [Fintype V] [LinearOrder n] in
theorem wallEnergy_eq_zero_or_le (hD₀ : J₂ ≤ D₀) (hh : J₂ ≤ h / 2) (hW : J₂ ≤ W - h / 2)
    (i : V ⊕ V) (x : E ⊕ V → κ × Finset n) :
    wallEnergy Λ s D₀ h W i x = 0 ∨ J₂ ≤ wallEnergy Λ s D₀ h W i x := by
  rcases i with v | z
  · simp only [wallEnergy]
    split_ifs
    exacts [.inr hD₀, .inl rfl]
  · simp only [wallEnergy]
    split_ifs
    exacts [wallValue_eq_zero_or_le hh hW _, .inl rfl]

/-- Two values of the energy of a wall. -/
theorem wallValue_ne {a a' : Bool} (hh : 0 < h / 2) (hW : 0 < W - h / 2) :
    wallValue h W ((if (!a) = true then 1 else 0) + if a' = true then 1 else 0) ≠
      wallValue h W ((if a = true then 1 else 0) + if a' = true then 1 else 0) := by
  cases a <;> cases a' <;> simp [wallValue, hh.ne', hW.ne', hh.ne, hW.ne]

theorem eq_not_of_wallValue {a a' : Bool} (hh : 0 < h / 2) (hW : 0 < W - h / 2)
    (h0 : wallValue h W ((if a = true then 1 else 0) + if a' = true then 1 else 0) = 0) :
    a' = !a := by
  revert h0
  cases a <;> cases a' <;> simp [wallValue, hh.ne', hW.ne']

/-! ### The ring -/

variable (Λ s) in
/-- **A ring**: the vertices of the free sublattice are permuted transitively by `σ`; between `v`
and `σ v ≠ v` there is one vertex of the other sublattice, with the links `e₁ v` to `v` and `e₂ v`
to `σ v` and no others. The number of the free vertices may be odd. -/
structure IsWallRing (σ : Equiv.Perm V) (e₁ e₂ : V → E) : Prop where
  freeEnd_one : ∀ v, s v = false → freeEnd Λ s (e₁ v) = v
  freeEnd_two : ∀ v, s v = false → freeEnd Λ s (e₂ v) = σ v
  fullEnd_two : ∀ v, s v = false → fullEnd Λ s (e₂ v) = fullEnd Λ s (e₁ v)
  eq_or_eq : ∀ v, s v = false → ∀ e, fullEnd Λ s e = fullEnd Λ s (e₁ v) → e = e₁ v ∨ e = e₂ v
  exists_eq : ∀ z, s z = true → ∃ v, s v = false ∧ fullEnd Λ s (e₁ v) = z
  injective : ∀ v v', s v = false → s v' = false → fullEnd Λ s (e₁ v) = fullEnd Λ s (e₁ v') → v = v'
  sublattice : ∀ v, s (σ v) = s v
  transitive : ∀ v v', s v = false → s v' = false → ∃ k : ℕ, σ^[k] v = v'
  apply_ne : ∀ v, s v = false → σ v ≠ v

variable (Λ s) in
/-- **A ring with an alternating filling** `ν₀`, so that the number of the free vertices is even. -/
structure IsRing (σ : Equiv.Perm V) (e₁ e₂ : V → E) (ν₀ : V → Bool) : Prop
    extends IsWallRing Λ s σ e₁ e₂ where
  alternating : ∀ v, s v = false → ν₀ (σ v) = !ν₀ v

section Ring

variable {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool} (hR : IsWallRing Λ s σ e₁ e₂)
  (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))

include hR

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem IsWallRing.ne {v : V} (hv : s v = false) : e₁ v ≠ e₂ v := fun h ↦ by
  have h1 := hR.freeEnd_two v hv
  rw [← h, hR.freeEnd_one v hv] at h1
  exact hR.apply_ne v hv h1.symm

omit hR in
omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- The two alternating fillings have the same number of full vertices. -/
theorem IsRing.fullNumber_xor (hR : IsRing Λ s σ e₁ e₂ ν₀) (a : Bool) :
    fullNumber s (fun v ↦ ν₀ v ^^ a) = fullNumber s ν₀ := by
  cases a
  · simp only [Bool.xor_false]
  · refine Finset.card_equiv σ fun v ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR.sublattice]
    cases hv : s v
    · rw [hR.alternating v hv]
      simp
    · simp

omit [Fintype V] in
/-- The number of the neighbours that are not empty. -/
theorem IsWallRing.fullNeighbours_eq (ν : V → Bool) {v : V} (hv : s v = false) :
    fullNeighbours Λ s ν (fullEnd Λ s (e₁ v)) =
      (if ν v = true then 1 else 0) + if ν (σ v) = true then 1 else 0 := by
  have h1 : (Finset.univ.filter fun e ↦ fullEnd Λ s e = fullEnd Λ s (e₁ v) ∧
      ν (freeEnd Λ s e) = true) = ({e₁ v, e₂ v} : Finset E).filter fun e ↦
        ν (freeEnd Λ s e) = true := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine and_congr_left fun _ ↦ ⟨hR.eq_or_eq v hv e, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, hR.fullEnd_two v hv]
  rw [fullNeighbours, h1, Finset.card_filter, Finset.sum_pair (hR.ne hv), hR.freeEnd_one v hv,
    hR.freeEnd_two v hv]

omit [Fintype V] in
include hs in
/-- The free ends of the star between `v` and `σ v`. -/
theorem IsWallRing.mem_star {v : V} (hv : s v = false) {c : E ⊕ V}
    (hc : c ∈ fullStar Λ s (fullEnd Λ s (e₁ v))) :
    (∃ e, c = .inl e) ∨ c = .inr (fullEnd Λ s (e₁ v)) ∨ c = .inr v ∨ c = .inr (σ v) := by
  rcases c with e | w
  · exact .inl ⟨e, rfl⟩
  · rcases inr_mem_fullStar.1 hc with rfl | ⟨e, h1, rfl⟩
    · exact .inr (.inl rfl)
    · rcases hR.eq_or_eq v hv e h1 with rfl | rfl
      · rw [hR.freeEnd_one v hv]; exact .inr (.inr (.inl rfl))
      · rw [hR.freeEnd_two v hv]; exact .inr (.inr (.inr rfl))

omit [Fintype V] in
theorem IsWallRing.inr_mem_star {v : V} (hv : s v = false) :
    (.inr v : E ⊕ V) ∈ fullStar Λ s (fullEnd Λ s (e₁ v)) ∧
      (.inr (σ v) : E ⊕ V) ∈ fullStar Λ s (fullEnd Λ s (e₁ v)) :=
  ⟨inr_mem_fullStar.2 (.inr ⟨_, rfl, hR.freeEnd_one v hv⟩),
    inr_mem_fullStar.2 (.inr ⟨_, hR.fullEnd_two v hv, hR.freeEnd_two v hv⟩)⟩

omit hR in
omit [Fintype V] in
include hs in
/-- The star of a vertex of `A` is the vertex. -/
theorem mem_fullStar_of_free {z : V} (hz : s z = false) {c : E ⊕ V} (hc : c ∈ fullStar Λ s z) :
    c = .inr z := by
  rcases c with e | w
  · have h1 := s_fullEnd hs e
    rw [inl_mem_fullStar.1 hc, hz] at h1
    exact absurd h1 (by simp)
  · rcases inr_mem_fullStar.1 hc with rfl | ⟨e, h1, -⟩
    · rfl
    · have h2 := s_fullEnd hs e
      rw [h1, hz] at h2
      exact absurd h2 (by simp)

omit [Fintype V] in
include hs in
/-- Every star contains a vertex of `A`. -/
theorem IsWallRing.exists_free_mem (z : V) :
    ∃ v, s v = false ∧ (.inr v : E ⊕ V) ∈ fullStar Λ s z := by
  cases hz : s z
  · exact ⟨z, hz, inr_mem_fullStar.2 (.inl rfl)⟩
  · obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
    exact ⟨v, hv, (hR.inr_mem_star hv).1⟩

omit hR in
omit [Fintype V] in
include hs in
/-- Two stars that meet have a common vertex of `A`. -/
theorem exists_free_mem_inter {z z' : V} (hz : z ≠ z')
    (h : (fullStar Λ s z ∩ fullStar Λ s z').Nonempty) :
    ∃ v, s v = false ∧ (.inr v : E ⊕ V) ∈ fullStar Λ s z ∩ fullStar Λ s z' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hc
  rcases c with e | w
  · exact absurd ((inl_mem_fullStar.1 h1).symm.trans (inl_mem_fullStar.1 h2)) hz
  · refine ⟨w, ?_, hc⟩
    rcases inr_mem_fullStar.1 h1 with rfl | ⟨e, -, rfl⟩
    · rcases inr_mem_fullStar.1 h2 with rfl | ⟨e, -, rfl⟩
      · exact absurd rfl hz
      · exact s_freeEnd hs e
    · exact s_freeEnd hs e

/-! ### The patterns -/

variable (n E o s ν₀) in
omit hR in
/-- **The two alternating states**: no flux, `B` full, and every second vertex of `A` full. -/
abbrev alternatingState (a : Bool) : E ⊕ V → κ × Finset n :=
  fillingState n E o s fun v ↦ ν₀ v ^^ a

variable [Nonempty n] {a₀ C : ℝ} {ev : κ → ℝ} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {J : ℝ} [TopologicalSpace G] (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

omit hR [Nonempty n] [TopologicalSpace G] in
include hm in
/-- A configuration without energy of both scales inside a set is there the state of its filling. -/
theorem IsFreeModel.eq_fillingState_of_wall [TopologicalSpace G] (hD₀ : D₀ ≠ 0)
    (hx : ∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0) :
    ∀ c ∈ X, x c = fillingState n E o s (isOff false x) c := by
  have h0 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport X x = 0 :=
    energyLabel_eq_zero_iff.2 fun i hi ↦ hx (.inl i) hi
  have hidle : ∀ c ∈ X, idleValue o ∅ c x = 1 := fun c hc ↦ by
    have h1 := hx (.inl (.inr (.inr c))) (Finset.singleton_subset_iff.2 hc)
    by_contra h2
    change (if idleValue o ∅ c x = 1 then 0 else Ji) = 0 at h1
    rw [ite_eq_right h2] at h1
    linarith [hm.pos, hm.le_idle]
  rintro (e | v) hc
  · exact Prod.ext (hm.link_eq h0 hc) (idleValue_inl_eq_one.1 (hidle _ hc))
  · refine Prod.ext (idleValue_inr_eq_one.1 (hidle _ hc)) ?_
    change (x (.inr v)).2 = fill n (s v || isOff false x v)
    by_cases hv : s v = true
    · rw [hv, Bool.true_or]
      exact Finset.eq_univ_of_card _ (hm.card_eq h0 hc hv)
    · rw [Bool.not_eq_true] at hv
      have h1 := hx (.inr (.inl v)) (Finset.singleton_subset_iff.2 hc)
      change (if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
        then D₀ else 0) = 0 at h1
      rw [hv, Bool.false_or]
      by_cases h2 : (x (.inr v)).2.card = 0
      · have h3 : isOff false x v = false := decide_eq_false (not_not.2 h2)
        rw [h3]
        exact Finset.card_eq_zero.1 h2
      · have h3 : isOff false x v = true := decide_eq_true h2
        rw [h3]
        refine Finset.eq_univ_of_card _ ?_
        by_contra h4
        rw [ite_eq_left ⟨hv, h2, h4⟩] at h1
        exact hD₀ h1

omit [Nonempty n] [LinearOrder n] [Fintype V] in
/-- The energy of a wall vanishes if exactly one of the two neighbours is empty. -/
theorem IsWallRing.wallEnergy_eq (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) {v : V} (hv : s v = false)
    (x : E ⊕ V → κ × Finset n) :
    wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x =
      wallValue h W ((if isOff false x v = true then 1 else 0) +
        if isOff false x (σ v) = true then 1 else 0) := by
  simp only [wallEnergy]
  rw [ite_eq_left (s_fullEnd hs _), hR.fullNeighbours_eq _ hv]

omit [Nonempty n] in
include hm in
/-- **On a star without energy a configuration is one of the two alternating states.** -/
theorem IsWallRing.exists_eq_on_star
    (hν : ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σ v) : E ⊕ V) ∈ X → ν₀ (σ v) = !ν₀ v)
    (hD₀ : D₀ ≠ 0) (hh : 0 < h / 2) (hW : 0 < W - h / 2)
    (hx : ∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0) {z : V}
    (hz : fullStar Λ s z ⊆ X) :
    ∃ a, ∀ c ∈ fullStar Λ s z, x c = alternatingState n E o s ν₀ a c := by
  have hs := hm.bipartite
  have h1 := hm.eq_fillingState_of_wall hD₀ hx
  cases hsz : s z
  · refine ⟨isOff false x z ^^ ν₀ z, fun c hc ↦ ?_⟩
    rw [h1 c (hz hc), mem_fullStar_of_free hs hsz hc]
    change (o, fill n (s z || isOff false x z)) =
      (o, fill n (s z || (ν₀ z ^^ (isOff false x z ^^ ν₀ z))))
    cases ν₀ z <;> cases isOff false x z <;> rfl
  · obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hsz
    have h2 := hx (.inr (.inr (fullEnd Λ s (e₁ v)))) fun c hc ↦ hz (Finset.mem_union_left _ hc)
    change wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x = 0 at h2
    rw [hR.wallEnergy_eq hs hv] at h2
    have h3 := eq_not_of_wallValue hh hW h2
    refine ⟨isOff false x v ^^ ν₀ v, fun c hc ↦ ?_⟩
    rw [h1 c (hz hc)]
    rcases hR.mem_star hs hv hc with ⟨e, rfl⟩ | rfl | rfl | rfl
    · rfl
    · change (o, fill n (s _ || _)) = (o, fill n (s _ || _))
      rw [hsz, Bool.true_or, Bool.true_or]
    · change (o, fill n (s v || isOff false x v)) =
        (o, fill n (s v || (ν₀ v ^^ (isOff false x v ^^ ν₀ v))))
      cases ν₀ v <;> cases isOff false x v <;> rfl
    · change (o, fill n (s (σ v) || isOff false x (σ v))) =
        (o, fill n (s (σ v) || (ν₀ (σ v) ^^ (isOff false x v ^^ ν₀ v))))
      rw [h3, hν v hv (hz (hR.inr_mem_star hv).1) (hz (hR.inr_mem_star hv).2)]
      cases ν₀ v <;> cases isOff false x v <;> rfl

omit hR in
/-- The two alternating states differ at every vertex of `A`. -/
theorem alternatingState_ne {v : V} (hv : s v = false) (a : Bool) :
    alternatingState (κ := κ) n E o s ν₀ a (.inr v) ≠
      alternatingState n E o s ν₀ (!a) (.inr v) := fun h ↦ by
  have h1 : fill n (s v || (ν₀ v ^^ a)) = fill n (s v || (ν₀ v ^^ !a)) := congrArg Prod.snd h
  rw [hv, Bool.false_or, Bool.false_or] at h1
  have h2 : (Finset.univ : Finset n) ≠ ∅ := Finset.univ_nonempty.ne_empty
  revert h1
  cases ν₀ v <;> cases a <;> simp [fill, h2, h2.symm]

include hm in
/-- **A configuration without energy in a connected union of stars is one of the two alternating
states there.** -/
theorem IsWallRing.eq_or_eq_alternatingState
    (hν : ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σ v) : E ⊕ V) ∈ X → ν₀ (σ v) = !ν₀ v)
    (hD₀ : D₀ ≠ 0) (hh : 0 < h / 2) (hW : 0 < W - h / 2)
    (hX : X ∈ connectedUnions (fullStar Λ s))
    (hx : ∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0) :
    (∀ c ∈ X, x c = alternatingState n E o s ν₀ false c) ∨
      ∀ c ∈ X, x c = alternatingState n E o s ν₀ true c := by
  refine eq_or_eq_of_connectedUnions hX (fun z z' hz hzz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨v, hv, hvm⟩ := exists_free_mem_inter hm.bipartite hz hzz
    exact ⟨_, hvm, alternatingState_ne hv false⟩
  · obtain ⟨a, ha⟩ := hR.exists_eq_on_star hm hν hD₀ hh hW hx hz
    cases a
    exacts [.inl ha, .inr ha]

omit hR in
/-- The vertices of `A` that are not empty in the alternating states. -/
theorem isOff_alternatingState {v : V} (hv : s v = false) (a : Bool) :
    isOff (n := n) false (alternatingState (κ := κ) n E o s ν₀ a) v = (ν₀ v ^^ a) := by
  change decide ((fill n (s v || (ν₀ v ^^ a))).card ≠ 0) = _
  rw [hv, Bool.false_or]
  cases (ν₀ v ^^ a) <;> simp [fill]

include hm in
/-- The alternating states have no energy on `X`, if the filling alternates on `X`. -/
theorem IsWallRing.energy_alternatingState
    (hν : ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σ v) : E ⊕ V) ∈ X → ν₀ (σ v) = !ν₀ v)
    (a : Bool) (i : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ (V ⊕ V))
    (hi : Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X) :
    Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i
      (alternatingState n E o s ν₀ a) = 0 := by
  rcases i with i | v | z
  · exact (isFreeVacuum_fillingState _).freeEnergy_eq_zero hm.vacuum i
  · change (if s v = false ∧ (fill n (s v || (ν₀ v ^^ a))).card ≠ 0 ∧
      (fill n (s v || (ν₀ v ^^ a))).card ≠ Fintype.card n then D₀ else 0) = 0
    rw [ite_eq_right]
    rintro ⟨-, h1, h2⟩
    revert h1 h2
    cases (s v || (ν₀ v ^^ a)) <;> simp [fill]
  · change wallEnergy Λ s D₀ h W (.inr z) (alternatingState n E o s ν₀ a) = 0
    cases hz : s z
    · simp only [wallEnergy, hz]
      rfl
    · obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
      rw [hR.wallEnergy_eq hm.bipartite hv, isOff_alternatingState hv,
        isOff_alternatingState (by rw [hR.sublattice, hv]), hν v hv
          (hi (inr_mem_scaleStar.2 (.inr ⟨_, rfl, hR.freeEnd_one v hv⟩)))
          (hi (inr_mem_scaleStar.2 (.inr ⟨_, hR.fullEnd_two v hv, hR.freeEnd_two v hv⟩)))]
      cases ν₀ v <;> cases a <;> rfl

include hm in
/-- **There is no matrix element between the alternating states** on a set with fewer sites than `A`
has vertices: another configuration without energy inside `X`, with the same values outside `X`,
differs in the energy of a wall that is not inside `X`. -/
theorem IsWallRing.exists_separates
    (hν : ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σ v) : E ⊕ V) ∈ X → ν₀ (σ v) = !ν₀ v)
    (hD₀ : D₀ ≠ 0) (hh : 0 < h / 2) (hW : 0 < W - h / 2)
    (hX : X ∈ connectedUnions (fullStar Λ s))
    (hXc : X.card < Fintype.card {v // s v = false})
    (hx : ∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0)
    (hy : ∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i y = 0)
    (hyx : y ≠ x) (hout : ∀ c ∉ X, y c = x c) :
    ∃ i, ¬Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X ∧
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i y ≠
        Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := by
  have hs := hm.bipartite
  -- the two configurations are opposite on `X`
  obtain ⟨a, hxa, hya⟩ : ∃ a, (∀ c ∈ X, x c = alternatingState n E o s ν₀ a c) ∧
      ∀ c ∈ X, y c = alternatingState n E o s ν₀ (!a) c := by
    have hsame : ∀ a, (∀ c ∈ X, x c = alternatingState n E o s ν₀ a c) →
        (∀ c ∈ X, y c = alternatingState n E o s ν₀ a c) → False := fun a h1 h2 ↦
      hyx (funext fun c ↦ by
        by_cases hc : c ∈ X
        exacts [(h2 c hc).trans (h1 c hc).symm, hout c hc])
    rcases hR.eq_or_eq_alternatingState hm hν hD₀ hh hW hX hx with h1 | h1 <;>
      rcases hR.eq_or_eq_alternatingState hm hν hD₀ hh hW hX hy with h2 | h2
    exacts [(hsame _ h1 h2).elim, ⟨false, h1, h2⟩, ⟨true, h1, h2⟩, (hsame _ h1 h2).elim]
  -- a vertex of `A` in `X`
  obtain ⟨v₀, hv₀, hv₀X⟩ : ∃ v, s v = false ∧ (.inr v : E ⊕ V) ∈ X := by
    obtain ⟨Q, -, rfl⟩ := hX
    have h1 : Q.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hyx (funext fun c ↦ hout c (by simp))
    obtain ⟨z, hz⟩ := h1
    obtain ⟨v, hv, hvz⟩ := hR.exists_free_mem hs z
    exact ⟨v, hv, Finset.mem_biUnion.2 ⟨z, hz, hvz⟩⟩
  -- the last vertex of `A` in `X`
  obtain ⟨v, hv, hvX, hvX'⟩ :
      ∃ v, s v = false ∧ (.inr v : E ⊕ V) ∈ X ∧ (.inr (σ v) : E ⊕ V) ∉ X := by
    by_contra h1
    push Not at h1
    have h2 : ∀ k : ℕ, s (σ^[k] v₀) = false ∧ (.inr (σ^[k] v₀) : E ⊕ V) ∈ X := fun k ↦ by
      induction k with
      | zero => exact ⟨hv₀, hv₀X⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', hR.sublattice]
        exact ⟨ih.1, h1 _ ih.1 ih.2⟩
    refine absurd hXc (not_lt.2 ?_)
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun v ↦ .inr v.val) (fun v _ ↦ ?_) fun v _ w _ hvw ↦
      Subtype.ext (Sum.inr.inj hvw)
    obtain ⟨k, hk⟩ := hR.transitive v₀ v.val hv₀ v.property
    have h3 := (h2 k).2
    rwa [hk] at h3
  refine ⟨.inr (.inr (fullEnd Λ s (e₁ v))), fun h1 ↦ hvX' (h1 ?_), ?_⟩
  · exact inr_mem_scaleStar.2 (.inr ⟨_, hR.fullEnd_two v hv, hR.freeEnd_two v hv⟩)
  · change wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) y ≠
      wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x
    have hox : isOff false x v = (ν₀ v ^^ a) := by
      rw [← isOff_alternatingState (n := n) (κ := κ) (E := E) (o := o) hv a]
      exact isOff_congr (by rw [hxa _ hvX])
    have hoy : isOff false y v = !isOff false x v := by
      rw [hox, show (!(ν₀ v ^^ a)) = (ν₀ v ^^ !a) by cases ν₀ v <;> cases a <;> rfl,
        ← isOff_alternatingState (n := n) (κ := κ) (E := E) (o := o) hv (!a)]
      exact isOff_congr (by rw [hya _ hvX])
    have ho : isOff false y (σ v) = isOff false x (σ v) := isOff_congr (by rw [hout _ hvX'])
    rw [hR.wallEnergy_eq hs hv, hR.wallEnergy_eq hs hv, hoy, ho]
    exact wallValue_ne hh hW

end Ring

end MatterSites

end YangMills

end LGT

end
