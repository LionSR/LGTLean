/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryClusters
import LGTLean.Net.SpaceTimeTorus

/-!
# Connections go through cells that are not calm

The cuts `K` and the marks `M` of `LGTLean/Examples/HistoryClusters.lean` define a set of open bonds
of the torus in space and time of `LGTLean/Net/SpaceTimeTorus.lean`, whose vertices are the
plaquettes at the steps in time (`LGT.HistoryCells.openBonds`): a cut of a link opens the bond
between its two plaquettes, and a mark on a plaquette closes its bond between two steps.

`LGT.HistoryCells.exists_chain`: **if a vertex `u` is joined to a vertex `v`, its cell is that of
`v`, or next to it in time, or it belongs to a chain of neighbouring cells that are not calm, or is
next in time to a cell of it**. The chain begins at the cell of `v` or next to it in time.

*Proof.* A calm cell has no cut, so a path can only enter and leave it in time. It has a mark, so a
path that enters it on one side does not reach the other one.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function Relation LGT.Clusters

noncomputable section

namespace LGT.HistoryCells

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The link between a plaquette and the next one in a direction. -/
def dualLink (y : Fin 2 → ZMod (2 * ℓ)) (i : Fin 2) : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool :=
  if i = 0 then ((y 0 + 1, y 1), true) else ((y 0, y 1 + 1), false)

/-- The bond is open: it crosses a cut, or it passes a time without a mark. -/
def IsOpenBond (K : Finset (Site ℓ r)) (M : Finset (PlaqTime ℓ r)) :
    SpaceTime.Bond 2 (2 * ℓ) (2 * ℓ * r) → Prop
  | (v, none) => ((v.1 0, v.1 1), v.2 + 1) ∉ M
  | (v, some i) => (dualLink v.1 i, v.2) ∈ K

open scoped Classical in
/-- **The open bonds**: the cuts, and the times without a mark. -/
def openBonds (K : Finset (Site ℓ r)) (M : Finset (PlaqTime ℓ r)) :
    Finset (SpaceTime.Bond 2 (2 * ℓ) (2 * ℓ * r)) := univ.filter (IsOpenBond K M)

theorem mem_openBonds {K : Finset (Site ℓ r)} {M : Finset (PlaqTime ℓ r)}
    {e : SpaceTime.Bond 2 (2 * ℓ) (2 * ℓ * r)} : e ∈ openBonds K M ↔ IsOpenBond K M e := by
  simp [openBonds]

/-- The cell of a plaquette in a slab. -/
def cellAt (y : Fin 2 → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) : Fin 3 → ZMod (2 * ℓ) := ![y 0, y 1, n]

/-- Two cells are neighbours. -/
def Next (b c : Fin 3 → ZMod (2 * ℓ)) : Prop := ∃ k, c = b + Pi.single k 1 ∨ b = c + Pi.single k 1

/-- The cell of the next slab, or that of the one before. -/
def NextTime (b c : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  c = b + Pi.single 2 1 ∨ b = c + Pi.single 2 1

section Chain

variable (Calm : (Fin 3 → ZMod (2 * ℓ)) → Prop)

/-- The cells that are joined to `a` by a chain of neighbours that are not calm. The chain begins at
`a` or next to it in time. -/
def InChain (a d : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  ∃ d₀, (d₀ = a ∨ NextTime a d₀) ∧ ¬ Calm d₀ ∧
    ReflTransGen (fun x y ↦ ¬ Calm x ∧ ¬ Calm y ∧ Next x y) d₀ d

variable {Calm}

theorem InChain.not_calm {a d : Fin 3 → ZMod (2 * ℓ)} (h : InChain Calm a d) : ¬ Calm d := by
  obtain ⟨d₀, -, h1, h2⟩ := h
  induction h2 with
  | refl => exact h1
  | tail _ h3 _ => exact h3.2.1

theorem InChain.next {a d c : Fin 3 → ZMod (2 * ℓ)} (h : InChain Calm a d) (hc : ¬ Calm c)
    (hdc : Next d c) : InChain Calm a c := by
  have h0 := h.not_calm
  obtain ⟨d₀, h1, h2, h3⟩ := h
  exact ⟨d₀, h1, h2, h3.tail ⟨h0, hc, hdc⟩⟩

theorem InChain.start {a d : Fin 3 → ZMod (2 * ℓ)} (h : d = a ∨ NextTime a d) (hd : ¬ Calm d) :
    InChain Calm a d := ⟨d, h, hd, .refl⟩

end Chain

theorem cellAt_add_time (y : Fin 2 → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) :
    cellAt y (n + 1) = cellAt y n + Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp [cellAt]

theorem cellAt_add_space (y : Fin 2 → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) (i : Fin 2) :
    Next (cellAt y n) (cellAt (y + Pi.single i 1) n) := by
  fin_cases i
  · refine ⟨0, .inl (funext fun k ↦ ?_)⟩
    fin_cases k <;> simp [cellAt]
  · refine ⟨1, .inl (funext fun k ↦ ?_)⟩
    fin_cases k <;> simp [cellAt]

/-- The link between two plaquettes belongs to both. -/
theorem dualLink_mem (y : Fin 2 → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) (i : Fin 2) :
    dualLink y i ∈ plaquetteLinks (cellAt y n 0, cellAt y n 1) ∧
      dualLink y i ∈ plaquetteLinks (cellAt (y + Pi.single i 1) n 0, cellAt (y + Pi.single i 1) n 1)
          := by
  fin_cases i <;> simp [dualLink, cellAt, mem_sideSet]

/-- What a path from the cell `a` knows about its end `u`. -/
def Invariant (g : Site ℓ r → G) (K : Finset (Site ℓ r)) (M : Finset (PlaqTime ℓ r))
    (a : Fin 3 → ZMod (2 * ℓ)) (u : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) : Prop :=
  ∀ (n : ZMod (2 * ℓ)) (j : ℕ), j < r → u.2 = slabStart ℓ r n + (j : ℕ) →
    (¬ IsCalm g K M (cellAt u.1 n) → InChain (IsCalm g K M) a (cellAt u.1 n)) ∧
    ∀ j₀, 0 < j₀ → j₀ < r → ((u.1 0, u.1 1), slabStart ℓ r n + (j₀ : ℕ)) ∈ M →
      IsCalm g K M (cellAt u.1 n) →
        (j < j₀ → cellAt u.1 n = a ∨ cellAt u.1 (n - 1) = a ∨
          InChain (IsCalm g K M) a (cellAt u.1 (n - 1))) ∧
        (j₀ ≤ j → cellAt u.1 n = a ∨ cellAt u.1 (n + 1) = a ∨
          InChain (IsCalm g K M) a (cellAt u.1 (n + 1)))

variable {g : Site ℓ r → G} {K : Finset (Site ℓ r)} {M : Finset (PlaqTime ℓ r)}
  {a : Fin 3 → ZMod (2 * ℓ)}

/-- A step in space. -/
theorem invariant_space {y y' : Fin 2 → ZMod (2 * ℓ)} {s : ZMod (2 * ℓ * r)}
    {e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool} (he : (e, s) ∈ K)
    (hy : ∀ n, e ∈ plaquetteLinks (cellAt y n 0, cellAt y n 1))
    (hy' : ∀ n, e ∈ plaquetteLinks (cellAt y' n 0, cellAt y' n 1))
    (hnext : ∀ n, Next (cellAt y n) (cellAt y' n)) (h : Invariant g K M a (y, s)) :
    Invariant g K M a (y', s) := by
  intro n j hj hs
  dsimp only at hs ⊢
  have hcut : ∀ z : Fin 2 → ZMod (2 * ℓ), (∀ n, e ∈ plaquetteLinks (cellAt z n 0, cellAt z n 1)) →
      ¬ IsCalm g K M (cellAt z n) := fun z hz hc ↦ by
    refine hc.2.1 ⟨e, hz n, j, hj, ?_⟩
    have h1 : cellAt z n 2 = n := rfl
    rw [h1, ← hs]
    exact he
  exact ⟨fun h1 ↦ ((h n j hj hs).1 (hcut y hy)).next h1 (hnext n),
    fun _ _ _ _ h1 ↦ absurd h1 (hcut y' hy')⟩

/-- The next step, or the first one of the next slab. -/
theorem slab_succ {n n' : ZMod (2 * ℓ)} {j j' : ℕ} (hj : j < r) (hj' : j' < r)
    (h : slabStart ℓ r n' + (j' : ZMod (2 * ℓ * r)) = slabStart ℓ r n + (j : ℕ) + 1) :
    (n' = n ∧ j' = j + 1) ∨ (n' = n + 1 ∧ j' = 0 ∧ j + 1 = r) := by
  by_cases h1 : j + 1 < r
  · left
    refine slab_inj hj' h1 (h.trans ?_)
    push_cast
    ring
  · right
    have h2 : j + 1 = r := by omega
    have h3 := slab_inj hj' (NeZero.pos r) (n' := n + 1) (j' := 0) (h.trans (by
      rw [map_add, slabStart_one, ← h2]
      push_cast
      ring))
    exact ⟨h3.1, h3.2, h2⟩

/-- A step forwards in time. -/
theorem invariant_later {y : Fin 2 → ZMod (2 * ℓ)} {s : ZMod (2 * ℓ * r)}
    (hM : ((y 0, y 1), s + 1) ∉ M) (h : Invariant g K M a (y, s)) :
    Invariant g K M a (y, s + 1) := by
  intro n' j' hj' hs'
  dsimp only at hs' ⊢
  obtain ⟨n, j, hj, hs⟩ := exists_slab s
  obtain ⟨h1, h2⟩ := h n j hj hs
  dsimp only at h1 h2
  rcases slab_succ hj hj' (by rw [← hs', hs]) with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hjr⟩
  · refine ⟨h1, fun j₀ h3 h4 h5 h6 ↦ ⟨fun h7 ↦ (h2 j₀ h3 h4 h5 h6).1 (by omega),
      fun h7 ↦ (h2 j₀ h3 h4 h5 h6).2 ?_⟩⟩
    by_contra h8
    have h9 : j₀ = j + 1 := by omega
    rw [h9, ← hs'] at h5
    exact hM h5
  · have hnt : cellAt y (n + 1) = cellAt y n + Pi.single 2 1 := cellAt_add_time y n
    rw [add_sub_cancel_right]
    -- the cell before
    have h3 : cellAt y n = a ∨ cellAt y (n + 1) = a ∨ InChain (IsCalm g K M) a (cellAt y n) ∨
        InChain (IsCalm g K M) a (cellAt y (n + 1)) := by
      by_cases hc : IsCalm g K M (cellAt y n)
      · obtain ⟨j₀, h4, h5, h6⟩ := hc.2.2
        rcases (h2 j₀ h4 h5 h6 hc).2 (by omega) with h7 | h7 | h7
        exacts [.inl h7, .inr (.inl h7), .inr (.inr (.inr h7))]
      · exact .inr (.inr (.inl (h1 hc)))
    refine ⟨fun hc ↦ ?_, fun j₀ h4 _ _ hc ↦ ⟨fun _ ↦ ?_, fun h5 ↦ absurd h5 (by omega)⟩⟩
    · rcases h3 with h3 | h3 | h3 | h3
      · exact .start (.inr (.inl (h3 ▸ hnt))) hc
      · exact .start (.inl h3) hc
      · exact h3.next hc ⟨2, .inl hnt⟩
      · exact h3
    · rcases h3 with h3 | h3 | h3 | h3
      exacts [.inr (.inl h3), .inl h3, .inr (.inr h3), absurd hc h3.not_calm]

/-- A step backwards in time. -/
theorem invariant_earlier {y : Fin 2 → ZMod (2 * ℓ)} {s : ZMod (2 * ℓ * r)}
    (hM : ((y 0, y 1), s + 1) ∉ M) (h : Invariant g K M a (y, s + 1)) :
    Invariant g K M a (y, s) := by
  intro n j hj hs
  dsimp only at hs ⊢
  obtain ⟨n', j', hj', hs'⟩ := exists_slab (s + 1)
  obtain ⟨h1, h2⟩ := h n' j' hj' hs'
  dsimp only at h1 h2
  rcases slab_succ hj hj' (by rw [← hs', hs]) with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hjr⟩
  · refine ⟨h1, fun j₀ h3 h4 h5 h6 ↦ ⟨fun h7 ↦ (h2 j₀ h3 h4 h5 h6).1 ?_,
      fun h7 ↦ (h2 j₀ h3 h4 h5 h6).2 (by omega)⟩⟩
    by_contra h8
    have h9 : j₀ = j + 1 := by omega
    rw [h9, ← hs'] at h5
    exact hM h5
  · have hnt : cellAt y (n + 1) = cellAt y n + Pi.single 2 1 := cellAt_add_time y n
    rw [add_sub_cancel_right] at h2
    have h3 : cellAt y n = a ∨ cellAt y (n + 1) = a ∨ InChain (IsCalm g K M) a (cellAt y n) ∨
        InChain (IsCalm g K M) a (cellAt y (n + 1)) := by
      by_cases hc : IsCalm g K M (cellAt y (n + 1))
      · obtain ⟨j₀, h4, h5, h6⟩ := hc.2.2
        rcases (h2 j₀ h4 h5 h6 hc).1 h4 with h7 | h7 | h7
        exacts [.inr (.inl h7), .inl h7, .inr (.inr (.inl h7))]
      · exact .inr (.inr (.inr (h1 hc)))
    refine ⟨fun hc ↦ ?_, fun j₀ _ h4 _ hc ↦ ⟨fun h5 ↦ absurd h5 (by omega), fun _ ↦ ?_⟩⟩
    · rcases h3 with h3 | h3 | h3 | h3
      · exact .start (.inl h3) hc
      · exact .start (.inr (.inr (h3 ▸ hnt))) hc
      · exact h3
      · exact h3.next hc ⟨2, .inr hnt⟩
    · rcases h3 with h3 | h3 | h3 | h3
      exacts [.inl h3, .inr (.inl h3), absurd hc h3.not_calm, .inr (.inr h3)]

/-- Along an open bond, in both directions. -/
theorem invariant_bond {e : SpaceTime.Bond 2 (2 * ℓ) (2 * ℓ * r)} (he : e ∈ openBonds K M) :
    Invariant g K M a e.1 ↔ Invariant g K M a (e.1 + SpaceTime.step e.2) := by
  obtain ⟨⟨y, s⟩, _ | i⟩ := e
  · have h1 : ((y 0, y 1), s + 1) ∉ M := mem_openBonds.1 he
    have h2 : ((y, s) : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) + SpaceTime.step none =
        (y, s + 1) := by simp [SpaceTime.step]
    rw [h2]
    exact ⟨invariant_later h1, invariant_earlier h1⟩
  · have h1 : (dualLink y i, s) ∈ K := mem_openBonds.1 he
    have h2 : ((y, s) : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) + SpaceTime.step (some i) =
        (y + Pi.single i 1, s) := by simp [SpaceTime.step]
    rw [h2]
    have h3 : ∀ {b c : Fin 3 → ZMod (2 * ℓ)}, Next b c → Next c b := fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩
    exact ⟨invariant_space h1 (fun n ↦ (dualLink_mem y n i).1) (fun n ↦ (dualLink_mem y n i).2)
      fun n ↦ cellAt_add_space y n i, invariant_space h1 (fun n ↦ (dualLink_mem y n i).2)
        (fun n ↦ (dualLink_mem y n i).1) fun n ↦ h3 (cellAt_add_space y n i)⟩

/-- **Connections go through chains of cells that are not calm.** `v` is in the slab `n₀`, and `u`
in the slab `n`. -/
theorem exists_chain {v u : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)}
    (h : Reach SpaceTime.ends (openBonds K M) {v} u) {n₀ n : ZMod (2 * ℓ)} {i j : ℕ}
    (hi : i < r) (hj : j < r) (hv : v.2 = slabStart ℓ r n₀ + (i : ℕ))
    (hu : u.2 = slabStart ℓ r n + (j : ℕ)) :
    (cellAt u.1 n = cellAt v.1 n₀ ∨ NextTime (cellAt v.1 n₀) (cellAt u.1 n)) ∨
      ∃ d, InChain (IsCalm g K M) (cellAt v.1 n₀) d ∧
        (cellAt u.1 n = d ∨ NextTime d (cellAt u.1 n)) := by
  have h1 : Invariant g K M (cellAt v.1 n₀) u := by
    clear hu
    induction h with
    | start hw =>
      rw [mem_singleton.1 hw]
      intro m k hk hm
      obtain ⟨rfl, rfl⟩ := slab_inj hk hi (hm.symm.trans hv)
      exact ⟨fun h2 ↦ .start (.inl rfl) h2, fun _ _ _ _ _ ↦ ⟨fun _ ↦ .inl rfl, fun _ ↦ .inl rfl⟩⟩
    | @step w w' e _ he hw hw' ih =>
      have h3 := invariant_bond (g := g) (a := cellAt v.1 n₀) he
      rcases SpaceTime.mem_ends.1 hw with rfl | rfl <;>
        rcases SpaceTime.mem_ends.1 hw' with rfl | rfl
      exacts [ih, h3.1 ih, h3.2 ih, ih]
  obtain ⟨h2, h3⟩ := h1 n j hj hu
  by_cases hc : IsCalm g K M (cellAt u.1 n)
  · obtain ⟨j₀, h4, h5, h6⟩ := hc.2.2
    obtain ⟨h7, h8⟩ := h3 j₀ h4 h5 h6 hc
    have h9 := cellAt_add_time u.1 n
    have h10 := cellAt_add_time u.1 (n - 1)
    rw [sub_add_cancel] at h10
    rcases lt_or_ge j j₀ with h | h
    · rcases h7 h with h | h | h
      exacts [.inl (.inl h), .inl (.inr (.inl (h ▸ h10))), .inr ⟨_, h, .inr (.inl h10)⟩]
    · rcases h8 h with h | h | h
      exacts [.inl (.inl h), .inl (.inr (.inr (h ▸ h9))), .inr ⟨_, h, .inr (.inr h9)⟩]
  · exact .inr ⟨_, h2 hc, .inl rfl⟩

end LGT.HistoryCells

end
