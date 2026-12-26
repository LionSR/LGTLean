/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TileChain.Ring
import LGTLean.Net.StoquasticGroundState

/-!
# The ground states of the tile chain on a ring have no tiles `T`

arXiv:2602.10205v1, `RK_models.tex`, appendix `appendix:tilechain_groundstatefragment` (lines
1258-1285), shows for periodic boundary conditions that at least one ground state of the four-tile
chain has no tiles `T`, for every value of `v = V / t`: from a ground state with tiles `T` in fixed
positions one obtains a state with the same energy if every `T` is replaced by `S`. The argument is
complete. It leaves open whether there are further ground states with tiles `T`.

**There are none if `t > 0`**, for every real `V` (`eq_zero_of_isGroundState_ring`): every
eigenvector for the least eigenvalue vanishes on all tilings with a tile `T`. The reason is that the
new state has the tile `S` in fixed positions, whereas a ground state without tiles `T` has a
nonzero amplitude on all tilings of a fragment, also on those without `S`. For `t = 0` the
Hamiltonian is diagonal, and `S` and `T` have the same energy.

**The Hamiltonian** (`ringHamiltonian`) is written in the basis `A, B, S, T`, as in lines 873-882 of
the source: `-√2 t` for every exchange of `AB` or `BA` with `S`, and `2 V` for every `AB`, `BA`, `S`
and `T`, on all bonds of the ring. For the open chain this form is derived from the Hamiltonian in
the basis `A, B, X, Y` (`kinetic_mixWord`, `potential_mixWord`); the derivation is not repeated for
the ring. The length is `ℓ ≥ 3`, so that two sites are neighbours by one bond at most.
-/

open Finset

namespace LGT.TileChain

open Tile RingState

/-! ### The Hamiltonian -/

/-- The first and the last site of the ring are covered by `A` and `B` or by `B` and `A`. -/
def activeEnds (w : List Tile) : Bool :=
  (w.head? = some A ∧ w.getLast? = some B) ∨ (w.head? = some B ∧ w.getLast? = some A)

/-- The number of bonds that are covered by `AB`, by `BA` or by a long tile. -/
def activeBonds : RingState → ℕ
  | cut w => (∑ n ∈ range (len w - 1), if active n w then 1 else 0) + if activeEnds w then 1 else 0
  | across _ w => (∑ n ∈ range (len w - 1), if active n w then 1 else 0) + 1

instance (ℓ : ℕ) : Finite (RingTiling ℓ) := by
  let f : RingTiling ℓ → Option Bool × (words univ ℓ ∪ words univ (ℓ - 2) : Finset (List Tile)) :=
    fun s ↦ match s with
    | ⟨cut w, h⟩ => (none, ⟨w, mem_union_left _ (mem_words.2 ⟨h, fun _ _ ↦ mem_univ _⟩)⟩)
    | ⟨across b w, h⟩ => (some b, ⟨w, mem_union_right _ (mem_words.2
        ⟨by simp only [RingState.length] at h; omega, fun _ _ ↦ mem_univ _⟩)⟩)
  refine Finite.of_injective f ?_
  rintro ⟨w | ⟨b, w⟩, h⟩ ⟨w' | ⟨b', w'⟩, h'⟩ he <;>
    simp only [f, Prod.mk.injEq, Subtype.ext_iff, reduceCtorEq, true_and, false_and,
      Option.some.injEq, RingState.cut.injEq, RingState.across.injEq] at he ⊢ <;>
    exact he

noncomputable instance (ℓ : ℕ) : Fintype (RingTiling ℓ) := Fintype.ofFinite _

open Classical in
/-- **The Hamiltonian of the ring** in the basis of the tilings by `A`, `B`, `S`, `T`. -/
noncomputable def ringHamiltonian (ℓ : ℕ) (t V : ℝ) : Matrix (RingTiling ℓ) (RingTiling ℓ) ℝ :=
  Matrix.of fun s s' ↦ (if s = s' then 2 * V * activeBonds s.val else 0) -
    if (ringGraph ℓ).Adj s s' then √2 * t else 0

/-! ### The replacement of `T` by `S` on the ring -/

/-- The replacement of `T` by `S` for one tile. -/
def symmetrizeTile : Tile → Tile
  | long _ => long false
  | a => a

theorem symmetrize_eq_map (w : List Tile) : symmetrize w = w.map symmetrizeTile := by
  induction w with
  | nil => rfl
  | cons a w ih => rcases a with _ | _ | _ <;> simp [symmetrize, symmetrizeTile, ih]

theorem active_symmetrize (n : ℕ) (w : List Tile) : active n (symmetrize w) = active n w := by
  induction n, w using active.induct with
  | case1 n => rfl
  | case2 w => rfl
  | case3 w => rfl
  | case4 b w => rfl
  | case5 w h1 h2 h3 h4 =>
    rcases w with _ | ⟨_ | _ | b, _ | ⟨_ | _ | b', w⟩⟩
    all_goals first
      | exact (h1 rfl).elim
      | exact (h2 _ rfl).elim
      | exact (h3 _ rfl).elim
      | exact (h4 _ _ rfl).elim
      | rfl
  | case6 n w ih => simpa [symmetrize, active] using ih
  | case7 n w ih => simpa [symmetrize, active] using ih
  | case8 b w => rfl
  | case9 n b w ih => exact ih

theorem symmetrizeTile_eq_A {a : Tile} : symmetrizeTile a = A ↔ a = A := by
  rcases a with _ | _ | _ <;> simp [symmetrizeTile]

theorem symmetrizeTile_eq_B {a : Tile} : symmetrizeTile a = B ↔ a = B := by
  rcases a with _ | _ | _ <;> simp [symmetrizeTile]

theorem activeEnds_symmetrize (w : List Tile) : activeEnds (symmetrize w) = activeEnds w := by
  simp [activeEnds, symmetrize_eq_map, List.head?_map, List.getLast?_map, symmetrizeTile_eq_A,
    symmetrizeTile_eq_B]

/-- Replace every `T` by `S` on the ring. -/
def ringSymmetrize : RingState → RingState
  | cut w => cut (symmetrize w)
  | across _ w => across false (symmetrize w)

theorem length_ringSymmetrize (s : RingState) : (ringSymmetrize s).length = s.length := by
  cases s <;> simp [ringSymmetrize, RingState.length, len_symmetrize]

theorem activeBonds_ringSymmetrize (s : RingState) :
    activeBonds (ringSymmetrize s) = activeBonds s := by
  cases s <;> simp [ringSymmetrize, activeBonds, len_symmetrize, active_symmetrize,
    activeEnds_symmetrize]

theorem RingMove.ringSymmetrize {s s' : RingState} (h : RingMove s s') :
    RingMove (ringSymmetrize s) (ringSymmetrize s') := by
  cases h with
  | cut h => exact .cut h.symmetrize
  | across b h => exact .across false h.symmetrize
  | ab w =>
    have e : symmetrize (B :: w ++ [A]) = B :: symmetrize w ++ [A] := by
      simp [symmetrize_eq_map, symmetrizeTile]
    rw [TileChain.ringSymmetrize, e]
    exact .ab _
  | ba w =>
    have e : symmetrize (A :: w ++ [B]) = A :: symmetrize w ++ [B] := by
      simp [symmetrize_eq_map, symmetrizeTile]
    rw [TileChain.ringSymmetrize, e]
    exact .ba _

/-- The positions of the tiles `T` on the ring. -/
def ringTPositions : RingState → Bool × List Bool
  | cut w => (false, tPositions w)
  | across false w => (false, false :: tPositions w ++ [false])
  | across true w => (true, tPositions w)

theorem tPositions_append (w w' : List Tile) :
    tPositions (w ++ w') = tPositions w ++ tPositions w' := by
  induction w with
  | nil => rfl
  | cons a w ih => rcases a with _ | _ | _ | _ <;> simp [tPositions, ih]

theorem RingMove.ringTPositions_eq {s s' : RingState} (h : RingMove s s') :
    ringTPositions s = ringTPositions s' := by
  cases h with
  | cut h => simp [ringTPositions, h.tPositions_eq]
  | across b h => cases b <;> simp [ringTPositions, h.tPositions_eq]
  | ab w => simp [ringTPositions, tPositions, tPositions_append]
  | ba w => simp [ringTPositions, tPositions, tPositions_append]

/-- A tiling of the ring is determined by the positions of the tiles `T` and the tiling with `S` in
their place. -/
theorem eq_of_ringSymmetrize_eq {s s' : RingState} (h : ringTPositions s = ringTPositions s')
    (h' : ringSymmetrize s = ringSymmetrize s') : s = s' := by
  rcases s with w | ⟨_ | _, w⟩ <;> rcases s' with w' | ⟨_ | _, w'⟩ <;>
    simp only [ringTPositions, ringSymmetrize, RingState.cut.injEq, RingState.across.injEq,
      reduceCtorEq, Prod.mk.injEq, true_and, false_and, Bool.true_eq_false, Bool.false_eq_true,
      List.cons_append, List.cons.injEq, List.append_cancel_right_eq] at h h' ⊢
  all_goals exact eq_of_symmetrize_eq h h'

/-- The ring has a tile with the label `b`, that is `S` for `false` and `T` for `true`. -/
def Contains (b : Bool) : RingState → Prop
  | cut w => long b ∈ w
  | across c w => c = b ∨ long b ∈ w

theorem RingMove.contains_iff {s s' : RingState} (h : RingMove s s') :
    Contains true s ↔ Contains true s' := by
  cases h with
  | cut h => exact h.mem_iff
  | across b h => simp [Contains, h.mem_iff]
  | ab w => simp [Contains]
  | ba w => simp [Contains]

theorem mem_symmetrize {w : List Tile} (h : long true ∈ w) : long false ∈ symmetrize w := by
  rw [symmetrize_eq_map]
  exact List.mem_map.2 ⟨_, h, rfl⟩

theorem contains_ringSymmetrize {s : RingState} (h : Contains true s) :
    Contains false (ringSymmetrize s) := by
  rcases s with w | ⟨b, w⟩
  · exact mem_symmetrize h
  · exact .inl rfl

/-! ### Fragments of the ring -/

theorem RingConnected.length_eq {s s' : RingState} (h : RingConnected s s') :
    s.length = s'.length := by
  induction h with
  | rel _ _ h => exact h.length_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- A function that does not change under moves is constant on the fragments. -/
theorem eq_of_ring_reachable {α : Type*} {F : RingState → α}
    (hF : ∀ {s s'}, RingMove s s' → F s = F s') {ℓ : ℕ} {s s' : RingTiling ℓ}
    (h : (ringGraph ℓ).Reachable s s') : F s.val = F s'.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (h.elim (fun h ↦ hF h) fun h ↦ (hF h).symm).trans ih

/-- The fragment of a tiling without tiles `T` has a tiling without long tiles. -/
theorem exists_reachable_not_contains {ℓ : ℕ} (s : RingTiling ℓ) :
    ∃ k : RingTiling ℓ, (ringGraph ℓ).Reachable
      ⟨ringSymmetrize s.val, (length_ringSymmetrize _).trans s.property⟩ k ∧
        ¬ Contains false k.val := by
  rcases exists_cut (ringSymmetrize s.val) with ⟨w, h⟩ | ⟨w, h⟩
  · rcases s with ⟨w' | ⟨b, w'⟩, hs⟩ <;> simp [ringSymmetrize] at h
  · have h1 : RingConnected (ringSymmetrize s.val) (cut (normal w)) :=
      .trans _ _ _ h (connected_normal w).cut
    refine ⟨⟨cut (normal w), ?_⟩, ?_, not_mem_normal w⟩
    · rw [← h1.length_eq, length_ringSymmetrize, s.property]
    · exact (ringGraph_reachable_iff _ _).2 h1.label_eq

/-- **The ground states of the tile chain on a ring have no tiles `T`**: for `t > 0` and every `V`,
an eigenvector for the least eigenvalue of the Hamiltonian vanishes on every tiling with a tile `T`.
-/
theorem eq_zero_of_isGroundState_ring {ℓ : ℕ} {t : ℝ} (ht : 0 < t) (V : ℝ) {E : ℝ}
    {f : RingTiling ℓ → ℝ} (hf : ManyBody.IsLowestEigenvector (ringHamiltonian ℓ t V) E f)
    {s : RingTiling ℓ} (hs : Contains true s.val) : f s = 0 := by
  classical
  have ht' : 0 < √2 * t := by positivity
  have hoff (i j : RingTiling ℓ) (h : i ≠ j) :
      ringHamiltonian ℓ t V i j = -if (ringGraph ℓ).Adj i j then √2 * t else 0 := by
    simp [ringHamiltonian, h]
  have hdiag (i : RingTiling ℓ) : ringHamiltonian ℓ t V i i = 2 * V * activeBonds i.val := by
    simp [ringHamiltonian]
  let σ : RingTiling ℓ → RingTiling ℓ := fun s ↦
    ⟨ringSymmetrize s.val, (length_ringSymmetrize _).trans s.property⟩
  have hinj (j k : RingTiling ℓ) (hj : (ringGraph ℓ).Reachable s j)
      (hk : (ringGraph ℓ).Reachable s k) (h : σ j = σ k) : j = k :=
    Subtype.ext (eq_of_ringSymmetrize_eq
      (eq_of_ring_reachable RingMove.ringTPositions_eq (hj.symm.trans hk)) (congrArg Subtype.val h))
  obtain ⟨k, hk, hk'⟩ := exists_reachable_not_contains s
  refine ManyBody.eq_zero_of_isLowestEigenvector (G := ringGraph ℓ) ?_ ?_ ?_ σ hinj ?_ hk ?_ hf
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    by_cases h : i = j
    · rw [h]
    · rw [hoff i j h, hoff j i (Ne.symm h), SimpleGraph.adj_comm]
  · intro i j h
    rw [hoff i j h]
    split_ifs <;> linarith
  · intro i j h
    rw [hoff i j h]
    split_ifs with h' <;> simp [h', ht]
  · intro i j hi hj
    by_cases h : i = j
    · subst h
      rw [hdiag, hdiag, activeBonds_ringSymmetrize]
    · have h' : σ i ≠ σ j := fun e ↦ h (hinj i j hi hj e)
      rw [hoff _ _ h, hoff _ _ h']
      by_cases hadj : (ringGraph ℓ).Adj i j
      · have hadj' : (ringGraph ℓ).Adj (σ i) (σ j) :=
          hadj.imp RingMove.ringSymmetrize RingMove.ringSymmetrize
        rw [ite_eq_left hadj, ite_eq_left hadj']
      · rw [ite_eq_right hadj]
        split_ifs <;> linarith
  · rintro j hj rfl
    refine hk' (contains_ringSymmetrize ?_)
    have := eq_of_ring_reachable (F := Contains true) (fun h ↦ propext h.contains_iff) hj
    exact this ▸ hs

end LGT.TileChain
