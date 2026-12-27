/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SeparatingSpins
import LGTLean.Net.SpaceTimeCells

/-!
# Spins of the cells next to the cells that are joined to the outside of a box

The cells of `LGTLean/Net/SpaceTimeCells.lean` on the torus, and the box of the cells with a
distance of at most `n` from `x₀`, which does not wrap around the torus. Let `S` be a set of cells
that contains all cells outside of the box, and such that every cell of `S` is joined to the outside
by a chain in `S` (`LGT.SpaceTime.CellAdj`).

* `LGT.SpaceTime.eq_of_joined_cells`: **a function of the cells next to `S` that is equal at any two
  of them with a common face is constant on those that are joined to `x₀` through faces of cells
  that are not in `S`.**

It is `LGT.FlatGradient.eq_of_joined_outside` for the lattice that covers the torus. The outside of
a box is connected in `ℤ^{d+1}` for `d ≥ 1`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.FlatGradient Relation

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

/-! ### The outside of a box -/

section Outside

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {S : Set (ι → ℤ)}

/-- One step in `S`. -/
def StepIn (S : Set (ι → ℤ)) (x y : ι → ℤ) : Prop := (x ∈ S ∧ y ∈ S) ∧ SquareAdj x y

theorem StepIn.symm {x y : ι → ℤ} (h : StepIn S x y) : StepIn S y x := by
  obtain ⟨h1, z, k, l, hkl, hx, hy⟩ := h
  exact ⟨h1.symm, z, k, l, hkl, hy, hx⟩

theorem joined_symm {x y : ι → ℤ} (h : ReflTransGen (StepIn S) x y) :
    ReflTransGen (StepIn S) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

variable (hS : ∀ z : ι → ℤ, (∃ k, n < (z k).natAbs) → z ∈ S)
include hS

/-- Moving along a line that is outside. -/
theorem joined_update {i k : ι} (hik : i ≠ k) {z : ι → ℤ} (hz : n < (z i).natAbs) (v : ℤ) :
    ReflTransGen (StepIn S) z (Function.update z k v) := by
  have hmem : ∀ v, Function.update z k v ∈ S := fun v ↦
    hS _ ⟨i, by rwa [Function.update_of_ne hik]⟩
  have hstep : ∀ v, StepIn S (Function.update z k v) (Function.update z k (v + 1)) := fun v ↦ by
    refine ⟨⟨hmem _, hmem _⟩, Function.update z k v, k, i, hik.symm, by simp [square], ?_⟩
    have h1 : Function.update z k (v + 1) = Function.update z k v + Pi.single k 1 := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
    rw [h1]
    simp [square]
  have key : ∀ m : ℤ, ReflTransGen (StepIn S) z (Function.update z k (z k + m)) := fun m ↦ by
    induction m with
    | zero => rw [add_zero, Function.update_eq_self]
    | succ m ih => rw [← add_assoc]; exact ih.tail (hstep _)
    | pred m ih =>
      refine ih.tail ?_
      have h1 := (hstep (z k + (-(m : ℤ) - 1))).symm
      rwa [show z k + (-(m : ℤ) - 1) + 1 = z k + -(m : ℤ) by ring] at h1
  have h1 := key (v - z k)
  rwa [add_sub_cancel] at h1

/-- **The outside of a box is connected.** -/
theorem joined_outside [Nontrivial ι] {z : ι → ℤ} (hz : ∃ k, n < (z k).natAbs) :
    ReflTransGen (StepIn S) z fun _ ↦ (n : ℤ) + 1 := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := exists_ne i
  -- the other coordinates
  have h1 : ∀ s : Finset ι, i ∉ s →
      ReflTransGen (StepIn S) z fun k ↦ if k ∈ s then (n : ℤ) + 1 else z k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _; simp only [notMem_empty, ite_false]; exact .refl
    | insert k s hk ih =>
      intro his
      rw [mem_insert, not_or] at his
      refine (ih his.2).trans ?_
      have h2 := joined_update hS (z := fun k ↦ if k ∈ s then (n : ℤ) + 1 else z k) his.1
        (by simp only [ite_eq_right his.2]; exact hi) ((n : ℤ) + 1)
      convert h2 using 1
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
  have h2 := h1 (univ.erase i) (notMem_erase i univ)
  refine h2.trans ?_
  have h3 := joined_update hS (z := fun k ↦ if k ∈ univ.erase i then (n : ℤ) + 1 else z k) hj
    (by simp only [mem_erase, mem_univ, and_true, ne_eq, hj, not_false_eq_true, ite_true]; omega)
    ((n : ℤ) + 1)
  convert h3 using 1
  funext l
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

end Outside

/-! ### The covering lattice -/

variable {d M N : ℕ}

/-- The covering of the torus by the lattice, with `0 ↦ x₀`. -/
def cover (x₀ : Vertex d M N) (z : Option (Fin d) → ℤ) : Vertex d M N :=
  x₀ + ((fun i ↦ ((z (some i) : ℤ) : ZMod M)), ((z none : ℤ) : ZMod N))

theorem cover_add_single (x₀ : Vertex d M N) (z : Option (Fin d) → ℤ) (k : Option (Fin d)) :
    cover x₀ (z + Pi.single k 1) = cover x₀ z + step k := by
  rw [cover, cover, add_assoc]
  congr 1
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · cases k with
    | none => simp [step]
    | some j =>
      by_cases h : i = j
      · subst h; simp [step]
      · simp [step, h]
  · cases k with
    | none => simp [step]
    | some j => simp [step]

theorem cover_zero (x₀ : Vertex d M N) : cover x₀ 0 = x₀ := by
  rw [cover]
  refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp

/-- Points of one square go to neighbours. -/
theorem cellAdj_of_squareAdj {p q : Option (Fin d) → ℤ} (h : SquareAdj p q) (x₀ : Vertex d M N) :
    CellAdj (cover x₀ p) (cover x₀ q) := by
  obtain ⟨z, k, l, hkl, hp, hq⟩ := h
  have key : ∀ p ∈ square z k l, cover x₀ p = cover x₀ z ∨ cover x₀ p = cover x₀ z + step k ∨
      cover x₀ p = cover x₀ z + step l ∨ cover x₀ p = cover x₀ z + step k + step l := by
    rintro p (rfl | rfl | rfl | rfl) <;> simp [cover_add_single]
  exact ⟨cover x₀ z, k, l, hkl, key p hp, key q hq⟩

/-- Neighbours can be lifted. -/
theorem CellAdj.exists_lift {x₀ : Vertex d M N} {x y : Vertex d M N} (h : CellAdj y x)
    {p : Option (Fin d) → ℤ} (hp : cover x₀ p = x) : ∃ q, cover x₀ q = y ∧ SquareAdj q p := by
  obtain ⟨z, k, l, hkl, hy, hx⟩ := h
  -- the corner
  obtain ⟨w, hw, hpw⟩ : ∃ w, cover x₀ w = z ∧ p ∈ square w k l := by
    have hsub : ∀ (u : Option (Fin d) → ℤ) k, cover x₀ (u - Pi.single k 1) = cover x₀ u - step k :=
      fun u k ↦ by rw [eq_sub_iff_add_eq, ← cover_add_single, sub_add_cancel]
    rcases hx with hx | hx | hx | hx
    · exact ⟨p, hp.trans hx, by simp [square]⟩
    · exact ⟨p - Pi.single k 1, by rw [hsub, hp, hx, add_sub_cancel_right], by simp [square]⟩
    · exact ⟨p - Pi.single l 1, by rw [hsub, hp, hx, add_sub_cancel_right], by simp [square]⟩
    · refine ⟨p - Pi.single l 1 - Pi.single k 1, ?_, ?_⟩
      · rw [hsub, hsub, hp, hx, add_sub_cancel_right, add_sub_cancel_right]
      · simp [square]
  subst hw
  have h1 : ∃ q ∈ square w k l, cover x₀ q = y := by
    rcases hy with hy | hy | hy | hy
    · exact ⟨w, by simp [square], hy.symm⟩
    · exact ⟨w + Pi.single k 1, by simp [square], by rw [cover_add_single, hy]⟩
    · exact ⟨w + Pi.single l 1, by simp [square], by rw [cover_add_single, hy]⟩
    · exact ⟨w + Pi.single k 1 + Pi.single l 1, by simp [square],
        by rw [cover_add_single, cover_add_single, hy]⟩
  obtain ⟨q, hq, hqy⟩ := h1
  exact ⟨q, hqy, w, k, l, hkl, hq, hpw⟩

/-- The distance from the middle in the covering lattice. -/
theorem cellDist_cover_le_iff [NeZero M] [NeZero N] {x₀ : Vertex d M N} {n : ℕ}
    (hM : 2 * n + 2 ≤ M) (hN : 2 * n + 2 ≤ N) {z : Option (Fin d) → ℤ}
    (hz : ∀ k, (z k).natAbs ≤ n + 1) :
    cellDist x₀ (cover x₀ z) ≤ n ↔ ∀ k, (z k).natAbs ≤ n := by
  have key : ∀ {L : ℕ}, 2 * n + 2 ≤ L → ∀ a : ℤ, a.natAbs ≤ n + 1 →
      ((-((a : ℤ) : ZMod L)).valMinAbs).natAbs = a.natAbs := fun {L} hL a ha ↦ by
    rw [ZMod.natAbs_valMinAbs_neg]
    obtain ⟨m, rfl | rfl⟩ := a.eq_nat_or_neg
    · rw [Int.cast_natCast, natAbs_valMinAbs_natCast_le m (by simp at ha; omega),
        Int.natAbs_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg,
        natAbs_valMinAbs_natCast_le m (by simp at ha; omega), Int.natAbs_neg, Int.natAbs_natCast]
  rw [cellDist_le_iff, Option.forall, and_comm]
  simp only [cover, Prod.fst_add, Prod.snd_add, Pi.add_apply, sub_add_cancel_left]
  rw [key hN _ (hz none)]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by rw [key hM _ (hz (some i))]

/-! ### The boundary of the component -/

/-- The cells that are joined to `x₀` through faces of cells that are not in `S`. -/
def Inner (S : Set (Vertex d M N)) (x₀ x : Vertex d M N) : Prop :=
  ReflTransGen (fun x y ↦ y ∉ S ∧ ∃ k, y = x + step k ∨ x = y + step k) x₀ x

/-- **The spins next to `S` are equal.** See the module docstring. -/
theorem eq_of_joined_cells [NeZero M] [NeZero N] {G : Type*} [CommGroup G] (hd : 1 ≤ d)
    {S : Set (Vertex d M N)} {x₀ : Vertex d M N} {n : ℕ} (hM : 2 * n + 2 ≤ M) (hN : 2 * n + 2 ≤ N)
    (hx₀ : x₀ ∉ S) (hout : ∀ x, n < cellDist x₀ x → x ∈ S)
    (hS : ∀ s ∈ S, ∃ s₀, n < cellDist x₀ s₀ ∧
      ReflTransGen (fun x y ↦ y ∈ S ∧ CellAdj x y) s₀ s) {F : Vertex d M N → G}
    (hF : ∀ p k, p ∉ S → p + step k ∉ S → (∃ s ∈ S, CellAdj s p) →
      (∃ s ∈ S, CellAdj s (p + step k)) → F p = F (p + step k)) {t t' : Vertex d M N}
    (ht : Inner S x₀ t) (ht' : Inner S x₀ t')
    (hs : ∃ s ∈ S, CellAdj s t) (hs' : ∃ s ∈ S, CellAdj s t') : F t = F t' := by
  have : Nontrivial (Option (Fin d)) := ⟨none, some ⟨0, hd⟩, by simp⟩
  -- the lifted set
  set T : Set (Option (Fin d) → ℤ) :=
    {z | (∃ k, n < (z k).natAbs) ∨ cover x₀ z ∈ S} with hT
  have hTout : ∀ z : Option (Fin d) → ℤ, (∃ k, n < (z k).natAbs) → z ∈ T := fun z hz ↦ .inl hz
  -- points of a square
  have hnear : ∀ {p q : Option (Fin d) → ℤ}, SquareAdj p q →
      ∀ k, (p k).natAbs ≤ (q k).natAbs + 1 := by
    rintro p q ⟨z, i, j, hij, hp, hq⟩ k
    have key : ∀ p ∈ square z i j, p k = z k ∨ p k = z k + 1 := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact .inl rfl
      all_goals
        by_cases h1 : k = i
        · subst h1; simp [Pi.single_eq_of_ne hij]
        · by_cases h2 : k = j
          · subst h2; simp [h1]
          · simp [h1, h2]
    rcases key p hp with h1 | h1 <;> rcases key q hq with h2 | h2 <;> omega
  have hdown : ∀ {p q : Option (Fin d) → ℤ}, SquareAdj p q → q ∉ T → p ∈ T → cover x₀ p ∈ S :=
    fun {p q} h hq hp ↦ by
      rcases hp with hp | hp
      · have h1 : ∀ k, (q k).natAbs ≤ n := fun k ↦ not_lt.1 fun h1 ↦ hq (.inl ⟨k, h1⟩)
        refine hout _ (not_le.1 fun h2 ↦ ?_)
        obtain ⟨k, hk⟩ := hp
        exact absurd ((cellDist_cover_le_iff hM hN fun k ↦ (hnear h k).trans
          (Nat.add_le_add_right (h1 k) 1)).1 h2 k) (not_le.2 hk)
      · exact hp
  -- it is connected
  have hjoin : ∀ z ∈ T, ReflTransGen (StepIn T) z fun _ ↦ (n : ℤ) + 1 := by
    have key : ∀ s₀ s, n < cellDist x₀ s₀ →
        ReflTransGen (fun x y ↦ y ∈ S ∧ CellAdj x y) s₀ s → s ∈ S ∧
          ∀ z, cover x₀ z = s → ReflTransGen (StepIn T) z fun _ ↦ (n : ℤ) + 1 := by
      intro s₀ s hs₀ h
      induction h with
      | refl =>
        refine ⟨hout _ hs₀, fun z hz ↦ joined_outside hTout ?_⟩
        by_contra! h1
        rw [← hz] at hs₀
        exact absurd ((cellDist_cover_le_iff hM hN fun k ↦ (h1 k).trans (Nat.le_succ n)).2 h1)
          (not_le.2 hs₀)
      | @tail x y _ h ih =>
        refine ⟨h.1, fun z hz ↦ ?_⟩
        obtain ⟨q, hq, hqz⟩ := h.2.exists_lift hz
        have h1 : StepIn T q z := ⟨⟨.inr (hq ▸ ih.1), .inr (hz ▸ h.1)⟩, hqz⟩
        exact .head h1.symm (ih.2 q hq)
    rintro z (hz | hz)
    · exact joined_outside hTout hz
    · obtain ⟨s₀, h1, h2⟩ := hS _ hz
      exact (key s₀ _ h1 h2).2 z rfl
  have hTS : ∀ s ∈ T, ∀ s' ∈ T, ReflTransGen (fun x y ↦ y ∈ T ∧ SquareAdj x y) s s' :=
    fun s hs s' hs' ↦ ReflTransGen.mono (r := StepIn T) (fun _ _ h ↦ ⟨h.1.2, h.2⟩) _ _
      ((hjoin s hs).trans (joined_symm (hjoin s' hs')))
  -- lifts of the paths from `x₀`
  have h0 : (0 : Option (Fin d) → ℤ) ∉ T := by
    rintro (⟨k, hk⟩ | h)
    · simp at hk
    · rw [cover_zero] at h
      exact hx₀ h
  have hlift : ∀ t, Inner S x₀ t → ∃ z, cover x₀ z = t ∧ z ∉ T ∧
      ReflTransGen (fun x y ↦ y ∉ T ∧ Next x y) 0 z := fun t ht ↦ by
    induction ht with
    | refl => exact ⟨0, cover_zero x₀, h0, .refl⟩
    | @tail x y _ h ih =>
      obtain ⟨z, hz, hzT, hzp⟩ := ih
      obtain ⟨hy, k, hk⟩ := h
      obtain ⟨w, hw, hwz⟩ : ∃ w, cover x₀ w = y ∧
          (w = z + Pi.single k 1 ∨ z = w + Pi.single k 1) := by
        rcases hk with hk | hk
        · exact ⟨z + Pi.single k 1, by rw [cover_add_single, hz, hk], .inl rfl⟩
        · refine ⟨z - Pi.single k 1, ?_, .inr (sub_add_cancel _ _).symm⟩
          have h1 := cover_add_single x₀ (z - Pi.single k 1) k
          rw [sub_add_cancel, hz, hk] at h1
          exact (add_right_cancel h1).symm
      have hwT : w ∉ T := fun h1 ↦ by
        obtain ⟨l, hl⟩ := exists_ne k
        refine hy (hw ▸ hdown (q := z) ?_ hzT h1)
        rcases hwz with rfl | rfl
        · exact ⟨z, k, l, hl.symm, by simp [square], by simp [square]⟩
        · exact ⟨w, k, l, hl.symm, by simp [square], by simp [square]⟩
      exact ⟨w, hw, hwT, hzp.tail ⟨hwT, k, hwz⟩⟩
  obtain ⟨z, rfl, hzT, hzp⟩ := hlift t ht
  obtain ⟨z', rfl, hzT', hzp'⟩ := hlift t' ht'
  -- the neighbours in `S`
  have hup : ∀ z, (∃ s ∈ S, CellAdj s (cover x₀ z)) → ∃ s ∈ T, SquareAdj s z := by
    rintro z ⟨s, hs, h⟩
    obtain ⟨q, rfl, hq⟩ := h.exists_lift rfl
    exact ⟨q, .inr hs, hq⟩
  have hrev : ReflTransGen (fun x y ↦ y ∉ T ∧ Next x y) z 0 := by
    have h1 : ReflTransGen (fun x y ↦ (x ∉ T ∧ y ∉ T) ∧ Next x y) 0 z := by
      clear hs
      have h2 : z ∉ T ∧ ReflTransGen (fun x y ↦ (x ∉ T ∧ y ∉ T) ∧ Next x y) 0 z := by
        clear hzT ht
        induction hzp with
        | refl => exact ⟨h0, .refl⟩
        | tail _ h ih => exact ⟨h.1, ih.2.tail ⟨⟨ih.1, h.1⟩, h.2⟩⟩
      exact h2.2
    clear hzp hzT ht hs
    induction h1 with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.1.1, h.2.imp fun _ h ↦ h.symm⟩ ih
  refine eq_of_joined_outside (S := T) (F := fun z ↦ F (cover x₀ z)) (fun p k h1 h2 h3 h4 ↦ ?_) hTS
    hzT hzT' (hup z hs) (hup z' hs') (hrev.trans hzp')
  have h5 : ∀ {p}, p ∉ T → (∃ s ∈ T, SquareAdj s p) → ∃ s ∈ S, CellAdj s (cover x₀ p) := by
    rintro p hp ⟨s, hs, h⟩
    exact ⟨_, hdown h hp hs, cellAdj_of_squareAdj h x₀⟩
  have h6 := h5 h2 h4
  have h7 : cover x₀ (p + Pi.single k 1) ∉ S := fun h ↦ h2 (.inr h)
  rw [cover_add_single] at h6 h7 ⊢
  exact hF _ k (fun h ↦ h1 (.inr h)) h7 (h5 h1 h3) h6

end LGT.SpaceTime

end
