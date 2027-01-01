/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InnerCells
import LGTLean.Net.WiredExploration
import LGTLean.Net.WiredShell

/-!
# Without bad chains a wired boundary makes no difference

The random clusters on the torus in space and time with the cells of
`LGTLean/Net/SpaceTimeCells.lean`, and the same clusters with a wired set `B` of vertices outside of
the box of the cells with a distance of at most `n` from `x₀`. The event is that some pairs of
vertices of cells near `x₀` are joined by the open bonds that are not in a set `A` of bonds of cells
near `x₀`, and that some bonds of `A` are open (`LGT.SpaceTime.Pattern`). That two vertices are
joined is stated as: all spins that fit these bonds are equal at them (`LGT.SpaceTime.JoinedOff`).

* `LGT.SpaceTime.mean_pattern_wired_le`: **the probability with the wired set is at most the one
  without it, plus the probability, without it, that a cell with a distance of at most `ℓ` from `x₀`
  is cut off from `x₀` by cells that are joined to the outside of the box by a chain of bad cells,
  or next to such a cell**, if "near" means a distance of at most `ℓ`. The box must not wrap around
  the torus.

*Proof.* `LGT.RandomCluster.mean_le_add_of_exploration` for the revealed bonds of
`LGTLean/Net/InnerCells.lean`. The spins that fit the revealed open bonds have one value `c` next to
the revealed cells that are joined to `x₀`. So they are the product of spins that are equal to `c`
at all revealed vertices, and of spins that are trivial near `x₀`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains Relation

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M N r : ℕ} [NeZero M] [NeZero N] [NeZero r] {n : ℕ} {x₀ : Vertex d M N}

/-- Some cell next to `S` is joined to `x₀`. -/
theorem exists_inner_nextTo (hd : 1 ≤ d) (hN : 2 * n + 2 ≤ N) {S : Set (Vertex d M N)}
    (hx₀ : x₀ ∉ S) (hout : ∀ x, n < cellDist x₀ x → x ∈ S) :
    ∃ t, Inner S x₀ t ∧ NextTo S t := by
  classical
  -- the cells after `x₀`
  let y : ℕ → Vertex d M N := fun m ↦ x₀ + (0, (m : ZMod N))
  have hy : ∀ m, y (m + 1) = y m + step none := fun m ↦ by
    refine Prod.ext ?_ ?_ <;> simp [y, step, add_assoc]
  have h0 : y 0 = x₀ := by simp [y]
  have hS : ∃ m, y m ∈ S := ⟨n + 1, hout _ (by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    simp only [y, Prod.snd_add, sub_add_cancel_left]
    rw [ZMod.natAbs_valMinAbs_neg, natAbs_valMinAbs_natCast_le (n + 1) (by omega)]
    omega)⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hS = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ hx₀ (by
    have h1 := Nat.find_spec hS
    rwa [h, h0] at h1)
  have hin : ∀ l ≤ m, Inner S x₀ (y l) := fun l ↦ by
    induction l with
    | zero => intro _; rw [h0]; exact .refl
    | succ l ih =>
      intro hl
      exact (ih (by omega)).tail ⟨Nat.find_min hS (by omega), none, .inl (hy l)⟩
  refine ⟨y m, hin m le_rfl, y (m + 1), hm ▸ Nat.find_spec hS, ?_⟩
  rw [hy]
  exact (cellAdj_step hd (y m) none).symm

/-- The ends of a bond of a cell are in the columns of the cell and its neighbours. -/
theorem ends_mem_column {z : Vertex d M N} {j : ℕ} (hj : j < r) (k : Option (Fin d)) :
    ((z.1, slabTime r z.2 j) + step k : Vertex d M (N * r)) ∈ cellColumn r z ∨
      ∃ i, k = some i ∧ ((z.1, slabTime r z.2 j) + step k : Vertex d M (N * r)) ∈
        cellColumn r (z + step (some i)) := by
  cases k with
  | none => exact .inl ⟨j + 1, hj, by simp [step, slabTime_succ]⟩
  | some i => exact .inr ⟨i, rfl, j, hj.le, by simp [step]⟩

/-- Two different cells with a common vertex in their columns are neighbours in time. -/
theorem step_of_mem_column {z w : Vertex d M N} {v : Vertex d M (N * r)} (hz : v ∈ cellColumn r z)
    (hw : v ∈ cellColumn r w) (hne : z ≠ w) : ∃ k, z = w + step k ∨ w = z + step k := by
  obtain ⟨j, hj, h1⟩ := hz
  obtain ⟨j', hj', h2⟩ := hw
  have h3 : z.1 = w.1 := (Prod.ext_iff.1 (h1.symm.trans h2)).1
  have h4 : slabTime r z.2 j = slabTime r w.2 j' := (Prod.ext_iff.1 (h1.symm.trans h2)).2
  have hr := NeZero.pos r
  refine ⟨none, ?_⟩
  rcases hj.lt_or_eq with hj | rfl <;> rcases hj'.lt_or_eq with hj' | hj'
  · exact absurd (Prod.ext h3 (slabTime_inj hj hj' h4)) hne
  · rw [hj', slabTime_end] at h4
    refine .inl (Prod.ext ?_ (slabTime_inj hj hr h4))
    simpa [step] using h3
  · rw [slabTime_end] at h4
    refine .inr (Prod.ext ?_ (slabTime_inj hr hj' h4).symm)
    simpa [step] using h3.symm
  · rw [hj', slabTime_end, slabTime_end] at h4
    exact absurd (Prod.ext h3 (add_right_cancel (slabTime_inj hr hr h4))) hne

variable {G : Type*} [CommGroup G]

variable (G) in
/-- **Two vertices are joined by the open bonds that are not in `A`**, with the wired set `B`. -/
def JoinedOff {T : ℕ} [NeZero T] (B : Finset (Vertex d M T)) (A : Finset (Bond d M T))
    (u w : Vertex d M T) (O : Finset (Bond d M T)) : Prop :=
  ∀ g ∈ comp (fun e ↦ constOn G (ends e)) (constOn G B) (O \ A), g u = g w

theorem JoinedOff.mono [Finite G] {T : ℕ} [NeZero T] {B B' : Finset (Vertex d M T)} (hB : B ⊆ B')
    {A : Finset (Bond d M T)} {u w : Vertex d M T} {O O' : Finset (Bond d M T)} (hO : O ⊆ O')
    (h : JoinedOff G B A u w O) : JoinedOff G B' A u w O' := fun g hg ↦
  h g (comp_mono (constOn_anti G hB) (sdiff_subset_sdiff hO le_rfl) hg)

variable (G) in
/-- **The pairs in `P` are joined by the open bonds that are not in `A`, and the bonds in `Q` are
open**, with the wired set `B`. -/
def Pattern {T : ℕ} [NeZero T] (B : Finset (Vertex d M T)) (A Q : Finset (Bond d M T))
    (P : Finset (Vertex d M T × Vertex d M T)) (O : Finset (Bond d M T)) : Prop :=
  (∀ p ∈ P, JoinedOff G B A p.1 p.2 O) ∧ Q ⊆ O

theorem Pattern.mono [Finite G] {T : ℕ} [NeZero T] {B B' : Finset (Vertex d M T)}
    (hB : B ⊆ B') {A Q : Finset (Bond d M T)} {P : Finset (Vertex d M T × Vertex d M T)}
    {O O' : Finset (Bond d M T)} (hO : O ⊆ O') (h : Pattern G B A Q P O) :
    Pattern G B' A Q P O' :=
  ⟨fun p hp ↦ (h.1 p hp).mono hB hO, h.2.trans hO⟩

open scoped Classical in
theorem monotone_pattern [Finite G] {T : ℕ} [NeZero T] (B : Finset (Vertex d M T))
    (A Q : Finset (Bond d M T)) (P : Finset (Vertex d M T × Vertex d M T)) :
    Monotone fun O ↦ if Pattern G B A Q P O then (1 : ℝ) else 0 := fun O O' h ↦ by
  dsimp only
  split_ifs with h1 h2 h2
  exacts [le_rfl, (h2 (h1.mono subset_rfl h)).elim, zero_le_one, le_rfl]

/-- All cells near `x₀` are free. -/
def AllFree (n ℓ : ℕ) (x₀ : Vertex d M N) (O : Finset (Bond d M (N * r))) : Prop :=
  ∀ z, cellDist x₀ z ≤ ℓ → IsFree (outCells n x₀ O) x₀ z

theorem mem_constOn_ends {T : ℕ} [NeZero T] {e : Bond d M T} {g : Vertex d M T → G} :
    g ∈ constOn G (ends e) ↔ g e.1 = g (e.1 + step e.2) := by
  refine ⟨fun h ↦ h _ (mem_ends.2 (.inl rfl)) _ (mem_ends.2 (.inr rfl)), fun h u hu v hv ↦ ?_⟩
  rcases mem_ends.1 hu with rfl | rfl <;> rcases mem_ends.1 hv with rfl | rfl
  exacts [rfl, h, h.symm, rfl]

open scoped Classical in
/-- The vertices of the cells that are not free. -/
def outer (r : ℕ) [NeZero r] (S : Set (Vertex d M N)) (x₀ : Vertex d M N) :
    Finset (Vertex d M (N * r)) := univ.filter fun v ↦ ∃ z, ¬IsFree S x₀ z ∧ v ∈ cellColumn r z

theorem mem_outer {S : Set (Vertex d M N)} {v : Vertex d M (N * r)} :
    v ∈ outer r S x₀ ↔ ∃ z, ¬IsFree S x₀ z ∧ v ∈ cellColumn r z := by simp [outer]

/-- Every bond belongs to a cell. -/
theorem exists_cell (e : Bond d M (N * r)) :
    ∃ (z : Vertex d M N) (j : ℕ), j < r ∧ e = ((z.1, slabTime r z.2 j), e.2) := by
  obtain ⟨n, j, hj, h⟩ := exists_slabTime e.1.2
  exact ⟨(e.1.1, n), j, hj, Prod.ext (Prod.ext rfl h) rfl⟩

/-- The ends of a revealed bond are outer vertices. -/
theorem ends_subset_outer {S : Set (Vertex d M N)} {e : Bond d M (N * r)}
    (he : e ∈ revealed r S x₀) : ends e ⊆ outer r S x₀ := by
  obtain ⟨z, j, hj, h⟩ := exists_cell e
  obtain ⟨p, k⟩ := e
  obtain rfl : p = (z.1, slabTime r z.2 j) := congrArg Prod.fst h
  intro v hv
  cases k with
  | none =>
    have h1 := (time_mem_revealed_iff hj).1 he
    rcases mem_ends.1 hv with rfl | rfl
    · exact mem_outer.2 ⟨z, h1, j, hj.le, rfl⟩
    · refine mem_outer.2 ⟨z, h1, ?_⟩
      exact (ends_mem_column hj none).resolve_right (by simp)
  | some i =>
    have h1 := (space_mem_revealed_iff hj i).1 he
    rcases mem_ends.1 hv with rfl | rfl
    · exact mem_outer.2 ⟨z, h1.1, j, hj.le, rfl⟩
    · exact mem_outer.2 ⟨z + step (some i), h1.2, j, hj.le, by simp [step]⟩

/-- The ends of a bond that is not revealed are in columns of cells that are joined to `x₀`. -/
theorem inner_of_notMem_revealed (hd : 1 ≤ d) {S : Set (Vertex d M N)} {e : Bond d M (N * r)}
    (he : e ∉ revealed r S x₀) {v : Vertex d M (N * r)} (hv : v ∈ ends e) :
    ∃ z, Inner S x₀ z ∧ v ∈ cellColumn r z := by
  obtain ⟨z, j, hj, h⟩ := exists_cell e
  obtain ⟨p, k⟩ := e
  obtain rfl : p = (z.1, slabTime r z.2 j) := congrArg Prod.fst h
  cases k with
  | none =>
    have h1 := not_not.1 fun h ↦ he ((time_mem_revealed_iff hj).2 h)
    refine ⟨z, h1.1, ?_⟩
    rcases mem_ends.1 hv with rfl | rfl
    · exact ⟨j, hj.le, rfl⟩
    · exact (ends_mem_column hj none).resolve_right (by simp)
  | some i =>
    have h1 : IsFree S x₀ z ∨ IsFree S x₀ (z + step (some i)) := by
      by_contra! h1
      exact he ((space_mem_revealed_iff hj i).2 h1)
    have h2 : Inner S x₀ z ∧ Inner S x₀ (z + step (some i)) := by
      rcases h1 with h1 | h1
      · exact ⟨h1.1, h1.inner_step hd ⟨some i, .inl rfl⟩⟩
      · exact ⟨h1.inner_step hd ⟨some i, .inr rfl⟩, h1.1⟩
    rcases mem_ends.1 hv with rfl | rfl
    · exact ⟨z, h2.1, j, hj.le, rfl⟩
    · exact ⟨z + step (some i), h2.2, j, hj.le, by simp [step]⟩

/-- **The factors of the spins that fit the revealed bonds.** -/
theorem exists_factor [Finite G] (hd : 1 ≤ d) (hM : 2 * n + 2 ≤ M) (hN : 2 * n + 2 ≤ N)
    {O : Finset (Bond d M (N * r))} (hx₀ : x₀ ∉ outCells n x₀ O) :
    let S := outCells n x₀ O
    let C : Set (Vertex d M (N * r)) := {v | ∃ z, Inner S x₀ z ∧ v ∈ cellColumn r z}
    let P := comp (fun e ↦ constOn G (ends e)) (constOn G ∅) (O ∩ revealed r S x₀)
    constOn G (outer r S x₀) ⊔ (trivOn G C ⊓ P) = P ∧
      Disjoint (constOn G (outer r S x₀)) (trivOn G C ⊓ P) := by
  classical
  intro S C P
  obtain ⟨t, ht, htS⟩ := exists_inner_nextTo hd hN hx₀ fun x hx ↦
    (mem_outCells_of_lt hx : x ∈ outCells n x₀ O)
  set v₀ : Vertex d M (N * r) := (t.1, slabTime r t.2 0) with hv₀
  have hv₀t : v₀ ∈ cellColumn r t := ⟨0, Nat.zero_le _, rfl⟩
  have hv₀C : v₀ ∈ C := ⟨t, ht, hv₀t⟩
  have hv₀o : v₀ ∈ outer r S x₀ := mem_outer.2 ⟨t, fun h ↦ h.2 htS, hv₀t⟩
  have hle : constOn G (outer r S x₀) ≤ P := fun g hg ↦ mem_comp.2
    ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he ↦
      constOn_anti G (ends_subset_outer (mem_inter.1 he).2) hg⟩
  refine ⟨le_antisymm (sup_le hle inf_le_right) fun g hg ↦ ?_, Subgroup.disjoint_def.2
    fun {g} hg hg' ↦ ?_⟩
  · have hfit : Fits S x₀ O g := fun e he he' ↦
      mem_constOn_ends.1 ((mem_comp.1 hg).2 e (mem_inter.2 ⟨he, he'⟩))
    -- the value next to `S`
    have hval : ∀ z, Inner S x₀ z → NextTo S z → ∀ v ∈ cellColumn r z, g v = g v₀ :=
      fun z h1 h2 v hv ↦
      eq_on_columns hd hM hN hx₀ hfit h1 ht h2 htS hv hv₀t
    set g' : Vertex d M (N * r) → G := fun v ↦ if v ∈ C then g v else g v₀ with hg'
    have hout : ∀ v ∈ outer r S x₀, g' v = g v₀ := fun v hv ↦ by
      simp only [hg']
      split_ifs with hvC
      · obtain ⟨z, hz, hvz⟩ := mem_outer.1 hv
        obtain ⟨w, hw, hvw⟩ := hvC
        by_cases hwS : NextTo S w
        · exact hval w hw hwS v hvw
        · have hne : z ≠ w := fun h ↦ hz (h ▸ ⟨hw, hwS⟩)
          have h1 : Inner S x₀ z := IsFree.inner_step hd ⟨hw, hwS⟩ (step_of_mem_column hvz hvw hne)
          exact hval z h1 (by_contra fun h ↦ hz ⟨h1, h⟩) v hvz
      · rfl
    have h1 : g' ∈ constOn G (outer r S x₀) := fun u hu v hv ↦ (hout u hu).trans (hout v hv).symm
    refine Subgroup.mem_sup.2 ⟨g', h1, g'⁻¹ * g, ⟨fun v hv ↦ ?_,
      P.mul_mem (P.inv_mem (hle h1)) hg⟩, mul_inv_cancel_left _ _⟩
    rw [Pi.mul_apply, Pi.inv_apply]
    simp only [hg', ite_eq_left hv, inv_mul_cancel]
  · funext v
    obtain ⟨m, j, hj, h⟩ := exists_slabTime v.2
    have hvz : v ∈ cellColumn r ((v.1, m) : Vertex d M N) := ⟨j, hj.le, Prod.ext rfl h⟩
    by_cases hz : IsFree S x₀ (v.1, m)
    · exact hg'.1 v ⟨_, hz.1, hvz⟩
    · exact (hg v (mem_outer.2 ⟨_, hz, hvz⟩) v₀ hv₀o).trans (hg'.1 v₀ hv₀C)

variable [Finite G] {a : Bond d M (N * r) → ℝ}

open scoped Classical in
/-- **Without bad chains a wired boundary makes no difference.** See the module docstring. -/
theorem mean_pattern_wired_le (ha : ∀ e, 0 < a e) (hd : 1 ≤ d) (hM : 2 * n + 2 ≤ M)
    (hN : 2 * n + 2 ≤ N) {B : Finset (Vertex d M (N * r))}
    (hB : ∀ b ∈ B, ∀ z, cellDist x₀ z ≤ n → b ∉ cellColumn r z) {A Q : Finset (Bond d M (N * r))}
    (hA : ∀ e ∈ A, ∃ z, cellDist x₀ z ≤ ℓ ∧ e ∈ cellBlock r z) (hQ : Q ⊆ A)
    {P : Finset (Vertex d M (N * r) × Vertex d M (N * r))}
    (hP : ∀ p ∈ P, (∃ z, cellDist x₀ z ≤ ℓ ∧ p.1 ∈ cellColumn r z) ∧
      ∃ z, cellDist x₀ z ≤ ℓ ∧ p.2 ∈ cellColumn r z) :
    mean (clusterWeight G ends a B) (fun O ↦ if Pattern G B A Q P O then 1 else 0) ≤
      mean (clusterWeight G ends a ∅) (fun O ↦ if Pattern G ∅ A Q P O then 1 else 0) +
        mean (clusterWeight G ends a ∅) fun O ↦ if AllFree n ℓ x₀ O then 0 else 1 := by
  refine mean_le_add_of_exploration (K := fun e ↦ constOn G (ends e))
    (K' := fun e ↦ constOn G (ends e)) (R := fun O ↦ revealed r (outCells n x₀ O) x₀)
    (P := fun O ↦ Linked (outCells n x₀ O) x₀) ha (fun O ↦ by split_ifs <;> norm_num)
    (fun O ↦ by split_ifs <;> norm_num) (fun O ↦ linked_self n x₀ O)
    (fun O O₁ O₂ h h1 ↦ h1.mono h) (fun O O' h1 h2 ↦ ?_) fun O hO ↦ ?_
  · unfold AllFree
    rw [outCells_eq hd h1 h2]
    exact ⟨rfl, rfl, Iff.rfl⟩
  have hO₀ : IsFree (outCells n x₀ O) x₀ x₀ :=
    hO x₀ (((isSystem_cells d M N r).dist_self x₀).trans_le (Nat.zero_le _))
  have hx₀ : x₀ ∉ outCells n x₀ O := fun h ↦ hO₀.2 ⟨x₀, h, cellAdj_self hd x₀⟩
  have hAR : ∀ e ∈ A, e ∉ revealed r (outCells n x₀ O) x₀ := fun e he her ↦ by
    obtain ⟨z, hz, hez⟩ := hA e he
    exact mem_revealed.1 her z hez (hO z hz)
  obtain ⟨h1, h2⟩ := exists_factor (G := G) hd hM hN hx₀
  set S := outCells n x₀ O with hS
  have hrev : ∀ {e}, e ∈ revealed r S x₀ → constOn G (outer r S x₀) ≤ constOn G (ends e) :=
    fun he ↦ constOn_anti G (ends_subset_outer he)
  have hBo : B ⊆ outer r S x₀ := fun b hb ↦ by
    obtain ⟨m, j, hj, h⟩ := exists_slabTime b.2
    have hvz : b ∈ cellColumn r ((b.1, m) : Vertex d M N) := ⟨j, hj.le, Prod.ext rfl h⟩
    refine mem_outer.2 ⟨_, fun hf ↦ ?_, hvz⟩
    exact hB b hb _ (not_lt.1 fun hlt ↦ hf.2 ⟨_, mem_outCells_of_lt hlt, cellAdj_self hd _⟩) hvz
  refine ⟨constOn G (outer r S x₀), _, fun O₁ ↦ if Pattern G (outer r S x₀) A Q P O₁
    then 1 else 0, constOn_anti G hBo, fun e he ↦ hrev he, fun _ _ ↦ rfl, h1, h2,
      fun e he g hg x hx y hy ↦ ?_, monotone_pattern _ _ _ _, fun O₁ ↦ ?_, fun O₁ ↦ ?_,
        fun O₁ h3 _ ↦ ?_⟩
  · exact (hg.1 x (inner_of_notMem_revealed hd he hx)).trans
      (hg.1 y (inner_of_notMem_revealed hd he hy)).symm
  · -- it does not depend on the revealed bonds
    refine ite_congr (propext (and_congr (forall₂_congr fun p _ ↦ forall_congr' fun g ↦ ?_) ?_))
      (fun _ ↦ rfl) fun _ ↦ rfl
    · refine imp_congr_left ?_
      rw [mem_comp, mem_comp]
      refine and_congr_right fun hg ↦ ⟨fun h e he ↦ h e ?_, fun h e he ↦ ?_⟩
      · simp only [mem_sdiff] at he ⊢
        exact ⟨he.1.1, he.2⟩
      · by_cases her : e ∈ revealed r S x₀
        · exact hrev her hg
        · simp only [mem_sdiff] at he
          exact h e (by simp only [mem_sdiff]; exact ⟨⟨he.1, her⟩, he.2⟩)
    · exact ⟨fun h e he ↦ mem_sdiff.2 ⟨h he, hAR e (hQ he)⟩, fun h ↦ h.trans sdiff_subset⟩
  · -- above the event with the wired set
    dsimp only
    split_ifs with h5 h6 h6
    exacts [le_rfl, (h6 (h5.mono hBo subset_rfl)).elim, zero_le_one, le_rfl]
  · -- below the event without the wired set
    simp only
    split_ifs with h5 h6 h6
    · exact le_rfl
    · refine absurd ⟨fun p hp g hg ↦ ?_, h5.2⟩ h6
      rw [mem_comp] at hg
      have hgP : g ∈ comp (fun e ↦ constOn G (ends e)) (constOn G ∅) (O ∩ revealed r S x₀) := by
        refine mem_comp.2 ⟨hg.1, fun e he ↦ hg.2 e ?_⟩
        rw [← h3] at he
        exact mem_sdiff.2 ⟨(mem_inter.1 he).1, fun heA ↦ hAR e heA (mem_inter.1 he).2⟩
      rw [← h1] at hgP
      obtain ⟨g', hg', g'', hg'', rfl⟩ := Subgroup.mem_sup.1 hgP
      have h7 : ∀ v, (∃ z, cellDist x₀ z ≤ ℓ ∧ v ∈ cellColumn r z) → g'' v = 1 :=
        fun v ⟨z, hz, hv⟩ ↦ hg''.1 v ⟨z, (hO z hz).1, hv⟩
      rw [Pi.mul_apply, Pi.mul_apply, h7 _ (hP p hp).1, h7 _ (hP p hp).2, mul_one, mul_one]
      refine h5.1 p hp g' (mem_comp.2 ⟨hg', fun e he ↦ ?_⟩)
      by_cases her : e ∈ revealed r S x₀
      · exact hrev her hg'
      · have h8 : g'' ∈ constOn G (ends e) := fun x hx y hy ↦
          (hg''.1 x (inner_of_notMem_revealed hd her hx)).trans
            (hg''.1 y (inner_of_notMem_revealed hd her hy)).symm
        have h9 := (constOn G (ends e)).mul_mem (hg.2 e he) ((constOn G (ends e)).inv_mem h8)
        rwa [mul_inv_cancel_right] at h9
    · exact zero_le_one
    · exact le_rfl

end LGT.SpaceTime

end
