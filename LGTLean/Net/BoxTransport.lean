/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeCells

/-!
# Free boxes in different places and on different tori

* `LGT.BadChains.boxMean_transport`: the mean in a free box depends only on the bonds of the box,
  their odds and the way in which they are joined. The vertices that belong to no bond of the box do
  not matter, so the box can be a part of another graph.
* `LGT.SpaceTime.badProb_eq_of_nearIso`: the probability of a bad chain to the distance `n`, in the
  free box with the radius `2 n`, is the same for two cells, on two tori, if there is an isomorphism
  of the cells near them.
* `LGT.SpaceTime.badProb_eq`: **all cells of a torus are equivalent.**
* `LGT.SpaceTime.badProb_eq_of_large`: **the size of the torus does not matter**, if the box is
  smaller than the torus.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.BadChains

/-! ### The same box in two graphs -/

section Transport

variable {V V' E E' : Type*} [Fintype V] [Fintype V'] [Fintype E] [Fintype E'] [DecidableEq E]
  [DecidableEq E'] {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V} {S' : E' → Finset V'}

open scoped Classical in
/-- Exchange the values on `W` and on `k(W)`. -/
def swapVals (W : Set V) (k : V → V') (p : (V → G) × (V' → G)) : (V → G) × (V' → G) :=
  (fun v ↦ if v ∈ W then p.2 (k v) else p.1 v,
    fun v' ↦ if h : ∃ v ∈ W, k v = v' then p.1 h.choose else p.2 v')

theorem swapVals_snd {W : Set V} {k : V → V'} (hk : Set.InjOn k W) (p : (V → G) × (V' → G)) {v : V}
    (hv : v ∈ W) : (swapVals W k p).2 (k v) = p.1 v := by
  have h : ∃ u ∈ W, k u = k v := ⟨v, hv, rfl⟩
  simp only [swapVals, dite_eq_left h]
  rw [hk h.choose_spec.1 hv h.choose_spec.2]

theorem swapVals_swapVals {W : Set V} {k : V → V'} (hk : Set.InjOn k W)
    (p : (V → G) × (V' → G)) : swapVals W k (swapVals W k p) = p := by
  classical
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v' ↦ ?_)
  · by_cases hv : v ∈ W
    · have h1 : (swapVals W k (swapVals W k p)).1 v = (swapVals W k p).2 (k v) := ite_eq_left hv
      rw [h1, swapVals_snd hk p hv]
    · have h1 : (swapVals W k (swapVals W k p)).1 v = (swapVals W k p).1 v := ite_eq_right hv
      rw [h1]
      exact ite_eq_right hv
  · by_cases h : ∃ v ∈ W, k v = v'
    · obtain ⟨v, hv, rfl⟩ := h
      rw [swapVals_snd hk _ hv]
      exact ite_eq_left hv
    · have h1 : ∀ p : (V → G) × (V' → G), (swapVals W k p).2 v' = p.2 v' := fun p ↦ dite_eq_right h
      rw [h1, h1]

variable {J : Finset E} {J' : Finset E'} {h : E → E'} {k : V → V'}

theorem card_transport (hk : Set.InjOn k {v | ∃ e ∈ J, v ∈ S e})
    (hS : ∀ e ∈ J, ∀ v', v' ∈ S' (h e) ↔ ∃ v ∈ S e, k v = v') {O : Finset E} (hO : O ⊆ J) :
    Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅) O) * Nat.card (V' → G) =
      Nat.card (comp (fun e ↦ constOn G (S' e)) (constOn G ∅) (O.image h)) * Nat.card (V → G) := by
  set W : Set V := {v | ∃ e ∈ J, v ∈ S e} with hW
  set H := comp (fun e ↦ constOn G (S e)) (constOn G ∅) O with hH
  set H' := comp (fun e ↦ constOn G (S' e)) (constOn G ∅) (O.image h) with hH'
  have h1 : ∀ p : (V → G) × (V' → G), p.1 ∈ H ↔ (swapVals W k p).2 ∈ H' := fun p ↦ by
    simp only [hH, hH', mem_comp, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine and_congr (iff_of_true (fun u hu ↦ absurd hu (notMem_empty u))
      fun u hu ↦ absurd hu (notMem_empty u)) (forall₂_congr fun e he ↦ ?_)
    have hsub : ∀ v ∈ S e, v ∈ W := fun v hv ↦ ⟨e, hO he, hv⟩
    simp only [mem_constOn]
    constructor
    · intro h2 u' hu' v' hv'
      obtain ⟨u, hu, rfl⟩ := (hS e (hO he) u').1 hu'
      obtain ⟨v, hv, rfl⟩ := (hS e (hO he) v').1 hv'
      rw [swapVals_snd hk p (hsub u hu), swapVals_snd hk p (hsub v hv)]
      exact h2 u hu v hv
    · intro h2 u hu v hv
      have h3 := h2 (k u) ((hS e (hO he) _).2 ⟨u, hu, rfl⟩) (k v) ((hS e (hO he) _).2 ⟨v, hv, rfl⟩)
      rwa [swapVals_snd hk p (hsub u hu), swapVals_snd hk p (hsub v hv)] at h3
  rw [← Nat.card_prod, mul_comm, ← Nat.card_prod]
  let Φ : (V → G) × (V' → G) ≃ (V → G) × (V' → G) :=
    ⟨swapVals W k, swapVals W k, swapVals_swapVals hk, swapVals_swapVals hk⟩
  refine Nat.card_congr ?_
  calc H × (V' → G) ≃ {p : (V → G) × (V' → G) // p.1 ∈ H} :=
        ⟨fun p ↦ ⟨(p.1.val, p.2), p.1.property⟩,
          fun p ↦ (⟨p.val.1, p.property⟩, p.val.2), fun _ ↦ rfl,
          fun _ ↦ rfl⟩
    _ ≃ {p : (V → G) × (V' → G) // p.2 ∈ H'} := Φ.subtypeEquiv h1
    _ ≃ (V → G) × H' :=
        ⟨fun p ↦ (p.val.1, ⟨p.val.2, p.property⟩), fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩,
          fun _ ↦ rfl,
          fun _ ↦ rfl⟩

/-- **A free box as a part of two graphs.** `h` maps the bonds of `J` onto those of `J'`, and `k`
their vertices. -/
theorem boxMean_transport (hh : Set.BijOn h J J') (hk : Set.InjOn k {v | ∃ e ∈ J, v ∈ S e})
    (hS : ∀ e ∈ J, ∀ v', v' ∈ S' (h e) ↔ ∃ v ∈ S e, k v = v') {a : E → ℝ} {a' : E' → ℝ}
    (ha : ∀ e ∈ J, a' (h e) = a e) {f : Finset E → ℝ} {f' : Finset E' → ℝ}
    (hf : ∀ O ⊆ J, f O = f' (O.image h)) :
    boxMean (fun e ↦ constOn G (S e)) (constOn G ∅) a J f =
      boxMean (fun e ↦ constOn G (S' e)) (constOn G ∅) a' J' f' := by
  let σ : J ≃ J' := hh.equiv h
  have hσ : ∀ e : J, ((σ e : J') : E') = h e := fun e ↦ rfl
  have hbox : ∀ I : Finset J, ofBox (I.map σ.toEmbedding) = (ofBox I).image h := fun I ↦ by
    ext e'
    simp only [mem_ofBox, mem_image, mem_map_equiv]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨σ.symm ⟨e', h1⟩, ⟨(σ.symm ⟨e', h1⟩).property, h2⟩, ?_⟩
      rw [← hσ, Equiv.apply_symm_apply]
    · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
      refine ⟨hh.mapsTo h1, ?_⟩
      have h3 : (⟨h e, hh.mapsTo h1⟩ : J') = σ ⟨e, h1⟩ := rfl
      rwa [h3, Equiv.symm_apply_apply]
  have hsub : ∀ I : Finset J, ofBox I ⊆ J := fun I e he ↦ (mem_ofBox.1 he).1
  set c : ℝ := ((Nat.card (V' → G) : ℕ) : ℝ) with hc
  set c' : ℝ := ((Nat.card (V → G) : ℕ) : ℝ) with hc'
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hc0' : c' ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hw : ∀ I : Finset J, weight (fun e : J ↦ constOn G (S e)) (fun e : J ↦ a e) (constOn G ∅) I
      * c = weight (fun e : J' ↦ constOn G (S' e)) (fun e : J' ↦ a' e) (constOn G ∅)
        (I.map σ.toEmbedding) * c' := fun I ↦ by
    have h1 : ∀ I : Finset J, comp (fun e : J ↦ constOn G (S e)) (constOn G ∅) I =
        comp (fun e ↦ constOn G (S e)) (constOn G ∅) (ofBox I) := fun I ↦ by
      ext g
      simp only [mem_comp, mem_ofBox]
      exact and_congr_right fun _ ↦ ⟨fun h e ⟨h1, h2⟩ ↦ h ⟨e, h1⟩ h2,
        fun h e he ↦ h e ⟨e.property, he⟩⟩
    have h2 : ∀ I : Finset J', comp (fun e : J' ↦ constOn G (S' e)) (constOn G ∅) I =
        comp (fun e ↦ constOn G (S' e)) (constOn G ∅) (ofBox I) := fun I ↦ by
      ext g
      simp only [mem_comp, mem_ofBox]
      exact and_congr_right fun _ ↦ ⟨fun h e ⟨h1, h2⟩ ↦ h ⟨e, h1⟩ h2,
        fun h e he ↦ h e ⟨e.property, he⟩⟩
    have h3 := card_transport (G := G) hk hS (hsub I)
    rw [weight, weight, h1, h2, hbox, prod_map, mul_assoc, mul_assoc]
    congr 1
    · exact prod_congr rfl fun e _ ↦ (ha e e.property).symm
    · rw [hc, hc']
      exact_mod_cast h3
  have hsum : ∀ F : Finset J' → ℝ, ∑ I, F I = ∑ I : Finset J, F (I.map σ.toEmbedding) := fun F ↦
    (Equiv.sum_comp σ.finsetCongr F).symm
  have key : ∀ A B A' B' : ℝ, A * c = A' * c' → B * c = B' * c' → A / B = A' / B' :=
    fun A B A' B' h1 h2 ↦ by
      rw [← mul_div_mul_right A B hc0, h1, h2, mul_div_mul_right _ _ hc0']
  rw [boxMean, boxMean, mean, mean, hsum, hsum]
  refine key _ _ _ _ ?_ ?_
  · rw [sum_mul, sum_mul]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [mul_assoc, mul_assoc, hw I, hbox, hf _ (hsub I)]
  · rw [sum_mul, sum_mul]
    exact sum_congr rfl fun I _ ↦ hw I

end Transport

/-- A bad chain is mapped to a bad chain. -/
theorem FarBad.map {E X E' X' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {Bad : X → Finset E → Prop} {Adj : X → X → Prop} {ρ : X → X → ℕ} {Bad' : X' → Finset E' → Prop}
    {Adj' : X' → X' → Prop} {ρ' : X' → X' → ℕ} {x : X} {x' : X'} {n : ℕ} {O : Finset E}
    {O' : Finset E'} {g : X → X'} (hx : g x = x') (hρ : ∀ y, ρ x y ≤ n → ρ' x' (g y) = ρ x y)
    (hadj : ∀ y z, ρ x y ≤ n → ρ x z ≤ n → Adj y z → Adj' (g y) (g z))
    (hbad : ∀ y, ρ x y ≤ n → Bad y O → Bad' (g y) O') (h : FarBad Bad Adj ρ x n O) :
    FarBad Bad' Adj' ρ' x' n O' := by
  refine h.imp_right fun ⟨y, hy, h⟩ ↦ ⟨g y, by rw [hρ y hy.le, hy], ?_⟩
  have h2 : ∀ y, Near Bad ρ x n y O → Near Bad' ρ' x' n (g y) O' := fun y h ↦
    ⟨by rw [hρ y h.1]; exact h.1, hbad y h.1 h.2⟩
  clear hy
  induction h with
  | start hy hB => exact .start (by rw [Set.mem_singleton_iff.1 hy, hx]; rfl) (h2 _ hB)
  | step h ha hB ih => exact .step ih (hadj _ _ h.bad.1 hB.1 ha) (h2 _ hB)

end LGT.BadChains

namespace LGT.SpaceTime

variable {d M N M' N' r : ℕ} [NeZero M] [NeZero N] [NeZero M'] [NeZero N'] [NeZero r]

/-! ### Vertices by their cells -/

/-- The cell of a vertex. -/
def toCell (r : ℕ) (v : Vertex d M (N * r)) : Vertex d M N := (v.1, ((v.2.val / r : ℕ) : ZMod N))

/-- The vertex of a cell at the step `j` of its slab. -/
def toVertex (r : ℕ) (y : Vertex d M N) (j : ℕ) : Vertex d M (N * r) := (y.1, slabTime r y.2 j)

theorem toCell_toVertex (y : Vertex d M N) {j : ℕ} (hj : j < r) : toCell r (toVertex r y j) = y :=
  Prod.ext rfl (by
    change (((slabTime r y.2 j).val / r : ℕ) : ZMod N) = y.2
    rw [← slab_eq_of_slabTime (n := y.2) hj rfl, ZMod.natCast_zmod_val])

theorem val_mod_toVertex (y : Vertex d M N) {j : ℕ} (hj : j < r) :
    (toVertex r y j).2.val % r = j := by
  rw [toVertex, slabTime_val y.2 hj, Nat.mul_add_mod', Nat.mod_eq_of_lt hj]

theorem toVertex_toCell (v : Vertex d M (N * r)) :
    toVertex r (toCell r v) (v.2.val % r) = v := by
  refine Prod.ext rfl ?_
  have h1 : v.2.val / r < N :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt v.2) (mul_comm N r))
  change slabTime r ((v.2.val / r : ℕ) : ZMod N) _ = _
  rw [slabTime, ZMod.val_cast_of_lt h1, Nat.div_add_mod', ZMod.natCast_zmod_val]

theorem slabTime_natCast (a j : ℕ) :
    slabTime r (a : ZMod N) j = ((a * r + j : ℕ) : ZMod (N * r)) := by
  rw [slabTime, ZMod.val_natCast]
  have h1 : a * r + j = (a % N * r + j) + N * r * (a / N) := by
    conv_lhs => rw [← Nat.mod_add_div a N]
    ring
  rw [h1, Nat.cast_add _ (N * r * (a / N)), Nat.cast_mul (N * r), ZMod.natCast_self, zero_mul,
    add_zero]

/-- One step in space. -/
theorem toVertex_add_space (y : Vertex d M N) (j : ℕ) (i : Fin d) :
    toVertex r y j + step (some i) = toVertex r (y + step (some i)) j :=
  Prod.ext rfl (by simp [toVertex, step])

/-- One step in time, in the slab. -/
theorem toVertex_add_time (y : Vertex d M N) (j : ℕ) :
    toVertex r y j + step none = toVertex r y (j + 1) :=
  Prod.ext (by simp [toVertex, step]) (by simp [toVertex, step, slabTime, add_assoc])

/-- The end of a slab is the beginning of the next one. -/
theorem toVertex_last (y : Vertex d M N) : toVertex r y r = toVertex r (y + step none) 0 := by
  refine Prod.ext (by simp [toVertex, step]) ?_
  change slabTime r y.2 r = slabTime r (y.2 + 1) 0
  have h1 : y.2 + 1 = ((y.2.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h1, slabTime_natCast, slabTime]
  congr 1
  ring

/-! ### Isomorphisms near a cell -/

/-- `g` maps the cells with a distance of at most `R` from `x` onto those with a distance of at most
`R` from `x'`, and keeps the distance and the steps; `g'` is its inverse. -/
structure NearIso (x : Vertex d M N) (x' : Vertex d M' N') (R : ℕ)
    (g : Vertex d M N → Vertex d M' N') (g' : Vertex d M' N' → Vertex d M N) : Prop where
  center : g x = x'
  center' : g' x' = x
  dist : ∀ y, cellDist x y ≤ R → cellDist x' (g y) = cellDist x y
  dist' : ∀ y, cellDist x' y ≤ R → cellDist x (g' y) = cellDist x' y
  add_step : ∀ y k, cellDist x y ≤ R → cellDist x (y + step k) ≤ R → g (y + step k) = g y + step k
  add_step' : ∀ y k, cellDist x' y ≤ R → cellDist x' (y + step k) ≤ R →
    g' (y + step k) = g' y + step k
  left_inv : ∀ y, cellDist x y ≤ R → g' (g y) = y
  right_inv : ∀ y, cellDist x' y ≤ R → g (g' y) = y

theorem NearIso.symm {x : Vertex d M N} {x' : Vertex d M' N'} {R : ℕ}
    {g : Vertex d M N → Vertex d M' N'} {g' : Vertex d M' N' → Vertex d M N}
    (I : NearIso x x' R g g') : NearIso x' x R g' g :=
  ⟨I.center', I.center, I.dist', I.dist, I.add_step', I.add_step, I.right_inv, I.left_inv⟩

/-- The map of the vertices. -/
def vertexMap (r : ℕ) (g : Vertex d M N → Vertex d M' N') (v : Vertex d M (N * r)) :
    Vertex d M' (N' * r) := toVertex r (g (toCell r v)) (v.2.val % r)

/-- The map of the bonds. -/
def bondMap (r : ℕ) (g : Vertex d M N → Vertex d M' N') (e : Bond d M (N * r)) :
    Bond d M' (N' * r) := (vertexMap r g e.1, e.2)

theorem vertexMap_toVertex (g : Vertex d M N → Vertex d M' N') (y : Vertex d M N) {j : ℕ}
    (hj : j < r) : vertexMap r g (toVertex r y j) = toVertex r (g y) j := by
  rw [vertexMap, toCell_toVertex y hj, val_mod_toVertex y hj]

/-- A bond of a cell, by the cell where it begins. -/
theorem mem_cellBlock_iff {y : Vertex d M N} {e : Bond d M (N * r)} : e ∈ cellBlock r y ↔
    ∃ j < r, e.1 = toVertex r y j ∨ ∃ i z, e.2 = some i ∧ y = z + step (some i) ∧
      e.1 = toVertex r z j := by
  rw [mem_cellBlock]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h2 with h2 | ⟨i, hi, h2⟩
    · exact .inl (Prod.ext h2 h1)
    · refine .inr ⟨i, (y.1 - Pi.single i 1, y.2), hi, ?_, Prod.ext h2 h1⟩
      exact Prod.ext (sub_add_cancel _ _).symm (add_zero _).symm
  · rcases h with h | ⟨i, z, hi, rfl, h⟩
    · rw [h]
      exact ⟨rfl, .inl rfl⟩
    · rw [h]
      refine ⟨?_, .inr ⟨i, hi, ?_⟩⟩
      · simp [toVertex, step]
      · simp [toVertex, step]

theorem cellDist_step_le (x y : Vertex d M N) (k : Option (Fin d)) :
    cellDist x (y + step k) ≤ cellDist x y + 1 ∧ cellDist x y ≤ cellDist x (y + step k) + 1 := by
  have h0 := isSystem_cells d M N 1
  have h1 : cellDist y (y + step k) ≤ 1 := by
    rcases eq_or_ne d 0 with hd | hd
    · subst hd
      refine cellDist_le_iff.2 ⟨fun i ↦ i.elim0, ?_⟩
      cases k with
      | none =>
        rw [Prod.snd_add, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
        exact natAbs_valMinAbs_one_le N
      | some i => exact i.elim0
    · obtain ⟨l, hl⟩ : ∃ l : Option (Fin d), k ≠ l := by
        cases k with
        | none => exact ⟨some ⟨0, Nat.pos_of_ne_zero hd⟩, by simp⟩
        | some i => exact ⟨none, by simp⟩
      exact h0.dist_adj _ _ ⟨y, k, l, hl, .inl rfl, .inr (.inl rfl)⟩
  have h2 := h0.dist_triangle x y (y + step k)
  have h3 := h0.dist_triangle x (y + step k) y
  rw [h0.dist_symm (y + step k) y] at h3
  omega

section Iso

variable {x : Vertex d M N} {x' : Vertex d M' N'} {R n : ℕ} {g : Vertex d M N → Vertex d M' N'}
  {g' : Vertex d M' N' → Vertex d M N} (I : NearIso x x' R g g')
include I

/-- The map of the vertices keeps the steps. -/
theorem NearIso.vertexMap_step {y : Vertex d M N} {j : ℕ} (hj : j < r) {k : Option (Fin d)}
    (h1 : cellDist x y ≤ R) (h2 : cellDist x (y + step k) ≤ R) :
    vertexMap r g (toVertex r y j + step k) = vertexMap r g (toVertex r y j) + step k := by
  rw [vertexMap_toVertex g y hj]
  cases k with
  | some i =>
    rw [toVertex_add_space, vertexMap_toVertex g _ hj, I.add_step y _ h1 h2, toVertex_add_space]
  | none =>
    rw [toVertex_add_time, toVertex_add_time]
    rcases Nat.lt_or_ge (j + 1) r with h3 | h3
    · rw [vertexMap_toVertex g y h3]
    · obtain rfl : r = j + 1 := by omega
      rw [toVertex_last, toVertex_last, vertexMap_toVertex g _ (Nat.succ_pos j),
        I.add_step y _ h1 h2]

theorem NearIso.vertexMap_left {y : Vertex d M N} {j : ℕ} (hj : j < r) (h1 : cellDist x y ≤ R) :
    vertexMap r g' (vertexMap r g (toVertex r y j)) = toVertex r y j := by
  rw [vertexMap_toVertex g y hj, vertexMap_toVertex g' _ hj, I.left_inv y h1]

/-- The bonds of a cell are mapped to those of its image. -/
theorem NearIso.bondMap_mem {y : Vertex d M N} (hy : cellDist x y + 1 ≤ R) {e : Bond d M (N * r)}
    (he : e ∈ cellBlock r y) : bondMap r g e ∈ cellBlock r (g y) := by
  obtain ⟨j, hj, h⟩ := mem_cellBlock_iff.1 he
  refine mem_cellBlock_iff.2 ⟨j, hj, ?_⟩
  rcases h with h | ⟨i, z, hi, rfl, h⟩
  · exact .inl (by rw [bondMap, h, vertexMap_toVertex g y hj])
  · have h1 := (cellDist_step_le x z (some i)).2
    exact .inr ⟨i, g z, hi, I.add_step z _ (by omega) (by omega),
      by rw [bondMap, h, vertexMap_toVertex g z hj]⟩

/-- An open cell is mapped to an open cell. -/
theorem NearIso.isOpenCell {y : Vertex d M N} (hy : cellDist x y + 1 ≤ R)
    {O : Finset (Bond d M (N * r))} (h : IsOpenCell r y O) :
    IsOpenCell r (g y) (O.image (bondMap r g)) := by
  have h1 : ∀ z : Vertex d M N, ∀ j < r, ∀ k, (toVertex r z j, k) ∈ O →
      (toVertex r (g z) j, k) ∈ O.image (bondMap r g) := fun z j hj k h ↦
    mem_image.2 ⟨_, h, by rw [bondMap, vertexMap_toVertex g z hj]⟩
  refine ⟨fun j hj ↦ h1 y j hj none (h.1 j hj), fun i ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj, h2⟩ := (h.2 i).1
    exact ⟨j, hj, h1 y j hj _ h2⟩
  · obtain ⟨j, hj, h2⟩ := (h.2 i).2
    set z : Vertex d M N := (y.1 - Pi.single i 1, y.2) with hz
    have hyz : y = z + step (some i) := Prod.ext (sub_add_cancel _ _).symm (add_zero _).symm
    have h3 := (cellDist_step_le x z (some i)).2
    rw [← hyz] at h3
    have h4 := I.add_step z (some i) (by omega) (by rw [← hyz]; omega)
    rw [← hyz] at h4
    refine ⟨j, hj, ?_⟩
    have h5 := h1 z j hj _ h2
    have h6 : (((g y).1 - Pi.single i 1, slabTime r (g y).2 j) : Vertex d M' (N' * r)) =
        toVertex r (g z) j := by
      rw [h4]
      exact Prod.ext (add_sub_cancel_right _ _) (by simp [toVertex, step])
    rw [h6]
    exact h5

theorem NearIso.adj {y z : Vertex d M N} (hy : cellDist x y + 2 ≤ R) (hz : cellDist x z + 2 ≤ R)
    (h : CellAdj y z) : CellAdj (g y) (g z) := by
  obtain ⟨u, k, l, hkl, h1, h2⟩ := h
  have hd := fun a b ↦ cellDist_step_le x a b
  -- the corner `u` is near
  have hu : cellDist x u + 1 ≤ R := by
    have h3 := (isSystem_cells d M N 1).dist_adj y u ⟨u, k, l, hkl, h1, .inl rfl⟩
    have h4 := (isSystem_cells d M N 1).dist_triangle x y u
    omega
  have hk := I.add_step u k (by omega) (by have := (hd u k).1; omega)
  have hl := I.add_step u l (by omega) (by have := (hd u l).1; omega)
  have key : ∀ w, cellDist x w + 2 ≤ R →
      (w = u ∨ w = u + step k ∨ w = u + step l ∨ w = u + step k + step l) →
        (g w = g u ∨ g w = g u + step k ∨ g w = g u + step l ∨ g w = g u + step k + step l) := by
    rintro w hw (rfl | rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl hk)
    · exact .inr (.inr (.inl hl))
    · refine .inr (.inr (.inr ?_))
      rw [I.add_step _ l (by have := (hd u k).1; omega) (by omega), hk]
  exact ⟨g u, k, l, hkl, key y hy h1, key z hz h2⟩

end Iso

section Main

variable {x : Vertex d M N} {x' : Vertex d M' N'} {n : ℕ} {g : Vertex d M N → Vertex d M' N'}
  {g' : Vertex d M' N' → Vertex d M N}

/-- A bond of the box begins in a cell near `x`, and ends in one. -/
theorem exists_near_of_mem_ball {e : Bond d M (N * r)}
    (he : e ∈ ball (cellBlock r) cellDist x (2 * n)) : ∃ z, ∃ j < r, e.1 = toVertex r z j ∧
      cellDist x z ≤ 2 * n + 1 ∧ cellDist x (z + step e.2) ≤ 2 * n + 1 := by
  obtain ⟨y, hy, he⟩ := mem_biUnion.1 he
  have hy := (mem_filter.1 hy).2
  obtain ⟨j, hj, h⟩ := mem_cellBlock_iff.1 he
  rcases h with h | ⟨i, z, hi, rfl, h⟩
  · exact ⟨y, j, hj, h, by omega, by have := (cellDist_step_le x y e.2).1; omega⟩
  · refine ⟨z, j, hj, h, by have := (cellDist_step_le x z (some i)).2; omega, ?_⟩
    rw [hi]
    omega

theorem NearIso.mapsTo_ball (I : NearIso x x' (2 * n + 2) g g') {e : Bond d M (N * r)}
    (he : e ∈ ball (cellBlock r) cellDist x (2 * n)) :
    bondMap r g e ∈ ball (cellBlock r) cellDist x' (2 * n) := by
  obtain ⟨y, hy, he⟩ := mem_biUnion.1 he
  have hy := (mem_filter.1 hy).2
  refine mem_biUnion.2 ⟨g y, mem_filter.2 ⟨mem_univ _, ?_⟩, I.bondMap_mem (by omega) he⟩
  rw [I.dist y (by omega)]
  exact hy

theorem NearIso.bondMap_left (I : NearIso x x' (2 * n + 2) g g') {e : Bond d M (N * r)}
    (he : e ∈ ball (cellBlock r) cellDist x (2 * n)) : bondMap r g' (bondMap r g e) = e := by
  obtain ⟨z, j, hj, h1, h2, -⟩ := exists_near_of_mem_ball he
  refine Prod.ext ?_ rfl
  change vertexMap r g' (vertexMap r g e.1) = e.1
  rw [h1, I.vertexMap_left hj (by omega)]

theorem NearIso.image_image (I : NearIso x x' (2 * n + 2) g g') {O : Finset (Bond d M (N * r))}
    (hO : O ⊆ ball (cellBlock r) cellDist x (2 * n)) :
    (O.image (bondMap r g)).image (bondMap r g') = O := by
  rw [Finset.image_image]
  refine (image_congr fun e he ↦ ?_).trans image_id
  exact I.bondMap_left (hO he)

theorem NearIso.farBad (I : NearIso x x' (2 * n + 2) g g') {O : Finset (Bond d M (N * r))}
    (hO : O ⊆ ball (cellBlock r) cellDist x (2 * n))
    (h : FarBad (IsBadCell r) CellAdj cellDist x n O) :
    FarBad (IsBadCell r) CellAdj cellDist x' n (O.image (bondMap r g)) := by
  refine h.map I.center (fun y hy ↦ I.dist y (by omega))
    (fun y z hy hz h ↦ I.adj (by omega) (by omega) h) fun y hy h1 h2 ↦ h1 ?_
  have h3 := I.symm.isOpenCell (y := g y) (by rw [I.dist y (by omega)]; omega) h2
  rwa [I.left_inv y (by omega), I.image_image hO] at h3

/-- **The probability of a bad chain is the same** in two places that are isomorphic nearby. -/
theorem badProb_eq_of_nearIso (I : NearIso x x' (2 * n + 2) g g') (G : Type*) [CommGroup G]
    [Finite G] {q α β τ : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (t : ℝ) :
    badProb G d M N r q α β τ t n x = badProb G d M' N' r q α β τ t n x' := by
  classical
  have hS := isSystem_cells d M N r
  have hS' := isSystem_cells d M' N' r
  have hpos : ∀ e, 0 < odds (d := d) (M := M) (T := N * r) q (α * Real.exp t) (β * Real.exp (-t)) τ
    e := odds_pos hq (mul_pos hα (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _)) hτ
  have hpos' : ∀ e, 0 < odds (d := d) (M := M') (T := N' * r) q (α * Real.exp t)
    (β * Real.exp (-t)) τ e := odds_pos hq (mul_pos hα (Real.exp_pos _))
      (mul_pos hβ (Real.exp_pos _)) hτ
  suffices h : freeBox (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds (d := d) (M := M)
      (T := N * r) q (α * Real.exp t) (β * Real.exp (-t)) τ) (ball (cellBlock r) cellDist x (2 * n))
        (fun O ↦ if ¬ FarBad (IsBadCell r) CellAdj cellDist x n O then 1 else 0) =
      freeBox (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds (d := d) (M := M')
        (T := N' * r) q (α * Real.exp t) (β * Real.exp (-t)) τ)
          (ball (cellBlock r) cellDist x' (2 * n))
            (fun O ↦ if ¬ FarBad (IsBadCell r) CellAdj cellDist x' n O then 1 else 0) by
    rw [freeBox, freeBox, mean_not (weight_pos hpos), mean_not (weight_pos hpos')] at h
    rw [badProb, badProb, farProb, farProb, freeBox, freeBox]
    linarith
  rw [freeBox_eq hpos (monotone_not_farBad hS.bad_anti x n) fun O ↦ by
      simp only [← farBad_iff_inter hS.bad_iff (show n ≤ 2 * n by omega) O],
    freeBox_eq hpos' (monotone_not_farBad hS'.bad_anti x' n) fun O ↦ by
      simp only [← farBad_iff_inter hS'.bad_iff (show n ≤ 2 * n by omega) O]]
  refine boxMean_transport (h := bondMap r g) (k := vertexMap r g) ⟨fun e he ↦ I.mapsTo_ball he,
    fun e he e' he' h ↦ ?_, fun e' he' ↦ ⟨bondMap r g' e', I.symm.mapsTo_ball he',
      I.symm.bondMap_left he'⟩⟩ ?_ ?_ ?_ ?_
  · rw [← I.bondMap_left he, ← I.bondMap_left he', h]
  · -- the vertices
    have h1 : ∀ v, (∃ e ∈ ball (cellBlock r) cellDist x (2 * n), v ∈ ends e) →
        vertexMap r g' (vertexMap r g v) = v := fun v ⟨e, he, hv⟩ ↦ by
      obtain ⟨z, j, hj, h1, h2, h3⟩ := exists_near_of_mem_ball he
      rcases mem_ends.1 hv with rfl | rfl
      · rw [h1, I.vertexMap_left hj (by omega)]
      · rw [h1, I.vertexMap_step hj (by omega) (by omega), vertexMap_toVertex g z hj,
          I.symm.vertexMap_step hj (by rw [I.dist z (by omega)]; omega) (by
            rw [← I.add_step z _ (by omega) (by omega), I.dist _ (by omega)]
            omega), vertexMap_toVertex g' _ hj, I.left_inv z (by omega)]
    intro v hv v' hv' h
    rw [← h1 v hv, ← h1 v' hv', h]
  · intro e he v'
    obtain ⟨z, j, hj, h1, h2, h3⟩ := exists_near_of_mem_ball he
    rw [mem_ends]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨e.1, mem_ends.2 (.inl rfl), rfl⟩
      · refine ⟨e.1 + step e.2, mem_ends.2 (.inr rfl), ?_⟩
        change _ = vertexMap r g e.1 + step e.2
        rw [h1, I.vertexMap_step hj (by omega) (by omega)]
    · rintro ⟨v, hv, rfl⟩
      rcases mem_ends.1 hv with rfl | rfl
      · exact .inl rfl
      · refine .inr ?_
        change _ = vertexMap r g e.1 + step e.2
        rw [h1, I.vertexMap_step hj (by omega) (by omega)]
  · intro e _
    rfl
  · intro O hO
    have h1 : FarBad (IsBadCell r) CellAdj cellDist x n O ↔
        FarBad (IsBadCell r) CellAdj cellDist x' n (O.image (bondMap r g)) := by
      refine ⟨I.farBad hO, fun h ↦ ?_⟩
      have h2 := I.symm.farBad (fun e' he' ↦ ?_) h
      · rwa [I.image_image hO] at h2
      · obtain ⟨e, he, rfl⟩ := mem_image.1 he'
        exact I.mapsTo_ball (hO he)
    simp only [h1]

end Main

/-! ### Translations, and tori of different sizes -/

theorem cellDist_add (x y u : Vertex d M N) : cellDist (x + u) (y + u) = cellDist x y := by
  simp only [cellDist, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_right_eq_sub]

/-- **All cells of a torus are equivalent.** -/
theorem badProb_eq (G : Type*) [CommGroup G] [Finite G] {q α β τ : ℝ} (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 < τ) (t : ℝ) (n : ℕ) (x x' : Vertex d M N) :
    badProb G d M N r q α β τ t n x = badProb G d M N r q α β τ t n x' := by
  have key : ∀ x x' : Vertex d M N, ∀ y, cellDist x' (y + (x' - x)) = cellDist x y :=
    fun x x' y ↦ by
      have h := cellDist_add x y (x' - x)
      rwa [add_sub_cancel] at h
  refine badProb_eq_of_nearIso (g := fun y ↦ y + (x' - x)) (g' := fun y ↦ y + (x - x')) ?_ G hq hα
    hβ hτ t
  exact ⟨add_sub_cancel _ _, add_sub_cancel _ _, fun y _ ↦ key x x' y, fun y _ ↦ key x' x y,
    fun y k _ _ ↦ add_right_comm _ _ _, fun y k _ _ ↦ add_right_comm _ _ _,
    fun y _ ↦ by rw [add_assoc]; simp, fun y _ ↦ by rw [add_assoc]; simp⟩

/-- Read a coordinate near `c` as one near `c'`, on another circle. -/
def lift1 {A A' : ℕ} (c : ZMod A) (c' : ZMod A') (a : ZMod A) : ZMod A' :=
  c' + ((a - c).valMinAbs : ℤ)

section Lift

variable {A A' R : ℕ} [NeZero A] [NeZero A'] {c a : ZMod A} {c' : ZMod A'}

theorem valMinAbs_lift1 (hA' : 2 * R < A') (h : (c - a).valMinAbs.natAbs ≤ R) :
    (lift1 c c' a - c').valMinAbs = (a - c).valMinAbs := by
  rw [natAbs_valMinAbs_sub_comm] at h
  rw [lift1, add_sub_cancel_left, ZMod.valMinAbs_spec]
  exact ⟨rfl, by omega, by omega⟩

theorem lift1_lift1 (hA' : 2 * R < A') (h : (c - a).valMinAbs.natAbs ≤ R) :
    lift1 c' c (lift1 c c' a) = a := by
  rw [lift1, valMinAbs_lift1 hA' h, ZMod.coe_valMinAbs, add_sub_cancel]

theorem lift1_add_one (hA : 2 * R + 1 < A) (h : (c - a).valMinAbs.natAbs ≤ R) :
    lift1 c c' (a + 1) = lift1 c c' a + 1 := by
  rw [natAbs_valMinAbs_sub_comm] at h
  have h1 : (a + 1 - c).valMinAbs = (a - c).valMinAbs + 1 := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨?_, by omega, by omega⟩
    rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one]
    ring
  rw [lift1, lift1, h1]
  push_cast
  ring

end Lift

/-- Read a cell near `x` as one near `x'`, on another torus. -/
def liftCell (x : Vertex d M N) (x' : Vertex d M' N') (y : Vertex d M N) : Vertex d M' N' :=
  (fun i ↦ lift1 (x.1 i) (x'.1 i) (y.1 i), lift1 x.2 x'.2 y.2)

theorem liftCell_self (x : Vertex d M N) (x' : Vertex d M' N') : liftCell x x' x = x' :=
  Prod.ext (funext fun i ↦ by simp [liftCell, lift1]) (by simp [liftCell, lift1])

theorem cellDist_liftCell {x : Vertex d M N} {x' : Vertex d M' N'} {R : ℕ} (hM : 2 * R < M')
    (hN : 2 * R < N') {y : Vertex d M N} (h : cellDist x y ≤ R) :
    cellDist x' (liftCell x x' y) = cellDist x y := by
  obtain ⟨h1, h2⟩ := cellDist_le_iff.1 h
  rw [cellDist, cellDist]
  congr 1
  · refine sup_congr rfl fun i _ ↦ ?_
    rw [natAbs_valMinAbs_sub_comm, liftCell, valMinAbs_lift1 hM (h1 i), natAbs_valMinAbs_sub_comm]
  · rw [natAbs_valMinAbs_sub_comm, liftCell, valMinAbs_lift1 hN h2, natAbs_valMinAbs_sub_comm]

theorem liftCell_step {x : Vertex d M N} {x' : Vertex d M' N'} {R : ℕ} (hM : 2 * R + 1 < M)
    (hN : 2 * R + 1 < N) {y : Vertex d M N} (h : cellDist x y ≤ R) (k : Option (Fin d)) :
    liftCell x x' (y + step k) = liftCell x x' y + step k := by
  obtain ⟨h1, h2⟩ := cellDist_le_iff.1 h
  cases k with
  | none =>
    refine Prod.ext (funext fun i ↦ by simp [liftCell, step]) ?_
    exact lift1_add_one hN h2
  | some i =>
    refine Prod.ext (funext fun i' ↦ ?_) (by simp [liftCell, step])
    by_cases hi : i' = i
    · subst hi
      simpa [liftCell, step] using lift1_add_one hM (h1 i')
    · simp [liftCell, step, hi]

theorem liftCell_liftCell {x : Vertex d M N} {x' : Vertex d M' N'} {R : ℕ} (hM : 2 * R < M')
    (hN : 2 * R < N') {y : Vertex d M N} (h : cellDist x y ≤ R) :
    liftCell x' x (liftCell x x' y) = y := by
  obtain ⟨h1, h2⟩ := cellDist_le_iff.1 h
  exact Prod.ext (funext fun i ↦ lift1_lift1 hM (h1 i)) (lift1_lift1 hN h2)

/-- **The size of the torus does not matter.** -/
theorem badProb_eq_of_large (G : Type*) [CommGroup G] [Finite G] {q α β τ : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (t : ℝ) {n : ℕ} (hM : 4 * n + 6 ≤ M)
    (hN : 4 * n + 6 ≤ N) (hM' : 4 * n + 6 ≤ M') (hN' : 4 * n + 6 ≤ N') (x : Vertex d M N)
    (x' : Vertex d M' N') : badProb G d M N r q α β τ t n x = badProb G d M' N' r q α β τ t n x' :=
  badProb_eq_of_nearIso (g := liftCell x x') (g' := liftCell x' x)
    ⟨liftCell_self x x', liftCell_self x' x, fun y h ↦ cellDist_liftCell (by omega) (by omega) h,
      fun y h ↦ cellDist_liftCell (by omega) (by omega) h,
      fun y k h _ ↦ liftCell_step (by omega) (by omega) h k,
      fun y k h _ ↦ liftCell_step (by omega) (by omega) h k,
      fun y h ↦ liftCell_liftCell (by omega) (by omega) h,
      fun y h ↦ liftCell_liftCell (by omega) (by omega) h⟩ G hq hα hβ hτ t

end LGT.SpaceTime

end
