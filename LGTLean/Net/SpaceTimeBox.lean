/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterBoundary
import LGTLean.Net.SpaceTimeTorus

/-!
# Boxes in tori in space and time

The random clusters on tori in space and time (`LGTLean/Net/SpaceTimeTorus.lean`) with `τ` time
steps in a unit of time. If the spins with a distance of at least `R` from a vertex `x` are equal to
each other, then what happens near `x` does not depend on the torus, if this is large compared
with `R`: the vertices at a distance less than `R` are a box of `ℤ^d × ℤ`, and the others are one
vertex.

* `LGT.SpaceTime.isCollapse_box`: this box, `LGT.SpaceTime.BoxVertex` and `LGT.SpaceTime.BoxBond`.
* `LGT.SpaceTime.radiusProb_eq_of_isLarge`: **the probability of a connection to the distance `n`
  with a wired boundary at `2n` is the same for all large tori.**
* `LGT.SpaceTime.joinedProb_le`: the probabilities that the ends of a bond are joined to each other,
  in two large tori without a wired boundary, differ by at most twice this number.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d : ℕ}

/-! ### The box -/

/-- The points of space and time. -/
abbrev Point (d : ℕ) := (Fin d → ℤ) × ℤ

/-- The length, with `τ` steps in a unit of time. -/
def pointLen (τ : ℝ) (z : Point d) : ℝ :=
  max ((univ.sup fun i ↦ (z.1 i).natAbs : ℕ) : ℝ) ((z.2.natAbs : ℝ) / τ)

/-- The step in a direction. -/
def pointStep : Option (Fin d) → Point d
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

theorem natAbs_le_of_pointLen_lt {τ R : ℝ} {z : Point d} (h : pointLen τ z < R) (i : Fin d) :
    ((z.1 i).natAbs : ℝ) < R :=
  lt_of_le_of_lt (Nat.cast_le.2 (le_sup (f := fun i ↦ (z.1 i).natAbs) (mem_univ i)))
    ((le_max_left _ _).trans_lt h)

theorem natAbs_time_lt {τ R : ℝ} (hτ : 0 < τ) {z : Point d} (h : pointLen τ z < R) :
    (z.2.natAbs : ℝ) < R * τ := (div_lt_iff₀ hτ).1 ((le_max_right _ _).trans_lt h)

/-- The points of the box. -/
abbrev BoxPoint (d : ℕ) (τ R : ℝ) := {z : Point d // pointLen τ z < R}

theorem finite_boxPoint {τ : ℝ} (hτ : 0 < τ) (R : ℝ) : Finite (BoxPoint d τ R) := by
  have h1 : Set.Finite (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-⌈R⌉) ⌈R⌉) ×ˢ
      Set.Icc (-⌈R * τ⌉) ⌈R * τ⌉) :=
    (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have h2 : ∀ (k : ℤ) (r : ℝ), (k.natAbs : ℝ) < r → k ∈ Set.Icc (-⌈r⌉) ⌈r⌉ := fun k r h ↦ by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_lt] at h
    have h3 := Int.le_ceil r
    constructor
    · exact_mod_cast (show (-(⌈r⌉ : ℝ)) ≤ k by linarith)
    · exact_mod_cast (show (k : ℝ) ≤ ⌈r⌉ by linarith)
  refine (h1.subset fun z hz ↦ ?_ : Set.Finite {z : Point d | pointLen τ z < R})
  exact ⟨fun i _ ↦ h2 _ _ (natAbs_le_of_pointLen_lt hz i), h2 _ _ (natAbs_time_lt hτ hz)⟩

/-- The box with one vertex for the outside. -/
abbrev BoxVertex (d : ℕ) (τ R : ℝ) := Option (BoxPoint d τ R)

/-- The bonds that touch the box. -/
abbrev BoxBond (d : ℕ) (τ R : ℝ) :=
  {e : Point d × Option (Fin d) // pointLen τ e.1 < R ∨ pointLen τ (e.1 + pointStep e.2) < R}

theorem finite_boxBond {τ : ℝ} (hτ : 0 < τ) (R : ℝ) : Finite (BoxBond d τ R) := by
  have h1 : Set.Finite {z : Point d | pointLen τ z < R} := finite_boxPoint hτ R
  have h2 : ∀ o : Option (Fin d), Set.Finite {z : Point d | pointLen τ (z + pointStep o) < R} :=
    fun o ↦ h1.preimage (add_left_injective (pointStep o)).injOn
  refine (Set.Finite.subset (s := ⋃ o, ({z : Point d | pointLen τ z < R} ∪
    {z : Point d | pointLen τ (z + pointStep o) < R}) ×ˢ {o}) ?_ ?_ :
      Set.Finite {e : Point d × Option (Fin d) | pointLen τ e.1 < R ∨
        pointLen τ (e.1 + pointStep e.2) < R})
  · exact Set.finite_iUnion fun o ↦ (h1.union (h2 o)).prod (Set.finite_singleton o)
  · exact fun e he ↦ Set.mem_iUnion.2 ⟨e.2, he, rfl⟩

open scoped Classical in
/-- The vertex of the box for a point. -/
def collapse (τ R : ℝ) (z : Point d) : BoxVertex d τ R :=
  if h : pointLen τ z < R then some ⟨z, h⟩ else none

theorem collapse_of_lt {τ R : ℝ} {z : Point d} (h : pointLen τ z < R) :
    collapse τ R z = some ⟨z, h⟩ := dite_eq_left h

theorem collapse_of_not_lt {τ R : ℝ} {z : Point d} (h : ¬pointLen τ z < R) :
    collapse τ R z = none := dite_eq_right h

open scoped Classical in
/-- The ends of a bond of the box. -/
def boxEnds (τ R : ℝ) (e : BoxBond d τ R) : Finset (BoxVertex d τ R) :=
  {collapse τ R e.val.1, collapse τ R (e.val.1 + pointStep e.val.2)}

/-! ### The box in a torus -/

section Torus

variable {M T : ℕ}

/-- The point as a vertex of the torus. -/
def toTorus (z : Point d) : Vertex d M T := (fun i ↦ (z.1 i : ZMod M), (z.2 : ZMod T))

/-- The point next to zero for a vertex of the torus. -/
def ofTorus (v : Vertex d M T) : Point d := (fun i ↦ (v.1 i).valMinAbs, v.2.valMinAbs)

theorem toTorus_ofTorus (v : Vertex d M T) : toTorus (ofTorus v) = v :=
  Prod.ext (funext fun _ ↦ ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)

theorem ofTorus_injective : Function.Injective (ofTorus : Vertex d M T → Point d) :=
  Function.LeftInverse.injective toTorus_ofTorus

theorem toTorus_add (z z' : Point d) :
    (toTorus (z + z') : Vertex d M T) = toTorus z + toTorus z' :=
  Prod.ext (funext fun _ ↦ Int.cast_add _ _) (Int.cast_add _ _)

theorem toTorus_pointStep (o : Option (Fin d)) :
    (toTorus (pointStep o) : Vertex d M T) = step o := by
  cases o with
  | none => exact Prod.ext (funext fun _ ↦ Int.cast_zero) Int.cast_one
  | some i =>
    refine Prod.ext (funext fun j ↦ ?_) Int.cast_zero
    by_cases h : j = i
    · subst h
      simp [toTorus, pointStep, step]
    · simp [toTorus, pointStep, step, h]

theorem pointLen_ofTorus (τ : ℝ) (v : Vertex d M T) : pointLen τ (ofTorus v) = len τ v := rfl

/-- The torus is large compared with the box. -/
structure IsLarge (M T : ℕ) (τ R : ℝ) : Prop where
  space : 2 * (R + 1) < M
  time : 2 * (R * τ + 1) < T

/-- Points in the box or next to it. -/
def IsNear (τ R : ℝ) (z : Point d) : Prop :=
  (∀ i, ((z.1 i).natAbs : ℝ) < R + 1) ∧ (z.2.natAbs : ℝ) < R * τ + 1

theorem isNear_of_lt {τ R : ℝ} (hτ : 0 < τ) {z : Point d} (h : pointLen τ z < R) : IsNear τ R z :=
  ⟨fun i ↦ (natAbs_le_of_pointLen_lt h i).trans (lt_add_one R),
    (natAbs_time_lt hτ h).trans (lt_add_one _)⟩

theorem isNear_of_near {τ R : ℝ} (hτ : 0 < τ) {z z' : Point d} (h : pointLen τ z < R)
    (h1 : ∀ i, (z'.1 i - z.1 i).natAbs ≤ 1) (h2 : (z'.2 - z.2).natAbs ≤ 1) : IsNear τ R z' := by
  have key : ∀ (a b : ℤ) (r : ℝ), (a - b).natAbs ≤ 1 → (b.natAbs : ℝ) < r →
      (a.natAbs : ℝ) < r + 1 := fun a b r hb h ↦ by
    have h3 : a.natAbs ≤ b.natAbs + 1 := by omega
    have h4 : (a.natAbs : ℝ) ≤ b.natAbs + 1 := by exact_mod_cast h3
    linarith
  exact ⟨fun i ↦ key _ _ _ (h1 i) (natAbs_le_of_pointLen_lt h i),
    key _ _ _ h2 (natAbs_time_lt hτ h)⟩

theorem natAbs_pointStep_le (o : Option (Fin d)) :
    (∀ i, ((pointStep o).1 i).natAbs ≤ 1) ∧ (pointStep o).2.natAbs ≤ 1 := by
  cases o with
  | none => simp [pointStep]
  | some j =>
    refine ⟨fun i ↦ ?_, by simp [pointStep]⟩
    by_cases hj : i = j
    · subst hj; simp [pointStep]
    · simp [pointStep, hj]

theorem isNear_of_step {τ R : ℝ} (hτ : 0 < τ) {z : Point d} {o : Option (Fin d)}
    (h : pointLen τ (z + pointStep o) < R) : IsNear τ R z := by
  obtain ⟨h1, h2⟩ := natAbs_pointStep_le o
  refine isNear_of_near hτ h (fun i ↦ ?_) ?_
  · rw [Prod.fst_add, Pi.add_apply, sub_add_cancel_left, Int.natAbs_neg]
    exact h1 i
  · rw [Prod.snd_add, sub_add_cancel_left, Int.natAbs_neg]
    exact h2

theorem isNear_add_step {τ R : ℝ} (hτ : 0 < τ) {z : Point d} {o : Option (Fin d)}
    (h : pointLen τ z < R) : IsNear τ R (z + pointStep o) := by
  obtain ⟨h1, h2⟩ := natAbs_pointStep_le o
  refine isNear_of_near hτ h (fun i ↦ ?_) ?_
  · rw [Prod.fst_add, Pi.add_apply, add_sub_cancel_left]
    exact h1 i
  · rw [Prod.snd_add, add_sub_cancel_left]
    exact h2

theorem ofTorus_toTorus [NeZero M] [NeZero T] {τ R : ℝ} (hL : IsLarge M T τ R) {z : Point d}
    (h : IsNear τ R z) : ofTorus (toTorus z : Vertex d M T) = z := by
  have key : ∀ (N : ℕ) [NeZero N] (a : ℤ) (r : ℝ), 2 * r < N → (a.natAbs : ℝ) < r →
      ((a : ZMod N)).valMinAbs = a := fun N _ a r hr ha ↦ by
    have h1 : 2 * a.natAbs < N := by exact_mod_cast (show (2 : ℝ) * a.natAbs < N by linarith)
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> omega
  exact Prod.ext (funext fun i ↦ key M _ _ hL.space (h.1 i)) (key T _ _ hL.time h.2)

variable [NeZero M] [NeZero T]

/-- The map of the torus onto the box around `x`. -/
def boxMap (τ R : ℝ) (x v : Vertex d M T) : BoxVertex d τ R := collapse τ R (ofTorus (v - x))

theorem isNear_boxBond {τ R : ℝ} (hτ : 0 < τ) (e : BoxBond d τ R) :
    IsNear τ R e.val.1 := e.property.elim (isNear_of_lt hτ) (isNear_of_step hτ)

/-- The bonds of the box as bonds of the torus. -/
def boxEmb {τ R : ℝ} (hτ : 0 < τ) (hL : IsLarge M T τ R) (x : Vertex d M T) :
    BoxBond d τ R ↪ Bond d M T where
  toFun e := (toTorus e.val.1 + x, e.val.2)
  inj' e e' h := by
    have h1 : (toTorus e.val.1 : Vertex d M T) = toTorus e'.val.1 :=
      add_right_cancel (congrArg Prod.fst h)
    have h2 := congrArg ofTorus h1
    rw [ofTorus_toTorus hL (isNear_boxBond hτ e), ofTorus_toTorus hL (isNear_boxBond hτ e')] at h2
    have h3 : e.val.2 = e'.val.2 := congrArg (fun e : Bond d M T ↦ e.2) h
    exact Subtype.ext (Prod.ext h2 h3)

theorem boxMap_eq_none {τ : ℝ} {k : ℕ} {x v : Vertex d M T} :
    boxMap τ k x v = none ↔ v ∈ far (dist τ) x k := by
  rw [mem_far, dist_comm, dist, ← pointLen_ofTorus, boxMap]
  by_cases h : pointLen τ (ofTorus (v - x)) < k
  · rw [collapse_of_lt h]
    simpa using h
  · rw [collapse_of_not_lt h]
    simpa using h

theorem boxMap_add {τ R : ℝ} (hL : IsLarge M T τ R) (x : Vertex d M T) {z : Point d}
    (h : IsNear τ R z) : boxMap τ R x (toTorus z + x) = collapse τ R z := by
  rw [boxMap, add_sub_cancel_right, ofTorus_toTorus hL h]

theorem exists_mem_far {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hL : IsLarge M T τ k) (x : Vertex d M T) :
    ∃ v, v ∈ far (dist τ) x k := by
  refine ⟨(0, (⌈k * τ⌉₊ : ZMod T)) + x, ?_⟩
  rw [mem_far, dist_comm, dist, add_sub_cancel_right, len]
  refine le_max_of_le_right ?_
  have h1 : ((⌈k * τ⌉₊ : ℕ) : ℝ) < k * τ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * ⌈k * τ⌉₊ ≤ T := by
    have := hL.time
    exact_mod_cast (show (2 : ℝ) * ⌈k * τ⌉₊ ≤ T by linarith)
  rw [natAbs_valMinAbs_natCast_le _ h2, le_div_iff₀ hτ]
  exact Nat.le_ceil _

section Collapse

variable {τ : ℝ} {k : ℕ} [Fintype (BoxVertex d τ k)] [Fintype (BoxBond d τ k)]
  [DecidableEq (BoxBond d τ k)]

/-- **The torus with a wired set outside of a box is the box with one more vertex.** -/
theorem isCollapse_box (hτ : 0 < τ) (hL : IsLarge M T τ k) (x : Vertex d M T) :
    IsCollapse ends (far (dist τ) x k) (boxEnds τ k) (boxMap τ k x) (boxEmb hτ hL x) where
  surj u := by
    rcases u with - | ⟨z, hz⟩
    · obtain ⟨v, hv⟩ := exists_mem_far hτ hL x
      exact ⟨v, boxMap_eq_none.2 hv⟩
    · exact ⟨toTorus z + x, (boxMap_add hL x (isNear_of_lt hτ hz)).trans (collapse_of_lt hz)⟩
  eq_iff v w := by
    constructor
    · intro h
      by_cases hv : boxMap τ k x v = none
      · exact .inr ⟨boxMap_eq_none.1 hv, boxMap_eq_none.1 (h ▸ hv)⟩
      · have h1 : pointLen τ (ofTorus (v - x)) < k := by
          by_contra h2
          exact hv (collapse_of_not_lt h2)
        have h2 : pointLen τ (ofTorus (w - x)) < k := by
          by_contra h2
          exact hv (h.trans (collapse_of_not_lt h2))
        rw [boxMap, boxMap, collapse_of_lt h1, collapse_of_lt h2] at h
        exact .inl (sub_left_injective
          (ofTorus_injective (congrArg Subtype.val (Option.some_injective _ h))))
    · rintro (rfl | ⟨hv, hw⟩)
      · rfl
      · rw [boxMap_eq_none.2 hv, boxMap_eq_none.2 hw]
  mem_iff e u := by
    have h0 := isNear_boxBond hτ e
    have h1 : boxMap τ k x (toTorus e.val.1 + x + step e.val.2) =
        collapse τ k (e.val.1 + pointStep e.val.2) := by
      rw [← toTorus_pointStep, add_right_comm, ← toTorus_add]
      exact boxMap_add hL x (e.property.elim (isNear_add_step hτ) (isNear_of_lt hτ))
    simp only [boxEnds, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, mem_ends.2 (.inl rfl), boxMap_add hL x h0⟩
      · exact ⟨_, mem_ends.2 (.inr rfl), h1⟩
    · rintro ⟨v, hv, rfl⟩
      rcases mem_ends.1 hv with rfl | rfl
      · exact .inl (boxMap_add hL x h0)
      · exact .inr h1
  inside e h := by
    have key : ∀ z : Point d, toTorus z + x = e.1 →
        ¬(pointLen τ z < k ∨ pointLen τ (z + pointStep e.2) < k) := fun z hz h' ↦
      h ⟨(z, e.2), h'⟩ (Prod.ext hz rfl)
    intro v hv
    rw [← boxMap_eq_none]
    refine collapse_of_not_lt fun h1 ↦ ?_
    rcases mem_ends.1 hv with rfl | rfl
    · exact key (ofTorus (e.1 - x)) (by rw [toTorus_ofTorus, sub_add_cancel]) (.inl h1)
    · refine key (ofTorus (e.1 + step e.2 - x) - pointStep e.2) ?_ (.inr ?_)
      · have h2 : (toTorus (ofTorus (e.1 + step e.2 - x) - pointStep e.2) : Vertex d M T) +
            step e.2 = e.1 + step e.2 - x := by
          rw [← toTorus_pointStep, ← toTorus_add, sub_add_cancel, toTorus_ofTorus]
        rw [← add_right_cancel_iff (a := step e.2), add_right_comm, h2, sub_add_cancel]
      · rwa [sub_add_cancel]

open scoped Classical in
/-- The vertices of the box with a distance of at least `n`, and the outside. -/
def boxFar (d : ℕ) (τ : ℝ) (k n : ℕ) [Fintype (BoxVertex d τ k)] : Finset (BoxVertex d τ k) :=
  univ.filter fun u ↦ ∀ z ∈ u, (n : ℝ) ≤ pointLen τ z.val

theorem image_far [DecidableEq (BoxVertex d τ k)] (hτ : 0 < τ) (hL : IsLarge M T τ k)
    (x : Vertex d M T) {n : ℕ} (hn : n ≤ k) :
    (far (dist τ) x n).image (boxMap τ k x) = boxFar d τ k n := by
  ext u
  rw [mem_image, boxFar, mem_filter]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨mem_univ _, fun z hz ↦ ?_⟩
    rw [mem_far, dist_comm, dist, ← pointLen_ofTorus] at hv
    by_cases h : pointLen τ (ofTorus (v - x)) < k
    · rw [boxMap, collapse_of_lt h] at hz
      cases hz
      exact hv
    · rw [boxMap, collapse_of_not_lt h] at hz
      cases hz
  · rintro ⟨-, h⟩
    rcases u with - | ⟨z, hz⟩
    · obtain ⟨v, hv⟩ := exists_mem_far hτ hL x
      exact ⟨v, far_anti x hn hv, boxMap_eq_none.2 hv⟩
    · refine ⟨toTorus z + x, ?_, (boxMap_add hL x (isNear_of_lt hτ hz)).trans
        (collapse_of_lt hz)⟩
      rw [mem_far, dist_comm, dist, add_sub_cancel_right, ← pointLen_ofTorus,
        ofTorus_toTorus hL (isNear_of_lt hτ hz)]
      exact h ⟨z, hz⟩ rfl

end Collapse

variable {G : Type*} [CommGroup G] [Finite G] {q α β τ : ℝ}

open scoped Classical in
/-- **The probability of a connection to the distance `n`**, on the box with one vertex for the
outside. -/
theorem radiusProb_eq_box (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) {n : ℕ}
    [Fintype (BoxVertex d τ (2 * n : ℕ))] [Fintype (BoxBond d τ (2 * n : ℕ))]
    [DecidableEq (BoxBond d τ (2 * n : ℕ))] (hL : IsLarge M T τ (2 * n : ℕ)) (x : Vertex d M T) :
    radiusProb G ends (dist τ) (odds q α β τ) n x =
      mean (clusterWeight G (boxEnds τ (2 * n : ℕ))
        (fun e : BoxBond d τ (2 * n : ℕ) ↦ if e.val.2 = none then q * τ / β else α / τ) ∅)
          fun O ↦ if Reach (boxEnds τ (2 * n : ℕ)) O (boxFar d τ (2 * n) n)
            (collapse τ (2 * n : ℕ) 0) then 1 else 0 := by
  have H := isCollapse_box hτ hL x
  refine Eq.trans ?_ (H.mean_eq (G := G) (a := odds q α β τ) (odds_pos hq hα hβ hτ) _)
  rw [radiusProb]
  congr 1
  funext O
  have h1 := H.reach_iff (O := O) (b := far (dist τ) x n) (far_anti x (by omega)) x
  rw [image_far hτ hL x (by omega)] at h1
  have h2 : boxMap τ (2 * n : ℕ) x x = collapse τ (2 * n : ℕ) 0 := by
    rw [boxMap, sub_self]
    congr 1
    exact Prod.ext (funext fun _ ↦ ZMod.valMinAbs_zero _) (ZMod.valMinAbs_zero _)
  rw [h2] at h1
  exact ite_congr (propext h1.symm) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The probability of a connection to the distance `n`** is the same in all large tori. -/
theorem radiusProb_eq_of_isLarge {M' T' : ℕ} [NeZero M'] [NeZero T'] (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 < τ) {n : ℕ} (hL : IsLarge M T τ (2 * n : ℕ))
    (hL' : IsLarge M' T' τ (2 * n : ℕ)) (x : Vertex d M T) (x' : Vertex d M' T') :
    radiusProb G ends (dist τ) (odds q α β τ) n x =
      radiusProb G ends (dist τ) (odds q α β τ) n x' := by
  classical
  have := finite_boxPoint (d := d) hτ (2 * n : ℕ)
  have := finite_boxBond (d := d) hτ (2 * n : ℕ)
  let _ : Fintype (BoxVertex d τ (2 * n : ℕ)) := Fintype.ofFinite _
  let _ : Fintype (BoxBond d τ (2 * n : ℕ)) := Fintype.ofFinite _
  rw [radiusProb_eq_box hq hα hβ hτ hL x, radiusProb_eq_box hq hα hβ hτ hL' x']

open scoped Classical in
/-- The probability that `x` and its neighbour in the direction `o` are joined to each other,
without a wired boundary. -/
def joinedProb (G : Type*) [CommGroup G] [Finite G] (d M T : ℕ) [NeZero M] [NeZero T]
    (q α β τ : ℝ) (o : Option (Fin d)) (x : Vertex d M T) : ℝ :=
  mean (clusterWeight G ends (odds q α β τ) ∅) fun O ↦
    if Reach ends O {x} (x + step o) then 1 else 0

theorem reach_symm {V E : Type*} {S : E → Finset V} {O : Finset E} {x v : V}
    (h : Reach S O {x} v) {b : Finset V} (hv : Reach S O b v) : Reach S O b x := by
  induction h with
  | start h => rwa [← mem_singleton.1 h]
  | step _ he hu hw ih => exact ih (hv.step he hw hu)

/-- **The neighbours of a vertex** are joined with nearly the same probability in all large tori. -/
theorem joinedProb_le {M' T' : ℕ} [NeZero M'] [NeZero T'] (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) (hL : IsLarge M T τ (2 * n : ℕ))
    (hL' : IsLarge M' T' τ (2 * n : ℕ)) (o : Option (Fin d)) (x : Vertex d M T)
    (x' : Vertex d M' T') : joinedProb G d M' T' q α β τ o x' ≤
      joinedProb G d M T q α β τ o x +
        2 * radiusProb G ends (dist τ) (odds q α β τ) n x := by
  classical
  have := finite_boxPoint (d := d) hτ (2 * n : ℕ)
  have := finite_boxBond (d := d) hτ (2 * n : ℕ)
  let _ : Fintype (BoxVertex d τ (2 * n : ℕ)) := Fintype.ofFinite _
  let _ : Fintype (BoxBond d τ (2 * n : ℕ)) := Fintype.ofFinite _
  have h0 : pointLen τ (0 : Point d) < (2 * n : ℕ) := by
    have h1 : pointLen τ (0 : Point d) ≤ 0 := max_le (by simp) (by simp)
    exact h1.trans_lt (Nat.cast_pos.2 (by omega))
  have hmap : ∀ (M T : ℕ) [NeZero M] [NeZero T] (_ : IsLarge M T τ (2 * n : ℕ))
      (x : Vertex d M T), boxMap τ (2 * n : ℕ) x x = collapse τ (2 * n : ℕ) 0 ∧
        boxMap τ (2 * n : ℕ) x (x + step o) = collapse τ (2 * n : ℕ) (pointStep o) :=
    fun M T _ _ hL x ↦ by
      have h1 : (toTorus (0 : Point d) : Vertex d M T) = 0 :=
        Prod.ext (funext fun _ ↦ Int.cast_zero) Int.cast_zero
      have h2 := boxMap_add hL x (isNear_of_lt hτ h0)
      have h3 := boxMap_add hL x (isNear_add_step (o := o) hτ h0)
      rw [h1, zero_add] at h2
      rw [zero_add, toTorus_pointStep, add_comm] at h3
      exact ⟨h2, h3⟩
  set F : Finset (BoxBond d τ (2 * n : ℕ)) → ℝ := fun O ↦
    if Reach (boxEnds τ (2 * n : ℕ)) O {collapse τ (2 * n : ℕ) 0}
      (collapse τ (2 * n : ℕ) (pointStep o)) then 1 else 0 with hF
  set P : ℝ := mean (clusterWeight G (boxEnds τ (2 * n : ℕ))
    (fun e : BoxBond d τ (2 * n : ℕ) ↦ if e.val.2 = none then q * τ / β else α / τ) ∅) F with hP
  -- the first torus
  have H' := isCollapse_box hτ hL' x'
  have h1 : joinedProb G d M' T' q α β τ o x' ≤ P := by
    refine (mean_le_mean (odds_pos hq hα hβ hτ) (empty_subset (far (dist τ) x' (2 * n)))
      (reach_nonneg _ _) (monotone_reach _ _)).trans (le_trans (mean_mono
        (clusterWeight_pos (odds_pos hq hα hβ hτ) _) fun O ↦ ?_)
          (le_of_eq (H'.mean_eq (G := G) (a := odds q α β τ) (odds_pos hq hα hβ hτ) F)))
    have h2 := H'.reach_of_reach (O := O) (x := x') (v := x' + step o)
    rw [(hmap M' T' hL' x').1, (hmap M' T' hL' x').2] at h2
    rw [hF]
    beta_reduce
    split_ifs with h3 h4
    exacts [le_rfl, (h4 (h2 h3)).elim, zero_le_one, le_rfl]
  -- the second torus
  have H := isCollapse_box hτ hL x
  set B := far (dist τ) x (2 * n) with hB
  have hpos := clusterWeight_pos (G := G) (S := ends) (odds_pos (d := d) (M := M) (T := T) hq hα hβ
    hτ) B
  have h2 : P ≤ mean (clusterWeight G ends (odds q α β τ) B)
      (fun O ↦ if Reach ends O {x} (x + step o) then 1 else 0) +
        mean (clusterWeight G ends (odds q α β τ) B) fun O ↦ if Reach ends O B x then 1 else 0 := by
    rw [hP]
    refine (le_of_eq (H.mean_eq (G := G) (a := odds q α β τ)
      (odds_pos hq hα hβ hτ) F).symm).trans ?_
    rw [mean, mean, mean, ← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦ ?_)
      (sum_nonneg fun O _ ↦ (hpos O).le)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hpos O).le
    have h3 := H.reach_or (O := O) (x := x) (v := x + step o)
    rw [(hmap M T hL x).1, (hmap M T hL x).2] at h3
    rw [hF]
    beta_reduce
    by_cases h4 : Reach (boxEnds τ (2 * n : ℕ)) (restrictBonds (boxEmb hτ hL x) O)
      {collapse τ (2 * n : ℕ) 0} (collapse τ (2 * n : ℕ) (pointStep o))
    · rw [ite_eq_left h4]
      rcases h3 h4 with h5 | ⟨w, hw, h5⟩
      · rw [ite_eq_left h5]
        exact le_add_of_nonneg_right (reach_nonneg _ _ _)
      · rw [ite_eq_left (c := Reach ends O B x) (reach_symm h5 (.start hw))]
        exact le_add_of_nonneg_left (reach_nonneg _ _ _)
    · rw [ite_eq_right h4]
      exact add_nonneg (reach_nonneg _ _ _) (reach_nonneg _ _ _)
  -- the wired boundary
  have h3 := mean_wired_sub_le (G := G) (S := ends) (B := B)
    (odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ)
    (f := fun O ↦ if Reach ends O {x} (x + step o) then 1 else 0) (reach_nonneg _ _)
    (fun O ↦ by split_ifs <;> norm_num) (monotone_reach _ _) {x} fun O h ↦ by
      have h4 : ∀ v, Reach ends O {x} v → Reach ends (O \ touching ends B O) {x} v := fun v hv ↦ by
        have h5 : ∀ v, Reach ends O {x} v → ¬Reach ends O B v := fun v hv h6 ↦
          h x (mem_singleton_self x) (reach_symm hv h6)
        induction hv with
        | start hv => exact .start hv
        | @step u w e hr he hu hw ih =>
          refine .step ih (mem_sdiff.2 ⟨he, fun h6 ↦ ?_⟩) hu hw
          obtain ⟨v', hv', h7⟩ := mem_touching.1 h6
          exact h5 u hr (h7.step he hv' hu)
      split_ifs with h5 h6
      exacts [le_rfl, (h6 (h4 _ h5)).elim, zero_le_one, le_rfl]
  have h4 : mean (clusterWeight G ends (odds q α β τ) B)
      (fun O ↦ if Reach ends O B x then 1 else 0) ≤
        radiusProb G ends (dist τ) (odds q α β τ) n x :=
    mean_mono hpos fun O ↦ by
      split_ifs with h5 h6
      exacts [le_rfl, (h6 (Reach.mono_start (far_anti x (by omega)) h5)).elim, zero_le_one, le_rfl]
  have h5 : mean (clusterWeight G ends (odds q α β τ) B)
      (fun O ↦ if ∃ y ∈ ({x} : Finset (Vertex d M T)), Reach ends O B y then 1 else 0) =
        mean (clusterWeight G ends (odds q α β τ) B) fun O ↦ if Reach ends O B x then 1 else 0 := by
    congr 1
    funext O
    simp
  rw [h5] at h3
  unfold joinedProb at h1 ⊢
  linarith

/-- There are tori that are large for a given time step. -/
theorem isLarge_of_le {R : ℝ} {n : ℕ} (hR : R ≤ n) (r : ℕ) {M T : ℕ} (hM : 2 * n + 3 ≤ M)
    (hT : 2 * n * r + 3 ≤ T) : IsLarge M T r R := by
  have h1 : (2 * n + 3 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (2 * n * r + 3 : ℝ) ≤ T := by exact_mod_cast hT
  have h3 := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) r)
  exact ⟨by linarith, by linarith⟩

end Torus

end LGT.SpaceTime

end
