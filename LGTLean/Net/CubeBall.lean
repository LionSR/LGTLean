/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlaquetteInfluence

/-!
# The cubes of a box and the space-time torus

The random clusters of the cubes of a sub-box with a wired surface
(`LGTLean/Net/PlaquetteInfluence.lean`), and those of the quantum Potts model on the space-time
torus with two dimensions of space (`LGTLean/Net/SpaceTimeTorus.lean`). The plaquettes with the
normal direction `τ` are the bonds in time.

* `LGT.CubicCells.isCollapse_cubes`: if the sub-box contains the ball of the radius `2 N` around a
  cube, its graph of cubes with a wired set outside of the ball is the box graph of
  `LGTLean/Net/SpaceTimeBox.lean`.
* `LGT.CubicCells.reach_outer_le`: **so the probability that the cube is joined to the wired surface
  of the sub-box is at most the probability `LGT.HomogeneousClusters.radiusProb` of a connection to
  the distance `N` in any large space-time torus.**
* `LGT.CubicCells.plaq_influence_le_radiusProb` and `LGT.CubicCells.link_influence_le`: **the
  influence of the outside on a plaquette and on a link in the middle of a sub-box**, for any two
  outsides: the probability of a connection to the distance `N` in the Potts model, and the bounds
  for open links in the interior.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open Clusters HomogeneousClusters RandomCluster SpaceTime

variable {n : Fin 3 → ℕ}

/-! ### Coordinates -/

/-- The direction of the lattice for a direction of space-time. -/
def dirOf (τ : Fin 3) : Option (Fin 2) → Fin 3
  | none => τ
  | some i => if i = 0 then τ + 1 else τ + 2

/-- A point of the lattice relative to `c`. -/
def relPoint (τ : Fin 3) (c x : Fin 3 → ℤ) : Point 2 :=
  (fun i ↦ x (dirOf τ (some i)) - c (dirOf τ (some i)), x τ - c τ)

/-- The point of the lattice at a place relative to `c`. -/
def absPoint (τ : Fin 3) (c : Fin 3 → ℤ) (z : Point 2) (j : Fin 3) : ℤ :=
  c j + if j = τ then z.2 else if j = τ + 1 then z.1 0 else z.1 1

theorem relPoint_absPoint (τ : Fin 3) (c : Fin 3 → ℤ) (z : Point 2) :
    relPoint τ c (absPoint τ c z) = z := by
  obtain ⟨h1, h2, h3⟩ := fin_ne τ
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · fin_cases i
    · simp [relPoint, absPoint, dirOf, h1]
    · simp [relPoint, absPoint, dirOf, h2, h3.symm]
  · simp [relPoint, absPoint]

theorem absPoint_relPoint (τ : Fin 3) (c x : Fin 3 → ℤ) : absPoint τ c (relPoint τ c x) = x := by
  obtain ⟨h1, h2, h3⟩ := fin_ne τ
  funext j
  rcases fin_cases_of τ j with rfl | rfl | rfl
  · simp [relPoint, absPoint]
  · simp [relPoint, absPoint, dirOf, h1]
  · simp [relPoint, absPoint, dirOf, h2, h3.symm]

theorem absPoint_add_step (τ : Fin 3) (c : Fin 3 → ℤ) (z : Point 2) (o : Option (Fin 2)) :
    absPoint τ c (z + pointStep o) = absPoint τ c z + unit (dirOf τ o) := by
  obtain ⟨h1, h2, h3⟩ := fin_ne τ
  funext j
  rcases o with - | i
  · rcases fin_cases_of τ j with rfl | rfl | rfl <;>
      simp [absPoint, pointStep, dirOf, unit, h1, h2, h3.symm, add_assoc]
  · fin_cases i <;> rcases fin_cases_of τ j with rfl | rfl | rfl <;>
      simp [absPoint, pointStep, dirOf, unit, h1, h2, h3, h1.symm, h2.symm, h3.symm, add_assoc]

theorem dirOf_surjective (τ : Fin 3) : Function.Surjective (dirOf τ) := fun j ↦ by
  rcases fin_cases_of τ j with rfl | rfl | rfl
  exacts [⟨none, rfl⟩, ⟨some 0, rfl⟩, ⟨some 1, rfl⟩]

theorem dirOf_injective (τ : Fin 3) : Function.Injective (dirOf τ) := by
  revert τ
  decide

theorem dirOf_eq_iff (τ : Fin 3) (o : Option (Fin 2)) : dirOf τ o = τ ↔ o = none :=
  ⟨fun h ↦ dirOf_injective τ (h.trans rfl), fun h ↦ h ▸ rfl⟩

/-! ### The ball -/

/-- The integer point of a cube. -/
def cubePoint (c : BoxCube n) (j : Fin 3) : ℤ := ((c j : ℕ) : ℤ)

/-- The map of the cubes onto the box graph around `c`. -/
def cubeMap (τ : Fin 3) (r R : ℝ) (c : BoxCube n) (v : Option (BoxCube n)) :
    SpaceTime.BoxVertex 2 r R :=
  v.elim none fun v ↦ collapse r R (relPoint τ (cubePoint c) (cubePoint v))

theorem cubeMap_some (τ : Fin 3) (r R : ℝ) (c v : BoxCube n) :
    cubeMap τ r R c (some v) = collapse r R (relPoint τ (cubePoint c) (cubePoint v)) := rfl

/-- The ball of the radius `R`, with `r` steps in a unit of time, and its neighbours are in the
interior of the sub-box. -/
def HasBall (τ : Fin 3) (lo hi : Fin 3 → ℕ) (r N : ℕ) (c : BoxCube n) : Prop :=
  ∀ j, lo j + 2 * N * (if j = τ then r else 1) + 2 ≤ (c j : ℕ) ∧
    (c j : ℕ) + 2 * N * (if j = τ then r else 1) + 3 ≤ hi j

section

variable {τ : Fin 3} {lo hi : Fin 3 → ℕ} {r N : ℕ} {c : BoxCube n}

theorem HasBall.near (hc : HasBall τ lo hi r N c) {z : Point 2} (hz : IsNear r (2 * N : ℕ) z)
    (j : Fin 3) : (lo j : ℤ) + 2 ≤ absPoint τ (cubePoint c) z j ∧
      absPoint τ (cubePoint c) z j + 3 ≤ hi j := by
  obtain ⟨h1, h2, h3⟩ := fin_ne τ
  obtain ⟨hs, ht⟩ := hz
  have hs' : ∀ i, (z.1 i).natAbs ≤ 2 * N := fun i ↦ by
    have := hs i
    have h : (z.1 i).natAbs < 2 * N + 1 := by exact_mod_cast this
    omega
  have ht' : z.2.natAbs ≤ 2 * N * r := by
    have h : z.2.natAbs < 2 * N * r + 1 := by exact_mod_cast ht
    omega
  have h4 := hc j
  have h5 := hs' 0
  have h6 := hs' 1
  simp only [absPoint, cubePoint]
  rcases fin_cases_of τ j with rfl | rfl | rfl
  · simp only [ite_true] at h4 ⊢
    omega
  · simp only [h1, ite_false, ite_true, mul_one] at h4 ⊢
    omega
  · simp only [h2, h3.symm, ite_false, mul_one] at h4 ⊢
    omega

variable (hn : ∀ j, hi j ≤ n j) (hc : HasBall τ lo hi r N c)
include hn hc

theorem HasBall.exists_cube {z : Point 2} (hz : IsNear r (2 * N : ℕ) z) :
    ∃ v : BoxCube n, cubeAt n (absPoint τ (cubePoint c) z) = some v ∧
      cubePoint v = absPoint τ (cubePoint c) z := by
  have h := hc.near hz
  have h1 : ∀ j, 0 ≤ absPoint τ (cubePoint c) z j ∧ absPoint τ (cubePoint c) z j < n j := fun j ↦ by
    have := h j
    have := hn j
    omega
  refine ⟨fun j ↦ ⟨(absPoint τ (cubePoint c) z j).toNat, by have := h1 j; omega⟩,
    dite_eq_left h1, funext fun j ↦ Int.toNat_of_nonneg (h1 j).1⟩

theorem HasBall.exists_bond (e : BoxBond 2 r (2 * N : ℕ)) (hr : (0 : ℝ) < r) :
    ∃ p : BoxPlaq n, p ∈ interiorPlaqs n lo hi ∧ cellPoint p =
      (absPoint τ (cubePoint c) (e.val.1 + pointStep e.val.2), dirOf τ e.val.2) := by
  have h0 := hc.near (isNear_boxBond hr e)
  have h1 := absPoint_add_step τ (cubePoint c) e.val.1 e.val.2
  have hu : ∀ j, unit (dirOf τ e.val.2) j = if j = dirOf τ e.val.2 then 1 else 0 := fun j ↦
    Pi.single_apply _ _ _
  have h2 : ∀ j, (lo j : ℤ) + 2 ≤ absPoint τ (cubePoint c) (e.val.1 + pointStep e.val.2) j ∧
      absPoint τ (cubePoint c) (e.val.1 + pointStep e.val.2) j + 2 ≤ hi j := fun j ↦ by
    have h3 := h0 j
    rw [h1, Pi.add_apply, hu]
    split_ifs <;> omega
  obtain ⟨p, hp⟩ := exists_plaq (n := n) (q := (absPoint τ (cubePoint c)
    (e.val.1 + pointStep e.val.2), dirOf τ e.val.2)) fun j ↦ by
      have h3 := h2 j
      have h4 := hn j
      dsimp only
      split_ifs <;> omega
  refine ⟨p, mem_interiorPlaqs.2 ?_, hp⟩
  have h5 : ∀ j, ((p.val.1 j : ℕ) : ℤ) = absPoint τ (cubePoint c)
      (e.val.1 + pointStep e.val.2) j := fun j ↦ congrFun (congrArg Prod.fst hp) j
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h3 := h2 j
    have h4 := h5 j
    split_ifs <;> omega
  · have h3 := h2 p.val.2
    have h4 := h5 p.val.2
    omega

variable {I : Finset (BoxPlaq n)} (hI : interiorPlaqs n lo hi ⊆ I)
include hI

/-- The bonds of the ball as plaquettes in a set `I` that contains the interior. -/
def ballBond (hr : (0 : ℝ) < r) : BoxBond 2 r (2 * N : ℕ) ↪ I where
  toFun e := ⟨(hc.exists_bond hn e hr).choose, hI (hc.exists_bond hn e hr).choose_spec.1⟩
  inj' e e' h := by
    have h1 := (hc.exists_bond hn e hr).choose_spec.2
    have h2 := (hc.exists_bond hn e' hr).choose_spec.2
    have h0 : (hc.exists_bond hn e hr).choose = (hc.exists_bond hn e' hr).choose :=
      congrArg Subtype.val h
    rw [h0, h2] at h1
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    have h5 : e'.val.2 = e.val.2 := dirOf_injective τ h4
    have h6 := congrArg (relPoint τ (cubePoint c)) h3
    dsimp only at h6
    rw [relPoint_absPoint, relPoint_absPoint, h5] at h6
    exact Subtype.ext (Prod.ext (add_right_cancel h6).symm h5.symm)

theorem cellPoint_ballBond (hr : (0 : ℝ) < r) (e : BoxBond 2 r (2 * N : ℕ)) :
    cellPoint (ballBond hn hc hI hr e).val =
      (absPoint τ (cubePoint c) (e.val.1 + pointStep e.val.2), dirOf τ e.val.2) :=
  (hc.exists_bond hn e hr).choose_spec.2

omit hI in
theorem cubeMap_cubeAt {z : Point 2} (hz : IsNear r (2 * N : ℕ) z) :
    cubeMap τ r (2 * N : ℕ) c (cubeAt n (absPoint τ (cubePoint c) z)) =
      collapse r (2 * N : ℕ) z := by
  obtain ⟨v, h1, h2⟩ := hc.exists_cube hn hz
  rw [h1, cubeMap_some, h2, relPoint_absPoint]

open scoped Classical in
/-- **The cubes around `c` and the box graph.** -/
theorem isCollapse_cubes (hr : (0 : ℝ) < r) :
    IsCollapse (fun i : I ↦ plaqEnds i.val)
      (univ.filter fun v ↦ cubeMap τ r (2 * N : ℕ) c v = none) (boxEnds (d := 2) r (2 * N : ℕ))
        (cubeMap τ r (2 * N : ℕ) c) (ballBond hn hc hI hr) where
  surj u := by
    rcases u with - | ⟨z, hz⟩
    · exact ⟨none, rfl⟩
    · exact ⟨_, (cubeMap_cubeAt hn hc (isNear_of_lt hr hz)).trans (collapse_of_lt hz)⟩
  eq_iff v w := by
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_cases hv : cubeMap τ r (2 * N : ℕ) c v = none
      · exact .inr ⟨hv, h ▸ hv⟩
      · refine .inl ?_
        have hw : cubeMap τ r (2 * N : ℕ) c w ≠ none := h ▸ hv
        rcases v with - | v
        · exact (hv rfl).elim
        rcases w with - | w
        · exact (hw rfl).elim
        rw [cubeMap_some] at hv hw h
        rw [cubeMap_some] at h
        have h1 : pointLen r (relPoint τ (cubePoint c) (cubePoint v)) < (2 * N : ℕ) := by
          by_contra g
          exact hv (collapse_of_not_lt g)
        have h2 : pointLen r (relPoint τ (cubePoint c) (cubePoint w)) < (2 * N : ℕ) := by
          by_contra g
          exact hw (collapse_of_not_lt g)
        rw [collapse_of_lt h1, collapse_of_lt h2] at h
        have h3 := congrArg (absPoint τ (cubePoint c)) (congrArg Subtype.val
          (Option.some_injective _ h))
        dsimp only at h3
        rw [absPoint_relPoint, absPoint_relPoint] at h3
        exact congrArg some (funext fun j ↦ Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h3 j)))
    · rintro (rfl | ⟨hv, hw⟩)
      exacts [rfl, hv.trans hw.symm]
  mem_iff e u := by
    have h0 := cellPoint_ballBond hn hc hI hr e
    have h1 : cubeMap τ r (2 * N : ℕ) c (plaqSrc (ballBond hn hc hI hr e).val) =
        collapse r (2 * N : ℕ) e.val.1 := by
      have h2 : plaqSrc (ballBond hn hc hI hr e).val =
          cubeAt n (absPoint τ (cubePoint c) e.val.1) := by
        change cubeAt n ((cellPoint _).1 - unit (cellPoint _).2) = _
        rw [h0, absPoint_add_step, add_sub_cancel_right]
      rw [h2, cubeMap_cubeAt hn hc (isNear_boxBond hr e)]
    have h2 : cubeMap τ r (2 * N : ℕ) c (plaqDst (ballBond hn hc hI hr e).val) =
        collapse r (2 * N : ℕ) (e.val.1 + pointStep e.val.2) := by
      change cubeMap τ r (2 * N : ℕ) c (cubeAt n (cellPoint _).1) = _
      rw [h0, cubeMap_cubeAt hn hc (e.property.elim (isNear_add_step hr) (isNear_of_lt hr))]
    simp only [boxEnds, plaqEnds, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, .inl rfl, h1⟩, ⟨_, .inr rfl, h2⟩]
    · rintro ⟨v, rfl | rfl, rfl⟩
      exacts [.inl h1, .inr h2]
  inside i h := by
    obtain ⟨o, ho⟩ := dirOf_surjective τ i.val.val.2
    -- a plaquette with a cube in the ball is a bond of the ball
    have key : ∀ z : Point 2, absPoint τ (cubePoint c) (z + pointStep o) = (cellPoint i.val).1 →
        ¬(pointLen r z < (2 * N : ℕ) ∨ pointLen r (z + pointStep o) < (2 * N : ℕ)) :=
      fun z hz h' ↦ by
        refine h ⟨(z, o), h'⟩ (Subtype.ext (cellPoint_injective ?_))
        rw [cellPoint_ballBond]
        exact Prod.ext hz ho
    have hz := key (relPoint τ (cubePoint c) (cellPoint i.val).1 - pointStep o) (by
      rw [sub_add_cancel, absPoint_relPoint])
    rw [sub_add_cancel, not_or] at hz
    have h1 : relPoint τ (cubePoint c) (cellPoint i.val).1 - pointStep o =
        relPoint τ (cubePoint c) ((cellPoint i.val).1 - unit i.val.val.2) := by
      have h2 := absPoint_add_step τ (cubePoint c)
        (relPoint τ (cubePoint c) (cellPoint i.val).1 - pointStep o) o
      rw [sub_add_cancel, absPoint_relPoint, ho] at h2
      rw [sub_eq_iff_eq_add.2 h2, relPoint_absPoint]
    intro v hv
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hsome : ∀ x : Fin 3 → ℤ, ¬pointLen r (relPoint τ (cubePoint c) x) < (2 * N : ℕ) →
        cubeMap τ r (2 * N : ℕ) c (cubeAt n x) = none := fun x hx ↦ by
      rcases h3 : cubeAt n x with - | v
      · rfl
      · rw [cubeMap_some, show cubePoint v = x from funext fun j ↦ (cubeAt_eq_some.1 h3 j).symm]
        exact collapse_of_not_lt hx
    simp only [plaqEnds, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hsome _ (h1 ▸ hz.1)
    · exact hsome _ hz.2

omit hn hI in
/-- The surface of the sub-box is outside of the ball. -/
theorem cubeMap_outerCubes (hr : (0 : ℝ) < r) {v : Option (BoxCube n)}
    (hv : v ∈ outerCubes n lo hi) : cubeMap τ r (2 * N : ℕ) c v = none := by
  rcases v with - | v
  · rfl
  refine collapse_of_not_lt fun h ↦ ?_
  have h1 : ∀ j, (lo j : ℤ) + 2 ≤ cubePoint v j ∧ cubePoint v j + 3 ≤ hi j := fun j ↦ by
    have := hc.near (isNear_of_lt hr h) j
    rwa [absPoint_relPoint] at this
  obtain ⟨i, hi', hv⟩ := mem_biUnion.1 hv
  refine mem_compl.1 hi' (mem_interiorPlaqs.2 ?_)
  simp only [plaqEnds, mem_insert, mem_singleton] at hv
  simp only [cubePoint] at h1
  rcases hv with hv | hv
  · have h2 := side_eq_some.1.1 hv.symm
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h3 := h1 j
      have h4 := h2 j
      split_ifs at h4 ⊢ <;> omega
    · have h3 := h1 i.val.2
      have h4 := h2 i.val.2
      rw [ite_eq_left rfl] at h4
      omega
  · have h2 := side_eq_some.2.1 hv.symm
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h3 := h1 j
      have h4 := h2 j
      split_ifs <;> omega
    · have h3 := h1 i.val.2
      have h4 := h2 i.val.2
      omega

open scoped Classical in
/-- **A connection to a wired set `W₀` outside of the ball is at most as probable as one to the
distance `N`** in the space-time torus; `I` are the allowed bonds. The hypothesis `hodds` says that
the dual bonds have the odds of the quantum Potts model with `r` steps in a unit of time. -/
theorem reach_wired_le {B : Type*} [AddCommGroup B] [Finite B] (hr : 0 < r) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {p : BoxPlaq n → ℝ} (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1)
    {W₀ : Finset (Option (BoxCube n))}
    (hW₀ : ∀ v ∈ W₀, cubeMap τ r (2 * N : ℕ) c v = none)
    (hodds : ∀ i ∈ I, Nat.card B * (1 - p i) / p i =
      if i.val.2 = τ then Nat.card B * (r : ℝ) / β else α / r)
    {M T : ℕ} [NeZero M] [NeZero T] (hL : IsLarge M T r (2 * N : ℕ)) (x : Vertex 2 M T) :
    FactorClusters.mean (cubeFactor n B (W₀))
        (SpinClusters.outerValues I
          (fun i ↦ dualProb (Nat.card B) (p i)) ∅)
        (fun ω ↦ if Reach plaqEnds ω (W₀) (some c) then 1 else 0) ≤
      radiusProb (AddChar B ℂ) ends (dist r) (odds (Nat.card B) α β r) N x := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hq : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  have hq0 : (0 : ℝ) < Nat.card B := by linarith
  have := finite_boxPoint (d := 2) hr' (2 * N : ℕ)
  have := finite_boxBond (d := 2) hr' (2 * N : ℕ)
  let _ : Fintype (SpaceTime.BoxVertex 2 r (2 * N : ℕ)) := Fintype.ofFinite _
  let _ : Fintype (BoxBond 2 r (2 * N : ℕ)) := Fintype.ofFinite _
  have H := isCollapse_cubes hn hc hI hr'
  set S₀ : I → Finset (Option (BoxCube n)) := fun i ↦ plaqEnds i.val with hS₀
  set a : I → ℝ := fun i ↦ dualProb (Nat.card B) (p i) / (1 - dualProb (Nat.card B) (p i)) with ha
  set W : Finset (Option (BoxCube n)) :=
    univ.filter fun v ↦ cubeMap τ r (2 * N : ℕ) c v = none with hW
  set b : Finset (Option (BoxCube n)) :=
    univ.filter fun v ↦ cubeMap τ r (2 * N : ℕ) c v ∈ boxFar 2 r (2 * N) N with hb
  have hd1 : ∀ i ∈ I, dualProb (Nat.card B) (p i) < 1 := fun i hi ↦
    dualProb_lt_one hq (hp i hi).1 (hp i hi).2.le
  have ha0 : ∀ i, 0 < a i := fun i ↦ div_pos
    (dualProb_pos hq (hp i i.property).1.le (hp i i.property).2) (sub_pos.2 (hd1 i i.property))
  have hTW : W₀ ⊆ W := fun v hv ↦
    mem_filter.2 ⟨mem_univ v, hW₀ v hv⟩
  have hWb : W ⊆ b := fun v hv ↦ by
    refine mem_filter.2 ⟨mem_univ v, ?_⟩
    rw [(mem_filter.1 hv).2, boxFar, mem_filter]
    exact ⟨mem_univ _, fun z hz ↦ by cases hz⟩
  -- the odds
  have hodds' : (fun e : BoxBond 2 r (2 * N : ℕ) ↦ a (ballBond hn hc hI hr' e)) =
      fun e ↦ if e.val.2 = none then Nat.card B * (r : ℝ) / β else α / r := funext fun e ↦ by
    have h1 := (ballBond hn hc hI hr' e).property
    have h2 : (ballBond hn hc hI hr' e).val.val.2 = dirOf τ e.val.2 :=
      congrArg Prod.snd (cellPoint_ballBond hn hc hI hr' e)
    have h3 := hodds _ h1
    simp only [h2, dirOf_eq_iff] at h3
    rw [← h3]
    have h4 := (hp _ h1).1.ne'
    have h5 := (dualProb_den_pos hq (hp _ h1).1.le (hp _ h1).2.le).ne'
    have h6 : 1 - dualProb (Nat.card B) (p (ballBond hn hc hI hr' e)) =
        p (ballBond hn hc hI hr' e) / (Nat.card B * (1 - p (ballBond hn hc hI hr' e)) +
          p (ballBond hn hc hI hr' e)) := by
      rw [dualProb, eq_div_iff h5, sub_mul, div_mul_cancel₀ _ h5]
      ring
    simp only [ha]
    rw [h6, dualProb, div_div_div_cancel_right₀ h5]
  have hD : comp (fun e : BoxPlaq n ↦ constOn (AddChar B ℂ) (plaqEnds e))
      (constOn (AddChar B ℂ) (W₀)) (∅ : Finset (BoxPlaq n)) =
        constOn (AddChar B ℂ) (W₀) := by ext g; simp [mem_comp]
  rw [cubeFactor, clusterFactor, mean_outerValues_eq_weight (disjoint_empty_left I) hd1, hD]
  simp only [union_empty, reach_map_subtype]
  calc _ ≤ DecisionTree.mean (clusterWeight (AddChar B ℂ) S₀ a (W₀))
        (fun O ↦ if Reach S₀ O b (some c) then 1 else 0) :=
        DecisionTree.mean_mono (clusterWeight_pos ha0 _) fun O ↦ by
          by_cases h : Reach S₀ O (W₀) (some c)
          · rw [ite_eq_left h, ite_eq_left (Reach.mono_start (hTW.trans hWb) h)]
          · rw [ite_eq_right h]
            exact reach_nonneg _ _ _
    _ ≤ DecisionTree.mean (clusterWeight (AddChar B ℂ) S₀ a W)
        (fun O ↦ if Reach S₀ O b (some c) then 1 else 0) :=
        HomogeneousClusters.mean_le_mean ha0 hTW (reach_nonneg _ _) (monotone_reach _ _)
    _ = _ := by
        rw [radiusProb_eq_box hq0 hα hβ hr' hL x, ← hodds', ← H.mean_eq ha0]
        congr 1
        funext O
        have h1 := H.reach_iff (O := O) (b := b) hWb (some c)
        have h2 : b.image (cubeMap τ r (2 * N : ℕ) c) = boxFar 2 r (2 * N) N := by
          ext u
          rw [mem_image]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact (mem_filter.1 hv).2
          · intro hu
            obtain ⟨v, rfl⟩ := H.surj u
            exact ⟨v, mem_filter.2 ⟨mem_univ v, hu⟩, rfl⟩
        have h3 : cubeMap τ r (2 * N : ℕ) c (some c) = collapse r (2 * N : ℕ) 0 := by
          rw [cubeMap_some]
          congr 1
          exact Prod.ext (funext fun _ ↦ sub_self _) (sub_self _)
        rw [h2, h3] at h1
        exact ite_congr (propext h1.symm) (fun _ ↦ rfl) fun _ ↦ rfl

omit hI in
open scoped Classical in
/-- **A connection to the wired surface.** -/
theorem reach_outer_le {B : Type*} [AddCommGroup B] [Finite B] (hr : 0 < r) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {p : BoxPlaq n → ℝ} (hp : ∀ i ∈ interiorPlaqs n lo hi, 0 < p i ∧ p i < 1)
    (hodds : ∀ i ∈ interiorPlaqs n lo hi, Nat.card B * (1 - p i) / p i =
      if i.val.2 = τ then Nat.card B * (r : ℝ) / β else α / r)
    {M T : ℕ} [NeZero M] [NeZero T] (hL : IsLarge M T r (2 * N : ℕ)) (x : Vertex 2 M T) :
    FactorClusters.mean (cubeFactor n B (outerCubes n lo hi))
        (SpinClusters.outerValues (interiorPlaqs n lo hi)
          (fun i ↦ dualProb (Nat.card B) (p i)) ∅)
        (fun ω ↦ if Reach plaqEnds ω (outerCubes n lo hi) (some c) then 1 else 0) ≤
      radiusProb (AddChar B ℂ) ends (dist r) (odds (Nat.card B) α β r) N x :=
  reach_wired_le hn hc subset_rfl hr hα hβ hp
    (fun _ hv ↦ cubeMap_outerCubes hc (Nat.cast_pos.2 hr) hv) hodds hL x

omit hI in
/-- **The influence of the outside on a plaquette, in terms of the space-time torus.** `c` is the
cube below the plaquette `e`. For `0 < a < a_c` the last term decays exponentially in `N`. -/
theorem plaq_influence_le_radiusProb {B : Type*} [AddCommGroup B] [Finite B] (hr : 0 < r) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) (hpI : ∀ i, InnerPlaq lo hi i → 0 < p (.inl i) ∧ p (.inl i) < 1)
    (hodds : ∀ i, InnerPlaq lo hi i → Nat.card B * (1 - p (.inl i)) / p (.inl i) =
      if i.val.2 = τ then Nat.card B * (r : ℝ) / β else α / r)
    {M T : ℕ} [NeZero M] [NeZero T] (hL : IsLarge M T r (2 * N : ℕ)) (x : Vertex 2 M T)
    {e : BoxPlaq n} (he : InnerPlaq lo hi e) (hec : plaqSrc e = some c)
    (η η' : Finset (BoxPlaq n ⊕ BoxLink n)) :
    FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues (innerCells n lo hi)
        (Function.update p (.inl e) 0) η') (FactorClusters.ratio (groupFactor n B) (.inl e)) -
      FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues (innerCells n lo hi)
        (Function.update p (.inl e) 0) η) (FactorClusters.ratio (groupFactor n B) (.inl e)) ≤
      2 * columnBound τ lo hi p + (Nat.card B - 1) *
        radiusProb (AddChar B ℂ) ends (dist r) (odds (Nat.card B) α β r) N x := by
  have hτ : lo τ < hi τ := by have := hc τ; omega
  have hq : (0 : ℝ) ≤ Nat.card B - 1 := sub_nonneg.2 (Nat.one_le_cast.2 Nat.card_pos)
  have h1 := plaq_influence_le (B := B) hτ hn hp hp1 hpI he η η'
  rw [hec] at h1
  refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hq) _)
  exact reach_outer_le hn hc hr hα hβ (p := fun i ↦ p (.inl i))
    (fun i hi' ↦ hpI i (mem_interiorPlaqs.1 hi')) (fun i hi' ↦ hodds i (mem_interiorPlaqs.1 hi'))
      hL x

end

/-- **The influence of the outside on a link.** -/
theorem link_influence_le {τ : Fin 3} {lo hi : Fin 3 → ℕ} (hτ : hi τ ≤ n τ) {B : Type*}
    [AddCommGroup B] [Finite B] {p : BoxPlaq n ⊕ BoxLink n → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) {l : BoxLink n} (hl : InnerLink lo hi l)
    (hl' : ∀ j, lo j < (linkSrc l j : ℕ) ∧ (linkSrc l j : ℕ) < hi j)
    (η η' : Finset (BoxPlaq n ⊕ BoxLink n)) :
    FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues (innerCells n lo hi)
        (Function.update p (.inr l) 0) η') (FactorClusters.ratio (groupFactor n B) (.inr l)) -
      FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues (innerCells n lo hi)
        (Function.update p (.inr l) 0) η) (FactorClusters.ratio (groupFactor n B) (.inr l)) ≤
      2 * (∑ l ∈ innerSpaceLinks τ lo hi, p (.inr l) +
        (∏ e ∈ columnPart τ (linkSrc l) (linkSrc l τ) (hi τ), p e +
          ∏ e ∈ columnPart τ (linkSrc l) (lo τ) (linkSrc l τ), p e)) := by
  classical
  set p' := Function.update p (.inr l) 0 with hp'
  set K := innerCells n lo hi with hK
  have h0 : ∀ x, 0 ≤ p' x := fun x ↦ by
    by_cases h : x = .inr l
    · subst h; simp [hp']
    · rw [hp', Function.update_of_ne h]; exact hp x
  have h1 : ∀ x, p' x ≤ p x := fun x ↦ by
    by_cases h : x = .inr l
    · subst h; simp [hp', hp]
    · rw [hp', Function.update_of_ne h]
  have hq0 := SpinClusters.outerValues_nonneg K h0
  have hq1 := SpinClusters.outerValues_le_one K fun x ↦ (h1 x).trans (hp1 x)
  have hle : ∀ ζ l', InnerLink lo hi l' →
      SpinClusters.outerValues K p' ζ (.inr l') ≤ p (.inr l') := fun ζ l' h ↦ by
    rw [SpinClusters.outerValues, ite_eq_left (mem_innerCells_inr.2 h)]
    exact h1 _
  -- the links of the column are in the interior
  have hcol : ∀ {a b : ℕ}, lo τ ≤ a → b ≤ hi τ → ∀ x ∈ columnPart τ (linkSrc l) a b,
      ∃ l', InnerLink lo hi l' ∧ x = .inr l' := fun {a b} ha hb x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hk
    refine ⟨_, ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩, rfl⟩
    · by_cases hj : j = τ
      · subst hj
        simp only [columnLink, Function.update_self, ite_true]
        omega
      · have := hl' j
        simp only [columnLink, Function.update_of_ne hj, hj, ite_false]
        omega
    · change lo j < (Function.update (linkSrc l) τ _ j : ℕ) ∧
        (Function.update (linkSrc l) τ _ j : ℕ) < hi j
      rw [Function.update_of_ne (show j ≠ τ from hj)]
      exact hl' j
  have key : ∀ ζ, |FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues K p' ζ)
      (FactorClusters.ratio (groupFactor n B) (.inr l)) - (Nat.card B : ℝ)⁻¹| ≤
        ∑ l ∈ innerSpaceLinks τ lo hi, p (.inr l) +
          (∏ e ∈ columnPart τ (linkSrc l) (linkSrc l τ) (hi τ), p e +
            ∏ e ∈ columnPart τ (linkSrc l) (lo τ) (linkSrc l τ), p e) := fun ζ ↦ by
    refine (abs_mean_ratio_link_sub_le (B := B) (τ := τ) hτ (hq0 ζ) (hq1 ζ) hl' ?_).trans
      ((hasOpenHalf_le (linkSrc l) (hq0 ζ) (hq1 ζ)).trans ?_)
    · rw [SpinClusters.outerValues, ite_eq_left (mem_innerCells_inr.2 hl), hp',
        Function.update_self]
    · have h3 : ∀ {a b : ℕ}, lo τ ≤ a → b ≤ hi τ → ∏ e ∈ columnPart τ (linkSrc l) a b,
          SpinClusters.outerValues K p' ζ e ≤ ∏ e ∈ columnPart τ (linkSrc l) a b, p e :=
        fun ha hb ↦ prod_le_prod₀ (fun x _ ↦ hq0 ζ x) fun x hx ↦ by
          obtain ⟨l', h4, rfl⟩ := hcol ha hb x hx
          exact hle ζ l' h4
      exact add_le_add (sum_le_sum fun l' h ↦ hle ζ l' (mem_filter.1 h).2.1)
        (add_le_add (h3 (hl' τ).1.le le_rfl) (h3 le_rfl (hl' τ).2.le))
  have h2 := (abs_le.1 (key η')).2
  have h3 := (abs_le.1 (key η)).1
  linarith

end LGT.CubicCells
