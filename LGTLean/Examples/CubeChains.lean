/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCorner
import LGTLean.Examples.CubeGoodCells
import LGTLean.Net.ChainCount

/-!
# The weight of the chains of bad cells, in every dimension

The theory in two fields of a finite group `G` on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`. Consider
`n + 1 ≤ 3` copies of the histories of events with slabs of the length `2 σ`. A half slab has the
length `σ`. `ok` are the phases that are allowed for good cells.

* `LGT.Hypercubic.OffBound`: the estimate that is used: in the closed histories given cubes in the
  half slabs are all off at most with the part `u ^ n`, `n` the number of these cubes.
* `LGT.Hypercubic.sum_boxes_le`, `LGT.Hypercubic.sum_family_boxes_le`: then the same holds for the
  histories of events, for one copy and for several, up to a factor independent of the length.
* `LGT.Hypercubic.chainBound_cube`: **the estimate `LGT.EventHistory.ChainBound` holds** with the
  rate `g`, if `45 · 7 ^ d · u · e^{7 g σ} ≤ 1`. Each cube in a half slab has at most `45 · 7 ^ d`
  neighbours in a chain, in all copies. There is no condition on the size of the torus.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory Surface MatterVariables ReflectedCells

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d ℓ : ℕ} [NeZero ℓ]
  {ok : Bool → Prop} {n : ℕ}

/-! ### Events and closed histories -/

/-- The histories of events on the torus. -/
abbrev CubeHistory (G : Type*) (d ℓ n : ℕ) : Type _ :=
  EventHistory.History (Link (2 * ℓ) d) (Fin d → ZMod (2 * ℓ)) (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d)
    G G n

/-- A history of events is valid. -/
abbrev IsValid {n : ℕ} (x : CubeHistory G d ℓ n) : Prop :=
  Valid (gaugeLines G (hypercubicTorus (2 * ℓ) d))
    (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)) x

/-- The weight of a history with `n` steps of the length `δ`. -/
def eventWeight (δ a b J h : ℝ) {n : ℕ} (x : CubeHistory G d ℓ n) : ℝ :=
  EventHistory.weight (gaugeLines G (hypercubicTorus (2 * ℓ) d))
    (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d))
    (((twoFieldRates G (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J
      h).factors δ).toFactors n) x

/-- The weight of a closed history for slabs of the length `σ`. -/
def slabWeight (σ a b J h : ℝ) {m r : ℕ} [NeZero m] [NeZero r] (g : Hist G d ℓ m r) : ℝ :=
  histWeight (σ * a / (r * Fintype.card G)) (σ * J / (r * Fintype.card G)) (Real.exp (σ * b / r))
    (Real.exp (σ * h / r)) g

theorem slabWeight_nonneg {σ a b J h : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J) {m r : ℕ}
    [NeZero m] [NeZero r] (g : Hist G d ℓ m r) : 0 ≤ slabWeight σ a b J h g :=
  weight_nonneg (fun u _ _ ↦ byType_nonneg (by positivity) (by positivity) u)
    (byType_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) g

open scoped Classical in
variable (G ℓ) in
/-- **The estimate of cubes that are off**, for closed histories with `2 m` slabs. -/
def OffBound (ok : Bool → Prop) (hd : 2 ≤ d) (σ a b J h u : ℝ) (m r : ℕ) [NeZero m]
    [NeZero r] : Prop :=
  ∀ S : Finset (SpaceTime (Fin d) ℓ m),
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsOff ok hd r (space b) (ReflectedCells.slab g (b none)) then
        slabWeight σ a b J h g else 0) ≤ (∑ g : Hist G d ℓ m r, slabWeight σ a b J h g) * u ^ #S

/-- The constraints of links and matter variables are those of the cubes. -/
theorem holds_iff (c : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d)
    (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    Holds (hypercubicSquares (2 * ℓ) d) c U ↔ (squares (2 * ℓ) d).Sat c U := by
  rcases c with p | e
  · exact ((flat_iff p U).trans (MatterVariables.flatAt_iff _ p U)).symm
  · exact (MatterVariables.aligned_iff e U).symm

/-- The weight of a closed history as a product of matrix elements. -/
theorem prod_expKernel {m r : ℕ} [NeZero m] [NeZero r] (x y β η : ℝ)
    (s : ZMod (2 * m * r) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    ∏ t, expKernel (hypercubicSquares (2 * ℓ) d) x y (Sum.elim (fun _ ↦ β) fun _ ↦ η) (s t)
      (s (t + 1)) = histWeight x y β η fun p ↦ s p.2 p.1 := by
  classical
  set W : (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) → ℝ := fun U ↦
    ∏ c, conFactor (squares (2 * ℓ) d).Sat (byType β η) U c with hW
  have h1 : ∏ t, W (s (t + 1)) = ∏ t, W (s t) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m * r))) fun t ↦ W (s t)
  have h2 : ∀ U U' : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
      expKernel (hypercubicSquares (2 * ℓ) d) x y (Sum.elim (fun _ ↦ β) fun _ ↦ η) U U' =
        (∏ u, stepFactor (fun u _ _ ↦ byType x y u) U U' u) * W U' := fun U U' ↦ by
    refine congrArg₂ (fun x y : ℝ ↦ x * y) (prod_congr rfl fun u _ ↦ ?_) (prod_congr rfl fun c _ ↦
      if_congr (holds_iff c U') rfl rfl)
    unfold stepFactor
    congr!
  simp only [h2]
  rw [prod_mul_distrib, h1, ← prod_mul_distrib]
  rfl

/-- A closed history as a path of configurations. -/
def pathEquiv {m r : ℕ} : (ZMod (2 * m * r) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) ≃
    Hist G d ℓ m r where
  toFun s p := s p.2 p.1
  invFun g t u := g (u, t)
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### One copy -/

/-- The number of the slabs of a closed history, in halves: one more slab joins its ends. -/
theorem closed_length {M₀ r : ℕ} (hr : 0 < r) :
    2 * (M₀ + 3) * r = steps (M₀ + 1) r + (2 * r - 1) + 1 := by
  have : 2 * (M₀ + 3) * r = (M₀ + 1 + 1) * (2 * r) + 2 * r := by ring
  unfold steps
  omega

/-- The product of the rates that joins the ends of a history. -/
def joint (G : Type*) [Fintype G] (d ℓ : ℕ) [NeZero ℓ] (σ a J : ℝ) : ℝ :=
  ∏ u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)),
    Squares.rate (2 * σ * a / Fintype.card G) (2 * σ * J / Fintype.card G) u

omit [DecidableEq G] in
theorem joint_pos {σ a J : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hJ : 0 < J) : 0 < joint G d ℓ σ a J :=
  prod_pos fun u _ ↦ by
    rcases u with e | v <;> simp only [Squares.rate, Sum.elim_inl, Sum.elim_inr] <;> positivity

/-- A box: a cube in a half slab. -/
abbrev Box (d ℓ M₀ : ℕ) : Type := (Fin d → ZMod (2 * ℓ)) × Fin (2 * (M₀ + 2))

/-- A box as a cube in a slab of the closed histories. -/
def boxEmb (d ℓ M₀ : ℕ) : Box d ℓ M₀ ↪ SpaceTime (Fin d) ℓ (M₀ + 3) :=
  ⟨fun c i ↦ match i with
    | none => ((c.2 : ℕ) : ZMod (2 * (M₀ + 3)))
    | some i => c.1 i, fun c c' hc ↦ by
    have h1 : ((c.2 : ℕ) : ZMod (2 * (M₀ + 3))) = ((c'.2 : ℕ) : ZMod (2 * (M₀ + 3))) :=
      congrFun hc none
    have h3 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h3
    exact Prod.ext (funext fun i ↦ congrFun hc (some i)) (Fin.ext h3)⟩

-- the instance of the finite set of the paths is a large term
set_option synthInstance.maxSize 1000 in
open scoped Classical in
/-- The estimate for the boxes, in terms of the closed paths. -/
theorem sum_paths_le {hd : 2 ≤ d} {σ a b J h u : ℝ} {M₀ r : ℕ} [NeZero r]
    (H : OffBound G ℓ ok hd σ a b J h u (M₀ + 3) r) (A : Finset (Box d ℓ M₀)) :
    ∑ s : ZMod (2 * (M₀ + 3) * r) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
      slabWeight σ a b J h (pathEquiv s) *
        (if ∀ c ∈ A, IsOff ok hd r c.1 (fun j ↦ s ((r * (c.2 : ℕ) + j : ℕ) : ZMod _)) then 1
          else 0) ≤
      (∑ g : Hist G d ℓ (M₀ + 3) r, slabWeight σ a b J h g) * u ^ #A := by
  have h3 := H (A.map (boxEmb d ℓ M₀))
  rw [card_map] at h3
  refine le_trans (le_of_eq ?_) h3
  refine Fintype.sum_equiv pathEquiv _ _ fun s ↦ ?_
  have h4 : (∀ b ∈ A.map (boxEmb d ℓ M₀),
      IsOff ok hd r (space b) (ReflectedCells.slab (pathEquiv s) (b none))) ↔ ∀ c ∈ A,
        IsOff ok hd r c.1 (fun j ↦ s ((r * (c.2 : ℕ) + j : ℕ) : ZMod (2 * (M₀ + 3) * r))) := by
    simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun c _ ↦ isOff_congr fun j hj ↦ funext fun v ↦ ?_
    change s (HistoryCells.slabStart (M₀ + 3) r ((c.2 : ℕ) : ZMod (2 * (M₀ + 3))) +
      ((j : ℕ) : ZMod _)) v = s ((r * (c.2 : ℕ) + j : ℕ) : ZMod _) v
    rw [HistoryCells.slabStart_natCast]
    push_cast
    rw [mul_comm (r : ZMod (2 * (M₀ + 3) * r))]
  by_cases h5 : ∀ c ∈ A, IsOff ok hd r c.1 (fun j ↦ s ((r * (c.2 : ℕ) + j : ℕ) : ZMod _))
  · rw [ite_eq_left h5, ite_eq_left (h4.2 h5), mul_one]
  · rw [ite_eq_right h5, ite_eq_right fun h6 ↦ h5 (h4.1 h6), mul_zero]

-- the instance of the finite set of the paths is a large term
set_option synthInstance.maxSize 1000 in
/-- The histories of events with `M₀ + 2` slabs, and the closed paths. -/
theorem joint_mul_sum_le {σ a b J h : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {M₀ r : ℕ} [NeZero r]
    {Φ : (Fin (steps (M₀ + 1) r + 1) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) → ℝ}
    (hΦ : ∀ γ, 0 ≤ Φ γ) :
    joint G d ℓ σ a J * ∑ x : CubeHistory G d ℓ (steps (M₀ + 1) r),
        eventWeight ((r : ℝ)⁻¹ * σ) a b J h x *
          Φ (fun T ↦ eventPath (hypercubicTorus (2 * ℓ) d) x T) ≤
      ∑ s : ZMod (2 * (M₀ + 3) * r) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
        slabWeight σ a b J h (pathEquiv s) * Φ fun T ↦ s ((T : ℕ) : ZMod _) := by
  have hr0 : 0 < r := NeZero.pos r
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set δ := (r : ℝ)⁻¹ * σ with hδ
  have h1 := MatterVariables.sum_weight_le_closed (G := G) (hypercubicSquares (2 * ℓ) d)
    (R := 2 * (M₀ + 3) * r) (k := 2 * r - 1) (by positivity : 0 ≤ δ) ha hb hJ hh
      (closed_length hr0) hΦ
  have e1 : ∀ c : ℝ, δ * (c * (Fintype.card G : ℝ)⁻¹) = σ * c / (r * Fintype.card G) :=
    fun c ↦ by rw [hδ]; field_simp
  have e2 : ∀ c : ℝ, δ * c = σ * c / r := fun c ↦ by rw [hδ]; field_simp
  have e3 : ∀ v : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)), ((2 * r - 1 + 1 : ℕ) : ℝ) *
      Squares.rate (σ * a / (r * Fintype.card G)) (σ * J / (r * Fintype.card G)) v =
        Squares.rate (2 * σ * a / Fintype.card G) (2 * σ * J / Fintype.card G) v := fun v ↦ by
    rw [Nat.sub_add_cancel (by omega)]
    rcases v with e | v <;> simp only [Squares.rate, Sum.elim_inl, Sum.elim_inr] <;> push_cast <;>
      field_simp
  rw [e1, e1, e2, e2] at h1
  simp only [e3, prod_expKernel] at h1
  exact h1

-- as above, the finite set of the paths
set_option synthInstance.maxSize 1000 in
open scoped Classical in
/-- **The weight of the histories in which given boxes are off.** -/
theorem sum_boxes_le {hd : 2 ≤ d} {σ a b J h u : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) {M₀ r : ℕ} [NeZero r] (H : OffBound G ℓ ok hd σ a b J h u (M₀ + 3) r)
    (A : Finset (Box d ℓ M₀)) :
    joint G d ℓ σ a J * ∑ x : CubeHistory G d ℓ (steps (M₀ + 1) r),
        (if ∀ c ∈ A, IsOff ok hd r c.1
            (fun j ↦ eventPath (hypercubicTorus (2 * ℓ) d) x (r * c.2 + j)) then
          eventWeight ((r : ℝ)⁻¹ * σ) a b J h x else 0) ≤
      (∑ g : Hist G d ℓ (M₀ + 3) r, slabWeight σ a b J h g) * u ^ #A := by
  set n := steps (M₀ + 1) r with hn
  have hbox : ∀ c : Box d ℓ M₀, ∀ j ≤ r, min (r * (c.2 : ℕ) + j) n = r * (c.2 : ℕ) + j :=
    fun c j hj ↦ min_eq_left (by
      have h1 : r * ((c.2 : ℕ) + 1) ≤ r * (2 * (M₀ + 2)) := Nat.mul_le_mul_left _ c.2.isLt
      have h2 : n = r * (2 * (M₀ + 2)) := by rw [hn, steps]; ring
      rw [mul_add] at h1
      omega)
  -- the event as a function of the path
  let Φ : (Fin (n + 1) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) → ℝ := fun γ ↦
    if ∀ c ∈ A, IsOff ok hd r c.1 (fun j ↦ γ ⟨min (r * c.2 + j) n, by omega⟩) then 1 else 0
  have hΦ : ∀ γ, 0 ≤ Φ γ := fun γ ↦ by
    simp only [Φ]
    split_ifs <;> norm_num
  have h2 : ∀ s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G, Φ (fun T ↦ s T) =
      if ∀ c ∈ A, IsOff ok hd r c.1 (fun j ↦ s (r * c.2 + j)) then 1 else 0 := fun s ↦
    if_congr (forall₂_congr fun c _ ↦ isOff_congr fun j hj ↦ congrArg s (hbox c j hj)) rfl rfl
  have h1 := (joint_mul_sum_le (G := G) (b := b) (h := h) hσ ha hb hJ hh hΦ).trans
    ((le_of_eq (sum_congr rfl fun s _ ↦ congrArg (slabWeight σ a b J h (pathEquiv s) * ·)
      (h2 fun T ↦ s ((T : ℕ) : ZMod _)))).trans (sum_paths_le H A))
  refine le_trans (le_of_eq (congrArg (joint G d ℓ σ a J * ·) (sum_congr rfl fun x _ ↦ ?_))) h1
  rw [h2 fun T ↦ eventPath (hypercubicTorus (2 * ℓ) d) x T]
  split_ifs <;> simp

/-! ### Several copies -/

theorem eventWeight_nonneg {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {N : ℕ} (x : CubeHistory G d ℓ N) : 0 ≤ eventWeight δ a b J h x :=
  weight_factors_nonneg (fun _ _ ↦ by simp only [twoFieldRates]; positivity)
    (fun _ _ ↦ by simp only [twoFieldRates]; positivity)
      (by rintro (_ | _); exacts [hb, hh]) hδ x

/-- A box of a copy. -/
abbrev Site (n d ℓ M₀ : ℕ) : Type := Fin (n + 1) × Box d ℓ M₀

/-- The box is off in the copy. -/
def IsOffAt (ok : Bool → Prop) (hd : 2 ≤ d) {M₀ r : ℕ}
    (x : Fin (n + 1) → CubeHistory G d ℓ (steps (M₀ + 1) r)) (i : Site n d ℓ M₀) : Prop :=
  IsOff ok hd r i.2.1 fun j ↦ eventPath (hypercubicTorus (2 * ℓ) d) (x i.1) (r * i.2.2 + j)

/-- The factor of one copy, for slabs of the length `σ`. -/
def copyWeight (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d ℓ : ℕ) [NeZero ℓ]
    (σ a b J h : ℝ) (M₀ r : ℕ) [NeZero r] : ℝ :=
  (joint G d ℓ σ a J)⁻¹ * ∑ g : Hist G d ℓ (M₀ + 3) r, slabWeight σ a b J h g

open scoped Classical in
/-- **The weight of the families of `n + 1` histories in which given boxes are off.** -/
theorem sum_family_boxes_le {hd : 2 ≤ d} {σ a b J h u : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) {M₀ r : ℕ} [NeZero r] (H : OffBound G ℓ ok hd σ a b J h u (M₀ + 3) r)
    (A : Finset (Site n d ℓ M₀)) :
    (∑ x : Fin (n + 1) → CubeHistory G d ℓ (steps (M₀ + 1) r), if ∀ i ∈ A, IsOffAt ok hd x i then
      ∏ k, eventWeight ((r : ℝ)⁻¹ * σ) a b J h (x k) else 0) ≤
      copyWeight G d ℓ σ a b J h M₀ r ^ (n + 1) * u ^ #A := by
  have hc0 := joint_pos (G := G) (d := d) (ℓ := ℓ) hσ ha hJ
  set W : CubeHistory G d ℓ (steps (M₀ + 1) r) → ℝ := eventWeight ((r : ℝ)⁻¹ * σ) a b J h with hW
  have hW0 : ∀ x, 0 ≤ W x := eventWeight_nonneg (by positivity) ha.le hb hJ.le hh
  -- the boxes of one copy
  let B : Fin (n + 1) → Finset (Box d ℓ M₀) := fun k ↦ univ.filter fun c ↦ (k, c) ∈ A
  have hB : ∑ k, #(B k) = #A := by
    have h1 : #A = ∑ k, #(A.filter fun i ↦ i.1 = k) :=
      card_eq_sum_card_fiberwise fun i _ ↦ mem_coe.2 (mem_univ i.1)
    rw [h1]
    refine sum_congr rfl fun k _ ↦ ?_
    refine card_bij (fun c _ ↦ (k, c)) (fun c hc ↦ ?_) (fun c _ c' _ h ↦ congrArg Prod.snd h)
      fun i hi ↦ ?_
    · exact mem_filter.2 ⟨(mem_filter.1 hc).2, rfl⟩
    · obtain ⟨h2, h3⟩ := mem_filter.1 hi
      exact ⟨i.2, mem_filter.2 ⟨mem_univ _, by rw [← h3]; exact h2⟩, by rw [← h3]⟩
  let P : Fin (n + 1) → CubeHistory G d ℓ (steps (M₀ + 1) r) → Prop := fun k x ↦
    ∀ c ∈ B k, IsOff ok hd r c.1 fun j ↦ eventPath (hypercubicTorus (2 * ℓ) d) x (r * c.2 + j)
  have h1 : ∀ k, (∑ x, if P k x then W x else 0) ≤
      copyWeight G d ℓ σ a b J h M₀ r * u ^ #(B k) := fun k ↦ by
    have h2 := sum_boxes_le hσ.le ha.le hb hJ.le hh H (B k)
    rw [copyWeight, mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hc0]
    convert h2
  have h2 : ∀ x : Fin (n + 1) → CubeHistory G d ℓ (steps (M₀ + 1) r),
      (if ∀ i ∈ A, IsOffAt ok hd x i then ∏ k, W (x k) else 0) =
        ∏ k, if P k (x k) then W (x k) else 0 := fun x ↦ by
    have h3 : (∀ i ∈ A, IsOffAt ok hd x i) ↔ ∀ k, P k (x k) := by
      refine ⟨fun h k c hc ↦ h (k, c) (mem_filter.1 hc).2, fun h i hi ↦ ?_⟩
      exact h i.1 i.2 (mem_filter.2 ⟨mem_univ _, hi⟩)
    by_cases h4 : ∀ k, P k (x k)
    · rw [ite_eq_left (h3.2 h4)]
      exact prod_congr rfl fun k _ ↦ (ite_eq_left (h4 k)).symm
    · rw [ite_eq_right fun h5 ↦ h4 (h3.1 h5)]
      push Not at h4
      obtain ⟨k, hk⟩ := h4
      exact (prod_eq_zero (mem_univ k) (ite_eq_right hk)).symm
  have h3 := prod_univ_sum (fun _ : Fin (n + 1) ↦ (univ : Finset (CubeHistory G d ℓ
    (steps (M₀ + 1) r)))) fun k x ↦ if P k x then W x else 0
  rw [Fintype.piFinset_univ] at h3
  rw [sum_congr rfl fun x _ ↦ h2 x, ← h3]
  refine (prod_le_prod₀ (fun k _ ↦ sum_nonneg fun x _ ↦ ?_) fun k _ ↦ h1 k).trans (le_of_eq ?_)
  · split_ifs
    exacts [hW0 x, le_rfl]
  · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, hB]

/-! ### Chains -/

/-- Two boxes are related if their places differ by at most three in each direction and their times
by at most seven half slabs. -/
def SiteNear {M₀ : ℕ} (i j : Site n d ℓ M₀) : Prop :=
  (∃ f : Fin d → Fin 7, ∀ k, j.2.1 k + 3 = i.2.1 k + ((f k : ℕ) : ZMod (2 * ℓ))) ∧
    (i.2.2 : ℕ) ≤ j.2.2 + 7 ∧ (j.2.2 : ℕ) ≤ i.2.2 + 7

omit [NeZero ℓ] in
theorem SiteNear.symm {M₀ : ℕ} {i j : Site n d ℓ M₀} (h : SiteNear i j) : SiteNear j i := by
  obtain ⟨⟨f, h1⟩, h3, h4⟩ := h
  refine ⟨⟨fun k ↦ (f k).rev, fun k ↦ ?_⟩, h4, h3⟩
  rw [Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  linear_combination -(h1 k)

/-- The number of the boxes that are related to a given one, in all copies. -/
def nearCount (d : ℕ) : ℕ := 45 * 7 ^ d

open scoped Classical in
theorem card_siteNear_le (hn : n ≤ 2) {M₀ : ℕ} (i : Site n d ℓ M₀) :
    #{j | SiteNear i j} ≤ nearCount d := by
  have h1 : #{j | SiteNear i j} ≤ #(univ : Finset (Fin (n + 1) × (Fin d → Fin 7) × Fin 15)) := by
    let f : Fin (n + 1) × (Fin d → Fin 7) × Fin 15 →
        Fin (n + 1) × (Fin d → ZMod (2 * ℓ)) × ℤ := fun z ↦
      (z.1, fun k ↦ i.2.1 k + ((z.2.1 k : ℕ) : ZMod (2 * ℓ)) - 3,
        (i.2.2 : ℕ) + ((z.2.2 : ℕ) : ℤ) - 7)
    let e : Site n d ℓ M₀ → Fin (n + 1) × (Fin d → ZMod (2 * ℓ)) × ℤ := fun j ↦
      (j.1, j.2.1, ((j.2.2 : ℕ) : ℤ))
    have he : Injective e := fun j j' h ↦ by
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Fin.ext (by exact_mod_cast h.2.2)))
    have key : ∀ j, SiteNear i j → ∃ z, f z = e j := fun j hj ↦ by
      obtain ⟨⟨g, h1⟩, h3, h4⟩ := hj
      refine ⟨(j.1, g, ⟨(j.2.2 : ℕ) + 7 - i.2.2, by omega⟩), ?_⟩
      simp only [f, e, Prod.mk.injEq, true_and]
      refine ⟨funext fun k ↦ ?_, ?_⟩
      · linear_combination -(h1 k)
      · push_cast [Nat.cast_sub (by omega : (i.2.2 : ℕ) ≤ (j.2.2 : ℕ) + 7)]
        ring
    refine card_le_card_of_injOn
      (fun j ↦ if h : SiteNear i j then (key j h).choose else (0, fun _ ↦ 0, 0))
        (fun j _ ↦ mem_coe.2 (mem_univ _)) fun j hj j' hj' h ↦ he ?_
    have h1 : SiteNear i j := (mem_filter.1 (mem_coe.1 hj)).2
    have h2 : SiteNear i j' := (mem_filter.1 (mem_coe.1 hj')).2
    dsimp only at h
    rw [dite_eq_left h1, dite_eq_left h2] at h
    rw [← (key j h1).choose_spec, h, (key j' h2).choose_spec]
  refine h1.trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, nearCount]
  simp only [Fintype.card_fin]
  calc (n + 1) * (7 ^ d * 15) ≤ 3 * (7 ^ d * 15) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- Two cubes of a chain of three pairs with common vertices. -/
theorem exists_offset {b b₁ b₂ b' v u v' : Fin d → ZMod (2 * ℓ)} (h₁ : VertexIn b v)
    (h₂ : VertexIn b₁ v) (h₃ : VertexIn b₁ u) (h₄ : VertexIn b₂ u) (h₅ : VertexIn b' v')
    (h₆ : VertexIn b₂ v') :
    ∃ f : Fin d → Fin 7, ∀ k, b' k + 3 = b k + ((f k : ℕ) : ZMod (2 * ℓ)) := by
  have hnear : ∀ {x y : ZMod (2 * ℓ)}, Near x y → ∃ i : ℕ, i ≤ 1 ∧ y = x + i := fun h ↦ by
    rcases h with rfl | rfl
    exacts [⟨0, by omega, by simp⟩, ⟨1, le_rfl, by simp⟩]
  have key : ∀ k, ∃ f : Fin 7, b' k + 3 = b k + ((f : ℕ) : ZMod (2 * ℓ)) := fun k ↦ by
    obtain ⟨i₁, l₁, e₁⟩ := hnear (h₁ k)
    obtain ⟨i₂, l₂, e₂⟩ := hnear (h₂ k)
    obtain ⟨i₃, l₃, e₃⟩ := hnear (h₃ k)
    obtain ⟨i₄, l₄, e₄⟩ := hnear (h₄ k)
    obtain ⟨i₅, l₅, e₅⟩ := hnear (h₅ k)
    obtain ⟨i₆, l₆, e₆⟩ := hnear (h₆ k)
    refine ⟨⟨3 + i₁ + i₃ + i₆ - (i₂ + i₄ + i₅), by omega⟩, ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination e₁ - e₂ + e₃ - e₄ - e₅ + e₆
  choose f hf using key
  exact ⟨f, hf⟩

/-- **The chain of boxes that are off**, for valid histories with a chain of cells that are not
good from the first slab to one of the last two. -/
theorem exists_chain_off {hd : 2 ≤ d} {M₀ r : ℕ} (hr : 0 < r) (hM₀ : 1 ≤ M₀)
    {x : Fin (n + 1) → CubeHistory G d ℓ (steps (M₀ + 1) r)} (hv : ∀ k, IsValid (x k))
    {c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1)} (hc : M₀ ≤ c.2)
    (hbelow : Below (CellNear (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d))
      (EventHistory.IsGoodCell (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d)
        (hypercubicSquares (2 * ℓ) d) linkList_ne_nil) 1 IsNeutral ok x) c) :
    ∃ γ : Fin ((2 * M₀ - 1) / 7 + 1) → Site n d ℓ M₀, ((γ 0).2.2 : ℕ) ≤ 5 ∧
      ChainCount.IsChain SiteNear γ ∧ ∀ k, IsOffAt ok hd x (γ k) := by
  classical
  set good := EventHistory.IsGoodCell (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d)
    (hypercubicSquares (2 * ℓ) d) linkList_ne_nil) 1 IsNeutral ok x with hgood
  have h1 : ∀ c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (M₀ + 1 + 1), ∃ i : Site n d ℓ M₀,
      ¬ good c → (∃ v, VertexIn i.2.1 v ∧ VertexIn (cubeOf c.1) v) ∧
        2 * (c.2 : ℕ) ≤ i.2.2 + 2 ∧ (i.2.2 : ℕ) ≤ 2 * c.2 + 3 ∧ IsOffAt ok hd x i := fun c ↦ by
    by_cases h : good c
    · exact ⟨(0, 0, ⟨0, by omega⟩), fun h' ↦ (h' h).elim⟩
    · obtain ⟨k, p, n, h2, h3, h4, h5, h6⟩ := exists_off (hd := hd) hr hv h
      exact ⟨(k, p, ⟨n, by omega⟩), fun _ ↦ ⟨h2, h3, h4, h6⟩⟩
  choose f hf using h1
  have hnot : ¬ good c := by
    cases hbelow with
    | start p => exact absurd hc (by simp; omega)
    | step _ _ h => exact h
  have h2 := hf c hnot
  have hnear : ∀ b b', ¬ good b → ¬ good b' →
      Adj (CellNear (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)) b b' →
        SiteNear (f b) (f b') := fun b b' hb hb' hadj ↦ by
    obtain ⟨⟨v, v1, v2⟩, t1, t2, -⟩ := hf b hb
    obtain ⟨⟨v', v1', v2'⟩, t1', t2', -⟩ := hf b' hb'
    obtain ⟨⟨u, u1, u2⟩, s1, s2⟩ := hadj
    exact ⟨exists_offset v1 v2 (vertexIn_cubeOf u1) (vertexIn_cubeOf u2) v1' v2', by omega,
      by omega⟩
  obtain ⟨b, hb, hb1, γ, h3, h4, h5⟩ := ChainCount.exists_isChain_of_below (R := SiteNear)
    (bad := IsOffAt ok hd x) (f := f) (ht := fun i : Site n d ℓ M₀ ↦ (i.2.2 : ℕ)) (κ := 7) (h₀ := 5)
    (N := (2 * M₀ - 1) / 7) hbelow (by omega) (fun _ _ ↦ SiteNear.symm) (fun b hb ↦ (hf b hb).2.2.2)
    (fun b b' hb hb' hadj ↦ .inr (hnear b b' hb hb' hadj)) (by norm_num) (fun i j h ↦ h.2.2)
    (fun b hb h ↦ by have := (hf b hb).2.2.1; omega) (by
      have := h2.2.1
      have := Nat.mul_div_le (2 * M₀ - 1) 7
      omega)
  exact ⟨γ, by rw [h3]; have := (hf b hb).2.2.1; omega, h4, h5⟩

/-! ### The total weight -/

/-- The positive eigenvector on the links gives one with the matter variables. -/
theorem isTop_dress {V E P : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V]
    [Fintype E] [Fintype P] {Λ : Lattice V E} (plaq : P → Σ x, Λ.Path x x) {a b J h l : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω) :
    VariableRates.IsTop (Squares.rate a J) (pot plaq b h) l
      fun U : E ⊕ V → G ↦ Ω (MatterVariables.dress Λ U) := by
  refine ⟨fun U ↦ hΩ _, fun U ↦ ?_⟩
  rw [MatterVariables.op_dress, show l * Ω (MatterVariables.dress Λ U) =
    (l • Ω) (MatterVariables.dress Λ U) from rfl, ← hl, eventMatrix_mulVec, MatterVariables.linkOp]

/-- The weight of a closed history as that of the circle. -/
theorem slabLaw_eq_slabWeight (hd : 2 ≤ d) {σ a b J h : ℝ} {m r : ℕ} [NeZero m] [NeZero r]
    (g : Hist G d ℓ m r) : CircleLaw.slabLaw σ (Squares.rate a J)
      (pot (hypercubicSquares (2 * ℓ) d) b h) r g = slabWeight σ a b J h g := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hk : (linkDegree d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold linkDegree; omega)
  have h5 : Real.exp (σ * h / (r * linkDegree d)) ^ linkDegree d = Real.exp (σ * h / r) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  rw [slabLaw_eq hd, slabWeight, histWeight_eq_law, h5]

/-- **The total weight of the closed histories**, for short steps. -/
theorem eventually_total_le (hd : 2 ≤ d) {σ a b J h l : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hJ : 0 < J)
    {Ω : (Link (2 * ℓ) d → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω =
      l • Ω) (m : ℕ) [NeZero m] : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g ≤ Real.exp 1 *
        Fintype.card (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) *
          Real.exp (2 * m * (σ * l)) := by
  have h1 := CircleLaw.eventually_log_sum (ℓ := m) (a := fun e ↦ σ * Squares.rate a J e)
    (fun e ↦ mul_nonneg hσ.le (MatterVariables.rate_nonneg ha.le hJ.le e))
      ((isTop_dress (hypercubicSquares (2 * ℓ) d) hΩ hl).scale σ) one_pos
  filter_upwards [h1] with r h2 hr
  have h3 := (abs_le.1 h2).2
  change Real.log (∑ g : Hist G d ℓ m r, CircleLaw.slabLaw σ (Squares.rate a J)
    (pot (hypercubicSquares (2 * ℓ) d) b h) r g) - _ ≤ _ at h3
  rw [sum_congr rfl fun g _ ↦ slabLaw_eq_slabWeight hd g] at h3
  set Z := ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g with hZ
  have hX : (0 : ℝ) < Fintype.card (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :=
    Nat.cast_pos.2 Fintype.card_pos
  rcases le_or_gt Z 0 with hZ0 | hZ0
  · exact hZ0.trans (by positivity)
  calc Z = Real.exp (Real.log Z) := (Real.exp_log hZ0).symm
    _ ≤ Real.exp (1 + Real.log (Fintype.card (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G)) +
          2 * m * (σ * l)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hX]

/-! ### The estimate -/

open scoped Classical in
/-- The number of the boxes at the beginning does not depend on the length. -/
theorem card_first_le (M₀ : ℕ) : #{i : Site n d ℓ M₀ | (i.2.2 : ℕ) ≤ 5} ≤
    Fintype.card (Fin (n + 1) × (Fin d → ZMod (2 * ℓ)) × Fin 6) := by
  rw [← card_univ]
  refine card_le_card_of_injOn (fun i ↦ (i.1, i.2.1, Fin.ofNat 6 i.2.2))
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) fun i hi j hj h ↦ ?_
  have h1 := (mem_filter.1 (mem_coe.1 hi)).2
  have h2 := (mem_filter.1 (mem_coe.1 hj)).2
  simp only [Prod.mk.injEq] at h
  have h3 := congrArg Fin.val h.2.2
  simp only [Fin.val_ofNat] at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact Prod.ext h.1 (Prod.ext h.2.1 (Fin.ext h3))

open scoped Classical in
/-- **The weight of the bad families** for a fixed length and number of steps. -/
theorem badWeight_le {hd : 2 ≤ d} (hn : n ≤ 2) {σ a b J h u : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) (hu : 0 ≤ u) {M₀ r : ℕ} [NeZero r] (hM₀ : 1 ≤ M₀)
    (H : OffBound G ℓ ok hd σ a b J h u (M₀ + 3) r) :
    badWeight (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)
        linkList_ne_nil) 1 IsNeutral ok n
        (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d))
        ((twoFieldRates G (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J
          h).factors ((r : ℝ)⁻¹ * σ)) M₀ r ≤
      Fintype.card (Fin (n + 1) × (Fin d → ZMod (2 * ℓ)) × Fin 6) *
        copyWeight G d ℓ σ a b J h M₀ r ^ (n + 1) *
          (u * nearCount d ^ ((2 * M₀ - 1) / 7) * u ^ ((2 * M₀ - 1) / 7)) := by
  set Y := copyWeight G d ℓ σ a b J h M₀ r with hY
  have hY0 : 0 ≤ Y := mul_nonneg (inv_nonneg.2 (joint_pos hσ ha hJ).le)
    (sum_nonneg fun g _ ↦ slabWeight_nonneg hσ.le ha.le hJ.le g)
  set W : CubeHistory G d ℓ (steps (M₀ + 1) r) → ℝ := eventWeight ((r : ℝ)⁻¹ * σ) a b J h with hW
  have hW0 : ∀ x, 0 ≤ W x := eventWeight_nonneg (by positivity) ha.le hb hJ.le hh
  have h1 := ChainCount.sum_chains_le (R := SiteNear)
    (Ω := Fin (n + 1) → CubeHistory G d ℓ (steps (M₀ + 1) r)) (W := fun x ↦ ∏ k, W (x k))
    (bad := IsOffAt ok hd) (Z := Y ^ (n + 1)) (u := u) (fun x ↦ prod_nonneg fun k _ ↦ hW0 _)
    (by positivity) hu (sum_family_boxes_le hσ ha hb hJ hh H)
    (card_siteNear_le hn) {i : Site n d ℓ M₀ | (i.2.2 : ℕ) ≤ 5} ((2 * M₀ - 1) / 7)
  refine le_trans ?_ (h1.trans ?_)
  · rw [badWeight, sum_filter]
    refine sum_le_sum fun x _ ↦ ?_
    have h2 : 0 ≤ ∏ k, W (x k) := prod_nonneg fun k _ ↦ hW0 _
    split_ifs with h3 h4
    · exact le_rfl
    · -- a history that is not valid has the weight zero
      refine le_of_eq (by_contra fun h0 ↦ h4 ?_)
      obtain ⟨c, hc, hbelow⟩ := h3
      have hv : ∀ k, IsValid (x k) := fun k ↦ by
        by_contra hk
        exact h0 (prod_eq_zero (mem_univ k) (ite_eq_right hk))
      obtain ⟨γ, h4, h5, h6⟩ := exists_chain_off (hd := hd) (NeZero.pos r) hM₀ hv hc hbelow
      exact ⟨γ, by simpa using h4, h5, h6⟩
    · exact h2
    · exact le_rfl
  · have h2 : (#{i : Site n d ℓ M₀ | (i.2.2 : ℕ) ≤ 5} : ℝ) ≤
        Fintype.card (Fin (n + 1) × (Fin d → ZMod (2 * ℓ)) × Fin 6) := by
      exact_mod_cast card_first_le M₀
    calc _ = (#{i : Site n d ℓ M₀ | (i.2.2 : ℕ) ≤ 5} : ℝ) * (Y ^ (n + 1) *
          (u * nearCount d ^ ((2 * M₀ - 1) / 7) * u ^ ((2 * M₀ - 1) / 7))) := by
          rw [pow_succ]
          ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
          (mul_assoc _ _ _).symm

/-- The decay of the weight of the chains. -/
theorem decay_le {Δ u s : ℝ} (hΔ : 1 ≤ Δ) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hsmall : Δ * u * Real.exp (7 * s) ≤ 1) (M₀ : ℕ) :
    u * Δ ^ ((2 * M₀ - 1) / 7) * u ^ ((2 * M₀ - 1) / 7) ≤
      Real.exp (11 * s) * Real.exp (-(2 * s * (M₀ + 2))) := by
  set N := (2 * M₀ - 1) / 7 with hN
  have h1 : Δ * u ≤ Real.exp (-(7 * s)) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hsmall
  have h2 : u ≤ 1 := by
    have h3 : u ≤ Δ * u := le_mul_of_one_le_left hu hΔ
    exact (h3.trans h1).trans (Real.exp_le_one_iff.2 (by linarith))
  have h3 : (2 * M₀ : ℝ) ≤ 7 * N + 7 := by
    have h4 : 2 * M₀ ≤ 7 * N + 7 := by omega
    exact_mod_cast h4
  calc _ = u * (Δ * u) ^ N := by rw [mul_pow]; ring
    _ ≤ 1 * Real.exp (-(7 * s)) ^ N := by gcongr
    _ = Real.exp (N * -(7 * s)) := by rw [one_mul, Real.exp_natCast_mul]
    _ ≤ Real.exp (11 * s + -(2 * s * (M₀ + 2))) := Real.exp_le_exp.2 (by nlinarith)
    _ = _ := Real.exp_add _ _

/-- **The estimate of the chains of bad cells holds on the torus `(ℤ/2ℓ)^d`**, for slabs of the
length `2 σ`, if the estimate of cubes that are off holds for long times and short steps. -/
theorem chainBound_cube {hd : 2 ≤ d} (hn : n ≤ 2) {σ a b J h u g l : ℝ} (hσ : 0 < σ)
    (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hsmall : nearCount d * u * Real.exp (7 * (g * σ)) ≤ 1)
    (H : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      OffBound G ℓ ok hd σ a b J h u m r)
    {Ω : (Link (2 * ℓ) d → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω =
      l • Ω) :
    ChainBound (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)
        linkList_ne_nil) 1 IsNeutral ok n
      (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d))
      (twoFieldRates G (Fin d → ZMod (2 * ℓ)) (Link (2 * ℓ) d) (Square (2 * ℓ) d) a b J h)
        (2 * σ) l g := by
  set I : ℝ := ((Fintype.card (Fin (n + 1) × (Fin d → ZMod (2 * ℓ)) × Fin 6) : ℕ) : ℝ) with hI
  set c := joint G d ℓ σ a J with hc
  have hc0 : 0 < c := joint_pos hσ ha hJ
  set X : ℝ := Real.exp 1 * Fintype.card (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) with hX
  have hΔ : (1 : ℝ) ≤ nearCount d := by
    have h1 : 1 ≤ nearCount d := Nat.one_le_iff_ne_zero.2 (by unfold nearCount; positivity)
    exact_mod_cast h1
  refine ⟨I * (c⁻¹ * X * Real.exp (2 * σ * l)) ^ (n + 1) * Real.exp (11 * (g * σ)),
    ((eventually_ge_atTop 1).and ((tendsto_add_atTop_nat 3).eventually H)).frequently.mono
      fun M₀ ⟨hM₀, hM⟩ ↦ ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (hM.and (eventually_total_le hd hσ ha hJ hΩ hl (M₀ + 3)))] with m hm
  have h2 := badWeight_le (G := G) (ℓ := ℓ) (r := m + 1) hn hσ ha hb hJ hh hu hM₀ hm.1
  have h3 : ((m + 1 : ℕ) : ℝ)⁻¹ * σ = ((m : ℝ) + 1)⁻¹ * (2 * σ / 2) := by
    push_cast
    rw [mul_div_cancel_left₀ σ two_ne_zero]
  rw [h3] at h2
  refine h2.trans ?_
  have h4 : 0 ≤ ∑ g : Hist G d ℓ (M₀ + 3) (m + 1), slabWeight σ a b J h g :=
    sum_nonneg fun g _ ↦ slabWeight_nonneg hσ.le ha.le hJ.le g
  have h5 := decay_le hΔ hu (by positivity : 0 ≤ g * σ) hsmall M₀
  have h6 : Real.exp (2 * ((M₀ + 3 : ℕ) : ℝ) * (σ * l)) =
      Real.exp (2 * σ * l) * Real.exp ((M₀ + 2) * (2 * σ) * l) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have h7 := hm.2
  rw [h6] at h7
  have h8 : copyWeight G d ℓ σ a b J h M₀ (m + 1) ≤
      c⁻¹ * (X * (Real.exp (2 * σ * l) * Real.exp ((M₀ + 2) * (2 * σ) * l))) :=
    mul_le_mul_of_nonneg_left h7 (inv_pos.2 hc0).le
  have h9 : 0 ≤ copyWeight G d ℓ σ a b J h M₀ (m + 1) := mul_nonneg (inv_pos.2 hc0).le h4
  calc _ ≤ I * (c⁻¹ * (X * (Real.exp (2 * σ * l) * Real.exp ((M₀ + 2) * (2 * σ) * l)))) ^ (n + 1) *
        (Real.exp (11 * (g * σ)) * Real.exp (-(2 * (g * σ) * (M₀ + 2)))) := by gcongr
    _ = _ := by
        rw [show 2 * (g * σ) * ((M₀ : ℝ) + 2) = g * ((M₀ + 2) * (2 * σ)) by ring]
        ring

end LGT.Hypercubic

end
