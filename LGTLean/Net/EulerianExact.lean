/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EulerianCut

/-!
# Relations between valence bond states on the orientations through a vertex

This file prepares the proof in `LGTLean/Net/EulerianRank.lean` that all relations between the
states of the Eulerian orientations of a 4-edge-connected graph are affine functions of the
directions of the edges, up to signs.

* An affine function that vanishes on all orientations has the constant zero, and its linear part
  vanishes on all flows (`ManyBody.EulerianState.eq_zero_of_affine`). The same holds for the
  orientations and the flows that pass through a vertex in a given way
  (`ManyBody.EulerianState.eq_zero_of_affine_passes`).
* If all relations of a split graph are affine, those of the graph are affine on the orientations
  that pass through the vertex (`ManyBody.EulerianState.affine_on_passes`). The signs of the two
  graphs have to be compared. Their quotient `r` is a function with values `±1`, and since the known
  relations of the graph give relations of the split graph, `r` and its products with the directions
  of the edges are affine. Such a function is constant
  (`ManyBody.EulerianState.eq_const_of_affine`).

The file mentions no gauge theory and is to be moved to QICLean.

## Main definitions

* `ManyBody.EulerianState.IsRelation`, `ManyBody.EulerianState.IsGauge`,
  `ManyBody.EulerianState.IsExact`.
* `ManyBody.EulerianState.affine`, `ManyBody.EulerianState.IsFlow`.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

open LGT (flipDir complexSign flipDir_flipDir flipDir_ne)

open PolygonCell

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- An affine function of the directions of the edges. -/
def affine (α : ℂ) (β : E → ℂ) (S : E → Bool) : ℂ :=
  α + ∑ e, β e * complexSign (S e)

/-- **Flows**: at every vertex the values of the edges, counted towards the vertex, add up to
zero. -/
def IsFlow (ends : E → Bool → V) (z : E → ℂ) : Prop :=
  ∀ v, ∑ d : E × Bool with at' ends d = v, onEnds z d = 0

/-- A flow passes through a vertex along the two pairs of edge ends. -/
def IsPaired (x : Fin 4 → E × Bool) (z : E → ℂ) : Prop :=
  ∀ i, onEnds z (x (slot i true)) + onEnds z (x (slot i false)) = 0

variable {ends : E → Bool → V} {v : V} {x : Fin 4 → E × Bool}

omit [Fintype E] in
theorem onEnds_dir (S : E → Bool) (d : E × Bool) :
    onEnds (fun e ↦ complexSign (S e)) d = if S d.1 = d.2 then 1 else -1 := by
  simp only [onEnds]
  cases S d.1 <;> cases d.2 <;> simp [complexSign]

omit [Fintype E] in
theorem onEnds_mul_onEnds (β z : E → ℂ) (d : E × Bool) :
    onEnds β d * onEnds z d = β d.1 * z d.1 := by
  simp only [onEnds]
  cases d.2 <;> simp [complexSign]

omit [Fintype V] in
theorem sum_at_star [DecidableEq E] (h : Star ends v x) (f : E × Bool → ℂ) :
    ∑ d : E × Bool with at' ends d = v, f d = ∑ k, f (x k) := by
  have hx : Function.Injective x := fun j k hjk ↦ h.edge_injective (congrArg Prod.fst hjk)
  rw [← sum_image (f := f) (s := univ) (g := x) fun _ _ _ _ hjk ↦ hx hjk]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [mem_filter, mem_univ, true_and, mem_image, h.at_iff d]
  exact exists_congr fun k ↦ eq_comm

omit [Fintype V] in
theorem isFlow_dir (h4 : IsFourRegular ends) {S : E → Bool} (hS : IsBalanced ends S) :
    IsFlow ends fun e ↦ complexSign (S e) := by
  classical
  intro v
  simp only [onEnds_dir]
  rw [sum_ite, sum_const, sum_const, filter_filter, filter_filter]
  have h1 : #{d : E × Bool | at' ends d = v ∧ S d.1 = d.2} = 2 := by
    rw [← hS v]
    symm
    refine card_nbij' (fun e ↦ (e, S e)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro e he
      have he : ends e (S e) = v := by simpa using he
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he, rfl⟩)
    · rintro ⟨e, b⟩ hd
      obtain ⟨h2, h3⟩ : at' ends (e, b) = v ∧ S e = b := by simpa using hd
      subst h3
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · rintro ⟨e, b⟩ hd
      obtain ⟨h2, h3⟩ : at' ends (e, b) = v ∧ S e = b := by simpa using hd
      simp [h3]
  have h2 : #{d : E × Bool | at' ends d = v ∧ S d.1 = d.2} +
      #{d : E × Bool | at' ends d = v ∧ ¬ S d.1 = d.2} = 4 := by
    rw [← h4 v, ← card_filter_add_card_filter_not (s := {d : E × Bool | at' ends d = v})
      (fun d ↦ S d.1 = d.2), filter_filter, filter_filter]
  have h3 : #{d : E × Bool | at' ends d = v ∧ ¬ S d.1 = d.2} = 2 := by omega
  rw [h1, h3]
  norm_num

omit [Fintype V] in
/-- The reversal of a balanced orientation. -/
theorem IsBalanced.not (h4 : IsFourRegular ends) {S : E → Bool} (hS : IsBalanced ends S) :
    IsBalanced ends fun e ↦ !S e := by
  classical
  intro v
  have h2 : #{e | ends e (S e) = v} + #{e | ends e (!S e) = v} = 4 := by
    rw [← h4 v, ← card_filter_add_card_filter_not (s := {d : E × Bool | at' ends d = v})
      (fun d ↦ S d.1 = d.2), filter_filter, filter_filter]
    congr 1
    · refine card_nbij' (fun e ↦ (e, S e)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
      · intro e he
        have he : ends e (S e) = v := by simpa using he
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he, rfl⟩)
      · rintro ⟨e, b⟩ hd
        obtain ⟨h2, h3⟩ : at' ends (e, b) = v ∧ S e = b := by simpa using hd
        subst h3
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h2⟩)
      · rintro ⟨e, b⟩ hd
        obtain ⟨h2, h3⟩ : at' ends (e, b) = v ∧ S e = b := by simpa using hd
        simp [h3]
    · refine card_nbij' (fun e ↦ (e, !S e)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
      · intro e he
        have he : ends e (!S e) = v := by simpa using he
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he, by simp⟩)
      · rintro ⟨e, b⟩ hd
        obtain ⟨h2, h3⟩ : at' ends (e, b) = v ∧ ¬ S e = b := by simpa using hd
        have h3 : (!S e) = b := by
          revert h3
          cases S e <;> cases b <;> simp
        subst h3
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h2⟩)
      · rintro ⟨e, b⟩ hd
        obtain ⟨h2, h3⟩ : at' ends (e, b) = v ∧ ¬ S e = b := by simpa using hd
        have h3 : (!S e) = b := by
          revert h3
          cases S e <;> cases b <;> simp
        simp [h3]
  have h3 := hS v
  exact Nat.add_left_cancel (h2.trans (by rw [h3]) : _ = #{e | ends e (S e) = v} + 2)

omit [Fintype V] [DecidableEq V] in
theorem affine_not (α : ℂ) (β : E → ℂ) (S : E → Bool) :
    affine α β (fun e ↦ !S e) = α - ∑ e, β e * complexSign (S e) := by
  rw [affine, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun e _ ↦ by cases S e <;> simp [complexSign]

/-- **An affine function that vanishes on all balanced orientations**: the constant is zero, and the
linear part vanishes on all flows. -/
theorem eq_zero_of_affine [Nonempty V] (h4 : IsFourRegular ends) (hc : IsConnected ends) {α : ℂ}
    {β : E → ℂ} (h : ∀ S, IsBalanced ends S → affine α β S = 0) :
    α = 0 ∧ ∀ z, IsFlow ends z → ∑ e, β e * z e = 0 := by
  classical
  obtain ⟨S, hS, hS'⟩ := exists_isBalanced h4
  have h1 := h S hS
  have h2 := h _ hS'
  rw [affine_not] at h2
  rw [affine] at h1
  have h3 : α = 0 := by linear_combination (h1 + h2) / 2
  subst h3
  obtain ⟨φ, hφ⟩ := exists_potential (β := β) h4 hc fun S hS ↦ by simpa [affine] using h S hS
  refine ⟨rfl, fun z hz ↦ ?_⟩
  have h5 : ∑ e, β e * z e = ∑ d : E × Bool, φ (at' ends d) * onEnds z d := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool, hφ e]
    simp [at', onEnds, complexSign]
    ring
  rw [h5, ← sum_fiberwise univ (at' ends)]
  refine sum_eq_zero fun v _ ↦ ?_
  rw [← mul_zero (φ v), ← hz v, mul_sum]
  exact sum_congr rfl fun d hd ↦ by rw [(mem_filter.mp hd).2]

/-! ### Flows and affine functions on the split graph -/

omit [Fintype V] [DecidableEq V] in
theorem sum_edges [Fintype (Away x)] (h : Star ends v x) (f : E → ℂ) :
    ∑ e, f e = ∑ e : Away x, f e.1 + ∑ k, f (x k).1 := by
  rw [← (starEquiv h).symm.sum_comp, Fintype.sum_sum_type]
  rfl

theorem sum_slots (f : Fin 4 → ℂ) : ∑ k, f k = ∑ i, (f (slot i true) + f (slot i false)) := by
  rw [Fin.sum_univ_four, Fintype.sum_bool]
  simp only [slot]
  simp
  ring

omit [Fintype E] in
theorem sum_split [Fintype (Away x ⊕ Bool)] [Fintype (Away x)] (f : Away x ⊕ Bool → ℂ) :
    ∑ e, f e = ∑ e, f (Sum.inl e) + ∑ i, f (Sum.inr i) := by
  convert Fintype.sum_sum_type f

/-- The flow on the split graph. -/
def restrictFlow (x : Fin 4 → E × Bool) (z : E → ℂ) : Away x ⊕ Bool → ℂ
  | Sum.inl e => z e.1
  | Sum.inr i => -onEnds z (x (slot i true))

omit [Fintype E] in
theorem onEnds_restrictFlow {z : E → ℂ} (hz : IsPaired x z) (d : (Away x ⊕ Bool) × Bool) :
    onEnds (restrictFlow x z) d = onEnds z (oldEnd x d) := by
  rcases d with ⟨e | i, b⟩
  · rfl
  · simp only [oldEnd, onEnds_flip]
    have h1 := hz i
    cases b
    · have h2 : onEnds (restrictFlow x z) (Sum.inr i, false) = onEnds z (x (slot i true)) := by
        simp [onEnds, restrictFlow, complexSign]
      rw [h2]
      linear_combination h1
    · simp [onEnds, restrictFlow, complexSign]

omit [Fintype V] in
theorem isFlow_restrictFlow [Fintype (Away x ⊕ Bool)] (h : Star ends v x) {z : E → ℂ}
    (hz : IsPaired x z) (hf : IsFlow ends z) : IsFlow (splitEnds h) (restrictFlow x z) := by
  classical
  rintro ⟨w, hw⟩
  rw [← hf w]
  refine sum_bij (fun d _ ↦ oldEnd x d) (fun d hd ↦ ?_)
    (fun d _ d' _ hdd ↦ oldEnd_injective h hdd) (fun d hd ↦ ?_) fun d _ ↦ onEnds_restrictFlow hz d
  · refine mem_filter.mpr ⟨mem_univ _, (at'_oldEnd h d).trans ?_⟩
    exact congrArg Subtype.val (mem_filter.mp hd).2
  · have hd := (mem_filter.mp hd).2
    obtain ⟨d', rfl⟩ := exists_oldEnd h (hd ▸ hw)
    exact ⟨d', mem_filter.mpr ⟨mem_univ _, Subtype.ext ((at'_oldEnd h d').symm.trans hd)⟩, rfl⟩

/-- The linear function on the split graph. -/
def restrictLinear (x : Fin 4 → E × Bool) (β : E → ℂ) : Away x ⊕ Bool → ℂ
  | Sum.inl e => β e.1
  | Sum.inr i => onEnds β (x (slot i false)) - onEnds β (x (slot i true))

omit [Fintype V] [DecidableEq V] in
theorem sum_restrictLinear [Fintype (Away x ⊕ Bool)] (h : Star ends v x) (β : E → ℂ) {z : E → ℂ}
    (hz : IsPaired x z) :
    ∑ e, restrictLinear x β e * restrictFlow x z e = ∑ e, β e * z e := by
  classical
  have : Fintype (Away x) := Fintype.ofFinite _
  rw [sum_edges h, sum_slots, sum_split]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← onEnds_mul_onEnds, ← onEnds_mul_onEnds]
  simp only [restrictLinear, restrictFlow]
  linear_combination onEnds β (x (slot i false)) * -hz i

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem isPaired_dir_iff {S : E → Bool} :
    IsPaired x (fun e ↦ complexSign (S e)) ↔ Passes x S := by
  refine forall_congr' fun i ↦ ?_
  rw [onEnds_dir, onEnds_dir]
  by_cases h1 : S (x (slot i true)).1 = (x (slot i true)).2 <;>
    by_cases h2 : S (x (slot i false)).1 = (x (slot i false)).2 <;> simp [h1, h2]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem restrictFlow_extend (h : Star ends v x) (S : Away x ⊕ Bool → Bool) :
    restrictFlow x (fun e ↦ complexSign (extend h S e)) = fun e ↦ complexSign (S e) := by
  funext e
  rcases e with e | i
  · simp only [restrictFlow]
    rw [show extend h S e.1 = S (Sum.inl e) from glueStar_away _ _ _ _]
  · simp only [restrictFlow]
    rw [onEnds_dir, extend_slot]
    cases S (Sum.inr i) <;> simp [complexSign]

omit [Fintype V] [DecidableEq V] in
theorem affine_restrictLinear [Fintype (Away x ⊕ Bool)] (h : Star ends v x) (α : ℂ) (β : E → ℂ)
    (S : Away x ⊕ Bool → Bool) :
    affine α (restrictLinear x β) S = affine α β (extend h S) := by
  have h1 := sum_restrictLinear h β (isPaired_dir_iff.mpr (passes_extend h S))
  rw [restrictFlow_extend] at h1
  rw [affine, affine, h1]

/-- The linear function on the graph from one on the split graph. -/
def extendLinear (h : Star ends v x) (β : Away x ⊕ Bool → ℂ) : E → ℂ :=
  glueStar h (fun e ↦ β (Sum.inl e)) fun k ↦
    if sideOf k then -(complexSign (x k).2 * β (Sum.inr (pairOf k))) else 0

omit [Fintype V] [DecidableEq V] in
theorem affine_extendLinear [Fintype (Away x ⊕ Bool)] (h : Star ends v x) (α : ℂ)
    (β : Away x ⊕ Bool → ℂ) (S : Away x ⊕ Bool → Bool) :
    affine α (extendLinear h β) (extend h S) = affine α β S := by
  classical
  have : Fintype (Away x) := Fintype.ofFinite _
  rw [affine, affine, sum_edges h, sum_slots, sum_split]
  congr 2
  · refine sum_congr rfl fun e _ ↦ ?_
    rw [extendLinear, glueStar_away, show extend h S e.1 = S (Sum.inl e) from glueStar_away _ _ _ _]
  · refine sum_congr rfl fun i _ ↦ ?_
    have h1 := congrFun (restrictFlow_extend h S) (Sum.inr i)
    simp only [restrictFlow, onEnds] at h1
    rw [extendLinear, glueStar_star, glueStar_star, sideOf_slot, sideOf_slot, pairOf_slot, ← h1]
    simp
    ring

/-- **An affine function that vanishes on the balanced orientations that pass through a vertex.** -/
theorem eq_zero_of_affine_passes [Nontrivial V] [Fintype (Away x ⊕ Bool)] (h : Star ends v x)
    (h4 : IsFourRegular ends) (hc : IsConnected (splitEnds h)) {α : ℂ} {β : E → ℂ}
    (h0 : ∀ S, IsBalanced ends S → Passes x S → affine α β S = 0) :
    α = 0 ∧ ∀ z, IsFlow ends z → IsPaired x z → ∑ e, β e * z e = 0 := by
  classical
  have : Nonempty {w // w ≠ v} := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨w, hw⟩
  obtain ⟨h1, h2⟩ := eq_zero_of_affine (isFourRegular_split h h4) hc (α := α)
    (β := restrictLinear x β) fun S hS ↦ by
      rw [affine_restrictLinear h]
      exact h0 _ (hS.extend h) (passes_extend h S)
  exact ⟨h1, fun z hz hp ↦ by
    rw [← sum_restrictLinear h β hp]
    exact h2 _ (isFlow_restrictFlow h hp hz)⟩

/-! ### Relations and gauges -/

open Classical in
/-- The coefficients of a relation between the states of the balanced orientations. -/
def IsRelation [LinearOrder E] (ends : E → Bool → V) (c : (E → Bool) → ℂ) : Prop :=
  ∑ S with IsBalanced ends S, c S • ket ends S = 0

/-- Signs for which the affine functions are relations. -/
def IsGauge [LinearOrder E] (ends : E → Bool → V) (ε : (E → Bool) → ℂ) : Prop :=
  (∀ S, ε S = 1 ∨ ε S = -1) ∧ ∀ α β, IsRelation ends fun S ↦ ε S * affine α β S

/-- **All relations are affine**, up to the signs. -/
def IsExact [LinearOrder E] (ends : E → Bool → V) : Prop :=
  ∀ ε, IsGauge ends ε → ∀ c, IsRelation ends c →
    ∃ α β, ∀ S, IsBalanced ends S → c S = ε S * affine α β S

theorem exists_isGauge [LinearOrder E] [Nonempty V] (ends : E → Bool → V) :
    ∃ ε, IsGauge ends ε :=
  exists_sign_relation ends

theorem IsGauge.mul_self [LinearOrder E] {ε : (E → Bool) → ℂ} (hε : IsGauge ends ε)
    (S : E → Bool) : ε S * ε S = 1 := by
  rcases hε.1 S with h | h <;> simp [h]

theorem IsRelation.sub [LinearOrder E] {c c' : (E → Bool) → ℂ} (h : IsRelation ends c)
    (h' : IsRelation ends c') : IsRelation ends fun S ↦ c S - c' S := by
  simp only [IsRelation, sub_smul, sum_sub_distrib] at h h' ⊢
  rw [h, h', sub_zero]

omit [Fintype V] in
/-- Two edge ends at a vertex can point in different ways. -/
theorem exists_isBalanced_ne (h4 : IsFourRegular ends) {d d' : E × Bool} (hd : d ≠ d')
    (hat : at' ends d = at' ends d') :
    ∃ S, IsBalanced ends S ∧ (S d.1 = d.2 ↔ ¬ S d'.1 = d'.2) := by
  classical
  have hpair (u : V) : ∃ p : Equiv.Perm (E × Bool), (∀ y, p (p y) = y) ∧
      (∀ y, at' ends y = u → p y ≠ y ∧ at' ends (p y) = u) ∧ (at' ends d = u → p d = d') := by
    by_cases hu : at' ends d = u
    · obtain ⟨p, p1, p2, p3⟩ := exists_pairing h4 u d d' hd hu (hat ▸ hu)
      exact ⟨p, p1, p2, fun _ ↦ p3⟩
    · have h6 : 1 < #{y : E × Bool | at' ends y = u} := by rw [h4 u]; norm_num
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h6
      obtain ⟨p, p1, p2, -⟩ := exists_pairing h4 u a b hab (by simpa using ha) (by simpa using hb)
      exact ⟨p, p1, p2, fun h ↦ absurd h hu⟩
  choose p p1 p2 p3 using hpair
  set τ : E × Bool → E × Bool := fun y ↦ p (at' ends y) y with hτ
  have hat' (y : E × Bool) : at' ends (τ y) = at' ends y := (p2 _ y rfl).2
  have hττ (y : E × Bool) : τ (τ y) = y := by
    change p (at' ends (τ y)) (τ y) = y
    rw [hat']
    exact p1 _ y
  obtain ⟨χ, c1, c2⟩ := exists_colouring_of_involutive (ι := flipDir) (τ :=
      τ) flipDir_flipDir hττ flipDir_ne
    fun y ↦ (p2 _ y rfl).1
  refine ⟨_, isBalanced_of_colouring h4 hττ hat' c1 c2, ?_⟩
  have key (y : E × Bool) : χ (y.1, true) = y.2 ↔ χ y = true := by
    rcases y with ⟨e, b⟩
    have := c1 (e, true)
    simp only [flipDir, Bool.not_true] at this
    cases b
    · rw [this]
      cases χ (e, true) <;> simp
    · exact Iff.rfl
  rw [key, key, ← p3 _ rfl]
  change _ ↔ ¬ χ (τ d) = true
  rw [c2]
  cases χ d <;> simp

omit [Fintype V] in
/-- A function with values `±1` whose products with the directions of the edges are all affine is
constant. -/
theorem eq_const_of_affine [Nonempty V] (h4 : IsFourRegular ends) {r : (E → Bool) → ℂ}
    (hr : ∀ S, IsBalanced ends S → r S = 1 ∨ r S = -1)
    (h0 : ∃ α β, ∀ S, IsBalanced ends S → r S = affine α β S)
    (h1 : ∀ e, ∃ α β, ∀ S, IsBalanced ends S → r S * complexSign (S e) = affine α β S) :
    ∃ ρ : ℂ, (ρ = 1 ∨ ρ = -1) ∧ ∀ S, IsBalanced ends S → r S = ρ := by
  classical
  obtain ⟨α, β, h0⟩ := h0
  have hsum (S : E → Bool) (hS : IsBalanced ends S) : r S + r (fun e ↦ !S e) = 2 * α := by
    rw [h0 S hS, h0 _ (hS.not h4), affine_not, affine]
    ring
  obtain ⟨S₀, hS₀, -⟩ := exists_isBalanced h4
  by_cases hα : α = 0
  · -- the odd case is impossible
    exfalso
    have hodd (S : E → Bool) (hS : IsBalanced ends S) : r (fun e ↦ !S e) = -r S := by
      have := hsum S hS
      rw [hα] at this
      linear_combination this
    have h2 (e : E) : ∃ a : ℂ, ∀ S, IsBalanced ends S → r S * complexSign (S e) = a := by
      obtain ⟨a, b, h3⟩ := h1 e
      refine ⟨a, fun S hS ↦ ?_⟩
      have h5 := h3 S hS
      have h6 := h3 _ (hS.not h4)
      rw [hodd S hS, affine_not] at h6
      rw [affine] at h5
      have h7 : complexSign (!S e) = -complexSign (S e) := by cases S e <;> simp [complexSign]
      rw [h7] at h6
      linear_combination (h5 + h6) / 2
    choose a ha using h2
    -- the relative direction of two edge ends does not depend on the orientation
    have h3 (d d' : E × Bool) (S S' : E → Bool) (hS : IsBalanced ends S)
        (hS' : IsBalanced ends S') (h5 : S d.1 = d.2 ↔ ¬ S d'.1 = d'.2) :
        S' d.1 = d.2 ↔ ¬ S' d'.1 = d'.2 := by
      have h6 (T : E → Bool) (hT : IsBalanced ends T) :
          complexSign (T d.1) * complexSign (T d'.1) = a d.1 * a d'.1 := by
        have h7 : r T * r T = 1 := by rcases hr T hT with h | h <;> simp [h]
        rw [← ha d.1 T hT, ← ha d'.1 T hT]
        linear_combination -(complexSign (T d.1) * complexSign (T d'.1)) * h7
      have h7 := (h6 S hS).trans (h6 S' hS').symm
      revert h5 h7
      cases S d.1 <;> cases S d'.1 <;> cases S' d.1 <;> cases S' d'.1 <;> cases d.2 <;>
        cases d'.2 <;> simp [complexSign] <;> norm_num
    obtain ⟨v⟩ := ‹Nonempty V›
    have h5 : 2 < #{d : E × Bool | at' ends d = v} := by rw [h4 v]; norm_num
    obtain ⟨d₁, d₂, d₃, m1, m2, m3, n12, n13, n23⟩ := two_lt_card_iff.mp h5
    simp only [mem_filter, mem_univ, true_and] at m1 m2 m3
    obtain ⟨S₁, b1, k1⟩ := exists_isBalanced_ne h4 n12 (m1.trans m2.symm)
    obtain ⟨S₂, b2, k2⟩ := exists_isBalanced_ne h4 n13 (m1.trans m3.symm)
    obtain ⟨S₃, b3, k3⟩ := exists_isBalanced_ne h4 n23 (m2.trans m3.symm)
    have g1 := h3 _ _ _ S₀ b1 hS₀ k1
    have g2 := h3 _ _ _ S₀ b2 hS₀ k2
    have g3 := h3 _ _ _ S₀ b3 hS₀ k3
    tauto
  · have h2 : α = 1 ∨ α = -1 := by
      have h3 := hsum S₀ hS₀
      rcases hr S₀ hS₀ with h5 | h5 <;> rcases hr _ (hS₀.not h4) with h6 | h6 <;>
        rw [h5, h6] at h3
      · exact Or.inl (by linear_combination -h3 / 2)
      · exact absurd (by linear_combination -h3 / 2) hα
      · exact absurd (by linear_combination -h3 / 2) hα
      · exact Or.inr (by linear_combination -h3 / 2)
    refine ⟨α, h2, fun S hS ↦ ?_⟩
    have h3 := hsum S hS
    rcases h2 with h2 | h2 <;> rcases hr S hS with h5 | h5 <;>
      rcases hr _ (hS.not h4) with h6 | h6 <;> rw [h2, h5, h6] at h3 <;> norm_num at h3 <;>
      rw [h5, h2]

/-- **Relations are affine on the orientations that pass through a vertex**, if all relations of the
split graph are affine. -/
theorem affine_on_passes [LinearOrder E] [Nontrivial V] [Fintype (Away x ⊕ Bool)]
    [LinearOrder (Away x ⊕ Bool)] (h : Star ends v x) (h4 : IsFourRegular ends)
    (hex : IsExact (splitEnds h)) {ε : (E → Bool) → ℂ} (hε : IsGauge ends ε)
    {c : (E → Bool) → ℂ} (hc : IsRelation ends c) :
    ∃ α β, ∀ S, IsBalanced ends S → Passes x S → c S = ε S * affine α β S := by
  classical
  have : Nonempty {w // w ≠ v} := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact ⟨w, hw⟩
  obtain ⟨ε', hε'⟩ := exists_isGauge (splitEnds h)
  obtain ⟨η, hη, hsplit⟩ : ∃ η : (Away x ⊕ Bool → Bool) → ℂ, (∀ S, η S = 1 ∨ η S = -1) ∧
      ∀ c, IsRelation ends c → IsRelation (splitEnds h) fun S ↦ c (extend h S) * η S := by
    obtain ⟨η, hη, hs⟩ := exists_split_relation h
    refine ⟨η, hη, fun c hc ↦ ?_⟩
    have h1 := hs c (by unfold IsRelation at hc; convert hc)
    unfold IsRelation
    convert h1
  have h4' := isFourRegular_split h h4
  have hηη (S : Away x ⊕ Bool → Bool) : η S * η S = 1 := by rcases hη S with h | h <;> simp [h]
  -- the relative sign of the two gauges
  set r : (Away x ⊕ Bool → Bool) → ℂ := fun S ↦ ε (extend h S) * η S * ε' S with hrdef
  have hrel (α : ℂ) (β : E → ℂ) : ∃ α' β', ∀ S, IsBalanced (splitEnds h) S →
      r S * affine α β (extend h S) = affine α' β' S := by
    obtain ⟨α', β', h1⟩ := hex ε' hε' (fun S ↦ ε (extend h S) * affine α β (extend h S) * η S)
      (hsplit (fun S ↦ ε S * affine α β S) (hε.2 α β))
    refine ⟨α', β', fun S hS ↦ ?_⟩
    have h2 := h1 S hS
    simp only [hrdef]
    linear_combination ε' S * h2 + affine α' β' S * hε'.mul_self S
  obtain ⟨ρ, hρ, h1⟩ := eq_const_of_affine (ends := splitEnds h) (r := r) h4' (fun S _ ↦ by
      simp only [hrdef]
      rcases hε.1 (extend h S) with h1 | h1 <;> rcases hη S with h2 | h2 <;>
        rcases hε'.1 S with h3 | h3 <;> simp [h1, h2, h3]) (by
      obtain ⟨α, β, h1⟩ := hrel 1 0
      exact ⟨α, β, fun S hS ↦ by simpa [affine] using h1 S hS⟩) fun e ↦ by
    obtain ⟨α, β, h1⟩ := hrel 0 (extendLinear h (Pi.single e 1))
    refine ⟨α, β, fun S hS ↦ ?_⟩
    rw [← h1 S hS, affine_extendLinear, affine, sum_eq_single e (fun e' _ he ↦ by
      rw [Pi.single_eq_of_ne he, zero_mul]) (by simp)]
    simp
  obtain ⟨α, β, h2⟩ := hex ε' hε' (fun S ↦ c (extend h S) * η S) (hsplit c hc)
  have hρρ : ρ * ρ = 1 := by rcases hρ with h | h <;> simp [h]
  refine ⟨ρ * α, extendLinear h fun e ↦ ρ * β e, fun S hS hp ↦ ?_⟩
  have hS' : IsBalanced (splitEnds h) (restrict x S) :=
    isBalanced_of_extend h (by rwa [extend_restrict h hp])
  have h3 := h1 _ hS'
  have h5 := h2 _ hS'
  simp only [hrdef] at h3
  rw [extend_restrict h hp] at h3 h5
  have h6 : affine (ρ * α) (extendLinear h fun e ↦ ρ * β e) S = ρ * affine α β (restrict x S) := by
    conv_lhs => rw [← extend_restrict h hp]
    rw [affine_extendLinear, affine, affine, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun e _ ↦ by ring
  rw [h6, ← h3]
  have h7 := hηη (restrict x S)
  have h8 := hε'.mul_self (restrict x S)
  have h9 := hε.mul_self S
  linear_combination η (restrict x S) * h5 - c S * h7 -
    η (restrict x S) * ε' (restrict x S) * affine α β (restrict x S) * h9

end ManyBody.EulerianState
