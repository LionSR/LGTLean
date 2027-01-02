/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldLift

/-!
# Good cells of the histories of events, from the regimes of the plaquettes

Consider histories of events of the theory in two fields on the `L × L` torus with slabs of `2 r`
steps, and the paths of the links and matter variables (`LGT.MatterCells.eventPath`). Divide each
slab into two halves. A plaquette in a half slab is a *box*; it is in the confinement or in the
Higgs regime (`LGT.MatterCells.HasPhase`), or it is off.

* `LGT.MatterCells.isKind_of_hasPhase`: **if a plaquette is in the same regime in both halves of a
  slab, then the cells of its constraints are clean in confinement, and fixed in the Higgs regime**,
  in the sense of `LGT.EventHistory.IsKind`.
* `LGT.MatterCells.exists_off`: **if a cell is not good for some copies of valid histories, then in
  one of them there is a box that is off**, which has a vertex in common with the plaquette of the
  cell and is at most three half slabs away.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells EventHistory Surface

variable {G : Type*} [Group G] {L : ℕ}

/-! ### The regimes of the boxes -/

/-- **The plaquette is in the confinement regime** (`false`) **or in the Higgs regime** (`true`) in
the half slab `n`. -/
def HasPhase (r : ℕ) (U : ℕ → Var L → G) (p : ZMod L × ZMod L) (n : ℕ) (κ : Bool) : Prop :=
  LinkHistory.IsGoodCell bd Sat var con (fun j ↦ U (r * n + j)) p (bif κ then var p else ∅) 0 r

theorem exists_hasPhase {ok : Bool → Prop} {r : ℕ} {U : ℕ → Var L → G} {p : ZMod L × ZMod L} {n : ℕ}
    (h : ¬ IsOff ok r p fun j ↦ U (r * n + j)) : ∃ κ, ok κ ∧ HasPhase r U p n κ := by
  unfold IsOff at h
  push Not at h
  obtain ⟨O, ⟨κ, hκ, rfl⟩, h1⟩ := h
  exact ⟨κ, hκ, h1⟩

variable {r : ℕ} {U : ℕ → Var L → G} {p p' : ZMod L × ZMod L} {n : ℕ} {κ κ' : Bool}

/-- A constraint of the plaquette holds in the Higgs regime and not in confinement. -/
theorem HasPhase.sat_iff (h : HasPhase r U p n κ) {c : Con L} (hc : c ∈ con p) {j : ℕ}
    (hj : j ≤ r) : Sat c (U (r * n + j)) ↔ κ = true := by
  refine ((h.1 j (Nat.zero_le j) hj).2 c hc).trans ?_
  cases κ with
  | false =>
    refine iff_of_false (fun h1 ↦ ?_) (by simp)
    have h2 : ∃ x, x ∈ bd c := by
      rcases c with p | e
      exacts [⟨_, inl_mem_links.2 (by simp [plaquetteLinks] : (p, false) ∈ plaquetteLinks p)⟩,
        ⟨.inl e, by simp [bd]⟩]
    obtain ⟨x, hx⟩ := h2
    exact notMem_empty x (h1 hx)
  | true => exact iff_of_true (bd_subset_var p c hc) rfl

/-- A variable of the plaquette is constant in the Higgs regime. -/
theorem HasPhase.eq_start (h : HasPhase r U p n true) {x : Var L} (hx : x ∈ var p) {j : ℕ}
    (hj : j ≤ r) : U (r * n + j) x = U (r * n) x := (h.1 j (Nat.zero_le j) hj).1 x hx

/-- In confinement it changes. -/
theorem HasPhase.ne_start (h : HasPhase r U p n false) {x : Var L} (hx : x ∈ var p) :
    U (r * n + r) x ≠ U (r * n) x := h.2 x hx (notMem_empty x)

/-- **Two plaquettes with a common vertex are in the same regime.** -/
theorem HasPhase.eq_of_corner (h : HasPhase r U p n κ) (h' : HasPhase r U p' n κ')
    {v : ZMod L × ZMod L} (hv : v ∈ corners p) (hv' : v ∈ corners p') : κ = κ' := by
  have h1 := inr_mem_var.2 hv
  have h2 := inr_mem_var.2 hv'
  cases κ <;> cases κ'
  exacts [rfl, (h.ne_start h1 (h'.eq_start h2 le_rfl)).elim,
    (h'.ne_start h2 (h.eq_start h1 le_rfl)).elim, rfl]

/-- **A plaquette does not change its regime** from a half slab to the next one. -/
theorem HasPhase.eq_of_succ (h : HasPhase r U p n κ) (h' : HasPhase r U p (n + 1) κ') : κ = κ' := by
  have hc : (.inl p : Con L) ∈ con p := mem_insert_self _ _
  have h1 := h.sat_iff hc le_rfl
  have h2 := h'.sat_iff hc (Nat.zero_le r)
  rw [show r * (n + 1) + 0 = r * n + r by ring] at h2
  have h3 := h1.symm.trans h2
  cases κ <;> cases κ' <;> simp_all

/-! ### The cells of the events -/

/-- The plaquette of a cell. -/
def base : Con L → ZMod L × ZMod L := Sum.elim id Prod.fst

theorem mem_con_base (c : Con L) : c ∈ con (base c) := by
  rcases c with p | e
  · exact mem_insert_self _ _
  · refine mem_insert_of_mem (mem_map.2 ⟨e, ?_, rfl⟩)
    obtain ⟨p, _ | _⟩ := e <;> simp [base, plaquetteLinks]

theorem linkList_squarePlaquette (p : ZMod L × ZMod L) {e : (ZMod L × ZMod L) × Bool}
    (he : e ∈ (squarePlaquette p).linkList) : e ∈ plaquetteLinks p := by
  simpa [squarePlaquette, rectangularPlaquette, plaquetteLinks] using he

theorem mem_plaquetteLinks_of_supp {c : Con L} {e : (ZMod L × ZMod L) × Bool}
    (he : e ∈ twoFieldSupp (squareTorus L) (squareTorusPlaquettes L) c) :
    e ∈ plaquetteLinks (base c) := by
  rcases c with p | e'
  · exact linkList_squarePlaquette p he
  · obtain rfl : e = e' := he
    obtain ⟨p, _ | _⟩ := e <;> simp [base, plaquetteLinks]

theorem mem_corners_of_cellsAt {c : Con L} {v : ZMod L × ZMod L}
    (hv : c ∈ cellsAt (squareTorus L) (squareTorusPlaquettes L) v) : v ∈ corners (base c) := by
  obtain ⟨e, he, h1⟩ := hv
  have h2 := ends_mem_corners (mem_plaquetteLinks_of_supp he)
  rcases h1 with rfl | rfl
  · exact h2.1
  · rw [dst_eq]
    exact h2.2

theorem linkList_ne_nil (p : ZMod L × ZMod L) : (squareTorusPlaquettes L p).2.linkList ≠ [] := by
  simp [squarePlaquette, rectangularPlaquette]

variable (G L) in
/-- The cells of the torus. -/
abbrev torusGeometry := twoFieldGeometry G (squareTorus L) (squareTorusPlaquettes L) linkList_ne_nil

section Events

variable {N : ℕ} {h : History ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G (steps N r)}

theorem dress_eventPath (T : ℕ) : dress (eventPath h T) =
    fun e ↦ val (gaugeLines G (squareTorus L)) h e T :=
  proj_path (𝓛 := gaugeLines G (squareTorus L)) dress_bare dress_liftStep h T

theorem eventPath_vertex (T : Fin (steps N r)) (v : ZMod L × ZMod L) :
    eventPath h (T + 1) (.inr v) = eventPath h T (.inr v) * ((h.turn v T).getD 1)⁻¹ := by
  rw [eventPath, path_succ]
  rfl

theorem eventPath_link (T : Fin (steps N r)) (e : (ZMod L × ZMod L) × Bool)
    (hn : h.new e T = none) :
    eventPath h (T + 1) (.inl e) = eventPath h T (.inl e) := by
  rw [eventPath, path_succ]
  change liftLink (h.new e T) _ _ _ = _
  rw [hn]
  rfl

/-- A marked constraint holds. -/
theorem sat_eventPath (hv : Valid (gaugeLines G (squareTorus L))
      (twoFieldSat (squareTorus L) (squareTorusPlaquettes L)) h) {c : Con L} {T : Fin (steps N r)}
    (hc : h.mark c T = true) : Sat c (eventPath h (T + 1)) := by
  rw [sat_iff_dress, dress_eventPath]
  exact hv c T hc

/-- **The kind of a cell** from the regime of its plaquette in both halves of the slab. -/
theorem isKind_of_hasPhase (hr : 0 < r) (hv : Valid (gaugeLines G (squareTorus L))
      (twoFieldSat (squareTorus L) (squareTorusPlaquettes L)) h) {c : Con L} {t : ℕ} (ht : t ≤ N)
    (h0 : HasPhase r (eventPath h) (base c) (2 * t) κ)
    (h1 : HasPhase r (eventPath h) (base c) (2 * t + 1) κ) :
    IsKind (torusGeometry G L) 1 IsNeutral h c t κ := by
  have hlt : ∀ (b : Bool) (j : ℕ), j < r → r * (2 * t + b.toNat) + j < steps N r := fun b j hj ↦ by
    have h2 : (t + 1) * (2 * r) ≤ (N + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
    have h3 : r * (2 * t + b.toNat) + j < (t + 1) * (2 * r) := by
      have h4 : b.toNat ≤ 1 := Bool.toNat_le b
      have h5 : r * b.toNat ≤ r := by nlinarith
      nlinarith
    exact h3.trans_le h2
  have hb : ∀ b : Bool, HasPhase r (eventPath h) (base c) (2 * t + b.toNat) κ := fun b ↦ by
    cases b
    exacts [h0, h1]
  -- a step of the slab is in one of the halves
  have hT : ∀ T : Fin (steps N r), slab T = t → ∃ (b : Bool) (j : ℕ), j < r ∧
      (T : ℕ) = r * (2 * t + b.toNat) + j := fun T hT ↦ by
    have h2 := Nat.div_add_mod (T : ℕ) (2 * r)
    have h3 := Nat.mod_lt (T : ℕ) (show 0 < 2 * r by omega)
    unfold slab at hT
    rw [hT] at h2
    have h5 : r * (2 * t) = 2 * r * t := by ring
    generalize (T : ℕ) % (2 * r) = i at h2 h3
    by_cases h4 : i < r
    · exact ⟨false, i, h4, by rw [Bool.toNat_false, add_zero]; omega⟩
    · exact ⟨true, i - r, by omega, by rw [Bool.toNat_true, mul_add, mul_one]; omega⟩
  cases κ with
  | false =>
    refine ⟨fun e he b ↦ ?_, fun c' T hc' hTt ↦ ?_⟩
    · -- the link changes in this half of the slab
      have he1 := inl_mem_var.2 (mem_plaquetteLinks_of_supp he)
      have h2 := (hb b).ne_start he1
      obtain ⟨j, hj, h3⟩ : ∃ j < r, eventPath h (r * (2 * t + b.toNat) + j + 1) (.inl e) ≠
          eventPath h (r * (2 * t + b.toNat) + j) (.inl e) := by
        by_contra! h3
        refine h2 ?_
        have h4 : ∀ j ≤ r, eventPath h (r * (2 * t + b.toNat) + j) (.inl e) =
            eventPath h (r * (2 * t + b.toNat)) (.inl e) := fun j ↦ by
          induction j with
          | zero => exact fun _ ↦ rfl
          | succ j ih => exact fun hj ↦ (h3 j hj).trans (ih (by omega))
        exact h4 r le_rfl
      set T : Fin (steps N r) := ⟨_, hlt b j hj⟩ with hTd
      obtain ⟨y, hy⟩ : ∃ y, h.new e T = some y := by
        by_contra! h4
        exact h3 (eventPath_link T e (Option.eq_none_iff_forall_ne_some.2 h4))
      have h5 : r * (2 * t + b.toNat) + j = b.toNat * r + j + 2 * r * t := by ring
      have h6 : b.toNat * r + j < 2 * r := by
        have := Bool.toNat_le b
        nlinarith
      refine ⟨T, ?_, ?_, y, hy, fun hy1 ↦ ?_⟩
      · change (r * (2 * t + b.toNat) + j) / (2 * r) = t
        rw [h5, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h6, zero_add]
      · change decide (r ≤ (r * (2 * t + b.toNat) + j) % (2 * r)) = b
        rw [h5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h6]
        cases b
        · simp [hj]
        · simp
      · -- the value one would align the link
        have h7 := (hb b).sat_iff (c := .inr e) (j := j + 1) (by
          simp only [con, mem_insert, reduceCtorEq, mem_map, Embedding.inr_apply,
            Sum.inr.injEq, exists_eq_right, false_or]
          exact mem_plaquetteLinks_of_supp he) hj
        refine absurd (h7.1 ?_) (by simp)
        refine (aligned_iff e _).2 ?_
        have h8 := congrFun (dress_eventPath (h := h) (T + 1)) e
        rw [val_succ, hy] at h8
        exact h8.trans hy1
    · obtain rfl : c' = c := hc'
      obtain ⟨b, j, hj, h2⟩ := hT T hTt
      by_contra hm
      have h3 := sat_eventPath hv (Bool.eq_true_of_not_eq_false hm)
      rw [h2] at h3
      exact absurd (((hb b).sat_iff (mem_con_base c') (j := j + 1) hj).1 h3) (by simp)
  | true =>
    refine ⟨fun e he T hTt ↦ ?_, fun v hcv T hTt ↦ ?_⟩
    · obtain ⟨b, j, hj, h2⟩ := hT T hTt
      have h3 : ∀ i ≤ r, val (gaugeLines G (squareTorus L)) h e (r * (2 * t + b.toNat) + i) = 1 :=
        fun i hi ↦ by
          have h4 := ((hb b).sat_iff (c := .inr e) (j := i) (by
            simp only [con, mem_insert, reduceCtorEq, mem_map, Embedding.inr_apply,
              Sum.inr.injEq, exists_eq_right, false_or]
            exact mem_plaquetteLinks_of_supp he) hi).2 rfl
          exact (congrFun (dress_eventPath (h := h) _) e).symm.trans ((aligned_iff e _).1 h4)
      rw [h2]
      exact ⟨h3 j hj.le, h3 (j + 1) hj⟩
    · obtain ⟨b, j, hj, h2⟩ := hT T hTt
      have h3 := inr_mem_var.2 (mem_corners_of_cellsAt hcv)
      have h4 := eventPath_vertex (h := h) T v
      rw [h2, (hb b).eq_start h3 hj.le] at h4
      have h5 := (hb b).eq_start h3 (j := j + 1) hj
      rw [add_assoc, h5] at h4
      have h6 := left_eq_mul.1 h4
      exact inv_eq_one.1 h6

/-! ### Cells that are not good -/

/-- **A cell that is not good has a box near it that is off**, in one of the copies. -/
theorem exists_off {ok : Bool → Prop} {ι : Type*} (hr : 0 < r)
    {x : ι → History ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G (steps N r)}
    (hv : ∀ a, Valid (gaugeLines G (squareTorus L))
      (twoFieldSat (squareTorus L) (squareTorusPlaquettes L)) (x a)) {c : Con L × Fin (N + 1)}
    (hc : ¬ EventHistory.IsGoodCell (torusGeometry G L) 1 IsNeutral ok x c) :
    ∃ (a : ι) (p : ZMod L × ZMod L) (n : ℕ), (∃ v ∈ corners p, v ∈ corners (base c.1)) ∧
      2 * (c.2 : ℕ) ≤ n + 2 ∧ n ≤ 2 * c.2 + 3 ∧ n < 2 * (N + 1) ∧
        IsOff ok r p fun j ↦ eventPath (x a) (r * n + j) := by
  by_contra! hno
  refine hc fun a ↦ ?_
  obtain ⟨c, t⟩ := c
  have hcorner : ∀ c : Con L, ∃ v, v ∈ corners (base c) := fun c ↦ ⟨base c, by simp [corners]⟩
  have hph : ∀ (p : ZMod L × ZMod L) (n : ℕ), (∃ v ∈ corners p, v ∈ corners (base c)) →
      2 * (t : ℕ) ≤ n + 2 → n ≤ 2 * t + 3 → n < 2 * (N + 1) →
        ∃ κ, ok κ ∧ HasPhase r (eventPath (x a)) p n κ := fun p n h1 h2 h3 h4 ↦
    exists_hasPhase (hno a p n h1 h2 h3 h4)
  have hself : ∃ v ∈ corners (base c), v ∈ corners (base c) :=
    let ⟨v, hv⟩ := hcorner c
    ⟨v, hv, hv⟩
  -- the regime in the slab of the cell
  have ht := t.isLt
  obtain ⟨κ, hκ, h0⟩ := hph (base c) (2 * t) hself (by omega) (by omega) (by omega)
  obtain ⟨κ₁, -, h1⟩ := hph (base c) (2 * t + 1) hself (by omega) (by omega) (by omega)
  obtain rfl := h0.eq_of_succ h1
  have hk := isKind_of_hasPhase hr (hv a) (Nat.le_of_lt_succ ht) h0 h1
  refine ⟨⟨κ, hκ, hk⟩, ?_⟩
  rintro ⟨c', t'⟩ ⟨⟨v, hcv, hcv'⟩, hu1, hu2⟩ κ₂ κ₃ hk2 hk3
  have hcom : ∃ v ∈ corners (base c'), v ∈ corners (base c) :=
    ⟨v, mem_corners_of_cellsAt hcv', mem_corners_of_cellsAt hcv⟩
  have ht' := t'.isLt
  dsimp only at hu1 hu2 hk2 hk3
  obtain ⟨κ', -, h2⟩ := hph (base c') (2 * t') hcom (by omega) (by omega) (by omega)
  obtain ⟨κ₄, -, h3⟩ := hph (base c') (2 * t' + 1) hcom (by omega) (by omega) (by omega)
  obtain rfl := h2.eq_of_succ h3
  have hk' := isKind_of_hasPhase hr (hv a) (Nat.le_of_lt_succ ht') h2 h3
  -- the plaquette of the first cell in the slab of the second one
  have key : ∀ κ₅, HasPhase r (eventPath (x a)) (base c) (2 * t') κ₅ → κ₅ = κ := fun κ₅ h5 ↦ by
    rcases (by omega : (t' : ℕ) = t ∨ (t' : ℕ) = t + 1 ∨ (t : ℕ) = t' + 1) with h6 | h6 | h6
    · rw [h6] at h5
      exact (h5.eq_of_corner h0 hself.choose_spec.1 hself.choose_spec.1)
    · rw [h6] at h5
      exact (h1.eq_of_succ h5).symm
    · obtain ⟨κ₆, -, h7⟩ := hph (base c) (2 * t' + 1) hself (by omega) (by omega) (by omega)
      rw [h6] at h0
      exact (h5.eq_of_succ h7).trans (h7.eq_of_succ h0)
  obtain ⟨κ₅, -, h5⟩ := hph (base c) (2 * t') hself (by omega) (by omega) (by omega)
  have h6 := key κ₅ h5
  have h7 := h2.eq_of_corner h5 (mem_corners_of_cellsAt hcv') (mem_corners_of_cellsAt hcv)
  calc κ₂ = κ := IsKind.unique _ _ _ hk2 hk
    _ = κ' := (h7.trans h6).symm
    _ = κ₃ := IsKind.unique _ _ _ hk' hk3

end Events

end LGT.MatterCells

end
