/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterLift

/-!
# Good cells of the histories of events, from the paths of links and matter variables

Consider histories of events of the theory in two fields on any finite lattice, with slabs of `2 r`
steps, and the paths of the links and matter variables (`LGT.MatterVariables.eventPath`). Divide
each slab into two halves.

* `LGT.MatterVariables.HasRegime`: a plaquette or link is in the confinement regime (`false`) in a
  half slab if its links change and it satisfies no constraint, and in the Higgs regime (`true`) if
  its links are aligned and the matter variables at its vertices constant.
* `LGT.MatterVariables.isKind_of_hasRegime`: **a cell in the same regime in both halves of a slab
  is clean in confinement, and fixed in the Higgs regime**, in the sense of
  `LGT.EventHistory.IsKind`.
-/

open Finset Function

noncomputable section

namespace LGT.MatterVariables

open GroupElement EventHistory Surface

variable {G : Type*} [Group G] {V E P : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x}

/-- **The regime of a cell in the half slab `n`.** -/
def HasRegime (plaq : P → Σ x, Λ.Path x x) (r : ℕ) (U : ℕ → E ⊕ V → G) (c : P ⊕ E) (n : ℕ) :
    Bool → Prop
  | false => (∀ e ∈ twoFieldSupp Λ plaq c, U (r * n + r) (.inl e) ≠ U (r * n) (.inl e)) ∧
      ∀ j ≤ r, ¬ Holds plaq c (U (r * n + j)) ∧
        ∀ e ∈ twoFieldSupp Λ plaq c, ¬ Holds plaq (.inr e) (U (r * n + j))
  | true => ∀ j ≤ r, (∀ e ∈ twoFieldSupp Λ plaq c, Holds plaq (.inr e) (U (r * n + j))) ∧
      ∀ v, c ∈ cellsAt Λ plaq v → U (r * n + j) (.inr v) = U (r * n) (.inr v)

variable {N r : ℕ} {h : History E V (P ⊕ E) G G (steps N r)} {κ : Bool}

theorem dress_eventPath (T : ℕ) : dress Λ (eventPath Λ h T) =
    fun e ↦ val (gaugeLines G Λ) h e T :=
  proj_path (𝓛 := gaugeLines G Λ) dress_bare dress_liftStep h T

theorem eventPath_vertex (T : Fin (steps N r)) (v : V) :
    eventPath Λ h (T + 1) (.inr v) = eventPath Λ h T (.inr v) * ((h.turn v T).getD 1)⁻¹ := by
  rw [eventPath, path_succ]
  rfl

theorem eventPath_link (T : Fin (steps N r)) (e : E) (hn : h.new e T = none) :
    eventPath Λ h (T + 1) (.inl e) = eventPath Λ h T (.inl e) := by
  rw [eventPath, path_succ]
  change liftLink (h.new e T) _ _ _ = _
  rw [hn]
  rfl

/-- A marked constraint holds. -/
theorem holds_eventPath (hv : Valid (gaugeLines G Λ) (twoFieldSat Λ plaq) h) {c : P ⊕ E}
    {T : Fin (steps N r)} (hc : h.mark c T = true) : Holds plaq c (eventPath Λ h (T + 1)) := by
  unfold Holds
  rw [dress_eventPath]
  exact hv c T hc

/-- A step of a slab is in one of the halves. -/
theorem exists_half (hr : 0 < r) {t : ℕ} {T : Fin (steps N r)} (hT : slab T = t) :
    ∃ (b : Bool) (j : ℕ), j < r ∧ (T : ℕ) = r * (2 * t + b.toNat) + j := by
  have h2 := Nat.div_add_mod (T : ℕ) (2 * r)
  have h3 := Nat.mod_lt (T : ℕ) (show 0 < 2 * r by omega)
  unfold slab at hT
  rw [hT] at h2
  have h5 : r * (2 * t) = 2 * r * t := by ring
  generalize (T : ℕ) % (2 * r) = i at h2 h3
  by_cases h4 : i < r
  · exact ⟨false, i, h4, by rw [Bool.toNat_false, add_zero]; omega⟩
  · exact ⟨true, i - r, by omega, by rw [Bool.toNat_true, mul_add, mul_one]; omega⟩

theorem half_lt {t : ℕ} (ht : t ≤ N) (b : Bool) {j : ℕ} (hj : j < r) :
    r * (2 * t + b.toNat) + j < steps N r := by
  have h2 : (t + 1) * (2 * r) ≤ (N + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
  have h3 : r * (2 * t + b.toNat) + j < (t + 1) * (2 * r) := by
    have h4 : b.toNat ≤ 1 := Bool.toNat_le b
    have h5 : r * b.toNat ≤ r := by nlinarith
    nlinarith
  exact h3.trans_le h2

/-- A link that changes in a half slab is renewed there. -/
theorem exists_new {n : ℕ} (hn : ∀ j < r, r * n + j < steps N r) {e : E}
    (h2 : eventPath Λ h (r * n + r) (.inl e) ≠ eventPath Λ h (r * n) (.inl e)) :
    ∃ (j : ℕ) (hj : j < r) (y : G), h.new e ⟨r * n + j, hn j hj⟩ = some y := by
  by_contra! h3
  refine h2 ?_
  have h4 : ∀ j ≤ r, eventPath Λ h (r * n + j) (.inl e) = eventPath Λ h (r * n) (.inl e) :=
    fun j ↦ by
      induction j with
      | zero => exact fun _ ↦ rfl
      | succ j ih =>
        intro hj
        have h5 := eventPath_link (Λ := Λ) (h := h) ⟨r * n + j, hn j hj⟩ e
          (Option.eq_none_iff_forall_ne_some.2 (h3 j hj))
        exact h5.trans (ih (by omega))
  exact h4 r le_rfl

/-- **The kind of a cell** from its regime in both halves of the slab. -/
theorem isKind_of_hasRegime (hplaq : ∀ p, (plaq p).2.linkList ≠ []) (hr : 0 < r)
    (hv : Valid (gaugeLines G Λ) (twoFieldSat Λ plaq) h) {c : P ⊕ E} {t : ℕ} (ht : t ≤ N)
    (hb : ∀ b : Bool, HasRegime plaq r (eventPath Λ h) c (2 * t + b.toNat) κ) :
    IsKind (twoFieldGeometry G Λ plaq hplaq) 1 IsNeutral h c t κ := by
  cases κ with
  | false =>
    refine ⟨fun e he b ↦ ?_, fun c' T hc' hTt ↦ ?_⟩
    · obtain ⟨j, hj, y, hy⟩ := exists_new (fun j hj ↦ half_lt ht b hj) ((hb b).1 e he)
      set T : Fin (steps N r) := ⟨_, half_lt ht b hj⟩ with hTd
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
        refine ((hb b).2 (j + 1) hj).2 e he ?_
        have h8 := congrFun (dress_eventPath (Λ := Λ) (h := h) (T + 1)) e
        rw [val_succ, hy] at h8
        exact h8.trans hy1
    · obtain rfl : c' = c := hc'
      obtain ⟨b, j, hj, h2⟩ := exists_half hr hTt
      by_contra hm
      have h3 := holds_eventPath hv (Bool.eq_true_of_not_eq_false hm)
      rw [h2] at h3
      exact ((hb b).2 (j + 1) hj).1 h3
  | true =>
    refine ⟨fun e he T hTt ↦ ?_, fun v hcv T hTt ↦ ?_⟩ <;>
      obtain ⟨b, j, hj, h2⟩ := exists_half hr hTt
    · have h3 : ∀ i ≤ r, val (gaugeLines G Λ) h e (r * (2 * t + b.toNat) + i) = 1 := fun i hi ↦
        (congrFun (dress_eventPath (Λ := Λ) (h := h) _) e).symm.trans ((hb b i hi).1 e he)
      rw [h2]
      exact ⟨h3 j hj.le, h3 (j + 1) hj⟩
    · have h4 := eventPath_vertex (Λ := Λ) (h := h) T v
      have h5 := (hb b (j + 1) hj).2 v hcv
      rw [h2, (hb b j hj.le).2 v hcv, add_assoc, h5] at h4
      exact inv_eq_one.1 (left_eq_mul.1 h4)

end LGT.MatterVariables

end
