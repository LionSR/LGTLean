/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Histories with renewals, moves and marks, and the exchange of two of them

There are finitely many links `e` with values in a set `G`, vertices `v`, and constraints `c` on the
values of a few links. A history with `n` steps (`LGT.EventHistory.History`) consists of

* a value of each link at the beginning;
* at each step for each vertex possibly a move `k`, which changes the values of the links at the
  vertex;
* then for each link possibly a renewal, with a new value;
* then for each constraint possibly a mark.

It is valid if each constraint holds at its marks (`LGT.EventHistory.Valid`). For a gauge theory the
moves are gauge transformations at a vertex.

Two histories `h`, `k` are exchanged on a part of the events: `LGT.EventHistory.exchange f h k` has
the events of `k` where the flag `f` is true and those of `h` elsewhere.

* `LGT.EventHistory.Fits`: conditions under which the values fit together. Away from a set of places
  (link, step) the flags of a link and of its vertices are equal and do not change in time. The set
  has two parts. In the *clean* part no constraint looks at the link, and before the link leaves
  this part it is renewed in both histories after the last change of a flag. In the *fixed* part the
  link has the same value `o` in both histories, and all moves at its vertices keep this value.
* `LGT.EventHistory.Fits.val_exchange`: **outside of the clean part the value of each link in the
  new history is that of the history from which its events are taken.**
* `LGT.EventHistory.Fits.valid_exchange`: so the exchange of two valid histories is valid.

In `docs/conjectures/large_group_two_fields.md`, section 9, the two parts are the cells of
confinement and of the Higgs regime on a surface between two times. The flags are for each line in
time and not for each cell, since a cell of the surface may contain lines of both sides.
-/

noncomputable section

namespace LGT.EventHistory

variable {E V C G K : Type*} {n : ℕ}

variable (E V G K) in
/-- **The links and how they move.** `move e r` is the change of the value of the link `e` for the
moves `r` of all vertices at one step; only the moves at the ends of `e` matter. -/
structure Lines where
  /-- The vertices whose moves change the link. -/
  ends : E → Set V
  /-- The change of the value of a link. -/
  move : E → (V → Option K) → G → G
  move_congr : ∀ e r r', (∀ v ∈ ends e, r v = r' v) → move e r = move e r'

variable (E V C G K n) in
/-- **A history with `n` steps**: the values at the beginning, and the events. -/
@[ext] structure History where
  /-- The values at the beginning. -/
  start : E → G
  /-- The moves of the vertices. -/
  turn : V → Fin n → Option K
  /-- The renewals of the links, with the new values. -/
  new : E → Fin n → Option G
  /-- The marks of the constraints. -/
  mark : C → Fin n → Bool

variable (𝓛 : Lines E V G K)

/-- The value of a link before the step `T`, that is after `T` steps. -/
def val (h : History E V C G K n) (e : E) : ℕ → G
  | 0 => h.start e
  | T + 1 => if hT : T < n then
      (h.new e ⟨T, hT⟩).getD (𝓛.move e (fun v ↦ h.turn v ⟨T, hT⟩) (val h e T))
    else val h e T

theorem val_succ (h : History E V C G K n) (e : E) (T : Fin n) : val 𝓛 h e (T + 1) =
    (h.new e T).getD (𝓛.move e (fun v ↦ h.turn v T) (val 𝓛 h e T)) := by
  rw [val, dite_eq_left T.isLt]

/-- **A history is valid** if each constraint holds at its marks, after the events of the step. -/
def Valid (sat : C → (E → G) → Prop) (h : History E V C G K n) : Prop :=
  ∀ c T, h.mark c T = true → sat c fun e ↦ val 𝓛 h e (T + 1)

variable (E V C n) in
/-- **The flags**: which events are taken from the other history. -/
structure Flags where
  /-- The flag of the value at the beginning. -/
  start : E → Bool
  /-- The flags of the moves. -/
  turn : V → Fin n → Bool
  /-- The flags of the renewals. -/
  new : E → Fin n → Bool
  /-- The flags of the marks. -/
  mark : C → Fin n → Bool

/-- **The exchange**: the events of `k` where the flag is true, and those of `h` elsewhere. -/
def exchange (f : Flags E V C n) (h k : History E V C G K n) : History E V C G K n where
  start e := bif f.start e then k.start e else h.start e
  turn v T := bif f.turn v T then k.turn v T else h.turn v T
  new e T := bif f.new e T then k.new e T else h.new e T
  mark c T := bif f.mark c T then k.mark c T else h.mark c T

/-- The exchange is an involution on pairs. -/
theorem exchange_exchange (f : Flags E V C n) (h k : History E V C G K n) :
    exchange f (exchange f h k) (exchange f k h) = h := by
  ext1 <;> funext x
  · simp only [exchange]
    cases f.start x <;> rfl
  all_goals
    funext T
    simp only [exchange]
  · cases f.turn x T <;> rfl
  · cases f.new x T <;> rfl
  · cases f.mark x T <;> rfl

/-- **Conditions under which the values fit together** after the exchange with the flags `f`.
`clean` and `fixed` are sets of places (link, step), `o` is the value in the fixed part, and
`supp c` the links in the constraint `c`. All conditions are symmetric in the two histories. -/
structure Fits (supp : C → Set E) (o : G) (f : Flags E V C n) (clean fixed : E → Fin n → Prop)
    (h k : History E V C G K n) : Prop where
  /-- Outside of the two parts the vertices have the flag of the link. -/
  turn_eq : ∀ e T, ¬ clean e T → ¬ fixed e T → ∀ v ∈ 𝓛.ends e, f.turn v T = f.new e T
  /-- There the flag is the one of the beginning … -/
  start_eq : ∀ e (T : Fin n), (T : ℕ) = 0 → ¬ clean e T → ¬ fixed e T → f.start e = f.new e T
  /-- … or of the step before. -/
  new_eq : ∀ e (S T : Fin n), (T : ℕ) = S + 1 → ¬ clean e T → ¬ fixed e T → f.new e S = f.new e T
  /-- Before a link leaves the clean part it is renewed, after the last change of a flag. -/
  renewed : ∀ e (S T : Fin n), (T : ℕ) = S + 1 → clean e S → ¬ clean e T → ∃ T₀ ≤ S,
    (∀ U, T₀ ≤ U → U ≤ S → f.new e U = f.new e S ∧ ∀ v ∈ 𝓛.ends e, f.turn v U = f.new e S) ∧
    (∃ U, T₀ ≤ U ∧ U ≤ S ∧ (h.new e U).isSome) ∧ ∃ U, T₀ ≤ U ∧ U ≤ S ∧ (k.new e U).isSome
  /-- The values in the fixed part. -/
  fixed_eq : ∀ e T, fixed e T → (val 𝓛 h e T = o ∧ val 𝓛 h e (T + 1) = o) ∧
    val 𝓛 k e T = o ∧ val 𝓛 k e (T + 1) = o
  /-- The moves at a link of the fixed part keep the value `o`, from whichever history. -/
  move_eq : ∀ e T, fixed e T → ∀ r : V → Option K,
    (∀ v ∈ 𝓛.ends e, r v = h.turn v T ∨ r v = k.turn v T) → 𝓛.move e r o = o
  /-- No constraint looks at the clean part, and the links of a constraint fit to its flag. -/
  mark_eq : ∀ c T, (h.mark c T = true ∨ k.mark c T = true) → ∀ e ∈ supp c, ¬ clean e T ∧
    (f.new e T = f.mark c T ∨ val 𝓛 h e (T + 1) = val 𝓛 k e (T + 1))

variable {𝓛} {supp : C → Set E} {o : G} {f : Flags E V C n} {clean fixed : E → Fin n → Prop}
  {h k : History E V C G K n}

/-- The conditions are symmetric. -/
theorem Fits.symm (H : Fits 𝓛 supp o f clean fixed h k) : Fits 𝓛 supp o f clean fixed k h where
  turn_eq := H.turn_eq
  start_eq := H.start_eq
  new_eq := H.new_eq
  renewed e S T hT h1 h2 := by
    obtain ⟨T₀, h3, h4, h5, h6⟩ := H.renewed e S T hT h1 h2
    exact ⟨T₀, h3, h4, h6, h5⟩
  fixed_eq e T h1 := (H.fixed_eq e T h1).symm
  move_eq e T h1 r hr := H.move_eq e T h1 r fun v hv ↦ (hr v hv).symm
  mark_eq c T h1 e he := ⟨(H.mark_eq c T h1.symm e he).1,
    (H.mark_eq c T h1.symm e he).2.imp_right Eq.symm⟩

/-- A step in which the link and its vertices have the same flag. -/
theorem val_exchange_succ {e : E} {T : Fin n} {b : Bool} (h1 : f.new e T = b)
    (h2 : ∀ v ∈ 𝓛.ends e, f.turn v T = b)
    (h3 : (bif b then k.new e T else h.new e T).isSome ∨
      val 𝓛 (exchange f h k) e T = val 𝓛 (bif b then k else h) e T) :
    val 𝓛 (exchange f h k) e (T + 1) = val 𝓛 (bif b then k else h) e (T + 1) := by
  rw [val_succ, val_succ]
  have h4 : 𝓛.move e (fun v ↦ (exchange f h k).turn v T) =
      𝓛.move e fun v ↦ (bif b then k else h).turn v T := 𝓛.move_congr e _ _ fun v hv ↦ by
    simp only [exchange, h2 v hv]
    cases b <;> rfl
  have h5 : (exchange f h k).new e T = (bif b then k else h).new e T := by
    simp only [exchange, h1]
    cases b <;> rfl
  rw [h4, h5]
  rcases h3 with h3 | h3
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h3
    have h6 : (bif b then k else h).new e T = some y := by
      cases b <;> exact hy
    rw [h6]
    rfl
  · rw [h3]

/-- After a renewal the value is the right one as long as the flags are equal. -/
theorem val_exchange_of_renewed {e : E} {T₀ S U : Fin n} {b : Bool}
    (h1 : ∀ U, T₀ ≤ U → U ≤ S → f.new e U = b ∧ ∀ v ∈ 𝓛.ends e, f.turn v U = b)
    (hU0 : T₀ ≤ U) (hUS : U ≤ S) (hU : (bif b then k.new e U else h.new e U).isSome) :
    val 𝓛 (exchange f h k) e (S + 1) = val 𝓛 (bif b then k else h) e (S + 1) := by
  have key : ∀ m : ℕ, ∀ hm : m < n, U ≤ ⟨m, hm⟩ → (⟨m, hm⟩ : Fin n) ≤ S →
      val 𝓛 (exchange f h k) e (m + 1) = val 𝓛 (bif b then k else h) e (m + 1) := fun m ↦ by
    induction m with
    | zero =>
      intro hm h2 h3
      obtain ⟨h4, h5⟩ := h1 ⟨0, hm⟩ (hU0.trans h2) h3
      have h6 : U = ⟨0, hm⟩ := le_antisymm h2 (Fin.mk_le_of_le_val (Nat.zero_le _))
      exact val_exchange_succ (T := ⟨0, hm⟩) h4 h5 (Or.inl (h6 ▸ hU))
    | succ m ih =>
      intro hm h2 h3
      obtain ⟨h4, h5⟩ := h1 ⟨m + 1, hm⟩ (hU0.trans h2) h3
      rcases h2.eq_or_lt with h6 | h6
      · exact val_exchange_succ (T := ⟨m + 1, hm⟩) h4 h5 (Or.inl (h6 ▸ hU))
      · refine val_exchange_succ (T := ⟨m + 1, hm⟩) h4 h5 (Or.inr ?_)
        exact ih (by omega) (Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 h6)))
          (le_trans (Fin.le_def.2 (Nat.le_succ m)) h3)
  exact key S S.isLt hUS le_rfl

/-- **The values after the exchange**, outside of the clean part. -/
theorem Fits.val_exchange (H : Fits 𝓛 supp o f clean fixed h k) (e : E) (T : Fin n)
    (hT : ¬ clean e T) : val 𝓛 (exchange f h k) e (T + 1) =
      val 𝓛 (bif f.new e T then k else h) e (T + 1) := by
  obtain ⟨m, hm⟩ := T
  -- a step, if the value before it is the right one for some flag
  have step : ∀ (T : Fin n) (b : Bool), ¬ clean e T → (¬ fixed e T → b = f.new e T) →
      val 𝓛 (exchange f h k) e T = val 𝓛 (bif b then k else h) e T →
        val 𝓛 (exchange f h k) e (T + 1) = val 𝓛 (bif f.new e T then k else h) e (T + 1) :=
    fun T b h1 h2 h3 ↦ by
      by_cases h4 : fixed e T
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := H.fixed_eq e T h4
        have h5 : val 𝓛 (exchange f h k) e T = o := by
          rw [h3]
          cases b
          exacts [a1, a3]
        have h6 : val 𝓛 (bif f.new e T then k else h) e (T + 1) = o := by
          cases f.new e T
          exacts [a2, a4]
        have h7 : (exchange f h k).new e T = (bif f.new e T then k else h).new e T := by
          simp only [exchange]
          cases f.new e T <;> rfl
        have h8 : 𝓛.move e (fun v ↦ (exchange f h k).turn v T) o = o :=
          H.move_eq e T h4 _ fun v _ ↦ by
            simp only [exchange]
            cases f.turn v T
            exacts [Or.inl rfl, Or.inr rfl]
        rw [h6, val_succ, h5, h8, h7]
        rw [val_succ] at h6
        cases h9 : (bif f.new e T then k else h).new e T with
        | none => rfl
        | some y => rwa [h9] at h6
      · obtain rfl := h2 h4
        exact val_exchange_succ rfl (H.turn_eq e T h1 h4) (Or.inr h3)
  induction m with
  | zero => exact step ⟨0, hm⟩ (f.start e) hT (fun h1 ↦ H.start_eq e ⟨0, hm⟩ rfl hT h1) (by
      change (exchange f h k).start e = (bif f.start e then k else h).start e
      simp only [exchange]
      cases f.start e <;> rfl)
  | succ m ih =>
    have hm' : m < n := by omega
    refine step ⟨m + 1, hm⟩ (f.new e ⟨m, hm'⟩) hT
      (fun h1 ↦ H.new_eq e ⟨m, hm'⟩ ⟨m + 1, hm⟩ rfl hT h1) ?_
    by_cases h1 : clean e ⟨m, hm'⟩
    · obtain ⟨T₀, -, h2, ⟨U, a1, a2, a3⟩, U', a4, a5, a6⟩ :=
        H.renewed e ⟨m, hm'⟩ ⟨m + 1, hm⟩ rfl h1 hT
      cases hb : f.new e ⟨m, hm'⟩ with
      | false =>
        rw [hb] at h2
        exact val_exchange_of_renewed (S := ⟨m, hm'⟩) h2 a1 a2 a3
      | true =>
        rw [hb] at h2
        exact val_exchange_of_renewed (S := ⟨m, hm'⟩) h2 a4 a5 a6
    · exact ih hm' h1

/-- **The values before a step**, outside of the clean part. In the fixed part the flag `b` may be
any one, since the values are the same. -/
theorem Fits.val_before (H : Fits 𝓛 supp o f clean fixed h k) (e : E) (T : Fin n)
    (hT : ¬ clean e T) : ∃ b : Bool, (¬ fixed e T → b = f.new e T) ∧
      val 𝓛 (exchange f h k) e T = val 𝓛 (bif b then k else h) e T := by
  obtain ⟨m, hm⟩ := T
  cases m with
  | zero =>
    refine ⟨f.start e, fun h1 ↦ H.start_eq e ⟨0, hm⟩ rfl hT h1, ?_⟩
    change (exchange f h k).start e = (bif f.start e then k else h).start e
    simp only [exchange]
    cases f.start e <;> rfl
  | succ m =>
    have hm' : m < n := by omega
    refine ⟨f.new e ⟨m, hm'⟩, fun h1 ↦ H.new_eq e ⟨m, hm'⟩ ⟨m + 1, hm⟩ rfl hT h1, ?_⟩
    by_cases h1 : clean e ⟨m, hm'⟩
    · obtain ⟨T₀, -, h2, ⟨U, a1, a2, a3⟩, U', a4, a5, a6⟩ :=
        H.renewed e ⟨m, hm'⟩ ⟨m + 1, hm⟩ rfl h1 hT
      cases hb : f.new e ⟨m, hm'⟩ with
      | false =>
        rw [hb] at h2
        exact val_exchange_of_renewed (S := ⟨m, hm'⟩) h2 a1 a2 a3
      | true =>
        rw [hb] at h2
        exact val_exchange_of_renewed (S := ⟨m, hm'⟩) h2 a4 a5 a6
    · exact H.val_exchange e ⟨m, hm'⟩ h1

/-- **The exchange of two valid histories is valid**, if each constraint depends only on its links.
By `LGT.EventHistory.Fits.symm` the same holds for the other history of the pair. -/
theorem Fits.valid_exchange (H : Fits 𝓛 supp o f clean fixed h k) {sat : C → (E → G) → Prop}
    (hsat : ∀ c g g', (∀ e ∈ supp c, g e = g' e) → sat c g → sat c g')
    (h1 : Valid 𝓛 sat h) (h2 : Valid 𝓛 sat k) : Valid 𝓛 sat (exchange f h k) := by
  intro c T hc
  have h3 : (bif f.mark c T then k.mark c T else h.mark c T) = true := hc
  have h4 : h.mark c T = true ∨ k.mark c T = true := by
    cases hb : f.mark c T with
    | false => exact Or.inl (by rwa [hb] at h3)
    | true => exact Or.inr (by rwa [hb] at h3)
  refine hsat c (fun e ↦ val 𝓛 (bif f.mark c T then k else h) e (T + 1)) _ (fun e he ↦ ?_) ?_
  · obtain ⟨h5, h6⟩ := H.mark_eq c T h4 e he
    rw [H.val_exchange e T h5]
    rcases h6 with h6 | h6
    · rw [h6]
    · cases f.mark c T <;> cases f.new e T <;> simp [h6]
  · cases hb : f.mark c T with
    | false => exact h1 c T (by rwa [hb] at h3)
    | true => exact h2 c T (by rwa [hb] at h3)

end LGT.EventHistory

end
