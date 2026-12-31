/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellDegree
import LGTLean.Net.Elementary
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A ring of columns with two spins each

Let `N ≥ 4` columns of two spins `u_x, v_x` form a ring, and let a multilinear form of the states of
the columns vanish whenever `u_x, v_x` and the spins of one row in the columns `x - 1`, `x + 1` have
the same direction (`ManyBody.ColumnChain.Condition`). If the form is not zero and is homogeneous,
that is, nonzero only on basis states with `d` spins up, then `d ≥ N - 1`
(`ManyBody.ColumnChain.sub_one_le_weight`).

The states of a column are split into the singlet and the triplet. Among the patterns of singlets on
which the form does not vanish, one with the smallest number of singlets, and these as close as
possible to a fixed one, is considered. A singlet has one spin up. The triplets between two singlets
form chains which decompose from one end into pairs with total weight two
(`ManyBody.ColumnChain.Ends.step`, `ManyBody.ColumnChain.sum_weight_eq`). For the last interval
either no two neighbouring triplets can have the same direction, and the form, as a polynomial in
the directions, has many linear factors (`ManyBody.ColumnChain.card_le_weight`), or two of them can,
and the chains end at this pair (`ManyBody.ColumnChain.ends_of_pair`).

The argument is written out in `docs/conjectures/scar_triangle.md`. The consequence for functions of
spin configurations is in `LGTLean/Net/ColumnChainDegree.lean`. The file mentions no gauge theory
and is to be moved to QICLean.

## Main results

* `ManyBody.ColumnChain.sub_one_le_weight`.
-/

open Finset

noncomputable section

namespace ManyBody

namespace ColumnChain

/-- The states of the two spins of a column. -/
abbrev Column : Type :=
  Bool × Bool → ℂ

/-- The values of the monomials `1, u, v, u v`. -/
def coh (u v : ℂ) : Column := fun b ↦ (if b.1 then u else 1) * if b.2 then v else 1

/-- The coefficients of `1`, `u + v` and `u v`: the triplet. -/
def tri (a : Fin 3) : Column := fun b ↦
  match a, b with
  | 0, (false, false) => 1
  | 1, (true, false) => 1 / 2
  | 1, (false, true) => 1 / 2
  | 2, (true, true) => 1
  | _, _ => 0

/-- The coefficient of `u - v`: the singlet. -/
def sing : Column := fun b ↦
  match b with
  | (true, false) => 1 / 2
  | (false, true) => -1 / 2
  | _ => 0

/-- The symmetric part of `coh u v`. -/
def symv (u v : ℂ) : Column := tri 0 + (u + v) • tri 1 + (u * v) • tri 2

theorem coh_eq (u v : ℂ) : coh u v = symv u v + (u - v) • sing := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [coh, symv, tri, sing] <;> ring

theorem coh_swap (u v : ℂ) : coh v u = symv u v + (-(u - v)) • sing := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [coh, symv, tri, sing] <;> ring

/-- The symmetric states. -/
def Sym : Submodule ℂ Column := Submodule.span ℂ (Set.range tri)

theorem tri_mem (a : Fin 3) : tri a ∈ Sym := Submodule.subset_span ⟨a, rfl⟩

theorem symv_mem (u v : ℂ) : symv u v ∈ Sym :=
  add_mem (add_mem (tri_mem 0) (Sym.smul_mem _ (tri_mem 1))) (Sym.smul_mem _ (tri_mem 2))

theorem sym_le_span_symv : Sym ≤ Submodule.span ℂ (Set.range fun s ↦ symv s s) := by
  have h (s : ℂ) : symv s s ∈ Submodule.span ℂ (Set.range fun s ↦ symv s s) :=
    Submodule.subset_span ⟨s, rfl⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, rfl⟩
  have h0 : tri 0 = symv 0 0 := by simp [symv]
  have h1 : tri 1 = (1 / 4 : ℂ) • (symv 1 1 - symv (-1) (-1)) := by
    simp only [symv]
    module
  have h2 : tri 2 = (1 / 2 : ℂ) • (symv 1 1 + symv (-1) (-1)) - symv 0 0 := by
    simp only [symv]
    module
  fin_cases a
  · exact h0 ▸ h 0
  · exact h1 ▸ Submodule.smul_mem _ _ (sub_mem (h _) (h _))
  · exact h2 ▸ sub_mem (Submodule.smul_mem _ _ (add_mem (h _) (h _))) (h _)

variable {X : Type*} (L : MultilinearMap (RingHom.id ℂ) (fun _ : X ↦ Column) ℂ)

/-- If a multilinear form does not vanish, the arguments in a set `W` of places can be replaced by
elements of a spanning set. -/
theorem exists_of_span {A : Set Column} (W : Finset X) {K : X → Column}
    (hK : ∀ x ∈ W, K x ∈ Submodule.span ℂ A) (h : L K ≠ 0) :
    ∃ K' : X → Column, (∀ x ∈ W, K' x ∈ A) ∧ (∀ x ∉ W, K' x = K x) ∧ L K' ≠ 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨K, by simp, by simp, h⟩
  | insert x W hx ih =>
    obtain ⟨K', h1, h2, h3⟩ := ih fun y hy ↦ hK y (mem_insert_of_mem hy)
    have h4 : K' x ∈ Submodule.span ℂ A := h2 x hx ▸ hK x (mem_insert_self _ _)
    obtain ⟨a, ha, h5⟩ : ∃ a ∈ A, L (Function.update K' x a) ≠ 0 := by
      by_contra hc
      push Not at hc
      refine h3 ?_
      have h6 : ∀ v ∈ Submodule.span ℂ A, L (Function.update K' x v) = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv => exact hc v hv
        | zero => exact L.map_update_zero _ _
        | add v w _ _ hv hw => rw [L.map_update_add, hv, hw, add_zero]
        | smul c v _ hv => rw [L.map_update_smul, hv, smul_zero]
      simpa using h6 _ h4
    refine ⟨Function.update K' x a, fun y hy ↦ ?_, fun y hy ↦ ?_, h5⟩
    · by_cases hyx : y = x
      · subst hyx
        simpa using ha
      · rw [Function.update_of_ne hyx]
        exact h1 y ((mem_insert.mp hy).resolve_left hyx)
    · rw [mem_insert, not_or] at hy
      rw [Function.update_of_ne hy.1]
      exact h2 y hy.2

/-- The expansion of a symmetric argument. -/
theorem map_symv [DecidableEq X] (K : X → Column) (x : X) (u v : ℂ) :
    L (Function.update K x (symv u v)) =
    L (Function.update K x (tri 0)) + (u + v) * L (Function.update K x (tri 1)) +
      u * v * L (Function.update K x (tri 2)) := by
  rw [symv, L.map_update_add, L.map_update_add, L.map_update_smul, L.map_update_smul, smul_eq_mul,
    smul_eq_mul, RingHom.id_apply, RingHom.id_apply]

/-- A polynomial of degree three with infinitely many zeros. -/
private theorem cubic_zero {t a b c d : ℂ}
    (h : ∀ s ≠ t, a + b * s + c * s ^ 2 + d * s ^ 3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h1 := h (t + 1) (by simp)
  have h2 := h (t - 1) (by simp)
  have h3 := h (t + 2) (by simp)
  have h4 := h (t - 2) (by simp)
  have hd : d = 0 := by linear_combination (h3 - 2 * h1 + 2 * h2 - h4) / 12
  subst hd
  have hc : c = 0 := by linear_combination (h3 - h1 - h2 + h4) / 6
  subst hc
  have hb : b = 0 := by linear_combination (h1 - h2) / 2
  subst hb
  exact ⟨by linear_combination h1, rfl, rfl, rfl⟩

/-- **Two columns without a component of spin two or one**: the two columns form a singlet. -/
private theorem factor {t : ℂ} {m : Fin 3 → Fin 3 → ℂ}
    (h : ∀ s ≠ t, ∀ w, (m 0 0 + (s + s) * m 0 1 + s * s * m 0 2) +
      (s + w) * (m 1 0 + (s + s) * m 1 1 + s * s * m 1 2) +
        s * w * (m 2 0 + (s + s) * m 2 1 + s * s * m 2 2) = 0) :
    (∀ a b, m a b ≠ 0 → (a : ℕ) + b = 2) ∧ (m 0 2 = 0 → ∀ a b, m a b = 0) := by
  have h0 := cubic_zero (t := t) (a := m 0 0) (b := m 1 0 + 2 * m 0 1) (c := 2 * m 1 1 + m 0 2)
    (d := m 1 2) fun s hs ↦ by linear_combination h s hs 0
  have h1 := cubic_zero (t := t) (a := m 1 0) (b := 2 * m 1 1 + m 2 0) (c := m 1 2 + 2 * m 2 1)
    (d := m 2 2) fun s hs ↦ by linear_combination h s hs 1 - h s hs 0
  obtain ⟨a1, a2, a3, a4⟩ := h0
  obtain ⟨b1, b2, b3, b4⟩ := h1
  have a5 : m 0 1 = 0 := by linear_combination (a2 - b1) / 2
  have b5 : m 2 1 = 0 := by linear_combination (b3 - a4) / 2
  constructor
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro h02
    have h11 : m 1 1 = 0 := by linear_combination (a3 - h02) / 2
    have h20 : m 2 0 = 0 := by linear_combination b2 - 2 * h11
    intro a b
    fin_cases a <;> fin_cases b <;> simp_all

/-! ### The conditions on three consecutive columns -/

variable {N : ℕ} {L : MultilinearMap (RingHom.id ℂ) (fun _ : ZMod N ↦ Column) ℂ}

/-- **The conditions on the columns** `x - 1, x, x + 1`: the form vanishes if both spins of the
column `x` and one spin of each neighbour, in the same row, are in the same direction `t`. -/
structure Condition (L : MultilinearMap (RingHom.id ℂ) (fun _ : ZMod N ↦ Column) ℂ) : Prop where
  left : ∀ (K : ZMod N → Column) (x : ZMod N) (t w w' : ℂ), K x = coh t t →
    K (x - 1) = coh t w → K (x + 1) = coh t w' → L K = 0
  right : ∀ (K : ZMod N → Column) (x : ZMod N) (t w w' : ℂ), K x = coh t t →
    K (x - 1) = coh w t → K (x + 1) = coh w' t → L K = 0

/-- The states with a singlet in the columns of `F` and a triplet in the others. -/
def Pat (F : Finset (ZMod N)) (K : ZMod N → Column) : Prop :=
  ∀ x, (x ∈ F → K x = sing) ∧ (x ∉ F → K x ∈ Sym)

theorem coh_self (t : ℂ) : coh t t = symv t t := by rw [coh_eq, sub_self, zero_smul, add_zero]

private theorem map_two (K : ZMod N → Column) {p q : ZMod N} (hpq : p ≠ q) (a b : Column)
    (r r' : ℂ) : L (Function.update (Function.update K p (a + r • sing)) q (b + r' • sing)) =
      L (Function.update (Function.update K p a) q b) +
        r' * L (Function.update (Function.update K p a) q sing) +
          r * L (Function.update (Function.update K p sing) q b) +
            r * r' * L (Function.update (Function.update K p sing) q sing) := by
  have h (c : Column) : L (Function.update (Function.update K p (a + r • sing)) q c) =
      L (Function.update (Function.update K p a) q c) +
        r * L (Function.update (Function.update K p sing) q c) := by
    rw [Function.update_comm hpq, L.map_update_add, L.map_update_smul, smul_eq_mul,
      RingHom.id_apply, Function.update_comm hpq.symm, Function.update_comm hpq.symm]
  rw [L.map_update_add, L.map_update_smul, h, h, smul_eq_mul, RingHom.id_apply]
  ring

section Ring

variable (hN : 3 ≤ N) (hL : Condition L)
include hN

include hL

/-- The sum and the difference of the two conditions. -/
private theorem condition_expand (K : ZMod N → Column) (x : ZMod N) (t w w' : ℂ)
    (hx : K x = symv t t) :
    L (Function.update (Function.update K (x - 1) (symv t w)) (x + 1) (symv t w')) +
      (t - w) * (t - w') * L (Function.update (Function.update K (x - 1) sing) (x + 1) sing) = 0 ∧
    (t - w') * L (Function.update (Function.update K (x - 1) (symv t w)) (x + 1) sing) +
      (t - w) * L (Function.update (Function.update K (x - 1) sing) (x + 1) (symv t w')) = 0 := by
  have h1 := mt ZMod.one_eq_zero_iff.1 (by omega : N ≠ 1)
  have h2 := LGT.two_ne_zero_of_three_le hN
  have hp : x ≠ x - 1 := fun h ↦ h1 (by linear_combination h)
  have hq : x ≠ x + 1 := fun h ↦ h1 (by linear_combination -h)
  have hpq : x - 1 ≠ x + 1 := fun h ↦ h2 (by linear_combination -h)
  have ha := hL.left (Function.update (Function.update K (x - 1) (coh t w)) (x + 1) (coh t w')) x
    t w w' (by rw [Function.update_of_ne hq, Function.update_of_ne hp, hx, coh_self])
    (by rw [Function.update_of_ne hpq, Function.update_self]) (Function.update_self ..)
  have hb := hL.right (Function.update (Function.update K (x - 1) (coh w t)) (x + 1) (coh w' t)) x
    t w w' (by rw [Function.update_of_ne hq, Function.update_of_ne hp, hx, coh_self])
    (by rw [Function.update_of_ne hpq, Function.update_self]) (Function.update_self ..)
  rw [coh_eq, coh_eq, map_two K hpq] at ha
  rw [coh_swap, coh_swap, map_two K hpq] at hb
  exact ⟨by linear_combination (ha + hb) / 2, by linear_combination (ha - hb) / 2⟩

/-- **Two triplets in the same direction**, next to a triplet that has one spin in this direction,
or to a singlet. -/
theorem eq_zero_of_pair {F : Finset (ZMod N)} {K : ZMod N → Column} (hK : Pat F K) {x : ZMod N}
    {s : ℂ} (hx : K x = symv s s) (hx1 : K (x + 1) = symv s s)
    (h : x - 1 ∈ F ∨ ∃ w, K (x - 1) = symv s w) : L K = 0 := by
  rcases h with h | ⟨w, h⟩
  · have h1 := (condition_expand hN hL K x s (s - 1) s hx).2
    rw [← hx1, ← (hK _).1 h, Function.update_eq_self, Function.update_eq_self] at h1
    linear_combination h1
  · have h1 := (condition_expand hN hL K x s w s hx).1
    rw [← hx1, ← h, Function.update_eq_self, Function.update_eq_self] at h1
    linear_combination h1

/-- The same with the two directions of the ring exchanged. -/
theorem eq_zero_of_pair' {F : Finset (ZMod N)} {K : ZMod N → Column} (hK : Pat F K) {x : ZMod N}
    {s : ℂ} (hx : K x = symv s s) (hx1 : K (x - 1) = symv s s)
    (h : x + 1 ∈ F ∨ ∃ w, K (x + 1) = symv s w) : L K = 0 := by
  rcases h with h | ⟨w, h⟩
  · have h1 := (condition_expand hN hL K x s s (s - 1) hx).2
    rw [← hx1, ← (hK _).1 h, Function.update_eq_self, Function.update_eq_self] at h1
    linear_combination h1
  · have h1 := (condition_expand hN hL K x s s w hx).1
    rw [← hx1, ← h, Function.update_eq_self, Function.update_eq_self] at h1
    linear_combination h1

end Ring

/-! ### Chains of singlets of triplets -/

/-- **The columns `o, …, o + y` end at `o + y`**: the form vanishes if the column `o + y` is in the
direction `s`, for all `s` but one, and the column before it is a singlet or has one spin in the
direction `s`, whatever the columns before are. -/
def Ends (L : MultilinearMap (RingHom.id ℂ) (fun _ : ZMod N ↦ Column) ℂ) (F : Finset (ZMod N))
    (o : ZMod N) (y : ℕ) (K : ZMod N → Column) : Prop :=
  ∃ t : ℂ, ∀ K', Pat F K' → (∀ j : ℕ, y < j → j < N → K' (o + j) = K (o + j)) → ∀ s ≠ t,
    K' (o + y) = symv s s → (o + y - 1 ∈ F ∨ ∃ w, K' (o + y - 1) = symv s w) → L K' = 0

private theorem Pat.update {F : Finset (ZMod N)} {K : ZMod N → Column} (hK : Pat F K) {x : ZMod N}
    (hx : x ∉ F) {v : Column} (hv : v ∈ Sym) : Pat F (Function.update K x v) := fun y ↦ by
  by_cases hyx : y = x
  · subst hyx
    simp [hx, hv]
  · rw [Function.update_of_ne hyx]
    exact hK y

private theorem add_natCast_inj (o : ZMod N) {j k : ℕ} (hj : j < N) (hk : k < N)
    (h : o + j = o + k) : j = k := by
  have h1 := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff] at h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h1

/-- **The end of a chain is a singlet of two triplets**: their weights add up to two, and the chain
without them ends again. -/
theorem Ends.step (hN : 4 ≤ N) (hL : Condition L) {F : Finset (ZMod N)} {o : ZMod N} {y : ℕ}
    {K : ZMod N → Column} (h : Ends L F o (y + 1) K) (hK : Pat F K) (hy : y + 1 < N)
    (hy1 : o + (y + 1 : ℕ) ∉ F) (hy0 : o + y ∉ F) (h0 : L K ≠ 0) {a b : Fin 3}
    (ha : K (o + y) = tri a) (hb : K (o + (y + 1 : ℕ)) = tri b) :
    (a : ℕ) + b = 2 ∧ (1 ≤ y → o + (y - 1 : ℕ) ∉ F → Ends L F o (y - 1) K) := by
  obtain ⟨t, h⟩ := h
  set p := o + (y : ZMod N) with hp
  set q := o + ((y + 1 : ℕ) : ZMod N) with hq
  have hpq : p ≠ q := fun h ↦ by
    have := add_natCast_inj o (by omega) hy h
    omega
  have hqp : q - 1 = p := by
    rw [hq, hp]
    push_cast
    ring
  -- the coefficients of the two columns, for every state that agrees with `K` behind them
  have key (K' : ZMod N → Column) (hK' : Pat F K')
      (hj : ∀ j : ℕ, y + 1 < j → j < N → K' (o + j) = K (o + j)) :=
    factor (t := t)
      (m := fun α β ↦ L (Function.update (Function.update K' p (tri α)) q (tri β))) fun s hs w ↦ by
        have h1 := h (Function.update (Function.update K' p (symv s w)) q (symv s s))
          ((hK'.update hy0 (symv_mem _ _)).update hy1 (symv_mem _ _)) (fun j hj1 hj2 ↦ ?_) s hs
          (Function.update_self ..) (.inr ⟨w, by
            rw [hqp, Function.update_of_ne hpq, Function.update_self]⟩)
        · rw [map_symv, Function.update_comm hpq, Function.update_comm hpq,
            Function.update_comm hpq, map_symv, map_symv, map_symv] at h1
          simp only [Function.update_comm hpq.symm] at h1
          linear_combination h1
        · rw [Function.update_of_ne fun h ↦ ?_, Function.update_of_ne fun h ↦ ?_]
          · exact hj j hj1 hj2
          · have := add_natCast_inj o hj2 (by omega) h
            omega
          · have := add_natCast_inj o hj2 hy h
            omega
  have hself (K' : ZMod N → Column) {α β : Fin 3} (hα : K' p = tri α) (hβ : K' q = tri β) :
      Function.update (Function.update K' p (tri α)) q (tri β) = K' := by
    rw [← hα, ← hβ, Function.update_eq_self, Function.update_eq_self]
  constructor
  · refine (key K hK fun _ _ _ ↦ rfl).1 a b ?_
    rwa [hself K ha hb]
  · intro hy2 hy3
    obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hy3 ⊢
    refine ⟨t, fun K' hK' hj s _ hs hw ↦ ?_⟩
    have hαβ : K' p = tri a ∧ K' q = tri b :=
      ⟨(hj (x + 1) (by omega) (by omega)).trans ha, (hj (x + 1 + 1) (by omega) hy).trans hb⟩
    rw [← hself K' hαβ.1 hαβ.2]
    refine (key K' hK' fun j h1 h2 ↦ hj j (by omega) h2).2 ?_ a b
    -- the condition at the column before, with the last column in the state `2`
    have hxp : o + (x : ZMod N) + 1 = p := by
      rw [hp]
      push_cast
      ring
    have hxp' : o + (x : ZMod N) ≠ p := fun h ↦ by
      have := add_natCast_inj o (by omega) (by omega) h
      omega
    have hxq : o + (x : ZMod N) ≠ q := fun h ↦ by
      have := add_natCast_inj o (by omega) hy h
      omega
    have hzp : o + (x : ZMod N) - 1 ≠ p := fun h ↦
      LGT.two_ne_zero_of_three_le (by omega : 3 ≤ N) (by linear_combination hxp - h)
    have hzq : o + (x : ZMod N) - 1 ≠ q := fun h ↦ by
      have h1 : ((3 : ℕ) : ZMod N) = 0 := by
        rw [hq] at h
        push_cast at h ⊢
        linear_combination -h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 N).mp h1)
      omega
    have h1 := eq_zero_of_pair (by omega : 3 ≤ N) hL
      (K := Function.update (Function.update K' p (symv s s)) q (tri 2)) (x := o + (x : ZMod N))
      ((hK'.update hy0 (symv_mem _ _)).update hy1 (tri_mem _)) (s := s)
      (by rw [Function.update_of_ne hxq, Function.update_of_ne hxp', hs])
      (by rw [hxp, Function.update_of_ne hpq, Function.update_self])
      (by rwa [Function.update_of_ne hzq, Function.update_of_ne hzp])
    rw [Function.update_comm hpq, map_symv, Function.update_comm hpq.symm,
      Function.update_comm hpq.symm, Function.update_comm hpq.symm] at h1
    have h2 := (key K' hK' fun j h1 h2 ↦ hj j (by omega) h2).1
    have h12 : L (Function.update (Function.update K' p (tri 1)) q (tri 2)) = 0 := by
      by_contra hc
      exact absurd (h2 1 2 hc) (by decide)
    have h22 : L (Function.update (Function.update K' p (tri 2)) q (tri 2)) = 0 := by
      by_contra hc
      exact absurd (h2 2 2 hc) (by decide)
    rw [h12, h22, mul_zero, mul_zero, add_zero, add_zero] at h1
    exact h1

/-- A chain cannot end with a triplet behind a singlet. -/
private theorem Ends.false_of_mem {F : Finset (ZMod N)} {o : ZMod N} {y : ℕ} {K : ZMod N → Column}
    (h : Ends L F o y K) (hK : Pat F K) (hy : y < N) (hy1 : o + y ∉ F) (hy0 : o + y - 1 ∈ F)
    (h0 : L K ≠ 0) {b : Fin 3} (hb : K (o + y) = tri b) : False := by
  obtain ⟨t, h⟩ := h
  have hne : o + (y : ZMod N) - 1 ≠ o + y := fun h ↦ hy1 (h ▸ hy0)
  have h1 : ∀ s ≠ t, L (Function.update K (o + y) (tri 0)) +
      2 * L (Function.update K (o + y) (tri 1)) * s +
        L (Function.update K (o + y) (tri 2)) * s ^ 2 + 0 * s ^ 3 = 0 := fun s hs ↦ by
    have h2 := h (Function.update K (o + y) (symv s s)) (hK.update hy1 (symv_mem _ _))
      (fun j hj1 hj2 ↦ Function.update_of_ne (fun h ↦ by
        have := add_natCast_inj o hj2 hy h
        omega) _ _) s hs (Function.update_self ..) (.inl hy0)
    rw [map_symv] at h2
    linear_combination h2
  obtain ⟨a0, a1, a2, -⟩ := cubic_zero h1
  refine h0 ?_
  rw [← Function.update_eq_self (o + (y : ZMod N)) K, hb]
  fin_cases b
  · exact a0
  · simpa using a1
  · exact a2

/-- **The weights of a chain that begins at a singlet.** The weight of a column is `1` for a singlet
and the number of spins that point up for a triplet. If the columns `o, …, o + y` end at `o + y`
with a singlet, or in the sense of `Ends`, and so does every interval of triplets before, then the
sum of their weights is `y + 1`. -/
theorem sum_weight_eq (hN : 4 ≤ N) (hL : Condition L) {F : Finset (ZMod N)} {o : ZMod N}
    (ho : o ∈ F) {Y : ℕ} (hend : ∀ (j : ℕ) (K : ZMod N → Column), j + 1 ≤ Y → Pat F K →
      o + (j : ZMod N) ∉ F → o + ((j + 1 : ℕ) : ZMod N) ∈ F → Ends L F o j K)
    {K : ZMod N → Column} (hK : Pat F K) (h0 : L K ≠ 0) {c : ZMod N → Fin 3} (y : ℕ) :
    y ≤ Y → y < N → (∀ j ≤ y, o + (j : ZMod N) ∉ F → K (o + j) = tri (c (o + j))) →
      (o + (y : ZMod N) ∈ F ∨ Ends L F o y K) →
        ∑ j ∈ range (y + 1), (if o + (j : ZMod N) ∈ F then 1 else (c (o + j) : ℕ)) = y + 1 := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hyY hyN hc hy
    by_cases hyF : o + (y : ZMod N) ∈ F
    · rw [sum_range_succ, ite_eq_left hyF]
      rcases Nat.eq_zero_or_pos y with rfl | hpos
      · simp
      · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
        rw [ih x (by omega) (by omega) (by omega) (fun j hj ↦ hc j (by omega))]
        by_cases hx : o + (x : ZMod N) ∈ F
        · exact .inl hx
        · exact .inr (hend x K hyY hK hx hyF)
    · have hE := hy.resolve_left hyF
      obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
        subst h
        simp [ho] at hyF
      have hx1 : o + ((x + 1 : ℕ) : ZMod N) - 1 = o + (x : ZMod N) := by
        push_cast
        ring
      by_cases hxF : o + (x : ZMod N) ∈ F
      · exact (hE.false_of_mem hK hyN hyF (hx1 ▸ hxF) h0 (hc _ le_rfl hyF)).elim
      · obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
          subst h
          simp [ho] at hxF
        obtain ⟨h1, h2⟩ := hE.step hN hL hK hyN hyF hxF h0 (hc _ (by omega) hxF) (hc _ le_rfl hyF)
        rw [sum_range_succ, sum_range_succ, ite_eq_right hyF, ite_eq_right hxF,
          ih z (by omega) (by omega) (by omega) (fun j hj ↦ hc j (by omega))]
        · have h3 : (c (o + ((z + 2 : ℕ) : ZMod N)) : ℕ) = c (o + ((z + 1 + 1 : ℕ) : ZMod N)) := rfl
          omega
        · by_cases hz : o + (z : ZMod N) ∈ F
          · exact .inl hz
          · exact .inr (h2 (by omega) hz)

/-- **The weights of a chain without a singlet**: the sum of the weights of the columns
`o + 1, …, o + y` is at least `y - 1`. -/
theorem le_sum_weight (hN : 4 ≤ N) (hL : Condition L) {o : ZMod N} {K : ZMod N → Column}
    (hK : Pat ∅ K) (h0 : L K ≠ 0) {c : ZMod N → Fin 3} (y : ℕ) :
    y + 1 < N → (∀ j ≤ y, K (o + ((j + 1 : ℕ) : ZMod N)) = tri (c (o + ((j + 1 : ℕ) : ZMod N)))) →
      Ends L ∅ o (y + 1) K → y ≤ ∑ j ∈ range (y + 1), (c (o + ((j + 1 : ℕ) : ZMod N)) : ℕ) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hyN hc hE
    rcases Nat.eq_zero_or_pos y with rfl | hpos
    · exact Nat.zero_le _
    obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
    obtain ⟨h1, h2⟩ := hE.step hN hL hK hyN (notMem_empty _) (notMem_empty _) h0
      (hc x (by omega)) (hc (x + 1) le_rfl)
    rw [sum_range_succ, sum_range_succ]
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · omega
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    have h3 := ih z (by omega) (by omega) (fun j hj ↦ hc j (by omega))
      (h2 (by omega) (notMem_empty _))
    omega

/-! ### Two triplets in the same direction -/

/-- The third neighbour of two triplets in the direction `t`: the form is quadratic in its state
with a double zero at `t`. -/
private theorem double_zero {K : ZMod N → Column} {x : ZMod N} {t : ℂ}
    (h : ∀ w, L (Function.update K x (symv t w)) = 0) :
    L (Function.update K x (tri 0)) = t ^ 2 * L (Function.update K x (tri 2)) ∧
      L (Function.update K x (tri 1)) = -t * L (Function.update K x (tri 2)) := by
  have h0 := h 0
  have h1 := h 1
  rw [map_symv] at h0 h1
  exact ⟨by linear_combination (1 + t) * h0 - t * h1, by linear_combination h1 - h0⟩

private theorem ne_zero_of_double_zero {K : ZMod N → Column} {x : ZMod N} {t : ℂ}
    (h : ∀ w, L (Function.update K x (symv t w)) = 0) (hK : K x ∈ Sym) (h0 : L K ≠ 0) :
    L (Function.update K x (tri 2)) ≠ 0 := fun h2 ↦ by
  obtain ⟨h3, h4⟩ := double_zero h
  rw [h2, mul_zero] at h3 h4
  refine h0 ?_
  have h5 : ∀ v ∈ Sym, L (Function.update K x v) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, rfl⟩ := hv
      fin_cases a
      · exact h3
      · exact h4
      · exact h2
    | zero => exact L.map_update_zero _ _
    | add v w _ _ hv hw => rw [L.map_update_add, hv, hw, add_zero]
    | smul c v _ hv => rw [L.map_update_smul, hv, smul_zero]
  simpa using h5 _ hK

/-- **A chain can end before two triplets in the same direction**, if the triplet between is in the
state `2`. -/
theorem ends_of_pair (hN : 4 ≤ N) (hL : Condition L) {F : Finset (ZMod N)} {o : ZMod N} {z : ℕ}
    (hz : z + 3 < N) {K : ZMod N → Column} {t : ℂ}
    (hz1 : o + ((z + 1 : ℕ) : ZMod N) ∉ F)
    (h1 : K (o + ((z + 1 : ℕ) : ZMod N)) = tri 2) (h2 : K (o + ((z + 2 : ℕ) : ZMod N)) = symv t t)
    (h3 : K (o + ((z + 3 : ℕ) : ZMod N)) = symv t t) : Ends L F o z K := by
  refine ⟨t, fun K' hK' hj s hs hs1 hw ↦ ?_⟩
  set p := o + ((z + 1 : ℕ) : ZMod N) with hp
  have hne (j : ℕ) (hj : j < N) (hj1 : j ≠ z + 1) : o + (j : ZMod N) ≠ p := fun h ↦
    hj1 (add_natCast_inj o hj (by omega) h)
  have e1 : o + (z : ZMod N) + 1 = p := by
    rw [hp]
    push_cast
    ring
  have e2 : o + ((z + 2 : ℕ) : ZMod N) - 1 = p := by
    rw [hp]
    push_cast
    ring
  have e3 : o + ((z + 2 : ℕ) : ZMod N) + 1 = o + ((z + 3 : ℕ) : ZMod N) := by
    push_cast
    ring
  have hzp : o + (z : ZMod N) - 1 ≠ p := fun h ↦
    LGT.two_ne_zero_of_three_le (by omega : 3 ≤ N) (by linear_combination e1 - h)
  -- the form as a function of the column `p`
  have h4 := double_zero (K := K') (x := p) (t := t) fun w ↦
    eq_zero_of_pair (by omega : 3 ≤ N) hL (hK'.update hz1 (symv_mem t w))
      (x := o + ((z + 2 : ℕ) : ZMod N)) (s := t)
      (by rw [Function.update_of_ne (hne _ (by omega) (by omega)),
        hj _ (by omega) (by omega), h2])
      (by rw [e3, Function.update_of_ne (hne _ (by omega) (by omega)),
        hj _ (by omega) (by omega), h3])
      (.inr ⟨w, by rw [e2, Function.update_self]⟩)
  have h5 := eq_zero_of_pair (by omega : 3 ≤ N) hL (hK'.update hz1 (symv_mem s s))
    (x := o + (z : ZMod N)) (s := s)
    (by rw [Function.update_of_ne (hne _ (by omega) (by omega)), hs1])
    (by rw [e1, Function.update_self]) (by rwa [Function.update_of_ne hzp])
  rw [map_symv, h4.1, h4.2] at h5
  have h6 : (s - t) ^ 2 * L (Function.update K' p (tri 2)) = 0 := by linear_combination h5
  have h7 := (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hs))
  rwa [← h1, ← hj _ (by omega) (by omega), Function.update_eq_self] at h7

/-! ### The polynomial of the triplets -/

/-- The degree bound for the points of a ring, each touched by two neighbouring variables. -/
private theorem degreeBound_ring (hN : 3 ≤ N) (P : Finset (ZMod N)) :
    DegreeBound (fun x : ZMod N ↦ ({x, x - 1} : Set (ZMod N))) (P : Set (ZMod N)) #P := by
  induction P using Finset.induction_on with
  | empty => exact DegreeBound.zero _ _
  | insert y P hy ih =>
    have h1 : ((insert y P : Finset (ZMod N)) : Set (ZMod N)) \ {y} = P := by
      ext x
      simp only [coe_insert, Set.mem_sdiff, Set.mem_insert_iff, mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · exact fun h ↦ ⟨.inr h, fun h' ↦ hy (h' ▸ h)⟩
    have hy1 : y ≠ y + 1 := fun h ↦ mt ZMod.one_eq_zero_iff.1 (by omega : N ≠ 1)
      (by linear_combination -h)
    have h2 : ({y, y - 1} ∩ {y + 1, y + 1 - 1} : Set (ZMod N)) = {y} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, add_sub_cancel_right]
      constructor
      · rintro ⟨h | h, h' | h'⟩
        · exact h
        · exact h
        · exact absurd (h.symm.trans h') fun h ↦ LGT.two_ne_zero_of_three_le hN
            (by linear_combination -h)
        · exact h'
      · rintro rfl
        exact ⟨.inl rfl, .inr rfl⟩
    rw [card_insert_of_notMem hy]
    refine DegreeBound.forced (v := y) (by simp) hy1 (h1 ▸ ih) ?_ fun x hx ↦ ?_
    · rw [h2]
      exact h1 ▸ ih
    · rcases hx with h | h
      · exact .inl h.symm
      · exact .inr (by rw [Set.mem_singleton_iff] at h; linear_combination -h)

/-- **A lower bound for the weight of the triplets in the columns of `W`.** Let the form vanish when
the columns `y` and `y + 1` are in the same direction, for every `y ∈ P`. Then some state of the
columns of `W` on which the form does not vanish has a weight of at least the number of elements of
`P`. -/
theorem card_le_weight (hN : 3 ≤ N) {W P : Finset (ZMod N)} {K : ZMod N → Column}
    (hK : ∀ x ∈ W, K x ∈ Sym) (h0 : L K ≠ 0) (hPW : ∀ y ∈ P, y ∈ W ∧ y + 1 ∈ W)
    (hP : ∀ y ∈ P, ∀ K' : ZMod N → Column, (∀ x ∉ W, K' x = K x) → (∀ x ∈ W, K' x ∈ Sym) →
      ∀ t, K' y = symv t t → K' (y + 1) = symv t t → L K' = 0) {D : ℕ}
    (hD : ∀ c : ZMod N → Fin 3, L (fun x ↦ if x ∈ W then tri (c x) else K x) ≠ 0 →
      ∑ x ∈ W, (c x : ℕ) ≤ D) : #P ≤ D := by
  have : NeZero N := ⟨by omega⟩
  classical
  let co : Fin 3 → ℂ := ![1, 2, 1]
  have hsym (s : ℂ) : symv s s = ∑ a : Fin 3, (co a * s ^ (a : ℕ)) • tri a := by
    simp only [Fin.sum_univ_three, symv, co]
    simp
    module
  let A : ZMod N → Finset (Fin 3) := fun x ↦ if x ∈ W then univ else {0}
  let R : MvPolynomial (ZMod N ⊕ Empty) ℂ := ∑ c ∈ Fintype.piFinset A,
    MvPolynomial.C (L (fun x ↦ if x ∈ W then tri (c x) else K x)) *
      ∏ x ∈ W, (MvPolynomial.C (co (c x)) * MvPolynomial.X (Sum.inl x) ^ (c x : ℕ))
  have heval (z : ZMod N ⊕ Empty → ℂ) : MvPolynomial.eval z R =
      L (fun x ↦ if x ∈ W then symv (z (.inl x)) (z (.inl x)) else K x) := by
    have h1 : (fun x ↦ if x ∈ W then symv (z (.inl x)) (z (.inl x)) else K x) = fun x ↦
        ∑ a ∈ A x, (if x ∈ W then co a * z (.inl x) ^ (a : ℕ) else 1) •
          (if x ∈ W then tri a else K x) := by
      funext x
      by_cases hx : x ∈ W
      · simp only [A, hx, ite_true]
        exact hsym _
      · simp [A, hx]
    rw [h1, L.map_sum_finset]
    simp only [R, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [L.map_smul_univ, smul_eq_mul, mul_comm]
    congr 1
    simp only [RingHom.id_apply]
    rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  have hR : R ≠ 0 := fun hR ↦ by
    obtain ⟨K', h1, h2, h3⟩ := exists_of_span L W (fun x hx ↦ sym_le_span_symv (hK x hx)) h0
    choose! z hz using h1
    refine h3 ?_
    have h4 := heval (Sum.elim z fun _ ↦ 0)
    rw [hR, map_zero] at h4
    rw [h4]
    congr 1
    funext x
    by_cases hx : x ∈ W
    · simp only [hx, ite_true, Sum.elim_inl]
      exact (hz x hx).symm
    · simp only [hx, ite_false]
      exact h2 x hx
  have hdeg : R.totalDegree ≤ D := by
    refine MvPolynomial.totalDegree_finsetSum_le fun c _ ↦ ?_
    by_cases hc : L (fun x ↦ if x ∈ W then tri (c x) else K x) = 0
    · rw [hc, map_zero, zero_mul, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine ((MvPolynomial.totalDegree_finsetProd _ _).trans
        (sum_le_sum fun x _ ↦ ?_)).trans (hD c hc)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
  refine (degreeBound_ring hN P Empty (fun _ ↦ ∅) (fun k ↦ k.elim) R hR
    fun y hy z hz ↦ ?_).trans hdeg
  have hy : y ∈ P := hy
  rw [heval]
  have h1 : z (.inl y) = z (.inl (y + 1)) := hz (.inl y) (.inl (y + 1)) (.inl rfl)
    (.inr (by simp))
  refine hP y hy _ (fun x hx ↦ by simp [hx]) (fun x hx ↦ ?_) (z (.inl y)) ?_ ?_
  · simp only [hx, ite_true]
    exact symv_mem _ _
  · simp [(hPW y hy).1]
  · simp [(hPW y hy).2, h1]

/-! ### The lower bound for the weight -/

/-- The basis state with singlets in the columns of `F` and the triplet states `c` in the others. -/
def conf (F : Finset (ZMod N)) (c : ZMod N → Fin 3) (x : ZMod N) : Column :=
  if x ∈ F then sing else tri (c x)

/-- The number of spins of a column that point up. -/
def weight (F : Finset (ZMod N)) (c : ZMod N → Fin 3) (x : ZMod N) : ℕ :=
  if x ∈ F then 1 else c x

theorem pat_conf (F : Finset (ZMod N)) (c : ZMod N → Fin 3) : Pat F (conf F c) := fun x ↦
  ⟨fun hx ↦ ite_eq_left hx, fun hx ↦ by
    rw [conf, ite_eq_right hx]
    exact tri_mem _⟩

/-- The form with the columns in the opposite order. -/
private def reflect (L : MultilinearMap (RingHom.id ℂ) (fun _ : ZMod N ↦ Column) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ZMod N ↦ Column) ℂ :=
  L.domDomCongr (Equiv.neg (ZMod N))

private theorem reflect_apply (K : ZMod N → Column) : reflect L K = L fun x ↦ K (-x) :=
  rfl

private theorem Condition.reflect (hL : Condition L) : Condition (reflect L) where
  left K x t w w' h h1 h2 := hL.left _ (-x) t w' w (by simpa using h)
    (by rw [Equiv.neg_apply, show -(-x - 1) = x + 1 by ring]; exact h2)
    (by rw [Equiv.neg_apply, show -(-x + 1) = x - 1 by ring]; exact h1)
  right K x t w w' h h1 h2 := hL.right _ (-x) t w' w (by simpa using h)
    (by rw [Equiv.neg_apply, show -(-x - 1) = x + 1 by ring]; exact h2)
    (by rw [Equiv.neg_apply, show -(-x + 1) = x - 1 by ring]; exact h1)

/-- **Two triplets in the same direction** `t` in the columns `y`, `y + 1`: the state can be chosen
such that both neighbours are in the state `2` and the other columns in basis states. -/
private theorem exists_normal (hN : 4 ≤ N) (hL : Condition L) {F : Finset (ZMod N)}
    {K : ZMod N → Column} (hK : Pat F K) (h0 : L K ≠ 0) {y : ZMod N} {t : ℂ} (hy : y ∉ F)
    (hy1 : y + 1 ∉ F) (hy0 : y - 1 ∉ F) (hy2 : y + 2 ∉ F) (h1 : K y = symv t t)
    (h2 : K (y + 1) = symv t t) :
    ∃ (K₂ : ZMod N → Column) (c : ZMod N → Fin 3), Pat F K₂ ∧ L K₂ ≠ 0 ∧ K₂ y = symv t t ∧
      K₂ (y + 1) = symv t t ∧ (∀ x ∉ F, x ≠ y → x ≠ y + 1 → K₂ x = tri (c x)) ∧
        c (y - 1) = 2 ∧ c (y + 2) = 2 ∧
          ∃ c', L (conf F c') ≠ 0 ∧ ∀ x, x ≠ y → x ≠ y + 1 → c' x = c x := by
  have : NeZero N := ⟨by omega⟩
  have n1 := (mt ZMod.one_eq_zero_iff.1 (by omega : N ≠ 1))
  have n2 := LGT.two_ne_zero_of_three_le (by omega : 3 ≤ N)
  have n3 : (3 : ZMod N) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num)
      ((ZMod.natCast_eq_zero_iff 3 N).mp (by exact_mod_cast h))
    omega
  have e1 : y ≠ y - 1 := fun h ↦ n1 (by linear_combination h)
  have e2 : y + 1 ≠ y - 1 := fun h ↦ n2 (by linear_combination h)
  have e3 : y ≠ y + 2 := fun h ↦ n2 (by linear_combination -h)
  have e4 : y + 1 ≠ y + 2 := fun h ↦ n1 (by linear_combination -h)
  have e5 : y - 1 ≠ y + 2 := fun h ↦ n3 (by linear_combination -h)
  have e6 : y ≠ y + 1 := fun h ↦ n1 (by linear_combination -h)
  classical
  -- basis states in the other columns
  obtain ⟨K₁, a1, a2, a3⟩ := exists_of_span L (univ.filter fun x ↦ x ∉ F ∧ x ≠ y ∧ x ≠ y + 1)
    (A := Set.range tri) (fun x hx ↦ (hK x).2 (by simpa using (mem_filter.mp hx).2.1)) h0
  have a1 (x : ZMod N) (hx : x ∉ F) (hxy : x ≠ y) (hxy1 : x ≠ y + 1) : ∃ a, tri a = K₁ x :=
    a1 x (by simp [hx, hxy, hxy1])
  have b1 : K₁ y = symv t t := (a2 y (by simp)).trans h1
  have b2 : K₁ (y + 1) = symv t t := (a2 (y + 1) (by simp)).trans h2
  have hK₁ : Pat F K₁ := fun x ↦ by
    refine ⟨fun hx ↦ (a2 x (by simp [hx])).trans ((hK x).1 hx), fun hx ↦ ?_⟩
    by_cases hxy : x = y
    · rw [hxy, b1]
      exact symv_mem _ _
    by_cases hxy1 : x = y + 1
    · rw [hxy1, b2]
      exact symv_mem _ _
    · obtain ⟨a, ha⟩ := a1 x hx hxy hxy1
      exact ha ▸ tri_mem a
  -- the two neighbours in the state `2`
  have a4 := ne_zero_of_double_zero (K := K₁) (x := y - 1) (t := t) (fun w ↦
    eq_zero_of_pair (by omega : 3 ≤ N) hL (hK₁.update hy0 (symv_mem t w)) (x := y) (s := t)
      (by rw [Function.update_of_ne e1, b1]) (by rw [Function.update_of_ne e2, b2])
      (.inr ⟨w, Function.update_self ..⟩)) ((hK₁ _).2 hy0) a3
  have hK₂ := hK₁.update hy0 (tri_mem 2)
  set K₂ := Function.update K₁ (y - 1) (tri 2) with hKd
  have b3 : K₂ y = symv t t := by rw [hKd, Function.update_of_ne e1, b1]
  have b4 : K₂ (y + 1) = symv t t := by rw [hKd, Function.update_of_ne e2, b2]
  have e7 : y + 1 + 1 = y + 2 := by ring
  have a5 := ne_zero_of_double_zero (K := K₂) (x := y + 2) (t := t) (fun w ↦
    eq_zero_of_pair' (by omega : 3 ≤ N) hL (hK₂.update hy2 (symv_mem t w)) (x := y + 1) (s := t)
      (by rw [Function.update_of_ne e4, b4])
      (by rw [add_sub_cancel_right, Function.update_of_ne e3, b3])
      (.inr ⟨w, by rw [e7, Function.update_self]⟩)) ((hK₂ _).2 hy2) a4
  have hK₃ := hK₂.update hy2 (tri_mem 2)
  set K₃ := Function.update K₂ (y + 2) (tri 2) with hKe
  have a6 (x : ZMod N) : ∃ a : Fin 3, (x ∉ F → x ≠ y → x ≠ y + 1 → K₃ x = tri a) ∧
      (x = y - 1 ∨ x = y + 2 → a = 2) := by
    by_cases hx2 : x = y + 2
    · exact ⟨2, fun _ _ _ ↦ by rw [hx2, hKe, Function.update_self], fun _ ↦ rfl⟩
    by_cases hx0 : x = y - 1
    · exact ⟨2, fun _ _ _ ↦ by
        rw [hx0, hKe, Function.update_of_ne e5, hKd, Function.update_self], fun _ ↦ rfl⟩
    by_cases hx : x ∉ F ∧ x ≠ y ∧ x ≠ y + 1
    · obtain ⟨a, ha⟩ := a1 x hx.1 hx.2.1 hx.2.2
      exact ⟨a, fun _ _ _ ↦ by
        rw [hKe, Function.update_of_ne hx2, hKd, Function.update_of_ne hx0, ha],
        fun h ↦ absurd h (by simp [hx2, hx0])⟩
    · exact ⟨0, fun h h' h'' ↦ absurd ⟨h, h', h''⟩ hx, fun h ↦ absurd h (by simp [hx2, hx0])⟩
  choose c hc hc2 using a6
  refine ⟨K₃, c, hK₃, a5, by rw [hKe, Function.update_of_ne e3, b3],
    by rw [hKe, Function.update_of_ne e4, b4], hc, hc2 _ (.inl rfl), hc2 _ (.inr rfl), ?_⟩
  -- basis states in all columns
  obtain ⟨K₄, d1, d2, d3⟩ := exists_of_span L ({y, y + 1} : Finset (ZMod N))
    (A := Set.range tri) (fun x hx ↦ (hK₃ x).2 (by
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hy
      · exact mem_singleton.mp h ▸ hy1)) a5
  obtain ⟨p, hp⟩ := d1 y (by simp)
  obtain ⟨q, hq⟩ := d1 (y + 1) (by simp)
  refine ⟨fun x ↦ if x = y then p else if x = y + 1 then q else c x, ?_, fun x h h' ↦ by
    simp [h, h']⟩
  convert d3 using 2
  funext x
  rw [conf]
  by_cases hxy : x = y
  · subst hxy
    simp [hy, hp]
  by_cases hxy1 : x = y + 1
  · subst hxy1
    simp [hy1, e6.symm, hq]
  · rw [d2 x (by simp [hxy, hxy1])]
    by_cases hx : x ∈ F
    · rw [ite_eq_left hx, (hK₃ x).1 hx]
    · rw [ite_eq_right hx, ite_eq_right hxy, ite_eq_right hxy1, hc x hx hxy hxy1]

/-- A sum over the ring, beginning at the column `o`. -/
theorem sum_ring [NeZero N] (o : ZMod N) (f : ZMod N → ℕ) :
    ∑ x, f x = ∑ j ∈ range N, f (o + (j : ZMod N)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft o)]
  symm
  refine sum_nbij' (fun j ↦ (j : ZMod N)) ZMod.val (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ mem_range.mpr (ZMod.val_lt x)) (fun j hj ↦ ZMod.val_natCast_of_lt (mem_range.mp hj))
    (fun x _ ↦ ZMod.natCast_zmod_val x) fun _ _ ↦ rfl

/-- **The bound without singlets**, if two neighbouring triplets can be in the same direction. -/
private theorem weight_ring (hN : 4 ≤ N) (hL : Condition L) {d : ℕ}
    (hd : ∀ F c, L (conf F c) ≠ 0 → ∑ j ∈ range N, weight F c (0 + (j : ZMod N)) = d)
    {K : ZMod N → Column} (hK : Pat ∅ K) (h0 : L K ≠ 0) {y : ZMod N} {t : ℂ}
    (h1 : K y = symv t t) (h2 : K (y + 1) = symv t t) : N - 1 ≤ d := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨K₂, c, a1, a2, a3, a4, a5, a6, a7, c', a8, a9⟩ := exists_normal hN hL hK h0
    (notMem_empty _) (notMem_empty _) (notMem_empty _) (notMem_empty _) h1 h2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  have hn : ((n + 4 : ℕ) : ZMod (n + 4)) = 0 := ZMod.natCast_self _
  have hc' (j : ℕ) (hj : j < n + 4) (h1 : j ≠ n + 2) (h2 : j ≠ n + 3) :
      c' (y + 2 + (j : ZMod (n + 4))) = c (y + 2 + (j : ZMod (n + 4))) := by
    refine a9 _ (fun h ↦ h1 ?_) fun h ↦ h2 ?_
    · refine add_natCast_inj (y + 2) hj (by omega) (h.trans ?_)
      push_cast at hn ⊢
      linear_combination -hn
    · refine add_natCast_inj (y + 2) hj (by omega) (h.trans ?_)
      push_cast at hn ⊢
      linear_combination -hn
  have e0 : y + 2 + ((n + 1 : ℕ) : ZMod (n + 4)) = y - 1 := by
    push_cast at hn ⊢
    linear_combination hn
  have e1 : y + 2 + ((n + 2 : ℕ) : ZMod (n + 4)) = y := by
    push_cast at hn ⊢
    linear_combination hn
  have e2 : y + 2 + ((n + 3 : ℕ) : ZMod (n + 4)) = y + 1 := by
    push_cast at hn ⊢
    linear_combination hn
  have h3 := hd ∅ c' a8
  rw [← sum_ring, sum_ring (y + 2), sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ'] at h3
  simp only [weight, notMem_empty, ite_false] at h3
  rw [hc' 0 (by omega) (by omega) (by omega), hc' (n + 1) (by omega) (by omega) (by omega), e0, a6,
    Nat.cast_zero, add_zero, a7] at h3
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp at h3
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h4 := le_sum_weight hN hL a1 a2 (o := y + 2) (c := c) m (by omega) (fun j hj ↦ ?_)
      (ends_of_pair hN hL (by omega) (notMem_empty _) ?_ (t := t) ?_ ?_)
    · rw [sum_congr rfl fun j hj ↦ by
        rw [hc' (j + 1) (by have := mem_range.mp hj; omega) (by have := mem_range.mp hj; omega)
          (by have := mem_range.mp hj; omega)]] at h3
      have h5 : ((2 : Fin 3) : ℕ) = 2 := rfl
      rw [h5] at h3
      omega
    · refine a5 _ (notMem_empty _) (fun h ↦ ?_) fun h ↦ ?_
      · have := add_natCast_inj (y + 2) (by omega) (by omega) (h.trans e1.symm)
        omega
      · have := add_natCast_inj (y + 2) (by omega) (by omega) (h.trans e2.symm)
        omega
    · rw [e0, a5 _ (notMem_empty _) (fun h ↦ ?_) fun h ↦ ?_, a6]
      · exact (mt ZMod.one_eq_zero_iff.1 (by omega : m + 1 + 4 ≠ 1)) (by linear_combination -h)
      · exact LGT.two_ne_zero_of_three_le (by omega : 3 ≤ m + 1 + 4) (by linear_combination -h)
    · rw [e1, a3]
    · rw [e2, a4]

/-- **The bound with a singlet in the column `o`**, if two neighbouring triplets behind the last
singlet can be in the same direction. -/
private theorem weight_interval (hN : 4 ≤ N) (hL : Condition L) {d : ℕ}
    (hd : ∀ F c, L (conf F c) ≠ 0 → ∑ j ∈ range N, weight F c (0 + (j : ZMod N)) = d)
    {F : Finset (ZMod N)} {o : ZMod N} (ho : o ∈ F)
    (hend : ∀ (j : ℕ) (K : ZMod N → Column), j + 1 < N → Pat F K →
      o + (j : ZMod N) ∉ F → o + ((j + 1 : ℕ) : ZMod N) ∈ F → Ends L F o j K)
    {K : ZMod N → Column} (hK : Pat F K) (h0 : L K ≠ 0) {z : ℕ} {t : ℂ} (hz : z + 5 ≤ N)
    (hF : ∀ j : ℕ, z < j → j < N → o + (j : ZMod N) ∉ F)
    (h1 : K (o + ((z + 2 : ℕ) : ZMod N)) = symv t t)
    (h2 : K (o + ((z + 3 : ℕ) : ZMod N)) = symv t t) : N ≤ d := by
  have : NeZero N := ⟨by omega⟩
  have e1 (i j : ℕ) (hi : i = j + 1) :
      o + (i : ZMod N) = o + (j : ZMod N) + 1 := by
    subst hi
    push_cast
    ring
  have e2 : o + ((z + 1 : ℕ) : ZMod N) = o + ((z + 2 : ℕ) : ZMod N) - 1 := by
    push_cast
    ring
  have e3 : o + ((z + 4 : ℕ) : ZMod N) = o + ((z + 2 : ℕ) : ZMod N) + 2 := by
    push_cast
    ring
  have e4 := e1 (z + 3) (z + 2) rfl
  obtain ⟨K₂, c, a1, a2, a3, a4, a5, a6, a7, c', a8, a9⟩ := exists_normal hN hL hK h0
    (hF (z + 2) (by omega) (by omega)) (e4 ▸ hF (z + 3) (by omega) (by omega))
    (e2 ▸ hF (z + 1) (by omega) (by omega)) (e3 ▸ hF (z + 4) (by omega) (by omega)) h1 (e4 ▸ h2)
  rw [← e4] at a4 a5 a9
  rw [← e2] at a6
  rw [← e3] at a7
  have hne {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) : o + (i : ZMod N) ≠ o + j :=
    fun h ↦ hij (add_natCast_inj o hi hj h)
  have hb {j : ℕ} (hj : j < N) (h2 : j ≠ z + 2) (h3 : j ≠ z + 3) (hjF : o + (j : ZMod N) ∉ F) :
      K₂ (o + j) = tri (c (o + j)) :=
    a5 _ hjF (hne hj (by omega) h2) (hne hj (by omega) h3)
  have hw {j : ℕ} (hj : j < N) (h2 : j ≠ z + 2) (h3 : j ≠ z + 3) :
      weight F c' (o + j) = if o + (j : ZMod N) ∈ F then 1 else (c (o + j) : ℕ) := by
    rw [weight, a9 _ (hne hj (by omega) h2) (hne hj (by omega) h3)]
  -- the columns before the pair
  have hleft := sum_weight_eq hN hL ho (Y := z) (fun j K hj hK ↦ hend j K (by omega) hK) a1 a2
    (c := c) z le_rfl (by omega) (fun j hj hjF ↦ hb (by omega) (by omega) (by omega) hjF) (by
      by_cases hzF : o + (z : ZMod N) ∈ F
      · exact .inl hzF
      · refine .inr (ends_of_pair hN hL (by omega) (hF (z + 1) (by omega) (by omega)) (t := t) ?_
          a3 a4)
        rw [hb (by omega) (by omega) (by omega) (hF (z + 1) (by omega) (by omega)), a6])
  -- the columns behind the pair, in the opposite order
  obtain ⟨r, hr⟩ : ∃ r, z + 5 + r = N := ⟨N - (z + 5), by omega⟩
  have hNN : ((z + 5 + r : ℕ) : ZMod N) = 0 := by rw [hr, ZMod.natCast_self]
  have hmem (x : ZMod N) : x ∈ F.image (fun x ↦ -x) ↔ -x ∈ F := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [neg_neg]
    · exact fun h ↦ mem_image.mpr ⟨-x, h, neg_neg x⟩
  have eneg (j k : ℕ) (hjk : j + k = z + 5 + r) : -(-o + (j : ZMod N)) = o + k := by
    rw [← hjk] at hNN
    push_cast at hNN ⊢
    linear_combination -hNN
  have hFneg (j : ℕ) (hj : 0 < j) (hj2 : j ≤ r + 4) :
      -o + (j : ZMod N) ∉ F.image (fun x ↦ -x) := by
    rw [hmem, eneg j (z + 5 + r - j) (by omega)]
    exact hF _ (by omega) (by omega)
  have hright := sum_weight_eq (L := reflect L) (F := F.image fun x ↦ -x) (o := -o)
    (K := fun x ↦ K₂ (-x)) (c := fun x ↦ c (-x)) (Y := r) hN hL.reflect
    (by rw [hmem, neg_neg]; exact ho)
    (fun j K hj _ _ hjF ↦ absurd hjF (hFneg (j + 1) (by omega) (by omega)))
    (fun x ↦ ⟨fun hx ↦ (a1 _).1 ((hmem x).mp hx), fun hx ↦ (a1 _).2 fun h ↦ hx ((hmem x).mpr h)⟩)
    (by rw [reflect_apply]; simpa using a2) r le_rfl (by omega) (fun j hj hjF ↦ ?_) ?_
  rotate_left
  · have hj0 : j ≠ 0 := by
      rintro rfl
      rw [hmem] at hjF
      simp [ho] at hjF
    rw [eneg j (z + 5 + r - j) (by omega)]
    exact hb (by omega) (by omega) (by omega) (hF _ (by omega) (by omega))
  · rcases Nat.eq_zero_or_pos r with h | h
    · left
      rw [hmem, h]
      simpa using ho
    · refine .inr (ends_of_pair hN hL.reflect (by omega) (hFneg _ (by omega) (by omega))
        (t := t) ?_ ?_ ?_)
      · rw [eneg (r + 1) (z + 4) (by omega),
          hb (by omega) (by omega) (by omega) (hF (z + 4) (by omega) (by omega)), a7]
      · rw [eneg (r + 2) (z + 3) (by omega), a4]
      · rw [eneg (r + 3) (z + 2) (by omega), a3]
  -- the total weight
  have h3 := hd F c' a8
  rw [← sum_ring, sum_ring o, show range N = range (z + 1 + 4 + r) by rw [← hr],
    sum_range_add, sum_range_add, sum_congr rfl fun j hj ↦ by
      rw [hw (by have := mem_range.mp hj; omega) (by have := mem_range.mp hj; omega)
        (by have := mem_range.mp hj; omega)], hleft] at h3
  rw [sum_range_succ'] at hright
  have h4 : ∑ j ∈ range r, weight F c' (o + ((z + 1 + 4 + j : ℕ) : ZMod N)) = r := by
    rw [← sum_range_reflect]
    have h5 : (if -o + ((0 : ℕ) : ZMod N) ∈ F.image (fun x ↦ -x) then 1
        else (c (-(-o + ((0 : ℕ) : ZMod N))) : ℕ)) = 1 := ite_eq_left (by
      rw [hmem]
      simpa using ho)
    rw [h5] at hright
    refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) (Nat.succ_injective hright)
    have hj := mem_range.mp hj
    rw [hw (by omega) (by omega) (by omega)]
    have h6 := eneg (j + 1) (z + 1 + 4 + (r - 1 - j)) (by omega)
    rw [← h6]
    simp only [hmem]
  have h5 : 4 ≤ ∑ j ∈ range 4, weight F c' (o + ((z + 1 + j : ℕ) : ZMod N)) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
      hw (j := z + 1 + 0) (by omega) (by omega) (by omega),
      hw (j := z + 1 + 3) (by omega) (by omega) (by omega),
      ite_eq_right (hF _ (by omega) (by omega)), ite_eq_right (hF _ (by omega) (by omega)),
      show z + 1 + 0 = z + 1 from rfl, show z + 1 + 3 = z + 4 from rfl, a6, a7]
    have h7 : ((2 : Fin 3) : ℕ) = 2 := rfl
    omega
  omega

/-- **The end of an interval of triplets** in front of a singlet other than the one in the column
`o`. The pattern `F` has the smallest number of singlets for which the form does not vanish, and
the form vanishes for the pattern in which the singlet is moved by two columns towards `o`. -/
private theorem ends_of_min (hN : 4 ≤ N) (hL : Condition L) {F : Finset (ZMod N)} {o : ZMod N}
    (ho : o ∈ F) (hmin : ∀ F' K, #F' < #F → Pat F' K → L K = 0)
    (hmove : ∀ F' K, #F' = #F → o ∈ F' →
      ∑ x ∈ F', (x - o).val < ∑ x ∈ F, (x - o).val → Pat F' K → L K = 0)
    {j : ℕ} {K : ZMod N → Column} (hj : j + 1 < N) (hjF : o + (j : ZMod N) ∉ F)
    (hj1 : o + ((j + 1 : ℕ) : ZMod N) ∈ F) : Ends L F o j K := by
  refine ⟨0, fun K' hK' _ s _ hs hw ↦ ?_⟩
  set x := o + (j : ZMod N) with hx
  have n1 := (mt ZMod.one_eq_zero_iff.1 (by omega : N ≠ 1))
  have n2 := LGT.two_ne_zero_of_three_le (by omega : 3 ≤ N)
  have e1 : o + ((j + 1 : ℕ) : ZMod N) = x + 1 := by
    rw [hx]
    push_cast
    ring
  rw [e1] at hj1
  have hpq : x - 1 ≠ x + 1 := fun h ↦ n2 (by linear_combination -h)
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hx] at hjF
    simp [ho] at hjF
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  by_cases hx0 : x - 1 ∈ F
  · -- both neighbours are singlets: replace them by triplets
    have h1 := (condition_expand (by omega) hL K' x s (s - 1) (s - 1) hs).1
    have h2 := hmin ((F.erase (x + 1)).erase (x - 1)) (Function.update (Function.update K' (x - 1)
      (symv s (s - 1))) (x + 1) (symv s (s - 1)))
      ((card_erase_lt_of_mem (mem_erase.mpr ⟨hpq, hx0⟩)).trans (card_erase_lt_of_mem hj1))
      fun y ↦ ?_
    · have h3 : Function.update (Function.update K' (x - 1) sing) (x + 1) sing = K' := by
        conv_lhs => rw [show Function.update K' (x - 1) sing = K' by
          rw [← (hK' _).1 hx0, Function.update_eq_self]]
        rw [← (hK' _).1 hj1, Function.update_eq_self]
      rw [h2, h3] at h1
      linear_combination h1
    · by_cases hy1 : y = x + 1
      · subst hy1
        simp [symv_mem]
      by_cases hy0 : y = x - 1
      · subst hy0
        rw [Function.update_of_ne hpq]
        simp [symv_mem]
      · rw [Function.update_of_ne hy1, Function.update_of_ne hy0]
        simpa [hy1, hy0] using hK' y
  · -- move the singlet from `x + 1` to `x - 1`
    obtain ⟨w, hw⟩ := hw.resolve_left hx0
    have h1 := (condition_expand (by omega) hL K' x s w (s - 1) hs).2
    have hox : o ≠ x + 1 := by
      rw [← e1]
      intro h
      have := add_natCast_inj o (j := 0) (by omega) hj (by simpa using h)
      omega
    have hx0' : x - 1 ∉ F.erase (x + 1) := fun h ↦ hx0 (mem_of_mem_erase h)
    have v0 : (x - 1 - o).val = i := by
      rw [show x - 1 - o = ((i : ℕ) : ZMod N) by rw [hx]; push_cast; ring]
      exact ZMod.val_natCast_of_lt (by omega)
    have v1 : (x + 1 - o).val = i + 2 := by
      rw [show x + 1 - o = ((i + 2 : ℕ) : ZMod N) by rw [hx]; push_cast; ring]
      exact ZMod.val_natCast_of_lt (by omega)
    have h2 := hmove (insert (x - 1) (F.erase (x + 1))) (Function.update (Function.update K' (x - 1)
      sing) (x + 1) (symv s (s - 1))) ?_ ?_ ?_ fun y ↦ ?_
    · rw [h2, ← hw, Function.update_eq_self, ← (hK' _).1 hj1, Function.update_eq_self] at h1
      linear_combination h1
    · rw [card_insert_of_notMem hx0', card_erase_add_one hj1]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hox, ho⟩)
    · rw [sum_insert hx0', v0, ← add_sum_erase F _ hj1, v1]
      omega
    · by_cases hy1 : y = x + 1
      · subst hy1
        simp [symv_mem, hpq.symm]
      by_cases hy0 : y = x - 1
      · subst hy0
        rw [Function.update_of_ne hpq]
        simp
      · rw [Function.update_of_ne hy1, Function.update_of_ne hy0]
        simpa [hy1, hy0] using hK' y

/-- The singlet and the triplet states span the states of a column. -/
private theorem mem_span_basis (v : Column) :
    v ∈ Submodule.span ℂ (Set.range tri ∪ {sing}) := by
  have h (a : Fin 3) : tri a ∈ Submodule.span ℂ (Set.range tri ∪ {sing}) :=
    Submodule.subset_span (.inl ⟨a, rfl⟩)
  have hs : sing ∈ Submodule.span ℂ (Set.range tri ∪ {sing}) := Submodule.subset_span (.inr rfl)
  have h1 : v = v (false, false) • tri 0 + (v (true, false) + v (false, true)) • tri 1 +
      v (true, true) • tri 2 + (v (true, false) - v (false, true)) • sing := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> simp [tri, sing] <;> ring
  rw [h1]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h 0)) (Submodule.smul_mem _ _ (h 1)))
    (Submodule.smul_mem _ _ (h 2))) (Submodule.smul_mem _ _ hs)

private theorem exists_conf {F : Finset (ZMod N)} [NeZero N] {K : ZMod N → Column} (hK : Pat F K)
    (h0 : L K ≠ 0) : ∃ c, L (conf F c) ≠ 0 := by
  obtain ⟨K', h1, h2, h3⟩ := exists_of_span L Fᶜ (A := Set.range tri)
    (fun x hx ↦ (hK x).2 (mem_compl.mp hx)) h0
  choose! c hc using h1
  refine ⟨c, ?_⟩
  convert h3 using 2
  funext x
  by_cases hx : x ∈ F
  · rw [conf, ite_eq_left hx, h2 x (by simpa using hx), (hK x).1 hx]
  · rw [conf, ite_eq_right hx, hc x (mem_compl.mpr hx)]

/-- **The lower bound for the weight.** Let a multilinear form of the states of `N ≥ 4` columns in a
ring satisfy the conditions `ManyBody.ColumnChain.Condition`, and let it vanish on all products of
basis states with a weight other than `d`. If it is not zero, then `d ≥ N - 1`. -/
theorem sub_one_le_weight (hN : 4 ≤ N) (hL : Condition L) {d : ℕ}
    (hd : ∀ F c, L (conf F c) ≠ 0 → ∑ j ∈ range N, weight F c (0 + (j : ZMod N)) = d)
    {K : ZMod N → Column} (h0 : L K ≠ 0) : N - 1 ≤ d := by
  have : NeZero N := ⟨by omega⟩
  classical
  -- a pattern of singlets for which the form does not vanish
  obtain ⟨K₀, a1, -, a3⟩ := exists_of_span L univ (fun x _ ↦ mem_span_basis (K x)) h0
  have hpat : Pat (univ.filter fun x ↦ K₀ x = sing) K₀ := fun x ↦ by
    refine ⟨fun hx ↦ (mem_filter.mp hx).2, fun hx ↦ ?_⟩
    rcases a1 x (mem_univ _) with ⟨a, ha⟩ | h
    · exact ha ▸ tri_mem a
    · exact (hx (mem_filter.mpr ⟨mem_univ x, h⟩)).elim
  -- the smallest number of singlets
  obtain ⟨F₁, hF₁, hmin⟩ := exists_min_image
    (univ.filter fun F : Finset (ZMod N) ↦ ∃ K, Pat F K ∧ L K ≠ 0) card
    ⟨_, mem_filter.mpr ⟨mem_univ _, K₀, hpat, a3⟩⟩
  have hmin (F' : Finset (ZMod N)) (K : ZMod N → Column) (h : #F' < #F₁) (hK : Pat F' K) :
      L K = 0 := by
    by_contra hc
    exact absurd (hmin F' (mem_filter.mpr ⟨mem_univ _, K, hK, hc⟩)) (not_le.mpr h)
  rcases F₁.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · -- no singlets
    obtain ⟨K₁, b1, b2⟩ := (mem_filter.mp hF₁).2
    by_contra hlt
    have h1 : ∃ (y : ZMod N) (K : ZMod N → Column) (t : ℂ), Pat ∅ K ∧ L K ≠ 0 ∧
        K y = symv t t ∧ K (y + 1) = symv t t := by
      by_contra hc
      push Not at hc
      have h2 := card_le_weight (by omega : 3 ≤ N) (W := univ) (P := univ) (D := d)
        (fun x _ ↦ (b1 x).2 (notMem_empty _)) b2 (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
        (fun y _ K' _ hK' t ht ht1 ↦ by
          by_contra h3
          exact hc y K' t (fun x ↦ ⟨fun hx ↦ absurd hx (notMem_empty _),
            fun _ ↦ hK' x (mem_univ _)⟩) h3 ht ht1) fun c hc ↦ ?_
      · rw [card_univ, ZMod.card] at h2
        omega
      · have h3 := hd ∅ c (by
          convert hc using 3
          funext x
          simp [conf])
        rw [← sum_ring] at h3
        simpa [weight] using h3.le
    obtain ⟨y, K, t, c1, c2, c3, c4⟩ := h1
    exact hlt (weight_ring hN hL hd c1 c2 c3 c4)
  · -- the pattern with the singlets as close to `o` as possible
    obtain ⟨F, hF, hF2⟩ := exists_min_image (univ.filter fun F : Finset (ZMod N) ↦
      (∃ K, Pat F K ∧ L K ≠ 0) ∧ #F = #F₁ ∧ o ∈ F) (fun F ↦ ∑ x ∈ F, (x - o).val)
      ⟨F₁, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hF₁).2, rfl, ho⟩⟩
    obtain ⟨-, ⟨K₁, b1, b2⟩, hFc, hoF⟩ := mem_filter.mp hF
    have hend (j : ℕ) (K : ZMod N → Column) (hj : j + 1 < N) (_ : Pat F K)
        (hjF : o + (j : ZMod N) ∉ F) (hj1 : o + ((j + 1 : ℕ) : ZMod N) ∈ F) : Ends L F o j K :=
      ends_of_min hN hL hoF (fun F' K h ↦ hmin F' K (hFc ▸ h)) (fun F' K h1 h2 h3 h4 ↦ by
        by_contra hc
        exact absurd (hF2 F' (mem_filter.mpr ⟨mem_univ _, ⟨K, h4, hc⟩, h1.trans hFc, h2⟩))
          (not_le.mpr h3)) hj hjF hj1
    obtain ⟨c, hc⟩ := exists_conf b1 b2
    -- the last singlet
    obtain ⟨m, hm, hm2⟩ := exists_max_image ((range N).filter fun j : ℕ ↦ o + (j : ZMod N) ∈ F) id
      ⟨0, by simp [hoF]; omega⟩
    simp only [mem_filter, mem_range, id] at hm hm2
    have hlast (j : ℕ) (hj : m < j) (hjN : j < N) : o + (j : ZMod N) ∉ F := fun h ↦
      absurd (hm2 j ⟨hjN, h⟩) (not_le.mpr hj)
    obtain ⟨r, hr⟩ : ∃ r, m + 1 + r = N := ⟨N - (m + 1), by omega⟩
    by_contra hlt
    -- the columns behind the last singlet
    let W : Finset (ZMod N) := (range r).image fun j ↦ o + ((m + 1 + j : ℕ) : ZMod N)
    have hWinj {r' : ℕ} (hr' : r' ≤ r) : Set.InjOn (fun j : ℕ ↦ o + ((m + 1 + j : ℕ) : ZMod N))
        (range r' : Set ℕ) := fun i hi j hj h ↦ by
      have hi := mem_range.mp (mem_coe.mp hi)
      have hj := mem_range.mp (mem_coe.mp hj)
      have := add_natCast_inj o (by omega) (by omega) h
      omega
    have hWF (x : ZMod N) (hx : x ∈ W) : x ∉ F := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have := mem_range.mp hj
      exact hlast _ (by omega) (by omega)
    have hdeg (c' : ZMod N → Fin 3)
        (hc' : L (fun x ↦ if x ∈ W then tri (c' x) else conf F c x) ≠ 0) :
        ∑ x ∈ W, (c' x : ℕ) ≤ d - (m + 1) := by
      let c₂ : ZMod N → Fin 3 := fun x ↦ if x ∈ W then c' x else c x
      have h1 : (fun x ↦ if x ∈ W then tri (c' x) else conf F c x) = conf F c₂ := by
        funext x
        by_cases hx : x ∈ W
        · simp [conf, c₂, hx, hWF x hx]
        · simp [conf, c₂, hx]
      rw [h1] at hc'
      have h2 := hd F c₂ hc'
      have h3 := sum_weight_eq hN hL hoF (Y := N - 1) (fun j K hj hK ↦ hend j K (by omega) hK)
        (pat_conf F c₂) hc' (c := c₂) m (by omega) hm.1
        (fun j _ hjF ↦ ite_eq_right hjF) (.inl hm.2)
      rw [← sum_ring, sum_ring o, show range N = range (m + 1 + r) by rw [hr], sum_range_add] at h2
      have h4 : ∑ x ∈ W, (c' x : ℕ) =
          ∑ j ∈ range r, weight F c₂ (o + ((m + 1 + j : ℕ) : ZMod N)) := by
        rw [sum_image (hWinj le_rfl)]
        refine sum_congr rfl fun j hj ↦ ?_
        have hx : o + ((m + 1 + j : ℕ) : ZMod N) ∈ W := mem_image.mpr ⟨j, hj, rfl⟩
        rw [weight, ite_eq_right (hWF _ hx)]
        simp only [c₂, hx, ite_true]
      have h5 : ∑ j ∈ range (m + 1), weight F c₂ (o + (j : ZMod N)) = m + 1 := h3
      omega
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- the last column is a singlet
      have h3 := sum_weight_eq hN hL hoF (Y := N - 1) (fun j K hj hK ↦ hend j K (by omega) hK)
        (pat_conf F c) hc (c := c) m (by omega) hm.1 (fun j _ hjF ↦ ite_eq_right hjF) (.inl hm.2)
      have h2 := hd F c hc
      rw [← sum_ring, sum_ring o, show range N = range (m + 1) by rw [← hr, hr0, add_zero]] at h2
      have h5 : ∑ j ∈ range (m + 1), weight F c (o + (j : ZMod N)) = m + 1 := h3
      omega
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    let P : Finset (ZMod N) := (range n).image fun j ↦ o + ((m + 1 + j : ℕ) : ZMod N)
    have hPcard : #P = n := by
      rw [card_image_of_injOn (hWinj (Nat.le_succ n)), card_range]
    have hsucc (j : ℕ) : o + ((m + 1 + j : ℕ) : ZMod N) + 1 =
        o + ((m + 1 + (j + 1) : ℕ) : ZMod N) := by
      push_cast
      ring
    have h1 := card_le_weight (by omega : 3 ≤ N) (W := W) (P := P) (K := conf F c)
      (D := d - (m + 1)) (fun x hx ↦ (pat_conf F c x).2 (hWF x hx)) hc (fun y hy ↦ ?_)
      (fun y hy K' hK' hKs t ht ht1 ↦ ?_) hdeg
    · -- the interval begins at a singlet, so its total weight is at least `d - (m + 1)`
      rw [hPcard] at h1
      have h3 := sum_weight_eq hN hL hoF (Y := N - 1) (fun j K hj hK ↦ hend j K (by omega) hK)
        (pat_conf F c) hc (c := c) m (by omega) hm.1 (fun j _ hjF ↦ ite_eq_right hjF) (.inl hm.2)
      have h2 := hd F c hc
      rw [← sum_ring, sum_ring o, show range N = range (m + 1 + (n + 1)) by rw [hr],
        sum_range_add] at h2
      have h5 : ∑ j ∈ range (m + 1), weight F c (o + (j : ZMod N)) = m + 1 := h3
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      have hj := mem_range.mp hj
      exact ⟨mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩,
        mem_image.mpr ⟨j + 1, mem_range.mpr (by omega), (hsucc j).symm⟩⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      have hj := mem_range.mp hj
      have hK'F : Pat F K' := fun x ↦ by
        by_cases hx : x ∈ W
        · exact ⟨fun h ↦ absurd h (hWF x hx), fun _ ↦ hKs x hx⟩
        · rw [hK' x hx]
          exact pat_conf F c x
      by_contra hne
      -- the pair is not at an end of the interval
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · refine hne (eq_zero_of_pair (by omega : 3 ≤ N) hL hK'F ht ht1 (.inl ?_))
        have h4 : o + ((m + 1 + 0 : ℕ) : ZMod N) - 1 = o + (m : ZMod N) := by
          push_cast
          ring
        rw [h4]
        exact hm.2
      by_cases hjn : j + 1 = n
      · refine hne (eq_zero_of_pair' (by omega : 3 ≤ N) hL hK'F ht1
          (by rw [add_sub_cancel_right]; exact ht) (.inl ?_))
        have h4 : o + ((m + 1 + j : ℕ) : ZMod N) + 1 + 1 = o := by
          have h5 : ((m + 1 + (n + 1) : ℕ) : ZMod N) = 0 := by rw [hr, ZMod.natCast_self]
          rw [← hjn] at h5
          push_cast at h5 ⊢
          linear_combination h5
        rw [h4]
        exact hoF
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hsucc] at ht1
      have h6 := weight_interval hN hL hd hoF hend hK'F hne (z := m + i) (by omega)
        (fun k hk hkN ↦ hlast k (by omega) hkN)
        (by rw [show m + i + 2 = m + 1 + (i + 1) by omega]; exact ht)
        (by rw [show m + i + 3 = m + 1 + (i + 1 + 1) by omega]; exact ht1)
      omega

end ColumnChain

end ManyBody

end
