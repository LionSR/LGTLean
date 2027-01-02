/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import LGTLean.Net.EulerianRelations
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The number of relations between valence bond states of a 4-regular graph

For a connected 4-regular multigraph with `|V|` vertices the relations of
`LGTLean/Net/EulerianRelations.lean` form a space of dimension at least `|V| + 2`. So the states of
the Eulerian orientations span a space whose dimension is smaller than the number of these
orientations by at least `|V| + 2` (`ManyBody.EulerianState.finrank_span_ket_add_le`). For the
checkerboard lattice `|V|` is the number of crossed plaquettes.

## Proof

It has to be shown that the affine functions `S ↦ α + Σ_e β e s_e(S)` on the Eulerian orientations
form a space of this dimension, that is, that such a function vanishes only if `α = 0` and `β` is
the difference of a function on the vertices. The reversal of `S` gives `α = 0`. If `β` is not a
difference, there is a closed walk on which its sum is not zero; a shortest one visits every vertex
at most once. Pair the four edge ends at each vertex, so that the walk is one of the closed trails
that arise. These trails can be oriented independently of each other
(`ManyBody.EulerianState.exists_colouring_of_involutive`), and the difference of two orientations
gives the sum of `β` on the walk.

The bound is not sharp for every graph: two copies of `K₅` without an edge, joined by two edges,
have 46 relations by computer, and `|V| + 2 = 12`. For 4-edge-connected graphs there is equality,
see `LGTLean/Net/EulerianRank.lean`.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.EulerianState.finrank_span_ket_add_le`.
* `ManyBody.EulerianState.finrank_span_ket_torus_add_le`: the checkerboard lattice on a torus.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

open LGT (flipDir complexSign flipDir_flipDir flipDir_ne)

/-- **Two involutions without fixed points can be coloured with two colours**: there is a function
that both of them negate. -/
theorem exists_colouring_of_involutive {D : Type*} {ι τ : D → D} (hι : Function.Involutive ι)
    (hτ : Function.Involutive τ) (hι' : ∀ d, ι d ≠ d) (hτ' : ∀ d, τ d ≠ d) :
    ∃ χ : D → Bool, (∀ d, χ (ι d) = !χ d) ∧ ∀ d, χ (τ d) = !χ d := by
  classical
  set i : Equiv.Perm D := hι.toPerm with hi
  set t : Equiv.Perm D := hτ.toPerm with ht
  set w : Equiv.Perm D := i * t with hw
  have hii : i * i = 1 := by ext d; exact hι d
  have htt : t * t = 1 := by ext d; exact hτ d
  have hconj : i * w * i⁻¹ = w⁻¹ := by
    have h1 : i⁻¹ = i := inv_eq_of_mul_eq_one_right hii
    have h2 : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
    rw [hw, mul_inv_rev, h1, h2, ← mul_assoc, hii, one_mul]
  have hpow (k : ℤ) (d : D) : ι ((w ^ k) d) = (w ^ (-k)) (ι d) := by
    have h1 : i * w ^ k * i⁻¹ = w ^ (-k) := by rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
    have h2 : i * w ^ k = w ^ (-k) * i := by rw [← h1, inv_mul_cancel_right]
    exact congrArg (fun p : Equiv.Perm D ↦ p d) h2
  have hwd (d : D) : w d = ι (τ d) := rfl
  -- an involution does not map a cycle of the product to itself
  have hns (d : D) : ¬ w.SameCycle d (ι d) := by
    rintro ⟨k, hk⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine hι' ((w ^ m) d) ?_
      rw [hpow, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hτ' ((w ^ m) d) ?_
      have h1 : ι ((w ^ m) d) = ι (τ ((w ^ m) d)) := by
        rw [hpow, ← hk, ← hwd, ← Equiv.Perm.mul_apply, ← zpow_add, ← Equiv.Perm.mul_apply,
          ← zpow_one_add]
        congr 2
        ring
      exact (hι.injective h1).symm
  let q : D → Quotient (Equiv.Perm.SameCycle.setoid w) := Quotient.mk _
  have hq (d d' : D) : q d = q d' ↔ w.SameCycle d d' := Quotient.eq
  let _ : LinearOrder (Quotient (Equiv.Perm.SameCycle.setoid w)) := linearOrderOfSTO WellOrderingRel
  have hqι (d : D) : q d ≠ q (ι d) := fun h ↦ hns d ((hq _ _).mp h)
  have h1 (d : D) : q (ι (τ d)) = q d := ((hq _ _).mpr ⟨1, by rw [zpow_one, hwd]⟩).symm
  have h2 (d : D) : q (τ d) = q (ι d) := by
    refine ((hq _ _).mpr ⟨1, ?_⟩)
    rw [zpow_one, hwd, hτ]
  have h3 (d : D) : decide (q (ι d) < q d) = !decide (q d < q (ι d)) := by
    rcases lt_or_gt_of_ne (hqι d) with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  refine ⟨fun d ↦ decide (q d < q (ι d)), fun d ↦ ?_, fun d ↦ ?_⟩
  · simp only [hι d, h3]
  · simp only [h1, h2, h3]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The vertex of an edge end. -/
def at' (ends : E → Bool → V) (d : E × Bool) : V :=
  ends d.1 d.2

/-- **A graph with four edge ends at every vertex.** -/
def IsFourRegular (ends : E → Bool → V) : Prop :=
  ∀ v, #{d : E × Bool | at' ends d = v} = 4

section

variable [DecidableEq E] {ends : E → Bool → V}

omit [Fintype V] in
/-- A colouring of the edge ends by two pairings defines a balanced orientation. -/
theorem isBalanced_of_colouring (h4 : IsFourRegular ends) {τ : E × Bool → E × Bool}
    (hτ : ∀ d, τ (τ d) = d) (hat : ∀ d, at' ends (τ d) = at' ends d) {χ : E × Bool → Bool}
    (h1 : ∀ d, χ (flipDir d) = !χ d) (h2 : ∀ d, χ (τ d) = !χ d) :
    IsBalanced ends fun e ↦ χ (e, true) := by
  intro v
  have h3 : #{d : E × Bool | at' ends d = v ∧ χ d = true} =
      #{d : E × Bool | at' ends d = v ∧ χ d = false} := by
    refine card_nbij' τ τ ?_ ?_ (fun d _ ↦ hτ d) fun d _ ↦ hτ d
    all_goals
      intro d hd
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      simp [hat, h2, hd]
  have h5 : #{d : E × Bool | at' ends d = v ∧ χ d = true} +
      #{d : E × Bool | at' ends d = v ∧ χ d = false} = 4 := by
    rw [← h4 v, ← card_filter_add_card_filter_not (s := {d : E × Bool | at' ends d = v})
      (fun d ↦ χ d = true), filter_filter, filter_filter]
    simp
  have h6 : #{e | ends e (χ (e, true)) = v} = #{d : E × Bool | at' ends d = v ∧ χ d = true} := by
    have h7 (e : E) : χ (e, χ (e, true)) = true := by
      cases h : χ (e, true)
      · have := h1 (e, true)
        simpa [flipDir, h] using this
      · exact h
    refine card_nbij' (fun e ↦ (e, χ (e, true))) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro e he
      have he : ends e (χ (e, true)) = v := by simpa using he
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he, h7 e⟩)
    · rintro ⟨e, b⟩ hd
      have hd : at' ends (e, b) = v ∧ χ (e, b) = true := by simpa using hd
      have hb : χ (e, true) = b := by
        cases b
        · have := h1 (e, true)
          simp only [flipDir, Bool.not_true, hd.2] at this
          simpa using this.symm
        · exact hd.2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [hb]
      exact hd.1
    · rintro ⟨e, b⟩ hd
      have hd : at' ends (e, b) = v ∧ χ (e, b) = true := by simpa using hd
      cases b
      · have := h1 (e, true)
        simp only [flipDir, Bool.not_true, hd.2] at this
        simp [show χ (e, true) = false by simpa using this.symm]
      · simp [hd.2]
  exact h6.trans (by omega)

/-- A function on the edges, as an antisymmetric function on the edge ends. -/
def onEnds (β : E → ℂ) (d : E × Bool) : ℂ :=
  β d.1 * complexSign d.2

omit [Fintype E] [DecidableEq E] in
theorem onEnds_flip (β : E → ℂ) (d : E × Bool) : onEnds β (flipDir d) = -onEnds β d := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [onEnds, flipDir, complexSign]

omit [DecidableEq E] in
theorem two_mul_sum_dir (β : E → ℂ) {χ : E × Bool → Bool} (h1 : ∀ d, χ (flipDir d) = !χ d) :
    2 * ∑ e, β e * complexSign (χ (e, true)) = ∑ d, onEnds β d * complexSign (χ d) := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  have := h1 (e, true)
  simp only [flipDir, Bool.not_true] at this
  rw [Fintype.sum_bool, this]
  cases χ (e, true) <;> simp [onEnds, complexSign] <;> ring

omit [Fintype V] in
/-- Four edge ends can be paired in such a way that two given ones form a pair. -/
theorem exists_pairing (h4 : IsFourRegular ends) (v : V) (x y : E × Bool) (hxy : x ≠ y)
    (hx : at' ends x = v) (hy : at' ends y = v) :
    ∃ p : Equiv.Perm (E × Bool), (∀ d, p (p d) = d) ∧
      (∀ d, at' ends d = v → p d ≠ d ∧ at' ends (p d) = v) ∧ p x = y := by
  have h1 : #((({d : E × Bool | at' ends d = v} : Finset (E × Bool)).erase x).erase y) = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, by simp [hy]⟩),
      card_erase_of_mem (by simp [hx]), h4 v]
  obtain ⟨z, w, hzw, h2⟩ := card_eq_two.mp h1
  have h3 (d : E × Bool) : d ≠ y ∧ d ≠ x ∧ at' ends d = v ↔ d = z ∨ d = w := by
    have := congrArg (d ∈ ·) h2
    simpa using this
  obtain ⟨hzy, hzx, hz⟩ := (h3 z).mpr (Or.inl rfl)
  obtain ⟨hwy, hwx, hw⟩ := (h3 w).mpr (Or.inr rfl)
  have px : (Equiv.swap x y * Equiv.swap z w) x = y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx.symm hwx.symm, Equiv.swap_apply_left]
  have py : (Equiv.swap x y * Equiv.swap z w) y = x := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzy.symm hwy.symm,
      Equiv.swap_apply_right]
  have pz : (Equiv.swap x y * Equiv.swap z w) z = w := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwx hwy]
  have pw : (Equiv.swap x y * Equiv.swap z w) w = z := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hcase (d : E × Bool) (hd : at' ends d = v) : d = x ∨ d = y ∨ d = z ∨ d = w := by
    by_cases h5 : d = x
    · exact Or.inl h5
    · by_cases h6 : d = y
      · exact Or.inr (Or.inl h6)
      · exact Or.inr (Or.inr ((h3 d).mp ⟨h6, h5, hd⟩))
  refine ⟨Equiv.swap x y * Equiv.swap z w, fun d ↦ ?_, fun d hd ↦ ?_, px⟩
  · by_cases hd : at' ends d = v
    · rcases hcase d hd with rfl | rfl | rfl | rfl
      · rw [px, py]
      · rw [py, px]
      · rw [pz, pw]
      · rw [pw, pz]
    · have h5 (a : E × Bool) (ha : at' ends a = v) : d ≠ a := fun h ↦ hd (h ▸ ha)
      have h6 : (Equiv.swap x y * Equiv.swap z w) d = d := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h5 z hz) (h5 w hw),
          Equiv.swap_apply_of_ne_of_ne (h5 x hx) (h5 y hy)]
      rw [h6, h6]
  · rcases hcase d hd with rfl | rfl | rfl | rfl
    · rw [px]; exact ⟨hxy.symm, hy⟩
    · rw [py]; exact ⟨hxy, hx⟩
    · rw [pz]; exact ⟨hzw.symm, hw⟩
    · rw [pw]; exact ⟨hzw, hz⟩

/-! ### Walks -/

variable (ends) in
/-- A walk from `u` to `v` with a given number of steps and a given sum of `β`. -/
inductive Walk (β : E → ℂ) : V → V → ℕ → ℂ → Prop
  | nil (v : V) : Walk β v v 0 0
  | cons (d : E × Bool) {v : V} {k : ℕ} {s : ℂ} (h : Walk β (at' ends (flipDir d)) v k s) :
      Walk β (at' ends d) v (k + 1) (onEnds β d + s)

variable {β : E → ℂ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Walk.append {u v w : V} {k l : ℕ} {s t : ℂ} (h : Walk ends β u v k s)
    (h' : Walk ends β v w l t) : Walk ends β u w (k + l) (s + t) := by
  induction h with
  | nil v => simpa using h'
  | cons d _ ih =>
    have := Walk.cons d (ih h')
    rwa [show ∀ a b : ℕ, a + b + 1 = a + 1 + b by intros; omega, ← add_assoc] at this

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Walk.reverse {u v : V} {k : ℕ} {s : ℂ} (h : Walk ends β u v k s) :
    Walk ends β v u k (-s) := by
  induction h with
  | nil v => simpa using Walk.nil v
  | @cons d v k s _ ih =>
    have h1 : Walk ends β (at' ends (flipDir d)) (at' ends d) 1 (-onEnds β d) := by
      have h2 := Walk.cons (ends := ends) (β := β) (flipDir d) (Walk.nil _)
      rwa [flipDir_flipDir, onEnds_flip, add_zero] at h2
    have := ih.append h1
    rwa [show -s + -onEnds β d = -(onEnds β d + s) by ring] at this

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The steps of a walk. -/
theorem Walk.exists_steps {u v : V} {k : ℕ} {s : ℂ} (h : Walk ends β u v k s) :
    k = 0 ∧ u = v ∧ s = 0 ∨ 0 < k ∧ ∃ d : ℕ → E × Bool,
      (∀ i, i + 1 < k → at' ends (flipDir (d i)) = at' ends (d (i + 1))) ∧
      ∑ i ∈ range k, onEnds β (d i) = s ∧
      at' ends (d 0) = u ∧ at' ends (flipDir (d (k - 1))) = v := by
  induction h with
  | nil v => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @cons d v k s _ ih =>
    refine Or.inr ⟨Nat.succ_pos k, ?_⟩
    rcases ih with ⟨rfl, h1, rfl⟩ | ⟨hk, c, h1, h2, h3, h4⟩
    · exact ⟨fun _ ↦ d, by omega, by simp, rfl, h1⟩
    · refine ⟨fun i ↦ if i = 0 then d else c (i - 1), fun i hi ↦ ?_, ?_, by simp, ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | h5
        · simpa using h3.symm
        · have := h1 (i - 1) (by omega)
          simpa [h5.ne', show i - 1 + 1 = i by omega] using this
      · rw [sum_range_succ', ← h2]
        simp [add_comm]
      · simpa [hk.ne'] using h4

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A shortest closed walk with a nonzero sum visits no vertex twice.** -/
theorem exists_simple (h : ∃ k, 0 < k ∧ ∃ d : ℕ → E × Bool,
      (∀ i, i + 1 < k → at' ends (flipDir (d i)) = at' ends (d (i + 1))) ∧
      at' ends (flipDir (d (k - 1))) = at' ends (d 0) ∧ ∑ i ∈ range k, onEnds β (d i) ≠ 0) :
    ∃ k, 0 < k ∧ ∃ d : ℕ → E × Bool,
      (∀ i, i + 1 < k → at' ends (flipDir (d i)) = at' ends (d (i + 1))) ∧
      at' ends (flipDir (d (k - 1))) = at' ends (d 0) ∧ ∑ i ∈ range k, onEnds β (d i) ≠ 0 ∧
      ∀ i j, i < j → j < k → at' ends (d i) ≠ at' ends (d j) := by
  classical
  obtain ⟨hk, d, h1, h2, h3⟩ := Nat.find_spec h
  have hmin (m : ℕ) (hm : m < Nat.find h) := Nat.find_min h hm
  set k := Nat.find h with hkdef
  refine ⟨k, hk, d, h1, h2, h3, fun i j hij hj hv ↦ h3 ?_⟩
  -- the part between `i` and `j`
  have e1 : ∑ m ∈ range (j - i), onEnds β (d (i + m)) = 0 := by
    by_contra h4
    refine hmin (j - i) (by omega) ⟨by omega, fun m ↦ d (i + m), fun m hm ↦ ?_, ?_, h4⟩
    · exact h1 (i + m) (by omega)
    · have := h1 (i + (j - i - 1)) (by omega)
      rw [show i + (j - i - 1) + 1 = j by omega] at this
      exact this.trans hv.symm
  -- the rest
  have e2 : ∑ m ∈ range (k - (j - i)), onEnds β (d (if m < i then m else m + (j - i))) = 0 := by
    by_contra h4
    refine hmin (k - (j - i)) (by omega)
      ⟨by omega, fun m ↦ d (if m < i then m else m + (j - i)), fun m hm ↦ ?_, ?_, h4⟩
    · by_cases h5 : m + 1 < i
      · simpa [h5, (Nat.lt_succ_self m).trans h5] using h1 m (by omega)
      · by_cases h6 : m < i
        · have h7 : m + 1 = i := by omega
          have h8 := h1 m (by omega)
          simp only [h6, h5, ite_true, ite_false]
          rw [h8, h7, hv]
          congr 2
          omega
        · have h8 := h1 (m + (j - i)) (by omega)
          simp only [h6, h5, ite_false]
          rw [h8]
          congr 2
          omega
    · by_cases h5 : 0 < i
      · simp only [h5, ite_true, show ¬ k - (j - i) - 1 < i by omega, ite_false]
        rw [← h2]
        congr 3
        omega
      · obtain rfl : i = 0 := by omega
        simp only [Nat.not_lt_zero, ite_false]
        rw [show k - (j - 0) - 1 + (j - 0) = k - 1 by omega, h2, hv]
        congr 2
        omega
  have f1 : ∑ m ∈ range k, onEnds β (d m) = ∑ m ∈ range i, onEnds β (d m) +
      ∑ m ∈ range (j - i), onEnds β (d (i + m)) + ∑ m ∈ range (k - j), onEnds β (d (j + m)) := by
    conv_lhs => rw [show k = i + (j - i) + (k - j) by omega, sum_range_add, sum_range_add]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    congr 2
    omega
  have f2 : ∑ m ∈ range (k - (j - i)), onEnds β (d (if m < i then m else m + (j - i))) =
      ∑ m ∈ range i, onEnds β (d m) + ∑ m ∈ range (k - j), onEnds β (d (j + m)) := by
    rw [show k - (j - i) = i + (k - j) by omega, sum_range_add]
    congr 1
    · exact sum_congr rfl fun m hm ↦ by rw [ite_eq_left (mem_range.mp hm)]
    · refine sum_congr rfl fun m _ ↦ ?_
      rw [ite_eq_right (by omega)]
      congr 2
      omega
  rw [f1, e1, add_zero, ← f2, e2]

omit [Fintype V] in
/-- **The sum over a closed walk** of a function that vanishes on all balanced orientations. -/
theorem sum_closed_eq_zero (h4 : IsFourRegular ends)
    (hβ : ∀ S, IsBalanced ends S → ∑ e, β e * complexSign (S e) = 0) {v : V} {k : ℕ} {s : ℂ}
    (h : Walk ends β v v k s) : s = 0 := by
  classical
  by_contra hs
  obtain ⟨k, hk, d, h1, h2, h3, hinj⟩ : _ := exists_simple (ends := ends) (β := β) (by
    rcases h.exists_steps with ⟨-, -, h5⟩ | ⟨hk, d, h1, h2, h5, h6⟩
    · exact absurd h5 hs
    · exact ⟨k, hk, d, h1, h6.trans h5.symm, by rwa [h2]⟩)
  -- the next step on the cycle
  set nx : ℕ → ℕ := fun i ↦ if i + 1 < k then i + 1 else 0 with hnx
  have hnxk (i : ℕ) : nx i < k := by simp only [hnx]; split_ifs <;> omega
  have hstep (i : ℕ) (hi : i < k) : at' ends (flipDir (d i)) = at' ends (d (nx i)) := by
    by_cases h5 : i + 1 < k
    · simpa [hnx, h5] using h1 i h5
    · simp only [hnx, h5, ite_false]
      rw [← h2]
      congr 3
      omega
  have hinj' {i j : ℕ} (hi : i < k) (hj : j < k) (hij : at' ends (d i) = at' ends (d j)) :
      i = j := by
    rcases lt_trichotomy i j with h5 | h5 | h5
    exacts [absurd hij (hinj i j h5 hj), h5, absurd hij.symm (hinj j i h5 hi)]
  have hback (i : ℕ) (hi : i < k) : flipDir (d i) ≠ d (nx i) := by
    intro h5
    have h6 : at' ends (d i) = at' ends (d (nx (nx i))) := by
      rw [← hstep _ (hnxk i), ← h5, flipDir_flipDir]
    have h7 := hinj' hi (hnxk _) h6
    have h8 : k = 1 ∨ k = 2 := by
      simp only [hnx] at h7
      split_ifs at h7 <;> omega
    rcases h8 with rfl | rfl
    · obtain rfl : i = 0 := by omega
      exact flipDir_ne _ (by simpa [hnx, -flipDir_ne] using h5)
    · apply h3
      rw [sum_range_succ, sum_range_one]
      have h9 : flipDir (d 0) = d 1 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simpa [hnx] using h5
        · have : flipDir (d 1) = d 0 := by simpa [hnx] using h5
          rw [← this, flipDir_flipDir]
      rw [← h9, onEnds_flip, add_neg_cancel]
  -- the pairing at every vertex
  have hpair (u : V) : ∃ p : Equiv.Perm (E × Bool), (∀ x, p (p x) = x) ∧
      (∀ x, at' ends x = u → p x ≠ x ∧ at' ends (p x) = u) ∧
      ∀ i, i < k → at' ends (flipDir (d i)) = u → p (flipDir (d i)) = d (nx i) := by
    by_cases h5 : ∃ i, i < k ∧ at' ends (flipDir (d i)) = u
    · obtain ⟨i, hi, hu⟩ := h5
      obtain ⟨p, p1, p2, p3⟩ := exists_pairing h4 u (flipDir (d i)) (d (nx i)) (hback i hi) hu
        ((hstep i hi).symm.trans hu)
      refine ⟨p, p1, p2, fun j hj hju ↦ ?_⟩
      have h6 : nx i = nx j := hinj' (hnxk i) (hnxk j) (by
        rw [← hstep i hi, ← hstep j hj, hu, hju])
      have h7 : i = j := by
        simp only [hnx] at h6
        split_ifs at h6 <;> omega
      rw [← h7, p3]
    · have h6 : 1 < #{x : E × Bool | at' ends x = u} := by rw [h4 u]; norm_num
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h6
      obtain ⟨p, p1, p2, -⟩ := exists_pairing h4 u x y hxy (by simpa using hx) (by simpa using hy)
      exact ⟨p, p1, p2, fun i hi hu ↦ absurd ⟨i, hi, hu⟩ h5⟩
  choose p p1 p2 p3 using hpair
  set τ : E × Bool → E × Bool := fun x ↦ p (at' ends x) x with hτ
  have hat (x : E × Bool) : at' ends (τ x) = at' ends x := (p2 _ x rfl).2
  have hττ (x : E × Bool) : τ (τ x) = x := by
    change p (at' ends (τ x)) (τ x) = x
    rw [hat]
    exact p1 _ x
  have hτd (i : ℕ) (hi : i < k) : τ (flipDir (d i)) = d (nx i) := p3 _ i hi rfl
  obtain ⟨χ, c1, c2⟩ := exists_colouring_of_involutive (ι := flipDir) (τ :=
      τ) flipDir_flipDir hττ flipDir_ne
    fun x ↦ (p2 _ x rfl).1
  -- the edge ends on the cycle
  set A : Finset (E × Bool) := (range k).image d with hA
  set B : Finset (E × Bool) := (range k).image fun i ↦ flipDir (d i) with hB
  have hχ (i : ℕ) (hi : i < k) : χ (d i) = χ (d 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h5 := hτd i (by omega)
      rw [show nx i = i + 1 by simp [hnx, hi]] at h5
      rw [← h5, c2, c1, Bool.not_not, ih (by omega)]
  have hpred (i : ℕ) (hi : i < k) : ∃ j, j < k ∧ nx j = i := by
    rcases Nat.eq_zero_or_pos i with rfl | h5
    · exact ⟨k - 1, by omega, by simp [hnx, show ¬ k - 1 + 1 < k by omega]⟩
    · exact ⟨i - 1, by omega, by simp [hnx, show i - 1 + 1 = i by omega, hi]⟩
  have hABflip (x : E × Bool) : flipDir x ∈ A ∪ B ↔ x ∈ A ∪ B := by
    have h5 (x : E × Bool) (hx : x ∈ A ∪ B) : flipDir x ∈ A ∪ B := by
      rcases mem_union.mp hx with hx | hx <;> obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      · exact mem_union_right _ (mem_image_of_mem (fun i ↦ flipDir (d i)) hi)
      · simp only [flipDir_flipDir]
        exact mem_union_left _ (mem_image_of_mem _ hi)
    exact ⟨fun hx ↦ by simpa [flipDir_flipDir] using h5 _ hx, h5 x⟩
  have hABτ (x : E × Bool) : τ x ∈ A ∪ B ↔ x ∈ A ∪ B := by
    have h5 (x : E × Bool) (hx : x ∈ A ∪ B) : τ x ∈ A ∪ B := by
      rcases mem_union.mp hx with hx | hx <;> obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      · obtain ⟨j, hj, rfl⟩ := hpred i (mem_range.mp hi)
        rw [← hτd j hj, hττ]
        exact mem_union_right _ (mem_image_of_mem (fun i ↦ flipDir (d i)) (mem_range.mpr hj))
      · simp only [hτd i (mem_range.mp hi)]
        exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (hnxk i)))
    exact ⟨fun hx ↦ by simpa [hττ] using h5 _ hx, h5 x⟩
  -- the reversal of the cycle
  set χ' : E × Bool → Bool := fun x ↦ if x ∈ A ∪ B then !χ x else χ x with hχ'
  have c1' (x : E × Bool) : χ' (flipDir x) = !χ' x := by
    simp only [hχ', hABflip, c1]
    split_ifs <;> rfl
  have c2' (x : E × Bool) : χ' (τ x) = !χ' x := by
    simp only [hχ', hABτ, c2]
    split_ifs <;> rfl
  have s1 := hβ _ (isBalanced_of_colouring h4 hττ hat c1 c2)
  have s2 := hβ _ (isBalanced_of_colouring h4 hττ hat c1' c2')
  have s3 := two_mul_sum_dir β c1
  have s4 := two_mul_sum_dir β c1'
  rw [s1, mul_zero] at s3
  rw [s2, mul_zero] at s4
  have s5 : ∑ x ∈ A ∪ B, onEnds β x * complexSign (χ x) = 0 := by
    have h5 : ∑ x, (onEnds β x * complexSign (χ x) - onEnds β x * complexSign (χ' x)) =
        2 * ∑ x ∈ A ∪ B, onEnds β x * complexSign (χ x) := by
      rw [mul_sum, ← sum_subset (subset_univ (A ∪ B)) fun x _ hx ↦ by
        simp only [hχ', hx, ite_false, sub_self]]
      refine sum_congr rfl fun x hx ↦ ?_
      simp only [hχ', hx, ite_true]
      cases χ x <;> simp [complexSign] <;> ring
    rw [sum_sub_distrib, ← s3, ← s4, sub_zero] at h5
    simpa using h5.symm
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, h5⟩ := mem_image.mp hx'
    have h6 := congrArg χ h5
    rw [c1, hχ i (mem_range.mp hi), hχ j (mem_range.mp hj)] at h6
    simp at h6
  rw [sum_union hdisj, hA, hB,
    sum_image fun i hi j hj hij ↦ hinj' (mem_range.mp hi) (mem_range.mp hj) (by rw [hij]),
    sum_image fun i hi j hj hij ↦ hinj' (mem_range.mp hi) (mem_range.mp hj) (by
      have := congrArg flipDir hij
      simp only [flipDir_flipDir] at this
      rw [this]), ← sum_add_distrib] at s5
  have s6 : ∑ i ∈ range k, (onEnds β (d i) * complexSign (χ (d i)) +
      onEnds β (flipDir (d i)) * complexSign (χ (flipDir (d i)))) =
      2 * complexSign (χ (d 0)) * ∑ i ∈ range k, onEnds β (d i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [onEnds_flip, c1, hχ i (mem_range.mp hi)]
    cases χ (d 0) <;> simp [complexSign] <;> ring
  rw [s6] at s5
  refine h3 ((mul_eq_zero.mp s5).resolve_left ?_)
  cases χ (d 0) <;> simp [complexSign]

/-! ### The count -/

variable (ends) in
/-- **A connected graph**: any two vertices are joined by a walk. -/
def IsConnected : Prop :=
  ∀ u v, Relation.ReflTransGen (fun u v ↦ ∃ d, at' ends d = u ∧ at' ends (flipDir d) = v) u v

omit [Fintype V] in
/-- A function on the edges that vanishes on all balanced orientations is a difference. -/
theorem exists_potential [Nonempty V] (h4 : IsFourRegular ends) (hc : IsConnected ends)
    (hβ : ∀ S, IsBalanced ends S → ∑ e, β e * complexSign (S e) = 0) :
    ∃ φ : V → ℂ, ∀ e, β e = φ (ends e true) - φ (ends e false) := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have h1 (v : V) : ∃ s k, Walk ends β v r k s := by
    induction hc v r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, 0, Walk.nil r⟩
    | head h _ ih =>
      obtain ⟨d, rfl, rfl⟩ := h
      obtain ⟨s, k, hw⟩ := ih
      exact ⟨_, _, Walk.cons d hw⟩
  choose φ k hφ using h1
  refine ⟨φ, fun e ↦ ?_⟩
  have h2 := sum_closed_eq_zero h4 hβ
    ((Walk.cons (e, true) (hφ (ends e false))).append (hφ (ends e true)).reverse)
  simp only [onEnds, complexSign, ite_true, mul_one] at h2
  linear_combination h2

omit [Fintype V] in
/-- There is a balanced orientation, and its reversal is balanced. -/
theorem exists_isBalanced (h4 : IsFourRegular ends) :
    ∃ S, IsBalanced ends S ∧ IsBalanced ends fun e ↦ !S e := by
  classical
  have hpair (u : V) : ∃ p : Equiv.Perm (E × Bool), (∀ x, p (p x) = x) ∧
      ∀ x, at' ends x = u → p x ≠ x ∧ at' ends (p x) = u := by
    have h6 : 1 < #{x : E × Bool | at' ends x = u} := by rw [h4 u]; norm_num
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h6
    obtain ⟨p, p1, p2, -⟩ := exists_pairing h4 u x y hxy (by simpa using hx) (by simpa using hy)
    exact ⟨p, p1, p2⟩
  choose p p1 p2 using hpair
  set τ : E × Bool → E × Bool := fun x ↦ p (at' ends x) x with hτ
  have hat (x : E × Bool) : at' ends (τ x) = at' ends x := (p2 _ x rfl).2
  have hττ (x : E × Bool) : τ (τ x) = x := by
    change p (at' ends (τ x)) (τ x) = x
    rw [hat]
    exact p1 _ x
  obtain ⟨χ, c1, c2⟩ := exists_colouring_of_involutive (ι := flipDir) (τ :=
      τ) flipDir_flipDir hττ flipDir_ne
    fun x ↦ (p2 _ x rfl).1
  exact ⟨_, isBalanced_of_colouring h4 hττ hat c1 c2,
    isBalanced_of_colouring h4 hττ hat (χ := fun x ↦ !χ x) (fun x ↦ by rw [c1])
      fun x ↦ by rw [c2]⟩

end

open Classical in
/-- **The states of the Eulerian orientations of a connected 4-regular multigraph** span a space
whose dimension is smaller than the number of these orientations by at least `|V| + 2`. -/
theorem finrank_span_ket_add_le [LinearOrder E] [Nonempty V] {ends : E → Bool → V}
    (h4 : IsFourRegular ends) (hc : IsConnected ends) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced ends S} ↦ ket ends S.val)) + (Fintype.card V + 2) ≤
      Fintype.card {S // IsBalanced ends S} := by
  obtain ⟨ε, hε, hrel⟩ := exists_sign_relation ends
  have hε0 (S : E → Bool) : ε S ≠ 0 := by rcases hε S with h | h <;> simp [h]
  set K : ({S // IsBalanced ends S} → ℂ) →ₗ[ℂ] ((E → Bool) → ℂ) :=
    Fintype.linearCombination ℂ fun S : {S // IsBalanced ends S} ↦ ket ends S.val with hK
  set L : (ℂ × (E → ℂ)) →ₗ[ℂ] ({S // IsBalanced ends S} → ℂ) :=
    { toFun := fun x S ↦ ε S.val * (x.1 + ∑ e, x.2 e * complexSign (S.val e))
      map_add' := fun x y ↦ by
        funext S
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
        ring
      map_smul' := fun a x ↦ by
        funext S
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← mul_sum]
        ring } with hL
  set δ : (V → ℂ) →ₗ[ℂ] (ℂ × (E → ℂ)) :=
    { toFun := fun φ ↦ (0, fun e ↦ φ (ends e true) - φ (ends e false))
      map_add' := fun φ ψ ↦ by
        ext e
        · simp
        · simp only [Pi.add_apply, Prod.snd_add]
          ring
      map_smul' := fun a φ ↦ by
        ext e
        · simp
        · simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring } with hδ
  -- the relations are in the kernel
  have h1 : LinearMap.range L ≤ LinearMap.ker K := by
    rintro _ ⟨x, rfl⟩
    have h2 := hrel x.1 x.2
    rw [sum_subtype (p := IsBalanced ends) _ (by simp)] at h2
    simpa [hK, hL, Fintype.linearCombination_apply] using h2
  -- the affine functions that vanish
  have h2 : LinearMap.ker L ≤ LinearMap.range δ := by
    rintro ⟨α, β⟩ hx
    have h3 (S : E → Bool) (hS : IsBalanced ends S) : α + ∑ e, β e * complexSign (S e) = 0 :=
      (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hx) ⟨S, hS⟩)).resolve_left (hε0 S)
    obtain ⟨S, hS, hS'⟩ := exists_isBalanced h4
    have h5 := h3 _ hS'
    have h6 : ∑ e, β e * complexSign (!S e) = -∑ e, β e * complexSign (S e) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e _ ↦ by cases S e <;> simp [complexSign]
    rw [h6] at h5
    have h7 : α = 0 := by linear_combination (h3 S hS + h5) / 2
    subst h7
    obtain ⟨φ, hφ⟩ := exists_potential (β := β) h4 hc fun S hS ↦ by simpa using h3 S hS
    exact ⟨φ, Prod.ext rfl (funext fun e ↦ (hφ e).symm)⟩
  have h3 : 0 < Module.finrank ℂ (LinearMap.ker δ) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨fun _ ↦ 1, ?_⟩, fun h ↦ ?_⟩
    · rw [LinearMap.mem_ker]
      simp only [hδ, LinearMap.coe_mk, AddHom.coe_mk, sub_self]
      rfl
    · obtain ⟨v⟩ := ‹Nonempty V›
      simpa using congrFun (congrArg Subtype.val h) v
  have r1 := LinearMap.finrank_range_add_finrank_ker δ
  have r2 := LinearMap.finrank_range_add_finrank_ker L
  have r3 := LinearMap.finrank_range_add_finrank_ker K
  have r4 := Submodule.finrank_mono h1
  have r5 := Submodule.finrank_mono h2
  rw [Module.finrank_fintype_fun_eq_card] at r1 r3
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at r2
  have r6 : LinearMap.range K = Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced ends S} ↦ ket ends S.val) := Fintype.range_linearCombination ℂ _
  rw [r6] at r3
  have r7 : 2 * Fintype.card E = 4 * Fintype.card V := by
    have h5 := card_eq_sum_card_fiberwise (s := (univ : Finset (E × Bool))) (t := univ)
      (f := at' ends) fun _ _ ↦ mem_univ _
    rw [sum_congr rfl fun v _ ↦ h4 v, sum_const, card_univ, card_univ, Fintype.card_prod,
      Fintype.card_bool, smul_eq_mul] at h5
    omega
  omega

/-! ### The checkerboard lattice on a torus -/

/-- The unit vector in one of the two directions. -/
def unit (a b : ℕ) (i : Bool) : ZMod a × ZMod b :=
  if i then (1, 0) else (0, 1)

/-- **The square lattice on an `a × b` torus.** Its vertices are the crossed plaquettes and its
edges the sites of the checkerboard lattice; the edge `(x, i)` joins `x` to the next vertex in the
direction `i`. -/
def torusEnds (a b : ℕ) (e : (ZMod a × ZMod b) × Bool) (t : Bool) : ZMod a × ZMod b :=
  if t then e.1 + unit a b e.2 else e.1

theorem isFourRegular_torus (a b : ℕ) [NeZero a] [NeZero b] : IsFourRegular (torusEnds a b) := by
  intro v
  have h : #(univ : Finset (Bool × Bool)) = 4 := by decide
  rw [← h]
  symm
  refine card_nbij' (fun p ↦ ((if p.2 then v - unit a b p.1 else v, p.1), p.2))
    (fun d ↦ (d.1.2, d.2)) ?_ ?_ (fun _ _ ↦ rfl) ?_
  · rintro ⟨i, t⟩ -
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    cases t <;> simp [at', torusEnds]
  · intro d _
    exact mem_coe.mpr (mem_univ _)
  · rintro ⟨⟨x, i⟩, t⟩ hd
    have hd : at' (torusEnds a b) ((x, i), t) = v := (mem_filter.mp (mem_coe.mp hd)).2
    subst hd
    cases t <;> simp [at', torusEnds]

theorem isConnected_torus (a b : ℕ) [NeZero a] [NeZero b] : IsConnected (torusEnds a b) := by
  have h1 (x : ZMod a × ZMod b) (i : Bool) (m : ℕ) :
      Relation.ReflTransGen (fun u v ↦ ∃ d, at' (torusEnds a b) d = u ∧
        at' (torusEnds a b) (flipDir d) = v) x (x + m • unit a b i) := by
    induction m with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ m ih =>
      refine ih.tail ⟨((x + m • unit a b i, i), false), ?_, ?_⟩
      · simp [at', torusEnds]
      · rw [succ_nsmul, ← add_assoc]
        rfl
  intro u v
  have h2 := (h1 u true (v.1 - u.1).val).trans (h1 _ false (v.2 - u.2).val)
  convert h2 using 1
  ext <;> simp [unit]

open Classical in
/-- **The coverings of the checkerboard lattice on an `a × b` torus** with one singlet on every
crossed plaquette are linearly dependent: they span a space whose dimension is smaller than the
number of the six-vertex configurations by at least `a b + 2`. -/
theorem finrank_span_ket_torus_add_le (a b : ℕ) [NeZero a] [NeZero b]
    [LinearOrder ((ZMod a × ZMod b) × Bool)] :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced (torusEnds a b) S} ↦ ket (torusEnds a b) S.val)) + (a * b + 2) ≤
      Fintype.card {S // IsBalanced (torusEnds a b) S} := by
  have h := finrank_span_ket_add_le (ends := torusEnds a b) (by
    convert isFourRegular_torus a b) (isConnected_torus a b)
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at h
  convert h

end ManyBody.EulerianState
