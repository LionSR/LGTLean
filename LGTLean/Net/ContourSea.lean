/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ContourFields
import LGTLean.Net.TorusReflection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Set.Card.Arithmetic
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# One of two phases fills a torus

Let `A` and `B` be two random sets of cells of the torus `(ℤ/L)³` that are never neighbours, and let
the cells outside of both be improbable: given cells `T` are all outside with at most the
probability `v ^ (6 #T)` (`LGT.ContourField.IsTwoPhase`). The two sets have the same role
(`LGT.ContourField.IsTwoPhase.symm`).

A face of the boundary of `A` has a cell on one side that is outside of both sets, so given `n`
faces belong to the boundary with at most the probability `(2 v) ^ n`
(`LGT.ContourField.IsTwoPhase.boundary_le`), and the contours, which are connected sets of faces,
can be counted. By `LGT.ContourField.exists_decomposition`, if all contours are small, the
indicator of `A` is a constant plus the sum of the potentials of the contours. The set `A` is *a
sea* (`LGT.ContourField.IsSea`) if the constant is one.

* `LGT.ContourField.IsTwoPhase.not_sea_le`: **`A` is a sea, unless `B` has the part `3/4` of the
  cells**, up to a probability that vanishes for a large torus: with `w = 13122 v ≤ 1/192000` and
  `2 K ≤ L`, it is at most `4 ^ (-L³) + 6 L³ w ^ (K + 1) + exp (- L³ / (4000 K³))`.
* `LGT.ContourField.IsTwoPhase.not_joined_le`: **a given cell belongs to a connected component of
  `A` that reaches any given distance**, up to the same error and `750 · 8 w`.
* `LGT.ContourField.IsTwoPhase.chain_le`: **chains of cells outside of `A` are short.** A chain that
  begins at `b` reaches the distance `4 m` with at most this probability plus `750 (8 w) ^ m`. For
  `4 m > L / 2` there is no such cell, and the statement is empty.
* `LGT.ContourField.tendsto_error`: the errors vanish for a large torus with `K = √L`.

*Proof.* If the constant is zero and `A` has the part `1/8` of the cells, the contours enclose this
part. The number of the cells enclosed by contours with at most `K` faces has exponential moments,
since distinct contours are disjoint sets of faces, and its mean is small compared with `L³`
(`LGT.ContourField.IsTwoPhase.not_filled_le`). In a sea of `A`, one contour encloses the whole
chain, so it has at least `m` faces. A small component of `A` is enclosed by a contour as well
(`LGT.ContourField.exists_enclosing`).

This is the argument of Peierls. No outermost contour is chosen, and the topology of the torus only
enters through `LGT.ContourField.exists_decomposition`.
-/

open Finset

noncomputable section

namespace LGT.ContourField

variable {L : ℕ} [NeZero L]

/-! ### The number of the contours -/

open scoped Classical in
/-- A face has at most `81` neighbours. -/
theorem degree_faceGraph_le (a : Face L) : (faceGraph L).degree a ≤ 81 := by
  -- the neighbours are given by three small numbers and a direction
  set φ : (Fin 3 → Fin 3) × Fin 3 → Face L := fun z ↦
    (fun c ↦ a.1 c + ((z.1 c : ℕ) : ZMod L) - 1, z.2) with hφ
  have h1 : (faceGraph L).neighborFinset a ⊆ univ.image φ := fun b hb ↦ by
    have hadj : (faceGraph L).Adj a b := by simpa using hb
    obtain ⟨-, x, i, j, ha, hb⟩ := hadj
    have h2 : ∀ a ∈ square x i j, ∀ c, a.1 c = x c ∨ a.1 c = x c + 1 := fun a ha c ↦ by
      have h2 : ∀ k, (x + torusUnit k : TorusSite 3 L) c = x c ∨
          (x + torusUnit k : TorusSite 3 L) c = x c + 1 := fun k ↦ by
        by_cases hk : c = k
        · subst hk; exact .inr (add_torusUnit_self x c)
        · exact .inl (add_torusUnit_ne x hk)
      simp only [square, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      exacts [.inl rfl, h2 i, h2 j, .inl rfl]
    have h3 : ∀ c, ∃ z : Fin 3, b.1 c = a.1 c + ((z : ℕ) : ZMod L) - 1 := fun c ↦ by
      rcases h2 a ha c with h | h <;> rcases h2 b hb c with h' | h' <;> rw [h, h']
      · exact ⟨1, by simp⟩
      · refine ⟨2, ?_⟩
        change x c + 1 = x c + ((2 : ℕ) : ZMod L) - 1
        push_cast
        ring
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    choose z hz using h3
    exact mem_image.2 ⟨(z, b.2), mem_univ _, Prod.ext (funext fun c ↦ (hz c).symm) rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  simp

/-- A nonempty connected set of faces. -/
def IsConnectedSet (γ : Finset (Face L)) : Prop :=
  ((faceGraph L).induce (γ : Set (Face L))).Connected

theorem IsConnectedSet.card_pos {γ : Finset (Face L)} (h : IsConnectedSet γ) : 0 < #γ := by
  obtain ⟨⟨a, ha⟩⟩ := h.nonempty
  exact Finset.card_pos.2 ⟨a, ha⟩

open scoped Classical in
/-- **Connected sets of `k` faces that meet `Z`**, with the weight `y ^ k`. -/
theorem sum_connected_le {y : ℝ} (hy : 0 ≤ y) (Z : Finset (Face L)) (k : ℕ) :
    (#(univ.filter fun γ : Finset (Face L) ↦ IsConnectedSet γ ∧ #γ = k ∧ ∃ a ∈ Z, a ∈ γ) : ℝ) *
      y ^ k ≤ #Z * (6561 * y) ^ k := by
  have h1 : #(univ.filter fun γ : Finset (Face L) ↦ IsConnectedSet γ ∧ #γ = k ∧ ∃ a ∈ Z, a ∈ γ) ≤
      #Z * 81 ^ (2 * (k - 1)) := by
    refine (card_le_card (t := Z.biUnion fun a ↦ univ.filter fun γ : Finset (Face L) ↦
      a ∈ γ ∧ #γ = k ∧ ((faceGraph L).induce (γ : Set (Face L))).Connected) fun γ hγ ↦ ?_).trans
        (card_biUnion_le_card_mul _ _ _ fun a _ ↦ ?_)
    · obtain ⟨-, h1, h2, a, ha, haγ⟩ := mem_filter.1 hγ
      exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨mem_univ _, haγ, h2, h1⟩⟩
    · refine le_trans (le_of_eq ?_)
        ((faceGraph L).card_connected_induce_mem_le degree_faceGraph_le a k)
      congr
  have h2 : (81 : ℝ) ^ (2 * (k - 1)) ≤ 6561 ^ k := by
    rw [pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  calc _ ≤ (#Z * 81 ^ (2 * (k - 1)) : ℝ) * y ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (pow_nonneg hy k)
    _ ≤ (#Z * 6561 ^ k : ℝ) * y ^ k := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- A geometric sum. -/
theorem sum_pow_le {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1 / 2) (m N : ℕ) :
    ∑ k ∈ Icc m N, w ^ k ≤ 2 * w ^ m := by
  have h1 : ∀ n, ∑ k ∈ range n, w ^ (m + k) ≤ 2 * w ^ m - 2 * w ^ (m + n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, pow_succ]
      nlinarith [pow_nonneg hw (m + n)]
  rcases Nat.lt_or_ge N m with h | h
  · rw [Icc_eq_empty (by omega), sum_empty]
    positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have h2 : ∑ k ∈ Icc m (m + n), w ^ k = ∑ k ∈ range (n + 1), w ^ (m + k) := by
      rw [sum_bij' (fun k _ ↦ k - m) fun k _ ↦ m + k]
      · intro k hk; rw [mem_Icc] at hk; exact mem_range.2 (by omega)
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.2 (by omega)
      · intro k hk; rw [mem_Icc] at hk; omega
      · intro k _; omega
      · intro k hk; rw [mem_Icc] at hk; rw [Nat.add_sub_cancel' hk.1]
    rw [h2]
    linarith [h1 (n + 1), pow_nonneg hw (m + (n + 1))]

/-! ### The two phases -/

variable {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ}

/-- **Two random sets of cells** `A` and `B` that are never neighbours, such that the cells outside
of both are improbable: given cells are all outside with at most the probability `v ^ 6` for
each. -/
structure IsTwoPhase (ρ : Ω → ℝ) (A B : Ω → Set (TorusSite 3 L)) (v : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ ρ ω
  disjoint : ∀ ω x, x ∈ A ω → x ∉ B ω
  next : ∀ ω x i, (x ∈ A ω → x + torusUnit i ∉ B ω) ∧ (x ∈ B ω → x + torusUnit i ∉ A ω)
  outside : ∀ T : Finset (TorusSite 3 L),
    eventWeight ρ {ω | ∀ x ∈ T, x ∉ A ω ∧ x ∉ B ω} ≤ v ^ (6 * #T)

variable {A B : Ω → Set (TorusSite 3 L)} {v : ℝ}

omit [NeZero L] in
/-- The two phases can be exchanged. -/
theorem IsTwoPhase.symm (H : IsTwoPhase ρ A B v) : IsTwoPhase ρ B A v where
  nonneg := H.nonneg
  disjoint ω x h h' := H.disjoint ω x h' h
  next ω x i := (H.next ω x i).symm
  outside T := by simpa only [and_comm] using H.outside T

theorem eventWeight_biUnion_le (hρ : ∀ ω, 0 ≤ ρ ω) {ι : Type*} (s : Finset ι) (E : ι → Set Ω) :
    eventWeight ρ {ω | ∃ i ∈ s, ω ∈ E i} ≤ ∑ i ∈ s, eventWeight ρ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eventWeight]
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans (eventWeight_mono hρ (T := E i ∪ {ω | ∃ i ∈ s, ω ∈ E i}) fun ω hω ↦ ?_)
      ((eventWeight_union_le hρ _ _).trans (add_le_add_right ih _))
    obtain ⟨j, hj, h⟩ := hω
    rcases mem_insert.1 hj with rfl | hj
    exacts [.inl h, .inr ⟨j, hj, h⟩]

section Bounds

variable (H : IsTwoPhase ρ A B v) (hv : 0 ≤ v) (hv1 : v ≤ 1)
include H hv hv1

omit [NeZero L] hv hv1 in
theorem IsTwoPhase.total_le : eventWeight ρ Set.univ ≤ 1 := by
  simpa using H.outside ∅

/-- **Given faces of the boundary.** -/
theorem IsTwoPhase.boundary_le (U : Finset (Face L)) :
    eventWeight ρ {ω | U ⊆ boundary (A ω)} ≤ (2 * v) ^ #U := by
  classical
  set side : Finset (Face L) → Face L → TorusSite 3 L := fun C e ↦
    if e ∈ C then e.1 else e.1 + torusUnit e.2 with hside
  -- the side of a face that is not in `A` is outside of both
  have h1 : {ω | U ⊆ boundary (A ω)} ⊆ {ω | ∃ C ∈ U.powerset,
      ω ∈ {ω | ∀ x ∈ U.image (side C), x ∉ A ω ∧ x ∉ B ω}} := fun ω hω ↦ by
    refine ⟨U.filter fun e ↦ e.1 ∉ A ω, mem_powerset.2 (filter_subset _ _), fun x hx ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    have h2 := mem_boundary.1 (hω he)
    have h3 := H.next ω e.1 e.2
    simp only [hside, mem_filter, he, true_and]
    split_ifs with h4
    · exact ⟨fun h5 ↦ h2 (iff_of_true h4 h5), h3.1 h4⟩
    · exact ⟨h4, fun h5 ↦ h2 (iff_of_false h4 (h3.2 h5))⟩
  refine (eventWeight_mono H.nonneg h1).trans ((eventWeight_biUnion_le H.nonneg _ _).trans ?_)
  have h2 : ∀ C ∈ U.powerset, eventWeight ρ {ω | ∀ x ∈ U.image (side C), x ∉ A ω ∧ x ∉ B ω} ≤
      v ^ #U := fun C _ ↦ by
    refine (H.outside _).trans (pow_le_pow_of_le_one hv hv1 ?_)
    refine card_le_mul_card_image U 6 fun x _ ↦ ?_
    refine (card_le_card_of_injOn (t := (univ : Finset (Bool × Fin 3)))
      (fun e ↦ (decide (e ∈ C), e.2)) (fun _ _ ↦ mem_coe.2 (mem_univ _))
        fun e he e' he' h ↦ ?_).trans (le_of_eq (by simp))
    have h3 := (mem_filter.1 (mem_coe.1 he)).2
    have h4 := (mem_filter.1 (mem_coe.1 he')).2
    obtain ⟨h5, h6⟩ := Prod.mk.inj h
    simp only [hside] at h3 h4
    by_cases hC : e ∈ C
    · have hC' : e' ∈ C := by simpa [hC] using h5
      rw [ite_eq_left hC] at h3
      rw [ite_eq_left hC'] at h4
      exact Prod.ext (h3.trans h4.symm) h6
    · have hC' : e' ∉ C := by simpa [hC] using h5
      rw [ite_eq_right hC] at h3
      rw [ite_eq_right hC', ← h6] at h4
      exact Prod.ext (add_right_cancel (h3.trans h4.symm)) h6
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow]
  push_cast
  ring

/-- **A connected part of the boundary through given faces.** -/
theorem IsTwoPhase.connected_le (Z : Finset (Face L)) (k : ℕ) :
    eventWeight ρ {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ #γ = k ∧ ∃ a ∈ Z, a ∈ γ} ≤
      #Z * (13122 * v) ^ k := by
  classical
  set F := univ.filter fun γ : Finset (Face L) ↦ IsConnectedSet γ ∧ #γ = k ∧ ∃ a ∈ Z, a ∈ γ with hF
  have hsub : {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ #γ = k ∧ ∃ a ∈ Z, a ∈ γ} ⊆
      {ω | ∃ γ ∈ F, ω ∈ {ω | γ ⊆ boundary (A ω)}} := by
    rintro ω ⟨γ, h0, h1, h2⟩
    exact ⟨γ, mem_filter.2 ⟨mem_univ _, h0, h2⟩, h1⟩
  refine (eventWeight_mono H.nonneg hsub).trans ((eventWeight_biUnion_le H.nonneg _ _).trans ?_)
  have h1 : ∀ γ ∈ F, eventWeight ρ {ω | γ ⊆ boundary (A ω)} ≤ (2 * v) ^ k := fun γ hγ ↦ by
    have h2 := H.boundary_le hv hv1 γ
    rwa [(mem_filter.1 hγ).2.2.1] at h2
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (sum_connected_le (by positivity) Z k).trans (le_of_eq ?_)
  ring_nf

/-- **Contours through given faces.** -/
theorem IsTwoPhase.contour_le (Z : Finset (Face L)) (k : ℕ) :
    eventWeight ρ {ω | ∃ γ ∈ contours (A ω), #γ = k ∧ ∃ a ∈ Z, a ∈ γ} ≤
      #Z * (13122 * v) ^ k := by
  classical
  refine (eventWeight_mono H.nonneg fun ω ↦ ?_).trans (H.connected_le hv hv1 Z k)
  rintro ⟨γ, hγ, h⟩
  exact ⟨γ, connected_of_mem_contours hγ, subset_boundary hγ, h⟩

/-- **A large contour.** -/
theorem IsTwoPhase.large_contour_le (hw : 13122 * v ≤ 1 / 2) (m : ℕ) :
    eventWeight ρ {ω | ∃ γ ∈ contours (A ω), m ≤ #γ} ≤ 6 * L ^ 3 * (13122 * v) ^ m := by
  classical
  have hcard : (#(univ : Finset (Face L)) : ℝ) = 3 * L ^ 3 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have hsub : {ω | ∃ γ ∈ contours (A ω), m ≤ #γ} ⊆ {ω | ∃ k ∈ Icc m (Fintype.card (Face L)),
      ω ∈ {ω | ∃ γ ∈ contours (A ω), #γ = k ∧ ∃ a ∈ (univ : Finset (Face L)), a ∈ γ}} := by
    rintro ω ⟨γ, hγ, h1⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (IsConnectedSet.card_pos (connected_of_mem_contours hγ))
    exact ⟨#γ, mem_Icc.2 ⟨h1, card_le_univ γ⟩, γ, hγ, rfl, a, mem_univ a, ha⟩
  refine (eventWeight_mono H.nonneg hsub).trans ((eventWeight_biUnion_le H.nonneg _ _).trans ?_)
  refine (sum_le_sum fun k _ ↦ H.contour_le hv hv1 univ k).trans ?_
  rw [← mul_sum, hcard]
  calc _ ≤ 3 * (L : ℝ) ^ 3 * (2 * (13122 * v) ^ m) :=
        mul_le_mul_of_nonneg_left (sum_pow_le (by positivity) hw _ _) (by positivity)
    _ = _ := by ring

omit hv1 in
/-- **Many cells outside of both phases.** -/
theorem IsTwoPhase.outside_le (hv2 : v ≤ 1 / 16) :
    eventWeight ρ {ω | L ^ 3 ≤ 8 * Set.ncard {x | x ∉ A ω ∧ x ∉ B ω}} ≤ (1 / 4) ^ L ^ 3 := by
  classical
  set F := univ.filter fun T : Finset (TorusSite 3 L) ↦ L ^ 3 ≤ 8 * #T with hF
  have hsub : {ω | L ^ 3 ≤ 8 * Set.ncard {x | x ∉ A ω ∧ x ∉ B ω}} ⊆
      {ω | ∃ T ∈ F, ω ∈ {ω | ∀ x ∈ T, x ∉ A ω ∧ x ∉ B ω}} := fun ω hω ↦ by
    refine ⟨univ.filter fun x ↦ x ∉ A ω ∧ x ∉ B ω, mem_filter.2 ⟨mem_univ _, ?_⟩,
      fun x hx ↦ (mem_filter.1 hx).2⟩
    have h1 : Set.ncard {x | x ∉ A ω ∧ x ∉ B ω} = #(univ.filter fun x ↦ x ∉ A ω ∧ x ∉ B ω) := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    rw [← h1]
    exact hω
  refine (eventWeight_mono H.nonneg hsub).trans ((eventWeight_biUnion_le H.nonneg _ _).trans ?_)
  have h1 : ∀ T ∈ F, eventWeight ρ {ω | ∀ x ∈ T, x ∉ A ω ∧ x ∉ B ω} ≤ (1 / 8) ^ L ^ 3 :=
    fun T hT ↦ by
      have h2 := (mem_filter.1 hT).2
      calc _ ≤ v ^ (6 * #T) := H.outside T
        _ ≤ (1 / 16) ^ (6 * #T) := pow_le_pow_left₀ hv hv2 _
        _ = (1 / 2) ^ (24 * #T) := by
            rw [show (1 / 16 : ℝ) = (1 / 2) ^ 4 by norm_num, ← pow_mul]
            ring_nf
        _ ≤ (1 / 2) ^ (3 * L ^ 3) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by rw [pow_mul]; norm_num
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h2 : (#F : ℝ) ≤ 2 ^ L ^ 3 := by
    have h3 := card_le_univ F
    rw [Fintype.card_finset, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h3
    exact_mod_cast h3
  calc _ ≤ (2 : ℝ) ^ L ^ 3 * (1 / 8) ^ L ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-! ### The large deviations of the contours -/

omit H hv1 in
/-- The sum of the weights of all contours with at most `K` faces. -/
theorem sum_small_le {κ : ℕ → ℝ} {l : ℝ} (hl : 0 ≤ l) {K : ℕ}
    (hκ : ∀ k ≤ K, κ k ≤ l * k ^ 3) (hw : 13122 * v ≤ 1 / 16) (F : Finset (Finset (Face L)))
    (hF : ∀ γ ∈ F, IsConnectedSet γ ∧ #γ ≤ K) :
    ∑ γ ∈ F, κ #γ * (2 * v) ^ #γ ≤ 48 * l * L ^ 3 * (13122 * v) := by
  classical
  set w := 13122 * v with hwd
  have hw0 : 0 ≤ w := by positivity
  have hcard : (#(univ : Finset (Face L)) : ℝ) = 3 * L ^ 3 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have h1 : ∑ γ ∈ F, κ #γ * (2 * v) ^ #γ =
      ∑ k ∈ Icc 1 K, ∑ γ ∈ F with #γ = k, κ #γ * (2 * v) ^ #γ :=
    (sum_fiberwise_of_maps_to (fun γ hγ ↦ mem_Icc.2 ⟨(hF γ hγ).1.card_pos, (hF γ hγ).2⟩) _).symm
  rw [h1]
  have h2 : ∀ k ∈ Icc 1 K, ∑ γ ∈ F with #γ = k, κ #γ * (2 * v) ^ #γ ≤
      3 * L ^ 3 * l * (8 * w) ^ k := fun k hk ↦ by
    have hkK := (mem_Icc.1 hk).2
    have h3 : ∑ γ ∈ F with #γ = k, κ #γ * (2 * v) ^ #γ = #(F.filter fun γ ↦ #γ = k) *
        (κ k * (2 * v) ^ k) := by
      rw [sum_congr rfl fun γ hγ ↦ by rw [(mem_filter.1 hγ).2], sum_const, nsmul_eq_mul]
    have h4 : (#(F.filter fun γ ↦ #γ = k) : ℝ) * (2 * v) ^ k ≤ 3 * L ^ 3 * w ^ k := by
      have h5 := sum_connected_le (y := 2 * v) (by positivity) (univ : Finset (Face L)) k
      rw [hcard, show 6561 * (2 * v) = w by rw [hwd]; ring] at h5
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun γ hγ ↦ ?_))
        (by positivity)) h5
      obtain ⟨h6, h7⟩ := mem_filter.1 hγ
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (hF γ h6).1.card_pos
      exact mem_filter.2 ⟨mem_univ _, (hF γ h6).1, h7, a, mem_univ a, ha⟩
    have h6 : (k : ℝ) ^ 3 ≤ 8 ^ k := by
      have h7 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      calc (k : ℝ) ^ 3 ≤ (2 ^ k) ^ 3 := by
            exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast h7) 3
        _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h3]
    calc _ = κ k * (#(F.filter fun γ ↦ #γ = k) * (2 * v) ^ k) := by ring
      _ ≤ l * 8 ^ k * (3 * L ^ 3 * w ^ k) :=
          mul_le_mul ((hκ k hkK).trans (mul_le_mul_of_nonneg_left h6 hl)) h4 (by positivity)
            (by positivity)
      _ = _ := by rw [mul_pow 8 w k]; ring
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  calc _ ≤ 3 * (L : ℝ) ^ 3 * l * (2 * (8 * w) ^ 1) :=
        mul_le_mul_of_nonneg_left (sum_pow_le (by positivity) (by linarith) 1 K) (by positivity)
    _ = _ := by ring

omit hv1 in
/-- The product over the contours. -/
theorem IsTwoPhase.exp_moment_le (hv1 : v ≤ 1) {κ : ℕ → ℝ} (hκ0 : ∀ k, 0 ≤ κ k) (K : ℕ) :
    ∃ F : Finset (Finset (Face L)), (∀ γ ∈ F, IsConnectedSet γ ∧ #γ ≤ K) ∧
      ∑ ω, {ω | ∀ γ ∈ contours (A ω), #γ ≤ K}.indicator
        (fun ω ↦ ρ ω * ∏ γ ∈ contours (A ω), (1 + κ #γ)) ω ≤
          Real.exp (∑ γ ∈ F, κ #γ * (2 * v) ^ #γ) := by
  classical
  set F := univ.filter fun γ : Finset (Face L) ↦ IsConnectedSet γ ∧ #γ ≤ K with hF
  refine ⟨F, fun γ hγ ↦ (mem_filter.1 hγ).2, ?_⟩
  -- the sum over the subsets of the contours
  have h1 : ∀ ω, {ω | ∀ γ ∈ contours (A ω), #γ ≤ K}.indicator
      (fun ω ↦ ρ ω * ∏ γ ∈ contours (A ω), (1 + κ #γ)) ω ≤
        ∑ Γ ∈ F.powerset, (∏ γ ∈ Γ, κ #γ) * {ω | Γ ⊆ contours (A ω)}.indicator ρ ω := fun ω ↦ by
    have h0 : ∀ Γ : Finset (Finset (Face L)),
        0 ≤ (∏ γ ∈ Γ, κ #γ) * {ω | Γ ⊆ contours (A ω)}.indicator ρ ω := fun Γ ↦
      mul_nonneg (prod_nonneg fun γ _ ↦ hκ0 _) (Set.indicator_nonneg (fun ω _ ↦ H.nonneg ω) ω)
    by_cases hω : ∀ γ ∈ contours (A ω), #γ ≤ K
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ γ ∈ contours (A ω), #γ ≤ K} from hω),
        prod_one_add, mul_sum]
      have h2 : contours (A ω) ⊆ F := fun γ hγ ↦
        mem_filter.2 ⟨mem_univ _, connected_of_mem_contours hγ, hω γ hγ⟩
      refine le_trans (le_of_eq (sum_congr rfl fun Γ hΓ ↦ ?_))
        (sum_le_sum_of_subset_of_nonneg (powerset_mono.2 h2) fun Γ _ _ ↦ h0 Γ)
      rw [Set.indicator_of_mem (show ω ∈ {ω | Γ ⊆ contours (A ω)} from mem_powerset.1 hΓ), mul_comm]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∀ γ ∈ contours (A ω), #γ ≤ K} from hω)]
      exact sum_nonneg fun Γ _ ↦ h0 Γ
  refine (sum_le_sum fun ω _ ↦ h1 ω).trans ?_
  rw [sum_comm]
  -- one subset
  have h2 : ∀ Γ ∈ F.powerset, ∑ ω, (∏ γ ∈ Γ, κ #γ) * {ω | Γ ⊆ contours (A ω)}.indicator ρ ω ≤
      ∏ γ ∈ Γ, κ #γ * (2 * v) ^ #γ := fun Γ _ ↦ by
    rw [← mul_sum, prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun γ _ ↦ hκ0 _)
    change eventWeight ρ {ω | Γ ⊆ contours (A ω)} ≤ _
    by_cases hd : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → Disjoint γ γ'
    · have h5 : #(Γ.biUnion id) = ∑ γ ∈ Γ, #γ := card_biUnion hd
      rw [prod_pow_eq_pow_sum, ← h5]
      refine (eventWeight_mono H.nonneg fun ω hω ↦ ?_).trans
        (H.boundary_le hv hv1 (Γ.biUnion id))
      exact biUnion_subset.2 fun γ hγ ↦ subset_boundary (hω hγ)
    · refine le_trans (le_of_eq ?_) (prod_nonneg fun γ _ ↦ by positivity)
      push Not at hd
      obtain ⟨γ, hγ, γ', hγ', hne, h3⟩ := hd
      have h4 : {ω | Γ ⊆ contours (A ω)} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
        h3 (disjoint_contours (hω hγ) (hω hγ') hne)
      rw [h4]
      simp [eventWeight]
  refine (sum_le_sum h2).trans ?_
  rw [← prod_one_add, Real.exp_sum]
  exact prod_le_prod₀ (fun γ _ ↦ by have := hκ0 #γ; positivity) fun γ _ ↦ by
    linarith [Real.add_one_le_exp (κ #γ * (2 * v) ^ #γ)]

end Bounds

/-! ### The sea -/

/-- **The set `X` is a sea**: all its contours have at most `K` faces, and the constant in the
decomposition `LGT.ContourField.exists_decomposition` is one. So a cell outside of `X` is enclosed
by a contour, in the sense that the potential of this contour does not vanish there. -/
def IsSea (K : ℕ) (X : Set (TorusSite 3 L)) : Prop :=
  (∀ γ ∈ contours X, #γ ≤ K) ∧ ∀ x, indicator X x = 1 + ∑ γ ∈ contours X, potential γ x

/-- The cells near a given one. -/
theorem card_near_le (a : TorusSite 3 L) (n : ℕ) :
    Nat.card {x : TorusSite 3 L // ∀ i, (x i - a i).valMinAbs.natAbs ≤ n} ≤ (2 * n + 1) ^ 3 := by
  classical
  set T : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ ↦ Icc (-(n : ℤ)) n with hT
  have h1 : #T = (2 * n + 1) ^ 3 := by
    rw [hT, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_le_card_of_injOn (fun x i ↦ (x i - a i).valMinAbs) (fun x hx ↦ ?_)
    fun x _ y _ h ↦ funext fun i ↦ ?_
  · refine mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 ?_)
    have := (mem_filter.1 (mem_coe.1 hx)).2 i
    beta_reduce
    constructor <;> omega
  · exact sub_left_injective (ZMod.injective_valMinAbs (congrFun h i))

/-- The cells where the potential of a contour does not vanish. -/
theorem ncard_potential_le {X : Set (TorusSite 3 L)} {γ : Finset (Face L)} (hγ : γ ∈ contours X)
    (hL : 2 * #γ ≤ L) : Set.ncard {x | potential γ x ≠ 0} ≤ 125 * #γ ^ 3 := by
  have hk := IsConnectedSet.card_pos (connected_of_mem_contours hγ)
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hk
  have h1 := (potential_spec hγ hL).2
  have h2 : Set.ncard {x | potential γ x ≠ 0} ≤
      Set.ncard {x : TorusSite 3 L | ∀ i, (x i - a.1 i).valMinAbs.natAbs ≤ 2 * #γ} :=
    Set.ncard_le_ncard (fun x hx i ↦ h1 x hx a ha i) (Set.toFinite _)
  refine h2.trans ((card_near_le a.1 (2 * #γ)).trans ?_)
  calc (2 * (2 * #γ) + 1) ^ 3 ≤ (5 * #γ) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = _ := by rw [mul_pow]; norm_num

section Sea

variable (H : IsTwoPhase ρ A B v) (hv : 0 ≤ v) (hw : 13122 * v ≤ 1 / 192000)
include H hv hw

/-- A tilt of order `K⁻²` gives exponential decay in the side length even for a cutoff
proportional to the side length. For a contour of size `k ≤ K`, pay the extra exponential
factor `exp (k / 2) ≤ 2^k` by doubling the contour weight in `sum_small_le`. -/
theorem IsTwoPhase.not_filled_le_sq {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) :
    eventWeight ρ {ω | (∀ γ ∈ contours (A ω), #γ ≤ K) ∧
      (∀ x, indicator (A ω) x = ∑ γ ∈ contours (A ω), potential γ x) ∧
        L ^ 3 ≤ 8 * Set.ncard (A ω)} ≤ Real.exp (-(L ^ 3 / (4000 * K ^ 2))) := by
  classical
  have hv1 : v ≤ 1 := by linarith
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set l : ℝ := 1 / K ^ 2 with hl
  have hl0 : 0 < l := by positivity
  set κ : ℕ → ℝ := fun k ↦ Real.exp (l * k ^ 3 / 2) - 1 with hκ
  have hκ0 : ∀ k, 0 ≤ κ k := fun k ↦ sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hκ1 : ∀ k ≤ K, κ k / 2 ^ k ≤ l / 2 * k ^ 3 := fun k hk ↦ by
    have h1 : l * k ^ 3 ≤ k := by
      rw [hl, one_div, inv_mul_le_iff₀ (by positivity), pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.2 hk) 2) (Nat.cast_nonneg k)
    have h2 : Real.exp (l * k ^ 3 / 2) ≤ 2 ^ k := by
      have hh : Real.exp (1 / 2) ≤ 2 := by
        convert Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num)
          (by norm_num) using 1
        norm_num
      refine le_trans (Real.exp_le_exp.mpr (show l * k ^ 3 / 2 ≤ k * (1 / 2) by linarith)) ?_
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hh k
    rw [div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(l * k ^ 3 / 2)))
      (Real.exp_pos (l * k ^ 3 / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    rw [hκ]
    linarith only [h3, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ l * k ^ 3)]
  obtain ⟨F, hF, hmom⟩ := H.exp_moment_le hv hv1 hκ0 K
  have hsum : ∑ γ ∈ F, κ #γ * (2 * v) ^ #γ ≤ 48 * l * L ^ 3 * (13122 * v) := by
    have h := sum_small_le (κ := fun k ↦ κ k / 2 ^ k) (v := 2 * v) (by positivity)
      (by positivity) hκ1 (by linarith) F hF
    have he : ∀ k, κ k / 2 ^ k * (2 * (2 * v)) ^ k = κ k * (2 * v) ^ k := fun k ↦ by
      rw [mul_pow 2 (2 * v), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    simp only [he] at h
    linarith only [h]
  set E : Set Ω := {ω | (∀ γ ∈ contours (A ω), #γ ≤ K) ∧
      (∀ x, indicator (A ω) x = ∑ γ ∈ contours (A ω), potential γ x) ∧
        L ^ 3 ≤ 8 * Set.ncard (A ω)} with hE
  -- many cells give a large product
  have hpoint : ∀ ω, E.indicator ρ ω ≤ Real.exp (-(l * L ^ 3 / 2000)) *
      {ω | ∀ γ ∈ contours (A ω), #γ ≤ K}.indicator
        (fun ω ↦ ρ ω * ∏ γ ∈ contours (A ω), (1 + κ #γ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    swap
    · rw [Set.indicator_of_notMem hω]
      refine mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun ω _ ↦ ?_) ω)
      exact mul_nonneg (H.nonneg ω) (prod_nonneg fun γ _ ↦ by linarith [hκ0 #γ])
    have hω' := hω
    obtain ⟨h1, h2, h3⟩ := hω
    rw [Set.indicator_of_mem hω',
      Set.indicator_of_mem (show ω ∈ {ω | ∀ γ ∈ contours (A ω), #γ ≤ K} from h1)]
    have h4 : A ω ⊆ ⋃ γ ∈ contours (A ω), {x | potential γ x ≠ 0} := fun x hx ↦ by
      have h5 := h2 x
      rw [indicator, ite_eq_left hx] at h5
      obtain ⟨γ, hγ, h6⟩ := exists_ne_zero_of_sum_ne_zero (h5 ▸ one_ne_zero)
      exact Set.mem_biUnion hγ h6
    have h5 : Set.ncard (A ω) ≤ ∑ γ ∈ contours (A ω), 125 * #γ ^ 3 := by
      refine (Set.ncard_le_ncard h4 (Set.toFinite _)).trans ?_
      refine (Finset.set_ncard_biUnion_le _ _).trans (sum_le_sum fun γ hγ ↦ ?_)
      exact ncard_potential_le hγ ((Nat.mul_le_mul_left 2 (h1 γ hγ)).trans hKL)
    have h6 : (L : ℝ) ^ 3 ≤ 1000 * ∑ γ ∈ contours (A ω), (#γ : ℝ) ^ 3 := by
      have h7 : L ^ 3 ≤ 1000 * ∑ γ ∈ contours (A ω), #γ ^ 3 := by
        rw [← mul_sum] at h5
        omega
      exact_mod_cast h7
    have h7 : ∏ γ ∈ contours (A ω), (1 + κ #γ) =
        Real.exp (l / 2 * ∑ γ ∈ contours (A ω), (#γ : ℝ) ^ 3) := by
      rw [mul_sum, Real.exp_sum]
      refine prod_congr rfl fun γ _ ↦ ?_
      simp only [hκ, add_sub_cancel]
      ring_nf
    have h8 : 1 ≤ Real.exp (-(l * L ^ 3 / 2000)) * ∏ γ ∈ contours (A ω), (1 + κ #γ) := by
      rw [h7, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    calc ρ ω = ρ ω * 1 := (mul_one _).symm
      _ ≤ ρ ω * (Real.exp (-(l * L ^ 3 / 2000)) * ∏ γ ∈ contours (A ω), (1 + κ #γ)) :=
          mul_le_mul_of_nonneg_left h8 (H.nonneg ω)
      _ = _ := by ring
  calc eventWeight ρ E ≤ ∑ ω, Real.exp (-(l * L ^ 3 / 2000)) *
        {ω | ∀ γ ∈ contours (A ω), #γ ≤ K}.indicator
          (fun ω ↦ ρ ω * ∏ γ ∈ contours (A ω), (1 + κ #γ)) ω := sum_le_sum fun ω _ ↦ hpoint ω
    _ ≤ Real.exp (-(l * L ^ 3 / 2000)) * Real.exp (48 * l * L ^ 3 * (13122 * v)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hmom.trans (Real.exp_le_exp.2 hsum)) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : (0 : ℝ) ≤ l * L ^ 3 := by positivity
        have h2 : (L : ℝ) ^ 3 / (4000 * K ^ 2) = l * L ^ 3 / 4000 := by
          rw [hl]
          field_simp
        rw [h2]
        nlinarith [mul_le_mul_of_nonneg_left hw h1]

/-- **A small set with small contours is improbable** unless it is a sea. -/
theorem IsTwoPhase.not_filled_le {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) :
    eventWeight ρ {ω | (∀ γ ∈ contours (A ω), #γ ≤ K) ∧
      (∀ x, indicator (A ω) x = ∑ γ ∈ contours (A ω), potential γ x) ∧
        L ^ 3 ≤ 8 * Set.ncard (A ω)} ≤ Real.exp (-(L ^ 3 / (4000 * K ^ 3))) := by
  refine (H.not_filled_le_sq hv hw hK hKL).trans (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hK : 1 ≤ (K : ℝ)) (by decide : 2 ≤ 3)) (by norm_num)

/-- A phase taking at least an eighth of the cells is a sea, up to an error
exponentially small in `L` when `K` is proportional to `L`. -/
theorem IsTwoPhase.not_sea_populous_le {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) :
    eventWeight ρ {ω | ¬ IsSea K (A ω) ∧ L ^ 3 ≤ 8 * Set.ncard (A ω)} ≤
      6 * L ^ 3 * (13122 * v) ^ (K + 1) + Real.exp (-(L ^ 3 / (4000 * K ^ 2))) := by
  classical
  refine le_trans (eventWeight_mono H.nonneg ?_) ((eventWeight_union_le H.nonneg _ _).trans
    (add_le_add (H.large_contour_le hv (by linarith) (by linarith) (K + 1))
      (H.not_filled_le_sq hv hw hK hKL)))
  rintro ω ⟨hω, hp⟩
  by_cases h : ∃ γ ∈ contours (A ω), K + 1 ≤ #γ
  · exact .inl h
  have h5 : ∀ γ ∈ contours (A ω), #γ ≤ K := fun γ hγ ↦ by
    by_contra! h6
    exact h ⟨γ, hγ, h6⟩
  obtain ⟨c, hc⟩ := exists_decomposition (X := A ω) fun γ hγ ↦
    (Nat.mul_le_mul_left 2 (h5 γ hγ)).trans hKL
  have hc' : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
  rcases hc' with rfl | rfl
  · exact .inr ⟨h5, fun x ↦ by rw [hc x, zero_add], hp⟩
  · exact (hω ⟨h5, hc⟩).elim

omit H hv hw in
private theorem cell_count (S T : Set (TorusSite 3 L)) :
    L ^ 3 ≤ S.ncard + (T.ncard + Set.ncard {x | x ∉ S ∧ x ∉ T}) := by
  have h6 : (Set.univ : Set (TorusSite 3 L)) ⊆ S ∪ (T ∪ {x | x ∉ S ∧ x ∉ T}) := fun x _ ↦ by
    by_cases hA : x ∈ S
    · exact .inl hA
    · by_cases hB : x ∈ T
      exacts [.inr (.inl hB), .inr (.inr ⟨hA, hB⟩)]
  have h7 := (Set.ncard_le_ncard h6 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at h7
  exact h7

/-- **One of the two phases fills the torus.** No assumption selects the majority
phase. This applies also at coexistence. -/
theorem IsTwoPhase.neither_sea_le {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) :
    eventWeight ρ {ω | ¬ IsSea K (A ω) ∧ ¬ IsSea K (B ω)} ≤
      (1 / 4) ^ L ^ 3 + 2 * (6 * L ^ 3 * (13122 * v) ^ (K + 1) +
        Real.exp (-(L ^ 3 / (4000 * K ^ 2)))) := by
  classical
  rw [two_mul]
  refine le_trans (eventWeight_mono H.nonneg ?_) ((eventWeight_union_le H.nonneg _ _).trans
    (add_le_add (H.outside_le hv (by linarith)) ((eventWeight_union_le H.nonneg _ _).trans
      (add_le_add (H.not_sea_populous_le hv hw hK hKL)
        (H.symm.not_sea_populous_le hv hw hK hKL)))))
  rintro ω ⟨hA, hB⟩
  by_cases h1 : L ^ 3 ≤ 8 * Set.ncard (A ω)
  · exact .inr (.inl ⟨hA, h1⟩)
  by_cases h2 : L ^ 3 ≤ 8 * Set.ncard (B ω)
  · exact .inr (.inr ⟨hB, h2⟩)
  refine .inl (show L ^ 3 ≤ 8 * Set.ncard {x | x ∉ A ω ∧ x ∉ B ω} from ?_)
  have := cell_count (A ω) (B ω)
  omega

/-- **The phase `A` is a sea**, unless `B` has at least the part `3/4` of the cells, up to a small
probability. -/
theorem IsTwoPhase.not_sea_le_sq {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) :
    eventWeight ρ {ω | ¬ IsSea K (A ω)} ≤
      eventWeight ρ {ω | 3 * L ^ 3 ≤ 4 * Set.ncard (B ω)} + ((1 / 4) ^ L ^ 3 +
        6 * L ^ 3 * (13122 * v) ^ (K + 1) + Real.exp (-(L ^ 3 / (4000 * K ^ 2)))) := by
  classical
  rw [add_assoc ((1 / 4 : ℝ) ^ L ^ 3)]
  refine le_trans (eventWeight_mono H.nonneg ?_) ((eventWeight_union_le H.nonneg _ _).trans
    (add_le_add le_rfl ((eventWeight_union_le H.nonneg _ _).trans
      (add_le_add (H.outside_le hv (by linarith))
        (H.not_sea_populous_le hv hw hK hKL)))))
  · intro ω hω
    by_cases h1 : 3 * L ^ 3 ≤ 4 * Set.ncard (B ω)
    · exact .inl h1
    by_cases h2 : L ^ 3 ≤ 8 * Set.ncard (A ω)
    · exact .inr (.inr ⟨hω, h2⟩)
    refine .inr (.inl (show L ^ 3 ≤ 8 * Set.ncard {x | x ∉ A ω ∧ x ∉ B ω} from ?_))
    have := cell_count (A ω) (B ω)
    omega

/-- Weaker form for fixed cutoffs. -/
theorem IsTwoPhase.not_sea_le {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) :
    eventWeight ρ {ω | ¬ IsSea K (A ω)} ≤
      eventWeight ρ {ω | 3 * L ^ 3 ≤ 4 * Set.ncard (B ω)} + ((1 / 4) ^ L ^ 3 +
        6 * L ^ 3 * (13122 * v) ^ (K + 1) + Real.exp (-(L ^ 3 / (4000 * K ^ 3)))) := by
  refine (H.not_sea_le_sq hv hw hK hKL).trans
    (add_le_add le_rfl (add_le_add le_rfl ?_))
  refine Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_))
  exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hK : 1 ≤ (K : ℝ)) (by decide : 2 ≤ 3)) (by norm_num)

/-- **A connected part of the boundary near a cell** with at least `m` faces. -/
theorem IsTwoPhase.near_le (b : TorusSite 3 L) (m : ℕ) :
    eventWeight ρ {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ m ≤ #γ ∧
      ∃ a ∈ γ, ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * #γ} ≤ 750 * (104976 * v) ^ m := by
  classical
  have hv1 : v ≤ 1 := by linarith
  set N := Fintype.card (Face L) with hN
  set Z : ℕ → Finset (Face L) := fun k ↦
    univ.filter fun a ↦ ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * k with hZ
  have hsub : {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ m ≤ #γ ∧
      ∃ a ∈ γ, ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * #γ} ⊆ {ω | ∃ k ∈ Icc m N, ω ∈
        {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ #γ = k ∧ ∃ a ∈ Z k, a ∈ γ}} := by
    rintro ω ⟨γ, h0, h1, h2, a, ha, h3⟩
    exact ⟨#γ, mem_Icc.2 ⟨h2, card_le_univ γ⟩, γ, h0, h1, rfl, a,
      mem_filter.2 ⟨mem_univ _, h3⟩, ha⟩
  refine (eventWeight_mono H.nonneg hsub).trans ((eventWeight_biUnion_le H.nonneg _ _).trans ?_)
  have h1 : ∀ k ∈ Icc m N, eventWeight ρ
      {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ #γ = k ∧ ∃ a ∈ Z k, a ∈ γ} ≤
        375 * (104976 * v) ^ k := fun k _ ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- a connected set is not empty
      refine le_trans (le_of_eq ?_) (by norm_num : (0 : ℝ) ≤ 375 * (104976 * v) ^ 0)
      have h2 : {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ #γ = 0 ∧ ∃ a ∈ Z 0, a ∈ γ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨γ, hγ, _, h, _⟩ ↦ hγ.card_pos.ne' h
      rw [h2]
      simp [eventWeight]
    have h2 : #(Z k) ≤ 375 * k ^ 3 := by
      have h3 : Z k = (univ.filter fun x : TorusSite 3 L ↦
          ∀ i, (x i - b i).valMinAbs.natAbs ≤ 2 * k) ×ˢ
          (univ : Finset (Fin 3)) := by
        ext a
        simp [hZ]
      have h4 := card_near_le b (2 * k)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h4
      rw [h3, card_product, card_univ, Fintype.card_fin]
      calc _ ≤ (2 * (2 * k) + 1) ^ 3 * 3 := Nat.mul_le_mul_right 3 h4
        _ ≤ (5 * k) ^ 3 * 3 := Nat.mul_le_mul_right 3 (Nat.pow_le_pow_left (by omega) 3)
        _ = _ := by ring
    have h5 : k ^ 3 ≤ 8 ^ k := by
      calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
        _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h6 : (#(Z k) : ℝ) ≤ 375 * 8 ^ k := by
      exact_mod_cast h2.trans (Nat.mul_le_mul_left 375 h5)
    refine (H.connected_le hv hv1 (Z k) k).trans ((mul_le_mul_of_nonneg_right h6
      (by positivity)).trans (le_of_eq ?_))
    rw [mul_assoc, ← mul_pow]
    ring_nf
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  calc _ ≤ 375 * (2 * (104976 * v) ^ m) :=
        mul_le_mul_of_nonneg_left (sum_pow_le (by positivity) (by linarith) m N) (by norm_num)
    _ = _ := by ring

/-- **In a sea of `A` chains outside of `A` are short.** -/
theorem IsTwoPhase.chain_in_sea_le {K : ℕ} (hKL : 2 * K ≤ L) (b : TorusSite 3 L) (m : ℕ) :
    eventWeight ρ {ω | IsSea K (A ω) ∧ b ∉ A ω ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∉ A ω ∧ y ∉ A ω ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
        ∃ i, 4 * m ≤ (b' i - b i).valMinAbs.natAbs} ≤ 750 * (104976 * v) ^ m := by
  classical
  refine (eventWeight_mono H.nonneg fun ω hω ↦ ?_).trans (H.near_le hv hw b m)
  obtain ⟨⟨h1, h2⟩, hb, b', hchain, i, hi⟩ := hω
  have h3 := h2 b
  rw [indicator, ite_eq_right hb] at h3
  obtain ⟨γ, hγ, h4⟩ : ∃ γ ∈ contours (A ω), potential γ b ≠ 0 := by
    by_contra! h5
    rw [sum_eq_zero h5, add_zero] at h3
    exact zero_ne_one h3
  obtain ⟨h5, h6⟩ := potential_spec hγ ((Nat.mul_le_mul_left 2 (h1 γ hγ)).trans hKL)
  -- the potential is constant along the chain
  have h7 : potential γ b' = potential γ b := by
    have h8 : ∀ x k, x ∉ A ω → x + torusUnit k ∉ A ω →
        potential γ (x + torusUnit k) = potential γ x :=
      fun x k hx hx' ↦ by
        have h9 := congrFun h5 (x, k)
        have h10 : fieldOf γ (x, k) = 0 := ite_eq_right fun h ↦
          (mem_boundary.1 (subset_boundary hγ h)) (iff_of_false hx hx')
        rw [h10, grad] at h9
        exact ((CharTwo.add_eq_zero).1 h9).symm
    clear hi
    induction hchain with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, k, rfl | rfl⟩ := hxy
      · exact (h8 x k hx hy).trans ih
      · exact (h8 y k hy hx).symm.trans ih
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (IsConnectedSet.card_pos (connected_of_mem_contours hγ))
  have h8 : ∀ x, potential γ x ≠ 0 → ∀ i, (a.1 i - x i).valMinAbs.natAbs ≤ 2 * #γ := fun x hx i ↦ by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact h6 x hx a ha i
  refine ⟨γ, connected_of_mem_contours hγ, subset_boundary hγ, ?_, a, ha, h8 b h4⟩
  have h9 := h6 b' (by rwa [h7]) a ha i
  have h10 := h8 b h4 i
  have h11 : (b' i - b i).valMinAbs.natAbs ≤
      (b' i - a.1 i).valMinAbs.natAbs + (a.1 i - b i).valMinAbs.natAbs := by
    have h12 := ZMod.natAbs_valMinAbs_add_le (b' i - a.1 i) (a.1 i - b i)
    rw [sub_add_sub_cancel] at h12
    exact h12.trans (Int.natAbs_add_le _ _)
  omega

/-- **Chains of cells outside of `A` are short, unless `B` has the part `3/4` of the cells.** For
`4 m > L / 2` there is no cell `b'` as in the statement. -/
theorem IsTwoPhase.chain_le {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) (b : TorusSite 3 L) (m : ℕ) :
    eventWeight ρ {ω | b ∉ A ω ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∉ A ω ∧ y ∉ A ω ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
        ∃ i, 4 * m ≤ (b' i - b i).valMinAbs.natAbs} ≤
      eventWeight ρ {ω | 3 * L ^ 3 ≤ 4 * Set.ncard (B ω)} + ((1 / 4) ^ L ^ 3 +
        6 * L ^ 3 * (13122 * v) ^ (K + 1) + Real.exp (-(L ^ 3 / (4000 * K ^ 3)))) +
          750 * (104976 * v) ^ m := by
  classical
  refine le_trans (eventWeight_mono H.nonneg (T := {ω | ¬ IsSea K (A ω)} ∪ {ω | IsSea K (A ω) ∧
    b ∉ A ω ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∉ A ω ∧ y ∉ A ω ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
        ∃ i, 4 * m ≤ (b' i - b i).valMinAbs.natAbs}) fun ω hω ↦ ?_)
    ((eventWeight_union_le H.nonneg _ _).trans
      (add_le_add (H.not_sea_le hv hw hK hKL) (H.chain_in_sea_le hv hw hKL b m)))
  by_cases h : IsSea K (A ω)
  exacts [.inr ⟨h, hω⟩, .inl h]

omit H hv hw in
/-- **A small connected component** of a set is enclosed by a connected part of the boundary. -/
theorem exists_enclosing {X : Set (TorusSite 3 L)} {b : TorusSite 3 L} (hb : b ∈ X) {n : ℕ}
    (hL : 31 * (2 * n + 1) ^ 3 ≤ L)
    (h : ∀ b', Relation.ReflTransGen
      (fun x y ↦ x ∈ X ∧ y ∈ X ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' →
        ∀ i, (b' i - b i).valMinAbs.natAbs ≤ n) :
    ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary X ∧ 1 ≤ #γ ∧
      ∃ a ∈ γ, ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * #γ := by
  classical
  set C : Set (TorusSite 3 L) := {b' | Relation.ReflTransGen
    (fun x y ↦ x ∈ X ∧ y ∈ X ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b'} with hC
  set N := (2 * n + 1) ^ 3 with hN
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hCX : C ⊆ X := fun x hx ↦ by
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨y, -, h1⟩
    exacts [hb, h1.2.1]
  have hCb : boundary C ⊆ boundary X := fun e he ↦ mem_boundary.2 fun h1 ↦ by
    refine mem_boundary.1 he ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
    · exact h2.tail ⟨hCX h2, h1.1 (hCX h2), e.2, .inl rfl⟩
    · exact h2.tail ⟨hCX h2, h1.2 (hCX h2), e.2, .inr rfl⟩
  have hCN : Set.ncard C ≤ N := by
    exact (Set.ncard_le_ncard (t := {x : TorusSite 3 L | ∀ i, (x i - b i).valMinAbs.natAbs ≤ n})
      (fun x hx ↦ h x hx) (Set.toFinite _)).trans (card_near_le b n)
  -- the number of the faces
  have hbN : #(boundary C) ≤ 6 * N := by
    set D : Finset (TorusSite 3 L) := C.toFinset with hD
    have h1 : boundary C ⊆ D ×ˢ univ ∪ (D ×ˢ univ).image fun e : Face L ↦
        (e.1 - torusUnit e.2, e.2) :=
      fun e he ↦ by
        by_cases h2 : e.1 ∈ C
        · exact mem_union_left _ (mem_product.2 ⟨Set.mem_toFinset.2 h2, mem_univ _⟩)
        · have h3 : e.1 + torusUnit e.2 ∈ C := by
            by_contra h3
            exact mem_boundary.1 he (iff_of_false h2 h3)
          exact mem_union_right _ (mem_image.2 ⟨(e.1 + torusUnit e.2, e.2),
            mem_product.2 ⟨Set.mem_toFinset.2 h3, mem_univ _⟩, by simp⟩)
    have h2 : #D ≤ N := by rwa [Set.ncard_eq_toFinset_card'] at hCN
    have h3 : #(D ×ˢ (univ : Finset (Fin 3))) ≤ 3 * N := by
      rw [card_product, card_univ, Fintype.card_fin]
      omega
    calc _ ≤ _ := card_le_card h1
      _ ≤ _ := card_union_le _ _
      _ ≤ 3 * N + 3 * N := add_le_add h3 (card_image_le.trans h3)
      _ = _ := by ring
  have hsum : ∑ γ ∈ contours C, #γ ≤ 6 * N := by
    have h1 : #((contours C).biUnion id) = ∑ γ ∈ contours C, #γ :=
      card_biUnion fun γ hγ γ' hγ' hne ↦ disjoint_contours hγ hγ' hne
    rw [← h1]
    exact (card_le_card (biUnion_subset.2 fun γ hγ ↦ subset_boundary hγ)).trans hbN
  have hsmall : ∀ γ ∈ contours C, #γ ≤ 6 * N := fun γ hγ ↦
    (single_le_sum (f := fun γ : Finset (Face L) ↦ #γ) (fun _ _ ↦ Nat.zero_le _) hγ).trans hsum
  have hsmall' : ∀ γ ∈ contours C, 2 * #γ ≤ L := fun γ hγ ↦ by
    have := hsmall γ hγ
    omega
  obtain ⟨c, hc⟩ := exists_decomposition hsmall'
  by_cases hex : ∃ γ ∈ contours C, potential γ b ≠ 0
  · obtain ⟨γ, hγ, h1⟩ := hex
    have h2 := connected_of_mem_contours hγ
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (IsConnectedSet.card_pos h2)
    refine ⟨γ, h2, (subset_boundary hγ).trans hCb, IsConnectedSet.card_pos h2, a, ha, fun i ↦ ?_⟩
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact (potential_spec hγ (hsmall' γ hγ)).2 b h1 a ha i
  -- otherwise the component is nearly everything
  exfalso
  push Not at hex
  have h1 := hc b
  rw [indicator, ite_eq_left (show b ∈ C from .refl), sum_eq_zero hex, add_zero] at h1
  subst h1
  have h2 : (Set.univ : Set (TorusSite 3 L)) ⊆ C ∪ ⋃ γ ∈ contours C, {x | potential γ x ≠ 0} :=
    fun x _ ↦ by
      by_cases hx : x ∈ C
      · exact .inl hx
      have h3 := hc x
      rw [indicator, ite_eq_right hx] at h3
      refine .inr ?_
      by_contra h4
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at h4
      rw [sum_eq_zero h4, add_zero] at h3
      exact zero_ne_one h3
  have h3 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add hCN ((Finset.set_ncard_biUnion_le _ _).trans
      (sum_le_sum fun γ hγ ↦ ncard_potential_le hγ (hsmall' γ hγ)))))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, ← mul_sum] at h3
  have h4 : ∑ γ ∈ contours C, #γ ^ 3 ≤ 216 * N ^ 3 := by
    calc _ ≤ ∑ γ ∈ contours C, #γ * (6 * N) ^ 2 := sum_le_sum fun γ hγ ↦ by
          rw [pow_succ' (#γ) 2]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hsmall γ hγ) 2)
      _ = (∑ γ ∈ contours C, #γ) * (6 * N) ^ 2 := (sum_mul _ _ _).symm
      _ ≤ 6 * N * (6 * N) ^ 2 := Nat.mul_le_mul_right _ hsum
      _ = _ := by ring
  have h5 : (31 * N) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
  have h6 : N ≤ N ^ 3 := Nat.le_self_pow three_ne_zero N
  have h7 : (31 * N) ^ 3 = 29791 * N ^ 3 := by ring
  omega

/-- **A cell belongs to a large connected component of `A`**, unless `B` has the part `3/4` of the
cells, up to a small probability. -/
theorem IsTwoPhase.not_joined_le {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K ≤ L) (b : TorusSite 3 L) {n : ℕ}
    (hL : 31 * (2 * n + 1) ^ 3 ≤ L) :
    eventWeight ρ {ω | ¬ (b ∈ A ω ∧ ∃ b', Relation.ReflTransGen
      (fun x y ↦ x ∈ A ω ∧ y ∈ A ω ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
        ∃ i, n < (b' i - b i).valMinAbs.natAbs)} ≤
      eventWeight ρ {ω | 3 * L ^ 3 ≤ 4 * Set.ncard (B ω)} + ((1 / 4) ^ L ^ 3 +
        6 * L ^ 3 * (13122 * v) ^ (K + 1) + Real.exp (-(L ^ 3 / (4000 * K ^ 3)))) +
          750 * (104976 * v) ^ 1 := by
  classical
  refine le_trans (eventWeight_mono H.nonneg (T := {ω | ¬ IsSea K (A ω)} ∪
    {ω | ∃ γ, IsConnectedSet γ ∧ γ ⊆ boundary (A ω) ∧ 1 ≤ #γ ∧
      ∃ a ∈ γ, ∀ i, (a.1 i - b i).valMinAbs.natAbs ≤ 2 * #γ}) fun ω hω ↦ ?_)
    ((eventWeight_union_le H.nonneg _ _).trans
      (add_le_add (H.not_sea_le hv hw hK hKL) (H.near_le hv hw b 1)))
  by_cases h : IsSea K (A ω)
  swap
  · exact .inl h
  refine .inr ?_
  by_cases hb : b ∈ A ω
  · refine exists_enclosing hb hL fun b' hb' i ↦ ?_
    by_contra! h1
    exact hω ⟨hb, b', hb', i, h1⟩
  · have h3 := h.2 b
    rw [indicator, ite_eq_right hb] at h3
    obtain ⟨γ, hγ, h4⟩ : ∃ γ ∈ contours (A ω), potential γ b ≠ 0 := by
      by_contra! h5
      rw [sum_eq_zero h5, add_zero] at h3
      exact zero_ne_one h3
    have h2 := connected_of_mem_contours hγ
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (IsConnectedSet.card_pos h2)
    refine ⟨γ, h2, subset_boundary hγ, IsConnectedSet.card_pos h2, a, ha, fun i ↦ ?_⟩
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact (potential_spec hγ ((Nat.mul_le_mul_left 2 (h.1 γ hγ)).trans hKL)).2 b h4 a ha i

end Sea

/-- **The errors vanish for a large torus**, with contours of at most `√L` faces. -/
theorem tendsto_error {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) :
    Filter.Tendsto (fun L : ℕ ↦ (1 / 4 : ℝ) ^ L ^ 3 + 6 * (L : ℝ) ^ 3 * w ^ (L.sqrt + 1) +
      Real.exp (-((L : ℝ) ^ 3 / (4000 * (L.sqrt : ℝ) ^ 3)))) Filter.atTop (nhds 0) := by
  have hs : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun k ↦ Filter.eventually_atTop.2 ⟨k * k, fun L hL ↦ Nat.le_sqrt.2 hL⟩
  have hs1 : Filter.Tendsto (fun L : ℕ ↦ L.sqrt + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp hs
  have h1 : Filter.Tendsto (fun L : ℕ ↦ (1 / 4 : ℝ) ^ L ^ 3) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_pow_atTop three_ne_zero)
  have h2 : Filter.Tendsto (fun L : ℕ ↦ 6 * (L : ℝ) ^ 3 * w ^ (L.sqrt + 1)) Filter.atTop
      (nhds 0) := by
    have h3 := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 6
      (by rwa [abs_of_nonneg hw] : |w| < 1)).comp hs1).const_mul 6
    rw [mul_zero] at h3
    refine squeeze_zero (fun L ↦ by positivity) (fun L ↦ ?_) h3
    simp only [Function.comp_apply]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by norm_num)
    have h4 : L ≤ (L.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' L).le
    calc (L : ℝ) ^ 3 ≤ (((L.sqrt + 1 : ℕ) : ℝ) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg L) (by exact_mod_cast h4) 3
      _ = _ := by rw [← pow_mul]
  have h3 : Filter.Tendsto (fun L : ℕ ↦ Real.exp (-((L : ℝ) ^ 3 / (4000 * (L.sqrt : ℝ) ^ 3))))
      Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have h4 : Filter.Tendsto (fun L : ℕ ↦ (L.sqrt : ℝ) / 4000) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hs).atTop_div_const (by norm_num)
    refine Filter.tendsto_atTop_mono' _ ?_ h4
    filter_upwards [hs.eventually (Filter.eventually_ge_atTop 1)] with L hL
    have h5 : (1 : ℝ) ≤ L.sqrt := by exact_mod_cast hL
    have h6 : (L.sqrt : ℝ) ^ 2 ≤ L := by exact_mod_cast Nat.sqrt_le' L
    have h7 : ((L.sqrt : ℝ) ^ 2) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h6 3
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc (L.sqrt : ℝ) * (4000 * (L.sqrt : ℝ) ^ 3) = 4000 * (L.sqrt : ℝ) ^ 4 := by ring
      _ ≤ 4000 * (L.sqrt : ℝ) ^ 6 := by gcongr; norm_num
      _ = 4000 * ((L.sqrt : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ _ := by linarith
  simpa using (h1.add h2).add h3


end LGT.ContourField

end
