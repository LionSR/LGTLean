/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumDimer.CylinderCut

/-!
# Boundary probabilities of dimers at the middle of a cylinder

A cylinder of the square lattice with `2 n` rows is cut between its two middle rows. The dimers
across the cut occupy a set `S` of columns with probability `Z_n(S)² / Z_{2n}`. With the bounds of
`LGTLean/Models/QuantumDimer/CylinderCut.lean` the largest probability is `Z_n(∅)² / Z_{2n}`. This
is the formula for the largest eigenvalue of the reduced density matrix of the Rokhsar–Kivelson
state in arXiv:1108.1699v2, lines 616–629, for the square lattice, and in arXiv:2601.15377v4,
`supplement.tex`, lines 753–757, for the triangular lattice.

For one row in each half and a weight `a` along the rows with `2 a ^ ℓ < 1` the configuration with
all dimers across the cut is more probable, so a condition is needed.

**Scope restriction (square lattice):** the triangular lattice is in
`LGTLean/Models/QuantumDimer/TriangularCut.lean`, for equal weights at the cut; see
`docs/paper-gaps/smp12_ssla26_dimer_cut_weights.tex`.

## Main definitions

* `LGT.QuantumDimer.boundaryWeight` — the weight of the coverings with given dimers across the cut.

## Main results

* `LGT.QuantumDimer.boundaryWeight_eq` — it is `Z_n(S)²`.
* `LGT.QuantumDimer.isGreatest_boundaryProbability` — **the most probable boundary configuration.**
* `LGT.QuantumDimer.cutPartition_one_empty_lt_univ` — the counterexample with one row.
-/

noncomputable section

namespace LGT

namespace QuantumDimer

open ReflectionMaximum

attribute [local instance] Classical.propDecidable

/-- Equality of edges is decided classically, as in `LGTLean/Net/DimerReflection.lean`. -/
local instance (priority := high) (ℓ n : ℕ) : DecidableEq (Edge ℓ n) := fun a b ↦
  Classical.propDecidable (a = b)

variable {ℓ : ℕ} [NeZero ℓ]

/-- The dimers across the middle of a cylinder with `2 n` rows, at the columns `S`. -/
def cutDimers (n : ℕ) (hn : 0 < n) (S : Set (ZMod (2 * ℓ))) : Finset (Edge ℓ (2 * n)) :=
  (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ x ∈ S).map
    ⟨fun x ↦ .inr (x, ⟨n - 1, by omega⟩), fun x y h ↦ by simpa using h⟩

theorem mem_cutDimers {n : ℕ} {hn : 0 < n} {S : Set (ZMod (2 * ℓ))} {e : Edge ℓ (2 * n)} :
    e ∈ cutDimers n hn S ↔ ∃ x, x ∈ S ∧ .inr (x, ⟨n - 1, by omega⟩) = e := by
  simp only [cutDimers, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- **The weight of the dimer coverings** of a cylinder with `2 n` rows whose dimers across the
middle are at the columns `S`. -/
def boundaryWeight (n : ℕ) (hn : 0 < n) (a : ℝ) (S : Set (ZMod (2 * ℓ))) : ℝ :=
  ∑ M : Finset (Edge ℓ (2 * n)), if Dimer.IsCover (ends ℓ (2 * n)) Set.univ M ∧
    ∀ x, .inr (x, ⟨n - 1, by omega⟩) ∈ M ↔ x ∈ S then ∏ e ∈ M, weight ℓ (2 * n) a e else 0

omit [NeZero ℓ] in
theorem rowReflection_θ_eq_iff (n : ℕ) (hn : 0 < n) (a : ℝ) (e : Edge ℓ (2 * n)) :
    (rowReflection n a).θ e = e ↔ ∃ x, .inr (x, ⟨n - 1, by omega⟩) = e := by
  rcases e with e | e
  · have h := e.2.isLt
    simp only [reduceCtorEq, exists_false, iff_false]
    intro h1
    have h2 : e.2.rev = e.2 := congrArg Prod.snd (Sum.inl.inj h1)
    have h3 := congrArg Fin.val h2
    rw [Fin.val_rev] at h3
    omega
  · have h := e.2.isLt
    constructor
    · intro h1
      have h2 : e.2.rev = e.2 := congrArg Prod.snd (Sum.inr.inj h1)
      have h3 := congrArg Fin.val h2
      rw [Fin.val_rev] at h3
      exact ⟨e.1, congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp only; omega)))⟩
    · rintro ⟨x, h1⟩
      obtain rfl := Sum.inr.inj h1
      refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
      simp only [Fin.val_rev]
      omega

theorem boundaryWeight_eq_crossingPartition (n : ℕ) (hn : 0 < n) (a : ℝ)
    (S : Set (ZMod (2 * ℓ))) : boundaryWeight n hn a S =
      (rowReflection n a).crossingPartition Set.univ (cutDimers n hn S) := by
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have h : (∀ x, .inr (x, ⟨n - 1, by omega⟩) ∈ M ↔ x ∈ S) ↔
      M.filter (fun e ↦ (rowReflection n a).θ e = e) = cutDimers n hn S := by
    constructor
    · intro h
      ext e
      rw [Finset.mem_filter, rowReflection_θ_eq_iff n hn, mem_cutDimers]
      constructor
      · rintro ⟨h1, x, rfl⟩
        exact ⟨x, (h x).mp h1, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(h x).mpr hx, x, rfl⟩
    · intro h x
      have h1 : (.inr (x, ⟨n - 1, by omega⟩) : Edge ℓ (2 * n)) ∈
          M.filter (fun e ↦ (rowReflection n a).θ e = e) ↔
          ∃ y, y ∈ S ∧ .inr (y, ⟨n - 1, by omega⟩) = (.inr (x, ⟨n - 1, by omega⟩) :
            Edge ℓ (2 * n)) := by rw [h, mem_cutDimers]
      rw [Finset.mem_filter, rowReflection_θ_eq_iff n hn] at h1
      constructor
      · intro h2
        obtain ⟨y, hy, h3⟩ := h1.mp ⟨h2, x, rfl⟩
        exact (show y = x from congrArg Prod.fst (Sum.inr.inj h3)) ▸ hy
      · intro h2
        exact (h1.mpr ⟨x, h2, rfl⟩).1
  simp only [h]

/-- The lower half of the cylinder with `2 n` rows. -/
def lowerEdge (n : ℕ) : Edge ℓ n ↪ Edge ℓ (2 * n) where
  toFun
    | .inl e => .inl (e.1, ⟨e.2.val, by omega⟩)
    | .inr e => .inr (e.1, ⟨e.2.val, by omega⟩)
  inj' := by
    rintro (e | e) (e' | e') h
    · have h1 := Sum.inl.inj h
      exact congrArg Sum.inl (Prod.ext (congrArg (fun p ↦ p.1) h1)
        (Fin.ext (congrArg (fun p ↦ p.2.val) h1)))
    · cases h
    · cases h
    · have h1 := Sum.inr.inj h
      exact congrArg Sum.inr (Prod.ext (congrArg (fun p ↦ p.1) h1)
        (Fin.ext (congrArg (fun p ↦ p.2.val) h1)))

theorem firstSide_rowReflection (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (rowReflection (ℓ := ℓ) n a).firstSide = Finset.univ.map (lowerEdge n) := by
  ext e
  rw [Dimer.Reflection.mem_firstSide, ne_eq, rowReflection_θ_eq_iff n hn, Finset.mem_map]
  rcases e with e | e
  · constructor
    · rintro ⟨-, h⟩
      exact ⟨.inl (e.1, ⟨e.2.val, h⟩), Finset.mem_univ _, rfl⟩
    · rintro ⟨e' | e', -, h⟩
      · obtain rfl := Sum.inl.inj h
        exact ⟨by simp, e'.2.isLt⟩
      · cases h
  · constructor
    · rintro ⟨h1, h⟩
      have h2 : e.2.val < n := h
      have h3 : e.2.val ≠ n - 1 := fun h3 ↦
        h1 ⟨e.1, congrArg Sum.inr (Prod.ext rfl (Fin.ext h3.symm))⟩
      exact ⟨.inr (e.1, ⟨e.2.val, by omega⟩), Finset.mem_univ _, rfl⟩
    · rintro ⟨e' | e', -, h⟩
      · cases h
      · obtain rfl := Sum.inr.inj h
        have h1 := e'.2.isLt
        refine ⟨?_, show e'.2.val < n by omega⟩
        rintro ⟨x, h2⟩
        have h3 : n - 1 = e'.2.val := congrArg (fun p ↦ p.2.val) (Sum.inr.inj h2)
        omega

/-- The degree in the lower half. -/
theorem degree_cutDimers_union (n : ℕ) (hn : 0 < n) (S : Set (ZMod (2 * ℓ)))
    (M : Finset (Edge ℓ n)) (v : Vertex ℓ n) :
    Dimer.degree (ends ℓ (2 * n)) (cutDimers n hn S ∪ M.map (lowerEdge n))
      (v.1, ⟨v.2.val, by omega⟩) =
    (if v.2.val + 1 = n ∧ v.1 ∈ S then 1 else 0) + Dimer.degree (ends ℓ n) M v := by
  have hv := v.2.isLt
  have hd : Disjoint (cutDimers n hn S) (M.map (lowerEdge n)) := by
    refine Finset.disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨x, -, rfl⟩ := mem_cutDimers.mp he
    obtain ⟨e' | e', -, h⟩ := Finset.mem_map.mp he'
    · cases h
    · have h1 := e'.2.isLt
      have h3 : e'.2.val = n - 1 := congrArg (fun p ↦ p.2.val) (Sum.inr.inj h)
      omega
  rw [Dimer.degree, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hd), Finset.filter_map, Finset.card_map]
  congr 1
  · split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨.inr (v.1, ⟨n - 1, by omega⟩), Finset.ext fun e ↦ ?_⟩
      rw [Finset.mem_filter, mem_cutDimers, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, -, rfl⟩, h1⟩
        rw [show v.1 = x from h1.1]
      · rintro rfl
        exact ⟨⟨_, h.2, rfl⟩, rfl, Or.inl (show v.2.val = n - 1 by omega)⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h1
      obtain ⟨x, hx, rfl⟩ := mem_cutDimers.mp he
      have h2 : v.2.val = n - 1 ∨ v.2.val = n - 1 + 1 := h1.2
      exact h ⟨by omega, (show v.1 = x from h1.1) ▸ hx⟩
  · refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)
    rcases e with e | e
    · change ((⟨v.2.val, _⟩ : Fin (2 * n)) = ⟨e.2.val, _⟩ ∧ _) ↔ (v.2 = e.2 ∧ _)
      rw [Fin.mk.injEq, Fin.ext_iff]
    · rfl

theorem powerset_map_univ {α β : Type*} [Fintype α] (g : α ↪ β) :
    (Finset.univ.map g).powerset = Finset.univ.map (Finset.mapEmbedding g).toEmbedding := by
  ext s
  rw [Finset.mem_powerset, Finset.subset_map_iff, Finset.mem_map]
  exact ⟨fun ⟨u, _, h⟩ ↦ ⟨u, Finset.mem_univ _, h.symm⟩,
    fun ⟨u, _, h⟩ ↦ ⟨u, Finset.subset_univ _, h.symm⟩⟩

theorem halfPartition_cutDimers (n : ℕ) (hn : 0 < n) (a : ℝ) (S : Set (ZMod (2 * ℓ))) :
    (rowReflection n a).halfPartition (cutDimers n hn S) Set.univ = cutPartition n a S := by
  rw [Dimer.Reflection.halfPartition, firstSide_rowReflection n hn, cutPartition, Dimer.partition,
    powerset_map_univ, Finset.sum_map]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hc : (∀ v, (rowReflection (ℓ := ℓ) n a).side v → Dimer.degree (ends ℓ (2 * n))
      (cutDimers n hn S ∪ M.map (lowerEdge n)) v = 1) ↔
      Dimer.IsCover (ends ℓ n) (remaining n S) M := by
    have key : ∀ v : Vertex ℓ n, ((if v.2.val + 1 = n ∧ v.1 ∈ S then 1 else 0) +
        Dimer.degree (ends ℓ n) M v = 1) ↔
        (Dimer.degree (ends ℓ n) M v = if v ∈ remaining n S then 1 else 0) := by
      intro v
      have hm : v ∈ remaining n S ↔ ¬ (v.2.val + 1 = n ∧ v.1 ∈ S) := Iff.rfl
      by_cases h : v.2.val + 1 = n ∧ v.1 ∈ S
      · rw [ite_eq_left h, ite_eq_right (hm.not.mpr (not_not.mpr h))]
        omega
      · rw [ite_eq_right h, ite_eq_left (hm.mpr h), zero_add]
    constructor
    · intro h v
      rw [← key, ← degree_cutDimers_union n hn S M v]
      exact h (v.1, ⟨v.2.val, by omega⟩) v.2.isLt
    · intro h v hv
      have h1 := degree_cutDimers_union n hn S M (v.1, ⟨v.2.val, hv⟩)
      have h2 := (key (v.1, ⟨v.2.val, hv⟩)).mpr (h _)
      exact h1.trans h2
  have hp : ∏ e ∈ M.map (lowerEdge n), weight ℓ (2 * n) a e = ∏ e ∈ M, weight ℓ n a e := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun e _ ↦ by rcases e with e | e <;> rfl
  refine ite_congr (propext (Iff.trans (forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_) hc))
    (fun _ ↦ hp) fun _ ↦ rfl
  rw [ite_eq_left (Set.mem_univ v)]
  rfl

/-- **The weight of a boundary configuration is `Z_n(S)²`.** -/
theorem boundaryWeight_eq (n : ℕ) (hn : 0 < n) (a : ℝ) (S : Set (ZMod (2 * ℓ))) :
    boundaryWeight n hn a S = cutPartition n a S ^ 2 := by
  have hU : cutDimers n hn S ⊆ (rowReflection (ℓ := ℓ) n a).crossing := fun e he ↦ by
    obtain ⟨x, -, rfl⟩ := mem_cutDimers.mp he
    exact Dimer.Reflection.mem_crossing _ |>.mpr ((rowReflection_θ_eq_iff n hn a _).mpr ⟨x, rfl⟩)
  have hw : ∏ e ∈ cutDimers n hn S, weight ℓ (2 * n) a e = 1 := by
    rw [cutDimers, Finset.prod_map]
    exact Finset.prod_const_one
  rw [boundaryWeight_eq_crossingPartition, Dimer.Reflection.crossingPartition_eq _ _ hU, hw,
    Set.preimage_univ, halfPartition_cutDimers, one_mul, sq]

/-- **The most probable boundary configuration** at the middle of a cylinder with `2 n` rows of the
square lattice has no dimers across the cut, and its probability is `Z_n(∅)² / Z_{2n}`. The
circumference `2 ℓ` is even, and either `n` is even or `2 a ^ ℓ ≥ 1`; the latter holds for equal
weights. -/
theorem isGreatest_boundaryProbability (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (h : Even n ∨ 1 ≤ 2 * a ^ ℓ) :
    IsGreatest (Set.range fun S : Set (ZMod (2 * ℓ)) ↦
      boundaryWeight n hn a S / cutPartition (ℓ := ℓ) (2 * n) a ∅)
      (cutPartition (ℓ := ℓ) n a ∅ ^ 2 / cutPartition (ℓ := ℓ) (2 * n) a ∅) := by
  refine ⟨⟨∅, by simp only [boundaryWeight_eq]⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h1 : cutPartition (ℓ := ℓ) n a S ≤ cutPartition (ℓ := ℓ) n a ∅ := by
    rcases h with ⟨m, hm⟩ | h
    · obtain rfl : n = 2 * m := by omega
      exact cutPartition_le_of_even m (by omega) ha S
    · exact cutPartition_le_of_weight n hn ha h S
  simp only [boundaryWeight_eq]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (cutPartition_nonneg n ha S) h1 2)
    (cutPartition_nonneg _ ha _)

/-! ### One row -/

omit [NeZero ℓ] in
theorem inl_add_one_mem_iff {M : Finset (Edge ℓ 1)}
    (hM : Dimer.IsCover (ends ℓ 1) (remaining 1 ∅) M) (x : ZMod (2 * ℓ)) :
    .inl (x + 1, 0) ∈ M ↔ .inl (x, 0) ∉ M := by
  have h := hM (x + 1, 0)
  rw [remaining_empty, ite_eq_left (Set.mem_univ _), Dimer.degree, Finset.card_eq_one] at h
  obtain ⟨e, he⟩ := h
  have hmem : ∀ e', e' ∈ M ∧ (x + 1, 0) ∈ ends ℓ 1 e' ↔ e' = e := fun e' ↦ by
    rw [← Finset.mem_filter (p := fun e' ↦ (x + 1, (0 : Fin 1)) ∈ ends ℓ 1 e'), he,
      Finset.mem_singleton]
  have h1 : (x + 1, (0 : Fin 1)) ∈ ends ℓ 1 (.inl (x, 0)) := ⟨rfl, Or.inr rfl⟩
  have h2 : (x + 1, (0 : Fin 1)) ∈ ends ℓ 1 (.inl (x + 1, 0)) := ⟨rfl, Or.inl rfl⟩
  have hne : (.inl (x + 1, 0) : Edge ℓ 1) ≠ .inl (x, 0) := fun h ↦ by
    have h3 : x + 1 = x := congrArg Prod.fst (Sum.inl.inj h)
    have h4 := congrArg parity h3
    rw [parity_add_one] at h4
    exact absurd h4 ((by decide : ∀ i : ZMod 2, i + 1 ≠ i) _)
  constructor
  · intro h3 h4
    exact hne (((hmem _).mp ⟨h3, h2⟩).trans ((hmem _).mp ⟨h4, h1⟩).symm)
  · intro h3
    have h4 := (hmem e).mpr rfl
    rcases e with e | e
    · have h5 : e.2 = 0 := Subsingleton.elim _ _
      rcases h4.2.2 with h6 | h6
      · have h7 : (x + 1, (0 : Fin 1)) = e := Prod.ext h6 h5.symm
        rw [h7]
        exact h4.1
      · have h7 : (x, (0 : Fin 1)) = e := Prod.ext (add_right_cancel h6) h5.symm
        rw [h7] at h3
        exact absurd h4.1 h3
    · exact e.2.elim0

/-- A covering of a single row consists of the bonds of one parity. -/
theorem eq_rowCover_of_isCover {M : Finset (Edge ℓ 1)}
    (hM : Dimer.IsCover (ends ℓ 1) (remaining 1 ∅) M) :
    M = rowCover 1 one_pos 0 ∨ M = rowCover 1 one_pos 1 := by
  have hd : ∀ i : ZMod 2, (i + 1 = 0 ↔ ¬ i = 0) ∧ (i + 1 = 1 ↔ ¬ i = 1) := by decide
  have key : ∀ j : ZMod 2, (∀ x : ZMod (2 * ℓ), .inl (x, 0) ∈ M ↔ parity x = j) →
      M = rowCover 1 one_pos j := by
    intro j h
    ext e
    rw [mem_rowCover]
    rcases e with e | e
    · have h5 : e.2 = 0 := Subsingleton.elim _ _
      have h6 : e = (e.1, 0) := Prod.ext rfl h5
      rw [h6, h]
      exact ⟨fun h7 ↦ ⟨e.1, h7, rfl⟩, fun ⟨x, hx, h7⟩ ↦
        (show x = e.1 from congrArg Prod.fst (Sum.inl.inj h7)) ▸ hx⟩
    · exact e.2.elim0
  have hx : ∀ x : ZMod (2 * ℓ), ((x.val : ℕ) : ZMod (2 * ℓ)) = x := ZMod.natCast_zmod_val
  by_cases h0 : .inl (0, 0) ∈ M
  · refine Or.inl (key 0 fun x ↦ ?_)
    rw [← hx x]
    induction x.val with
    | zero => simpa [parity] using h0
    | succ m ih => rw [Nat.cast_succ, inl_add_one_mem_iff hM, ih, parity_add_one, (hd _).1]
  · refine Or.inr (key 1 fun x ↦ ?_)
    rw [← hx x]
    induction x.val with
    | zero => simpa [parity] using h0
    | succ m ih => rw [Nat.cast_succ, inl_add_one_mem_iff hM, ih, parity_add_one, (hd _).2]

/-- A single row has the two coverings by the bonds of one parity. -/
theorem cutPartition_one_empty {a : ℝ} (ha : 0 ≤ a) : cutPartition (ℓ := ℓ) 1 a ∅ = 2 * a ^ ℓ := by
  refine le_antisymm ?_ ?_
  · rw [cutPartition, Dimer.partition, ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (t := {rowCover (ℓ := ℓ) 1 one_pos 0, rowCover 1 one_pos 1}) (fun M hM ↦ ?_)
      fun M _ _ ↦ Finset.prod_nonneg fun e _ ↦ weight_nonneg ha e).trans ?_
    · rw [Finset.mem_insert, Finset.mem_singleton]
      exact eq_rowCover_of_isCover (Finset.mem_filter.mp hM).2
    · rw [Finset.sum_pair (rowCover_zero_ne_one 1 one_pos), prod_rowCover, prod_rowCover, two_mul]
  · have h := two_mul_pow_le_partition_lastRow (ℓ := ℓ) 1 one_pos ha
    have h1 : lastRow ℓ 1 = remaining 1 ∅ := by
      rw [remaining_empty]
      exact Set.eq_univ_of_forall fun v ↦ by simp [lastRow]
    rwa [h1] at h

/-- Without its only row the cylinder has the empty covering. -/
theorem cutPartition_one_univ (a : ℝ) : cutPartition (ℓ := ℓ) 1 a Set.univ = 1 := by
  have h0 : remaining (ℓ := ℓ) 1 Set.univ = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv ↦ hv ⟨by omega, Set.mem_univ _⟩
  rw [cutPartition, Dimer.partition, h0, Finset.sum_eq_single ∅]
  · have h : Dimer.IsCover (ends ℓ 1) ∅ ∅ := fun v ↦ by
      rw [ite_eq_right (Set.notMem_empty v)]
      rfl
    rw [ite_eq_left h, Finset.prod_empty]
  · intro M _ hM
    refine ite_eq_right fun h ↦ hM (Finset.eq_empty_of_forall_notMem fun e he ↦ ?_)
    obtain ⟨v, hv⟩ := ends_nonempty 1 e
    exact Dimer.not_mem_ends_of_isCover h he hv
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The configuration without dimers across the cut is not always the most probable one**: for
one row in each half and `2 a ^ ℓ < 1`, for example `a = 1/3`, the configuration with all dimers
across the cut has a larger weight. -/
theorem cutPartition_one_empty_lt_univ {a : ℝ} (ha : 0 ≤ a) (h : 2 * a ^ ℓ < 1) :
    cutPartition (ℓ := ℓ) 1 a ∅ < cutPartition (ℓ := ℓ) 1 a Set.univ := by
  rwa [cutPartition_one_empty ha, cutPartition_one_univ]

end QuantumDimer

end LGT
