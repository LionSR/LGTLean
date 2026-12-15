/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterBoundary

/-!
# The counts of the Trotter bounds with classes of different sizes

The bounds of `LGTLean.Reduction.Digital.TrotterBoundary` assume that the `q` bond classes have
`#E/q` bonds each, and count the meeting pairs per bond: a bond with `n` later classes meets at
most `2n` bonds of later classes. On the open chain `{0, …, L - 1}` with `L` even, the lattice of
arXiv:1804.02082 (line 587) for `d = 1`, the two classes of line 401 have `L/2` and `L/2 - 1`
links, and with the larger class first the per-bond count gives `L` meeting pairs against
`𝒩_links = L - 1`.

Counting the pairs themselves removes the balance hypothesis. Two meeting bonds of different
classes form one pair whatever the order of the classes, and a bond meets at most `2(q - 1)` bonds
of other classes, so the meeting pairs `l`, `l'` with `cls l < cls l'` number at most
`#E (q - 1)` for any sizes of the classes
(`LGT.IsMatchingSplittingLE.sum_card_meet_lt_le`). A pair contributes at most `2n + 1` triples of
three bonds, `n` the number of classes after that of its first bond; for `q ≤ 2` this is at most
`3`, and the count of the triples is at most `3 #E (q - 1)`, the per-link form
`2 #E (q - 1)((2q - 1)/3 + 1/2)` of arXiv:1804.02082, lines 1171–1180, at `q = 2`.

* First order (`LGT.GaugeSystem.KogutSusskind.sum_card_meet_lt_le_of_isMatchingSplittingLE`): the
  meeting pairs of bonds in different classes number at most `#E (q - 1)`, for classes of any
  sizes in any order.
* Second order
  (`LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_le_two`): for
  at most two classes, of any sizes in any order, the bound of
  `nestedCommutatorSum_vanishingNestedWeight_le`.

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `firstordertrott`
(lines 567–573), `secondordertrott` (lines 579–586), `𝒩_links` (line 587) and Appendix
`App:error` (lines 1099–1182).

## Main results

* `LGT.IsMatchingSplittingLE.card_meet_ne_le` — a bond meets at most `2(q - 1)` bonds of other
  classes.
* `LGT.IsMatchingSplittingLE.sum_card_meet_lt_le` — the meeting pairs in different classes number
  at most `#E (q - 1)`.
* `LGT.GaugeSystem.KogutSusskind.sum_card_meet_lt_le_of_isMatchingSplittingLE` — the first-order
  count, bounded with no condition on the classes.
* `LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_le_two` — the
  second-order count, bounded for at most two classes.
* `LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le_of_or` — the
  second-order count, bounded for classes of equal size or at most two classes.
-/

open Finset

namespace LGT

namespace IsMatchingSplittingLE

variable {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} {ends : E → Finset V}
  {cls : E → Fin q} (h : IsMatchingSplittingLE ends cls)
include h

/-- **A bond meets at most `2(q - 1)` bonds of other classes**: at each of its two end points at
most one bond of each other class. arXiv:1804.02082, line 1120. -/
theorem card_meet_ne_le (l : E) :
    ((univ.filter fun l' ↦ cls l ≠ cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤
      2 * (q - 1) := by
  classical
  have e := h.sum_not_disjoint_le (ends l) (g := fun k ↦ if cls l ≠ k then 1 else 0)
    fun k ↦ by split_ifs <;> norm_num
  simp only [Finset.sum_boole, Finset.filter_filter, h.card_ends] at e
  have hq : ((univ.filter fun k ↦ cls l ≠ k).card : ℝ) = q - 1 := by
    rw [Finset.filter_ne, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.cast_sub (Fin.pos (cls l))]
    push_cast
    ring
  rw [hq] at e
  push_cast at e
  refine le_of_eq_of_le ?_ e
  congr 2
  ext l'
  simp [and_comm]

/-- **The meeting pairs of bonds in different classes number at most `#E (q - 1)`**, for classes
of any sizes: a pair of meeting bonds in different classes is counted once, from the bond of the
earlier class, and a bond meets at most `2(q - 1)` bonds of other classes. The count of the
gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of arXiv:1804.02082, line 1120. -/
theorem sum_card_meet_lt_le :
    ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤
      Fintype.card E * (q - 1) := by
  classical
  have hsym : ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card :
      ℝ) =
      ∑ l, ((univ.filter fun l' ↦ cls l' < cls l ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by simp [disjoint_comm]
  have hadd : ∀ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card :
      ℝ) + ((univ.filter fun l' ↦ cls l' < cls l ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) =
      ((univ.filter fun l' ↦ cls l ≠ cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) := by
    intro l
    simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rcases lt_trichotomy (cls l) (cls l') with hlt | heq | hgt
    · simp [hlt, hlt.ne, not_lt_of_gt hlt]
    · simp [heq]
    · simp [hgt, hgt.ne', not_lt_of_gt hgt]
  have hle := Finset.sum_le_sum fun l (_ : l ∈ univ) ↦ h.card_meet_ne_le l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_congr rfl fun l _ ↦ hadd l,
    Finset.sum_add_distrib, ← hsym] at hle
  linarith

end IsMatchingSplittingLE

end LGT

namespace LGT.GaugeSystem.KogutSusskind

/-! ### The count with classes of different sizes -/

section Count

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype H] (grp : H → E) [DecidableEq E]
  [Fintype V] [Fintype P] [Fintype E] {q : ℕ} (cls : E → Fin q) {β ε M lam d : ℝ}

set_option quotPrecheck false in
/-- The weighted count of `TermsInteract` with the weights `vanishingNestedWeight`, written as a
sum over the first term. -/
local notation "𝒩" => ProductFormula.nestedCommutatorSumAt (splitGroup cls) (K.TermsInteract grp)
  (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
  (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp) β ε M lam d)

/-- **The triples of three bonds, per meeting pair**: for a bond of the class `k` and
`n = #{j | k < j}` later classes, the triples `[[h_l, h_{l'}], h_{l''}]` with `l''` at a far end
point contribute at most `2n + 1` for each bond `l'` of a later class meeting `l`
(`IsMatchingSplittingLE.card_far_le`). arXiv:1804.02082, lines 1171–1180. -/
theorem nestedCommutatorSumAt_bond_vanishing_le_card_meet (hlam : 0 ≤ lam) (hd : 0 ≤ d)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (l : E) :
    𝒩 (.inr (.inr (.inr l))) ≤
      ((univ.filter fun l' ↦ cls l < cls l' ∧
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) *
        (2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) + 1) * lam ^ 3 * d := by
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inr, Sum.elim_inl, not_lt_zero,
    termsInteract_bond_inl, and_self, filter_false, termsInteract_inl_inl, false_or, false_and,
    sum_empty, Order.lt_one_iff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
    termsInteract_bond_link, hbl, mem_singleton, termsInteract_inl_link, add_zero,
    Order.lt_two_iff, Nat.reduceLeDiff, termsInteract_bond_vertex, termsInteract_inl_vertex,
    or_false, add_lt_add_iff_right, termsInteract_bond_bond, disjoint_singleton_left,
    Decidable.not_not, termsInteract_inl_bond, zero_add, Fin.ext_iff, Nat.right_eq_add,
    one_ne_zero, Nat.add_right_cancel_iff, termsInteract_link_inl, termsInteract_link_link,
    termsInteract_link_vertex, termsInteract_link_bond, termsInteract_vertex_inl, or_self,
    termsInteract_vertex_link, termsInteract_vertex_vertex, termsInteract_vertex_bond,
    vanishingNestedWeight_bond_bond_bond]
  simp only [← Fin.lt_def, ← Fin.ext_iff, hm.not_disjoint_or_eq_iff]
  set ends := K.bondVertices grp
  have key : ∀ (l' : E) (C : E → Prop) [DecidablePred C],
      ∑ c with C c ∧ (¬Disjoint (ends l) (ends c) ∨ ¬Disjoint (ends l') (ends c)),
        (if Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l) then 0
          else lam ^ 3 * d) =
      ((univ.filter fun c ↦ C c ∧
        ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))).card :
          ℝ) * (lam ^ 3 * d) := by
    intro l' C _
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_filter]
    congr 3
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, not_disjoint_or_of_not_disjoint_sdiff h.2⟩, h.2⟩⟩
  have h0 : 0 ≤ lam ^ 3 * d := by positivity
  set n := ((univ.filter fun k ↦ cls l < k).card : ℝ)
  refine (Finset.sum_le_sum (g := fun _ ↦ (2 * n + 1) * (lam ^ 3 * d)) fun l' hl' ↦ ?_).trans
    (le_of_eq ?_)
  · obtain ⟨_, hll'⟩ := (Finset.mem_filter.mp hl').2
    rw [key, key]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (hm.card_far_le hll') h0)
  · rw [Finset.sum_const, nsmul_eq_mul]
    ring

/-- **The weighted count of the nonvanishing nested commutators for at most two classes.**
Let every plaquette have four links, every link lie in at most `ρ` plaquette terms, the bonds be
the links, and their `q ≤ 2` classes be matchings (`IsMatchingSplittingLE`) of any sizes, as for
the two classes of arXiv:1804.02082 (line 401) on the open chain `{0, …, L - 1}` (`d = 1`), and
let the weights be nonnegative. Then the count of `TermsInteract` with the weights
`vanishingNestedWeight` is at most the bound of `nestedCommutatorSum_vanishingNestedWeight_le`,
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`: a meeting pair of
bonds carries at most three triples of three bonds, and there are at most `#E (q - 1)` such
pairs. `secondordertrott` (lines 579–586), counted in lines 1157–1182. -/
theorem nestedCommutatorSum_vanishingNestedWeight_le_of_le_two (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hd : 0 ≤ d) (hlinks : ∀ p, (K.plaquette p).2.links.card = 4)
    {ρ : ℕ} (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (hq : q ≤ 2) :
    ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
        (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
        (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp)
          β ε M lam d) ≤
      Fintype.card P * (64 * β * ε ^ 2 + 16 * β * ε * lam * d + 8 * ρ * β ^ 2 * ε) +
        Fintype.card E * (4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
          2 * ε ^ 2 * lam * d) +
        2 * Fintype.card E * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) +
        2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
  rw [ProductFormula.nestedCommutatorSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have h1 : ∑ p, 𝒩 (.inl p) ≤
      Fintype.card P * (4 * (16 * β * ε ^ 2 + 4 * β * ε * lam * d + 2 * ρ * β ^ 2 * ε)) :=
    (Finset.sum_le_sum fun p _ ↦ nestedCommutatorSumAt_inl_vanishing_le K grp cls hβ hε hlinks
      hdeg hbl p).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h2 : ∑ e, 𝒩 (.inr (.inl e)) ≤ Fintype.card E * (4 * ε * M * lam * d +
      4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 + 2 * ε ^ 2 * lam * d) :=
    (Finset.sum_le_sum fun e _ ↦ nestedCommutatorSumAt_link_le K grp cls hε hbl hm e).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h3 : ∑ v, 𝒩 (.inr (.inr (.inl v))) ≤
      2 * Fintype.card E * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) := by
    refine (Finset.sum_le_sum fun v _ ↦
      nestedCommutatorSumAt_vertex_le K grp cls hM hd hbl hm v).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    have := hm.sum_vertex_sum_star fun _ ↦ (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
    exact this
  have h4 : ∑ l, 𝒩 (.inr (.inr (.inr l))) ≤
      2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
    have h0 : 0 ≤ lam ^ 3 * d := by positivity
    have hn : ∀ l, 2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) + 1 ≤ 3 := by
      intro l
      have : (univ.filter fun k ↦ cls l < k).card ≤ 1 := by
        refine (Finset.card_le_card (t := univ.erase (cls l)) fun k hk ↦
          mem_erase.mpr ⟨(mem_filter.mp hk).2.ne', mem_univ _⟩).trans ?_
        rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      have : ((univ.filter fun k ↦ cls l < k).card : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    have hpairs := hm.sum_card_meet_lt_le
    calc ∑ l, 𝒩 (.inr (.inr (.inr l)))
        ≤ ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧
            ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) *
              3 * (lam ^ 3 * d) := by
          refine Finset.sum_le_sum fun l _ ↦
            (nestedCommutatorSumAt_bond_vanishing_le_card_meet K grp cls hlam hd hbl hm l).trans ?_
          rw [mul_assoc _ (lam ^ 3) d, mul_assoc _ 3 (lam ^ 3 * d), mul_assoc _ (_ + 1)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hn l) h0)
            (Nat.cast_nonneg _)
      _ = 3 * (lam ^ 3 * d) * ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧
            ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 3 * (lam ^ 3 * d) * (Fintype.card E * (q - 1)) :=
          mul_le_mul_of_nonneg_left hpairs (by positivity)
      _ ≤ _ := by
          interval_cases q
          · have : IsEmpty E := ⟨fun l ↦ (cls l).elim0⟩
            simp
          · norm_num
          · exact le_of_eq (by norm_num; ring)
  linarith

/-- **The weighted count of the nonvanishing nested commutators, for classes of equal size or at
most two classes**: the bound of `nestedCommutatorSum_vanishingNestedWeight_le` holds if the `q`
classes have `#E/q` bonds each or if `q ≤ 2`. On the open hypercubic lattice of
arXiv:1804.02082 (line 587) the first holds for `d ≥ 2` and the second for `d ≤ 1`.
`secondordertrott` (lines 579–586), counted in lines 1157–1182. -/
theorem nestedCommutatorSum_vanishingNestedWeight_le_of_or (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hd : 0 ≤ d) (hlinks : ∀ p, (K.plaquette p).2.links.card = 4)
    {ρ : ℕ} (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (hq : (∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) ∨ q ≤ 2) :
    ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
        (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
        (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp)
          β ε M lam d) ≤
      Fintype.card P * (64 * β * ε ^ 2 + 16 * β * ε * lam * d + 8 * ρ * β ^ 2 * ε) +
        Fintype.card E * (4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
          2 * ε ^ 2 * lam * d) +
        2 * Fintype.card E * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) +
        2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d :=
  hq.elim (nestedCommutatorSum_vanishingNestedWeight_le K grp cls hβ hε hM hlam hd hlinks hdeg
    hbl hm) (nestedCommutatorSum_vanishingNestedWeight_le_of_le_two K grp cls hβ hε hM hlam hd
    hlinks hdeg hbl hm)

end Count

/-- **The meeting pairs of bonds in different classes, bounded, for classes of any sizes**: for
classes that are matchings, the pairs of meeting bonds `l`, `l'` with `cls l < cls l'` number at
most `#E (q - 1)`, the count of the gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of
arXiv:1804.02082, line 1120, with no condition on the sizes or the order of the classes. -/
theorem sum_card_meet_lt_le_of_isMatchingSplittingLE {𝕜 : Type*} [CommRing 𝕜] {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} {Λ : Lattice V E}
    {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)]
    [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*} (K : S.KogutSusskind P H) [LinearOrder V]
    [Fintype H] (grp : H → E) [DecidableEq E] [Fintype E] {q : ℕ} (cls : E → Fin q)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls) :
    ∑ i, ∑ j with i < j, ∑ l with cls l = i,
      ((univ.filter fun l' ↦ cls l' = j ∧
        (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
          ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ) ≤
      Fintype.card E * (q - 1) := by
  simp only [hbl, Finset.disjoint_singleton, not_not, hm.not_disjoint_or_eq_iff]
  calc _ = ∑ i, ∑ l with cls l = i, ∑ j with cls l < j, ((univ.filter fun l' ↦ cls l' = j ∧
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
    _ = ∑ l, ∑ j with cls l < j, ((univ.filter fun l' ↦ cls l' = j ∧
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) :=
        Finset.sum_fiberwise _ _ _
    _ = ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.card_eq_sum_card_fiberwise (f := cls)
          (t := univ.filter fun j ↦ cls l < j) fun l' hl' ↦ by
            simpa using (Finset.mem_filter.mp hl').2.1]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.filter_filter]
        congr 2
        ext l'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨⟨by simpa using (Finset.mem_filter.mp ‹_›).2, h⟩, rfl⟩
        · rintro ⟨⟨_, h⟩, rfl⟩
          exact ⟨rfl, h⟩
    _ ≤ _ := hm.sum_card_meet_lt_le

end LGT.GaugeSystem.KogutSusskind
