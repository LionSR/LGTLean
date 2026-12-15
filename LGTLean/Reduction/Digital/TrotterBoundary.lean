/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterVanishing

/-!
# The counts of the Trotter bounds on a lattice with boundary

The counts of `LGTLean.Reduction.Digital.TrotterCubic` and
`LGTLean.Reduction.Digital.TrotterVanishing` are exact on a lattice whose bond classes are
perfect matchings and whose links lie in the same number of plaquette terms, as on the periodic
hypercubic lattice. With open boundary conditions, the lattice of arXiv:1804.02082 with
`𝒩_links = d (L - 1) L^{d-1}` links (line 587), a vertex on the boundary is an end point of no
bond of some classes and a link on the boundary lies in fewer plaquettes. This file bounds the
counts on such lattices: the bond classes are matchings, every vertex an end point of at most
one bond of each class (`LGT.IsMatchingSplittingLE`), the links lie in at most `ρ` plaquette
terms, and the classes have the same number of bonds. Then the weighted count of the nested
commutators with the weights `KogutSusskind.vanishingNestedWeight` is at most
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`
(`KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le`), and the meeting pairs of bonds
in different classes number at most `#E (q - 1)` (`KogutSusskind.sum_card_meet_lt_le`).

The terms of the mass and of three bonds are counted per bond rather than per vertex: a mass
term meets the bonds at its vertex, and the count `#V q` of pairs of a vertex and a bond at it
on the periodic lattice is `2 #E` in general. On the periodic hypercubic lattice
(`#V q = 2 #E`) these bounds are the closed forms of `TrotterVanishing` and `TrotterCubic`;
every term is a number of links times a coefficient, as in `secondordertrott` and
`firstordertrott` (lines 567–586), which express the bounds through `𝒩_links` alone.

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `firstordertrott`
(lines 567–573), `secondordertrott` (lines 579–586), `𝒩_links` (line 587) and Appendix
`App:error` (lines 1099–1182).

## Main definitions

* `LGT.IsMatchingSplittingLE` — classes of bonds that are matchings, not necessarily perfect.

## Main results

* `LGT.IsMatchingSplittingLE.card_meet_le`, `LGT.IsMatchingSplittingLE.card_meet_lt_le`,
  `LGT.IsMatchingSplittingLE.card_far_le` — the counts of meeting bonds, bounded.
* `LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le` — the
  second-order count, bounded.
* `LGT.GaugeSystem.KogutSusskind.sum_card_meet_lt_le` — the first-order count of meeting pairs,
  bounded.
-/

open Finset

namespace LGT

/-! ### Bonds split into matchings -/

/-- **A splitting of the bonds into matchings**: every bond `l` has two end points `ends l`,
different bonds have different end points, three pairwise meeting bonds share an end point, and
every vertex is an end point of at most one bond of each class. On the hypercubic lattice with
open boundary conditions the `2d` classes of arXiv:1804.02082 (the links of one direction
starting at even or at odd vertices, line 401 and `Trott`, line 560) have these properties; a
vertex on the boundary is an end point of no bond of some classes. -/
structure IsMatchingSplittingLE {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
    (ends : E → Finset V) (cls : E → Fin q) : Prop where
  /-- Every bond has two end points. -/
  card_ends : ∀ l, (ends l).card = 2
  /-- Different bonds have different end points. -/
  ends_injective : Function.Injective ends
  /-- Three pairwise meeting bonds have a common end point. -/
  triangle : ∀ l l' l'', ¬Disjoint (ends l) (ends l') → ¬Disjoint (ends l) (ends l'') →
    ¬Disjoint (ends l') (ends l'') → (ends l ∩ ends l' ∩ ends l'').Nonempty
  /-- Every vertex is an end point of at most one bond of each class. -/
  star_le : ∀ v k, (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card ≤ 1

/-- Perfect matchings are matchings. arXiv:1804.02082, `Trott` (line 560). -/
theorem IsMatchingSplitting.toLE {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
    {ends : E → Finset V} {cls : E → Fin q} (h : IsMatchingSplitting ends cls) :
    IsMatchingSplittingLE ends cls where
  card_ends := h.card_ends
  ends_injective := h.ends_injective
  triangle := h.triangle
  star_le v k := (h.star v k).le

/-- **Classes of equal size**: if each of the `q` classes has `#E/q` bonds, then
`q Σ_l g(cls l) = #E Σ_k g(k)`. The factor `𝒩_links/(2d)` of the bonds of one gauge–matter part
in arXiv:1804.02082, lines 1120 and 1171. -/
theorem sum_comp_eq_of_card_fiber {E : Type*} [Fintype E] {q : ℕ} {cls : E → Fin q}
    (hbal : ∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) (g : Fin q → ℝ) :
    q * ∑ l, g (cls l) = Fintype.card E * ∑ k, g k := by
  rw [← Finset.sum_fiberwise _ cls, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, ← hbal k]
  push_cast
  ring

/-- **Classes of equal size, divided**: if each of the `q` classes has `#E/q` bonds and
`Σ_k g(k) = q c`, then `Σ_l g(cls l) = #E c`. arXiv:1804.02082, lines 1120 and 1171–1180. -/
theorem sum_comp_eq_of_card_fiber_of_sum_eq {E : Type*} [Fintype E] {q : ℕ} {cls : E → Fin q}
    (hbal : ∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) {g : Fin q → ℝ}
    {c : ℝ} (hg : ∑ k, g k = q * c) : ∑ l, g (cls l) = Fintype.card E * c := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : IsEmpty E := ⟨fun l ↦ (cls l).elim0⟩
    simp
  · have h := sum_comp_eq_of_card_fiber hbal g
    rw [hg, mul_left_comm] at h
    exact mul_left_cancel₀ (by positivity) h

namespace IsMatchingSplittingLE

variable {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} {ends : E → Finset V}
  {cls : E → Fin q} (h : IsMatchingSplittingLE ends cls)
include h

/-- **The classes at a vertex, bounded**: for `g ≥ 0`, summing `g` of the class over the bonds at
a vertex gives at most its sum over all classes. arXiv:1804.02082, line 1163. -/
theorem sum_star_le (v : V) {g : Fin q → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ l with v ∈ ends l, g (cls l) ≤ ∑ k, g k := by
  rw [← Finset.sum_fiberwise _ cls]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2], Finset.sum_const,
    Finset.filter_filter, nsmul_eq_mul]
  exact mul_le_of_le_one_left (hg k) (by exact_mod_cast h.star_le v k)

/-- **The bonds meeting a set of vertices**: for `g ≥ 0`, the bonds with an end point in `s`
carry at most `#s Σ_k g(k)`. arXiv:1804.02082, lines 1161–1171. -/
theorem sum_not_disjoint_le (s : Finset V) {g : Fin q → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ c with ¬Disjoint s (ends c), g (cls c) ≤ s.card * ∑ k, g k := by
  calc ∑ c with ¬Disjoint s (ends c), g (cls c)
      ≤ ∑ c, ((s ∩ ends c).card : ℝ) * g (cls c) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        by_cases hc : Disjoint s (ends c)
        · rw [ite_eq_right (not_not.mpr hc)]
          exact mul_nonneg (Nat.cast_nonneg _) (hg _)
        · rw [ite_eq_left hc]
          have : (1 : ℝ) ≤ (s ∩ ends c).card := by
            exact_mod_cast Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hc)
          exact le_mul_of_one_le_left (hg _) this
    _ = ∑ w ∈ s, ∑ c with w ∈ ends c, g (cls c) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _w ∈ s, ∑ k, g k := Finset.sum_le_sum fun w _ ↦ h.sum_star_le w hg
    _ = s.card * ∑ k, g k := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The bonds meeting a bond, bounded**: for `g ≥ 0`,
`Σ_{l' meets l} g(cls l') + g(cls l) ≤ 2 Σ_k g(k)`, the bond `l` lying at both of its end points.
arXiv:1804.02082, line 1161. -/
theorem sum_meet_add_le (l : E) {g : Fin q → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ l' with ¬Disjoint (ends l) (ends l'), g (cls l') + g (cls l) ≤ 2 * ∑ k, g k := by
  classical
  obtain ⟨x, y, _, e⟩ := Finset.card_eq_two.mp (h.card_ends l)
  set A := univ.filter fun l' ↦ x ∈ ends l'
  set B := univ.filter fun l' ↦ y ∈ ends l'
  have hu : (univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')) = A ∪ B := by
    ext l'
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left, not_and_or, not_not]
  have hl : l ∈ A ∩ B := by simp [A, B, e]
  have hi : g (cls l) ≤ ∑ c ∈ A ∩ B, g (cls c) :=
    Finset.single_le_sum (f := fun c ↦ g (cls c)) (fun c _ ↦ hg _) hl
  have hA : ∑ c ∈ A, g (cls c) ≤ ∑ k, g k := h.sum_star_le x hg
  have hB : ∑ c ∈ B, g (cls c) ≤ ∑ k, g k := h.sum_star_le y hg
  rw [hu]
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun c ↦ g (cls c))
  linarith

/-- **Every bond meets at most `2q - 1` bonds**, itself included.
The factor `2(2d - 1) + 1` of arXiv:1804.02082, line 1161. -/
theorem card_meet_le (l : E) :
    ((univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤ 2 * q - 1 := by
  have e := h.sum_meet_add_le l (g := fun _ ↦ 1) fun _ ↦ zero_le_one
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at e
  linarith

/-- **A bond meets at most `2 n` bonds of later classes**, with `n` the number of later classes.
arXiv:1804.02082, line 1120. -/
theorem card_meet_lt_le (l : E) :
    ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤
      2 * (univ.filter fun k ↦ cls l < k).card := by
  classical
  have e := h.sum_not_disjoint_le (ends l) (g := fun k ↦ if cls l < k then 1 else 0)
    fun k ↦ by split_ifs <;> norm_num
  simp only [Finset.sum_boole, Finset.filter_filter, h.card_ends] at e
  push_cast at e
  refine le_of_eq_of_le ?_ e
  congr 2
  ext l'
  simp [and_comm]

/-- **The third bonds of a triple of bonds with a nonvanishing nested commutator, bounded**: for
meeting bonds `l`, `l'` with `cls l < cls l'`, the bonds with an end point in `l \ l'` or
`l' \ l` in later classes, plus half those in the class of `l`, number at most `2n + 1`, with `n`
the number of classes after that of `l`: at most `n` later bonds and one bond of the class of `l`
at each of the two far end points. arXiv:1804.02082, lines 1171–1180. -/
theorem card_far_le {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) :
    ((univ.filter fun c ↦ cls l < cls c ∧
        ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))).card :
          ℝ) +
      ((univ.filter fun c ↦ cls c = cls l ∧
        ¬(Disjoint (ends c) (ends l \ ends l') ∧
          Disjoint (ends c) (ends l' \ ends l))).card : ℝ) / 2 ≤
      2 * (univ.filter fun k ↦ cls l < k).card + 1 := by
  classical
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp hll'
  set s := (ends l \ ends l') ∪ (ends l' \ ends l)
  have hs : s.card ≤ 2 := by
    have h₁ : (ends l \ ends l').card ≤ 1 := by
      have := Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl (ends l))
        (Finset.singleton_subset_iff.mpr hu'))
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu, h.card_ends] at this
      exact this
    have h₂ : (ends l' \ ends l).card ≤ 1 := by
      have := Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl (ends l'))
        (Finset.singleton_subset_iff.mpr hu))
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu', h.card_ends] at this
      exact this
    exact (Finset.card_union_le _ _).trans (by omega)
  have hiff : ∀ c, ¬(Disjoint (ends c) (ends l \ ends l') ∧
      Disjoint (ends c) (ends l' \ ends l)) ↔ ¬Disjoint s (ends c) := fun c ↦ by
    rw [Finset.disjoint_union_left, disjoint_comm (a := ends l \ ends l'),
      disjoint_comm (a := ends l' \ ends l)]
  have e := h.sum_not_disjoint_le s (g := fun k ↦
    (if cls l < k then 1 else 0) + (if k = cls l then 1 else 0) / 2)
    fun k ↦ by split_ifs <;> norm_num
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_boole, Finset.filter_filter,
    Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton] at e
  have h1 : (univ.filter fun c ↦ cls l < cls c ∧
      ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))) =
      univ.filter fun c ↦ ¬Disjoint s (ends c) ∧ cls l < cls c := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]; tauto
  have h2 : (univ.filter fun c ↦ cls c = cls l ∧
      ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))) =
      univ.filter fun c ↦ ¬Disjoint s (ends c) ∧ cls c = cls l := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]; tauto
  rw [h1, h2]
  have hs' : (s.card : ℝ) ≤ 2 := by exact_mod_cast hs
  have hn : (0 : ℝ) ≤ (univ.filter fun k ↦ cls l < k).card := Nat.cast_nonneg _
  push_cast at e
  nlinarith

/-- A bond meets itself. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_self (l : E) : ¬Disjoint (ends l) (ends l) := by
  rw [Finset.disjoint_self_iff_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty, ← Finset.card_pos,
    h.card_ends]
  norm_num

/-- Meeting a bond or being it is meeting it. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_or_eq_iff (l c : E) :
    (¬Disjoint (ends l) (ends c) ∨ l = c) ↔ ¬Disjoint (ends l) (ends c) :=
  or_iff_left_of_imp fun hc ↦ hc ▸ h.not_disjoint_self l

/-- **Double counting of the end points**: `Σ_v Σ_{l ∋ v} f(l) = 2 Σ_l f(l)`, every bond having
two end points. arXiv:1804.02082, lines 1163–1164. -/
theorem sum_vertex_sum_star [Fintype V] (f : E → ℝ) :
    ∑ v, ∑ l with v ∈ ends l, f l = 2 * ∑ l, f l := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    h.card_ends, nsmul_eq_mul]
  norm_num

end IsMatchingSplittingLE

end LGT

namespace LGT.GaugeSystem.KogutSusskind

/-! ### The count on a lattice with boundary -/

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

/-- **The triples starting with a plaquette, bounded**: for a plaquette with four links, each in
at most `ρ` plaquette terms, the triples `[[B_p, E_e], E_{e'}]`, `[[B_p, E_e], h_e]` and
`[[B_p, E_e], B_{p'}]` with `e` on `p'` contribute at most
`4 (16 β ε² + 4 β ε λ d_U + 2 ρ β² ε)`. arXiv:1804.02082, lines 1159–1160. -/
theorem nestedCommutatorSumAt_inl_vanishing_le (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4)
    {ρ : ℕ} (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (p : P) :
    𝒩 (.inl p) ≤ 4 * (16 * β * ε ^ 2 + 4 * β * ε * lam * d + 2 * ρ * β ^ 2 * ε) := by
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inl, lt_self_iff_false, termsInteract_inl_inl,
    false_and, filter_false, sum_empty, Sum.elim_inr, Order.lt_one_iff, termsInteract_inl_link,
    true_and, zero_add, Order.lt_two_iff, zero_le, termsInteract_inl_vertex, or_self, and_false,
    add_zero, lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true, termsInteract_inl_bond,
    Fin.ext_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_self, Nat.add_eq_zero_iff, subset_univ,
    filter_mem_eq_of_subset, termsInteract_link_inl, vanishingNestedWeight_inl_link_inl,
    sum_const, card_empty, termsInteract_link_link, vanishingNestedWeight_inl_link_link,
    nsmul_eq_mul, termsInteract_link_vertex, termsInteract_link_bond, hbl, mem_singleton,
    false_or, vanishingNestedWeight_inl_link_bond, termsInteract_vertex_inl, or_false,
    termsInteract_vertex_link, termsInteract_vertex_vertex, termsInteract_vertex_bond,
    termsInteract_bond_inl, termsInteract_bond_link, termsInteract_bond_vertex,
    termsInteract_bond_bond, disjoint_singleton_left, Decidable.not_not]
  refine (Finset.sum_le_sum (g := fun _ ↦ 4 * (4 * β * ε * ε) + 4 * β * ε * (lam * d) +
    ρ * (4 * β * ε * β) / 2) fun e he ↦ ?_).trans_eq ?_
  · rw [Finset.filter_congr (q := (· ∈ (K.plaquette p).2.links)) fun e' _ ↦
      or_iff_left_of_imp fun (h : e = e') ↦ h ▸ he, ← Finset.sum_filter, Finset.filter_filter,
      Finset.filter_congr (q := fun p' ↦ e ∈ (K.plaquette p').2.links) fun p' _ ↦
        and_iff_right_of_imp fun h ↦ Or.inr h]
    have : ((univ.filter fun p' ↦ e ∈ (K.plaquette p').2.links).card : ℝ) ≤ ρ := by
      exact_mod_cast hdeg e
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hlinks, Finset.filter_eq,
      Finset.mem_univ, ite_true, Finset.card_singleton, Nat.cast_one, one_mul, Nat.cast_ofNat,
      add_le_add_iff_left, Finset.sum_const, nsmul_eq_mul, Nat.cast_zero, zero_mul, add_zero]
    gcongr
  · rw [Finset.sum_const, hlinks, nsmul_eq_mul]
    push_cast
    ring

/-- The weighted count with the weights `sharpNestedWeight`, as a sum over the first term. -/
local notation "𝒩ₛ" => ProductFormula.nestedCommutatorSumAt (splitGroup cls)
  (K.TermsInteract grp) (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
  (sharpNestedWeight β ε M lam d)

/-- **The triples starting with an electric term, bounded**: for a link whose bond meets at most
`2q - 1` bonds, the triples `[[E_e, h_e], M_v]`, `[[E_e, h_e], h_{l'}]` and `[[E_e, h_e], E_e]`
contribute at most `4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U`.
arXiv:1804.02082, lines 1161–1162. -/
theorem nestedCommutatorSumAt_link_le (hε : 0 ≤ ε) (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplittingLE (K.bondVertices grp) cls) (e : E) :
    𝒩 (.inr (.inl e)) ≤ 4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
      2 * ε ^ 2 * lam * d := by
  rw [ProductFormula.nestedCommutatorSumAt_congr _ _ _
    (vanishingNestedWeight_of_link_or_vertex _ _ β ε M lam d (Or.inl ⟨e, rfl⟩))]
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inr, Sum.elim_inl, not_lt_zero,
    termsInteract_link_inl, false_and, filter_false, termsInteract_inl_inl, sum_empty,
    lt_self_iff_false, termsInteract_link_link, termsInteract_inl_link, add_zero,
    Order.lt_two_iff, Std.le_refl, termsInteract_link_vertex, termsInteract_inl_vertex, or_self,
    and_false, lt_add_iff_pos_left, add_pos_iff, zero_le, or_true, termsInteract_link_bond, hbl,
    mem_singleton, termsInteract_inl_bond, or_false, true_and, filter_eq, mem_univ, ↓reduceIte,
    sum_singleton, zero_add, Fin.ext_iff, zero_ne_one, OfNat.ofNat_ne_one, and_self,
    Nat.reduceEqDiff, termsInteract_vertex_inl, termsInteract_vertex_link,
    termsInteract_vertex_vertex, false_or, termsInteract_vertex_bond, termsInteract_bond_inl,
    termsInteract_bond_link, sharpNestedWeight_link_bond_link, sum_const, card_empty,
    termsInteract_bond_vertex, subset_univ, filter_mem_eq_of_subset,
    sharpNestedWeight_link_bond_vertex, nsmul_eq_mul, termsInteract_bond_bond,
    disjoint_singleton_left, Decidable.not_not, sharpNestedWeight_link_bond_bond]
  rw [Finset.filter_congr (q := fun l' ↦ ¬Disjoint (K.bondVertices grp e)
      (K.bondVertices grp l')) fun l' _ ↦ ⟨by rintro (rfl | h | rfl) <;>
        first | exact hm.not_disjoint_self _ | exact h, fun h ↦ Or.inr (Or.inl h)⟩,
    Finset.filter_congr (q := (e = ·)) fun l' _ ↦ ⟨by rintro (h | h) <;> [exact h; exact h.symm],
      Or.inl⟩]
  simp only [Finset.filter_eq, Finset.mem_univ, ite_true, Finset.card_singleton, hm.card_ends]
  have hc := hm.card_meet_le e
  have h0 : 0 ≤ 4 * ε * (lam * d) * (lam * d) := by
    rw [mul_assoc]
    exact mul_nonneg (by linarith) (mul_self_nonneg _)
  push_cast
  nlinarith

/-- **The triples starting with a mass term, bounded**: for every bond at a vertex, meeting at
most `2q - 1` bonds, the triples `[[M_v, h_l], h_{l'}]` and `[[M_v, h_l], M_w]` contribute at most
`2q M λ² d_U + M² λ d_U`. arXiv:1804.02082, lines 1163–1164. -/
theorem nestedCommutatorSumAt_vertex_le (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (v : V) :
    𝒩 (.inr (.inr (.inl v))) ≤ (univ.filter fun l ↦ v ∈ K.bondVertices grp l).card *
      (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) := by
  rw [ProductFormula.nestedCommutatorSumAt_congr _ _ _
    (vanishingNestedWeight_of_link_or_vertex _ _ β ε M lam d (Or.inr ⟨v, rfl⟩))]
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inr, Sum.elim_inl, not_lt_zero,
    termsInteract_vertex_inl, and_self, filter_false, termsInteract_inl_inl, false_or, false_and,
    sum_empty, Nat.not_ofNat_lt_one, termsInteract_vertex_link, termsInteract_inl_link, add_zero,
    lt_self_iff_false, termsInteract_vertex_vertex, termsInteract_inl_vertex, or_false,
    lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, termsInteract_vertex_bond,
    termsInteract_inl_bond, true_and, zero_add, Fin.ext_iff, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, termsInteract_link_inl, termsInteract_link_link,
    termsInteract_link_vertex, termsInteract_link_bond, hbl, mem_singleton, or_self,
    termsInteract_bond_inl, termsInteract_bond_link, termsInteract_bond_vertex,
    sharpNestedWeight_vertex_bond_vertex, sum_const, card_empty,
    termsInteract_bond_bond, disjoint_singleton_left, Decidable.not_not,
    sharpNestedWeight_vertex_bond_bond, ite_mul, one_mul, nsmul_eq_mul]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d)
    fun l hl ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hv := (Finset.mem_filter.mp hl).2
  rw [Finset.filter_congr (q := fun l' ↦ ¬Disjoint (K.bondVertices grp l)
      (K.bondVertices grp l')) fun l' _ ↦ ⟨by rintro (h | h | rfl) <;>
        first | exact hm.not_disjoint_self _ | exact h |
          exact Finset.not_disjoint_iff.mpr ⟨v, hv, h⟩, fun h ↦ Or.inr (Or.inl h)⟩,
    Finset.filter_congr (q := (· ∈ K.bondVertices grp l)) fun w _ ↦
      or_iff_right_of_imp fun (h : v = w) ↦ h ▸ hv]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hm.card_ends]
  rw [Finset.sum_congr rfl fun l' _ ↦ (show (if l = l' then 2 * M * lam ^ 2 * d
      else M * lam ^ 2 * d) = M * lam ^ 2 * d + if l = l' then M * lam ^ 2 * d else 0 by
        split_ifs <;> ring), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq, ite_eq_left (by simpa using hm.not_disjoint_self l)]
  have hc := hm.card_meet_le l
  have h0 : 0 ≤ M * lam ^ 2 * d := by positivity
  push_cast
  nlinarith

/-- **The triples of three bonds, without the vanishing ones, bounded**: for a bond of the class
`k` and `n = #{j | k < j}` later classes, the triples `[[h_l, h_{l'}], h_{l''}]` with `l''` at a
far end point contribute at most `2n (2n + 1) λ³ d_U`: at most `2n` bonds `l'` meeting `l` in
later classes, each with at most `2n + 1` third bonds (`IsMatchingSplittingLE.card_far_le`).
arXiv:1804.02082, lines 1171–1180. -/
theorem nestedCommutatorSumAt_bond_vanishing_le (hlam : 0 ≤ lam) (hd : 0 ≤ d)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (l : E) :
    𝒩 (.inr (.inr (.inr l))) ≤
      2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) *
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
  refine (Finset.sum_le_sum (g := fun _ ↦ (2 * n + 1) * (lam ^ 3 * d)) fun l' hl' ↦ ?_).trans ?_
  · obtain ⟨_, hll'⟩ := (Finset.mem_filter.mp hl').2
    rw [key, key]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (hm.card_far_le hll') h0)
  · rw [Finset.sum_const, nsmul_eq_mul]
    have := hm.card_meet_lt_le l
    have : 0 ≤ (2 * n + 1) * (lam ^ 3 * d) := by positivity
    nlinarith

/-- **The weighted count of the nonvanishing nested commutators on a lattice with boundary.**
Let every plaquette have four links, every link lie in at most `ρ` plaquette terms, the bonds be
the links, their classes be matchings (`IsMatchingSplittingLE`) and have `#E/q` bonds each, as
for the `2d` classes of arXiv:1804.02082 (line 401) on the hypercubic lattice with open boundary
conditions, and let the weights be nonnegative. Then the count of `TermsInteract` with the
weights `vanishingNestedWeight` is at most
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`. On a lattice whose
classes are perfect matchings `#V q = 2 #E`, and this is the closed form of
`nestedCommutatorSum_vanishingNestedWeight_eq`; every term is a number of links or plaquettes
times a coefficient, as in `secondordertrott` (lines 579–586), counted in lines 1157–1182. -/
theorem nestedCommutatorSum_vanishingNestedWeight_le (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hlam : 0 ≤ lam) (hd : 0 ≤ d) (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {ρ : ℕ}
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (hbal : ∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) :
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
  set n : Fin q → ℝ := fun k ↦ ((univ.filter fun j ↦ k < j).card : ℝ)
  have h4 : ∑ l, 𝒩 (.inr (.inr (.inr l))) ≤
      2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
    refine (Finset.sum_le_sum fun l _ ↦
      nestedCommutatorSumAt_bond_vanishing_le K grp cls hlam hd hbl hm l).trans_eq ?_
    have hk : ∑ k, 2 * n k * (2 * n k + 1) = q * (2 * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2))) := by
      have e : ∑ k, 2 * n k * (2 * n k + 1) = 4 * ∑ k, n k ^ 2 + 2 * ∑ k, n k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e, sum_card_lt_sq, sum_card_lt]
      ring
    have h := sum_comp_eq_of_card_fiber_of_sum_eq hbal hk
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change (∑ l, 2 * n (cls l) * (2 * n (cls l) + 1)) * lam ^ 3 * d = _
    rw [h]
    ring
  linarith

end Count

/-- **The meeting pairs of bonds in different classes, bounded**: for classes that are matchings
with `#E/q` bonds each, the pairs of meeting bonds `l`, `l'` with `cls l < cls l'` number at
most `#E (q - 1)`, the count of the gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of
arXiv:1804.02082, line 1120. On a lattice whose classes are perfect matchings this is the
`#V q (q - 1)/2` of `sum_card_meet_lt`. -/
theorem sum_card_meet_lt_le {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜}
    {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)]
    [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*} (K : S.KogutSusskind P H) [LinearOrder V]
    [Fintype H] (grp : H → E) [DecidableEq E] [Fintype E] {q : ℕ} (cls : E → Fin q)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (hbal : ∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) :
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
    _ ≤ ∑ l, 2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ hm.card_meet_lt_le l
    _ = _ := sum_comp_eq_of_card_fiber_of_sum_eq
        (g := fun k ↦ 2 * ((univ.filter fun j ↦ k < j).card : ℝ)) (c := q - 1) hbal (by
          rw [← Finset.mul_sum, sum_card_lt]
          ring)

end LGT.GaugeSystem.KogutSusskind
