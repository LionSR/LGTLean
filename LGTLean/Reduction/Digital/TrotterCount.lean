/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterSplitting
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The counts of the Trotter bounds on a lattice

The Trotter errors of a lattice gauge theory with matter are bounded by sums over pairs and
triples of local terms (`ProductFormula.nestedCommutatorSum`). This file counts them. The local
terms are indexed by the plaquettes, links, vertices and bonds `P ⊕ E ⊕ V ⊕ L`; which of them
interact depends only on the links of the plaquettes and of the bonds and on the end points of
the bonds (`ProductFormula.SplitInteract`), and the bounds on the nested commutators of
interacting terms are `ProductFormula.nestedWeight`. No gauge theory enters.

The bonds are the links, and their `q` classes are matchings: every vertex is an end point of at
most one bond of each class (`ProductFormula.IsMatchingSplitting`), as for the `2d` classes of
arXiv:1804.02082 on the hypercubic lattice, with open or periodic boundary conditions. If every
link lies in at most `ρ` plaquette terms, the second-order count is at most
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`
(`ProductFormula.nestedCommutatorSum_nestedWeight_le`), every term a number of links or plaquettes
times a coefficient, as in `secondordertrott`.

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `firstordertrott`
(lines 567–573), `secondordertrott` (lines 579–586), `𝒩_links` (line 587) and Appendix
`App:error` (lines 1099–1182).

## Main definitions

* `ProductFormula.IsMatchingSplitting` — classes of bonds that are matchings, not necessarily
  perfect.
* `ProductFormula.SplitInteract` — the interacting pairs of local terms.
* `ProductFormula.nestedWeight` — the bounds on their nested commutators.

## Main results

* `ProductFormula.IsMatchingSplitting.sum_card_meet_lt_le` — the pairs of meeting bonds in
  different classes number at most `#E (q - 1)`.
* `ProductFormula.card_splitInteract_le` — a local term interacts with at most `4d + 2` others.
* `ProductFormula.nestedCommutatorSum_nestedWeight_le` — the second-order count.
-/

open Finset

namespace ProductFormula

/-! ### Bonds split into matchings -/

/-- **A splitting of the bonds into matchings**: every bond `l` has two end points `ends l`,
different bonds have different end points, three pairwise meeting bonds share an end point, and
every vertex is an end point of at most one bond of each class. On the hypercubic lattice with
open boundary conditions the `2d` classes of arXiv:1804.02082 (the links of one direction
starting at even or at odd vertices, line 401 and `Trott`, line 560) have these properties; a
vertex on the boundary is an end point of no bond of some classes. -/
structure IsMatchingSplitting {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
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

/-- **Three pairwise meeting edges of a bipartite graph share a vertex**: if every edge has at most
one end point of each colour `col : V → ZMod 2`, the edges form no triangle. This is the geometric
input of the constant `λ_{GM}³ d_U` of `[[H_{GM}, H_{GM}], H_{GM}]` in arXiv:1804.02082,
line 1171, where the third bond meets the path of the first two at one end. -/
theorem inter_nonempty_of_coloring {V E : Type*} [DecidableEq V] {ends : E → Finset V}
    (col : V → ZMod 2) (hcol : ∀ l, Set.InjOn col (ends l : Set V)) (l l' l'' : E)
    (h₁ : ¬Disjoint (ends l) (ends l')) (h₂ : ¬Disjoint (ends l) (ends l''))
    (h₃ : ¬Disjoint (ends l') (ends l'')) : (ends l ∩ ends l' ∩ ends l'').Nonempty := by
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp h₁
  obtain ⟨v, hv, hv''⟩ := Finset.not_disjoint_iff.mp h₂
  obtain ⟨w, hw', hw''⟩ := Finset.not_disjoint_iff.mp h₃
  have h2 : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide
  simp only [Finset.Nonempty, Finset.mem_inter]
  rcases h2 (col u) (col v) (col w) with h | h | h
  · exact ⟨u, ⟨hu, hu'⟩, hcol l hu hv h ▸ hv''⟩
  · exact ⟨u, ⟨hu, hu'⟩, hcol l' hu' hw' h ▸ hw''⟩
  · exact ⟨v, ⟨hv, hcol l'' hv'' hw'' h ▸ hw'⟩, hv''⟩

/-- **The classes of a bipartite lattice are matchings**: let every bond have two end points of
different colours, different bonds different end points, and two bonds of one class no common end
point. Then the classes form an `IsMatchingSplitting`. On the hypercubic lattice the colour is the
parity of a vertex; arXiv:1804.02082, line 401 and `Trott` (line 560). -/
theorem isMatchingSplitting_of_coloring {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
    {src dst : E → V} {cls : E → Fin q} (col : V → ZMod 2) (hcol : ∀ l, col (src l) ≠ col (dst l))
    (hinj : ∀ l l', ({src l, dst l} : Set V) = {src l', dst l'} → l = l')
    (huniq : ∀ v l l', src l = v ∨ dst l = v → src l' = v ∨ dst l' = v → cls l = cls l' → l = l') :
    IsMatchingSplitting (fun l ↦ {src l, dst l}) cls where
  card_ends l := Finset.card_pair fun h ↦ hcol l (congrArg col h)
  ends_injective l l' h := hinj l l' (by
    simpa using congrArg (fun s : Finset V ↦ (s : Set V)) h)
  triangle := inter_nonempty_of_coloring col fun l ↦ by
    simp [hcol l]
  star_le v k := by
    rw [Finset.card_le_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact fun l hl l' hl' ↦ huniq v l l' (hl.1.imp Eq.symm Eq.symm) (hl'.1.imp Eq.symm Eq.symm)
      (hl.2.trans hl'.2.symm)

/-- **Classes of equal size**: if each of the `q` classes has `#E/q` bonds, then
`q Σ_l g(cls l) = #E Σ_k g(k)`. The `𝒩_links/(2d)` bonds of one gauge–matter part give
the factor `𝒩_links/d` of arXiv:1804.02082, lines 1120 and 1171. -/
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

namespace IsMatchingSplitting

variable {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} {ends : E → Finset V}
  {cls : E → Fin q} (h : IsMatchingSplitting ends cls)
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
carry at most `#s Σ_k g(k)`. arXiv:1804.02082, lines 1157–1171. -/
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

/-- A bond meets itself. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_self (l : E) : ¬Disjoint (ends l) (ends l) := by
  rw [Finset.disjoint_self_iff_empty, ← ne_eq, Finset.ne_empty_iff_nonempty, ← Finset.card_pos,
    h.card_ends]
  norm_num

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

/-- **The third bonds of a triple of bonds with a nonvanishing nested commutator**: for meeting
bonds `l`, `l'`, the bonds with an end point in the symmetric difference of `l` and `l'` in later
classes than `l`, plus half those in the class of `l`, number at most `2n + 1`, with `n` the
number of classes after that of `l`: at most `n` later bonds and one bond of the class of `l` at
each of the two far end points. arXiv:1804.02082, lines 1171–1180. -/
theorem sum_far_le {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) :
    ∑ c with ¬Disjoint (symmDiff (ends l) (ends l')) (ends c),
      ((if cls l < cls c then (1 : ℝ) else 0) + (if cls c = cls l then 1 else 0) / 2) ≤
      2 * (univ.filter fun k ↦ cls l < k).card + 1 := by
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp hll'
  have hs : (symmDiff (ends l) (ends l')).card ≤ 2 := by
    have key : ∀ {s t : Finset V}, u ∈ s → u ∈ t → s.card = 2 → (s \ t).card ≤ 1 := by
      intro s t hs ht hc
      have := Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl s)
        (Finset.singleton_subset_iff.mpr ht))
      rwa [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hs, hc] at this
    exact (Finset.card_union_le _ _).trans
      (add_le_add (key hu hu' (h.card_ends l)) (key hu' hu (h.card_ends l')))
  have e := h.sum_not_disjoint_le (symmDiff (ends l) (ends l')) (g := fun k ↦
    (if cls l < k then 1 else 0) + (if k = cls l then 1 else 0) / 2)
    fun k ↦ by split_ifs <;> norm_num
  refine e.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_boole, Finset.filter_eq',
    Finset.mem_univ, ite_true, Finset.card_singleton]
  have hs' : ((symmDiff (ends l) (ends l')).card : ℝ) ≤ 2 := by exact_mod_cast hs
  have hn : (0 : ℝ) ≤ (univ.filter fun k ↦ cls l < k).card := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- **The triples of three bonds**: with `n_l` the number of classes after that of `l`, each bond
`l'` of a later class meeting `l` carries at most `2 n_l + 1` third bonds, and
`Σ_l #{l' > l meeting l} (2 n_l + 1) ≤ 2 #E (q - 1) ((2q - 1)/3 + 1/2)` if the `q` classes have
`#E/q` bonds each or if `q ≤ 2`. arXiv:1804.02082, lines 1171–1180. -/
theorem sum_card_meet_lt_mul_le
    (hq : (∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) ∨ q ≤ 2) :
    ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) *
        (2 * (univ.filter fun k ↦ cls l < k).card + 1) ≤
      2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) := by
  set n : Fin q → ℝ := fun k ↦ ((univ.filter fun j ↦ k < j).card : ℝ)
  rcases hq with hbal | hq
  · have hk : ∑ k, 2 * n k * (2 * n k + 1) =
        q * (2 * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2))) := by
      have e : ∑ k, 2 * n k * (2 * n k + 1) = 4 * ∑ k, n k ^ 2 + 2 * ∑ k, n k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e, sum_card_lt_sq, sum_card_lt]
      ring
    refine (Finset.sum_le_sum (g := fun l ↦ 2 * n (cls l) * (2 * n (cls l) + 1)) fun l _ ↦
      mul_le_mul_of_nonneg_right (h.card_meet_lt_le l) (by positivity)).trans_eq ?_
    rw [sum_comp_eq_of_card_fiber_of_sum_eq hbal hk]
    ring
  · have hn : ∀ l, 2 * n (cls l) + 1 ≤ 3 := fun l ↦ by
      have : (univ.filter fun k ↦ cls l < k).card ≤ 1 := by
        refine (Finset.card_le_card (t := univ.erase (cls l)) fun k hk ↦
          mem_erase.mpr ⟨(mem_filter.mp hk).2.ne', mem_univ _⟩).trans ?_
        rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      have : n (cls l) ≤ 1 := Nat.cast_le_one.mpr this
      linarith
    refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hn l)
      (Nat.cast_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right h.sum_card_meet_lt_le (by norm_num)).trans ?_
    interval_cases q
    · have : IsEmpty E := ⟨fun l ↦ (cls l).elim0⟩
      simp
    · norm_num
    · exact le_of_eq (by norm_num; ring)

/-- **Perfect matchings have equal sizes**: if every vertex is an end point of `q` bonds, one of
each class, then each of the `q` classes has `#E/q` bonds. On a periodic hypercubic lattice there
are `q = 2d` links at a vertex. arXiv:1804.02082, `Trott` (line 560). -/
theorem card_fiber_of_card_star [Finite V]
    (hcard : ∀ v, (univ.filter fun l ↦ v ∈ ends l).card = q) (k : Fin q) :
    q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E := by
  have := Fintype.ofFinite V
  have hex : ∀ v k, ∃ l, v ∈ ends l ∧ cls l = k := fun v k ↦ by
    have hinj : Set.InjOn cls (univ.filter fun l ↦ v ∈ ends l) := fun l hl l' hl' e ↦
      Finset.card_le_one.mp (h.star_le v (cls l)) l (by simpa using hl) l'
        (by simpa [e] using hl')
    have himage : (univ.filter fun l ↦ v ∈ ends l).image cls = univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])
    obtain ⟨l, hl, e⟩ := Finset.mem_image.mp (himage ▸ Finset.mem_univ k)
    exact ⟨l, by simpa using hl, e⟩
  have key : ∀ k, 2 * (univ.filter fun l ↦ cls l = k).card = Fintype.card V := fun k ↦ by
    have e := h.sum_vertex_sum_star fun l ↦ if cls l = k then (1 : ℝ) else 0
    have h1 : ∀ v, (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card = 1 := fun v ↦
      le_antisymm (h.star_le v k) (Finset.card_pos.mpr (by
        obtain ⟨l, hl⟩ := hex v k; exact ⟨l, by simpa using hl⟩))
    simp only [Finset.sum_boole, Finset.filter_filter, h1, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at e
    exact_mod_cast e.symm
  have hsum : ∑ j, (univ.filter fun l ↦ cls l = j).card = Fintype.card E := by
    rw [← Finset.card_univ (α := E), Finset.card_eq_sum_card_fiberwise (f := cls) (t := univ)
      fun _ _ ↦ Finset.mem_univ _]
  have h2 := congrArg (2 * ·) hsum
  simp only [Finset.mul_sum, key, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  have := key k
  nlinarith

end IsMatchingSplitting

/-! ### The interacting terms and their weights -/

section Weight

variable {P E V L : Type*} (links : P → Finset E) (bondLinks : L → Finset E)
  (ends : L → Finset V)

/-- **The interacting pairs of local terms**: a plaquette and a link on it, a link and a bond
through it, a vertex and a bond ending at it, and two bonds sharing an end point. For commuting
link variables the other pairs commute: the magnetic and gauge–matter terms commute, as in
arXiv:1804.02082, lines 1153–1182, where no nested commutator contains both. -/
def SplitInteract : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop
  | .inl p, .inr (.inl e) => e ∈ links p
  | .inr (.inl e), .inl p => e ∈ links p
  | .inr (.inl e), .inr (.inr (.inr l)) => e ∈ bondLinks l
  | .inr (.inr (.inr l)), .inr (.inl e) => e ∈ bondLinks l
  | .inr (.inr (.inl v)), .inr (.inr (.inr l)) => v ∈ ends l
  | .inr (.inr (.inr l)), .inr (.inr (.inl v)) => v ∈ ends l
  | .inr (.inr (.inr l)), .inr (.inr (.inr l')) =>
      ¬Disjoint (ends l) (ends l')
  | _, _ => False

variable [DecidableEq E] [DecidableEq V]

instance : DecidableRel (SplitInteract links bondLinks ends) := fun a b ↦ by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> unfold SplitInteract <;>
    infer_instance

/-- **The bounds on the commutators** of arXiv:1804.02082, lines 1120, 1136, 1143 and 1150, for the
interacting pairs, with magnetic, electric and mass terms at most `β`, `ε` and `M`, couplings at
most `λ` and `d` components: `‖[B_p, E_e]‖ ≤ 2 β ε`, `‖[E_e, h_l]‖ ≤ 2 ε λ d`,
`‖[M_v, h_l]‖ ≤ M λ d` and `‖[h_l, h_{l'}]‖ ≤ λ² d`. -/
def commutatorWeight (β ε M lam d : ℝ) : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ
  | .inl _, .inr (.inl _) => 2 * β * ε
  | .inr (.inl _), .inr (.inr (.inr _)) => 2 * ε * (lam * d)
  | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => M * (lam * d)
  | .inr (.inr (.inr _)), .inr (.inr (.inr _)) => lam ^ 2 * d
  | _, _ => 0

/-- **The bounds on the nested commutators** `[[f_a, f_b], f_c]` of arXiv:1804.02082,
lines 1157–1171, for the triples of the second-order formula, with magnetic, electric and mass
terms at most `β`, `ε` and `M`, couplings at most `λ` and `d` components:
* `[[B_p, E_e], f_c]` and `[[E_e, h_l], f_c]` for `f_c` magnetic, electric or a bond:
  `4 w_a w_b w_c`, with `w` equal to `β`, `ε` and `λ d` (lines 1159–1162);
* `[[E_e, h_l], M_v]`: `2 ε M λ d`;
* `[[M_v, h_l], M_w]`: `M² λ d` (line 1164);
* `[[M_v, h_l], h_{l'}]`: `M λ² d`, and `2 M λ² d` for `l = l'` (line 1163);
* `[[h_l, h_{l'}], h_{l''}]`: `λ³ d`, and zero if `l''` has no end point in the symmetric
  difference of `l` and `l'` (line 1171). -/
noncomputable def nestedWeight [DecidableEq L] (β ε M lam d : ℝ) :
    P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ
  | .inl _, .inr (.inl _), .inl _ => 4 * β * ε * β
  | .inl _, .inr (.inl _), .inr (.inl _) => 4 * β * ε * ε
  | .inl _, .inr (.inl _), .inr (.inr (.inr _)) => 4 * β * ε * (lam * d)
  | .inr (.inl _), .inr (.inr (.inr _)), .inr (.inl _) => 4 * ε * (lam * d) * ε
  | .inr (.inl _), .inr (.inr (.inr _)), .inr (.inr (.inl _)) => 2 * ε * M * lam * d
  | .inr (.inl _), .inr (.inr (.inr _)), .inr (.inr (.inr _)) => 4 * ε * (lam * d) * (lam * d)
  | .inr (.inr (.inl _)), .inr (.inr (.inr _)), .inr (.inr (.inl _)) => M ^ 2 * lam * d
  | .inr (.inr (.inl _)), .inr (.inr (.inr l)), .inr (.inr (.inr l')) =>
      (if l = l' then 2 else 1) * M * lam ^ 2 * d
  | .inr (.inr (.inr l)), .inr (.inr (.inr l')), .inr (.inr (.inr l'')) =>
      if Disjoint (symmDiff (ends l) (ends l')) (ends l'') then 0 else lam ^ 3 * d
  | _, _, _ => 0

end Weight

/-! ### The second-order count -/

section Count

variable {P E V : Type*} [Fintype P] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
  (links : P → Finset E) (ends : E → Finset V) {q : ℕ} (cls : E → Fin q) {β ε M lam d : ℝ}

set_option quotPrecheck false in
/-- The contribution of a first term to the weighted count, the bonds being the links. -/
local notation "𝒩" => nestedCommutatorSumAt (splitGroup cls)
  (SplitInteract links (fun l ↦ ({l} : Finset E)) ends) (nestedWeight ends β ε M lam d)

omit [Fintype P] [Fintype E] in
private theorem sum_sum_ite_mem [Fintype P] (s : P → Finset V) (c : ℝ) :
    ∑ v, ∑ p, (if v ∈ s p then c else 0) = c * ∑ p, ((s p).card : ℝ) := by
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_comm]

/-- **The first-order count**: the interacting pairs of the splitting, the first in an earlier part
than the second, contribute `2 β ε` for every plaquette and link on it, `2 ε λ d` for every bond
and link on it, `M λ d` for every end point of a bond and `λ² d` for every pair of meeting bonds in
different classes. arXiv:1804.02082, lines 1099–1152. -/
theorem sum_commutatorWeight {L : Type*} [Fintype L] (bondLinks : L → Finset E)
    (ends : L → Finset V) (cls : L → Fin q) :
    ∑ a, ∑ b with splitGroup cls a < splitGroup cls b ∧ SplitInteract links bondLinks ends a b,
        commutatorWeight β ε M lam d a b =
      2 * β * ε * ∑ p, ((links p).card : ℝ) + 2 * ε * (lam * d) * ∑ l, ((bondLinks l).card : ℝ) +
        M * (lam * d) * ∑ l, ((ends l).card : ℝ) + lam ^ 2 * d *
          ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [splitGroup, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero, SplitInteract,
    commutatorWeight, and_false, false_and, true_and, ite_false, Finset.sum_const_zero, add_zero,
    zero_add, ← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
  · simp [Finset.mul_sum, mul_comm]
  · convert sum_sum_ite_mem bondLinks _
  · convert sum_sum_ite_mem ends _
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    split_ifs <;> simp_all

/-- Writing out the contribution of a first term as sums over the later terms. -/
local macro "expand_count" : tactic => `(tactic| (
  simp only [nestedCommutatorSumAt, Finset.sum_filter, Fintype.sum_sum_type]
  simp only [splitGroup, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero, Fin.succ_inj,
    Fin.succ_ne_zero, fun {n} (x : Fin n) ↦ (Fin.succ_ne_zero x).symm]
  simp [SplitInteract, nestedWeight]))

/-- **The triples starting with a plaquette**: for a plaquette with four links, each in at most
`ρ` plaquette terms, the triples `[[B_p, E_e], E_{e'}]`, `[[B_p, E_e], h_e]` and
`[[B_p, E_e], B_{p'}]` with `e` on `p'` contribute at most
`4 (16 β ε² + 4 β ε λ d_U + 2 ρ β² ε)`. arXiv:1804.02082, lines 1159–1160. -/
theorem nestedCommutatorSumAt_plaquette_le (hβ : 0 ≤ β) (hε : 0 ≤ ε) (p : P)
    (hlinks : (links p).card = 4) {ρ : ℕ}
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ links p).card ≤ ρ) :
    𝒩 (.inl p) ≤ 4 * (16 * β * ε ^ 2 + 4 * β * ε * lam * d + 2 * ρ * β ^ 2 * ε) := by
  expand_count
  refine (Finset.sum_le_card_nsmul _ _ (16 * β * ε ^ 2 + 4 * β * ε * lam * d + 2 * ρ * β ^ 2 * ε)
    fun e _ ↦ ?_).trans_eq (by rw [hlinks, nsmul_eq_mul]; norm_num)
  rw [← Finset.sum_filter, Finset.sum_const, hlinks, nsmul_eq_mul]
  have h : ((univ.filter fun p ↦ e ∈ links p).card : ℝ) ≤ ρ := by exact_mod_cast hdeg e
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4 * β * ε * β)
  push_cast
  linarith

/-- **The triples starting with an electric term**: for a link whose bond meets at most `2q - 1`
bonds, the triples `[[E_e, h_e], M_v]`, `[[E_e, h_e], h_{l'}]` and `[[E_e, h_e], E_e]` contribute
at most `4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U`. arXiv:1804.02082, lines 1161–1162. -/
theorem nestedCommutatorSumAt_link_le (hε : 0 ≤ ε) (hm : IsMatchingSplitting ends cls) (e : E) :
    𝒩 (.inr (.inl e)) ≤ 4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
      2 * ε ^ 2 * lam * d := by
  expand_count
  have h : ∀ c, (e = c ∨ ¬Disjoint (ends e) (ends c)) ↔ ¬Disjoint (ends e) (ends c) :=
    fun c ↦ or_iff_right_of_imp fun h ↦ h ▸ hm.not_disjoint_self e
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hm.card_ends]
  have hc := mul_le_mul_of_nonneg_right (hm.card_meet_le e)
    (show 0 ≤ 4 * ε * (lam * d) * (lam * d) by
      rw [mul_assoc]; exact mul_nonneg (by linarith) (mul_self_nonneg _))
  push_cast
  linarith

/-- **The triples starting with a mass term**: for every bond at a vertex, meeting at most
`2q - 1` bonds, the triples `[[M_v, h_l], h_{l'}]` and `[[M_v, h_l], M_w]` contribute at most
`2q M λ² d_U + M² λ d_U`. arXiv:1804.02082, lines 1163–1164. -/
theorem nestedCommutatorSumAt_vertex_le (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hm : IsMatchingSplitting ends cls) (v : V) :
    𝒩 (.inr (.inr (.inl v))) ≤ (univ.filter fun l ↦ v ∈ ends l).card *
      (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) := by
  expand_count
  rw [← Finset.sum_filter, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun l hl ↦ ?_
  have hv := (Finset.mem_filter.mp hl).2
  have h : ∀ c, (v ∈ ends c ∨ ¬Disjoint (ends l) (ends c)) ↔ ¬Disjoint (ends l) (ends c) :=
    fun c ↦ or_iff_right_of_imp fun h ↦ Finset.not_disjoint_iff.mpr ⟨v, hv, h⟩
  have h2 : ∀ c, (if l = c then 2 * M * lam ^ 2 * d else M * lam ^ 2 * d) =
      M * lam ^ 2 * d + if l = c then M * lam ^ 2 * d else 0 := fun c ↦ by split_ifs <;> ring
  simp only [h, ← Finset.sum_filter]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hm.card_ends, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    hm.not_disjoint_self, not_false_eq_true, ite_true]
  have hc := mul_le_mul_of_nonneg_right (hm.card_meet_le l)
    (by positivity : 0 ≤ M * lam ^ 2 * d)
  push_cast
  linarith

/-- **The triples of three bonds**: each bond `l'` of a later class meeting `l` contributes at most
`(2n + 1) λ³ d_U`, with `n` the number of classes after that of `l`
(`IsMatchingSplitting.sum_far_le`). arXiv:1804.02082, lines 1171–1180. -/
theorem nestedCommutatorSumAt_bond_le (hlam : 0 ≤ lam) (hd : 0 ≤ d)
    (hm : IsMatchingSplitting ends cls) (l : E) :
    𝒩 (.inr (.inr (.inr l))) ≤
      ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) *
        (2 * (univ.filter fun k ↦ cls l < k).card + 1) * (lam ^ 3 * d) := by
  expand_count
  rw [← Finset.sum_filter, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun l' hl' ↦ ?_
  have h0 : 0 ≤ lam ^ 3 * d := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm.sum_far_le (Finset.mem_filter.mp hl').2.2) h0)
  rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases h1 : Disjoint (symmDiff (ends l) (ends l')) (ends c) <;>
    by_cases h2 : ¬Disjoint (ends l) (ends c) ∨ ¬Disjoint (ends l') (ends c) <;>
    by_cases h3 : cls l < cls c <;> by_cases h4 : cls c = cls l <;>
    simp [h1, h2, h3, h4] <;> linarith

/-- **The weighted count of the nested commutators.** Let every plaquette have four links, every
link lie in at most `ρ` plaquette terms, and let the bonds be the links, with `q` classes that are
matchings and have `#E/q` bonds each, or `q ≤ 2` classes that are matchings of any sizes. On the
hypercubic lattice of arXiv:1804.02082 with open or periodic boundary conditions the first case
holds for `d ≥ 2` and the second for `d ≤ 1`. For nonnegative weights the count is at most
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`, every term a number of
links or plaquettes times a coefficient, as in `secondordertrott` (lines 579–586), counted in
lines 1157–1182. -/
theorem nestedCommutatorSum_nestedWeight_le (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hlam : 0 ≤ lam) (hd : 0 ≤ d) (hlinks : ∀ p, (links p).card = 4) {ρ : ℕ}
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ links p).card ≤ ρ) (hm : IsMatchingSplitting ends cls)
    (hq : (∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) ∨ q ≤ 2) :
    nestedCommutatorSum (splitGroup cls) (SplitInteract links (fun l ↦ ({l} : Finset E)) ends)
        (nestedWeight ends β ε M lam d) ≤
      Fintype.card P * (64 * β * ε ^ 2 + 16 * β * ε * lam * d + 8 * ρ * β ^ 2 * ε) +
        Fintype.card E * (4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
          2 * ε ^ 2 * lam * d) +
        2 * Fintype.card E * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) +
        2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
  rw [nestedCommutatorSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ univ) ↦ nestedCommutatorSumAt_plaquette_le
    (lam := lam) (M := M) (d := d) links ends cls hβ hε p (hlinks p) hdeg
  have h2 := Finset.sum_le_sum fun e (_ : e ∈ univ) ↦ nestedCommutatorSumAt_link_le
    (β := β) (M := M) (lam := lam) (d := d) links ends cls hε hm e
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ univ) ↦ nestedCommutatorSumAt_vertex_le
    (β := β) (ε := ε) (lam := lam) links ends cls hM hd hm v
  have h4 := Finset.sum_le_sum fun l (_ : l ∈ univ) ↦ nestedCommutatorSumAt_bond_le
    (β := β) (ε := ε) (M := M) links ends cls hlam hd hm l
  have hstar := hm.sum_vertex_sum_star fun _ ↦ (1 : ℝ)
  have h5 := mul_le_mul_of_nonneg_right (hm.sum_card_meet_lt_mul_le hq)
    (by positivity : 0 ≤ lam ^ 3 * d)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1 h2 hstar
  rw [← Finset.sum_mul] at h3 h4
  rw [hstar] at h3
  linarith

omit [Fintype V] [DecidableEq V] in
/-- **There are at most `(d - 1) #E` plaquette terms** on a lattice in `d` dimensions with square
plaquettes, each link lying in at most `4(d - 1)` of them. arXiv:1804.02082, `H_B` (line 155) and
line 1146. -/
theorem card_plaquettes_le {d : ℕ} (cls : E → Fin (2 * d)) (hlinks : ∀ p, (links p).card = 4)
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ links p).card ≤ 4 * (d - 1)) :
    (Fintype.card P : ℝ) ≤ (d - 1) * Fintype.card E := by
  have h : 4 * Fintype.card P ≤ Fintype.card E * (4 * (d - 1)) := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset P))
      (t := (univ : Finset E)) fun p e ↦ e ∈ links p
    simp only [Finset.bipartiteAbove, Finset.filter_mem_eq_inter, Finset.univ_inter, hlinks,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.bipartiteBelow] at e
    rw [mul_comm, e, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e _ ↦ hdeg e
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
  · have : Fintype.card P = 0 := by simpa using h
    simp [this]
  · have hd : 1 ≤ d := by have := (cls e).pos; omega
    have h' : ((4 * Fintype.card P : ℕ) : ℝ) ≤ (Fintype.card E * (4 * (d - 1)) : ℕ) :=
      Nat.cast_le.mpr h
    push_cast [Nat.cast_sub hd] at h'
    linarith

omit [Fintype P] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] in
/-- The number of local terms with a property, from those of each of the four kinds. -/
private theorem card_filter_terms [Fintype P] [Fintype E] [Fintype V] {r : P ⊕ E ⊕ V ⊕ E → Prop}
    [DecidablePred r] {A : Finset P} {B C' : Finset E} {C : Finset V} (hA : ∀ p, r (.inl p) ↔ p ∈ A)
    (hB : ∀ e, r (.inr (.inl e)) ↔ e ∈ B) (hC : ∀ v, r (.inr (.inr (.inl v))) ↔ v ∈ C)
    (hC' : ∀ l, r (.inr (.inr (.inr l))) ↔ l ∈ C') :
    (univ.filter r).card = A.card + (B.card + (C.card + C'.card)) := by
  rw [← Finset.card_disjSum, ← Finset.card_disjSum, ← Finset.card_disjSum]
  congr 1
  ext (p | e | v | l) <;> simp [hA, hB, hC, hC']

/-- **A local term interacts with at most `4d + 2` local terms** on a lattice in `d` dimensions:
let the bonds be the links, every plaquette have four links, every link lie in at most `4(d - 1)`
plaquette terms, and the `2d` classes of links be matchings. A plaquette interacts with `4` links,
a link with at most `4(d - 1)` plaquettes and one bond, a vertex with at most `2d` bonds, and a
bond with one link, two vertices and at most `4d - 1` bonds. -/
theorem card_splitInteract_le {d : ℕ} {links : P → Finset E} {ends : E → Finset V}
    {cls : E → Fin (2 * d)} (hlinks : ∀ p, (links p).card = 4)
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ links p).card ≤ 4 * (d - 1))
    (hm : IsMatchingSplitting ends cls) (a : P ⊕ E ⊕ V ⊕ E) :
    (univ.filter (SplitInteract links (fun e ↦ {e}) ends a)).card ≤ 4 * d + 2 := by
  rcases a with p | e | v | l
  · obtain ⟨e, -⟩ := Finset.card_pos.mp ((hlinks p).symm ▸ four_pos)
    have := (cls e).pos
    rw [card_filter_terms (A := ∅) (B := links p) (C := ∅) (C' := ∅)] <;>
      simp only [SplitInteract, Finset.notMem_empty, Finset.card_empty, hlinks, implies_true]
    omega
  · have := (cls e).pos
    have h1 := hdeg e
    rw [card_filter_terms (A := univ.filter fun p ↦ e ∈ links p) (B := ∅) (C := ∅) (C' := {e})] <;>
      simp only [SplitInteract, Finset.notMem_empty, Finset.card_empty, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_singleton, implies_true,
        eq_comm]
    omega
  · have h1 := hm.sum_star_le v (g := fun _ ↦ 1) fun _ ↦ zero_le_one
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (univ.filter fun l ↦ v ∈ ends l).card ≤ 2 * d := by exact_mod_cast h1
    rw [card_filter_terms (A := ∅) (B := ∅) (C := ∅) (C' := univ.filter fun l ↦ v ∈ ends l)] <;>
      simp only [SplitInteract, Finset.notMem_empty, Finset.card_empty, Finset.mem_filter,
        Finset.mem_univ, true_and, implies_true]
    omega
  · have h1 := hm.card_meet_le l
    push_cast at h1
    have h2 : ((univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')).card : ℝ) + 1 ≤ 4 * d := by
      linarith
    have h3 : (univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')).card + 1 ≤ 4 * d := by
      exact_mod_cast h2
    rw [card_filter_terms (A := ∅) (B := {l}) (C := ends l)
      (C' := univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l'))] <;>
      simp only [SplitInteract, Finset.notMem_empty, Finset.card_empty, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_singleton, hm.card_ends,
        implies_true]
    omega

end Count

end ProductFormula
