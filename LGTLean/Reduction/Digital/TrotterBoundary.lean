/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterCubic

/-!
# The counts of the Trotter bounds on a lattice with boundary

The counts of `LGTLean.Reduction.Digital.TrotterCubic` are exact on a lattice whose bond classes
are perfect matchings and whose links lie in the same number of plaquette terms, as on the
periodic hypercubic lattice. With open boundary conditions, the lattice of arXiv:1804.02082 with
`𝒩_links = d (L - 1) L^{d-1}` links (line 587), a vertex on the boundary is an end point of no
bond of some classes and a link on the boundary lies in fewer plaquettes. This file bounds the
counts on such lattices: the bond classes are matchings, every vertex an end point of at most
one bond of each class (`LGT.IsMatchingSplittingLE`), and the links lie in at most `ρ` plaquette
terms.

* First order (`KogutSusskind.sum_card_meet_lt_le`): the meeting pairs of bonds in different
  classes number at most `#E (q - 1)`, for classes of any sizes.
* Second order (`KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_le`): the weighted count
  of the nested commutators with the weights `KogutSusskind.vanishingNestedWeight` is at most
  `#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
  + 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`, if the classes have
  the same number of bonds or if there are at most two of them.

On the open hypercubic lattice the classes have the same number of bonds for `d ≥ 2` or odd `L`;
for `d = 1` and even `L` the two classes have `L/2` and `L/2 - 1` links, and the bound holds since
`q = 2`: the bonds of the chain are counted as pairs, each carrying at most three triples.

The terms of the mass and of three bonds are counted per bond rather than per vertex: a mass
term meets the bonds at its vertex, and the count `#V q` of pairs of a vertex and a bond at it
on the periodic lattice is `2 #E` in general. On the periodic hypercubic lattice
(`#V q = 2 #E`) these bounds are the closed forms of `TrotterCubic`; every term is a number of
links times a coefficient, as in `secondordertrott` and `firstordertrott` (lines 567–586), which
express the bounds through `𝒩_links` alone.

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `firstordertrott`
(lines 567–573), `secondordertrott` (lines 579–586), `𝒩_links` (line 587) and Appendix
`App:error` (lines 1099–1182).
-/

open Finset

namespace LGT.GaugeSystem.KogutSusskind

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype H] (grp : H → E) [DecidableEq E]
  [Fintype E] {q : ℕ} (cls : E → Fin q)

/-- **The meeting pairs of bonds in different classes, bounded, for classes of any sizes**: for
classes that are matchings, the pairs of meeting bonds `l`, `l'` with `cls l < cls l'` number at
most `#E (q - 1)`, the count of the gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of
arXiv:1804.02082, line 1120, with no condition on the sizes or the order of the classes. -/
theorem sum_card_meet_lt_le (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplittingLE (K.bondVertices grp) cls) :
    ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ K.BondsMeet grp l l').card : ℝ) ≤
      Fintype.card E * (q - 1) := by
  simpa only [K.bondsMeet_iff hbl hm] using hm.sum_card_meet_lt_le

/-- **The weighted count of the nonvanishing nested commutators on a lattice with boundary.**
Let every plaquette have four links, every link lie in at most `ρ` plaquette terms, the bonds be
the links and their `q` classes be matchings (`IsMatchingSplittingLE`), of `#E/q` bonds each or at
most two, and let the weights be nonnegative. Then the count of `TermsInteract` with the weights
`vanishingNestedWeight` is at most
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ 2 #E (2q M λ² d_U + M² λ d_U) + 2 #E (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`. For the `2d` classes
of arXiv:1804.02082 (line 401) on the open hypercubic lattice the first condition on the classes
holds for `d ≥ 2` and the second for `d ≤ 1`. On a lattice whose classes are perfect matchings
`#V q = 2 #E`, and this is the closed form of `nestedCommutatorSum_vanishingNestedWeight_eq`; every
term is a number of links or plaquettes times a coefficient, as in `secondordertrott`
(lines 579–586), counted in lines 1157–1182. -/
theorem nestedCommutatorSum_vanishingNestedWeight_le [Fintype V] [Fintype P] {β ε M lam d : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hd : 0 ≤ d)
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {ρ : ℕ}
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
    (hq : (∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) ∨ q ≤ 2) :
    ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
        (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp)
          β ε M lam d) ≤
      Fintype.card P * (64 * β * ε ^ 2 + 16 * β * ε * lam * d + 8 * ρ * β ^ 2 * ε) +
        Fintype.card E * (4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
          2 * ε ^ 2 * lam * d) +
        2 * Fintype.card E * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) +
        2 * Fintype.card E * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
  rw [nestedCommutatorSum_vanishingNestedWeight_eq_sum K grp cls β ε M lam d hlinks hbl hm]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · calc _ ≤ ∑ p, ∑ _e ∈ (K.plaquette p).2.links, (16 * β * ε ^ 2 + 4 * β * ε * lam * d +
          2 * β ^ 2 * ε * ρ) := by gcongr with p _ e _; exact hdeg e
      _ = _ := by
        simp only [sum_const, hlinks, card_univ, nsmul_eq_mul]
        push_cast
        ring
  · refine (sum_le_card_nsmul _ _ _ fun e _ ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    have := mul_le_mul_of_nonneg_left (hm.card_meet_le e)
      (show 0 ≤ 4 * ε * lam ^ 2 * d ^ 2 by positivity)
    linarith
  · rw [mul_assoc (2 : ℝ) (Fintype.card E : ℝ)]
    gcongr
    refine (sum_le_card_nsmul _ _ _ fun l _ ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    have := mul_le_mul_of_nonneg_right (hm.card_meet_le l)
      (show 0 ≤ M * lam ^ 2 * d by positivity)
    linarith
  · calc _ ≤ ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧
            ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) *
              (2 * (univ.filter fun k ↦ cls l < k).card + 1) * (lam ^ 3 * d) := by
          refine sum_le_sum fun l _ ↦ ?_
          rw [mul_assoc, ← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun l' hl' ↦ mul_le_mul_of_nonneg_right
            (hm.card_far_le (mem_filter.mp hl').2.2 (mem_filter.mp hl').2.1) (by positivity)
      _ ≤ _ := by
          rw [← sum_mul]
          refine (mul_le_mul_of_nonneg_right (hm.sum_card_meet_lt_mul_le hq)
            (by positivity)).trans_eq (by ring)

end LGT.GaugeSystem.KogutSusskind
