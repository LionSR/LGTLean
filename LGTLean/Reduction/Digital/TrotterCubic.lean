/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.BondMatching
import LGTLean.Reduction.Digital.TrotterVanishing

/-!
# The counts of the Trotter bounds on a regular lattice

The Trotter bounds of `LGTLean.Reduction.Digital.TrotterSharpNested` and
`LGTLean.Reduction.Digital.TrotterVanishing` are weighted counts of meeting pairs and triples of
local terms of the splitting `Trott` of arXiv:1804.02082 (line 560): plaquettes, links, vertices
and bonds. This file writes the count of triples as a sum over the first term, one formula for
each kind of term and any weight (`KogutSusskind.nestedCommutatorSumAt_inl`, `_link`, `_vertex`,
`_bond`), when the bonds are the links, and evaluates it on every lattice whose plaquettes have
four links, whose links lie in `ρ` plaquette terms each, and whose `q` classes of bonds are perfect
matchings (`LGT.IsMatchingSplitting`), as on the periodic hypercubic lattice of even side `L > 2`
with `q = 2d`.

The weighted count of the nested commutators of the second-order formula with the weights
`KogutSusskind.vanishingNestedWeight` is
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ #V q (2q M λ² d_U + M² λ d_U) + #V q (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`
(`LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq`); the counts of the
first-order formula are `4 #P`, `#E` and `#V q (q - 1)/2`. On the periodic hypercubic lattice,
`#P = (d - 1) 𝒩_links`, `ρ = 4(d - 1)`, `#V = 𝒩_links/d` and `q = 2d`, and the coefficients of
`β² ε` and `λ³` in `|t|³ 𝒩_links/(6N²) (…)` are `16 (d - 1)²` and `(2d - 1)((4d - 1)/3 + 1/2)`,
those of `secondordertrott` (lines 579–586).

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq_sum` — the
  second-order count as a sum over plaquettes, links, vertices and bonds.
* `LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq` — its closed form
  on a regular lattice.
* `LGT.GaugeSystem.KogutSusskind.sum_card_filter_mem_links`,
  `LGT.GaugeSystem.KogutSusskind.sum_card_bondLinks`,
  `LGT.GaugeSystem.KogutSusskind.sum_card_meet_lt` — the first-order counts.
-/

open Finset

namespace LGT.GaugeSystem.KogutSusskind

/-- A filtered sum over the local terms of the splitting is the sum of the filtered sums over
the plaquettes, links, vertices and bonds. arXiv:1804.02082, `Trott` (line 560). -/
theorem sum_filter_sum_elim {P E V L : Type*} [Fintype P] [Fintype E] [Fintype V] [Fintype L]
    (Q : P ⊕ E ⊕ V ⊕ L → Prop) [DecidablePred Q] (f : P ⊕ E ⊕ V ⊕ L → ℝ) :
    ∑ a with Q a, f a = ∑ p with Q (.inl p), f (.inl p) + ∑ e with Q (.inr (.inl e)),
      f (.inr (.inl e)) + ∑ v with Q (.inr (.inr (.inl v))), f (.inr (.inr (.inl v))) +
        ∑ l with Q (.inr (.inr (.inr l))), f (.inr (.inr (.inr l))) := by
  simp only [sum_filter, Fintype.sum_sum_type, add_assoc]

/-- The value of the part of a local term: `0, 1, 2` for the magnetic, electric and mass terms
and `3 + i` for a bond of the class `i`. arXiv:1804.02082, `Trott` (line 560). -/
theorem val_splitGroup {P E V L : Type*} {q : ℕ} (cls : L → Fin q) (a : P ⊕ E ⊕ V ⊕ L) :
    (splitGroup cls a).val = Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) fun l ↦ (cls l).val + 3)) a := by
  rcases a with p | e | v | l <;> rfl

section Count

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype H] (grp : H → E) [DecidableEq E]

/-! ### The first-order counts -/

section FirstOrder

omit [LinearOrder V] [Fintype H] in
/-- **The links of the plaquettes, counted**: with four links on every plaquette,
`Σ_e #{p | e ∈ p} = 4 #P`, the number of pairs of a link and a plaquette containing it in the
electric–magnetic commutator of arXiv:1804.02082, line 1150. -/
theorem sum_card_filter_mem_links [Fintype P] [Fintype E]
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) :
    ∑ e, ((univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) =
      4 * Fintype.card P := by
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]
  simp [hlinks, mul_comm]

omit [LinearOrder V] in
/-- With one link for every bond, `Σ_l #(links of l) = #E`. -/
theorem sum_card_bondLinks [Fintype E] (hbl : ∀ l, K.bondLinks grp l = {l}) :
    ∑ l, ((K.bondLinks grp l).card : ℝ) = Fintype.card E := by
  simp [hbl]

variable {grp} in
/-- With one link for every bond and classes of disjoint bonds, two bonds meet exactly when they
share an end point. -/
theorem bondsMeet_iff [Fintype E] {q : ℕ} {cls : E → Fin q} (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplittingLE (K.bondVertices grp) cls) (l l' : E) :
    K.BondsMeet grp l l' ↔ ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') := by
  rw [BondsMeet, hbl, hbl, disjoint_singleton, not_not, hm.not_disjoint_or_eq_iff]

/-- **The meeting pairs of bonds in different classes**: for classes that are perfect matchings,
the pairs of meeting bonds `l`, `l'` with `cls l < cls l'` number `#V q (q - 1)/2`, the count of
the gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of arXiv:1804.02082, line 1120. -/
theorem sum_card_meet_lt [Fintype V] [Fintype E] {q : ℕ} (cls : E → Fin q)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplitting (K.bondVertices grp) cls) :
    ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ K.BondsMeet grp l l').card : ℝ) =
      Fintype.card V * (q * (q - 1) / 2) := by
  simp only [K.bondsMeet_iff hbl hm.toIsMatchingSplittingLE, hm.card_meet_lt, ← mul_sum]
  rw [hm.two_mul_sum fun k ↦ ((univ.filter fun j ↦ k < j).card : ℝ), sum_card_lt]

end FirstOrder

/-! ### The second-order count, by its first term -/

variable [Fintype V] [Fintype P] [Fintype E] {q : ℕ} (cls : E → Fin q)

/-- The weighted count of `TermsInteract`, as a sum over the first term. -/
local notation "𝒩" => ProductFormula.nestedCommutatorSumAt (splitGroup cls) (K.TermsInteract grp)

/-- Evaluate the relations "in a later part", "in the same part" and `TermsInteract` for the four
kinds of terms, when the bonds are the links. -/
local macro "unfold_count" hbl:ident : tactic => `(tactic|
  (rw [ProductFormula.nestedCommutatorSumAt]
   simp only [sum_filter_sum_elim]
   simp [Fin.lt_def, Fin.ext_iff, -Fin.val_fin_lt, val_splitGroup, TermsInteract, TermsMeet,
     splitVertices, splitLinks, isMagneticBond, $hbl:ident]))

section Weight

variable (ν : P ⊕ E ⊕ V ⊕ E → P ⊕ E ⊕ V ⊕ E → P ⊕ E ⊕ V ⊕ E → ℝ)

/-- **The triples starting with a plaquette**: `[[B_p, E_e], E_{e'}]`, `[[B_p, E_e], h_e]` and
`[[B_p, E_e], B_{p'}]`, for `e` and `e'` on `p` and `p'` meeting `p`. arXiv:1804.02082,
lines 1159–1160. -/
theorem nestedCommutatorSumAt_inl (hbl : ∀ l, K.bondLinks grp l = {l}) (p : P) :
    𝒩 ν (.inl p) = ∑ e ∈ (K.plaquette p).2.links,
      (∑ e' ∈ (K.plaquette p).2.links, ν (.inl p) (.inr (.inl e)) (.inr (.inl e')) +
        ν (.inl p) (.inr (.inl e)) (.inr (.inr (.inr e))) +
        (∑ p' with ¬Disjoint (K.plaquette p).2.links (K.plaquette p').2.links,
          ν (.inl p) (.inr (.inl e)) (.inl p')) / 2) := by
  unfold_count hbl
  refine sum_congr rfl fun e he ↦ ?_
  have h₁ (e') : (e' ∈ (K.plaquette p).2.links ∨ e = e') ↔ e' ∈ (K.plaquette p).2.links := by
    grind
  have h₂ (p') : (¬Disjoint (K.plaquette p).2.links (K.plaquette p').2.links ∨
      e ∈ (K.plaquette p').2.links) ↔
        ¬Disjoint (K.plaquette p).2.links (K.plaquette p').2.links :=
    or_iff_left_of_imp fun h ↦ not_disjoint_iff.mpr ⟨e, he, h⟩
  simp [h₁, h₂, filter_eq]

variable (hbl : ∀ l, K.bondLinks grp l = {l})
  (hm : IsMatchingSplittingLE (K.bondVertices grp) cls)
include hbl hm

/-- **The triples starting with an electric term**: `[[E_e, h_e], M_v]`, `[[E_e, h_e], h_l]` and
`[[E_e, h_e], E_e]`, for `v` an end point of `e` and `l` meeting `e`. arXiv:1804.02082,
lines 1161–1162. -/
theorem nestedCommutatorSumAt_link (e : E) :
    𝒩 ν (.inr (.inl e)) = ∑ v ∈ K.bondVertices grp e,
      ν (.inr (.inl e)) (.inr (.inr (.inr e))) (.inr (.inr (.inl v))) +
        ∑ l with ¬Disjoint (K.bondVertices grp e) (K.bondVertices grp l),
          ν (.inr (.inl e)) (.inr (.inr (.inr e))) (.inr (.inr (.inr l))) +
        ν (.inr (.inl e)) (.inr (.inr (.inr e))) (.inr (.inl e)) / 2 := by
  unfold_count hbl
  have h (l) : (e = l ∨ ¬Disjoint (K.bondVertices grp e) (K.bondVertices grp l) ∨ e = l) ↔
      ¬Disjoint (K.bondVertices grp e) (K.bondVertices grp l) := by
    have := hm.not_disjoint_or_eq_iff e l
    tauto
  simp [filter_eq, h]

/-- **The triples starting with a mass term**: `[[M_v, h_l], h_{l'}]` and `[[M_v, h_l], M_w]`, for
`l` a bond at `v`, `l'` meeting `l` and `w` an end point of `l`. arXiv:1804.02082,
lines 1163–1164. -/
theorem nestedCommutatorSumAt_vertex (v : V) :
    𝒩 ν (.inr (.inr (.inl v))) = ∑ l with v ∈ K.bondVertices grp l,
      (∑ l' with ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l'),
        ν (.inr (.inr (.inl v))) (.inr (.inr (.inr l))) (.inr (.inr (.inr l'))) +
        (∑ w ∈ K.bondVertices grp l,
          ν (.inr (.inr (.inl v))) (.inr (.inr (.inr l))) (.inr (.inr (.inl w)))) / 2) := by
  unfold_count hbl
  refine sum_congr rfl fun l hl ↦ ?_
  have hv := (mem_filter.mp hl).2
  have h₁ (l') : (v ∈ K.bondVertices grp l' ∨
      ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨ l = l') ↔
      ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') := by
    have := hm.not_disjoint_or_eq_iff l l'
    have := fun h : v ∈ K.bondVertices grp l' ↦ not_disjoint_iff.mpr ⟨v, hv, h⟩
    tauto
  have h₂ (w) : (v = w ∨ w ∈ K.bondVertices grp l) ↔ w ∈ K.bondVertices grp l := by grind
  simp [h₁, h₂]

/-- **The triples of three bonds**: `[[h_l, h_{l'}], h_c]` for `l'` in a later class meeting `l`,
and `c` meeting `l` or `l'`, in a later class or, with half the weight, in the class of `l`.
arXiv:1804.02082, lines 1171–1180. -/
theorem nestedCommutatorSumAt_bond (l : E) :
    𝒩 ν (.inr (.inr (.inr l))) = ∑ l' with cls l < cls l' ∧
      ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l'),
      (∑ c with cls l < cls c ∧ (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp c) ∨
          ¬Disjoint (K.bondVertices grp l') (K.bondVertices grp c)),
        ν (.inr (.inr (.inr l))) (.inr (.inr (.inr l'))) (.inr (.inr (.inr c))) +
        (∑ c with cls c = cls l ∧ (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp c) ∨
            ¬Disjoint (K.bondVertices grp l') (K.bondVertices grp c)),
          ν (.inr (.inr (.inr l))) (.inr (.inr (.inr l'))) (.inr (.inr (.inr c)))) / 2) := by
  unfold_count hbl
  simp only [hm.not_disjoint_or_eq_iff]

end Weight

/-! ### The second-order count without the vanishing triples -/

variable (β ε M lam d : ℝ)

/-- **The weighted count of the nonvanishing nested commutators, by numbers of bonds and
plaquettes.** Let every plaquette have four links, the bonds be the links and their classes be
matchings. Then the count of `TermsInteract` with the weights `vanishingNestedWeight` is the sum of
* `16 β ε² + 4 β ε λ d_U + 2 β² ε #{p' | e ∈ p'}` over the plaquettes `p` and the links `e` of `p`,
* `4 ε M λ d_U + 4 ε λ² d_U² #{l | l meets e} + 2 ε² λ d_U` over the links `e`,
* `2 ((#{l' | l' meets l} + 1) M λ² d_U + M² λ d_U)` over the bonds `l`, each counted from its two
  end points,
* `farCount l l' λ³ d_U` over the pairs of meeting bonds `l`, `l'` with `cls l < cls l'`.
arXiv:1804.02082, lines 1157–1182. -/
theorem nestedCommutatorSum_vanishingNestedWeight_eq_sum
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplittingLE (K.bondVertices grp) cls) :
    ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
        (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp)
          β ε M lam d) =
      ∑ p, ∑ e ∈ (K.plaquette p).2.links, (16 * β * ε ^ 2 + 4 * β * ε * lam * d +
          2 * β ^ 2 * ε * (univ.filter fun p' ↦ e ∈ (K.plaquette p').2.links).card) +
        ∑ e, (4 * ε * M * lam * d + 4 * ε * lam ^ 2 * d ^ 2 *
          (univ.filter fun l ↦ ¬Disjoint (K.bondVertices grp e) (K.bondVertices grp l)).card +
            2 * ε ^ 2 * lam * d) +
        2 * ∑ l, (((univ.filter fun l' ↦
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card + 1) *
            (M * lam ^ 2 * d) + M ^ 2 * lam * d) +
        ∑ l, ∑ l' with cls l < cls l' ∧ ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l'),
          farCount (K.bondVertices grp) cls l l' * (lam ^ 3 * d) := by
  rw [ProductFormula.nestedCommutatorSum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, ← hm.sum_vertex_sum_star, ← add_assoc, ← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [nestedCommutatorSumAt_inl K grp cls _ hbl]
    refine sum_congr rfl fun e he ↦ ?_
    have h (p') : (¬Disjoint (K.plaquette p).2.links (K.plaquette p').2.links ∧
        e ∈ (K.plaquette p').2.links) ↔ e ∈ (K.plaquette p').2.links :=
      and_iff_right_of_imp fun h ↦ not_disjoint_iff.mpr ⟨e, he, h⟩
    simp only [vanishingNestedWeight, IsVanishingTriple, sharpNestedWeight, ite_not]
    simp [hlinks, ← sum_filter, filter_filter, h]
    ring
  · refine sum_congr rfl fun e _ ↦ ?_
    rw [nestedCommutatorSumAt_link K grp cls _ hbl hm]
    simp [vanishingNestedWeight, IsVanishingTriple, sharpNestedWeight, hm.card_ends]
    ring
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [nestedCommutatorSumAt_vertex K grp cls _ hbl hm]
    refine sum_congr rfl fun l _ ↦ ?_
    have h (l' : E) : (if l = l' then 2 * M * lam ^ 2 * d else M * lam ^ 2 * d) =
        M * lam ^ 2 * d + if l = l' then M * lam ^ 2 * d else 0 := by split_ifs <;> ring
    have hl := (disjoint_self_iff_empty _).not.mp (hm.not_disjoint_self l)
    simp [vanishingNestedWeight, IsVanishingTriple, sharpNestedWeight, hm.card_ends, h, hl,
      sum_add_distrib]
    ring
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [nestedCommutatorSumAt_bond K grp cls _ hbl hm]
    refine sum_congr rfl fun l' _ ↦ ?_
    have h (c : E) := and_iff_right_of_imp (not_disjoint_or_of_not_disjoint_sdiff
      (s := K.bondVertices grp l) (s' := K.bondVertices grp l') (t := K.bondVertices grp c))
    simp only [vanishingNestedWeight, IsVanishingTriple, sharpNestedWeight, ← ite_not (p := _ ∧ _),
      ← sum_filter, filter_filter, and_assoc, h, sum_const, nsmul_eq_mul, farCount]
    ring

/-- **The weighted count of the nonvanishing nested commutators on a regular lattice.** Let every
plaquette have four links, every link lie in `ρ` plaquette terms, the bonds be the links and
their classes be perfect matchings (`IsMatchingSplitting`, as for the `2d` classes of
arXiv:1804.02082, line 401). Then the count of `TermsInteract` with the weights
`vanishingNestedWeight` is
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ #V q (2q M λ² d_U + M² λ d_U) + #V q (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`. On the periodic
hypercubic lattice (`#P = (d - 1) 𝒩_links`, `ρ = 4(d - 1)`, `#V = 𝒩_links/d`, `q = 2d`) the
coefficients of `β² ε` and `λ³` are those of `secondordertrott` (lines 579–586), obtained in
lines 1160 and 1171–1180. -/
theorem nestedCommutatorSum_vanishingNestedWeight_eq
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {ρ : ℕ}
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card = ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplitting (K.bondVertices grp) cls) :
    ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
        (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp)
          β ε M lam d) =
      Fintype.card P * (64 * β * ε ^ 2 + 16 * β * ε * lam * d + 8 * ρ * β ^ 2 * ε) +
        Fintype.card E * (4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
          2 * ε ^ 2 * lam * d) +
        Fintype.card V * q * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) +
        Fintype.card V * (q * (q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
  have hE := hm.two_mul_sum fun _ ↦ 1
  have hn := hm.two_mul_sum fun k ↦ 2 * ((univ.filter fun j ↦ k < j).card : ℝ) *
    (2 * ((univ.filter fun j ↦ k < j).card : ℝ) + 1)
  rw [sum_two_mul_card_lt_mul] at hn
  have hf (l : E) : ∑ l' with cls l < cls l' ∧
      ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l'),
      farCount (K.bondVertices grp) cls l l' * (lam ^ 3 * d) =
        2 * ((univ.filter fun j ↦ cls l < j).card : ℝ) *
          (2 * ((univ.filter fun j ↦ cls l < j).card : ℝ) + 1) * (lam ^ 3 * d) := by
    rw [sum_congr rfl fun l' hl' ↦ by
      rw [hm.card_far (mem_filter.mp hl').2.2 (mem_filter.mp hl').2.1], sum_const, nsmul_eq_mul,
      hm.card_meet_lt]
    ring
  rw [nestedCommutatorSum_vanishingNestedWeight_eq_sum K grp cls β ε M lam d hlinks hbl
    hm.toIsMatchingSplittingLE]
  simp only [hf, hdeg, hlinks, hm.card_meet, sum_const, nsmul_eq_mul, card_univ, mul_one,
    Fintype.card_fin, ← sum_mul] at hE hn ⊢
  push_cast
  linear_combination (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) * hE + lam ^ 3 * d / 2 * hn

end Count

end LGT.GaugeSystem.KogutSusskind
