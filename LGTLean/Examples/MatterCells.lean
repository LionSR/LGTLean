/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryBadCells
import LGTLean.Net.CellHistorySum

/-!
# Links and matter variables on a torus: three kinds of cells

On the `L × L` torus every link `e` has a variable `g_e ∈ G`, and every vertex `v` a matter variable
`φ_v ∈ G`, for any finite group `G`. The constraints are: a plaquette is flat
(`LGT.HistoryCells.Flat`), and a link from `x` to `y` is *aligned*, `g_e φ_y = φ_x`
(`LGT.MatterCells.Aligned`). A configuration has the weight `β` for each flat plaquette and `η` for
each aligned link (`LGT.MatterCells.weight`).

A cell is a plaquette with its four links and four vertices, `LGT.MatterCells.var`. There are three
kinds of good cells (`LGT.MatterCells.Kind`), by the variables that do not change in a slab: none
(confinement), the four links (topological order), and all eight variables (the Higgs phase).

* `LGT.MatterCells.share_le`: the energy inequality of one plaquette.
* `LGT.MatterCells.weight_mul_le`: **the energy inequality** for the torus. Let `A` be the weight of
  a link of the disordered type and `B` that of a vertex. If `Λ` is at least `β B`, `A² B` and
  `β η²`, which are the weights of the three phases per plaquette and step, and `w⁴ ≤ β, B`, then a
  configuration in which the variables of all satisfied constraints are in `S` has with the factors
  of the variables outside of `S` at most the weight `Λ ^ L² w ^ (- #(costly cells))`. No condition
  on the ratio of the couplings is needed.

This is section 4 of `docs/conjectures/large_group_two_fields.md`.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells

variable {G : Type*} [Group G] {L : ℕ}

/-! ### Variables and constraints -/

/-- The links and the vertices of the torus. -/
abbrev Var (L : ℕ) : Type := ((ZMod L × ZMod L) × Bool) ⊕ (ZMod L × ZMod L)

/-- The plaquettes and the links of the torus, as constraints. -/
abbrev Con (L : ℕ) : Type := (ZMod L × ZMod L) ⊕ ((ZMod L × ZMod L) × Bool)

/-- The end of a link. It begins at `e.1`. -/
def target (e : (ZMod L × ZMod L) × Bool) : ZMod L × ZMod L :=
  if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

/-- **The link is aligned with the matter variables at its ends.** -/
def Aligned (e : (ZMod L × ZMod L) × Bool) (U : Var L → G) : Prop :=
  U (.inl e) * U (.inr (target e)) = U (.inr e.1)

/-- The four vertices of a plaquette. -/
def corners (p : ZMod L × ZMod L) : Finset (ZMod L × ZMod L) :=
  {p, (p.1 + 1, p.2), (p.1 + 1, p.2 + 1), (p.1, p.2 + 1)}

/-- The links of a plaquette as variables. -/
def links (p : ZMod L × ZMod L) : Finset (Var L) := (plaquetteLinks p).map Embedding.inl

/-- The variables of a cell. -/
def var (p : ZMod L × ZMod L) : Finset (Var L) := links p ∪ (corners p).map Embedding.inr

/-- The constraints of a cell. -/
def con (p : ZMod L × ZMod L) : Finset (Con L) :=
  insert (.inl p) ((plaquetteLinks p).map Embedding.inr)

/-- The variables of a constraint. -/
def bd : Con L → Finset (Var L)
  | .inl p => links p
  | .inr e => {.inl e, .inr e.1, .inr (target e)}

/-- The constraint is satisfied. -/
def Sat : Con L → (Var L → G) → Prop
  | .inl p, U => Flat p fun e ↦ U (.inl e)
  | .inr e, U => Aligned e U

/-- **The three kinds of cells**, by the variables that do not change. -/
def Kind (p : ZMod L × ZMod L) (O : Finset (Var L)) : Prop := O = ∅ ∨ O = links p ∨ O = var p

theorem inl_mem_links {p : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool} :
    (.inl e : Var L) ∈ links p ↔ e ∈ plaquetteLinks p := by simp [links]

theorem inr_notMem_links {p v : ZMod L × ZMod L} : (.inr v : Var L) ∉ links p := by simp [links]

theorem inl_mem_var {p : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool} :
    (.inl e : Var L) ∈ var p ↔ e ∈ plaquetteLinks p := by simp [var, links]

theorem inr_mem_var {p v : ZMod L × ZMod L} : (.inr v : Var L) ∈ var p ↔ v ∈ corners p := by
  simp [var, links]

theorem mem_corners {p v : ZMod L × ZMod L} : v ∈ corners p ↔
    v = p ∨ v = (p.1 + 1, p.2) ∨ v = (p.1 + 1, p.2 + 1) ∨ v = (p.1, p.2 + 1) := by simp [corners]

theorem ends_mem_corners {p : ZMod L × ZMod L} {e : (ZMod L × ZMod L) × Bool}
    (he : e ∈ plaquetteLinks p) : e.1 ∈ corners p ∧ target e ∈ corners p := by
  rw [mem_corners, mem_corners]
  rcases mem_sideSet.1 he with rfl | rfl | rfl | rfl <;> simp [target]

theorem bd_subset_var (p : ZMod L × ZMod L) : ∀ c ∈ con p, bd c ⊆ var p := fun c hc ↦ by
  rcases c with p' | e
  · have h1 : p' = p := by simpa [con] using hc
    subst h1
    exact subset_union_left
  · have h1 : e ∈ plaquetteLinks p := by simpa [con] using hc
    have h2 := ends_mem_corners h1
    intro x hx
    simp only [bd, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [inl_mem_var.2 h1, inr_mem_var.2 h2.1, inr_mem_var.2 h2.2]

theorem sat_congr (c : Con L) (U U' : Var L → G) (h : ∀ x ∈ bd c, U x = U' x) :
    Sat c U → Sat c U' := by
  rcases c with p | e
  · exact (flat_congr fun e he ↦ h _ (inl_mem_links.2 he)).1
  · intro h1
    change U' (.inl e) * U' (.inr (target e)) = U' (.inr e.1)
    rw [← h (.inl e) (by simp [bd]), ← h (.inr (target e)) (by simp [bd]),
      ← h (.inr e.1) (by simp [bd])]
    exact h1

theorem card_links [NeZero L] (hL : 2 ≤ L) (p : ZMod L × ZMod L) : #(links p) = 4 := by
  rw [links, card_map]
  exact_mod_cast card_sideSet hL p

theorem card_var_le [NeZero L] (hL : 2 ≤ L) (p : ZMod L × ZMod L) : #(var p) ≤ 8 := by
  refine (card_union_le _ _).trans ?_
  rw [card_links hL, card_map]
  have : #(corners p) ≤ 4 := card_le_four
  omega

theorem card_bd_le [NeZero L] (hL : 2 ≤ L) (c : Con L) : #(bd c) ≤ 4 := by
  rcases c with p | e
  · exact (card_links hL p).le
  · exact (card_le_three (a := (.inl e : Var L)) (b := .inr e.1) (c := .inr (target e))).trans
      (by norm_num)

theorem target_ne [Fact (1 < L)] (e : (ZMod L × ZMod L) × Bool) : target e ≠ e.1 := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> simp [target]

/-- **A satisfied constraint determines each of its variables.** -/
theorem sat_unique [Fintype G] [DecidableEq G] [NeZero L] (hL : 2 ≤ L) (c : Con L) (x : Var L)
    (hx : x ∈ bd c) (U : Var L → G) (a a' : G) (h : Sat c (update U x a))
    (h' : Sat c (update U x a')) : a = a' := by
  have : Fact (1 < L) := ⟨hL⟩
  rcases c with p | e
  · obtain ⟨e, he, rfl⟩ := mem_map.1 hx
    have h1 : ∀ a, (fun e' ↦ update U (.inl e) a (.inl e')) =
        update (fun e' ↦ U (.inl e')) e a := fun a ↦ by
      funext e'
      by_cases h : e' = e
      · subst h; simp
      · rw [update_of_ne h, update_of_ne fun h' ↦ h (Sum.inl_injective h')]
    change Flat p (fun e' ↦ update U (.inl e) a (.inl e')) at h
    change Flat p (fun e' ↦ update U (.inl e) a' (.inl e')) at h'
    rw [h1] at h h'
    exact holonomy_update_unique hL p he _ a a' h h'
  · have h0 := target_ne e
    have h1 : (.inr (target e) : Var L) ≠ .inr e.1 := fun h ↦ h0 (Sum.inr_injective h)
    simp only [bd, mem_insert, mem_singleton] at hx
    change update U x a (.inl e) * update U x a (.inr (target e)) = update U x a (.inr e.1) at h
    change update U x a' (.inl e) * update U x a' (.inr (target e)) =
      update U x a' (.inr e.1) at h'
    rcases hx with rfl | rfl | rfl
    · simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] at h h'
      exact mul_right_cancel (h.trans h'.symm)
    · simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne,
        update_of_ne h1] at h h'
      exact h.symm.trans h'
    · simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne,
        update_of_ne h1.symm] at h h'
      exact mul_left_cancel (h.trans h'.symm)

/-! ### The number of the constraints -/

section Count

variable {ℓ : ℕ} [NeZero ℓ]

open scoped Classical in
/-- A variable is in at most four constraints. -/
theorem card_con_le (x : Var (2 * ℓ)) : #(univ.filter fun c : Con (2 * ℓ) ↦ x ∈ bd c) ≤ 4 := by
  rcases x with e | v
  · have h1 : (univ.filter fun c : Con (2 * ℓ) ↦ (.inl e : Var (2 * ℓ)) ∈ bd c) ⊆
        ((univ.filter fun p ↦ e ∈ plaquetteLinks p).map Embedding.inl) ∪ {.inr e} := fun c hc ↦ by
      have h2 := (mem_filter.1 hc).2
      rcases c with p | e'
      · exact mem_union_left _ (mem_map.2 ⟨p, mem_filter.2 ⟨mem_univ _, inl_mem_links.1 h2⟩, rfl⟩)
      · have : e = e' := by simpa [bd] using h2
        subst this
        exact mem_union_right _ (mem_singleton_self _)
    have h2 : #(univ.filter fun p ↦ e ∈ plaquetteLinks p) ≤ 2 := by convert card_plaqs_at_le e
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_map, card_singleton] at h3
    omega
  · have h1 : (univ.filter fun c : Con (2 * ℓ) ↦ (.inr v : Var (2 * ℓ)) ∈ bd c) ⊆
        {.inr (v, false), .inr (v, true), .inr ((v.1 - 1, v.2), false),
          .inr ((v.1, v.2 - 1), true)} := fun c hc ↦ by
      have h2 := (mem_filter.1 hc).2
      rcases c with p | ⟨u, k⟩
      · exact absurd h2 inr_notMem_links
      · simp only [bd, mem_insert, mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq] at h2
        cases k <;> rcases h2 with rfl | rfl <;> simp [target]
    exact (card_le_card h1).trans card_le_four

theorem card_nearLinks_le (x : Var (2 * ℓ)) :
    #(LinkHistory.nearLinks (bd (L := 2 * ℓ)) x) ≤ 16 := by
  classical
  have h1 : LinkHistory.nearLinks (bd (L := 2 * ℓ)) x ⊆
      (univ.filter fun c : Con (2 * ℓ) ↦ x ∈ bd c).biUnion bd := fun f hf ↦ by
    obtain ⟨c, h1, h2⟩ : ∃ c, x ∈ bd c ∧ f ∈ bd c := by
      unfold LinkHistory.nearLinks at hf
      simpa using hf
    exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 4 fun c _ ↦
    card_bd_le two_le c).trans ?_)
  have h2 := card_con_le x
  have h3 : #(univ.filter fun c : Con (2 * ℓ) ↦ x ∈ bd c) ≤ 4 := by convert h2
  omega

end Count

/-! ### The energy inequality -/

/-- The exponents of one plaquette: `i` links and `j` vertices of the ordered type, `t` aligned
links. -/
theorem share_pow_le {β η A B Λ w : ℝ} (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : β * B ≤ Λ) (h2 : A ^ 2 * B ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w) (hwβ : w ^ 4 ≤ β)
    (hwB : w ^ 4 ≤ B) {i j t f c : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hti : t ≤ i) (htj : t ≤ j)
    (hf : f = 0 ∨ f = 1 ∧ i = 4) (hc : c = 0 ∨ c = 1 ∧ (f = 0 ∧ 1 ≤ i ∨ t + 1 ≤ j)) :
    β ^ (4 * f) * (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * B ^ (4 - j) * (w ^ 4) ^ c ≤ Λ ^ 4 := by
  have hβ0 : 0 < β := by linarith
  have hB0 : 0 < B := by linarith
  have hw0 : 0 < w := by linarith
  -- the mean of the three phases
  have h4 : (β * η ^ 2) ^ t * (A ^ 2 * B) ^ (4 - i) * (β * B) ^ (i - t) ≤ Λ ^ 4 := by
    have h5 : Λ ^ 4 = Λ ^ t * Λ ^ (4 - i) * Λ ^ (i - t) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hΛ : 0 ≤ Λ := le_trans (by positivity) h1
    rw [h5]
    gcongr
  refine le_trans ?_ h4
  have h5 : (β * η ^ 2) ^ t * (A ^ 2 * B) ^ (4 - i) * (β * B) ^ (i - t) =
      β ^ (4 * f) * (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * B ^ (4 - j) *
        (β ^ (i - 4 * f) * B ^ (j - t)) := by
    have e1 : β ^ t * β ^ (i - t) = β ^ (4 * f) * β ^ (i - 4 * f) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have e2 : B ^ (4 - i) * B ^ (i - t) = B ^ (4 - j) * B ^ (j - t) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [mul_pow, mul_pow, mul_pow]
    linear_combination (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * (B ^ (4 - i) * B ^ (i - t)) * e1 +
      (η ^ 2) ^ t * (A ^ 2) ^ (4 - i) * (β ^ (4 * f) * β ^ (i - 4 * f)) * e2
  rw [h5]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 : 1 ≤ β ^ (i - 4 * f) := one_le_pow₀ hβ
  have h7 : 1 ≤ B ^ (j - t) := one_le_pow₀ hB
  rcases hc with rfl | ⟨rfl, ⟨rfl, hi1⟩ | hj1⟩
  · rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le h6 h7
  · rw [pow_one]
    exact (hwβ.trans (le_self_pow₀ hβ (by omega))).trans (le_mul_of_one_le_right (by positivity) h7)
  · rw [pow_one]
    exact (hwB.trans (le_self_pow₀ hB (by omega))).trans (le_mul_of_one_le_left (by positivity) h6)

/-- Four links in a circle: if as many links as vertices are marked, and the ends of marked links
are marked, then none or all are marked. -/
theorem circle_cases : ∀ a₁ a₂ a₃ a₄ u₁ u₂ u₃ u₄ : Bool, (a₁ → u₁ ∧ u₂) → (a₂ → u₂ ∧ u₃) →
    (a₃ → u₄ ∧ u₃) → (a₄ → u₁ ∧ u₄) →
      a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat ≤ u₁.toNat + u₂.toNat + u₃.toNat + u₄.toNat ∧
      (¬ a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat + 1 ≤
          u₁.toNat + u₂.toNat + u₃.toNat + u₄.toNat →
        (u₁ = false ∧ u₂ = false ∧ u₃ = false ∧ u₄ = false) ∨
          (u₁ ∧ u₂ ∧ u₃ ∧ u₄ ∧ a₁ ∧ a₂ ∧ a₃ ∧ a₄)) := by
  intro a₁ a₂ a₃ a₄
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> intro u₁ u₂ u₃ u₄ <;>
    cases u₁ <;> cases u₂ <;> cases u₃ <;> cases u₄ <;> simp

theorem prod_ite_pow (c : ℝ) (a₁ a₂ a₃ a₄ : Bool) :
    (if a₁ then c else 1) * (if a₂ then c else 1) * (if a₃ then c else 1) *
      (if a₄ then c else 1) = c ^ (a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> simp <;> ring

theorem prod_ite_pow' (c : ℝ) (a₁ a₂ a₃ a₄ : Bool) :
    (if a₁ then 1 else c) * (if a₂ then 1 else c) * (if a₃ then 1 else c) *
      (if a₄ then 1 else c) = c ^ (4 - (a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat)) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> simp <;> ring

/-- A product over the links of all plaquettes. -/
theorem prod_four_links [NeZero L] (f : (ZMod L × ZMod L) × Bool → ℝ) :
    ∏ p : ZMod L × ZMod L, f (p, false) * f ((p.1 + 1, p.2), true) * f ((p.1, p.2 + 1), false) *
      f (p, true) = ∏ e, f e ^ 2 := by
  have h1 : ∏ v : ZMod L × ZMod L, f ((v.1 + 1, v.2), true) = ∏ v, f (v, true) :=
    Equiv.prod_comp ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl (ZMod L)))
      fun v ↦ f (v, true)
  have h2 : ∏ v : ZMod L × ZMod L, f ((v.1, v.2 + 1), false) = ∏ v, f (v, false) :=
    Equiv.prod_comp ((Equiv.refl (ZMod L)).prodCongr (Equiv.addRight (1 : ZMod L)))
      fun v ↦ f (v, false)
  have h3 : ∏ e, f e ^ 2 = (∏ v, f (v, true) ^ 2) * ∏ v, f (v, false) ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, prod_mul_distrib]
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, h1, h2, h3, prod_pow, prod_pow]
  ring

/-- A product over the vertices of all plaquettes. -/
theorem prod_four_corners [NeZero L] (f : ZMod L × ZMod L → ℝ) :
    ∏ p : ZMod L × ZMod L, f p * f (p.1 + 1, p.2) * f (p.1 + 1, p.2 + 1) * f (p.1, p.2 + 1) =
      ∏ v, f v ^ 4 := by
  have h1 : ∏ v : ZMod L × ZMod L, f (v.1 + 1, v.2) = ∏ v, f v :=
    Equiv.prod_comp ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl (ZMod L))) f
  have h2 : ∏ v : ZMod L × ZMod L, f (v.1, v.2 + 1) = ∏ v, f v :=
    Equiv.prod_comp ((Equiv.refl (ZMod L)).prodCongr (Equiv.addRight (1 : ZMod L))) f
  have h3 : ∏ v : ZMod L × ZMod L, f (v.1 + 1, v.2 + 1) = ∏ v, f v :=
    Equiv.prod_comp ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.addRight (1 : ZMod L))) f
  simp only [prod_mul_distrib, h1, h2, h3, prod_pow]
  ring

open scoped Classical in
/-- **The weight of a configuration.** -/
def weight [NeZero L] (β η : ℝ) (U : Var L → G) : ℝ :=
  (∏ p, if Flat p (fun e ↦ U (.inl e)) then β else 1) * ∏ e, if Aligned e U then η else 1

open scoped Classical in
/-- **The share of one plaquette**, to the fourth power: the weights of its constraints, the factors
`A` and `B` of its links and vertices outside of `S`, and `w` if it is costly for the kinds `K`. -/
def share [NeZero L] (K : ZMod L × ZMod L → Finset (Var L) → Prop) (β η A B w : ℝ)
    (S : Finset (Var L)) (U : Var L → G) (p : ZMod L × ZMod L) : ℝ :=
  (if Flat p (fun e ↦ U (.inl e)) then β else 1) ^ 4 *
    ((if Aligned (p, false) U then η ^ 2 else 1) *
      (if Aligned ((p.1 + 1, p.2), true) U then η ^ 2 else 1) *
      (if Aligned ((p.1, p.2 + 1), false) U then η ^ 2 else 1) *
      (if Aligned (p, true) U then η ^ 2 else 1)) *
    ((if (.inl (p, false) : Var L) ∈ S then 1 else A ^ 2) *
      (if (.inl ((p.1 + 1, p.2), true) : Var L) ∈ S then 1 else A ^ 2) *
      (if (.inl ((p.1, p.2 + 1), false) : Var L) ∈ S then 1 else A ^ 2) *
      (if (.inl (p, true) : Var L) ∈ S then 1 else A ^ 2)) *
    ((if (.inr p : Var L) ∈ S then 1 else B) *
      (if (.inr (p.1 + 1, p.2) : Var L) ∈ S then 1 else B) *
      (if (.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S then 1 else B) *
      (if (.inr (p.1, p.2 + 1) : Var L) ∈ S then 1 else B)) *
    (if LinkHistory.IsCostly bd Sat var con K p S U then w ^ 4 else 1)

open scoped Classical in
/-- **The energy inequality of one plaquette.** `S` contains the variables of all satisfied
constraints. -/
theorem share_le [NeZero L] {β η A B Λ w : ℝ} (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : β * B ≤ Λ) (h2 : A ^ 2 * B ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w) (hwβ : w ^ 4 ≤ β)
    (hwB : w ^ 4 ≤ B) {S : Finset (Var L)} {U : Var L → G} (hS : ∀ c, Sat c U → bd c ⊆ S)
    (p : ZMod L × ZMod L) : share Kind β η A B w S U p ≤ Λ ^ 4 := by
  unfold share
  -- the ends of aligned links and the links of flat plaquettes
  have ha : ∀ e, Aligned e U →
      (.inl e : Var L) ∈ S ∧ (.inr e.1 : Var L) ∈ S ∧ (.inr (target e) : Var L) ∈ S :=
    fun e he ↦ by
      have h := hS (.inr e) he
      exact ⟨h (by simp [bd]), h (by simp [bd]), h (by simp [bd])⟩
  have hfl : Flat p (fun e ↦ U (.inl e)) → ∀ e ∈ plaquetteLinks p, (.inl e : Var L) ∈ S := fun h e
      he ↦
    hS (.inl p) h (inl_mem_links.2 he)
  have ha1 := ha (p, false)
  have ha2 := ha ((p.1 + 1, p.2), true)
  have ha3 := ha ((p.1, p.2 + 1), false)
  have ha4 := ha (p, true)
  simp only [target, ite_true, Bool.false_eq_true, ite_false] at ha1 ha2 ha3 ha4
  have hc := circle_cases (decide (Aligned (p, false) U))
    (decide (Aligned ((p.1 + 1, p.2), true) U))
    (decide (Aligned ((p.1, p.2 + 1), false) U)) (decide (Aligned (p, true) U))
    (decide ((.inr p : Var L) ∈ S)) (decide ((.inr (p.1 + 1, p.2) : Var L) ∈ S))
    (decide ((.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S)) (decide ((.inr (p.1, p.2 + 1) : Var L) ∈ S))
    (by simpa using fun h ↦ (ha1 h).2) (by simpa using fun h ↦ (ha2 h).2)
    (by simpa using fun h ↦ (ha3 h).2) (by simpa using fun h ↦ (ha4 h).2)
  have e1 := prod_ite_pow (η ^ 2) (decide (Aligned (p, false) U))
    (decide (Aligned ((p.1 + 1, p.2), true) U))
    (decide (Aligned ((p.1, p.2 + 1), false) U)) (decide (Aligned (p, true) U))
  have e2 := prod_ite_pow' (A ^ 2) (decide ((.inl (p, false) : Var L) ∈ S))
    (decide ((.inl ((p.1 + 1, p.2), true) : Var L) ∈ S))
    (decide ((.inl ((p.1, p.2 + 1), false) : Var L) ∈ S)) (decide ((.inl (p, true) : Var L) ∈ S))
  have e3 := prod_ite_pow' B (decide ((.inr p : Var L) ∈ S))
    (decide ((.inr (p.1 + 1, p.2) : Var L) ∈ S))
    (decide ((.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S)) (decide ((.inr (p.1, p.2 + 1) : Var L) ∈ S))
  simp only [decide_eq_true_eq] at e1 e2 e3
  rw [e1, e2, e3]
  set t := (decide (Aligned (p, false) U)).toNat +
    (decide (Aligned ((p.1 + 1, p.2), true) U)).toNat +
    (decide (Aligned ((p.1, p.2 + 1), false) U)).toNat +
      (decide (Aligned (p, true) U)).toNat with ht
  set i := (decide ((.inl (p, false) : Var L) ∈ S)).toNat +
    (decide ((.inl ((p.1 + 1, p.2), true) : Var L) ∈ S)).toNat +
    (decide ((.inl ((p.1, p.2 + 1), false) : Var L) ∈ S)).toNat +
      (decide ((.inl (p, true) : Var L) ∈ S)).toNat with hi
  set j := (decide ((.inr p : Var L) ∈ S)).toNat +
    (decide ((.inr (p.1 + 1, p.2) : Var L) ∈ S)).toNat +
    (decide ((.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S)).toNat +
      (decide ((.inr (p.1, p.2 + 1) : Var L) ∈ S)).toNat with hj
  have hb : ∀ b : Bool, b.toNat ≤ 1 := Bool.toNat_le
  have hi4 : i ≤ 4 := by
    have := hb (decide ((.inl (p, false) : Var L) ∈ S))
    have := hb (decide ((.inl ((p.1 + 1, p.2), true) : Var L) ∈ S))
    have := hb (decide ((.inl ((p.1, p.2 + 1), false) : Var L) ∈ S))
    have := hb (decide ((.inl (p, true) : Var L) ∈ S))
    omega
  have hj4 : j ≤ 4 := by
    have := hb (decide ((.inr p : Var L) ∈ S))
    have := hb (decide ((.inr (p.1 + 1, p.2) : Var L) ∈ S))
    have := hb (decide ((.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S))
    have := hb (decide ((.inr (p.1, p.2 + 1) : Var L) ∈ S))
    omega
  have hmono : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P → Q) →
      (decide P).toNat ≤ (decide Q).toNat := fun {P Q} _ _ h ↦ by
    by_cases hP : P
    · simp [hP, h hP]
    · simp [hP]
  have hti : t ≤ i := by
    have := hmono fun h ↦ (ha1 h).1
    have := hmono fun h ↦ (ha2 h).1
    have := hmono fun h ↦ (ha3 h).1
    have := hmono fun h ↦ (ha4 h).1
    omega
  -- all links are of the ordered type
  have hi4' : (∀ e ∈ plaquetteLinks p, (.inl e : Var L) ∈ S) → i = 4 := fun h ↦ by
    simp [hi, h (p, false) (by simp [plaquetteLinks]), h ((p.1 + 1, p.2), true) (by simp
        [plaquetteLinks]),
      h ((p.1, p.2 + 1), false) (by simp [plaquetteLinks]), h (p, true) (by simp [plaquetteLinks])]
  set f := if Flat p (fun e ↦ U (.inl e)) then 1 else 0 with hf
  have e4 : (if Flat p (fun e ↦ U (.inl e)) then β else 1) ^ 4 = β ^ (4 * f) := by
    rw [hf]
    split_ifs <;> simp
  set c := if LinkHistory.IsCostly bd Sat var con Kind p S U then 1 else 0 with hcd
  have e5 : (if LinkHistory.IsCostly bd Sat var con Kind p S U then w ^ 4 else 1) =
      (w ^ 4) ^ c := by
    rw [hcd]
    split_ifs <;> simp
  rw [e4, e5]
  refine share_pow_le hβ hη hA hB h1 h2 h3 hw hwβ hwB hi4 hj4 hti hc.1 ?_ ?_
  · by_cases h : Flat p (fun e ↦ U (.inl e))
    · exact .inr ⟨by rw [hf, ite_eq_left h], hi4' (hfl h)⟩
    · exact .inl (by rw [hf, ite_eq_right h])
  by_cases hcost : LinkHistory.IsCostly bd Sat var con Kind p S U
  swap
  · exact .inl (by rw [hcd, ite_eq_right hcost])
  refine .inr ⟨by rw [hcd, ite_eq_left hcost], ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hno1, hno2⟩ := hno
  refine absurd hcost ?_
  have hc2 := hc.2 (not_le.2 hno2)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc2
  -- the vertices of the cell
  have hvert : ∀ v ∈ corners p, ∀ Q : ZMod L × ZMod L → Prop, Q p → Q (p.1 + 1, p.2) →
      Q (p.1 + 1, p.2 + 1) → Q (p.1, p.2 + 1) → Q v := fun v hv Q q1 q2 q3 q4 ↦ by
    rcases mem_corners.1 hv with rfl | rfl | rfl | rfl <;> assumption
  have hlink : ∀ e ∈ plaquetteLinks p, ∀ Q : (ZMod L × ZMod L) × Bool → Prop, Q (p, false) →
      Q ((p.1 + 1, p.2), true) → Q ((p.1, p.2 + 1), false) → Q (p, true) → Q e :=
    fun e he Q q1 q2 q3 q4 ↦ by
      rcases mem_sideSet.1 he with rfl | rfl | rfl | rfl <;> assumption
  rcases hc2 with ⟨v1, v2, v3, v4⟩ | ⟨v1, v2, v3, v4, l1, l2, l3, l4⟩
  · -- no vertex is of the ordered type
    have hv0 : ∀ v ∈ corners p, (.inr v : Var L) ∉ S := fun v hv ↦
      hvert v hv (fun v ↦ (.inr v : Var L) ∉ S) v1 v2 v3 v4
    by_cases h : Flat p (fun e ↦ U (.inl e))
    · -- topological order
      have h5 : var p ∩ S = links p := by
        ext x
        rcases x with e | v
        · rw [mem_inter, inl_mem_var, inl_mem_links]
          exact ⟨And.left, fun he ↦ ⟨he, hfl h e he⟩⟩
        · rw [mem_inter, inr_mem_var]
          exact ⟨fun h6 ↦ absurd h6.2 (hv0 v h6.1), fun h6 ↦ absurd h6 inr_notMem_links⟩
      rintro (h6 | ⟨c', hc', h6, h7⟩)
      · exact h6 (.inr (.inl h5))
      · rcases c' with p' | e
        · have h8 : p' = p := by simpa [con] using hc'
          subst h8
          exact h7 h
        · have h8 : e ∈ plaquetteLinks p := by simpa [con] using hc'
          exact hv0 _ (ends_mem_corners h8).1 (h6 (by simp [bd]))
    · -- confinement
      have hi0 : i = 0 := by
        have h6 : f = 0 := by rw [hf, ite_eq_right h]
        have := hno1 h6
        omega
      have hl0 : ∀ e ∈ plaquetteLinks p, (.inl e : Var L) ∉ S := fun e he ↦ by
        have h6 : ∀ {P : Prop} [Decidable P], (decide P).toNat = 0 → ¬ P := fun {P} _ h ↦ by
          simpa using h
        exact hlink e he (fun e ↦ (.inl e : Var L) ∉ S) (h6 (by omega)) (h6 (by omega))
          (h6 (by omega)) (h6 (by omega))
      rintro (h6 | ⟨c', hc', h6, h7⟩)
      · refine h6 (.inl (eq_empty_of_forall_notMem fun x hx ↦ ?_))
        obtain ⟨h8, h9⟩ := mem_inter.1 hx
        rcases x with e | v
        · exact hl0 e (inl_mem_var.1 h8) h9
        · exact hv0 v (inr_mem_var.1 h8) h9
      · rcases c' with p' | e
        · have h8 : p' = p := by simpa [con] using hc'
          subst h8
          exact hl0 (p', false) (by simp [plaquetteLinks]) (h6 (inl_mem_links.2 (by simp
              [plaquetteLinks])))
        · have h8 : e ∈ plaquetteLinks p := by simpa [con] using hc'
          exact hv0 _ (ends_mem_corners h8).1 (h6 (by simp [bd]))
  · -- the Higgs phase
    have hal : ∀ e ∈ plaquetteLinks p, Aligned e U := fun e he ↦
      hlink e he (fun e ↦ Aligned e U) l1 l2 l3 l4
    have hv1 : ∀ v ∈ corners p, (.inr v : Var L) ∈ S := fun v hv ↦
      hvert v hv (fun v ↦ (.inr v : Var L) ∈ S) v1 v2 v3 v4
    have h : Flat p (fun e ↦ U (.inl e)) := by
      have a1 : U (.inl (p, false)) * U (.inr (p.1 + 1, p.2)) = U (.inr p) := l1
      have a2 : U (.inl ((p.1 + 1, p.2), true)) * U (.inr (p.1 + 1, p.2 + 1)) =
        U (.inr (p.1 + 1, p.2)) := l2
      have a3 : U (.inl ((p.1, p.2 + 1), false)) * U (.inr (p.1 + 1, p.2 + 1)) =
        U (.inr (p.1, p.2 + 1)) := l3
      have a4 : U (.inl (p, true)) * U (.inr (p.1, p.2 + 1)) = U (.inr p) := l4
      rw [flat_iff]
      refine mul_right_cancel (b := U (.inr (p.1 + 1, p.2 + 1))) ?_
      rw [mul_assoc, a2, a1, mul_assoc, a3, a4]
    rintro (h6 | ⟨c', hc', -, h7⟩)
    · refine h6 (.inr (.inr (inter_eq_left.2 fun x hx ↦ ?_)))
      rcases x with e | v
      · exact hfl h e (inl_mem_var.1 hx)
      · exact hv1 v (inr_mem_var.1 hx)
    · rcases c' with p' | e
      · have h8 : p' = p := by simpa [con] using hc'
        subst h8
        exact h7 h
      · exact h7 (hal e (by simpa [con] using hc'))

/-- The weight of a variable of the disordered type. -/
def rate (A B : ℝ) : Var L → ℝ := Sum.elim (fun _ ↦ A) fun _ ↦ B

open scoped Classical in
/-- **The energy inequality from the shares of the plaquettes**, for any kinds `K`. -/
theorem weight_mul_le_of_share [NeZero L] {K : ZMod L × ZMod L → Finset (Var L) → Prop}
    {β η A B Λ w : ℝ} (hβ : 0 < β) (hη : 0 < η) (hA : 0 < A) (hB : 0 < B) (hΛ : 0 ≤ Λ) (hw : 0 < w)
    (S : Finset (Var L)) (U : Var L → G) (hS : ∀ p, share K β η A B w S U p ≤ Λ ^ 4) :
    weight β η U * ∏ x, (if x ∈ S then 1 else rate A B x) ≤
      Λ ^ Fintype.card (ZMod L × ZMod L) *
        w⁻¹ ^ #(LinkHistory.costlyCells bd Sat var con K S U) := by
  set n := #(LinkHistory.costlyCells bd Sat var con K S U) with hn
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hX : 0 ≤ weight β η U * ∏ x, (if x ∈ S then 1 else rate A B x) := by
    refine mul_nonneg (mul_nonneg (prod_nonneg fun p _ ↦ ?_) (prod_nonneg fun e _ ↦ ?_))
      (prod_nonneg fun x _ ↦ ?_)
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · rcases x with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;>
        split_ifs <;> positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have h4 := prod_le_prod₀ (s := (univ : Finset (ZMod L × ZMod L))) (fun p _ ↦ ?_)
    fun p _ ↦ hS p
  · rw [prod_const, card_univ] at h4
    unfold share at h4
    refine le_trans (le_of_eq ?_) (h4.trans_eq (by rw [← pow_mul, ← pow_mul, mul_comm]))
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
      prod_four_links fun e ↦ if Aligned e U then η ^ 2 else 1,
      prod_four_links fun e ↦ if (.inl e : Var L) ∈ S then 1 else A ^ 2,
      prod_four_corners fun v ↦ if (.inr v : Var L) ∈ S then 1 else B]
    have h5 : ∏ p : ZMod L × ZMod L,
        (if LinkHistory.IsCostly bd Sat var con K p S U then w ^ 4 else 1) = (w ^ 4) ^ n := by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      rfl
    rw [h5, weight, Fintype.prod_sum_type, mul_pow, mul_pow, mul_pow, mul_pow]
    simp only [rate, Sum.elim_inl, Sum.elim_inr, ← prod_pow]
    have h6 : ∀ (P : Prop) [Decidable P], (if P then η ^ 2 else 1) ^ 2 =
        (if P then η else 1) ^ 4 := fun P _ ↦ by split_ifs <;> ring
    have h7 : ∀ (P : Prop) [Decidable P], (if P then 1 else A ^ 2) ^ 2 =
        (if P then 1 else A) ^ 4 := fun P _ ↦ by split_ifs <;> ring
    simp only [h6, h7]
    rw [← pow_mul, ← pow_mul, mul_comm n 4]
    ring
  · unfold share
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_ <;>
      split_ifs <;> positivity

open scoped Classical in
/-- **The energy inequality.** See the module docstring. -/
theorem weight_mul_le [NeZero L] {β η A B Λ w : ℝ} (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (h1 : β * B ≤ Λ) (h2 : A ^ 2 * B ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w)
    (hwβ : w ^ 4 ≤ β) (hwB : w ^ 4 ≤ B) (S : Finset (Var L)) (U : Var L → G)
    (hS : ∀ c, Sat c U → bd c ⊆ S) :
    weight β η U * ∏ x, (if x ∈ S then 1 else rate A B x) ≤
      Λ ^ Fintype.card (ZMod L × ZMod L) *
        w⁻¹ ^ #(LinkHistory.costlyCells bd Sat var con Kind S U) := by
  exact weight_mul_le_of_share (by linarith) (by linarith) (by linarith) (by linarith)
    (le_trans (by positivity) h1) (by linarith) S U
    fun p ↦ share_le hβ hη hA hB h1 h2 h3 hw hwβ hwB hS p

end LGT.MatterCells

end
