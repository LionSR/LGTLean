/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupShell

/-!
# Open links that a gauge transformation removes

The random clusters of `LGTLean/Net/GroupShell.lean` for a finite abelian group `B` on a box. A
function `g` on the vertices gives the configuration `g(y) - g(x)` on the links from `x` to `y`,
which has the flux zero at every plaquette.

* `LGT.CubicCells.card_solutions_gauge`: **let `F` be a set of links such that all values on `F` are
  those of a function `g` on the vertices, whose configuration is zero at the open links. If the
  links in `F` are opened too, the number of solutions is divided by exactly `|B| ^ |F|`.**
* `LGT.CubicCells.mean_plaqs_gauge`: so the conditional law of the plaquettes, given the open links,
  is the same with and without `F`.
* `LGT.CubicCells.isGaugeFree_columns`: **links in one direction in the interior of a sub-box are
  free in this sense, whatever links outside of the interior are open, if they do not contain all
  links of a column from one face to the opposite face.**
* `LGT.CubicCells.ratio_eq_of_cluster`: a link `l` that is not open, with a vertex whose cluster of
  open links contains neither the other vertex of `l` nor a vertex with a given value: the
  configurations have the value zero at `l` with the probability `1 / |B|`.

This replaces, for all groups, the expansion for Ising spins in `LGTLean/Net/LinkRemoval.lean`. This
file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open GroupClusters

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B]

/-- The configuration of a function on the vertices. -/
def gradient (g : BoxVertex n → B) (l : BoxLink n) : B := g (linkDst l) - g (linkSrc l)

/-- **It has no flux.** -/
theorem flux_gradient (p : BoxPlaq n) (g : BoxVertex n → B) : flux B p (gradient g) = 0 := by
  have h1 : linkDst (plaqLinkA p) = linkSrc (plaqLinkB p) := rfl
  have h2 : linkDst (plaqLinkD p) = linkSrc (plaqLinkC p) := rfl
  have h3 : linkSrc (plaqLinkA p) = linkSrc (plaqLinkD p) := rfl
  have h4 : linkDst (plaqLinkB p) = linkDst (plaqLinkC p) := vertexPoint_injective (by
    rw [vertexPoint_linkDst, vertexPoint_linkDst, cellPoint_linkB, cellPoint_linkC]
    exact add_right_comm _ _ _)
  simp only [flux, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gradient, h1, h2, h3, h4]
  abel

/-- The values on `F` are free: they are those of gauge transformations that change nothing at the
open links. -/
def IsGaugeFree (B : Type*) [AddCommGroup B] (O : Finset (BoxPlaq n ⊕ BoxLink n))
    (F : Finset (BoxLink n)) : Prop :=
  ∀ τ : BoxLink n → B, ∃ g : BoxVertex n → B, (∀ l ∈ F, gradient g l = τ l) ∧
    ∀ l, .inr l ∈ O → gradient g l = 0

/-- Only the open links matter. -/
theorem IsGaugeFree.congr {O O' : Finset (BoxPlaq n ⊕ BoxLink n)} {F : Finset (BoxLink n)}
    (h : IsGaugeFree B O F) (hO : ∀ l, .inr l ∈ O' → .inr l ∈ O) : IsGaugeFree B O' F := fun τ ↦ by
  obtain ⟨g, h1, h2⟩ := h τ
  exact ⟨g, h1, fun l hl ↦ h2 l (hO l hl)⟩

/-- **Links that a gauge transformation removes.** See the module docstring. -/
theorem card_solutions_gauge {O : Finset (BoxPlaq n ⊕ BoxLink n)} {F : Finset (BoxLink n)}
    (h : IsGaugeFree B O F) : Nat.card (solutions (constraint B) O) =
      Nat.card B ^ #F * Nat.card (solutions (constraint B) (O ∪ F.map .inr)) := by
  let r : solutions (constraint B) O →+ (F → B) :=
    { toFun := fun σ l ↦ σ.val l
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hr : Function.Surjective r := fun τ ↦ by
    obtain ⟨g, h1, h2⟩ := h fun l ↦ if hl : l ∈ F then τ ⟨l, hl⟩ else 0
    refine ⟨⟨gradient g, mem_solutions.2 ?_⟩, funext fun l ↦ ?_⟩
    · rintro (p | l) he
      · exact flux_gradient p g
      · exact h2 l he
    · exact (h1 l l.property).trans (dite_eq_left l.property)
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective r hr).toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card (α := F), Fintype.card_coe] at h1
  rw [h1]
  congr 1
  refine Nat.card_congr
    { toFun := fun σ ↦ ⟨σ.val.val, mem_solutions.2 fun e he ↦ ?_⟩
      invFun := fun σ ↦ ⟨⟨σ.val, solutions_anti _ subset_union_left σ.property⟩, ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  · rcases mem_union.1 he with he | he
    · exact mem_solutions.1 σ.val.property e he
    · obtain ⟨l, hl, rfl⟩ := mem_map.1 he
      exact congrFun (AddMonoidHom.mem_ker.1 σ.property) ⟨l, hl⟩
  · exact AddMonoidHom.mem_ker.2 (funext fun l ↦ mem_solutions.1 σ.property (.inr l)
      (mem_union_right _ (mem_map_of_mem _ l.property)))

variable [Finite B]

theorem groupFactor_gauge {O : Finset (BoxPlaq n ⊕ BoxLink n)} {F : Finset (BoxLink n)}
    (h : IsGaugeFree B O F) :
    groupFactor n B O = (Nat.card B : ℝ) ^ #F * groupFactor n B (O ∪ F.map .inr) := by
  have h1 := card_solutions_gauge h
  change ((Nat.card (solutions (constraint B) O) : ℕ) : ℝ) =
    _ * ((Nat.card (solutions (constraint B) (O ∪ F.map .inr)) : ℕ) : ℝ)
  rw [h1]
  push_cast
  rfl

/-- The plaquettes among all elements. -/
def plaqCells (n : Fin 3 → ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) := univ.map .inl

/-- **The conditional law of the plaquettes, given the open links, does not see the links in `F`.**
-/
theorem mean_plaqs_gauge {D F : Finset (BoxLink n)} (h : IsGaugeFree B (D.map .inr) F)
    (p : BoxPlaq n ⊕ BoxLink n → ℝ) {H : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ}
    (hH : ∀ O O', O ∩ plaqCells n = O' ∩ plaqCells n → H O = H O') :
    FactorClusters.mean (groupFactor n B)
        (SpinClusters.outerValues (plaqCells n) p (D.map .inr)) H =
      FactorClusters.mean (groupFactor n B)
        (SpinClusters.outerValues (plaqCells n) p ((D ∪ F).map .inr)) H := by
  have hB : (Nat.card B : ℝ) ^ #F ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have hs : ∀ D' : Finset (BoxLink n), D'.map .inr \ plaqCells n =
      (D'.map .inr : Finset (BoxPlaq n ⊕ BoxLink n)) := fun D' ↦ by
    refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun e h1 h2 ↦ ?_)
    obtain ⟨l, -, rfl⟩ := mem_map.1 h1
    simp [plaqCells] at h2
  refine FactorClusters.mean_outerValues_congr _ hH hB fun A hA ↦ ?_
  rw [hs, hs, map_union, ← union_assoc]
  refine groupFactor_gauge (h.congr fun l hl ↦ ?_)
  rcases mem_union.1 hl with hl | hl
  · have h1 := hA hl
    simp [plaqCells] at h1
  · exact hl

/-- **One link**, `|B|` times more solutions without it. -/
theorem ratio_eq_of_cluster {O : Finset (BoxPlaq n ⊕ BoxLink n)} {l : BoxLink n}
    {C : Set (BoxVertex n)} (hC : ∀ l', .inr l' ∈ O → (linkSrc l' ∈ C ↔ linkDst l' ∈ C))
    (hl : ¬(linkSrc l ∈ C ↔ linkDst l ∈ C)) :
    groupFactor n B O = Nat.card B * groupFactor n B (insert (.inr l) O) := by
  classical
  have h : IsGaugeFree B O {l} := fun τ ↦ by
    by_cases h1 : linkDst l ∈ C
    · have h2 : linkSrc l ∉ C := fun h2 ↦ hl (iff_of_true h2 h1)
      refine ⟨fun x ↦ if x ∈ C then τ l else 0, fun l' hl' ↦ ?_, fun l' hl' ↦ ?_⟩
      · rw [mem_singleton.1 hl', gradient, ite_eq_left h1, ite_eq_right h2, sub_zero]
      · rw [gradient, if_congr (hC l' hl') rfl rfl, sub_self]
    · have h2 : linkSrc l ∈ C := by
        by_contra h2
        exact hl (iff_of_false h2 h1)
      refine ⟨fun x ↦ if x ∈ C then -τ l else 0, fun l' hl' ↦ ?_, fun l' hl' ↦ ?_⟩
      · rw [mem_singleton.1 hl', gradient, ite_eq_right h1, ite_eq_left h2, zero_sub, neg_neg]
      · rw [gradient, if_congr (hC l' hl') rfl rfl, sub_self]
  have h1 := groupFactor_gauge h
  rwa [card_singleton, pow_one, map_singleton, union_comm, ← insert_eq] at h1

/-! ### Columns -/

section

variable (τ : Fin 3)

/-- The link in the direction `τ` above the height `k` in the column of a vertex. -/
def columnLink (x : BoxVertex n) (k : ℕ) (h : k < n τ) : BoxLink n :=
  ⟨(Function.update x τ ⟨k, h.trans (Nat.lt_succ_self _)⟩, τ), by simpa using h⟩

theorem columnLink_update (x : BoxVertex n) (y : Fin (n τ + 1)) (k : ℕ) (h : k < n τ) :
    columnLink τ (Function.update x τ y) k h = columnLink τ x k h := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  simp [columnLink]

theorem columnLink_self {l : BoxLink n} (hl : l.val.2 = τ) :
    columnLink τ (linkSrc l) (linkSrc l τ) (by subst hl; exact l.property) = l := by
  subst hl
  refine Subtype.ext (Prod.ext ?_ rfl)
  simp [columnLink, linkSrc]

/-- The value at this link. -/
def columnValue (v : BoxLink n → B) (x : BoxVertex n) (k : ℕ) : B :=
  if h : k < n τ then v (columnLink τ x k h) else 0

omit [Finite B] in
/-- **Columns that are not open from face to face.** `O` are open elements outside of the interior
of a sub-box, `F` links in the interior in the direction `τ`, not all links of a column. -/
theorem isGaugeFree_columns {lo hi : Fin 3 → ℕ} (hhi : hi τ ≤ n τ)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hO : ∀ l, .inr l ∈ O → ¬InnerLink lo hi l) {F : Finset (BoxLink n)}
    (hF : ∀ l ∈ F, InnerLink lo hi l ∧ l.val.2 = τ)
    (hcol : ∀ x : BoxVertex n, ∃ k, ∃ h : k < n τ, lo τ ≤ k ∧ k < hi τ ∧ columnLink τ x k h ∉ F) :
    IsGaugeFree B O F := fun v ↦ by
  classical
  -- the links above `x` are all in `F`
  let top : BoxVertex n → Prop := fun x ↦ ∀ k, ∀ h : k < n τ, (x τ : ℕ) ≤ k → k < hi τ →
    columnLink τ x k h ∈ F
  let s : BoxVertex n → ℕ → B := fun x m ↦ ∑ k ∈ Ico (lo τ) m, columnValue τ v x k
  let g₀ : BoxVertex n → B := fun x ↦ s x (x τ) - if top x then s x (hi τ) else 0
  let g : BoxVertex n → B := fun x ↦ if ∀ j, lo j < (x j : ℕ) ∧ (x j : ℕ) < hi j then g₀ x else 0
  have hlow : ∀ x : BoxVertex n, (x τ : ℕ) = lo τ → g₀ x = 0 := fun x hx ↦ by
    have h1 : ¬top x := fun h ↦ by
      obtain ⟨k, hk, h2, h3, h4⟩ := hcol x
      exact h4 (h k hk (hx ▸ h2) h3)
    simp only [g₀, s]
    rw [ite_eq_right h1, hx, Ico_self, sum_empty, sub_zero]
  have hupp : ∀ x : BoxVertex n, (x τ : ℕ) = hi τ → g₀ x = 0 := fun x hx ↦ by
    have h1 : top x := fun k _ h2 h3 ↦ (Nat.not_lt.2 (hx ▸ h2) h3).elim
    simp only [g₀]
    rw [ite_eq_left h1, hx, sub_self]
  -- in the columns of the interior the formula holds at the two faces too
  have hg : ∀ x : BoxVertex n, (∀ j, j ≠ τ → lo j < (x j : ℕ) ∧ (x j : ℕ) < hi j) →
      lo τ ≤ (x τ : ℕ) ∧ (x τ : ℕ) ≤ hi τ → g x = g₀ x := fun x hx hx' ↦ by
    by_cases h1 : ∀ j, lo j < (x j : ℕ) ∧ (x j : ℕ) < hi j
    · exact ite_eq_left h1
    · have h2 : (x τ : ℕ) = lo τ ∨ (x τ : ℕ) = hi τ := by
        by_contra h2
        refine h1 fun j ↦ ?_
        by_cases hj : j = τ
        · subst hj; omega
        · exact hx j hj
      rw [show g x = 0 from ite_eq_right h1]
      exact (h2.elim (hlow x) (hupp x)).symm
  refine ⟨g, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨⟨h1, h2⟩, hτ⟩ := hF l hl
    subst hτ
    have h3 := h1 l.val.2
    rw [ite_eq_left rfl] at h3
    have e1 : (linkDst l l.val.2 : ℕ) = linkSrc l l.val.2 + 1 := by
      simp [linkDst, linkSrc, boxShift]
    have e2 : ∀ j, j ≠ l.val.2 → linkDst l j = linkSrc l j := fun j hj ↦ by
      simp [linkDst, linkSrc, boxShift, hj]
    have e3 : ∀ k h, columnLink l.val.2 (linkDst l) k h = columnLink l.val.2 (linkSrc l) k h :=
      fun k h ↦ columnLink_update _ _ _ _ _
    have e4 : ∀ m, s (linkDst l) m = s (linkSrc l) m := fun m ↦
      sum_congr rfl fun k _ ↦ by simp only [columnValue, e3]
    have h4 : columnLink l.val.2 (linkSrc l) (linkSrc l l.val.2) l.property = l :=
      columnLink_self _ rfl
    have e5 : top (linkDst l) ↔ top (linkSrc l) := by
      refine ⟨fun h k hk h5 h6 ↦ ?_, fun h k hk h5 h6 ↦ ?_⟩
      · rcases h5.eq_or_lt with h7 | h7
        · subst h7
          rwa [h4]
        · rw [← e3]
          exact h k hk (by rw [e1]; exact h7) h6
      · rw [e3]
        exact h k hk (by omega) h6
    rw [gradient, hg _ (fun j hj ↦ by rw [e2 j hj]; exact h2 j hj)
      (by rw [e1]; exact ⟨h3.1.trans (Nat.le_succ _), h3.2⟩),
      hg (linkSrc l) h2 ⟨h3.1, (Nat.le_succ _).trans h3.2⟩]
    have e6 : s (linkSrc l) (linkSrc l l.val.2 + 1) = s (linkSrc l) (linkSrc l l.val.2) + v l := by
      simp only [s]
      rw [sum_Ico_succ_top (show lo l.val.2 ≤ (linkSrc l l.val.2 : ℕ) from h3.1), columnValue,
        dite_eq_left (show (linkSrc l l.val.2 : ℕ) < n l.val.2 from l.property), h4]
    simp only [g₀, e4, e1, e6, if_congr e5 rfl rfl]
    abel
  · -- the links outside of the interior have their vertices outside of the interior
    have h1 : ∀ x, linkSrc l = x ∨ linkDst l = x → g x = 0 := fun x hx ↦ by
      refine ite_eq_right fun h2 ↦ ?_
      obtain ⟨j, hj⟩ := atFace_of_not_innerLink (hO l hl) hx fun j ↦ ⟨(h2 j).1.le, (h2 j).2.le⟩
      have := h2 j
      omega
    rw [gradient, h1 _ (.inr rfl), h1 _ (.inl rfl), sub_self]

end

end LGT.CubicCells
