/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells
import LGTLean.Net.GraphPotential
import LGTLean.Net.OrientedBox

/-!
# The linking theorem for a box, with coefficients in any abelian group

The links `BoxLink n` and the plaquettes `BoxPlaq n` of a finite box in three dimensions, with the
orientations of `LGTLean/Net/CubicCells.lean`: a link goes from `linkSrc` to `linkDst`, and the
boundary of the plaquette with the normal direction `k` runs through the link `k + 1`, the link
`k + 2`, and back. The coefficients are in an arbitrary abelian group `A`.

* `LGT.OrientedCells.boundary_eq_zero_iff`: a chain of plaquettes is closed if and only if it is
  `g (plaqDst p) - g (plaqSrc p)` for a function `g` on the cubes and the exterior.
* `LGT.OrientedCells.exists_boundary_eq`: a cycle in a sub-box is the boundary of a surface in this
  sub-box.
* `LGT.OrientedCells.exists_open_surface_iff`: **a cycle is the boundary of a chain of plaquettes
  that vanishes on `ω` if and only if a surface that it bounds has the total intersection zero with
  every closed path of cubes through the plaquettes in `ω`**, and the choice of the surface does not
  matter.

`LGTLean/Net/BoxCells.lean` has the first two modulo two. The statements mention no gauge theory;
the file moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT.OrientedCells

open CubicCells OrientedBox Linking

variable {A : Type*} [AddCommGroup A] {n : Fin 3 → ℕ}

/-- **The boundary of a chain of plaquettes.** -/
def boundary (n : Fin 3 → ℕ) (A : Type*) [AddCommGroup A] : (BoxPlaq n → A) →+ (BoxLink n → A) where
  toFun S l := ∑ p, (((if plaqLinkA p = l then S p else 0) - if plaqLinkC p = l then S p else 0) +
    ((if plaqLinkB p = l then S p else 0) - if plaqLinkD p = l then S p else 0))
  map_zero' := by
    funext l
    simp
  map_add' S S' := by
    funext l
    rw [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.add_apply, ite_add_zero]
    abel

/-- **The boundary of a chain of links.** -/
def linkBoundary (n : Fin 3 → ℕ) (A : Type*) [AddCommGroup A] :
    (BoxLink n → A) →+ (BoxVertex n → A) where
  toFun c x := ∑ l, ((if linkDst l = x then c l else 0) - if linkSrc l = x then c l else 0)
  map_zero' := by
    funext l
    simp
  map_add' S S' := by
    funext l
    rw [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.add_apply, ite_add_zero]
    abel

/-! ### Coordinates -/

theorem coeff_boundary (S : BoxPlaq n → A) (x : Fin 3 → ℤ) (i : Fin 3) :
    coeff (boundary n A S) (x, i) = (coeff S (x, i + 2) - coeff S (x - unit (i + 1), i + 2)) +
      (coeff S (x - unit (i + 2), i + 1) - coeff S (x, i + 1)) := by
  have h0 : ∀ (F : BoxPlaq n → BoxLink n),
      (∑ l, if cellPoint l = (x, i) then ∑ p, (if F p = l then S p else 0) else 0) =
        ∑ p, if cellPoint (F p) = (x, i) then S p else 0 := fun F ↦ by
    have h2 : ∀ l, (if cellPoint l = (x, i) then ∑ p, (if F p = l then S p else 0) else 0) =
        ∑ p, if cellPoint l = (x, i) then if F p = l then S p else 0 else 0 := fun l ↦ by
      split_ifs <;> simp
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_eq_single (F p) (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
    simp
  have h1 : coeff (boundary n A S) (x, i) =
      ((∑ p, if cellPoint (plaqLinkA p) = (x, i) then S p else 0) -
        ∑ p, if cellPoint (plaqLinkC p) = (x, i) then S p else 0) +
      ((∑ p, if cellPoint (plaqLinkB p) = (x, i) then S p else 0) -
        ∑ p, if cellPoint (plaqLinkD p) = (x, i) then S p else 0) := by
    simp only [← h0, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · simp only [boundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_sub_distrib, sum_add_distrib]
    · simp
  rw [h1]
  have hA : ∀ p : BoxPlaq n, cellPoint (plaqLinkA p) = (x, i) ↔
      cellPoint p = (x, i + 2) := fun p ↦ by
    obtain ⟨e1, e2, -⟩ := fin_add i p.val.2
    rw [cellPoint_linkA, Prod.mk.injEq, e1, Prod.ext_iff]
    rfl
  have hD : ∀ p : BoxPlaq n, cellPoint (plaqLinkD p) = (x, i) ↔
      cellPoint p = (x, i + 1) := fun p ↦ by
    obtain ⟨e1, e2, -⟩ := fin_add i p.val.2
    rw [cellPoint_linkD, Prod.mk.injEq, e2, Prod.ext_iff]
    rfl
  have hB : ∀ p : BoxPlaq n, cellPoint (plaqLinkB p) = (x, i) ↔
      cellPoint p = (x - unit (i + 2), i + 1) := fun p ↦ by
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fin_add i p.val.2
    rw [cellPoint_linkB, Prod.mk.injEq, e2, Prod.ext_iff, ← eq_sub_iff_add_eq]
    refine and_congr_left fun h ↦ ?_
    rw [h, e4]
  have hC : ∀ p : BoxPlaq n, cellPoint (plaqLinkC p) = (x, i) ↔
      cellPoint p = (x - unit (i + 1), i + 2) := fun p ↦ by
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fin_add i p.val.2
    rw [cellPoint_linkC, Prod.mk.injEq, e1, Prod.ext_iff, ← eq_sub_iff_add_eq]
    refine and_congr_left fun h ↦ ?_
    rw [h, e3]
  simp only [hA, hB, hC, hD]
  rfl

theorem linkBoundary_eq (c : BoxLink n → A) (x : BoxVertex n) :
    linkBoundary n A c x =
      ∑ i, (coeff c (vertexPoint x - unit i, i) - coeff c (vertexPoint x, i)) := by
  simp only [coeff, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have h1 : ∀ i, (cellPoint l = (vertexPoint x, i)) ↔ (linkSrc l = x ∧ l.val.2 = i) := fun i ↦ by
    rw [Prod.ext_iff, ← vertexPoint_injective.eq_iff]
    rfl
  have h2 : ∀ i, (cellPoint l = (vertexPoint x - unit i, i)) ↔ (linkDst l = x ∧ l.val.2 = i) :=
    fun i ↦ by
      rw [← vertexPoint_injective.eq_iff, vertexPoint_linkDst, ← eq_sub_iff_add_eq, Prod.ext_iff]
      refine and_congr_left fun h ↦ ?_
      change l.val.2 = i at h
      rw [h]
  simp only [h1, h2, sum_sub_distrib, ite_and]
  have h3 : ∀ P : Prop, [Decidable P] → (∑ i, if P then if l.val.2 = i then c l else 0 else 0) =
      if P then c l else 0 := fun P _ ↦ by
    split_ifs <;> simp
  rw [h3, h3]

/-- The three functions of a chain of links. -/
def toLinks (F : (Fin 3 → ℤ) × Fin 3 → A) : Links A :=
  ⟨fun i j l ↦ F (![i, j, l], 0), fun i j l ↦ F (![i, j, l], 1), fun i j l ↦ F (![i, j, l], 2)⟩

/-- The three functions of a chain of plaquettes; `LGT.OrientedBox` has the opposite orientation of
the plaquettes with the normal direction `1`. -/
def toPlaquettes (F : (Fin 3 → ℤ) × Fin 3 → A) : Plaquettes A :=
  ⟨fun i j l ↦ F (![i, j, l], 0), fun i j l ↦ -F (![i, j, l], 1), fun i j l ↦ F (![i, j, l], 2)⟩

/-- One function for a chain of plaquettes. -/
def ofPlaquettes (S : Plaquettes A) (q : (Fin 3 → ℤ) × Fin 3) : A :=
  ![S.yz (q.1 0) (q.1 1) (q.1 2), -S.xz (q.1 0) (q.1 1) (q.1 2), S.xy (q.1 0) (q.1 1) (q.1 2)] q.2

theorem toPlaquettes_ofPlaquettes (S : Plaquettes A) : toPlaquettes (ofPlaquettes S) = S := by
  refine Plaquettes.ext rfl ?_ rfl
  funext i j l
  exact neg_neg _

omit [AddCommGroup A] in
theorem toLinks_injective : Function.Injective (toLinks (A := A)) := fun F G h ↦ by
  funext ⟨x, i⟩
  rw [← vec_eta x]
  fin_cases i
  · exact congrFun (congrFun (congrFun (congrArg Links.x h) _) _) _
  · exact congrFun (congrFun (congrFun (congrArg Links.y h) _) _) _
  · exact congrFun (congrFun (congrFun (congrArg Links.z h) _) _) _

theorem toPlaquettes_injective : Function.Injective (toPlaquettes (A := A)) := fun F G h ↦ by
  funext ⟨x, i⟩
  rw [← vec_eta x]
  fin_cases i
  · exact congrFun (congrFun (congrFun (congrArg Plaquettes.yz h) _) _) _
  · exact neg_injective (congrFun (congrFun (congrFun (congrArg Plaquettes.xz h) _) _) _)
  · exact congrFun (congrFun (congrFun (congrArg Plaquettes.xy h) _) _) _

/-- **The boundary in the box is the boundary in the lattice.** -/
theorem toLinks_boundary (S : BoxPlaq n → A) :
    toLinks (coeff (boundary n A S)) = OrientedBox.boundary (toPlaquettes (coeff S)) := by
  refine Links.ext ?_ ?_ ?_ <;> funext i j l
  · refine (coeff_boundary S _ 0).trans ?_
    obtain ⟨-, e1, e2⟩ := vec_sub_unit i j l
    change (coeff S (_, 2) - coeff S (_ - unit 1, 2)) + (coeff S (_ - unit 2, 1) -
      coeff S (_, 1)) = _
    rw [e1, e2]
    simp only [OrientedBox.boundary, toPlaquettes]
    abel
  · refine (coeff_boundary S _ 1).trans ?_
    obtain ⟨e0, -, e2⟩ := vec_sub_unit i j l
    change (coeff S (_, 0) - coeff S (_ - unit 2, 0)) + (coeff S (_ - unit 0, 2) -
      coeff S (_, 2)) = _
    rw [e0, e2]
    simp only [OrientedBox.boundary, toPlaquettes]
    abel
  · refine (coeff_boundary S _ 2).trans ?_
    obtain ⟨e0, e1, -⟩ := vec_sub_unit i j l
    change (coeff S (_, 1) - coeff S (_ - unit 0, 1)) + (coeff S (_ - unit 1, 0) -
      coeff S (_, 0)) = _
    rw [e0, e1]
    simp only [OrientedBox.boundary, toPlaquettes]
    abel

/-! ### Cycles bound surfaces -/

theorem exists_vertexPoint {y : Fin 3 → ℤ} (h : ∀ j, 0 ≤ y j ∧ y j ≤ n j) :
    ∃ x : BoxVertex n, vertexPoint x = y :=
  ⟨fun j ↦ ⟨(y j).toNat, by have := h j; omega⟩, funext fun j ↦ Int.toNat_of_nonneg (h j).1⟩

theorem coeff_link_ne_zero {c : BoxLink n → A} {x : Fin 3 → ℤ} {i : Fin 3}
    (h : coeff c (x, i) ≠ 0) (j : Fin 3) : 0 ≤ x j ∧ x j + (if j = i then 1 else 0) ≤ n j := by
  obtain ⟨l, hl, -⟩ := exists_of_coeff_ne_zero h
  have h2 := mem_linksIn_univ l j
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  dsimp only
  split_ifs at h2 ⊢ <;> omega

theorem isCycle_toLinks {c : BoxLink n → A} (hc : linkBoundary n A c = 0) :
    IsCycle (toLinks (coeff c)) := fun i j l ↦ by
  obtain ⟨e0, e1, e2⟩ := vec_sub_unit i j l
  have h2 : ∑ a, (coeff c (![i, j, l] - unit a, a) - coeff c (![i, j, l], a)) = 0 := by
    by_cases h : ∀ a, 0 ≤ ![i, j, l] a ∧ ![i, j, l] a ≤ n a
    · obtain ⟨x, hx⟩ := exists_vertexPoint h
      rw [← hx, ← linkBoundary_eq, hc]
      rfl
    · refine sum_eq_zero fun a _ ↦ ?_
      have h3 : coeff c (![i, j, l], a) = 0 := by
        by_contra g
        refine h fun b ↦ ?_
        have := coeff_link_ne_zero g b
        split_ifs at this <;> omega
      have h4 : coeff c (![i, j, l] - unit a, a) = 0 := by
        by_contra g
        refine h fun b ↦ ?_
        have := coeff_link_ne_zero g b
        rw [Pi.sub_apply, unit, Pi.single_apply] at this
        split_ifs at this <;> omega
      rw [h3, h4, sub_zero]
  rw [Fin.sum_univ_three, e0, e1, e2] at h2
  simp only [toLinks]
  rw [← neg_eq_zero, ← h2]
  abel

/-- **A cycle in a sub-box is the boundary of a surface in this sub-box.** -/
theorem exists_boundary_eq {lo hi : Fin 3 → ℕ} {c : BoxLink n → A}
    (h0 : ∀ l, l ∉ linksIn lo hi → c l = 0) (hc : linkBoundary n A c = 0) :
    ∃ S : BoxPlaq n → A, (∀ p, p ∉ plaqsIn lo hi → S p = 0) ∧ boundary n A S = c := by
  have on : (toLinks (coeff c)).On (region n lo hi) := by
    have key : ∀ {x : Fin 3 → ℤ} {i : Fin 3}, coeff c (x, i) ≠ 0 → ∀ j, (lo j : ℤ) ≤ x j ∧
        x j + (if j = i then 1 else 0) ≤ min (hi j) (n j) := fun {x i} h j ↦ by
      have h3 := coeff_link_ne_zero h j
      obtain ⟨l, hl, hl'⟩ := exists_of_coeff_ne_zero h
      have h1 : l ∈ linksIn lo hi := by
        by_contra g
        exact hl' (h0 l g)
      have h2 := h1 j
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      dsimp only at h3 ⊢
      split_ifs at h2 h3 ⊢ <;> omega
    refine ⟨fun i j l h ↦ ?_, fun i j l h ↦ ?_, fun i j l h ↦ ?_⟩ <;>
    · have h0 := key h 0
      have h1 := key h 1
      have h2 := key h 2
      simp at h0 h1 h2
      simp only [region]
      omega
  obtain ⟨S, hS, hSc⟩ := OrientedBox.exists_boundary_eq on (isCycle_toLinks hc)
  have hF : ∀ q, ofPlaquettes S q ≠ 0 → ∀ j, (lo j : ℤ) ≤ q.1 j ∧
      q.1 j + (if j = q.2 then 0 else 1) ≤ min (hi j) (n j) := by
    rintro ⟨x, k⟩ h j
    fin_cases k
    · have := hS.yz _ _ _ h
      simp only [region] at this
      fin_cases j <;> simp <;> omega
    · have := hS.xz _ _ _ (neg_ne_zero.1 h)
      simp only [region] at this
      fin_cases j <;> simp <;> omega
    · have := hS.xy _ _ _ h
      simp only [region] at this
      fin_cases j <;> simp <;> omega
  have h1 : coeff (fun p : BoxPlaq n ↦ ofPlaquettes S (cellPoint p)) = ofPlaquettes S :=
    coeff_comp fun q hq ↦ exists_plaq fun j ↦ by
      have := hF q hq j
      omega
  refine ⟨fun p ↦ ofPlaquettes S (cellPoint p), fun p hp ↦ ?_, ?_⟩
  · by_contra h
    refine hp fun j ↦ ?_
    have h2 := hF _ h j
    simp only [cellPoint] at h2
    split_ifs at h2 ⊢ <;> omega
  · refine coeff_injective (toLinks_injective ?_)
    rw [toLinks_boundary, h1, toPlaquettes_ofPlaquettes, hSc]

/-- The boundary of a surface is a cycle. -/
theorem linkBoundary_boundary (S : BoxPlaq n → A) : linkBoundary n A (boundary n A S) = 0 := by
  funext x
  have h1 := isCycle_boundary (toPlaquettes (coeff S)) (vertexPoint x 0) (vertexPoint x 1)
    (vertexPoint x 2)
  rw [← toLinks_boundary] at h1
  obtain ⟨e0, e1, e2⟩ := vec_sub_unit (vertexPoint x 0) (vertexPoint x 1) (vertexPoint x 2)
  simp only [toLinks, ← e0, ← e1, ← e2, vec_eta] at h1
  rw [linkBoundary_eq, Fin.sum_univ_three, Pi.zero_apply, ← neg_eq_zero, ← h1]
  abel

/-! ### Closed surfaces bound volumes -/

/-- The value at a cube, relative to the exterior, with integer coordinates. -/
def cubeCoeff (g : Option (BoxCube n) → A) (x : Fin 3 → ℤ) : A := g (cubeAt n x) - g none

theorem cubeCoeff_ne_zero {g : Option (BoxCube n) → A} {x : Fin 3 → ℤ} (h : cubeCoeff g x ≠ 0) :
    ∀ j, 0 ≤ x j ∧ x j < n j := by
  by_contra h1
  refine h ?_
  rw [cubeCoeff, cubeAt, dite_eq_right h1, sub_self]

/-- The surface of a function on the cubes and the exterior. -/
def cubeSurface (g : Option (BoxCube n) → A) (p : BoxPlaq n) : A := g (plaqDst p) - g (plaqSrc p)

theorem coeff_cubeSurface (g : Option (BoxCube n) → A) (x : Fin 3 → ℤ) (k : Fin 3) :
    coeff (cubeSurface g) (x, k) = cubeCoeff g x - cubeCoeff g (x - unit k) := by
  have h1 := congrFun (coeff_comp (R := fun p : BoxVertex n × Fin 3 ↦
    (p.1 (p.2 + 1) : ℕ) < n (p.2 + 1) ∧ (p.1 (p.2 + 2) : ℕ) < n (p.2 + 2))
    (F := fun q ↦ cubeCoeff g q.1 - cubeCoeff g (q.1 - unit q.2)) fun q hq ↦ exists_plaq fun j ↦ ?_)
    (x, k)
  · refine Eq.trans ?_ h1
    refine congrArg (coeff · (x, k)) (funext fun p ↦ ?_)
    exact (sub_sub_sub_cancel_right _ _ _).symm
  · have h2 : ∀ i, unit q.2 i = if i = q.2 then 1 else 0 := fun i ↦ Pi.single_apply _ _ _
    rcases OrientedBox.ne_zero_of_sub hq with h | h
    · have := cubeCoeff_ne_zero h j
      split_ifs <;> omega
    · have := cubeCoeff_ne_zero h j
      rw [Pi.sub_apply, h2] at this
      split_ifs at this ⊢ <;> omega

theorem toPlaquettes_cubeSurface (g : Option (BoxCube n) → A) :
    toPlaquettes (coeff (cubeSurface g)) = surface fun i j l ↦ cubeCoeff g ![i, j, l] := by
  refine Plaquettes.ext ?_ ?_ ?_ <;> funext i j l <;> obtain ⟨e0, e1, e2⟩ := vec_sub_unit i j l
  · refine (coeff_cubeSurface g _ _).trans ?_
    rw [e0]; rfl
  · refine (congrArg Neg.neg (coeff_cubeSurface g _ _)).trans ?_
    rw [e1, neg_sub]; rfl
  · refine (coeff_cubeSurface g _ _).trans ?_
    rw [e2]; rfl

theorem exists_cubeCoeff_eq {lo hi : Fin 3 → ℕ} {V : ℤ → ℤ → ℤ → A}
    (hV : OrientedBox.CubesOn (region n lo hi) V) : ∃ g : Option (BoxCube n) → A, g none = 0 ∧
      (∀ q, g (some q) ≠ 0 → ∀ j, lo j ≤ (q j : ℕ) ∧ (q j : ℕ) < hi j) ∧
        (fun i j l ↦ cubeCoeff g ![i, j, l]) = V := by
  let g : Option (BoxCube n) → A := fun q ↦
    q.elim 0 fun q ↦ V ((q 0 : ℕ) : ℤ) ((q 1 : ℕ) : ℤ) ((q 2 : ℕ) : ℤ)
  refine ⟨g, rfl, fun q hq j ↦ ?_, funext fun i ↦ funext fun j ↦ funext fun l ↦ ?_⟩
  · have h3 := hV _ _ _ hq
    simp only [region] at h3
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl | rfl | rfl <;> omega
  rw [cubeCoeff, show g none = 0 from rfl, sub_zero]
  rcases h : cubeAt n ![i, j, l] with _ | q
  · by_contra h2
    have h3 := hV i j l fun h4 ↦ h2 h4.symm
    simp only [region] at h3
    rw [cubeAt, dite_eq_left (fun a ↦ by fin_cases a <;> simp <;> omega)] at h
    cases h
  · have h2 := cubeAt_eq_some.1 h
    have e0 : i = ((q 0 : ℕ) : ℤ) := h2 0
    have e1 : j = ((q 1 : ℕ) : ℤ) := h2 1
    have e2 : l = ((q 2 : ℕ) : ℤ) := h2 2
    subst e0 e1 e2
    rfl

theorem toLinks_zero : toLinks (coeff (0 : BoxLink n → A)) = ⟨0, 0, 0⟩ := by
  refine Links.ext ?_ ?_ ?_ <;> funext i j l <;> simp [toLinks, coeff]

/-- **The closed surfaces are the surfaces of the volumes**, that is the differences of functions on
the cubes and the exterior. -/
theorem boundary_eq_zero_iff (S : BoxPlaq n → A) : boundary n A S = 0 ↔
    ∃ g : Option (BoxCube n) → A, ∀ p, S p = g (plaqDst p) - g (plaqSrc p) := by
  constructor
  · intro hS
    have h1 := toLinks_boundary S
    rw [hS, toLinks_zero] at h1
    have on : (toPlaquettes (coeff S)).On (region n 0 n) := by
      have key : ∀ {x : Fin 3 → ℤ} {i : Fin 3}, coeff S (x, i) ≠ 0 → ∀ j, 0 ≤ x j ∧
          x j ≤ n j ∧ (j = i + 1 → x j < n j) ∧ (j = i + 2 → x j < n j) := fun {x i} h j ↦ by
        obtain ⟨p, hp, -⟩ := exists_of_coeff_ne_zero h
        have h3 := p.property.1
        have h4 := p.property.2
        have h5 := (p.val.1 j).isLt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        dsimp only at h3 h4 ⊢
        exact ⟨by omega, by omega, by rintro rfl; omega, by rintro rfl; omega⟩
      refine ⟨fun i j l h ↦ ?_, fun i j l h ↦ ?_, fun i j l h ↦ ?_⟩
      on_goal 2 => replace h := neg_ne_zero.1 h
      all_goals
        have h0 := key h 0
        have h1 := key h 1
        have h2 := key h 2
        simp at h0 h1 h2
        simp only [region, Pi.zero_apply]
        push_cast
        omega
    obtain ⟨V, hV, hVS⟩ := OrientedBox.exists_volume_eq on h1.symm
    obtain ⟨g, -, -, hg⟩ := exists_cubeCoeff_eq hV
    refine ⟨g, congrFun (coeff_injective (toPlaquettes_injective ?_))⟩
    exact ((toPlaquettes_cubeSurface g).trans (by rw [hg, hVS])).symm
  · rintro ⟨g, hg⟩
    obtain rfl : S = cubeSurface g := funext hg
    refine coeff_injective (toLinks_injective ?_)
    rw [toLinks_boundary, toPlaquettes_cubeSurface, toLinks_zero]
    refine Links.ext ?_ ?_ ?_ <;> funext i j l
    · exact (OrientedBox.boundary_surface _ i j l).1
    · exact (OrientedBox.boundary_surface _ i j l).2.1
    · exact (OrientedBox.boundary_surface _ i j l).2.2

/-- **A chain of plaquettes without boundary at the links in the interior of a sub-box** is, at the
plaquettes in its interior, the surface of a chain of cubes of the sub-box. -/
theorem exists_cubes_eq {lo hi : Fin 3 → ℕ} (hn : ∀ j, hi j ≤ n j) {S : BoxPlaq n → A}
    (hS : ∀ l, InnerLink lo hi l → boundary n A S l = 0) :
    ∃ g : Option (BoxCube n) → A, g none = 0 ∧
      (∀ q, g (some q) ≠ 0 → ∀ j, lo j ≤ (q j : ℕ) ∧ (q j : ℕ) < hi j) ∧
        ∀ p, InnerPlaq lo hi p → S p = cubeSurface g p := by
  have h0 : ∀ (x : Fin 3 → ℤ) (i : Fin 3), (∀ j, (lo j : ℤ) ≤ x j ∧
      x j + (if j = i then 1 else 0) ≤ hi j ∧ (j ≠ i → lo j < x j ∧ x j < hi j)) →
        coeff (boundary n A S) (x, i) = 0 := fun x i hx ↦ by
    by_contra h
    obtain ⟨l, hl, hl'⟩ := exists_of_coeff_ne_zero h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
    refine hl' (hS l ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩)
    · have h1 := hx j
      dsimp only at h1
      split_ifs at h1 ⊢ <;> omega
    · have h1 := (hx j).2.2 hj
      dsimp only at h1
      omega
  have e := toLinks_boundary S
  obtain ⟨V, hV, h1, h2, h3⟩ := OrientedBox.exists_volume_interior (B := region n lo hi)
    (S := toPlaquettes (coeff S))
    (fun i j l hi hj hl ↦ by
      rw [← e]
      simp only [region] at hi hj hl
      refine h0 _ 0 fun a ↦ ?_
      fin_cases a <;> simp <;> omega)
    (fun i j l hi hj hl ↦ by
      rw [← e]
      simp only [region] at hi hj hl
      refine h0 _ 1 fun a ↦ ?_
      fin_cases a <;> simp <;> omega)
    (fun i j l hi hj hl ↦ by
      rw [← e]
      simp only [region] at hi hj hl
      refine h0 _ 2 fun a ↦ ?_
      fin_cases a <;> simp <;> omega)
  obtain ⟨g, hg0, hgs, hg⟩ := exists_cubeCoeff_eq hV
  refine ⟨g, hg0, hgs, fun p hp ↦ ?_⟩
  have h5 := toPlaquettes_cubeSurface g
  rw [hg] at h5
  rw [← h5] at h1 h2 h3
  have h6 : coeff S (cellPoint p) =
      coeff (cubeSurface g) (cellPoint p) := by
    simp only [region] at h1 h2 h3
    obtain ⟨⟨x, k⟩, hx⟩ := p
    have hv : cellPoint (⟨(x, k), hx⟩ : BoxPlaq n) =
        (![((x 0 : ℕ) : ℤ), ((x 1 : ℕ) : ℤ), ((x 2 : ℕ) : ℤ)], k) :=
      Prod.ext (vec_eta _).symm rfl
    rw [hv]
    have hp' : ∀ j, lo j ≤ (x j : ℕ) ∧ (j ≠ k → (x j : ℕ) < hi j ∧ (x j : ℕ) < n j) ∧
        (j = k → lo j < (x j : ℕ) ∧ (x j : ℕ) < hi j ∧ (x j : ℕ) < n j) := fun j ↦ by
      have h1 := hp.1 j
      have h2 := (x j).isLt
      dsimp only at h1
      refine ⟨h1.1, fun hj ↦ ?_, ?_⟩
      · rw [ite_eq_right hj] at h1
        refine ⟨by omega, ?_⟩
        rcases fin_cases_of k j with rfl | rfl | rfl
        exacts [(hj rfl).elim, hx.1, hx.2]
      · rintro rfl
        exact ⟨hp.2.1, hp.2.2, hp.2.2.trans_le (hn j)⟩
    obtain rfl | rfl | rfl := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) k
    · have e0 := (hp' 0).2.2 rfl
      have e1 := (hp' 1).2.1 (by decide)
      have e2 := (hp' 2).2.1 (by decide)
      have f1 := (hp' 1).1
      have f2 := (hp' 2).1
      exact h1 _ _ _ (by omega) (by omega) (by omega)
    · have e0 := (hp' 0).2.1 (by decide)
      have e1 := (hp' 1).2.2 rfl
      have e2 := (hp' 2).2.1 (by decide)
      have f0 := (hp' 0).1
      have f2 := (hp' 2).1
      exact neg_injective (h2 _ _ _ (by omega) (by omega) (by omega))
    · have e0 := (hp' 0).2.1 (by decide)
      have e1 := (hp' 1).2.1 (by decide)
      have e2 := (hp' 2).2.2 rfl
      have f0 := (hp' 0).1
      have f1 := (hp' 1).1
      exact h3 _ _ _ (by omega) (by omega) (by omega)
  rwa [coeff_cellPoint, coeff_cellPoint] at h6

/-! ### Linking -/

/-- **The linking theorem in a box, with coefficients in any abelian group.** Let `c` be a cycle of
links and `ω` a set of plaquettes. There is a surface with the boundary `c`; and for every such
surface `S`, the cycle `c` is the boundary of a chain of plaquettes outside of `ω` if and only if
the sum of `S` along every closed path of cubes through plaquettes in `ω` vanishes. The exterior of
the box is one of the cubes. -/
theorem exists_open_surface_iff {c : BoxLink n → A} (hc : linkBoundary n A c = 0)
    (ω : Set (BoxPlaq n)) : (∃ S, boundary n A S = c) ∧ ∀ S, boundary n A S = c →
      ((∃ S' : BoxPlaq n → A, (∀ p ∈ ω, S' p = 0) ∧ boundary n A S' = c) ↔
        ∀ x s, PathSum plaqSrc plaqDst ω S x x s → s = 0) := by
  constructor
  · obtain ⟨S, -, hS⟩ := exists_boundary_eq (lo := 0) (hi := n)
      (fun l hl ↦ (hl (mem_linksIn_univ l)).elim) hc
    exact ⟨S, hS⟩
  · rintro S rfl
    exact boundary_mem_iff boundary_eq_zero_iff S

end LGT.OrientedCells
