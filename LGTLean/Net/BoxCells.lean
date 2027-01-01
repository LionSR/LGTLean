/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxHomology
import LGTLean.Net.LinkingWeights
import LGTLean.Net.CubicCells

/-!
# The linking theorem for the cells of a box

The box of `LGTLean/Net/CubicCells.lean`, with its links `BoxLink n` and plaquettes `BoxPlaq n`,
satisfies the two hypotheses of `LGTLean/Net/ClusterLinking.lean` and
`LGTLean/Net/LinkingWeights.lean`. The dual graph has the cubes `BoxCube n` and one more vertex, the
exterior; a plaquette lies between `plaqSrc` and `plaqDst`.

* `LGT.CubicCells.ker_boxBoundary`: a closed surface is the surface of a volume.
* `LGT.CubicCells.range_boxBoundary`: a cycle is the boundary of a surface.
* `LGT.CubicCells.exists_boxBoundary_eq`: a cycle in a sub-box is the boundary of a surface in this
  sub-box, and `LGT.CubicCells.cycles_le_unlinked`: so it is not linked with dual cycles that have
  no plaquette in the sub-box.
* `LGT.CubicCells.exists_boxBoundary_eq_of_isBoundary`: a cycle in the surface of the box is the
  boundary of a part of the surface.
* `LGT.CubicCells.surface_connected`: the part of a sub-box in the surface is connected, if the
  sub-box does not meet two opposite faces.
* `LGT.CubicCells.attached_cycles_le_unlinked`: clusters that are attached to the surface are not
  linked with dual cycles outside of their hulls.

The sub-boxes are given by two corners. The statements mention no gauge theory; the file moves to
QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open Box Linking Ising

local notation "𝔽" => ZMod 2

variable {n : Fin 3 → ℕ}

/-! ### Chains with integer coordinates -/

/-- The integer point of a cell and its direction. -/
def cellPoint {R : BoxVertex n × Fin 3 → Prop} (l : {l // R l}) : (Fin 3 → ℤ) × Fin 3 :=
  (fun j ↦ ((l.val.1 j : ℕ) : ℤ), l.val.2)

theorem cellPoint_injective {R : BoxVertex n × Fin 3 → Prop} :
    Function.Injective (cellPoint (R := R)) := fun l l' h ↦ by
  refine Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext ?_) (Prod.ext_iff.1 h).2)
  exact Nat.cast_injective (R := ℤ) (congrFun (Prod.ext_iff.1 h).1 j)

/-- The coefficient of a chain at an integer point. -/
def coeff {M : Type*} [AddCommMonoid M] {R : BoxVertex n × Fin 3 → Prop} [DecidablePred R]
    (c : {l // R l} → M) (q : (Fin 3 → ℤ) × Fin 3) : M := ∑ l, if cellPoint l = q then c l else 0

section

variable {M : Type*} [AddCommMonoid M] {R : BoxVertex n × Fin 3 → Prop} [DecidablePred R]

theorem coeff_cellPoint (c : {l // R l} → M) (l : {l // R l}) : coeff c (cellPoint l) = c l := by
  rw [coeff, sum_eq_single l (fun l' _ h ↦ ite_eq_right fun g ↦ h (cellPoint_injective g))
    fun h ↦ (h (mem_univ l)).elim, ite_eq_left rfl]

theorem exists_of_coeff_ne_zero {c : {l // R l} → M} {q : (Fin 3 → ℤ) × Fin 3}
    (h : coeff c q ≠ 0) : ∃ l, cellPoint l = q ∧ c l ≠ 0 := by
  obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases h1 : cellPoint l = q
  · exact ⟨l, h1, fun g ↦ hl (by rw [ite_eq_left h1, g])⟩
  · exact (hl (ite_eq_right h1)).elim

theorem coeff_comp {F : (Fin 3 → ℤ) × Fin 3 → M} (hF : ∀ q, F q ≠ 0 → ∃ l : {l // R l},
    cellPoint l = q) : coeff (fun l : {l // R l} ↦ F (cellPoint l)) = F := by
  funext q
  by_cases h : ∃ l : {l // R l}, cellPoint l = q
  · obtain ⟨l, rfl⟩ := h
    exact coeff_cellPoint _ l
  · have h1 : F q = 0 := by
      by_contra g
      exact h (hF q g)
    rw [h1]
    by_contra g
    obtain ⟨l, hl, -⟩ := exists_of_coeff_ne_zero g
    exact h ⟨l, hl⟩

end

/-- The unit vector. -/
def unit (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

/-! ### The boundary -/

/-- The boundary `LGT.Ising.chainBoundary` of a chain of plaquettes, as a linear map. -/
def boxBoundary (n : Fin 3 → ℕ) : (BoxPlaq n → 𝔽) →ₗ[𝔽] (BoxLink n → 𝔽) where
  toFun := chainBoundary fun p ↦ boxSet n (.inl p)
  map_add' S S' := by
    simp only [chainBoundary, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a S := by
    simp only [chainBoundary, Pi.smul_apply, smul_assoc, smul_sum, RingHom.id_apply]

theorem boxBoundary_eq_chainBoundary (S : BoxPlaq n → 𝔽) :
    boxBoundary n S = chainBoundary (fun p ↦ boxSet n (.inl p)) S := rfl

theorem boxBoundary_apply (S : BoxPlaq n → 𝔽) (l : BoxLink n) :
    boxBoundary n S l = ∑ p, S p * indicatorTwo (boxSet n (.inl p)) l := by
  rw [boxBoundary_eq_chainBoundary, chainBoundary, Finset.sum_apply]
  rfl

theorem cellPoint_boxShift (x : BoxVertex n) (i : Fin 3) (h : (x i : ℕ) < n i) :
    (fun j ↦ ((boxShift x i h j : ℕ) : ℤ)) = (fun j ↦ ((x j : ℕ) : ℤ)) + unit i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [boxShift, unit]
  · simp [boxShift, unit, hj]

theorem fin_add (i k : Fin 3) : (k + 1 = i ↔ k = i + 2) ∧ (k + 2 = i ↔ k = i + 1) ∧
    i + 2 + 2 = i + 1 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i := by
  revert i k
  decide

theorem cellPoint_linkA (p : BoxPlaq n) :
    cellPoint (plaqLinkA p) = ((cellPoint p).1, p.val.2 + 1) := rfl

theorem cellPoint_linkD (p : BoxPlaq n) :
    cellPoint (plaqLinkD p) = ((cellPoint p).1, p.val.2 + 2) := rfl

theorem cellPoint_linkB (p : BoxPlaq n) :
    cellPoint (plaqLinkB p) = ((cellPoint p).1 + unit (p.val.2 + 1), p.val.2 + 2) :=
  Prod.ext (cellPoint_boxShift _ _ p.property.1) rfl

theorem cellPoint_linkC (p : BoxPlaq n) :
    cellPoint (plaqLinkC p) = ((cellPoint p).1 + unit (p.val.2 + 2), p.val.2 + 1) :=
  Prod.ext (cellPoint_boxShift _ _ p.property.2) rfl

theorem add_unit_ne (x : Fin 3 → ℤ) (i : Fin 3) : x ≠ x + unit i := fun h ↦ by
  have h1 := congrFun h i
  simp [unit] at h1

theorem indicatorTwo_insert {V : Type*} [DecidableEq V] {a : V} {A : Finset V} (h : a ∉ A)
    (v : V) : indicatorTwo (insert a A) v = (if a = v then 1 else 0) + indicatorTwo A v := by
  by_cases hv : a = v
  · subst hv
    rw [indicatorTwo, indicatorTwo, ite_eq_left (mem_insert_self a A), ite_eq_left rfl,
      ite_eq_right h, add_zero]
  · rw [ite_eq_right hv, zero_add]
    refine if_congr ?_ rfl rfl
    rw [mem_insert]
    exact or_iff_right fun h ↦ hv h.symm

/-- The four links of a plaquette. -/
theorem indicator_boxSet (p : BoxPlaq n) (l : BoxLink n) :
    indicatorTwo (boxSet n (.inl p)) l =
      (if plaqLinkA p = l then 1 else 0) + ((if plaqLinkB p = l then 1 else 0) +
        ((if plaqLinkC p = l then 1 else 0) + if plaqLinkD p = l then 1 else 0)) := by
  obtain ⟨-, -, hk⟩ := fin_ne p.val.2
  have hd : ∀ {l l' : BoxLink n}, l.val.2 ≠ l'.val.2 → l ≠ l' := fun h g ↦ h (by rw [g])
  have hAB : plaqLinkA p ≠ plaqLinkB p := hd hk
  have hAD : plaqLinkA p ≠ plaqLinkD p := hd hk
  have hBC : plaqLinkB p ≠ plaqLinkC p := hd hk.symm
  have hCD : plaqLinkC p ≠ plaqLinkD p := hd hk
  have hAC : plaqLinkA p ≠ plaqLinkC p := fun h ↦ by
    have h1 := congrArg cellPoint h
    rw [cellPoint_linkA, cellPoint_linkC] at h1
    exact add_unit_ne _ _ (Prod.ext_iff.1 h1).1
  have hBD : plaqLinkB p ≠ plaqLinkD p := fun h ↦ by
    have h1 := congrArg cellPoint h
    rw [cellPoint_linkB, cellPoint_linkD] at h1
    exact add_unit_ne _ _ (Prod.ext_iff.1 h1).1.symm
  change indicatorTwo {plaqLinkA p, plaqLinkB p, plaqLinkC p, plaqLinkD p} l = _
  rw [indicatorTwo_insert (by simp [hAB, hAC, hAD]), indicatorTwo_insert (by simp [hBC, hBD]),
    indicatorTwo_insert (by simp [hCD]), indicatorTwo]
  simp only [mem_singleton, eq_comm]

theorem sum_mul_indicator_boxSet (f : BoxLink n → 𝔽) (p : BoxPlaq n) :
    ∑ l, f l * indicatorTwo (boxSet n (.inl p)) l =
      f (plaqLinkA p) + (f (plaqLinkB p) + (f (plaqLinkC p) + f (plaqLinkD p))) := by
  simp only [indicator_boxSet, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]

/-- **The boundary in coordinates.** -/
theorem coeff_boxBoundary (S : BoxPlaq n → 𝔽) (x : Fin 3 → ℤ) (i : Fin 3) :
    coeff (boxBoundary n S) (x, i) = coeff S (x, i + 2) + (coeff S (x - unit (i + 2), i + 1) +
      (coeff S (x - unit (i + 1), i + 2) + coeff S (x, i + 1))) := by
  have h1 : coeff (boxBoundary n S) (x, i) = ∑ p, S p *
      ∑ l, (if cellPoint l = (x, i) then 1 else 0) * indicatorTwo (boxSet n (.inl p)) l := by
    simp only [mul_sum]
    rw [sum_comm, coeff]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [boxBoundary_apply]
    by_cases h : cellPoint l = (x, i)
    · rw [ite_eq_left h]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [ite_eq_left h, one_mul]
    · rw [ite_eq_right h]
      refine (sum_eq_zero fun p _ ↦ ?_).symm
      rw [ite_eq_right h, zero_mul, mul_zero]
  rw [h1]
  simp only [coeff, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_mul_indicator_boxSet]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fin_add i p.val.2
  have hA : cellPoint (plaqLinkA p) = (x, i) ↔ cellPoint p = (x, i + 2) := by
    rw [cellPoint_linkA, Prod.mk.injEq, e1, Prod.ext_iff]
    rfl
  have hD : cellPoint (plaqLinkD p) = (x, i) ↔ cellPoint p = (x, i + 1) := by
    rw [cellPoint_linkD, Prod.mk.injEq, e2, Prod.ext_iff]
    rfl
  have hB : cellPoint (plaqLinkB p) = (x, i) ↔ cellPoint p = (x - unit (i + 2), i + 1) := by
    rw [cellPoint_linkB, Prod.mk.injEq, e2, Prod.ext_iff, ← eq_sub_iff_add_eq]
    refine and_congr_left fun h ↦ ?_
    rw [h, e4]
  have hC : cellPoint (plaqLinkC p) = (x, i) ↔ cellPoint p = (x - unit (i + 1), i + 2) := by
    rw [cellPoint_linkC, Prod.mk.injEq, e1, Prod.ext_iff, ← eq_sub_iff_add_eq]
    refine and_congr_left fun h ↦ ?_
    rw [h, e3]
  simp only [hA, hB, hC, hD, mul_add, mul_ite, mul_one, mul_zero]

/-! ### The graph of the links -/

/-- The first vertex of a link. -/
def linkSrc (l : BoxLink n) : BoxVertex n := l.val.1

/-- The second vertex of a link. -/
def linkDst (l : BoxLink n) : BoxVertex n := boxShift l.val.1 l.val.2 l.property

/-- The integer point of a vertex. -/
def vertexPoint (x : BoxVertex n) (j : Fin 3) : ℤ := ((x j : ℕ) : ℤ)

theorem vertexPoint_injective : Function.Injective (vertexPoint (n := n)) := fun _ _ h ↦
  funext fun j ↦ Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h j))

theorem vertexPoint_linkDst (l : BoxLink n) :
    vertexPoint (linkDst l) = (cellPoint l).1 + unit l.val.2 := cellPoint_boxShift _ _ l.property

/-- **The boundary of a chain of links in coordinates.** -/
theorem diff_dotProduct (c : BoxLink n → 𝔽) (y : Fin 3 → ℤ) :
    diff linkSrc linkDst (fun x : BoxVertex n ↦ if vertexPoint x = y then (1 : 𝔽) else 0) ⬝ᵥ c =
      ∑ i, (coeff c (y, i) + coeff c (y - unit i, i)) := by
  simp only [coeff, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have h1 : ∀ i, (cellPoint l = (y, i)) ↔ (vertexPoint (linkSrc l) = y ∧ l.val.2 = i) := fun i ↦
    Prod.ext_iff
  have h2 : ∀ i, (cellPoint l = (y - unit i, i)) ↔ (vertexPoint (linkDst l) = y ∧ l.val.2 = i) :=
    fun i ↦ by
      rw [vertexPoint_linkDst, ← eq_sub_iff_add_eq, Prod.ext_iff]
      refine and_congr_left fun h ↦ ?_
      change l.val.2 = i at h
      rw [h]
  simp only [h1, h2, sum_add_distrib, diff_apply, ite_and]
  have h3 : ∀ P : Prop, [Decidable P] → (∑ i, if P then if l.val.2 = i then c l else 0 else 0) =
      (if P then 1 else 0) * c l := fun P _ ↦ by
    split_ifs <;> simp
  rw [h3, h3, ← add_mul, CharTwo.sub_eq_add, add_comm]

/-! ### The dual graph -/

/-- The cubes of the box. -/
abbrev BoxCube (n : Fin 3 → ℕ) := (j : Fin 3) → Fin (n j)

/-- The cube at an integer point; all points outside of the box are the exterior. -/
def cubeAt (n : Fin 3 → ℕ) (x : Fin 3 → ℤ) : Option (BoxCube n) :=
  if h : ∀ j, 0 ≤ x j ∧ x j < n j then
    some fun j ↦ ⟨(x j).toNat, by have := h j; omega⟩ else none

/-- The cube on the lower side of a plaquette. -/
def plaqSrc (p : BoxPlaq n) : Option (BoxCube n) := cubeAt n ((cellPoint p).1 - unit p.val.2)

/-- The cube on the upper side of a plaquette. -/
def plaqDst (p : BoxPlaq n) : Option (BoxCube n) := cubeAt n (cellPoint p).1

theorem cubeAt_eq_some {x : Fin 3 → ℤ} {q : BoxCube n} :
    cubeAt n x = some q ↔ ∀ j, x j = ((q j : ℕ) : ℤ) := by
  unfold cubeAt
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun g j ↦ ?_, fun g ↦ funext fun j ↦ Fin.ext ?_⟩
    · rw [← g]
      exact (Int.toNat_of_nonneg (h j).1).symm
    · change (x j).toNat = _
      rw [g j, Int.toNat_natCast]
  · refine iff_of_false (by simp) fun g ↦ h fun j ↦ ?_
    have := (q j).isLt
    rw [g j]
    omega

/-- A chain of cubes with integer coordinates. -/
def cubeCoeff (g : Option (BoxCube n) → 𝔽) (x : Fin 3 → ℤ) : 𝔽 := g (cubeAt n x) + g none

theorem cubeCoeff_ne_zero {g : Option (BoxCube n) → 𝔽} {x : Fin 3 → ℤ} (h : cubeCoeff g x ≠ 0) :
    ∀ j, 0 ≤ x j ∧ x j < n j := by
  by_contra h1
  refine h ?_
  rw [cubeCoeff, cubeAt, dite_eq_right h1, CharTwo.add_self_eq_zero]

/-! ### From three functions to one -/

/-- The three functions of a chain of links. -/
def toLinks (F : (Fin 3 → ℤ) × Fin 3 → 𝔽) : Links :=
  ⟨fun i j l ↦ F (![i, j, l], 0), fun i j l ↦ F (![i, j, l], 1), fun i j l ↦ F (![i, j, l], 2)⟩

/-- The three functions of a chain of plaquettes. -/
def toPlaquettes (F : (Fin 3 → ℤ) × Fin 3 → 𝔽) : Plaquettes :=
  ⟨fun i j l ↦ F (![i, j, l], 0), fun i j l ↦ F (![i, j, l], 1), fun i j l ↦ F (![i, j, l], 2)⟩

/-- One function for a chain of plaquettes. -/
def ofPlaquettes (S : Plaquettes) (q : (Fin 3 → ℤ) × Fin 3) : 𝔽 :=
  ![S.yz, S.xz, S.xy] q.2 (q.1 0) (q.1 1) (q.1 2)

theorem toPlaquettes_ofPlaquettes (S : Plaquettes) : toPlaquettes (ofPlaquettes S) = S := rfl

theorem vec_eta (x : Fin 3 → ℤ) : ![x 0, x 1, x 2] = x := by
  funext j
  fin_cases j <;> rfl

theorem toLinks_injective : Function.Injective toLinks := fun F G h ↦ by
  funext ⟨x, i⟩
  rw [← vec_eta x]
  fin_cases i
  · exact congrFun (congrFun (congrFun (congrArg OrientedBox.Links.x h) _) _) _
  · exact congrFun (congrFun (congrFun (congrArg OrientedBox.Links.y h) _) _) _
  · exact congrFun (congrFun (congrFun (congrArg OrientedBox.Links.z h) _) _) _

theorem toPlaquettes_injective : Function.Injective toPlaquettes := fun F G h ↦ by
  funext ⟨x, i⟩
  rw [← vec_eta x]
  fin_cases i
  · exact congrFun (congrFun (congrFun (congrArg OrientedBox.Plaquettes.yz h) _) _) _
  · exact congrFun (congrFun (congrFun (congrArg OrientedBox.Plaquettes.xz h) _) _) _
  · exact congrFun (congrFun (congrFun (congrArg OrientedBox.Plaquettes.xy h) _) _) _

theorem vec_sub_unit (i j l : ℤ) : ![i, j, l] - unit 0 = ![i - 1, j, l] ∧
    ![i, j, l] - unit 1 = ![i, j - 1, l] ∧ ![i, j, l] - unit 2 = ![i, j, l - 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext a <;> fin_cases a <;> simp [unit]

/-- **The boundary in the box is the boundary in the lattice.** -/
theorem toLinks_boxBoundary (S : BoxPlaq n → 𝔽) :
    toLinks (coeff (boxBoundary n S)) = boundary (toPlaquettes (coeff S)) := by
  refine OrientedBox.Links.ext ?_ ?_ ?_ <;> funext i j l
  · refine (coeff_boxBoundary S _ 0).trans ?_
    obtain ⟨-, e1, e2⟩ := vec_sub_unit i j l
    change coeff S (_, 2) + (coeff S (_ - unit 2, 1) + (coeff S (_ - unit 1, 2) +
      coeff S (_, 1))) = _
    rw [e1, e2]
    simp only [boundary, toPlaquettes]
    ring
  · refine (coeff_boxBoundary S _ 1).trans ?_
    obtain ⟨e0, -, e2⟩ := vec_sub_unit i j l
    change coeff S (_, 0) + (coeff S (_ - unit 0, 2) + (coeff S (_ - unit 2, 0) +
      coeff S (_, 2))) = _
    rw [e0, e2]
    simp only [boundary, toPlaquettes]
    ring
  · refine (coeff_boxBoundary S _ 2).trans ?_
    obtain ⟨e0, e1, -⟩ := vec_sub_unit i j l
    change coeff S (_, 1) + (coeff S (_ - unit 1, 0) + (coeff S (_ - unit 0, 1) +
      coeff S (_, 0))) = _
    rw [e0, e1]
    simp only [boundary, toPlaquettes]
    ring

theorem coeff_injective {M : Type*} [AddCommMonoid M] {R : BoxVertex n × Fin 3 → Prop}
    [DecidablePred R] : Function.Injective (coeff (M := M) (R := R)) :=
  fun c c' h ↦ funext fun l ↦ by
    rw [← coeff_cellPoint c, h, coeff_cellPoint]

/-! ### Cells in a sub-box -/

/-- The links in the box with the corners `lo` and `hi`. -/
def linksIn (lo hi : Fin 3 → ℕ) : Set (BoxLink n) := {l | ∀ j, lo j ≤ (l.val.1 j : ℕ) ∧
  (l.val.1 j : ℕ) + (if j = l.val.2 then 1 else 0) ≤ hi j}

/-- The plaquettes in the box with the corners `lo` and `hi`. -/
def plaqsIn (lo hi : Fin 3 → ℕ) : Set (BoxPlaq n) := {p | ∀ j, lo j ≤ (p.val.1 j : ℕ) ∧
  (p.val.1 j : ℕ) + (if j = p.val.2 then 0 else 1) ≤ hi j}

theorem exists_plaq {q : (Fin 3 → ℤ) × Fin 3}
    (h : ∀ j, 0 ≤ q.1 j ∧ q.1 j + (if j = q.2 then 0 else 1) ≤ n j) :
    ∃ p : BoxPlaq n, cellPoint p = q := by
  obtain ⟨-, -, hk⟩ := fin_ne q.2
  obtain ⟨h1, h2, -⟩ := fin_ne q.2
  have hlt : ∀ j, (q.1 j).toNat < n j + 1 := fun j ↦ by
    have := h j
    split_ifs at this <;> omega
  refine ⟨⟨(fun j ↦ ⟨(q.1 j).toNat, hlt j⟩, q.2), ?_, ?_⟩, Prod.ext (funext fun j ↦ ?_) rfl⟩
  · have := h (q.2 + 1)
    rw [ite_eq_right h1] at this
    dsimp only
    omega
  · have := h (q.2 + 2)
    rw [ite_eq_right h2] at this
    dsimp only
    omega
  · exact Int.toNat_of_nonneg (h j).1

/-- The region with the corners `lo` and `hi` within the box. -/
def region (n lo hi : Fin 3 → ℕ) : Region :=
  ⟨lo 0, min (hi 0) (n 0), lo 1, min (hi 1) (n 1), lo 2, min (hi 2) (n 2)⟩

/-- **A cycle in a sub-box is the boundary of a surface in this sub-box.** -/
theorem exists_boxBoundary_eq {lo hi : Fin 3 → ℕ} {c : BoxLink n → 𝔽}
    (hc : c ∈ cycles 𝔽 linkSrc linkDst (linksIn lo hi)) :
    ∃ S ∈ supportedOn 𝔽 (plaqsIn (n := n) lo hi), boxBoundary n S = c := by
  rw [mem_cycles] at hc
  have on : (toLinks (coeff c)).On (region n lo hi) := by
    have key : ∀ {x : Fin 3 → ℤ} {i : Fin 3}, coeff c (x, i) ≠ 0 → ∀ j, (lo j : ℤ) ≤ x j ∧
        x j + (if j = i then 1 else 0) ≤ min (hi j) (n j) := fun {x i} h j ↦ by
      obtain ⟨l, hl, hl'⟩ := exists_of_coeff_ne_zero h
      have h1 : l ∈ linksIn lo hi := by
        by_contra g
        exact hl' (hc.1 l g)
      have h2 := h1 j
      have h3 : (l.val.1 l.val.2 : ℕ) < n l.val.2 := l.property
      have h4 := (l.val.1 j).isLt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      dsimp only
      by_cases hj : j = l.val.2
      · rw [ite_eq_left hj] at h2 ⊢
        rw [← hj] at h3
        omega
      · rw [ite_eq_right hj] at h2 ⊢
        omega
    refine ⟨fun i j l h ↦ ?_, fun i j l h ↦ ?_, fun i j l h ↦ ?_⟩ <;>
    · have h0 := key h 0
      have h1 := key h 1
      have h2 := key h 2
      simp at h0 h1 h2
      simp only [region]
      omega
  have cyc : IsCycle (toLinks (coeff c)) := fun i j l ↦ by
    have h1 := diff_dotProduct c ![i, j, l]
    rw [hc.2, Fin.sum_univ_three] at h1
    obtain ⟨e0, e1, e2⟩ := vec_sub_unit i j l
    rw [e0, e1, e2] at h1
    simp only [toLinks]
    linear_combination -h1
  obtain ⟨S, hS, hSc⟩ := exists_boundary_eq on cyc
  have hF : ∀ q, ofPlaquettes S q ≠ 0 → ∀ j, (lo j : ℤ) ≤ q.1 j ∧
      q.1 j + (if j = q.2 then 0 else 1) ≤ min (hi j) (n j) := by
    rintro ⟨x, k⟩ h j
    fin_cases k
    · have := hS.yz _ _ _ h
      simp only [region] at this
      fin_cases j <;> simp <;> omega
    · have := hS.xz _ _ _ h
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
    rw [toLinks_boxBoundary, h1, toPlaquettes_ofPlaquettes, hSc]

/-! ### The two hypotheses of the linking theorem -/

theorem mem_linksIn_univ (l : BoxLink n) : l ∈ linksIn 0 n := fun j ↦ by
  have h3 : (l.val.1 l.val.2 : ℕ) < n l.val.2 := l.property
  have h4 := (l.val.1 j).isLt
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases hj : j = l.val.2
  · rw [ite_eq_left hj, hj]
    omega
  · rw [ite_eq_right hj]
    omega

theorem boxBoundary_dotProduct (S : BoxPlaq n → 𝔽) (f : BoxLink n → 𝔽) :
    f ⬝ᵥ boxBoundary n S = ∑ p, S p *
      (f (plaqLinkA p) + (f (plaqLinkB p) + (f (plaqLinkC p) + f (plaqLinkD p)))) := by
  simp only [dotProduct, boxBoundary_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_mul_indicator_boxSet, mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The boundaries are the cycles.** -/
theorem range_boxBoundary :
    LinearMap.range (boxBoundary n) = cycles 𝔽 linkSrc linkDst (Set.univ : Set (BoxLink n)) := by
  refine le_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨S, rfl⟩
    refine (mem_cycles _ _).2 ⟨fun l hl ↦ (hl (Set.mem_univ l)).elim, fun g ↦ ?_⟩
    rw [boxBoundary_dotProduct]
    refine sum_eq_zero fun p _ ↦ ?_
    have h1 : linkDst (plaqLinkA p) = linkSrc (plaqLinkB p) := rfl
    have h2 : linkDst (plaqLinkD p) = linkSrc (plaqLinkC p) := rfl
    have h3 : linkSrc (plaqLinkA p) = linkSrc (plaqLinkD p) := rfl
    have h4 : linkDst (plaqLinkB p) = linkDst (plaqLinkC p) := vertexPoint_injective (by
      rw [vertexPoint_linkDst, vertexPoint_linkDst, cellPoint_linkB, cellPoint_linkC]
      exact add_right_comm _ _ _)
    simp only [diff_apply, h1, h2, h3, h4]
    have h0 : ∀ u v w x : 𝔽, u - v + (w - u + (w - x + (x - v))) = 0 := by decide
    rw [h0, mul_zero]
  · have h1 : linksIn 0 n = (Set.univ : Set (BoxLink n)) :=
      Set.eq_univ_of_forall mem_linksIn_univ
    rw [← h1] at hc
    obtain ⟨S, -, hS⟩ := exists_boxBoundary_eq hc
    exact ⟨S, hS⟩

theorem coeff_diff (g : Option (BoxCube n) → 𝔽) (x : Fin 3 → ℤ) (k : Fin 3) :
    coeff (diff plaqSrc plaqDst g : BoxPlaq n → 𝔽) (x, k) =
      cubeCoeff g x + cubeCoeff g (x - unit k) := by
  have h1 := congrFun (coeff_comp (R := fun p : BoxVertex n × Fin 3 ↦
    (p.1 (p.2 + 1) : ℕ) < n (p.2 + 1) ∧ (p.1 (p.2 + 2) : ℕ) < n (p.2 + 2))
    (F := fun q ↦ cubeCoeff g q.1 + cubeCoeff g (q.1 - unit q.2)) fun q hq ↦ exists_plaq fun j ↦ ?_)
    (x, k)
  · refine Eq.trans ?_ h1
    refine congrArg (coeff · (x, k)) (funext fun p ↦ ?_)
    have h2 : ∀ u v w : 𝔽, u - v = u + w + (v + w) := by decide
    exact h2 _ _ _
  · have h2 : ∀ i, unit q.2 i = if i = q.2 then 1 else 0 := fun i ↦ Pi.single_apply _ _ _
    rcases ne_zero_of_add hq with h | h
    · have := cubeCoeff_ne_zero h j
      split_ifs <;> omega
    · have := cubeCoeff_ne_zero h j
      rw [Pi.sub_apply, h2] at this
      split_ifs at this ⊢ <;> omega

theorem toPlaquettes_diff (g : Option (BoxCube n) → 𝔽) :
    toPlaquettes (coeff (diff plaqSrc plaqDst g : BoxPlaq n → 𝔽)) =
      surface fun i j l ↦ cubeCoeff g ![i, j, l] := by
  refine OrientedBox.Plaquettes.ext ?_ ?_ ?_ <;> funext i j l <;> refine (coeff_diff g _ _).trans ?_ <;>
    obtain ⟨e0, e1, e2⟩ := vec_sub_unit i j l
  · rw [e0]; rfl
  · rw [e1]; rfl
  · rw [e2]; rfl

theorem exists_cubeCoeff_eq {lo hi : Fin 3 → ℕ} {V : ℤ → ℤ → ℤ → 𝔽}
    (hV : CubesOn (region n lo hi) V) : ∃ g : Option (BoxCube n) → 𝔽, g none = 0 ∧
      (∀ q, g (some q) ≠ 0 → ∀ j, lo j ≤ (q j : ℕ) ∧ (q j : ℕ) < hi j) ∧
        (fun i j l ↦ cubeCoeff g ![i, j, l]) = V := by
  let g : Option (BoxCube n) → 𝔽 := fun q ↦
    q.elim 0 fun q ↦ V ((q 0 : ℕ) : ℤ) ((q 1 : ℕ) : ℤ) ((q 2 : ℕ) : ℤ)
  refine ⟨g, rfl, fun q hq j ↦ ?_, funext fun i ↦ funext fun j ↦ funext fun l ↦ ?_⟩
  · have h3 := hV _ _ _ hq
    simp only [region] at h3
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl | rfl | rfl <;> omega
  rw [cubeCoeff, show g none = 0 from rfl, add_zero]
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

/-- **The closed surfaces are the surfaces of the volumes**, that is the differences of functions
on the vertices of the dual graph. -/
theorem ker_boxBoundary : LinearMap.ker (boxBoundary n) =
    LinearMap.range (diff (k := 𝔽) (plaqSrc (n := n)) plaqDst) := by
  refine le_antisymm (fun S hS ↦ ?_) ?_
  · have h0 : toLinks (coeff (0 : BoxLink n → 𝔽)) = ⟨0, 0, 0⟩ := by
      refine OrientedBox.Links.ext ?_ ?_ ?_ <;> funext i j l <;> simp [toLinks, coeff]
    have h1 := toLinks_boxBoundary S
    rw [LinearMap.mem_ker.1 hS, h0] at h1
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
      refine ⟨fun i j l h ↦ ?_, fun i j l h ↦ ?_, fun i j l h ↦ ?_⟩ <;>
      · have h0 := key h 0
        have h1 := key h 1
        have h2 := key h 2
        simp at h0 h1 h2
        simp only [region, Pi.zero_apply]
        push_cast
        omega
    obtain ⟨V, hV, hVS⟩ := exists_volume_eq on h1.symm
    obtain ⟨g, -, -, hg⟩ := exists_cubeCoeff_eq hV
    refine ⟨g, coeff_injective (toPlaquettes_injective ?_)⟩
    rw [toPlaquettes_diff, hg, hVS]
  · rintro _ ⟨g, rfl⟩
    refine LinearMap.mem_ker.2 (coeff_injective (toLinks_injective ?_))
    rw [toLinks_boxBoundary, toPlaquettes_diff]
    refine OrientedBox.Links.ext ?_ ?_ ?_ <;> funext i j l
    · rw [(boundary_surface _ i j l).1]; simp [toLinks, coeff]
    · rw [(boundary_surface _ i j l).2.1]; simp [toLinks, coeff]
    · rw [(boundary_surface _ i j l).2.2]; simp [toLinks, coeff]

/-- **A cycle is not linked with dual cycles that avoid its hull.** -/
theorem cycles_le_unlinked {lo hi : Fin 3 → ℕ} {E : Set (BoxLink n)} {ω : Set (BoxPlaq n)}
    (hE : E ⊆ linksIn lo hi) (hω : Disjoint ω (plaqsIn lo hi)) :
    cycles 𝔽 linkSrc linkDst E ≤ unlinked (boxBoundary n) plaqSrc plaqDst ω := fun c hc ↦ by
  obtain ⟨S, hS, rfl⟩ := exists_boxBoundary_eq (cycles_mono _ _ hE hc)
  refine (map_mem_unlinked_iff ker_boxBoundary).2 fun z hz ↦ sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p ∈ ω
  · rw [hS p (Set.disjoint_left.1 hω hp), mul_zero]
  · rw [((mem_cycles _ _).1 hz).1 p hp, zero_mul]

/-! ### Paths in a sub-box and in its part on the surface -/

open Relation

/-- One coordinate can be changed along links in `F`. -/
theorem reflTransGen_update {lo hi : Fin 3 → ℕ} {F : Set (BoxLink n)} {x : BoxVertex n}
    (hx : ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j) {i : Fin 3}
    (hF : ∀ l ∈ linksIn lo hi, l.val.2 = i → (∀ j, j ≠ i → l.val.1 j = x j) → l ∈ F) :
    ∀ (r : ℕ) (hr : (x i : ℕ) + r < n i + 1), (x i : ℕ) + r ≤ hi i →
      ReflTransGen (Joined linkSrc linkDst F) x (Function.update x i ⟨x i + r, hr⟩) := fun r ↦ by
  induction r with
  | zero =>
    intro hr _
    rw [show (⟨(x i : ℕ) + 0, hr⟩ : Fin (n i + 1)) = x i from Fin.ext (add_zero _),
      Function.update_eq_self]
  | succ r ih =>
    intro hr hr'
    refine (ih (by omega) (by omega)).tail ?_
    set y := Function.update x i ⟨x i + r, by omega⟩ with hy
    have hyi : (y i : ℕ) = x i + r := by rw [hy, Function.update_self]
    have hyj : ∀ j, j ≠ i → y j = x j := fun j hj ↦ by rw [hy, Function.update_of_ne hj]
    refine ⟨⟨(y, i), by dsimp only; omega⟩, hF _ (fun j ↦ ?_) rfl hyj, .inl ⟨rfl, ?_⟩⟩
    · have h1 := hx j
      dsimp only
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl, hyi]
        omega
      · rw [ite_eq_right hj, hyj j hj]
        omega
    · refine vertexPoint_injective (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj
        simp [linkDst, boxShift, vertexPoint, hy, add_assoc]
      · simp [linkDst, boxShift, vertexPoint, hy, hj]

theorem reflTransGen_symm {F : Set (BoxLink n)} {x y : BoxVertex n}
    (h : ReflTransGen (Joined linkSrc linkDst F) x y) :
    ReflTransGen (Joined linkSrc linkDst F) y x :=
  ReflTransGen.mono (fun _ _ ⟨l, hl, g⟩ ↦ ⟨l, hl, g.symm⟩) _ _ h.swap

theorem reflTransGen_update' {lo hi : Fin 3 → ℕ} {F : Set (BoxLink n)} {x : BoxVertex n}
    (hx : ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j) {i : Fin 3}
    (hF : ∀ l ∈ linksIn lo hi, l.val.2 = i → (∀ j, j ≠ i → l.val.1 j = x j) → l ∈ F)
    (t : Fin (n i + 1))
    (ht : lo i ≤ (t : ℕ) ∧ (t : ℕ) ≤ hi i) :
    ReflTransGen (Joined linkSrc linkDst F) x (Function.update x i t) := by
  rcases le_total (x i : ℕ) t with h | h
  · have h1 := reflTransGen_update hx hF (t - x i) (by omega) (by omega)
    rwa [show (⟨(x i : ℕ) + (t - x i), by omega⟩ : Fin (n i + 1)) = t from
      Fin.ext (by dsimp only; omega)] at h1
  · refine reflTransGen_symm ?_
    have h2 : ((Function.update x i t) i : ℕ) = t := by rw [Function.update_self]
    have h3 := hx i
    have h1 := reflTransGen_update (lo := lo) (hi := hi) (x := Function.update x i t) (fun j ↦ ?_)
      (fun l hl hi h ↦ hF l hl hi fun j hj ↦ (h j hj).trans (Function.update_of_ne hj _ _))
      (x i - t) (by omega) (by omega)
    · rw [Function.update_idem] at h1
      rwa [show (⟨((Function.update x i t) i : ℕ) + (x i - t), by omega⟩ : Fin (n i + 1)) = x i from
        Fin.ext (by dsimp only; omega), Function.update_eq_self] at h1
    · by_cases hj : j = i
      · subst hj
        rw [h2]
        exact ht
      · rw [Function.update_of_ne hj]
        exact hx j

/-- **A sub-box is connected.** -/
theorem box_connected {lo hi : Fin 3 → ℕ} {x y : BoxVertex n}
    (hx : ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j)
    (hy : ∀ j, lo j ≤ (y j : ℕ) ∧ (y j : ℕ) ≤ hi j) :
    ReflTransGen (Joined linkSrc linkDst (linksIn lo hi)) x y := by
  have key : ∀ (x : BoxVertex n), (∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j) → ∀ i,
      ReflTransGen (Joined linkSrc linkDst (linksIn lo hi)) x (Function.update x i (y i)) ∧
        ∀ j, lo j ≤ (Function.update x i (y i) j : ℕ) ∧ (Function.update x i (y i) j : ℕ) ≤ hi j :=
    fun x hx i ↦ ⟨reflTransGen_update' hx (fun l hl _ _ ↦ hl) (y i) (hy i), fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hy j
      · rw [Function.update_of_ne hj]; exact hx j⟩
  have h0 := key x hx 0
  have h1 := key _ h0.2 1
  have h2 := key _ h1.2 2
  have h3 : Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2) = y := by
    funext j
    fin_cases j <;> simp [Function.update]
  have h4 := (h0.1.trans h1.1).trans h2.1
  rwa [h3] at h4

/-- **An even set of vertices of a sub-box is the boundary of a set of links of the sub-box.** -/
theorem exists_links_boundary_eq {lo hi : Fin 3 → ℕ} {β : BoxVertex n → 𝔽}
    (hβ : ∀ x, β x ≠ 0 → ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j) (h0 : ∑ x, β x = 0) :
    ∃ e ∈ supportedOn 𝔽 (linksIn (n := n) lo hi), ∀ g : BoxVertex n → 𝔽,
      diff linkSrc linkDst g ⬝ᵥ e = ∑ x, β x * g x :=
  exists_chain_of_sum_eq_zero _ _
    (Y := {x | ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j}) (fun _ hx _ hy ↦ box_connected hx hy)
      (fun x hx ↦ by
        by_contra h
        exact hx (hβ x h)) h0

/-- The links in the surface of a sub-box, continued to all of the box: a coordinate other than the
direction is at a face. -/
def IsSurfaceLink (lo hi : Fin 3 → ℕ) (l : BoxLink n) : Prop :=
  ∃ j, j ≠ l.val.2 ∧ ((l.val.1 j : ℕ) = lo j ∨ (l.val.1 j : ℕ) = hi j)

/-- **The part of a sub-box on the surface of another one is connected** if the sub-box does not
meet two opposite faces. -/
theorem subsurface_connected {lo hi lo' hi' : Fin 3 → ℕ}
    (hn : ∀ j, ¬(lo j ≤ lo' j ∧ hi' j ≤ hi j))
    {x y : BoxVertex n} (hx : ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j)
    (hy : ∀ j, lo j ≤ (y j : ℕ) ∧ (y j : ℕ) ≤ hi j)
    (hxb : ∃ j, (x j : ℕ) = lo' j ∨ (x j : ℕ) = hi' j)
    (hyb : ∃ j, (y j : ℕ) = lo' j ∨ (y j : ℕ) = hi' j) :
    ReflTransGen (Joined linkSrc linkDst
      {l | IsSurfaceLink lo' hi' l ∧ l ∈ linksIn lo hi}) x y := by
  -- a coordinate that stays on the surface
  have hF : ∀ {z : BoxVertex n} {m i : Fin 3}, m ≠ i → ((z m : ℕ) = lo' m ∨ (z m : ℕ) = hi' m) →
      ∀ l ∈ linksIn lo hi, l.val.2 = i → (∀ j, j ≠ i → l.val.1 j = z j) →
        l ∈ {l : BoxLink n | IsSurfaceLink lo' hi' l ∧ l ∈ linksIn lo hi} :=
    fun {z m i} hm hb l hl hi h ↦ ⟨⟨m, hi ▸ hm, by rwa [h m hm]⟩, hl⟩
  obtain ⟨m, hm⟩ := hxb
  obtain ⟨m', hm'⟩ := hyb
  have e1 : m + 1 ≠ m ∧ m + 2 ≠ m ∧ m + 1 ≠ m + 2 := fin_ne m
  -- the coordinates other than `m` are changed first
  have s1 := reflTransGen_update' hx (hF e1.1.symm hm) (y (m + 1)) (hy _)
  set x₁ := Function.update x (m + 1) (y (m + 1)) with hx₁
  have hx₁m : x₁ m = x m := Function.update_of_ne e1.1.symm _ _
  have b1 : ∀ j, lo j ≤ (x₁ j : ℕ) ∧ (x₁ j : ℕ) ≤ hi j := fun j ↦ by
    by_cases hj : j = m + 1
    · subst hj; rw [hx₁, Function.update_self]; exact hy _
    · rw [hx₁, Function.update_of_ne hj]; exact hx _
  have s2 := reflTransGen_update' b1 (hF e1.2.1.symm (by rwa [hx₁m])) (y (m + 2)) (hy _)
  set x₂ := Function.update x₁ (m + 2) (y (m + 2)) with hx₂
  have hx₂m : x₂ m = x m := (Function.update_of_ne e1.2.1.symm _ _).trans hx₁m
  have h1 : x₂ (m + 1) = y (m + 1) := by
    rw [hx₂, Function.update_of_ne e1.2.2, hx₁, Function.update_self]
  have h2 : x₂ (m + 2) = y (m + 2) := by rw [hx₂, Function.update_self]
  have b2 : ∀ j, lo j ≤ (x₂ j : ℕ) ∧ (x₂ j : ℕ) ≤ hi j := fun j ↦ by
    by_cases hj : j = m + 2
    · subst hj; rw [h2]; exact hy _
    · rw [hx₂, Function.update_of_ne hj]; exact b1 _
  refine (s1.trans s2).trans ?_
  by_cases hmm : m' = m
  · -- the same face
    subst hmm
    have h3 : x₂ = y := by
      funext j
      rcases fin_cases_of m' j with rfl | rfl | rfl
      · rw [hx₂m]
        refine Fin.ext ?_
        have := hn j
        have := hx j
        have := hy j
        omega
      · exact h1
      · exact h2
    rw [h3]
  · have h3 : x₂ m' = y m' := by
      rcases fin_cases_of m m' with h | rfl | rfl
      exacts [(hmm h).elim, h1, h2]
    have s3 := reflTransGen_update' b2 (hF hmm (by rwa [h3])) (y m) (hy _)
    have h4 : Function.update x₂ m (y m) = y := by
      funext j
      rcases fin_cases_of m j with rfl | rfl | rfl
      · rw [Function.update_self]
      · rw [Function.update_of_ne e1.1, h1]
      · rw [Function.update_of_ne e1.2.1, h2]
    rwa [h4] at s3

/-- **The part of a sub-box on the surface is connected** if the sub-box does not meet two opposite
faces. -/
theorem surface_connected {lo hi : Fin 3 → ℕ} (hn : ∀ j, ¬(lo j = 0 ∧ n j ≤ hi j))
    {x y : BoxVertex n} (hx : ∀ j, lo j ≤ (x j : ℕ) ∧ (x j : ℕ) ≤ hi j)
    (hy : ∀ j, lo j ≤ (y j : ℕ) ∧ (y j : ℕ) ≤ hi j) (hxb : ∃ j, (x j : ℕ) = 0 ∨ (x j : ℕ) = n j)
    (hyb : ∃ j, (y j : ℕ) = 0 ∨ (y j : ℕ) = n j) :
    ReflTransGen (Joined linkSrc linkDst {l | IsBoundary l ∧ l ∈ linksIn lo hi}) x y :=
  subsurface_connected (lo' := 0) (hi' := n) (fun j h ↦ hn j ⟨Nat.le_zero.1 h.1, h.2⟩) hx hy hxb hyb

/-! ### Cycles in the surface of the box -/

/-- The plaquettes in the surface of the box. -/
def IsBoundaryPlaq (p : BoxPlaq n) : Prop :=
  (p.val.1 p.val.2 : ℕ) = 0 ∨ (p.val.1 p.val.2 : ℕ) = n p.val.2

/-- A plaquette that is not in the surface is between two cubes of the box. -/
theorem interior_of_not_isBoundaryPlaq {p : BoxPlaq n} (h : ¬IsBoundaryPlaq p) (j : Fin 3) :
    (j = p.val.2 → 0 < (p.val.1 j : ℕ)) ∧ (p.val.1 j : ℕ) < n j := by
  have h1 := p.property.1
  have h2 := p.property.2
  have h3 := (p.val.1 p.val.2).isLt
  rw [IsBoundaryPlaq, not_or] at h
  rcases fin_cases_of p.val.2 j with rfl | rfl | rfl
  · exact ⟨fun _ ↦ by omega, by omega⟩
  · exact ⟨fun g ↦ ((fin_ne _).1 g).elim, h1⟩
  · exact ⟨fun g ↦ ((fin_ne _).2.1 g).elim, h2⟩

/-- The links in the interior of a sub-box. -/
def InnerLink (lo hi : Fin 3 → ℕ) (l : BoxLink n) : Prop :=
  l ∈ linksIn lo hi ∧ ∀ j, j ≠ l.val.2 → lo j < (l.val.1 j : ℕ) ∧ (l.val.1 j : ℕ) < hi j

/-- The plaquettes of a sub-box that are between two cubes of the sub-box. -/
def InnerPlaq (lo hi : Fin 3 → ℕ) (p : BoxPlaq n) : Prop :=
  p ∈ plaqsIn lo hi ∧ lo p.val.2 < (p.val.1 p.val.2 : ℕ) ∧ (p.val.1 p.val.2 : ℕ) < hi p.val.2

/-- **A set of plaquettes without boundary at the links in the interior of a sub-box** is, at the
plaquettes in its interior, the surface of a set of cubes of the sub-box. -/
theorem exists_cubes_eq {lo hi : Fin 3 → ℕ} (hn : ∀ j, hi j ≤ n j) {S : BoxPlaq n → 𝔽}
    (hS : ∀ l, InnerLink lo hi l → boxBoundary n S l = 0) :
    ∃ g : Option (BoxCube n) → 𝔽, g none = 0 ∧
      (∀ q, g (some q) ≠ 0 → ∀ j, lo j ≤ (q j : ℕ) ∧ (q j : ℕ) < hi j) ∧
        ∀ p, InnerPlaq lo hi p → S p = diff plaqSrc plaqDst g p := by
  have h0 : ∀ (x : Fin 3 → ℤ) (i : Fin 3), (∀ j, (lo j : ℤ) ≤ x j ∧
      x j + (if j = i then 1 else 0) ≤ hi j ∧ (j ≠ i → lo j < x j ∧ x j < hi j)) →
        coeff (boxBoundary n S) (x, i) = 0 := fun x i hx ↦ by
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
  have e := toLinks_boxBoundary S
  obtain ⟨V, hV, h1, h2, h3⟩ := exists_volume_interior (B := region n lo hi)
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
  have h5 := toPlaquettes_diff g
  rw [hg] at h5
  rw [← h5] at h1 h2 h3
  have h6 : coeff S (cellPoint p) =
      coeff (diff plaqSrc plaqDst g : BoxPlaq n → 𝔽) (cellPoint p) := by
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
      exact h2 _ _ _ (by omega) (by omega) (by omega)
    · have e0 := (hp' 0).2.1 (by decide)
      have e1 := (hp' 1).2.1 (by decide)
      have e2 := (hp' 2).2.2 rfl
      have f0 := (hp' 0).1
      have f1 := (hp' 1).1
      exact h3 _ _ _ (by omega) (by omega) (by omega)
  rwa [coeff_cellPoint, coeff_cellPoint] at h6

/-- **A cycle in the surface of the box is the boundary of a part of the surface.** -/
theorem exists_boxBoundary_eq_of_isBoundary {c : BoxLink n → 𝔽}
    (hc : c ∈ cycles 𝔽 linkSrc linkDst {l : BoxLink n | IsBoundary l}) :
    ∃ S ∈ supportedOn 𝔽 {p : BoxPlaq n | IsBoundaryPlaq p}, boxBoundary n S = c := by
  obtain ⟨S, rfl⟩ : c ∈ LinearMap.range (boxBoundary n) := by
    rw [range_boxBoundary]
    exact cycles_mono _ _ (Set.subset_univ _) hc
  obtain ⟨g, -, -, hg⟩ := exists_cubes_eq (lo := 0) (hi := n) (fun _ ↦ le_rfl) (S := S) fun l hl ↦
    ((mem_cycles _ _).1 hc).1 l fun ⟨j, hj, hj'⟩ ↦ by
      have h1 := hl.2 j hj
      rw [Pi.zero_apply] at h1
      omega
  have hker : boxBoundary n (diff plaqSrc plaqDst g) = 0 :=
    LinearMap.mem_ker.1 (ker_boxBoundary (n := n) ▸ ⟨g, rfl⟩)
  refine ⟨S + diff plaqSrc plaqDst g, fun p hp ↦ ?_, by rw [map_add, hker, add_zero]⟩
  have h4 := interior_of_not_isBoundaryPlaq hp
  rw [Pi.add_apply, hg p ⟨fun j ↦ ⟨Nat.zero_le _, ?_⟩, (h4 _).1 rfl, (h4 _).2⟩,
    CharTwo.add_self_eq_zero]
  have := (h4 j).2
  split_ifs <;> omega

/-! ### Clusters that are attached to the surface -/

/-- A vertex in the surface of the box. -/
def IsSurfaceVertex (x : BoxVertex n) : Prop := ∃ j, (x j : ℕ) = 0 ∨ (x j : ℕ) = n j

theorem IsBoundary.isSurfaceVertex {l : BoxLink n} (h : IsBoundary l) :
    IsSurfaceVertex (linkSrc l) ∧ IsSurfaceVertex (linkDst l) := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨⟨j, h⟩, j, ?_⟩
  rw [linkDst, boxShift, Function.update_of_ne hj]
  exact h

theorem mem_linksIn_ends {lo hi : Fin 3 → ℕ} {l : BoxLink n} (h : l ∈ linksIn lo hi) (j : Fin 3) :
    (lo j ≤ (linkSrc l j : ℕ) ∧ (linkSrc l j : ℕ) ≤ hi j) ∧
      lo j ≤ (linkDst l j : ℕ) ∧ (linkDst l j : ℕ) ≤ hi j := by
  have h1 := h j
  rw [linkSrc, linkDst, boxShift]
  by_cases hj : j = l.val.2
  · subst hj
    rw [ite_eq_left rfl] at h1
    rw [Function.update_self]
    dsimp only
    omega
  · rw [ite_eq_right hj] at h1
    rw [Function.update_of_ne hj]
    omega

/-- **Clusters that are attached to the surface are not linked with dual cycles outside of their
hulls.** Let `E j` be sets of links without common vertices, each in a sub-box that does not
meet two opposite faces, and let `ω` have no plaquette in these sub-boxes and none in the surface.
Then no cycle of the links in the surface and in the sets `E j` is linked with `ω`. -/
theorem attached_cycles_le_unlinked {ι : Type*} (J : Finset ι) {E : ι → Set (BoxLink n)}
    {lo hi : ι → Fin 3 → ℕ} (hE : ∀ j ∈ J, E j ⊆ linksIn (lo j) (hi j))
    (hn : ∀ j ∈ J, ∀ i, ¬(lo j i = 0 ∧ n i ≤ hi j i))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      Disjoint (ends linkSrc linkDst (E i)) (ends linkSrc linkDst (E j)))
    {ω : Set (BoxPlaq n)} (hω : ∀ j ∈ J, Disjoint ω (plaqsIn (lo j) (hi j)))
    (hωb : ∀ p ∈ ω, ¬IsBoundaryPlaq p) :
    cycles 𝔽 linkSrc linkDst ({l | IsBoundary l} ∪ ⋃ j ∈ J, E j) ≤
      unlinked (boxBoundary n) plaqSrc plaqDst ω := by
  refine (cycles_attached_le _ _ J _ (D := fun j ↦ linksIn (lo j) (hi j)) hE hd
    fun j hj x hx y hy ↦ ?_).trans (sup_le (fun c hc ↦ ?_) (iSup₂_le fun j hj ↦
      cycles_le_unlinked subset_rfl (hω j hj)))
  · have h1 : ∀ x ∈ ends linkSrc linkDst {l : BoxLink n | IsBoundary l} ∩
        ends linkSrc linkDst (E j), IsSurfaceVertex x ∧
          ∀ i, lo j i ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ hi j i := by
      rintro x ⟨⟨l, hl, h⟩, l', hl', h'⟩
      have h2 := IsBoundary.isSurfaceVertex hl
      have h3 := mem_linksIn_ends (hE j hj hl')
      refine ⟨?_, fun i ↦ ?_⟩
      · rcases h with rfl | rfl
        exacts [h2.1, h2.2]
      · rcases h' with rfl | rfl
        exacts [(h3 i).1, (h3 i).2]
    exact surface_connected (hn j hj) (h1 x hx).2 (h1 y hy).2 (h1 x hx).1 (h1 y hy).1
  · obtain ⟨S, hS, rfl⟩ := exists_boxBoundary_eq_of_isBoundary hc
    refine (map_mem_unlinked_iff ker_boxBoundary).2 fun z hz ↦ sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p ∈ ω
    · rw [hS p (hωb p hp), mul_zero]
    · rw [((mem_cycles _ _).1 hz).1 p hp, zero_mul]

/-- The boundary of one plaquette. With `ker_boxBoundary` and `range_boxBoundary` this is what
`LGT.Linking.weight_mul_eq` and `LGT.Linking.indicatorTwo_mem_openSpan_iff` need for the box. -/
theorem boxBoundary_single (p : BoxPlaq n) :
    boxBoundary n (Pi.single p 1) = indicatorTwo (boxSet n (.inl p)) := by
  funext l
  rw [boxBoundary_apply]
  rw [sum_eq_single p (fun q _ h ↦ by rw [Pi.single_eq_of_ne h, zero_mul])
    fun h ↦ (h (mem_univ p)).elim, Pi.single_eq_same, one_mul]

end LGT.CubicCells
