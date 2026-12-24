/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps
import Mathlib.Basic.Complex.BigOperators
import QICLean.Algebra.Matrix.MatrixCyclicPathSum

/-!
# Functions of the gauge field given by labels

A function of group elements `𝒢(e)` on the links of a lattice may be a sum over labels of products
of one factor for each vertex and one for each link, `W(𝒢) = Σ_c ∏_x v_x(c) ∏_e w_e(c, 𝒢(e))`, in
which every label sits at a vertex, the factor of a vertex depends on its labels only and the factor
of a link on some of the labels and on `𝒢(e)` only (`LGT.LinkMPO`). As an operator diagonal in the
group elements it is a matrix product operator, whose bond indices are the labels.

This file writes the matrix elements of holonomies in this form: for a path with `k` steps there are
`k + 1` labels, one for each of its vertices, and every step contributes the matrix element
`D(𝒢(e)^{±1})_{c_j c_{j+1}}` (`LGT.LinkMPO.path`). Wilson loops
(`LGT.LinkMPO.eval_wilsonLoop`) and Wilson lines with given end indices
(`LGT.LinkMPO.eval_wilsonLine`) are the two cases used. A path may follow a link several times.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`: `Wline`, `Wline2` and
`transfer3` (lines 1372–1440).
-/

open Matrix

noncomputable section

namespace LGT

/-- **A function of the gauge field given by labels**,
`W(𝒢) = Σ_c ∏_x v_x(c) ∏_e w_e(c, 𝒢(e))`: every label `p` has a vertex `pos p`, the factor of a
vertex depends on the labels at that vertex and the factor of a link on the labels `labels e` and on
the gauge field of that link. Wilson loops and matrix product operators diagonal in the group
elements are of this form. Source: arXiv:1607.08115, `transfer3`, lines 1390–1440. -/
structure LinkMPO (V E G : Type*) (P : Type*) (m : P → Type*) where
  /-- The vertex of a label. -/
  pos : P → V
  /-- The labels on which the factor of a link depends. -/
  labels : E → Set P
  /-- The factor of a vertex. -/
  v : V → (∀ p, m p) → ℂ
  /-- The factor of a link. -/
  w : E → (∀ p, m p) → G → ℂ
  /-- The factor of a vertex depends on the labels at that vertex. -/
  v_congr : ∀ x c c', (∀ p, pos p = x → c p = c' p) → v x c = v x c'
  /-- The factor of a link depends on the labels of that link. -/
  w_congr : ∀ e c c', (∀ p ∈ labels e, c p = c' p) → w e c = w e c'

namespace LinkMPO

variable {V E G P : Type*} {m : P → Type*}

/-- **The value of the function**, `Σ_c ∏_x v_x(c) ∏_e w_e(c, 𝒢(e))`. -/
def eval [Fintype V] [Fintype E] [Fintype P] [DecidableEq P] [∀ p, Fintype (m p)]
    (W : LinkMPO V E G P m) (g : E → G) : ℂ :=
  ∑ c, (∏ x, W.v x c) * ∏ e, W.w e c (g e)

variable (V E G) in
/-- The constant function `1`, without labels. -/
def one : LinkMPO V E G Empty fun _ ↦ Unit where
  pos := Empty.elim
  labels _ := ∅
  v _ _ := 1
  w _ _ _ := 1
  v_congr _ _ _ _ := rfl
  w_congr _ _ _ _ := rfl

@[simp]
theorem eval_one [Fintype V] [Fintype E] (g : E → G) : (one V E G).eval g = 1 := by
  simp [eval, one]

section Path

variable [Group G] {Λ : Lattice V E} {l : Type*} [Fintype l] [DecidableEq l]

/-- The matrix of a step of a path: `D(g)` for a link followed forwards, `D(g)⁻¹` for a link
followed backwards. -/
def stepMatrix (D : G →* Matrix l l ℂ) (b : Bool) (g : G) : Matrix l l ℂ :=
  D (if b then g⁻¹ else g)

/-- The matrix of the holonomy of a path is the ordered product of the matrices of its steps. -/
theorem map_holonomy (D : G →* Matrix l l ℂ) (g : E → G) : ∀ {x y : V} (p : Λ.Path x y),
    D (p.holonomy g) = (p.steps.map fun t ↦ stepMatrix D t.2 (g t.1)).prod
  | _, _, .nil _ => by simp [Lattice.Path.holonomy]
  | _, _, .forward e p => by
    simp [Lattice.Path.holonomy, map_holonomy D g p, stepMatrix]
  | _, _, .backward e p => by
    simp [Lattice.Path.holonomy, map_holonomy D g p, stepMatrix]

open Classical in
/-- **The labels of a path**: one for each vertex of the path, with the matrix element
`D(𝒢(e)^{±1})_{c_j c_{j+1}}` for each step. The factors `v` of the vertices are free. -/
def path (D : G →* Matrix l l ℂ) {x y : V} (p : Λ.Path x y)
    (v : V → (Fin (p.steps.length + 1) → l) → ℂ)
    (hv : ∀ z c c', (∀ j : Fin (p.steps.length + 1), p.vertexAt j = z → c j = c' j) →
      v z c = v z c') :
    LinkMPO V E G (Fin (p.steps.length + 1)) fun _ ↦ l where
  pos j := p.vertexAt j
  labels e := {i | ∃ j : Fin p.steps.length, p.steps[j].1 = e ∧ (i = j.castSucc ∨ i = j.succ)}
  v := v
  w e c g := ∏ j : Fin p.steps.length,
    if p.steps[j].1 = e then stepMatrix D p.steps[j].2 g (c j.castSucc) (c j.succ) else 1
  v_congr := hv
  w_congr e c c' h := by
    funext g
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : p.steps[j].1 = e
    · rw [h _ ⟨j, hj, .inl rfl⟩, h _ ⟨j, hj, .inr rfl⟩]
    · rw [ite_eq_right hj, ite_eq_right hj]

variable [Fintype V] [Fintype E]

theorem eval_path (D : G →* Matrix l l ℂ) {x y : V} (p : Λ.Path x y)
    (v : V → (Fin (p.steps.length + 1) → l) → ℂ)
    (hv : ∀ z c c', (∀ j : Fin (p.steps.length + 1), p.vertexAt j = z → c j = c' j) →
      v z c = v z c') (g : E → G) :
    (path D p v hv).eval g = ∑ c, (∏ z, v z c) *
      ∏ j : Fin p.steps.length,
        stepMatrix D p.steps[j].2 (g p.steps[j].1) (c j.castSucc) (c j.succ) := by
  classical
  refine Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) ?_
  change ∏ e, ∏ j : Fin p.steps.length, _ = _
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_ite_eq]
  simp

omit [Fintype V] [Fintype E] in
/-- The matrix elements of the holonomy of a path as a sum over the labels of its vertices. -/
theorem map_holonomy_apply (D : G →* Matrix l l ℂ) {x y : V} (p : Λ.Path x y) (g : E → G)
    (a b : l) :
    D (p.holonomy g) a b = ∑ c : Fin (p.steps.length + 1) → l,
      if c 0 = a ∧ c (Fin.last _) = b then ∏ j : Fin p.steps.length,
        stepMatrix D p.steps[j].2 (g p.steps[j].1) (c j.castSucc) (c j.succ) else 0 := by
  rw [map_holonomy, ← ofFn_prod_apply]
  exact congrArg (fun L : List (Matrix l l ℂ) ↦ L.prod a b)
    (List.ofFn_getElem_eq_map p.steps fun t ↦ stepMatrix D t.2 (g t.1)).symm

open Classical in
/-- **A Wilson loop**: the labels of the path with the condition that the first and the last label,
which sit at the same vertex, agree. -/
def wilsonLoop (D : G →* Matrix l l ℂ) {x : V} (p : Λ.Path x x) :
    LinkMPO V E G (Fin (p.steps.length + 1)) fun _ ↦ l :=
  path D p (fun z c ↦ if z = x then if c 0 = c (Fin.last _) then 1 else 0 else 1)
    fun z c c' h ↦ by
      by_cases hz : z = x
      · rw [h 0 (by simp [hz]), h (Fin.last _) (by simp [hz])]
      · simp [hz]

/-- **The Wilson loop is given by labels**: `Σ_c ∏ v ∏ w = tr D(hol_p 𝒢)`. Source:
arXiv:1607.08115, `Wline` and lines 1516–1530. -/
@[simp]
theorem eval_wilsonLoop (D : G →* Matrix l l ℂ) {x : V} (p : Λ.Path x x) (g : E → G) :
    (wilsonLoop D p).eval g = (D (p.holonomy g)).trace := by
  classical
  rw [wilsonLoop, eval_path, Matrix.trace]
  simp only [Matrix.diag_apply, map_holonomy_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.prod_ite_eq']
  by_cases h : c 0 = c (Fin.last _)
  · simp [h]
  · have : ∀ a, ¬(c 0 = a ∧ c (Fin.last _) = a) := fun a ha ↦ h (ha.1.trans ha.2.symm)
    simp [h, this]

open Classical in
/-- **A Wilson line with end indices `a`, `b`**, as for a pair of static charges. -/
def wilsonLine (D : G →* Matrix l l ℂ) {x y : V} (p : Λ.Path x y) (a b : l) :
    LinkMPO V E G (Fin (p.steps.length + 1)) fun _ ↦ l :=
  path D p (fun z c ↦ (if z = x then if c 0 = a then 1 else 0 else 1) *
      if z = y then if c (Fin.last _) = b then 1 else 0 else 1)
    fun z c c' h ↦ by
      have h1 : z = x → c 0 = c' 0 := fun hz ↦ h 0 (by simp [hz])
      have h2 : z = y → c (Fin.last _) = c' (Fin.last _) := fun hz ↦ h (Fin.last _) (by simp [hz])
      congr 1
      · by_cases hz : z = x
        · rw [h1 hz]
        · simp [hz]
      · by_cases hz : z = y
        · rw [h2 hz]
        · simp [hz]

/-- **The matrix elements of a Wilson line are given by labels**: `Σ_c ∏ v ∏ w = D(hol_p 𝒢)_{ab}`.
Source: arXiv:1607.08115, `Wline`, lines 1372–1380. -/
@[simp]
theorem eval_wilsonLine (D : G →* Matrix l l ℂ) {x y : V} (p : Λ.Path x y) (a b : l) (g : E → G) :
    (wilsonLine D p a b).eval g = D (p.holonomy g) a b := by
  classical
  rw [wilsonLine, eval_path, map_holonomy_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  by_cases h1 : c 0 = a <;> by_cases h2 : c (Fin.last _) = b <;> simp [h1, h2]

omit [Fintype V] [Fintype E] in
/-- The factors of the links are continuous functions of the gauge field, for a continuous
representation. -/
theorem continuous_path [TopologicalSpace G] [IsTopologicalGroup G] {D : G →* Matrix l l ℂ}
    (hD : Continuous D) {x y : V} (p : Λ.Path x y) (v : V → (Fin (p.steps.length + 1) → l) → ℂ)
    (hv : ∀ z c c', (∀ j : Fin (p.steps.length + 1), p.vertexAt j = z → c j = c' j) →
      v z c = v z c') (e : E) (c : Fin (p.steps.length + 1) → l) :
    Continuous ((path D p v hv).w e c) := by
  change Continuous fun g ↦ ∏ j : Fin p.steps.length, _
  refine continuous_finsetProd _ fun j _ ↦ ?_
  split_ifs
  · refine (hD.comp ?_).matrix_elem _ _
    split_ifs
    exacts [continuous_inv, continuous_id]
  · exact continuous_const

end Path

end LinkMPO

end LGT

end
