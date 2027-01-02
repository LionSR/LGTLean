/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.PlanePotential
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.PureGauge.LatticePotential
import LGTLean.Realization.InfiniteLattice

/-!
# The lattice `ℤ^d` and the tori placed on it

The lattice with the vertices `ℤ^d` whose links go from `v` to the vertex with the coordinate `v_i`
replaced by `s(v_i)`, for any permutation `s` of `ℤ` (`LGT.GroupLattice.shiftSystem`). For
`s(x) = x + 1` this is the lattice `ℤ^d`. For the cyclic shift of the numbers in `(-L/2, L/2]` it
contains the torus `(ℤ/L)^d`, cut open and placed around the origin
(`LGT.GroupLattice.torusPlacement`), together with other links that are not joined to it.

* `LGT.GroupLattice.isFiniteRange_shift`: the potential of the gauge theory in two fields has a
  finite range, with constants that depend on `d` and on bounds for the couplings only.
* `LGT.GroupLattice.potential_congr`: near the origin the potential of a large torus is that of
  `ℤ^d`.
-/

open Finset Function ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.GroupLattice

open GroupElement
open Z2 (IsNearShift centred torusShift)

variable {d : ℕ} {s s' : Equiv.Perm ℤ}

/-! ### Steps -/

/-- The step in the direction `i`. -/
def bump (s : Equiv.Perm ℤ) (i : Fin d) (v : Fin d → ℤ) : Fin d → ℤ := update v i (s (v i))

theorem bump_comm {i j : Fin d} (hij : i ≠ j) (v : Fin d → ℤ) :
    bump s i (bump s j v) = bump s j (bump s i v) := by
  unfold bump
  rw [update_of_ne hij, update_of_ne hij.symm, update_comm hij]

theorem bump_eq_iff {i : Fin d} {v w : Fin d → ℤ} : bump s i v = w ↔ v = bump s.symm i w := by
  constructor <;> rintro rfl <;> simp [bump]

theorem bump_symm_bump (i : Fin d) (v : Fin d → ℤ) : bump s i (bump s.symm i v) = v :=
  bump_eq_iff.2 rfl

/-- The sum of the absolute values of the coordinates. -/
def size (v : Fin d → ℤ) : ℕ := ∑ i, (v i).natAbs

theorem size_bump (hs : IsNearShift s) (i : Fin d) (v : Fin d → ℤ) :
    size (bump s i v) ≤ size v + 1 ∧ size v ≤ size (bump s i v) + 1 := by
  unfold size
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun i ↦ (v i).natAbs) (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, (bump s i v j).natAbs = ∑ j ∈ univ.erase i, (v j).natAbs :=
    sum_congr rfl fun j hj ↦ by rw [bump, update_of_ne (mem_erase.1 hj).1]
  have h2 := hs (v i)
  rw [h1, bump, update_self]
  omega

theorem natAbs_le_size (v : Fin d → ℤ) (i : Fin d) : (v i).natAbs ≤ size v :=
  single_le_sum (f := fun i ↦ (v i).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- Two successor maps that agree up to `R` give the same steps. -/
theorem bump_congr {R : ℕ} (h : ∀ x : ℤ, x.natAbs ≤ R → s x = s' x) {v : Fin d → ℤ}
    (hv : size v ≤ R) (i : Fin d) : bump s i v = bump s' i v := by
  rw [bump, bump, h _ ((natAbs_le_size v i).trans hv)]

/-! ### The lattice -/

/-- The vertices and links. -/
def shiftGraph (d : ℕ) (s : Equiv.Perm ℤ) : Lattice (Fin d → ℤ) ((Fin d → ℤ) × Fin d) where
  src e := e.1
  dst e := bump s e.2 e.1

/-- The second half of a plaquette. -/
def returnPath (s : Equiv.Perm ℤ) (v : Fin d → ℤ) (i j : Fin d) :
    (shiftGraph d s).Path (bump s i (bump s j v)) v :=
  .backward (Λ := shiftGraph d s) (bump s j v, i) (.backward (v, j) (.nil v))

/-- The plaquette at `v` in the directions `i` and `j`. -/
def shiftPlaquette (s : Equiv.Perm ℤ) (v : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) :
    (shiftGraph d s).Path v v :=
  .forward (v, i) (.forward (bump s i v, j) ((returnPath s v i j).cast (bump_comm hij v) rfl))

theorem links_shiftPlaquette (v : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) :
    (shiftPlaquette s v hij).links =
      {(v, i), (bump s i v, j), (bump s j v, i), (v, j)} :=
  congrArg (fun T ↦ insert (v, i) (insert (bump s i v, j) T))
    (Lattice.Path.links_cast (bump_comm hij v) rfl (returnPath s v i j))

theorem holonomy_shiftPlaquette {G : Type*} [Group G] (x : (Fin d → ℤ) × Fin d → G)
    (v : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) : (shiftPlaquette s v hij).holonomy x =
      x (v, i) * x (bump s i v, j) * (x (bump s j v, i))⁻¹ * (x (v, j))⁻¹ := by
  have h1 := Lattice.Path.holonomy_cast x (bump_comm hij v) rfl (returnPath s v i j)
  have h2 : (returnPath s v i j).holonomy x = (x (bump s j v, i))⁻¹ * ((x (v, j))⁻¹ * 1) := rfl
  refine (congrArg (fun T ↦ x (v, i) * (x (bump s i v, j) * T)) (h1.trans h2)).trans ?_
  rw [mul_one, mul_assoc, mul_assoc]

/-- The links at a vertex. -/
def shiftStar (s : Equiv.Perm ℤ) (v : Fin d → ℤ) : Finset ((Fin d → ℤ) × Fin d) :=
  univ.image (fun i ↦ (v, i)) ∪ univ.image fun i ↦ (bump s.symm i v, i)

theorem mem_shiftStar {v : Fin d → ℤ} {e : (Fin d → ℤ) × Fin d} :
    e ∈ shiftStar s v ↔ e.1 = v ∨ bump s e.2 e.1 = v := by
  obtain ⟨y, i⟩ := e
  rw [bump_eq_iff]
  simp only [shiftStar, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro (⟨j, h1, -⟩ | ⟨j, h1, rfl⟩)
    exacts [.inl h1.symm, .inr h1.symm]
  · rintro (h1 | h1)
    exacts [.inl ⟨i, h1.symm, rfl⟩, .inr ⟨i, h1.symm, rfl⟩]

/-- **The lattice with the successor map `s`.** -/
def shiftSystem (d : ℕ) (s : Equiv.Perm ℤ) :
    CellSystem (Fin d → ℤ) ((Fin d → ℤ) × Fin d) ((Fin d → ℤ) × Plane d) where
  graph := shiftGraph d s
  plaq p := ⟨p.1, shiftPlaquette s p.1 p.2.property.ne⟩
  linksAt := shiftStar s
  faces e := (insert e.1 (univ.image fun i ↦ bump s.symm i e.1) ×ˢ univ).filter
    fun p ↦ e ∈ (shiftPlaquette s p.1 p.2.property.ne).links
  mem_linksAt _ _ := mem_shiftStar
  mem_faces e p := by
    rw [mem_filter, and_iff_right_iff_imp]
    intro he
    rw [links_shiftPlaquette] at he
    simp only [mem_insert, mem_singleton] at he
    refine mem_product.2 ⟨?_, mem_univ _⟩
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.2 ⟨_, mem_univ _, (bump_eq_iff.1 rfl).symm⟩)
    · exact mem_insert_of_mem (mem_image.2 ⟨_, mem_univ _, (bump_eq_iff.1 rfl).symm⟩)
    · exact mem_insert_self _ _

theorem links_plaq (p : (Fin d → ℤ) × Plane d) : ((shiftSystem d s).plaq p).2.links =
    {(p.1, p.2.val.1), (bump s p.2.val.1 p.1, p.2.val.2), (bump s p.2.val.2 p.1, p.2.val.1),
      (p.1, p.2.val.2)} := links_shiftPlaquette p.1 p.2.property.ne

theorem card_faces_le (e : (Fin d → ℤ) × Fin d) :
    #((shiftSystem d s).faces e) ≤ (d + 1) * Fintype.card (Plane d) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_univ]
  refine Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
  exact card_image_le.trans (by simp)

/-! ### The range -/

/-- The strength of the potential for couplings with the bounds `A`, `B`, `C`, `D`. -/
def strength (d : ℕ) (A B C D : ℝ) : ℝ :=
  (1 : ℕ) * (A * 2) + ((d + 1) * Fintype.card (Plane d) : ℕ) * (B * 2) +
    ((2 : ℕ) * (C * 2) + (1 : ℕ) * (D * 2))

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem size_of_mem_plaq (hs : IsNearShift s) {p : (Fin d → ℤ) × Plane d}
    {e : (Fin d → ℤ) × Fin d} (he : e ∈ ((shiftSystem d s).plaq p).2.links) :
    size e.1 ≤ size p.1 + 1 ∧ size p.1 ≤ size e.1 + 1 := by
  rw [links_plaq] at he
  simp only [mem_insert, mem_singleton] at he
  have h1 := size_bump hs p.2.val.1 p.1
  have h2 := size_bump hs p.2.val.2 p.1
  rcases he with rfl | rfl | rfl | rfl <;> constructor <;> dsimp only <;> omega

theorem size_of_mem_star (hs : IsNearShift s) {v : Fin d → ℤ} {e : (Fin d → ℤ) × Fin d}
    (he : e ∈ shiftStar s v) : size e.1 ≤ size v + 1 ∧ size v ≤ size e.1 + 1 := by
  rcases mem_shiftStar.1 he with rfl | rfl
  · omega
  · have h1 := size_bump hs e.2 e.1
    omega

/-- **A potential of four families of local operators has a finite range.** -/
theorem isFiniteRange_shift_family (hs : IsNearShift s) {κ : Type*}
    {P P' : (Fin d → ℤ) × Fin d → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    {Q : (Fin d → ℤ) × Plane d → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    {Q' : (Fin d → ℤ) → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    (hP : CellSystem.IsLocalFamily (fun e ↦ {e}) P)
    (hQ : CellSystem.IsLocalFamily (fun p ↦ ((shiftSystem d s).plaq p).2.links) Q)
    (hQ' : CellSystem.IsLocalFamily (shiftSystem d s).linksAt Q')
    (hP' : CellSystem.IsLocalFamily (fun e ↦ {e}) P') {a b J h A B C D : ℝ} (hA : |a| ≤ A)
    (hB : |b| ≤ B) (hC : |J| ≤ C) (hD : |h| ≤ D) :
    IsFiniteRange ((shiftSystem d s).familyPotential P Q Q' P' a b J h) (fun e ↦ size e.1) 2
      (2 * d + 4) (strength d A B C D) (d * 3 ^ d) := by
  refine (shiftSystem d s).isFiniteRange_familyPotential hP hQ hQ' hP' hA hB hC hD card_faces_le
    (by omega) (fun p ↦ ?_) (fun v ↦ ?_) (fun p e he e' he' ↦ ?_) (fun v e he e' he' ↦ ?_)
      fun Λ ↦ ?_
  · rw [links_plaq]
    exact card_le_four.trans (by omega)
  · refine (card_union_le _ _).trans ?_
    have h1 : #(univ.image fun i : Fin d ↦ (v, i)) ≤ d := card_image_le.trans (by simp)
    have h2 : #(univ.image fun i : Fin d ↦ (bump s.symm i v, i)) ≤ d :=
      card_image_le.trans (by simp)
    omega
  · have h1 := size_of_mem_plaq hs he
    have h2 := size_of_mem_plaq hs he'
    omega
  · have h1 := size_of_mem_star hs he
    have h2 := size_of_mem_star hs he'
    omega
  · refine le_trans (le_of_eq (sum_congr rfl fun e _ ↦ ?_)) (sum_linkDistance_le 0 Λ)
    simp [size, linkDistance]

/-- **The potential has a finite range.** -/
theorem isFiniteRange_shift (hs : IsNearShift s) {a b J h A B C D : ℝ} (hA : |a| ≤ A)
    (hB : |b| ≤ B) (hC : |J| ≤ C) (hD : |h| ≤ D) :
    IsFiniteRange ((shiftSystem d s).potential G a b J h) (fun e ↦ size e.1) 2 (2 * d + 4)
      (strength d A B C D) (d * 3 ^ d) :=
  isFiniteRange_shift_family hs (CellSystem.isLocalFamily_linkMean)
    (shiftSystem d s).isLocalFamily_flatOp (shiftSystem d s).isLocalFamily_vertexMean
    CellSystem.isLocalFamily_unitOp hA hB hC hD

/-! ### Two successor maps that agree near the origin -/

section Congr

variable {R : ℕ} (hs : IsNearShift s) (hs' : IsNearShift s')
  (h1 : ∀ x : ℤ, x.natAbs ≤ R + 1 → s x = s' x)
  (h2 : ∀ x : ℤ, x.natAbs ≤ R + 1 → s.symm x = s'.symm x)

include h1 in
theorem links_congr {p : (Fin d → ℤ) × Plane d} (hp : size p.1 ≤ R + 1) :
    ((shiftSystem d s).plaq p).2.links = ((shiftSystem d s').plaq p).2.links := by
  rw [links_plaq, links_plaq, bump_congr h1 hp, bump_congr h1 hp]

include hs hs' h1 in
theorem faces_congr {e : (Fin d → ℤ) × Fin d} (he : size e.1 ≤ R) :
    (shiftSystem d s).faces e = (shiftSystem d s').faces e := by
  ext p
  rw [CellSystem.mem_faces, CellSystem.mem_faces]
  constructor <;> intro hp
  · rwa [← links_congr h1 (by have := (size_of_mem_plaq hs hp).2; omega)]
  · rwa [links_congr h1 (by have := (size_of_mem_plaq hs' hp).2; omega)]

include h2 in
theorem shiftStar_congr {v : Fin d → ℤ} (hv : size v ≤ R + 1) : shiftStar s v = shiftStar s' v := by
  unfold shiftStar
  simp only [bump_congr h2 hv]

include h2 in
/-- The gauge transformations at a vertex. -/
theorem gaugeAct_congr {G : Type*} [Group G] {v : Fin d → ℤ} (hv : size v ≤ R + 1) :
    (fun (k : G) (x : (Fin d → ℤ) × Fin d → G) ↦
      gaugeAct (Λ := shiftGraph d s) (Pi.mulSingle v k) x) =
        fun k x ↦ gaugeAct (Λ := shiftGraph d s') (Pi.mulSingle v k) x := by
  have h5 : ∀ e : (Fin d → ℤ) × Fin d, bump s e.2 e.1 = v ↔ bump s' e.2 e.1 = v := fun e ↦ by
    rw [bump_eq_iff, bump_eq_iff, bump_congr h2 hv]
  funext k x e
  simp only [gaugeAct, shiftGraph, Pi.mulSingle_apply, h5]

include h1 in
/-- The holonomy of a plaquette near the origin. -/
theorem holonomy_congr {G : Type*} [Group G] {p : (Fin d → ℤ) × Plane d} (hp : size p.1 ≤ R + 1)
    (x : (Fin d → ℤ) × Fin d → G) : ((shiftSystem d s).plaq p).2.holonomy x =
      ((shiftSystem d s').plaq p).2.holonomy x := by
  have k1 := holonomy_shiftPlaquette (s := s) x p.1 p.2.property.ne
  have k2 := holonomy_shiftPlaquette (s := s') x p.1 p.2.property.ne
  rw [bump_congr h1 hp, bump_congr h1 hp] at k1
  exact k1.trans k2.symm

include h1 in
theorem flatOp_congr {p : (Fin d → ℤ) × Plane d} (hp : size p.1 ≤ R + 1) :
    (shiftSystem d s).flatOp G p = (shiftSystem d s').flatOp G p := by
  unfold CellSystem.flatOp
  simp only [holonomy_congr h1 hp]

include h2 in
theorem vertexMean_congr {v : Fin d → ℤ} (hv : size v ≤ R + 1) :
    (shiftSystem d s).vertexMean G v = (shiftSystem d s').vertexMean G v :=
  congrArg₂ meanOp (shiftStar_congr h2 hv) (gaugeAct_congr h2 hv)

include hs hs' h1 h2 in
/-- **A potential of four families near the origin** depends on the successor map near the origin
only, if the operators of the plaquettes and the vertices do. -/
theorem familyPotential_congr {κ : Type*}
    {A D : (Fin d → ℤ) × Fin d → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    {B B' : (Fin d → ℤ) × Plane d → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    {C C' : (Fin d → ℤ) → ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 _ κ}
    (hB : ∀ p, size p.1 ≤ R + 1 → B p = B' p) (hC : ∀ v, size v ≤ R + 1 → C v = C' v)
    (a b J h : ℝ) {Z : Finset ((Fin d → ℤ) × Fin d)} (hZ : ∀ e ∈ Z, size e.1 ≤ R) :
    (shiftSystem d s).familyPotential A B C D a b J h Z =
      (shiftSystem d s').familyPotential A B' C' D a b J h Z := by
  have k1 : Potential.ofCover (shiftSystem d s).faces (fun p ↦ ((shiftSystem d s).plaq p).2.links)
      (fun p ↦ (b : ℂ) • (1 - B p)) Z = Potential.ofCover (shiftSystem d s').faces
        (fun p ↦ ((shiftSystem d s').plaq p).2.links) (fun p ↦ (b : ℂ) • (1 - B' p)) Z := by
    refine Potential.ofCover_congr fun e he ↦ ⟨faces_congr hs hs' h1 (hZ e he), fun p hp ↦ ?_⟩
    have h4 : size p.1 ≤ R + 1 := by
      have := (size_of_mem_plaq hs (((shiftSystem d s).mem_faces e p).1 hp)).2
      have := hZ e he
      omega
    exact ⟨links_congr h1 h4, by rw [hB p h4]⟩
  have k2 : Potential.ofCover (fun e ↦ {(shiftGraph d s).src e, (shiftGraph d s).dst e})
      (shiftStar s) (fun v ↦ (J : ℂ) • (1 - C v)) Z =
        Potential.ofCover (fun e ↦ {(shiftGraph d s').src e, (shiftGraph d s').dst e})
          (shiftStar s') (fun v ↦ (J : ℂ) • (1 - C' v)) Z := by
    refine Potential.ofCover_congr fun e he ↦ ⟨?_, fun v hv ↦ ?_⟩
    · change ({e.1, bump s e.2 e.1} : Finset _) = {e.1, bump s' e.2 e.1}
      rw [bump_congr h1 ((hZ e he).trans (Nat.le_succ R))]
    · have h4 : size v ≤ R + 1 := by
        have h5 := hZ e he
        have h6 := (size_bump hs e.2 e.1).1
        rcases mem_insert.1 hv with rfl | h
        · exact h5.trans (Nat.le_succ R)
        · rw [mem_singleton.1 h]
          exact h6.trans (by omega)
      exact ⟨shiftStar_congr h2 h4, by rw [hC v h4]⟩
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl k1) (congrArg₂ (· + ·) k2 rfl)

include hs hs' h1 h2 in
/-- **The potential near the origin** depends on the successor map near the origin only. -/
theorem potential_congr (a b J h : ℝ) {Z : Finset ((Fin d → ℤ) × Fin d)}
    (hZ : ∀ e ∈ Z, size e.1 ≤ R) :
    (shiftSystem d s).potential G a b J h Z = (shiftSystem d s').potential G a b J h Z :=
  familyPotential_congr hs hs' h1 h2 (fun _ hp ↦ flatOp_congr h1 hp)
    (fun _ hv ↦ vertexMean_congr h2 hv) a b J h hZ

end Congr

/-! ### The torus -/

variable (d) in
/-- The vertices of the torus, with the coordinates in `(-L/2, L/2]`. -/
def placeVertex (L : ℕ) [NeZero L] : (Fin d → ZMod L) ↪ (Fin d → ℤ) :=
  ⟨fun x i ↦ centred L (x i), fun _ _ h ↦ funext fun i ↦ (centred L).injective (congrFun h i)⟩

theorem bump_placeVertex {L : ℕ} [NeZero L] (x : Fin d → ZMod L) (i : Fin d) :
    bump (torusShift L) i (placeVertex d L x) = placeVertex d L (x + Pi.single i 1) := by
  funext j
  by_cases h : j = i
  · subst h
    rw [bump, update_self]
    change torusShift L (centred L (x j)) = centred L ((x + Pi.single j 1 : Fin d → ZMod L) j)
    rw [Z2.torusShift_centred, Pi.add_apply, Pi.single_eq_same]
  · rw [bump, update_of_ne h]
    change centred L (x j) = centred L ((x + Pi.single i 1 : Fin d → ZMod L) j)
    rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem bump_symm_placeVertex {L : ℕ} [NeZero L] (x : Fin d → ZMod L) (i : Fin d) :
    bump (torusShift L).symm i (placeVertex d L x) = placeVertex d L (x - Pi.single i 1) := by
  refine (bump_eq_iff.1 ?_).symm
  rw [bump_placeVertex, sub_add_cancel]

/-- **The torus on the lattice.** -/
def torusPlacement (G : Type*) [Group G] (hd : 0 < d) (L : ℕ) [NeZero L] :
    Placement G (hypercubicTorus L d) (hypercubicSquares L d) (shiftSystem d (torusShift L)) where
  link := (placeVertex d L).prodMap (.refl _)
  vertex := placeVertex d L
  square := (placeVertex d L).prodMap (.refl _)
  src_link _ := rfl
  dst_link e := bump_placeVertex e.1 e.2
  mem_vertex v := by
    constructor
    · intro hv e he
      obtain ⟨x, -, rfl⟩ := mem_map.1 hv
      obtain ⟨y, i⟩ := e
      rcases mem_shiftStar.1 he with h | h
      · exact mem_map.2 ⟨(x, i), mem_univ _, Prod.ext h.symm rfl⟩
      · exact mem_map.2 ⟨(x - Pi.single i 1, i), mem_univ _, Prod.ext
          ((bump_symm_placeVertex x i).symm.trans (bump_eq_iff.1 h).symm) rfl⟩
    · intro h
      obtain ⟨e, -, he⟩ := mem_map.1 (h (mem_shiftStar.2 (.inl rfl) : (v, ⟨0, hd⟩) ∈ _))
      exact mem_map.2 ⟨e.1, mem_univ _, congrArg Prod.fst he⟩
  mem_square p := by
    have key : ∀ (x : Fin d → ZMod L) (i : Fin d), (placeVertex d L x, i) ∈
        univ.map ((placeVertex d L).prodMap (.refl (Fin d))) := fun x i ↦
      mem_map.2 ⟨(x, i), mem_univ _, rfl⟩
    rw [links_plaq]
    constructor
    · intro hp e he
      obtain ⟨⟨x, μν⟩, -, rfl⟩ := mem_map.1 hp
      change e ∈ ({(placeVertex d L x, μν.val.1), (bump (torusShift L) μν.val.1 (placeVertex d L x),
        μν.val.2), (bump (torusShift L) μν.val.2 (placeVertex d L x), μν.val.1),
          (placeVertex d L x, μν.val.2)} : Finset _) at he
      simp only [bump_placeVertex, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact key _ _
    · intro h
      obtain ⟨e, -, he⟩ := mem_map.1 (h (mem_insert_self _ _))
      have h1 : placeVertex d L e.1 = p.1 := (Prod.ext_iff.1 he).1
      exact mem_map.2 ⟨(e.1, p.2), mem_univ _, Prod.ext h1 rfl⟩
  holonomy_eq p x := by
    have h1 := holonomy_shiftPlaquette (s := torusShift L) x (placeVertex d L p.1)
      p.2.property.ne
    rw [bump_placeVertex, bump_placeVertex] at h1
    exact h1.trans (holonomy_hypercubicPlaquette (fun e : (Fin d → ZMod L) × Fin d ↦
      x (placeVertex d L e.1, e.2)) p.1 p.2.val.1 p.2.val.2).symm

omit [Fintype G] [DecidableEq G] in
/-- A link near the origin is a link of a large torus. -/
theorem mem_torusLinks (hd : 0 < d) {L : ℕ} [NeZero L] {e : (Fin d → ℤ) × Fin d}
    (he : 2 * size e.1 < L) : e ∈ univ.map (torusPlacement G hd L).link :=
  mem_map.2 ⟨(fun i ↦ (e.1 i : ZMod L), e.2), mem_univ _, Prod.ext (funext fun i ↦
    Z2.centred_intCast L (by have := natAbs_le_size e.1 i; omega)) rfl⟩

end LGT.GroupLattice

end
