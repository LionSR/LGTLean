/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongFieldTorus
import LGTLean.Gauge.Lattices.TorusDistance
import LGTLean.Models.PureGauge.StrongFieldExpectation

/-!
# Strong fields: the infinite plane, and local expectations that depend smoothly on the fields

The gauge theory in two fields
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on the `L × L` torus, for a
finite group `G` with `q` elements, abelian or not, as in `LGTLean/Examples/StrongFieldTorus.lean`.
Let `δ(a, h) = √((a - h)² + 4 a h / q)`. We assume `a, h ≥ 0`, `|b|, |J| ≤ v/2` and
`240 e v ≤ δ(a, h)` for some `v > 0` (`LGT.GroupElement.IsStrongUpTo`). Let `K` be an operator on
`n` links, and `B = 8 · 2^{n/2} e^{n/4} ‖K‖`.

* `LGT.GroupElement.IsStrongUpTo.norm_localMean_sub_le`: **the expectations of `K` in the lowest
  states of two tori differ by at most `B 2^{-m}`**, if `K` acts in the square of radius `r` and the
  sides are larger than `2 (m + r) + 2`.
* `LGT.GroupElement.IsStrongUpTo.exists_isPlaneMean`: so the expectations of all local operators
  converge as `L → ∞`.
* `LGT.GroupElement.IsStrongUpTo.norm_planeMean_sub_le`: **the limit is Lipschitz continuous in
  `(a, h)`**: it changes by at most `(B / v) max(|a' - a|, |h' - h|)`.
* `LGT.GroupElement.IsStrongUpTo.norm_mean_sub_le`,
  `LGT.GroupElement.IsStrongUpTo.abs_density_sub_le`: the same on every torus, also in `b` and `J`,
  and for the densities of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1`.

The constants do not depend on the group.

*Proof.* The general theorems are in `LGTLean/Reduction/ProductVacuum/SiteExpectation.lean`. The
terms in a square of the plane are written out (`LGT.GroupElement.boxTerms`), and every large torus
contains them (`LGT.GroupElement.isPart_boxTerms`).

**Limits.** The limits are those of the lowest states of the square tori. That every ground state of
the infinite plane has these expectations is not claimed, and the limits are not shown to be
analytic. Operators that are not local, such as large Wilson loops, are not covered: the bound grows
exponentially with the number of links.
-/

open Finset Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT.GroupElement

open ProductVacuum StrongFields
open AbelianDuality (TorusLink cycleDist cycleDist_triangle cycleDist_add_one_le cycleDist_comm)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ### Squares of the plane -/

/-- The vertices of the plane with coordinates of absolute value at most `n`. -/
def planeSquare (n : ℕ) : Finset (ℤ × ℤ) := Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n

/-- The links of the plane that start in the square of radius `n`. -/
def planeBox (n : ℕ) : Finset 𝔼 := planeSquare n ×ˢ univ

theorem mem_planeSquare {n : ℕ} {z : ℤ × ℤ} :
    z ∈ planeSquare n ↔ (-(n : ℤ) ≤ z.1 ∧ z.1 ≤ n) ∧ -(n : ℤ) ≤ z.2 ∧ z.2 ≤ n := by
  rw [planeSquare, mem_product, mem_Icc, mem_Icc]

theorem mem_planeBox {n : ℕ} {e : 𝔼} : e ∈ planeBox n ↔ e.1 ∈ planeSquare n := by
  rw [planeBox, mem_product, and_iff_left (mem_univ _)]

theorem planeBox_mono {m n : ℕ} (h : m ≤ n) : planeBox m ⊆ planeBox n := fun e he ↦ by
  rw [mem_planeBox, mem_planeSquare] at he ⊢
  omega

/-- The vertex of the torus under a vertex of the plane. -/
def wrapVertex (L : ℕ) (z : ℤ × ℤ) : ZMod L × ZMod L := (z.1, z.2)

/-- The link of the torus under a link of the plane. -/
def wrapLink (L : ℕ) (e : 𝔼) : TorusLink L L := (wrapVertex L e.1, e.2)

theorem intCast_inj {L : ℕ} {x y : ℤ} (h1 : x - y < L) (h2 : y - x < L) :
    (x : ZMod L) = y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h3 : ((x - y : ℤ) : ZMod L) = 0 := by rw [Int.cast_sub, h, sub_self]
  have h4 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3)
    (abs_lt.2 ⟨by linarith, h1⟩)
  exact sub_eq_zero.1 h4

theorem wrapVertex_inj {L n m : ℕ} {z z' : ℤ × ℤ} (hz : z ∈ planeSquare n)
    (hz' : z' ∈ planeSquare m) (h : n + m < L) : wrapVertex L z = wrapVertex L z' ↔ z = z' := by
  rw [mem_planeSquare] at hz hz'
  rw [wrapVertex, wrapVertex, Prod.mk.injEq, intCast_inj (by omega) (by omega),
    intCast_inj (by omega) (by omega), Prod.ext_iff]

/-- **The links of a square of the plane as links of a torus** that is large enough. -/
def boxLink (L n : ℕ) (h : 2 * n < L) : ↥(planeBox n) ↪ TorusLink L L :=
  ⟨fun e ↦ wrapLink L e.val, fun e e' he ↦ by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext ((wrapVertex_inj (mem_planeBox.1 e.property)
      (mem_planeBox.1 e'.property) (by omega)).1 h1) h2)⟩

/-- The vertices of a square of the plane as vertices of a torus. -/
def squareVertex (L n : ℕ) (h : 2 * n < L) : ↥(planeSquare n) ↪ ZMod L × ZMod L :=
  ⟨fun z ↦ wrapVertex L z.val, fun z z' hz ↦
    Subtype.ext ((wrapVertex_inj z.property z'.property (by omega)).1 hz)⟩

theorem map_boxLink {L n : ℕ} (h : 2 * n < L) {s : Finset 𝔼} (hs : s ⊆ planeBox n) :
    (s.subtype (· ∈ planeBox n)).map (boxLink L n h) = s.image (wrapLink L) := by
  ext e
  rw [mem_map, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.val, mem_subtype.1 hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hs hf⟩, mem_subtype.2 hf, rfl⟩

/-! ### The terms in a square of the plane -/

/-- The links of a plaquette of the plane. -/
def planePlaquette (z : ℤ × ℤ) : Finset 𝔼 :=
  {(z, false), ((z.1 + 1, z.2), true), ((z.1, z.2 + 1), false), (z, true)}

/-- The links at a vertex of the plane. -/
def planeStar (z : ℤ × ℤ) : Finset 𝔼 :=
  {(z, false), (z, true), ((z.1 - 1, z.2), false), ((z.1, z.2 - 1), true)}

theorem planePlaquette_subset {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ planeSquare n) :
    planePlaquette z ⊆ planeBox (n + 1) := fun e he ↦ by
  rw [mem_planeSquare] at hz
  rw [mem_planeBox, mem_planeSquare]
  simp only [planePlaquette, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> push_cast <;> omega

theorem planeStar_subset {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ planeSquare n) :
    planeStar z ⊆ planeBox (n + 1) := fun e he ↦ by
  rw [mem_planeSquare] at hz
  rw [mem_planeBox, mem_planeSquare]
  simp only [planeStar, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> push_cast <;> omega

theorem links_wrap (L : ℕ) (z : ℤ × ℤ) :
    (rectanglePlaquettes L L (wrapVertex L z)).2.links = (planePlaquette z).image (wrapLink L) := by
  rw [links_rectanglePlaquettes]
  simp [planePlaquette, wrapLink, wrapVertex, image_insert]

theorem starLinks_wrap (L : ℕ) [NeZero L] (z : ℤ × ℤ) :
    starLinks (rectangularTorus L L) (wrapVertex L z) = (planeStar z).image (wrapLink L) := by
  have h1 : (planeStar z).image (wrapLink L) = {(wrapVertex L z, false), (wrapVertex L z, true),
      (((wrapVertex L z).1 - 1, (wrapVertex L z).2), false),
      (((wrapVertex L z).1, (wrapVertex L z).2 - 1), true)} := by
    simp [planeStar, wrapLink, wrapVertex, image_insert]
  rw [h1]
  generalize wrapVertex L z = v
  ext ⟨⟨x, y⟩, d⟩
  obtain ⟨v₁, v₂⟩ := v
  cases d <;> simp [starLinks, eq_sub_iff_add_eq]

/-- The value of a link of the plane, one outside the square. -/
def boxValue {n : ℕ} (y : ↥(planeBox n) → G) (e : 𝔼) : G :=
  if h : e ∈ planeBox n then y ⟨e, h⟩ else 1

/-- The holonomy of a plaquette of the plane. -/
def boxHolonomy {n : ℕ} (y : ↥(planeBox n) → G) (z : ℤ × ℤ) : G :=
  boxValue y (z, false) * boxValue y ((z.1 + 1, z.2), true) *
    (boxValue y ((z.1, z.2 + 1), false))⁻¹ * (boxValue y (z, true))⁻¹

/-- The end of a link of the plane. -/
def planeEnd (e : 𝔼) : ℤ × ℤ := bif e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

/-- The gauge transformation `k` at the vertex `z` of the plane, at a link. -/
def planePerm (z : ℤ × ℤ) (k : G) (e : 𝔼) : Equiv.Perm G :=
  (Equiv.mulLeft (if e.1 = z then k else 1)).trans
    (Equiv.mulRight (if planeEnd e = z then k else 1)⁻¹)

omit [Fintype G] [DecidableEq G] in
theorem planePerm_of_notMem {z : ℤ × ℤ} {e : 𝔼} (h : e ∉ planeStar z) (k : G) :
    planePerm z k e = 1 := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  obtain ⟨z₁, z₂⟩ := z
  have h1 : ¬((x, y) = (z₁, z₂)) := fun h2 ↦ h (by cases d <;> simp [planeStar, h2])
  have h2 : ¬(planeEnd ((x, y), d) = (z₁, z₂)) := fun h2 ↦ h (by
    cases d <;> simp only [planeEnd, Bool.cond_true, Bool.cond_false, Prod.mk.injEq] at h2 <;>
      simp [planeStar, ← h2.1, ← h2.2])
  rw [planePerm, ite_eq_right h1, ite_eq_right h2]
  ext g
  simp

/-- The supports of the terms in a square of the plane. -/
def boxTermLinks (n : ℕ) : (↥(planeSquare n) ⊕ ↥(planeSquare n)) ⊕
    (↥(planeBox (n + 1)) ⊕ ↥(planeBox (n + 1))) → Finset ↥(planeBox (n + 1)) :=
  Sum.elim (Sum.elim (fun z ↦ (planePlaquette z.val).subtype (· ∈ planeBox (n + 1)))
    fun z ↦ (planeStar z.val).subtype (· ∈ planeBox (n + 1)))
    (Sum.elim (fun e ↦ {e}) fun e ↦ {e})

variable (G) in
/-- **The terms in a square of the plane.** -/
def boxTerms (n : ℕ) : Interaction (fun _ : ↥(planeBox (n + 1)) ↦ G) (boxTermLinks n) where
  term := Sum.elim (Sum.elim
      (fun z ↦ diagonal fun y ↦ if boxHolonomy y z.val = 1 then 1 else 0)
      fun z ↦ (Fintype.card G : ℂ)⁻¹ • ∑ k : G, permMatrix fun e ↦ planePerm z.val k e.val)
    (Sum.elim (fun e ↦ placeAt (X := fun _ : ↥(planeBox (n + 1)) ↦ G) e (linkMeanMatrix G))
      fun e ↦ placeAt (X := fun _ : ↥(planeBox (n + 1)) ↦ G) e (unitMatrix G))
  mem i := by
    rcases i with (z | z) | (e | e)
    · refine ManyBody.diagonal_mem_supportedOperators (X := fun _ : ↥(planeBox (n + 1)) ↦ G)
        (f := fun y ↦ if boxHolonomy y z.val = 1 then 1 else 0) fun y y' h ↦ ?_
      have h1 : ∀ e ∈ planePlaquette z.val, boxValue y e = boxValue y' e := fun e he ↦ by
        have he' := planePlaquette_subset z.property he
        rw [boxValue, boxValue, dite_eq_left he', dite_eq_left he']
        exact h ⟨e, he'⟩ (mem_subtype.2 he)
      have h2 : boxHolonomy y z.val = boxHolonomy y' z.val := by
        rw [boxHolonomy, boxHolonomy, h1 _ (by simp [planePlaquette]),
          h1 _ (by simp [planePlaquette]), h1 _ (by simp [planePlaquette]),
          h1 _ (by simp [planePlaquette])]
      rw [h2]
    · exact StarSubalgebra.smul_mem _ (sum_mem fun k _ ↦ permMatrix_mem_supported fun e he ↦
        planePerm_of_notMem (fun h ↦ he (mem_subtype.2 h)) k) _
    · exact placeAt_mem_supportedOperators (X := fun _ : ↥(planeBox (n + 1)) ↦ G) _ _
    · exact placeAt_mem_supportedOperators (X := fun _ : ↥(planeBox (n + 1)) ↦ G) _ _

/-! ### The square as a part of the torus -/

section Embedding

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

omit [Group G] [Fintype G] [DecidableEq F] in
theorem placeAlong_permMatrix (σ : F ↪ E) {π : F → Equiv.Perm G} {π' : E → Equiv.Perm G}
    (h : ∀ f, π' (σ f) = π f) (h' : ∀ e, (∀ f, σ f ≠ e) → π' e = 1) :
    placeAlong (X := fun _ ↦ G) σ (permMatrix π) = permMatrix π' := by
  ext g g'
  rw [placeAlong_apply]
  simp only [permMatrix, of_apply]
  by_cases h1 : ∀ e, (∀ f, σ f ≠ e) → g e = g' e
  · rw [ite_eq_left h1]
    refine if_congr ⟨fun h2 ↦ funext fun e ↦ ?_, fun h2 ↦ funext fun f ↦ ?_⟩ rfl rfl
    · by_cases he : ∃ f, σ f = e
      · obtain ⟨f, rfl⟩ := he
        rw [h]
        exact congrFun h2 f
      · push Not at he
        rw [h' e he, Equiv.Perm.one_apply, h1 e he]
    · rw [← h]
      exact congrFun h2 (σ f)
  · rw [ite_eq_right h1]
    refine (ite_eq_right fun h2 ↦ h1 fun e he ↦ ?_).symm
    rw [h2]
    beta_reduce
    rw [h' e he, Equiv.Perm.one_apply]

omit [Group G] [Fintype G] in
theorem placeAlong_placeAt (σ : F ↪ E) (f : F) (M : Matrix G G ℂ) :
    placeAlong (X := fun _ ↦ G) σ (placeAt (X := fun _ : F ↦ G) f M) =
      placeAt (X := fun _ : E ↦ G) (σ f) M := by
  rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker]
  refine placeAlong_piKronecker (X := fun _ : E ↦ G) σ _ _ (fun u ↦ ?_) fun e he ↦ ?_
  · by_cases hu : u = f
    · subst hu
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne fun h ↦ hu (σ.injective h)]
  · exact Function.update_of_ne (he f).symm _ _

end Embedding

/-- The terms of the torus in the square. -/
def boxIndex (L n : ℕ) (h : 2 * n + 2 < L) : (↥(planeSquare n) ⊕ ↥(planeSquare n)) ⊕
    (↥(planeBox (n + 1)) ⊕ ↥(planeBox (n + 1))) ↪
      ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) ⊕ (TorusLink L L ⊕ TorusLink L L) :=
  ((squareVertex L n (by omega)).sumMap (squareVertex L n (by omega))).sumMap
    ((boxLink L (n + 1) (by omega)).sumMap (boxLink L (n + 1) (by omega)))

omit [Fintype G] [DecidableEq G] in
theorem linkPerm_wrap {L n : ℕ} [NeZero L] (h : 2 * n + 2 < L) {z : ℤ × ℤ}
    (hz : z ∈ planeSquare n) (k : G) {e : 𝔼} (he : e ∈ planeBox (n + 1)) :
    linkPerm (rectangularTorus L L) (wrapVertex L z) k (wrapLink L e) = planePerm z k e := by
  rw [mem_planeBox] at he
  have h1 : planeEnd e ∈ planeSquare (n + 2) := by
    obtain ⟨⟨x, y⟩, d⟩ := e
    rw [mem_planeSquare] at he ⊢
    cases d <;> simp only [planeEnd, Bool.cond_true, Bool.cond_false] <;> push_cast at he ⊢ <;>
      omega
  have h2 : (rectangularTorus L L).dst (wrapLink L e) = wrapVertex L (planeEnd e) := by
    obtain ⟨⟨x, y⟩, d⟩ := e
    cases d <;> simp [wrapLink, wrapVertex, planeEnd]
  have h3 : (rectangularTorus L L).src (wrapLink L e) = wrapVertex L e.1 := rfl
  rw [linkPerm, planePerm, h2, h3, Pi.mulSingle_apply, Pi.mulSingle_apply]
  congr 3
  · exact propext (wrapVertex_inj (L := L) (n := n + 1) (m := n) he hz (by omega))
  · congr 1
    exact propext (wrapVertex_inj (L := L) (n := n + 2) (m := n) h1 hz (by omega))

theorem isPart_boxTerms {L n : ℕ} [NeZero L] (h : 2 * n + 2 < L) :
    IsPart (X := fun _ : TorusLink L L ↦ G) (boxLink L (n + 1) (by omega)) (boxIndex L n h)
      (fieldTerms G (rectangularTorus L L) (rectanglePlaquettes L L)) (boxTerms G n) where
  support j := by
    rcases j with (z | z) | (e | e)
    · exact (links_wrap L z.val).trans (map_boxLink _ (planePlaquette_subset z.property)).symm
    · exact (starLinks_wrap L z.val).trans (map_boxLink _ (planeStar_subset z.property)).symm
    · exact (map_singleton _ _).symm
    · exact (map_singleton _ _).symm
  term j := by
    rcases j with (z | z) | (e | e)
    · refine Eq.trans ?_ (placeAlong_diagonal (X := fun _ : TorusLink L L ↦ G) _ _).symm
      change flatMatrix _ _ (wrapVertex L z.val) = _
      rw [flatMatrix]
      congr 1
      funext g
      have h1 : ∀ e ∈ planePlaquette z.val,
          boxValue (fun u ↦ g (boxLink L (n + 1) (by omega) u)) e = g (wrapLink L e) :=
        fun e he ↦ by
          rw [boxValue, dite_eq_left (planePlaquette_subset z.property he)]
          rfl
      refine if_congr (Eq.congr_left ?_) rfl rfl
      rw [boxHolonomy, h1 _ (by simp [planePlaquette]), h1 _ (by simp [planePlaquette]),
        h1 _ (by simp [planePlaquette]), h1 _ (by simp [planePlaquette])]
      refine (holonomy_squarePlaquette g (wrapVertex L z.val)).trans ?_
      simp [wrapLink, wrapVertex]
    · change (Fintype.card G : ℂ)⁻¹ • ∑ k : G, permMatrix
          (linkPerm (rectangularTorus L L) (wrapVertex L z.val) k) =
        placeAlong _ ((Fintype.card G : ℂ)⁻¹ • ∑ k : G, permMatrix _)
      rw [placeAlong_smul, placeAlong_sum]
      congr 1
      refine sum_congr rfl fun k _ ↦ (placeAlong_permMatrix _
        (fun f ↦ linkPerm_wrap h z.property k f.property) fun e he ↦ ?_).symm
      have h1 : e ∉ starLinks (rectangularTorus L L) (wrapVertex L z.val) := fun h1 ↦ by
        rw [starLinks_wrap, ← map_boxLink (by omega) (planeStar_subset z.property)] at h1
        obtain ⟨f, -, hf⟩ := mem_map.1 h1
        exact he f hf
      have h2 : ¬((rectangularTorus L L).src e = wrapVertex L z.val ∨
          (rectangularTorus L L).dst e = wrapVertex L z.val) := fun h ↦
        h1 (mem_filter.2 ⟨mem_univ e, h⟩)
      rw [not_or] at h2
      ext x
      simp [linkPerm, Pi.mulSingle_eq_of_ne h2.1, Pi.mulSingle_eq_of_ne h2.2]
    · exact (placeAlong_placeAt (boxLink L (n + 1) (by omega)) e (linkMeanMatrix G)).symm
    · exact (placeAlong_placeAt (boxLink L (n + 1) (by omega)) e (unitMatrix G)).symm

/-! ### Levels -/

/-- The distance of a link of the torus from the square of radius `r`. -/
def boxLevel (L r : ℕ) (e : TorusLink L L) : ℕ :=
  max (cycleDist e.1.1 0) (cycleDist e.1.2 0) - r

theorem cycleDist_zero_le {L : ℕ} [NeZero L] {a b c : ZMod L} (ha : a = c ∨ a = c + 1)
    (hb : b = c ∨ b = c + 1) : cycleDist a 0 ≤ cycleDist b 0 + 1 := by
  have h1 := cycleDist_add_one_le c
  have h2 := cycleDist_triangle a b 0
  have h3 : cycleDist a b ≤ 1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [cycleDist]
    · rwa [cycleDist_comm]
    · exact h1
    · simp [cycleDist]
  omega

theorem isLevel_boxLevel (L r : ℕ) [NeZero L] :
    IsLevel (fieldLinks (rectangularTorus L L) (rectanglePlaquettes L L)) (boxLevel L r) := by
  have key : ∀ (s : Finset (TorusLink L L)) (c : ZMod L × ZMod L),
      (∀ e ∈ s, (e.1.1 = c.1 ∨ e.1.1 = c.1 + 1) ∧ (e.1.2 = c.2 ∨ e.1.2 = c.2 + 1)) →
        ∀ e ∈ s, ∀ e' ∈ s, boxLevel L r e ≤ boxLevel L r e' + 1 := fun s c h e he e' he' ↦ by
    have h1 := cycleDist_zero_le (h e he).1 (h e' he').1
    have h2 := cycleDist_zero_le (h e he).2 (h e' he').2
    rw [boxLevel, boxLevel]
    omega
  rintro ((v | v) | (e | e))
  · refine key _ v fun e he ↦ ?_
    have h1 : e ∈ (rectanglePlaquettes L L v).2.links := he
    rw [links_rectanglePlaquettes] at h1
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl <;> simp
  · refine key _ (v.1 - 1, v.2 - 1) fun e he ↦ ?_
    have h1 := (mem_filter.1 he).2
    obtain ⟨⟨x, y⟩, d⟩ := e
    cases d <;> rcases h1 with rfl | rfl <;> simp
  · intro f hf f' hf'
    rw [mem_singleton.1 hf, mem_singleton.1 hf']
    exact Nat.le_succ _
  · intro f hf f' hf'
    rw [mem_singleton.1 hf, mem_singleton.1 hf']
    exact Nat.le_succ _

theorem exists_wrapVertex {L n : ℕ} {v : ZMod L × ZMod L}
    (h : max (cycleDist v.1 0) (cycleDist v.2 0) ≤ n) :
    ∃ z ∈ planeSquare n, wrapVertex L z = v := by
  refine ⟨(v.1.valMinAbs, v.2.valMinAbs), ?_, ?_⟩
  · rw [cycleDist, cycleDist, sub_zero, sub_zero] at h
    rw [mem_planeSquare]
    omega
  · rw [wrapVertex, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]

/-- The terms near the square belong to a larger square. -/
theorem exists_boxIndex {L n r : ℕ} [NeZero L] (h : 2 * (n + r) + 2 < L)
    (i : ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) ⊕ (TorusLink L L ⊕ TorusLink L L))
    (hi : ∀ e ∈ fieldLinks (rectangularTorus L L) (rectanglePlaquettes L L) i,
      boxLevel L r e < n) : ∃ j, boxIndex L (n + r) h j = i := by
  have key : ∀ e : TorusLink L L, boxLevel L r e < n →
      ∃ z ∈ planeSquare (n + r), wrapVertex L z = e.1 := fun e he ↦
    exists_wrapVertex (by rw [boxLevel] at he; omega)
  rcases i with (v | v) | (e | e)
  · obtain ⟨z, hz, hzv⟩ := key (v, false) (hi _ (by
      change _ ∈ (rectanglePlaquettes L L v).2.links
      rw [links_rectanglePlaquettes]
      simp))
    exact ⟨.inl (.inl ⟨z, hz⟩), congrArg (fun v ↦ Sum.inl (Sum.inl v)) hzv⟩
  · obtain ⟨z, hz, hzv⟩ := key (v, false) (hi _ (mem_filter.2 ⟨mem_univ _, .inl rfl⟩))
    exact ⟨.inl (.inr ⟨z, hz⟩), congrArg (fun v ↦ Sum.inl (Sum.inr v)) hzv⟩
  · obtain ⟨z, hz, hzv⟩ := key e (hi _ (mem_singleton_self e))
    exact ⟨.inr (.inl ⟨(z, e.2), planeBox_mono (Nat.le_succ _) (mem_planeBox.2 hz)⟩),
      congrArg (fun v ↦ Sum.inr (Sum.inl v)) (Prod.ext hzv rfl)⟩
  · obtain ⟨z, hz, hzv⟩ := key e (hi _ (mem_singleton_self e))
    exact ⟨.inr (.inr ⟨(z, e.2), planeBox_mono (Nat.le_succ _) (mem_planeBox.2 hz)⟩),
      congrArg (fun v ↦ Sum.inr (Sum.inr v)) (Prod.ext hzv rfl)⟩

/-! ### The expectations of local operators -/

variable (G) in
/-- **Strong fields for all couplings up to `v/2`**: `a, h ≥ 0`, `|b|, |J| ≤ v/2` and
`240 e v ≤ δ(a, h)`. -/
structure IsStrongUpTo (b J v : ℝ) (p : ℝ × ℝ) : Prop where
  /-- The first field. -/
  fst_nonneg : 0 ≤ p.1
  /-- The second field. -/
  snd_nonneg : 0 ≤ p.2
  /-- The bound is positive. -/
  pos : 0 < v
  /-- The coupling of the plaquettes. -/
  abs_b_le : |b| ≤ v / 2
  /-- The coupling of the vertices. -/
  abs_J_le : |J| ≤ v / 2
  /-- The gap of one link is large. -/
  le_gap : 240 * Real.exp 1 * v ≤ linkGap (Fintype.card G) p.1 p.2

namespace IsStrongUpTo

variable {b J v : ℝ} {p : ℝ × ℝ} (h : IsStrongUpTo G b J v p)
include h

omit [Group G] [DecidableEq G] in
theorem gap_pos : 0 < linkGap (Fintype.card G) p.1 p.2 := by
  have := h.pos
  exact lt_of_lt_of_le (by positivity) h.le_gap

omit [Group G] [DecidableEq G] in
theorem isStrong : IsStrong G b J p := by
  refine ⟨⟨h.fst_nonneg, h.snd_nonneg⟩, h.gap_pos, le_trans ?_ h.le_gap⟩
  have h1 : max |b| |J| ≤ v / 2 := max_le h.abs_b_le h.abs_J_le
  have h2 := h.pos
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 160 * Real.exp 1)
  refine h3.trans ?_
  have : 0 < Real.exp 1 * v := by positivity
  linarith

omit [Group G] [DecidableEq G] in
theorem weak : 2 * Real.exp 1 * (√2 ^ 4 * v) * (6 : ℕ) * ((4 : ℕ) + 1) ≤
    linkGap (Fintype.card G) p.1 p.2 := by
  have h4 : √2 ^ 4 = (4 : ℝ) := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]
    norm_num
  refine le_trans (le_of_eq ?_) h.le_gap
  rw [h4]
  push_cast
  ring

/-- **A lowest state exists.** -/
theorem exists_isLowestState (L : ℕ) [NeZero L] :
    ∃ ψ, IsLowestState (torusTwoFieldHamiltonian G L p.1 b J p.2) ψ := by
  obtain ⟨E₀, f, h1, h2, h3, -⟩ := (h.isStrong.hasOneLevel_square L).exists_le_inner
    (isSymmetric_twoFieldHamiltonian _ _ _ _ _ _) h.isStrong.gap_pos.le
  have h4 : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 h1
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, ?_, E₀, ?_, h3⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h4]
  · rw [map_smul, h2, smul_comm]

/-- **The expectations of an operator on `n` links are Lipschitz continuous in the couplings**, on
every torus. -/
theorem norm_mean_sub_le {L : ℕ} [NeZero L] {a' b' J' h' η : ℝ} (ha' : |a' - p.1| ≤ η)
    (hb' : |b' - b| ≤ η) (hJ' : |J' - J| ≤ η) (hh' : |h' - p.2| ≤ η)
    {ψ ψ' : EuclideanSpace ℂ (TorusLink L L → G)}
    (hψ : IsLowestState (torusTwoFieldHamiltonian G L p.1 b J p.2) ψ)
    (hψ' : IsLowestState (torusTwoFieldHamiltonian G L a' b' J' h') ψ')
    {O : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ} {s : Finset (TorusLink L L)}
    (hO : O ∈ supportedOperators (fun _ : TorusLink L L ↦ G) s) :
    ‖star ψ'.ofLp ⬝ᵥ (O *ᵥ ψ'.ofLp) - star ψ.ofLp ⬝ᵥ (O *ᵥ ψ.ofLp)‖ ≤
      8 * localBound 4 s.card ‖O‖ * (η / v) :=
  norm_expectation_sub_le (rectangularTorus L L) (rectanglePlaquettes L L) (D := 6) (by norm_num)
    (fun p ↦ by rw [links_rectanglePlaquettes]; exact card_le_four) card_starLinks_torus_le
    (fun e ↦ by have := card_plaquettes_torus_le e; omega) h.fst_nonneg h.snd_nonneg h.gap_pos h.pos
    h.weak h.abs_b_le h.abs_J_le ha' hb' hJ' hh' hψ hψ' hO

end IsStrongUpTo

/-- **The expectation of an operator on a square of the plane**, placed on the torus. -/
def localMean {L r : ℕ} [NeZero L] (h : 2 * r < L) (ψ : EuclideanSpace ℂ (TorusLink L L → G))
    (K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ) : ℂ :=
  star ψ.ofLp ⬝ᵥ (placeAlong (X := fun _ : TorusLink L L ↦ G) (boxLink L r h) K *ᵥ ψ.ofLp)

/-- A square of the plane in a larger one. -/
def boxInclusion (n r : ℕ) : ↥(planeBox r) ↪ ↥(planeBox (n + r + 1)) :=
  Subtype.impEmbedding (· ∈ planeBox r) (· ∈ planeBox (n + r + 1)) fun _ he ↦
    planeBox_mono (by omega) he

omit [Group G] [Fintype G] in
theorem placeAlong_boxLink {L n r : ℕ} [NeZero L] (hL : 2 * (n + r) + 2 < L)
    (K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ) :
    placeAlong (X := fun _ : TorusLink L L ↦ G) (boxLink L r (by omega)) K =
      placeAlong (X := fun _ : TorusLink L L ↦ G) (boxLink L (n + r + 1) (by omega))
        (placeAlong (X := fun _ : ↥(planeBox (n + r + 1)) ↦ G) (boxInclusion n r) K) :=
  (placeAlong_placeAlong (X := fun _ : TorusLink L L ↦ G) (boxLink L (n + r + 1) (by omega))
    (boxInclusion n r) K).symm

theorem boxLevel_boxInclusion {L n r : ℕ} [NeZero L] (hL : 2 * (n + r) + 2 < L)
    {s : Finset ↥(planeBox r)} : ∀ f ∈ s.map (boxInclusion n r),
      boxLevel L r (boxLink L (n + r + 1) (by omega) f) = 0 := fun f hf ↦ by
  obtain ⟨e, -, rfl⟩ := mem_map.1 hf
  have h4 := mem_planeSquare.1 (mem_planeBox.1 e.property)
  have h5 : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r → cycleDist (x : ZMod L) 0 ≤ r := fun x hx hx' ↦ by
    rw [cycleDist, sub_zero, (ZMod.valMinAbs_spec _ x).2 ⟨rfl, by constructor <;> omega⟩]
    omega
  exact Nat.sub_eq_zero_of_le (max_le (h5 _ h4.1.1 h4.1.2) (h5 _ h4.2.1 h4.2.2))

/-- **The expectations on two large tori are exponentially close.** -/
theorem IsStrongUpTo.norm_localMean_sub_le {b J v : ℝ} {p : ℝ × ℝ} (h : IsStrongUpTo G b J v p)
    {r n L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (hL₁ : 2 * (n + r) + 2 < L₁)
    (hL₂ : 2 * (n + r) + 2 < L₂) {ψ₁ : EuclideanSpace ℂ (TorusLink L₁ L₁ → G)}
    {ψ₂ : EuclideanSpace ℂ (TorusLink L₂ L₂ → G)}
    (hψ₁ : IsLowestState (torusTwoFieldHamiltonian G L₁ p.1 b J p.2) ψ₁)
    (hψ₂ : IsLowestState (torusTwoFieldHamiltonian G L₂ p.1 b J p.2) ψ₂)
    {K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ} {s : Finset ↥(planeBox r)}
    (hK : K ∈ supportedOperators (fun _ : ↥(planeBox r) ↦ G) s) :
    ‖localMean (by omega) ψ₁ K - localMean (by omega) ψ₂ K‖ ≤
      8 * localBound 4 s.card ‖K‖ * (1 / 2) ^ n := by
  obtain ⟨Ω, h1, h2, h3⟩ := exists_link_gap (G := G) h.fst_nonneg h.snd_nonneg h.gap_pos
  have hΦ : ∀ (L : ℕ) [NeZero L], IsWeakUpTo
      (fieldTerms G (rectangularTorus L L) (rectanglePlaquettes L L))
      (linkGap (Fintype.card G) p.1 p.2) v 4 6 := fun L _ ↦
    isWeakUpTo_fieldTerms (rectangularTorus L L) (rectanglePlaquettes L L) (by norm_num)
      (fun p ↦ by rw [links_rectanglePlaquettes]; exact card_le_four) card_starLinks_torus_le
      (fun e ↦ by have := card_plaquettes_torus_le e; omega) h.gap_pos h.pos h.weak
  obtain ⟨r₁, hr₁⟩ := exists_couplingMatrix_mulVec (G := G) (rectangularTorus L₁ L₁)
    (rectanglePlaquettes L₁ L₁) p.1 p.2 p.1 b J p.2
  obtain ⟨r₂, hr₂⟩ := exists_couplingMatrix_mulVec (G := G) (rectangularTorus L₂ L₂)
    (rectanglePlaquettes L₂ L₂) p.1 p.2 p.1 b J p.2
  rw [sub_self, sub_self] at hr₁ hr₂
  rw [localMean, localMean, placeAlong_boxLink hL₁, placeAlong_boxLink hL₂]
  have h4 := norm_ground_sub_ground_le h1 h2 h3 (g' := fieldCouplings b J 0 0) (hΦ L₁)
    (isPart_boxTerms (G := G) (n := n + r) hL₁) (isLevel_boxLevel L₁ r) (hΦ L₂)
    (isPart_boxTerms (G := G) (n := n + r) hL₂) (isLevel_boxLevel L₂ r) (n := n)
    (exists_boxIndex hL₁) (exists_boxIndex hL₂) (ρ := 1 / 2) (by norm_num) (by norm_num)
    ((norm_fieldCouplings_le h.abs_b_le h.abs_J_le).trans_eq (by ring))
    (fun j ↦ by rcases j with (z | z) | (e | e) <;> rfl)
    ((norm_fieldCouplings_le h.abs_b_le h.abs_J_le).trans_eq (by ring))
    (fun j ↦ by rcases j with (z | z) | (e | e) <;> rfl)
    (isHermitian_of_mulVec (isSymmetric_twoFieldHamiltonian _ _ p.1 b J p.2) hr₁)
    (isHermitian_of_mulVec (isSymmetric_twoFieldHamiltonian _ _ p.1 b J p.2) hr₂)
    (hψ₁.isLowestVector hr₁) (hψ₂.isLowestVector hr₂)
    (placeAlong_mem_supportedOperators_map (X := fun _ : ↥(planeBox (n + r + 1)) ↦ G)
      (boxInclusion n r) hK)
    (boxLevel_boxInclusion hL₁) (boxLevel_boxInclusion hL₂)
  rwa [norm_placeAlong, card_map] at h4

/-! ### The infinite plane -/

variable (G) in
/-- **The expectations of the local operators in the infinite plane.** The numbers `ω r K`, for the
matrices `K` on the links in the square of radius `r`, are the limits of the expectations in the
lowest states of the tori, with the error `8 · 2^{n/2} e^{n/4} ‖K‖ 2^{-m}` for an operator on `n`
links of the square and all tori with a side larger than `2 (m + r) + 2`. -/
def IsPlaneMean (b J : ℝ) (p : ℝ × ℝ)
    (ω : ∀ r : ℕ, Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ → ℂ) : Prop :=
  ∀ (r m L : ℕ) [NeZero L] (hL : 2 * (m + r) + 2 < L) (ψ : EuclideanSpace ℂ (TorusLink L L → G)),
    IsLowestState (torusTwoFieldHamiltonian G L p.1 b J p.2) ψ →
    ∀ (K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ) (s : Finset ↥(planeBox r)),
      K ∈ supportedOperators (fun _ : ↥(planeBox r) ↦ G) s →
        ‖localMean (by omega) ψ K - ω r K‖ ≤ 8 * localBound 4 s.card ‖K‖ * (1 / 2) ^ m

theorem tendsto_half_pow (B : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ B * (1 / 2) ^ m) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul B

/-- **The infinite plane: the expectations of all local operators converge**, exponentially fast. -/
theorem IsStrongUpTo.exists_isPlaneMean {b J v : ℝ} {p : ℝ × ℝ} (h : IsStrongUpTo G b J v p) :
    ∃ ω, IsPlaneMean G b J p ω := by
  choose ψ hψ using fun m : ℕ ↦ h.exists_isLowestState (m + 1)
  have hsub : ∀ (r m k l : ℕ), m ≤ k → m ≤ l →
      ∀ (K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ) (s : Finset ↥(planeBox r)),
      K ∈ supportedOperators (fun _ : ↥(planeBox r) ↦ G) s →
        ‖localMean (by omega) (ψ (2 * (k + r) + 2)) K -
          localMean (by omega) (ψ (2 * (l + r) + 2)) K‖ ≤
            8 * localBound 4 s.card ‖K‖ * (1 / 2) ^ m := fun r m k l hk hl K s hK ↦
    h.norm_localMean_sub_le (by omega) (by omega) (hψ _) (hψ _) hK
  have hlim : ∀ (r : ℕ) (K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ), ∃ z : ℂ,
      Filter.Tendsto (fun k : ℕ ↦ localMean (by omega) (ψ (2 * (k + r) + 2)) K) Filter.atTop
        (nhds z) := fun r K ↦ by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
      (fun m ↦ 8 * localBound 4 (univ : Finset ↥(planeBox r)).card ‖K‖ * (1 / 2) ^ m)
      (fun k l m hk hl ↦ ?_) (tendsto_half_pow _))
    rw [dist_eq_norm]
    exact hsub r m k l hk hl K univ (by rw [supportedOperators_univ]; trivial)
  choose ω hω using hlim
  refine ⟨ω, fun r m L _ hL φ hφ K s hK ↦ ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub (hω r K)).norm
    (Filter.eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩)
  exact h.norm_localMean_sub_le hL (by omega) hφ (hψ _) hK

/-- **The expectations in the infinite plane are Lipschitz continuous in the fields.** -/
theorem IsStrongUpTo.norm_planeMean_sub_le {b J v v' : ℝ} {p p' : ℝ × ℝ}
    (h : IsStrongUpTo G b J v p) (h' : IsStrongUpTo G b J v' p')
    {ω ω' : ∀ r : ℕ, Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ → ℂ}
    (hω : IsPlaneMean G b J p ω) (hω' : IsPlaneMean G b J p' ω') {r : ℕ}
    {K : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ} {s : Finset ↥(planeBox r)}
    (hK : K ∈ supportedOperators (fun _ : ↥(planeBox r) ↦ G) s) :
    ‖ω' r K - ω r K‖ ≤ 8 * localBound 4 s.card ‖K‖ * (dist p' p / v) := by
  set B := 8 * localBound 4 s.card ‖K‖ with hB
  have key : ∀ m : ℕ, ‖ω' r K - ω r K‖ ≤ B * (dist p' p / v) + 2 * B * (1 / 2) ^ m := fun m ↦ by
    obtain ⟨ψ, hψ⟩ := h.exists_isLowestState (2 * (m + r) + 3)
    obtain ⟨ψ', hψ'⟩ := h'.exists_isLowestState (2 * (m + r) + 3)
    have h1 := hω r m _ (by omega) ψ hψ K s hK
    have h2 := hω' r m _ (by omega) ψ' hψ' K s hK
    have h3 := h.norm_mean_sub_le (η := dist p' p)
      ((Real.dist_eq _ _).symm.trans_le (le_max_left _ _))
      (by rw [sub_self, abs_zero]; exact dist_nonneg)
      (by rw [sub_self, abs_zero]; exact dist_nonneg)
      ((Real.dist_eq _ _).symm.trans_le (le_max_right _ _)) hψ hψ'
      (placeAlong_mem_supportedOperators_map (X := fun _ ↦ G)
        (boxLink (2 * (m + r) + 3) r (by omega)) hK)
    rw [norm_placeAlong, card_map] at h3
    have h4 : ω' r K - ω r K = (localMean (by omega) ψ' K - localMean (by omega) ψ K) -
        (localMean (by omega) ψ' K - ω' r K) + (localMean (by omega) ψ K - ω r K) := by ring
    rw [h4]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h1).trans ?_)
    have h5 := add_le_add h3 h2
    change ‖localMean _ ψ' K - localMean _ ψ K‖ + _ ≤ _ at h5
    linarith
  have h1 := (tendsto_half_pow (2 * B)).const_add (B * (dist p' p / v))
  rw [add_zero] at h1
  exact ge_of_tendsto' h1 key

/-! ### The densities -/

/-- A lowest state, normalized. -/
theorem IsLowest.isLowestState {L : ℕ} [NeZero L] {a b J h E₀ : ℝ}
    {f : EuclideanSpace ℂ (TorusLink L L → G)} (hf : IsLowest a b J h E₀ f) :
    IsLowestState (torusTwoFieldHamiltonian G L a b J h) (((‖f‖⁻¹ : ℝ) : ℂ) • f) := by
  have h4 : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf.ne_zero
  refine ⟨?_, E₀, ?_, hf.lowest⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h4]
  · rw [map_smul, hf.energy, smul_comm]

/-- The mean of a diagonal projection in a normalized state. -/
theorem star_dotProduct_diagonal {n : Type*} [Fintype n] [DecidableEq n] (P : n → Prop)
    [DecidablePred P] (f : EuclideanSpace ℂ n) :
    star (((‖f‖⁻¹ : ℝ) : ℂ) • f).ofLp ⬝ᵥ
        (diagonal (fun x ↦ if P x then (1 : ℂ) else 0) *ᵥ (((‖f‖⁻¹ : ℝ) : ℂ) • f).ofLp) =
      ((‖WithLp.toLp 2 fun x ↦ if P x then f x else 0‖ ^ 2 / ‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Complex.ofReal_div, Complex.ofReal_sum, sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  have h1 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  split_ifs
  · rw [← h1, Complex.star_def]
    push_cast
    ring
  · simp

/-- **The densities of the nontrivial holonomies and of the links with a value other than one are
Lipschitz continuous**, with a constant that does not depend on the size of the torus. -/
theorem IsStrongUpTo.abs_density_sub_le {b J v : ℝ} {p p' : ℝ × ℝ} (h : IsStrongUpTo G b J v p)
    {L : ℕ} [NeZero L] {E₀ E₀' : ℝ} {f f' : EuclideanSpace ℂ (TorusLink L L → G)}
    (hf : IsLowest p.1 b J p.2 E₀ f) (hf' : IsLowest p'.1 b J p'.2 E₀' f') :
    |vortexDensity f' - vortexDensity f| ≤ 8 * localBound 4 4 1 * (dist p' p / v) ∧
      |fieldDensity f' - fieldDensity f| ≤ 8 * localBound 4 1 1 * (dist p' p / v) := by
  have hn := hf.ne_zero
  have hn' := hf'.ne_zero
  have hL : (0 : ℝ) < L ^ 2 := sq_L_pos
  have hpq : 0 ≤ dist p' p / v := div_nonneg dist_nonneg h.pos.le
  have hmean : ∀ {O : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ}
      {s : Finset (TorusLink L L)} {k : ℕ}, O ∈ supportedOperators (fun _ : TorusLink L L ↦ G) s →
      ‖O‖ ≤ 1 → s.card ≤ k → ‖star (((‖f'‖⁻¹ : ℝ) : ℂ) • f').ofLp ⬝ᵥ
          (O *ᵥ (((‖f'‖⁻¹ : ℝ) : ℂ) • f').ofLp) - star (((‖f‖⁻¹ : ℝ) : ℂ) • f).ofLp ⬝ᵥ
            (O *ᵥ (((‖f‖⁻¹ : ℝ) : ℂ) • f).ofLp)‖ ≤ 8 * localBound 4 k 1 * (dist p' p / v) :=
    fun {O s k} hO hO1 hk ↦ by
      refine (h.norm_mean_sub_le (η := dist p' p)
        ((Real.dist_eq _ _).symm.trans_le (le_max_left _ _))
        (by rw [sub_self, abs_zero]; exact dist_nonneg)
        (by rw [sub_self, abs_zero]; exact dist_nonneg)
        ((Real.dist_eq _ _).symm.trans_le (le_max_right _ _)) hf.isLowestState
        hf'.isLowestState hO).trans ?_
      have h1 := localBound_mono 4 hk (norm_nonneg O) hO1
      gcongr
  -- The mean over the translations.
  have hsum : ∀ {ι : Type} [Fintype ι] (x x' : ι → ℝ) (B : ℝ), (∀ i, |x' i - x i| ≤ B) →
      |∑ i, x i - ∑ i, x' i| ≤ Fintype.card ι * B := fun {ι} _ x x' B hB ↦ by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ ↦ ?_).trans_eq ?_)
    · rw [abs_sub_comm]
      exact hB i
    · rw [card_univ, nsmul_eq_mul]
  constructor
  · have h1 := hsum (fun v ↦ ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2 / ‖f‖ ^ 2)
      (fun v ↦ ‖flatPart (squareTorus L) (squarePlaquette v) f'‖ ^ 2 / ‖f'‖ ^ 2)
      (8 * localBound 4 4 1 * (dist p' p / v)) fun w ↦ by
        have h2 := hmean (k := 4) (flatMatrix_mem (G := G) (squareTorus L)
          (squareTorusPlaquettes L) w) (norm_flatMatrix_le _ _ w) (by
            change (rectanglePlaquettes L L w).2.links.card ≤ 4
            rw [links_rectanglePlaquettes]
            exact card_le_four)
        rw [flatMatrix, star_dotProduct_diagonal _ f, star_dotProduct_diagonal _ f',
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
        exact h2
    rw [vortexDensity_eq hn, vortexDensity_eq hn', sub_sub_sub_cancel_left]
    rw [card_plaquettes, ← sum_div, ← sum_div] at h1
    rw [mul_comm ((L : ℝ) ^ 2), mul_comm ((L : ℝ) ^ 2), ← div_div, ← div_div, ← sub_div, abs_div,
      abs_of_pos hL, div_le_iff₀ hL, mul_comm _ ((L : ℝ) ^ 2)]
    exact h1
  · have h1 := hsum (fun e ↦ ‖unitPart e f‖ ^ 2 / ‖f‖ ^ 2)
      (fun e ↦ ‖unitPart e f'‖ ^ 2 / ‖f'‖ ^ 2)
      (8 * localBound 4 1 1 * (dist p' p / v)) fun e ↦ by
        have h2 := hmean (k := 1) (placeAt_mem_supportedOperators (X := fun _ : TorusLink L L ↦ G)
          e (unitMatrix G)) ((norm_placeAt_le (X := fun _ : TorusLink L L ↦ G) e _).trans
            norm_unitMatrix_le) (card_singleton e).le
        rw [unitMatrix, placeAt_diagonal (X := fun _ : TorusLink L L ↦ G),
          star_dotProduct_diagonal (fun g : TorusLink L L → G ↦ g e = 1) f,
          star_dotProduct_diagonal (fun g : TorusLink L L → G ↦ g e = 1) f',
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
        exact h2
    rw [fieldDensity_eq hn, fieldDensity_eq hn', sub_sub_sub_cancel_left]
    rw [card_squareTorus_links _, ← sum_div, ← sum_div] at h1
    have hL2 : (0 : ℝ) < 2 * L ^ 2 := by positivity
    have h3 : ∀ x y : ℝ, x / (2 * (L ^ 2 * y)) = x / y / (2 * L ^ 2) := fun x y ↦ by
      rw [div_div]
      congr 1
      ring
    rw [h3, h3, ← sub_div, abs_div, abs_of_pos hL2, div_le_iff₀ hL2,
      mul_comm _ (2 * (L : ℝ) ^ 2)]
    exact h1

end LGT.GroupElement

end
