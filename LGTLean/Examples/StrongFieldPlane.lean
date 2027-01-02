/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongFieldTorus
import LGTLean.Gauge.Lattices.TorusDistance
import LGTLean.Models.PureGauge.StrongFieldLimit

/-!
# Strong fields: the infinite plane, and local expectations that depend smoothly on the fields

The gauge theory in two fields
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on the `L × L` torus, for a
finite group `G`, abelian or not, as in `LGTLean/Examples/StrongFieldTorus.lean`. The theorems of
`LGTLean/Models/PureGauge/StrongFieldLimit.lean` apply with `k = 4`, `D = 6`, so for
`240 e v ≤ √((a - h)² + 4 a h / q)` and `|b|, |J| ≤ v/2`.

* `LGT.GroupElement.squarePatch`: the torus with the map from the links of the plane.
* `LGT.GroupElement.exhausts_squarePatch`: **the tori exhaust the plane**, so that
  `LGT.GroupElement.IsStrongUpTo.exists_isLimitMean` and
  `LGT.GroupElement.IsStrongUpTo.norm_limitMean_sub_le` hold for them: the expectations of all local
  operators converge, and the limits are Lipschitz continuous in the fields.

The tori in all dimensions are in `LGTLean/Examples/StrongFieldHypercubic.lean`.
-/

open Finset

noncomputable section

namespace LGT.GroupElement

open ProductVacuum StrongFields
open AbelianDuality (TorusLink cycleDist cycleDist_triangle cycleDist_add_one_le cycleDist_comm)

local notation "𝔼" => (ℤ × ℤ) × Bool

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

/-- The square lattice on the plane. -/
def planeLattice : Lattice (ℤ × ℤ) 𝔼 where
  src e := e.1
  dst e := match e.2 with
    | false => (e.1.1 + 1, e.1.2)
    | true => (e.1.1, e.1.2 + 1)

/-- The steps of a plaquette of the plane. -/
def planeSteps (z : ℤ × ℤ) : List (𝔼 × Bool) :=
  [((z, false), false), (((z.1 + 1, z.2), true), false), (((z.1, z.2 + 1), false), true),
    ((z, true), true)]

/-- **The `L × L` torus**, with the map from the plane. -/
def squarePatch (L : ℕ) [NeZero L] : FinitePatch planeLattice planeSteps where
  V := ZMod L × ZMod L
  E := TorusLink L L
  P := ZMod L × ZMod L
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  fintypeP := inferInstance
  Λ := squareTorus L
  plaq := squareTorusPlaquettes L
  vertex := wrapVertex L
  link := wrapLink L
  plaquette := wrapVertex L
  src_link _ := rfl
  dst_link e := by
    obtain ⟨⟨x, y⟩, _ | _⟩ := e <;> simp [planeLattice, wrapLink, wrapVertex]
  steps_plaquette z := by
    simp [planeSteps, wrapLink, wrapVertex]

theorem planeEnd_mem {n : ℕ} {e : 𝔼} (he : e.1 ∈ planeSquare n) :
    planeLattice.dst e ∈ planeSquare (n + 1) := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  rw [mem_planeSquare] at he ⊢
  cases d <;> simp only [planeLattice] <;> push_cast at he ⊢ <;> omega

/-- The largest coordinate of the links in a finite set, up to the sign. -/
def planeRadius (B : Finset 𝔼) : ℕ := B.sup fun e ↦ max e.1.1.natAbs e.1.2.natAbs

theorem mem_planeSquare_planeRadius {B : Finset 𝔼} {e : 𝔼} (he : e ∈ B) :
    e.1 ∈ planeSquare (planeRadius B) := by
  have h1 := Finset.le_sup (f := fun e : 𝔼 ↦ max e.1.1.natAbs e.1.2.natAbs) he
  beta_reduce at h1
  rw [mem_planeSquare, planeRadius]
  omega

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

/-! ### The tori exhaust the plane -/

theorem mem_links_plaquette {L : ℕ} (v : ZMod L × ZMod L) :
    (v, false) ∈ (squareTorusPlaquettes L v).2.links := by
  rw [show (squareTorusPlaquettes L v).2.links = _ from links_rectanglePlaquettes v]
  simp

theorem card_links_plaquette_le {L : ℕ} (v : ZMod L × ZMod L) :
    (squareTorusPlaquettes L v).2.links.card ≤ 4 := by
  rw [show (squareTorusPlaquettes L v).2.links = _ from links_rectanglePlaquettes v]
  exact card_le_four

theorem covers_squarePatch (B : Finset 𝔼) (n L : ℕ) [NeZero L]
    (hL : 2 * (n + planeRadius B) + 2 < L) :
    (squarePatch L).Covers (planeSquare (n + planeRadius B)) (planeSquare (n + planeRadius B))
      (planeBox (n + planeRadius B + 1)) B n := by
  set r := planeRadius B with hr
  have key : ∀ e : TorusLink L L, boxLevel L r e < n →
      ∃ z ∈ planeSquare (n + r), wrapVertex L z = e.1 := fun e he ↦
    exists_wrapVertex (by rw [boxLevel] at he; omega)
  have hsub : ∀ {z : ℤ × ℤ}, z ∈ planeSquare (n + r) → z ∈ planeSquare (n + r + 1) :=
    fun {z} hz ↦ by
      rw [mem_planeSquare] at hz ⊢
      omega
  refine ⟨⟨fun e he e' he' h ↦ ?_, fun x hx y hy h ↦ (wrapVertex_inj hx hy (by omega)).1 h,
    fun x hx y hy h ↦ (wrapVertex_inj hx hy (by omega)).1 h,
    fun e he x hx h ↦ (wrapVertex_inj (mem_planeBox.1 he) hx (by omega)).1 h,
    fun e he x hx h ↦ (wrapVertex_inj (planeEnd_mem (mem_planeBox.1 he)) hx (by omega)).1 h,
    fun z hz s hs ↦ ?_, fun x hx e he ↦ ?_⟩, fun e he ↦ ?_, boxLevel L r, isLevel_boxLevel L r,
    fun f hf ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun e he ↦ ?_⟩
  · have h1 := Prod.ext_iff.1 h
    exact Prod.ext ((wrapVertex_inj (mem_planeBox.1 he) (mem_planeBox.1 he') (by omega)).1 h1.1)
      h1.2
  · rw [mem_planeSquare] at hz
    rw [mem_planeBox, mem_planeSquare]
    simp only [planeSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> push_cast <;> omega
  · obtain ⟨⟨y₁, y₂⟩, d⟩ := (e : TorusLink L L)
    rcases he with h | h
    · exact ⟨(x, d), mem_planeBox.2 (hsub hx), Prod.ext (Eq.symm h) rfl⟩
    · have hx' := mem_planeSquare.1 hx
      have h1 := Prod.ext_iff.1 h
      cases d
      · refine ⟨((x.1 - 1, x.2), false), ?_, Prod.ext (Prod.ext ?_ (Eq.symm h1.2)) rfl⟩
        · rw [mem_planeBox, mem_planeSquare]
          push_cast
          omega
        · change ((x.1 - 1 : ℤ) : ZMod L) = y₁
          rw [Int.cast_sub, Int.cast_one, sub_eq_iff_eq_add]
          exact Eq.symm h1.1
      · refine ⟨((x.1, x.2 - 1), true), ?_, Prod.ext (Prod.ext (Eq.symm h1.1) ?_) rfl⟩
        · rw [mem_planeBox, mem_planeSquare]
          push_cast
          omega
        · change ((x.2 - 1 : ℤ) : ZMod L) = y₂
          rw [Int.cast_sub, Int.cast_one, sub_eq_iff_eq_add]
          exact Eq.symm h1.2
  · have h1 := mem_planeSquare_planeRadius he
    rw [mem_planeBox]
    rw [mem_planeSquare] at h1 ⊢
    omega
  · have h4 := mem_planeSquare.1 (mem_planeSquare_planeRadius hf)
    have h5 : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r → cycleDist (x : ZMod L) 0 ≤ r := fun x hx hx' ↦ by
      rw [cycleDist, sub_zero, (ZMod.valMinAbs_spec _ x).2 ⟨rfl, by constructor <;> omega⟩]
      omega
    exact Nat.sub_eq_zero_of_le (max_le (h5 _ h4.1.1 h4.1.2) (h5 _ h4.2.1 h4.2.2))
  · exact key (v, false) (hv _ (mem_links_plaquette v))
  · exact key (v, false) (hv _ (mem_filter.2 ⟨mem_univ _, .inl rfl⟩))
  · obtain ⟨z, hz, h⟩ := key e he
    exact ⟨(z, e.2), mem_planeBox.2 (hsub hz), Prod.ext h rfl⟩

/-- **The tori exhaust the plane.** -/
theorem exhausts_squarePatch : Exhausts (fun L _ ↦ squarePatch L) planeRadius 4 6 where
  bounded L _ _ := ⟨card_links_plaquette_le, card_starLinks_torus_le,
    fun e ↦ Nat.add_le_add_right (card_plaquettes_torus_le (M := L) (N := L) e) 2⟩
  covers B n := ⟨_, _, _, fun L _ hL ↦ covers_squarePatch B n L hL⟩

end LGT.GroupElement

end
