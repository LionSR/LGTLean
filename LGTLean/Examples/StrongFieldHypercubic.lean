/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupDimensions
import LGTLean.Examples.StrongCouplingU1Infinite
import LGTLean.Gauge.Lattices.TorusDistance
import LGTLean.Models.PureGauge.StrongFieldLimit
import LGTLean.Realization.InfiniteLattice

/-!
# Strong fields in every space dimension: the infinite lattice

The gauge theory in two fields
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on the torus `(ℤ/L)^d`,
`d ≥ 2`, for a finite group, abelian or not. A plaquette has four links, a vertex `2d`, and a link
is in `2 (d - 1)` plaquettes, so the theorems of `LGTLean/Models/PureGauge/StrongFieldLimit.lean`
apply with `k = 2d` and `D = 2d + 2`.

* `LGT.GroupElement.hypercubicPatch`: the torus with the map from the links of `ℤ^d`.
* `LGT.GroupElement.exhausts_hypercubicPatch`: **the tori exhaust `ℤ^d`**, so that
  `LGT.GroupElement.IsStrongUpTo.exists_isLimitMean` and
  `LGT.GroupElement.IsStrongUpTo.norm_limitMean_sub_le` hold for them.

The consequences are collected in `LGTLean/Examples/StrongFieldDimensions.lean`. The square torus,
with its own names for the links, is in `LGTLean/Examples/StrongFieldPlane.lean`.
-/

open Finset

noncomputable section

namespace LGT.GroupElement

open ProductVacuum StrongFields
open AbelianDuality (cycleDist cycleDist_triangle cycleDist_add_one_le cycleDist_comm)

variable {d : ℕ}

/-! ### The torus as an image of the lattice `ℤ^d` -/

/-- The vertex of the torus under a vertex of `ℤ^d`. -/
def wrapPoint (L : ℕ) (x : Fin d → ℤ) : Fin d → ZMod L := fun i ↦ (x i : ZMod L)

theorem wrapPoint_add_single (L : ℕ) (x : Fin d → ℤ) (μ : Fin d) :
    wrapPoint L (x + Pi.single μ 1) = wrapPoint L x + Pi.single μ 1 := by
  funext i
  by_cases h : i = μ
  · subst h
    simp [wrapPoint]
  · simp [wrapPoint, h]

/-- **The torus `(ℤ/L)^d`**, with the map from `ℤ^d`. -/
def hypercubicPatch (d L : ℕ) [NeZero L] :
    FinitePatch (zLattice d) (infinitePlaquetteSteps (d := d)) where
  V := Fin d → ZMod L
  E := (Fin d → ZMod L) × Fin d
  P := (Fin d → ZMod L) × Plane d
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  fintypeP := inferInstance
  Λ := hypercubicTorus L d
  plaq := hypercubicSquares L d
  vertex := wrapPoint L
  link e := (wrapPoint L e.1, e.2)
  plaquette p := (wrapPoint L p.1, p.2)
  src_link _ := rfl
  dst_link e := (wrapPoint_add_single L e.1 e.2).symm
  steps_plaquette p := by
    simp [hypercubicSquares, hypercubicPlaquette, infinitePlaquetteSteps, wrapPoint_add_single]

/-- The vertices of `ℤ^d` with coordinates of absolute value at most `n`. -/
def cube (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc (-(n : ℤ)) n

theorem mem_cube {n : ℕ} {x : Fin d → ℤ} : x ∈ cube d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [cube, Fintype.mem_piFinset]

theorem cast_inj_of_lt {L : ℕ} {x y : ℤ} (h1 : x - y < L) (h2 : y - x < L)
    (h : (x : ZMod L) = y) : x = y := by
  have h3 : ((x - y : ℤ) : ZMod L) = 0 := by rw [Int.cast_sub, h, sub_self]
  have h4 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3)
    (abs_lt.2 ⟨by linarith, h1⟩)
  exact sub_eq_zero.1 h4

theorem wrapPoint_inj {L m n : ℕ} {x y : Fin d → ℤ} (hx : x ∈ cube d m) (hy : y ∈ cube d n)
    (h : m + n < L) (hxy : wrapPoint L x = wrapPoint L y) : x = y := by
  rw [mem_cube] at hx hy
  funext i
  have h1 := hx i
  have h2 := hy i
  exact cast_inj_of_lt (by omega) (by omega) (congrFun hxy i)

theorem add_single_mem_cube {n : ℕ} {x : Fin d → ℤ} (hx : x ∈ cube d n) (μ : Fin d) :
    x + Pi.single μ 1 ∈ cube d (n + 1) := by
  rw [mem_cube] at hx ⊢
  intro i
  have h1 := hx i
  by_cases h : i = μ
  · subst h
    rw [Pi.add_apply, Pi.single_eq_same]
    omega
  · rw [Pi.add_apply, Pi.single_eq_of_ne h]
    omega

theorem sub_single_mem_cube {n : ℕ} {x : Fin d → ℤ} (hx : x ∈ cube d n) (μ : Fin d) :
    x - Pi.single μ 1 ∈ cube d (n + 1) := by
  rw [mem_cube] at hx ⊢
  intro i
  have h1 := hx i
  by_cases h : i = μ
  · subst h
    rw [Pi.sub_apply, Pi.single_eq_same]
    omega
  · rw [Pi.sub_apply, Pi.single_eq_of_ne h]
    omega

theorem cube_mono {m n : ℕ} (h : m ≤ n) : cube d m ⊆ cube d n := fun x hx ↦ by
  rw [mem_cube] at hx ⊢
  intro i
  have := hx i
  omega

/-- The largest coordinate of the links in a finite set, up to the sign. -/
def linkRadius (B : Finset (IntLink d)) : ℕ := B.sup fun e ↦ univ.sup fun i ↦ (e.1 i).natAbs

theorem mem_cube_linkRadius {B : Finset (IntLink d)} {e : IntLink d} (he : e ∈ B) :
    e.1 ∈ cube d (linkRadius B) := by
  rw [mem_cube]
  intro i
  have h1 : (e.1 i).natAbs ≤ linkRadius B :=
    (Finset.le_sup (f := fun i ↦ (e.1 i).natAbs) (mem_univ i)).trans
      (Finset.le_sup (f := fun e : IntLink d ↦ univ.sup fun i ↦ (e.1 i).natAbs) he)
  omega

/-! ### The distance from a cube -/

/-- The distance of a vertex of the torus from the cube of radius `r`. -/
def cubeLevel (r : ℕ) {L : ℕ} (x : Fin d → ZMod L) : ℕ := (univ.sup fun i ↦ cycleDist (x i) 0) - r

theorem cubeLevel_le {r L : ℕ} [NeZero L] {x y c : Fin d → ZMod L}
    (hx : ∀ i, x i = c i ∨ x i = c i + 1) (hy : ∀ i, y i = c i ∨ y i = c i + 1) :
    cubeLevel r x ≤ cubeLevel r y + 1 := by
  have h : (univ.sup fun i ↦ cycleDist (x i) 0) ≤ (univ.sup fun i ↦ cycleDist (y i) 0) + 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    have h1 := cycleDist_add_one_le (c i)
    have h2 := cycleDist_triangle (x i) (y i) 0
    have h3 : cycleDist (x i) (y i) ≤ 1 := by
      rcases hx i with h | h <;> rcases hy i with h' | h' <;> rw [h, h']
      · simp [cycleDist]
      · rwa [cycleDist_comm]
      · exact h1
      · simp [cycleDist]
    have h4 := Finset.le_sup (f := fun i ↦ cycleDist (y i) 0) (mem_univ i)
    beta_reduce at h4
    omega
  rw [cubeLevel, cubeLevel]
  omega

theorem exists_wrapPoint {r n L : ℕ} {x : Fin d → ZMod L} (h : cubeLevel r x < n) :
    ∃ z ∈ cube d (n + r), wrapPoint L z = x := by
  refine ⟨fun i ↦ (x i).valMinAbs, mem_cube.2 fun i ↦ ?_, funext fun i ↦ ZMod.coe_valMinAbs _⟩
  have h1 := Finset.le_sup (f := fun i ↦ cycleDist (x i) 0) (mem_univ i)
  rw [cubeLevel] at h
  simp only [cycleDist, sub_zero] at h1 h
  omega

theorem cubeLevel_wrapPoint {r L : ℕ} [NeZero L] (h : 2 * r < L) {x : Fin d → ℤ}
    (hx : x ∈ cube d r) :
    cubeLevel r (wrapPoint L x) = 0 := by
  refine Nat.sub_eq_zero_of_le (Finset.sup_le fun i _ ↦ ?_)
  have h1 := mem_cube.1 hx i
  rw [wrapPoint, cycleDist, sub_zero,
    (ZMod.valMinAbs_spec _ (x i)).2 ⟨rfl, by constructor <;> omega⟩]
  omega

theorem single_apply_zero_or_one {L : ℕ} (μ i : Fin d) :
    (Pi.single μ 1 : Fin d → ZMod L) i = 0 ∨ (Pi.single μ 1 : Fin d → ZMod L) i = 1 := by
  by_cases h : i = μ
  · subst h
    simp
  · simp [h]

theorem isLevel_cubeLevel (r L : ℕ) [NeZero L] :
    IsLevel (fieldLinks (hypercubicTorus L d) (hypercubicSquares L d))
      fun e ↦ cubeLevel r e.1 := by
  have key : ∀ (x c : Fin d → ZMod L) (μ : Fin d), x = c ∨ x = c + Pi.single μ 1 →
      ∀ i, x i = c i ∨ x i = c i + 1 := fun x c μ h i ↦ by
    rcases h with rfl | rfl
    · exact .inl rfl
    · rw [Pi.add_apply]
      rcases single_apply_zero_or_one (L := L) μ i with h | h <;> simp [h]
  rintro ((p | v) | (e | e))
  · intro e he e' he'
    have h1 : ∀ e ∈ (hypercubicSquares L d p).2.links, ∀ i, e.1 i = p.1 i ∨ e.1 i = p.1 i + 1 :=
      fun e he ↦ by
        have h2 := links_hypercubicPlaquette p.1 p.2.val.1 p.2.val.2
        rw [show (hypercubicSquares L d p).2.links = _ from h2] at he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        exacts [key _ _ p.2.val.1 (.inl rfl), key _ _ _ (.inr rfl), key _ _ _ (.inr rfl),
          key _ _ p.2.val.1 (.inl rfl)]
    exact cubeLevel_le (h1 e he) (h1 e' he')
  · intro e he e' he'
    have h1 : ∀ e ∈ starLinks (hypercubicTorus L d) v, ∀ i,
        e.1 i = v i - 1 ∨ e.1 i = v i - 1 + 1 := fun e he i ↦ by
      rw [sub_add_cancel]
      rcases (mem_filter.1 he).2 with h | h
      · exact .inr (congrFun h i)
      · have h2 : (e.1 + Pi.single e.2 1 : Fin d → ZMod L) i = v i := congrFun h i
        rw [Pi.add_apply] at h2
        rcases single_apply_zero_or_one (L := L) e.2 i with h3 | h3 <;> rw [h3] at h2
        · exact .inr (by rw [← h2, add_zero])
        · exact .inl (by rw [← h2, add_sub_cancel_right])
    exact cubeLevel_le (c := fun i ↦ v i - 1) (h1 e he) (h1 e' he')
  · intro f hf f' hf'
    rw [mem_singleton.1 hf, mem_singleton.1 hf']
    exact Nat.le_succ _
  · intro f hf f' hf'
    rw [mem_singleton.1 hf, mem_singleton.1 hf']
    exact Nat.le_succ _

/-! ### The tori exhaust `ℤ^d` -/

theorem covers_hypercubicPatch [NeZero d] (B : Finset (IntLink d)) (n L : ℕ) [NeZero L]
    (hL : 2 * (n + linkRadius B) + 2 < L) :
    (hypercubicPatch d L).Covers (cube d (n + linkRadius B)) (cube d (n + linkRadius B) ×ˢ univ)
      (cube d (n + linkRadius B + 1) ×ˢ univ) B n := by
  set r := linkRadius B with hr
  have hF : ∀ {e : IntLink d}, e ∈ cube d (n + r + 1) ×ˢ (univ : Finset (Fin d)) ↔
      e.1 ∈ cube d (n + r + 1) := fun {e} ↦ by rw [mem_product, and_iff_left (mem_univ _)]
  have hT : ∀ {p : InfinitePlaquette d}, p ∈ cube d (n + r) ×ˢ (univ : Finset (Plane d)) ↔
      p.1 ∈ cube d (n + r) := fun {p} ↦ by rw [mem_product, and_iff_left (mem_univ _)]
  have h0 : 0 < d := NeZero.pos d
  refine ⟨⟨fun e he e' he' h ↦ ?_, fun x hx y hy h ↦ wrapPoint_inj hx hy (by omega) h,
    fun p hp p' hp' h ↦ ?_, fun e he x hx h ↦ wrapPoint_inj (hF.1 he) hx (by omega) h,
    fun e he x hx h ↦ wrapPoint_inj (add_single_mem_cube (hF.1 he) e.2) hx (by omega) h,
    fun p hp s hs ↦ ?_, fun x hx e he ↦ ?_⟩,
    fun e he ↦ hF.2 (cube_mono (by omega) (mem_cube_linkRadius he)),
    fun e ↦ cubeLevel r e.1, isLevel_cubeLevel r L,
    fun f hf ↦ cubeLevel_wrapPoint (by omega) (mem_cube_linkRadius hf), fun p hp ↦ ?_,
    fun v hv ↦ ?_, fun e he ↦ ?_⟩
  · have h1 := Prod.ext_iff.1 h
    exact Prod.ext (wrapPoint_inj (hF.1 he) (hF.1 he') (by omega) h1.1) h1.2
  · have h1 := Prod.ext_iff.1 h
    exact Prod.ext (wrapPoint_inj (hT.1 hp) (hT.1 hp') (by omega) h1.1) h1.2
  · have h1 := hT.1 hp
    simp only [infinitePlaquetteSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [hF.2 (cube_mono (Nat.le_succ _) h1), hF.2 (add_single_mem_cube h1 _),
      hF.2 (add_single_mem_cube h1 _), hF.2 (cube_mono (Nat.le_succ _) h1)]
  · obtain ⟨y, μ⟩ := (e : (Fin d → ZMod L) × Fin d)
    rcases he with h | h
    · exact ⟨(x, μ), hF.2 (cube_mono (Nat.le_succ _) hx), Prod.ext (Eq.symm h) rfl⟩
    · refine ⟨(x - Pi.single μ 1, μ), hF.2 (sub_single_mem_cube hx μ), Prod.ext ?_ rfl⟩
      have h1 := wrapPoint_add_single L (x - Pi.single μ 1) μ
      rw [sub_add_cancel] at h1
      exact add_right_cancel (h1.symm.trans (Eq.symm h))
  · obtain ⟨z, hz, h⟩ := exists_wrapPoint (r := r) (n := n) (x := p.1) (hp (p.1, p.2.val.1) (by
      change _ ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links
      rw [links_hypercubicPlaquette]
      simp))
    exact ⟨(z, p.2), hT.2 hz, Prod.ext h rfl⟩
  · exact exists_wrapPoint (r := r) (hv (v, ⟨0, h0⟩) (mem_filter.2 ⟨mem_univ _, .inl rfl⟩))
  · obtain ⟨z, hz, h⟩ := exists_wrapPoint (r := r) he
    exact ⟨(z, e.2), hF.2 (cube_mono (Nat.le_succ _) hz), Prod.ext h rfl⟩

/-- **The tori `(ℤ/L)^d` exhaust `ℤ^d`**: a plaquette has four links, a vertex `2d`, and a link is
in `2 (d - 1)` plaquettes. -/
theorem exhausts_hypercubicPatch (hd : 2 ≤ d) : Exhausts (fun L _ ↦ hypercubicPatch d L)
    linkRadius (2 * d) (2 * d + 2) where
  bounded L _ hL := by
    have : Fact (1 < L) := ⟨hL⟩
    refine ⟨fun p ↦ ?_, fun v ↦ (card_filter_hypercubic_ends v).le, fun e ↦ ?_⟩
    · have h1 := card_links_hypercubicSquares (L := L) p
      change (hypercubicSquares L d p).2.links.card ≤ _
      omega
    · have h1 := card_filter_mem_links_hypercubicSquares (L := L) (d := d) e
      refine (Nat.add_le_add_right h1.le 4).trans (by omega)
  covers B n := by
    have : NeZero d := ⟨by omega⟩
    exact ⟨_, _, _, fun L _ hL ↦ covers_hypercubicPatch B n L hL⟩

end LGT.GroupElement

end
