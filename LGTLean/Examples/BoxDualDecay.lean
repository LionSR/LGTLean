/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoxDecay
import LGTLean.Examples.SeamBox
import LGTLean.Net.CollapsedGraph
import LGTLean.Net.SubBoxDual

/-!
# The dual Ising model of a box

The dual graph of the box of `LGTLean/Net/CubicCells.lean` has the cubes as vertices and one more
vertex, the exterior. For a sub-box all cubes outside are identified with the exterior
(`LGT.CubicCells.collapse`). For couplings that are at most those of a model with the finite
criterion of `LGTLean/Examples/AnisotropicIsing.lean`, with sides `M_i` of the finite set:

* `LGT.CubicCells.mean_exterior_le`: the correlation of a cube with the exterior is at most
  `2^{-k}`, if the distance of the cube to the outside of the sub-box is at least `k (M_i + 1)` in
  every direction;
* `LGT.CubicCells.mean_cubes_le`: without the bonds at the exterior the correlation of two cubes is
  at most `2^{-k}`, if their distance is more than `ρ_i ≥ k (M_i + 1)` in some direction `i`, where
  `ρ` satisfies this for all directions.

*Proof.* The box is a part of a large torus. The Ising model on the graph of the sub-box is that on
the torus with the spins `+1` outside, and more fixed spins increase the mean, so
`LGT.Ising.plusMean_box_le` applies to a box around the cube. For two cubes one spin is fixed.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.SpinClusters
open scoped symmDiff

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Sets without a coupling do not matter. -/
theorem coupledMean_congr_sets {S S' : E → Finset V} {t : E → ℝ} (h : ∀ e, t e ≠ 0 → S e = S' e)
    (f : (V → ℤˣ) → ℝ) : coupledMean S t f = coupledMean S' t f := by
  have h1 : coupledWeight S t = coupledWeight S' t := funext fun σ ↦ prod_congr rfl fun e _ ↦ by
    by_cases he : t e = 0
    · rw [he, zero_mul, zero_mul]
    · rw [h e he]
  rw [coupledMean, coupledMean, h1]

theorem mean_congr_ends {src dst src' dst' : E → V} {t : E → ℝ}
    (h : ∀ e, t e ≠ 0 → src e = src' e ∧ dst e = dst' e) (f : (V → ℤˣ) → ℝ) :
    mean src dst t f = mean src' dst' t f :=
  coupledMean_congr_sets (fun e he ↦ by rw [(h e he).1, (h e he).2]) f

/-- The correlation of two spins as the mean of one with the other one fixed. -/
theorem mean_pair_eq_plusMean (src dst : E → V) (t : E → ℝ) (x y : V) :
    mean src dst t (fun s ↦ spin {x} s * spin {y} s) = plusMean src dst t {y} x :=
  (plusMean_eq_mean (π := id) (j := Function.Embedding.refl E) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ h ↦ h) (fun e he ↦ (he e rfl).elim) (fun _ ↦ mem_singleton) x).symm

end LGT.Ising

namespace LGT.CubicCells

theorem torusDist_natCast {L a c : ℕ} [NeZero L] (h : 2 * ((a : ℤ) - c).natAbs ≤ L) :
    torusDist (a : ZMod L) (c : ZMod L) = ((a : ℤ) - c).natAbs := by
  rcases le_total a c with h1 | h1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 : ((a : ℤ) - (a + n : ℕ)).natAbs = n := by omega
    rw [h2] at h ⊢
    push_cast
    exact torusDist_add_natCast _ h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 : (((c + n : ℕ) : ℤ) - c).natAbs = n := by omega
    rw [h2] at h ⊢
    rw [torusDist_comm]
    push_cast
    exact torusDist_add_natCast _ h

/-- A ball in the cycle that does not go around it. -/
theorem le_of_torusDist_le {L a c ρ : ℕ} [NeZero L] (ha : a < L) (hc : ρ ≤ c) (hc' : c + ρ < L)
    (h : torusDist (a : ZMod L) (c : ZMod L) ≤ ρ) : c ≤ a + ρ ∧ a ≤ c + ρ := by
  set m := ((c : ZMod L) - a).valMinAbs with hm
  have h1 : m.natAbs ≤ ρ := h
  have h2 : ((m : ℤ) : ZMod L) = c - a := ZMod.coe_valMinAbs _
  have h3 : (((a : ℤ) - c + m : ℤ) : ZMod L) = 0 := by
    push_cast
    rw [h2]
    ring
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
  have h4 : q = 0 := by
    by_contra h5
    rcases lt_or_gt_of_ne h5 with h5 | h5
    · have : (L : ℤ) * q ≤ -L := by nlinarith
      omega
    · have : (L : ℤ) ≤ L * q := by nlinarith
      omega
  rw [h4, mul_zero] at hq
  omega

variable {n : Fin 3 → ℕ}

theorem cubeAt_eq_none {x : Fin 3 → ℤ} (h : ∃ j, ¬(0 ≤ x j ∧ x j < n j)) : cubeAt n x = none := by
  unfold cubeAt
  exact dite_eq_right fun h1 ↦ h.elim fun j hj ↦ hj (h1 j)

/-! ### The box in a torus -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point of the torus with given coordinates; `d` names the directions. -/
def torusPoint (d : Fin 3 ≃ ι) (L : ι → ℕ) (x : Fin 3 → ℕ) : Box L :=
  fun i ↦ ((x (d.symm i) : ℕ) : ZMod (L i))

theorem torusPoint_apply (d : Fin 3 ≃ ι) (L : ι → ℕ) (x : Fin 3 → ℕ) (j : Fin 3) :
    torusPoint d L x (d j) = ((x j : ℕ) : ZMod (L (d j))) := by
  change ((x (d.symm (d j)) : ℕ) : ZMod (L (d j))) = _
  rw [d.symm_apply_apply]

/-- The cube at a point of the torus. -/
def torusCube (d : Fin 3 ≃ ι) (L : ι → ℕ) (n : Fin 3 → ℕ) (v : Box L) : Option (BoxCube n) :=
  cubeAt n fun j ↦ ((v (d j)).val : ℤ)

section

variable (d : Fin 3 ≃ ι) {L : ι → ℕ} [∀ i, NeZero (L i)] (hL : ∀ j, n j + 1 ≤ L (d j))

include hL

theorem val_torusPoint {x : Fin 3 → ℕ} {j : Fin 3} (hx : x j ≤ n j) :
    (torusPoint d L x (d j)).val = x j := by
  rw [torusPoint_apply, ZMod.val_natCast_of_lt (by have := hL j; omega)]

theorem torusCube_eq_some {v : Box L} {q : BoxCube n} :
    torusCube d L n v = some q ↔ v = torusPoint d L fun j ↦ (q j : ℕ) := by
  rw [torusCube, cubeAt_eq_some]
  constructor
  · intro h
    refine funext fun i ↦ ?_
    obtain ⟨j, rfl⟩ := d.surjective i
    refine ZMod.val_injective _ ?_
    rw [val_torusPoint d hL (x := fun j ↦ (q j : ℕ)) (q j).isLt.le]
    have := h j
    omega
  · rintro rfl j
    rw [val_torusPoint d hL (x := fun j ↦ (q j : ℕ)) (q j).isLt.le]

/-- The bond of the torus at a plaquette. -/
def torusBond : BoxPlaq n ↪ Box L × ι where
  toFun p := (torusPoint d L (fun j ↦ (p.val.1 j : ℕ)) - Pi.single (d p.val.2) 1, d p.val.2)
  inj' p p' h1 := by
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 : p.val.2 = p'.val.2 := d.injective h3
    rw [h4] at h2
    have h5 := sub_left_injective h2
    refine Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext ?_) h4)
    have h6 := congrArg ZMod.val (congrFun h5 (d j))
    rwa [val_torusPoint d hL (x := fun j ↦ (p.val.1 j : ℕ)) (Nat.lt_succ_iff.1 (p.val.1 j).isLt),
      val_torusPoint d hL (x := fun j ↦ (p'.val.1 j : ℕ)) (Nat.lt_succ_iff.1 (p'.val.1 j).isLt)]
        at h6

theorem torusCube_bdst (p : BoxPlaq n) :
    torusCube d L n (bdst L (torusBond d hL p)) = plaqDst p := by
  have h1 : bdst L (torusBond d hL p) = torusPoint d L fun j ↦ (p.val.1 j : ℕ) :=
    sub_add_cancel _ _
  rw [h1]
  refine congrArg (cubeAt n) (funext fun j ↦ ?_)
  rw [val_torusPoint d hL (x := fun j ↦ (p.val.1 j : ℕ)) (Nat.lt_succ_iff.1 (p.val.1 j).isLt)]
  rfl

theorem torusCube_bsrc (p : BoxPlaq n) :
    torusCube d L n (bsrc L (torusBond d hL p)) = plaqSrc p := by
  set k := p.val.2 with hk
  have hlt : ∀ j, (p.val.1 j : ℕ) ≤ n j := fun j ↦ Nat.lt_succ_iff.1 (p.val.1 j).isLt
  set v : Box L := bsrc L (torusBond d hL p) with hv
  have h1 : ∀ j ≠ k, (v (d j)).val = (p.val.1 j : ℕ) := fun j hj ↦ by
    change ((torusPoint d L (fun j ↦ (p.val.1 j : ℕ)) - Pi.single (d p.val.2) 1 : Box L)
      (d j)).val = _
    rw [Pi.sub_apply, Pi.single_eq_of_ne (fun h2 ↦ hj (d.injective h2)), sub_zero,
      val_torusPoint d hL (x := fun j ↦ (p.val.1 j : ℕ)) (hlt j)]
  have h2 : v (d k) = ((p.val.1 k : ℕ) : ZMod (L (d k))) - 1 := by
    change (torusPoint d L (fun j ↦ (p.val.1 j : ℕ)) - Pi.single (d p.val.2) 1 : Box L) (d k) = _
    rw [Pi.sub_apply, Pi.single_eq_same, torusPoint_apply]
  have hLk := hL k
  rcases Nat.eq_zero_or_pos (p.val.1 k : ℕ) with h3 | h3
  · -- the plaquette is in the lower face
    have h4 : v (d k) = ((L (d k) - 1 : ℕ) : ZMod (L (d k))) := by
      rw [h2, h3, Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    rw [show plaqSrc p = none from cubeAt_eq_none ⟨k, fun h4 ↦ by
      have h5 := h4.1
      change (0 : ℤ) ≤ ((p.val.1 k : ℕ) : ℤ) - unit k k at h5
      rw [h3, unit, Pi.single_eq_same] at h5
      omega⟩]
    refine cubeAt_eq_none ⟨k, fun h5 ↦ ?_⟩
    rw [h4, ZMod.val_natCast_of_lt (by omega)] at h5
    omega
  · refine congrArg (cubeAt n) (funext fun j ↦ ?_)
    change ((v (d j)).val : ℤ) = ((p.val.1 j : ℕ) : ℤ) - unit k j
    by_cases hj : j = k
    · rw [hj]
      have h4 : v (d k) = (((p.val.1 k : ℕ) - 1 : ℕ) : ZMod (L (d k))) := by
        rw [h2, Nat.cast_sub h3, Nat.cast_one]
      have h5 := hlt k
      rw [h4, ZMod.val_natCast_of_lt (by omega), unit, Pi.single_eq_same]
      omega
    · rw [h1 j hj, unit, Pi.single_eq_of_ne hj, sub_zero]

end

/-! ### The two estimates -/

/-- The sides of a torus with room for the box and for the finite set of the criterion. -/
def torusSide (d : Fin 3 ≃ ι) (M : ι → ℕ) (n : Fin 3 → ℕ) (i : ι) : ℕ :=
  M i + 2 * n (d.symm i) + 2

theorem torusSide_apply (d : Fin 3 ≃ ι) (M : ι → ℕ) (n : Fin 3 → ℕ) (j : Fin 3) :
    torusSide d M n (d j) = M (d j) + 2 * n j + 2 := by
  rw [torusSide, d.symm_apply_apply]

instance (d : Fin 3 ≃ ι) (M : ι → ℕ) (n : Fin 3 → ℕ) (i : ι) : NeZero (torusSide d M n i) :=
  ⟨by unfold torusSide; omega⟩

variable {M : ι → ℕ} [∀ i, NeZero (M i)]

/-- The effect of fixed spins at a distance from a point of the torus. -/
theorem plusMean_torus_le (d : Fin 3 ≃ ι) {t : ι → ℝ} (ht1 : ∀ i, t i < 1) {S : Finset (Box M)}
    (hS : Disjoint S (Ising.walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S) (h : exitWeight M t S x₀ ≤ 1 / 2)
    {t' : Box (torusSide d M n) × ι → ℝ} (ht' : ∀ e, 0 ≤ t' e) (htt : ∀ e, t' e ≤ t e.2)
    {ρ : Fin 3 → ℕ} {k : ℕ} (hk : ∀ j, k * (M (d j) + 1) ≤ ρ j) (x : Box (torusSide d M n))
    {B : Finset (Box (torusSide d M n))} {b₀ : Box (torusSide d M n)} (hb₀ : b₀ ∈ B)
    (hB : ∀ v ∈ B, ∃ j, ρ j < torusDist (v (d j)) (x (d j))) :
    plusMean (bsrc _) (bdst _) t' B x ≤ (1 / 2) ^ k := by
  have hsub : B ⊆ outside (torusSide d M n) x (fun i ↦ ρ (d.symm i)) := fun v hv ↦ by
    obtain ⟨j, hj⟩ := hB v hv
    refine mem_filter.2 ⟨mem_univ _, d j, ?_⟩
    change ρ (d.symm (d j)) < _
    rwa [d.symm_apply_apply]
  refine (plusMean_mono ht' (fun e ↦ (htt e).trans (ht1 _).le) hsub x).trans
    (plusMean_box_le ht1 ht' htt (fun i ↦ by unfold torusSide; omega) hS hx₀ h x _ (hsub hb₀) k x
      fun i ↦ ?_)
  obtain ⟨j, rfl⟩ := d.surjective i
  rw [torusDist_self, zero_add, d.symm_apply_apply]
  exact hk j

/-- The couplings of the bonds of the torus. -/
theorem extend_mem (d : Fin 3 ≃ ι) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {u : BoxPlaq n → ℝ}
    (hu : ∀ p, 0 ≤ u p) (hut : ∀ p, u p ≤ t (d p.val.2)) {L : ι → ℕ} [∀ i, NeZero (L i)]
    (hL : ∀ j, n j + 1 ≤ L (d j)) (e : Box L × ι) :
    0 ≤ Function.extend (torusBond d hL) u 0 e ∧
      Function.extend (torusBond d hL) u 0 e ≤ t e.2 := by
  by_cases he : ∃ p, torusBond d hL p = e
  · obtain ⟨p, rfl⟩ := he
    rw [(torusBond d hL).injective.extend_apply]
    exact ⟨hu p, hut p⟩
  · rw [Function.extend_apply' _ _ _ he]
    exact ⟨le_rfl, ht _⟩

/-- **The influence of the exterior of a sub-box on a cube.** -/
theorem mean_exterior_le (d : Fin 3 ≃ ι) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    {S : Finset (Box M)} (hS : Disjoint S (Ising.walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S)
    (h : exitWeight M t S x₀ ≤ 1 / 2) {u : BoxPlaq n → ℝ} (hu : ∀ p, 0 ≤ u p)
    (hut : ∀ p, u p ≤ t (d p.val.2)) {lo hi : Fin 3 → ℕ} {ρ : Fin 3 → ℕ} {k : ℕ}
    (hk : ∀ j, k * (M (d j) + 1) ≤ ρ j) (c : BoxCube n)
    (hn : ∀ j, hi j ≤ n j) (hc : ∀ j, lo j + ρ j ≤ c j ∧ (c j : ℕ) + ρ j < hi j) :
    mean (fun p ↦ collapse lo hi (plaqSrc p)) (fun p ↦ collapse lo hi (plaqDst p)) u
      (fun s ↦ spin {some c} s * spin {none} s) ≤ (1 / 2) ^ k := by
  have hL : ∀ j, n j + 1 ≤ torusSide d M n (d j) := fun j ↦ by rw [torusSide_apply]; omega
  set π : Box (torusSide d M n) → Option (BoxCube n) :=
    fun v ↦ collapse lo hi (torusCube d _ n v) with hπ
  set x : Box (torusSide d M n) := torusPoint d _ fun j ↦ (c j : ℕ) with hx
  have hcin : InBox lo hi c := fun j ↦ by have := hc j; omega
  have hπsome : ∀ v, π v ≠ none → ∃ q, torusCube d _ n v = some q ∧ InBox lo hi q ∧
      π v = some q := fun v hv ↦ by
    by_cases h1 : ∃ q, torusCube d _ n v = some q ∧ InBox lo hi q
    · obtain ⟨q, h2, h3⟩ := h1
      exact ⟨q, h2, h3, by rw [hπ]; dsimp only; rw [h2, collapse_some h3]⟩
    · exact (hv (collapse_none h1)).elim
  have hπx : π x = some c := by
    rw [hπ]
    dsimp only
    rw [(torusCube_eq_some d hL).2 hx, collapse_some hcin]
  have key := plusMean_eq_mean (o := none) (π := π) (j := torusBond d hL)
    (src := fun p ↦ collapse lo hi (plaqSrc p)) (dst := fun p ↦ collapse lo hi (plaqDst p))
    (srcX := bsrc _) (dstX := bdst _) (t' := Function.extend (torusBond d hL) u 0)
    (B := univ.filter fun v ↦ π v = none)
    (fun p ↦ congrArg (collapse lo hi) (torusCube_bsrc d hL p))
    (fun p ↦ congrArg (collapse lo hi) (torusCube_bdst d hL p))
    (fun v w hv hvw ↦ by
      obtain ⟨q, h2, -, h4⟩ := hπsome v hv
      obtain ⟨q', h2', -, h4'⟩ := hπsome w (hvw ▸ hv)
      have h5 : q = q' := Option.some.inj (h4.symm.trans (hvw.trans h4'))
      rw [(torusCube_eq_some d hL).1 h2, (torusCube_eq_some d hL).1 h2', h5])
    (fun e he ↦ Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ he p hp) (fun v ↦ by simp) x
  have hcomp : Function.extend (torusBond d hL) u 0 ∘ torusBond d hL = u :=
    funext fun p ↦ (torusBond d hL).injective.extend_apply _ _ p
  rw [hcomp, hπx] at key
  rw [← key]
  refine plusMean_torus_le d ht1 hS hx₀ h (fun e ↦ (extend_mem d ht hu hut hL e).1)
    (fun e ↦ (extend_mem d ht hu hut hL e).2) hk x (b₀ := torusPoint d _ n)
    (mem_filter.2 ⟨mem_univ _, ?_⟩) fun v hv ↦ ?_
  · rw [hπ]
    refine collapse_none ?_
    rintro ⟨q, h1, -⟩
    have h2 := cubeAt_eq_some.1 h1 0
    rw [val_torusPoint d hL le_rfl] at h2
    have := (q 0).isLt
    omega
  · -- a point outside of the sub-box is not near `x`
    by_contra h1
    push Not at h1
    have h2 : ∀ j, (c j : ℕ) ≤ (v (d j)).val + ρ j ∧ (v (d j)).val ≤ c j + ρ j := fun j ↦ by
      have h3 := h1 j
      rw [hx, torusPoint_apply, ← ZMod.natCast_zmod_val (v (d j))] at h3
      have h4 := hc j
      have h5 := (c j).isLt
      refine le_of_torusDist_le (ZMod.val_lt _) (by omega) ?_ h3
      rw [torusSide_apply]
      have h6 := hn j
      omega
    have h3 : ∀ j, lo j ≤ (v (d j)).val ∧ (v (d j)).val < hi j := fun j ↦ by
      have := h2 j
      have := hc j
      omega
    let q : BoxCube n := fun j ↦ ⟨(v (d j)).val, (h3 j).2.trans_le (hn j)⟩
    have h5 : torusCube d _ n v = some q := cubeAt_eq_some.2 fun j ↦ rfl
    have h6 := (mem_filter.1 hv).2
    rw [hπ] at h6
    dsimp only at h6
    rw [h5, collapse_some (c := q) h3] at h6
    exact absurd h6 (by simp)

/-- **The correlation of two cubes** without the bonds at the exterior. -/
theorem mean_cubes_le (d : Fin 3 ≃ ι) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    {S : Finset (Box M)} (hS : Disjoint S (Ising.walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S)
    (h : exitWeight M t S x₀ ≤ 1 / 2) {u : BoxPlaq n → ℝ} (hu : ∀ p, 0 ≤ u p)
    (hut : ∀ p, u p ≤ t (d p.val.2)) {lo hi : Fin 3 → ℕ}
    (hin : ∀ p, u p ≠ 0 → collapse lo hi (plaqSrc p) ≠ none ∧ collapse lo hi (plaqDst p) ≠ none)
    {ρ : Fin 3 → ℕ} {k : ℕ} (hk : ∀ j, k * (M (d j) + 1) ≤ ρ j) {c c' : BoxCube n}
    (hcc : ∃ j, ρ j < (((c' j : ℕ) : ℤ) - c j).natAbs) :
    mean (fun p ↦ collapse lo hi (plaqSrc p)) (fun p ↦ collapse lo hi (plaqDst p)) u
      (fun s ↦ spin {some c} s * spin {some c'} s) ≤ (1 / 2) ^ k := by
  have hL : ∀ j, n j + 1 ≤ torusSide d M n (d j) := fun j ↦ by rw [torusSide_apply]; omega
  -- the cubes and one more point in the torus
  let g : Option (BoxCube n) → Fin 3 → ℕ := fun q ↦ q.elim n fun q j ↦ (q j : ℕ)
  have hg : ∀ q j, g q j ≤ n j := fun q j ↦ by
    rcases q with - | q
    exacts [le_rfl, (q j).isLt.le]
  let ε : Option (BoxCube n) ↪ Box (torusSide d M n) := ⟨fun q ↦ torusPoint d _ (g q),
    fun q q' h1 ↦ by
      have h2 : ∀ j, g q j = g q' j := fun j ↦ by
        have h3 := congrArg ZMod.val (congrFun h1 (d j))
        rwa [val_torusPoint d hL (hg q j), val_torusPoint d hL (hg q' j)] at h3
      rcases q with - | q <;> rcases q' with - | q'
      · rfl
      · exact absurd (h2 0) (q' 0).isLt.ne'
      · exact absurd (h2 0) (q 0).isLt.ne
      · exact congrArg some (funext fun j ↦ Fin.ext (h2 j))⟩
  have hε : ∀ q v, torusCube d _ n v = some q → ε (some q) = v := fun q v hv ↦
    ((torusCube_eq_some d hL).1 hv).symm
  have hcol : ∀ q : Option (BoxCube n), collapse lo hi q ≠ none → collapse lo hi q = q ∧
      ∃ q', q = some q' := fun q hq ↦ by
    by_cases h1 : ∃ q', q = some q' ∧ InBox lo hi q'
    · obtain ⟨q', rfl, h2⟩ := h1
      exact ⟨collapse_some h2, q', rfl⟩
    · exact (hq (collapse_none h1)).elim
  -- the model on the torus
  set t' := Function.extend (torusBond d hL) u 0 with ht'
  have h1 : mean (fun p ↦ collapse lo hi (plaqSrc p)) (fun p ↦ collapse lo hi (plaqDst p)) u
      (fun s ↦ spin {some c} s * spin {some c'} s) =
        mean (bsrc _) (bdst _) t' fun s ↦ spin {ε (some c)} s * spin {ε (some c')} s := by
    rw [← mean_embedding ε (fun _ ↦ rfl) (fun _ ↦ rfl) u (some c) (some c')]
    have h2 := mean_congr_ends (t := u) (src := fun p ↦ ε (collapse lo hi (plaqSrc p)))
      (dst := fun p ↦ ε (collapse lo hi (plaqDst p))) (src' := bsrc _ ∘ torusBond d hL)
      (dst' := bdst _ ∘ torusBond d hL) (fun p hp ↦ by
        obtain ⟨h3, h4⟩ := hin p hp
        obtain ⟨h5, q, h6⟩ := hcol _ h3
        obtain ⟨h7, q', h8⟩ := hcol _ h4
        refine ⟨?_, ?_⟩
        · rw [h5, h6]
          exact hε _ _ ((torusCube_bsrc d hL p).trans h6)
        · rw [h7, h8]
          exact hε _ _ ((torusCube_bdst d hL p).trans h8))
      fun s ↦ spin {ε (some c)} s * spin {ε (some c')} s
    rw [h2]
    have hbox : IsBox (fun p ↦ {(bsrc _ ∘ torusBond d hL) p} ∆ {(bdst _ ∘ torusBond d hL) p})
        (fun e : Box (torusSide d M n) × ι ↦ {bsrc _ e} ∆ {bdst _ e}) (Function.Embedding.refl _)
          (torusBond d hL) := ⟨fun p ↦ by simp⟩
    have h3 := hbox.coupledMean_free (t := t') (fun e he ↦ Function.extend_apply' _ _ _
      fun ⟨p, hp⟩ ↦ he p hp) ({ε (some c)} ∆ {ε (some c')})
    rw [Finset.map_refl, show t' ∘ torusBond d hL = u from
      funext fun p ↦ (torusBond d hL).injective.extend_apply _ _ p] at h3
    have h4 : ∀ s : Box (torusSide d M n) → ℤˣ, spin ({ε (some c)} ∆ {ε (some c')}) s =
      spin {ε (some c)} s * spin {ε (some c')} s := fun s ↦ (spin_mul_spin _ _ s).symm
    simp only [funext h4] at h3
    exact h3.symm
  rw [h1, mean_pair_eq_plusMean]
  refine plusMean_torus_le d ht1 hS hx₀ h (fun e ↦ (extend_mem d ht hu hut hL e).1)
    (fun e ↦ (extend_mem d ht hu hut hL e).2) hk _ (mem_singleton_self _) fun v hv ↦ ?_
  obtain ⟨j, hj⟩ := hcc
  refine ⟨j, ?_⟩
  rw [mem_singleton.1 hv]
  change ρ j < torusDist (torusPoint d (torusSide d M n) (fun j ↦ (c' j : ℕ)) (d j))
    (torusPoint d (torusSide d M n) (fun j ↦ (c j : ℕ)) (d j))
  rw [torusPoint_apply, torusPoint_apply, torusDist_natCast]
  · exact hj
  · have h2 := (c j).isLt
    have h3 := (c' j).isLt
    rw [torusSide_apply]
    omega

end LGT.CubicCells

end
