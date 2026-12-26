/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoxDecay
import LGTLean.Examples.SeamBox
import LGTLean.Net.BoxCells
import LGTLean.Net.CollapsedGraph

/-!
# The dual Ising model of a box

The dual graph of the box of `LGTLean/Net/CubicCells.lean` with the sides `2 ρ_j + 1` has the cubes
as vertices and one more vertex, the exterior. The Ising model on it is the one on a torus with the
spins `+1` outside of a box. So for couplings that are at most those of a model with the finite
criterion the correlation of a cube with the exterior is at most `2^{-k}`, if the distance of the
cube to the boundary is at least `k (M_i + 1)` in every direction
(`LGT.CubicCells.mean_exterior_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

theorem torusDist_natCast_le {L : ℕ} [NeZero L] {a b : ℕ} (h : 2 * ((a : ℤ) - b).natAbs ≤ L) :
    torusDist (a : ZMod L) (b : ZMod L) ≤ ((a : ℤ) - b).natAbs := by
  rcases le_total a b with h1 | h1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 : ((a : ℤ) - (a + n : ℕ)).natAbs = n := by omega
    rw [h2] at h ⊢
    push_cast
    exact (torusDist_add_natCast _ h).le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 : (((b + n : ℕ) : ℤ) - b).natAbs = n := by omega
    rw [h2] at h ⊢
    rw [torusDist_comm]
    push_cast
    exact (torusDist_add_natCast _ h).le

/-- The points at a distance of at most `ρ` from `ρ` are `0, …, 2 ρ`. -/
theorem torusDist_le_iff {L ρ : ℕ} [NeZero L] (hL : 2 * ρ + 1 ≤ L) (v : ZMod L) :
    torusDist v (ρ : ZMod L) ≤ ρ ↔ v.val < 2 * ρ + 1 := by
  constructor
  · intro h
    have h0 := ZMod.val_lt v
    set m := ((ρ : ZMod L) - v).valMinAbs with hm
    have h1 : m.natAbs ≤ ρ := h
    have h2 : ((m : ℤ) : ZMod L) = ρ - v := ZMod.coe_valMinAbs _
    have h3 : (((v.val : ℤ) - ρ + m : ℤ) : ZMod L) = 0 := by
      push_cast
      rw [h2, ZMod.natCast_zmod_val]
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
  · intro h
    have h1 := torusDist_natCast_le (L := L) (a := v.val) (b := ρ) (by omega)
    rw [ZMod.natCast_zmod_val] at h1
    omega

variable {n : Fin 3 → ℕ}

theorem cubeAt_eq_none {x : Fin 3 → ℤ} (h : ∃ j, ¬(0 ≤ x j ∧ x j < n j)) : cubeAt n x = none := by
  unfold cubeAt
  exact dite_eq_right fun h1 ↦ h.elim fun j hj ↦ hj (h1 j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]

/-- **The influence of the exterior on a cube.** -/
theorem mean_exterior_le (d : Fin 3 ≃ ι) {t : ι → ℝ} (ht1 : ∀ i, t i < 1) {S : Finset (Box M)}
    (hS : Disjoint S (Ising.walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S) (h : exitWeight M t S x₀ ≤ 1 / 2)
    {ρ : Fin 3 → ℕ} (hn : ∀ j, n j = 2 * ρ j + 1) {u : BoxPlaq n → ℝ} (hu : ∀ p, 0 ≤ u p)
    (hut : ∀ p, u p ≤ t (d p.val.2)) (k : ℕ) (y : BoxCube n)
    (hy : ∀ j, (((y j : ℕ) : ℤ) - ρ j).natAbs + k * (M (d j) + 1) ≤ ρ j) :
    mean plaqSrc plaqDst u (fun s ↦ spin {some y} s * spin {none} s) ≤ (1 / 2) ^ k := by
  let L : ι → ℕ := fun i ↦ M i + 2 * ρ (d.symm i) + 2
  have : ∀ i, NeZero (L i) := fun i ↦ ⟨by change M i + 2 * ρ (d.symm i) + 2 ≠ 0; omega⟩
  have hLn : ∀ j, n j + 1 ≤ L (d j) := fun j ↦ by
    change n j + 1 ≤ M (d j) + 2 * ρ (d.symm (d j)) + 2
    rw [d.symm_apply_apply, hn]
    omega
  -- the points of the torus with given coordinates
  let pt : (Fin 3 → ℕ) → Box L := fun x i ↦ ((x (d.symm i) : ℕ) : ZMod (L i))
  have hpt : ∀ (x : Fin 3 → ℕ) (j : Fin 3), pt x (d j) = ((x j : ℕ) : ZMod (L (d j))) :=
    fun x j ↦ by
      change ((x (d.symm (d j)) : ℕ) : ZMod (L (d j))) = _
      rw [d.symm_apply_apply]
  have hval : ∀ (x : Fin 3 → ℕ) (j : Fin 3), x j ≤ n j → (pt x (d j)).val = x j := fun x j hx ↦ by
    rw [hpt, ZMod.val_natCast_of_lt (by have := hLn j; omega)]
  let π : Box L → Option (BoxCube n) := fun v ↦ cubeAt n fun j ↦ ((v (d j)).val : ℤ)
  have hπi : ∀ v, π v = none ↔ ∃ j, ¬(v (d j)).val < n j := fun v ↦ by
    constructor
    · intro h1
      by_contra h2
      push Not at h2
      have h3 : cubeAt n (fun j ↦ ((v (d j)).val : ℤ)) = some fun j ↦ ⟨(v (d j)).val, h2 j⟩ :=
        cubeAt_eq_some.2 fun j ↦ rfl
      rw [show cubeAt n (fun j ↦ ((v (d j)).val : ℤ)) = none from h1] at h3
      exact absurd h3 (by simp)
    · rintro ⟨j, hj⟩
      exact cubeAt_eq_none ⟨j, fun h2 ↦ hj (by omega)⟩
  -- the bonds
  let jf : BoxPlaq n → Box L × ι := fun p ↦
    (pt (fun j ↦ (p.val.1 j : ℕ)) - Pi.single (d p.val.2) 1, d p.val.2)
  have hlt : ∀ (p : BoxPlaq n) j, (p.val.1 j : ℕ) ≤ n j := fun p j ↦ by
    have := (p.val.1 j).isLt
    omega
  have hjf : Function.Injective jf := fun p p' h1 ↦ by
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 : p.val.2 = p'.val.2 := d.injective h3
    rw [h4] at h2
    have h5 := sub_left_injective h2
    refine Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext ?_) h4)
    have h6 := congrArg ZMod.val (congrFun h5 (d j))
    rwa [hval (fun j ↦ (p.val.1 j : ℕ)) j (hlt p j),
      hval (fun j ↦ (p'.val.1 j : ℕ)) j (hlt p' j)] at h6
  let j : BoxPlaq n ↪ Box L × ι := ⟨jf, hjf⟩
  have hdst : ∀ p, π (bdst L (j p)) = plaqDst p := fun p ↦ by
    have h1 : bdst L (j p) = pt fun j ↦ (p.val.1 j : ℕ) := sub_add_cancel _ _
    rw [h1]
    refine congrArg (cubeAt n) (funext fun j ↦ ?_)
    rw [hval (fun j ↦ (p.val.1 j : ℕ)) j (hlt p j)]
    rfl
  have hsrc : ∀ p, π (bsrc L (j p)) = plaqSrc p := fun p ↦ by
    set k := p.val.2 with hk
    have h1 : ∀ j ≠ k, ((jf p).1 (d j)).val = (p.val.1 j : ℕ) := fun j hj ↦ by
      change ((pt (fun j ↦ (p.val.1 j : ℕ)) - Pi.single (d p.val.2) 1 : Box L) (d j)).val = _
      rw [Pi.sub_apply, Pi.single_eq_of_ne (fun h2 ↦ hj (d.injective h2)), sub_zero,
        hval (fun j ↦ (p.val.1 j : ℕ)) j (hlt p j)]
    have h2 : (jf p).1 (d k) = ((p.val.1 k : ℕ) : ZMod (L (d k))) - 1 := by
      change (pt (fun j ↦ (p.val.1 j : ℕ)) - Pi.single (d p.val.2) 1 : Box L) (d k) = _
      rw [Pi.sub_apply, Pi.single_eq_same, hpt (fun j ↦ (p.val.1 j : ℕ)) k]
    have hLk := hLn k
    rcases Nat.eq_zero_or_pos (p.val.1 k : ℕ) with h3 | h3
    · -- the plaquette is in the lower face
      rw [show plaqSrc p = none from cubeAt_eq_none ⟨k, fun h4 ↦ by
        have h5 := h4.1
        change (0 : ℤ) ≤ ((p.val.1 k : ℕ) : ℤ) - unit k k at h5
        rw [h3, unit, Pi.single_eq_same] at h5
        omega⟩]
      refine (hπi _).2 ⟨k, ?_⟩
      change ¬((jf p).1 (d k)).val < n k
      have h4 : (jf p).1 (d k) = ((L (d k) - 1 : ℕ) : ZMod (L (d k))) := by
        rw [h2, h3, Nat.cast_sub (by omega), ZMod.natCast_self]
        simp
      rw [h4, ZMod.val_natCast_of_lt (by omega)]
      omega
    · refine congrArg (cubeAt n) (funext fun j ↦ ?_)
      change (((jf p).1 (d j)).val : ℤ) = ((p.val.1 j : ℕ) : ℤ) - unit k j
      by_cases hj : j = k
      · rw [hj]
        have h4 : (jf p).1 (d k) = (((p.val.1 k : ℕ) - 1 : ℕ) : ZMod (L (d k))) := by
          rw [h2, Nat.cast_sub h3, Nat.cast_one]
        have h5 := hlt p k
        rw [h4, ZMod.val_natCast_of_lt (by omega), unit, Pi.single_eq_same]
        omega
      · rw [h1 j hj, unit, Pi.single_eq_of_ne hj, sub_zero]
  have hπ : ∀ x y, π x ≠ none → π x = π y → x = y := fun x y hx hxy ↦ by
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hx
    have h1 := cubeAt_eq_some.1 hq
    have h2 := cubeAt_eq_some.1 (hxy.symm.trans hq)
    refine funext fun i ↦ ?_
    obtain ⟨j, rfl⟩ := d.surjective i
    exact ZMod.val_injective _ (by have := h1 j; have := h2 j; omega)
  have hπpt : ∀ q : BoxCube n, π (pt fun j ↦ (q j : ℕ)) = some q := fun q ↦
    cubeAt_eq_some.2 fun j ↦ by rw [hval (fun j ↦ (q j : ℕ)) j (q j).isLt.le]
  have hπs : ∀ w ≠ none, ∃ x, π x = w := fun w hw ↦ by
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hw
    exact ⟨_, hπpt q⟩
  -- the outside
  let c : Box L := pt ρ
  let ρ' : ι → ℕ := fun i ↦ ρ (d.symm i)
  have hρ' : ∀ j, ρ' (d j) = ρ j := fun j ↦ congrArg ρ (d.symm_apply_apply j)
  have hB : ∀ v, v ∈ outside L c ρ' ↔ π v = none := fun v ↦ by
    rw [hπi, outside, mem_filter]
    simp only [mem_univ, true_and]
    have h1 : ∀ j, ρ' (d j) < torusDist (v (d j)) (c (d j)) ↔ ¬(v (d j)).val < n j := fun j ↦ by
      rw [hρ', show c (d j) = ((ρ j : ℕ) : ZMod (L (d j))) from hpt ρ j, ← not_le,
        torusDist_le_iff (by have := hLn j; have := hn j; omega), ← hn]
    exact ⟨fun ⟨i, hi⟩ ↦ by
      obtain ⟨j, rfl⟩ := d.surjective i
      exact ⟨j, (h1 j).1 hi⟩, fun ⟨j, hj⟩ ↦ ⟨d j, (h1 j).2 hj⟩⟩
  -- the couplings
  let t' : Box L × ι → ℝ := Function.extend j u 0
  have ht'j : ∀ p, t' (j p) = u p := fun p ↦ j.injective.extend_apply _ _ p
  have ht'0 : ∀ e, (∀ p, j p ≠ e) → t' e = 0 := fun e he ↦
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ he p hp
  have hexp : exitWeight M t S x₀ ≤ 1 / 2 := h
  by_cases ht : ∀ i, 0 ≤ t i
  swap
  · -- no coupling is negative
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    obtain ⟨k', rfl⟩ := d.surjective i
    have h1 := hut ⟨(fun _ ↦ 0, k'), ⟨by simp [hn], by simp [hn]⟩⟩
    exact absurd ((hu _).trans h1) (not_le.2 hi)
  have ht'cases : ∀ e, 0 ≤ t' e ∧ t' e ≤ t e.2 := fun e ↦ by
    by_cases he : ∃ p, j p = e
    · obtain ⟨p, rfl⟩ := he
      rw [ht'j]
      exact ⟨hu p, hut p⟩
    · push Not at he
      rw [ht'0 e he]
      exact ⟨le_rfl, ht _⟩
  have hb₀ : pt n ∈ outside L c ρ' := (hB _).2 ((hπi _).2 ⟨0, by
    rw [hval n 0 le_rfl]
    exact lt_irrefl _⟩)
  have h1 := plusMean_box_le ht1 (fun e ↦ (ht'cases e).1) (fun e ↦ (ht'cases e).2)
    (fun i ↦ (by change M i ≤ M i + 2 * ρ (d.symm i) + 2; omega)) hS hx₀ hexp c ρ' hb₀ k
      (pt fun j ↦ (y j : ℕ)) fun i ↦ by
        obtain ⟨j, rfl⟩ := d.surjective i
        have h2 := hy j
        have h3 := hLn j
        have h4 := (y j).isLt
        have h5 := hn j
        rw [hρ', hpt (fun j ↦ (y j : ℕ)) j,
          show c (d j) = ((ρ j : ℕ) : ZMod (L (d j))) from hpt ρ j]
        refine (Nat.add_le_add_right (torusDist_natCast_le (by omega)) _).trans h2
  rw [plusMean_eq_mean (o := none) hsrc hdst hπ hπs ht'0 hB, hπpt,
    show t' ∘ j = u from funext ht'j] at h1
  exact h1

end LGT.CubicCells

end
