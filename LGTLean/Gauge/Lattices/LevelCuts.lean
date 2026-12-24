/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CutPotential
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.RectangularTorus
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Int.Interval

/-!
# The cuts between the cubes around a vertex

For the maximum distance `r(v) = max_i |v_i - x_i|` from a vertex `x` of a hypercubic lattice in `d`
dimensions, open or periodic, at most `2 d (2k + 1)^{d-1}` links join the levels `k` and `k + 1`
(`LGT.card_levelCut_hypercubicOpen_le`, `LGT.card_levelCut_hypercubicTorus_le`). On the `M × N`
torus at most `2 N` links join the levels of the distance along the first direction
(`LGT.card_levelCut_rectangularTorus_le`). The bounds do not depend on the side of the lattice.

## Main definitions

* `LGT.maxLevel` — the maximum over the directions of a function of the coordinates.
* `LGT.torusDist` — the distance of two points on the cycle `ℤ_L`.
-/

namespace LGT

/-! ### Products of finite sets of coordinates -/

section Max

variable {d : ℕ} {A E : Type*}

/-- The maximum over the directions of the functions `ρ i` of the coordinates. -/
def maxLevel (ρ : Fin d → A → ℕ) (v : Fin d → A) : ℕ :=
  Finset.univ.sup fun i ↦ ρ i (v i)

variable {ρ : Fin d → A → ℕ}

theorem le_maxLevel (v : Fin d → A) (i : Fin d) : ρ i (v i) ≤ maxLevel ρ v :=
  Finset.le_sup (f := fun i ↦ ρ i (v i)) (Finset.mem_univ i)

theorem maxLevel_le {v : Fin d → A} {k : ℕ} (h : ∀ i, ρ i (v i) ≤ k) : maxLevel ρ v ≤ k :=
  Finset.sup_le fun i _ ↦ h i

/-- The maximum changes by at most one if one coordinate changes and its function changes by at
most one. -/
theorem maxLevel_le_add_one {v w : Fin d → A} {i : Fin d} (hne : ∀ j ≠ i, w j = v j)
    (h : ρ i (w i) ≤ ρ i (v i) + 1) : maxLevel ρ w ≤ maxLevel ρ v + 1 := by
  refine maxLevel_le fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · exact h.trans (Nat.add_le_add_right (le_maxLevel v j) 1)
  · rw [hne j hj]
    exact (le_maxLevel v j).trans (Nat.le_succ _)

variable [Fintype A] [Fintype E] {Λ : Lattice (Fin d → A) E}

/-- **The number of links between two levels of the maximum**, for a lattice whose links are
determined by the initial vertex and the direction. -/
theorem card_levelCut_maxLevel_le {dir : E → Fin d}
    (hinj : Function.Injective fun e ↦ (Λ.src e, dir e))
    (hne : ∀ e, ∀ j ≠ dir e, Λ.dst e j = Λ.src e j)
    (hρ : ∀ e, ρ (dir e) (Λ.src e (dir e)) ≤ ρ (dir e) (Λ.dst e (dir e)) + 1 ∧
      ρ (dir e) (Λ.dst e (dir e)) ≤ ρ (dir e) (Λ.src e (dir e)) + 1) {k : ℕ}
    (hball : ∀ i, (Finset.univ.filter fun z ↦ ρ i z ≤ k).card ≤ 2 * k + 1)
    {S : Fin d → Finset A} (hS : ∀ i, (S i).card ≤ 2)
    (hmem : ∀ e, (ρ (dir e) (Λ.src e (dir e)) = k ∧ ρ (dir e) (Λ.dst e (dir e)) = k + 1) ∨
      (ρ (dir e) (Λ.dst e (dir e)) = k ∧ ρ (dir e) (Λ.src e (dir e)) = k + 1) →
        Λ.src e (dir e) ∈ S (dir e)) :
    (Λ.levelCut (maxLevel ρ) k).card ≤ 2 * d * (2 * k + 1) ^ (d - 1) := by
  classical
  let B : Fin d → Finset (Fin d → A) := fun i ↦ Fintype.piFinset fun j ↦
    if j = i then S i else Finset.univ.filter fun z ↦ ρ j z ≤ k
  have hB : ∀ i, (B i).card ≤ 2 * (2 * k + 1) ^ (d - 1) := fun i ↦ by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine Nat.mul_le_mul (by simpa using hS i) ?_
    calc _ ≤ ∏ _j ∈ Finset.univ.erase i, (2 * k + 1) := Finset.prod_le_prod fun j hj ↦ by
            rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
            exact hball j
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
  have hsub : (Λ.levelCut (maxLevel ρ) k).image (fun e ↦ (Λ.src e, dir e)) ⊆
      Finset.univ.biUnion fun i ↦ (B i).image fun v ↦ (v, i) := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
    simp only [Lattice.levelCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine Finset.mem_biUnion.2 ⟨dir e, Finset.mem_univ _, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
    -- the coordinates in the other directions are at most `k`
    have hj : ∀ j ≠ dir e, ρ j (Λ.src e j) ≤ k := fun j hj ↦ by
      rw [← he.1]
      refine le_min (le_maxLevel _ j) ?_
      rw [← hne e j hj]
      exact le_maxLevel _ j
    have hsup : ∀ v : Fin d → A, (∀ j ≠ dir e, ρ j (v j) ≤ k) → maxLevel ρ v = k + 1 →
        ρ (dir e) (v (dir e)) = k + 1 := fun v hv h ↦ by
      refine le_antisymm (h ▸ le_maxLevel v _) (not_lt.1 fun h' ↦ ?_)
      have := maxLevel_le (ρ := ρ) (v := v) (k := k) fun j ↦ by
        rcases eq_or_ne j (dir e) with rfl | hj
        · exact Nat.lt_succ_iff.1 h'
        · exact hv j hj
      omega
    have hj' : ∀ j ≠ dir e, ρ j (Λ.dst e j) ≤ k := fun j h ↦ (hne e j h).symm ▸ hj j h
    refine Fintype.mem_piFinset.2 fun j ↦ ?_
    split_ifs with h
    · subst h
      refine hmem e ?_
      have h1 := hρ e
      have h2 := le_maxLevel (ρ := ρ) (Λ.src e) (dir e)
      have h3 := le_maxLevel (ρ := ρ) (Λ.dst e) (dir e)
      rcases le_total (maxLevel ρ (Λ.src e)) (maxLevel ρ (Λ.dst e)) with h | h
      · rw [min_eq_left h, max_eq_right h] at he
        have h4 := hsup _ hj' he.2
        exact Or.inl ⟨by omega, h4⟩
      · rw [min_eq_right h, max_eq_left h] at he
        have h4 := hsup _ hj he.2
        exact Or.inr ⟨by omega, h4⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj j h⟩
  calc _ = ((Λ.levelCut (maxLevel ρ) k).image (fun e ↦ (Λ.src e, dir e))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ∑ i : Fin d, ((B i).image fun v ↦ (v, i)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 * (2 * k + 1) ^ (d - 1) :=
        Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans (hB i)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end Max

/-! ### The open lattice -/

section Open

variable {L d : ℕ}

/-- The distance `|z - x|` on the segment `{0, …, L - 1}`. -/
def segmentDist (x z : Fin L) : ℕ :=
  ((z : ℤ) - x).natAbs

theorem hypercubicOpen_level (x : Fin d → Fin L) (e : HypercubicOpenLink L d) :
    maxLevel (fun i ↦ segmentDist (x i)) ((hypercubicOpen L d).src e) ≤
        maxLevel (fun i ↦ segmentDist (x i)) ((hypercubicOpen L d).dst e) + 1 ∧
      maxLevel (fun i ↦ segmentDist (x i)) ((hypercubicOpen L d).dst e) ≤
        maxLevel (fun i ↦ segmentDist (x i)) ((hypercubicOpen L d).src e) + 1 := by
  constructor <;> refine maxLevel_le_add_one (i := e.val.2) (fun j hj ↦ ?_) ?_
  · exact (hypercubicOpenStep_of_ne _ _ hj).symm
  · simp only [segmentDist, hypercubicOpenStep_self]
    push_cast
    omega
  · exact hypercubicOpenStep_of_ne _ _ hj
  · simp only [segmentDist, hypercubicOpenStep_self]
    push_cast
    omega

/-- **The cuts between the cubes around a vertex of the open lattice** have at most
`2 d (2k + 1)^{d-1}` links. -/
theorem card_levelCut_hypercubicOpen_le (x : Fin d → Fin L) (k : ℕ) :
    ((hypercubicOpen L d).levelCut (maxLevel fun i ↦ segmentDist (x i)) k).card ≤
      2 * d * (2 * k + 1) ^ (d - 1) := by
  refine card_levelCut_maxLevel_le (dir := fun e ↦ e.val.2) (S := fun i ↦ Finset.univ.filter
    fun z ↦ (z : ℤ) = x i + k ∨ (z : ℤ) = x i - k - 1) (fun e e' h ↦ Subtype.ext h)
    (fun e j hj ↦ hypercubicOpenStep_of_ne _ _ hj) (fun e ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    fun e he ↦ ?_
  · simp only [segmentDist, hypercubicOpenStep_self]
    push_cast
    omega
  · calc _ ≤ (Finset.Icc ((x i : ℤ) - k) (x i + k)).card :=
          Finset.card_le_card_of_injOn (fun z : Fin L ↦ (z : ℤ)) (fun z hz ↦ by
            have hz : ((z : ℤ) - x i).natAbs ≤ k := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
            refine Finset.mem_coe.2 (Finset.mem_Icc.2 ?_)
            beta_reduce
            omega) fun z _ z' _ h ↦ Fin.ext (Int.ofNat_inj.1 h)
      _ ≤ _ := by
        rw [Int.card_Icc]
        omega
  · calc _ ≤ ({(x i : ℤ) + k, (x i : ℤ) - k - 1} : Finset ℤ).card :=
          Finset.card_le_card_of_injOn (fun z : Fin L ↦ (z : ℤ)) (fun z hz ↦ by simpa using hz)
            fun z _ z' _ h ↦ Fin.ext (Int.ofNat_inj.1 h)
      _ ≤ 2 := Finset.card_le_two
  · simp only [segmentDist, hypercubicOpenStep_self] at he
    push_cast at he
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    change ((e.val.1 e.val.2 : Fin L) : ℤ) = _ ∨ ((e.val.1 e.val.2 : Fin L) : ℤ) = _
    omega

end Open

/-! ### The torus -/

section Torus

variable {L d : ℕ} [NeZero L]

/-- The residue of least absolute value is at most as large as every other representative. -/
theorem natAbs_valMinAbs_intCast_le (m : ℤ) : ((m : ZMod L).valMinAbs).natAbs ≤ m.natAbs := by
  by_contra h
  rw [not_le] at h
  have h1 := (m : ZMod L).valMinAbs_mem_Ioc
  have h2 : (L : ℤ) ∣ (m : ZMod L).valMinAbs - m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  have h3 : (m : ZMod L).valMinAbs - m = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
    rw [abs_lt]
    obtain ⟨h4, h5⟩ := h1
    omega)
  omega

/-- The distance of `x` and `z` on the cycle `ℤ_L`. -/
def torusDist (x z : ZMod L) : ℕ :=
  (z - x).valMinAbs.natAbs

omit [NeZero L] in
theorem torusDist_self (x : ZMod L) : torusDist x x = 0 := by
  simp [torusDist]

theorem torusDist_add_one_le (x z : ZMod L) : torusDist x (z + 1) ≤ torusDist x z + 1 := by
  have h := natAbs_valMinAbs_intCast_le (L := L) ((z - x).valMinAbs + 1)
  rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one, sub_add_eq_add_sub] at h
  exact h.trans (Int.natAbs_add_le _ _)

theorem torusDist_le_add_one (x z : ZMod L) : torusDist x z ≤ torusDist x (z + 1) + 1 := by
  have h := natAbs_valMinAbs_intCast_le (L := L) ((z + 1 - x).valMinAbs - 1)
  rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_one, sub_right_comm, add_sub_cancel_right] at h
  exact h.trans (Int.natAbs_sub_le _ _)

theorem card_filter_torusDist_le (x : ZMod L) (k : ℕ) :
    (Finset.univ.filter fun z ↦ torusDist x z ≤ k).card ≤ 2 * k + 1 := by
  calc _ ≤ (Finset.Icc (-(k : ℤ)) k).card :=
        Finset.card_le_card_of_injOn (fun z : ZMod L ↦ (z - x).valMinAbs) (fun z hz ↦ by
          have hz : (z - x).valMinAbs.natAbs ≤ k := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
          refine Finset.mem_coe.2 (Finset.mem_Icc.2 ?_)
          beta_reduce
          omega) fun z _ z' _ h ↦ sub_left_injective (ZMod.valMinAbs_inj.1 h)
    _ ≤ _ := by
      rw [Int.card_Icc]
      omega

/-- The links of the cycle between the distances `k` and `k + 1` start at `x + k` or at
`x - k - 1`. -/
theorem eq_or_eq_of_torusDist (x z : ZMod L) (k : ℕ)
    (h : (torusDist x z = k ∧ torusDist x (z + 1) = k + 1) ∨
      (torusDist x (z + 1) = k ∧ torusDist x z = k + 1)) : z = x + k ∨ z = x - k - 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := natAbs_valMinAbs_intCast_le (L := L) ((z - x).valMinAbs + 1)
    rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one, sub_add_eq_add_sub] at h3
    unfold torusDist at h1 h2
    have h4 : (z - x).valMinAbs = k := by omega
    have h5 := ZMod.coe_valMinAbs (z - x)
    rw [h4, Int.cast_natCast] at h5
    exact Or.inl (by rw [h5]; ring)
  · have h3 := natAbs_valMinAbs_intCast_le (L := L) ((z + 1 - x).valMinAbs - 1)
    rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_one, sub_right_comm, add_sub_cancel_right] at h3
    unfold torusDist at h1 h2
    have h4 : (z + 1 - x).valMinAbs = -k := by omega
    have h5 := ZMod.coe_valMinAbs (z + 1 - x)
    rw [h4, Int.cast_neg, Int.cast_natCast] at h5
    exact Or.inr (by rw [sub_eq_add_neg x, h5]; ring)

theorem hypercubicTorus_level (x : Fin d → ZMod L) (e : (Fin d → ZMod L) × Fin d) :
    maxLevel (fun i ↦ torusDist (x i)) ((hypercubicTorus L d).src e) ≤
        maxLevel (fun i ↦ torusDist (x i)) ((hypercubicTorus L d).dst e) + 1 ∧
      maxLevel (fun i ↦ torusDist (x i)) ((hypercubicTorus L d).dst e) ≤
        maxLevel (fun i ↦ torusDist (x i)) ((hypercubicTorus L d).src e) + 1 := by
  constructor <;> refine maxLevel_le_add_one (i := e.2) (fun j hj ↦ by simp [hj]) ?_
  · simpa using torusDist_le_add_one _ _
  · simpa using torusDist_add_one_le _ _

/-- **The cuts between the cubes around a vertex of the torus** have at most `2 d (2k + 1)^{d-1}`
links. -/
theorem card_levelCut_hypercubicTorus_le (x : Fin d → ZMod L) (k : ℕ) :
    ((hypercubicTorus L d).levelCut (maxLevel fun i ↦ torusDist (x i)) k).card ≤
      2 * d * (2 * k + 1) ^ (d - 1) := by
  refine card_levelCut_maxLevel_le (dir := Prod.snd) (S := fun i ↦ {x i + k, x i - k - 1})
    (fun e e' h ↦ h) (fun e j hj ↦ by simp [hj]) (fun e ↦ ?_)
    (fun i ↦ card_filter_torusDist_le _ k) (fun i ↦ Finset.card_le_two) fun e he ↦ ?_
  · simpa using ⟨torusDist_le_add_one _ _, torusDist_add_one_le _ _⟩
  · simpa using eq_or_eq_of_torusDist (x e.2) (e.1 e.2) k (by simpa using he)

variable {M N : ℕ} [NeZero M] [NeZero N]

omit [NeZero N] in
theorem rectangularTorus_level (x : ZMod M × ZMod N) (e : (ZMod M × ZMod N) × Bool) :
    torusDist x.1 ((rectangularTorus M N).src e).1 ≤
        torusDist x.1 ((rectangularTorus M N).dst e).1 + 1 ∧
      torusDist x.1 ((rectangularTorus M N).dst e).1 ≤
        torusDist x.1 ((rectangularTorus M N).src e).1 + 1 := by
  obtain ⟨v, _ | _⟩ := e
  · exact ⟨torusDist_le_add_one _ _, torusDist_add_one_le _ _⟩
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- **The cuts across the first direction of the `M × N` torus** have at most `2 N` links. -/
theorem card_levelCut_rectangularTorus_le (x : ZMod M × ZMod N) (k : ℕ) :
    ((rectangularTorus M N).levelCut (fun v ↦ torusDist x.1 v.1) k).card ≤ 2 * N := by
  calc _ ≤ ((({x.1 + k, x.1 - k - 1} : Finset (ZMod M)) ×ˢ (Finset.univ : Finset (ZMod N))) ×ˢ
        ({false} : Finset Bool)).card := Finset.card_le_card fun e he ↦ ?_
    _ ≤ _ := ?_
  · simp only [Lattice.levelCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨a, b⟩, _ | _⟩ := e
    · have h1 := eq_or_eq_of_torusDist x.1 a k (by
        rcases le_total (torusDist x.1 a) (torusDist x.1 (a + 1)) with h | h
        · exact Or.inl ⟨by simpa [h] using he.1, by simpa [h] using he.2⟩
        · exact Or.inr ⟨by simpa [h] using he.1, by simpa [h] using he.2⟩)
      simpa using h1
    · exact absurd (he.1.symm.trans (by simpa using he.2)) (by simp)
  · rw [Finset.card_product, Finset.card_product, Finset.card_singleton, mul_one,
      Finset.card_univ, ZMod.card]
    exact Nat.mul_le_mul_right _ Finset.card_le_two

end Torus

end LGT
