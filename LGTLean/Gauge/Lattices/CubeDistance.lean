/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.CentredCube
import LGTLean.Gauge.Lattices.HypercubicDistanceSum
import LGTLean.Net.ConnectedColouring
import LGTLean.Net.Elementary

/-!
# Cubes and the distance on the torus

The distance in the graph of neighbours on the torus (`LGT.hypercubicNeighbours`) against the norm
`LGT.cubeNorm` of the centred coordinates.

* `LGT.cubeNorm_le_add_dist`: the norm changes by at most the distance.
* `LGT.isConnectedIn_of_cubeNorm_le`: the cubes around the origin are connected.
* `LGT.min_le_dist_of_cubeNorm_le`: two vertices close to the origin have on a large torus at least
  the distance that they have in `ℤ^d`.
-/

open Finset

namespace LGT

variable {d L : ℕ} [NeZero L]

omit [NeZero L] in
/-- A shortest walk changes the coordinates by at most the distance. -/
theorem exists_int_of_dist {x y : Fin d → ZMod L} (h : (hypercubicNeighbours L d).Reachable x y)
    (i : Fin d) : ∃ k : ℤ, k.natAbs ≤ (hypercubicNeighbours L d).dist x y ∧ y i = x i + k := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  obtain ⟨k, hk, h1⟩ := exists_int_of_walk p i
  exact ⟨k, by rw [hp, Int.abs_eq_natAbs] at hk; exact_mod_cast hk, h1⟩

omit [NeZero L] in
theorem cubeNorm_neg (x : Fin d → ZMod L) : cubeNorm (-x) = cubeNorm x :=
  Finset.sup_congr rfl fun i _ ↦ ZMod.natAbs_valMinAbs_neg (x i)

/-- **The norm changes by at most the distance.** -/
theorem cubeNorm_le_add_dist {x y : Fin d → ZMod L}
    (h : (hypercubicNeighbours L d).Reachable x y) :
    cubeNorm y ≤ cubeNorm x + (hypercubicNeighbours L d).dist x y := cubeNorm_le_iff.2 fun i ↦ by
  obtain ⟨k, hk, h1⟩ := exists_int_of_dist h i
  rw [h1]
  have h2 := ZMod.natAbs_valMinAbs_add_le (x i) (k : ZMod L)
  have h3 := Int.natAbs_add_le (x i).valMinAbs (k : ZMod L).valMinAbs
  have h4 := natAbs_valMinAbs_intCast_le (L := L) k
  have h5 := natAbs_le_cubeNorm x i
  omega

/-- **The cubes around the origin are connected.** -/
theorem isConnectedIn_of_cubeNorm_le {Z : Finset (Fin d → ZMod L)} {q : ℕ}
    (hZ : ∀ v, v ∈ Z ↔ cubeNorm v ≤ q) :
    ManyBody.IsConnectedIn (hypercubicNeighbours L d) Z := by
  have h0 : (0 : Fin d → ZMod L) ∈ Z := (hZ 0).2 (by simp [cubeNorm])
  have key : ∀ (m : ℕ) (v : Fin d → ZMod L) (hv : v ∈ Z), cubeNorm v ≤ m →
      ((hypercubicNeighbours L d).induce (Z : Set (Fin d → ZMod L))).Reachable ⟨v, hv⟩ ⟨0, h0⟩ := by
    intro m
    induction m with
    | zero =>
      intro v hv hm
      have h1 : v = 0 := funext fun i ↦ by
        have h2 := cubeNorm_le_iff.1 hm i
        exact (ZMod.valMinAbs_eq_zero _).1 (by omega)
      subst h1
      exact .refl _
    | succ m ih =>
      intro v hv hm
      by_cases h1 : v = 0
      · subst h1
        exact .refl _
      -- a step towards the origin in every direction
      set v' : Fin d → ZMod L := fun i ↦ ((v i).valMinAbs - (v i).valMinAbs.sign : ℤ) with hv'
      have h2 : ∀ i, v i = v' i + ((v i).valMinAbs.sign : ℤ) := fun i ↦ by
        rw [hv']
        dsimp only
        push_cast
        simp
      have h3 : ∀ i, ((v i).valMinAbs - (v i).valMinAbs.sign).natAbs ≤
          (v i).valMinAbs.natAbs - 1 := fun i ↦ by
        rcases lt_trichotomy (v i).valMinAbs 0 with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; omega
        · rw [h]; rfl
        · rw [Int.sign_eq_one_of_pos h]; omega
      have h4 : ∀ p, cubeNorm v ≤ p + 1 → cubeNorm v' ≤ p := fun p hp ↦
        cubeNorm_le_iff.2 fun i ↦ by
          have h5 := natAbs_valMinAbs_intCast_le (L := L)
            ((v i).valMinAbs - (v i).valMinAbs.sign)
          have h6 := h3 i
          have h7 := cubeNorm_le_iff.1 hp i
          change ((((v i).valMinAbs - (v i).valMinAbs.sign : ℤ) : ZMod L).valMinAbs).natAbs ≤ p
          omega
      have h5 : v' ∈ Z := (hZ v').2 (h4 q (((hZ v).1 hv).trans (Nat.le_succ q)))
      have h6 : v ≠ v' := fun h ↦ by
        have h7 := h4 (cubeNorm v - 1) (by omega)
        rw [← h] at h7
        refine h1 (funext fun i ↦ (ZMod.valMinAbs_eq_zero _).1 ?_)
        have := natAbs_le_cubeNorm v i
        omega
      have h7 : (hypercubicNeighbours L d).Adj v v' := by
        refine ⟨h6, fun i ↦ ⟨-(v i).valMinAbs.sign, ?_, ?_⟩⟩
        · rw [abs_neg]
          rcases Int.sign_trichotomy (v i).valMinAbs with h | h | h <;> rw [h] <;> norm_num
        · push_cast
          linear_combination -h2 i
      exact (SimpleGraph.Adj.reachable (show ((hypercubicNeighbours L d).induce
        (Z : Set (Fin d → ZMod L))).Adj ⟨v, hv⟩ ⟨v', h5⟩ from h7)).trans (ih v' h5 (h4 m hm))
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact (key _ x hx le_rfl).trans (key _ y hy le_rfl).symm

omit [NeZero L] in
/-- **The distance of two vertices close to the origin** on a large torus is at least that in
`ℤ^d`. -/
theorem min_le_dist_of_cubeNorm_le {x y : Fin d → ZMod L}
    (h : (hypercubicNeighbours L d).Reachable x y) {q : ℕ} (hx : cubeNorm x ≤ q)
    (hy : cubeNorm y ≤ q) (hL : 4 * q < L) :
    cubeNorm (L := 0) (fun i ↦ (y i).valMinAbs - (x i).valMinAbs) ≤
      (hypercubicNeighbours L d).dist x y := cubeNorm_le_iff.2 fun i ↦ by
  obtain ⟨k, hk, h1⟩ := exists_int_of_dist h i
  have h2 := cubeNorm_le_iff.1 hx i
  have h3 := cubeNorm_le_iff.1 hy i
  change ((y i).valMinAbs - (x i).valMinAbs).natAbs ≤ _
  by_cases h4 : 2 * q ≤ k.natAbs
  · omega
  · have h5 : (((y i).valMinAbs - (x i).valMinAbs : ℤ) : ZMod L) = (k : ℤ) := by
      push_cast
      simp [h1]
    have h6 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h5
    obtain ⟨c, hc⟩ := h6
    have h7 : c = 0 := by
      by_contra h0
      have h8 : (L : ℤ) ≤ |(L : ℤ) * c| := by
        rw [abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs h0)
      rw [← hc] at h8
      have h9 := abs_le.1 (le_refl |k - ((y i).valMinAbs - (x i).valMinAbs)|)
      rcases abs_choice (k - ((y i).valMinAbs - (x i).valMinAbs)) with h | h <;> omega
    rw [h7, mul_zero] at hc
    omega

/-- **The sum of `e^{-c |v - x|}` over the vertices of `ℤ^d`**, in the maximum norm. -/
theorem sum_exp_neg_cubeNorm_le {c : ℝ} (hc : 0 < c) (x : Fin d → ZMod 0)
    (S : Finset (Fin d → ZMod 0)) :
    ∑ v ∈ S, Real.exp (-(c * cubeNorm (v - x))) ≤ cubeMass d c := by
  rw [← Finset.sum_coe_sort]
  refine le_trans (le_of_eq ?_) (sum_exp_mul_le_of_layers (X := S)
    (ρ := fun v ↦ cubeNorm (v.val - x)) (f := fun _ ↦ 1) hc (fun r ↦ ?_) (cubeMass_hasSum d hc))
  · simp
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : (Finset.univ.filter fun v : S ↦ cubeNorm (v.val - x) ≤ r).card ≤
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(r : ℤ)) r).card := by
    refine Finset.card_le_card_of_injOn (fun v i ↦ (v.val - x) i) (fun v hv ↦ ?_)
      fun v _ v' _ hvv ↦ Subtype.ext (sub_left_injective (b := x) hvv)
    refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
    have h2 := cubeNorm_le_iff.1 (Finset.mem_filter.1 hv).2 i
    have h3 : |((v.val - x) i).valMinAbs| ≤ (r : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Nat.cast_le.2 h2
    exact abs_le.1 h3
  rw [Fintype.card_piFinset_const, Int.card_Icc] at h1
  refine (Nat.cast_le.2 h1).trans_eq ?_
  rw [show ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 by omega]
  push_cast
  rfl

end LGT
