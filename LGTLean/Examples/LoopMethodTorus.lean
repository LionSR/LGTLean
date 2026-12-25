/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodSeries
import LGTLean.Gauge.Lattices.SquareTorus
import Mathlib.Data.ZMod.Basic

/-!
# The loop method on the square torus

The `L × L` torus with `L` even and `L > 4`, with two species of fermions, `ψ` resting at the
vertices with both coordinates even and `χ` at those with both coordinates odd. Every plaquette has
one vertex at rest of each species. The sum over four hops of
`LGT.LoopMethodSeries.FluxFermions.fourth_apply` is evaluated: the walks that backtrack give a
constant, and the walks around a plaquette give the plaquette operator, twice in each orientation.
On the filled states with given static charges the Gauss law turns the divergences of the electric
field into constants, and the effective Hamiltonian through fourth order is, up to a constant,
`(1 - 4 μ ε² / λ³) H_E - (2 ε⁴ / λ³) Σ_p (U_p + U_p†)`.

For `L = 4` a walk of four hops can wind around the torus, which adds further terms; the source has
the infinite lattice.

Source: Zohar, Cirac, Reznik, arXiv:1303.5040v3, lines 1031–1134. The source prints
`+μ² ε² / λ³` for the coefficient `-4 μ² ε² / λ³` of `Σ_e L_e²` in `δH_E`; this is refuted in
`LGT.LoopMethodSeries.FluxFermions.not_fourth_eq_printed`.

## Main definitions

* `LGT.LoopMethodSeries.torusRest` — the vertices at rest.
* `LGT.LoopMethodSeries.FluxFermions.staticFilled` — the filled states with static charges `q`.

## Main results

* `LGT.LoopMethodSeries.isRestPattern_torusRest` — every link has one end at rest.
* `LGT.LoopMethodSeries.FluxFermions.loopSum_torus` — the sum over four hops.
* `LGT.LoopMethodSeries.FluxFermions.third_torus`, `fourth_torus`, `effective_torus` — the orders of
  the effective Hamiltonian and their sum.
* `LGT.LoopMethodSeries.FluxFermions.not_fourth_eq_printed` — the printed `δH_E` is wrong.
-/

open Finset

namespace LGT

namespace LoopMethodSeries

open FermionHopping

variable {L : ℕ}

/-! ### Steps of a walk on the torus -/

/-- The unit step in the direction `d`: `d.1` is the axis (`false` horizontal, `true` vertical),
`d.2` is `true` along the links and `false` against them. -/
def step : Bool × Bool → ℤ × ℤ
  | (false, true) => (1, 0)
  | (false, false) => (-1, 0)
  | (true, true) => (0, 1)
  | (true, false) => (0, -1)

/-- The vertex reached from `v` by the displacement `z`. -/
def move (v : ZMod L × ZMod L) (z : ℤ × ℤ) : ZMod L × ZMod L :=
  (v.1 + z.1, v.2 + z.2)

theorem move_move (v : ZMod L × ZMod L) (z z' : ℤ × ℤ) :
    move (move v z) z' = move v (z + z') := by
  simp [move, add_assoc]

/-- The flux created on the links by the hop into `v` from its neighbour in the direction `d`. -/
def stepFlux (v : ZMod L × ZMod L) (d : Bool × Bool) :
    (ZMod L × ZMod L) × Bool → ℤ :=
  if d.2 then Pi.single (v, d.1) 1 else -Pi.single (move v (step d), d.1) 1

/-- The flux created by two hops. -/
def twoStepFlux (v : ZMod L × ZMod L) (i : (Bool × Bool) × Bool × Bool) :
    (ZMod L × ZMod L) × Bool → ℤ :=
  stepFlux v i.1 + stepFlux (move v (step i.1)) i.2

/-- Short displacements are determined by their residues. -/
theorem move_injective_of_small (hL : 4 < L) (v : ZMod L × ZMod L) {z z' : ℤ × ℤ}
    (h1 : |z.1 - z'.1| ≤ 4) (h2 : |z.2 - z'.2| ≤ 4) : move v z = move v z' ↔ z = z' := by
  have h (a b : ℤ) (hab : |a - b| ≤ 4) : (a : ZMod L) = b ↔ a = b := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h (by omega))
  simp only [move, Prod.ext_iff, add_right_inj, h _ _ h1, h _ _ h2]

theorem move_step_eq_iff (hL : 4 < L) (v : ZMod L × ZMod L)
    (i j : (Bool × Bool) × Bool × Bool) :
    move v (step i.1 + step i.2) = move v (step j.1 + step j.2) ↔
      step i.1 + step i.2 = step j.1 + step j.2 :=
  move_injective_of_small hL v (by revert i j; decide) (by revert i j; decide)

theorem flow_squarePlaquette (v : ZMod L × ZMod L) :
    (squarePlaquette v).flow = Pi.single (v, false) 1 + Pi.single ((v.1 + 1, v.2), true) 1 -
      Pi.single ((v.1, v.2 + 1), false) 1 - Pi.single (v, true) 1 := by
  simp [squarePlaquette, Lattice.Path.flow]
  abel

/-- The displacement of the lower left corner of a plaquette from one of its vertices, along one
axis: `true` if the vertex is at the left (lower) end. -/
def corner : Bool → ℤ
  | true => 0
  | false => -1

/-- **The sum over the closed walks of four hops**, for any function `R` of the flux: the
backtracking walks give `-12 R(0)`, the walks around the four plaquettes at `v` their flow, in both
orientations. The weight is `-1` when the first two hops are along the same axis and `1` when they
are not. -/
theorem sum_walks {A : Type*} [AddCommGroup A] (v : ZMod L × ZMod L)
    (R : ((ZMod L × ZMod L) × Bool → ℤ) → A) :
    ∑ i : (Bool × Bool) × Bool × Bool, ∑ j : (Bool × Bool) × Bool × Bool,
      (if step i.1 + step i.2 = step j.1 + step j.2 then
        (if i.1.1 = i.2.1 then -R (twoStepFlux v i - twoStepFlux v j)
          else R (twoStepFlux v i - twoStepFlux v j)) else 0) =
      -((12 : ℕ) • R 0) + ∑ s : Bool, ∑ t : Bool,
        (R (squarePlaquette (move v (corner s, corner t))).flow +
          R (-(squarePlaquette (move v (corner s, corner t))).flow)) := by
  have hback (d : Bool × Bool) : twoStepFlux v (d, d.1, !d.2) = 0 := by
    rcases d with ⟨_ | _, _ | _⟩ <;> simp [twoStepFlux, stepFlux, step, move]
  have hpp : twoStepFlux v ((false, true), true, true) - twoStepFlux v ((true, true), false, true) =
      (squarePlaquette (move v (0, 0))).flow := by
    rw [flow_squarePlaquette]
    simp [twoStepFlux, stepFlux, step, move]; abel
  have hmp : twoStepFlux v ((false, false), true, true) -
      twoStepFlux v ((true, true), false, false) =
      -(squarePlaquette (move v (-1, 0))).flow := by
    rw [flow_squarePlaquette]
    simp [twoStepFlux, stepFlux, step, move]; abel
  have hpm : twoStepFlux v ((false, true), true, false) -
      twoStepFlux v ((true, false), false, true) =
      -(squarePlaquette (move v (0, -1))).flow := by
    rw [flow_squarePlaquette]
    simp [twoStepFlux, stepFlux, step, move]; abel
  have hmm : twoStepFlux v ((false, false), true, false) -
      twoStepFlux v ((true, false), false, false) =
      (squarePlaquette (move v (-1, -1))).flow := by
    rw [flow_squarePlaquette]
    simp [twoStepFlux, stepFlux, step, move]; abel
  have h1 := hback (false, true)
  have h2 := hback (false, false)
  have h3 := hback (true, true)
  have h4 := hback (true, false)
  simp only [Bool.not_true, Bool.not_false] at h1 h2 h3 h4
  have hpp' := neg_sub (twoStepFlux v ((false, true), true, true))
      (twoStepFlux v ((true, true), false, true))
  have hmp' := neg_sub (twoStepFlux v ((false, false), true, true))
      (twoStepFlux v ((true, true), false, false))
  have hpm' := neg_sub (twoStepFlux v ((false, true), true, false))
      (twoStepFlux v ((true, false), false, true))
  have hmm' := neg_sub (twoStepFlux v ((false, false), true, false))
      (twoStepFlux v ((true, false), false, false))
  rw [hpp] at hpp'
  rw [hmp, neg_neg] at hmp'
  rw [hpm, neg_neg] at hpm'
  rw [hmm] at hmm'
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, step, Prod.mk_add_mk, Prod.mk.injEq]
  norm_num [h1, h2, h3, h4]
  simp only [hpp, hmp, hpm, hmm, ← hpp', ← hmp', ← hpm', ← hmm', corner]
  abel

/-! ### The rest pattern -/

/-- **The preferred vertices** (source, `Hc`): the species `s ∈ ZMod 2` rests at the vertices both
of whose coordinates have the parity `s`. The source calls the species `ψ` (even) and `χ` (odd),
and the vertices at which one of them rests the even vertices. -/
def torusRest (hL : 2 ∣ L) (v : ZMod L × ZMod L) : Option (ZMod 2) :=
  if ZMod.castHom hL (ZMod 2) v.1 = ZMod.castHom hL (ZMod 2) v.2 then
    some (ZMod.castHom hL (ZMod 2) v.1) else none

theorem torusRest_move (hL : 2 ∣ L) {s : ZMod 2} {v : ZMod L × ZMod L}
    (hv : torusRest hL v = some s) (z : ℤ × ℤ) :
    torusRest hL (move v z) = some s ↔ (z.1 : ZMod 2) = 0 ∧ (z.2 : ZMod 2) = 0 := by
  rw [torusRest] at hv ⊢
  simp only [move, map_add, map_intCast]
  generalize ZMod.castHom hL (ZMod 2) v.1 = a at *
  generalize ZMod.castHom hL (ZMod 2) v.2 = b at *
  generalize (z.1 : ZMod 2) = x at *
  generalize (z.2 : ZMod 2) = y at *
  revert hv; revert a b x y s; decide

theorem torusRest_two_steps (hL : 2 ∣ L) {s : ZMod 2} {v : ZMod L × ZMod L}
    (hv : torusRest hL v = some s) (i : (Bool × Bool) × Bool × Bool) :
    torusRest hL (move v (step i.1 + step i.2)) = some s ↔ i.1.1 = i.2.1 := by
  rw [torusRest_move hL hv]; revert i; decide

theorem isRestPattern_torusRest (hL : 2 ∣ L) (h4 : 4 < L) :
    IsRestPattern (squareTorus L) (torusRest hL) := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (1 + 1 : ZMod L) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod L) = 0 := by rw [← h]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd two_pos h3) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp only [torusRest, map_add, map_one] <;>
      generalize ZMod.castHom hL (ZMod 2) a = a <;>
      generalize ZMod.castHom hL (ZMod 2) b = b <;> revert a b <;> decide
  · rintro ⟨⟨a, b⟩, _ | _⟩ ⟨⟨a', b'⟩, _ | _⟩ h h' <;> simp_all
  · rintro ⟨⟨a, b⟩, _ | _⟩ ⟨⟨a', b'⟩, _ | _⟩ h h' <;> simp_all [add_assoc]

/-! ### The hopping -/

section Hopping

variable [NeZero L] {M : Type*} [AddCommGroup M] [Module ℂ M]
  (F : FluxFermions (ZMod 2) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) M)

omit [NeZero L] in
theorem squareTorus_dst : (squareTorus L).dst = fun e ↦ move e.1 (step (e.2, true)) := by
  funext ⟨u, a⟩; cases a <;> simp [step, move]

omit [NeZero L] in
theorem move_step_true_eq_iff (a : Bool) (u x : ZMod L × ZMod L) :
    move u (step (a, true)) = x ↔ u = move x (step (a, false)) := by
  cases a <;> simp [step, move, Prod.ext_iff, eq_sub_iff_add_eq, ← sub_eq_add_neg]

/-- The hop into `x` from the neighbour in the direction `d` creates the flux `stepFlux x d`. -/
theorem FluxFermions.hopMatrix_out (s : ZMod 2) (x y : ZMod L × ZMod L) :
    F.hopMatrix (squareTorus L) (s, x) (s, y) =
      ∑ d, if move x (step d) = y then F.raiseBy (stepFlux x d) else 0 := by
  rw [FluxFermions.hopMatrix, Matrix.of_apply, ite_eq_left rfl, squareTorus_dst,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [move_step_true_eq_iff _ _ x, Finset.sum_add_distrib, Fintype.sum_bool, stepFlux,
    ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Bool.false_eq_true, ite_false]

/-- The hop from `x` to the neighbour in the direction `d` removes the flux `stepFlux x d`. -/
theorem FluxFermions.hopMatrix_in (s : ZMod 2) (x y : ZMod L × ZMod L) :
    F.hopMatrix (squareTorus L) (s, y) (s, x) =
      ∑ d, if move x (step d) = y then F.raiseBy (-stepFlux x d) else 0 := by
  rw [FluxFermions.hopMatrix, Matrix.of_apply, ite_eq_left rfl, squareTorus_dst,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [move_step_true_eq_iff _ _ x, Finset.sum_add_distrib, Fintype.sum_bool, stepFlux,
    and_comm (a := _ = y), ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Bool.false_eq_true, ite_false, neg_neg]
  rw [add_comm]

variable (hL : 2 ∣ L) (h4 : 4 < L) {s : ZMod 2} {v : ZMod L × ZMod L}

include h4

/-- Two hops from a vertex at rest. -/
theorem FluxFermions.twoHop_out (hv : torusRest hL v = some s) (y : ZMod L × ZMod L) :
    twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, v) (s, y) =
      ∑ i : (Bool × Bool) × Bool × Bool, if move v (step i.1 + step i.2) = y then
        F.raiseBy (twoStepFlux v i) else 0 := by
  have hA := F.isConfinedHopping (isRestPattern_torusRest hL h4)
  have hr : (s, v) ∈ restModes (torusRest hL) := by rwa [mem_restModes]
  have h1 : twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, v) (s, y) =
      ∑ x : ZMod L × ZMod L, F.hopMatrix (squareTorus L) (s, v) (s, x) * F.hopMatrix (squareTorus
        L) (s, x) (s, y) := by
    have h2 (m) (hm : m ∉ (restModes (torusRest hL))ᶜ) :
        F.hopMatrix (squareTorus L) (s, v) m = 0 := hA.preferred _ hr _ (by simpa using hm)
    have h3 : twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, v) (s, y) =
        ∑ m, F.hopMatrix (squareTorus L) (s, v) m * F.hopMatrix (squareTorus L) m (s, y) :=
      Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ by rw [h2 m hm, zero_mul]
    rw [h3, Fintype.sum_prod_type]
    refine Finset.sum_eq_single s (fun t _ ht ↦ Finset.sum_eq_zero fun x _ ↦ ?_) (by simp)
    have h4 : F.hopMatrix (squareTorus L) (s, v) (t, x) = 0 := ite_eq_right (Ne.symm ht)
    rw [h4, zero_mul]
  rw [h1]
  symm
  rw [Fintype.sum_prod_type]
  symm
  simp only [F.hopMatrix_out, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_ite, mul_zero,
    move_move, FluxFermions.raiseBy_mul, twoStepFlux]

/-- Two hops back to a vertex at rest. -/
theorem FluxFermions.twoHop_in (hv : torusRest hL v = some s) (y : ZMod L × ZMod L) :
    twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, y) (s, v) =
      ∑ i : (Bool × Bool) × Bool × Bool, if move v (step i.1 + step i.2) = y then
        F.raiseBy (-twoStepFlux v i) else 0 := by
  have hA := F.isConfinedHopping (isRestPattern_torusRest hL h4)
  have hr : (s, v) ∈ restModes (torusRest hL) := by rwa [mem_restModes]
  have h1 : twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, y) (s, v) =
      ∑ x : ZMod L × ZMod L, F.hopMatrix (squareTorus L) (s, y) (s, x) * F.hopMatrix (squareTorus
        L) (s, x) (s, v) := by
    have h2 (m) (hm : m ∉ (restModes (torusRest hL))ᶜ) :
        F.hopMatrix (squareTorus L) m (s, v) = 0 := hA.preferred _ (by simpa using hm) _ hr
    have h3 : twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, y) (s, v) =
        ∑ m, F.hopMatrix (squareTorus L) (s, y) m * F.hopMatrix (squareTorus L) m (s, v) :=
      Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ by rw [h2 m hm, mul_zero]
    rw [h3, Fintype.sum_prod_type]
    refine Finset.sum_eq_single s (fun t _ ht ↦ Finset.sum_eq_zero fun x _ ↦ ?_) (by simp)
    have h4 : F.hopMatrix (squareTorus L) (t, x) (s, v) = 0 := ite_eq_right ht
    rw [h4, mul_zero]
  rw [h1]
  symm
  rw [Fintype.sum_prod_type]
  symm
  simp only [F.hopMatrix_in s v, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, F.hopMatrix_in s (move v _),
    Finset.sum_mul, ite_mul, zero_mul,
    move_move, FluxFermions.raiseBy_mul, twoStepFlux, neg_add_rev]

/-- The four-hop sum at a vertex at rest. -/
theorem FluxFermions.loopSum_vertex (hv : torusRest hL v = some s) :
    ∑ y ∈ (restModes (torusRest hL))ᶜ,
        twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, v) y *
          twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) y (s, v) -
      ∑ y ∈ restModes (torusRest hL),
        twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) (s, v) y *
          twoHop (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) y (s, v) =
      -((12 : ℕ) • 1) + ∑ a : Bool, ∑ b : Bool,
        (F.raiseBy (squarePlaquette (move v (corner a, corner b))).flow +
          F.raiseBy (-(squarePlaquette (move v (corner a, corner b))).flow)) := by
  set S := restModes (torusRest hL) with hS
  set A := F.hopMatrix (squareTorus L) with hAdef
  have h0 {t : ZMod 2} (ht : t ≠ s) (y : ZMod L × ZMod L) : twoHop S A (s, v) (t, y) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : s = m.1
    · rw [show A m (t, y) = 0 from ite_eq_right (fun h ↦ ht (hm.trans h).symm), mul_zero]
    · rw [show A (s, v) m = 0 from ite_eq_right hm, zero_mul]
  have h1 : ∑ y ∈ Sᶜ, twoHop S A (s, v) y * twoHop S A y (s, v) -
      ∑ y ∈ S, twoHop S A (s, v) y * twoHop S A y (s, v) =
      ∑ y, (if torusRest hL y = some s then
        -(twoHop S A (s, v) (s, y) * twoHop S A (s, y) (s, v)) else
          twoHop S A (s, v) (s, y) * twoHop S A (s, y) (s, v)) := by
    have h2 (X : ZMod 2 × (ZMod L × ZMod L) → Module.End ℂ M) :
        ∑ y ∈ Sᶜ, X y - ∑ y ∈ S, X y = ∑ p, if p ∈ S then -X p else X p := by
      rw [Finset.sum_ite, Finset.sum_neg_distrib, neg_add_eq_sub]
      congr 2 <;> ext <;> simp
    rw [h2, Fintype.sum_prod_type]
    simp only [hS, mem_restModes]
    refine Finset.sum_eq_single s (fun t _ ht ↦ Finset.sum_eq_zero fun y _ ↦ ?_) (by simp)
    rw [← hS, h0 ht, zero_mul, neg_zero, ite_self]
  rw [h1, ← F.raiseBy_zero, ← sum_walks v F.raiseBy]
  simp only [hS, hAdef, F.twoHop_out hL h4 hv, F.twoHop_in hL h4 hv, Finset.sum_mul_sum]
  symm
  calc _ = ∑ i : (Bool × Bool) × Bool × Bool, ∑ j : (Bool × Bool) × Bool × Bool, ∑ y,
        (if move v (step i.1 + step i.2) = y then (if move v (step j.1 + step j.2) = y then
          (if torusRest hL y = some s then -F.raiseBy (twoStepFlux v i - twoStepFlux v j)
            else F.raiseBy (twoStepFlux v i - twoStepFlux v j)) else 0) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
        simp only [torusRest_two_steps hL hv, eq_comm (a := move v (step j.1 + step j.2)),
          move_step_eq_iff h4 v]
    _ = _ := by
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [FluxFermions.raiseBy_mul, sub_eq_add_neg]
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [FluxFermions.raiseBy_mul, sub_eq_add_neg]

omit h4 in
/-- Every plaquette has exactly two vertices at rest, and the sum over the vertices at rest of a
sum over the four plaquettes there is twice the sum over the plaquettes. -/
theorem sum_rest_corner {A : Type*} [AddCommGroup A] (f : ZMod L × ZMod L → A) :
    ∑ v with (torusRest hL v).isSome, ∑ a : Bool, ∑ b : Bool, f (move v (corner a, corner b)) =
      2 • ∑ v, f v := by
  have h (z : ℤ × ℤ) : ∑ v with (torusRest hL v).isSome, f (move v z) =
      ∑ v, if (torusRest hL (move v (-z))).isSome then f v else 0 := by
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv
      ⟨fun v ↦ move v z, fun v ↦ move v (-z), fun v ↦ ?_, fun v ↦ ?_⟩ _ _ fun v ↦ ?_
    all_goals simp [move]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
  simp only [h, ← Finset.sum_add_distrib, Fintype.sum_bool, corner, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 (z : ℤ × ℤ) : (torusRest hL (move v z)).isSome ↔
      ZMod.castHom hL (ZMod 2) v.1 + z.1 = ZMod.castHom hL (ZMod 2) v.2 + z.2 := by
    simp only [torusRest, move, map_add, map_intCast]
    split_ifs <;> simp_all
  simp only [h1]
  generalize ZMod.castHom hL (ZMod 2) v.1 = a
  generalize ZMod.castHom hL (ZMod 2) v.2 = b
  have h2 : a = b ∨ a = b + 1 := by revert a b; decide
  rcases h2 with rfl | rfl
  · simp [two_nsmul]
  · have h3 : (b + 1 + 1 : ZMod 2) = b := by revert b; decide
    simp [two_nsmul, h3]

/-- **The sum over four hops on the torus**: a constant and every plaquette twice, once by each
species, in both orientations. Source: arXiv:1303.5040v3, lines 1124–1131. -/
theorem FluxFermions.loopSum_torus :
    loopSum (restModes (torusRest hL)) (F.hopMatrix (squareTorus L)) =
      -((6 * L ^ 2 : ℂ) • 1) + (2 : ℂ) • ∑ v : ZMod L × ZMod L,
        (F.raiseBy (squarePlaquette v).flow + F.raiseBy (-(squarePlaquette v).flow)) := by
  have h (A : Type _) [AddCommGroup A] (f : ZMod 2 × (ZMod L × ZMod L) → A)
      (g : ZMod L × ZMod L → A) (hfg : ∀ s v, torusRest hL v = some s → f (s, v) = g v) :
      ∑ p ∈ restModes (torusRest hL), f p = ∑ v with (torusRest hL v).isSome, g v := by
    rw [restModes, Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases hv : torusRest hL v with _ | s
    · simp [hv]
    · rw [Finset.sum_eq_single s (fun t _ ht ↦ ite_eq_right (by simpa [hv] using ht.symm))
        (by simp)]
      simp [hv, hfg s v hv]
  rw [loopSum, h _ _ _ fun s v hv ↦ F.loopSum_vertex hL h4 hv, Finset.sum_add_distrib,
    sum_rest_corner hL fun v ↦ F.raiseBy (squarePlaquette v).flow +
      F.raiseBy (-(squarePlaquette v).flow), ofNat_smul_eq_nsmul ℂ 2]
  congr 1
  have h1 := sum_rest_corner hL fun _ ↦ (3 : ℕ) • (1 : Module.End ℂ M)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_prod,
    ZMod.card, smul_smul] at h1
  rw [Finset.sum_const, smul_neg, smul_smul, neg_inj]
  calc _ = (#{v | (torusRest hL v).isSome = true} * (2 * (2 * 3))) • (1 : Module.End ℂ M) := by
        norm_num
    _ = _ := by
        rw [h1, ← Nat.cast_smul_eq_nsmul ℂ]
        congr 1; push_cast; ring

/-! ### The effective Hamiltonian -/

omit [NeZero L] h4 in
theorem _root_.LGT.squarePlaquette_flow_apply_self (h1 : 1 < L) (v : ZMod L × ZMod L) :
    (squarePlaquette v).flow (v, false) = 1 := by
  have : Fact (1 < L) := ⟨h1⟩
  rw [flow_squarePlaquette]
  simp [Prod.ext_iff]

variable {l ε μ : ℂ} {P K : Module.End ℂ M} {x : M}
  (hK : IsReducedResolvent (l • holes F.c F.cdag (restModes (torusRest hL))) P K) (hl : l ≠ 0)

/-- The filled states with static charges `q`: the states of the fermions at rest that obey the
Gauss law, the space `𝓜` of arXiv:1303.5040v3, lines 1067–1071. -/
def FluxFermions.staticFilled (q : ZMod L × ZMod L → ℂ) : Submodule ℂ M :=
  filled F.c F.cdag (restModes (torusRest hL)) ⊓
    ⨅ v, LinearMap.ker (F.gauss (squareTorus L) v - q v • 1)

omit h4 in
theorem FluxFermions.mem_staticFilled {q : ZMod L × ZMod L → ℂ} :
    x ∈ F.staticFilled hL q ↔ x ∈ filled F.c F.cdag (restModes (torusRest hL)) ∧
      ∀ v, F.gauss (squareTorus L) v x = q v • x := by
  simp [staticFilled, sub_eq_zero]

/-- The total static charge at the vertices at rest, with the fermions there. -/
def restCharge (q : ZMod L × ZMod L → ℂ) : ℂ :=
  ∑ v with (torusRest hL v).isSome, (q v + 1)

omit h4 in
theorem FluxFermions.sum_divergence_apply {q : ZMod L × ZMod L → ℂ}
    (hx : x ∈ F.staticFilled hL q) :
    (∑ v with (torusRest hL v).isSome, (squareTorus L).divergence F.field v) x =
      restCharge hL q • x := by
  rw [F.mem_staticFilled] at hx
  rw [LinearMap.sum_apply, restCharge, Finset.sum_smul]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [F.divergence_apply hx.1 (hx.2 v), ite_eq_left (Finset.mem_filter.1 hv).2]

include hK hl

/-- **Third order on the torus is a constant** by the Gauss law. Source: arXiv:1303.5040v3,
lines 1094–1115. -/
theorem FluxFermions.third_torus {q : ZMod L × ZMod L → ℂ} (hx : x ∈ F.staticFilled hL q) :
    EffectiveSeries.third P K (F.electric μ + ε • F.hopping (squareTorus L)) x =
      (ε ^ 2 * μ / l ^ 2 * (2 * L ^ 2 - 2 * restCharge hL q)) • x := by
  rw [F.third_apply (isRestPattern_torusRest hL h4) hK hl ((F.mem_staticFilled hL).1 hx).1,
    F.sum_divergence_apply hL hx]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  module

/-- **Fourth order on the torus**: a constant, the renormalization
`δH_E = -(4 μ² ε² / λ³) Σ_e L_e²` of the electric energy, and the plaquette term
`H_B = -(2 ε⁴ / λ³) Σ_p (U_p + U_p†)`. Source: arXiv:1303.5040v3, lines 1117–1131.

**Local fix (coefficient of `δH_E`):** the source prints `δH_E = +(μ² ε² / λ³) Σ_e L_e²`, which is
false (`LGT.LoopMethodSeries.FluxFermions.not_fourth_eq_printed`); see
`docs/paper-gaps/zcr13_loop_electric_term.tex`. -/
theorem FluxFermions.fourth_torus {q : ZMod L × ZMod L → ℂ} (hx : x ∈ F.staticFilled hL q) :
    EffectiveSeries.fourth P K (F.electric μ + ε • F.hopping (squareTorus L)) x =
      (6 * L ^ 2 * ε ^ 4 / l ^ 3 - ε ^ 2 * μ ^ 2 / l ^ 3 * (2 * L ^ 2 - 4 * restCharge hL q)) • x -
        (4 * μ ^ 2 * ε ^ 2 / l ^ 3) • (∑ e, F.field e * F.field e) x -
        (2 * ε ^ 4 / l ^ 3) • (∑ v : ZMod L × ZMod L,
          (F.raiseBy (squarePlaquette v).flow + F.raiseBy (-(squarePlaquette v).flow))) x := by
  rw [F.fourth_apply (isRestPattern_torusRest hL h4) hK hl ((F.mem_staticFilled hL).1 hx).1,
    F.sum_divergence_apply hL hx, F.loopSum_torus hL h4]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply]
  push_cast
  module

/-- **The effective Hamiltonian of the loop method through fourth order**: up to a constant it is
the Kogut–Susskind Hamiltonian of compact QED,
`(1 - 4 μ ε² / λ³) H_E - (2 ε⁴ / λ³) Σ_p (U_p + U_p†)`. The link spaces are untruncated and no
bound is assumed. Source: arXiv:1303.5040v3, lines 1132–1134, with the corrected coefficient of
`δH_E` (`LGT.LoopMethodSeries.FluxFermions.fourth_torus`). -/
theorem FluxFermions.effective_torus {q : ZMod L × ZMod L → ℂ} (hx : x ∈ F.staticFilled hL q) :
    let V := F.electric μ + ε • F.hopping (squareTorus L)
    (EffectiveSeries.first P V + EffectiveSeries.second P K V + EffectiveSeries.third P K V +
        EffectiveSeries.fourth P K V) x =
      (-(2 * L ^ 2 * ε ^ 2 / l) + ε ^ 2 * μ / l ^ 2 * (2 * L ^ 2 - 2 * restCharge hL q) +
        6 * L ^ 2 * ε ^ 4 / l ^ 3 -
          ε ^ 2 * μ ^ 2 / l ^ 3 * (2 * L ^ 2 - 4 * restCharge hL q)) • x +
        (1 - 4 * μ * ε ^ 2 / l ^ 3) • F.electric μ x -
        (2 * ε ^ 4 / l ^ 3) • (∑ v : ZMod L × ZMod L,
          (F.raiseBy (squarePlaquette v).flow + F.raiseBy (-(squarePlaquette v).flow))) x := by
  intro V
  have hf := ((F.mem_staticFilled hL).1 hx).1
  have hr := isRestPattern_torusRest hL h4
  simp only [LinearMap.add_apply, V]
  rw [F.first_apply hr hK hl hf, F.second_apply hr hK hl hf, F.third_torus hL h4 hK hl hx,
    F.fourth_torus hL h4 hK hl hx, FluxFermions.electric, LinearMap.smul_apply]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  module

/-- **The printed coefficient of `δH_E` is wrong.** As soon as the Gauss law with static charges
`q` has one filled state with definite fluxes, the fourth order differs from
`C + (μ² ε² / λ³) Σ_e L_e² - (2 ε⁴ / λ³) Σ_p (U_p + U_p†)` for every constant `C`: adding `n` flux
quanta around a plaquette changes `Σ_e L_e²` by a quadratic function of `n`. Source:
arXiv:1303.5040v3, lines 1121–1123. -/
theorem FluxFermions.not_fourth_eq_printed (hμ : μ ≠ 0) (hε : ε ≠ 0)
    {q : ZMod L × ZMod L → ℂ} (hx : x ∈ F.staticFilled hL q) (hx0 : x ≠ 0)
    {k : (ZMod L × ZMod L) × Bool → ℤ} (hk : ∀ e, F.field e x = (k e : ℂ) • x) :
    ¬ ∃ C : ℂ, ∀ y ∈ F.staticFilled hL q,
      EffectiveSeries.fourth P K (F.electric μ + ε • F.hopping (squareTorus L)) y =
        C • y + (μ ^ 2 * ε ^ 2 / l ^ 3) • (∑ e, F.field e * F.field e) y -
          (2 * ε ^ 4 / l ^ 3) • (∑ v : ZMod L × ZMod L,
            (F.raiseBy (squarePlaquette v).flow + F.raiseBy (-(squarePlaquette v).flow))) y := by
  rintro ⟨C, hC⟩
  set f := (squarePlaquette (0 : ZMod L × ZMod L)).flow with hf
  have hfield (n : ℤ) (e) : F.field e (F.raiseBy (n • f) x) =
      ((k e + n * f e : ℤ) : ℂ) • F.raiseBy (n • f) x := by
    have h := LinearMap.congr_fun (F.field_mul_shift e (n • f)) x
    change F.field e (F.raiseBy (n • f) x) = F.raiseBy (n • f) _ at h
    rw [h, LinearMap.add_apply, hk, LinearMap.smul_apply, Module.End.one_apply, ← add_smul,
      map_smul]
    simp
  have hne (n : ℤ) : F.raiseBy (n • f) x ≠ 0 := fun h ↦ hx0 <| by
    have h1 : (F.raiseBy (-(n • f)) * F.raiseBy (n • f)) x = x := by
      rw [F.raiseBy_mul, neg_add_cancel, F.raiseBy_zero, Module.End.one_apply]
    rw [← h1, Module.End.mul_apply, h, map_zero]
  have hmem (n : ℤ) : F.raiseBy (n • f) x ∈ F.staticFilled hL q := by
    rw [F.mem_staticFilled] at hx ⊢
    refine ⟨apply_mem_filled (F.shift_mem _) hx.1, fun v ↦ ?_⟩
    have h1 : Commute (F.gauss (squareTorus L) v) (F.raiseBy (n • f)) := by
      have h2 := F.divergence_mul_raiseBy (Λ := squareTorus L) (n • f) v
      rw [Lattice.divergence_zsmul, hf, Lattice.Path.divergence_flow_loop, smul_zero, Int.cast_zero,
        zero_smul, add_zero] at h2
      exact .sub_left h2 (.sum_left _ _ _ fun s _ ↦ (F.commute_of_mem (F.shift_mem _) _ _).symm)
    rw [← Module.End.mul_apply, h1.eq, Module.End.mul_apply, hx.2 v, map_smul]
  -- The value of `Σ_e L_e²` is the same for all `n`.
  have hS (n : ℤ) : (∑ e, F.field e * F.field e) (F.raiseBy (n • f) x) =
      ((∑ e, (k e + n * f e) ^ 2 : ℤ) : ℂ) • F.raiseBy (n • f) x := by
    simp only [LinearMap.sum_apply, Module.End.mul_apply, hfield, map_smul, smul_smul,
      ← Finset.sum_smul]
    congr 1; push_cast; exact Finset.sum_congr rfl fun e _ ↦ by ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, ∀ n : ℤ, ((∑ e, (k e + n * f e) ^ 2 : ℤ) : ℂ) = D := by
    refine ⟨((6 * L ^ 2 * ε ^ 4 / l ^ 3 -
      ε ^ 2 * μ ^ 2 / l ^ 3 * (2 * L ^ 2 - 4 * restCharge hL q)) - C) /
        (5 * μ ^ 2 * ε ^ 2 / l ^ 3), fun n ↦ ?_⟩
    have h1 := (F.fourth_torus hL h4 hK hl (μ := μ) (ε := ε) (hmem n)).symm.trans (hC _ (hmem n))
    rw [sub_left_inj, hS, smul_smul, smul_smul, ← sub_smul, ← add_smul] at h1
    have h2 := smul_left_injective ℂ (hne n) h1
    rw [eq_div_iff (by simp [hμ, hε, hl])]
    linear_combination -h2
  have h0 := (hD 0).trans (hD 1).symm
  have h2 := (hD 2).trans (hD 1).symm
  norm_cast at h0 h2
  have h3 : ∑ e, f e ^ 2 = 0 := by
    have h4 : ∑ e, ((k e + 2 * f e) ^ 2 - 2 * (k e + 1 * f e) ^ 2 + (k e + 0 * f e) ^ 2) =
        2 * ∑ e, f e ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
    linarith
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ sq_nonneg (f e)).1 h3 (0, false)
    (Finset.mem_univ _)
  rw [hf, squarePlaquette_flow_apply_self (by omega)] at h5
  norm_num at h5

end Hopping

end LoopMethodSeries

end LGT
