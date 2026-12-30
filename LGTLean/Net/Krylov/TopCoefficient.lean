/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial curves with a prescribed top coefficient

The bound `d` may be strict, in which case the specified coefficient vanishes.
For vector-valued curves test against all linear functionals. This lets the
proof pass directly through differential operators without a choice of basis.

This degree calculus can move to QICLean together with the parameter-dependent
Krylov test once that interface has settled.
-/

open Polynomial Finset
noncomputable section

namespace ManyBody.Krylov

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d e : ℕ}

/-- A scalar polynomial curve of degree at most `d`, with a specified
coefficient at `d`. -/
def HasTopCoeff (d : ℕ) (f : ℕ → K) (a : K) : Prop :=
  ∃ P : K[X], P.natDegree ≤ d ∧ P.coeff d = a ∧ ∀ n : ℕ, P.eval (n : K) = f n

namespace HasTopCoeff

variable {x y : ℕ → K} {a b : K}

theorem zero (d : ℕ) : HasTopCoeff d (fun _ ↦ (0 : K)) 0 :=
  ⟨0, by simp, by simp, by simp⟩

theorem const (a : K) : HasTopCoeff 0 (fun _ ↦ a) a :=
  ⟨C a, by simp, by simp, by simp⟩

theorem id : HasTopCoeff 1 (fun n ↦ (n : K)) 1 :=
  ⟨X, by simp, by simp, by simp⟩

theorem add (hx : HasTopCoeff d x a) (hy : HasTopCoeff d y b) :
    HasTopCoeff d (fun n ↦ x n + y n) (a + b) := by
  obtain ⟨P, hp, ha, he⟩ := hx
  obtain ⟨Q, hq, hb, hf⟩ := hy
  exact ⟨P + Q, (natDegree_add_le _ _).trans (max_le hp hq),
    by rw [coeff_add, ha, hb], fun n ↦ by simp only [eval_add, he, hf]⟩

theorem mul (hx : HasTopCoeff d x a) (hy : HasTopCoeff e y b) :
    HasTopCoeff (d + e) (fun n ↦ x n * y n) (a * b) := by
  obtain ⟨P, hp, ha, he⟩ := hx
  obtain ⟨Q, hq, hb, hf⟩ := hy
  exact ⟨P * Q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    by rw [coeff_mul_add_eq_of_natDegree_le hp hq, ha, hb], fun n ↦ by simp only [eval_mul, he, hf]⟩

theorem scale (hx : HasTopCoeff d x a) (c : K) :
    HasTopCoeff d (fun n ↦ c * x n) (c * a) := by
  simpa only [zero_add] using (const c).mul hx

theorem sub (hx : HasTopCoeff d x a) (hy : HasTopCoeff d y b) :
    HasTopCoeff d (fun n ↦ x n - y n) (a - b) := by
  simpa [sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem raise (hx : HasTopCoeff d x a) (h : d < e) : HasTopCoeff e x 0 := by
  obtain ⟨P, hp, -, he⟩ := hx
  exact ⟨P, hp.trans h.le, coeff_eq_zero_of_natDegree_lt (hp.trans_lt h), he⟩

theorem affine (c : K) : HasTopCoeff 1 (fun n ↦ (n : K) + c) 1 := by
  simpa using (id (K := K)).add ((const c).raise (show 0 < 1 by decide))

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℕ → K} {g : ι → K}
    (h : ∀ i, HasTopCoeff d (f i) (g i)) :
    HasTopCoeff d (fun n ↦ ∑ i ∈ S, f i n) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (K := K) d)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type*} (S : Finset ι) {f : ι → ℕ → K} {g : ι → K} {m : ι → ℕ}
    (h : ∀ i, HasTopCoeff (m i) (f i) (g i)) :
    HasTopCoeff (∑ i ∈ S, m i) (fun n ↦ ∏ i ∈ S, f i n) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (1 : K)
  | @insert i S hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i).mul ih

end HasTopCoeff

/-- The corresponding weak polynomial condition for a vector-valued curve. -/
def HasTopVector (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (d : ℕ) (x : ℕ → V) (a : V) : Prop :=
  ∀ L : V →ₗ[K] K, HasTopCoeff d (fun n ↦ L (x n)) (L a)

namespace HasTopVector

variable {x y : ℕ → V} {a b : V}

theorem const (a : V) : HasTopVector K 0 (fun _ ↦ a) a := fun L ↦ HasTopCoeff.const (L a)

theorem add (hx : HasTopVector K d x a) (hy : HasTopVector K d y b) :
    HasTopVector K d (fun n ↦ x n + y n) (a + b) := by
  intro L
  simp only [map_add]
  exact (hx L).add (hy L)

theorem sub (hx : HasTopVector K d x a) (hy : HasTopVector K d y b) :
    HasTopVector K d (fun n ↦ x n - y n) (a - b) := by
  intro L
  simp only [map_sub]
  exact (hx L).sub (hy L)

theorem raise (hx : HasTopVector K d x a) (h : d < e) : HasTopVector K e x 0 := by
  intro L
  rw [map_zero]
  exact (hx L).raise h

theorem map (hx : HasTopVector K d x a) (T : V →ₗ[K] W) :
    HasTopVector K d (fun n ↦ T (x n)) (T a) := fun L ↦ hx (L.comp T)

theorem affine (hx : HasTopVector K d x a) (c : K) :
    HasTopVector K (d + 1) (fun n ↦ ((n : K) + c) • x n) a := by
  intro L
  simpa only [one_mul, map_smul, smul_eq_mul, Nat.add_comm 1] using
    (HasTopCoeff.affine c).mul (hx L)

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℕ → V} {g : ι → V}
    (h : ∀ i, HasTopVector K d (f i) (g i)) :
    HasTopVector K d (fun n ↦ ∑ i ∈ S, f i n) (∑ i ∈ S, g i) := by
  intro L
  simp only [map_sum]
  exact HasTopCoeff.sum S fun i ↦ h i L

end HasTopVector

end ManyBody.Krylov

end
