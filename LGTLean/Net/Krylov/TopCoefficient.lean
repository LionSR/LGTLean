/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# Sequences given by polynomials with a prescribed top coefficient

For a field `K`, `HasTopCoeff d f a` says that the sequence `f : ℕ → K` is given by a polynomial `P`
of degree at most `d`, `f n = P n`, whose coefficient at `X ^ d` is `a`. The coefficient may be
zero, so the degree may be smaller than `d`. For a sequence `x : ℕ → V` in a vector space,
`HasTopVector K d x a` says that `L ∘ x` has this property with coefficient `L a` for every linear
functional `L` on `V`. This formulation avoids a choice of basis and is preserved by linear maps.

Both notions are compatible with sums, differences and finite sums. For scalar sequences bounds on
the degree add and top coefficients multiply in products and finite products; a vector-valued
sequence may be multiplied by `n + c` and mapped by a linear map. A sequence of degree at most `d`
has, for `e > d`, coefficient zero at `X ^ e` (`HasTopCoeff.raise`).

## Main definitions

* `ManyBody.Krylov.HasTopCoeff`: scalar sequences.
* `ManyBody.Krylov.HasTopVector`: vector-valued sequences.
-/

open Polynomial Finset
noncomputable section

namespace ManyBody.Krylov

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d e : ℕ}

/-- The sequence `f` is `n ↦ P n` for a polynomial `P` of degree at most `d` with coefficient `a`
at `X ^ d`. -/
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

/-- Bounds on the degree add and top coefficients multiply. -/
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

/-- A sequence of degree at most `d` has coefficient zero at every `X ^ e` with `d < e`. -/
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

/-- For a finite product, bounds on the degrees add and top coefficients multiply. -/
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

/-- For every linear functional `L` on `V`, the sequence `n ↦ L (x n)` is given by a polynomial of
degree at most `d` with coefficient `L a` at the power `d`. -/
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

/-- A sequence of degree at most `d` has coefficient zero at every power `e` with `d < e`. -/
theorem raise (hx : HasTopVector K d x a) (h : d < e) : HasTopVector K e x 0 := by
  intro L
  rw [map_zero]
  exact (hx L).raise h

/-- A linear map `T` takes a sequence with top coefficient `a` to one with top coefficient `T a`. -/
theorem map (hx : HasTopVector K d x a) (T : V →ₗ[K] W) :
    HasTopVector K d (fun n ↦ T (x n)) (T a) := fun L ↦ hx (L.comp T)

/-- Multiplication by `n + c` raises the degree by one and keeps the top coefficient. -/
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
