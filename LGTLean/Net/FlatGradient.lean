/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Flat functions of the bonds of `ℤ^ι` are gradients

* `LGT.FlatGradient.exists_gradient`: **a function `φ` of the bonds of the lattice `ℤ^ι`, `ι`
  finite, with values in an abelian group, for which the product around every square is trivial, is
  `φ(p, k) = H(p) / H(p + k)`.**

*Proof.* The maps `(p, g) ↦ (p + k, φ(p, k)⁻¹ g)` for the directions `k` commute, so they give an
action of the group `ℤ^ι`, and `H` is the second component of the orbit of `(0, 1)`.

This file mentions no gauge theory. It moves to QICLean.
-/

namespace LGT.FlatGradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [CommGroup G]

/-- One step in the direction `k`. -/
def stepEquiv (φ : (ι → ℤ) → ι → G) (k : ι) : Equiv.Perm ((ι → ℤ) × G) where
  toFun x := (x.1 + Pi.single k 1, (φ x.1 k)⁻¹ * x.2)
  invFun x := (x.1 - Pi.single k 1, φ (x.1 - Pi.single k 1) k * x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype ι] in
theorem commute_stepEquiv {φ : (ι → ℤ) → ι → G}
    (h : ∀ p i j, φ p i * φ (p + Pi.single i 1) j = φ p j * φ (p + Pi.single j 1) i) (i j : ι) :
    Commute (stepEquiv φ i) (stepEquiv φ j) := by
  refine Equiv.ext fun x ↦ Prod.ext ?_ ?_
  · exact add_right_comm _ _ _
  · change (φ (x.1 + Pi.single j 1) i)⁻¹ * ((φ x.1 j)⁻¹ * x.2) =
      (φ (x.1 + Pi.single i 1) j)⁻¹ * ((φ x.1 i)⁻¹ * x.2)
    rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, mul_comm (φ (x.1 + _) i), ← h,
      mul_comm (φ x.1 i)]

/-- **Flat functions are gradients.** See the module docstring. -/
theorem exists_gradient {φ : (ι → ℤ) → ι → G}
    (h : ∀ p i j, φ p i * φ (p + Pi.single i 1) j = φ p j * φ (p + Pi.single j 1) i) :
    ∃ H : (ι → ℤ) → G, ∀ p k, φ p k = H p / H (p + Pi.single k 1) := by
  let A : (ι → Multiplicative ℤ) →* Equiv.Perm ((ι → ℤ) × G) :=
    MonoidHom.noncommPiCoprod (fun k ↦ zpowersHom _ (stepEquiv φ k)) fun i j _ x y ↦
      (commute_stepEquiv h i j).zpow_zpow _ _
  let B : (ι → ℤ) → Equiv.Perm ((ι → ℤ) × G) := fun z ↦ A fun k ↦ Multiplicative.ofAdd (z k)
  have hadd : ∀ z w, B (z + w) = B z * B w := fun z w ↦ map_mul A _ _
  have hsingle : ∀ k (m : ℤ), B (Pi.single k m) = stepEquiv φ k ^ m := fun k m ↦ by
    have h1 : (fun l ↦ Multiplicative.ofAdd ((Pi.single k m : ι → ℤ) l)) =
        Pi.mulSingle (M := fun _ ↦ Multiplicative ℤ) k (Multiplicative.ofAdd m) := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
    change A _ = _
    rw [h1]
    exact MonoidHom.noncommPiCoprod_mulSingle _ _ _
  -- the first component
  have hpow : ∀ k (m : ℕ) x, ((stepEquiv φ k ^ m) x).1 = x.1 + Pi.single k (m : ℤ) :=
    fun k m ↦ by
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        change ((stepEquiv φ k ^ m) x).1 + Pi.single k 1 = _
        rw [ih, add_assoc, ← Pi.single_add, Nat.cast_succ]
  have hzpow : ∀ k (m : ℤ) x, ((stepEquiv φ k ^ m) x).1 = x.1 + Pi.single k m := fun k m x ↦ by
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast]; exact hpow k n x
    · have h2 := hpow k n ((stepEquiv φ k ^ (-(n : ℤ))) x)
      rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero] at h2
      rw [Pi.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact h2.symm
  have hfst : ∀ z x, (B z x).1 = x.1 + z := fun z ↦ by
    have h2 : ∀ s : Finset ι, ∀ x, (B (∑ k ∈ s, Pi.single k (z k)) x).1 =
        x.1 + ∑ k ∈ s, Pi.single k (z k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        intro x
        have h3 : B 0 = 1 := map_one A
        simp [h3]
      | insert k s hk ih =>
        intro x
        rw [Finset.sum_insert hk, hadd, Equiv.Perm.mul_apply, hsingle, hzpow, ih, add_assoc]
        exact congrArg (x.1 + ·) (add_comm _ _)
    have h3 := h2 Finset.univ
    rwa [Finset.univ_sum_single] at h3
  refine ⟨fun z ↦ (B z (0, 1)).2, fun p k ↦ ?_⟩
  have h1 : B (p + Pi.single k 1) (0, 1) = stepEquiv φ k (B p (0, 1)) := by
    rw [add_comm, hadd, hsingle, zpow_one, Equiv.Perm.mul_apply]
  have h2 : (B (p + Pi.single k 1) (0, 1)).2 = (φ p k)⁻¹ * (B p (0, 1)).2 := by
    rw [h1]
    change (φ (B p (0, 1)).1 k)⁻¹ * _ = _
    rw [hfst, zero_add]
  change _ = (B p (0, 1)).2 / (B (p + Pi.single k 1) (0, 1)).2
  rw [h2, div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]

end LGT.FlatGradient
