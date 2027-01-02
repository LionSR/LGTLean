/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EvenCount
import LGTLean.Examples.IsingBoundary.PhysicalGap
import LGTLean.Examples.Z2Square.Winding.GaugeTower

/-!
# An observable lower bound on the number of physical excitations

The counting inequality of EvenCount is stated here in terms of
orthonormal link states with trivial winding. The right boundary
of the energy interval is included, the ground energy is excluded.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b k g : ℝ} {m J : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

theorem tower_of_real (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {v : Fin m → 𝕌 → ℝ} {e : Fin m → ℝ}
    (h : IsEvenResolution a b v e) (hk : k + 1 ≤
      ((univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j)).card : ℝ)) :
    HasSectorTower L a b 1 k g := by
  let S := univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j ∧ e j < (𝕄).eigenvalues i)
  have hc : k ≤ S.card := by
    have hc' : (univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j)).card ≤ S.card + 1 := by
      let T := univ.filter (fun j ↦ (𝕄).eigenvalues i ≤ e j)
      have hs : univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j) ⊆ S ∪ T := by
        intro j hj
        rcases lt_or_ge (e j) ((𝕄).eigenvalues i) with hlt | hge
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2, hlt⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hge⟩)
      exact (card_le_card hs).trans ((card_union_le S T).trans
        (Nat.add_le_add_left (h.top_card_le hb hi) _))
    apply le_of_add_le_add_right (a := (1 : ℝ))
    exact hk.trans (by exact_mod_cast hc')
  let j : Fin S.card → Fin m := fun t ↦ S.equivFin.symm t
  have hj : Function.Injective j := Subtype.val_injective.comp S.equivFin.symm.injective
  let w (t) : EuclideanSpace ℂ (𝕌) := WithLp.toLp 2 fun U ↦ (v (j t) U : ℂ)
  have ho : Orthonormal ℂ w := by
    refine orthonormal_iff_ite.mpr fun t r ↦ ?_
    have he := congrArg (fun z : ℝ ↦ (z : ℂ)) (h.orthogonal (j t) (j r))
    simp only [hj.eq_iff] at he
    push_cast at he
    rw [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero] at he
    rw [PiLp.inner_apply, ← he]
    exact sum_congr rfl fun U _ ↦ by
      rw [RCLike.inner_apply, mul_comm]
      exact congrArg (· * (v (j r) U : ℂ)) (Complex.conj_ofReal (v (j t) U))
  refine hasSectorTower_of_even (i := i) hb ?_ (e := fun t ↦ -(e (j t))) hc ho ?_
  · simpa only [sectorEigenvalue, sign_trivial] using hi
  intro t
  obtain ⟨hl, hu⟩ := (mem_filter.mp (S.equivFin.symm t).property).2
  change (𝕄).eigenvalues i - g ≤ e (j t) at hl
  change e (j t) < (𝕄).eigenvalues i at hu
  simp only [sectorEigenvalue, sign_trivial]
  refine ⟨fun U ↦ by simp only [w, h.even],
    neg_lt_neg hu, by linarith only [hl], ?_⟩
  apply WithLp.ofLp_injective 2
  change (-((periodicMatrix L a b).map ((↑) : ℝ → ℂ))) *ᵥ (w t).ofLp =
    ((-e (j t) : ℝ) : ℂ) • (w t).ofLp
  rw [Matrix.neg_mulVec, Complex.ofReal_neg, neg_smul]
  congr 1
  funext U
  have hh := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (h.eigen (j t)) U)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hh
  push_cast at hh
  exact hh

/-- A non-asymptotic lower bound using an arbitrary two-time spin
correlation K. If S is the row sum of the equal-time two-point
function, the number of physical levels in (E,E+g] is at least
L² (K² − exp(−gJ))/S − 1. -/
theorem hasSectorTower_of_pair (ha : 0 ≤ a) (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (p q : 𝕍)
    (hk : (k + 1) * (∑ y, groundPair L a b i 0 y) ≤
      (L : ℝ) ^ 2 * (groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 - Real.exp (-(g * J)))) :
    HasSectorTower L a b 1 k g := by
  obtain ⟨m, v, e, h⟩ := exists_even_resolution (L := L) a b
  have hs : 0 < ∑ y, groundPair L a b i 0 y := by
    refine sum_pos' (fun y _ ↦ groundPair_nonneg ha hb hi 0 y) ⟨0, mem_univ _, ?_⟩
    rw [groundPair_self]
    exact one_pos
  exact tower_of_real hb hi h ((mul_le_mul_iff_left₀ hs).mp
    (hk.trans (h.count_pair ha hb hi hJ g p q)))

end LGT.Z2
