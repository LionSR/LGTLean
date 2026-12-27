/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianInsertionDecay
import LGTLean.Examples.AbelianLocalOperators

/-!
# Local operators do not distinguish the levels, for every finite abelian group in two fields
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement PottsTrace

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### Two operators at the times `0` and `L` -/

/-- The product with two operators. -/
theorem insProduct_two {N : ℕ} (hN : 0 < N) (u₁ u₂ : TorusLink L L → Dual G)
    (f₁ f₂ : TorusLink L L → G) (S : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) :
    insProduct (Pi.mulSingle 0 u₁ * Pi.mulSingle N u₂) (Pi.mulSingle 0 f₁ * Pi.mulSingle N f₂) S
      (2 * N - 1) = insMatrix u₁ f₁ * S ^ N * (insMatrix u₂ f₂ * S ^ N) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [insProduct, show 2 * (r + 1) - 1 + 1 = (r + 1) + (r + 1) by omega, List.range_add,
    List.map_append, List.prod_append, List.map_map]
  have h1 : ((List.range (r + 1)).map fun i ↦ insMatrix
      ((Pi.mulSingle 0 u₁ * Pi.mulSingle (r + 1) u₂ : ℕ → TorusLink L L → Dual G) i)
      ((Pi.mulSingle 0 f₁ * Pi.mulSingle (r + 1) f₂ : ℕ → TorusLink L L → G) i) * S) =
        (List.range (r + 1)).map fun i ↦ if i = 0 then insMatrix u₁ f₁ * S else S := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.1 hi
    have h2 : i ≠ r + 1 := by omega
    by_cases h : i = 0
    · subst h
      simp [Pi.mul_apply]
    · rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h,
        Pi.mulSingle_eq_of_ne h2, Pi.mulSingle_eq_of_ne h2, one_mul, one_mul, insMatrix_one,
        Matrix.one_mul, ite_eq_right h]
  have h3 : ((fun i ↦ insMatrix
      ((Pi.mulSingle 0 u₁ * Pi.mulSingle (r + 1) u₂ : ℕ → TorusLink L L → Dual G) i)
      ((Pi.mulSingle 0 f₁ * Pi.mulSingle (r + 1) f₂ : ℕ → TorusLink L L → G) i) * S) ∘
        fun x ↦ r + 1 + x) = fun i ↦ if i = 0 then insMatrix u₂ f₂ * S else S := by
    funext i
    have h2 : r + 1 + i ≠ 0 := by omega
    rw [Function.comp_apply, Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne h2,
      Pi.mulSingle_eq_of_ne h2, one_mul, one_mul]
    by_cases h : i = 0
    · subst h
      simp
    · have h4 : r + 1 + i ≠ r + 1 := by omega
      rw [Pi.mulSingle_eq_of_ne h4, Pi.mulSingle_eq_of_ne h4, insMatrix_one, Matrix.one_mul,
        ite_eq_right h]
  rw [h1, h3, Ising.prod_range_first, Ising.prod_range_first]

variable (G L) in
/-- The operator `e^{L X}`, `-X` the Hamiltonian up to a constant, with complex entries. -/
def expC (a b J h : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  (NormedSpace.exp ((L : ℝ) • fieldMatrix G L a b J h)).map ((↑) : ℝ → ℂ)

/-- **The mean of two operators** at the times `0` and `L` of a cycle of the length `2 L`. -/
def twoPoint (a b J h : ℝ) (A A' : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) : ℂ :=
  (A * expC G L a b J h * (A' * expC G L a b J h)).trace /
    (expC G L a b J h * expC G L a b J h).trace

theorem trace_expC_mul (a b J h : ℝ) : (expC G L a b J h * expC G L a b J h).trace =
    ((NormedSpace.exp ((2 * L : ℝ) • fieldMatrix G L a b J h)).trace : ℂ) := by
  have h1 : NormedSpace.exp ((2 * L : ℝ) • fieldMatrix G L a b J h) =
      NormedSpace.exp ((L : ℝ) • fieldMatrix G L a b J h) *
        NormedSpace.exp ((L : ℝ) • fieldMatrix G L a b J h) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
  rw [h1, ← trace_map_ofReal]
  congr 1
  ext i j
  simp [expC, Matrix.mul_apply]

/-- **Two local operators decouple**, for the Hamiltonian. -/
theorem exists_twoPoint_ins {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b) (hJ : 0 < J)
    (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, ∀ v : ZMod L × ZMod L,
        ∀ (u₁ u₂ : TorusLink L L → Dual G) (f₁ f₂ : TorusLink L L → G),
        (∀ e, u₁ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, u₂ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, f₁ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        (∀ e, f₂ e ≠ 1 → IsNearLink v (L / 10 - 2) e) →
        ‖twoPoint a b J h (insMatrix u₁ f₁) (insMatrix u₂ f₂) -
          twoPoint a b J h (insMatrix u₁ f₁) 1 * twoPoint a b J h 1 (insMatrix u₂ f₂)‖ ≤
            Real.exp (-(c * L)) := by
  obtain ⟨h₀, c, hh₀, hc, L₀, key⟩ := exists_decoupling H ha' hb hJ hκ
  refine ⟨h₀, c, hh₀, hc, L₀, fun L _ hL a ha h hh v u₁ u₂ f₁ f₂ hu₁ hu₂ hf₁ hf₂ ↦ ?_⟩
  set M := fieldMatrix G L a b J h with hM
  let S : ℕ → Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ := fun m ↦
    stepC G L (a / ((m : ℝ) + 1)) (b / ((m : ℝ) + 1)) (J / ((m : ℝ) + 1)) (h / ((m : ℝ) + 1))
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  -- the powers of a step
  have hlim : Tendsto (fun m : ℕ ↦ S m ^ (L * (m + 1))) atTop (𝓝 (expC G L a b J h)) := by
    have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix G L (t * a) (t * b) (t * J) (t * h))
      (by simp only [zero_mul, stepMatrix_zero]) (hasDerivAt_stepMatrix' a b J h) L
    have h2 : Continuous fun A : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ ↦
        A.map ((↑) : ℝ → ℂ) := continuous_id.matrix_map Complex.continuous_ofReal
    refine ((h2.tendsto _).comp h1).congr fun m ↦ ?_
    have h3 : ∀ (A : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ) (k : ℕ),
        (A ^ k).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) ^ k := fun A k ↦
      map_pow (Complex.ofRealHom.mapMatrix :
        Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ →+* _) A k
    simp only [Function.comp_apply, h3, inv_mul_eq_div]
    rfl
  have hZ : (expC G L a b J h * expC G L a b J h).trace ≠ 0 := by
    rw [trace_expC_mul]
    exact Complex.ofReal_ne_zero.2 (((isHermitian_fieldMatrix (G := G) (L := L) a b J h).smul
      (IsSelfAdjoint.all (2 * L : ℝ))).trace_exp_pos.ne')
  have htwo : ∀ A A' : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ,
      Tendsto (fun m : ℕ ↦ (A * S m ^ (L * (m + 1)) * (A' * S m ^ (L * (m + 1)))).trace /
        (S m ^ (L * (m + 1)) * S m ^ (L * (m + 1))).trace) atTop
          (𝓝 (twoPoint a b J h A A')) := fun A A' ↦ by
    have h1 : Continuous fun E : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ ↦
        (A * E * (A' * E)).trace := by fun_prop
    have h2 : Continuous fun E : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ ↦
        (E * E).trace := by fun_prop
    exact ((h1.tendsto _).comp hlim).div ((h2.tendsto _).comp hlim) hZ
  refine le_of_tendsto_of_frequently (((htwo (insMatrix u₁ f₁) (insMatrix u₂ f₂)).sub
    ((htwo (insMatrix u₁ f₁) 1).mul (htwo 1 (insMatrix u₂ f₂)))).norm)
    ((key L hL).mono fun m hm ↦ ?_)
  have h1 := hm a ha h hh v u₁ u₂ f₁ f₂ hu₁ hu₂ hf₁ hf₂
  have hN : 0 < L * (m + 1) := by positivity
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- the traces as means
  have htr : ∀ (u₁ u₂ : TorusLink L L → Dual G) (f₁ f₂ : TorusLink L L → G),
      (insMatrix u₁ f₁ * S m ^ (L * (m + 1)) * (insMatrix u₂ f₂ * S m ^ (L * (m + 1)))).trace /
        (S m ^ (L * (m + 1)) * S m ^ (L * (m + 1))).trace =
      GroupClusters.cmean (CubicCells.torusFactor (Z2.timeSides L (2 * L * (m + 1) - 1))
        (Additive G)) (torusProb (Fintype.card G) a b J h ((m : ℝ) + 1))
          (GroupClusters.ins (CubicCells.torusHom _ (Additive G))
            (shiftCond (Pi.mulSingle 0 f₁ * Pi.mulSingle (L * (m + 1)) f₂))
            (pathChar L _ (Pi.mulSingle 0 u₁ * Pi.mulSingle (L * (m + 1)) u₂))) :=
    fun u₁ u₂ f₁ f₂ ↦ by
      have hn : 0 < 2 * L * (m + 1) - 1 := by rw [mul_assoc]; omega
      rw [← trace_insertions hn ha.1 hb hJ hh.1 hr, mul_assoc 2 L, insProduct_two hN,
        show 2 * (L * (m + 1)) - 1 + 1 = L * (m + 1) + L * (m + 1) by omega, pow_add]
  have e1 := htr u₁ u₂ f₁ f₂
  have e2 := htr u₁ 1 f₁ 1
  have e3 := htr 1 u₂ 1 f₂
  have g1 : ∀ {A : Type} [Monoid A] (i : ℕ) (x : A),
      (Pi.mulSingle 0 x * Pi.mulSingle i 1 : ℕ → A) = Pi.mulSingle 0 x := fun i x ↦ by simp
  have g2 : ∀ {A : Type} [Monoid A] (i : ℕ) (x : A),
      (Pi.mulSingle 0 1 * Pi.mulSingle i x : ℕ → A) = Pi.mulSingle i x := fun i x ↦ by simp
  rw [insMatrix_one, g1, g1] at e2
  rw [insMatrix_one, g2, g2] at e3
  rw [e1, e2, e3]
  exact h1

end LGT.AbelianFields

end
