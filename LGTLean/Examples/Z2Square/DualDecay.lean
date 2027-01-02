/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoxDualDecay
import LGTLean.Examples.Z2Square.ClassicalModel
import LGTLean.Net.PlaquetteSteps

/-!
# The toric code in two fields: the dual correlations decay, uniformly in the time step

The partition function of the toric code in two fields,
`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e`, is the limit `m → ∞` of that of a
classical model of spins `±1` on the links of a cubic lattice in space and time, with the time
step `1/(m + 1)`, couplings of the plaquettes (from `κ` and `b`) and of single links (from `J` and
`s`); see `LGTLean/Examples/Z2Square/ClassicalModel.lean`. Here this model is considered without
the couplings of the links, `b = -2β > 0`. Its closed plaquettes are the random clusters of the
dual Ising model. `LGT.Z2.IsGoodStep κ β M R m`: the finite criterion holds at the time step
`1/(m + 1)` for a box whose sides `M + 1` in space and `R + 1` in time do not depend on `m`. In
the phase with topological order this is true for some `M`, `R` and infinitely many `m`
(`LGT.Z2.hasFiniteCriterion_iff`).

For every such `m`, every sub-box of every box, and with `c = log 2 / (M + R + 2)`:

* `LGT.Z2.exterior_mean_le`: the correlation of a cube with the exterior of the sub-box is at most
  `2 e^{-c r}`, if the cube has at least `r` blocks between itself and the exterior in every
  direction;
* `LGT.Z2.cubes_mean_le`: without the bonds at the exterior the correlation of two cubes at the
  distance `d` in blocks is at most `4 e^{-c d}`.

A block has the side one in space and `m + 1` steps in time.

## Main definitions

* `LGT.Z2.IsGoodStep`, `LGT.Z2.dualRate`.
-/

open Finset Filter LGT.Ising LGT.SpinClusters LGT.CubicCells
open scoped symmDiff

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

/-- The finite criterion at the time step `1/(m + 1)`, for a box with the sides `M + 1` in space and
`R + 1` in time. -/
def IsGoodStep (κ β : ℝ) (M R m : ℕ) : Prop :=
  ∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))), Disjoint S (Ising.walls _) ∧
    ∃ x₀ ∈ S, exitWeight _ (stepPlane κ β m) S x₀ ≤ 1 / 2

/-- The finite criterion holds if and only if for some box, with sides `M + 1` and `R + 1`, there
are infinitely many time steps `1/(m + 1)` with `IsGoodStep κ β M R m`. -/
theorem hasFiniteCriterion_iff {κ β : ℝ} :
    HasFiniteCriterion κ β ↔ ∃ M R : ℕ, ∃ᶠ m : ℕ in atTop, IsGoodStep κ β M R m := Iff.rfl

/-- The directions of the dual model: the time is `none`. -/
def dualDirection : Fin 3 ≃ Option (Fin 2) where
  toFun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
  invFun
    | none => 2
    | some 0 => 0
    | some 1 => 1
  left_inv j := by fin_cases j <;> rfl
  right_inv i := by
    rcases i with - | i
    · rfl
    · fin_cases i <;> rfl

/-- If `t` is the coupling of a plaquette at the time step `1/(m + 1)`, the dual coupling
`(1 - t)/(1 + t)` is that of the dual Ising model, `stepPlane κ β m`. -/
theorem dual_plaqCoupling (κ β : ℝ) (m : ℕ) (k : Fin 3) :
    (1 - plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))) k) /
      (1 + plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))) k) =
        stepPlane κ β m (dualDirection k) := by
  have h1 : κ / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) * κ := by ring
  have h2 : -(2 * β) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) * (-(2 * β)) := by ring
  fin_cases k
  · change _ = spaceCoupling (κ / ((m : ℝ) + 1))
    rw [h1]
    rfl
  · change _ = spaceCoupling (κ / ((m : ℝ) + 1))
    rw [h1]
    rfl
  · change _ = timeCoupling (-(2 * β) / ((m : ℝ) + 1))
    rw [h2]
    rfl

/-- The same for the probabilities `q = 2t/(1 + t)` of the random clusters, for `κ ≥ 0`, `β ≤ 0`:
`1 - q` is the coupling of the dual Ising model. -/
theorem one_sub_couplingProb_plaq (κ β : ℝ) (hκ : 0 ≤ κ) (hβ : β ≤ 0) (m : ℕ) (k : Fin 3) :
    1 - 2 * plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))) k /
      (1 + plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))) k) =
        stepPlane κ β m (dualDirection k) := by
  have h1 := (plaqCoupling_mem (κ := 1 / ((m : ℝ) + 1) * κ)
    (b := 1 / ((m : ℝ) + 1) * (-(2 * β))) (by positivity)
      (mul_nonneg (by positivity) (by linarith)) k).1
  rw [← dual_plaqCoupling]
  generalize plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))) k = x at h1 ⊢
  have h2 : 1 + x ≠ 0 := by linarith
  field_simp
  ring

/-- The rate of the decay per block. -/
def dualRate (M R : ℕ) : ℝ := Real.log 2 / (M + R + 2 : ℕ)

/-- The rate `log 2 / (M + R + 2)` is positive. -/
theorem dualRate_pos (M R : ℕ) : 0 < dualRate M R :=
  div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.2 (Nat.succ_pos _))

/-- `(1/2)^⌊r/(M + R + 2)⌋ ≤ 2 e^{-c r}` with `c = log 2 / (M + R + 2)`. -/
theorem half_pow_le (M R r : ℕ) :
    ((1 : ℝ) / 2) ^ (r / (M + R + 2)) ≤ 2 * Real.exp (-(dualRate M R * r)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℕ := M + R + 2 with hK
  set k := r / K with hk
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.succ_pos _)
  have h4 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have h6 : (r : ℝ) / K ≤ k + 1 := (div_le_iff₀ hK0).2 (by
    have h7 : r < K * (k + 1) := Nat.lt_mul_div_succ r (Nat.succ_pos _)
    rw [mul_comm]
    exact_mod_cast h7.le)
  calc ((1 : ℝ) / 2) ^ k = Real.exp (k * -Real.log 2) := by rw [h4, Real.exp_natCast_mul]
    _ ≤ Real.exp (Real.log 2 + -(dualRate M R * r)) := by
      refine Real.exp_le_exp.2 ?_
      have h8 : dualRate M R * r = Real.log 2 * (r / K) := by rw [dualRate]; ring
      rw [h8]
      nlinarith
    _ = _ := by rw [Real.exp_add, Real.exp_log two_pos]

/-- `⌊r/(M + R + 2)⌋` translations by a side of the box of the finite criterion, plus one, fit into
`r` blocks in every direction. -/
theorem steps_le (M R m r : ℕ) (j : Fin 3) :
    r / (M + R + 2) * (sides (M + 1) ((R + 1) * (m + 1)) (dualDirection j) + 1) ≤
      blockSide 2 (m + 1) j * r := by
  have h1 : r / (M + R + 2) * (M + R + 2) ≤ r := Nat.div_mul_le_self _ _
  set k := r / (M + R + 2)
  have h2 : k * (M + 1 + 1) ≤ 1 * r := by
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ (by omega)).trans h1
  fin_cases j
  · exact h2
  · exact h2
  · change k * ((R + 1) * (m + 1) + 1) ≤ (m + 1) * r
    calc k * ((R + 1) * (m + 1) + 1) ≤ k * ((M + R + 2) * (m + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (M * (m + 1)), Nat.zero_le m])
      _ = k * (M + R + 2) * (m + 1) := by ring
      _ ≤ r * (m + 1) := Nat.mul_le_mul_right _ h1
      _ = _ := mul_comm _ _

variable {n lo hi : Fin 3 → ℕ} {κ β : ℝ} {M R m : ℕ}

/-- For `x ≠ y` the mean of the product of the spins at `x` and `y`, where a plaquette couples the
set of its two cubes, is the mean in the Ising model whose bonds join the two cubes of each
plaquette. Here `x` and `y` are cubes or the exterior of the sub-box. -/
theorem coupledMean_subEnds {t : BoxPlaq n → ℝ} (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j)
    (ht : ∀ p, t p ≠ 0 → p ∈ plaqSet n lo hi) {x y : Option (BoxCube n)} (hxy : x ≠ y) :
    coupledMean (subEnds lo hi) t (spin {x, y}) =
      Ising.mean (fun p ↦ collapse lo hi (plaqSrc p)) (fun p ↦ collapse lo hi (plaqDst p)) t
        fun s ↦ spin {x} s * spin {y} s := by
  have key : ∀ a b : Option (BoxCube n), a ≠ b → ({a} ∆ {b} : Finset _) = {a, b} := fun a b hab ↦ by
    ext v
    simp only [mem_symmDiff, mem_singleton, mem_insert]
    constructor
    · rintro (h | h)
      exacts [.inl h.1, .inr h.1]
    · rintro (rfl | rfl)
      exacts [.inl ⟨rfl, hab⟩, .inr ⟨rfl, hab.symm⟩]
  have h1 : (fun s : Option (BoxCube n) → ℤˣ ↦ spin {x} s * spin {y} s) = spin {x, y} :=
    funext fun s ↦ by rw [spin_mul_spin, key x y hxy]
  rw [h1]
  refine coupledMean_congr_sets (fun p hp ↦ ?_) _
  rw [key _ _ (collapse_ne hlo hn (mem_plaqSet.1 (ht p hp)))]
  ext v
  simp [subEnds, bondEnds]

/-- **The influence of the exterior of a sub-box decays**, uniformly in the time step. `q` are the
probabilities of the plaquettes, for the model `1 - q p = stepPlane κ β m`
(`LGT.Z2.one_sub_couplingProb_plaq`). -/
theorem exterior_mean_le (hκ : 0 ≤ κ) (hβ : β < 0) (hm : IsGoodStep κ β M R m)
    (hn : ∀ j, hi j ≤ n j) {q : BoxPlaq n → ℝ} (hq1 : ∀ p, q p ≤ 1)
    (hq : ∀ p, 1 - q p ≤ stepPlane κ β m (dualDirection p.val.2)) (c : BoxCube n) (r : ℕ)
    (hc : ∀ j, lo j + blockSide 2 (m + 1) j * r ≤ c j ∧
      (c j : ℕ) + blockSide 2 (m + 1) j * r < hi j) :
    coupledMean (subEnds lo hi) (CubicCells.dualCoupling q (plaqSet n lo hi))
      (spin {none, some c}) ≤ 2 * Real.exp (-(dualRate M R * r)) := by
  obtain ⟨S, hS, x₀, hx₀, hexit⟩ := hm
  have h0 := stepPlane_nonneg hκ hβ.le m
  rw [pair_comm, coupledMean_subEnds (fun j ↦ by have := hc j; omega) hn (fun p hp ↦ by
    by_contra h
    exact hp (ite_eq_right h)) (Option.some_ne_none c)]
  refine (mean_exterior_le dualDirection h0 (stepPlane_lt_one hβ m) hS hx₀ hexit
    (fun p ↦ ?_) (fun p ↦ ?_) (steps_le M R m r) c hn hc).trans (half_pow_le M R r)
  · unfold CubicCells.dualCoupling
    split_ifs
    exacts [sub_nonneg.2 (hq1 p), le_rfl]
  · unfold CubicCells.dualCoupling
    split_ifs
    exacts [hq p, h0 _]

/-- **The correlations of the cubes of a sub-box decay**, uniformly in the time step. -/
theorem cubes_mean_le (hκ : 0 ≤ κ) (hβ : β < 0) (hm : IsGoodStep κ β M R m)
    (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j) {q : BoxPlaq n → ℝ} (hq1 : ∀ p, q p ≤ 1)
    (hq : ∀ p, 1 - q p ≤ stepPlane κ β m (dualDirection p.val.2)) {c c' : BoxCube n}
    (hcc : c ≠ c') :
    coupledMean (subEnds lo hi) (CubicCells.dualCoupling q (innerPlaqs n lo hi))
      (spin {some c, some c'}) ≤ 4 * Real.exp (-(dualRate M R *
        blockDist (cubeBlock 2 (m + 1) c) (cubeBlock 2 (m + 1) c'))) := by
  obtain ⟨S, hS, x₀, hx₀, hexit⟩ := hm
  have h0 := stepPlane_nonneg hκ hβ.le m
  -- the distance in blocks
  let D : ℕ := univ.sup fun j : Fin 3 ↦
    (((cubeBlock 2 (m + 1) c' j : ℕ) : ℤ) - (cubeBlock 2 (m + 1) c j : ℕ)).natAbs
  have hD : blockDist (cubeBlock 2 (m + 1) c) (cubeBlock 2 (m + 1) c') ≤ D := by
    refine (dist_pi_le_iff (Nat.cast_nonneg _)).2 fun j ↦ ?_
    have h1 : (((cubeBlock 2 (m + 1) c' j : ℕ) : ℤ) - (cubeBlock 2 (m + 1) c j : ℕ)).natAbs ≤ D :=
      le_sup (f := fun j : Fin 3 ↦ (((cubeBlock 2 (m + 1) c' j : ℕ) : ℤ) -
        (cubeBlock 2 (m + 1) c j : ℕ)).natAbs) (mem_univ j)
    rw [dist_comm, Real.dist_eq]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 h1)
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  have hj : ∃ j, blockSide 2 (m + 1) j * (D - 1) < (((c' j : ℕ) : ℤ) - c j).natAbs := by
    rcases Nat.eq_zero_or_pos (D - 1) with h1 | h1
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hcc
      refine ⟨j, ?_⟩
      have h2 : (c j : ℕ) ≠ c' j := fun h ↦ hj (Fin.ext h)
      rw [h1, mul_zero]
      omega
    · obtain ⟨j, -, h2⟩ := exists_mem_eq_sup univ univ_nonempty fun j : Fin 3 ↦
        (((cubeBlock 2 (m + 1) c' j : ℕ) : ℤ) - (cubeBlock 2 (m + 1) c j : ℕ)).natAbs
      refine ⟨j, ?_⟩
      have h3 : D = ((((c' j : ℕ) / blockSide 2 (m + 1) j : ℕ) : ℤ) -
        ((c j : ℕ) / blockSide 2 (m + 1) j : ℕ)).natAbs := h2
      have hb := blockSide_pos (τ := 2) m.succ_pos j
      set b := blockSide 2 (m + 1) j
      have h4 := Nat.div_add_mod (c j : ℕ) b
      have h5 := Nat.div_add_mod (c' j : ℕ) b
      have h6 := Nat.mod_lt (c j : ℕ) hb
      have h7 := Nat.mod_lt (c' j : ℕ) hb
      set u := (c j : ℕ) / b
      set u' := (c' j : ℕ) / b
      rcases le_total u u' with h8 | h8
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h8
        have h9 : D = e := by omega
        have h10 : b * u' = b * u + (b * (e - 1) + b) := by
          rw [he, mul_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [h9]
        omega
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h8
        have h9 : D = e := by omega
        have h10 : b * u = b * u' + (b * (e - 1) + b) := by
          rw [he, mul_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [h9]
        omega
  have hmem : ∀ p, CubicCells.dualCoupling q (innerPlaqs n lo hi) p ≠ 0 → p ∈ innerPlaqs n lo hi :=
    fun p hp ↦ by
      by_contra h
      exact hp (ite_eq_right h)
  have hsub : ∀ p ∈ innerPlaqs n lo hi, p ∈ plaqSet n lo hi ∧ none ∉ subEnds lo hi p :=
    fun p hp ↦ by simpa [innerPlaqs] using hp
  rw [coupledMean_subEnds hlo hn (fun p hp ↦ (hsub p (hmem p hp)).1) fun h ↦
    hcc (Option.some.inj h)]
  refine (mean_cubes_le dualDirection h0 (stepPlane_lt_one hβ m) hS hx₀ hexit
    (fun p ↦ ?_) (fun p ↦ ?_) (fun p hp ↦ ?_) (steps_le M R m (D - 1)) hj).trans
      ((half_pow_le M R (D - 1)).trans ?_)
  · unfold CubicCells.dualCoupling
    split_ifs
    exacts [sub_nonneg.2 (hq1 p), le_rfl]
  · unfold CubicCells.dualCoupling
    split_ifs
    exacts [hq p, h0 _]
  · have h1 := (hsub p (hmem p hp)).2
    simp only [subEnds, bondEnds, mem_insert, mem_singleton, not_or] at h1
    exact ⟨Ne.symm h1.1, Ne.symm h1.2⟩
  · have h1 : dualRate M R ≤ Real.log 2 := by
      refine div_le_self (Real.log_pos one_lt_two).le ?_
      exact_mod_cast (show 1 ≤ M + R + 2 by omega)
    have h2 : (D : ℝ) ≤ ((D - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show D ≤ D - 1 + 1 by omega)
    have h3 := dualRate_pos M R
    calc 2 * Real.exp (-(dualRate M R * (D - 1 : ℕ)))
        ≤ 2 * Real.exp (Real.log 2 + -(dualRate M R *
          blockDist (cubeBlock 2 (m + 1) c) (cubeBlock 2 (m + 1) c'))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
          nlinarith [mul_le_mul_of_nonneg_left (hD.trans h2) h3.le]
      _ = _ := by
          rw [Real.exp_add, Real.exp_log two_pos]
          ring

end LGT.Z2

end
