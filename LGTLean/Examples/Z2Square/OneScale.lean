/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoxDualDecay
import LGTLean.Examples.Z2Square.ClassicalModel
import LGTLean.Net.OneScale

/-!
# The toric code in two fields: the influence of the boundary at one scale

The classical model of `LGTLean/Examples/Z2Square/ClassicalModel.lean` with the time step
`1/(m + 1)`, in a box with the radius `r` in space and `r` units of time around a plaquette or a
link. This is Lemma 17 of section 4.5 of `docs/conjectures/z2_phase_diagram.md`.

`LGT.Z2.exists_oscillation_le`: if the finite criterion holds for the pure gauge theory, that is, in
its phase with topological order, then for infinitely many `m`, for all `r ≥ 1` and all couplings
`s ≥ 0` of the second field, the mean of the plaquette or the link changes between free links and
fixed links in the boundary by at most
`3 (2r+2)³ s + 2 (2r+2)² e^{-2Jr} + 8 e^{-cr}`. The constant `c > 0` does not depend on `m`, `r`
and `s`. So the influence is small for a large `r` and then a small `s`.
-/

open Finset Filter LGT.Ising LGT.SpinClusters LGT.CubicCells

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

/-- The radii of the box: `r` in space and `r` units of time. -/
def scaleRadius (r m : ℕ) : Fin 3 → ℕ
  | 0 => r
  | 1 => r
  | 2 => r * (m + 1)

/-- The sides of the box around a cell. -/
def scaleSides (r m : ℕ) (j : Fin 3) : ℕ := 2 * scaleRadius r m j + 1

/-- The cells at the middle of the box. -/
def IsCentral (r m : ℕ) : BoxPlaq (scaleSides r m) ⊕ BoxLink (scaleSides r m) → Prop
  | .inl p => ∀ j, (p.val.1 j : ℕ) = scaleRadius r m j
  | .inr l => ∀ j, (l.val.1 j : ℕ) = scaleRadius r m j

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

/-- The dual of the couplings of the plaquettes. -/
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

theorem scaleRadius_pos {r : ℕ} (hr : 0 < r) (m : ℕ) (j : Fin 3) : 0 < scaleRadius r m j := by
  fin_cases j
  exacts [hr, hr, Nat.mul_pos hr m.succ_pos]

/-- The error of the inner links in units of the box. -/
theorem linkError_le {J s : ℝ} (hs : 0 ≤ s) {r : ℕ} (m : ℕ) :
    linkError (scaleSides r m) (scaleRadius r m 2) (Real.tanh (1 / ((m : ℝ) + 1) * s))
      (Real.exp (-(2 * (1 / ((m : ℝ) + 1) * J)))) ≤
        3 * (2 * r + 2) ^ 3 * s + 2 * (2 * r + 2) ^ 2 * Real.exp (-(2 * J * r)) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hd : 0 ≤ 1 / ((m : ℝ) + 1) * s := by positivity
  have hq : Real.exp (-(2 * (1 / ((m : ℝ) + 1) * J))) ^ (r * (m + 1)) =
      Real.exp (-(2 * J * r)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h2 : scaleSides r m 2 - 1 - scaleRadius r m 2 = r * (m + 1) := by
    change 2 * (r * (m + 1)) + 1 - 1 - r * (m + 1) = _
    omega
  have hcard : (Fintype.card (BoxLink (scaleSides r m)) : ℝ) ≤
      3 * (2 * r + 2) ^ 3 * (m + 1) := by
    have h3 : Fintype.card (BoxLink (scaleSides r m)) ≤
        Fintype.card (BoxVertex (scaleSides r m) × Fin 3) := Fintype.card_subtype_le _
    have h4 : Fintype.card (BoxVertex (scaleSides r m) × Fin 3) =
        (2 * r + 1 + 1) * (2 * r + 1 + 1) * (2 * (r * (m + 1)) + 1 + 1) * 3 := by
      rw [Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three]
      simp only [Fintype.card_fin]
      rfl
    have h5 : (Fintype.card (BoxLink (scaleSides r m)) : ℝ) ≤
        (2 * r + 1 + 1) * (2 * r + 1 + 1) * (2 * (r * (m + 1)) + 1 + 1) * 3 := by
      exact_mod_cast h3.trans h4.le
    refine h5.trans ?_
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h6 : (2 * (r * ((m : ℝ) + 1)) + 1 + 1) ≤ (2 * r + 2) * (m + 1) := by nlinarith
    calc _ ≤ (2 * (r : ℝ) + 1 + 1) * (2 * r + 1 + 1) * ((2 * r + 2) * (m + 1)) * 3 := by gcongr
      _ = _ := by ring
  have h3 : Real.tanh (1 / ((m : ℝ) + 1) * s) ≤ 1 / ((m : ℝ) + 1) * s := tanh_le_self hd
  have h4 : 0 ≤ Real.tanh (1 / ((m : ℝ) + 1) * s) := tanh_nonneg hd
  rw [linkError, h2, show scaleRadius r m 2 = r * (m + 1) from rfl, hq]
  refine add_le_add ?_ (le_of_eq ?_)
  · calc _ ≤ 3 * (2 * (r : ℝ) + 2) ^ 3 * (m + 1) * (1 / ((m : ℝ) + 1) * s) := by gcongr
      _ = _ := by field_simp
  · change (((2 * r + 1 + 1) * (2 * r + 1 + 1) : ℕ) : ℝ) * _ = _
    push_cast
    ring

/-- The finite criterion at the time step `1/(m + 1)`, for a box with the sides `M + 1` in space and
`R + 1` in time. -/
def IsGoodStep (κ β : ℝ) (M R m : ℕ) : Prop :=
  ∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))), Disjoint S (Ising.walls _) ∧
    ∃ x₀ ∈ S, exitWeight _ (stepPlane κ β m) S x₀ ≤ 1 / 2

theorem hasFiniteCriterion_iff {κ β : ℝ} :
    HasFiniteCriterion κ β ↔ ∃ M R : ℕ, ∃ᶠ m : ℕ in atTop, IsGoodStep κ β M R m := Iff.rfl

/-- **The influence of the boundary at one scale**, for every time step with the finite
criterion. -/
theorem oscillation_le {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 ≤ J) (M R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, IsGoodStep κ β M R m → ∀ r : ℕ, 0 < r →
      ∀ s : ℝ, 0 ≤ s → ∀ i, IsCentral r m i →
        oscillation (boxSet (scaleSides r m))
          (freeCoupling (scaleSides r m)
            (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
            (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (fixedCoupling (scaleSides r m)
            (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
            (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) i ≤
        3 * (2 * r + 2) ^ 3 * s + 2 * (2 * r + 2) ^ 2 * Real.exp (-(2 * J * r)) +
          8 * Real.exp (-(c * r)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℕ := M + R + 2 with hK
  have hK0 : (0 : ℝ) < K := by rw [hK]; positivity
  refine ⟨Real.log 2 / K, by positivity,
    fun m ⟨S, hS, x₀, hx₀, hexit⟩ r hr s hs i hi ↦ ?_⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  set tp := plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))) with htp
  set tl := linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s) with htl
  have hb : 0 < -(2 * β) := by linarith
  have hp : ∀ k, 0 < tp k := fun k ↦ by
    fin_cases k
    exacts [Real.exp_pos _, Real.exp_pos _, GroupElement.tanh_pos (by positivity)]
  have hp1 : ∀ k, tp k ≤ 1 := fun k ↦ (plaqCoupling_mem (by positivity) (by positivity) k).2
  have hl : ∀ i, 0 ≤ tl i := fun i ↦ (linkCoupling_mem (by positivity) (by positivity) i).1
  have hl1 : ∀ i, tl i ≤ 1 := fun i ↦ (linkCoupling_mem (by positivity) (by positivity) i).2
  have ha : ∀ i ≠ 2, tl i ≤ Real.tanh (1 / ((m : ℝ) + 1) * s) := fun i hi ↦ by
    fin_cases i
    exacts [le_rfl, le_rfl, (hi rfl).elim]
  have herr := linkError_le (J := J) hs (r := r) m
  have hexp0 := Real.exp_pos (-(Real.log 2 / K * r))
  have hmid : ∀ x : BoxVertex (scaleSides r m), (∀ j, (x j : ℕ) = scaleRadius r m j) →
      ∀ j, 0 < (x j : ℕ) ∧ (x j : ℕ) < scaleSides r m j := fun x hx j ↦ by
    have h1 := scaleRadius_pos hr m j
    rw [hx j, scaleSides]
    omega
  rcases i with p | i
  swap
  · have h1 := oscillation_link_le (fun k ↦ (hp k).le) hp1 hl hl1 ha (hmid _ hi)
    rw [hi 2] at h1
    exact (h1.trans herr).trans (le_add_of_nonneg_right (by positivity))
  -- a plaquette
  have hpb : ¬IsBoundaryPlaq p := fun h1 ↦ by
    have h2 := hmid _ hi p.val.2
    rcases h1 with h1 | h1 <;> omega
  have h1 := oscillation_plaq_le hp hp1 hl hl1 ha (hmid _ hi) hpb
  rw [hi 2] at h1
  refine h1.trans (add_le_add herr ?_)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (not_isBoundaryPlaq_iff.1 hpb).1
  have hyd : ∀ j, (((y j : ℕ) : ℤ) - scaleRadius r m j).natAbs ≤ 1 := fun j ↦ by
    have h2 := cubeAt_eq_some.1 hy j
    change ((p.val.1 j : ℕ) : ℤ) - unit p.val.2 j = _ at h2
    rw [hi j] at h2
    by_cases hj : j = p.val.2
    · rw [hj, unit, Pi.single_eq_same] at h2
      rw [hj]
      omega
    · rw [unit, Pi.single_eq_of_ne hj] at h2
      omega
  set k := (r - 1) / K with hk
  have hkr : k * K + 1 ≤ r := by
    have h2 : k * K ≤ r - 1 := Nat.div_mul_le_self (r - 1) K
    generalize k * K = q at h2 ⊢
    omega
  have hs1 := stepPlane_lt_one (a := κ) hβ m
  have h2 := mean_exterior_le dualDirection hs1 hS hx₀ hexit (ρ := scaleRadius r m)
    (fun _ ↦ rfl) (u := exteriorCoupling (scaleSides r m) tp p) (fun p' ↦ by
      unfold exteriorCoupling
      split_ifs
      · exact le_rfl
      · rw [htp, dual_plaqCoupling]
        exact stepPlane_nonneg hκ.le hβ.le m _) (fun p' ↦ by
      unfold exteriorCoupling
      split_ifs
      · exact stepPlane_nonneg hκ.le hβ.le m _
      · rw [htp, dual_plaqCoupling]) k y fun j ↦ by
      have h3 := hyd j
      have h4 : 1 + k * (sides (M + 1) ((R + 1) * (m + 1)) (dualDirection j) + 1) ≤
          scaleRadius r m j := by
        have h5 : 1 + k * (M + 1 + 1) ≤ r := by
          have : k * (M + 1 + 1) ≤ k * K := Nat.mul_le_mul_left _ (by omega)
          omega
        fin_cases j
        · exact h5
        · exact h5
        · change 1 + k * ((R + 1) * (m + 1) + 1) ≤ r * (m + 1)
          have h6 : k * ((R + 1) * (m + 1) + 1) ≤ k * K * (m + 1) := by
            rw [mul_assoc]
            refine Nat.mul_le_mul_left _ ?_
            rw [hK]
            nlinarith
          have h7 : (k * K + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right _ hkr
          nlinarith
      omega
  rw [hy]
  have h3 : ((1 : ℝ) / 2) ^ k ≤ 4 * Real.exp (-(Real.log 2 / K * r)) := by
    have h4 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have h5 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
      rw [two_mul, Real.exp_add, Real.exp_log two_pos]
      norm_num
    rw [h4, h5, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h6 : (r : ℝ) ≤ (k + 2) * K := by
      have h7 : r - 1 < (k + 1) * K := by
        rw [mul_comm]
        exact Nat.lt_mul_div_succ (r - 1) (by omega)
      have h8 : r ≤ (k + 2) * K := by
        have h9 : (k + 2) * K = (k + 1) * K + K := by ring
        rw [h9]
        generalize (k + 1) * K = q at h7 ⊢
        omega
      exact_mod_cast h8
    have h7 : (r : ℝ) / K ≤ k + 2 := (div_le_iff₀ hK0).2 h6
    have h8 : Real.log 2 / K * r = Real.log 2 * (r / K) := by ring
    rw [h8]
    nlinarith
  exact (mul_le_mul_of_nonneg_left (h2.trans h3) zero_le_two).trans (by linarith)

/-- **The influence of the boundary at one scale**, for infinitely many time steps. -/
theorem exists_oscillation_le {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 ≤ J)
    (h : HasFiniteCriterion κ β) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ m : ℕ in atTop, ∀ r : ℕ, 0 < r →
      ∀ s : ℝ, 0 ≤ s → ∀ i, IsCentral r m i →
        oscillation (boxSet (scaleSides r m))
          (freeCoupling (scaleSides r m)
            (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
            (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (fixedCoupling (scaleSides r m)
            (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
            (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) i ≤
        3 * (2 * r + 2) ^ 3 * s + 2 * (2 * r + 2) ^ 2 * Real.exp (-(2 * J * r)) +
          8 * Real.exp (-(c * r)) := by
  obtain ⟨M, R, hfreq⟩ := h
  obtain ⟨c, hc, h1⟩ := oscillation_le hκ hβ hJ M R
  exact ⟨c, hc, hfreq.mono h1⟩

end LGT.Z2

end
