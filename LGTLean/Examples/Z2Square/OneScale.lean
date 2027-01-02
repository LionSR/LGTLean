/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.DualDecay
import LGTLean.Net.OneScale
import LGTLean.Net.ShellScales

/-!
# The influence of the boundary of a box on a cell in its middle

The partition function of the toric code in two fields,
`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e` with `b = -2β > 0`, is the limit `m → ∞`
of that of a classical model of spins `±1` on the links of a cubic lattice in space and time, with
the time step `1/(m + 1)` and couplings of plaquettes and of single links; see
`LGTLean/Examples/Z2Square/ClassicalModel.lean`. Consider it in a box whose middle has `r` blocks
on each side, where a block has the side one in space and `m + 1` steps in time. The boundary
links are either free or fixed to `+1`. For a plaquette or a link with its corner in the middle
let the oscillation be the change of its mean between the two boundary conditions, with its own
coupling removed (`LGT.SpinClusters.oscillation`).

Suppose that the correlations of the dual model of the plaquettes decay, in the sense that the
finite criterion holds at this time step for a space-time box with sides `M + 1` and `R + 1`
(`LGT.Z2.IsGoodStep`). Then for all `r ≥ 1` and `s ≥ 0` the oscillation is at most

`3 (2r+1)³ s + (1 + e^{2J}) (2r+1)² e^{-2Jr} + 8 e^{-cr}`, `c = log 2 / (M + R + 2)`.

For `J > 0` it is therefore at most `C (s r³ + r³ e^{-c' r})` with `C` and `c' > 0` independent of
`κ`, `m`, `r` and `s`: it is small if `r` is large and `s` is small depending on `r`. This is
Lemma 17 of section 4.5 of `docs/conjectures/z2_phase_diagram.md`.

## Main results

* `LGT.Z2.oscillation_le`, `LGT.Z2.exists_oscillation_le_pow`: the two bounds.
-/

open Finset Filter LGT.Ising LGT.SpinClusters LGT.CubicCells

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

/-- The sides of the box with `r` blocks to each side of its middle. -/
def scaleSides (r m : ℕ) (j : Fin 3) : ℕ := 2 * (blockSide 2 (m + 1) j * r)

/-- The contribution of the couplings of single links to the oscillation is at most
`3 (2r+1)³ s + (1 + e^{2J}) (2r+1)² e^{-2Jr}`, uniformly in the time step. -/
theorem linkError_le {J s : ℝ} (hJ : 0 ≤ J) (hs : 0 ≤ s) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    linkError (scaleSides r m) ((m + 1) * r) (Real.tanh (1 / ((m : ℝ) + 1) * s))
      (Real.exp (-(2 * (1 / ((m : ℝ) + 1) * J)))) ≤
        3 * (2 * r + 1) ^ 3 * s +
          (1 + Real.exp (2 * J)) * (2 * r + 1) ^ 2 * Real.exp (-(2 * J * r)) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hd : 0 ≤ 1 / ((m : ℝ) + 1) * s := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set q := Real.exp (-(2 * (1 / ((m : ℝ) + 1) * J))) with hqd
  have hq : q ^ ((m + 1) * r) = Real.exp (-(2 * J * r)) := by
    rw [hqd, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hrm : 1 ≤ (m + 1) * r := Nat.mul_pos m.succ_pos hr
  have h2 : scaleSides r m 2 - 1 - (m + 1) * r = (m + 1) * r - 1 := by
    change 2 * ((m + 1) * r) - 1 - (m + 1) * r = _
    omega
  have hq' : q ^ ((m + 1) * r - 1) ≤ Real.exp (2 * J) * Real.exp (-(2 * J * r)) := by
    rw [← hq]
    have h3 : q * Real.exp (2 * J) ≥ 1 := by
      rw [hqd, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 : 1 / ((m : ℝ) + 1) * J ≤ J :=
        mul_le_of_le_one_left hJ ((div_le_one hm).2 (by linarith))
      linarith
    calc q ^ ((m + 1) * r - 1) ≤ q ^ ((m + 1) * r - 1) * (q * Real.exp (2 * J)) :=
          le_mul_of_one_le_right (pow_nonneg (Real.exp_pos _).le _) h3
      _ = Real.exp (2 * J) * q ^ ((m + 1) * r - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hrm]
  have hcard : (Fintype.card (BoxLink (scaleSides r m)) : ℝ) ≤
      3 * (2 * r + 1) ^ 3 * (m + 1) := by
    have h3 : Fintype.card (BoxLink (scaleSides r m)) ≤
        Fintype.card (BoxVertex (scaleSides r m) × Fin 3) := Fintype.card_subtype_le _
    have h4 : Fintype.card (BoxVertex (scaleSides r m) × Fin 3) =
        (2 * (1 * r) + 1) * (2 * (1 * r) + 1) * (2 * ((m + 1) * r) + 1) * 3 := by
      rw [Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three]
      simp only [Fintype.card_fin]
      rfl
    have h5 : (Fintype.card (BoxLink (scaleSides r m)) : ℝ) ≤
        (2 * (1 * r) + 1) * (2 * (1 * r) + 1) * (2 * ((m + 1) * r) + 1) * 3 := by
      exact_mod_cast h3.trans h4.le
    rw [one_mul] at h5
    refine h5.trans ?_
    have h6 : 2 * (((m : ℝ) + 1) * r) + 1 ≤ (2 * r + 1) * (m + 1) := by nlinarith
    calc _ ≤ (2 * (r : ℝ) + 1) * (2 * r + 1) * ((2 * r + 1) * (m + 1)) * 3 := by gcongr
      _ = _ := by ring
  have h3 : Real.tanh (1 / ((m : ℝ) + 1) * s) ≤ 1 / ((m : ℝ) + 1) * s := tanh_le_self hd
  have h4 : 0 ≤ Real.tanh (1 / ((m : ℝ) + 1) * s) := tanh_nonneg hd
  rw [linkError, h2, hq]
  refine add_le_add ?_ ?_
  · calc _ ≤ 3 * (2 * (r : ℝ) + 1) ^ 3 * (m + 1) * (1 / ((m : ℝ) + 1) * s) := by gcongr
      _ = _ := by field_simp
  · change (((2 * (1 * r) + 1) * (2 * (1 * r) + 1) : ℕ) : ℝ) * _ ≤ _
    rw [one_mul]
    push_cast
    calc _ ≤ (2 * (r : ℝ) + 1) * (2 * r + 1) *
          (Real.exp (-(2 * J * r)) + Real.exp (2 * J) * Real.exp (-(2 * J * r))) := by gcongr
      _ = _ := by ring

/-- If the lower corner of a box is the origin, no cube is identified with the exterior. -/
theorem collapse_zero {n : Fin 3 → ℕ} (q : Option (BoxCube n)) : collapse 0 n q = q := by
  rcases q with - | q
  · exact collapse_none fun ⟨_, h, _⟩ ↦ by simp at h
  · exact collapse_some fun j ↦ ⟨Nat.zero_le _, (q j).isLt⟩

/-- Let the finite criterion hold at the time step `1/(m + 1)` for a box with sides `M + 1` and
`R + 1` (`IsGoodStep`). For `r ≥ 1`, `s ≥ 0`, `J ≥ 0` the oscillation of a cell with its corner in
the middle of the box with `r` blocks on each side is at most
`3 (2r+1)³ s + (1 + e^{2J}) (2r+1)² e^{-2Jr} + 8 e^{-cr}`, `c = log 2 / (M + R + 2)`. -/
theorem oscillation_le {κ β J : ℝ} (hκ : 0 ≤ κ) (hβ : β < 0) (hJ : 0 ≤ J) {M R m : ℕ}
    (hm : IsGoodStep κ β M R m) {r : ℕ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    (i : BoxPlaq (scaleSides r m) ⊕ BoxLink (scaleSides r m))
    (hi : ∀ j, (cellCorner i j : ℕ) = blockSide 2 (m + 1) j * r) :
    oscillation (boxSet (scaleSides r m))
        (freeCoupling (scaleSides r m)
          (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
          (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
        (fixedCoupling (scaleSides r m)
          (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
          (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) i ≤
      3 * (2 * r + 1) ^ 3 * s + (1 + Real.exp (2 * J)) * (2 * r + 1) ^ 2 *
        Real.exp (-(2 * J * r)) + 8 * Real.exp (-(dualRate M R * r)) := by
  obtain ⟨S, hS, x₀, hx₀, hexit⟩ := hm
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
  have herr := linkError_le hJ hs hr m
  have hexp0 := Real.exp_pos (-(dualRate M R * r))
  have hbs : ∀ j, 0 < blockSide 2 (m + 1) j := blockSide_pos m.succ_pos
  have hmid : ∀ j, 0 < (cellCorner i j : ℕ) ∧ (cellCorner i j : ℕ) < scaleSides r m j := fun j ↦ by
    have h1 : 0 < blockSide 2 (m + 1) j * r := Nat.mul_pos (hbs j) hr
    rw [hi j]
    change _ ∧ _ < 2 * (blockSide 2 (m + 1) j * r)
    omega
  have h2 : (cellCorner i 2 : ℕ) = (m + 1) * r := hi 2
  rcases i with p | i
  swap
  · have h1 := oscillation_link_le (fun k ↦ (hp k).le) hp1 hl hl1 ha hmid
    rw [show (i.val.1 2 : ℕ) = (m + 1) * r from h2] at h1
    exact (h1.trans herr).trans (le_add_of_nonneg_right (by positivity))
  -- a plaquette
  have hpb : ¬IsBoundaryPlaq p := fun h1 ↦ by
    have h3 := hmid p.val.2
    change 0 < (p.val.1 p.val.2 : ℕ) ∧ (p.val.1 p.val.2 : ℕ) < _ at h3
    rcases h1 with h1 | h1 <;> omega
  have h1 := oscillation_plaq_le hp hp1 hl hl1 ha hmid hpb
  rw [h2] at h1
  refine h1.trans (add_le_add herr ?_)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (not_isBoundaryPlaq_iff.1 hpb).1
  have hyd : ∀ j, blockSide 2 (m + 1) j * r ≤ (y j : ℕ) + 1 ∧
      (y j : ℕ) ≤ blockSide 2 (m + 1) j * r := fun j ↦ by
    have h3 := cubeAt_eq_some.1 hy j
    change ((p.val.1 j : ℕ) : ℤ) - unit p.val.2 j = _ at h3
    have h4 : (p.val.1 j : ℕ) = blockSide 2 (m + 1) j * r := hi j
    rw [h4] at h3
    by_cases hj : j = p.val.2
    · rw [hj, unit, Pi.single_eq_same] at h3
      rw [hj]
      omega
    · rw [unit, Pi.single_eq_of_ne hj] at h3
      omega
  have h0 := stepPlane_nonneg hκ hβ.le m
  have h3 := mean_exterior_le dualDirection h0 (stepPlane_lt_one hβ m) hS hx₀ hexit
    (u := exteriorCoupling (scaleSides r m) tp p) (fun p' ↦ by
      unfold exteriorCoupling
      split_ifs
      · exact le_rfl
      · rw [htp, dual_plaqCoupling]
        exact h0 _) (fun p' ↦ by
      unfold exteriorCoupling
      split_ifs
      · exact h0 _
      · rw [htp, dual_plaqCoupling]) (lo := 0) (hi := scaleSides r m) (steps_le M R m (r - 1)) y
      (fun _ ↦ le_rfl) fun j ↦ by
        have h4 := hyd j
        have h5 := hbs j
        have h6 : blockSide 2 (m + 1) j * r =
            blockSide 2 (m + 1) j * (r - 1) + blockSide 2 (m + 1) j := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
        change 0 + _ ≤ _ ∧ _ < 2 * (blockSide 2 (m + 1) j * r)
        omega
  simp only [collapse_zero] at h3
  have h4 : 2 * Real.exp (-(dualRate M R * (r - 1 : ℕ))) ≤
      4 * Real.exp (-(dualRate M R * r)) := by
    have h5 : dualRate M R ≤ Real.log 2 := by
      refine div_le_self (Real.log_pos one_lt_two).le ?_
      exact_mod_cast (show 1 ≤ M + R + 2 by omega)
    calc 2 * Real.exp (-(dualRate M R * (r - 1 : ℕ)))
        ≤ 2 * Real.exp (Real.log 2 + -(dualRate M R * r)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
          rw [Nat.cast_sub hr, Nat.cast_one]
          linarith
      _ = _ := by
          rw [Real.exp_add, Real.exp_log two_pos]
          ring
  rw [hy]
  exact (mul_le_mul_of_nonneg_left (h3.trans ((half_pow_le M R (r - 1)).trans h4))
    zero_le_two).trans (by linarith)

/-- Let `β < 0` and `J > 0`. There are `C` and `c > 0`, depending on `M`, `R` and `J` only, such
that for all `κ ≥ 0`, all time steps with the finite criterion for the box `(M, R)`, and all
`r ≥ 1`, `s ≥ 0`, the oscillation of a cell in the middle of the box is at most
`C (s r³ + r³ e^{-cr})`. -/
theorem exists_oscillation_le_pow {β J : ℝ} (hβ : β < 0) (hJ : 0 < J) (M R : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ κ : ℝ, 0 ≤ κ → ∀ m : ℕ, IsGoodStep κ β M R m → ∀ r : ℕ, 0 < r →
      ∀ s : ℝ, 0 ≤ s → ∀ i : BoxPlaq (scaleSides r m) ⊕ BoxLink (scaleSides r m),
        (∀ j, (cellCorner i j : ℕ) = blockSide 2 (m + 1) j * r) →
          oscillation (boxSet (scaleSides r m))
            (freeCoupling (scaleSides r m)
              (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
              (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
            (fixedCoupling (scaleSides r m)
              (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * (-(2 * β))))
              (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) i ≤
          C * (s * r ^ 3 + r ^ 3 * Real.exp (-(c * r))) := by
  set c := min (2 * J) (dualRate M R) with hc
  refine ⟨81 + 9 * Real.exp (2 * J) + 17, c, by positivity, lt_min (by linarith) (dualRate_pos M R),
    fun κ hκ m hm r hr s hs i hi ↦ (oscillation_le hκ hβ hJ.le hm hr hs i hi).trans ?_⟩
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have h1 : Real.exp (-(2 * J * r)) ≤ Real.exp (-(c * r)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_left (2 * J) (dualRate M R)) (Nat.cast_nonneg' r)
    linarith)
  have h2 : Real.exp (-(dualRate M R * r)) ≤ Real.exp (-(c * r)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right (2 * J) (dualRate M R)) (Nat.cast_nonneg' r)
    linarith)
  have h0 : 2 * (r : ℝ) + 1 ≤ 3 * r := by linarith
  have h0' : 0 ≤ 2 * (r : ℝ) + 1 := by linarith
  have h3 : (2 * (r : ℝ) + 1) ^ 3 ≤ 27 * (r : ℝ) ^ 3 :=
    (pow_le_pow_left₀ h0' h0 3).trans (le_of_eq (by ring))
  have h5 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
  have h4 : (2 * (r : ℝ) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 3 := by
    refine (pow_le_pow_left₀ h0' h0 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.2 hr1)]
  set e := Real.exp (-(c * r))
  have he : 0 < e := Real.exp_pos _
  have hE := Real.exp_pos (2 * J)
  calc _ ≤ 3 * (27 * (r : ℝ) ^ 3) * s + (1 + Real.exp (2 * J)) * (9 * r ^ 3) * e +
        8 * (r ^ 3 * e) := by
        gcongr
        exact h2.trans (le_mul_of_one_le_left he.le h5)
    _ ≤ _ := by
        have h6 : 0 ≤ (r : ℝ) ^ 3 * s := by positivity
        have h7 : 0 ≤ (r : ℝ) ^ 3 * e := by positivity
        have h8 : 0 ≤ Real.exp (2 * J) * ((r : ℝ) ^ 3 * s) := by positivity
        nlinarith

end LGT.Z2

end
