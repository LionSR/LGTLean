/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.LoopCycle
import LGTLean.Examples.PEPS.SquareLoopPolynomial

/-!
# The Wilson loop around a `2 × 2` square

For the pure gauge `SU(2)` state of arXiv:1607.08115 with `t = x = 0` on the `L × L` torus, `L ≥ 4`,
with a staggering of the vertices, and for real `z`,

`⟨W(2 × 2)⟩ = (39 / 512) z^16 + O(z^18)`

(`LGT.SquareLoop.expect_wilsonLoop_square_isBigO`). The source states `⟨W(2 × 2)⟩ ∝ z^16`,
line 1592; the coefficient is not given there.

The directed links that contribute are the eight links of the loop and the four links from it to the
centre, in both directions.

## Main results

* `LGT.SquareLoop.integral_square` — the average of the loop with the sum of the minors of order
  `16`.
* `LGT.SquareLoop.expect_wilsonLoop_square_isBigO` — the expansion.
-/

open Finset Matrix ManyBody MeasureTheory Asymptotics Topology ManyBody.FibreL2

noncomputable section

namespace LGT

namespace SquareLoop

open LoopMinor LoopOrder LoopPattern LoopCycle PlaquetteExpansion RectangleTransfer
  RectangleAverage RectangleMinor RectangleExpansion FermionicPEPS FermionFock FermionicPEPS.SU2
  FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus
open scoped FermionFock

/-! ### The directed links -/

/-- The links from the centre. -/
def outStep : Fin 4 → Step :=
  ![((2, 2), (true, false)), ((2, 2), (false, true)), ((2, 2), (true, true)),
    ((2, 2), (false, false))]

/-- The links to the corners, in the positive direction. -/
def fstStep : Fin 4 → Step :=
  ![((2, 1), (false, true)), ((3, 2), (true, true)), ((2, 3), (false, false)),
    ((1, 2), (true, false))]

/-- The links from the corners, in the positive direction. -/
def sndStep : Fin 4 → Step :=
  ![((3, 1), (true, true)), ((3, 3), (false, false)), ((1, 3), (true, false)),
    ((1, 1), (false, true))]

/-- The directed links near the square. -/
def steps : CycleSteps (Fin 4) (Fin 4 × Bool) Empty 3 where
  step := Sum.elim (Sum.elim (Sum.elim (Sum.elim outStep
    fun a ↦ if a.2 then fstStep a.1 else (sndStep a.1).rev)
      fun a ↦ if a.2 then sndStep a.1 else (fstStep a.1).rev) Empty.elim) fun o ↦ (outStep o).rev
  step_injective := by decide +kernel
  within := by decide +kernel
  kind_eq := rfl
  hopSign_eq_zero := by decide +kernel

/-- The plaquette where a way from a link to the loop starts. -/
def startOf (a : Fin 4 × Bool) : Fin 4 :=
  if a.2 then a.1 else a.1 + 1

/-- The link where the way ends. -/
def endOf (a : Fin 4 × Bool) : Fin 4 :=
  if a.2 then a.1 + 1 else a.1

variable {L : ℕ} (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2)

/-- The group element around a plaquette, from the centre. -/
def plaquette (k : Fin 4) : SU2 :=
  (outStep k).element y g * ((fstStep k).element y g * ((sndStep k).element y g *
    (outStep (k + 1)).rev.element y g))

/-- **The four hops around the square** are the ring matrix of the plaquettes. -/
theorem hops_eq : hopBlock y g steps.out steps.fst * hopBlock y g steps.fst steps.snd *
      hopBlock y g steps.snd steps.inn * hopBlock y g steps.inn steps.out =
    (1 / 4 : ℂ) • ringMatrix fun k ↦ doublet (plaquette y g k) := by
  have h1 : ∀ o a, hopSign (steps.out o) (steps.fst a) =
      if o = startOf a then hopSign (steps.out (startOf a)) (steps.fst a) else 0 := by
    decide +kernel
  have h2 : ∀ a b, hopSign (steps.fst a) (steps.snd b) =
      if b = id a then hopSign (steps.fst a) (steps.snd a) else 0 := by decide +kernel
  have h3 : ∀ a i, hopSign (steps.snd a) (steps.inn i) =
      if i = endOf a then hopSign (steps.snd a) (steps.inn (endOf a)) else 0 := by decide +kernel
  have h4 : ∀ k o, hopSign (steps.out k) (steps.fst (k, true)) *
      (hopSign (steps.fst (k, true)) (steps.snd (k, true)) *
        (hopSign (steps.snd (k, true)) (steps.inn (k + 1)) *
          hopSign (steps.inn (k + 1)) (steps.out o))) = posSign k o := by decide +kernel
  have h5 : ∀ k o, hopSign (steps.out (k + 1)) (steps.fst (k, false)) *
      (hopSign (steps.fst (k, false)) (steps.snd (k, false)) *
        (hopSign (steps.snd (k, false)) (steps.inn k) *
          hopSign (steps.inn k) (steps.out o))) = negSign (k + 1) o := by decide +kernel
  have w0 : ∀ k, (outStep k).Within 3 ∧ (fstStep k).Within 3 ∧ (sndStep k).Within 3 := by
    decide +kernel
  have hinv : ∀ k, (steps.out (k + 1)).element y g * ((steps.fst (k, false)).element y g *
      ((steps.snd (k, false)).element y g * (steps.inn k).element y g)) =
        (plaquette y g k)⁻¹ := by
    intro k
    change (outStep (k + 1)).element y g * ((sndStep k).rev.element y g *
      ((fstStep k).rev.element y g * (outStep k).rev.element y g)) = _
    rw [plaquette, element_rev y g (w0 k).1, element_rev y g (w0 k).2.1,
      element_rev y g (w0 k).2.2, element_rev y g (w0 (k + 1)).1]
    group
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hopBlock_eq y g steps.inn,
    hopBlock_mul_walkBlock y g h3, hopBlock_mul_walkBlock y g h2, hopBlock_mul_walkBlock' y g h1]
  ext ⟨o, r⟩ ⟨o', r'⟩
  rw [of_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, startOf, endOf, ite_true, Bool.false_eq_true, ite_false, id, h4, h5,
    hinv]
  have h6 : ∀ k : Fin 4, o = k + 1 ↔ k = o + 3 := by revert o; decide +kernel
  have h7 : o + 3 + 1 = o := by revert o; decide +kernel
  rw [sum_add_distrib, sum_eq_single o (fun k _ hk ↦ by simp [ite_eq_right hk.symm])
    (fun h ↦ absurd (mem_univ _) h), sum_eq_single (o + 3)
    (fun k _ hk ↦ by simp [ite_eq_right (mt (h6 k).mp hk)]) (fun h ↦ absurd (mem_univ _) h),
    ite_eq_left rfl, ite_eq_left h7.symm, h7, hopFactor_pow_four, ← adjugate_doublet]
  change _ = (1 / 4 : ℂ) * (_ + _)
  rw [mul_add, mul_assoc, mul_assoc]
  rfl

/-! ### The loop and the plaquettes -/

/-- The trace around the square is the trace of the product of the plaquettes. -/
theorem trace_square : (doublet ((boxPath y 2 2).holonomy g)).trace =
    (doublet (plaquette y g 0 * plaquette y g 1 * plaquette y g 2 * plaquette y g 3)).trace := by
  have w0 : ∀ k, (outStep k).Within 3 ∧ (fstStep k).Within 3 ∧ (sndStep k).Within 3 := by
    decide +kernel
  have conj : ∀ a b : SU2, (doublet (a * b * a⁻¹)).trace = (doublet b).trace := fun a b ↦ by
    rw [map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  refine Eq.trans ?_ (conj ((sndStep 3).element y g * (outStep 0).rev.element y g) _)
  refine congrArg (fun u : SU2 ↦ (doublet u).trace) ?_
  simp only [plaquette, element_rev y g (w0 _).1, holonomy_boxPath, holonomy_sidePath_succ,
    holonomy_sidePath_zero, sideLink_false_pos, sideLink_true_pos]
  have e0 : (3 + 1 : Fin 4) = 0 := rfl
  have e1 : (0 + 1 : Fin 4) = 1 := rfl
  have e2 : (1 + 1 : Fin 4) = 2 := rfl
  have e3 : (2 + 1 : Fin 4) = 3 := rfl
  have f := fun k ↦ element_eq_link y g (w0 k).2.1
  have s := fun k ↦ element_eq_link y g (w0 k).2.2
  rw [e0, e1, e2, e3, f 0, f 1, f 2, f 3, s 0, s 1, s 2, s 3]
  simp only [fstStep, sndStep, Step.link, Step.next, linkAt, Matrix.cons_val, ite_true,
    Bool.false_eq_true, ite_false]
  simp only [Nat.reduceAdd, Nat.reduceSub, one_mul]
  group

/-- The link of a plaquette that is free. -/
def freeLink : Fin 4 → (ℕ × ℕ) × Bool :=
  fun k ↦ (fstStep k).link

/-- The average over the links is the average over independent plaquettes. -/
theorem integral_plaquette [NeZero L] (hL : 3 < L) {Φ : (Fin 4 → SU2) → ℂ} (hΦ : Continuous Φ) :
    ∫ g, Φ (plaquette y g) ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ v, Φ v ∂Measure.pi (fun _ ↦ haarSU2) := by
  have w0 : ∀ k, (outStep k).Within 3 ∧ (fstStep k).Within 3 ∧ (sndStep k).Within 3 ∧
      (outStep (k + 1)).rev.Within 3 := by decide +kernel
  have hℓ : ∀ k, (freeLink k).1.1 ≤ 3 ∧ (freeLink k).1.2 ≤ 3 := by decide +kernel
  have hi : freeLink.Injective := by decide +kernel
  have hn : ∀ k j, (outStep k).link ≠ freeLink j ∧ (sndStep k).link ≠ freeLink j ∧
      (outStep (k + 1)).rev.link ≠ freeLink j := by decide +kernel
  refine integral_comp_free (ℓ := fun k ↦ linkAt y (freeLink k))
    (fun a b hab ↦ hi ((linkAt_inj y hL (hℓ a) (hℓ b)).mp hab)) ?_
    (fun g k ↦ (outStep k).element y g)
    (fun g k ↦ (sndStep k).element y g * (outStep (k + 1)).rev.element y g)
    (fun k ↦ (fstStep k).2.2) (fun g v k ↦ ?_) hΦ
  · have hc : ∀ c : Step, Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ c.element y g :=
      fun c ↦ by
        simp only [Step.element, legElement]
        split_ifs <;> fun_prop
    exact continuous_pi fun k ↦ (hc _).mul ((hc _).mul ((hc _).mul (hc _)))
  · rw [plaquette, element_extend y g v hL (w0 k).1 hℓ fun j ↦ (hn k j).1,
      element_extend_self y g v hL (w0 k).2.1 hℓ hi (k := k) rfl,
      element_extend y g v hL (w0 k).2.2.1 hℓ fun j ↦ (hn k j).2.1,
      element_extend y g v hL (w0 k).2.2.2 hℓ fun j ↦ (hn k j).2.2]
    simp only [mul_assoc]

/-! ### The coefficient -/

/-- The coefficients of a sum of powers that is a polynomial. -/
theorem coeff_eq_of_forall {N : ℕ} {a : ℕ → ℂ} {p : Polynomial ℂ}
    (h : ∀ z, ∑ k ∈ range (N + 1), a k * z ^ k = p.eval z) {k : ℕ} (hk : k ≤ N) :
    a k = p.coeff k := by
  have h1 : p = ∑ k ∈ range (N + 1), Polynomial.monomial k (a k) := by
    refine Polynomial.funext fun z ↦ ?_
    rw [← h, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
  rw [h1, coeff_sum_monomial, ite_eq_left (by lia)]

/-- The sum of the minors of `16` directed links near the square. -/
theorem sum_minors_eq (hL : 3 < L) : ∑ T ∈ univ.powersetCard (6 * (2 + 2) - 8),
      (((hop g).submatrix (steps.mode y hL) (steps.mode y hL)).submatrix
        (Subtype.val : T → CycleSteps.Index (Fin 4) (Fin 4 × Bool) Empty)
          (Subtype.val : T → _)).det =
    1 / 256 * minorCoeff fun k ↦ doublet (plaquette y g k) := by
  obtain ⟨G, hG, h3⟩ := det_one_add_smul_ringMatrix fun k ↦ doublet (plaquette y g k)
  rw [← hG]
  let p : Polynomial ℂ := ∑ j ∈ range 9, Polynomial.monomial (4 * j) ((-1 / 4) ^ j * G j)
  have h4 := coeff_eq_of_forall (p := p) (fun z ↦ (det_one_add_smul_eq_sum
    ((hop g).submatrix (steps.mode y hL) (steps.mode y hL)) z).symm.trans ?_)
      (k := 6 * (2 + 2) - 8) (by decide +kernel)
  · refine h4.trans ?_
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [sum_eq_single 4 (fun j _ hj ↦ ite_eq_right (by lia)) (by simp), ite_eq_left rfl]
    norm_num
  · rw [CycleSteps.det_eq, hops_eq]
    have h5 : hopBlock y g steps.out steps.mid * hopBlock y g steps.mid steps.inn = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    have h6 := h3 (-z ^ 4 / 4)
    rw [h5, Matrix.zero_mul, smul_zero, add_zero, smul_smul, sub_eq_add_neg, ← neg_smul,
      show -(z ^ 4 * (1 / 4)) = -z ^ 4 / 4 by ring, h6]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show -z ^ 4 / 4 = -1 / 4 * z ^ 4 by ring, mul_pow, ← pow_mul]
    ring

theorem continuous_minorCoeff :
    Continuous fun v : Fin 4 → SU2 ↦ minorCoeff fun k ↦ doublet (v k) := by
  have h1 : ∀ i a b, Continuous fun g : Fin 4 → SU2 ↦ doublet (g i) a b := fun i a b ↦
    (continuous_doublet.comp (continuous_apply i)).matrix_elem a b
  have h2 : ∀ v : Fin 4 → SU2, (minorCoeff fun k ↦ doublet (v k)) = MvPolynomial.eval
      (fun s ↦ doublet (v s.1) s.2.1 s.2.2) (minorCoeff genericMatrix) := fun v ↦ by
    rw [eval_minorCoeff]
    rfl
  refine Continuous.congr ?_ fun v ↦ (h2 v).symm
  simp only [MvPolynomial.eval_eq']
  fun_prop

variable [NeZero L]

theorem integral_trace_plaquette (hL : 3 < L) :
    ∫ g, (doublet (plaquette y g 0 * plaquette y g 1 * plaquette y g 2 * plaquette y g 3)).trace *
      minorCoeff (fun k ↦ doublet (plaquette y g k)) ∂Measure.pi (fun _ ↦ haarSU2) = 39 / 2 := by
  have h1 : Continuous fun v : Fin 4 → SU2 ↦ (doublet (v 0 * v 1 * v 2 * v 3)).trace :=
    (continuous_doublet.comp (by fun_prop)).matrix_trace
  exact (integral_plaquette y hL (h1.mul continuous_minorCoeff)).trans integral_trace_mul_minorCoeff

/-- **The average of the loop with the sum of the minors of `16` directed links.** -/
theorem integral_square (hL : 3 < L) :
    ∫ g, (doublet ((boxPath y 2 2).holonomy g)).trace * hopMinorSum g 16
      ∂Measure.pi (fun _ ↦ haarSU2) = 39 / 512 := by
  have h1 := steps.integral_eq y hL (l := 2) (w := 2) le_rfl le_rfl hL hL ?_ ?_
  · refine h1.trans ((integral_congr_ae (.of_forall fun g ↦ (congrArg₂ (· * ·) (trace_square y g)
      (sum_minors_eq y g hL)))).trans ?_)
    simp only [mul_left_comm _ (1 / 256 : ℂ), integral_const_mul]
    rw [integral_trace_plaquette y hL]
    norm_num
  · have h : ∀ i < 4, ∀ j < 4, InPattern 2 2 i j →
        steps.Covers ((i, j), true) := by
      decide +kernel
    exact fun i j hij ↦ h i (by rw [InPattern] at hij; lia) j (by rw [InPattern] at hij; lia) hij
  · have h : ∀ i < 4, ∀ j < 4, InPattern 2 2 j i →
        steps.Covers ((i, j), false) := by
      decide +kernel
    exact fun i j hij ↦ h i (by rw [InPattern] at hij; lia) j (by rw [InPattern] at hij; lia) hij

/-- **The Wilson loop around a `2 × 2` square at small `z`**, for `t = x = 0` and real `z`:
`⟨W(2 × 2)⟩ = (39 / 512) z^16 + O(z^18)` on a torus with `L ≥ 4`. -/
theorem expect_wilsonLoop_square_isBigO {even : ZMod L × ZMod L → Prop} [DecidablePred even]
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (hL : 4 ≤ L)
    (η : ℂ) :
    (fun z : ℝ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop (boxPath y 2 2))
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState) -
      39 / 512 * (z : ℂ) ^ 16) =O[𝓝 0] fun z ↦ |z| ^ 18 := by
  have h := expect_wilsonLoop_isBigO hbip η (boxPath y 2 2) (k := 8) fun j hj ↦
    integral_boxPath_mul_hopMinorSum_eq_zero y le_rfl le_rfl hL hL (by lia)
  rwa [integral_square y hL] at h

end SquareLoop

end LGT

end
