/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SquareLoop
import LGTLean.Examples.PEPS.SquareLoopThreePolynomial

/-!
# The Wilson loop around a `3 × 3` square

For the pure gauge `SU(2)` state of arXiv:1607.08115 with `t = x = 0` on the `L × L` torus, `L ≥ 5`,
with a staggering of the vertices, and for real `z`,

`⟨W(3 × 3)⟩ = (81 / 131072) z^28 + O(z^30)`

(`LGT.SquareLoopThree.expect_wilsonLoop_square_isBigO`).

**Clarification.** The source finds the order `z^{4A}`, `A` the area, for the rectangles `1 × l` and
for the `2 × 2` square, and says that this mechanism breaks down for larger loops, line 1592.
It does not say where this begins. It begins with the `3 × 3` square: the order is `28`, not `36`
(`LGT.SquareLoopThree.not_isBigO_of_lt`). See `docs/paper-gaps/zwbc16_wilson_loop_orders.tex`.

The directed links that contribute are the twelve links of the loop and the eight links from it to
the inside, in both directions. The hops between the latter form two cycles, one for each direction
around the square.

## Main results

* `LGT.SquareLoopThree.det_eq_sq` — the determinant near the loop is a square.
* `LGT.SquareLoopThree.integral_square` — the average of the loop with the sum of the minors of
  order `28`.
* `LGT.SquareLoopThree.expect_wilsonLoop_square_isBigO` — the expansion.
* `LGT.SquareLoopThree.not_isBigO_of_lt` — the loop is not of a higher order.
-/

open Finset Matrix ManyBody MeasureTheory Asymptotics Topology ManyBody.FibreL2

noncomputable section

namespace LGT

namespace SquareLoopThree

open LoopMinor LoopOrder LoopPattern LoopCycle PlaquetteExpansion RectangleTransfer
  RectangleAverage RectangleMinor RectangleExpansion FermionicPEPS FermionFock FermionicPEPS.SU2
  FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus
open scoped FermionFock

/-! ### The directed links -/

/-- The links from an inner vertex to the loop: at the corner `k` the first one and the second one,
in the positive direction. -/
def outStep (o : Fin 4 × Bool) : Step :=
  if o.2 then
    (![((3, 2), (false, true)), ((3, 3), (true, true)), ((2, 3), (false, false)),
      ((2, 2), (true, false))] : Fin 4 → Step) o.1
  else
    (![((3, 2), (true, false)), ((3, 3), (false, true)), ((2, 3), (true, true)),
      ((2, 2), (false, false))] : Fin 4 → Step) o.1

/-- The links to the corners, in the positive direction. -/
def fstStep : Fin 4 → Step :=
  ![((3, 1), (false, true)), ((4, 3), (true, true)), ((2, 4), (false, false)),
    ((1, 2), (true, false))]

/-- The links from the corners, in the positive direction. -/
def sndStep : Fin 4 → Step :=
  ![((4, 1), (true, true)), ((4, 4), (false, false)), ((1, 4), (true, false)),
    ((1, 1), (false, true))]

/-- The links in the middle of the sides, in the positive direction. -/
def midStep : Fin 4 → Step :=
  ![((4, 2), (true, true)), ((3, 4), (false, false)), ((1, 3), (true, false)),
    ((2, 1), (false, true))]

/-- The directed links near the square. -/
def steps : CycleSteps (Fin 4 × Bool) (Fin 4 × Bool) (Fin 4 × Bool) 4 where
  step := Sum.elim (Sum.elim (Sum.elim (Sum.elim outStep
    fun a ↦ if a.2 then fstStep a.1 else (sndStep a.1).rev)
      fun a ↦ if a.2 then sndStep a.1 else (fstStep a.1).rev)
        fun a ↦ if a.2 then midStep a.1 else (midStep a.1).rev) fun o ↦ (outStep o).rev
  step_injective := by decide +kernel
  within := by decide +kernel
  kind_eq := rfl
  hopSign_eq_zero := by decide +kernel

/-- The other link at the same inner vertex. -/
def other (a : Fin 4 × Bool) : Fin 4 × Bool :=
  (a.1, !a.2)

/-- The link where a way along a side starts. -/
def sideStart (a : Fin 4 × Bool) : Fin 4 × Bool :=
  if a.2 then a else (a.1 + 1, false)

/-- The link where a way along a side ends. -/
def sideEnd (a : Fin 4 × Bool) : Fin 4 × Bool :=
  if a.2 then (a.1 + 1, false) else (a.1, true)

/-- The next link after a way along a side. -/
def sideNext (a : Fin 4 × Bool) : Fin 4 × Bool :=
  if a.2 then (a.1 + 1, true) else a

/-- The signs of the ways along the sides. -/
def sideSign (a : Fin 4 × Bool) : ℤ :=
  if a.2 then ![-1, 1, -1, -1] a.1 else ![1, 1, -1, 1] a.1

variable {L : ℕ} (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2)

/-- The group elements around the corners, `(k, false)`, and along the sides, `(k, true)`, from the
inner vertices. -/
def ring (e : Fin 4 × Bool) : SU2 :=
  if e.2 then (outStep (e.1, true)).element y g * ((midStep e.1).element y g *
    (outStep (e.1 + 1, false)).rev.element y g)
  else (outStep (e.1, false)).element y g * ((fstStep e.1).element y g *
    ((sndStep e.1).element y g * (outStep (e.1, true)).rev.element y g))

theorem within_steps : (∀ o, (outStep o).Within 4) ∧ (∀ o, (outStep o).rev.Within 4) ∧
    ∀ k, (fstStep k).Within 4 ∧ (sndStep k).Within 4 ∧ (midStep k).Within 4 := by
  decide +kernel

/-- **The four hops around a corner.** -/
theorem hops_corner : hopBlock y g steps.out steps.fst * hopBlock y g steps.fst steps.snd *
      hopBlock y g steps.snd steps.inn * hopBlock y g steps.inn steps.out =
    of fun p q ↦ if q.1 = p.1 then -(1 / 4) * doublet (if p.1.2 then (ring y g (p.1.1, false))⁻¹
      else ring y g p.1) p.2 q.2 else 0 := by
  have h1 : ∀ o a, hopSign (steps.out o) (steps.fst a) =
      if o = other a then hopSign (steps.out (other a)) (steps.fst a) else 0 := by
    decide +kernel
  have h2 : ∀ a b, hopSign (steps.fst a) (steps.snd b) =
      if b = id a then hopSign (steps.fst a) (steps.snd a) else 0 := by decide +kernel
  have h3 : ∀ a i, hopSign (steps.snd a) (steps.inn i) =
      if i = id a then hopSign (steps.snd a) (steps.inn a) else 0 := by decide +kernel
  have h4 : ∀ a o, hopSign (steps.out (other a)) (steps.fst a) *
      (hopSign (steps.fst a) (steps.snd a) * (hopSign (steps.snd a) (steps.inn a) *
        hopSign (steps.inn a) (steps.out o))) = if o = other a then -1 else 0 := by decide +kernel
  have h5 : ∀ o a, o = other a ↔ a = other o := by decide +kernel
  obtain ⟨w1, -, w2⟩ := within_steps
  have hinv : ∀ o, (steps.out o).element y g * ((steps.fst (other o)).element y g *
      ((steps.snd (other o)).element y g * (steps.inn (other o)).element y g)) =
        if o.2 then (ring y g (o.1, false))⁻¹ else ring y g o := by
    rintro ⟨k, _ | _⟩
    · rfl
    · change (outStep (k, true)).element y g * ((sndStep k).rev.element y g *
        ((fstStep k).rev.element y g * (outStep (k, false)).rev.element y g)) =
          ((outStep (k, false)).element y g * ((fstStep k).element y g *
    ((sndStep k).element y g * (outStep (k, true)).rev.element y g)))⁻¹
      rw [element_rev y g (w1 _), element_rev y g (w2 k).1, element_rev y g (w2 k).2.1,
        element_rev y g (w1 _)]
      group
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hopBlock_eq y g steps.inn,
    hopBlock_mul_walkBlock y g h3, hopBlock_mul_walkBlock y g h2, hopBlock_mul_walkBlock' y g h1]
  ext ⟨o, r⟩ ⟨o', r'⟩
  simp only [of_apply, id, h4]
  rw [sum_eq_single (other o) (fun k _ hk ↦ by simp [ite_eq_right (mt (h5 o k).mp hk)])
    (fun h ↦ absurd (mem_univ _) h), hopFactor_pow_four, ite_eq_left ((h5 _ _).mpr rfl),
    ← (h5 o (other o)).mpr rfl, hinv]
  by_cases h : o' = o
  · simp [h]
  · simp [h]

/-- **The three hops along a side.** -/
theorem hops_side : hopBlock y g steps.out steps.mid * hopBlock y g steps.mid steps.inn *
      hopBlock y g steps.inn steps.out =
    of fun p q ↦ ∑ a, hopFactor ^ 3 * ((if p.1 = sideStart a then
      if q.1 = sideNext a then sideSign a else 0 else 0 : ℤ) : ℂ) *
        doublet (if a.2 then ring y g a else (ring y g (a.1, true))⁻¹) p.2 q.2 := by
  have h1 : ∀ o a, hopSign (steps.out o) (steps.mid a) =
      if o = sideStart a then hopSign (steps.out (sideStart a)) (steps.mid a) else 0 := by
    decide +kernel
  have h3 : ∀ a i, hopSign (steps.mid a) (steps.inn i) =
      if i = sideEnd a then hopSign (steps.mid a) (steps.inn (sideEnd a)) else 0 := by
    decide +kernel
  have h4 : ∀ a o, hopSign (steps.out (sideStart a)) (steps.mid a) *
      (hopSign (steps.mid a) (steps.inn (sideEnd a)) *
        hopSign (steps.inn (sideEnd a)) (steps.out o)) =
          if o = sideNext a then sideSign a else 0 := by decide +kernel
  obtain ⟨w1, -, w2⟩ := within_steps
  have hinv : ∀ a, (steps.out (sideStart a)).element y g * ((steps.mid a).element y g *
      (steps.inn (sideEnd a)).element y g) =
        if a.2 then ring y g a else (ring y g (a.1, true))⁻¹ := by
    rintro ⟨k, _ | _⟩
    · change (outStep (k + 1, false)).element y g * ((midStep k).rev.element y g *
        (outStep (k, true)).rev.element y g) = ((outStep (k, true)).element y g *
          ((midStep k).element y g * (outStep (k + 1, false)).rev.element y g))⁻¹
      rw [element_rev y g (w1 _), element_rev y g (w2 k).2.2, element_rev y g (w1 _)]
      group
    · rfl
  rw [Matrix.mul_assoc, hopBlock_eq y g steps.inn,
    hopBlock_mul_walkBlock y g h3, hopBlock_mul_walkBlock' y g h1]
  ext ⟨o, r⟩ ⟨o', r'⟩
  simp only [of_apply, h4, hinv]

/-- The trace around the square is the trace around the ring. -/
theorem trace_square : (doublet ((boxPath y 3 3).holonomy g)).trace =
    ringTrace (fun x ↦ doublet x) (ring y g) := by
  obtain ⟨w1, -, w2⟩ := within_steps
  have conj : ∀ a b : SU2, (doublet (a * b * a⁻¹)).trace = (doublet b).trace := fun a b ↦ by
    rw [map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  simp only [ringTrace, ← map_mul]
  refine Eq.trans ?_ (conj ((sndStep 3).element y g * ((midStep 3).element y g *
    (outStep (0, false)).rev.element y g)) _)
  refine congrArg (fun u : SU2 ↦ (doublet u).trace) ?_
  have e0 : (3 + 1 : Fin 4) = 0 := rfl
  have e1 : (0 + 1 : Fin 4) = 1 := rfl
  have e2 : (1 + 1 : Fin 4) = 2 := rfl
  have e3 : (2 + 1 : Fin 4) = 3 := rfl
  simp only [ring, ite_true, Bool.false_eq_true, ite_false, element_rev y g (w1 _),
    holonomy_boxPath, holonomy_sidePath_succ, holonomy_sidePath_zero, sideLink_false_pos,
    sideLink_true_pos, e0, e1, e2, e3]
  have f := fun k ↦ element_eq_link y g (w2 k).1
  have s := fun k ↦ element_eq_link y g (w2 k).2.1
  have m := fun k ↦ element_eq_link y g (w2 k).2.2
  rw [f 0, f 1, f 2, f 3, s 0, s 1, s 2, s 3, m 0, m 1, m 2, m 3]
  simp only [fstStep, sndStep, midStep, Step.link, Step.next, linkAt, Matrix.cons_val, ite_true,
    Bool.false_eq_true, ite_false, Nat.reduceAdd, Nat.reduceSub, one_mul]
  group

/-! ### The determinant -/

/-- The two directions around the square. -/
def directionIndex : (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → (Fin 4 × Bool) × Fin 2 :=
  Sum.elim (fun p ↦ ((p.1, false), p.2)) fun p ↦ ((p.1, true), p.2)

/-- The hops on the links to the loop are those of two cycles. -/
theorem submatrix_eq (z : ℂ) :
    (1 - z ^ 4 • (hopBlock y g steps.out steps.fst * hopBlock y g steps.fst steps.snd *
      hopBlock y g steps.snd steps.inn * hopBlock y g steps.inn steps.out) +
        z ^ 3 • (hopBlock y g steps.out steps.mid * hopBlock y g steps.mid steps.inn *
          hopBlock y g steps.inn steps.out)).submatrix directionIndex directionIndex =
      fromBlocks
        (ringFour (fun k ↦ (shifted (z ^ 4 / 4) (ring y g (k, false)))ᵀ) fun k ↦
          (z ^ 3 * hopFactor ^ 3 * (sideSign (k, false) : ℂ)) •
            (doublet (ring y g (k, true))⁻¹)ᵀ)ᵀ 0 0
        (ringFour (fun k ↦ shifted (z ^ 4 / 4) (ring y g (k, false))⁻¹) fun k ↦
          (z ^ 3 * hopFactor ^ 3 * (sideSign (k, true) : ℂ)) • doublet (ring y g (k, true))) := by
  have hne : ∀ k : Fin 4, k ≠ k + 1 := by decide
  rw [hops_corner, hops_side]
  ext (⟨k, r⟩ | ⟨k, r⟩) (⟨l, r'⟩ | ⟨l, r'⟩)
  · simp only [directionIndex, submatrix_apply, Sum.elim_inl, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, of_apply, Fintype.sum_prod_type, Fintype.sum_bool, sideStart, sideNext,
      fromBlocks_apply₁₁, transpose_apply, ringFour, shifted, ite_true, Bool.false_eq_true,
      ite_false, Prod.mk.injEq, and_true, and_false, smul_eq_mul]
    rw [sum_eq_single l (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
    by_cases h : l = k
    · subst h
      simp [hne l, Matrix.one_apply]
      ring
    · by_cases h2 : k = l + 1
      · simp [h2, hne l, (hne l).symm]
        ring
      · simp [h, h2, Ne.symm h]
  · simp [directionIndex, sideStart, sideNext, Fintype.sum_prod_type]
  · simp [directionIndex, sideStart, sideNext, Fintype.sum_prod_type]
  · simp only [directionIndex, submatrix_apply, Sum.elim_inr, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, of_apply, Fintype.sum_prod_type, Fintype.sum_bool, sideStart, sideNext,
      fromBlocks_apply₂₂, ringFour, shifted, ite_true, Bool.false_eq_true,
      ite_false, Prod.mk.injEq, and_true, smul_eq_mul]
    rw [sum_eq_single k (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
    by_cases h : l = k
    · subst h
      simp [hne l, Matrix.one_apply]
      ring
    · by_cases h2 : l = k + 1
      · simp [h2, hne k, (hne k).symm]
        ring
      · simp [h, h2, Ne.symm h]

/-- The trace around the ring in the negative direction. -/
theorem trace_reverse (a b : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    ((a 0)ᵀ.adjugate * (b 0).adjugateᵀ * ((a 1)ᵀ.adjugate * (b 1).adjugateᵀ) *
      ((a 2)ᵀ.adjugate * (b 2).adjugateᵀ) * ((a 3)ᵀ.adjugate * (b 3).adjugateᵀ)).trace =
    (a 0 * b 0 * (a 1 * b 1) * (a 2 * b 2) * (a 3 * b 3)).trace := by
  rw [← trace_adjugate_two (a 0 * b 0 * (a 1 * b 1) * (a 2 * b 2) * (a 3 * b 3)),
    ← trace_transpose (adjugate _)]
  simp only [adjugate_mul_distrib, transpose_mul, adjugate_transpose, Matrix.mul_assoc]

/-- **The determinant near the loop is the square of the determinant of a cycle.** -/
theorem det_eq_sq (z : ℂ) :
    (1 - z ^ 4 • (hopBlock y g steps.out steps.fst * hopBlock y g steps.fst steps.snd *
      hopBlock y g steps.snd steps.inn * hopBlock y g steps.inn steps.out) +
        z ^ 3 • (hopBlock y g steps.out steps.mid * hopBlock y g steps.mid steps.inn *
          hopBlock y g steps.inn steps.out)).det =
      cycleDet (z ^ 4 / 4) (z ^ 12 / 64) (ring y g) ^ 2 := by
  have hb : directionIndex.Bijective := by decide +kernel
  have h1 : ∀ u x, (shifted u x⁻¹).adjugate = shifted u x := fun u x ↦ by
    have h : (doublet x⁻¹).adjugate = doublet x := by rw [adjugate_doublet, inv_inv]
    rw [adjugate_fin_two] at h ⊢
    rw [shifted, shifted, ← h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : ∀ u x, (shifted u x⁻¹).det = (shifted u x).det := fun u x ↦ by
    rw [← h1 u x, det_adjugate, Fintype.card_fin, pow_one]
  have h3 : ∀ x : SU2, (doublet x).det = 1 := fun x ↦ x.property.2
  have h4 : ∀ v : Fin 4 → SU2, ∀ t : ℂ, ∏ k, (t • doublet (v k)).det = t ^ 8 := fun v t ↦ by
    simp only [det_smul, h3, Fintype.card_fin, mul_one, prod_const, card_univ]
    ring
  have h5 : hopFactor ^ 12 = 1 / 64 := by
    rw [show 12 = 4 * 3 from rfl, pow_mul, hopFactor_pow_four]
    norm_num
  have h6 := trace_reverse (fun k ↦ shifted (z ^ 4 / 4) (ring y g (k, false))) fun k ↦
    doublet (ring y g (k, true))
  rw [← det_submatrix_equiv_self (Equiv.ofBijective _ hb)]
  refine (congrArg det (submatrix_eq y g z)).trans ?_
  rw [det_fromBlocks_zero₂₁, det_transpose, det_ringFour, det_ringFour]
  simp only [h1, h2, det_transpose, det_smul, h3, Fintype.card_fin, mul_one, ← adjugate_doublet,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, trace_smul, smul_eq_mul, h6, det_adjugate,
    Nat.reduceSub, pow_one, Fin.prod_univ_four, sideSign]
  simp only [cycleDet, cornerProd, ringTrace, ite_true, Bool.false_eq_true, ite_false,
    Matrix.cons_val]
  generalize (shifted _ _ * _ * (shifted _ _ * _) * (shifted _ _ * _) * (shifted _ _ * _)).trace = T
  have h7 : (hopFactor ^ 3) ^ 4 = 1 / 64 := by rw [← pow_mul, h5]
  generalize hopFactor ^ 3 = q at h7
  push_cast
  refine (congrArg₂ (· * ·) ?_ ?_).trans (sq _).symm <;>
    linear_combination (z ^ 12 * T + z ^ 24 * (q ^ 4 + 1 / 64)) * h7

/-! ### The average -/

/-- The link of a corner or of a side that is free. -/
def freeLink (e : Fin 4 × Bool) : (ℕ × ℕ) × Bool :=
  if e.2 then (midStep e.1).link else (fstStep e.1).link

/-- The average over the links is the average over independent corners and sides. -/
theorem integral_ring [NeZero L] (hL : 4 < L) {Φ : (Fin 4 × Bool → SU2) → ℂ} (hΦ : Continuous Φ) :
    ∫ g, Φ (ring y g) ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ v, Φ v ∂Measure.pi (fun _ ↦ haarSU2) := by
  obtain ⟨w1, w1', w2⟩ := within_steps
  have hℓ : ∀ k, (freeLink k).1.1 ≤ 4 ∧ (freeLink k).1.2 ≤ 4 := by decide +kernel
  have hi : freeLink.Injective := by decide +kernel
  have n1 : ∀ k j, (outStep k).link ≠ freeLink j := by decide +kernel
  have n2 : ∀ k j, (outStep k).rev.link ≠ freeLink j := by decide +kernel
  have n3 : ∀ k j, (sndStep k).link ≠ freeLink j := by decide +kernel
  refine integral_comp_free (ℓ := fun k ↦ linkAt y (freeLink k))
    (fun a b hab ↦ hi ((linkAt_inj y hL (hℓ a) (hℓ b)).mp hab)) ?_
    (fun g e ↦ (outStep e).element y g)
    (fun g e ↦ if e.2 then (outStep (e.1 + 1, false)).rev.element y g else
      (sndStep e.1).element y g * (outStep (e.1, true)).rev.element y g)
    (fun e ↦ if e.2 then (midStep e.1).2.2 else (fstStep e.1).2.2) (fun g v e ↦ ?_) hΦ
  · have hc : ∀ c : Step, Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ c.element y g :=
      fun c ↦ by
        simp only [Step.element, legElement]
        split_ifs <;> fun_prop
    refine continuous_pi fun ⟨k, b⟩ ↦ ?_
    cases b
    · exact (hc _).mul ((hc _).mul ((hc _).mul (hc _)))
    · exact (hc _).mul ((hc _).mul (hc _))
  · obtain ⟨k, _ | _⟩ := e
    · simp only [ring, Bool.false_eq_true, ite_false]
      rw [element_extend y g v hL (w1 _) hℓ (n1 _),
        element_extend_self y g v hL (w2 k).1 hℓ hi (k := (k, false)) rfl,
        element_extend y g v hL (w2 k).2.1 hℓ (n3 _),
        element_extend y g v hL (w1' _) hℓ (n2 _)]
      simp only [mul_assoc]
    · simp only [ring, ite_true]
      rw [element_extend y g v hL (w1 _) hℓ (n1 _),
        element_extend_self y g v hL (w2 k).2.2 hℓ hi (k := (k, true)) rfl,
        element_extend y g v hL (w1' _) hℓ (n2 _)]
      simp only [mul_assoc]

/-- The sum of the minors of `k` directed links near the loop. -/
def nearSum (hL : 4 < L) (k : ℕ) (g : (ZMod L × ZMod L) × Bool → SU2) : ℂ :=
  ∑ T ∈ univ.powersetCard k, (((hop g).submatrix (steps.mode y hL) (steps.mode y hL)).submatrix
    (Subtype.val : T → CycleSteps.Index (Fin 4 × Bool) (Fin 4 × Bool) (Fin 4 × Bool))
      (Subtype.val : T → _)).det

theorem continuous_nearSum (hL : 4 < L) (k : ℕ) : Continuous (nearSum y hL k) := by
  refine continuous_finsetSum _ fun T _ ↦ Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [submatrix_apply, hop_apply]
  split_ifs
  · refine continuous_const.mul (Continuous.matrix_elem (continuous_doublet.comp ?_) _ _)
    simp only [legElement]
    split_ifs <;> fun_prop
  · exact continuous_const

theorem sum_nearSum (hL : 4 < L) (z : ℂ) :
    ∑ k ∈ range (Fintype.card
        (CycleSteps.Index (Fin 4 × Bool) (Fin 4 × Bool) (Fin 4 × Bool)) + 1),
      nearSum y hL k g * z ^ k = cycleDet (z ^ 4 / 4) (z ^ 12 / 64) (ring y g) ^ 2 := by
  rw [← det_eq_sq, ← CycleSteps.det_eq steps y hL]
  exact (det_one_add_smul_eq_sum _ z).symm

variable [NeZero L]

/-- The averages with all minor sums near the loop, as a polynomial in `z`. -/
theorem sum_integral_nearSum (hL : 4 < L) (z : ℂ) :
    ∑ k ∈ range (Fintype.card
        (CycleSteps.Index (Fin 4 × Bool) (Fin 4 × Bool) (Fin 4 × Bool)) + 1),
      (∫ g, (doublet ((boxPath y 3 3).holonomy g)).trace * nearSum y hL k g
        ∂Measure.pi (fun _ ↦ haarSU2)) * z ^ k =
      z ^ 12 / 512 * (3 * (z ^ 4 / 4) + 2 * (z ^ 4 / 4) ^ 3) ^ 4 +
        (z ^ 12 / 64) ^ 3 / 8 * (2 * (z ^ 4 / 4)) ^ 4 := by
  have h1 := (continuous_ringTrace continuous_doublet).mul
    ((continuous_cycleDet (z ^ 4 / 4) (z ^ 12 / 64)).pow 2)
  have h2 := (integral_ring y hL h1).trans (integral_ringTrace_mul_cycleDet_sq _ _)
  simp only [← integral_mul_const]
  rw [← integral_finsetSum]
  · refine (integral_congr_ae (.of_forall fun g ↦ ?_)).trans (h2.trans (by ring))
    simp only [mul_assoc, ← mul_sum]
    rw [sum_nearSum, trace_square]
    rfl
  · intro k _
    exact (((continuous_trace_holonomy _).mul (continuous_nearSum y hL k)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **The average of the loop with the sum of the minors of `28` directed links.** -/
theorem integral_square (hL : 4 < L) :
    ∫ g, (doublet ((boxPath y 3 3).holonomy g)).trace * hopMinorSum g 28
      ∂Measure.pi (fun _ ↦ haarSU2) = 81 / 131072 := by
  have h1 := steps.integral_eq y hL (l := 3) (w := 3) (by lia) (by lia) hL hL ?_ ?_
  · refine h1.trans ?_
    let p : Polynomial ℂ := .C (81 / 131072) * .X ^ 28 + .X ^ 29 * (.X ^ 7 * (.C (1 / 512) *
      (.C (27 / 512) + .C (27 / 8192) * .X ^ 8 + .C (3 / 32768) * .X ^ 16 +
        .C (1 / 1048576) * .X ^ 24) + .C (1 / 33554432) * .X ^ 16))
    refine (SquareLoop.coeff_eq_of_forall (p := p)
      (fun z ↦ (sum_integral_nearSum y hL z).trans ?_) (k := 28) (by decide +kernel)).trans ?_
    · simp [p]
      ring
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
        Polynomial.coeff_X_pow_mul', ite_eq_right (by lia), add_zero]
  · have h : ∀ i < 5, ∀ j < 5, InPattern 3 3 i j → steps.Covers ((i, j), true) := by
      decide +kernel
    exact fun i j hij ↦ h i (by rw [InPattern] at hij; lia) j (by rw [InPattern] at hij; lia) hij
  · have h : ∀ i < 5, ∀ j < 5, InPattern 3 3 j i → steps.Covers ((i, j), false) := by
      decide +kernel
    exact fun i j hij ↦ h i (by rw [InPattern] at hij; lia) j (by rw [InPattern] at hij; lia) hij

/-- **The Wilson loop around a `3 × 3` square at small `z`**, for `t = x = 0` and real `z`:
`⟨W(3 × 3)⟩ = (81 / 131072) z^28 + O(z^30)` on a torus with `L ≥ 5`. -/
theorem expect_wilsonLoop_square_isBigO {even : ZMod L × ZMod L → Prop} [DecidablePred even]
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (hL : 5 ≤ L)
    (η : ℂ) :
    (fun z : ℝ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop (boxPath y 3 3))
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState) -
      81 / 131072 * (z : ℂ) ^ 28) =O[𝓝 0] fun z ↦ |z| ^ 30 := by
  have h := expect_wilsonLoop_isBigO hbip η (boxPath y 3 3) (k := 14) fun j hj ↦
    integral_boxPath_mul_hopMinorSum_eq_zero y (by lia) (by lia) hL hL (by lia)
  rwa [integral_square y hL] at h

/-- **The `3 × 3` loop is not of a higher order than `z^28`**, in particular not of the order `z^36`
of its area. -/
theorem not_isBigO_of_lt {even : ZMod L × ZMod L → Prop} [DecidablePred even]
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (hL : 5 ≤ L)
    (η : ℂ) {m : ℕ} (hm : 28 < m) :
    ¬(fun z : ℝ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop (boxPath y 3 3))
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState))
      =O[𝓝 0] fun z ↦ |z| ^ m := by
  intro h
  have hpow : ∀ n, 28 < n → (fun z : ℝ ↦ |z| ^ n) =O[𝓝 0] fun z ↦ |z| ^ 29 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h1 : (fun z : ℝ ↦ |z| ^ k) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (Continuous.tendsto (by fun_prop) 0).isBigO_one ℝ
    have h2 := (isBigO_refl (fun z : ℝ ↦ |z| ^ 29) (𝓝 0)).mul h1
    simp only [mul_one] at h2
    exact h2.congr_left fun z ↦ by ring
  have h1 := (h.trans (hpow m hm)).sub
    ((expect_wilsonLoop_square_isBigO y hbip hL η).trans (hpow 30 (by lia)))
  simp only [sub_sub_cancel] at h1
  obtain ⟨C, hC⟩ := h1.bound
  have h2 : ∀ᶠ z : ℝ in 𝓝[>] 0, (81 / 131072 : ℝ) ≤ C * z := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
    have hz1 : (0 : ℝ) < z := hz0
    have h3 : ‖(81 / 131072 : ℂ) * (z : ℂ) ^ 28‖ = 81 / 131072 * z ^ 28 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz1.le]
      norm_num
    rw [h3, norm_pow, Real.norm_eq_abs, abs_abs, abs_of_pos hz1] at hz
    refine le_of_mul_le_mul_right ?_ (pow_pos hz1 28)
    calc _ ≤ _ := hz
      _ = _ := by ring
  have h3 : Filter.Tendsto (fun z : ℝ ↦ C * z) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun z : ℝ ↦ C * z := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := ge_of_tendsto h3 h2
  norm_num at h4

end SquareLoopThree

end LGT

end
