/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.RectangleExpectation

/-!
# The expansion of a Wilson loop in minors of the hopping matrix

For the pure gauge `SU(2)` state of arXiv:1607.08115 with `t = x = 0` on the `L × L` torus the
square of the amplitude is `det (1 + z H(g))`, where `H(g)` hops from a directed link to a directed
link that starts at its end and turns there. The coefficients of `z^k` are the sums of the
principal minors of `k` directed links with colours. A minor is nonzero only if at every vertex its
horizontal and its vertical directed links are used equally often (`LGT.LoopMinor.legUse_eq`), and
its average with a function that changes its sign with some links vanishes unless exactly these
links are used an odd number of times (`LGT.LoopMinor.odd_linkUse`).

Source of the state: arXiv:1607.08115, lines 1543–1604.

## Main definitions

* `LGT.LoopMinor.hop` — the hopping matrix; `LGT.LoopMinor.hopMinor` — its principal minors.
* `LGT.LoopMinor.linkUse` — the number of directed links of a set on a link.

## Main results

* `LGT.LoopMinor.eval_amplitude_sq_eq_det` — the square of the amplitude.
* `LGT.LoopMinor.legUse_eq`, `LGT.LoopMinor.odd_linkUse`, `LGT.LoopMinor.even_linkUse`.
* `LGT.LoopMinor.expect_wilsonLoop_isBigO` — the lowest order of any Wilson loop.
-/

open Finset Matrix ManyBody MeasureTheory Asymptotics Topology Polynomial ManyBody.FibreL2

noncomputable section

namespace LGT

namespace LoopMinor

open PlaquetteExpansion RectangleTransfer RectangleAverage RectangleMinor RectangleExpansion
  FermionicPEPS FermionFock FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus
open scoped FermionFock

open private axisEquiv from LGTLean.Examples.PEPS.HoppingDeterminant

variable {L : ℕ}

/-- The directed links of the torus, with a colour. -/
abbrev HopMode (L : ℕ) : Type :=
  ((ZMod L × ZMod L) × TorusLeg) × Fin 2

/-- **The hopping matrix**: from a directed link to the directed links that start at its end and
turn there. -/
def hop (g : (ZMod L × ZMod L) × Bool → SU2) : Matrix (HopMode L) (HopMode L) ℂ :=
  hopMatrix fun x P Q ↦ stepWeight P Q • doublet (legElement g x P)

theorem hop_apply (g : (ZMod L × ZMod L) × Bool → SU2) (m m' : HopMode L) :
    hop g m m' = if m'.1.1 = nbr m.1.1 m.1.2 then
      stepWeight m.1.2 m'.1.2 * doublet (legElement g m.1.1 m.1.2) m.2 m'.2 else 0 := by
  simp [hop, hopMatrix]

variable [NeZero L]

theorem det_one_add_smul_hop_eq_bridge (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℂ) :
    (1 + z • hop g).det = (1 - z ^ 2 • bridge false g).det := by
  have h4 : (1 + z • hop g).submatrix (axisEquiv false) (axisEquiv false) =
      fromBlocks 1 (z • stepBlock false true g) (z • stepBlock true false g) 1 := by
    ext (⟨⟨x, o⟩, s⟩ | ⟨⟨x, o⟩, s⟩) (⟨⟨y, q⟩, s'⟩ | ⟨⟨y, q⟩, s'⟩) <;>
      simp [axisEquiv, hop, hopMatrix, stepBlock, stepWeight_eq_zero, Matrix.one_apply]
  rw [← det_submatrix_equiv_self (axisEquiv false), h4, det_fromBlocks_one₂₂, bridge,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rfl

/-- **The square of the amplitude is the determinant of the hopping matrix.** -/
theorem eval_amplitude_sq_eq_det {even : ZMod L × ZMod L → Prop} [DecidablePred even]
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℂ) :
    (amplitude even η g).eval z ^ 2 = (1 + z • hop g).det := by
  rw [eval_amplitude_sq_eq_bridge hbip η g false, det_one_add_smul_hop_eq_bridge]

/-- The principal minor of the directed links `T`. -/
def hopMinor (g : (ZMod L × ZMod L) × Bool → SU2) (T : Finset (HopMode L)) : ℂ :=
  ((hop g).submatrix (Subtype.val : T → _) (Subtype.val : T → _)).det

/-- The sum of the principal minors of `k` directed links. -/
def hopMinorSum (g : (ZMod L × ZMod L) × Bool → SU2) (k : ℕ) : ℂ :=
  ∑ T ∈ univ.powersetCard k, hopMinor g T

omit [NeZero L] in
/-- The expansion of `det (1 + z M)` in principal minors. -/
theorem det_one_add_smul_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (z : ℂ) : (1 + z • M).det = ∑ k ∈ range (Fintype.card n + 1),
      (∑ T ∈ univ.powersetCard k,
        (M.submatrix (Subtype.val : T → n) (Subtype.val : T → n)).det) * z ^ k := by
  have h1 : (1 + z • M).det = ((1 + (X : ℂ[X]) • M.map C : Matrix _ _ ℂ[X]).det).eval z := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij, mul_comm z]
  have h2 : ((1 + (X : ℂ[X]) • M.map C : Matrix _ _ ℂ[X]).det).natDegree <
      Fintype.card n + 1 := by
    have h3 := natDegree_det_X_add_C_le M 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), add_comm] at h3
    exact Nat.lt_succ_of_le h3
  rw [h1, eval_eq_sum_range' h2]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_det_one_add_X_smul_eq_sum_minors]

theorem det_one_add_smul_hop (g : (ZMod L × ZMod L) × Bool → SU2) (z : ℂ) :
    (1 + z • hop g).det = ∑ k ∈ range (Fintype.card (HopMode L) + 1), hopMinorSum g k * z ^ k :=
  det_one_add_smul_eq_sum _ _

/-- The minors of the hopping matrix and those of two steps. -/
theorem hopMinorSum_two_mul (g : (ZMod L × ZMod L) × Bool → SU2) (k : ℕ) :
    hopMinorSum g (2 * k) = (-1) ^ k * minorSum false g k := by
  have hcard : Fintype.card (HopMode L) = 2 * modeCount L := by
    simp only [HopMode, modeCount, Fintype.card_prod, Fintype.card_bool]
    ring
  rcases Nat.lt_or_ge (modeCount L) k with hk | hk
  · rw [hopMinorSum, minorSum, powersetCard_eq_empty.mpr (by rw [card_univ, hcard]; lia),
      powersetCard_eq_empty.mpr (by rwa [card_univ]), sum_empty, sum_empty, mul_zero]
  have h1 : (∑ j ∈ range (2 * modeCount L + 1), Polynomial.monomial j (hopMinorSum g j)) =
      ∑ j ∈ range (modeCount L + 1),
        Polynomial.monomial (2 * j) ((-1) ^ j * minorSum false g j) := by
    refine Polynomial.funext fun z ↦ ?_
    have h2 := det_one_add_smul_hop_eq_bridge g z
    rw [det_one_add_smul_hop, sub_eq_add_neg, ← neg_smul, det_one_add_smul_bridge, hcard] at h2
    simp only [eval_finsetSum, eval_monomial, h2]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow, pow_mul]
    ring
  have h3 := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * k)) h1
  simp only [finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range] at h3
  rw [ite_eq_left (by lia)] at h3
  rw [h3, sum_eq_single k (fun j _ hj ↦ ite_eq_right (by lia))
    (fun h ↦ absurd (mem_range.mpr (by lia)) h), ite_eq_left rfl]

/-! ### The balance at a vertex -/

omit [NeZero L] in
/-- The link of a directed link. -/
def linkOf (m : HopMode L) : (ZMod L × ZMod L) × Bool :=
  if m.1.2.2 then (m.1.1, m.1.2.1) else (m.1.1 - unitVec m.1.2.1, m.1.2.1)

/-- The number of directed links of `T` on the link `e`. -/
def linkUse (T : Finset (HopMode L)) (e : (ZMod L × ZMod L) × Bool) : ℕ :=
  (T.filter fun m ↦ linkOf m = e).card

/-- The number of directed links of `T` on the two links of the direction `a` at the vertex `v`. -/
def legUse (T : Finset (HopMode L)) (v : ZMod L × ZMod L) (a : Bool) : ℕ :=
  linkUse T (v, a) + linkUse T (v - unitVec a, a)

omit [NeZero L] in
theorem legUse_eq_sum (T : Finset (HopMode L)) (v : ZMod L × ZMod L) (a : Bool) :
    legUse T v a = ∑ m ∈ T, ((if m.1.1 = v ∧ m.1.2.1 = a then 1 else 0) +
      if nbr m.1.1 m.1.2 = v ∧ m.1.2.1 = a then 1 else 0) := by
  rw [legUse, linkUse, linkUse, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  obtain ⟨⟨x, b, o⟩, s⟩ := m
  by_cases hb : b = a
  · subst hb
    cases o
    · simp [linkOf, nbr, sub_left_inj, add_comm]
    · simp [linkOf, nbr, eq_sub_iff_add_eq]
  · cases o <;> simp [linkOf, hb]

omit [NeZero L] in
/-- **At every vertex the two directions are used equally often** by the directed links of a
nonzero minor. -/
theorem legUse_eq {g : (ZMod L × ZMod L) × Bool → SU2} {T : Finset (HopMode L)}
    (hT : hopMinor g T ≠ 0) (v : ZMod L × ZMod L) (a : Bool) :
    legUse T v a = legUse T v (!a) := by
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero ((det_apply _).symm.trans_ne hT)
  have h1 : ∀ i : T, i.val.1.1 = nbr (σ i).val.1.1 (σ i).val.1.2 ∧
      i.val.1.2.1 = !(σ i).val.1.2.1 := by
    intro i
    have h2 := (prod_ne_zero_iff.mp (right_ne_zero_of_smul hσ)) i (mem_univ i)
    rw [submatrix_apply, hop_apply] at h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.mp h2
    refine ⟨h3, ?_⟩
    by_contra h5
    refine h4 ?_
    rw [stepWeight_eq_zero (by revert h5; cases i.val.1.2.1 <;> cases (σ i).val.1.2.1 <;> simp),
      zero_mul]
  have key : ∀ b, ∑ m ∈ T, (if m.1.1 = v ∧ m.1.2.1 = !b then 1 else 0) =
      ∑ m ∈ T, if nbr m.1.1 m.1.2 = v ∧ m.1.2.1 = b then 1 else 0 := by
    intro b
    rw [← sum_coe_sort T, ← sum_coe_sort T]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [(h1 i).1, (h1 i).2, Bool.not_inj_iff]
  have h2 := key a
  have h3 := key (!a)
  rw [Bool.not_not] at h3
  rw [legUse_eq_sum, legUse_eq_sum, sum_add_distrib, sum_add_distrib, h2, h3, add_comm]

/-! ### The change of the sign of a link -/

omit [NeZero L] in
theorem hopMinor_flip (e : (ZMod L × ZMod L) × Bool) (g : (ZMod L × ZMod L) × Bool → SU2)
    (T : Finset (HopMode L)) :
    hopMinor (flipLink e g) T = (-1) ^ linkUse T e * hopMinor g T := by
  have h1 : (hop (flipLink e g)).submatrix (Subtype.val : T → _) (Subtype.val : T → _) =
      of fun i j ↦ (if linkOf i.val = e then (-1 : ℂ) else 1) *
        (hop g).submatrix (Subtype.val : T → _) (Subtype.val : T → _) i j := by
    ext i j
    rw [of_apply, submatrix_apply, submatrix_apply, hop_apply, hop_apply, doublet_legElement_flip,
      linkOf]
    split_ifs <;> simp
  rw [hopMinor, h1, det_mul_column, hopMinor]
  congr 1
  rw [prod_coe_sort T fun m ↦ if linkOf m = e then (-1 : ℂ) else 1, prod_ite, prod_const,
    prod_const_one, mul_one, linkUse]

section Average

variable {F : ((ZMod L × ZMod L) × Bool → SU2) → ℂ} {T : Finset (HopMode L)}
  {e : (ZMod L × ZMod L) × Bool}

/-- **A link on which `F` changes its sign is used an odd number of times.** -/
theorem odd_linkUse (hF : ∀ g, F (flipLink e g) = -F g)
    (hT : ∫ g, F g * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2) ≠ 0) : Odd (linkUse T e) := by
  by_contra h
  refine hT ?_
  have h1 := integral_flipLink (fun g ↦ F g * hopMinor g T) e
  simp only [hF, hopMinor_flip, (Nat.not_odd_iff_even.mp h).neg_one_pow, one_mul, neg_mul,
    integral_neg] at h1
  exact self_eq_neg.mp h1.symm

/-- **A link on which `F` keeps its value is used an even number of times.** -/
theorem even_linkUse (hF : ∀ g, F (flipLink e g) = F g)
    (hT : ∫ g, F g * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2) ≠ 0) : Even (linkUse T e) := by
  by_contra h
  refine hT ?_
  have h1 := integral_flipLink (fun g ↦ F g * hopMinor g T) e
  simp only [hF, hopMinor_flip, (Nat.not_even_iff_odd.mp h).neg_one_pow, neg_mul, one_mul,
    mul_neg, integral_neg] at h1
  exact self_eq_neg.mp h1.symm

/-- The directions are used equally often if the average does not vanish. -/
theorem legUse_eq_of_integral
    (hT : ∫ g, F g * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2) ≠ 0) (v : ZMod L × ZMod L)
    (a : Bool) : legUse T v a = legUse T v (!a) := by
  obtain ⟨g, hg⟩ : ∃ g, hopMinor g T ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (by simp [h])
  exact legUse_eq hg v a

end Average

omit [NeZero L] in
theorem continuous_hopMinor (T : Finset (HopMode L)) :
    Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ hopMinor g T := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [submatrix_apply, hop_apply]
  split_ifs
  · refine continuous_const.mul (Continuous.matrix_elem (continuous_doublet.comp ?_) _ _)
    simp only [legElement]
    split_ifs <;> fun_prop
  · exact continuous_const

theorem integral_mul_hopMinorSum {F : ((ZMod L × ZMod L) × Bool → SU2) → ℂ} (hF : Continuous F)
    (k : ℕ) : ∫ g, F g * hopMinorSum g k ∂Measure.pi (fun _ ↦ haarSU2) =
      ∑ T ∈ univ.powersetCard k, ∫ g, F g * hopMinor g T ∂Measure.pi (fun _ ↦ haarSU2) := by
  simp only [hopMinorSum, mul_sum]
  exact integral_finsetSum _ fun T _ ↦
    (hF.mul (continuous_hopMinor T)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-! ### The lowest order of a Wilson loop -/

omit [NeZero L] in
theorem continuous_trace_holonomy {x y : ZMod L × ZMod L} (γ : (squareTorus L).Path x y) :
    Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ (doublet (γ.holonomy g)).trace := by
  have h : Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦ γ.holonomy g := by
    induction γ with
    | nil v => exact continuous_const
    | forward e p ih => exact (continuous_apply e).mul ih
    | backward e p ih => exact (continuous_apply e).inv.mul ih
  exact (continuous_doublet.comp h).matrix_trace

/-- **The lowest order of a Wilson loop at small `z`**, for `t = x = 0` and real `z`: if the
averages of the loop with the minors of fewer than `2 k` directed links vanish, then
`⟨W(γ)⟩ = c z^{2k} + O(z^{2k+2})` with the sum `c` of the averages with the minors of `2 k` directed
links. -/
theorem expect_wilsonLoop_isBigO {even : ZMod L × ZMod L → Prop} [DecidablePred even]
    (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)) (η : ℂ)
    {x : ZMod L × ZMod L} (γ : (squareTorus L).Path x x) {k : ℕ}
    (hk : ∀ j < k, ∫ g, (doublet (γ.holonomy g)).trace * hopMinorSum g (2 * j)
      ∂Measure.pi (fun _ ↦ haarSU2) = 0) :
    (fun z : ℝ ↦ expect ((compactSystem (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
          (fun v ↦ stagger (even v) doublet) haarSU2 continuous_doublet).wilsonLoop γ)
        (((torusState hbip η 0 0 z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η 0 0 z).projectedState) -
      (∫ g, (doublet (γ.holonomy g)).trace * hopMinorSum g (2 * k)
        ∂Measure.pi (fun _ ↦ haarSU2)) * (z : ℂ) ^ (2 * k)) =O[𝓝 0] fun z ↦ |z| ^ (2 * k + 2) := by
  have hone : ‖(1 : Fock (FermionicPEPS.Mode (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))‖ = 1 := by
    have h := coe_norm_sq_eq_fockInner (1 : Fock (FermionicPEPS.Mode
      (fun _ : ZMod L × ZMod L ↦ Fin 2)
      (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) fun _ ↦ Fin 2))
    rw [fockInner_one_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)
  let W : ((ZMod L × ZMod L) × Bool → SU2) → ℂ := fun g ↦ (doublet (γ.holonomy g)).trace
  have hW : Continuous W := continuous_trace_holonomy γ
  let m : ℕ → ℂ := fun k ↦ ∫ g : (ZMod L × ZMod L) × Bool → SU2,
    W g * minorSum false g k ∂Measure.pi (fun _ ↦ haarSU2)
  let n : ℕ → ℂ := fun k ↦ ∫ g : (ZMod L × ZMod L) × Bool → SU2,
    1 * minorSum false g k ∂Measure.pi (fun _ ↦ haarSU2)
  let P : ℂ[X] := ∑ k ∈ range (modeCount L + 1), monomial k (m k)
  let Q : ℂ[X] := ∑ k ∈ range (modeCount L + 1), monomial k (n k)
  have hm : ∀ j, m j = (-1) ^ j * ∫ g, W g * hopMinorSum g (2 * j)
      ∂Measure.pi (fun _ ↦ haarSU2) := fun j ↦ by
    have h1 : ∀ g, W g * hopMinorSum g (2 * j) = (-1) ^ j * (W g * minorSum false g j) :=
      fun g ↦ by rw [hopMinorSum_two_mul]; ring
    simp only [h1, integral_const_mul]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hmz : ∀ j, modeCount L < j → m j = 0 := fun j hj ↦ by
    have h1 : ∀ g : (ZMod L × ZMod L) × Bool → SU2, minorSum false g j = 0 := fun g ↦ by
      rw [minorSum, powersetCard_eq_empty.mpr (by rwa [card_univ]), sum_empty]
    simp [m, h1]
  have hPc : ∀ j, P.coeff j = m j := fun j ↦ by
    simp only [P]
    rw [coeff_sum_monomial]
    split_ifs with h
    · rfl
    · exact (hmz j (by lia)).symm
  have hQ : Q.coeff 0 = 1 := by
    simp only [Q]
    rw [coeff_sum_monomial, ite_eq_left (Nat.succ_pos _)]
    simp [n, minorSum_zero]
  have hP : ∀ j < k, P.coeff j = 0 := fun j hj ↦ by
    rw [hPc, hm, hk j hj, mul_zero]
  have main := (isBigO_eval_div_eval hQ hP).comp_tendsto (k := fun z : ℝ ↦ -(z : ℂ) ^ 2)
    (l' := 𝓝 0) (by
      have h1 : Continuous fun z : ℝ ↦ -(z : ℂ) ^ 2 := by fun_prop
      simpa using h1.tendsto 0)
  refine (main.congr (fun z ↦ ?_) fun z ↦ ?_)
  · simp only [Function.comp_apply]
    rw [CompactGroup.expect_wilsonLoop]
    have h1 : ∀ g : (ZMod L × ZMod L) × Bool → SU2,
        ‖(torusState hbip η 0 0 z).projectedState g‖ ^ 2 =
        ‖(amplitude even η g).eval (z : ℂ)‖ ^ 2 := fun g ↦ by
      rw [torusState_projectedState, norm_smul, hone, mul_one]
    have h2 : ((∫ g, ‖(amplitude even η g).eval (z : ℂ)‖ ^ 2
        ∂Measure.pi (fun _ ↦ haarSU2) : ℝ) : ℂ) = Q.eval (-(z : ℂ) ^ 2) := by
      rw [← integral_complex_ofReal]
      simp only [norm_eval_amplitude_sq hbip]
      rw [← integral_mul_eval_amplitude_sq hbip η false continuous_const]
      simp only [one_mul]
    have h3 : ∫ g, W g * (density (Measure.pi fun _ ↦ haarSU2)
        (torusState hbip η 0 0 z).projectedState g : ℂ) ∂Measure.pi (fun _ ↦ haarSU2) =
          P.eval (-(z : ℂ) ^ 2) / Q.eval (-(z : ℂ) ^ 2) := by
      simp only [density, h1, Complex.ofReal_div, h2, norm_eval_amplitude_sq hbip, ← mul_div_assoc]
      rw [integral_div, integral_mul_eval_amplitude_sq hbip η false hW]
    rw [h3, hPc, hm, neg_pow ((z : ℂ) ^ 2), ← pow_mul]
    refine congrArg _ ?_
    change _ = (∫ g, W g * hopMinorSum g (2 * k) ∂Measure.pi (fun _ ↦ haarSU2)) * _
    have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (∫ g, W g * hopMinorSum g (2 * k) ∂Measure.pi (fun _ ↦ haarSU2)) *
      (z : ℂ) ^ (2 * k) * h4
  · simp only [Function.comp_apply]
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
    ring_nf

end LoopMinor

end LGT

end
