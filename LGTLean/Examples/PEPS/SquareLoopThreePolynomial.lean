/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.EntryAverage
import LGTLean.Examples.PEPS.LoopPattern
import LGTLean.Examples.PEPS.PlaquetteExpectation

/-!
# The determinant and the averages for the `3 × 3` Wilson loop

The hops around a `3 × 3` square, between the links from its boundary to the four inner vertices,
form two cycles of four `2 × 2` blocks. This file computes the determinant of such a cycle and the
averages over the group elements of its corners and of its sides.

## Main results

* `LGT.SquareLoopThree.det_ringFour` — the determinant of a cycle of four blocks.
* `LGT.SquareLoopThree.integral_trace_mul_trace_ring` — the average over the sides and the corners.
-/

open Finset Matrix MeasureTheory

noncomputable section

namespace LGT

namespace SquareLoopThree

open EntryAverage RectangleAverage RectangleTransfer RectangleExpansion SU2Half SU2Irreps
  PlaquetteExpansion FermionicPEPS.SU2 FermionicPEPS.GaugedSU2 LoopPattern

/-! ### A cycle of four blocks -/

/-- The blocks `a k` at `k` and `b k` from `k` to `k + 1`. -/
def ringFour (a b : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  of fun p q ↦ (if q.1 = p.1 then a p.1 p.2 q.2 else 0) +
    if q.1 = p.1 + 1 then b p.1 p.2 q.2 else 0

/-- The four blocks one after the other. -/
def ringIndex : (((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Empty) ⊕ Fin 2 → Fin 4 × Fin 2 :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (Prod.mk 0) (Prod.mk 1)) (Prod.mk 2)) Empty.elim)
    (Prod.mk 3)

theorem det_ringFour_one (b : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (ringFour (fun _ ↦ 1) b).det = (1 - b 0 * b 1 * b 2 * b 3).det := by
  have hb : ringIndex.Bijective := by decide +kernel
  have h := det_one_add_smul_cycleBlocks (b 0) (b 1) (b 2) (b 3) (0 : Matrix (Fin 2) Empty ℂ) 0 1
  simp only [one_pow, one_smul, Matrix.zero_mul, add_zero] at h
  rw [← h, ← det_submatrix_equiv_self (Equiv.ofBijective _ hb)]
  congr 1
  ext ((((i | i) | i) | i) | i) ((((j | j) | j) | j) | j) <;>
    first
    | exact i.elim
    | exact j.elim
    | simp [ringFour, ringIndex, cycleBlocks, Matrix.one_apply]

theorem det_ringFour_diagonal (a : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (ringFour a 0).det = ∏ k, (a k).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin 4) (Fin 2))
    (blockDiagonal a)]
  congr 1
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [ringFour, blockDiagonal_apply, eq_comm]

theorem ringFour_mul (a b : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    ringFour a 0 * ringFour (fun _ ↦ 1) b = ringFour a fun k ↦ a k * b k := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [ringFour, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Pi.zero_apply,
    Matrix.zero_apply, ite_self, add_zero]
  rw [sum_eq_single k (fun m _ hm ↦ by simp [ite_eq_right hm]) (by simp)]
  by_cases h1 : l = k <;> by_cases h2 : l = k + 1 <;>
    simp [h1, h2, Matrix.one_apply]

theorem det_ringFour_of_ne_zero (a b : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ k, (a k).det ≠ 0) :
    (ringFour a b).det = ∏ k, (a k).det - ((a 0).adjugate * b 0 * ((a 1).adjugate * b 1) *
      ((a 2).adjugate * b 2) * ((a 3).adjugate * b 3)).trace + ∏ k, (b k).det := by
  have h1 : ∀ k, a k * ((a k).det⁻¹ • ((a k).adjugate * b k)) = b k := fun k ↦ by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ (ha k), one_smul]
  have h2 := ringFour_mul a fun k ↦ (a k).det⁻¹ • ((a k).adjugate * b k)
  simp only [h1] at h2
  have h3 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (1 - X).det = 1 - X.trace + X.det := fun X ↦ by
    simp [det_fin_two, trace_fin_two]
    ring
  have h4 : ∀ k, (a k).adjugate.det = (a k).det := fun k ↦ by
    simp [det_fin_two, adjugate_fin_two]
    ring
  rw [← h2, det_mul, det_ringFour_diagonal, det_ringFour_one, h3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, det_smul, det_mul,
    Fintype.card_fin, h4, smul_eq_mul, Fin.prod_univ_four]
  have h5 := ha 0
  have h6 := ha 1
  have h7 := ha 2
  have h8 := ha 3
  field_simp

/-- **The determinant of a cycle of four blocks.** -/
theorem det_ringFour (a b : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (ringFour a b).det = ∏ k, (a k).det - ((a 0).adjugate * b 0 * ((a 1).adjugate * b 1) *
      ((a 2).adjugate * b 2) * ((a 3).adjugate * b 3)).trace + ∏ k, (b k).det := by
  let c : ℂ → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun ε k ↦ a k + ε • 1
  have hc : ∀ k, Continuous fun ε ↦ c ε k := fun k ↦ by fun_prop
  have hf : ∀ k, {ε | (c ε k).det = 0}.Finite := by
    intro k
    let p : Polynomial ℂ := .X ^ 2 + .C (a k).trace * .X + .C (a k).det
    have hp : p ≠ 0 := by
      intro h
      have := congrArg (fun q : Polynomial ℂ ↦ q.coeff 2) h
      simp [p] at this
    refine (Polynomial.finite_setOfPred_isRoot hp).subset fun ε hε ↦ ?_
    have h1 : p.eval ε = (c ε k).det := by
      simp [p, c, det_fin_two, trace_fin_two]
      ring
    exact h1.trans hε
  have hd : Dense {ε | ∀ k, (c ε k).det ≠ 0} := by
    have h1 : {ε | ∀ k, (c ε k).det ≠ 0} = Set.univ \ ⋃ k, {ε | (c ε k).det = 0} := by
      ext ε
      simp
    rw [h1]
    exact dense_univ.sdiff_finite (Set.finite_iUnion hf)
  have hl : Continuous fun ε ↦ (ringFour (c ε) b).det := by
    refine Continuous.matrix_det (continuous_matrix fun p q ↦ ?_)
    simp only [ringFour, of_apply]
    split_ifs
    · exact ((hc _).matrix_elem _ _).add continuous_const
    · exact ((hc _).matrix_elem _ _).add continuous_const
    · fun_prop
    · fun_prop
  have hr : Continuous fun ε ↦ ∏ k, (c ε k).det - ((c ε 0).adjugate * b 0 *
      ((c ε 1).adjugate * b 1) * ((c ε 2).adjugate * b 2) * ((c ε 3).adjugate * b 3)).trace +
        ∏ k, (b k).det := by
    have h1 := fun k ↦ (hc k).matrix_adjugate
    have h2 := fun k ↦ (hc k).matrix_det
    exact ((continuous_finsetProd _ fun k _ ↦ h2 k).sub (((((h1 0).matrix_mul
      continuous_const).matrix_mul ((h1 1).matrix_mul continuous_const)).matrix_mul
        ((h1 2).matrix_mul continuous_const)).matrix_mul
          ((h1 3).matrix_mul continuous_const)).matrix_trace).add continuous_const
  have h := congrFun (hl.ext_on hd hr fun ε hε ↦ det_ringFour_of_ne_zero (c ε) b hε) 0
  simpa [c] using h

/-! ### The averages -/

/-- **The average of a conjugate**, `∫ g⁻¹ K g dg = ½ tr K`. -/
theorem integral_trace_conj (K R : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ g, ((doublet g).adjugate * K * doublet g * R).trace ∂haarSU2 =
      1 / 2 * (K.trace * R.trace) := by
  have h0 : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j,
      X.adjugate i j = entrySign i * entrySign j * X j.rev i.rev := fun X i j ↦ by
    rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [entrySign]
  have h1 : ∀ g, ((doublet g).adjugate * K * doublet g * R).trace =
      ∑ s : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        entrySign s.1 * entrySign s.2.1 * K s.2.1 s.2.2.1 * R s.2.2.2 s.1 *
          (doublet g s.2.1.rev s.1.rev * doublet g s.2.2.1 s.2.2.2) := by
    intro g
    generalize doublet g = X
    simp only [trace, diag_apply, Matrix.mul_apply, h0, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  simp only [h1]
  refine (integral_finsetSum _ fun s _ ↦ (((continuous_doublet.matrix_elem _ _).mul
    (continuous_doublet.matrix_elem _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _).trans ?_
  refine (sum_congr rfl fun s _ ↦ (integral_const_mul _ _).trans
    (congrArg _ (integral_entry_mul_entry _ _ _ _))).trans ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [entrySign, trace_fin_two]
  ring

/-- The average over one of several group elements. -/
theorem integral_eq_of_update {E : Type*} [Fintype E] [DecidableEq E] {F G : (E → SU2) → ℂ}
    (hF : Continuous F) (e : E)
    (h : ∀ v, ∫ x, F (Function.update v e x) ∂haarSU2 = G v) :
    ∫ v, F v ∂Measure.pi (fun _ ↦ haarSU2) = ∫ v, G v ∂Measure.pi (fun _ ↦ haarSU2) := by
  rw [integral_eq_integral_update hF e]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  exact (integral_mul_right_eq_self (μ := haarSU2) (fun x ↦ F (Function.update v e x)) (v e)).trans
    (h v)

variable (n : SU2 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : SU2 → ℂ)

/-- The trace around a ring of corners with the matrices `n` and sides. -/
def ringTrace (v : Fin 4 × Bool → SU2) : ℂ :=
  (n (v (0, false)) * doublet (v (0, true)) * (n (v (1, false)) * doublet (v (1, true))) *
    (n (v (2, false)) * doublet (v (2, true))) * (n (v (3, false)) * doublet (v (3, true)))).trace

/-- The product of functions of the corners. -/
def cornerProd (θ : SU2 → ℂ) (v : Fin 4 × Bool → SU2) : ℂ :=
  θ (v (0, false)) * θ (v (1, false)) * θ (v (2, false)) * θ (v (3, false))

theorem integral_cornerProd (θ : SU2 → ℂ) :
    ∫ v, cornerProd θ v ∂Measure.pi (fun _ ↦ haarSU2) = (∫ x, θ x ∂haarSU2) ^ 4 := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 × Bool ↦ haarSU2)
    fun (i : Fin 4 × Bool) (x : SU2) ↦ if i.2 then 1 else θ x
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false,
    one_mul, integral_const, probReal_univ, one_smul, prod_const, card_univ, Fintype.card_fin] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp [cornerProd, Fin.prod_univ_four]

/-- The cyclic order of the first step of the average. -/
theorem trace_ring_rotate (n₀ m₀ n₁ m₁ n₂ m₂ n₃ c₃ m₂' c₂ m₁' c₁ m₀' c₀ :
    Matrix (Fin 2) (Fin 2) ℂ) :
    (n₀ * m₀ * (n₁ * m₁) * (n₂ * m₂) * n₃ *
      (c₃ * (m₂' * c₂ * (m₁' * c₁ * (m₀' * c₀))))).trace =
    (m₀' * (c₀ * n₀) * m₀ *
      (n₁ * m₁ * (n₂ * m₂) * n₃ * c₃ * (m₂' * c₂) * (m₁' * c₁))).trace := by
  rw [show n₀ * m₀ * (n₁ * m₁) * (n₂ * m₂) * n₃ * (c₃ * (m₂' * c₂ * (m₁' * c₁ * (m₀' * c₀)))) =
    (n₀ * m₀ * (n₁ * m₁) * (n₂ * m₂) * n₃ * (c₃ * (m₂' * c₂ * (m₁' * c₁)))) * (m₀' * c₀) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The average over the sides and the corners** of the trace around the ring of the group
elements with the trace around the ring of the matrices `n`. -/
theorem integral_trace_mul_trace_ring (hn : Continuous n) (hψ : Continuous ψ) :
    ∫ v, ringTrace (fun x ↦ doublet x) v * (ringTrace n v * cornerProd ψ v)
        ∂Measure.pi (fun _ ↦ haarSU2) =
      1 / 16 * (∫ x, ((doublet x).adjugate * n x).trace * ψ x ∂haarSU2) ^ 4 := by
  have hv : ∀ e, Continuous fun v : Fin 4 × Bool → SU2 ↦ doublet (v e) := fun e ↦
    continuous_doublet.comp (continuous_apply e)
  have ha := fun e ↦ (hv e).matrix_adjugate
  have hn' : ∀ e, Continuous fun v : Fin 4 × Bool → SU2 ↦ n (v e) := fun e ↦
    hn.comp (continuous_apply e)
  have hp : Continuous (cornerProd ψ) := by
    unfold cornerProd
    fun_prop
  have h1 : ∀ (A A' B B' : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
      ∫ x, (A * (A' * doublet x)).trace * ((B * (B' * doublet x)).trace * c) ∂haarSU2 =
        1 / 2 * ((A * A').adjugate * (B * B')).trace * c := fun A A' B B' c ↦ by
    rw [← integral_trace_mul_trace, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm (A * A'), trace_mul_comm (B * B'), mul_assoc]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ (K R : Matrix (Fin 2) (Fin 2) ℂ) (c c' : ℂ),
      ∫ x, c * (((doublet x).adjugate * K * doublet x * R).trace * c') ∂haarSU2 =
        c * (1 / 2 * (K.trace * R.trace) * c') := fun K R c c' ↦ by
    rw [integral_const_mul, integral_mul_const, integral_trace_conj]
  let G1 : (Fin 4 × Bool → SU2) → ℂ := fun v ↦ ((doublet (v (0, true))).adjugate *
    ((doublet (v (0, false))).adjugate * n (v (0, false))) * doublet (v (0, true)) *
      (n (v (1, false)) * doublet (v (1, true)) * (n (v (2, false)) * doublet (v (2, true))) *
        n (v (3, false)) * (doublet (v (3, false))).adjugate *
          ((doublet (v (2, true))).adjugate * (doublet (v (2, false))).adjugate) *
            ((doublet (v (1, true))).adjugate * (doublet (v (1, false))).adjugate))).trace *
              cornerProd ψ v
  let κ : SU2 → ℂ := fun x ↦ ((doublet x).adjugate * n x).trace
  let G2 : (Fin 4 × Bool → SU2) → ℂ := fun v ↦ ((doublet (v (1, true))).adjugate *
    ((doublet (v (1, false))).adjugate * n (v (1, false))) * doublet (v (1, true)) *
      (n (v (2, false)) * doublet (v (2, true)) *
        n (v (3, false)) * (doublet (v (3, false))).adjugate *
          ((doublet (v (2, true))).adjugate * (doublet (v (2, false))).adjugate))).trace *
              (κ (v (0, false)) * cornerProd ψ v)
  let G3 : (Fin 4 × Bool → SU2) → ℂ := fun v ↦ ((doublet (v (2, true))).adjugate *
    ((doublet (v (2, false))).adjugate * n (v (2, false))) * doublet (v (2, true)) *
      (n (v (3, false)) * (doublet (v (3, false))).adjugate)).trace *
              (κ (v (0, false)) * κ (v (1, false)) * cornerProd ψ v)
  have hκ : Continuous κ := (continuous_doublet.matrix_adjugate.matrix_mul hn).matrix_trace
  have hκ' : ∀ e, Continuous fun v : Fin 4 × Bool → SU2 ↦ κ (v e) := fun e ↦
    hκ.comp (continuous_apply e)
  have c1 : Continuous G1 := by
    refine Continuous.mul (Continuous.matrix_trace ?_) hp
    fun_prop
  have c2 : Continuous G2 := by
    refine Continuous.mul (Continuous.matrix_trace ?_) (by fun_prop)
    fun_prop
  have c3 : Continuous G3 := by
    refine Continuous.mul (Continuous.matrix_trace ?_) (by fun_prop)
    fun_prop
  have s1 : ∫ v, ringTrace (fun x ↦ doublet x) v * (ringTrace n v * cornerProd ψ v)
      ∂Measure.pi (fun _ ↦ haarSU2) = ∫ v, 1 / 2 * G1 v ∂Measure.pi (fun _ ↦ haarSU2) := by
    refine integral_eq_of_update ?_ (3, true) fun v ↦ ?_
    · unfold ringTrace
      refine Continuous.mul (Continuous.matrix_trace ?_) (Continuous.mul
        (Continuous.matrix_trace ?_) hp) <;> fun_prop
    · simp only [ringTrace, cornerProd, G1]
      have hu : ∀ e x, e ≠ (3, true) → Function.update v (3, true) x e = v e := fun e x h ↦
        Function.update_of_ne h _ _
      simp only [Function.update_self,
      hu _ _ (show ((0, false) : Fin 4 × Bool) ≠ (3, true) by decide),
        hu _ _ (show ((1, false) : Fin 4 × Bool) ≠ (3, true) by decide),
        hu _ _ (show ((2, false) : Fin 4 × Bool) ≠ (3, true) by decide),
        hu _ _ (show ((3, false) : Fin 4 × Bool) ≠ (3, true) by decide),
        hu _ _ (show ((0, true) : Fin 4 × Bool) ≠ (3, true) by decide),
        hu _ _ (show ((1, true) : Fin 4 × Bool) ≠ (3, true) by decide),
        hu _ _ (show ((2, true) : Fin 4 × Bool) ≠ (3, true) by decide)]
      rw [h1, trace_mul_comm]
      simp only [adjugate_mul_distrib, trace_ring_rotate]
      ring
  have s2 : ∫ v, 1 / 2 * G1 v ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ v, 1 / 4 * G2 v ∂Measure.pi (fun _ ↦ haarSU2) := by
    refine integral_eq_of_update (continuous_const.mul c1) (0, true) fun v ↦ ?_
    simp only [cornerProd, G1, G2]
    have hu : ∀ e x, e ≠ (0, true) → Function.update v (0, true) x e = v e := fun e x h ↦
      Function.update_of_ne h _ _
    simp only [Function.update_self,
      hu _ _ (show ((0, false) : Fin 4 × Bool) ≠ (0, true) by decide),
      hu _ _ (show ((1, false) : Fin 4 × Bool) ≠ (0, true) by decide),
      hu _ _ (show ((2, false) : Fin 4 × Bool) ≠ (0, true) by decide),
      hu _ _ (show ((3, false) : Fin 4 × Bool) ≠ (0, true) by decide),
      hu _ _ (show ((1, true) : Fin 4 × Bool) ≠ (0, true) by decide),
      hu _ _ (show ((2, true) : Fin 4 × Bool) ≠ (0, true) by decide)]
    rw [h2, trace_mul_comm (_ * _) (_ * _)]
    simp only [Matrix.mul_assoc, κ]
    ring
  have s3 : ∫ v, 1 / 4 * G2 v ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ v, 1 / 8 * G3 v ∂Measure.pi (fun _ ↦ haarSU2) := by
    refine integral_eq_of_update (continuous_const.mul c2) (1, true) fun v ↦ ?_
    simp only [cornerProd, G2, G3]
    have hu : ∀ e x, e ≠ (1, true) → Function.update v (1, true) x e = v e := fun e x h ↦
      Function.update_of_ne h _ _
    simp only [Function.update_self,
      hu _ _ (show ((0, false) : Fin 4 × Bool) ≠ (1, true) by decide),
      hu _ _ (show ((1, false) : Fin 4 × Bool) ≠ (1, true) by decide),
      hu _ _ (show ((2, false) : Fin 4 × Bool) ≠ (1, true) by decide),
      hu _ _ (show ((3, false) : Fin 4 × Bool) ≠ (1, true) by decide),
      hu _ _ (show ((2, true) : Fin 4 × Bool) ≠ (1, true) by decide)]
    rw [h2, trace_mul_comm (_ * _) (_ * _)]
    simp only [Matrix.mul_assoc, κ]
    ring
  have s4 : ∫ v, 1 / 8 * G3 v ∂Measure.pi (fun _ ↦ haarSU2) =
      ∫ v, 1 / 16 * cornerProd (fun x ↦ κ x * ψ x) v ∂Measure.pi (fun _ ↦ haarSU2) := by
    refine integral_eq_of_update (continuous_const.mul c3) (2, true) fun v ↦ ?_
    simp only [cornerProd, G3]
    have hu : ∀ e x, e ≠ (2, true) → Function.update v (2, true) x e = v e := fun e x h ↦
      Function.update_of_ne h _ _
    simp only [Function.update_self,
      hu _ _ (show ((0, false) : Fin 4 × Bool) ≠ (2, true) by decide),
      hu _ _ (show ((1, false) : Fin 4 × Bool) ≠ (2, true) by decide),
      hu _ _ (show ((2, false) : Fin 4 × Bool) ≠ (2, true) by decide),
      hu _ _ (show ((3, false) : Fin 4 × Bool) ≠ (2, true) by decide)]
    rw [h2, trace_mul_comm (n _) _]
    simp only [κ]
    ring
  rw [s1, s2, s3, s4, integral_const_mul, integral_cornerProd]

/-! ### The average of the square of the determinant -/

/-- The matrix `1 + u g` of a corner. -/
def shifted (u : ℂ) (x : SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + u • doublet x

theorem continuous_shifted (u : ℂ) : Continuous (shifted u) :=
  continuous_const.add (continuous_doublet.const_smul u)

theorem det_shifted (u : ℂ) (x : SU2) :
    (shifted u x).det = 1 + u * (doublet x).trace + u ^ 2 := by
  have h : (doublet x).det = 1 := x.property.2
  rw [det_fin_two] at h
  simp only [shifted, det_fin_two, trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
  linear_combination u ^ 2 * h

theorem trace_adjugate_mul_shifted (u : ℂ) (x : SU2) :
    ((doublet x).adjugate * shifted u x).trace = (doublet x).trace + 2 * u := by
  rw [shifted, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, adjugate_doublet_mul, trace_add,
    trace_adjugate_two, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem integral_trace_doublet : ∫ x, (doublet x).trace ∂haarSU2 = 0 := by
  simp only [trace_fin_two]
  rw [integral_add, integral_entry, integral_entry, add_zero] <;>
    exact (continuous_doublet.matrix_elem _ _).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_corner (u : ℂ) :
    ∫ x, ((doublet x).adjugate * shifted u x).trace * (shifted u x).det ∂haarSU2 =
      3 * u + 2 * u ^ 3 := by
  have h : ∀ x, ((doublet x).adjugate * shifted u x).trace * (shifted u x).det =
      u * ((doublet x).trace * (doublet x).trace) + (1 + 3 * u ^ 2) * (doublet x).trace +
        (2 * u + 2 * u ^ 3) := fun x ↦ by
    rw [trace_adjugate_mul_shifted, det_shifted]
    ring
  have h1 : Continuous fun x ↦ (doublet x).trace := continuous_doublet.matrix_trace
  have hi : ∀ f : SU2 → ℂ, Continuous f → Integrable f haarSU2 := fun f hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [h]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), integral_add (hi _ (by fun_prop))
    (hi _ (by fun_prop)), integral_const_mul, integral_const_mul, integral_trace_doublet_mul_self,
    integral_trace_doublet, integral_const, probReal_univ, one_smul]
  ring

theorem integral_corner_one (u : ℂ) :
    ∫ x, ((doublet x).adjugate * shifted u x).trace * 1 ∂haarSU2 = 2 * u := by
  have h1 : Continuous fun x ↦ (doublet x).trace := continuous_doublet.matrix_trace
  simp only [trace_adjugate_mul_shifted, mul_one]
  rw [integral_add (h1.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_trace_doublet, integral_const, probReal_univ, one_smul, zero_add]

/-- The change of the sign of the side `0`. -/
def flipSide (v : Fin 4 × Bool → SU2) : Fin 4 × Bool → SU2 :=
  Pi.mulSingle (0, true) minusOne * v

theorem integral_eq_zero_of_flip {F : (Fin 4 × Bool → SU2) → ℂ} (h : ∀ v, F (flipSide v) = -F v) :
    ∫ v, F v ∂Measure.pi (fun _ ↦ haarSU2) = 0 := by
  have h1 := integral_mul_left_eq_self (μ := Measure.pi fun _ : Fin 4 × Bool ↦ haarSU2) F
    (Pi.mulSingle (0, true) minusOne)
  have h2 : ∀ v, F (Pi.mulSingle (0, true) minusOne * v) = -F v := h
  simp only [h2, integral_neg] at h1
  exact self_eq_neg.mp h1.symm

theorem flipSide_of_ne {e : Fin 4 × Bool} (he : e ≠ (0, true)) (v : Fin 4 × Bool → SU2) :
    flipSide v e = v e := by
  rw [flipSide, Pi.mul_apply, Pi.mulSingle_eq_of_ne he, one_mul]

theorem ringTrace_flipSide (n : SU2 → Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 × Bool → SU2) :
    ringTrace n (flipSide v) = -ringTrace n v := by
  have h : doublet (flipSide v (0, true)) = -doublet (v (0, true)) := by
    rw [flipSide, Pi.mul_apply, Pi.mulSingle_eq_same, map_mul, doublet_minusOne, Matrix.neg_mul,
      Matrix.one_mul]
  simp only [ringTrace, h, flipSide_of_ne (show ((_, false) : Fin 4 × Bool) ≠ (0, true) by simp),
    flipSide_of_ne (show ((1, true) : Fin 4 × Bool) ≠ (0, true) by decide),
    flipSide_of_ne (show ((2, true) : Fin 4 × Bool) ≠ (0, true) by decide),
    flipSide_of_ne (show ((3, true) : Fin 4 × Bool) ≠ (0, true) by decide),
    Matrix.mul_neg, Matrix.neg_mul, trace_neg]

theorem cornerProd_flipSide (ψ : SU2 → ℂ) (v : Fin 4 × Bool → SU2) :
    cornerProd ψ (flipSide v) = cornerProd ψ v := by
  simp only [cornerProd, flipSide_of_ne (show ((_, false) : Fin 4 × Bool) ≠ (0, true) by simp)]

/-- The determinant of one of the two cycles of hops. -/
def cycleDet (u c : ℂ) (v : Fin 4 × Bool → SU2) : ℂ :=
  cornerProd (fun x ↦ (shifted u x).det) v + c * ringTrace (shifted u) v + c ^ 2

theorem continuous_ringTrace {n : SU2 → Matrix (Fin 2) (Fin 2) ℂ} (hn : Continuous n) :
    Continuous (ringTrace n) := by
  have hv : ∀ e, Continuous fun v : Fin 4 × Bool → SU2 ↦ doublet (v e) := fun e ↦
    continuous_doublet.comp (continuous_apply e)
  have hn' : ∀ e, Continuous fun v : Fin 4 × Bool → SU2 ↦ n (v e) := fun e ↦
    hn.comp (continuous_apply e)
  unfold ringTrace
  exact Continuous.matrix_trace (by fun_prop)

theorem continuous_cornerProd {ψ : SU2 → ℂ} (hψ : Continuous ψ) : Continuous (cornerProd ψ) := by
  have h : ∀ e, Continuous fun v : Fin 4 × Bool → SU2 ↦ ψ (v e) := fun e ↦
    hψ.comp (continuous_apply e)
  exact (((h _).mul (h _)).mul (h _)).mul (h _)

theorem continuous_cycleDet (u c : ℂ) : Continuous (cycleDet u c) := by
  have h1 := continuous_ringTrace (continuous_shifted u)
  have h2 := continuous_cornerProd (continuous_shifted u).matrix_det
  exact (h2.add (continuous_const.mul h1)).add continuous_const

/-- **The average of the trace around the ring with the square of the determinant of a cycle.** -/
theorem integral_ringTrace_mul_cycleDet_sq (u c : ℂ) :
    ∫ v, ringTrace (fun x ↦ doublet x) v * cycleDet u c v ^ 2 ∂Measure.pi (fun _ ↦ haarSU2) =
      c / 8 * (3 * u + 2 * u ^ 3) ^ 4 + c ^ 3 / 8 * (2 * u) ^ 4 := by
  let W := ringTrace fun x ↦ doublet x
  let T := ringTrace (shifted u)
  let Δ := cornerProd fun x ↦ (shifted u x).det
  let F : (Fin 4 × Bool → SU2) → ℂ := fun v ↦ W v * (Δ v ^ 2 + 2 * c ^ 2 * Δ v + c ^ 4 +
    c ^ 2 * T v ^ 2)
  have hW : Continuous W := continuous_ringTrace continuous_doublet
  have hT : Continuous T := continuous_ringTrace (continuous_shifted u)
  have hd : Continuous fun x ↦ (shifted u x).det := (continuous_shifted u).matrix_det
  have hΔ : Continuous Δ := continuous_cornerProd hd
  have hi : ∀ f : (Fin 4 × Bool → SU2) → ℂ, Continuous f →
      Integrable f (Measure.pi fun _ ↦ haarSU2) := fun f hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : ∫ v, F v ∂Measure.pi (fun _ ↦ haarSU2) = 0 := by
    refine integral_eq_zero_of_flip fun v ↦ ?_
    simp only [F, W, T, Δ, ringTrace_flipSide, cornerProd_flipSide]
    ring
  have h1 := integral_trace_mul_trace_ring (shifted u) _ (continuous_shifted u) hd
  have h2 := integral_trace_mul_trace_ring (shifted u) _ (continuous_shifted u)
    (continuous_const (y := (1 : ℂ)))
  rw [integral_corner] at h1
  rw [integral_corner_one] at h2
  have h3 : ∀ v, W v * cycleDet u c v ^ 2 = F v + 2 * c * (W v * (T v * Δ v)) +
      2 * c ^ 3 * (W v * (T v * cornerProd (fun _ ↦ 1) v)) := fun v ↦ by
    simp only [cycleDet, F, W, T, Δ, cornerProd]
    ring
  have h4 : Continuous (cornerProd fun _ ↦ (1 : ℂ)) := continuous_cornerProd continuous_const
  refine (integral_congr_ae (.of_forall h3)).trans ?_
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), integral_add (hi _ (by fun_prop))
    (hi _ (by fun_prop)), h0, integral_const_mul, integral_const_mul, h1, h2]
  ring

end SquareLoopThree

end LGT

end
