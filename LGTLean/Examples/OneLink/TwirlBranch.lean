/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.CornerLabel
import QICLean.Representation.Twirl.FiniteGroupUnitaryAverage

/-!
# The unitary twirl of an operator symmetric in all slots but one

Let `B` be an operator on `(ℂ^N)^{⊗(m+1)}` that commutes with the permutations of the first `m`
factors, `T(B) = ∫ U^{⊗(m+1)} B U^{†⊗(m+1)} dU`.  Since the restriction of a representation of
`S_{m+1}` to `S_m` is multiplicity free, `T(B)` is a scalar on each branch projection `Π_{λ n}`
(`exists_twirl_mul_branch`), and

`Tr (A T(B)) = ∑_{λ, n} Tr (A Π_{λ n}) Tr (B Π_{λ n}) / (f^n s_λ(1^N))`

for every `A` (`trace_mul_twirl`).
-/

open Finset Matrix PermutationRepresentation TensorPower MeasureTheory

namespace LGT.OneLink

variable {N m k : ℕ}

/-- The branch projection `Π_{λ n}`. -/
noncomputable def branchOp (N : ℕ) (l : IrrepLabel (Equiv.Perm (Fin (m + 1))))
    (n : IrrepLabel (Equiv.Perm (Fin m))) :
    Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ :=
  groupAlgebraRep (copyPerm (Fin N) (m + 1)) (branchElt l n)

/-- An idempotent matrix of rank one is `v wᵀ` with `wᵀ v = 1`. -/
theorem exists_vecMulVec_of_rank_one {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : B * B = B)
    (h1 : Module.finrank ℂ (LinearMap.range (toLin' B)) = 1) :
    ∃ v w : Fin d → ℂ, B = vecMulVec v w ∧ w ⬝ᵥ v = 1 := by
  obtain ⟨⟨v, hv⟩, -, hspan⟩ := finrank_eq_one_iff'.1 h1
  have hc : ∀ j, ∃ c : ℂ, c • v = B *ᵥ Pi.single j 1 := fun j ↦ by
    obtain ⟨c, hc⟩ := hspan ⟨B *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose w hw using hc
  have hBv : B = vecMulVec v w := by
    ext i j
    have := congrFun (hw j) i
    rw [mulVec_single_one] at this
    rw [vecMulVec_apply, mul_comm]
    exact this.symm
  refine ⟨v, w, hBv, ?_⟩
  have ht := trace_eq_finrank_range_of_mul_self hB
  rw [h1, Nat.cast_one, hBv, trace_vecMulVec] at ht
  rw [dotProduct_comm]; exact ht

/-- **Schur's lemma on a branch**: an operator commuting with the commutant of `S_{m+1}` and with
`S_m` is a scalar on a branch projection of multiplicity one. -/
theorem exists_mul_branchOp {T : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ}
    (hT : ∀ Z ∈ commutant (copyPerm (Fin N) (m + 1)), Commute T Z)
    (hS : ∀ b, Commute T (groupAlgebraRep (copyPerm (Fin N) (m + 1))
      (IrrepLabel.restrictHom (firstCopies m) b)))
    {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))} {n : IrrepLabel (Equiv.Perm (Fin m))}
    (h : IrrepLabel.branchMult (firstCopies m) l n = 1) :
    ∃ c : ℂ, T * branchOp N l n = c • branchOp N l n := by
  set φ := copyPerm (Fin N) (m + 1) with hφ
  set o : Fin n.dim := ⟨0, n.dim_pos⟩
  set q : Fin l.dim := ⟨0, l.dim_pos⟩
  set ρ : MonoidAlgebra ℂ (Equiv.Perm (Fin m)) → _ :=
    fun b ↦ groupAlgebraRep φ (IrrepLabel.restrictHom (firstCopies m) b) with hρ
  -- the matrix of the minimal idempotent has rank one
  obtain ⟨v, w, hB, hwv⟩ := exists_vecMulVec_of_rank_one
    (IrrepLabel.branchMatrix_mul_self (firstCopies m) l n) h
  set a := ∑ i, v i • matrixUnitOp φ l i q with ha
  set b := ∑ j, w j • matrixUnitOp φ l q j with hb
  set P := ρ (IrrepLabel.matrixUnit n o o) * labelProj φ l with hP
  have hPab : P = a * b := by
    rw [hP, hρ]
    simp only
    rw [groupAlgebraRep_mul_labelProj, ha, hb, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hij : IrrepLabel.block l (IrrepLabel.restrictHom (firstCopies m)
        (IrrepLabel.matrixUnit n o o)) i j = v i * w j := by
      have := congrFun (congrFun hB i) j
      rwa [vecMulVec_apply] at this
    rw [hij, smul_mul_smul_comm, matrixUnitOp_mul_matrixUnitOp_self]
  have hba : b * a = matrixUnitOp φ l q q := by
    rw [ha, hb, sum_mul]
    have : ∀ j, (w j • matrixUnitOp φ l q j) * ∑ i, v i • matrixUnitOp φ l i q =
        (w j * v j) • matrixUnitOp φ l q q := fun j ↦ by
      rw [mul_sum, sum_eq_single j]
      · rw [smul_mul_smul_comm, matrixUnitOp_mul_matrixUnitOp_self]
      · intro i _ hi
        rw [smul_mul_smul_comm, matrixUnitOp_mul_matrixUnitOp_of_ne_index _ _ hi.symm, smul_zero]
      · simp
    simp only [this]
    rw [← sum_smul]
    have hs : ∑ j, w j * v j = 1 := hwv
    rw [hs, one_smul]
  set e := matrixUnitOp φ l q q with he
  have hee : e * e = e := matrixUnitOp_mul_matrixUnitOp_self φ l q q q
  have hae : a * e = a := by
    rw [ha, sum_mul]
    exact sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, matrixUnitOp_mul_matrixUnitOp_self]
  have heb : e * b = b := by
    rw [hb, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, matrixUnitOp_mul_matrixUnitOp_self]
  have hZ : ∀ Z ∈ commutant φ, Commute a Z ∧ Commute b Z ∧ Commute e Z := fun Z hZ ↦ by
    have hu : ∀ i j, Commute (matrixUnitOp φ l i j) Z := fun i j ↦
      commute_groupAlgebraRep_of_mem_commutant hZ _
    exact ⟨Commute.sum_left _ _ _ fun i _ ↦ (hu _ _).smul_left _,
      Commute.sum_left _ _ _ fun i _ ↦ (hu _ _).smul_left _, hu _ _⟩
  obtain ⟨c, hc⟩ := Matrix.exists_eq_smul_of_commute_corner (P := e) (N := b * T * a) hee
    (by rw [← mul_assoc, ← mul_assoc, heb, mul_assoc _ a e, hae]) fun B ↦ by
      have hmem := unitAverage_mem_commutant φ l B
      have hcor := matrixUnitOp_zero_mul_unitAverage_mul φ l l B
      rw [ite_eq_left rfl] at hcor
      change e * unitAverage φ l B * e = e * B * e at hcor
      rw [← hcor]
      set Z := unitAverage φ l B
      obtain ⟨z1, z2, z3⟩ := hZ Z hmem
      have z4 := hT Z hmem
      have z5 : Commute (b * T * a) Z := (z2.mul_left z4).mul_left z1
      have z6 : Commute (b * T * a) e := by
        have h1 : b * T * a * e = b * T * a := by rw [mul_assoc _ a e, hae]
        have h2 : e * (b * T * a) = b * T * a := by rw [← mul_assoc, ← mul_assoc, heb]
        exact h1.trans h2.symm
      exact (z6.mul_right z5).mul_right z6
  have hTP : T * P = c • P := by
    have hTl : Commute T (labelProj φ l) := by
      have h1 : labelProj φ l = ∑ n', branchOp N l n' := by
        simp only [branchOp]
        rw [← map_sum, sum_branchElt]; rfl
      -- `T` lies in the bicommutant, hence commutes with the central projection
      refine hT _ ?_
      intro g
      exact (commute_labelProj_permOp φ l g).symm
    have hcomm : Commute T P := (hS _).mul_right hTl
    have hPP : P * P = P := by
      rw [hPab, mul_assoc, ← mul_assoc b, hba, heb]
    calc T * P = P * T * P := by rw [← hcomm.eq, mul_assoc, hPP]
      _ = a * (b * T * a) * b := by rw [hPab]; simp only [mul_assoc]
      _ = c • P := by rw [hc, mul_smul_comm, hae, smul_mul_assoc, hPab]
  refine ⟨c, ?_⟩
  have hBr : branchOp N l n = ∑ i, ρ (IrrepLabel.matrixUnit n i o) * P *
      ρ (IrrepLabel.matrixUnit n o i) := by
    rw [branchOp, rep_branchElt, ← IrrepLabel.sum_matrixUnit_diag, map_sum, map_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    have h1 : IrrepLabel.matrixUnit n i i = IrrepLabel.matrixUnit n i o *
        (IrrepLabel.matrixUnit n o o * IrrepLabel.matrixUnit n o i) := by
      rw [IrrepLabel.matrixUnit_mul_matrixUnit, ite_eq_left rfl,
        IrrepLabel.matrixUnit_mul_matrixUnit, ite_eq_left rfl]
    have h2 := (commute_labelProj_groupAlgebraRep φ l
      (IrrepLabel.restrictHom (firstCopies m) (IrrepLabel.matrixUnit n o i))).eq
    rw [h1, map_mul, map_mul, map_mul, map_mul, hP, hρ]
    simp only [mul_assoc]
    rw [← h2]
  rw [hBr, mul_sum, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, (hS (IrrepLabel.matrixUnit n i o)).eq, mul_assoc _ T P, hTP,
    mul_smul_comm, smul_mul_assoc]

theorem trace_branchOp (l : IrrepLabel (Equiv.Perm (Fin (m + 1))))
    (n : IrrepLabel (Equiv.Perm (Fin m))) :
    (branchOp N l n).trace = n.dim * IrrepLabel.branchMult (firstCopies m) l n *
      multiplicity (copyPerm (Fin N) (m + 1)) l := by
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  have h := trace_mul_groupAlgebraRep_mul_labelProj (copyPerm (Fin N) (m + 1)) (M := 1)
    (fun g ↦ Commute.one_right _)
    (IrrepLabel.restrictHom (firstCopies m) (IrrepLabel.centralIdem n)) l
  rw [Matrix.one_mul, Matrix.one_mul, ← rep_branchElt, IrrepLabel.trace_block_centralIdem,
    trace_labelProj] at h
  refine mul_left_cancel₀ hd (h.trans ?_)
  push_cast
  ring

/-! ### The twirl -/

theorem trace_rep_mul_twirl (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :
    (groupAlgebraRep (copyPerm (Fin N) k) a * unitaryTwirl A).trace =
      (groupAlgebraRep (copyPerm (Fin N) k) a * A).trace := by
  set R := groupAlgebraRep (copyPerm (Fin N) k) a
  have hint := integrable_twirlIntegrand A
  have e : ∀ x, (R * unitaryTwirl A) x x =
      ∫ U, (R * (tensorPow (k := k) (U : Matrix (Fin N) (Fin N) ℂ) * A *
        tensorPow (k := k) (star U : Matrix (Fin N) (Fin N) ℂ))) x x ∂(unitaryHaar (Fin N)) :=
    fun x ↦ by
      have := integral_mul_mul_apply R 1 _ hint (T := unitaryTwirl A) (fun _ _ ↦ rfl) x x
      simp only [mul_one] at this
      exact this
  simp only [trace, Matrix.diag_apply, e]
  rw [← integral_finsetSum _ fun x _ ↦ by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun z _ ↦ (hint z x).const_mul _]
  have hconst : ∀ U : unitaryGroup (Fin N) ℂ, ∑ x, (R *
      (tensorPow (k := k) (U : Matrix (Fin N) (Fin N) ℂ) * A
          * tensorPow (k := k) (star U : Matrix (Fin N) (Fin N) ℂ))) x x =
        ∑ x, (R * A) x x := by
    intro U
    have hc : Commute R (tensorPow (k := k) (U : Matrix (Fin N) (Fin N) ℂ)) :=
      commute_groupAlgebraRep_of_forall_commute _
        (fun σ ↦ commute_permOp_copyPerm_tensorPow _ σ) a
    have hUU : tensorPow (k := k) (star U : Matrix (Fin N) (Fin N) ℂ) *
        tensorPow (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      rw [← tensorPow_mul, (mem_unitaryGroup_iff').mp U.2, tensorPow_one]
    change (R * (tensorPow (k := k) (U : Matrix (Fin N) (Fin N) ℂ) * A *
      tensorPow (k := k) (star U : Matrix (Fin N) (Fin N) ℂ))).trace = (R * A).trace
    rw [← mul_assoc, ← mul_assoc, hc.eq, trace_mul_comm, ← mul_assoc, ← mul_assoc, hUU,
      one_mul]
  simp only [hconst, integral_const, probReal_univ]
  simp

set_option maxHeartbeats 450000 in
-- Elaboration compares two entrywise integrals of tensor powers.
/-- The twirl commutes with every permutation that commutes with the operator. -/
theorem commute_permOp_twirl {A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ} {σ : Equiv.Perm (Fin k)}
    (hA : Commute (permOp (copyPerm (Fin N) k) σ) A) :
    Commute (permOp (copyPerm (Fin N) k) σ) (unitaryTwirl A) := by
  have hint := integrable_twirlIntegrand A
  ext x y
  have e1 := integral_mul_mul_apply (permOp (copyPerm (Fin N) k) σ) 1 _ hint
    (T := unitaryTwirl A) (fun _ _ ↦ rfl) x y
  have e2 := integral_mul_mul_apply 1 (permOp (copyPerm (Fin N) k) σ) _ hint
    (T := unitaryTwirl A) (fun _ _ ↦ rfl) x y
  rw [mul_one] at e1
  rw [one_mul] at e2
  change (permOp (copyPerm (Fin N) k) σ * unitaryTwirl A) x y =
    (unitaryTwirl A * permOp (copyPerm (Fin N) k) σ) x y
  rw [e1, e2]
  apply congrArg (fun f : unitaryGroup (Fin N) ℂ → ℂ ↦ ∫ U, f U ∂(unitaryHaar (Fin N)))
  funext U
  rw [mul_one, one_mul]
  have h1 := commute_permOp_copyPerm_tensorPow (k := k) (U : Matrix (Fin N) (Fin N) ℂ) σ
  have h2 := commute_permOp_copyPerm_tensorPow (k := k) (star U : Matrix (Fin N) (Fin N) ℂ) σ
  exact congrFun (congrFun ((h1.mul_right hA).mul_right h2).eq x) y

/-- The twirl of an operator symmetric in the first `m` slots commutes with `ℂ[S_m]`. -/
theorem commute_twirl_restrict {B : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ}
    (hB : ∀ σ : Equiv.Perm (Fin m),
      Commute (permOp (copyPerm (Fin N) (m + 1)) (firstCopies m σ)) B)
    (b : MonoidAlgebra ℂ (Equiv.Perm (Fin m))) :
    Commute (unitaryTwirl B) (groupAlgebraRep (copyPerm (Fin N) (m + 1))
      (IrrepLabel.restrictHom (firstCopies m) b)) := by
  have h : ∀ σ, Commute (permOp ((copyPerm (Fin N) (m + 1)).comp (firstCopies m)) σ)
      (unitaryTwirl B) := fun σ ↦ by
    rw [permOp_comp]
    exact commute_permOp_twirl (hB σ)
  have h2 := commute_groupAlgebraRep_of_forall_commute _ h b
  rw [groupAlgebraRep_comp] at h2
  exact h2.symm

theorem branchOp_eq_zero_of_not_hasRows {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))}
    (hl : ¬HasRows N l) (n : IrrepLabel (Equiv.Perm (Fin m))) : branchOp N l n = 0 := by
  rw [branchOp, rep_branchElt, ← sum_matrixUnitOp_diag]
  have : ∀ i, matrixUnitOp (copyPerm (Fin N) (m + 1)) l i i = 0 := fun i ↦ by
    rw [← matrixUnitOp_mul_matrixUnitOp_self _ l i ⟨0, l.dim_pos⟩ i,
      ← matrixUnitOp_mul_matrixUnitOp_self _ l ⟨0, l.dim_pos⟩ ⟨0, l.dim_pos⟩ i]
    have h0 := unitOp_eq_zero_of_not_hasRows (q := N) hl
    rw [unitOp] at h0
    rw [h0, zero_mul, mul_zero]
  simp [this]

/-- The trace of a product with a twirl, for an operator symmetric in the first `m` slots. -/
theorem trace_mul_twirl {A B : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ}
    (hB : ∀ σ : Equiv.Perm (Fin m),
      Commute (permOp (copyPerm (Fin N) (m + 1)) (firstCopies m σ)) B) :
    (A * unitaryTwirl B).trace = ∑ l, ∑ n, (branchOp N l n * A).trace * (branchOp N l n * B).trace /
      (n.dim * multiplicity (copyPerm (Fin N) (m + 1)) l) := by
  have hT : ∀ Z ∈ commutant (copyPerm (Fin N) (m + 1)), Commute (unitaryTwirl B) Z :=
    commute_of_mem_commutant_of_forall_unitary fun U hU ↦ commute_unitaryTwirl_tensorPow B hU
  have hS := commute_twirl_restrict hB
  have hTr : ∀ l n, (branchOp N l n * unitaryTwirl B).trace = (branchOp N l n * B).trace :=
    fun l n ↦ trace_rep_mul_twirl B (branchElt l n)
  generalize unitaryTwirl B = T at hT hS hTr ⊢
  have hone : ∑ l : IrrepLabel (Equiv.Perm (Fin (m + 1))), ∑ n, branchOp N l n = 1 := by
    simp only [branchOp]
    simp only [← map_sum, sum_branchElt]
    rw [IrrepLabel.sum_centralIdem, map_one]
  have h1 : (A * T).trace = ∑ l, ∑ n, (A * (T * branchOp N l n)).trace := by
    conv_lhs => rw [← mul_one (A * T), ← hone]
    simp only [mul_sum, trace_sum, mul_assoc]
  rw [h1]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦ ?_
  have hzero : branchOp N l n = 0 → (A * (T * branchOp N l n)).trace =
      (branchOp N l n * A).trace * (branchOp N l n * B).trace /
        (n.dim * multiplicity (copyPerm (Fin N) (m + 1)) l) := fun h ↦ by
    simp [h]
  by_cases hbm : IrrepLabel.branchMult (firstCopies m) l n = 0
  · exact hzero (rep_branchElt_eq_zero hbm)
  have hbm1 := branchMult_eq_one_of_ne_zero hbm
  by_cases hl : HasRows N l
  swap
  · exact hzero (branchOp_eq_zero_of_not_hasRows hl n)
  obtain ⟨c, hc⟩ := exists_mul_branchOp hT hS hbm1
  have hn : ((n.dim : ℂ) * multiplicity (copyPerm (Fin N) (m + 1)) l) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast n.dim_pos.ne') (by exact_mod_cast (multiplicity_pos hl).ne')
  have h2 : c * (n.dim * multiplicity (copyPerm (Fin N) (m + 1)) l) =
      (branchOp N l n * B).trace := by
    have h3 := congrArg trace hc
    rw [trace_smul, trace_branchOp, hbm1, Nat.cast_one, mul_one, smul_eq_mul, trace_mul_comm,
      hTr] at h3
    exact h3.symm
  rw [hc, mul_smul_comm, trace_smul, smul_eq_mul, eq_div_iff hn, ← h2, trace_mul_comm A]
  ring

end LGT.OneLink
