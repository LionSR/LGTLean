/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Group.Integral
import QICLean.Representation.SchurWeyl.WeylCharacter
import QICLean.Representation.TensorPower.Rpow
import QICLean.Representation.Twirl.UnitaryCommutant

/-!
# Orthogonality of the characters of `(ℂ^N)^{⊗k}` over a compact group

Let `D : G → U(N)` be a continuous homomorphism of a compact group such that every operator
commuting with all `D(g)^{⊗k}` commutes with all `U^{⊗k}`, `U ∈ U(N)`
(`TensorPower.HasFullCommutant`): this holds for `U(N)` and for `SU(N)`. For a label `λ` of `S_k`
let `χ_λ(U) = Tr(E^λ_{00} U^{⊗k})` be the character of its multiplicity space
(`TensorPower.unitaryChar`). Then

* `(Tr U)^k = Σ_λ d_λ χ_λ(U)` (`TensorPower.trace_pow_eq_sum`);
* `∫ χ_λ(D(g)) conj χ_λ'(D(g)) dμ(g) = δ_{λλ'}` for labels of the same `S_k` with at most `N` rows
  (`TensorPower.integral_unitaryChar_mul_star`), `μ` a left invariant probability measure.

The proof is Schur's: the average `∫ D(g)^{⊗k} X D(g)^{⊗k†}` commutes with the commutant of the copy
permutations, under which the multiplicity space is irreducible.

Nothing here mentions a gauge theory; it belongs in QICLean, next to
`QICLean/Representation/Twirl/FiniteGroupUnitaryAverage.lean`, and moves there once a second
use fixes its interface.
-/

open Finset Matrix PermutationRepresentation MeasureTheory

open scoped ComplexConjugate

namespace TensorPower

variable {N k : ℕ}

/-- The character `χ_λ(U) = Tr(E^λ_{00} U^{⊗k})` of the multiplicity space of `λ`. -/
noncomputable def unitaryChar (l : IrrepLabel (Equiv.Perm (Fin k))) (U : Matrix (Fin N) (Fin N) ℂ) :
    ℂ := (unitOp N l * tensorPow U).trace

theorem trace_labelProj_mul (l : IrrepLabel (Equiv.Perm (Fin k))) (U : Matrix (Fin N) (Fin N) ℂ) :
    (tensorPow U * labelProj (copyPerm (Fin N) k) l).trace = l.dim * unitaryChar l U := by
  rw [trace_mul_labelProj_eq (commute_permOp_copyPerm_tensorPow U), unitaryChar, trace_mul_comm]

/-- `(Tr U)^k = Σ_λ d_λ χ_λ(U)`. -/
theorem trace_pow_eq_sum (k : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) :
    U.trace ^ k = ∑ l : IrrepLabel (Equiv.Perm (Fin k)), (l.dim : ℂ) * unitaryChar l U := by
  rw [← trace_tensorPow, ← Matrix.mul_one (tensorPow U), ← sum_labelProj (copyPerm (Fin N) k),
    mul_sum, trace_sum]
  exact sum_congr rfl fun l _ ↦ trace_labelProj_mul l U

theorem unitaryChar_of_not_hasRows {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : ¬ HasRows N l)
    (U : Matrix (Fin N) (Fin N) ℂ) : unitaryChar l U = 0 := by
  rw [unitaryChar, unitOp_eq_zero_of_not_hasRows hl, Matrix.zero_mul, trace_zero]

theorem star_unitaryChar (l : IrrepLabel (Equiv.Perm (Fin k))) (U : Matrix (Fin N) (Fin N) ℂ) :
    star (unitaryChar l U) = unitaryChar l Uᴴ := by
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  apply mul_left_cancel₀ hd
  rw [← trace_labelProj_mul, ← conjTranspose_tensorPow]
  have h := congrArg star (trace_labelProj_mul l U)
  rw [← trace_conjTranspose, conjTranspose_mul, (isHermitian_labelProj _ l).eq, trace_mul_comm,
    star_mul', star_natCast] at h
  exact h.symm

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] (D : G →* Matrix (Fin N) (Fin N) ℂ)

/-- Every operator commuting with the tensor powers of the `D(g)` commutes with those of all
unitary matrices. -/
def HasFullCommutant (D : G →* Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ),
    (∀ g, Commute X (tensorPow (k := k) (D g))) →
      ∀ U ∈ unitaryGroup (Fin N) ℂ, Commute X (tensorPow U)

variable {D}

omit [CompactSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_tensorPow_apply (hD : Continuous D) (x y : Fin k → Fin N) :
    Continuous fun g ↦ tensorPow (k := k) (D g) x y := by
  simp only [tensorPow_apply]
  exact continuous_finsetProd _ fun j _ ↦ hD.matrix_elem _ _

omit [CompactSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_tensorPow (hD : Continuous D) :
    Continuous fun g ↦ tensorPow (k := k) (D g) :=
  continuous_matrix fun x y ↦ continuous_tensorPow_apply hD x y

/-- The average `∫ D(g)^{⊗k} X D(g)^{⊗k†} dμ(g)`, entrywise. -/
noncomputable def average (D : G →* Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  fun x y ↦ ∫ g, (tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ) x y ∂μ

variable (hD : Continuous D)

include hD in
omit [CompactSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_average_integrand (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    Continuous fun g ↦ tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ :=
  ((continuous_tensorPow hD).matrix_mul continuous_const).matrix_mul
    (continuous_tensorPow hD).matrix_conjTranspose

omit [Group G] [ContinuousMul G] [μ.IsMulLeftInvariant] in
theorem integrable_of_continuous' {f : G → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

include hD in
omit [ContinuousMul G] [μ.IsMulLeftInvariant] in
theorem mul_average_mul_apply (B C X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (x y : Fin k → Fin N) : (B * average μ D X * C) x y =
      ∫ g, (B * (tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ) * C) x y ∂μ := by
  have hF (z w) : Integrable
      (fun g ↦ (tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ) z w) μ :=
    integrable_of_continuous' μ ((continuous_average_integrand hD X).matrix_elem z w)
  simp only [Matrix.mul_apply (M := B * _), Matrix.mul_apply (M := B), average]
  rw [integral_finsetSum _ fun w _ ↦ (integrable_finsetSum _ fun z _ ↦
    (hF z w).const_mul (B x z)).mul_const (C w y)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [integral_mul_const, integral_finsetSum _ fun z _ ↦ (hF z w).const_mul (B x z)]
  congr 1
  exact sum_congr rfl fun z _ ↦ (integral_const_mul _ _).symm

variable (hU : ∀ g, D g ∈ unitaryGroup (Fin N) ℂ)

include hU in
omit [TopologicalSpace G] [CompactSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] in
theorem tensorPow_conjTranspose_mul (g : G) :
    (tensorPow (k := k) (D g))ᴴ * tensorPow (k := k) (D g) = 1 := by
  rw [conjTranspose_tensorPow, ← tensorPow_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp (hU g), tensorPow_one]

include hD hU in
theorem commute_average (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) (h : G) :
    Commute (average μ D X) (tensorPow (k := k) (D h)) := by
  have h1 : tensorPow (k := k) (D h) * average μ D X * (tensorPow (k := k) (D h))ᴴ =
      average μ D X := by
    ext x y
    rw [mul_average_mul_apply μ hD]
    have h2 := integral_mul_left_eq_self (μ := μ)
      (fun g ↦ (tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ) x y) h
    rw [average, ← h2]
    congr 1
    funext g
    simp only [map_mul, tensorPow_mul, conjTranspose_mul, Matrix.mul_assoc]
  calc average μ D X * tensorPow (k := k) (D h)
      = tensorPow (k := k) (D h) * average μ D X *
          ((tensorPow (k := k) (D h))ᴴ * tensorPow (k := k) (D h)) := by
        rw [← Matrix.mul_assoc, h1]
    _ = tensorPow (k := k) (D h) * average μ D X := by
        rw [tensorPow_conjTranspose_mul hU, Matrix.mul_one]

variable (hC : HasFullCommutant D)

include hD hU hC in
theorem commute_average_commutant (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    ∀ Z ∈ commutant (copyPerm (Fin N) k), Commute (average μ D X) Z :=
  commute_of_mem_commutant_of_forall_unitary (hC k _ (commute_average μ hD hU X))

theorem trace_unitOp_ne_zero {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l) :
    (unitOp N l).trace ≠ 0 := by
  have h := glChar_one (q := N) l
  rw [glChar, show diagonal (1 : Fin N → ℂ) = 1 from diagonal_one, tensorPow_one,
    Matrix.mul_one] at h
  rw [h]
  exact_mod_cast (multiplicity_pos hl).ne'

theorem unitOp_mul_self (l : IrrepLabel (Equiv.Perm (Fin k))) :
    unitOp N l * unitOp N l = unitOp N l := matrixUnitOp_mul_matrixUnitOp_self _ l _ _ _

theorem commute_unitOp {M : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hM : M ∈ commutant (copyPerm (Fin N) k)) (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Commute (unitOp N l) M := commute_groupAlgebraRep_of_mem_commutant hM _

include hD hU hC in
/-- **Schur's lemma** on the multiplicity space. -/
theorem exists_unitOp_mul_average_mul {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l)
    (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    ∃ c : ℂ, unitOp N l * average μ D X * unitOp N l = c • unitOp N l := by
  set E := unitOp N l with hE
  set Y := E * average μ D X * E with hY
  have hEE : E * E = E := unitOp_mul_self l
  have hYC (M) (hM : M ∈ commutant (copyPerm (Fin N) k)) : Commute Y M :=
    ((commute_unitOp hM l).mul_left (commute_average_commutant μ hD hU hC X M hM)).mul_left
      (commute_unitOp hM l)
  have hV : multSpace N l ≠ ⊥ := (multSpace_ne_bot_iff_hasRows l).mpr hl
  have hYV (v : (Fin k → Fin N) → ℂ) : Y *ᵥ v ∈ multSpace N l := by
    have : Y *ᵥ v = E *ᵥ ((average μ D X * E) *ᵥ v) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc]
    rw [this]; exact unitOp_mulVec_mem l _
  -- an eigenvalue of `Y` on the multiplicity space
  let f : Module.End ℂ (multSpace N l) :=
    ((toLin' Y).domRestrict (multSpace N l)).codRestrict (multSpace N l) fun v ↦ hYV v
  have : Nontrivial (multSpace N l) := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv1 : Y *ᵥ (v : (Fin k → Fin N) → ℂ) = c • (v : (Fin k → Fin N) → ℂ) :=
    congrArg Subtype.val hv.apply_eq_smul
  -- the eigenspace is invariant, hence everything
  let W : Submodule ℂ ((Fin k → Fin N) → ℂ) :=
    multSpace N l ⊓ LinearMap.ker (toLin' Y - c • LinearMap.id)
  have hW (u) : u ∈ W ↔ u ∈ multSpace N l ∧ Y *ᵥ u = c • u := by
    simp [W, sub_eq_zero]
  have hWV : W = multSpace N l := by
    refine (isIrreducible_multSpace hV).2.2 W inf_le_left ?_ ?_
    · intro M hM u hu
      obtain ⟨u1, u2⟩ := (hW u).mp hu
      refine (hW _).mpr ⟨isInvariant_multSpace l M hM u u1, ?_⟩
      rw [mulVec_mulVec, (hYC M hM).eq, ← mulVec_mulVec, u2, mulVec_smul]
    · intro h0
      have : (v : (Fin k → Fin N) → ℂ) ∈ W := (hW _).mpr ⟨v.2, hv1⟩
      rw [h0, Submodule.mem_bot] at this
      exact hv.2 (Subtype.ext this)
  refine ⟨c, toLin'.injective (LinearMap.ext fun u ↦ ?_)⟩
  have h1 : E *ᵥ u ∈ W := hWV ▸ unitOp_mulVec_mem l u
  have h2 := ((hW _).mp h1).2
  have h3 : Y * E = Y := by rw [hY, Matrix.mul_assoc, hEE]
  rw [mulVec_mulVec, h3] at h2
  simpa [smul_mulVec] using h2

include hD hU hC in
theorem unitOp_mul_average_mul {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l)
    (X : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    unitOp N l * average μ D X * unitOp N l =
      ((unitOp N l * X).trace / (unitOp N l).trace) • unitOp N l := by
  obtain ⟨c, hc⟩ := exists_unitOp_mul_average_mul μ hD hU hC hl X
  have h0 := trace_unitOp_ne_zero hl
  have h1 : (unitOp N l * average μ D X * unitOp N l).trace = (unitOp N l * X).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, unitOp_mul_self, ← Matrix.mul_one (_ * average μ D X)]
    simp only [trace, diag_apply, mul_average_mul_apply μ hD]
    rw [← integral_finsetSum _ fun x _ ↦ integrable_of_continuous' μ
      (((continuous_const.matrix_mul (continuous_average_integrand hD X)).matrix_mul
        continuous_const).matrix_elem x x)]
    have h2 (g : G) : ∑ x : Fin k → Fin N, (unitOp N l *
        (tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ) * 1 : Matrix _ _ ℂ) x x =
        ∑ x, (unitOp N l * X) x x := by
      change (unitOp N l * (tensorPow (k := k) (D g) * X * (tensorPow (k := k) (D g))ᴴ) * 1).trace =
        (unitOp N l * X).trace
      have hcomm : Commute (unitOp N l) (tensorPow (k := k) (D g)) :=
        commute_unitOp (commute_permOp_copyPerm_tensorPow (k := k) (D g)) l
      have e : unitOp N l * (tensorPow (D g) * X * (tensorPow (D g))ᴴ) =
          tensorPow (D g) * (unitOp N l * X) * (tensorPow (D g))ᴴ := by
        simp only [← Matrix.mul_assoc, hcomm.eq]
      rw [Matrix.mul_one, e, trace_mul_comm, ← Matrix.mul_assoc, tensorPow_conjTranspose_mul hU,
        Matrix.one_mul]
    simp only [h2, integral_const, probReal_univ, one_smul]
  rw [hc, trace_smul, smul_eq_mul] at h1
  rw [hc, ← h1, mul_div_cancel_right₀ _ h0]

theorem trace_mul_trace_eq (P Q W W' : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    (P * W).trace * (W' * Q).trace =
      ∑ a, ∑ b, (P * (W * single a b (1 : ℂ) * W') * Q : Matrix _ _ ℂ) a b := by
  rw [trace, trace, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have : P * (W * single a b (1 : ℂ) * W') * Q = (P * W) * single a b (1 : ℂ) * (W' * Q) := by
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_apply, sum_eq_single b]
  · rw [mul_single_apply_same, mul_one]; rfl
  · intro c _ hc; rw [mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]
  · simp

include hD hU hC in
/-- **Orthogonality of the characters** of two labels of the same symmetric group. -/
theorem integral_unitaryChar_mul_star {l l' : IrrepLabel (Equiv.Perm (Fin k))}
    (hl : HasRows N l) : ∫ g, unitaryChar l (D g) * star (unitaryChar l' (D g)) ∂μ =
      if l = l' then 1 else 0 := by
  have h1 (g : G) : unitaryChar l (D g) * star (unitaryChar l' (D g)) =
      ∑ a : Fin k → Fin N, ∑ b : Fin k → Fin N,
        (unitOp N l * (tensorPow (k := k) (D g) * single a b (1 : ℂ) *
          (tensorPow (k := k) (D g))ᴴ) * unitOp N l') a b := by
    rw [star_unitaryChar, unitaryChar, unitaryChar, ← conjTranspose_tensorPow,
      trace_mul_comm (unitOp N l'), trace_mul_trace_eq]
  have hcont (a b : Fin k → Fin N) : Continuous fun g ↦
      (unitOp N l * (tensorPow (k := k) (D g) * single a b (1 : ℂ) *
          (tensorPow (k := k) (D g))ᴴ) * unitOp N l') a b :=
    ((continuous_const.matrix_mul (continuous_average_integrand hD _)).matrix_mul
      continuous_const).matrix_elem a b
  simp only [h1]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_of_continuous' μ (hcont a b)]
  simp only [integral_finsetSum _ fun b _ ↦ integrable_of_continuous' μ (hcont _ b),
    ← mul_average_mul_apply μ hD]
  split_ifs with h
  · subst h
    have h0 := trace_unitOp_ne_zero hl
    have h2 (a b : Fin k → Fin N) : (unitOp N l * single a b (1 : ℂ)).trace = unitOp N l b a := by
      rw [trace, sum_eq_single b]
      · rw [diag_apply, mul_single_apply_same, mul_one]
      · intro c _ hc; rw [diag_apply, mul_single_apply_of_ne _ _ _ _ _ hc]
      · simp
    simp only [unitOp_mul_average_mul μ hD hU hC hl, h2, Matrix.smul_apply, smul_eq_mul]
    have h3 : ∑ a, ∑ b, unitOp N l b a * unitOp N l a b = (unitOp N l).trace := by
      conv_rhs => rw [← unitOp_mul_self l]
      rw [sum_comm]
      simp only [trace, diag_apply, Matrix.mul_apply]
    calc ∑ a, ∑ b, unitOp N l b a / (unitOp N l).trace * unitOp N l a b
        = (∑ a, ∑ b, unitOp N l b a * unitOp N l a b) / (unitOp N l).trace := by
          rw [sum_div]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [sum_div]
          exact sum_congr rfl fun b _ ↦ by ring
      _ = 1 := by rw [h3, div_self h0]
  · refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    set T := average μ D (single a b (1 : ℂ))
    have hπ : labelProj (copyPerm (Fin N) k) l ∈ commutant (copyPerm (Fin N) k) :=
      fun g ↦ (commute_labelProj_permOp _ l g).symm
    have h2 : unitOp N l = unitOp N l * labelProj (copyPerm (Fin N) k) l := by
      rw [(commute_unitOp hπ l).eq]; exact (labelProj_mul_matrixUnitOp _ l _ _).symm
    have h3 : labelProj (copyPerm (Fin N) k) l * unitOp N l' = 0 := by
      have : unitOp N l' = labelProj (copyPerm (Fin N) k) l' * unitOp N l' :=
        (labelProj_mul_matrixUnitOp _ l' _ _).symm
      rw [this, ← Matrix.mul_assoc, labelProj_mul_labelProj_of_ne _ h, Matrix.zero_mul]
    have h4 : unitOp N l * T * unitOp N l' = 0 := by
      rw [h2, Matrix.mul_assoc _ _ T, ← (commute_average_commutant μ hD hU hC _ _ hπ).eq,
        ← Matrix.mul_assoc, Matrix.mul_assoc, h3, Matrix.mul_zero]
    rw [h4, Matrix.zero_apply]

end Average

end TensorPower
