/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Bimodule

/-!
# The bimodule of the operators that are bounded relative to `T` on both sides

Let `𝓑` be a complete normed algebra and `R ∈ 𝓑`. In the applications `𝓑` consists of the bounded
operators on a Banach space and `R = (T - c)⁻¹` is the resolvent of an unbounded operator `T` at a
point `c`. An operator `X` on the domain of `T` for which `X R` and `R X` are bounded is given by
the pair `(Y, Y') = (X R, R X)`, with `R Y = Y' R`. These pairs are the Banach space
`ManyBody.relativeBimodule R`; the pair of `T - c` is `(1, 1)`. An operator `S ∈ 𝓑` that maps the
domain to itself, and whose transpose does so, is given by the triple
`(S, σ, σ') = (S, R⁻¹ S R, R S R⁻¹)` with `R σ = S R` and `σ' R = R S`. These triples are the
Banach algebra `ManyBody.relativeAlgebra R`, and `ManyBody.relativeBimodule R` is a bimodule over it
by

`S (Y, Y') = (S Y, σ' Y')`,  `(Y, Y') S = (Y σ, Y' S)`.

Nothing is assumed of `R`; the statements about operators with a domain are in
`LGTLean.Net.SchriefferWolff.ResolventOperator`.

**The point of the bimodule.** If a bounded `S ∈ 𝓑` solves the commutator equation
`S R - R S = R (X - 𝒟 X) R`, then `σ = S + Y` and `σ' = S - Y'` with the pair `(Y, Y')` of
`X - 𝒟 X`. So a solution that is bounded on the space is bounded on the domain, and

`‖(S, σ, σ')‖ ≤ ‖S‖ + ‖X - 𝒟 X‖`.

Hence a bounded linear map `L₀` into `𝓑` with this equation gives a splitting in the sense of
`ManyBody.BlockSplitting` (`ManyBody.BlockSplitting.ofResolvent`), and the theorems of
`LGTLean.Net.SchriefferWolff.Bimodule` apply. The bimodule of the operators that are bounded
relative to `T` on one side only, `LGTLean.Net.SchriefferWolff.GraphNorm`, is larger, and for two
unbounded blocks the commutator has no bounded inverse there.

The file states no gauge theory and belongs in QICLean. The statement is not in the sources of
`LGTLean.Net.SchriefferWolff.Splitting`.

## Main definitions

* `ManyBody.relativeBimodule`, `ManyBody.relativeAlgebra` — the bimodule and the algebra.
* `ManyBody.relativeUnit` — the pair `(1, 1)` of `T - c`.
* `ManyBody.BlockSplitting.ofResolvent` — the splitting.
* `ManyBody.symmetricRelative`, `ManyBody.skewRelative` — the symmetric elements of the bimodule and
  the skew-symmetric elements of the algebra.
-/

namespace ManyBody

section Algebra

variable {𝓑 : Type*} [NormedRing 𝓑] [NormedAlgebra ℂ 𝓑]

/-- **The operators bounded relative to `R⁻¹` on both sides**, as the pairs `(Y, Y') = (X R, R X)`
with `R Y = Y' R` and the norm `max (‖Y‖, ‖Y'‖)`. -/
def relativeBimodule (R : 𝓑) : Submodule ℂ (𝓑 × 𝓑) where
  carrier := {X | R * X.1 = X.2 * R}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change R * (X.1 + Y.1) = (X.2 + Y.2) * R
    rw [mul_add, add_mul, hX, hY]
  smul_mem' a X hX := by
    change R * (a • X.1) = (a • X.2) * R
    rw [mul_smul_comm, smul_mul_assoc, hX]

/-- **The operators that preserve the domain on both sides**, as the triples `(S, σ, σ')` with
`R σ = S R` and `σ' R = R S`, with the largest of the three norms. -/
def relativeAlgebra (R : 𝓑) : Subalgebra ℂ (𝓑 × 𝓑 × 𝓑) where
  carrier := {S | R * S.2.1 = S.1 * R ∧ S.2.2 * R = R * S.1}
  mul_mem' {S S'} hS hS' := by
    constructor
    · change R * (S.2.1 * S'.2.1) = S.1 * S'.1 * R
      rw [← mul_assoc, hS.1, mul_assoc, hS'.1, mul_assoc]
    · change S.2.2 * S'.2.2 * R = R * (S.1 * S'.1)
      rw [mul_assoc, hS'.2, ← mul_assoc, hS.2, mul_assoc]
  add_mem' {S S'} hS hS' := by
    change R * (S.2.1 + S'.2.1) = (S.1 + S'.1) * R ∧ (S.2.2 + S'.2.2) * R = R * (S.1 + S'.1)
    rw [mul_add, add_mul, add_mul, mul_add, hS.1, hS.2, hS'.1, hS'.2]
    exact ⟨rfl, rfl⟩
  algebraMap_mem' a := ⟨(Algebra.commutes a R).symm, Algebra.commutes a R⟩

variable {R : 𝓑}

theorem isClosed_relativeBimodule : IsClosed (relativeBimodule R : Set (𝓑 × 𝓑)) :=
  isClosed_eq (f := fun X : 𝓑 × 𝓑 ↦ R * X.1) (g := fun X ↦ X.2 * R) (by fun_prop) (by fun_prop)

theorem isClosed_relativeAlgebra : IsClosed (relativeAlgebra R : Set (𝓑 × 𝓑 × 𝓑)) :=
  (isClosed_eq (f := fun S : 𝓑 × 𝓑 × 𝓑 ↦ R * S.2.1) (g := fun S ↦ S.1 * R) (by fun_prop)
    (by fun_prop)).inter
  (isClosed_eq (f := fun S : 𝓑 × 𝓑 × 𝓑 ↦ S.2.2 * R) (g := fun S ↦ R * S.1) (by fun_prop)
    (by fun_prop))

instance [CompleteSpace 𝓑] : CompleteSpace (relativeBimodule R) :=
  isClosed_relativeBimodule.completeSpace_coe

instance [CompleteSpace 𝓑] : CompleteSpace (relativeAlgebra R) :=
  isClosed_relativeAlgebra.completeSpace_coe

namespace relativeAlgebra

/-- The left action `S (Y, Y') = (S Y, σ' Y')`. -/
instance : Module (relativeAlgebra R) (relativeBimodule R) where
  smul S X := ⟨(S.val.1 * X.val.1, S.val.2.2 * X.val.2), by
    change R * (S.val.1 * X.val.1) = S.val.2.2 * X.val.2 * R
    rw [← mul_assoc, ← S.property.2, mul_assoc, mul_assoc, X.property]⟩
  one_smul _ := Subtype.ext (Prod.ext (one_mul _) (one_mul _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
  smul_zero _ := Subtype.ext (Prod.ext (mul_zero _) (mul_zero _))
  smul_add _ _ _ := Subtype.ext (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
  add_smul _ _ _ := Subtype.ext (Prod.ext (add_mul _ _ _) (add_mul _ _ _))
  zero_smul _ := Subtype.ext (Prod.ext (zero_mul _) (zero_mul _))

/-- The right action `(Y, Y') S = (Y σ, Y' S)`. -/
instance : Module (relativeAlgebra R)ᵐᵒᵖ (relativeBimodule R) where
  smul S X := ⟨(X.val.1 * S.unop.val.2.1, X.val.2 * S.unop.val.1), by
    change R * (X.val.1 * S.unop.val.2.1) = X.val.2 * S.unop.val.1 * R
    rw [← mul_assoc, X.property, mul_assoc, S.unop.property.1, mul_assoc]⟩
  one_smul _ := Subtype.ext (Prod.ext (mul_one _) (mul_one _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm)
  smul_zero _ := Subtype.ext (Prod.ext (zero_mul _) (zero_mul _))
  smul_add _ _ _ := Subtype.ext (Prod.ext (add_mul _ _ _) (add_mul _ _ _))
  add_smul _ _ _ := Subtype.ext (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
  zero_smul _ := Subtype.ext (Prod.ext (mul_zero _) (mul_zero _))

theorem smul_val (S : relativeAlgebra R) (X : relativeBimodule R) :
    (S • X).val = (S.val.1 * X.val.1, S.val.2.2 * X.val.2) := rfl

theorem op_smul_val (S : relativeAlgebra R) (X : relativeBimodule R) :
    (MulOpposite.op S • X).val = (X.val.1 * S.val.2.1, X.val.2 * S.val.1) := rfl

theorem norm_fst_le (S : relativeAlgebra R) : ‖S.val.1‖ ≤ ‖S‖ := _root_.norm_fst_le S.val

theorem norm_snd_fst_le (S : relativeAlgebra R) : ‖S.val.2.1‖ ≤ ‖S‖ :=
  (_root_.norm_fst_le S.val.2).trans (norm_snd_le S.val)

theorem norm_snd_snd_le (S : relativeAlgebra R) : ‖S.val.2.2‖ ≤ ‖S‖ :=
  (norm_snd_le S.val.2).trans (norm_snd_le S.val)

instance : IsBoundedSMul (relativeAlgebra R) (relativeBimodule R) :=
  .of_norm_smul_le fun S X ↦ max_le
    ((norm_mul_le _ _).trans (mul_le_mul (norm_fst_le S) (_root_.norm_fst_le X.val)
      (norm_nonneg _) (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul (norm_snd_snd_le S) (norm_snd_le X.val)
      (norm_nonneg _) (norm_nonneg _)))

instance : IsBoundedSMul (relativeAlgebra R)ᵐᵒᵖ (relativeBimodule R) :=
  .of_norm_smul_le fun S X ↦ max_le
    ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul (norm_snd_fst_le S.unop)
      (_root_.norm_fst_le X.val) (norm_nonneg _) (norm_nonneg _))))
    ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul (norm_fst_le S.unop)
      (norm_snd_le X.val) (norm_nonneg _) (norm_nonneg _))))

instance : SMulCommClass (relativeAlgebra R) (relativeAlgebra R)ᵐᵒᵖ (relativeBimodule R) :=
  ⟨fun _ _ _ ↦ Subtype.ext (Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm)⟩

instance : IsScalarTower ℂ (relativeAlgebra R) (relativeBimodule R) :=
  ⟨fun _ _ _ ↦ Subtype.ext (Prod.ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _))⟩

instance : IsScalarTower ℂ (relativeAlgebra R)ᵐᵒᵖ (relativeBimodule R) :=
  ⟨fun _ _ _ ↦ Subtype.ext (Prod.ext (mul_smul_comm _ _ _) (mul_smul_comm _ _ _))⟩

variable [CompleteSpace 𝓑]

theorem exp_val (S : relativeAlgebra R) : (NormedSpace.exp S).val =
    (NormedSpace.exp S.val.1, NormedSpace.exp S.val.2.1, NormedSpace.exp S.val.2.2) := by
  let _ : NormedAlgebra ℚ (relativeAlgebra R) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ 𝓑 := NormedAlgebra.restrictScalars ℚ ℂ _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact NormedSpace.map_exp ((AlgHom.fst ℂ 𝓑 (𝓑 × 𝓑)).comp (relativeAlgebra R).val)
      (continuous_fst.comp continuous_subtypeVal) S
  · exact NormedSpace.map_exp (((AlgHom.fst ℂ 𝓑 𝓑).comp (AlgHom.snd ℂ 𝓑 (𝓑 × 𝓑))).comp
      (relativeAlgebra R).val) ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal) S
  · exact NormedSpace.map_exp (((AlgHom.snd ℂ 𝓑 𝓑).comp (AlgHom.snd ℂ 𝓑 (𝓑 × 𝓑))).comp
      (relativeAlgebra R).val) ((continuous_snd.comp continuous_snd).comp continuous_subtypeVal) S

end relativeAlgebra

variable (R) in
/-- The pair `(1, 1)`, which represents `R⁻¹`. -/
def relativeUnit : relativeBimodule R := ⟨(1, 1), by
  change R * 1 = 1 * R
  rw [mul_one, one_mul]⟩

/-- The first component of the equation `U (R⁻¹ + Y) = (R⁻¹ + K) U`. -/
theorem fst_eq_of_smul_eq {U : relativeAlgebra R} {Y K : relativeBimodule R}
    (h : U • (relativeUnit R + Y) = MulOpposite.op U • (relativeUnit R + K)) :
    U.val.1 * (1 + Y.val.1) = (1 + K.val.1) * U.val.2.1 :=
  congrArg (fun X : relativeBimodule R ↦ X.val.1) h

/-! ### The splitting -/

namespace BlockSplitting

variable (𝒟 : relativeBimodule R →L[ℂ] relativeBimodule R) (L₀ : relativeBimodule R →L[ℂ] 𝓑)
  (h : ∀ X, L₀ X * R - R * L₀ X = R * (X - 𝒟 X).val.1)

include h in
private theorem mem_relativeAlgebra (X : relativeBimodule R) :
    (L₀ X, L₀ X + (X - 𝒟 X).val.1, L₀ X - (X - 𝒟 X).val.2) ∈ relativeAlgebra R := by
  constructor
  · change R * (L₀ X + (X - 𝒟 X).val.1) = L₀ X * R
    rw [mul_add, ← h, add_sub_cancel]
  · change (L₀ X - (X - 𝒟 X).val.2) * R = R * L₀ X
    rw [sub_mul, ← (X - 𝒟 X).property, ← h, sub_sub_cancel]

/-- **The splitting from a solution that is bounded on the space.** If `L₀` satisfies
`(L₀ X) R - R (L₀ X) = R (X - 𝒟 X) R`, with `(X - 𝒟 X) R` the first component of the pair, then
`X ↦ (S, S + Y, S - Y')` with `S = L₀ X` and the pair `(Y, Y')` of `X - 𝒟 X` inverts the commutator
with `R⁻¹`. -/
noncomputable def ofResolvent :
    BlockSplitting (bimoduleDerivation (A := relativeAlgebra R) (relativeUnit R)) where
  diag := 𝒟
  prim := LinearMap.mkContinuous
    { toFun := fun X ↦ ⟨_, mem_relativeAlgebra 𝒟 L₀ h X⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        change (_, _, _) = (_ + _, _ + _, _ + _)
        simp only [map_add, Submodule.coe_sub, Submodule.coe_add, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.mk.injEq, true_and]
        constructor <;> abel)
      map_smul' := fun a X ↦ Subtype.ext (by
        change (_, _, _) = (a • _, a • _, a • _)
        simp only [map_smul, Submodule.coe_sub, Submodule.coe_smul, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_add, smul_sub]) }
    (‖L₀‖ + ‖ContinuousLinearMap.id ℂ _ - 𝒟‖) fun X ↦ by
      have h1 := (ContinuousLinearMap.id ℂ _ - 𝒟).le_opNorm X
      have h2 := L₀.le_opNorm X
      have h3 := _root_.norm_fst_le (X - 𝒟 X).val
      have h4 := norm_snd_le (X - 𝒟 X).val
      rw [add_mul]
      refine max_le (h2.trans (le_add_of_nonneg_right (by positivity)))
        (max_le ((norm_add_le _ _).trans (add_le_add h2 (h3.trans h1)))
          ((norm_sub_le _ _).trans (add_le_add h2 (h4.trans h1))))
  mem_graph X := mem_graph_bimoduleDerivation.mpr (Subtype.ext (by
    change (1 * (L₀ X + (X - 𝒟 X).val.1) - L₀ X * 1,
      1 * L₀ X - (L₀ X - (X - 𝒟 X).val.2) * 1) = (X - 𝒟 X).val
    simp only [one_mul, mul_one, add_sub_cancel_left, sub_sub_cancel]))

theorem ofResolvent_diag : (ofResolvent 𝒟 L₀ h).diag = 𝒟 := rfl

theorem ofResolvent_prim_val (X : relativeBimodule R) : ((ofResolvent 𝒟 L₀ h).prim X).val =
    (L₀ X, L₀ X + (X - 𝒟 X).val.1, L₀ X - (X - 𝒟 X).val.2) := rfl

/-- The constants of the splitting are `q` and `ℓ₀ + q`. -/
theorem hasBounds_ofResolvent {q ℓ₀ : ℝ} (hq1 : 1 ≤ q) (hℓ0 : 0 ≤ ℓ₀)
    (hq : ∀ X, ‖X - 𝒟 X‖ ≤ q * ‖X‖) (hℓ : ∀ X, ‖L₀ X‖ ≤ ℓ₀ * ‖X‖) :
    (ofResolvent 𝒟 L₀ h).HasBounds q (ℓ₀ + q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  refine ⟨hq1, by positivity, hq, fun X ↦ ?_⟩
  have h3 := (_root_.norm_fst_le (X - 𝒟 X).val).trans (hq X)
  have h4 := (norm_snd_le (X - 𝒟 X).val).trans (hq X)
  rw [add_mul]
  exact max_le ((hℓ X).trans (le_add_of_nonneg_right (by positivity)))
    (max_le ((norm_add_le _ _).trans (add_le_add (hℓ X) h3))
      ((norm_sub_le _ _).trans (add_le_add (hℓ X) h4)))

end BlockSplitting

end Algebra

/-! ### The star -/

section Star

variable {𝓑 : Type*} [NormedRing 𝓑] [NormedAlgebra ℂ 𝓑] [StarRing 𝓑] [StarModule ℂ 𝓑] {R : 𝓑}

variable (R) in
/-- The symmetric elements of the bimodule, the pairs `(Y, Y')` with `Y' = Y*`. -/
def symmetricRelative : Submodule ℝ (relativeBimodule R) where
  carrier := {X | star X.val.1 = X.val.2}
  zero_mem' := star_zero _
  add_mem' {X Y} hX hY := (star_add _ _).trans (congrArg₂ _ hX hY)
  smul_mem' t X hX := by
    change star ((t : ℂ) • X.val.1) = (t : ℂ) • X.val.2
    rw [star_smul, hX, Complex.star_def, Complex.conj_ofReal]

variable (R) in
/-- The skew-symmetric elements of the algebra, the triples with `S* = -S` and `σ* = -σ'`. -/
def skewRelative : Submodule ℝ (relativeAlgebra R) where
  carrier := {S | star S.val.1 = -S.val.1 ∧ star S.val.2.1 = -S.val.2.2}
  zero_mem' := by simp
  add_mem' {S S'} hS hS' := by
    change star (S.val.1 + S'.val.1) = -(S.val.1 + S'.val.1) ∧
      star (S.val.2.1 + S'.val.2.1) = -(S.val.2.2 + S'.val.2.2)
    rw [star_add, star_add, hS.1, hS.2, hS'.1, hS'.2, neg_add, neg_add]
    exact ⟨rfl, rfl⟩
  smul_mem' t S hS := by
    change star ((t : ℂ) • S.val.1) = -((t : ℂ) • S.val.1) ∧
      star ((t : ℂ) • S.val.2.1) = -((t : ℂ) • S.val.2.2)
    rw [star_smul, star_smul, hS.1, hS.2, Complex.star_def, Complex.conj_ofReal, smul_neg, smul_neg]
    exact ⟨rfl, rfl⟩

theorem isClosed_symmetricRelative [ContinuousStar 𝓑] :
    IsClosed (symmetricRelative R : Set (relativeBimodule R)) :=
  isClosed_eq (f := fun X : relativeBimodule R ↦ star X.val.1) (g := fun X ↦ X.val.2)
    (by fun_prop) (by fun_prop)

theorem bimoduleLie_mem_symmetricRelative {S : relativeAlgebra R} (hS : S ∈ skewRelative R)
    {X : relativeBimodule R} (hX : X ∈ symmetricRelative R) :
    bimoduleLie S X ∈ symmetricRelative R := by
  change star (S.val.1 * X.val.1 - X.val.1 * S.val.2.1) =
    S.val.2.2 * X.val.2 - X.val.2 * S.val.1
  rw [star_sub, star_mul, star_mul, hS.1, hS.2, show star X.val.1 = X.val.2 from hX]
  noncomm_ring

theorem prim_ofResolvent_mem_skewRelative
    {𝒟 : relativeBimodule R →L[ℂ] relativeBimodule R} {L₀ : relativeBimodule R →L[ℂ] 𝓑}
    (h : ∀ X, L₀ X * R - R * L₀ X = R * (X - 𝒟 X).val.1)
    (h𝒟 : ∀ X ∈ symmetricRelative R, 𝒟 X ∈ symmetricRelative R)
    (hL : ∀ X ∈ symmetricRelative R, star (L₀ X) = -L₀ X) {X : relativeBimodule R}
    (hX : X ∈ symmetricRelative R) :
    (BlockSplitting.ofResolvent 𝒟 L₀ h).prim X ∈ skewRelative R := by
  refine ⟨hL X hX, ?_⟩
  change star (L₀ X + (X - 𝒟 X).val.1) = -(L₀ X - (X - 𝒟 X).val.2)
  rw [star_add, hL X hX, show star (X - 𝒟 X).val.1 = (X - 𝒟 X).val.2 from
    (symmetricRelative R).sub_mem hX (h𝒟 X hX), neg_sub, neg_add_eq_sub]

end Star

end ManyBody
