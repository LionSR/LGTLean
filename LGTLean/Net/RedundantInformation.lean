/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import QICLean.Analysis.TraceNorm.BlockDiagonal
import QICLean.Analysis.TraceNorm.RectangularTraceNormContraction
import QICLean.Entropy.Conditional.ControlledContinuity
import QICLean.Entropy.StrongSubadditivity.UnnormalizedStrongSubadditivity

/-!
# Conditional mutual information from a symmetry that is a product over three parts

Let `ρ` be a state on `A ⊗ B ⊗ C` and let a finite abelian group `Z` act by unitaries `t_z` on `C`
and `u_z` on `A ⊗ B` with `t_z ρ = u_z ρ`. For a vector `Ω` fixed by the products `T_A T_B T_C` of
commuting unitaries, `t_z = T_C` and `u_z = (T_A T_B)⁻¹`. Then the character of `Z` measured by `t`
on `C` can be read off from `A ⊗ B` as well.

* `Entropy.conditionalEntropy_measured_le`: for measurements `P_x` on `C` and `Q_x` on `A ⊗ B` with
  `P_x ρ = Q_x ρ`,

  `S(X|B) ≤ S(AB) + S(BC) - S(B) - S(ABC) = I(A : C | B)`,

  where `X` is the result of the measurement.
* `Entropy.log_card_sub_le_condMutualInfo`: if `‖Tr_{AC}(t_z ρ)‖₁ ≤ ε_z` for `z ≠ 0`, that is, if
  `t_z` is uncorrelated with every operator on `B`, then with `2 δ = ∑_{z ≠ 0} ε_z`

  `log |Z| - 4 √δ log(e |Z|) ≤ I(A : C | B)`.

* `Entropy.traceNorm_tracedState_le_of_charge`: a bound `ε_z` from a second state with
  `t_z ρ' = ω u_z ρ'`, `ω ≠ 1`, that is near `ρ` on `A B` and on `B C`.

The last two together are `Entropy.log_card_sub_le_condMutualInfo_of_charges`. The dimensions of
`A`, `B`, `C` do not enter. In the application, in
`docs/conjectures/gap_and_confinement.md`, `A ∪ B ∪ C` is an annulus, the product of the unitaries
is an 't Hooft loop, and the second state has a static charge in the hole.

*Proof.* The result `X` of the measurement on `C` is copied to a register. This changes neither
`S(ABC)` nor `S(BC)`, and the state of `A B X` has the entropy of `A B`, since `X` is a function of
a measurement on `A B`. Strong subadditivity for `A`, `B X`, `C` gives the first statement. The
second is the continuity of `S(X|B)`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace Entropy

variable {A B C X : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C] [Fintype X] [DecidableEq X]

/-- The entropy does not change under an isometry. -/
theorem vonNeumannEntropy_isometry_conj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (h : (V * ρ * Vᴴ).IsHermitian) :
    vonNeumannEntropy (V * ρ * Vᴴ) h = vonNeumannEntropy ρ hρ := by
  have h1 : Vᴴ * (V * ρ) = ρ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [vonNeumannEntropy_mul_comm (V * ρ) Vᴴ h (h1.symm ▸ hρ)]
  exact vonNeumannEntropy_congr h1 _ _

/-- The state of a measurement result on `X` together with the system `B`, given by the
unnormalized states of `B`. -/
def registerState (M : X → Matrix B B ℂ) : Matrix (X × B) (X × B) ℂ :=
  (blockDiagonal M).submatrix Prod.swap Prod.swap

omit [Fintype B] [DecidableEq B] [Fintype X] in
theorem registerState_apply (M : X → Matrix B B ℂ) (i j : X × B) :
    registerState M i j = if i.1 = j.1 then M i.1 i.2 j.2 else 0 := by
  rw [registerState, submatrix_apply, blockDiagonal_apply]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype X] in
theorem posSemidef_registerState [Finite B] [Finite X] {M : X → Matrix B B ℂ}
    (hM : ∀ x, (M x).PosSemidef) :
    (registerState M).PosSemidef := (PosSemidef.blockDiagonal hM).submatrix _

/-- The operator `Tr_{AC}(P ρ)` on `B`, for an operator `P` on `C`. -/
def tracedState (P : Matrix C C ℂ) (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix B B ℂ :=
  .of fun b b' ↦ ∑ a, ∑ c, ∑ c', P c c' * ρ (a, b, c') (a, b', c)

omit [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq C] [Fintype X] [DecidableEq X] in
theorem tracedState_sum_smul (s : Finset X) (z : X → ℂ) (P : X → Matrix C C ℂ)
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    tracedState (∑ x ∈ s, z x • P x) ρ = ∑ x ∈ s, z x • tracedState (P x) ρ := by
  ext b b'
  simp only [tracedState, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simp_rw [Finset.sum_comm (s := s)]

/-- The copy of the measurement result on `C` to a register. -/
private def copyIso (P : X → Matrix C C ℂ) : Matrix (A × (X × B) × C) (A × B × C) ℂ :=
  .of fun i j ↦ if i.1 = j.1 then if i.2.1.2 = j.2.1 then P i.2.1.1 i.2.2 j.2.2 else 0 else 0

/-- The same on `B ⊗ C`. -/
private def copyIsoBC (P : X → Matrix C C ℂ) : Matrix ((X × B) × C) (B × C) ℂ :=
  .of fun i j ↦ if i.1.2 = j.1 then P i.1.1 i.2 j.2 else 0

/-- The copy of the measurement result on `A ⊗ B`. -/
private def copyIsoAB (Q : X → Matrix (A × B) (A × B) ℂ) : Matrix (A × (X × B)) (A × B) ℂ :=
  .of fun i j ↦ Q i.2.1 (i.1, i.2.2) j

omit [DecidableEq X] in
private theorem sum_star_mul {P : X → Matrix C C ℂ} (hP : ∑ x, (P x)ᴴ * P x = 1) (c c' : C) :
    ∑ x, ∑ i, star (P x i c) * P x i c' = if c = c' then 1 else 0 := by
  have h := congrFun (congrFun hP c) c'
  rwa [Matrix.sum_apply, Matrix.one_apply] at h

omit [DecidableEq X] in
private theorem copyIso_isometry {P : X → Matrix C C ℂ} (hP : ∑ x, (P x)ᴴ * P x = 1) :
    (copyIso (A := A) (B := B) P)ᴴ * copyIso (A := A) (B := B) P = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [copyIso, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_star_mul hP,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, eq_comm]

omit [DecidableEq X] in
private theorem copyIsoBC_isometry {P : X → Matrix C C ℂ} (hP : ∑ x, (P x)ᴴ * P x = 1) :
    (copyIsoBC (B := B) P)ᴴ * copyIsoBC (B := B) P = 1 := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [copyIsoBC, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_star_mul hP,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : b = b' <;> simp [h1, eq_comm]

omit [DecidableEq X] in
private theorem copyIsoAB_isometry {Q : X → Matrix (A × B) (A × B) ℂ}
    (hQ : ∑ x, (Q x)ᴴ * Q x = 1) : (copyIsoAB Q)ᴴ * copyIsoAB Q = 1 := by
  ext i j
  rw [Matrix.one_apply, ← sum_star_mul hQ]
  simp only [copyIsoAB, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq C] [DecidableEq X] [Fintype X] in
private theorem copyIso_conj_apply (P : X → Matrix C C ℂ) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (i j : A × (X × B) × C) :
    (copyIso (A := A) (B := B) P * ρ * (copyIso (A := A) (B := B) P)ᴴ) i j =
      ∑ c', ∑ c, P i.2.1.1 i.2.2 c * ρ (i.1, i.2.1.2, c) (j.1, j.2.1.2, c') *
        star (P j.2.1.1 j.2.2 c') := by
  simp only [copyIso, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_mul]

/-- **A measurement result that is known on both sides.** Let `P_x` be the projections of a
measurement on `C` and `Q_x` operators on `A ⊗ B` with `∑ Q_x† Q_x = 1`, and let `P_x ρ = Q_x ρ`.
Then `S(X|B) ≤ S(AB) + S(BC) - S(B) - S(ABC)`, with the state `Tr_{AC}(P_x ρ)` of `B` for the
result `x`. -/
theorem conditionalEntropy_measured_le {P : X → Matrix C C ℂ} {Q : X → Matrix (A × B) (A × B) ℂ}
    (hP : ∀ x x', (P x')ᴴ * P x = if x = x' then P x else 0) (hP1 : ∑ x, P x = 1)
    (hQ : ∑ x, (Q x)ᴴ * Q x = 1) {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosSemidef)
    (hPQ : ∀ x, ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ P x) * reassoc ρ =
      (Q x ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ) :
    ∃ hτ : (registerState fun x ↦ tracedState (P x) ρ).PosSemidef,
      conditionalEntropy (registerState fun x ↦ tracedState (P x) ρ) hτ.isHermitian ≤
      vonNeumannEntropy (partialTraceRight (reassoc ρ))
          (partialTraceRight_isHermitian (hρ.isHermitian.submatrix _)) +
        vonNeumannEntropy (partialTraceLeft ρ) (partialTraceLeft_isHermitian hρ.isHermitian) -
        vonNeumannEntropy (partialTraceRight (partialTraceLeft ρ))
          (partialTraceRight_isHermitian (partialTraceLeft_isHermitian hρ.isHermitian)) -
        vonNeumannEntropy ρ hρ.isHermitian := by
  have hPs : ∑ x, (P x)ᴴ * P x = 1 := by simp only [hP, ite_true, hP1]
  -- the state with the register
  set ω := copyIso P * ρ * (copyIso P)ᴴ with hω
  have hωp : ω.PosSemidef := hρ.mul_mul_conjTranspose_same _
  have h1 := vonNeumannEntropy_isometry_conj (copyIso_isometry hPs) hρ.isHermitian hωp.isHermitian
  -- its part on `B X C`
  have h2 : partialTraceLeft ω = copyIsoBC P * partialTraceLeft ρ * (copyIsoBC P)ᴴ := by
    ext i j
    simp only [partialTraceLeft_apply, hω, copyIso_conj_apply]
    simp only [copyIsoBC, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_mul,
      partialTraceLeft_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ ↦ Finset.sum_comm
  have h2' : vonNeumannEntropy (partialTraceLeft ω)
      (partialTraceLeft_isHermitian hωp.isHermitian) =
      vonNeumannEntropy (partialTraceLeft ρ) (partialTraceLeft_isHermitian hρ.isHermitian) :=
    (vonNeumannEntropy_congr h2 _ (h2 ▸ partialTraceLeft_isHermitian hωp.isHermitian)).trans
      (vonNeumannEntropy_isometry_conj (copyIsoBC_isometry hPs) _ _)
  -- its part on `A B X`
  have h3 : partialTraceRight (reassoc ω) =
      copyIsoAB Q * partialTraceRight (reassoc ρ) * (copyIsoAB Q)ᴴ := by
    ext ⟨a, x, b⟩ ⟨a', x', b'⟩
    have h4 : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ P x) * reassoc ρ *
        ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ P x')ᴴ =
          (Q x ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ * ((Q x')ᴴ ⊗ₖ (1 : Matrix C C ℂ)) := by
      have hσ : (reassoc ρ)ᴴ = reassoc ρ := (hρ.isHermitian.submatrix _).eq
      have h5 := congrArg conjTranspose (hPQ x')
      rw [conjTranspose_mul, conjTranspose_mul, hσ] at h5
      rw [hPQ, Matrix.mul_assoc, h5, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one]
    have h6 := congrArg (fun M ↦ partialTraceRight M (a, b) (a', b')) h4
    simp only [partialTraceRight_kronecker_one_mul_mul] at h6
    refine Eq.trans ?_ h6
    simp only [partialTraceRight_apply, hω, submatrix_apply, Equiv.prodAssoc_apply,
      copyIso_conj_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star,
      star_zero, mul_ite, mul_zero, Finset.sum_mul, submatrix_apply, Equiv.prodAssoc_apply]
  have h3' : vonNeumannEntropy (partialTraceRight (reassoc ω))
      (partialTraceRight_isHermitian (hωp.isHermitian.submatrix _)) =
        vonNeumannEntropy (partialTraceRight (reassoc ρ))
          (partialTraceRight_isHermitian (hρ.isHermitian.submatrix _)) :=
    (vonNeumannEntropy_congr h3 _
      (h3 ▸ partialTraceRight_isHermitian (hωp.isHermitian.submatrix _))).trans
      (vonNeumannEntropy_isometry_conj (copyIsoAB_isometry hQ) _ _)
  -- its part on `B X`
  have h4 : partialTraceRight (partialTraceLeft ω) =
      registerState fun x ↦ tracedState (P x) ρ := by
    ext ⟨x, b⟩ ⟨x', b'⟩
    have h5 (c' c) : ∑ i, P x i c * star (P x' i c') = if x = x' then P x c' c else 0 := by
      have h6 := congrFun (congrFun (hP x x') c') c
      rw [Matrix.mul_apply] at h6
      simp only [conjTranspose_apply] at h6
      rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, h6]
      split_ifs <;> rfl
    rw [registerState_apply]
    simp only [partialTraceRight_apply, partialTraceLeft_apply, hω, copyIso_conj_apply]
    rw [Finset.sum_comm]
    have h7 (a : A) : ∑ i, ∑ c', ∑ c, P x i c * ρ (a, b, c) (a, b', c') * star (P x' i c') =
        ∑ c', ∑ c, (if x = x' then P x c' c else 0) * ρ (a, b, c) (a, b', c') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← h5, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h7]
    split_ifs with h
    · rfl
    · simp
  -- the state of `B`
  have h8 : partialTraceLeft (registerState fun x ↦ tracedState (P x) ρ) =
      partialTraceRight (partialTraceLeft ρ) := by
    have h9 := tracedState_sum_smul Finset.univ (fun _ ↦ 1) P ρ
    simp only [one_smul, hP1] at h9
    ext b b'
    simp only [partialTraceLeft_apply, partialTraceRight_apply, registerState_apply, ite_true]
    rw [← Matrix.sum_apply, ← h9]
    simp only [tracedState, of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  have hτ := h4 ▸ hωp.partialTraceLeft.partialTraceRight
  refine ⟨hτ, ?_⟩
  have h := strongSubadditivity_of_posSemidef ω hωp
  rw [h1, h2', h3', vonNeumannEntropy_congr h4 _ hτ.isHermitian] at h
  rw [conditionalEntropy, vonNeumannEntropy_congr h8 _
    (partialTraceRight_isHermitian (partialTraceLeft_isHermitian hρ.isHermitian))]
  linarith

/-! ### A finite abelian group of unitaries -/

section Group

variable {Z : Type*} [AddCommGroup Z] [Fintype Z] [DecidableEq Z]

/-- **A unitary representation of a finite abelian group** by matrices. -/
structure IsUnitaryFamily {n : Type*} [Fintype n] [DecidableEq n] (t : Z → Matrix n n ℂ) :
    Prop where
  /-- The neutral element. -/
  zero : t 0 = 1
  /-- The product. -/
  add : ∀ z w, t (z + w) = t z * t w
  /-- The inverse. -/
  star : ∀ z, (t z)ᴴ = t (-z)

/-- The projection onto the vectors that transform with the character `χ`. -/
def charProjection {n : Type*} (t : Z → Matrix n n ℂ) (χ : AddChar Z ℂ) : Matrix n n ℂ :=
  ∑ z, ((Fintype.card Z : ℂ)⁻¹ * χ (-z)) • t z

variable {n : Type*} [Fintype n] [DecidableEq n] {t : Z → Matrix n n ℂ}

omit [Fintype Z] [DecidableEq Z] in
theorem IsUnitaryFamily.conjTranspose_mul_self (ht : IsUnitaryFamily t) (z : Z) :
    (t z)ᴴ * t z = 1 := by rw [ht.star, ← ht.add, neg_add_cancel, ht.zero]

omit [DecidableEq Z] in
theorem IsUnitaryFamily.sum_charProjection (ht : IsUnitaryFamily t) :
    ∑ χ, charProjection t χ = 1 := by
  classical
  simp only [charProjection]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, neg_eq_zero, mul_ite,
    mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul, ht.zero]

omit [DecidableEq Z] in
theorem IsUnitaryFamily.conjTranspose_charProjection (ht : IsUnitaryFamily t)
    (χ : AddChar Z ℂ) : (charProjection t χ)ᴴ = charProjection t χ := by
  simp only [charProjection, conjTranspose_sum, conjTranspose_smul, ht.star, star_mul', star_inv₀,
    star_natCast]
  refine Fintype.sum_equiv (Equiv.neg Z) _ _ fun z ↦ ?_
  rw [Equiv.neg_apply, neg_neg, AddChar.map_neg_eq_conj, Complex.star_def, Complex.conj_conj]

omit [DecidableEq Z] in
theorem IsUnitaryFamily.charProjection_mul [DecidableEq (AddChar Z ℂ)] (ht : IsUnitaryFamily t)
    (χ χ' : AddChar Z ℂ) :
    charProjection t χ' * charProjection t χ = if χ = χ' then charProjection t χ else 0 := by
  classical
  have hN : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : charProjection t χ' * charProjection t χ = ∑ s, ((Fintype.card Z : ℂ)⁻¹ *
      ((Fintype.card Z : ℂ)⁻¹ * (∑ z, (χ - χ') z)) * χ (-s)) • t s := by
    simp only [charProjection, Finset.sum_mul_sum, smul_mul_smul_comm, ← ht.add]
    have h2 (z : Z) : ∑ w, ((Fintype.card Z : ℂ)⁻¹ * χ' (-z) * ((Fintype.card Z : ℂ)⁻¹ * χ (-w))) •
        t (z + w) = ∑ s, ((Fintype.card Z : ℂ)⁻¹ * χ' (-z) * ((Fintype.card Z : ℂ)⁻¹ *
          (χ z * χ (-s)))) • t s := by
      refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun w ↦ ?_
      rw [Equiv.coe_addLeft, ← AddChar.map_add_eq_mul, neg_add, add_neg_cancel_left]
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_smul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [AddChar.sub_apply', div_eq_mul_inv, ← AddChar.map_neg_eq_inv]
    ring
  rw [h1, AddChar.sum_eq_ite]
  by_cases h : χ = χ'
  · subst h
    simp only [sub_self, ite_true, inv_mul_cancel₀ hN, mul_one, charProjection]
  · simp only [sub_eq_zero, h, ite_false, mul_zero, zero_mul, zero_smul, Finset.sum_const_zero]

/-! ### The operators that remain on `B` -/

omit [DecidableEq A] [DecidableEq C] in
/-- `Tr_{AC}(P ρ)` depends on the state on `B C` only. -/
theorem tracedState_eq_right (P : Matrix C C ℂ) (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    tracedState P ρ =
      partialTraceRight (((1 : Matrix B B ℂ) ⊗ₖ P) * partialTraceLeft ρ) := by
  ext b b'
  simp only [tracedState, of_apply, partialTraceRight_apply, partialTraceLeft_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- If `P ρ = c U ρ` with `U` on `A B`, then `Tr_{AC}(P ρ) = c Tr_A(U ρ_{AB})`. -/
theorem tracedState_eq_left {P : Matrix C C ℂ} {U : Matrix (A × B) (A × B) ℂ} {c : ℂ}
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (h : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ P) *
      reassoc ρ = c • ((U ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ)) :
    tracedState P ρ = c • partialTraceLeft (U * partialTraceRight (reassoc ρ)) := by
  have h1 : tracedState P ρ = partialTraceLeft (partialTraceRight
      (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ P) * reassoc ρ)) := by
    ext b b'
    simp only [tracedState, of_apply, partialTraceRight_apply, partialTraceLeft_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, submatrix_apply, Equiv.prodAssoc_apply]
  have h2 := partialTraceRight_kronecker_one_mul_mul U 1 (reassoc ρ)
  rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h2
  rw [h1, h, ← h2]
  ext b b'
  simp only [partialTraceLeft_apply, partialTraceRight_apply, Matrix.smul_apply, Finset.smul_sum]

private theorem norm_le_one_of_isometry {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hU

private theorem traceNorm_mul_le_of_isometry {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (M : Matrix m m ℂ) :
    traceNorm (U * M) ≤ traceNorm M := by
  have h := traceNorm_mul_conjTranspose_le M U 1 (norm_le_one_of_isometry hU)
    (norm_le_one_of_isometry (by simp))
  rwa [conjTranspose_one, Matrix.mul_one] at h

/-- **A charge that cannot be seen on `A B` and `B C` makes the unitary on `C` independent of
`B`.** Let `t` be a unitary on `C` and `u` one on `A ⊗ B`, with `t ρ = u ρ` and `t ρ' = ω u ρ'`,
`|ω| ≤ 1`. If the trace norms of the differences of `ρ` and `ρ'` on `A B` and on `B C` are at most
`δ₁` and `δ₂`, then `|1 - ω| ‖Tr_{AC}(t ρ)‖₁ ≤ δ₁ + δ₂`. -/
theorem traceNorm_tracedState_le_of_charge {t : Matrix C C ℂ} {u : Matrix (A × B) (A × B) ℂ}
    (ht : tᴴ * t = 1) (hu : uᴴ * u = 1) {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    {ρ ρ' : Matrix (A × B × C) (A × B × C) ℂ}
    (h : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ t) * reassoc ρ =
      (u ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ)
    (h' : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ t) * reassoc ρ' =
      ω • ((u ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ')) {δ₁ δ₂ : ℝ}
    (h1 : traceNorm (partialTraceRight (reassoc ρ) - partialTraceRight (reassoc ρ')) ≤ δ₁)
    (h2 : traceNorm (partialTraceLeft ρ - partialTraceLeft ρ') ≤ δ₂) :
    ‖1 - ω‖ * traceNorm (tracedState t ρ) ≤ δ₁ + δ₂ := by
  set F := tracedState t ρ with hF
  set M := partialTraceLeft (u * partialTraceRight (reassoc ρ)) with hM
  set M' := partialTraceLeft (u * partialTraceRight (reassoc ρ')) with hM'
  have h3 : F = M := by
    rw [hF, tracedState_eq_left (c := 1) (by rw [one_smul]; exact h), one_smul]
  have h4 : tracedState t ρ' = ω • M' := tracedState_eq_left h'
  have ht' : ((1 : Matrix B B ℂ) ⊗ₖ t)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ t) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht, Matrix.one_mul,
      one_kronecker_one]
  have h5 : traceNorm (F - tracedState t ρ') ≤ δ₂ := by
    have h6 : F - tracedState t ρ' = partialTraceRight (((1 : Matrix B B ℂ) ⊗ₖ t) *
        (partialTraceLeft ρ - partialTraceLeft ρ')) := by
      rw [hF, tracedState_eq_right, tracedState_eq_right, Matrix.mul_sub]
      ext b b'
      simp only [Matrix.sub_apply, partialTraceRight_apply, Finset.sum_sub_distrib]
    rw [h6]
    exact (traceNorm_partialTraceRight_le _).trans ((traceNorm_mul_le_of_isometry ht' _).trans h2)
  have h7 : traceNorm (M - M') ≤ δ₁ := by
    have h8 : M - M' = partialTraceLeft (u * (partialTraceRight (reassoc ρ) -
        partialTraceRight (reassoc ρ'))) := by
      rw [hM, hM', Matrix.mul_sub]
      ext b b'
      simp only [Matrix.sub_apply, partialTraceLeft_apply, Finset.sum_sub_distrib]
    rw [h8]
    exact (traceNorm_partialTraceLeft_le _).trans ((traceNorm_mul_le_of_isometry hu _).trans h1)
  have h9 : (1 - ω) • F = (F - tracedState t ρ') + (-ω) • (M - M') := by
    rw [h4, h3]
    module
  rw [← traceNorm_smul, h9]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_smul, norm_neg, add_comm]
  exact add_le_add ((mul_le_of_le_one_left (traceNorm_nonneg _) hω).trans h7) h5

/-! ### The bound -/

omit [DecidableEq B] in
/-- The entropy of a uniformly distributed variable that is independent of `B`. -/
private theorem conditionalEntropy_uniform [DecidableEq B] [Nonempty X] {σ : Matrix B B ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (h : (registerState fun _ : X ↦ (Fintype.card X : ℂ)⁻¹ • σ).IsHermitian) :
    conditionalEntropy (registerState fun _ : X ↦ (Fintype.card X : ℂ)⁻¹ • σ) h =
      Real.log (Fintype.card X) := by
  have hN : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hU : ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  have hU1 : ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)).trace = 1 := by
    rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hN]
  have h1 : (registerState fun _ : X ↦ (Fintype.card X : ℂ)⁻¹ • σ) =
      ((Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ)) ⊗ₖ σ := by
    ext i j
    rw [registerState_apply]
    simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have h2 : partialTraceLeft (registerState fun _ : X ↦ (Fintype.card X : ℂ)⁻¹ • σ) = σ := by
    rw [h1]
    exact (partialTraceLeft_kronecker _ _).trans (by rw [hU1, one_smul])
  rw [conditionalEntropy, vonNeumannEntropy_congr h2 _ hσ.isHermitian,
    vonNeumannEntropy_congr h1 _ (hU.kronecker hσ).isHermitian,
    vonNeumannEntropy_kronecker hU hσ hU1 hσ1,
    vonNeumannEntropy_inv_card_smul_one _ rfl Fintype.card_pos, add_sub_cancel_right]

/-- **Conditional mutual information from a symmetry that is a product over three parts.** Let `t`
and `u` be unitary representations of a finite abelian group `Z` on `C` and on `A ⊗ B`, and let the
state `ρ` on `A ⊗ B ⊗ C` satisfy `t_z ρ = u_z ρ` for all `z`. If
`½ ∑_{z ≠ 0} ‖Tr_{AC}(t_z ρ)‖₁ ≤ δ`, then
`log |Z| - 4 √δ log(e |Z|) ≤ S(AB) + S(BC) - S(B) - S(ABC)`.
The dimensions do not enter. -/
theorem log_card_sub_le_condMutualInfo {t : Z → Matrix C C ℂ} {u : Z → Matrix (A × B) (A × B) ℂ}
    (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u) {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (h : ∀ z, ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ t z) * reassoc ρ =
      (u z ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ) {δ : ℝ}
    (hδ : (∑ z ∈ Finset.univ.erase 0, traceNorm (tracedState (t z) ρ)) / 2 ≤ δ) :
    Real.log (Fintype.card Z) - 4 * √δ * Real.log (Real.exp 1 * Fintype.card Z) ≤
      vonNeumannEntropy (partialTraceRight (reassoc ρ))
          (partialTraceRight_isHermitian (hρ.isHermitian.submatrix _)) +
        vonNeumannEntropy (partialTraceLeft ρ) (partialTraceLeft_isHermitian hρ.isHermitian) -
        vonNeumannEntropy (partialTraceRight (partialTraceLeft ρ))
          (partialTraceRight_isHermitian (partialTraceLeft_isHermitian hρ.isHermitian)) -
        vonNeumannEntropy ρ hρ.isHermitian := by
  classical
  have hX : Fintype.card (AddChar Z ℂ) = Fintype.card Z := AddChar.card_eq
  have hN : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨hτ, h1⟩ := conditionalEntropy_measured_le (P := charProjection t) (Q := charProjection u)
    (fun χ χ' ↦ by rw [ht.conjTranspose_charProjection, ht.charProjection_mul])
    ht.sum_charProjection (by
      simp only [hu.conjTranspose_charProjection, hu.charProjection_mul, ite_true,
        hu.sum_charProjection]) hρ fun χ ↦ by
      have h2 : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ charProjection t χ) =
          ∑ z, ((Fintype.card Z : ℂ)⁻¹ * χ (-z)) • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ t z) := by
        ext i j
        simp only [charProjection, kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      have h3 : (charProjection u χ ⊗ₖ (1 : Matrix C C ℂ)) =
          ∑ z, ((Fintype.card Z : ℂ)⁻¹ * χ (-z)) • (u z ⊗ₖ (1 : Matrix C C ℂ)) := by
        ext i j
        simp only [charProjection, kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [h2, h3, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [Matrix.smul_mul, Matrix.smul_mul, h]
  refine le_trans ?_ h1
  -- the state of `B`
  set σ := tracedState (t 0) ρ with hσd
  have hσe : σ = partialTraceRight (partialTraceLeft ρ) := by
    rw [hσd, ht.zero, tracedState_eq_right, one_kronecker_one, Matrix.one_mul]
  have hσ : σ.PosSemidef := hσe ▸ hρ.partialTraceLeft.partialTraceRight
  have hσ1 : σ.trace = 1 := by
    rw [hσe, trace_partialTraceRight, trace_partialTraceLeft, hρ1]
  set τ := registerState fun χ ↦ tracedState (charProjection t χ) ρ with hτd
  set υ := registerState fun _ : AddChar Z ℂ ↦ (Fintype.card (AddChar Z ℂ) : ℂ)⁻¹ • σ with hυd
  have hυ : υ.PosSemidef := posSemidef_registerState fun _ ↦ hσ.smul (by positivity)
  have hτe (χ : AddChar Z ℂ) : tracedState (charProjection t χ) ρ =
      ∑ z, ((Fintype.card Z : ℂ)⁻¹ * χ (-z)) • tracedState (t z) ρ := by
    rw [charProjection, tracedState_sum_smul]
  have htr (M : AddChar Z ℂ → Matrix B B ℂ) : (registerState M).trace = ∑ χ, (M χ).trace := by
    simp only [trace, diag_apply, Fintype.sum_prod_type, registerState_apply, ite_true]
  have hτ1 : τ.trace = 1 := by
    rw [hτd, htr, ← trace_sum]
    have h2 := tracedState_sum_smul Finset.univ (fun _ ↦ 1) (charProjection t) ρ
    simp only [one_smul, ht.sum_charProjection] at h2
    rw [← h2, ← ht.zero, ← hσd, hσ1]
  have hυ1 : υ.trace = 1 := by
    rw [hυd, htr, Finset.sum_const, Finset.card_univ, trace_smul, hσ1, nsmul_eq_mul, smul_eq_mul,
      mul_one, hX, mul_inv_cancel₀ hN]
  -- the distance from the uniform distribution
  have hdist : traceDistance τ υ ≤ δ := by
    refine le_trans ?_ hδ
    rw [traceDistance]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    have h2 : τ - υ = reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (blockDiagonal
        fun χ : AddChar Z ℂ ↦ ∑ z ∈ Finset.univ.erase 0,
          ((Fintype.card Z : ℂ)⁻¹ * χ (-z)) • tracedState (t z) ρ) := by
      ext i j
      rw [Matrix.sub_apply, hτd, hυd, registerState_apply, registerState_apply, reindex_apply,
        submatrix_apply, blockDiagonal_apply]
      change _ = if i.1 = j.1 then _ else _
      split_ifs with h3
      · rw [← Matrix.sub_apply, hτe, hX, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), neg_zero,
          AddChar.map_zero_eq_one, mul_one, ← hσd, add_sub_cancel_left]
        rfl
      · rw [sub_zero]
    rw [h2, traceNorm_reindex, traceNorm_blockDiagonal]
    have h3 (χ : AddChar Z ℂ) : traceNorm (∑ z ∈ Finset.univ.erase 0,
        ((Fintype.card Z : ℂ)⁻¹ * χ (-z)) • tracedState (t z) ρ) ≤ (Fintype.card Z : ℝ)⁻¹ *
          ∑ z ∈ Finset.univ.erase 0, traceNorm (tracedState (t z) ρ) := by
      refine (traceNorm_sum_smul_le _ _ _).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [norm_mul, AddChar.norm_apply, mul_one, norm_inv, Complex.norm_natCast]
    refine (Finset.sum_le_sum fun χ _ ↦ h3 χ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, hX, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  have h4 := abs_conditionalEntropy_sub_le_sqrt hτ hυ hτ1 hυ1
  rw [conditionalEntropy_uniform hσ hσ1, hX] at h4
  have h5 : 0 ≤ Real.log (Real.exp 1 * Fintype.card Z) := by
    refine Real.log_nonneg ?_
    have h6 : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have h6 : 4 * √(traceDistance τ υ) * Real.log (Real.exp 1 * Fintype.card Z) ≤
      4 * √δ * Real.log (Real.exp 1 * Fintype.card Z) := by
    gcongr
  linarith [(abs_le.1 h4).1]

/-- **Charges that cannot be seen on `A B` and on `B C` force conditional mutual information**
between `A` and `C`. Let `t_z ρ = u_z ρ` as in `Entropy.log_card_sub_le_condMutualInfo`. For every
`z ≠ 0` let there be a matrix `ρ'_z` with `t_z ρ'_z = ω_z u_z ρ'_z`, `ω_z ≠ 1`, `|ω_z| ≤ 1`, whose
marginals on `A B` and `B C` differ from those of `ρ` by at most `δ₁(z)` and `δ₂(z)` in trace norm.
Then, with `2 δ = ∑_{z ≠ 0} (δ₁(z) + δ₂(z)) / |1 - ω_z|`,
`log |Z| - 4 √δ log(e |Z|) ≤ S(AB) + S(BC) - S(B) - S(ABC)`. -/
theorem log_card_sub_le_condMutualInfo_of_charges {t : Z → Matrix C C ℂ}
    {u : Z → Matrix (A × B) (A × B) ℂ} (ht : IsUnitaryFamily t) (hu : IsUnitaryFamily u)
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (h : ∀ z, ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ t z) * reassoc ρ =
      (u z ⊗ₖ (1 : Matrix C C ℂ)) * reassoc ρ)
    {ρ' : Z → Matrix (A × B × C) (A × B × C) ℂ} {ω : Z → ℂ} {δ₁ δ₂ : Z → ℝ}
    (hω : ∀ z ≠ 0, ‖ω z‖ ≤ 1) (hω1 : ∀ z ≠ 0, ω z ≠ 1)
    (h' : ∀ z ≠ 0, ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ t z) * reassoc (ρ' z) =
      ω z • ((u z ⊗ₖ (1 : Matrix C C ℂ)) * reassoc (ρ' z)))
    (h1 : ∀ z ≠ 0, traceNorm (partialTraceRight (reassoc ρ) -
      partialTraceRight (reassoc (ρ' z))) ≤ δ₁ z)
    (h2 : ∀ z ≠ 0, traceNorm (partialTraceLeft ρ - partialTraceLeft (ρ' z)) ≤ δ₂ z) :
    Real.log (Fintype.card Z) - 4 * √((∑ z ∈ Finset.univ.erase 0,
      (δ₁ z + δ₂ z) / ‖1 - ω z‖) / 2) * Real.log (Real.exp 1 * Fintype.card Z) ≤
      vonNeumannEntropy (partialTraceRight (reassoc ρ))
          (partialTraceRight_isHermitian (hρ.isHermitian.submatrix _)) +
        vonNeumannEntropy (partialTraceLeft ρ) (partialTraceLeft_isHermitian hρ.isHermitian) -
        vonNeumannEntropy (partialTraceRight (partialTraceLeft ρ))
          (partialTraceRight_isHermitian (partialTraceLeft_isHermitian hρ.isHermitian)) -
        vonNeumannEntropy ρ hρ.isHermitian := by
  refine log_card_sub_le_condMutualInfo ht hu hρ hρ1 h (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun z hz ↦ ?_) zero_le_two)
  have hz0 := Finset.ne_of_mem_erase hz
  rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (hω1 z hz0).symm)), mul_comm]
  exact traceNorm_tracedState_le_of_charge (ht.conjTranspose_mul_self z)
    (hu.conjTranspose_mul_self z) (hω z hz0) (h z) (h' z hz0) (h1 z hz0) (h2 z hz0)

end Group

end Entropy
