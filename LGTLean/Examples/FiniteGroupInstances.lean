/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupMagnetic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The transition for `ℤ_N` and for the quaternion group

The hypotheses of `LGT.GroupElement.exists_transition` for two gauge groups.

* `ℤ_N`, `N ≥ 2`, with a charge one and the electric energy `Σ_{g = ±1} (1 - Θ_g)`, which is
  `2 - 2 cos (2πk/N)` in the flux basis for `N ≥ 3`
  (`LGT.GroupElement.exists_transition_zmod`).
* The quaternion group `Q₈ ⊂ SU(2)` with a charge in the two-dimensional representation and the
  electric energy `Σ_g (1 - Θ_g)`, that is `8` on every nontrivial representation
  (`LGT.GroupElement.exists_transition_quaternion`).

For both, deconfinement at high temperature also holds with the magnetic term
`β Σ_p (tr U_p + h.c.)`, `β ≤ 0` (`LGT.GroupElement.exists_magnetic_deconfinement_zmod`,
`LGT.GroupElement.exists_magnetic_deconfinement_quaternion`).
-/

open Matrix Finset
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

/-! ### Cyclic groups -/

section Cyclic

variable (N : ℕ) [NeZero N]

/-- The charge one of `ℤ_N`: `k ↦ e^{2πik/N}` as a matrix with one row. -/
def cyclicCharge : Multiplicative (ZMod N) →* Matrix Unit Unit ℂ where
  toFun k := ZMod.stdAddChar k.toAdd • 1
  map_one' := by simp
  map_mul' k l := by
    rw [toAdd_mul, AddChar.map_add_eq_mul, smul_mul_smul_comm, Matrix.one_mul]

theorem cyclicCharge_apply (k : Multiplicative (ZMod N)) :
    cyclicCharge N k = ZMod.stdAddChar k.toAdd • 1 := rfl

theorem cyclicCharge_mem_unitaryGroup (k : Multiplicative (ZMod N)) :
    cyclicCharge N k ∈ Matrix.unitaryGroup Unit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, cyclicCharge_apply, star_smul, star_one, smul_mul_smul_comm,
    Matrix.one_mul, Complex.star_def, Complex.mul_conj', AddChar.norm_apply]
  simp

/-- The weight of the elements `±1`. -/
def cyclicWeight (k : Multiplicative (ZMod N)) : ℝ :=
  if k.toAdd = 1 ∨ k.toAdd = -1 then 1 else 0

theorem isLaplaceWeight_cyclicWeight : ClassHeat.IsLaplaceWeight (cyclicWeight N) where
  nonneg k := by unfold cyclicWeight; split_ifs <;> norm_num
  conj g k := by rw [mul_inv_cancel_comm]
  inv k := by
    have h1 : (k⁻¹).toAdd = -k.toAdd := rfl
    have h2 : (-k.toAdd = 1 ∨ -k.toAdd = -1) ↔ (k.toAdd = 1 ∨ k.toAdd = -1) := by
      rw [neg_inj, neg_eq_iff_eq_neg, or_comm]
    unfold cyclicWeight
    simp only [h1, h2]

theorem closure_cyclicWeight :
    Subgroup.closure {k : Multiplicative (ZMod N) | cyclicWeight N k ≠ 0} = ⊤ := by
  refine eq_top_iff.2 fun k _ ↦ ?_
  have h1 : Multiplicative.ofAdd (1 : ZMod N) ∈
      Subgroup.closure {k : Multiplicative (ZMod N) | cyclicWeight N k ≠ 0} :=
    Subgroup.subset_closure (by simp [cyclicWeight])
  have h2 : k = Multiplicative.ofAdd (1 : ZMod N) ^ (k.toAdd).val := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  rw [h2]
  exact Subgroup.pow_mem _ h1 _

/-- The hypotheses on the charge one of `ℤ_N`, `N ≥ 2`. -/
theorem cyclicCharge_center (hN : 2 ≤ N) :
    (∀ z ∈ Subgroup.center (Multiplicative (ZMod N)), ∃ ζ : ℂ, cyclicCharge N z = ζ • 1) ∧
      ∃ z ∈ Subgroup.center (Multiplicative (ZMod N)), cyclicCharge N z ≠ 1 := by
  refine ⟨fun z _ ↦ ⟨_, rfl⟩, Multiplicative.ofAdd 1,
    Subgroup.mem_center_iff.2 fun g ↦ mul_comm _ _, fun h ↦ ?_⟩
  have h1 := congrFun (congrFun h ()) ()
  rw [cyclicCharge_apply] at h1
  have h2 : ZMod.stdAddChar (1 : ZMod N) = (1 : ℂ) := by simpa using h1
  have h3 := ZMod.injective_stdAddChar (h2.trans (AddChar.map_zero_eq_one _).symm)
  have : Fact (1 < N) := ⟨hN⟩
  exact one_ne_zero h3

end Cyclic

/-- The Laplacian of the weight of the nontrivial element of `ℤ₂`. -/
theorem laplace_cyclicWeight_two (g : Multiplicative (ZMod 2)) :
    ClassHeat.laplace (cyclicWeight 2) g = if g = 1 then 1 else -1 := by
  have huniv : (univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by decide
  have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
  have w0 : cyclicWeight 2 1 = 0 := by
    unfold cyclicWeight
    exact ite_eq_right (by decide)
  have w1 : cyclicWeight 2 (Multiplicative.ofAdd 1) = 1 := by
    unfold cyclicWeight
    exact ite_eq_left (by decide)
  have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  rw [ClassHeat.laplace, huniv, sum_pair hne, w0, w1]
  rcases hg with rfl | rfl
  · simp [w0]
  · rw [ite_eq_right hne.symm, ite_eq_right hne.symm, w1]
    norm_num

/-! ### The quaternion group -/

section Quaternion

/-- The diagonal matrix of `a^i`. -/
def quaternionDiag (i : ZMod (2 * 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I ^ i.val, 0; 0, (-Complex.I) ^ i.val]

/-- The matrix of `x`. -/
def quaternionFlip : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

theorem quaternionDiag_mul (i j : ZMod (2 * 2)) :
    quaternionDiag i * quaternionDiag j = quaternionDiag (i + j) := by
  have h1 : ∀ z : ℂ, z ^ 4 = 1 → z ^ i.val * z ^ j.val = z ^ (i + j).val := fun z hz ↦ by
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_mod _ hz
  have h2 := h1 Complex.I Complex.I_pow_four
  have h3 := h1 (-Complex.I) (by rw [neg_pow, Complex.I_pow_four]; norm_num)
  simp [quaternionDiag, h2, h3]

theorem quaternionDiag_zero : quaternionDiag 0 = 1 := by
  simp [quaternionDiag, Matrix.one_fin_two]

theorem quaternionFlip_mul_self : quaternionFlip * quaternionFlip = quaternionDiag 2 := by
  have h1 : (2 : ZMod (2 * 2)).val = 2 := rfl
  have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  simp [quaternionFlip, quaternionDiag, h1, h2]

theorem quaternionDiag_mul_flip (i : ZMod (2 * 2)) :
    quaternionDiag i * quaternionFlip = quaternionFlip * quaternionDiag (-i) := by
  have h1 : Complex.I ^ i.val * (-Complex.I) ^ i.val = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  have h2 : quaternionDiag (-i) * quaternionDiag i = 1 := by
    rw [quaternionDiag_mul, neg_add_cancel, quaternionDiag_zero]
  have h3 : !![(-Complex.I) ^ i.val, 0; 0, Complex.I ^ i.val] * quaternionDiag i = 1 := by
    have h4 : (-Complex.I) ^ i.val * Complex.I ^ i.val = 1 := by rw [mul_comm, h1]
    simp [quaternionDiag, h1, h4, Matrix.one_fin_two]
  have h5 : quaternionDiag i * quaternionDiag (-i) = 1 := by
    rw [quaternionDiag_mul, add_neg_cancel, quaternionDiag_zero]
  have h6 : quaternionDiag (-i) = !![(-Complex.I) ^ i.val, 0; 0, Complex.I ^ i.val] := by
    calc _ = !![(-Complex.I) ^ i.val, 0; 0, Complex.I ^ i.val] *
          (quaternionDiag i * quaternionDiag (-i)) := by
          rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
      _ = _ := by rw [h5, Matrix.mul_one]
  rw [h6]
  simp [quaternionDiag, quaternionFlip]

/-- **The two-dimensional representation of `Q₈`.** -/
def quaternionRep : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun
    | .a i => quaternionDiag i
    | .xa i => quaternionFlip * quaternionDiag i
  map_one' := quaternionDiag_zero
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j
    · exact (quaternionDiag_mul i j).symm
    · change quaternionFlip * quaternionDiag (j - i) = _
      change _ = quaternionDiag i * (quaternionFlip * quaternionDiag j)
      rw [← Matrix.mul_assoc, quaternionDiag_mul_flip, Matrix.mul_assoc, quaternionDiag_mul,
        neg_add_eq_sub]
    · change quaternionFlip * quaternionDiag (i + j) =
        quaternionFlip * quaternionDiag i * quaternionDiag j
      rw [Matrix.mul_assoc, quaternionDiag_mul]
    · change quaternionDiag ((2 : ℕ) + j - i) =
        quaternionFlip * quaternionDiag i * (quaternionFlip * quaternionDiag j)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (quaternionDiag i), quaternionDiag_mul_flip,
        Matrix.mul_assoc, quaternionDiag_mul, ← Matrix.mul_assoc, quaternionFlip_mul_self,
        quaternionDiag_mul]
      congr 1
      push_cast
      ring

theorem quaternionDiag_mem_unitaryGroup (i : ZMod (2 * 2)) :
    quaternionDiag i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1 : Complex.I ^ i.val * (-Complex.I) ^ i.val = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  have h2 : (-Complex.I) ^ i.val * Complex.I ^ i.val = 1 := by rw [mul_comm, h1]
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionDiag, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

theorem quaternionRep_mem_unitaryGroup (g : QuaternionGroup 2) :
    quaternionRep g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1 : quaternionFlip ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [quaternionFlip, Matrix.mul_apply, Fin.sum_univ_two]
  rcases g with i | i
  · exact quaternionDiag_mem_unitaryGroup i
  · exact mul_mem h1 (quaternionDiag_mem_unitaryGroup i)

/-- The centre of `Q₈`. -/
theorem quaternion_center (z : QuaternionGroup 2) (hz : z ∈ Subgroup.center (QuaternionGroup 2)) :
    z = 1 ∨ z = .a 2 := by
  have h1 := Subgroup.mem_center_iff.1 hz
  revert h1
  clear hz
  revert z
  decide

theorem quaternionRep_two : quaternionRep (.a 2) = (-1 : ℂ) • 1 := by
  change quaternionDiag 2 = _
  have h1 : (2 : ZMod (2 * 2)).val = 2 := rfl
  have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quaternionDiag, h1, h2]

/-- The hypotheses on the two-dimensional representation of `Q₈`. -/
theorem quaternionRep_center :
    (∀ z ∈ Subgroup.center (QuaternionGroup 2), ∃ ζ : ℂ, quaternionRep z = ζ • 1) ∧
      ∃ z ∈ Subgroup.center (QuaternionGroup 2), quaternionRep z ≠ 1 := by
  refine ⟨fun z hz ↦ ?_, .a 2, Subgroup.mem_center_iff.2 (by decide), fun h ↦ ?_⟩
  · rcases quaternion_center z hz with rfl | rfl
    · exact ⟨1, by rw [map_one, one_smul]⟩
    · exact ⟨-1, quaternionRep_two⟩
  · have h1 := congrFun (congrFun h 0) 0
    rw [quaternionRep_two] at h1
    norm_num at h1

/-- The weight one of every element except the identity. -/
def fullWeight (G : Type*) [Group G] [DecidableEq G] (g : G) : ℝ := if g = 1 then 0 else 1

theorem isLaplaceWeight_fullWeight (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    ClassHeat.IsLaplaceWeight (fullWeight G) where
  nonneg g := by unfold fullWeight; split_ifs <;> norm_num
  conj g k := by
    have h1 : k * g * k⁻¹ = 1 ↔ g = 1 := conj_eq_one_iff
    simp only [fullWeight, h1]
  inv g := by simp only [fullWeight, inv_eq_one]

theorem closure_fullWeight (G : Type*) [Group G] [DecidableEq G] :
    Subgroup.closure {g : G | fullWeight G g ≠ 0} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  by_cases hg : g = 1
  · rw [hg]
    exact one_mem _
  · exact Subgroup.subset_closure (by simp [fullWeight, hg])

end Quaternion

/-! ### The theorems -/

/-- The conclusion of `LGT.GroupElement.exists_transition` for a finite group `G`, a representation
`D`, a weight `w` and the dimension `d`: linear confinement at low temperature and deconfinement at
high temperature, for the same couplings. -/
def HasTransition {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
    [DecidableEq n] (D : G →* Matrix n n ℂ) (w : G → ℝ) (d : ℕ) : Prop :=
  ∃ γ C s₀ : ℝ, 0 < γ ∧ 0 < C ∧ 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L] {a β₀ : ℝ}, 0 < a →
    0 < β₀ → ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
      {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
      {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index n → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
      IsPureEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a φ₀ ω₀ →
      IsPairEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a x y φ ω →
        (C * Real.exp (-(β₀ * a * γ)) ≤ 1 →
          ∑ j, Real.exp (-(β₀ * ω j)) ≤ 4 * (Fintype.card n : ℝ) ^ 2 *
            (C * Real.exp (-(β₀ * a * γ))) ^ YangMills.latticeDist y x *
              ∑ i, Real.exp (-(β₀ * ω₀ i))) ∧
        (β₀ * a ≤ s₀ → L₀ ≤ L → 4 ∣ L →
          (Fintype.card n : ℝ) ^ 2 / 2 * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
            ∑ j, Real.exp (-(β₀ * ω j)))

/-- **Both phases for `ℤ_N`**, `N ≥ 2`, `d ≥ 2`, with a charge one and the electric energy
`Σ_{g = ±1} (1 - Θ_g)`. -/
theorem exists_transition_zmod (N : ℕ) [NeZero N] (hN : 2 ≤ N) {d : ℕ} (hd : 2 ≤ d) :
    HasTransition (cyclicCharge N) (cyclicWeight N) d :=
  exists_transition (isLaplaceWeight_cyclicWeight N) (closure_cyclicWeight N)
    (cyclicCharge_mem_unitaryGroup N) (cyclicCharge_center N hN).1 (cyclicCharge_center N hN).2 hd

/-- **Both phases for the quaternion group** `Q₈`, `d ≥ 2`, with a charge in the two-dimensional
representation and the electric energy `Σ_g (1 - Θ_g)`. -/
theorem exists_transition_quaternion {d : ℕ} (hd : 2 ≤ d) :
    HasTransition quaternionRep (fullWeight (QuaternionGroup 2)) d :=
  exists_transition (isLaplaceWeight_fullWeight _) (closure_fullWeight _)
    quaternionRep_mem_unitaryGroup quaternionRep_center.1 quaternionRep_center.2 hd

/-- The conclusion of `LGT.GroupElement.exists_magnetic_deconfinement_finite`: deconfinement at high
temperature with the magnetic term. -/
def HasMagneticDeconfinement {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
    [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ) (w : G → ℝ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
    ∀ {a β β₀ : ℝ}, 0 ≤ β₀ * a → β₀ * a ≤ s₀ → β₀ * β ≤ 0 → -(β₀ * β) ≤ s₀ →
    ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
      {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
      {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index n → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
      IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis _))
        (gaugeHom (hypercubicTorus L d) (YangMills.noMatter _ D))
        (ksHamiltonian (hypercubicTorus L d) (YangMills.noMatter _ D) (ClassHeat.laplace w) a β
          (QuantumDouble.hypercubicPlaquettes L d)) φ₀ ω₀ →
      IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index n))
        (gaugeHom (hypercubicTorus L d) (YangMills.quarkPair D x y))
        (ksHamiltonian (hypercubicTorus L d) (YangMills.quarkPair D x y) (ClassHeat.laplace w) a β
          (QuantumDouble.hypercubicPlaquettes L d)) φ ω →
        0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
        (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
          ∑ j, Real.exp (-(β₀ * ω j))

/-- **Deconfinement at high temperature for `ℤ_N`**, `N ≥ 2`, `d ≥ 2`, with the magnetic term. -/
theorem exists_magnetic_deconfinement_zmod (N : ℕ) [NeZero N] (hN : 2 ≤ N) {d : ℕ} (hd : 2 ≤ d) :
    HasMagneticDeconfinement (cyclicCharge N) (cyclicWeight N) d := fun _ hε ↦
  exists_magnetic_deconfinement_finite (isLaplaceWeight_cyclicWeight N)
    (cyclicCharge_mem_unitaryGroup N) (cyclicCharge_center N hN).1 hd hε

/-- **Deconfinement at high temperature for the quaternion group** `Q₈`, `d ≥ 2`, with the magnetic
term. -/
theorem exists_magnetic_deconfinement_quaternion {d : ℕ} (hd : 2 ≤ d) :
    HasMagneticDeconfinement quaternionRep (fullWeight (QuaternionGroup 2)) d := fun _ hε ↦
  exists_magnetic_deconfinement_finite (isLaplaceWeight_fullWeight _)
    quaternionRep_mem_unitaryGroup quaternionRep_center.1 hd hε

end GroupElement

end LGT

end
