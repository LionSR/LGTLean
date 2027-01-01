/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLimit
import LGTLean.Models.Orbifold.Symmetrization
import LGTLean.Realization.CompactLatticeL2

/-!
# The ground energy with the Gauss law

A gauge transformation `k` of a finite oriented graph acts on complex links by
`Y_e ↦ k(src e) Y_e k(dst e)ᴴ`, which on unitary links is `LGT.GroupElement.gaugeAct`. The Gauss law
restricts the energy forms to functions that are invariant under this action. The infimum of the
Rayleigh quotients does not change, neither for the orbifold form
(`LGT.Orbifold.gaugeGroundEnergy_eq`) nor for the Kogut–Susskind form
(`LGT.Orbifold.gaugeKogutSusskindEnergy_eq`): the average over the gauge group lowers the energy.
Hence the infinite-mass limit of the ground energy also holds with the Gauss law on both sides
(`LGT.Orbifold.tendsto_gaugeGroundEnergy_sub`).

The gauge group is `SU(N)` at every vertex, as for the temporal links of arXiv:2506.00755v4.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  {V : Type*} [Fintype V] (Γ : Lattice V L)

/-! ### Gauge transformations of complex links -/

/-- Multiplication of a matrix by special unitary matrices from both sides, `Z ↦ a Z bᴴ`. -/
def twoSided (a b : specialUnitaryGroup n ℂ) : Matrix n n ℂ ≃ₗᵢ[ℝ] Matrix n n ℂ where
  toFun Z := (a : Matrix n n ℂ) * Z * (b : Matrix n n ℂ)ᴴ
  invFun Z := (a : Matrix n n ℂ)ᴴ * Z * (b : Matrix n n ℂ)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  left_inv Z := by
    change (a : Matrix n n ℂ)ᴴ * ((a : Matrix n n ℂ) * Z * (b : Matrix n n ℂ)ᴴ) * b = Z
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (b : Matrix n n ℂ), unitary_left, Matrix.mul_one,
      ← Matrix.mul_assoc, unitary_left, Matrix.one_mul]
  right_inv Z := by
    change (a : Matrix n n ℂ) * ((a : Matrix n n ℂ)ᴴ * Z * (b : Matrix n n ℂ)) *
      (b : Matrix n n ℂ)ᴴ = Z
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (b : Matrix n n ℂ)ᴴ, unitary_right, Matrix.mul_one,
      ← Matrix.mul_assoc, unitary_right, Matrix.one_mul]
  norm_map' Z := by
    change ‖(a : Matrix n n ℂ) * Z * (b : Matrix n n ℂ)ᴴ‖ = ‖Z‖
    rw [norm_mul_unitary (by rw [conjTranspose_conjTranspose]; exact unitary_left b),
      norm_unitary_mul (unitary_left a)]

/-- Multiplication of every link by special unitary matrices from both sides. -/
def biAct (a b : L → specialUnitaryGroup n ℂ) : (L → Matrix n n ℂ) ≃ₗᵢ[ℝ] (L → Matrix n n ℂ) :=
  familyIsometry fun e ↦ twoSided (a e) (b e)

/-- **The gauge transformations of complex links**, `Y_e ↦ k(src e) Y_e k(dst e)ᴴ`. -/
def gaugeLinks :
    (V → specialUnitaryGroup n ℂ) →* ((L → Matrix n n ℂ) ≃ₗᵢ[ℝ] (L → Matrix n n ℂ)) where
  toFun k := familyIsometry fun e ↦ twoSided (k (Γ.src e)) (k (Γ.dst e))
  map_one' := by
    refine LinearIsometryEquiv.ext fun x ↦ funext fun e ↦ ?_
    change (1 : Matrix n n ℂ) * x e * (1 : Matrix n n ℂ)ᴴ = x e
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' k k' := by
    refine LinearIsometryEquiv.ext fun x ↦ funext fun e ↦ ?_
    change (k (Γ.src e) : Matrix n n ℂ) * (k' (Γ.src e) : Matrix n n ℂ) * x e *
        ((k (Γ.dst e) : Matrix n n ℂ) * (k' (Γ.dst e) : Matrix n n ℂ))ᴴ =
      (k (Γ.src e) : Matrix n n ℂ) * ((k' (Γ.src e) : Matrix n n ℂ) * x e *
        (k' (Γ.dst e) : Matrix n n ℂ)ᴴ) * (k (Γ.dst e) : Matrix n n ℂ)ᴴ
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem gaugeLinks_apply (k : V → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) (e : L) :
    gaugeLinks Γ k Y e =
      (k (Γ.src e) : Matrix n n ℂ) * Y e * (k (Γ.dst e) : Matrix n n ℂ)ᴴ := rfl

theorem gaugeLinks_eq_biAct (k : V → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    gaugeLinks Γ k Y = biAct (fun e ↦ k (Γ.src e)) (fun e ↦ k (Γ.dst e)) Y := rfl

/-- On special unitary links these are the gauge transformations of group elements. -/
theorem gaugeLinks_coeLinks (k : V → specialUnitaryGroup n ℂ)
    (u : L → specialUnitaryGroup n ℂ) :
    gaugeLinks Γ k (coeLinks u) = coeLinks (GroupElement.gaugeAct (Λ := Γ) k u) := rfl

theorem continuous_gaugeLinks :
    Continuous fun p : (V → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      gaugeLinks Γ p.1 p.2 := by
  have hstar : Continuous fun A : Matrix n n ℂ ↦ Aᴴ := (starL (n := n)).continuous
  exact continuous_pi fun e ↦ ((continuous_subtypeVal.comp
    ((continuous_apply (Γ.src e)).comp continuous_fst)).mul
      ((continuous_apply e).comp continuous_snd)).mul
    (hstar.comp (continuous_subtypeVal.comp ((continuous_apply (Γ.dst e)).comp continuous_fst)))

theorem sqF_gaugeLinks (k : V → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    sqF (gaugeLinks Γ k Y) = sqF Y :=
  Finset.sum_congr rfl fun e _ ↦ by
    change ‖twoSided (k (Γ.src e)) (k (Γ.dst e)) (Y e)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map]

theorem defect_mul_conjTranspose (b : specialUnitaryGroup n ℂ) (Z : Matrix n n ℂ) :
    defect (Z * (b : Matrix n n ℂ)ᴴ) = defect Z := by
  rw [defect, defect, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (b : Matrix n n ℂ), unitary_left, Matrix.one_mul]

/-- The mass potential is invariant under unitary matrices from both sides. -/
theorem massPotential_biAct (κ : ℝ) (a b : L → specialUnitaryGroup n ℂ)
    (Y : L → Matrix n n ℂ) : massPotential κ (biAct a b Y) = massPotential κ Y := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hd : ∀ a : specialUnitaryGroup n ℂ, (a : Matrix n n ℂ).det = 1 := fun a ↦
    (mem_specialUnitaryGroup_iff.1 a.property).2
  change linkPotential κ ((a e : Matrix n n ℂ) * Y e * (b e : Matrix n n ℂ)ᴴ) = _
  rw [Matrix.mul_assoc, linkPotential_unitary_mul (unitary_right _) (Or.inr (hd _)), linkPotential,
    linkPotential, defect_mul_conjTranspose, det_mul, det_conjTranspose, hd, star_one, mul_one]

/-- The mass potential is gauge invariant. -/
theorem massPotential_gaugeLinks (κ : ℝ) (k : V → specialUnitaryGroup n ℂ)
    (Y : L → Matrix n n ℂ) : massPotential κ (gaugeLinks Γ k Y) = massPotential κ Y :=
  massPotential_biAct κ _ _ Y

/-! ### Gradients -/

/-- The inequality of Cauchy and Schwarz for families of matrices. -/
theorem innF_sq_le (X Y : L → Matrix n n ℂ) : innF X Y ^ 2 ≤ sqF X * sqF Y := by
  have h1 : |innF X Y| ≤ ∑ l, ‖X l‖ * ‖Y l‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ abs_inn_le _ _)
  calc innF X Y ^ 2 = |innF X Y| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ l, ‖X l‖ * ‖Y l‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The derivative along the group sees only the gradient along the group. -/
theorem fderiv_orbit_sq_le [Nonempty n] (ψ : (L → Matrix n n ℂ) → ℝ) (Y T : L → Matrix n n ℂ)
    (hT : ∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0) :
    fderiv ℝ ψ Y (fun l ↦ T l * Y l) ^ 2 ≤ sqF T * sqF (groupGrad ψ Y) := by
  have h : fderiv ℝ ψ Y (fun l ↦ T l * Y l) = innF (groupGrad ψ Y) T := by
    rw [← innF_grad]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [groupGrad, ← inn_lie _ _ (hT l).1 (hT l).2, inn, inn, conjTranspose_mul,
      conjTranspose_conjTranspose, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  rw [h, mul_comm]
  exact innF_sq_le _ _

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {ψ : (L → Matrix n n ℂ) → ℝ}

/-- The gauge average `f = √(mean of ψ² over the gauge group)`, in a `C¹` approximation. -/
def gaugeAverage (η : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) : (L → Matrix n n ℂ) → ℝ :=
  symmetrize (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) η ψ

/-- The gradient of the gauge average is at most the average of the gradient. -/
theorem sqF_grad_gaugeAverage_le {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ) (Y : L → Matrix n n ℂ) :
    sqF (grad (gaugeAverage Γ ν η ψ) Y) ≤
      groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) (fun Y ↦ sqF (grad ψ Y)) Y := by
  set f := gaugeAverage Γ ν η ψ with hf
  have hx : fderiv ℝ f Y (grad f Y) = sqF (grad f Y) := by rw [← innF_grad, innF_self]
  rw [← hx]
  refine fderiv_symmetrize_le _ _ (continuous_gaugeLinks Γ) hη hψ Y (grad f Y)
    (continuous_sqF_grad hψ.contDiff) (fun _ ↦ sqF_nonneg _) (hx ▸ sqF_nonneg _) fun k ↦ ?_
  change _ ≤ fderiv ℝ f Y (grad f Y) * _
  rw [hx, ← innF_grad, ← sqF_gaugeLinks Γ k (grad f Y), mul_comm]
  exact innF_sq_le _ _

/-- The same for the gradient along the group: the electric energy density. -/
theorem sqF_groupGrad_gaugeAverage_le [Nonempty n] {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ)
    (Y : L → Matrix n n ℂ) :
    sqF (groupGrad (gaugeAverage Γ ν η ψ) Y) ≤
      groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) (fun Y ↦ sqF (groupGrad ψ Y)) Y := by
  set f := gaugeAverage Γ ν η ψ with hf
  set T := groupGrad f Y with hT
  have hx : fderiv ℝ f Y (fun l ↦ T l * Y l) = sqF T := by
    rw [← innF_grad, hT, innF_grad_groupGrad]
  rw [← hx]
  refine fderiv_symmetrize_le _ _ (continuous_gaugeLinks Γ) hη hψ Y (fun l ↦ T l * Y l)
    (continuous_sqF.comp (continuous_groupGrad hψ.contDiff)) (fun _ ↦ sqF_nonneg _)
    (hx ▸ sqF_nonneg _) fun k ↦ ?_
  change _ ≤ fderiv ℝ f Y (fun l ↦ T l * Y l) * _
  -- the direction `T` is conjugated at the source of the link
  let T' : L → Matrix n n ℂ := fun e ↦
    (k (Γ.src e) : Matrix n n ℂ) * T e * (k (Γ.src e) : Matrix n n ℂ)ᴴ
  have h1 : gaugeLinks Γ k (fun l ↦ T l * Y l) = fun l ↦ T' l * gaugeLinks Γ k Y l := by
    funext e
    simp only [gaugeLinks_apply, T']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k (Γ.src e) : Matrix n n ℂ)ᴴ, unitary_left, Matrix.one_mul]
  have h2 : ∀ e, (T' e)ᴴ = -T' e ∧ trace (T' e) = 0 := fun e ↦ by
    constructor
    · simp only [T']
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hT, groupGrad,
        conjTranspose_lieProj]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · simp only [T']
      rw [trace_mul_comm, ← Matrix.mul_assoc, unitary_left, Matrix.one_mul, hT, groupGrad,
        trace_lieProj]
  have h3 : sqF T' = sqF T := Finset.sum_congr rfl fun e _ ↦ by
    change ‖twoSided (k (Γ.src e)) (k (Γ.src e)) (T e)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map]
  rw [hx, h1, ← h3]
  exact fderiv_orbit_sq_le ψ _ T' h2

theorem gaugeAverage_gaugeLinks [ν.IsHaarMeasure] (η : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ)
    (k : V → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    gaugeAverage Γ ν η ψ (gaugeLinks Γ k Y) = gaugeAverage Γ ν η ψ Y :=
  symmetrize_apply _ _ η ψ k Y

/-- The pointwise inequality that both forms satisfy: an energy density `d` of the average is at
most the average of the energy density of `ψ`. -/
theorem density_gaugeAverage_le {W d d' : (L → Matrix n n ℂ) → ℝ} (hW : ∀ Y, 0 ≤ W Y)
    (hinv : ∀ (k : V → specialUnitaryGroup n ℂ) Y, W (gaugeLinks Γ k Y) = W Y)
    (hψ : IsTest ψ) (hd : Continuous d) {η : ℝ} (hη : 0 < η) (Y : L → Matrix n n ℂ)
    (h : d' Y ≤ groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) d Y) :
    1 / 2 * d' Y + W Y * gaugeAverage Γ ν η ψ Y ^ 2 ≤
      groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ)
        (fun Y ↦ 1 / 2 * d Y + W Y * ψ Y ^ 2) Y := by
  have hρ := continuous_gaugeLinks (n := n) Γ
  have hi1 := integrable_groupMean (Measure.pi fun _ : V ↦ ν) _ hρ hd Y
  have hi2 := integrable_groupMean (Measure.pi fun _ : V ↦ ν) _ hρ
    (g := fun Y ↦ ψ Y ^ 2) (hψ.contDiff.continuous.pow 2) Y
  have h3 := (symmetrize_sq_bounds (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) hη ψ Y).1
  have h4 : groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ)
      (fun Y ↦ 1 / 2 * d Y + W Y * ψ Y ^ 2) Y =
      1 / 2 * groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) d Y +
        W Y * groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) (fun Y ↦ ψ Y ^ 2) Y := by
    simp only [groupMean, hinv]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 (hW Y)
  rw [gaugeAverage]
  linarith

/-- A loss of norm that vanishes with `η` costs little energy. -/
theorem exists_small_loss {N I E e : ℝ} (hN : 0 < N) (hI : 0 ≤ I) (hE : 0 ≤ E) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ 0 < N - 2 * η * I ∧ (E + e / 2) * N ≤ (E + e) * (N - 2 * η * I) := by
  set q := N * (e / 2) / (E + e) with hq
  have hq0 : 0 < q := by positivity
  have h1 : 2 * (q / (2 * (I + 1))) * I ≤ q := by
    have : 2 * (q / (2 * (I + 1))) * I = q * (I / (I + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hq0.le ((div_le_one (by linarith)).2 (by linarith))
  have h3 : (E + e / 2) * N = (E + e) * (N - q) := by rw [hq]; field_simp; ring
  have h4 : 0 < N - q := by
    have h5 : 0 < (E + e) * (N - q) := by rw [← h3]; positivity
    exact (mul_pos_iff_of_pos_left (by linarith)).1 h5
  refine ⟨q / (2 * (I + 1)), by positivity, by linarith, ?_⟩
  rw [h3]
  gcongr

/-! ### The orbifold form -/

/-- **The infimum of the Rayleigh quotients of `-½ Δ + W` over gauge-invariant functions.** -/
def gaugeGroundEnergy (μ : Measure (L → Matrix n n ℂ)) (W : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  sInf {e | ∃ ψ, IsTest ψ ∧
    (∀ (k : V → specialUnitaryGroup n ℂ) Y, ψ (gaugeLinks Γ k Y) = ψ Y) ∧
    0 < normSqF μ ψ ∧ e = formOf μ W ψ / normSqF μ ψ}

variable {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 550000 in
-- The comparison integrates the ambient energy over all vertex gauge transformations.
theorem formOf_gaugeAverage_le {W : (L → Matrix n n ℂ) → ℝ} (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W)
    (hinv : ∀ (k : V → specialUnitaryGroup n ℂ) Y, W (gaugeLinks Γ k Y) = W Y)
    (hψ : IsTest ψ) {η : ℝ} (hη : 0 < η) :
    formOf μ W (gaugeAverage Γ ν η ψ) ≤ formOf μ W ψ := by
  have hρ := continuous_gaugeLinks (n := n) Γ
  have hr : IsTest (gaugeAverage Γ ν η ψ) := isTest_symmetrize _ _ hρ hη hψ
  have hform := integral_groupMean (Measure.pi fun _ : V ↦ ν) _ hρ (μ := μ)
    (g := fun Y ↦ 1 / 2 * sqF (grad ψ Y) + W Y * ψ Y ^ 2)
    ((continuous_const.mul (continuous_sqF_grad hψ.contDiff)).add
      (hWc.mul (hψ.contDiff.continuous.pow 2)))
    ((hasCompactSupport_sqF_grad hψ.hasCompactSupport).mul_left.add
      (hasCompactSupport_sq hψ.hasCompactSupport).mul_left)
  rw [formOf, formOf, ← hform.2]
  exact integral_mono (hr.integrable_form hWc) hform.1 fun Y ↦
    density_gaugeAverage_le Γ ν hW hinv hψ (continuous_sqF_grad hψ.contDiff) hη Y
      (d' := fun Y ↦ sqF (grad (gaugeAverage Γ ν η ψ) Y)) (sqF_grad_gaugeAverage_le Γ ν hη hψ Y)

include ν in
/-- **The Gauss law does not change the ground energy of the orbifold form.** -/
theorem gaugeGroundEnergy_eq [ν.IsHaarMeasure] {W : (L → Matrix n n ℂ) → ℝ}
    (hW : ∀ Y, 0 ≤ W Y) (hWc : Continuous W)
    (hinv : ∀ (k : V → specialUnitaryGroup n ℂ) Y, W (gaugeLinks Γ k Y) = W Y) :
    gaugeGroundEnergy Γ μ W = groundEnergy μ W := by
  have hne : ∃ ψ : (L → Matrix n n ℂ) → ℝ, IsTest ψ ∧ 0 < normSqF μ ψ :=
    (exists_groundEnergy_le (n := n) (L := L) (μ := μ) (κ := 0) le_rfl).1
  have hρ := continuous_gaugeLinks (n := n) Γ
  have hE0 : 0 ≤ groundEnergy μ W := groundEnergy_nonneg hW
  -- invariant functions with energy close to the minimum
  have key : ∀ e : ℝ, 0 < e → ∃ f : (L → Matrix n n ℂ) → ℝ, IsTest f ∧
      (∀ (k : V → specialUnitaryGroup n ℂ) Y, f (gaugeLinks Γ k Y) = f Y) ∧ 0 < normSqF μ f ∧
      formOf μ W f / normSqF μ f ≤ groundEnergy μ W + e := by
    intro e he
    obtain ⟨g, hg, hg0, hgE⟩ := exists_test_le hne W (half_pos he)
    obtain ⟨I, hI0, hI⟩ := exists_normSqF_symmetrize (Measure.pi fun _ : V ↦ ν) _ hρ (μ := μ) hg
    obtain ⟨η, hη, h1, h2⟩ := exists_small_loss hg0 hI0 hE0 he
    have h3 : normSqF μ g - 2 * η * I ≤ normSqF μ (gaugeAverage Γ ν η g) := hI η hη
    refine ⟨gaugeAverage Γ ν η g, isTest_symmetrize _ _ hρ hη hg,
      gaugeAverage_gaugeLinks Γ ν η g, h1.trans_le h3, ?_⟩
    rw [div_le_iff₀ (h1.trans_le h3)]
    exact (formOf_gaugeAverage_le Γ ν hW hWc hinv hg hη).trans
      (hgE.trans (h2.trans (by gcongr)))
  refine le_antisymm (le_of_forall_pos_le_add fun e he ↦ ?_) ?_
  · obtain ⟨f, hf, hfi, hf0, hfE⟩ := key e he
    refine le_trans (b := formOf μ W f / normSqF μ f) ?_ hfE
    refine csInf_le ⟨0, ?_⟩ ⟨f, hf, hfi, hf0, rfl⟩
    rintro e ⟨φ, -, -, hφ, rfl⟩
    exact div_nonneg (formOf_nonneg hW _) hφ.le
  · obtain ⟨f, hf, hfi, hf0, -⟩ := key 1 one_pos
    refine le_csInf ⟨_, f, hf, hfi, hf0, rfl⟩ ?_
    rintro e ⟨φ, hφ, -, hφ0, rfl⟩
    rw [le_div_iff₀ hφ0]
    exact groundEnergy_mul_le hW hφ

/-! ### The Kogut–Susskind form -/

/-- **The infimum of the Rayleigh quotients of the Kogut–Susskind form over functions that obey the
Gauss law.** -/
def gaugeKogutSusskindEnergy (S : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  sInf {e | ∃ φ, ContDiff ℝ 1 φ ∧
    (∀ (k : V → specialUnitaryGroup n ℂ) (u : L → specialUnitaryGroup n ℂ),
      φ (coeLinks (GroupElement.gaugeAct (Λ := Γ) k u)) = φ (coeLinks u)) ∧
    0 < ksNorm ν φ ∧ e = ksForm ν S φ / ksNorm ν φ}

theorem integrable_coeLinks {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g) :
    Integrable (fun u : L → specialUnitaryGroup n ℂ ↦ g (coeLinks u)) (Measure.pi fun _ ↦ ν) :=
  (hg.comp continuous_coeLinks).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The average over the gauge group has the same Haar integral. -/
theorem integral_groupMean_coeLinks [ν.IsHaarMeasure] {g : (L → Matrix n n ℂ) → ℝ}
    (hg : Continuous g) :
    Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
      groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) g (coeLinks u))
        (Measure.pi fun _ ↦ ν) ∧
    ∫ u : L → specialUnitaryGroup n ℂ,
      groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) g (coeLinks u)
        ∂(Measure.pi fun _ ↦ ν) =
      ∫ u : L → specialUnitaryGroup n ℂ, g (coeLinks u) ∂(Measure.pi fun _ ↦ ν) := by
  have hright : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace _
  have hq : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (V → specialUnitaryGroup n ℂ) ↦
      (p.2, coeLinks p.1) :=
    continuous_snd.prodMk (continuous_coeLinks.comp continuous_fst)
  have h0 : Continuous fun q : (V → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      g (gaugeLinks Γ q.1 q.2) := hg.comp (continuous_gaugeLinks Γ)
  have hc : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (V → specialUnitaryGroup n ℂ) ↦
      g (gaugeLinks Γ p.2 (coeLinks p.1)) :=
    Continuous.comp (g := fun q : (V → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      g (gaugeLinks Γ q.1 q.2)) (f := fun p : (L → specialUnitaryGroup n ℂ) ×
        (V → specialUnitaryGroup n ℂ) ↦ (p.2, coeLinks p.1)) h0 hq
  have hprod : Integrable
      (fun p : (L → specialUnitaryGroup n ℂ) × (V → specialUnitaryGroup n ℂ) ↦
        g (gaugeLinks Γ p.2 (coeLinks p.1)))
      ((Measure.pi fun _ : L ↦ ν).prod (Measure.pi fun _ : V ↦ ν)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hprod.integral_prod_left, ?_⟩
  simp only [groupMean]
  rw [integral_integral_swap hprod]
  have h : ∀ k : V → specialUnitaryGroup n ℂ,
      ∫ u : L → specialUnitaryGroup n ℂ, g (gaugeLinks Γ k (coeLinks u))
        ∂(Measure.pi fun _ ↦ ν) =
      ∫ u : L → specialUnitaryGroup n ℂ, g (coeLinks u) ∂(Measure.pi fun _ ↦ ν) := fun k ↦ by
    have hm := CompactGroup.measurePreserving_gaugeAct ν Γ k
    have h1 := integral_map (μ := Measure.pi fun _ : L ↦ ν) hm.measurable.aemeasurable
      (f := fun u ↦ g (coeLinks u)) (hg.comp continuous_coeLinks).aestronglyMeasurable
    rw [hm.map_eq] at h1
    exact h1.symm
  simp [h]

set_option maxHeartbeats 500000 in
-- The derivative under the group average also enters the kinetic energy.
theorem ksForm_gaugeAverage_le [Nonempty n] [ν.IsHaarMeasure] {S : (L → Matrix n n ℂ) → ℝ}
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (hinv : ∀ (k : V → specialUnitaryGroup n ℂ) Y, S (gaugeLinks Γ k Y) = S Y)
    (hψ : IsTest ψ) {η : ℝ} (hη : 0 < η) :
    ksForm ν S (gaugeAverage Γ ν η ψ) ≤ ksForm ν S ψ := by
  have hr : IsTest (gaugeAverage Γ ν η ψ) :=
    isTest_symmetrize _ _ (continuous_gaugeLinks Γ) hη hψ
  have hgc : ∀ {φ : (L → Matrix n n ℂ) → ℝ}, IsTest φ →
      Continuous fun Y ↦ 1 / 2 * sqF (groupGrad φ Y) + S Y * φ Y ^ 2 := fun hφ ↦
    (continuous_const.mul (continuous_sqF.comp (continuous_groupGrad hφ.contDiff))).add
      (hSc.mul (hφ.contDiff.continuous.pow 2))
  have hform := integral_groupMean_coeLinks Γ ν (hgc hψ)
  rw [ksForm, ksForm, ← hform.2]
  exact integral_mono (integrable_coeLinks ν (hgc hr)) hform.1 fun u ↦
    density_gaugeAverage_le Γ ν hS hinv hψ
      (continuous_sqF.comp (continuous_groupGrad hψ.contDiff)) hη (coeLinks u)
      (d' := fun Y ↦ sqF (groupGrad (gaugeAverage Γ ν η ψ) Y))
      (sqF_groupGrad_gaugeAverage_le Γ ν hη hψ _)

theorem exists_ksNorm_gaugeAverage [ν.IsHaarMeasure] (hψ : IsTest ψ) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ η : ℝ, 0 < η →
      ksNorm ν ψ - 2 * η * I ≤ ksNorm ν (gaugeAverage Γ ν η ψ) := by
  have hρ := continuous_gaugeLinks (n := n) Γ
  have hsq := integral_groupMean_coeLinks Γ ν (g := fun Y ↦ ψ Y ^ 2)
    (hψ.contDiff.continuous.pow 2)
  have hi := integrable_coeLinks ν
    (contDiff_groupMean_sq (Measure.pi fun _ : V ↦ ν) _ hρ hψ.contDiff).continuous.sqrt
  refine ⟨∫ u : L → specialUnitaryGroup n ℂ, √(groupMean (Measure.pi fun _ : V ↦ ν)
    (gaugeLinks Γ) (fun Y ↦ ψ Y ^ 2) (coeLinks u)) ∂(Measure.pi fun _ ↦ ν),
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _, fun η hη ↦ ?_⟩
  rw [ksNorm, ksNorm, ← hsq.2]
  refine le_trans (le_of_eq ?_) (integral_mono (hsq.1.sub (hi.const_mul (2 * η)))
    (integrable_coeLinks ν ((isTest_symmetrize _ _ hρ hη hψ).contDiff.continuous.pow 2))
    fun u ↦ (symmetrize_sq_bounds (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) hη ψ (coeLinks u)).2)
  rw [← integral_const_mul]
  exact (integral_sub hsq.1 (hi.const_mul (2 * η))).symm

/-- A trial function may be cut off away from the group. -/
theorem exists_isTest_eq (S : (L → Matrix n n ℂ) → ℝ) {φ : (L → Matrix n n ℂ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∃ ψ, IsTest ψ ∧ ksNorm ν ψ = ksNorm ν φ ∧ ksForm ν S ψ = ksForm ν S φ := by
  obtain ⟨R, hR⟩ :=
    (isCompact_range (continuous_coeLinks (n := n) (L := L))).isBounded.exists_norm_le
  have hR0 : 0 < |R| + 1 := by positivity
  let b := bump (0 : L → Matrix n n ℂ) hR0
  have hb : ∀ u : L → specialUnitaryGroup n ℂ,
      (fun Y ↦ φ Y * b Y) =ᶠ[𝓝 (coeLinks u)] φ := fun u ↦ by
    have h1 : coeLinks u ∈ Metric.ball (0 : L → Matrix n n ℂ) (|R| + 1) := by
      rw [mem_ball_zero_iff]
      have := hR _ (mem_range_self u)
      linarith [le_abs_self R]
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with Y hY
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hY), mul_one]
  refine ⟨fun Y ↦ φ Y * b Y, (isTest_bump 0 hR0).mul_left hφ, ?_, ?_⟩
  · refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [(hb u).self_of_nhds]
  · refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have h : groupGrad (fun Y ↦ φ Y * b Y) (coeLinks u) = groupGrad φ (coeLinks u) := by
      funext l
      rw [groupGrad, groupGrad, grad, grad, (hb u).fderiv_eq]
    simp only [(hb u).self_of_nhds, h]

/-- **The Gauss law does not change the ground energy of the Kogut–Susskind form.** -/
theorem gaugeKogutSusskindEnergy_eq [Nonempty n] [ν.IsHaarMeasure]
    {S : (L → Matrix n n ℂ) → ℝ} (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (hinv : ∀ (k : V → specialUnitaryGroup n ℂ) Y, S (gaugeLinks Γ k Y) = S Y) :
    gaugeKogutSusskindEnergy Γ ν S = kogutSusskindEnergy ν S := by
  have hE0 : 0 ≤ kogutSusskindEnergy ν S := kogutSusskindEnergy_nonneg ν hS
  have key : ∀ e : ℝ, 0 < e → ∃ f : (L → Matrix n n ℂ) → ℝ, ContDiff ℝ 1 f ∧
      (∀ (k : V → specialUnitaryGroup n ℂ) (u : L → specialUnitaryGroup n ℂ),
        f (coeLinks (GroupElement.gaugeAct (Λ := Γ) k u)) = f (coeLinks u)) ∧ 0 < ksNorm ν f ∧
      ksForm ν S f / ksNorm ν f ≤ kogutSusskindEnergy ν S + e := by
    intro e he
    obtain ⟨φ, hφ, hφ0, hφE⟩ := exists_ksForm_le ν S (half_pos he)
    obtain ⟨g, hg, hgN, hgF⟩ := exists_isTest_eq ν S hφ
    rw [← hgN] at hφ0 hφE
    rw [← hgF] at hφE
    obtain ⟨I, hI0, hI⟩ := exists_ksNorm_gaugeAverage Γ ν hg
    obtain ⟨η, hη, h1, h2⟩ := exists_small_loss hφ0 hI0 hE0 he
    have h3 := hI η hη
    refine ⟨gaugeAverage Γ ν η g,
      (isTest_symmetrize _ _ (continuous_gaugeLinks Γ) hη hg).contDiff,
      fun k u ↦ gaugeAverage_gaugeLinks Γ ν η g k (coeLinks u), h1.trans_le h3, ?_⟩
    rw [div_le_iff₀ (h1.trans_le h3)]
    exact (ksForm_gaugeAverage_le Γ ν hS hSc hinv hg hη).trans
      (hφE.trans (h2.trans (by gcongr)))
  refine le_antisymm (le_of_forall_pos_le_add fun e he ↦ ?_) ?_
  · obtain ⟨f, hf, hfi, hf0, hfE⟩ := key e he
    refine le_trans (b := ksForm ν S f / ksNorm ν f) ?_ hfE
    refine csInf_le ⟨0, ?_⟩ ⟨f, hf, hfi, hf0, rfl⟩
    rintro e ⟨φ, -, -, hφ, rfl⟩
    exact div_nonneg (ksForm_nonneg ν hS _) hφ.le
  · obtain ⟨f, hf, hfi, hf0, -⟩ := key 1 one_pos
    refine le_csInf ⟨_, f, hf, hfi, hf0, rfl⟩ ?_
    rintro e ⟨φ, hφ, -, hφ0, rfl⟩
    rw [le_div_iff₀ hφ0]
    exact kogutSusskindEnergy_mul_le ν hS hφ

/-! ### The limit -/

/-- **The infinite-mass limit of the ground energy with the Gauss law.** For a finite oriented graph
and a gauge-invariant continuous potential `S ≥ 0`, the ground energy of the orbifold form on
gauge-invariant functions minus that of the scalars converges to the ground energy of the
Kogut–Susskind form on gauge-invariant functions. -/
theorem tendsto_gaugeGroundEnergy_sub [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    {S : (L → Matrix n n ℂ) → ℝ} (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (hinv : ∀ (k : V → specialUnitaryGroup n ℂ) Y, S (gaugeLinks Γ k Y) = S Y) :
    Tendsto (fun t : ℝ ↦ gaugeGroundEnergy Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) -
      gaugeGroundEnergy Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y)) atTop
        (𝓝 (gaugeKogutSusskindEnergy Γ ν S)) := by
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have h1 : ∀ t : ℝ, gaugeGroundEnergy Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y) =
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) := fun t ↦
    gaugeGroundEnergy_eq Γ ν (fun Y ↦ mul_nonneg (sq_nonneg t) (hV0 Y))
      (continuous_const.mul hVc) fun k Y ↦ by rw [massPotential_gaugeLinks]
  have h2 : ∀ t : ℝ, gaugeGroundEnergy Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) =
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) := fun t ↦
    gaugeGroundEnergy_eq Γ ν (fun Y ↦ add_nonneg (mul_nonneg (sq_nonneg t) (hV0 Y)) (hS Y))
      ((continuous_const.mul hVc).add hSc) fun k Y ↦ by rw [massPotential_gaugeLinks, hinv]
  simp only [h1, h2]
  rw [gaugeKogutSusskindEnergy_eq Γ ν hS hSc hinv]
  exact tendsto_groundEnergy_sub ν hκ hS hSc

end LGT.Orbifold
