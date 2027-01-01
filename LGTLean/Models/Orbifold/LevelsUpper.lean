/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianLimit
import LGTLean.Models.Orbifold.MinMax

/-!
# The upper bound of the levels of the orbifold Hamiltonian

From a trial space of the Kogut–Susskind form one gets a trial space of the orbifold form: the
functions on the group are extended to the complex links and multiplied by one nearly optimal
invariant function of the scalars. At large mass the energy above the ground energy of the scalars
is almost the Kogut–Susskind energy, uniformly on the unit sphere of the trial space
(`LGT.Orbifold.eventually_exists_isTrial`).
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
  {ι : Type*} [Fintype ι]

/-! ### Linear combinations -/

theorem combo_mul_combo {X : Type*} (c : ι → ℝ) (f g : ι → X → ℝ) (x : X) :
    combo c f x * combo c g x = ∑ i, ∑ j, c i * c j * (f i x * g j x) := by
  rw [combo, combo, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem combo_sq {X : Type*} (c : ι → ℝ) (f : ι → X → ℝ) (x : X) :
    combo c f x ^ 2 = ∑ i, ∑ j, c i * c j * (f i x * f j x) := by
  rw [pow_two, combo_mul_combo]

theorem combo_smul {X : Type*} (r : ℝ) (c : ι → ℝ) (f : ι → X → ℝ) :
    combo (r • c) f = fun x ↦ r * combo c f x := by
  funext x
  rw [combo, combo, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem grad_combo (c : ι → ℝ) {ψ : ι → (L → Matrix n n ℂ) → ℝ} (hψ : ∀ i, ContDiff ℝ 1 (ψ i))
    (Y : L → Matrix n n ℂ) : grad (combo c ψ) Y = ∑ i, c i • grad (ψ i) Y := by
  have h : fderiv ℝ (combo c ψ) Y = ∑ i, c i • fderiv ℝ (ψ i) Y :=
    (HasFDerivAt.fun_sum fun i _ ↦
      ((hψ i).differentiable one_ne_zero Y).hasFDerivAt.const_mul (c i)).fderiv
  funext l
  simp only [grad, h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]

theorem sqF_sum (c : ι → ℝ) (X : ι → L → Matrix n n ℂ) :
    sqF (∑ i, c i • X i) = ∑ i, ∑ j, c i * c j * innF (X i) (X j) := by
  have hr : ∀ (A : L → Matrix n n ℂ) (s : Finset ι) (F : ι → L → Matrix n n ℂ),
      innF A (∑ i ∈ s, F i) = ∑ i ∈ s, innF A (F i) := by
    classical
    intro A s F
    induction s using Finset.induction_on with
    | empty => simp [innF, inn]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innF_add_right, ih]
  rw [← innF_self, hr]
  simp only [innF_smul_right]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [innF_comm, hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [innF_smul_right, innF_comm (X j) (X i)]; ring

/-- The unit sphere of coefficients. -/
def unitCoeff (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {c | ∑ i, c i ^ 2 = 1}

theorem abs_coeff_le {c : ι → ℝ} (hc : c ∈ unitCoeff ι) (i : ι) : |c i| ≤ 1 := by
  have h : c i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i ↦ c i ^ 2) (fun i _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans_eq hc
  exact (sq_le_one_iff_abs_le_one _).1 h

theorem isCompact_unitCoeff : IsCompact (unitCoeff ι) := by
  refine (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun c hc ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i ↦ abs_coeff_le hc i

/-- Every nonzero coefficient vector is a multiple of a unit vector. -/
theorem exists_unitCoeff {c : ι → ℝ} (hc : c ≠ 0) :
    ∃ (r : ℝ) (c' : ι → ℝ), r ≠ 0 ∧ c' ∈ unitCoeff ι ∧ c = r • c' := by
  have h0 : 0 < ∑ i, c i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, by
      have : c i ≠ 0 := hi
      positivity⟩
  set r := √(∑ i, c i ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h0
  have hr2 : r ^ 2 = ∑ i, c i ^ 2 := Real.sq_sqrt h0.le
  refine ⟨r, r⁻¹ • c, hr0.ne', ?_, by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]⟩
  change ∑ i, (r⁻¹ • c) i ^ 2 = 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, ← hr2, ← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]

/-- A trial space may be tested on unit vectors. -/
theorem isTrial_of_unitCoeff {X : Type*} {𝒜 : Set (X → ℝ)} {q N : (X → ℝ) → ℝ} {k : ℕ} {e : ℝ}
    {ψ : Fin (k + 1) → X → ℝ} (hN : ∀ (c : ℝ) ψ, N (fun x ↦ c * ψ x) = c ^ 2 * N ψ)
    (hq : ∀ (c : ℝ) ψ, q (fun x ↦ c * ψ x) = c ^ 2 * q ψ) (h1 : ∀ i, ψ i ∈ 𝒜)
    (h2 : ∀ c ∈ unitCoeff (Fin (k + 1)), 0 < N (combo c ψ) ∧ q (combo c ψ) ≤ e * N (combo c ψ)) :
    IsTrial 𝒜 q N k e ψ := by
  refine ⟨h1, fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨r, c', hr, hc', rfl⟩ := exists_unitCoeff hc
    rw [combo_smul, hN]
    have := (h2 c' hc').1
    positivity
  · rcases eq_or_ne c 0 with rfl | hc
    · have h3 : combo (0 : Fin (k + 1) → ℝ) ψ = fun x ↦ (0 : ℝ) * ψ 0 x := by
        funext x; simp [combo]
      rw [h3, hN, hq]; simp
    · obtain ⟨r, c', hr, hc', rfl⟩ := exists_unitCoeff hc
      rw [combo_smul, hN, hq]
      have := mul_le_mul_of_nonneg_left (h2 c' hc').2 (sq_nonneg r)
      linarith

/-! ### Homogeneity of the forms -/

theorem normSqF_const_mul (μ : Measure (L → Matrix n n ℂ)) (c : ℝ)
    (ψ : (L → Matrix n n ℂ) → ℝ) : normSqF μ (fun Y ↦ c * ψ Y) = c ^ 2 * normSqF μ ψ := by
  rw [normSqF, normSqF, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)

theorem formOf_const_mul (μ : Measure (L → Matrix n n ℂ)) (W : (L → Matrix n n ℂ) → ℝ) (c : ℝ)
    (ψ : (L → Matrix n n ℂ) → ℝ) : formOf μ W (fun Y ↦ c * ψ Y) = c ^ 2 * formOf μ W ψ := by
  rw [formOf, formOf, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun Y ↦ by
    simp only [grad_const_mul, sqF_smul]; ring)

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

theorem ksNorm_const_mul (c : ℝ) (φ : (L → Matrix n n ℂ) → ℝ) :
    ksNorm ν (fun Y ↦ c * φ Y) = c ^ 2 * ksNorm ν φ := by
  rw [ksNorm, ksNorm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)

theorem ksForm_const_mul (S : (L → Matrix n n ℂ) → ℝ) (c : ℝ) (φ : (L → Matrix n n ℂ) → ℝ) :
    ksForm ν S (fun Y ↦ c * φ Y) = c ^ 2 * ksForm ν S φ := by
  rw [ksForm, ksForm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun Y ↦ by
    simp only [groupGrad_const_mul, sqF_smul]; ring)

variable
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure] {κ : ℝ}
  {S : (L → Matrix n n ℂ) → ℝ}

/-- The norm on the group is continuous in the coefficients. -/
theorem continuous_ksNorm_combo {φ : ι → (L → Matrix n n ℂ) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) :
    Continuous fun c : ι → ℝ ↦ ksNorm ν (combo c φ) := by
  have h : ∀ c : ι → ℝ, ksNorm ν (combo c φ) = ∑ i, ∑ j, c i * c j *
      ∫ u : L → specialUnitaryGroup n ℂ, φ i (coeLinks u) * φ j (coeLinks u)
        ∂(Measure.pi fun _ ↦ ν) := by
    intro c
    have hi : ∀ i j, Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
        c i * c j * (φ i (coeLinks u) * φ j (coeLinks u))) (Measure.pi fun _ ↦ ν) := fun i j ↦
      (integrable_coeLinks ν (g := fun Y ↦ φ i Y * φ j Y)
        ((hφ i).continuous.mul (hφ j).continuous)).const_mul _
    rw [ksNorm]
    simp only [combo_sq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  simp only [h]
  fun_prop

/-- Concentration, uniformly for the quadratic expressions in unit coefficients. -/
theorem exists_concentration_combo [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    {G : ι → ι → (L → Matrix n n ℂ) → ℝ} (hG : ∀ i j, Continuous (G i j))
    (hGs : ∀ i j, HasCompactSupport (G i j)) {ω : ℝ} (hω : 0 < ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (L → Matrix n n ℂ) → ℝ, IsTest f →
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, f (act u Y) = f Y) → ∀ c ∈ unitCoeff ι,
        |(∫ Y, (∑ i, ∑ j, c i * c j * G i j Y) * f Y ^ 2 ∂μ) -
          (∫ u : L → specialUnitaryGroup n ℂ, ∑ i, ∑ j, c i * c j * G i j (coeLinks u)
            ∂(Measure.pi fun _ ↦ ν)) * normSqF μ f| ≤
              ω * normSqF μ f + C * ∫ Y, massPotential κ Y * f Y ^ 2 ∂μ := by
  classical
  set M : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  have hex := fun i j ↦ exists_concentration ν (μ := μ) hκ (hG i j) (hGs i j)
    (show 0 < ω / M by positivity)
  choose C hC0 hC using hex
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC0 i j,
    fun f hf hinv c hc ↦ ?_⟩
  set N := normSqF μ f with hN
  have hN0 : 0 ≤ N := normSqF_nonneg f
  set X := ∫ Y, massPotential κ Y * f Y ^ 2 ∂μ with hX
  have hX0 : 0 ≤ X := integral_nonneg fun Y ↦
    mul_nonneg (massPotential_nonneg hκ.le Y) (sq_nonneg _)
  have hi1 : ∀ i j, Integrable (fun Y ↦ c i * c j * (G i j Y * f Y ^ 2)) μ := fun i j ↦
    (hf.integrable_mul_sq (hG i j)).const_mul _
  have hi2 : ∀ i j, Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
      c i * c j * G i j (coeLinks u)) (Measure.pi fun _ ↦ ν) := fun i j ↦
    (integrable_coeLinks ν (hG i j)).const_mul _
  have e1 : ∫ Y, (∑ i, ∑ j, c i * c j * G i j Y) * f Y ^ 2 ∂μ =
      ∑ i, ∑ j, c i * c j * ∫ Y, G i j Y * f Y ^ 2 ∂μ := by
    have h : ∀ Y, (∑ i, ∑ j, c i * c j * G i j Y) * f Y ^ 2 =
        ∑ i, ∑ j, c i * c j * (G i j Y * f Y ^ 2) := fun Y ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi1 i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi1 i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have e2 : ∫ u : L → specialUnitaryGroup n ℂ, ∑ i, ∑ j, c i * c j * G i j (coeLinks u)
      ∂(Measure.pi fun _ ↦ ν) = ∑ i, ∑ j, c i * c j *
        ∫ u : L → specialUnitaryGroup n ℂ, G i j (coeLinks u) ∂(Measure.pi fun _ ↦ ν) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi2 i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi2 i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have e3 : (∑ i, ∑ j, c i * c j * ∫ Y, G i j Y * f Y ^ 2 ∂μ) - (∑ i, ∑ j, c i * c j *
      ∫ u : L → specialUnitaryGroup n ℂ, G i j (coeLinks u) ∂(Measure.pi fun _ ↦ ν)) * N =
      ∑ i, ∑ j, c i * c j * ((∫ Y, G i j Y * f Y ^ 2 ∂μ) -
        (∫ u : L → specialUnitaryGroup n ℂ, G i j (coeLinks u) ∂(Measure.pi fun _ ↦ ν)) * N) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, e2, e3]
  have hterm : ∀ i j, |c i * c j * ((∫ Y, G i j Y * f Y ^ 2 ∂μ) -
      (∫ u : L → specialUnitaryGroup n ℂ, G i j (coeLinks u) ∂(Measure.pi fun _ ↦ ν)) * N)| ≤
        ω / M * N + C i j * X := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have h1 : |c i| * |c j| ≤ 1 :=
      (mul_le_mul (abs_coeff_le hc i) (abs_coeff_le hc j) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hC i j f hf hinv)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j)).trans ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card ι : ℝ) * (Fintype.card ι * (ω / M * N)) ≤ ω * N := by
    have h2 : (Fintype.card ι : ℝ) ^ 2 / M ≤ 1 := (div_le_one hM0).2 (by linarith)
    calc _ = (Fintype.card ι : ℝ) ^ 2 / M * (ω * N) := by ring
      _ ≤ 1 * (ω * N) := by gcongr
      _ = _ := one_mul _
  have h2 : ∑ i, ∑ j, C i j * X = (∑ i, ∑ j, C i j) * X := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
  rw [h2]
  linarith

/-! ### Extensions of the trial functions -/

theorem towards_twoSided (a b : specialUnitaryGroup n ℂ) (Z : Matrix n n ℂ) :
    towards ((a : Matrix n n ℂ) * Z * (b : Matrix n n ℂ)ᴴ) =
      (a : Matrix n n ℂ) * towards Z * (b : Matrix n n ℂ)ᴴ := by
  have hd : ∀ a : specialUnitaryGroup n ℂ, (a : Matrix n n ℂ).det = 1 := fun a ↦
    (mem_specialUnitaryGroup_iff.1 a.property).2
  have h1 : towards (Z * (b : Matrix n n ℂ)ᴴ) = towards Z * (b : Matrix n n ℂ)ᴴ := by
    rw [towards, towards, displacement, displacement, defect_mul_conjTranspose, det_mul,
      det_conjTranspose, hd, star_one, mul_one, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : ∀ Z : Matrix n n ℂ, towards ((a : Matrix n n ℂ) * Z) = (a : Matrix n n ℂ) * towards Z :=
    fun Z ↦ by
      rw [towards, towards, displacement_unitary_mul (unitary_right a) (hd a), Matrix.mul_sub]
  rw [Matrix.mul_assoc, h2, h1, Matrix.mul_assoc]

/-- Compactly supported extensions of finitely many functions on the group, with normal derivative
zero on the group. They inherit invariance under matrices from both sides. -/
theorem exists_extension [Nonempty n] {φ : ι → (L → Matrix n n ℂ) → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) : ∃ χ : ι → (L → Matrix n n ℂ) → ℝ, (∀ i, IsTest (χ i)) ∧
      (∀ (c : ι → ℝ) (u : L → specialUnitaryGroup n ℂ),
        combo c χ (coeLinks u) = combo c φ (coeLinks u) ∧
        sqF (grad (combo c χ) (coeLinks u)) = sqF (groupGrad (combo c φ) (coeLinks u))) ∧
      ∀ (i : ι) (a b : L → specialUnitaryGroup n ℂ), (∀ Y, φ i (biAct a b Y) = φ i Y) →
        ∀ Y, χ i (biAct a b Y) = χ i Y := by
  have hVs : ContDiff ℝ 1 (massPotential (n := n) (L := L) 0) :=
    Laplace.contDiff_sumPotential (contDiff_linkPotential 0)
  let b : (L → Matrix n n ℂ) → ℝ := Laplace.cutoff (massPotential 0) 1 2
  have hb1 : ∀ u : L → specialUnitaryGroup n ℂ, ∀ᶠ Y in 𝓝 (coeLinks u), b Y = 1 := fun u ↦ by
    have h1 : massPotential 0 (coeLinks u) < 1 := by
      have : massPotential 0 (coeLinks u) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ linkPotential_eq_zero (u l).property
      rw [this]; exact one_pos
    filter_upwards [(isOpen_lt hVs.continuous continuous_const).mem_nhds h1] with Y hY
    exact Laplace.cutoff_eq_one one_lt_two (le_of_lt hY)
  have hbT : IsTest fun Y ↦ b Y := by
    refine ⟨Laplace.contDiff_cutoff (n := 1) hVs 1 2, ?_⟩
    refine HasCompactSupport.intro (Laplace.isCompact_sumPotential_le (δ := 2)
      (contDiff_linkPotential (m := 0) 0).continuous (linkPotential_nonneg le_rfl)
        (isCompact_linkPotential_le le_rfl 2)) fun Y hY ↦ ?_
    exact Laplace.cutoff_eq_zero one_lt_two (not_le.1 hY).le
  refine ⟨fun i ↦ extension (fun Y ↦ b Y) (φ i), fun i ↦ isTest_extension hbT (hφ i),
    fun c u ↦ ?_, fun i a a' h Y ↦ ?_⟩
  swap
  · have h1 : (fun l ↦ towards (biAct a a' Y l)) = biAct a a' fun l ↦ towards (Y l) :=
      funext fun l ↦ towards_twoSided (a l) (a' l) (Y l)
    simp only [extension, b, Laplace.cutoff, massPotential_biAct]
    rw [h1, h]
  have h1 : combo c (fun i ↦ extension (fun Y ↦ b Y) (φ i)) =
      extension (fun Y ↦ b Y) (combo c φ) := by
    funext Y
    rw [extension, combo, combo, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [extension]; ring
  have hcφ : ContDiff ℝ 1 (combo c φ) := ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ i)
  rw [h1]
  exact ⟨extension_coeLinks (hb1 u).self_of_nhds, sqF_grad_extension hcφ (hb1 u)⟩

/-- Uniform bounds of the combinations with unit coefficients. -/
theorem exists_combo_bounds {χ : ι → (L → Matrix n n ℂ) → ℝ} (hχ : ∀ i, IsTest (χ i)) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ c ∈ unitCoeff ι, ∀ Y, ‖combo c χ Y‖ ≤ A ∧
      ‖sqF (grad (combo c χ) Y)‖ ≤ D := by
  have hA := fun i ↦ (hχ i).hasCompactSupport.exists_bound_of_continuous
    (hχ i).contDiff.continuous
  choose A hA using hA
  have hG : ∀ i j, ∃ D, ∀ Y, ‖innF (grad (χ i) Y) (grad (χ j) Y)‖ ≤ D := fun i j ↦ by
    have hc : Continuous fun Y ↦ innF (grad (χ i) Y) (grad (χ j) Y) := by
      simp only [innF_grad]
      exact ((hχ i).contDiff.continuous_fderiv one_ne_zero).clm_apply
        (continuous_grad (hχ j).contDiff)
    refine HasCompactSupport.exists_bound_of_continuous (HasCompactSupport.intro
      (K := tsupport (χ i)) (hχ i).hasCompactSupport fun Y hY ↦ ?_) hc
    have h2 : fderiv ℝ (χ i) Y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hY (tsupport_fderiv_subset ℝ h)
    rw [innF_grad, h2]; rfl
  choose D hD using hG
  have hA0 : ∀ i, 0 ≤ A i := fun i ↦ (norm_nonneg _).trans (hA i 0)
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j ↦ (norm_nonneg _).trans (hD i j 0)
  refine ⟨∑ i, A i, ∑ i, ∑ j, D i j, Finset.sum_nonneg fun i _ ↦ hA0 i,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hD0 i j, fun c hc Y ↦ ⟨?_, ?_⟩⟩
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_coeff_le hc i)).trans (hA i Y)
  · rw [grad_combo c (fun i ↦ (hχ i).contDiff), sqF_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |c i| * |c j| ≤ 1 :=
      (mul_le_mul (abs_coeff_le hc i) (abs_coeff_le hc j) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hD i j Y)

/-- The energy of the product of `χ` with a nearly optimal function of the scalars. -/
theorem formOf_product_le {W χ f : (L → Matrix n n ℂ) → ℝ} (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) (hSc : Continuous S) (hf : IsTest f) (hχ : IsTest χ) {A D : ℝ}
    (hA : ∀ Y, ‖χ Y‖ ≤ A) (hD : ∀ Y, ‖sqF (grad χ Y)‖ ≤ D) {s e ω : ℝ} (hs : 0 < s)
    (he1 : e ≤ 1) (hes : e ≤ s * ω)
    (hsM : s * ((2 * (A ^ 2) ^ 2 + 4 * A ^ 2 * D) * (groundEnergy μ W + 2)) ≤ ω)
    (hfE : formOf μ W f ≤ (groundEnergy μ W + e) * normSqF μ f) :
    formOf μ (fun Y ↦ W Y + S Y) (fun Y ↦ χ Y * f Y) -
        groundEnergy μ W * normSqF μ (fun Y ↦ χ Y * f Y) ≤
      (∫ Y, (1 / 2 * sqF (grad χ Y) + S Y * χ Y ^ 2) * f Y ^ 2 ∂μ) + ω * normSqF μ f := by
  set E := groundEnergy μ W with hE
  set N := normSqF μ f with hN
  have hN0 : 0 ≤ N := normSqF_nonneg f
  set M := 2 * (A ^ 2) ^ 2 + 4 * A ^ 2 * D with hM
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hM0 : 0 ≤ M := by positivity
  have hχf : IsTest fun Y ↦ χ Y * f Y := hf.mul_left hχ.contDiff
  have hprod := formOf_mul_le (μ := μ) hW hWc hf hχ hs
  have hrest : (formOf μ W f - E * N + s ^ 2 * formOf μ W (fun Y ↦ χ Y ^ 2 * f Y)) / (2 * s) ≤
      ω * N := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤ M * (E + 2) * N := by
      have h0 : formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤ M * (formOf μ W f + N) :=
        formOf_sq_mul_le (μ := μ) hχ hA hD hW hWc hf
      have h1 : formOf μ W f + N ≤ (E + 2) * N := by
        have : (E + e) * N ≤ (E + 1) * N := by gcongr
        linarith
      calc _ ≤ M * ((E + 2) * N) := h0.trans (mul_le_mul_of_nonneg_left h1 hM0)
        _ = _ := by ring
    have h2 : s ^ 2 * formOf μ W (fun Y ↦ χ Y ^ 2 * f Y) ≤ s * ω * N := by
      calc _ ≤ s ^ 2 * (M * (E + 2) * N) := by gcongr
        _ = s * (s * (M * (E + 2))) * N := by ring
        _ ≤ _ := by gcongr
    have h3 : formOf μ W f - E * N ≤ s * ω * N := by
      have : e * N ≤ s * ω * N := by gcongr
      linarith
    linarith
  rw [formOf_add hWc hSc hχf]
  have h1 : ∫ Y, (1 / 2 * sqF (grad χ Y) + S Y * χ Y ^ 2) * f Y ^ 2 ∂μ =
      1 / 2 * (∫ Y, sqF (grad χ Y) * f Y ^ 2 ∂μ) + ∫ Y, S Y * (χ Y * f Y) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_add ((hf.integrable_mul_sq
      (continuous_sqF_grad hχ.contDiff)).const_mul _) (hχf.integrable_mul_sq hSc)]
    exact integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)
  linarith

theorem nonempty_unitCoeff (k : ℕ) : (unitCoeff (Fin (k + 1))).Nonempty :=
  ⟨Pi.single 0 1, by
    change ∑ i, (Pi.single 0 1 : Fin (k + 1) → ℝ) i ^ 2 = 1
    rw [Finset.sum_eq_single 0] <;> simp +contextual⟩

theorem ne_zero_of_mem_unitCoeff {c : ι → ℝ} (hc : c ∈ unitCoeff ι) : c ≠ 0 := fun h ↦ by
  have : ∑ i, c i ^ 2 = 1 := hc
  rw [h] at this
  simp at this

/-- Functions on the group whose combinations have positive norm span a trial space of the
Kogut–Susskind form for some bound. -/
theorem exists_isTrial_of_pos [Nonempty n] (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {k : ℕ}
    {φ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ} (hφc : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ0 : ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < ksNorm ν (combo c φ)) :
    ∃ e, IsTrial {φ | ContDiff ℝ 1 φ} (ksForm ν S) (ksNorm ν) k e φ := by
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_unitCoeff.exists_isMinOn (nonempty_unitCoeff k)
    (continuous_ksNorm_combo ν hφc).continuousOn
  set a := ksNorm ν (combo c₀ φ) with ha
  have ha0 : 0 < a := hφ0 c₀ (ne_zero_of_mem_unitCoeff hc₀)
  obtain ⟨χ, hχ, hχφ, -⟩ := exists_extension (n := n) hφc
  obtain ⟨A, D, hA0, hD0, hAD⟩ := exists_combo_bounds hχ
  obtain ⟨T, hT⟩ := (HasCompactSupport.of_compactSpace
    fun u : L → specialUnitaryGroup n ℂ ↦ S (coeLinks u)).exists_bound_of_continuous
      (hSc.comp continuous_coeLinks)
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 1)
  set b := 1 / 2 * D + T * A ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨b / a, isTrial_of_unitCoeff (ksNorm_const_mul ν) (ksForm_const_mul ν S) hφc
    fun c hc ↦ ⟨hφ0 c (ne_zero_of_mem_unitCoeff hc), ?_⟩⟩
  have h1 : ksForm ν S (combo c φ) ≤ b := by
    have h2 : ∀ u : L → specialUnitaryGroup n ℂ, ‖1 / 2 * sqF (groupGrad (combo c φ) (coeLinks u)) +
        S (coeLinks u) * combo c φ (coeLinks u) ^ 2‖ ≤ b := fun u ↦ by
      rw [← (hχφ c u).1, ← (hχφ c u).2]
      have e1 := hAD c hc (coeLinks u)
      have e2 : combo c χ (coeLinks u) ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1.1 2
      have e3 := (le_abs_self _).trans e1.2
      have e4 := (le_abs_self _).trans (hT u)
      have e5 := sqF_nonneg (grad (combo c χ) (coeLinks u))
      have e6 := hS (coeLinks u)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hb]
      gcongr
    have h3 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : L ↦ ν)
      (Eventually.of_forall h2)
    rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h3
    exact (le_abs_self _).trans h3
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
  gcongr
  exact hmin hc

/-- **The upper bound of the levels** for a class `𝒜` that contains the products of the extensions
`χ` with nearly optimal functions `f` that have a property `I`. At large mass, a trial space of the
Kogut–Susskind form gives a trial space of the orbifold form with almost the same energy above the
ground energy of the scalars. -/
theorem eventually_exists_isTrial_mem [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {k : ℕ} {e : ℝ}
    {φ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ}
    (hφ : IsTrial {φ | ContDiff ℝ 1 φ} (ksForm ν S) (ksNorm ν) k e φ) {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    {χ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ} (hχ : ∀ i, IsTest (χ i))
    (hχφ : ∀ (c : Fin (k + 1) → ℝ) (u : L → specialUnitaryGroup n ℂ),
      combo c χ (coeLinks u) = combo c φ (coeLinks u) ∧
        sqF (grad (combo c χ) (coeLinks u)) = sqF (groupGrad (combo c φ) (coeLinks u)))
    {I : ((L → Matrix n n ℂ) → ℝ) → Prop} {𝒜 : Set ((L → Matrix n n ℂ) → ℝ)}
    (h𝒜 : ∀ i f, IsTest f → I f → (fun Y ↦ χ i Y * f Y) ∈ 𝒜)
    (hI : ∀ t δ : ℝ, 0 < δ → ∃ f : (L → Matrix n n ℂ) → ℝ, IsTest f ∧ 0 < normSqF μ f ∧
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, f (act u Y) = f Y) ∧ I f ∧
        formOf μ (fun Y ↦ t ^ 2 * massPotential κ Y) f ≤
          (groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) + δ) * normSqF μ f) :
    ∀ᶠ t : ℝ in atTop, ∃ ψ, IsTrial 𝒜
      (formOf μ fun Y ↦ t ^ 2 * massPotential κ Y + S Y) (normSqF μ) k
        (groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) + e + ω₁) ψ := by
  obtain ⟨hφc, hφ0, hφe⟩ := hφ
  have hφc : ∀ i, ContDiff ℝ 1 (φ i) := hφc
  -- the norm on the unit sphere
  have hne := nonempty_unitCoeff k
  have hunit : ∀ c ∈ unitCoeff (Fin (k + 1)), c ≠ 0 := fun c ↦ ne_zero_of_mem_unitCoeff
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_unitCoeff.exists_isMinOn hne
    (continuous_ksNorm_combo ν hφc).continuousOn
  set a := ksNorm ν (combo c₀ φ) with ha
  have ha0 : 0 < a := hφ0 c₀ (hunit c₀ hc₀)
  have hamin : ∀ c ∈ unitCoeff (Fin (k + 1)), a ≤ ksNorm ν (combo c φ) := fun c hc ↦ hmin hc
  have he0 : 0 ≤ e := by
    have h1 := (ksForm_nonneg ν hS _).trans (hφe c₀)
    exact nonneg_of_mul_nonneg_left h1 ha0
  obtain ⟨A, D, hA0, hD0, hAD⟩ := exists_combo_bounds hχ
  set M := 2 * (A ^ 2) ^ 2 + 4 * A ^ 2 * D with hM
  have hM0 : 0 ≤ M := by positivity
  have hχc : ∀ i, Continuous (χ i) := fun i ↦ (hχ i).contDiff.continuous
  let H : Fin (k + 1) → Fin (k + 1) → (L → Matrix n n ℂ) → ℝ := fun i j Y ↦ χ i Y * χ j Y
  let G : Fin (k + 1) → Fin (k + 1) → (L → Matrix n n ℂ) → ℝ := fun i j Y ↦
    1 / 2 * innF (grad (χ i) Y) (grad (χ j) Y) + S Y * (χ i Y * χ j Y)
  have hH : ∀ i j, Continuous (H i j) := fun i j ↦ (hχc i).mul (hχc j)
  have hHs : ∀ i j, HasCompactSupport (H i j) := fun i j ↦ (hχ i).hasCompactSupport.mul_right
  have hinc : ∀ i j, Continuous fun Y ↦ innF (grad (χ i) Y) (grad (χ j) Y) := fun i j ↦ by
    simp only [innF_grad]
    exact ((hχ i).contDiff.continuous_fderiv one_ne_zero).clm_apply
      (continuous_grad (hχ j).contDiff)
  have hG : ∀ i j, Continuous (G i j) := fun i j ↦
    (continuous_const.mul (hinc i j)).add (hSc.mul (hH i j))
  have hGs : ∀ i j, HasCompactSupport (G i j) := fun i j ↦
    HasCompactSupport.intro (K := tsupport (χ i)) (hχ i).hasCompactSupport fun Y hY ↦ by
      have h2 : fderiv ℝ (χ i) Y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hY (tsupport_fderiv_subset ℝ h)
      have h1 : χ i Y = 0 := image_eq_zero_of_notMem_tsupport hY
      simp only [G]
      rw [innF_grad, h2, h1]; simp
  have hHsum : ∀ (c : Fin (k + 1) → ℝ) Y, ∑ i, ∑ j, c i * c j * H i j Y = combo c χ Y ^ 2 :=
    fun c Y ↦ (combo_sq c χ Y).symm
  have hGsum : ∀ (c : Fin (k + 1) → ℝ) Y, ∑ i, ∑ j, c i * c j * G i j Y =
      1 / 2 * sqF (grad (combo c χ) Y) + S Y * combo c χ Y ^ 2 := fun c Y ↦ by
    rw [grad_combo c (fun i ↦ (hχ i).contDiff), sqF_sum, combo_sq, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [G]; ring
  -- the constants
  set ω := ω₁ * a / (3 + 2 * (e + ω₁)) with hω
  have hω0 : 0 < ω := by positivity
  have hωid : ω * (3 + 2 * (e + ω₁)) = ω₁ * a := by rw [hω]; field_simp
  have haω : 0 < a - 2 * ω := by
    by_contra hneg
    have h1 : a ≤ 2 * ω := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hω₁.le, mul_nonneg hω0.le he0]
  obtain ⟨C₁, hC₁, hcG⟩ := exists_concentration_combo ν (μ := μ) hκ hG hGs hω0
  obtain ⟨C₂, hC₂, hcH⟩ := exists_concentration_combo ν (μ := μ) hκ hH hHs hω0
  obtain ⟨hne', C, hC0, hCE⟩ := exists_groundEnergy_le (n := n) (L := L) (μ := μ) hκ.le
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((C₁ + C₂) * (C + 1) / ω)]
    with t ht1 ht2
  have ht0 : 0 < t := by linarith
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  let W : (L → Matrix n n ℂ) → ℝ := fun Y ↦ t ^ 2 * massPotential κ Y
  have hWc : Continuous W := continuous_const.mul hVc
  have hW0 : ∀ Y, 0 ≤ W Y := fun Y ↦ mul_nonneg (sq_nonneg t) (hV0 Y)
  set E := groundEnergy μ W with hE
  have hE0 : 0 ≤ E := groundEnergy_nonneg hW0
  have hEt : E ≤ C * t := hCE t ht1
  -- a nearly optimal invariant function
  set s := ω / (M * (E + 2) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsM : s * (M * (E + 2)) ≤ ω := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hM0 (by linarith : 0 ≤ E + 2)]
  set δ := min 1 (s * ω) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨f, hf, hf0, hfinv, hfI, hfE⟩ := hI t δ hδ0
  set N := normSqF μ f with hN
  set X := ∫ Y, massPotential κ Y * f Y ^ 2 ∂μ with hX
  have hX0 : 0 ≤ X := integral_nonneg fun Y ↦ mul_nonneg (hV0 Y) (sq_nonneg _)
  have hX2 : (C₁ + C₂) * X ≤ ω * N := by
    have h1 : t ^ 2 * X ≤ (C + 1) * t * N := by
      refine (mul_integral_massPotential_le hf).trans (hfE.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hf0.le
      nlinarith [min_le_left 1 (s * ω)]
    have h2 : t * X ≤ (C + 1) * N := by
      have : t * (t * X) ≤ t * ((C + 1) * N) := by nlinarith
      exact le_of_mul_le_mul_left this ht0
    have h3 : (C₁ + C₂) * (C + 1) ≤ ω * t := by
      rw [div_le_iff₀ hω0] at ht2
      linarith
    have h4 : t * ((C₁ + C₂) * X) ≤ t * (ω * N) := by
      calc _ = (C₁ + C₂) * (t * X) := by ring
        _ ≤ (C₁ + C₂) * ((C + 1) * N) := by gcongr
        _ = (C₁ + C₂) * (C + 1) * N := by ring
        _ ≤ ω * t * N := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 ht0
  have hC₁X : C₁ * X ≤ ω * N := by nlinarith [mul_nonneg hC₂ hX0]
  have hC₂X : C₂ * X ≤ ω * N := by nlinarith [mul_nonneg hC₁ hX0]
  refine ⟨fun i Y ↦ χ i Y * f Y, isTrial_of_unitCoeff (normSqF_const_mul μ)
    (formOf_const_mul μ _) (fun i ↦ h𝒜 i f hf hfI) fun c hc ↦ ?_⟩
  have hcombo : combo c (fun i Y ↦ χ i Y * f Y) = fun Y ↦ combo c χ Y * f Y := by
    funext Y
    rw [combo, combo, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcombo]
  have hcχ : IsTest (combo c χ) := by
    refine ⟨ContDiff.sum fun i _ ↦ contDiff_const.mul (hχ i).contDiff, ?_⟩
    refine HasCompactSupport.intro (K := ⋃ i, tsupport (χ i))
      (isCompact_iUnion fun i ↦ (hχ i).hasCompactSupport) fun Y hY ↦ ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hY (mem_iUnion.2 ⟨i, h⟩), mul_zero]
  set Nc := ksNorm ν (combo c φ) with hNc
  have hNa : a ≤ Nc := hamin c hc
  have h1 := hcG f hf hfinv c hc
  have h2 := hcH f hf hfinv c hc
  simp only [hGsum, hHsum, hχφ] at h1 h2
  have h3 : ∫ Y, (1 / 2 * sqF (grad (combo c χ) Y) + S Y * combo c χ Y ^ 2) * f Y ^ 2 ∂μ ≤
      (ksForm ν S (combo c φ) + 2 * ω) * N := by
    have := (abs_le.1 h1).2
    change _ - ksForm ν S (combo c φ) * N ≤ _ at this
    linarith
  have h4 : (Nc - 2 * ω) * N ≤ normSqF μ (fun Y ↦ combo c χ Y * f Y) := by
    have h5 := (abs_le.1 h2).1
    change _ ≤ _ - Nc * N at h5
    have h6 : normSqF μ (fun Y ↦ combo c χ Y * f Y) = ∫ Y, combo c χ Y ^ 2 * f Y ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)
    rw [h6]
    linarith
  have h5 := formOf_product_le (μ := μ) (s := s) hW0 hWc hSc hf hcχ (fun Y ↦ (hAD c hc Y).1)
    (fun Y ↦ (hAD c hc Y).2) hs0 (min_le_left _ _) (min_le_right _ _) hsM hfE
  have hNc2 : 0 < Nc - 2 * ω := by linarith
  refine ⟨lt_of_lt_of_le (mul_pos hNc2 hf0) h4, ?_⟩
  have h6 : (ksForm ν S (combo c φ) + 3 * ω) * N ≤ (e + ω₁) * ((Nc - 2 * ω) * N) := by
    have h7 : ksForm ν S (combo c φ) + 3 * ω ≤ (e + ω₁) * (Nc - 2 * ω) := by
      have h8 := hφe c
      have h9 := mul_le_mul_of_nonneg_left hNa hω₁.le
      nlinarith
    calc _ ≤ (e + ω₁) * (Nc - 2 * ω) * N := by gcongr
      _ = _ := by ring
  have h7 : (e + ω₁) * ((Nc - 2 * ω) * N) ≤
      (e + ω₁) * normSqF μ (fun Y ↦ combo c χ Y * f Y) := by gcongr
  change formOf μ (fun Y ↦ W Y + S Y) (fun Y ↦ combo c χ Y * f Y) ≤
    (E + e + ω₁) * normSqF μ (fun Y ↦ combo c χ Y * f Y)
  linarith

/-- **The upper bound of the levels.** -/
theorem eventually_exists_isTrial [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {k : ℕ} {e : ℝ}
    {φ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ}
    (hφ : IsTrial {φ | ContDiff ℝ 1 φ} (ksForm ν S) (ksNorm ν) k e φ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) :
    ∀ᶠ t : ℝ in atTop, ∃ ψ, IsTrial {ψ | IsTest ψ}
      (formOf μ fun Y ↦ t ^ 2 * massPotential κ Y + S Y) (normSqF μ) k
        (groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) + e + ω₁) ψ := by
  obtain ⟨χ, hχ, hχφ, -⟩ := exists_extension (n := n) hφ.1
  obtain ⟨hne, -⟩ := exists_groundEnergy_le (n := n) (L := L) (μ := μ) hκ.le
  refine eventually_exists_isTrial_mem ν hκ hS hSc hφ hω₁ hχ hχφ (I := fun _ ↦ True)
    (fun i f hf _ ↦ hf.mul_left (hχ i).contDiff) fun t δ hδ ↦ ?_
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_invariant_test_le (μ := μ) ν hne
    (W := fun Y ↦ t ^ 2 * massPotential κ Y)
    (fun Y ↦ mul_nonneg (sq_nonneg t) (massPotential_nonneg hκ.le Y))
    (continuous_const.mul (continuous_massPotential κ))
    (fun u Y ↦ by simp only [massPotential_act]) hδ
  exact ⟨f, h1, h2, h3, trivial, h4⟩

end LGT.Orbifold
