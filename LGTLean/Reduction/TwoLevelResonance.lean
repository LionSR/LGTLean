/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.SecondOrderResonance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The resonance of two levels

Let `H` be a real symmetric matrix with nonpositive elements outside the diagonal, and let `S` and
`B` be two sites whose diagonal elements are lower than all others, up to a form-bounded
perturbation. They need not be coupled directly; they are the ends of a path of `k` steps.

* `LGT.TwoLevel.exists_isGroundState_eq`: if `H` depends continuously on a parameter, and at one end
  of an interval the ground state has the larger weight at `S` and at the other one at `B`, then the
  two weights are equal somewhere between them.
* `LGT.TwoLevel.splitting_ge`: **a lower bound of the splitting of the two lowest levels** by the
  product of the elements along the path, divided by the energies on it.
* `LGT.TwoLevel.norm_exp_sub_le`: the evolution between two sites is that of two eigenvectors, up to
  the weight of the sites outside them, at every time.
* `LGT.TwoLevel.exists_transition`: if the two weights are equal, then `e^{-itH}` takes `S` to `B`
  with an amplitude close to one, at a time that is at most `π` divided by the bound of the
  splitting.

No perturbation theory of the order `k` is used. The ground state `φ` is positive and decreases at
each step of the path at most by the factor `θ / R`, and for an eigenvector `φ'` with the energy
`E'`

`2 (E' - E) = Σ_{x, y} (-H_xy) φ_x φ_y (φ'_x / φ_x - φ'_y / φ_y)²`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix NormedSpace WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace TwoLevel

variable {X : Type*} [Fintype X]

/-! ### The ground state -/

/-- `φ` is a **normalized ground state** of the real matrix `H` with the energy `E`: the quadratic
form of `H` is at least `E`, and `H φ = E φ`. -/
structure IsGroundState (H : Matrix X X ℝ) (E : ℝ) (φ : X → ℝ) : Prop where
  normalized : φ ⬝ᵥ φ = 1
  eigen : H *ᵥ φ = E • φ
  le : ∀ y : X → ℝ, E * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y

/-- The linear term of a nonnegative polynomial `2 b s + c s²` vanishes. -/
theorem eq_zero_of_forall_quadratic {b c : ℝ} (h : ∀ s : ℝ, 0 ≤ 2 * b * s + c * s ^ 2) : b = 0 := by
  by_contra hb
  have h1 := h (-b / (|c| + 1))
  have h2 : 0 < |c| + 1 := by positivity
  have h3 : 2 * b * (-b / (|c| + 1)) + c * (-b / (|c| + 1)) ^ 2 =
      b ^ 2 / (|c| + 1) ^ 2 * (c - 2 * (|c| + 1)) := by
    field_simp
    ring
  rw [h3] at h1
  have h4 : c - 2 * (|c| + 1) < 0 := by linarith [le_abs_self c, abs_nonneg c]
  exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (by positivity) h4))

variable {H : Matrix X X ℝ} (hH : H.IsSymm)
include hH

theorem dotProduct_mulVec_symm (y z : X → ℝ) : y ⬝ᵥ H *ᵥ z = z ⬝ᵥ H *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]

theorem form_add (y z : X → ℝ) (s : ℝ) : (y + s • z) ⬝ᵥ H *ᵥ (y + s • z) =
    y ⬝ᵥ H *ᵥ y + 2 * s * (z ⬝ᵥ H *ᵥ y) + s ^ 2 * (z ⬝ᵥ H *ᵥ z) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm hH y z]
  ring

omit hH in
theorem self_add (y z : X → ℝ) (s : ℝ) : (y + s • z) ⬝ᵥ (y + s • z) =
    y ⬝ᵥ y + 2 * s * (z ⬝ᵥ y) + s ^ 2 * (z ⬝ᵥ z) := by
  simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm y z]
  ring

/-- A vector on which the least value of the form is taken is an eigenvector. -/
theorem mulVec_eq_smul_of_form_eq {E : ℝ} (hE : ∀ y : X → ℝ, E * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y)
    {φ : X → ℝ} (hφ : φ ⬝ᵥ H *ᵥ φ = E * (φ ⬝ᵥ φ)) : H *ᵥ φ = E • φ := by
  have h1 : ∀ z : X → ℝ, z ⬝ᵥ (H *ᵥ φ - E • φ) = 0 := fun z ↦ by
    refine eq_zero_of_forall_quadratic (c := z ⬝ᵥ H *ᵥ z - E * (z ⬝ᵥ z)) fun s ↦ ?_
    have h2 := hE (φ + s • z)
    rw [form_add hH, self_add, hφ] at h2
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h1 _))

omit hH in
/-- The least value of the form on the unit vectors orthogonal to `χ`. -/
theorem exists_isMinOn_form (χ : X → ℝ) (hne : ∃ y : X → ℝ, y ⬝ᵥ y = 1 ∧ χ ⬝ᵥ y = 0) :
    ∃ φ : X → ℝ, φ ⬝ᵥ φ = 1 ∧ χ ⬝ᵥ φ = 0 ∧
      ∀ y : X → ℝ, χ ⬝ᵥ y = 0 → (φ ⬝ᵥ H *ᵥ φ) * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y := by
  have hc : IsCompact {y : X → ℝ | y ⬝ᵥ y = 1 ∧ χ ⬝ᵥ y = 0} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (by simp only [dotProduct]; fun_prop) continuous_const).inter
        (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : X → ℝ)) (r := 1)).subset fun y hy ↦ ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      have h1 : y i * y i ≤ 1 := (single_le_sum (f := fun i ↦ y i * y i)
        (fun j _ ↦ mul_self_nonneg _) (mem_univ i)).trans_eq hy.1
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 h1
  obtain ⟨φ, hφ, hmin⟩ := hc.exists_isMinOn hne (f := fun y ↦ y ⬝ᵥ H *ᵥ y)
    (by simp only [dotProduct, mulVec]; fun_prop)
  refine ⟨φ, hφ.1, hφ.2, fun y hy ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have h1 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (sum_nonneg fun i _ ↦ mul_self_nonneg _)
    fun h ↦ hy0 (dotProduct_self_eq_zero.1 h.symm)
  have h2 : (√(y ⬝ᵥ y))⁻¹ * (√(y ⬝ᵥ y))⁻¹ = (y ⬝ᵥ y)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h1.le]
  have h3 := hmin (a := (√(y ⬝ᵥ y))⁻¹ • y) ⟨by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, h2,
      inv_mul_cancel₀ h1.ne'], by rw [dotProduct_smul, hy, smul_zero]⟩
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Set.mem_ofPred_eq] at h3
  rw [← mul_assoc, h2, inv_mul_eq_div, le_div_iff₀ h1] at h3
  exact h3

/-- **A nonnegative ground state** exists if the elements outside the diagonal are nonpositive. -/
theorem exists_isGroundState [Nonempty X] (hneg : ∀ x y, x ≠ y → H x y ≤ 0) :
    ∃ E φ, IsGroundState H E φ ∧ ∀ x, 0 ≤ φ x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨φ, h1, -, h3⟩ := exists_isMinOn_form (H := H) (0 : X → ℝ)
    ⟨Pi.single x₀ 1, by rw [single_dotProduct, Pi.single_eq_same, one_mul], zero_dotProduct _⟩
  set E := φ ⬝ᵥ H *ᵥ φ with hE
  have h4 : ∀ y : X → ℝ, E * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y := fun y ↦ h3 y (zero_dotProduct y)
  have h5 : (fun x ↦ |φ x|) ⬝ᵥ (fun x ↦ |φ x|) = 1 := by
    rw [← h1]
    exact sum_congr rfl fun x _ ↦ abs_mul_abs_self _
  have h6 : (fun x ↦ |φ x|) ⬝ᵥ H *ᵥ (fun x ↦ |φ x|) ≤ E := by
    simp only [hE, dotProduct, mulVec, mul_sum]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      refine le_of_eq ?_
      calc |φ x| * (H x x * |φ x|) = H x x * (|φ x| * |φ x|) := by ring
        _ = _ := by rw [abs_mul_abs_self]; ring
    · calc |φ x| * (H x y * |φ y|) = H x y * |φ x * φ y| := by rw [abs_mul]; ring
        _ ≤ H x y * (φ x * φ y) := mul_le_mul_of_nonpos_left (le_abs_self _) (hneg x y hxy)
        _ = _ := by ring
  refine ⟨E, fun x ↦ |φ x|, ⟨h5, mulVec_eq_smul_of_form_eq hH h4 (le_antisymm ?_ (h4 _)), h4⟩,
    fun x ↦ abs_nonneg _⟩
  rwa [h5, mul_one]

/-- **The next eigenvector**: the least value of the form on the vectors orthogonal to an
eigenvector is an eigenvalue. -/
theorem exists_next_eigenvector {E : ℝ} {φ : X → ℝ} (hφ : IsGroundState H E φ)
    (hne : ∃ y : X → ℝ, y ⬝ᵥ y = 1 ∧ φ ⬝ᵥ y = 0) :
    ∃ E' φ', E ≤ E' ∧ φ' ⬝ᵥ φ' = 1 ∧ φ ⬝ᵥ φ' = 0 ∧ H *ᵥ φ' = E' • φ' ∧
      ∀ y : X → ℝ, φ ⬝ᵥ y = 0 → E' * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y := by
  obtain ⟨φ', h1, h2, h3⟩ := exists_isMinOn_form (H := H) φ hne
  set E' := φ' ⬝ᵥ H *ᵥ φ' with hE'
  refine ⟨E', φ', ?_, h1, h2, ?_, h3⟩
  · have := hφ.le φ'
    rwa [h1, mul_one] at this
  have h4 : φ ⬝ᵥ (H *ᵥ φ' - E' • φ') = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec_symm hH, hφ.eigen, dotProduct_smul, dotProduct_smul,
      dotProduct_comm φ', h2, smul_zero, smul_zero, sub_zero]
  have h5 : ∀ z : X → ℝ, φ ⬝ᵥ z = 0 → z ⬝ᵥ (H *ᵥ φ' - E' • φ') = 0 := fun z hz ↦ by
    refine eq_zero_of_forall_quadratic (c := z ⬝ᵥ H *ᵥ z - E' * (z ⬝ᵥ z)) fun s ↦ ?_
    have h6 := h3 (φ' + s • z) (by rw [dotProduct_add, dotProduct_smul, h2, hz]; simp)
    rw [form_add hH, self_add, h1] at h6
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h5 _ h4))

/-! ### The equality of two weights in the ground state -/

omit hH in
/-- **Two weights of the ground state become equal** somewhere on an interval of the parameter, if
one of them is larger at each end: no uniqueness of the ground state is needed. -/
theorem exists_isGroundState_eq [Nonempty X] {H : ℝ → Matrix X X ℝ} (hc : Continuous H)
    (hs : ∀ m, (H m).IsSymm) (hneg : ∀ m, ∀ x y, x ≠ y → H m x y ≤ 0) {S B : X} {m₁ m₂ : ℝ}
    (hm : m₁ ≤ m₂)
    (h₁ : ∀ E φ, IsGroundState (H m₁) E φ → (∀ x, 0 ≤ φ x) → φ S ≤ φ B)
    (h₂ : ∀ E φ, IsGroundState (H m₂) E φ → (∀ x, 0 ≤ φ x) → φ B ≤ φ S) :
    ∃ m ∈ Set.Icc m₁ m₂, ∃ E φ, IsGroundState (H m) E φ ∧ (∀ x, 0 ≤ φ x) ∧ φ S = φ B := by
  -- the pairs of a parameter and a nonnegative ground state
  have hentry : ∀ x y, Continuous fun p : ℝ × (X → ℝ) ↦ H p.1 x y := fun x y ↦
    ((continuous_apply y).comp ((continuous_apply x).comp hc)).comp continuous_fst
  have hform : ∀ f : ℝ × (X → ℝ) → X → ℝ, Continuous f →
      Continuous fun p ↦ f p ⬝ᵥ H p.1 *ᵥ f p := fun f hf ↦ by
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum _ fun x _ ↦ ((continuous_apply x).comp hf).mul
      (continuous_finsetSum _ fun y _ ↦ (hentry x y).mul ((continuous_apply y).comp hf))
  have hself : Continuous fun p : ℝ × (X → ℝ) ↦ p.2 ⬝ᵥ p.2 := by
    simp only [dotProduct]
    fun_prop
  let G : Set (ℝ × (X → ℝ)) := (Prod.fst ⁻¹' Set.Icc m₁ m₂) ∩ ({p | p.2 ⬝ᵥ p.2 = 1} ∩
    ((⋂ x, {p | 0 ≤ p.2 x}) ∩
      ⋂ y : X → ℝ, {p | (p.2 ⬝ᵥ H p.1 *ᵥ p.2) * (y ⬝ᵥ y) ≤ y ⬝ᵥ H p.1 *ᵥ y}))
  have hG : IsCompact G := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_eq hself continuous_const).inter
          ((isClosed_iInter fun x ↦ isClosed_le continuous_const
              ((continuous_apply x).comp continuous_snd)).inter
            (isClosed_iInter fun y ↦ isClosed_le ((hform _ continuous_snd).mul continuous_const)
              (hform (fun _ ↦ y) continuous_const))))
    · refine ((Metric.isBounded_Icc m₁ m₂).prod
        (Metric.isBounded_closedBall (x := (0 : X → ℝ)) (r := 1))).subset fun p hp ↦ ⟨hp.1, ?_⟩
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      have h1 : p.2 i * p.2 i ≤ 1 := (single_le_sum (f := fun i ↦ p.2 i * p.2 i)
        (fun j _ ↦ mul_self_nonneg _) (mem_univ i)).trans_eq hp.2.1
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 h1
  have hGs : ∀ {p}, p ∈ G → IsGroundState (H p.1) (p.2 ⬝ᵥ H p.1 *ᵥ p.2) p.2 ∧
      ∀ x, 0 ≤ p.2 x := fun {p} hp ↦ by
    have h1 := Set.mem_iInter.1 hp.2.2.2
    exact ⟨⟨hp.2.1, mulVec_eq_smul_of_form_eq (hs _) h1
      (by rw [show p.2 ⬝ᵥ p.2 = 1 from hp.2.1, mul_one]), h1⟩, Set.mem_iInter.1 hp.2.2.1⟩
  have hsG : ∀ {m E φ}, m ∈ Set.Icc m₁ m₂ → IsGroundState (H m) E φ → (∀ x, 0 ≤ φ x) →
      (m, φ) ∈ G := fun {m E φ} hm hφ h0 ↦
    ⟨hm, hφ.normalized, Set.mem_iInter.2 h0, Set.mem_iInter.2 fun y ↦ by
      have h1 : φ ⬝ᵥ H m *ᵥ φ = E := by
        rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one]
      change (φ ⬝ᵥ H m *ᵥ φ) * (y ⬝ᵥ y) ≤ _
      rw [h1]
      exact hφ.le y⟩
  let C₁ : Set ℝ := Prod.fst '' (G ∩ {p | p.2 S ≤ p.2 B})
  let C₂ : Set ℝ := Prod.fst '' (G ∩ {p | p.2 B ≤ p.2 S})
  have hS : Continuous fun p : ℝ × (X → ℝ) ↦ p.2 S := (continuous_apply S).comp continuous_snd
  have hB : Continuous fun p : ℝ × (X → ℝ) ↦ p.2 B := (continuous_apply B).comp continuous_snd
  have hC₁ : IsClosed C₁ :=
    ((hG.inter_right (isClosed_le hS hB)).image continuous_fst).isClosed
  have hC₂ : IsClosed C₂ :=
    ((hG.inter_right (isClosed_le hB hS)).image continuous_fst).isClosed
  have hex : ∀ m ∈ Set.Icc m₁ m₂, ∃ E φ, IsGroundState (H m) E φ ∧ ∀ x, 0 ≤ φ x := fun m _ ↦
    exists_isGroundState (hs m) (hneg m)
  obtain ⟨m, hmI, ⟨p, ⟨hp, hpS⟩, rfl⟩, p', ⟨hp', hpS'⟩, hpp⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc C₁ C₂ hC₁ hC₂
      (fun m hm ↦ by
        obtain ⟨E, φ, hφ, h0⟩ := hex m hm
        rcases le_total (φ S) (φ B) with h | h
        · exact Or.inl ⟨(m, φ), ⟨hsG hm hφ h0, h⟩, rfl⟩
        · exact Or.inr ⟨(m, φ), ⟨hsG hm hφ h0, h⟩, rfl⟩)
      (by
        obtain ⟨E, φ, hφ, h0⟩ := hex m₁ ⟨le_rfl, hm⟩
        exact ⟨m₁, ⟨le_rfl, hm⟩, (m₁, φ), ⟨hsG ⟨le_rfl, hm⟩ hφ h0, h₁ E φ hφ h0⟩, rfl⟩)
      (by
        obtain ⟨E, φ, hφ, h0⟩ := hex m₂ ⟨hm, le_rfl⟩
        exact ⟨m₂, ⟨hm, le_rfl⟩, (m₂, φ), ⟨hsG ⟨hm, le_rfl⟩ hφ h0, h₂ E φ hφ h0⟩, rfl⟩)
  obtain ⟨hφ, h0⟩ := hGs hp
  obtain ⟨hφ', h0'⟩ := hGs hp'
  rw [hpp] at hφ'
  set φ := p.2 with hφdef
  set φ' := p'.2 with hφ'def
  set E := φ ⬝ᵥ H p.1 *ᵥ φ with hE
  have hEE : φ' ⬝ᵥ H p.1 *ᵥ φ' = E := by
    refine le_antisymm ?_ ?_
    · have := hφ'.le φ
      rwa [hφ.normalized, mul_one] at this
    · have := hφ.le φ'
      rwa [hφ'.normalized, mul_one] at this
  rw [hEE] at hφ'
  -- a combination of the two ground states
  have hd1 : 0 ≤ φ B - φ S := sub_nonneg.2 hpS
  have hd2 : 0 ≤ φ' S - φ' B := sub_nonneg.2 hpS'
  rcases hd1.eq_or_lt with h1 | h1
  · exact ⟨p.1, hmI, E, φ, hφ, h0, by linarith⟩
  set χ : X → ℝ := (φ' S - φ' B) • φ + (φ B - φ S) • φ' with hχ
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦
    add_nonneg (mul_nonneg hd2 (h0 x)) (mul_nonneg hd1 (h0' x))
  have hχE : H p.1 *ᵥ χ = E • χ := by
    rw [hχ, mulVec_add, mulVec_smul, mulVec_smul, hφ.eigen, hφ'.eigen, smul_add, smul_comm E,
      smul_comm E]
  have hχne : 0 < χ ⬝ᵥ χ := by
    refine lt_of_le_of_ne (sum_nonneg fun x _ ↦ mul_self_nonneg _) fun h ↦ ?_
    have h2 := dotProduct_self_eq_zero.1 h.symm
    have h3 : φ' = 0 := funext fun x ↦ by
      have h4 := congrFun h2 x
      have h5 := mul_nonneg hd2 (h0 x)
      have h6 := mul_nonneg hd1 (h0' x)
      have h7 : (φ' S - φ' B) * φ x + (φ B - φ S) * φ' x = 0 := h4
      exact (mul_eq_zero.1 (by linarith : (φ B - φ S) * φ' x = 0)).resolve_left h1.ne'
    have h8 := hφ'.normalized
    rw [h3, zero_dotProduct] at h8
    exact zero_ne_one h8
  have h2 : (√(χ ⬝ᵥ χ))⁻¹ * (√(χ ⬝ᵥ χ))⁻¹ * (χ ⬝ᵥ χ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hχne.le, inv_mul_cancel₀ hχne.ne']
  refine ⟨p.1, hmI, E, (√(χ ⬝ᵥ χ))⁻¹ • χ, ⟨?_, ?_, hφ.le⟩, fun x ↦
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hχ0 x), ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, h2]
  · rw [mulVec_smul, hχE, smul_comm]
  · rw [Pi.smul_apply, Pi.smul_apply]
    congr 1
    simp only [hχ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### The splitting -/

/-- **The energy of an eigenvector above a positive ground state** as a sum of squares. -/
theorem sub_mul_eq_sum {E E' : ℝ} {φ φ' : X → ℝ} (hφ : IsGroundState H E φ) (h0 : ∀ x, 0 < φ x)
    (hφ' : H *ᵥ φ' = E' • φ') : 2 * ((E' - E) * (φ' ⬝ᵥ φ')) =
      ∑ x, ∑ y, -H x y * (φ x * φ y) * (φ' x / φ x - φ' y / φ y) ^ 2 := by
  have h1 : ∀ x, ∑ y, H x y * φ y = E * φ x := fun x ↦ congrFun hφ.eigen x
  have h2 : ∀ x, ∑ y, H x y * φ' y = E' * φ' x := fun x ↦ congrFun hφ' x
  have h3 : ∑ x, ∑ y, H x y * φ x * φ y * (φ' x / φ x) ^ 2 = E * (φ' ⬝ᵥ φ') := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    calc _ = (φ' x / φ x) ^ 2 * φ x * ∑ y, H x y * φ y := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
      _ = _ := by
          rw [h1]
          have := (h0 x).ne'
          field_simp
  have h4 : ∑ x, ∑ y, H x y * φ x * φ y * (φ' y / φ y) ^ 2 = E * (φ' ⬝ᵥ φ') := by
    rw [sum_comm, ← h3]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hH.apply x y]; ring
  have h5 : ∑ x, ∑ y, H x y * (φ' x * φ' y) = E' * (φ' ⬝ᵥ φ') := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    calc _ = φ' x * ∑ y, H x y * φ' y := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
      _ = _ := by rw [h2]; ring
  calc 2 * ((E' - E) * (φ' ⬝ᵥ φ')) = 2 * (E' * (φ' ⬝ᵥ φ')) - E * (φ' ⬝ᵥ φ') - E * (φ' ⬝ᵥ φ') := by
        ring
    _ = _ := by
        rw [← h5]
        nth_rw 1 [← h3]
        rw [← h4, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ ↦ ?_
        have := (h0 x).ne'
        have := (h0 y).ne'
        field_simp
        ring

omit hH in
/-- The steps of a path without repetition are different pairs. -/
theorem two_mul_sum_path_le {g : X → X → ℝ} (hg : ∀ x y, 0 ≤ g x y) (hs : ∀ x y, g x y = g y x)
    {k : ℕ} {p : ℕ → X} (hp : Set.InjOn p (Set.Iic k)) :
    2 * ∑ i ∈ range k, g (p i) (p (i + 1)) ≤ ∑ x, ∑ y, g x y := by
  classical
  have hi : ∀ {i}, i ∈ range k → i ∈ Set.Iic k ∧ i + 1 ∈ Set.Iic k := fun {i} h ↦ by
    have := mem_range.1 h
    exact ⟨show i ≤ k by omega, show i + 1 ≤ k by omega⟩
  have h1 : ∑ i ∈ range k, g (p i) (p (i + 1)) =
      ∑ e ∈ (range k).image fun i ↦ (p i, p (i + 1)), g e.1 e.2 := by
    rw [sum_image fun i hi' j hj h ↦ hp (hi hi').1 (hi hj).1 (Prod.ext_iff.1 h).1]
  have h2 : ∑ i ∈ range k, g (p i) (p (i + 1)) =
      ∑ e ∈ (range k).image fun i ↦ (p (i + 1), p i), g e.1 e.2 := by
    rw [sum_image fun i hi' j hj h ↦ hp (hi hi').1 (hi hj).1 (Prod.ext_iff.1 h).2]
    exact sum_congr rfl fun i _ ↦ hs _ _
  have h3 : Disjoint ((range k).image fun i ↦ (p i, p (i + 1)))
      ((range k).image fun i ↦ (p (i + 1), p i)) := by
    rw [disjoint_left]
    rintro e he he'
    obtain ⟨i, hi', rfl⟩ := mem_image.1 he
    obtain ⟨j, hj, h⟩ := mem_image.1 he'
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h
    have h6 := hp (hi hj).2 (hi hi').1 h4
    have h7 := hp (hi hj).1 (hi hi').2 h5
    omega
  rw [two_mul]
  nth_rw 2 [h2]
  rw [h1, ← sum_union h3, ← Fintype.sum_prod_type' g]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ hg _ _

omit hH in
/-- **The ground state decreases at most by a factor at each step of a path.** -/
theorem mul_le_of_step {E θ R : ℝ} {φ : X → ℝ} (hφ : IsGroundState H E φ) (h0 : ∀ x, 0 ≤ φ x)
    (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {x y : X} (hxy : x ≠ y) (hθ : H x y ≤ -θ)
    (hR : H x x - E ≤ R) : θ * φ y ≤ R * φ x := by
  classical
  have h1 : ∑ z, H x z * φ z = E * φ x := congrFun hφ.eigen x
  have h2 : ∑ z, H x z * φ z ≤ H x x * φ x + H x y * φ y := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_erase.2 ⟨hxy.symm, mem_univ y⟩)]
    have h3 : ∑ z ∈ (univ.erase x).erase y, H x z * φ z ≤ 0 := sum_nonpos fun z hz ↦
      mul_nonpos_of_nonpos_of_nonneg (hneg x z (ne_of_mem_erase (mem_of_mem_erase hz)).symm) (h0 z)
    linarith
  have h4 := mul_le_mul_of_nonneg_right hθ (h0 y)
  have h5 := mul_le_mul_of_nonneg_right hR (h0 x)
  linarith

/-- **The splitting of two levels connected by a path**, from below: if the ground state has the
same weight `w` at the two ends of a path of `k` steps with matrix elements at most `-θ`, along
which the diagonal is at most `R` above the ground energy, then

`θ (θ / R)^{k - 1} (φ'(S) - φ'(B))² ≤ k (E' - E)`

for every normalized eigenvector `φ'` with the energy `E'`. -/
theorem splitting_ge {E E' θ R : ℝ} {φ φ' : X → ℝ} (hφ : IsGroundState H E φ)
    (h0 : ∀ x, 0 < φ x) (hneg : ∀ x y, x ≠ y → H x y ≤ 0) (hφ' : H *ᵥ φ' = E' • φ')
    (hφ1 : φ' ⬝ᵥ φ' = 1) {k : ℕ} (hk : 0 < k) {p : ℕ → X}
    (hp : Set.InjOn p (Set.Iic k)) (hθ : 0 < θ) (hR : 0 < R)
    (hstep : ∀ i < k, H (p i) (p (i + 1)) ≤ -θ) (hdiag : ∀ i ≤ k, H (p i) (p i) - E ≤ R)
    (heq : φ (p 0) = φ (p k)) :
    θ * (θ / R) ^ (k - 1) * (φ' (p 0) - φ' (p k)) ^ 2 ≤ k * (E' - E) := by
  classical
  set w := φ (p 0) with hw
  have hw0 : 0 < w := h0 _
  set r := θ / R with hr
  have hr0 : 0 < r := by positivity
  have hne : ∀ i < k, p i ≠ p (i + 1) := fun i hi h ↦ by
    have := hp (show i ≤ k by omega) (show i + 1 ≤ k by omega) h
    omega
  have hle : ∀ {x y}, θ * φ y ≤ R * φ x → r * φ y ≤ φ x := fun {x y} h ↦ by
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hR]
    linarith
  have hleft : ∀ i ≤ k, r ^ i * w ≤ φ (p i) := fun i ↦ by
    induction i with
    | zero => intro _; simp [hw]
    | succ i ih =>
      intro hi
      have h1 := hle (mul_le_of_step hφ (fun x ↦ (h0 x).le) hneg (hne i (by omega)).symm
        (by rw [hH.apply]; exact hstep i (by omega)) (hdiag (i + 1) hi))
      calc r ^ (i + 1) * w = r * (r ^ i * w) := by ring
        _ ≤ r * φ (p i) := by gcongr; exact ih (by omega)
        _ ≤ _ := h1
  have hright : ∀ j ≤ k, r ^ j * w ≤ φ (p (k - j)) := fun j ↦ by
    induction j with
    | zero => intro _; simp [heq]
    | succ j ih =>
      intro hj
      have h2 : k - j = k - (j + 1) + 1 := by omega
      have h3 : k - (j + 1) < k := by omega
      have h1 := hle (mul_le_of_step hφ (fun x ↦ (h0 x).le) hneg (hne _ h3)
        (hstep _ h3) (hdiag _ h3.le))
      rw [← h2] at h1
      calc r ^ (j + 1) * w = r * (r ^ j * w) := by ring
        _ ≤ r * φ (p (k - j)) := by gcongr; exact ih (by omega)
        _ ≤ _ := h1
  -- every step contributes
  have h1 := sub_mul_eq_sum hH hφ h0 hφ'
  rw [hφ1, mul_one] at h1
  have h2 := two_mul_sum_path_le (g := fun x y ↦
      if x = y then 0 else -H x y * (φ x * φ y) * (φ' x / φ x - φ' y / φ y) ^ 2)
    (fun x y ↦ by
      split_ifs with h
      · exact le_rfl
      · have := (h0 x).le
        have := (h0 y).le
        have := neg_nonneg.2 (hneg x y h)
        positivity)
    (fun x y ↦ by
      by_cases h : x = y
      · subst h; rfl
      · simp only [h, Ne.symm h, ite_false]
        rw [hH.apply]
        ring) hp
  have h3 : ∑ x, ∑ y, (if x = y then 0 else
      -H x y * (φ x * φ y) * (φ' x / φ x - φ' y / φ y) ^ 2) = 2 * (E' - E) := by
    rw [h1]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    split_ifs with h
    · subst h; simp
    · rfl
  rw [h3] at h2
  set f := fun i ↦ φ' (p i) / φ (p i) with hf
  have h4 : θ * (r ^ (k - 1) * w ^ 2) * ∑ i ∈ range k, (f i - f (i + 1)) ^ 2 ≤ E' - E := by
    refine le_trans ?_ (le_of_mul_le_mul_left h2 two_pos)
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hik := mem_range.1 hi
    simp only [hne i hik, ite_false]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h5 := hleft i hik.le
    have h6 := hright (k - (i + 1)) (by omega)
    rw [show k - (k - (i + 1)) = i + 1 by omega] at h6
    have h7 : r ^ (k - 1) * w ^ 2 ≤ φ (p i) * φ (p (i + 1)) := by
      calc _ = (r ^ i * w) * (r ^ (k - (i + 1)) * w) := by
            rw [show k - 1 = i + (k - (i + 1)) by omega, pow_add]
            ring
        _ ≤ _ := mul_le_mul h5 h6 (by positivity) (h0 _).le
    exact mul_le_mul (le_neg.1 (hstep i hik)) h7 (by positivity)
      (hθ.le.trans (le_neg.1 (hstep i hik)))
  have h5 : (f 0 - f k) ^ 2 ≤ k * ∑ i ∈ range k, (f i - f (i + 1)) ^ 2 := by
    have h6 := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i ↦ f i - f (i + 1))
    rwa [sum_range_sub', card_range] at h6
  have h6 : f 0 - f k = (φ' (p 0) - φ' (p k)) / w := by
    rw [hf]
    dsimp only
    rw [← heq, ← hw, sub_div]
  rw [h6, div_pow, div_le_iff₀ (by positivity)] at h5
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  calc _ ≤ θ * r ^ (k - 1) * (k * ∑ i ∈ range k, (f i - f (i + 1)) ^ 2 * w ^ 2) := by
        gcongr
        rw [← sum_mul, ← mul_assoc]
        exact h5
    _ = k * (θ * (r ^ (k - 1) * w ^ 2) * ∑ i ∈ range k, (f i - f (i + 1)) ^ 2) := by
        rw [← sum_mul]
        ring
    _ ≤ _ := by gcongr

/-! ### The transition -/

omit hH in
/-- A form that is bounded from below by a diagonal one bounds the weight outside two sites. -/
theorem weight_le [DecidableEq X] {W : X → ℝ} {κ g : ℝ} {S B : X} (hSB : S ≠ B)
    (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hWS : W S = H S S)
    (hWB : W B = H B B) (hW : ∀ x, x ≠ S → x ≠ B → max (H S S) (H B B) + g ≤ W x) {φ : X → ℝ}
    (hφ : φ ⬝ᵥ φ = 1) : H S S * φ S ^ 2 + H B B * φ B ^ 2 +
      (max (H S S) (H B B) + g) * (1 - φ S ^ 2 - φ B ^ 2) - κ ≤ φ ⬝ᵥ H *ᵥ φ := by
  refine le_trans ?_ (hform φ)
  have hB : B ∈ univ.erase S := mem_erase.2 ⟨hSB.symm, mem_univ B⟩
  have h1 : ∑ x, φ x ^ 2 = 1 := by
    rw [← hφ]
    exact sum_congr rfl fun x _ ↦ sq _
  rw [← add_sum_erase _ _ (mem_univ S), ← add_sum_erase _ _ hB] at h1
  rw [← add_sum_erase _ _ (mem_univ S), ← add_sum_erase _ _ hB, hφ, hWS, hWB, mul_one]
  have h2 : (max (H S S) (H B B) + g) * ∑ x ∈ (univ.erase S).erase B, φ x ^ 2 ≤
      ∑ x ∈ (univ.erase S).erase B, W x * φ x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hW x ?_ ?_) (sq_nonneg _)
    · exact ne_of_mem_erase (mem_of_mem_erase hx)
    · exact ne_of_mem_erase hx
  rw [show ∑ x ∈ (univ.erase S).erase B, φ x ^ 2 = 1 - φ S ^ 2 - φ B ^ 2 by linarith] at h2
  linarith

omit hH in
/-- **The evolution between two sites is that of two eigenvectors**, up to the weights of the two
sites outside them. -/
theorem norm_exp_sub_le [DecidableEq X] (hH : H.IsSymm) {E E' : ℝ} {φ φ' : X → ℝ}
    (hφ0 : φ ⬝ᵥ φ = 1) (hφ1 : φ' ⬝ᵥ φ' = 1) (horth : φ ⬝ᵥ φ' = 0) (hφE : H *ᵥ φ = E • φ)
    (heig : H *ᵥ φ' = E' • φ') (S B : X) (T : ℝ) :
    ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) B S -
        (Complex.exp (-(T * E : ℝ) * Complex.I) * (φ B * φ S : ℝ) +
          Complex.exp (-(T * E' : ℝ) * Complex.I) * (φ' B * φ' S : ℝ))‖ ≤
      ((1 - φ S ^ 2 - φ' S ^ 2) + (1 - φ B ^ 2 - φ' B ^ 2)) / 2 := by
  set A : Matrix X X ℂ := H.map Complex.ofReal with hA
  set U := NormedSpace.exp ((-T) • (Complex.I • A)) with hU
  have hUeq : NormedSpace.exp ((T : ℂ) • (-Complex.I • A)) = U := by
    rw [hU]
    congr 1
    rw [Complex.coe_smul, neg_smul, smul_neg, neg_smul]
  rw [hUeq]
  let c' : (X → ℝ) → X → ℂ := fun y z ↦ (y z : ℂ)
  have hAc : ∀ y, A *ᵥ c' y = c' (H *ᵥ y) := fun y ↦ funext fun z ↦ by
    simp only [c', hA, mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hAsymm : Aᵀ = A := by rw [hA, ← transpose_map, hH.eq]
  have hAh : A.IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [hA, map_apply, map_apply, hH.apply, Complex.star_def, Complex.conj_ofReal]
  have hUt : Uᵀ = U := by
    rw [hU, ← Matrix.exp_transpose, transpose_smul, transpose_smul, hAsymm]
  have hUu : U ∈ unitary (Matrix X X ℂ) :=
    PeriodicAverage.exp_smul_I_smul_mem_unitary hAh (-T)
  have hUv : ∀ {ε : ℝ} {y : X → ℝ}, H *ᵥ y = ε • y →
      U *ᵥ c' y = Complex.exp (-(T * ε : ℝ) * Complex.I) • c' y := fun {ε y} hy ↦
    ManyBody.exp_mulVec_of_eigenvector hAh (by
      rw [hAc, hy]
      funext z
      simp [c']) T
  have hdot : ∀ y z, c' y ⬝ᵥ c' z = ((y ⬝ᵥ z : ℝ) : ℂ) := fun y z ↦ by
    simp only [c', dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  have horthU : ∀ {ε : ℝ} {y : X → ℝ} (z : X → ℝ), H *ᵥ y = ε • y → y ⬝ᵥ z = 0 →
      c' y ⬝ᵥ U *ᵥ c' z = 0 := fun {ε y} z hy hyz ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUt, hUv hy, smul_dotProduct, hdot, hyz,
      Complex.ofReal_zero, smul_zero]
  have hnorm : ∀ y : X → ℝ, ‖toLp 2 (c' y)‖ ^ 2 = y ⬝ᵥ y := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine sum_congr rfl fun z _ ↦ ?_
    change ‖(y z : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have horth' : φ' ⬝ᵥ φ = 0 := by rw [dotProduct_comm]; exact horth
  -- the parts of the sites outside the two eigenvectors
  let ρ : X → X → ℝ := fun z ↦ Pi.single z 1 - φ z • φ - φ' z • φ'
  have ho : ∀ z, φ ⬝ᵥ ρ z = 0 ∧ φ' ⬝ᵥ ρ z = 0 := fun z ↦ by
    constructor <;>
    · simp only [ρ, dotProduct_sub, dotProduct_single, dotProduct_smul, hφ0, hφ1,
        horth, horth', smul_eq_mul]
      ring
  have hn : ∀ z, ρ z ⬝ᵥ ρ z = 1 - φ z ^ 2 - φ' z ^ 2 := fun z ↦ by
    have h1 : ρ z ⬝ᵥ ρ z = (Pi.single z 1 - φ z • φ - φ' z • φ') ⬝ᵥ ρ z := rfl
    rw [h1, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, (ho z).1, (ho z).2,
      single_dotProduct]
    simp only [ρ, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hsplit : ∀ z, c' (Pi.single z 1) =
      (φ z : ℂ) • c' φ + (φ' z : ℂ) • c' φ' + c' (ρ z) := fun z ↦ by
    funext y
    simp only [c', ρ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have hoB : c' (Pi.single B 1) ⬝ᵥ c' φ = φ B ∧ c' (Pi.single B 1) ⬝ᵥ c' φ' = φ' B := by
    rw [hdot, hdot, single_dotProduct, single_dotProduct, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  have hentry : U B S = c' (Pi.single B 1) ⬝ᵥ U *ᵥ c' (Pi.single S 1) := by
    have h1 : ∀ z : X, c' (Pi.single z 1) = Pi.single z 1 := fun z ↦ funext fun y ↦ by
      by_cases h : y = z
      · subst h; simp [c']
      · simp [c', h]
    rw [h1, h1, mulVec_single_one, single_dotProduct, one_mul]
    rfl
  have hamp : U B S - (Complex.exp (-(T * E : ℝ) * Complex.I) * (φ B * φ S : ℝ) +
      Complex.exp (-(T * E' : ℝ) * Complex.I) * (φ' B * φ' S : ℝ)) =
        c' (ρ B) ⬝ᵥ U *ᵥ c' (ρ S) := by
    have h1 : c' (Pi.single B 1) ⬝ᵥ U *ᵥ c' (ρ S) = c' (ρ B) ⬝ᵥ U *ᵥ c' (ρ S) := by
      rw [hsplit B, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
        horthU _ hφE (ho S).1, horthU _ heig (ho S).2, smul_zero, smul_zero, zero_add, zero_add]
    rw [hentry, hsplit S, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hUv hφE, hUv heig,
      dotProduct_add, dotProduct_add, h1, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, hoB.1, hoB.2]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [hamp]
  have h1 : star (c' (ρ B)) = c' (ρ B) := funext fun z ↦ Complex.conj_ofReal _
  have h2 := ManyBody.norm_star_dotProduct_le (c' (ρ B)) (U *ᵥ c' (ρ S))
  rw [h1, ManyBody.norm_toLp_mulVec_of_mem_unitary hUu] at h2
  have h3 := hnorm (ρ B)
  have h4 := hnorm (ρ S)
  rw [hn] at h3 h4
  nlinarith [sq_nonneg (‖toLp 2 (c' (ρ B))‖ - ‖toLp 2 (c' (ρ S))‖)]

omit hH in
/-- A real matrix with real eigenvectors: the transition amplitude between two sites at the time at
which the phases of two eigenvectors are opposite. -/
theorem amplitude_ge [DecidableEq X] (hH : H.IsSymm) {E E' T : ℝ} {φ φ' : X → ℝ}
    (hφ0 : φ ⬝ᵥ φ = 1) (hφ1 : φ' ⬝ᵥ φ' = 1) (horth : φ ⬝ᵥ φ' = 0) (hφE : H *ᵥ φ = E • φ)
    (heig : H *ᵥ φ' = E' • φ') {S B : X} (heq : φ S = φ B) (hT : T * (E' - E) = Real.pi) :
    2 * φ S ^ 2 - 1 + (φ' S - φ' B) ^ 2 / 2 ≤
      ‖exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) B S‖ := by
  have h1 := norm_exp_sub_le hH hφ0 hφ1 horth hφE heig S B T
  set e₀ := Complex.exp (-(T * E : ℝ) * Complex.I) with he₀
  have he₁ : Complex.exp (-(T * E' : ℝ) * Complex.I) = -e₀ := by
    have h1 : T * E' = T * E + Real.pi := by linarith
    rw [he₀, h1]
    push_cast
    rw [show -(((T : ℂ) * E) + Real.pi) * Complex.I = -((T : ℂ) * E) * Complex.I -
      Real.pi * Complex.I by ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have he₀n : ‖e₀‖ = 1 := by
    rw [he₀, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [he₁, ← heq, norm_sub_rev] at h1
  have h2 : φ S * φ S - φ' B * φ' S ≤
      ‖e₀ * (φ S * φ S : ℝ) + -e₀ * (φ' B * φ' S : ℝ)‖ := by
    rw [show e₀ * (φ S * φ S : ℝ) + -e₀ * (φ' B * φ' S : ℝ) =
      e₀ * (φ S * φ S - φ' B * φ' S : ℝ) by push_cast; ring, norm_mul, he₀n, one_mul,
      Complex.norm_real]
    exact le_abs_self _
  have h3 := (norm_sub_norm_le _ _).trans h1
  linarith

/-- **The transition between two levels in resonance.** Let the ground state of `H` have the same
weight at `S` and at `B`. Let the form of `H` be at least the diagonal form of `W` minus `κ`, where
`W` agrees with the diagonal of `H` at `S` and `B` and exceeds both by `g` elsewhere, and let
`q = (|H_SS - H_BB| / 2 + κ) / g ≤ 1 / 4`. Let `S` and `B` be the ends of a path of `k` steps with
matrix elements at most `-θ`, along which the diagonal is at most `R` above the ground energy. Then
there is a time `0 < t ≤ π k / (θ (θ / R)^{k - 1})` with

`|⟨B, e^{-itH} S⟩| ≥ 1 - 3 q`. -/
theorem exists_transition [DecidableEq X] {E θ R κ g q : ℝ} {φ : X → ℝ}
    (hφ : IsGroundState H E φ) (h0 : ∀ x, 0 < φ x) (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {k : ℕ}
    (hk : 0 < k) {p : ℕ → X} (hp : Set.InjOn p (Set.Iic k)) (hθ : 0 < θ) (hR : 0 < R)
    (hstep : ∀ i < k, H (p i) (p (i + 1)) ≤ -θ) (hdiag : ∀ i ≤ k, H (p i) (p i) - E ≤ R)
    (heq : φ (p 0) = φ (p k)) (hSB : H (p 0) (p k) = 0) {W : X → ℝ} (hg : 0 < g) (hκ : 0 ≤ κ)
    (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y)
    (hWS : W (p 0) = H (p 0) (p 0)) (hWB : W (p k) = H (p k) (p k))
    (hW : ∀ x, x ≠ p 0 → x ≠ p k → max (H (p 0) (p 0)) (H (p k) (p k)) + g ≤ W x)
    (hq : (|H (p 0) (p 0) - H (p k) (p k)| / 2 + κ) / g = q) (hq4 : q ≤ 1 / 4) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi * k / (θ * (θ / R) ^ (k - 1)) ∧
      1 - 3 * q ≤ ‖exp ((t : ℂ) • (-Complex.I • H.map Complex.ofReal)) (p k) (p 0)‖ := by
  set S := p 0 with hS
  set B := p k with hB
  have hne : S ≠ B := fun h ↦ by
    have := hp (show 0 ≤ k by omega) (show k ≤ k from le_rfl) h
    omega
  have hsum2 : ∀ y : X → ℝ, y ⬝ᵥ y = 1 → y S ^ 2 + y B ^ 2 ≤ 1 := fun y hy ↦ by
    rw [← hy, dotProduct, ← add_sum_erase _ _ (mem_univ S),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩)]
    have : 0 ≤ ∑ x ∈ (univ.erase S).erase B, y x * y x := sum_nonneg fun x _ ↦ mul_self_nonneg _
    nlinarith
  have hq0 : 0 ≤ q := by rw [← hq]; positivity
  have hqg : |H S S - H B B| / 2 + κ = q * g := by rw [← hq]; field_simp
  have hmaxmin : max (H S S) (H B B) = (H S S + H B B) / 2 + |H S S - H B B| / 2 := by
    rcases le_total (H S S) (H B B) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  -- the trial vector orthogonal to the ground state
  set v : X → ℝ := Pi.single S 1 - Pi.single B 1 with hv
  have hφv : φ ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_single, dotProduct_single, heq]
    ring
  have hvv : v ⬝ᵥ v = 2 := by
    rw [hv, sub_dotProduct, single_dotProduct, single_dotProduct]
    simp [hne, hne.symm]
    norm_num
  have hvH : v ⬝ᵥ H *ᵥ v = H S S + H B B := by
    have h1 : H B S = 0 := by rw [hH.apply]; exact hSB
    rw [hv, mulVec_sub, mulVec_single_one, mulVec_single_one, sub_dotProduct, single_dotProduct,
      single_dotProduct]
    simp [Matrix.col_apply, hSB, h1]
  obtain ⟨E', φ', hEE, hφ1, horth, heig, hmin⟩ := exists_next_eigenvector hH hφ
    ⟨(√2)⁻¹ • v, by
      rw [smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt zero_le_two]
      norm_num, by rw [dotProduct_smul, hφv, smul_zero]⟩
  have hE' : E' ≤ (H S S + H B B) / 2 := by
    have := hmin v hφv
    rw [hvv, hvH] at this
    linarith
  have hE : E ≤ (H S S + H B B) / 2 := hEE.trans hE'
  -- the weights outside `S` and `B`
  have hweight : ∀ {ε : ℝ} {y : X → ℝ}, y ⬝ᵥ y = 1 → H *ᵥ y = ε • y → ε ≤ (H S S + H B B) / 2 →
      1 - y S ^ 2 - y B ^ 2 ≤ q := fun {ε y} hy hyε hε ↦ by
    have h1 := weight_le hne hform hWS hWB hW hy
    rw [hyε, dotProduct_smul, hy, smul_eq_mul, mul_one, hmaxmin] at h1
    have h2 := hsum2 y hy
    have h3 := le_abs_self (H S S - H B B)
    have h4 := neg_abs_le (H S S - H B B)
    have h5 : ((H S S + H B B) / 2 - |H S S - H B B| / 2) * (y S ^ 2 + y B ^ 2) ≤
        H S S * y S ^ 2 + H B B * y B ^ 2 := by
      nlinarith [sq_nonneg (y S), sq_nonneg (y B)]
    have h6 : 0 ≤ |H S S - H B B| := abs_nonneg _
    have h7 : g * (1 - y S ^ 2 - y B ^ 2) ≤ q * g := by nlinarith
    nlinarith
  have hw := hweight hφ.normalized hφ.eigen hE
  have hw' := hweight hφ1 heig hE'
  -- the next eigenvector is almost antisymmetric
  set x := φ S with hx
  set s := φ' S with hs
  set b := φ' B with hb
  have hx0 : 0 < x := h0 _
  rw [← heq] at hw
  have hdiff : (1 - 2 * q) * 2 ≤ (s - b) ^ 2 := by
    have h1 : x * (s + b) = -∑ z ∈ (univ.erase S).erase B, φ z * φ' z := by
      have h2 := horth
      rw [dotProduct, ← add_sum_erase _ _ (mem_univ S),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩), ← heq] at h2
      linarith
    have h3 : (x * (s + b)) ^ 2 ≤ (1 - x ^ 2 - x ^ 2) * (1 - s ^ 2 - b ^ 2) := by
      rw [h1, neg_sq]
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
      have h4 : ∀ y : X → ℝ, y ⬝ᵥ y = 1 →
          ∑ z ∈ (univ.erase S).erase B, y z ^ 2 = 1 - y S ^ 2 - y B ^ 2 := fun y hy ↦ by
        rw [← hy, dotProduct, ← add_sum_erase _ _ (mem_univ S),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩)]
        simp only [sq]
        ring
      rw [h4 φ hφ.normalized, h4 φ' hφ1, ← heq]
    have h5 := hsum2 φ' hφ1
    have h6 := hsum2 φ hφ.normalized
    rw [← heq] at h6
    have h7 : x ^ 2 * (s + b) ^ 2 ≤ q * q := by
      calc _ = (x * (s + b)) ^ 2 := by ring
        _ ≤ _ := h3.trans (mul_le_mul hw hw' (by linarith) hq0)
    have h8 : (3 / 8) * (s + b) ^ 2 ≤ q * q := le_trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) h7
    nlinarith
  -- the splitting and the time
  have hsplit := splitting_ge hH hφ h0 hneg heig hφ1 hk hp hθ hR hstep hdiag heq
  set c := θ * (θ / R) ^ (k - 1) with hc
  have hc0 : 0 < c := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsp : c ≤ k * (E' - E) := by
    refine le_trans ?_ hsplit
    change c ≤ c * (s - b) ^ 2
    exact le_mul_of_one_le_right hc0.le (by linarith)
  have hgap : 0 < E' - E := pos_of_mul_pos_right (hc0.trans_le hsp) hk0.le
  refine ⟨Real.pi / (E' - E), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hgap hc0]
    have := mul_le_mul_of_nonneg_left hsp Real.pi_pos.le
    linarith
  have hamp := amplitude_ge hH hφ.normalized hφ1 horth hφ.eigen heig heq
    (T := Real.pi / (E' - E)) (div_mul_cancel₀ _ hgap.ne')
  change 2 * x ^ 2 - 1 + (s - b) ^ 2 / 2 ≤ _ at hamp
  linarith

end TwoLevel

end LGT
