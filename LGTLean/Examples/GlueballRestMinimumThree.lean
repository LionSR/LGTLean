/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestMinimum
import LGTLean.Examples.GlueballHoppingThree
import LGTLean.Models.YangMills.OrientedBandSymmetry
import LGTLean.Gauge.Lattices.HypercubicInternal

/-!
# The minimum of the SU(3) glueball energy on the torus

With coefficient `-x` on all plaquettes the state with equal components at zero
momentum is an exact eigenstate in the translating basis. The quadratic hopping
between neighbours has both signs of orientation available, with weights at least
`x² / (144 a)`. On a single square the two orientations are already coupled at
order `x`. These terms control the quadratic form of the higher orders by the
exponential bound on their coefficients.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

/-- The constant in the inequality for the two orientations. -/
def neighbourConstantThree (D : ℕ) : ℝ :=
  let m : ℝ := Fintype.card (Directions D × Bool)
  (1 + m + m ^ 2) * neighbourConstant D

theorem one_le_neighbourConstantThree (D : ℕ) : 1 ≤ neighbourConstantThree D := by
  unfold neighbourConstantThree
  dsimp only
  exact one_le_mul_of_one_le_of_one_le
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    (one_le_neighbourConstant D)

omit [NeZero L] in
private theorem sharedCorrection_bounds {i j : PlaquetteIndex L D × Bool} (hL : 3 ≤ L)
    (hne : i.1 ≠ j.1)
    (h : ¬Disjoint (hypercubicSquares L D i.1).2.links (hypercubicSquares L D j.1).2.links) :
    1 / 144 ≤ sharedCorrection i j ∧ sharedCorrection i j ≤ 1 / 2 := by
  have hc := card_inter_links_eq hL i.1 j.1
  rw [ite_eq_right (Ne.symm hne), ite_eq_right (fun k ↦ h k.symm)] at hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hc
  rw [sharedCorrection_eq_sum, he, Finset.sum_singleton]
  split_ifs <;> norm_num

open Classical in
private theorem oriented_hopping_bounds [Fact (1 < L)] (hL : 3 ≤ L) {a x : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a) (z : Fin D → ZMod L) (i j : Directions D × Bool)
    (hne : (z, i) ≠ (0, j)) :
    let w := -(glueballMatrixThree a (fun _ ↦ -(x : ℂ)) ((z, i.1), i.2) ((0, j.1), j.2)).re
    (if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then x ^ 2 / a / 144 else 0) ≤ w ∧
    (z ≠ 0 → w ≤ (x ^ 2 / a) *
      Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z))) := by
  have hij : ((z, i.1), i.2) ≠ (((0, j.1), j.2) : PlaquetteIndex L D × Bool) :=
    fun h ↦ hne (congrArg (Equiv.prodAssoc _ _ _) h)
  rw [glueballMatrixThree_const_neg hL, ite_eq_right hij, Complex.ofReal_re]
  dsimp only
  have hw : 0 ≤ x ^ 2 / a := by positivity
  by_cases hp : (z, i.1) = (0, j.1)
  · rw [ite_eq_left hp, ite_eq_left (Or.inl hp)]
    exact ⟨by linarith [(show x ^ 2 / a ≤ x from (div_le_iff₀ ha).2 (by nlinarith))],
      fun hz ↦ (hz (congrArg Prod.fst hp)).elim⟩
  rw [ite_eq_right hp, neg_mul, neg_neg]
  by_cases h : IsNeighbour z i.1 j.1
  · rw [ite_eq_left (Or.inr h)]
    obtain ⟨h1, h2⟩ := sharedCorrection_bounds (i := ((z, i.1), i.2))
      (j := ((0, j.1), j.2)) hL hp h.2
    refine ⟨by linarith [mul_le_mul_of_nonneg_right h1 hw], fun _ ↦ ?_⟩
    rw [mul_comm (x ^ 2 / a)]
    refine mul_le_mul_of_nonneg_right (h2.trans ?_) hw
    have h3 : ((hypercubicNeighbours L D).dist 0 z : ℝ) ≤ 2 := by exact_mod_cast h.dist_le
    linarith [Real.add_one_le_exp (-(1 / 4 * ((hypercubicNeighbours L D).dist 0 z : ℝ)))]
  · have hd : Disjoint (hypercubicSquares L D (z, i.1)).2.links
        (hypercubicSquares L D (0, j.1)).2.links := by
      by_contra hd
      exact h ⟨hp, hd⟩
    rw [ite_eq_right (not_or_intro hp h), sharedCorrection_eq_sum,
      Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.sum_empty, zero_mul]
    exact ⟨le_rfl, fun _ ↦ by positivity⟩

private theorem oriented_neighbour_le [Fact (1 < L)]
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : Directions D × Bool → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
      neighbourConstantThree D * internalNeighbourForm (fun z ↦ χ (-z)) v := by
  have hs : 0 ≤ ∑ μ, (1 - Real.cos (k μ)) :=
    Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  have hc := one_le_neighbourConstant D
  refine (sum_le_internalNeighbourForm (χ := fun z ↦ χ (-z)) (by simp) hs hc ?_ v).trans ?_
  · intro w
    refine (sum_le_neighbourForm (χ := fun z ↦ χ (-z)) (k := k) (by simp)
      (fun z ↦ AddChar.norm_apply _ _) (fun μ ↦ ?_) w).trans ?_
    · rw [AddChar.map_neg_eq_conj, hk, Complex.conj_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (neighbourForm_nonneg _ _)
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤
      neighbourConstant D)) (internalNeighbourForm_nonneg _ _)
    linarith

private theorem oriented_tail_le [Fact (1 < L)]
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : Directions D × Bool → ℂ) :
    ∑ z, ∑ i, ∑ j, Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) *
        ‖v i - χ (-z) * v j‖ ^ 2 ≤ 2 * tailConstant D *
      ((∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2) := by
  have hs : 0 ≤ ∑ μ, (1 - Real.cos (k μ)) :=
    Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  refine (sum_exp_mul_norm_sub_sq_le hk (c := 1 / 4) (by norm_num) v).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Fintype.card_prod, Fintype.card_bool, tailConstant]
  push_cast
  linarith [show 0 ≤ distanceSum D (1 / 4) from tsum_nonneg fun _ ↦ by positivity]

private theorem lower_form_three {S P R H w C T M : ℝ} (hw : 0 ≤ w) (hc : 1 ≤ C)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hsm : 576 * C * (T + 1) * M ≤ w) (hP : S ≤ C * P)
    (hR : R ≤ 2 * T * S) (hH : w / 144 * P ≤ -H + M * R) :
    w / (576 * C) * S ≤ -(1 / 2) * H := by
  have hc' : 0 < C := by linarith
  have h1 := mul_le_mul_of_nonneg_left hP hw
  have h2 := mul_le_mul_of_nonneg_left hH hc'.le
  have h3 := mul_le_mul_of_nonneg_left hR (mul_nonneg hc'.le hM)
  have h4 := mul_le_mul_of_nonneg_right hsm hS
  have h5 : 0 ≤ C * M * S := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin 3))}
    {a x K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

private theorem IsLinkBasis.IsCovariantBand.transitive_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (i j : Directions D × Bool) :
    ∃ π : Equiv.Perm ((Fin D → ZMod L) × Directions D × Bool),
      π (0, i) = (0, j) ∧ ∀ p q, t (π p) (π q) = t p q := by
  obtain ⟨σ, hσ⟩ := exists_axisPair_eq i.1 j.1
  obtain ⟨π, hπ, ht⟩ := h.exists_oriented_axis_matrix (by simp) σ
  have hp : ((π (0, i)).1, (π (0, i)).2.1) = (0, j.1) :=
    (hπ (0, i)).trans (Prod.ext rfl hσ)
  have hz : (π (0, i)).1 = 0 := congrArg Prod.fst hp
  have hq : (π (0, i)).2.1 = j.1 := congrArg Prod.snd hp
  by_cases hr : (π (0, i)).2.2 = j.2
  · exact ⟨π, Prod.ext hz (Prod.ext hq hr), ht⟩
  have hr' : (!(π (0, i)).2.2) = j.2 := by
    revert hr
    cases (π (0, i)).2.2 <;> cases j.2 <;> simp
  exact ⟨π.trans (reverseOrientation L D), Prod.ext hz (Prod.ext hq hr'), fun p q ↦
    (h.reverse_matrix_three hT (π p) (π q)).trans (ht p q)⟩

open Classical in
private theorem IsLinkBasis.IsCovariantBand.hopping_bounds_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (z : Fin D → ZMod L) (i j : Directions D × Bool) (hne : (z, i) ≠ (0, j)) :
    let w := Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z))
    (if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then x ^ 2 / a / 144 else 0) ≤
        -(t (z, i) (0, j)).re + K * (x ^ 3 / a ^ 2) * w ∧
      (z ≠ 0 → -(t (z, i) (0, j)).re ≤ (x ^ 2 / a + K * (x ^ 3 / a ^ 2)) * w) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hh := h.hopping_three hT hL ha (z, i) (0, j)
  rw [ite_eq_right hne, sub_zero, SimpleGraph.dist_comm, ← one_div_mul_eq_div (4 : ℝ)] at hh
  have hh' := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at hh'
  obtain ⟨h1, h2⟩ := oriented_hopping_bounds (by omega) ha hx hxa z i j hne
  dsimp only at h1 h2 ⊢
  constructor
  · exact h1.trans (by linarith [(abs_le.1 hh').2])
  · intro hz
    linarith [h2 hz, (abs_le.1 hh').1]

private theorem IsLinkBasis.IsCovariantBand.form_lower_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (hK : 0 ≤ K)
    (hsm : 576 * neighbourConstantThree D * (tailConstant D + 1) * (K * (x ^ 3 / a ^ 2)) ≤
      x ^ 2 / a)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : Directions D × Bool → ℂ) :
    (x ^ 2 / a) / (576 * neighbourConstantThree D) *
        ((∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2) ≤
      -(1 / 2) * ∑ z, ∑ i, ∑ j, (t (z, i) (0, j)).re * ‖v i - χ (-z) * v j‖ ^ 2 := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have hs : 0 ≤ ∑ μ, (1 - Real.cos (k μ)) :=
    Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  refine lower_form_three (by positivity) (one_le_neighbourConstantThree D) (by positivity)
    (by positivity) hsm (oriented_neighbour_le hk v) (oriented_tail_le hk v) ?_
  rw [internalNeighbourForm]
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases he : (z, i) = (0, j)
  · have hz : z = 0 := congrArg Prod.fst he
    have hi : i = j := congrArg Prod.snd he
    simp [hz, hi]
  have h1 := (h.hopping_bounds_three hT hL ha hx hxa z i j he).1
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v i - χ (-z) * v j‖)
  rw [add_mul, neg_mul, mul_assoc (K * _)] at h2
  split_ifs at h2 ⊢ <;> simpa only [zero_mul, mul_zero] using h2

private theorem IsLinkBasis.IsCovariantBand.form_upper_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hsm : K * (x ^ 3 / a ^ 2) ≤ x ^ 2 / a)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) :
    -(1 / 2) * ∑ z, ∑ i, ∑ j, (t (z, i) (0, j)).re * ‖1 - χ (-z) * 1‖ ^ 2 ≤
      (x ^ 2 / a) * (2 * tailConstant D) * (∑ μ, (1 - Real.cos (k μ))) *
        Fintype.card (Directions D × Bool) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 := oriented_tail_le hk (fun _ ↦ 1)
  have h2 : (∑ _ : Directions D × Bool, ‖(1 : ℂ)‖ ^ 2) =
      Fintype.card (Directions D × Bool) := by simp
  have h3 : (∑ _ : Directions D × Bool, ∑ _ : Directions D × Bool, ‖(1 : ℂ) - 1‖ ^ 2) = 0 := by
    simp
  rw [h2, h3, add_zero] at h1
  rw [mul_assoc (x ^ 2 / a * _), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ x ^ 2 / a))
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hz : z = 0
  · simp [hz]
  have h4 := (h.hopping_bounds_three hT hL ha hx hxa z i j
    (fun he ↦ hz (congrArg Prod.fst he))).2 hz
  rw [← mul_assoc, ← mul_assoc (x ^ 2 / a)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hsm
    (Real.exp_pos (-(1 / 4 * ((hypercubicNeighbours L D).dist 0 z : ℝ)))).le]

/-- **The SU(3) glueball energy has its minimum at zero momentum.** On a torus, for a uniform
coefficient `-x` with `x/a` sufficiently small, the constant vector is an eigenvector at rest.
At each momentum the increase of the Rayleigh quotient is bounded below by the sum of a
kinetic term and a multiple of the variance over planes and orientations. The constant trial
vector gives the reverse bound for the lowest energy, up to a dimension dependent factor. -/
theorem IsLinkBasis.IsCovariantBand.exists_form_bounds_three (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (hK : 0 ≤ K)
    (hsm : 576 * neighbourConstantThree D * (tailConstant D + 1) * (K * (x ^ 3 / a ^ 2)) ≤
      x ^ 2 / a) :
    ∃ e : ℝ, (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        (∀ v : Directions D × Bool → ℂ,
          (e + x ^ 2 / a / (576 * neighbourConstantThree D) * ∑ μ, (1 - Real.cos (k μ))) *
            (∑ i, ‖v i‖ ^ 2) +
              x ^ 2 / a / (576 * neighbourConstantThree D) * ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
            (∑ i, starRingEnd ℂ (v i) * (blochMatrix t (fun μ ↦ k μ) *ᵥ v) i).re) ∧
        (∑ i, (blochMatrix t (fun μ ↦ k μ) *ᵥ fun _ ↦ 1) i).re ≤
          (e + x ^ 2 / a * (2 * tailConstant D) * ∑ μ, (1 - Real.cos (k μ))) *
            Fintype.card (Directions D × Bool) := by
  classical
  have hre := h.im_eq_zero_oriented continuous_specialUnitaryConj surjective_specialUnitaryConj
    specialUnitaryConj_specialUnitaryConj isDualHom_specialUnitaryConj specialUnitaryHom_injective
    hT (by simp)
  have hs := exists_bloch_sum_eq h.isHermitian h.shift_matrix (h.transitive_three hT)
  obtain ⟨e, he, H⟩ := exists_bloch_form_eq hre hs
  refine ⟨e, he, fun k ⟨χ, hk⟩ ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · rw [H χ k hk v]
    linarith only [h.form_lower_three hT hL ha hx hxa hK hsm hk v]
  · have hc : 1 ≤ 576 * neighbourConstantThree D * (tailConstant D + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_neighbourConstantThree D))
        (le_add_of_nonneg_left (tailConstant_nonneg D))
    have hsm' : K * (x ^ 3 / a ^ 2) ≤ x ^ 2 / a :=
      (le_mul_of_one_le_left (by positivity) hc).trans hsm
    have H' := H χ k hk (fun _ ↦ 1)
    simp only [map_one, one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ] at H'
    rw [H']
    have h1 := h.form_upper_three hT hL ha hx hxa hsm' hk
    simp only [mul_one] at h1
    linarith only [h1]

end LGT.YangMills
