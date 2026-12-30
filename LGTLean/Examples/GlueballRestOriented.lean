/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestMinimum
import LGTLean.Models.YangMills.OrientedBandSymmetry
import LGTLean.Gauge.Lattices.HypercubicInternal
import LGTLean.Reduction.BlochSign
import LGTLean.Net.RayleighBounds

/-!
# Rest energy and polarization in an oriented band

A rotation can carry any coordinate plane to any other plane, and
charge conjugation reverses the orientation of a square. Thus the
constant vector is an eigenvector at rest. In two dimensions the two
orientations are the only internal indices, so the same argument
applies after changing the sign of one orientation.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

/-- The constant in the inequality for the two orientations. -/
def orientedNeighbourConstant (D : ℕ) : ℝ :=
  let m : ℝ := Fintype.card (Directions D × Bool)
  (1 + m + m ^ 2) * neighbourConstant D

theorem one_le_orientedNeighbourConstant (D : ℕ) : 1 ≤ orientedNeighbourConstant D := by
  unfold orientedNeighbourConstant
  dsimp only
  exact one_le_mul_of_one_le_of_one_le
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    (one_le_neighbourConstant D)

theorem oriented_neighbour_le [Fact (1 < L)]
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : Directions D × Bool → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
      orientedNeighbourConstant D * internalNeighbourForm (fun z ↦ χ (-z)) v := by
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

theorem oriented_tail_le [Fact (1 < L)]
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

theorem oriented_form_lower {S P R H w C T M : ℝ} (hw : 0 ≤ w) (hc : 1 ≤ C)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hsm : 4 * C * (T + 1) * M ≤ w) (hP : S ≤ C * P)
    (hR : R ≤ 2 * T * S) (hH : w * P ≤ -H + M * R) :
    w / (4 * C) * S ≤ -(1 / 2) * H := by
  have hc' : 0 < C := by linarith
  have h1 := mul_le_mul_of_nonneg_left hP hw
  have h2 := mul_le_mul_of_nonneg_left hH hc'.le
  have h3 := mul_le_mul_of_nonneg_left hR (mul_nonneg hc'.le hM)
  have h4 := mul_le_mul_of_nonneg_right hsm hS
  have h5 : 0 ≤ C * M * S := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem oriented_form_upper [Fact (1 < L)]
    {A : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {w M : ℝ} (hw : 0 ≤ w) (hsm : M ≤ w)
    (hu : ∀ z, z ≠ 0 → ∀ i j, -(A (z, i) (0, j)).re ≤
      (w + M) * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)))
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) :
    -(1 / 2) * ∑ z, ∑ i, ∑ j, (A (z, i) (0, j)).re * ‖1 - χ (-z) * 1‖ ^ 2 ≤
      w * (2 * tailConstant D) * (∑ μ, (1 - Real.cos (k μ))) *
        Fintype.card (Directions D × Bool) := by
  have h1 := oriented_tail_le hk (fun _ ↦ 1)
  have h2 : (∑ _ : Directions D × Bool, ‖(1 : ℂ)‖ ^ 2) =
      Fintype.card (Directions D × Bool) := by simp
  have h3 : (∑ _ : Directions D × Bool, ∑ _ : Directions D × Bool, ‖(1 : ℂ) - 1‖ ^ 2) = 0 := by
    simp
  rw [h2, h3, add_zero] at h1
  rw [mul_assoc (w * _), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hw)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hz : z = 0
  · simp [hz]
  have h4 := hu z hz i j
  rw [← mul_assoc, ← mul_assoc w]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hsm
    (Real.exp_pos (-(1 / 4 * ((hypercubicNeighbours L D).dist 0 z : ℝ)))).le]

/-- Reverse the orientation in the indices of the translating basis. -/
def reverseOrientation (L D : ℕ) :
    Equiv.Perm ((Fin D → ZMod L) × Directions D × Bool) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)

omit [NeZero L] in
theorem reverseOrientation_involutive : Function.Involutive (reverseOrientation L D) := by
  rintro ⟨z, q, s⟩
  cases s <;> rfl

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}
    {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- Charge conjugation reverses the orientation of every plaquette. -/
theorem IsLinkBasis.IsCovariantBand.reverse_matrix_oriented (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (i j : (Fin D → ZMod L) × Directions D × Bool) :
    t (reverseOrientation L D i) (reverseOrientation L D j) = t i j := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨C, hC⟩ := hb.exists_isFieldConjugation (θ := specialUnitaryConj (Fin N))
    specialUnitaryHom_injective (hypercubicTorus L D) continuous_specialUnitaryConj
    surjective_specialUnitaryConj
  have hs := hC.isEnergySymmetry continuous_specialUnitaryConj surjective_specialUnitaryConj
    isDualHom_specialUnitaryConj hT a (β := fun _ : PlaquetteIndex L D ↦ -(x : ℂ)) (by simp)
  obtain ⟨_, -, -, -, ht⟩ := h.symmetry C (reverseOrientation L D) hs fun k w ↦
    hC.loopOperator continuous_specialUnitaryConj surjective_specialUnitaryConj
      isDualHom_specialUnitaryConj (k.1, k.2.1) k.2.2 w
  exact ht i j

private theorem IsLinkBasis.IsCovariantBand.transitive_oriented (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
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
    (h.reverse_matrix_oriented hT (π p) (π q)).trans (ht p q)⟩

private theorem IsLinkBasis.IsCovariantBand.transitive_signed (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    {s : Bool → ℝ} (hs : ∀ b, s b * s b = 1) (hs' : s false ≠ s true → D = 2)
    (i j : Directions D × Bool) :
    let A := signedMatrix (fun r ↦ s r.2.2) t
    ∃ π : Equiv.Perm ((Fin D → ZMod L) × Directions D × Bool),
      π (0, i) = (0, j) ∧ ∀ p q, A (π p) (π q) = A p q := by
  intro A
  by_cases he : s false = s true
  · have hh (b c : Bool) : s b * s c = 1 := by
      cases b <;> cases c <;> simp only [he, hs]
    have hA : A = t := by
      ext i j
      simp [A, signedMatrix_apply, hh]
    rw [hA]
    exact h.transitive_oriented hT i j
  have hd := hs' he
  subst D
  have hu : ∀ p q : Directions 2, p = q := by decide
  obtain ⟨i, b⟩ := i
  obtain ⟨j, c⟩ := j
  have hij := hu i j
  subst j
  rcases eq_or_ne b c with rfl | hbc
  · exact ⟨Equiv.refl _, rfl, fun _ _ ↦ rfl⟩
  have hh (b c : Bool) : s (!b) * s (!c) = s b * s c := by
    cases b <;> cases c <;> simp [hs, mul_comm]
  have hc : (!b) = c := by cases b <;> cases c <;> simp_all only [ne_eq, not_true_eq_false,
    Bool.not_true, Bool.not_false]
  refine ⟨reverseOrientation L 2, Prod.ext rfl (Prod.ext rfl hc), fun p q ↦ ?_⟩
  dsimp only [A]
  rw [signedMatrix_apply, signedMatrix_apply, h.reverse_matrix_oriented hT]
  exact congrArg (fun y : ℝ ↦ (y : ℂ) * t p q) (hh p.2.2 q.2.2)

/-- The estimates on the Dirichlet form imply the Bloch comparisons
in the basis with the chosen signs. -/
theorem IsLinkBasis.IsCovariantBand.signed_form_bounds (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    {s : Bool → ℝ} (hs : ∀ b, s b * s b = 1) (hs' : s false ≠ s true → D = 2)
    {c₁ c₂ : ℝ}
    (hl : ∀ {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ},
      (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
      ∀ v : Directions D × Bool → ℂ,
        c₁ * ((∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 +
          ∑ i, ∑ j, ‖v i - v j‖ ^ 2) ≤
        -(1 / 2) * ∑ z, ∑ i, ∑ j, (signedMatrix (fun r ↦ s r.2.2) t (z, i) (0, j)).re *
          ‖v i - χ (-z) * v j‖ ^ 2)
    (hu : ∀ {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ},
      (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
        -(1 / 2) * ∑ z, ∑ i, ∑ j, (signedMatrix (fun r ↦ s r.2.2) t (z, i) (0, j)).re *
          ‖1 - χ (-z) * 1‖ ^ 2 ≤
        c₂ * (∑ μ, (1 - Real.cos (k μ))) * Fintype.card (Directions D × Bool)) :
    ∃ e : ℝ, signedMatrix (fun i ↦ s i.2) (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) =
        (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        HasRayleighBounds (signedMatrix (fun i ↦ s i.2) (blochMatrix t fun μ ↦ k μ))
          (e + c₁ * ∑ μ, (1 - Real.cos (k μ))) (e + c₂ * ∑ μ, (1 - Real.cos (k μ))) c₁ := by
  classical
  have hre := h.im_eq_zero_oriented continuous_specialUnitaryConj surjective_specialUnitaryConj
    specialUnitaryConj_specialUnitaryConj isDualHom_specialUnitaryConj specialUnitaryHom_injective
    hT (by simp)
  have he := exists_bloch_sum_eq (isHermitian_signedMatrix (fun r ↦ s r.2.2) h.isHermitian)
    (fun v i q j r ↦ by simp only [signedMatrix_apply, h.shift_matrix])
    (h.transitive_signed hT hs hs')
  obtain ⟨e, h0, H⟩ := exists_bloch_form_eq (fun i j ↦ by
    rw [signedMatrix_apply, Complex.im_ofReal_mul, hre, mul_zero]) he
  simp_rw [← blochMatrix_signedMatrix]
  refine ⟨e, h0, fun k ⟨χ, hk⟩ ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · rw [H χ k hk v]
    linarith only [hl hk v]
  · have H' := H χ k hk (fun _ ↦ 1)
    simp only [map_one, one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ] at H'
    rw [H']
    have h1 := hu hk
    simp only [mul_one] at h1
    linarith only [h1]

end LGT.YangMills
