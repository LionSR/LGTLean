/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestOriented
import LGTLean.Examples.GlueballWeight

/-!
# The minimum of the SU(N) glueball energy for N ≥ 4

For the uniform coupling in the dispersion problem of `mission.yaml`,
the preferred polarization of the quadratic matrix gives an exact
rest eigenvector of the isolated band. The error in the expansion
of a hopping amplitude decays exponentially with the separation.
Applied to squared differences, it is smaller than the second order
lower bound even at the smallest nonzero momentum of a large torus.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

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

/-- The second order estimate in the translating basis. The
commutator from the change of basis is zero in these colours. -/
theorem IsLinkBasis.IsCovariantBand.hopping_oriented (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 4 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) (i j : (Fin D → ZMod L) × Directions D × Bool) :
    ‖t i j - (if i = j then ((E 0 + 4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ) else 0) -
        glueballMatrix N a (fun _ ↦ -(x : ℂ)) ((i.1, i.2.1), i.2.2)
          ((j.1, j.2.1), j.2.2)‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  let f : (Fin D → ZMod L) × Directions D × Bool ≃ PlaquetteIndex L D × Bool :=
    (Equiv.prodAssoc _ _ _).symm
  obtain ⟨V, hV⟩ := h.second_order_commutator 0 (fun r s ↦
    (hb.firstForm_eq_zero hN (by omega) (fun _ ↦ -(x : ℂ)) (f r) (f s)).symm)
  have he := hb.secondForm_eq_glueballForm hT fundamentalCasimir_pos hN (by omega)
    (fun _ ↦ -(x : ℂ)) (f i) (f j) ha
  have h1 := hV i j
  simp only [zero_mul, mul_zero, sub_zero, Matrix.zero_apply] at h1
  change ‖t i j - _ - glueballForm N a (fun _ ↦ -(x : ℂ)) (f i) (f j)‖ ≤ _
  rw [← he]
  by_cases hij : i = j
  · simp only [ite_eq_left hij] at h1 ⊢
    exact h1
  · simp only [ite_eq_right hij] at h1 ⊢
    exact h1

private theorem IsLinkBasis.IsCovariantBand.weight_error (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 4 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) (z : Fin D → ZMod L) (i j : Directions D × Bool)
    (hne : (z, i) ≠ (0, j)) :
    |(signedMatrix (fun r ↦ lightSign N D r.2.2) t (z, i) (0, j)).re +
      x ^ 2 / a * glueballWeight N z i j| ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) := by
  have hh := h.hopping_oriented hT hN hL ha (z, i) (0, j)
  rw [ite_eq_right hne, sub_zero, SimpleGraph.dist_comm, ← one_div_mul_eq_div (4 : ℝ)] at hh
  have hh' := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at hh'
  rw [signedMatrix_apply, Complex.re_ofReal_mul, glueballWeight_scale, ← sub_eq_add_neg,
    ← mul_sub, abs_mul, abs_mul, abs_lightSign, abs_lightSign, one_mul, one_mul]
  exact hh'

private theorem IsLinkBasis.IsCovariantBand.form_lower_oriented (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hsm : 4 * orientedNeighbourConstant D * (tailConstant D + 1) * (K * (θ ^ 3 / a ^ 2)) ≤
      x ^ 2 / a * glueballCoercivity N D)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (v : Directions D × Bool → ℂ) :
    (x ^ 2 / a * glueballCoercivity N D) / (4 * orientedNeighbourConstant D) *
        ((∑ μ, (1 - Real.cos (k μ))) * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2) ≤
      -(1 / 2) * ∑ z, ∑ i, ∑ j, (signedMatrix (fun r ↦ lightSign N D r.2.2) t (z, i) (0, j)).re *
        ‖v i - χ (-z) * v j‖ ^ 2 := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have hc := glueballCoercivity_pos hN hD
  have hs : 0 ≤ ∑ μ, (1 - Real.cos (k μ)) :=
    Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  refine oriented_form_lower (by positivity) (one_le_orientedNeighbourConstant D) (by positivity)
    (by positivity) hsm (oriented_neighbour_le hk v) (oriented_tail_le hk v) ?_
  have hw := glueballWeight_lower (χ := fun z ↦ χ (-z)) hN hD (by omega)
    (by simp) (fun _ ↦ AddChar.norm_apply _ _) v
  rw [mul_assoc (x ^ 2 / a)]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases he : (z, i) = (0, j)
  · have hz : z = 0 := congrArg Prod.fst he
    have hi : i = j := congrArg Prod.snd he
    simp [hz, hi]
  have h1 := (abs_le.1 (h.weight_error hT hN hL ha z i j he)).2
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v i - χ (-z) * v j‖)
  linarith only [h2]

/-- **The least glueball energy on the torus is attained at zero momentum
relative to the vacuum.**
In the translating basis the internal state at rest has amplitude
`1` on one orientation and `bandSign (lightParity N D)` on the other.
Conjugating by these signs gives an eigenvector with constant
components. The lower estimate holds for every vector. For `x ≠ 0`
it includes a strict penalty for variation of the components. -/
theorem IsLinkBasis.IsCovariantBand.exists_form_bounds_oriented (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hsm : 4 * orientedNeighbourConstant D * (tailConstant D + 1) * (K * (θ ^ 3 / a ^ 2)) ≤
      x ^ 2 / a * glueballCoercivity N D) (hsm' : K * (θ ^ 3 / a ^ 2) ≤ x ^ 2 / a) :
    let s := fun i : Directions D × Bool ↦ lightSign N D i.2
    let c₁ := (x ^ 2 / a * glueballCoercivity N D) / (4 * orientedNeighbourConstant D)
    let c₂ := x ^ 2 / a * (2 * tailConstant D)
    ∃ e : ℝ, signedMatrix s (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) =
        (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
          (e + c₁ * ∑ μ, (1 - Real.cos (k μ))) (e + c₂ * ∑ μ, (1 - Real.cos (k μ))) c₁ := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hs : lightSign N D false ≠ lightSign N D true → D = 2 := by
    contrapose!
    intro hd
    simp [lightSign, lightParity, hd, bandSign]
  refine h.signed_form_bounds hT (lightSign_mul_self N D) hs
    (fun {_ _} hk v ↦ h.form_lower_oriented hT hN hD hL ha hθ hK hsm hk v) ?_
  intro χ k hk
  refine oriented_form_upper (by positivity) hsm' (fun z hz i j ↦ ?_) hk
  have h₁ := (abs_le.1 (h.weight_error hT hN hL ha z i j
    (fun he ↦ hz (congrArg Prod.fst he)))).1
  have h₂ := mul_le_mul_of_nonneg_left (glueballWeight_upper hN (by omega) hz i j)
    (by positivity : 0 ≤ x ^ 2 / a)
  linarith only [h₁, h₂]

end LGT.YangMills
