/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballGapThree
import LGTLean.Examples.GlueballRestMinimumThree
import LGTLean.Examples.GlueballRestForm
import LGTLean.Models.YangMills.GlueballTorusMass

/-!
# Comparing the two calculations of the first mass

The quadratic matrix gives the least energy through second order,
whereas the translating basis locates its momentum. The two bases need
not agree. Isolation of the band identifies their least excitation
energies on the same physical Hilbert space.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Comparison

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    T b ev o (fundamentalCasimir (Fin N))}
  {L D : ℕ} [NeZero L]
  {a x θ K g K' g' : ℝ} {m n : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
    ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {Ψ' : Fin (n + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E' : Fin (n + 1) → ℝ}
  {Φ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t' : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

/-- The expansion through second order of the mass in a band
with two orientations per square. The three-colour formula uses
the sign `x > 0`. -/
def orientedMass (N D : ℕ) (a x : ℝ) : ℝ :=
  if N = 3 then massThree D a x else massSecond N D a x

/-- Coefficient of the lower estimate in the momentum variable,
including the factor `x² / a`. -/
def orientedLower (N D : ℕ) (a x : ℝ) : ℝ :=
  if N = 3 then x ^ 2 / a / (576 * orientedNeighbourConstant D)
  else (x ^ 2 / a * glueballCoercivity N D) / (4 * orientedNeighbourConstant D)

omit [μ.IsMulLeftInvariant] [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem orientedLower_pos (hN : 3 ≤ N) (hD : 2 ≤ D) (ha : 0 < a) (hx : x ≠ 0) :
    0 < orientedLower N D a x := by
  have hc : 0 < orientedNeighbourConstant D :=
    zero_lt_one.trans_le (one_le_orientedNeighbourConstant D)
  unfold orientedLower
  split_ifs with h
  · positivity
  have hp := glueballCoercivity_pos (N := N) (by omega) hD
  positivity

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsOrientedBand.minimum_oriented
    (h : hb.IsOrientedBand (fun _ ↦ -(x : ℂ)) (4 * fundamentalCasimir (Fin N)) a θ K g Ψ' E' Φ' t')
    (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a)
    (hx : N = 3 → 0 < x) (hxa : |x| ≤ a) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E' k ≤ E' j) ∧
      |E' k - E' 0 - orientedMass N D a x| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  rw [orientedMass]
  split_ifs with h3
  · subst N
    rw [show 4 * fundamentalCasimir (Fin 3) = 16 / 3 by norm_num [fundamentalCasimir]] at h
    exact IsLinkBasis.IsGlueballBandThree.minimum_three h hD hL ha (hx rfl).le
      ((le_abs_self x).trans hxa) hK hθ
  exact h.minimum (by omega) hD hL ha hK hθ

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsCovariantBand.mass_oriented
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (h' : hb.IsOrientedBand (fun _ ↦ -(x : ℂ)) (4 * fundamentalCasimir (Fin N))
      a θ K' g' Ψ' E' Φ' t')
    (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : N = 3 → 0 < x)
    (hxa : |x| ≤ a) (hθ : 0 < θ) (hK' : 0 < K') (hg' : g' ≤ fundamentalCasimir (Fin N) / 2)
    (hg : 0 < g) (hsm : K * (θ / a) * (4 * fundamentalCasimir (Fin N) + g) ≤ g / 2)
    (hsmall : 4 * (K * θ) ≤ bandGap a (fundamentalCasimir (Fin N)) g)
    {k : Fin (m + 1)} (hk : k ≠ 0) (hle : ∀ j, j ≠ 0 → E k ≤ E j) :
    |E k - E 0 - orientedMass N D a x| ≤
      K' * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  obtain ⟨l, hl, hle', hmass⟩ := h'.minimum_oriented hN hD hL ha hx hxa hK' hθ
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hw := h'.window ha (by positivity) (by linarith) hl
  obtain ⟨h0, hk'⟩ := h.isolatedOnLinks.compare_minima h'.isolated
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
    (fun j hj ↦ (h.window ha hc hg hsm hsmall hj).1)
    (fun j hj ↦ (h'.window ha (by positivity) (by linarith) hj).1) hk hl
    (h.window ha hc hg hsm hsmall hk).2 hw.2 hle hle'
  rw [h0, hk']
  exact hmass

end Comparison

/-- A bound on the coupling ratio sufficient for the cubic
remainder to preserve the lower bound above rest. -/
theorem rest_small_three {D : ℕ} {a x K : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hK : 0 < K) (h : x ≤ (576 * neighbourConstantThree D * (tailConstant D + 1) * K)⁻¹ * a) :
    576 * neighbourConstantThree D * (tailConstant D + 1) * (K * (x ^ 3 / a ^ 2)) ≤ x ^ 2 / a := by
  have hc : 0 < neighbourConstantThree D := lt_of_lt_of_le zero_lt_one
    (one_le_neighbourConstantThree D)
  have ht := tailConstant_nonneg D
  rw [le_inv_mul_iff₀ (by positivity)] at h
  field_simp
  linarith only [h]

/-- A sufficient bound on the ratio for the two estimates on the
oriented form, at either sign for four or more colours. -/
def orientedRestScale (N D : ℕ) (K : ℝ) : ℝ :=
  if N = 3 then (576 * orientedNeighbourConstant D * (tailConstant D + 1) * K)⁻¹
  else min K⁻¹ (glueballCoercivity N D /
    (4 * orientedNeighbourConstant D * (tailConstant D + 1) * K))

theorem orientedRestScale_pos {N D : ℕ} (hN : 3 ≤ N) (hD : 2 ≤ D) {K : ℝ} (hK : 0 < K) :
    0 < orientedRestScale N D K := by
  have hc : 0 < orientedNeighbourConstant D :=
    zero_lt_one.trans_le (one_le_orientedNeighbourConstant D)
  have ht := tailConstant_nonneg D
  unfold orientedRestScale
  split_ifs with h
  · positivity
  have hp := glueballCoercivity_pos (N := N) (by omega) hD
  positivity

private theorem rest_small_oriented {N D : ℕ} (hN : 4 ≤ N)
    {K a x : ℝ} (hK : 0 < K) (ha : 0 < a) (hx : x ≠ 0) (h : |x| ≤ orientedRestScale N D K * a) :
    4 * orientedNeighbourConstant D * (tailConstant D + 1) * (K * (|x| ^ 3 / a ^ 2)) ≤
      x ^ 2 / a * glueballCoercivity N D ∧ K * (|x| ^ 3 / a ^ 2) ≤ x ^ 2 / a := by
  have hc : 0 < orientedNeighbourConstant D :=
    zero_lt_one.trans_le (one_le_orientedNeighbourConstant D)
  have ht := tailConstant_nonneg D
  rw [orientedRestScale, ite_eq_right (by omega), min_mul_of_nonneg _ _ ha.le, le_min_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [le_inv_mul_iff₀ hK] at h₁
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h₂
  have hx' := abs_pos.2 hx
  rw [← sq_abs x]
  constructor <;> field_simp <;> linarith only [h₁, h₂]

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

theorem IsLinkBasis.IsCovariantBand.exists_oriented_rest (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : x ≠ 0)
    (hx' : N = 3 → 0 < x) (hK : 0 < K) (hxa : |x| ≤ a)
    (hxb : |x| ≤ orientedRestScale N D K * a) :
    let s := fun i : Directions D × Bool ↦ lightSign N D i.2
    let c₁ := orientedLower N D a x
    let c₂ := x ^ 2 / a * (2 * tailConstant D)
    ∃ e : ℝ, signedMatrix s (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) =
        (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
          (e + c₁ * ∑ μ, (1 - Real.cos (k μ))) (e + c₂ * ∑ μ, (1 - Real.cos (k μ))) c₁ := by
  rcases eq_or_lt_of_le hN with rfl | hn
  · have hx₀ := hx' rfl
    rw [abs_of_pos hx₀] at h hxa hxb
    rw [orientedRestScale, ite_eq_left rfl] at hxb
    obtain ⟨e, he, H⟩ := h.exists_form_bounds_three hT hL ha hx₀.le hxa hK.le
      (rest_small_three ha hx₀ hK hxb)
    have hs : (fun i : Directions D × Bool ↦ lightSign 3 D i.2) = fun _ ↦ 1 := by
      ext i
      simp [lightSign, lightParity, bandSign]
    dsimp only
    rw [hs]
    simp only [signedMatrix_const_one, orientedLower, ite_true]
    exact ⟨e, he, fun k hk ↦ ⟨(H k hk).1, (H k hk).2⟩⟩
  obtain ⟨h1, h2⟩ := rest_small_oriented hn hK ha hx hxb
  simp only [orientedLower, ite_eq_right (show N ≠ 3 by omega)]
  exact h.exists_form_bounds_oriented hT hn hD hL ha (abs_nonneg _) hK.le h1 h2

end LGT.YangMills
