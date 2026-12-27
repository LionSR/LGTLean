/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkTwists
import LGTLean.Net.PottsPlane
import LGTLean.Net.TwistedPotts

/-!
# The lowest level of the Potts model with twists in two dimensions

The Hamiltonian `H_γ = a Σ_e (1 - B_e) + b Σ_v (1 - E_v)` of `LGTLean/Net/TwistedPotts.lean` on the
torus `(ℤ/L)²` is, up to a constant and the numbering of the bonds, the matrix `-X_{γ'}` of
`LGTLean/Net/PottsLevels.lean` with the twists `γ' = (γ₂, γ₁⁻¹)`
(`LGT.TwistedPotts.pottsMatrix_mulVec`). So, where the random clusters decay:

* `LGT.TwistedPotts.exists_lowest`: **for every twist `H_γ` has one lowest level within `e^{-c' L}`
  of a number `E` that does not depend on `γ`, its eigenvector `φ_γ` is invariant under the global
  group, and all other eigenvalues are at least `E + Δ`**, `Δ > 0` independent of `L`. **The means
  in `φ_γ` of the operators that multiply with a function `F` of the spins away from the seam,
  `0 ≤ F ≤ 1`, and then multiply the spins with any `t`, are the same for all `γ` up to
  `e^{-c' L}`**, and for `γ = 1` they are those of the state `e^{-L H}`
  (`LGT.SpaceTime.gibbsMean`), for all `F`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix LGT.PottsTrace LGT.SpaceTime

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TwistedPotts

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {L : ℕ} [NeZero L]

/-- The configurations on the two forms of the torus. -/
def configEquiv (K : Type*) (L : ℕ) :
    ((Fin 2 → ZMod L) → K) ≃ (ZMod L × ZMod L → K) :=
  (finTwoArrowEquiv (ZMod L)).arrowCongr (Equiv.refl K)

theorem configEquiv_apply (s : (Fin 2 → ZMod L) → K) (p : ZMod L × ZMod L) :
    configEquiv K L s p = s ![p.1, p.2] := rfl

/-- The twists of the two directions, in the convention of `LGT.SpaceTime.spaceTwist`. -/
def spaceTwists (γ : K × K) : Fin 2 → K := ![γ.2, γ.1⁻¹]

theorem siteSum_mulVec {X : Type*} [Fintype X] [DecidableEq X] (f : (X → K) → ℂ) (s : X → K) :
    ((siteSum X K).map ((↑) : ℝ → ℂ) *ᵥ f) s =
      ∑ v, (Fintype.card K : ℂ)⁻¹ * ∑ k, f (Function.update s v k) := by
  have h1 : ∀ (v : X) (s' : X → K), (∏ u ∈ univ.erase v, if s u = s' u then (1 : ℝ) else 0) =
      if Function.update s v (s' v) = s' then 1 else 0 := fun v s' ↦ by
    rw [prod_ite_zero, prod_const_one]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
    constructor
    · intro h
      funext u
      by_cases hu : u = v
      · subst hu; simp
      · rw [Function.update_of_ne hu, h u (mem_erase.2 ⟨hu, mem_univ u⟩)]
    · intro h u hu
      have h2 := congrFun h u
      rwa [Function.update_of_ne (ne_of_mem_erase hu)] at h2
  simp only [mulVec, dotProduct, Matrix.map_apply, siteSum, of_apply, h1]
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  symm
  calc ∑ k, f (Function.update s v k) = ∑ k, ∑ s' : X → K,
        (if Function.update s v k = s' then 1 else 0) * f s' := by simp
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun s' _ ↦ ?_
        rw [sum_eq_single (s' v) (fun k _ hk ↦ by
          rw [ite_eq_right fun h ↦ hk (by rw [← h]; simp), zero_mul])
            fun h ↦ (h (mem_univ _)).elim]
        split_ifs <;> simp

/-- The twists of the bonds from `v` to `v + e_k`, in the convention of
`LGT.SpaceTime.linkMatrix`, for twists `t` in the convention of this file. -/
def bondTwists (t : (ZMod L × ZMod L) × Bool → K) (e : (Fin 2 → ZMod L) × Fin 2) : K :=
  if e.2 = 0 then t ((e.1 0 + 1, e.1 1), true) else (t ((e.1 0, e.1 1 + 1), false))⁻¹

theorem bondTwists_seam (γ : K × K) :
    bondTwists (L := L) (seam γ) = spaceTwist (spaceTwists γ) := by
  funext ⟨v, k⟩
  fin_cases k
  · rfl
  · change (if v 1 + 1 = 0 then γ.1 else 1)⁻¹ = if v 1 + 1 = 0 then γ.1⁻¹ else 1
    split_ifs <;> simp

/-- **The Hamiltonian as a matrix**, for any twists of the bonds. -/
theorem linkMatrix_mulVec (t : (ZMod L × ZMod L) × Bool → K) (a b : ℝ)
    (φ : (ZMod L × ZMod L → K) → ℂ)
    (s : (Fin 2 → ZMod L) → K) :
    ((linkMatrix (bondTwists t) a b).map ((↑) : ℝ → ℂ) *ᵥ fun s ↦ φ (configEquiv K L s)) s =
      (((2 * a + b) * L ^ 2 : ℝ) : ℂ) * φ (configEquiv K L s) -
        linkHamiltonian t a b φ (configEquiv K L s) := by
  have h0 : (linkMatrix (bondTwists t) a b).map ((↑) : ℝ → ℂ) =
      (a : ℂ) • (bondSum (fun e : (Fin 2 → ZMod L) × Fin 2 ↦ e.1) spaceDst
        (bondTwists t)).map ((↑) : ℝ → ℂ) +
        (b : ℂ) • (siteSum (Fin 2 → ZMod L) K).map ((↑) : ℝ → ℂ) := by
    ext s s'
    simp [linkMatrix]
  -- the vertices
  have h1 : ((siteSum (Fin 2 → ZMod L) K).map ((↑) : ℝ → ℂ) *ᵥ
      fun s ↦ φ (configEquiv K L s)) s = ∑ v, siteMean v φ (configEquiv K L s) := by
    rw [siteSum_mulVec]
    refine Fintype.sum_equiv (finTwoArrowEquiv (ZMod L)) _ _ fun v ↦ ?_
    rw [siteMean_apply]
    congr 1
    refine sum_congr rfl fun k _ ↦ congrArg φ (funext fun p ↦ ?_)
    rw [configEquiv_apply]
    by_cases h : p = finTwoArrowEquiv (ZMod L) v
    · subst h
      have h2 : ![(finTwoArrowEquiv (ZMod L) v).1, (finTwoArrowEquiv (ZMod L) v).2] = v :=
        (finTwoArrowEquiv (ZMod L)).symm_apply_apply v
      rw [h2, Function.update_self, Function.update_self]
    · have h2 : ![p.1, p.2] ≠ v := fun h2 ↦ h (by rw [← h2]; rfl)
      rw [Function.update_of_ne h, Function.update_of_ne h2, configEquiv_apply]
  -- the bonds
  have h2 : ((bondSum (fun e : (Fin 2 → ZMod L) × Fin 2 ↦ e.1) spaceDst
      (bondTwists t)).map ((↑) : ℝ → ℂ) *ᵥ
      fun s ↦ φ (configEquiv K L s)) s = ∑ e, linkProj t e φ (configEquiv K L s) := by
    have h3 : (bondSum (fun e : (Fin 2 → ZMod L) × Fin 2 ↦ e.1) spaceDst
        (bondTwists t)).map ((↑) : ℝ → ℂ) = diagonal fun s ↦
        ((∑ e, bondInd (fun e : (Fin 2 → ZMod L) × Fin 2 ↦ e.1) spaceDst
          (bondTwists t) e s : ℝ) : ℂ) := by
      rw [bondSum, diagonal_map Complex.ofReal_zero]
    rw [h3, mulVec_diagonal]
    push_cast
    rw [sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, sum_add_distrib]
    congr 1
    · -- the first direction
      refine Fintype.sum_equiv ((finTwoArrowEquiv (ZMod L)).trans
        ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl _))) _ _ fun v ↦ ?_
      have h4 : v + Pi.single 0 1 = ![v 0 + 1, v 1] := by
        funext i; fin_cases i <;> simp
      have h5 : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      have h6 : s v * bondTwists t (v, 0) = s (v + Pi.single 0 1) ↔
          ratio (configEquiv K L s) ((v 0 + 1, v 1), true) * t ((v 0 + 1, v 1), true) = 1 := by
        change s v * t ((v 0 + 1, v 1), true) = _ ↔
          s ![v 0 + 1 - 1, v 1] * (s ![v 0 + 1, v 1])⁻¹ * t ((v 0 + 1, v 1), true) = 1
        rw [add_sub_cancel_right, h4, h5, mul_right_comm, mul_inv_eq_one]
      by_cases h : ratio (configEquiv K L s) ((v 0 + 1, v 1), true) *
        t ((v 0 + 1, v 1), true) = 1
      · refine Eq.trans ?_
          ((linkProj_apply t ((v 0 + 1, v 1), true) φ _).trans (ite_eq_left h)).symm
        change ((if s v * bondTwists t (v, 0) =
          s (v + Pi.single 0 1) then (1 : ℝ) else 0 : ℝ) : ℂ) * _ = _
        rw [ite_eq_left (h6.2 h), Complex.ofReal_one, one_mul]
      · refine Eq.trans ?_
          ((linkProj_apply t ((v 0 + 1, v 1), true) φ _).trans (ite_eq_right h)).symm
        change ((if s v * bondTwists t (v, 0) =
          s (v + Pi.single 0 1) then (1 : ℝ) else 0 : ℝ) : ℂ) * _ = _
        rw [ite_eq_right (fun h' ↦ h (h6.1 h')), Complex.ofReal_zero, zero_mul]
    · -- the second direction
      refine Fintype.sum_equiv ((finTwoArrowEquiv (ZMod L)).trans
        ((Equiv.refl _).prodCongr (Equiv.addRight (1 : ZMod L)))) _ _ fun v ↦ ?_
      have h4 : v + Pi.single 1 1 = ![v 0, v 1 + 1] := by
        funext i; fin_cases i <;> simp
      have h5 : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      have h6 : s v * bondTwists t (v, 1) = s (v + Pi.single 1 1) ↔
          ratio (configEquiv K L s) ((v 0, v 1 + 1), false) * t ((v 0, v 1 + 1), false) =
            1 := by
        change s v * (t ((v 0, v 1 + 1), false))⁻¹ = _ ↔
          s ![v 0, v 1 + 1] * (s ![v 0, v 1 + 1 - 1])⁻¹ * t ((v 0, v 1 + 1), false) = 1
        rw [add_sub_cancel_right, h4, h5, mul_inv_eq_iff_eq_mul, mul_right_comm,
          mul_inv_eq_one, eq_comm]
      by_cases h : ratio (configEquiv K L s) ((v 0, v 1 + 1), false) *
        t ((v 0, v 1 + 1), false) = 1
      · refine Eq.trans ?_
          ((linkProj_apply t ((v 0, v 1 + 1), false) φ _).trans (ite_eq_left h)).symm
        change ((if s v * bondTwists t (v, 1) =
          s (v + Pi.single 1 1) then (1 : ℝ) else 0 : ℝ) : ℂ) * _ = _
        rw [ite_eq_left (h6.2 h), Complex.ofReal_one, one_mul]
      · refine Eq.trans ?_
          ((linkProj_apply t ((v 0, v 1 + 1), false) φ _).trans (ite_eq_right h)).symm
        change ((if s v * bondTwists t (v, 1) =
          s (v + Pi.single 1 1) then (1 : ℝ) else 0 : ℝ) : ℂ) * _ = _
        rw [ite_eq_right (fun h' ↦ h (h6.1 h')), Complex.ofReal_zero, zero_mul]
  rw [h0, add_mulVec, smul_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1, h2,
    linkHamiltonian_apply, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
    card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **The Hamiltonian as a matrix.** -/
theorem pottsMatrix_mulVec (γ : K × K) (a b : ℝ) (φ : (ZMod L × ZMod L → K) → ℂ)
    (s : (Fin 2 → ZMod L) → K) :
    ((pottsMatrix (spaceTwists γ) a b).map ((↑) : ℝ → ℂ) *ᵥ fun s ↦ φ (configEquiv K L s)) s =
      (((2 * a + b) * L ^ 2 : ℝ) : ℂ) * φ (configEquiv K L s) -
        hamiltonian γ a b φ (configEquiv K L s) := by
  have h := linkMatrix_mulVec (seam γ) a b φ s
  rwa [bondTwists_seam] at h

/-- The matrix is invariant under the multiplication of all spins with one element. -/
theorem linkMatrix_mul {d : ℕ} (c : (Fin d → ZMod L) × Fin d → K) (a b : ℝ) (k : K)
    (s s' : (Fin d → ZMod L) → K) :
    linkMatrix c a b (fun v ↦ k * s v) (fun v ↦ k * s' v) = linkMatrix c a b s s' := by
  have h1 : (fun v ↦ k * s v) = (fun v ↦ k * s' v) ↔ s = s' :=
    ⟨fun h ↦ funext fun v ↦ mul_left_cancel (congrFun h v), fun h ↦ h ▸ rfl⟩
  have h2 : ∀ e : (Fin d → ZMod L) × Fin d, bondInd (fun e : (Fin d → ZMod L) × Fin d ↦ e.1)
      spaceDst c e (fun v ↦ k * s v) = bondInd (fun e : (Fin d → ZMod L) × Fin d ↦ e.1)
        spaceDst c e s := fun e ↦ by
    simp only [bondInd, mul_assoc, mul_right_inj]
  simp only [linkMatrix, Matrix.add_apply, Matrix.smul_apply, bondSum, diagonal_apply,
    h1, h2, siteSum, of_apply, mul_right_inj]

theorem pottsMatrix_mul {d : ℕ} (γ : Fin d → K) (a b : ℝ) (k : K) (s s' : (Fin d → ZMod L) → K) :
    pottsMatrix γ a b (fun v ↦ k * s v) (fun v ↦ k * s' v) = pottsMatrix γ a b s s' :=
  linkMatrix_mul (spaceTwist γ) a b k s s'

theorem linkMatrix_nonneg {d : ℕ} (c : (Fin d → ZMod L) × Fin d → K) {a b : ℝ} (hb : 0 ≤ b)
    {s s' : (Fin d → ZMod L) → K} (h : s ≠ s') : 0 ≤ linkMatrix c a b s s' := by
  simp only [linkMatrix, Matrix.add_apply, Matrix.smul_apply, bondSum,
    diagonal_apply_ne _ h, siteSum, of_apply, smul_eq_mul, mul_zero, zero_add]
  refine mul_nonneg hb (sum_nonneg fun v _ ↦ mul_nonneg (by positivity) (prod_nonneg fun u _ ↦ ?_))
  split_ifs <;> norm_num

theorem pottsMatrix_nonneg (γ : Fin 2 → K) {a b : ℝ} (hb : 0 ≤ b) {s s' : (Fin 2 → ZMod L) → K}
    (h : s ≠ s') : 0 ≤ pottsMatrix γ a b s s' := linkMatrix_nonneg (spaceTwist γ) hb h

/-- No coordinate is in the `L/8 + 1` first or the `L/8` last rows. -/
def IsBulk (p : ZMod L × ZMod L) : Prop :=
  (L / 8 + 1 ≤ p.1.val ∧ p.1.val + (L / 8 + 1) ≤ L) ∧
    (L / 8 + 1 ≤ p.2.val ∧ p.2.val + (L / 8 + 1) ≤ L)

/-- **The lowest level with a twist.** See the module docstring. -/
theorem exists_lowest {a b c : ℝ} (H : HasDecay K 2 a b c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ Δ c' : ℝ, 0 < Δ ∧ 0 < c' ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (E : ℝ) (φ : K × K → (ZMod L × ZMod L → K) → ℝ),
        (∀ (F : (ZMod L × ZMod L → K) → ℝ) (t : ZMod L × ZMod L → K), (∀ s, 0 ≤ F s) →
          (∀ s, F s ≤ 1) →
          |gibbsMean a b (fun s ↦ F (configEquiv K L s)) ((configEquiv K L).symm t) -
            ∑ s, F s * (φ 1 (s * t) * φ 1 s)| ≤ Real.exp (-(c' * L))) ∧ ∀ γ : K × K,
        (fun s ↦ (φ γ s : ℂ)) ∈ invariant K L L ∧ ∑ s, φ γ s ^ 2 = 1 ∧
        (∃ e : ℝ, |e - E| ≤ Real.exp (-(c' * L)) ∧
          hamiltonian γ a b (fun s ↦ (φ γ s : ℂ)) = (e : ℂ) • fun s ↦ (φ γ s : ℂ)) ∧
        (∀ (φ' : (ZMod L × ZMod L → K) → ℂ) (z : ℂ), φ' ≠ 0 → hamiltonian γ a b φ' = z • φ' →
          z.re < E + Δ → ∃ k : ℂ, φ' = k • fun s ↦ (φ γ s : ℂ)) ∧
        ∀ (F : (ZMod L × ZMod L → K) → ℝ) (t : ZMod L × ZMod L → K), (∀ s, 0 ≤ F s) →
          (∀ s, F s ≤ 1) → (∀ s s', (∀ p, IsBulk p → s p = s' p) → F s = F s') →
          |∑ s, F s * (φ γ (s * t) * φ γ s) - ∑ s, F s * (φ 1 (s * t) * φ 1 s)| ≤
            Real.exp (-(c' * L)) := by
  obtain ⟨Δ, c', hΔ, hc', L₀, h⟩ := H.exists_local hc ha hb
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 (eventually_mul_pow_le hc' (2 / Δ) 0)
  refine ⟨Δ / 2, c', by positivity, hc', max L₀ L₁, fun L _ hL ↦ ?_⟩
  have hsmall := hL₁ L ((le_max_right _ _).trans hL)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at hsmall
  rw [div_mul_eq_mul_div, div_le_one hΔ] at hsmall
  obtain ⟨E, i₁, hE⟩ := h L ((le_max_left _ _).trans hL)
  set C : ℝ := (2 * a + b) * L ^ 2 with hC
  have hone : spaceTwists (1 : K × K) = 1 := by
    funext i
    fin_cases i <;> simp [spaceTwists]
  have hsum : ∀ (F : (ZMod L × ZMod L → K) → ℝ) (t : ZMod L × ZMod L → K)
      (g : ((Fin 2 → ZMod L) → K) → ℝ), ∑ s, F s * (g ((configEquiv K L).symm (s * t)) *
        g ((configEquiv K L).symm s)) = ∑ s, F (configEquiv K L s) *
          (g (s * (configEquiv K L).symm t) * g s) := fun F t g ↦ by
    refine (Fintype.sum_equiv (configEquiv K L) _ _ fun s ↦ ?_).symm
    rw [Equiv.symm_apply_apply]
    congr 3
    exact ((configEquiv K L).symm_apply_eq.2 rfl).symm
  refine ⟨C - E, fun γ t ↦ (isHermitian_pottsMatrix (M := L) (spaceTwists γ) a b).eigenfunction
    (i₁ (spaceTwists γ)) ((configEquiv K L).symm t), fun F t hF0 hF1 ↦ ?_, fun γ ↦ ?_⟩
  · have h3 := (hE 1).2.2.1 (fun s ↦ F (configEquiv K L s)) ((configEquiv K L).symm t)
      (fun s ↦ hF0 _) fun s ↦ hF1 _
    rw [element_shiftOperator] at h3
    rw [hsum, hone]
    exact h3
  obtain ⟨h1, h2, -, hloc⟩ := hE (spaceTwists γ)
  set M : Matrix ((Fin 2 → ZMod L) → K) ((Fin 2 → ZMod L) → K) ℝ :=
    pottsMatrix (spaceTwists γ) a b with hMdef
  have hM : M.IsHermitian := isHermitian_pottsMatrix (spaceTwists γ) a b
  set i₀ := i₁ (spaceTwists γ) with hi₀
  change |hM.eigenvalues i₀ - E| ≤ _ at h1
  change ∀ i ≠ i₀, hM.eigenvalues i ≤ E - Δ at h2
  have h1' := abs_le.1 h1
  have h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀ := fun i hi ↦ by
    linarith [h2 i hi]
  -- the Hamiltonian and the matrix
  have hH : ∀ (φ : (ZMod L × ZMod L → K) → ℂ) (s : (Fin 2 → ZMod L) → K),
      hamiltonian γ a b φ (configEquiv K L s) = (C : ℂ) * φ (configEquiv K L s) -
        (M.map ((↑) : ℝ → ℂ) *ᵥ fun s ↦ φ (configEquiv K L s)) s := fun φ s ↦ by
    rw [hMdef, pottsMatrix_mulVec, sub_sub_cancel]
  -- the eigenvector
  change (fun t ↦ (hM.eigenfunction i₀ ((configEquiv K L).symm t) : ℂ)) ∈ _ ∧
    ∑ t, hM.eigenfunction i₀ ((configEquiv K L).symm t) ^ 2 = 1 ∧ _
  set φ : (ZMod L × ZMod L → K) → ℂ := fun t ↦
    (hM.eigenfunction i₀ ((configEquiv K L).symm t) : ℂ) with hφ
  have hφJ : ∀ s, φ (configEquiv K L s) = (hM.eigenfunction i₀ s : ℂ) := fun s ↦ by
    simp only [hφ, Equiv.symm_apply_apply]
  refine ⟨fun k t ↦ ?_, ?_, ⟨C - hM.eigenvalues i₀, ?_, ?_⟩, fun φ' z hφ' hz hlt ↦ ?_,
    fun F t hF0 hF1 hF ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := (configEquiv K L).surjective t
    have h3 : (fun v ↦ k * configEquiv K L s v) = configEquiv K L fun v ↦ k * s v := rfl
    rw [h3, hφJ, hφJ]
    congr 1
    exact hM.top_comp_eq h₀ (fun U U' hU ↦ pottsMatrix_nonneg _ hb.le hU)
      (Equiv.piCongrRight fun _ ↦ Equiv.mulLeft k) (fun U U' ↦ pottsMatrix_mul _ a b k U U') s
  · have h3 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h3
    rw [← h3, Equiv.sum_comp (configEquiv K L).symm fun s ↦ hM.eigenfunction i₀ s ^ 2]
    exact sum_congr rfl fun s _ ↦ sq _
  · rw [abs_le]
    constructor <;> linarith
  · funext t
    obtain ⟨s, rfl⟩ := (configEquiv K L).surjective t
    have h3 : (M.map ((↑) : ℝ → ℂ) *ᵥ fun s ↦ φ (configEquiv K L s)) s =
        (hM.eigenvalues i₀ : ℂ) * φ (configEquiv K L s) := by
      simp only [hφJ]
      have h4 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (hM.mulVec_eigenfunction i₀) s)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h4 ⊢
      push_cast at h4
      exact h4
    rw [hH, h3, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · -- the other eigenvectors
    set f : ((Fin 2 → ZMod L) → K) → ℂ := fun s ↦ φ' (configEquiv K L s) with hf
    have hf0 : f ≠ 0 := fun h ↦ hφ' (funext fun t ↦ by
      obtain ⟨s, rfl⟩ := (configEquiv K L).surjective t
      exact congrFun h s)
    have h3 : M.map ((↑) : ℝ → ℂ) *ᵥ f = ((C : ℂ) - z) • f := by
      funext s
      have h4 := hH φ' s
      rw [hz, Pi.smul_apply, smul_eq_mul] at h4
      rw [Pi.smul_apply, smul_eq_mul, sub_mul]
      linear_combination h4
    obtain ⟨i, -, h4⟩ := hM.eq_eigenvalue_of_complex hf0 h3
    obtain ⟨-, h5⟩ := h4 i₀ fun j hj ↦ by
      rw [Complex.sub_re, Complex.ofReal_re]
      linarith [h2 j hj]
    refine ⟨hM.coefficient f i₀, funext fun t ↦ ?_⟩
    obtain ⟨s, rfl⟩ := (configEquiv K L).surjective t
    rw [Pi.smul_apply, smul_eq_mul, hφJ]
    exact congrFun h5 s
  · -- local operators
    have h3 := hloc (fun s ↦ F (configEquiv K L s)) ((configEquiv K L).symm t) (fun s ↦ hF0 _)
      (fun s ↦ hF1 _) fun s s' h ↦ hF _ _ fun p hp ↦ h _ fun i ↦ by
        fin_cases i
        exacts [hp.1, hp.2]
    rw [element_shiftOperator, element_shiftOperator] at h3
    rw [hsum F t (hM.eigenfunction i₀), hsum, hone]
    exact h3

end LGT.TwistedPotts

end
