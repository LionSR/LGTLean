/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStep
import LGTLean.Reduction.VacuumEquation

/-!
# Creators from one vacuum and their adjoints

Let `O` be a creator from the configuration `p` on the set `X`
(`LGT.PatternGap.IsCreatorAt`). The generators of the block-diagonalization are the operators
`O - O*`. This file contains

* `LGT.PatternGap.hasColumn_starAt`: the columns of `O*`;
* `LGT.PatternGap.IsCreatorAt.hasRaise`: `O - O*` raises the energy by a bounded amount, if inside
  `X` the energies that do not vanish on `p` have a sum of at most `J`;
* `LGT.PatternGap.hasEnergyCommutator_creatorAt`: the commutator of `O - O*` with the whole energy
  is `-(M + M*)`, where `M` is `O` with every matrix element multiplied by the change of the energy;
* `LGT.PatternGap.hasColumn_vacPart`: the columns of the part `(1 - L) T P` of a local operator,
  with the projection `P` on `p` and the projection `L` on the low configurations.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {p : 𝔼 → κ} {X : Finset 𝔼} {T O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J τ o : ℝ} {ω : B → ℝ}

/-! ### Adjoints -/

/-- The columns of the adjoint of an operator that acts on `p` only. -/
theorem hasColumn_starAt (hT : T * vacCut h I p X = T) (ho : 0 ≤ o) {g : (B → ℝ) → ℝ}
    (hg0 : 0 ≤ g (energyLabel h I X p)) (hcol : HasColumn (energyLabel h I X) 1 T fun _ ↦ o) :
    HasColumn (energyLabel h I X) g (star T) fun _ ↦ g (energyLabel h I X p) * o := by
  classical
  intro l F
  set σ := energyLabel h I X p with hσ
  have h1 : ∀ k, labelCut (energyLabel h I X) k * star T * labelCut (energyLabel h I X) l =
      if k = σ then star (labelCut (energyLabel h I X) l * T * labelCut (energyLabel h I X) σ)
        else 0 := fun k ↦ by
    have hstar : ∀ k, star (labelCut (energyLabel h I X) k) = labelCut (energyLabel h I X) k :=
      fun k ↦ (isSelfAdjoint_cut _).star_eq
    split_ifs with hk
    · subst hk
      rw [star_mul, star_mul, hstar, hstar, mul_assoc]
    · rw [← hT, star_mul, star_vacCut, ← mul_assoc]
      change labelCut _ k * labelCut _ σ * _ * _ = 0
      rw [labelCut_mul_of_ne hk, zero_mul, zero_mul]
  have h2 : ∀ k, g k * ‖labelCut (energyLabel h I X) k * star T *
      labelCut (energyLabel h I X) l‖ ≤ if k = σ then g σ * o else 0 := fun k ↦ by
    rw [h1]
    split_ifs with hk
    · subst hk
      rw [norm_star]
      refine mul_le_mul_of_nonneg_left ?_ hg0
      simpa using hcol σ {l}
    · rw [norm_zero, mul_zero]
  refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  exacts [le_rfl, mul_nonneg hg0 ho]

/-- **A creator from `p` minus its adjoint raises the energy by a bounded amount.** -/
theorem IsCreatorAt.hasRaise {t : B → ℝ} (hO : IsCreatorAt ω h I p X O t)
    {Λ : Finset 𝔼 → Set (B → ℝ)} (hP : lowCut h I Λ X * O = 0) (hJ : 0 < J)
    (hΛ : ∀ x, energyLabel h I X x ∉ Λ X → J ≤ excess ω h I p X (energyLabel h I X x))
    (hcap : ∀ x, labelEnergy (energyLabel h I X x) ≤ excess ω h I p X (energyLabel h I X x) + J) :
    HasRaise h I J X (O - star O) (3 * ((∑ b, t b) / J)) := by
  have ht : 0 ≤ (∑ b, t b) / J := div_nonneg (Finset.sum_nonneg fun b _ ↦ hO.nonneg b) hJ.le
  have hp : labelEnergy (energyLabel h I X p) ≤ J := by
    have := hcap p
    rwa [excess_self, zero_add] at this
  have h1 := hO.one_column hP hJ hΛ
  have h2 := hasColumn_starAt hO.mul_vac ht (g := 1) zero_le_one h1
  have h3 := hasColumn_starAt hO.mul_vac ht (g := labelEnergy) (labelEnergy_nonneg _) h1
  have h4 : HasColumn (energyLabel h I X) labelEnergy O fun _ ↦ 2 * ∑ b, t b := fun l F ↦ by
    have h5 : ∑ k ∈ F, excess ω h I p X k * ‖labelCut (energyLabel h I X) k * O *
        labelCut (energyLabel h I X) l‖ ≤ ∑ b, t b := by
      calc _ = ∑ b, ∑ k ∈ F, excessAt ω h I p X k b * ‖labelCut (energyLabel h I X) k * O *
            labelCut (energyLabel h I X) l‖ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun b _ ↦ hO.column b l F
    have h6 := h1 l F
    simp only [Pi.one_apply, one_mul] at h6
    have h7 : ∀ k, labelEnergy k * ‖labelCut (energyLabel h I X) k * O *
        labelCut (energyLabel h I X) l‖ ≤ excess ω h I p X k * ‖labelCut (energyLabel h I X) k * O *
          labelCut (energyLabel h I X) l‖ + J * ‖labelCut (energyLabel h I X) k * O *
            labelCut (energyLabel h I X) l‖ := fun k ↦ by
      by_cases hk : labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) l = 0
      · rw [hk, norm_zero]; simp
      · obtain ⟨x, -, hx, -, -⟩ := exists_of_labelCut_ne_zero hk
        rw [← add_mul, ← hx]
        exact mul_le_mul_of_nonneg_right (hcap x) (norm_nonneg _)
    refine (Finset.sum_le_sum fun k _ ↦ h7 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h8 : J * ((∑ b, t b) / J) = ∑ b, t b := by field_simp
    linarith [mul_le_mul_of_nonneg_left h6 hJ.le]
  have key : ∀ {g : (B → ℝ) → ℝ} {w w' : (B → ℝ) → ℝ}, (∀ l, 0 ≤ g l) →
      HasColumn (energyLabel h I X) g O w → HasColumn (energyLabel h I X) g (star O) w' →
        HasColumn (energyLabel h I X) g (O - star O) fun l ↦ w l + w' l := fun hg hw hw' ↦ by
    have h5 := HasColumn.add hw (hw'.smul (-1)) hg
    rw [neg_one_smul, ← sub_eq_add_neg] at h5
    exact h5.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one, one_mul])
  refine ⟨(key (fun _ ↦ zero_le_one) h1 h2).mono fun l ↦ ?_,
    (key labelEnergy_nonneg h4 h3).mono fun l ↦ ?_⟩
  · rw [Pi.one_apply]; linarith
  · have h5 : ∑ b, t b = (∑ b, t b) / J * J := by field_simp
    calc 2 * ∑ b, t b + labelEnergy (energyLabel h I X p) * ((∑ b, t b) / J)
        ≤ 2 * ((∑ b, t b) / J * J) + J * ((∑ b, t b) / J) := by
          rw [← h5]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp ht)
      _ = 3 * ((∑ b, t b) / J) * J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- **The commutator with the energy** of a creator from `p` minus its adjoint. `M` is `O` with
every matrix element multiplied by the change of the energy. -/
theorem hasEnergyCommutator_creatorAt {M : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : IsAdmissible h I X O) (hOP : O * vacCut h I p X = O) (hpos : ∀ b x, 0 ≤ h b x)
    (hω : ∀ b, 0 ≤ ω b)
    (hM : ∀ x y, M (ketL2 y) x = (weightedEnergy ω (energyLabel h I X x) -
      weightedEnergy ω (energyLabel h I X p) : ℝ) * O (ketL2 y) x) :
    HasEnergyCommutator (fun x ↦ ∑ b, ω b * h b x) (O - star O) (-(M + star M)) := by
  classical
  have hd : ∀ x y, O (ketL2 y) x ≠ 0 → (∑ b, ω b * h b x : ℝ) =
      weightedEnergy ω (energyLabel h I X x) -
      weightedEnergy ω (energyLabel h I X p) + ∑ b, ω b * h b y := fun x y hxy ↦ by
    have hy : energyLabel h I X y = energyLabel h I X p := by
      by_contra h0
      refine hxy ?_
      rw [← hOP]
      change O (vacCut h I p X (ketL2 y)) x = 0
      have h1 : vacCut h I p X (ketL2 y) = 0 := lp.ext (funext fun z ↦ by
        rw [vacCut, labelCut_apply, ketL2_apply]
        by_cases hz : z = y
        · subst hz; rw [ite_eq_right h0]; rfl
        · rw [ite_eq_right hz, ite_self]; rfl)
      rw [h1, map_zero]; rfl
    rw [← hy, weightedEnergy, weightedEnergy, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [energyLabel]
    by_cases hb : I b ⊆ X
    · rw [ite_eq_left hb, ite_eq_left hb, abs_of_nonneg (hpos b x), abs_of_nonneg (hpos b y),
        abs_of_nonneg (hω b), sub_add_cancel]
    · rw [ite_eq_right hb, ite_eq_right hb, sub_self, zero_add, hO b hb x y hxy]
  have h1 : ∀ x y, ((∑ b, ω b * h b x : ℝ) : ℂ) * O (ketL2 y) x =
      O (ketL2 y) x * ((∑ b, ω b * h b y : ℝ) : ℂ) + M (ketL2 y) x := fun x y ↦ by
    by_cases hxy : O (ketL2 y) x = 0
    · rw [hM, hxy]; ring
    · rw [hM, hd x y hxy]; push_cast; ring
  refine hasEnergyCommutator_of_apply fun x y ↦ ?_
  have h2 := h1 x y
  have h3 := congrArg star (h1 y x)
  rw [star_mul', star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal] at h3
  change _ * (O (ketL2 y) x - star O (ketL2 y) x) = (O (ketL2 y) x - star O (ketL2 y) x) * _ -
    -(M (ketL2 y) x + star M (ketL2 y) x)
  rw [star_ketL2_apply, star_ketL2_apply, Complex.star_def]
  linear_combination h2 + h3

/-! ### The parts of an operator -/

omit [Fintype B] in
/-- The rows of the cut on the low configurations. -/
theorem lowCut_mul_labelCut {Λ : Finset 𝔼 → Set (B → ℝ)} [DecidablePred (· ∈ Λ X)] (k : B → ℝ) :
    labelCut (energyLabel h I X) k * lowCut h I Λ X =
      if k ∈ Λ X then labelCut (energyLabel h I X) k else 0 := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut _ k (lowCut h I Λ X ψ) x = _
  rw [labelCut_apply]
  by_cases hx : energyLabel h I X x = k
  · rw [ite_eq_left hx]
    by_cases hk : k ∈ Λ X
    · rw [ite_eq_left hk, lowCut_apply_of_mem (hx ▸ hk), labelCut_apply, ite_eq_left hx]
    · rw [ite_eq_right hk, lowCut_apply_of_notMem (hx ▸ hk)]; rfl
  · rw [ite_eq_right hx]
    split_ifs
    · rw [labelCut_apply, ite_eq_right hx]
    · rfl

omit [Fintype B] in
/-- Cutting the final labels does not increase a column bound. -/
theorem hasColumn_sub_lowCut_mul {Λ : Finset 𝔼 → Set (B → ℝ)} {g w : (B → ℝ) → ℝ}
    (hg : ∀ l, 0 ≤ g l) (hT : HasColumn (energyLabel h I X) g T w) :
    HasColumn (energyLabel h I X) g ((1 - lowCut h I Λ X) * T) w := by
  classical
  intro l F
  refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hg k)).trans (hT l F)
  rw [← mul_assoc, mul_sub, mul_one, lowCut_mul_labelCut]
  split_ifs
  · rw [sub_self, zero_mul, zero_mul, norm_zero]; exact norm_nonneg _
  · rw [sub_zero]

omit [Fintype B] in
/-- Cutting the initial labels: only the columns of `p` remain. -/
theorem hasColumn_mul_vacCut {g w : (B → ℝ) → ℝ} (hT : HasColumn (energyLabel h I X) g T w) :
    HasColumn (energyLabel h I X) g (T * vacCut h I p X) fun _ ↦ w (energyLabel h I X p) := by
  classical
  intro l F
  by_cases hl : l = energyLabel h I X p
  · subst hl
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦ ?_) (hT _ F)
    rw [vacCut, ← mul_assoc, mul_assoc _ (labelCut _ _), labelCut_mul_self]
  · simp only [labelCut_mul_eq_zero_of_mul_vac (show T * vacCut h I p X * vacCut h I p X = _ by
      rw [mul_assoc, vacCut_mul_self]) hl, norm_zero, mul_zero, Finset.sum_const_zero]
    exact hT.nonneg _

/-- **The creators from `p` in a local operator** and their size. -/
theorem hasColumn_vacPart {Λ : Finset 𝔼 → Set (B → ℝ)} (hτ : 0 ≤ τ)
    (hT : HasEnergyColumn h I J X T τ) (hp : labelEnergy (energyLabel h I X p) ≤ J) :
    HasColumn (energyLabel h I X) 1 ((1 - lowCut h I Λ X) * T * vacCut h I p X)
      fun _ ↦ τ * J :=
  (hasColumn_mul_vacCut (hasColumn_sub_lowCut_mul (fun _ ↦ zero_le_one) hT)).mono fun _ ↦
    mul_le_mul_of_nonneg_left (max_le hp le_rfl) hτ

/-- The norm of a part between two labels. -/
theorem norm_vacCut_mul_le {q : 𝔼 → κ} (hτ : 0 ≤ τ) (hT : HasEnergyColumn h I J X T τ)
    (hp : labelEnergy (energyLabel h I X p) ≤ J) :
    ‖vacCut h I q X * T * vacCut h I p X‖ ≤ τ * J := by
  have h1 := hT (energyLabel h I X p) {energyLabel h I X q}
  rw [Finset.sum_singleton, Pi.one_apply, one_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (max_le hp le_rfl) hτ)

end PatternGap

end LGT

end
