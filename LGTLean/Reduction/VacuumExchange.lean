/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GradedFamily
import LGTLean.Reduction.PatternGap
import LGTLean.Reduction.VacuumPairGenerator

/-!
# A symmetry that exchanges the vacuum and the false vacuum

Let `a` be a vacuum and `q` a false vacuum (`LGT.PatternGap.IsVacuumPair`), and let `C` be a unitary
operator that exchanges them and changes the energy inside a small set `X` by at most `μ |X|`
(`LGT.PatternGap.IsExchange`). In a lattice gauge theory `C` is the charge conjugation, and the
energy changes because of the mass. This file contains the bounds of `C T C*` for a local operator
`T`: the bounds relative to the energy (`LGT.PatternGap.IsExchange.hasEnergyColumn`), the bounds of
operators that raise the energy by a bounded amount (`LGT.PatternGap.IsExchange.hasRaise`), and the
sizes of the creators from one of the vacua, which become creators from the other one
(`LGT.PatternGap.IsExchange.isCreatorAt`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {a q : 𝔼 → κ} {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J θ μ τ o : ℝ}
  {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop} {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : Finset 𝔼 → (B → ℝ) → B → ℝ} {ω : B → ℝ}

/-- **A symmetry that exchanges the vacuum `a` and the false vacuum `q`.** The unitary operator `C`
maps the configurations with the label `k` inside a small set `X` to those with the label `f X k`.
The changes of the energies from `a` become those from `q`, and the whole energy changes by at most
`μ |X|`. -/
structure IsExchange (ω : B → ℝ) (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (μ : ℝ) (a q : 𝔼 → κ)
    (Sm : Finset 𝔼 → Prop) (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : Finset 𝔼 → (B → ℝ) → B → ℝ) : Prop where
  mem_unitary : C ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
  mem : ∀ X, ∀ T ∈ 𝒞 X, conj C T ∈ 𝒞 X
  conj_conj : ∀ X, ∀ T ∈ 𝒞 X, conj C (conj C T) = T
  cut : ∀ X, Sm X → ∀ k, conj C (labelCut (energyLabel h I X) k) =
    labelCut (energyLabel h I X) (f X k)
  involutive : ∀ X, Function.Involutive (f X)
  vacuum : ∀ X, Sm X → f X (energyLabel h I X a) = energyLabel h I X q
  excess : ∀ X, Sm X → ∀ k b, excessAt ω h I q X (f X k) b = excessAt ω h I a X k b
  energy : ∀ X, Sm X → ∀ x, |weightedEnergy ω (f X (energyLabel h I X x)) -
    weightedEnergy ω (energyLabel h I X x)| ≤ μ * X.card

namespace IsExchange

variable (hC : IsExchange ω h I μ a q Sm 𝒞 C f)

include hC

theorem star_mul_self : star C * C = 1 := (Unitary.mem_iff.1 hC.mem_unitary).1

theorem mul_star_self : C * star C = 1 := (Unitary.mem_iff.1 hC.mem_unitary).2

theorem conj_one : conj C 1 = 1 := by rw [conj, mul_one, hC.mul_star_self]

theorem norm_conj_le (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ‖conj C T‖ ≤ ‖T‖ := by
  have h1 := norm_le_one_of_mem_unitary hC.mem_unitary
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  calc ‖C * T‖ * ‖C‖ ≤ ‖C * T‖ := mul_le_of_le_one_right (norm_nonneg _) h1
    _ ≤ ‖C‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ ‖T‖ := mul_le_of_le_one_left (norm_nonneg _) h1

theorem vacuum' (hX : Sm X) : f X (energyLabel h I X q) = energyLabel h I X a := by
  rw [← hC.vacuum X hX, hC.involutive X]

theorem conj_vacCut (hX : Sm X) : conj C (vacCut h I a X) = vacCut h I q X := by
  rw [vacCut, hC.cut X hX, hC.vacuum X hX]; rfl

theorem conj_vacCut' (hX : Sm X) : conj C (vacCut h I q X) = vacCut h I a X := by
  rw [vacCut, hC.cut X hX, hC.vacuum' hX]; rfl

theorem conj_lowCut (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hX : Sm X) (hne : X.Nonempty) :
    conj C (lowCut h I Λ X) = lowCut h I Λ X := by
  classical
  by_cases hS : X ∈ 𝒮
  swap
  · rw [hp.lowCut_of_notMem hS, hC.conj_one]
  rw [hp.lowCut_eq hS hne, ite_eq_left hX, conj_add, hC.conj_vacCut hX, hC.conj_vacCut' hX,
    add_comm]

/-- **The columns of the conjugated operator.** -/
theorem hasColumn (hX : Sm X) {g w : (B → ℝ) → ℝ} (hT : HasColumn (energyLabel h I X) g T w) :
    HasColumn (energyLabel h I X) (fun l ↦ g (f X l)) (conj C T) fun l ↦ w (f X l) := by
  classical
  intro l F
  have hg : ∀ k, labelCut (energyLabel h I X) k * conj C T * labelCut (energyLabel h I X) l =
      conj C (labelCut (energyLabel h I X) (f X k) * T *
        labelCut (energyLabel h I X) (f X l)) := fun k ↦ by
    rw [conj_mul hC.star_mul_self, conj_mul hC.star_mul_self, hC.cut X hX, hC.cut X hX,
      hC.involutive X, hC.involutive X]
  have hn : ∀ k, ‖labelCut (energyLabel h I X) k * conj C T * labelCut (energyLabel h I X) l‖ =
      ‖labelCut (energyLabel h I X) (f X k) * T * labelCut (energyLabel h I X) (f X l)‖ :=
    fun k ↦ by
    rw [hg]
    refine le_antisymm (hC.norm_conj_le _) ?_
    set A := labelCut (energyLabel h I X) (f X k) * T * labelCut (energyLabel h I X) (f X l)
    have h1 : A = star C * conj C A * C := by
      rw [conj]
      calc A = 1 * A * 1 := by rw [one_mul, mul_one]
        _ = _ := by rw [← hC.star_mul_self]; simp only [mul_assoc]
    have h2 := norm_le_one_of_mem_unitary hC.mem_unitary
    conv_lhs => rw [h1]
    refine (norm_mul_le _ _).trans ?_
    calc ‖star C * conj C A‖ * ‖C‖ ≤ ‖star C * conj C A‖ :=
          mul_le_of_le_one_right (norm_nonneg _) h2
      _ ≤ ‖star C‖ * ‖conj C A‖ := norm_mul_le _ _
      _ ≤ ‖conj C A‖ := mul_le_of_le_one_left (norm_nonneg _) (by rwa [norm_star])
  simp only [hn]
  have h1 := hT (f X l) (F.image (f X))
  rwa [Finset.sum_image fun _ _ _ _ h0 ↦ (hC.involutive X).injective h0] at h1

/-- Plain sizes do not change. -/
theorem hasColumn_const (hX : Sm X)
    (hT : HasColumn (energyLabel h I X) 1 T fun _ ↦ o) :
    HasColumn (energyLabel h I X) 1 (conj C T) fun _ ↦ o := hC.hasColumn hX hT

/-- The excess from `q` after the exchange is the excess from `a`. -/
theorem excess_eq (hX : Sm X) (l : B → ℝ) :
    PatternGap.excess ω h I q X (f X l) = PatternGap.excess ω h I a X l :=
  Finset.sum_congr rfl fun b _ ↦ hC.excess X hX l b

/-- The energy without weights changes by at most `J`. -/
theorem labelEnergy_le (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hX : Sm X) (l : B → ℝ) :
    labelEnergy (f X l) ≤ labelEnergy l + J := by
  refine le_trans ?_ (add_le_add le_rfl (hp.cap X hX))
  rw [labelEnergy, labelEnergy, labelEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have h1 := hC.excess X hX l b
  rw [excessAt, excessAt, hp.label_zero X, Pi.zero_apply, sub_zero] at h1
  have h2 : 0 < |ω b| := one_pos.trans_le ((hp.one_le b).trans (le_abs_self _))
  have h3 := mul_left_cancel₀ h2.ne' h1
  have h4 := abs_sub_abs_le_abs_sub (f X l b) (energyLabel h I X q b)
  linarith

theorem le_labelEnergy (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hX : Sm X) (l : B → ℝ) :
    labelEnergy l ≤ labelEnergy (f X l) + J := by
  have h1 := hC.labelEnergy_le hp hX (f X l)
  rwa [hC.involutive X] at h1

theorem max_le (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hX : Sm X) (x : 𝔼 → κ) :
    max (labelEnergy (f X (energyLabel h I X x))) J ≤
      2 * max (labelEnergy (energyLabel h I X x)) J := by
  have h1 := hC.labelEnergy_le hp hX (energyLabel h I X x)
  have h3 := le_max_left (labelEnergy (energyLabel h I X x)) J
  have h4 := le_max_right (labelEnergy (energyLabel h I X x)) J
  have h5 := labelEnergy_nonneg (energyLabel h I X x)
  exact _root_.max_le (by linarith) (by linarith)

omit hC in
/-- A bound is needed only for the labels that occur. -/
theorem hasColumn_of_occur {g w : (B → ℝ) → ℝ} {w' : (B → ℝ) → ℝ}
    (hT : HasColumn (energyLabel h I X) g T w)
    (hw : ∀ x, w (energyLabel h I X x) ≤ w' (energyLabel h I X x)) (hw0 : ∀ l, 0 ≤ w' l) :
    HasColumn (energyLabel h I X) g T w' := by
  classical
  intro l F
  by_cases hl : ∃ x, energyLabel h I X x = l
  · obtain ⟨x, rfl⟩ := hl
    exact (hT _ F).trans (hw x)
  · have h2 : labelCut (energyLabel h I X) l = 0 :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [labelCut_apply, ite_eq_right fun h3 ↦ hl ⟨x, h3⟩]; rfl)
    simp only [h2, mul_zero, norm_zero, Finset.sum_const_zero]
    exact hw0 l

omit hC in
/-- The same for the final labels. -/
theorem hasColumn_of_occur_left {g g' w : (B → ℝ) → ℝ} (hT : HasColumn (energyLabel h I X) g T w)
    (hg : ∀ x, g' (energyLabel h I X x) ≤ g (energyLabel h I X x)) :
    HasColumn (energyLabel h I X) g' T w := by
  classical
  intro l F
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hT l F)
  by_cases hk : ∃ x, energyLabel h I X x = k
  · obtain ⟨x, rfl⟩ := hk
    exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
  · have h2 : labelCut (energyLabel h I X) k = 0 :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [labelCut_apply, ite_eq_right fun h3 ↦ hk ⟨x, h3⟩]; rfl)
    rw [h2, zero_mul, zero_mul, norm_zero, mul_zero, mul_zero]

/-- **The bound relative to the energy.** -/
theorem hasEnergyColumn (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hX : Sm X)
    (hτ : 0 ≤ τ) (hT : HasEnergyColumn h I J X T τ) :
    HasEnergyColumn h I J X (conj C T) (2 * τ) :=
  hasColumn_of_occur (hC.hasColumn hX hT)
    (fun x ↦ (mul_le_mul_of_nonneg_left (hC.max_le hp hX x) hτ).trans (le_of_eq (by ring)))
    fun l ↦ mul_nonneg (by positivity) (hJ.le.trans (le_max_right _ _))

/-- **Operators that raise the energy by a bounded amount.** -/
theorem hasRaise (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hX : Sm X)
    (ho : 0 ≤ o) (hT : HasRaise h I J X T o) : HasRaise h I J X (conj C T) (3 * o) where
  column := (hC.hasColumn_const hX hT.column).mono fun _ ↦ by linarith
  energy := by
    have h1 := hC.hasColumn hX hT.energy
    have h2 := hC.hasColumn_const hX hT.column
    have h3 : HasColumn (energyLabel h I X) (fun l ↦ labelEnergy (f X l) + J * 1) (conj C T)
        fun l ↦ o * max (labelEnergy (f X l)) J + J * o := fun l F ↦ by
      have h4 := h2 l F
      simp only [Pi.one_apply, one_mul] at h4
      calc _ = ∑ k ∈ F, labelEnergy (f X k) * ‖labelCut (energyLabel h I X) k * conj C T *
              labelCut (energyLabel h I X) l‖ + J * ∑ k ∈ F, ‖labelCut (energyLabel h I X) k *
                conj C T * labelCut (energyLabel h I X) l‖ := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ _ := add_le_add (h1 l F) (mul_le_mul_of_nonneg_left h4 hJ.le)
    have h5 : HasColumn (energyLabel h I X) labelEnergy (conj C T)
        fun l ↦ o * max (labelEnergy (f X l)) J + J * o :=
      hasColumn_of_occur_left h3 fun x ↦ by
        have h6 := hC.le_labelEnergy hp hX (energyLabel h I X x)
        linarith
    refine hasColumn_of_occur h5 (fun x ↦ ?_) fun l ↦
      mul_nonneg (by positivity) (hJ.le.trans (le_max_right _ _))
    have h6 := mul_le_mul_of_nonneg_left (hC.max_le hp hX x) ho
    have h7 := mul_le_mul_of_nonneg_left (le_max_right (labelEnergy (energyLabel h I X x)) J) ho
    linarith

/-- **Creators from the vacuum become creators from the false vacuum.** -/
theorem isCreatorAt (hX : Sm X) {t : B → ℝ}
    (hadm : IsAdmissible h I X (conj C T)) (hT : IsCreatorAt ω h I a X T t) :
    IsCreatorAt ω h I q X (conj C T) t where
  admissible := hadm
  mul_vac := by rw [← hC.conj_vacCut hX, ← conj_mul hC.star_mul_self, hT.mul_vac]
  column b := by
    have h1 := hC.hasColumn hX (hT.column b)
    refine hasColumn_of_occur_left h1 fun x ↦ ?_
    have h2 := hC.excess X hX (f X (energyLabel h I X x)) b
    rw [hC.involutive X] at h2
    exact h2.le

end IsExchange

end PatternGap

end LGT

end
