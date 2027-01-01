/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColumnBound
import LGTLean.Reduction.ProductVacuum.FermionNet

/-!
# Operators that are bounded relative to the energy of the initial configuration

Let `h_b ≥ 0` be energies of the configurations of sites, each with a set `I_b` of sites, and let
`E_X` be the sum of those with `I_b ⊆ X`. An operator is admissible on `X` if it does not change the
other energies (`LGT.PatternGap.IsAdmissible`). Admissible operators on `X` and `Y` have an
admissible product on `X ∪ Y` (`LGT.PatternGap.IsAdmissible.mul`), without a collar.

The norm is relative to the initial energy, and a sum over the values of the final energies
(`LGT.PatternGap.HasEnergyColumn`). It does not increase if `X` is enlarged
(`LGT.PatternGap.HasEnergyColumn.enlarge`), and an operator that raises the energy by a bounded
amount has bounds with the energy as a weight (`LGT.PatternGap.HasRaise.enlarge`). Together they
bound the products (`LGT.PatternGap.HasEnergyColumn.mul_raise`,
`LGT.PatternGap.HasEnergyColumn.raise_mul`), with constants that do not depend on the size of `X`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X Y Z : Finset 𝔼} {V W O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J v o o' : ℝ}

/-- `V` does not change the energies that are not inside `X`. -/
def IsAdmissible (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼)
    (V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ b, ¬I b ⊆ X → ∀ x y, V (ketL2 y) x ≠ 0 → h b x = h b y

/-- The values of the energies inside `X`. -/
def energyLabel (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼) (x : 𝔼 → κ) : B → ℝ :=
  fun b ↦ if I b ⊆ X then h b x else 0

/-- The values of the energies inside `X` among given values. -/
def restrictLabel (I : B → Finset 𝔼) (X : Finset 𝔼) (l : B → ℝ) : B → ℝ :=
  fun b ↦ if I b ⊆ X then l b else 0

theorem restrictLabel_comp (hXZ : X ⊆ Z) :
    restrictLabel I X ∘ energyLabel h I Z = energyLabel h I X := by
  funext x b
  simp only [Function.comp, restrictLabel, energyLabel]
  by_cases hb : I b ⊆ X
  · rw [ite_eq_left hb, ite_eq_left (hb.trans hXZ), ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]

/-- A part of an operator between two labels that is not zero has a nonzero matrix element. -/
theorem exists_of_labelCut_ne_zero {L : Type*} {ℓ : (𝔼 → κ) → L} {k l : L}
    (hne : labelCut ℓ k * V * labelCut ℓ l ≠ 0) :
    ∃ x y, ℓ x = k ∧ ℓ y = l ∧ V (ketL2 y) x ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  refine hne (ext_ketL2_apply fun x y ↦ ?_)
  change labelCut ℓ k (V (labelCut ℓ l (ketL2 y))) x = 0
  have h1 : labelCut ℓ l (ketL2 y) = (if ℓ y = l then 1 else 0 : ℂ) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hz : z = y
    · subst hz; simp
    · simp [hz]
  rw [labelCut_apply, h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : ℓ x = k
  · by_cases hy : ℓ y = l
    · rw [hcon x y hx hy, mul_zero, ite_self]
    · rw [ite_eq_right hy, zero_mul, ite_self]
  · rw [ite_eq_right hx]

/-- The final label is determined by its values inside `X` and the initial label. -/
theorem IsAdmissible.label_eq (hV : IsAdmissible h I X V) (hXZ : X ⊆ Z) {k l : B → ℝ}
    (hne : labelCut (energyLabel h I Z) k * V * labelCut (energyLabel h I Z) l ≠ 0) {b : B}
    (hb : ¬I b ⊆ X) : k b = l b := by
  obtain ⟨x, y, rfl, rfl, h1⟩ := exists_of_labelCut_ne_zero hne
  simp only [energyLabel]
  rw [hV b hb x y h1]

/-- **The bound for a larger set.** -/
theorem hasColumn_enlarge (hV : IsAdmissible h I X V) (hXZ : X ⊆ Z) {g w : (B → ℝ) → ℝ}
    (hg : ∀ l, 0 ≤ g l) (hcol : HasColumn (energyLabel h I X) g V w) :
    HasColumn (energyLabel h I Z) (g ∘ restrictLabel I X) V (w ∘ restrictLabel I X) := by
  refine HasColumn.refine (f := restrictLabel I X) (by rwa [restrictLabel_comp hXZ]) hg ?_
  intro l k k' hk h1 h2
  funext b
  by_cases hb : I b ⊆ X
  · have := congrFun hk b
    simpa only [restrictLabel, ite_eq_left hb] using this
  · rw [hV.label_eq hXZ h1 hb, hV.label_eq hXZ h2 hb]

/-! ### Admissible operators -/

omit [DecidableEq 𝔼] in
theorem IsAdmissible.add (hV : IsAdmissible h I X V) (hW : IsAdmissible h I X W) :
    IsAdmissible h I X (V + W) := fun b hb x y hxy ↦ by
  by_cases h1 : V (ketL2 y) x = 0
  · refine hW b hb x y fun h2 ↦ hxy ?_
    change V (ketL2 y) x + W (ketL2 y) x = 0
    rw [h1, h2, add_zero]
  · exact hV b hb x y h1

omit [DecidableEq 𝔼] in
theorem IsAdmissible.smul (hV : IsAdmissible h I X V) (c : ℂ) : IsAdmissible h I X (c • V) :=
  fun b hb x y hxy ↦ hV b hb x y (right_ne_zero_of_mul (show c * V (ketL2 y) x ≠ 0 from hxy))

omit [DecidableEq 𝔼] in
theorem IsAdmissible.star (hV : IsAdmissible h I X V) : IsAdmissible h I X (star V) :=
  fun b hb x y hxy ↦ by
  rw [star_ketL2_apply] at hxy
  exact (hV b hb y x fun h0 ↦ hxy (by rw [h0, star_zero])).symm

omit [DecidableEq 𝔼] in
theorem IsAdmissible.mono (hV : IsAdmissible h I X V) (hXZ : X ⊆ Z) : IsAdmissible h I Z V :=
  fun b hb ↦ hV b fun h1 ↦ hb (h1.trans hXZ)

/-- **The supports do not grow by a collar.** -/
theorem IsAdmissible.mul (hV : IsAdmissible h I X V) (hW : IsAdmissible h I Y W) :
    IsAdmissible h I (X ∪ Y) (V * W) := fun b hb x y hxy ↦ by
  classical
  have hX := hV b fun h1 ↦ hb (h1.trans Finset.subset_union_left)
  have hY := hW b fun h1 ↦ hb (h1.trans Finset.subset_union_right)
  by_contra hne
  refine hxy ?_
  -- `W` leads to configurations with the value `h_b(y)`, and `V` keeps it
  have h1 : (V * W) (ketL2 y) x = ∑' z, W (ketL2 y) z * V (ketL2 z) x := by
    have h2 := lp.hasSum_single (p := 2) (by norm_num) (W (ketL2 y))
    have h3 := (h2.mapL V).mapL (lp.evalCLM ℂ (fun _ : 𝔼 → κ ↦ ℂ) 2 x)
    refine (h3.tsum_eq.symm.trans (tsum_congr fun z ↦ ?_))
    have h4 : lp.single 2 z (W (ketL2 y) z) = W (ketL2 y) z • ketL2 z := by
      refine lp.ext (funext fun u ↦ ?_)
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply, lp.single_apply]
      by_cases hu : u = z
      · subst hu; simp
      · simp [hu]
    change V (lp.single 2 z (W (ketL2 y) z)) x = _
    rw [h4, map_smul]
    rfl
  rw [h1]
  refine (tsum_congr fun z ↦ ?_).trans tsum_zero
  by_contra h2
  exact hne ((hX x z (right_ne_zero_of_mul h2)).trans (hY z y (left_ne_zero_of_mul h2)))

/-! ### The norms -/

variable [Fintype B]

/-- The energy of given values. -/
def labelEnergy (l : B → ℝ) : ℝ := ∑ b, |l b|

omit [DecidableEq 𝔼] in
theorem labelEnergy_nonneg (l : B → ℝ) : 0 ≤ labelEnergy l :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem labelEnergy_restrict_le (l : B → ℝ) : labelEnergy (restrictLabel I X l) ≤ labelEnergy l :=
  Finset.sum_le_sum fun b _ ↦ by
    rw [restrictLabel]
    split_ifs
    exacts [le_rfl, by simp]

/-- **The norm**: `∑_{l'} ‖p_{l'} V p_l‖ ≤ v max(E_X(l), J)`. -/
def HasEnergyColumn (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ) (X : Finset 𝔼)
    (V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v : ℝ) : Prop :=
  HasColumn (energyLabel h I X) 1 V fun l ↦ v * max (labelEnergy l) J

/-- **An operator that raises the energy by a bounded amount**:
`∑_{l'} ‖p_{l'} O p_l‖ ≤ o` and `∑_{l'} E_X(l') ‖p_{l'} O p_l‖ ≤ o max(E_X(l), J)`. -/
structure HasRaise (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ) (X : Finset 𝔼)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (o : ℝ) : Prop where
  /-- The columns. -/
  column : HasColumn (energyLabel h I X) 1 O fun _ ↦ o
  /-- The columns with the final energy as a weight. -/
  energy : HasColumn (energyLabel h I X) labelEnergy O fun l ↦ o * max (labelEnergy l) J

/-- **The norm does not increase if the set is enlarged.** -/
theorem HasEnergyColumn.enlarge (hv : HasEnergyColumn h I J X V v) (hV : IsAdmissible h I X V)
    (hv0 : 0 ≤ v) (hXZ : X ⊆ Z) : HasEnergyColumn h I J Z V v :=
  (hasColumn_enlarge hV hXZ (fun _ ↦ zero_le_one) hv).mono fun l ↦
    mul_le_mul_of_nonneg_left (max_le_max (labelEnergy_restrict_le l) le_rfl) hv0

/-- The energy after an admissible operator on `X`: that inside `X`, and at most the initial one. -/
theorem IsAdmissible.labelEnergy_le (hV : IsAdmissible h I X V) (hXZ : X ⊆ Z) {k l : B → ℝ}
    (hne : labelCut (energyLabel h I Z) k * V * labelCut (energyLabel h I Z) l ≠ 0) :
    labelEnergy k ≤ labelEnergy (restrictLabel I X k) + labelEnergy l := by
  rw [labelEnergy, labelEnergy, labelEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [restrictLabel]
  by_cases hb : I b ⊆ X
  · rw [ite_eq_left hb]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [ite_eq_right hb, hV.label_eq hXZ hne hb, abs_zero, zero_add]

/-- **The bounded raise for a larger set.** -/
theorem HasRaise.enlarge (ho : HasRaise h I J X O o) (hO : IsAdmissible h I X O) (ho0 : 0 ≤ o)
    (hXZ : X ⊆ Z) : HasRaise h I J Z O (2 * o) where
  column := (hasColumn_enlarge hO hXZ (fun _ ↦ zero_le_one) ho.column).mono fun _ ↦ by
    simp only [Function.comp]; linarith
  energy l F := by
    have h1 := hasColumn_enlarge hO hXZ (fun _ ↦ zero_le_one) ho.column l F
    have h2 := hasColumn_enlarge hO hXZ labelEnergy_nonneg ho.energy l F
    simp only [Function.comp, Pi.one_apply, one_mul] at h1 h2
    calc _ ≤ ∑ k ∈ F, (labelEnergy (restrictLabel I X k) + labelEnergy l) *
          ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) l‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hne : labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) l = 0
          · rw [hne, norm_zero, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (hO.labelEnergy_le hXZ hne) (norm_nonneg _)
      _ ≤ o * max (labelEnergy l) J + labelEnergy l * o := by
          simp only [add_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          refine add_le_add (h2.trans ?_) (mul_le_mul_of_nonneg_left h1 (labelEnergy_nonneg l))
          exact mul_le_mul_of_nonneg_left (max_le_max (labelEnergy_restrict_le l) le_rfl) ho0
      _ ≤ 2 * o * max (labelEnergy l) J := by
          nlinarith [mul_le_mul_of_nonneg_left (le_max_left (labelEnergy l) J) ho0]

/-- **`V` after a bounded raise.** -/
theorem HasEnergyColumn.mul_raise (hv : HasEnergyColumn h I J Z V v) (hv0 : 0 < v) (hJ : 0 < J)
    (ho : HasRaise h I J Z O o) (ho0 : 0 ≤ o) : HasEnergyColumn h I J Z (V * O) (2 * v * o) := by
  have h1 : HasColumn (energyLabel h I Z) (fun l ↦ v * max (labelEnergy l) J) O
      fun l ↦ 2 * v * o * max (labelEnergy l) J := fun l F ↦ by
    have h2 := ho.column l F
    have h3 := ho.energy l F
    simp only [Pi.one_apply, one_mul] at h2
    calc _ ≤ ∑ k ∈ F, v * (labelEnergy k + J) *
          ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) l‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (max_le_add_of_nonneg (labelEnergy_nonneg k) hJ.le) hv0.le) (norm_nonneg _)
      _ = v * (∑ k ∈ F, labelEnergy k *
            ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) l‖ +
          J * ∑ k ∈ F, ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) l‖) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ v * (o * max (labelEnergy l) J + J * o) :=
          mul_le_mul_of_nonneg_left (add_le_add h3 (mul_le_mul_of_nonneg_left h2 hJ.le)) hv0.le
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J)
            (mul_nonneg hv0.le ho0)]
  exact HasColumn.mul hv h1 (fun _ ↦ zero_le_one) (mul_pos hv0 hJ) fun l ↦
    mul_le_mul_of_nonneg_left (le_max_right _ _) hv0.le

/-- **A bounded raise after `V`.** -/
theorem HasEnergyColumn.raise_mul (hv : HasEnergyColumn h I J Z V v) (ho : HasRaise h I J Z O o)
    (ho0 : 0 < o) : HasEnergyColumn h I J Z (O * V) (o * v) := by
  refine HasColumn.mul ho.column (w' := fun l ↦ o * v * max (labelEnergy l) J) (fun l F ↦ ?_)
    (fun _ ↦ zero_le_one) ho0 fun _ ↦ le_rfl
  have h1 := mul_le_mul_of_nonneg_left (hv l F) ho0.le
  simp only [Pi.one_apply, one_mul] at h1
  rw [Finset.mul_sum] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **The commutator of a local operator with a bounded raise.** The constant does not depend on
the sets. -/
theorem HasEnergyColumn.commutator (hv : HasEnergyColumn h I J Y V v) (hV : IsAdmissible h I Y V)
    (hv0 : 0 < v) (hJ : 0 < J) (ho : HasRaise h I J X O o) (hO : IsAdmissible h I X O)
    (ho0 : 0 < o) : HasEnergyColumn h I J (X ∪ Y) (O * V - V * O) (6 * o * v) := by
  have h1 := hv.enlarge hV hv0.le (Finset.subset_union_right (s₁ := X))
  have h2 := ho.enlarge hO ho0.le (Finset.subset_union_left (s₂ := Y))
  have h3 := h1.raise_mul h2 (by positivity)
  have h4 := (h1.mul_raise hv0 hJ h2 (by positivity)).smul (-1)
  have h6 : O * V + (-1 : ℂ) • (V * O) = O * V - V * O := by rw [neg_one_smul, sub_eq_add_neg]
  have h5 := HasColumn.add h3 h4 fun _ ↦ zero_le_one
  rw [h6] at h5
  refine h5.mono fun l ↦ le_of_eq ?_
  rw [norm_neg, norm_one]
  ring

end PatternGap

end LGT

end
