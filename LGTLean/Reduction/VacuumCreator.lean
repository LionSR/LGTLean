/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyEquation

/-!
# Creators from one configuration

`LGTLean/Reduction/EnergyCreator.lean` treats operators that create energy from configurations in
which all energies `h_b` inside a set `X` vanish. If a small term distinguishes the ground states of
`∑_b h_b`, for example a small mass, then some of the energies do not vanish on all of them. This
file starts from one configuration `p`, and measures an excitation by the energies `h_b` that
vanish on `p`:

* `LGT.PatternGap.excess`: `∑ |l_b|` over the `b` with `h_b(p) = 0`;
* `LGT.PatternGap.vacCut`: the projection on the configurations that agree with `p` in the energies
  inside `X`;
* `LGT.PatternGap.IsCreatorAt`: creators from `p`, with the size `t_b` for every energy;
* `LGT.PatternGap.IsCreatorAt.hasColumn_mul`: if the columns of `V` are at most `v` times the excess
  plus a constant `w`, then `V O` has on `p` the size `v ∑_b t_b + w s`, where the sum is over the
  energies inside `X ∩ Y` only, and `s` is the plain size of `O`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {p : 𝔼 → κ}
  {X Y Z : Finset 𝔼} {V O A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J v w s T : ℝ} {t : B → ℝ}

/-! ### The excess -/

open Classical in
/-- The value of `h_b`, if `h_b` vanishes on `p`. -/
def excessAt (h : B → (𝔼 → κ) → ℝ) (p : 𝔼 → κ) (l : B → ℝ) (b : B) : ℝ :=
  if h b p = 0 then |l b| else 0

omit [DecidableEq 𝔼] in
theorem excessAt_nonneg (l : B → ℝ) (b : B) : 0 ≤ excessAt h p l b := by
  rw [excessAt]
  split_ifs
  exacts [abs_nonneg _, le_rfl]

/-- **The excess**: the sum of the energies that vanish on `p`. -/
def excess [Fintype B] (h : B → (𝔼 → κ) → ℝ) (p : 𝔼 → κ) (l : B → ℝ) : ℝ :=
  ∑ b, excessAt h p l b

omit [DecidableEq 𝔼] in
theorem excess_nonneg [Fintype B] (l : B → ℝ) : 0 ≤ excess h p l :=
  Finset.sum_nonneg fun b _ ↦ excessAt_nonneg l b

omit [DecidableEq 𝔼] in
theorem excess_le_labelEnergy [Fintype B] (l : B → ℝ) : excess h p l ≤ labelEnergy l :=
  Finset.sum_le_sum fun b _ ↦ by
    rw [excessAt]
    split_ifs
    exacts [le_rfl, abs_nonneg _]

theorem excess_self [Fintype B] (X : Finset 𝔼) : excess h p (energyLabel h I X p) = 0 :=
  Finset.sum_eq_zero fun b _ ↦ by
    rw [excessAt]
    split_ifs with h0
    · rw [energyLabel]
      split_ifs
      · rw [h0, abs_zero]
      · exact abs_zero
    · rfl

/-! ### The cut at one configuration -/

/-- The projection on the configurations that agree with `p` in the energies inside `X`. -/
def vacCut (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (p : 𝔼 → κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  labelCut (energyLabel h I X) (energyLabel h I X p)

theorem vacCut_mul_self : vacCut h I p X * vacCut h I p X = vacCut h I p X := labelCut_mul_self _

theorem star_vacCut : star (vacCut h I p X) = vacCut h I p X := (isSelfAdjoint_cut _).star_eq

/-- The projection on the configurations whose energies inside `X` form a label in `Λ X`. -/
def lowCut (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (Λ : Finset 𝔼 → Set (B → ℝ)) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  cut {x | energyLabel h I X x ∈ Λ X}

theorem lowCut_apply_of_mem {Λ : Finset 𝔼 → Set (B → ℝ)} {x : 𝔼 → κ}
    (hx : energyLabel h I X x ∈ Λ X) (ψ : ConfigL2 𝔼 κ) : lowCut h I Λ X ψ x = ψ x :=
  cut_apply_of_mem (B := {x | energyLabel h I X x ∈ Λ X}) hx ψ

theorem lowCut_apply_of_notMem {Λ : Finset 𝔼 → Set (B → ℝ)} {x : 𝔼 → κ}
    (hx : energyLabel h I X x ∉ Λ X) (ψ : ConfigL2 𝔼 κ) : lowCut h I Λ X ψ x = 0 :=
  cut_apply_of_notMem (B := {x | energyLabel h I X x ∈ Λ X}) hx ψ

theorem vacCut_mul_vacCut (hXZ : X ⊆ Z) : vacCut h I p X * vacCut h I p Z = vacCut h I p Z := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut _ _ (labelCut _ _ ψ) x = labelCut _ _ ψ x
  simp only [labelCut_apply]
  by_cases hx : energyLabel h I Z x = energyLabel h I Z p
  · have h2 : energyLabel h I X x = energyLabel h I X p := by
      rw [← restrictLabel_comp hXZ, Function.comp, Function.comp, hx]
    rw [ite_eq_left h2]
  · rw [ite_eq_right hx, ite_self]

/-! ### Creators -/

/-- **A creator from `p` on `X`** with the sizes `t_b`. -/
structure IsCreatorAt (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (p : 𝔼 → κ) (X : Finset 𝔼)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : B → ℝ) : Prop where
  /-- It does not change the energies that are not inside `X`. -/
  admissible : IsAdmissible h I X O
  /-- It acts on `p` only. -/
  mul_vac : O * vacCut h I p X = O
  /-- The sizes. -/
  column : ∀ b, HasColumn (energyLabel h I X) (fun l ↦ excessAt h p l b) O fun _ ↦ t b

theorem IsCreatorAt.nonneg (hO : IsCreatorAt h I p X O t) (b : B) : 0 ≤ t b :=
  (hO.column b).nonneg 0

/-- An operator that acts on `p` only has no other columns. -/
theorem labelCut_mul_eq_zero_of_mul_vac (hO : O * vacCut h I p X = O) {l : B → ℝ}
    (hl : l ≠ energyLabel h I X p) (k : B → ℝ) :
    labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) l = 0 := by
  rw [← hO, mul_assoc, mul_assoc, vacCut, labelCut_mul_of_ne (Ne.symm hl), mul_zero, mul_zero]

variable [Fintype B]

/-- **The sizes for the single energies** from a bound for the excess. -/
theorem exists_sizesAt (hO : IsAdmissible h I X O) (hP : O * vacCut h I p X = O)
    (hT : HasColumn (energyLabel h I X) (excess h p) O fun _ ↦ T) :
    ∃ t : B → ℝ, IsCreatorAt h I p X O t ∧ ∑ b, t b ≤ T := by
  classical
  let f : B → (B → ℝ) → ℝ := fun b k ↦ excessAt h p k b *
    ‖labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) (energyLabel h I X p)‖
  have hf0 : ∀ b k, 0 ≤ f b k := fun b k ↦ mul_nonneg (excessAt_nonneg _ _) (norm_nonneg _)
  have hF : ∀ F : Finset (B → ℝ), ∑ b, ∑ k ∈ F, f b k ≤ T := fun F ↦ by
    refine le_trans (le_of_eq ?_) (hT (energyLabel h I X p) F)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  have hsum : ∀ b, Summable (f b) := fun b ↦ summable_of_sum_le (hf0 b) fun F ↦
    (Finset.single_le_sum (f := fun b ↦ ∑ k ∈ F, f b k)
      (fun b _ ↦ Finset.sum_nonneg fun k _ ↦ hf0 b k) (Finset.mem_univ b)).trans (hF F)
  refine ⟨fun b ↦ ∑' k, f b k, ⟨hO, hP, fun b l F ↦ ?_⟩, ?_⟩
  · by_cases hl : l = energyLabel h I X p
    · subst hl
      exact (hsum b).sum_le_tsum F fun k _ ↦ hf0 b k
    · simp only [labelCut_mul_eq_zero_of_mul_vac hP hl, norm_zero, mul_zero, Finset.sum_const_zero]
      exact tsum_nonneg (hf0 b)
  · have h1 := tendsto_finsetSum Finset.univ fun b _ ↦ (hsum b).hasSum
    exact le_of_tendsto' h1 hF

/-- The excess after a creator, inside another set: only the energies inside both sets count. -/
theorem IsCreatorAt.hasColumn_excess (hO : IsCreatorAt h I p X O t) (hXZ : X ⊆ Z) :
    HasColumn (energyLabel h I Z) (fun l ↦ excess h p (restrictLabel I Y l)) (O * vacCut h I p Z)
      fun _ ↦ ∑ b with I b ⊆ X ∩ Y, t b := by
  classical
  have hR : 0 ≤ ∑ b with I b ⊆ X ∩ Y, t b := Finset.sum_nonneg fun b _ ↦ hO.nonneg b
  intro l F
  have hOZ : O * vacCut h I p Z * vacCut h I p Z = O * vacCut h I p Z := by
    rw [mul_assoc, vacCut_mul_self]
  by_cases hl : l = energyLabel h I Z p
  swap
  · simp only [labelCut_mul_eq_zero_of_mul_vac hOZ hl, norm_zero, mul_zero, Finset.sum_const_zero]
    exact hR
  subst hl
  set σ := energyLabel h I Z p with hσ
  have h3 : ∀ k, labelCut (energyLabel h I Z) k * (O * vacCut h I p Z) *
      labelCut (energyLabel h I Z) σ = labelCut (energyLabel h I Z) k * O *
        labelCut (energyLabel h I Z) σ := fun k ↦ by
    rw [vacCut, ← mul_assoc, mul_assoc _ (labelCut _ _), labelCut_mul_self]
  simp only [h3]
  have h4 : ∀ k, excess h p (restrictLabel I Y k) *
      ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) σ‖ =
      ∑ b with I b ⊆ X ∩ Y, (excessAt h p (restrictLabel I X k) b *
        ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) σ‖) := fun k ↦ by
    by_cases hk : labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) σ = 0
    · simp [hk]
    · rw [← Finset.sum_mul]
      congr 1
      rw [excess, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [excessAt]
      by_cases hp : h b p = 0
      swap
      · rw [ite_eq_right hp, ite_eq_right hp, ite_self]
      rw [ite_eq_left hp, ite_eq_left hp]
      by_cases hbY : I b ⊆ Y
      · by_cases hbX : I b ⊆ X
        · rw [ite_eq_left (Finset.subset_inter hbX hbY), restrictLabel, restrictLabel,
            ite_eq_left hbY, ite_eq_left hbX]
        · have h5 : k b = σ b := hO.admissible.label_eq hXZ hk hbX
          have h6 : σ b = 0 := by
            rw [hσ, energyLabel, hp, ite_self]
          rw [ite_eq_right fun h0 ↦ hbX (h0.trans Finset.inter_subset_left), restrictLabel,
            ite_eq_left hbY, h5, h6, abs_zero]
      · rw [ite_eq_right fun h0 ↦ hbY (h0.trans Finset.inter_subset_right), restrictLabel,
          ite_eq_right hbY, abs_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ h4 k, Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  exact hasColumn_enlarge hO.admissible hXZ (fun l ↦ excessAt_nonneg l b) (hO.column b) σ F

/-- **The product with a creator from `p`.** -/
theorem IsCreatorAt.hasColumn_mul (hO : IsCreatorAt h I p X O t)
    (hs : HasColumn (energyLabel h I X) 1 O fun _ ↦ s) (hV : IsAdmissible h I Y V)
    (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hv : HasColumn (energyLabel h I Y) 1 V fun l ↦ v * excess h p l + w) :
    HasColumn (energyLabel h I (X ∪ Y)) 1 (V * O * vacCut h I p (X ∪ Y))
      fun _ ↦ v * ∑ b with I b ⊆ X ∩ Y, t b + w * s := by
  classical
  set Z := X ∪ Y with hZ
  have hXZ : X ⊆ Z := Finset.subset_union_left
  have hYZ : Y ⊆ Z := Finset.subset_union_right
  have hs0 : 0 ≤ s := hs.nonneg 0
  let g : (B → ℝ) → ℝ := fun l ↦ v * excess h p (restrictLabel I Y l) + w
  have hg0 : ∀ l, 0 ≤ g l := fun l ↦ add_nonneg (mul_nonneg hv0 (excess_nonneg _)) hw0
  have h1 : HasColumn (energyLabel h I Z) 1 V g := hasColumn_enlarge hV hYZ (fun _ ↦ zero_le_one) hv
  have h2 : HasColumn (energyLabel h I Z) g (O * vacCut h I p Z)
      fun _ ↦ v * ∑ b with I b ⊆ X ∩ Y, t b + w * s := by
    intro l F
    have h3 := hO.hasColumn_excess (Y := Y) hXZ l F
    have h4 : ∑ k ∈ F, ‖labelCut (energyLabel h I Z) k * (O * vacCut h I p Z) *
        labelCut (energyLabel h I Z) l‖ ≤ s := by
      have h5 := hasColumn_enlarge hO.admissible hXZ (fun _ ↦ zero_le_one) hs l F
      simp only [Function.comp, Pi.one_apply, one_mul] at h5
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans h5
      by_cases hl : l = energyLabel h I Z p
      · subst hl
        rw [vacCut, ← mul_assoc, mul_assoc _ (labelCut _ _), labelCut_mul_self]
      · rw [labelCut_mul_eq_zero_of_mul_vac (by rw [mul_assoc, vacCut_mul_self]) hl, norm_zero]
        exact norm_nonneg _
    calc _ = v * ∑ k ∈ F, excess h p (restrictLabel I Y k) *
            ‖labelCut (energyLabel h I Z) k * (O * vacCut h I p Z) *
              labelCut (energyLabel h I Z) l‖ +
          w * ∑ k ∈ F, ‖labelCut (energyLabel h I Z) k * (O * vacCut h I p Z) *
              labelCut (energyLabel h I Z) l‖ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [g]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h3 hv0) (mul_le_mul_of_nonneg_left h4 hw0)
  rw [mul_assoc]
  refine h1.mul_of_zero h2 (fun _ ↦ zero_le_one) fun l hl ↦ ?_
  -- a label of weight zero
  refine ext_ketL2_apply fun x y ↦ ?_
  by_contra hne
  have h5 : labelCut (energyLabel h I Z) (energyLabel h I Z x) * V *
      labelCut (energyLabel h I Z) l ≠ 0 := fun h0 ↦ hne (by
    have h6 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) h0
    change labelCut (energyLabel h I Z) (energyLabel h I Z x)
      ((V * labelCut (energyLabel h I Z) l) (ketL2 y)) x = 0 at h6
    rwa [labelCut_apply, ite_eq_left rfl] at h6)
  have h7 := h1 l {energyLabel h I Z x}
  rw [Finset.sum_singleton, hl, Pi.one_apply, one_mul] at h7
  exact h5 (norm_le_zero_iff.1 h7)

/-! ### The inverse of the change of the energy -/

/-- The inverse of the change of the energy inside `X` from `p`, cut off at `J / 2`. -/
def invChange (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (p : 𝔼 → κ) (X : Finset 𝔼) (J : ℝ)
    (hJ : 0 < J) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  mulOp (fun x ↦ (max (labelEnergy (energyLabel h I X x) - labelEnergy (energyLabel h I X p))
    (J / 2))⁻¹) (J / 2)⁻¹ fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.2 ((half_pos hJ).le.trans (le_max_right _ _)))]
    exact inv_anti₀ (half_pos hJ) (le_max_right _ _)

theorem invChange_apply (hJ : 0 < J) (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    invChange h I p X J hJ ψ x = ((max (labelEnergy (energyLabel h I X x) -
      labelEnergy (energyLabel h I X p)) (J / 2))⁻¹ : ℝ) * ψ x := rfl

theorem labelCut_mul_invChange (hJ : 0 < J) (k : B → ℝ) :
    labelCut (energyLabel h I X) k * invChange h I p X J hJ =
      (((max (labelEnergy k - labelEnergy (energyLabel h I X p)) (J / 2))⁻¹ : ℝ) : ℂ) •
        labelCut (energyLabel h I X) k := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut _ k (invChange h I p X J hJ ψ) x = _ * labelCut _ k ψ x
  rw [labelCut_apply, labelCut_apply, invChange_apply]
  by_cases hx : energyLabel h I X x = k
  · rw [ite_eq_left hx, ite_eq_left hx, hx]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

omit [Fintype B] in
/-- The rows of an operator that does not lead to low configurations. -/
theorem labelCut_mul_eq_zero_or {Λ : Finset 𝔼 → Set (B → ℝ)} (hA : lowCut h I Λ X * A = 0)
    (k : B → ℝ) : labelCut (energyLabel h I X) k * A = 0 ∨
      ∃ x, energyLabel h I X x = k ∧ energyLabel h I X x ∉ Λ X := by
  classical
  by_cases h0 : ∃ x, energyLabel h I X x = k ∧ energyLabel h I X x ∉ Λ X
  · exact .inr h0
  · push Not at h0
    refine .inl (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_))
    change labelCut _ k (A ψ) x = 0
    rw [labelCut_apply]
    split_ifs with hx
    · have h1 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) hA
      change lowCut h I Λ X (A ψ) x = 0 at h1
      rwa [lowCut_apply_of_mem (h0 x hx)] at h1
    · rfl

/-- **The inverse of the change of the energy turns the plain size into the size with the excess as
a weight**, if the excess is at most twice the change of the energy. -/
theorem hasColumn_invChange_mul (hJ : 0 < J) {Λ : Finset 𝔼 → Set (B → ℝ)}
    (hP : lowCut h I Λ X * A = 0)
    (hΛ : ∀ x, energyLabel h I X x ∉ Λ X → excess h p (energyLabel h I X x) ≤
      2 * (labelEnergy (energyLabel h I X x) - labelEnergy (energyLabel h I X p)))
    {g : (B → ℝ) → ℝ} (hA : HasColumn (energyLabel h I X) 1 A g) :
    HasColumn (energyLabel h I X) (excess h p) (invChange h I p X J hJ * A) fun l ↦ 2 * g l := by
  intro l F
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA l F) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h0 : 0 < max (labelEnergy k - labelEnergy (energyLabel h I X p)) (J / 2) :=
    (half_pos hJ).trans_le (le_max_right _ _)
  rw [← mul_assoc, labelCut_mul_invChange, smul_mul_assoc, smul_mul_assoc, norm_smul, ← mul_assoc,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le), ← mul_assoc]
  rcases labelCut_mul_eq_zero_or hP k with h1 | ⟨x, rfl, hx⟩
  · rw [h1, zero_mul, norm_zero, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Pi.one_apply, mul_one, ← div_eq_mul_inv, div_le_iff₀ h0]
    exact (hΛ x hx).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)

/-- The plain size of a creator whose final labels are not low. -/
theorem IsCreatorAt.one_column (hO : IsCreatorAt h I p X O t) {Λ : Finset 𝔼 → Set (B → ℝ)}
    (hP : lowCut h I Λ X * O = 0) (hJ : 0 < J)
    (hΛ : ∀ x, energyLabel h I X x ∉ Λ X → J ≤ excess h p (energyLabel h I X x)) :
    HasColumn (energyLabel h I X) 1 O fun _ ↦ (∑ b, t b) / J := fun l F ↦ by
  classical
  rw [le_div_iff₀ hJ]
  calc (∑ k ∈ F, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X) k * O *
        labelCut (energyLabel h I X) l‖) * J
      ≤ ∑ k ∈ F, ∑ b, excessAt h p k b * ‖labelCut (energyLabel h I X) k * O *
          labelCut (energyLabel h I X) l‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← Finset.sum_mul, Pi.one_apply, one_mul, mul_comm]
        by_cases hk : labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) l = 0
        · rw [hk, norm_zero, mul_zero, mul_zero]
        · obtain ⟨x, y, hx, -, hxy⟩ := exists_of_labelCut_ne_zero hk
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← hx]
          refine hΛ x fun h0 ↦ hxy ?_
          have h1 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) hP
          change lowCut h I Λ X (O (ketL2 y)) x = 0 at h1
          rwa [lowCut_apply_of_mem h0] at h1
    _ ≤ ∑ b, t b := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun b _ ↦ hO.column b l F

end PatternGap

end LGT

end
