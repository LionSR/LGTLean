/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumExchange

/-!
# The creators from the two vacua are almost exchanged by the symmetry

Let `C` exchange the vacuum `a` and the false vacuum `q` up to a small mass `μ`
(`LGT.PatternGap.IsExchange`), and let `O^a`, `O^q` be the creators from `a` and from `q` that solve
the linear equations of the block-diagonalization (`LGT.PatternGap.IsCreatorPair`). For `μ = 0` one
has `O^q = C O^a C*`. This file proves that the difference is of the order `μ`
(`LGT.PatternGap.IsCreatorPair.exists_difference`), if the terms of the Hamiltonian are invariant
under `C` up to terms of the order `μ`.

*Proof.* `O^q_X - C O^a_X C*` solves the linear equation above `q` with a source of the order `μ`.
The source contains the change of the energy under `C`, which is `μ |X|`; the factor `|X|` costs a
part `δ` of the exponential weight. The solution of the equation is unique.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J θ μ : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop}
  {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : Finset 𝔼 → (B → ℝ) → B → ℝ}
  {V K Oa Oq : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k r d : Finset 𝔼 → ℝ}
  {ta tq : Finset 𝔼 → B → ℝ} {c δ A u ρ : ℝ} {ω : B → ℝ}

/-! ### Preparations -/

omit [Fintype 𝔼] [Fintype B] in
/-- The columns of a cut. -/
theorem hasColumn_vacCut (p : 𝔼 → κ) (X : Finset 𝔼) :
    HasColumn (energyLabel h I X) 1 (vacCut h I p X) fun _ ↦ 1 := by
  classical
  intro l F
  refine (Finset.sum_le_sum (g := fun k ↦ if k = l then (1 : ℝ) else 0) fun k _ ↦ ?_).trans ?_
  · rw [Pi.one_apply, one_mul, mul_assoc, vacCut_mul_labelCut]
    by_cases hk : k = l
    · rw [ite_eq_left hk]
      split_ifs
      · rw [hk, labelCut_mul_self]; exact norm_labelCut_le _
      · rw [mul_zero, norm_zero]; exact zero_le_one
    · rw [ite_eq_right hk]
      split_ifs
      · rw [labelCut_mul_of_ne hk, norm_zero]
      · rw [mul_zero, norm_zero]
  · rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num

omit [Fintype 𝔼] [Fintype B] in
theorem hasColumn_one (X : Finset 𝔼) : HasColumn (energyLabel h I X) 1
    (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) fun _ ↦ 1 := by
  classical
  intro l F
  refine (Finset.sum_le_sum (g := fun k ↦ if k = l then (1 : ℝ) else 0) fun k _ ↦ ?_).trans ?_
  · rw [Pi.one_apply, one_mul, mul_one]
    by_cases hk : k = l
    · rw [ite_eq_left hk, hk, labelCut_mul_self]; exact norm_labelCut_le _
    · rw [ite_eq_right hk, labelCut_mul_of_ne hk, norm_zero]
  · rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num

omit [Fintype 𝔼] in
theorem IsCreatorAt.sub {p : 𝔼 → κ} {X : Finset 𝔼} {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {t t' : B → ℝ} (hO : IsCreatorAt ω h I p X O t) (hO' : IsCreatorAt ω h I p X O' t') :
    IsCreatorAt ω h I p X (O - O') (t + t') where
  admissible := by
    have h1 := hO.admissible.add (hO'.admissible.smul (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg] at h1
  mul_vac := by rw [sub_mul, hO.mul_vac, hO'.mul_vac]
  column b := by
    have h1 := HasColumn.add (hO.column b) (HasColumn.smul (hO'.column b) (-1))
      fun l ↦ excessAt_nonneg l b
    rw [neg_one_smul, ← sub_eq_add_neg] at h1
    exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one, one_mul]; rfl)

/-- The sizes of the linear terms are bounded by those of a commutator. -/
theorem linearSizeAt_le_commSize {v w : Finset 𝔼 → ℝ} {t : Finset 𝔼 → B → ℝ} (hJ : 0 < J)
    (hv : ∀ Y, 0 ≤ v Y) (hw : ∀ Y, 0 ≤ w Y) (ht : ∀ X b, 0 ≤ t X b) (Z : Finset 𝔼) :
    linearSizeAt I Sm J v w t Z ≤
      commSize (fun X ↦ ∑ b, t X b) (fun Y ↦ v Y + w Y / J) Z := by
  classical
  rw [linearSizeAt, commSize]
  refine Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦ ?_
  have h1 : ∑ b with I b ⊆ X ∩ Y, t X b ≤ ∑ b, t X b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ ↦ ht X b
  have h2 : 0 ≤ ∑ b, t X b := Finset.sum_nonneg fun b _ ↦ ht X b
  by_cases h3 : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
  · rw [ite_eq_left h3]
    have h5 : (∑ b, t X b) * (v Y + w Y / J) =
        v Y * ∑ b, t X b + w Y * ((∑ b, t X b) / J) := by ring
    split_ifs
    · rw [h5]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (hv Y)) le_rfl
    · exact mul_nonneg h2 (add_nonneg (hv Y) (div_nonneg (hw Y) hJ.le))
  · rw [ite_eq_right h3, ite_eq_right fun h4 ↦ h3 ⟨h4.1, h4.2.1⟩]

omit [Fintype 𝔼] in
/-- **The conjugation of a function of the energies.** -/
theorem IsExchange.conj_diagonal (hC : IsExchange ω h I μ a q Sm 𝒞 C f) {X : Finset 𝔼} (hX : Sm X)
    {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {g : (B → ℝ) → ℂ}
    (hD : ∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    conj C D ψ x = g (f X (energyLabel h I X x)) * ψ x := by
  classical
  set k := energyLabel h I X x with hk
  have h1 : labelCut (energyLabel h I X) (f X k) * D =
      g (f X k) • labelCut (energyLabel h I X) (f X k) := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun y ↦ ?_)
    change labelCut _ _ (D ψ) y = g (f X k) * labelCut _ _ ψ y
    rw [labelCut_apply, labelCut_apply, hD]
    split_ifs with hy
    · rw [hy]
    · rw [mul_zero]
  have h2 : labelCut (energyLabel h I X) k * conj C D =
      g (f X k) • labelCut (energyLabel h I X) k := by
    have h3 : labelCut (energyLabel h I X) k =
        conj C (labelCut (energyLabel h I X) (f X k)) := by
      rw [hC.cut X hX, hC.involutive X]
    rw [h3, ← conj_mul hC.star_mul_self, h1, conj_smul]
  have h4 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) h2
  change labelCut _ k (conj C D ψ) x = g (f X k) * labelCut _ k ψ x at h4
  rwa [labelCut_apply, ite_eq_left rfl, labelCut_apply, ite_eq_left rfl] at h4

/-- The linear terms are linear in the creators. -/
theorem linearTermAt_sub (p : 𝔼 → κ) (W O O' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (Z : Finset 𝔼) : linearTermAt h I p Sm W (fun X ↦ O X - O' X) Z =
      linearTermAt h I p Sm W O Z - linearTermAt h I p Sm W O' Z := by
  simp only [linearTermAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · noncomm_ring
  · rw [sub_zero]

theorem conj_sum (s : Finset (Finset 𝔼)) (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    conj C (∑ X ∈ s, T X) = ∑ X ∈ s, conj C (T X) := by
  simp only [conj, Finset.mul_sum, Finset.sum_mul]

/-! ### The difference -/

open Classical in
/-- **The creators from the two vacua differ by a term of the order `μ`.** Let the interaction `V`
and the creators `K` be invariant under the symmetry up to terms with a factor `μ / J`, in small
sets. Then `O^q_X - C O^a_X C*` is a creator from `q` with a size of the order `(μ / J) (u J / δ)`,
where `u` is the size of `K`. The same holds for the terms of the two linear equations. A part `δ`
of the exponential weight is lost. -/
theorem IsCreatorPair.exists_difference {hJ : 0 < J} {hθJ : 0 < θ * J}
    (hO : IsCreatorPair ω h I J θ a q Sm Λ 𝒞 V K d hJ hθJ c (4 * (u * J)) Oa Oq ta tq)
    (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ)
    (hC : IsExchange ω h I μ a q Sm 𝒞 C f) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hμ : 0 ≤ μ) (hI : ∀ b, (I b).Nonempty) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : δ ≤ c)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X))
    (hVL : ∀ X, V X * lowCut h I Λ X = 0)
    (hr : ∀ X, 0 ≤ r X) (hd : ∀ X, |d X| ≤ μ * r X) (hd0 : ∀ X, ¬Sm X → d X = 0)
    (hde : d ∅ = 0)
    (hdm : ∀ X, (d X : ℂ) • 1 ∈ 𝒞 X) (hvw : HasWeight c v A)
    (hvw' : HasWeight c (fun X ↦ X.card * v X) A) (hrw : HasWeight c r ρ)
    (hrw' : HasWeight c (fun X ↦ X.card * r X) ρ) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 32) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ θ / 32) (hK : ∀ X, K X ∈ 𝒞 X) (hKL : ∀ X, K X * lowCut h I Λ X = K X)
    (hLK : ∀ X, lowCut h I Λ X * K X = 0) (hk0 : ∀ X, 0 ≤ k X) (hkw : HasWeight c k u)
    (hu : 0 ≤ u)
    (hVδ : ∀ X, Sm X → HasEnergyColumn h I J X (V X - conj C (V X)) (μ / J * v X))
    (hKδ : ∀ X, Sm X → HasColumn (energyLabel h I X) 1 (K X - conj C (K X))
      fun _ ↦ μ / J * (k X * J)) :
    ∃ (E : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : Finset 𝔼 → B → ℝ) (z : Finset 𝔼 → ℝ),
      (∀ X, E X = if Sm X then Oq X - conj C (Oa X) else 0) ∧ (∀ X, E X ∈ 𝒞 X) ∧
      (∀ X, IsCreatorAt ω h I q X (E X) (t X)) ∧ (∀ X, lowCut h I Λ X * E X = 0) ∧
      (∀ e, ∑ X with e ∈ X, Real.exp ((c - δ) * X.card) * ∑ b, t X b ≤
        44 * (μ / J * (u * J / δ))) ∧
      (∀ X, 0 ≤ z X) ∧ HasWeight (c - δ) z (13 * (μ / J * (u * J / δ))) ∧
      ∀ X, Sm X → HasColumn (energyLabel h I X) 1
        (linearTermAt h I q Sm (fromShift h I q V d) Oq X -
          conj C (linearTermAt h I a (fun _ ↦ True) (withShift h I q V d) Oa X)) fun _ ↦ z X := by
  set m := μ / J with hm
  have hm0 : 0 ≤ m := div_nonneg hμ hJ.le
  have hmJ : m * J = μ := by rw [hm]; field_simp
  have hc0 : 0 ≤ c := hδ.le.trans hc
  have hCC := hC.star_mul_self
  have hv0 := hV.nonneg
  have huJ : 0 ≤ u * J := mul_nonneg hu hJ.le
  have hρ1 : ρ ≤ 1 / 32 := hρ.trans (by linarith)
  have hρθ : ρ / θ ≤ 1 / 32 := by rw [div_le_iff₀ hθ]; linarith
  have hρθ0 : 0 ≤ ρ / θ := div_nonneg hρ0 hθ.le
  have hlow0 : lowCut h I Λ ∅ = 1 := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    refine lowCut_apply_of_mem (hp.mem_a ∅ ?_) ψ
    funext b
    have h1 : ¬I b ⊆ ∅ := fun h0 ↦ Finset.not_nonempty_empty ((hI b).mono h0)
    rw [energyLabel, energyLabel, ite_eq_right h1, ite_eq_right h1]
  have hK0 : K ∅ = 0 := by have h1 := hLK ∅; rwa [hlow0, one_mul] at h1
  have hV0 : V ∅ = 0 := by have h1 := hVL ∅; rwa [hlow0, mul_one] at h1
  have hOa0 : Oa ∅ = 0 := by have h1 := hO.low_a ∅; rwa [hlow0, one_mul] at h1
  -- the cut on the low configurations is invariant
  have hcL : ∀ X, Sm X → X.Nonempty → conj C (lowCut h I Λ X) = lowCut h I Λ X :=
    fun X hX hne ↦ hC.conj_lowCut hp hX hne
  have hc00 : conj C (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 0 := by simp [conj]
  have hLconj : ∀ X, Sm X → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, (X = ∅ → T = 0) →
      lowCut h I Λ X * T = 0 → lowCut h I Λ X * conj C T = 0 := fun X hX T hT0 hT ↦ by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · rw [hT0 rfl, hc00, mul_zero]
    · rw [← hcL X hX hne, ← conj_mul hCC, hT, hc00]
  have hLconj' : ∀ X, Sm X → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, (X = ∅ → T = 0) →
      T * lowCut h I Λ X = 0 → conj C T * lowCut h I Λ X = 0 := fun X hX T hT0 hT ↦ by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · rw [hT0 rfl, hc00, zero_mul]
    · rw [← hcL X hX hne, ← conj_mul hCC, hT, hc00]
  -- the conjugated creators, on small sets
  let O' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    if Sm X then conj C (Oa X) else 0
  have hO's : ∀ X, Sm X → O' X = conj C (Oa X) := fun X hX ↦ ite_eq_left hX
  have hO'n : ∀ X, ¬Sm X → O' X = 0 := fun X hX ↦ ite_eq_right hX
  have hta : ∀ X b, 0 ≤ ta X b := fun X b ↦ (hO.creator_a X).nonneg b
  have htq : ∀ X b, 0 ≤ tq X b := fun X b ↦ (hO.creator_q X).nonneg b
  have hO'm : ∀ X, O' X ∈ 𝒞 X := fun X ↦ by
    by_cases hX : Sm X
    · rw [hO's X hX]; exact hC.mem X _ (hO.mem_a X)
    · rw [hO'n X hX]; exact Submodule.zero_mem _
  have hO'c : ∀ X, IsCreatorAt ω h I q X (O' X) (ta X) := fun X ↦ by
    by_cases hX : Sm X
    · rw [hO's X hX]
      exact hC.isCreatorAt hX (h𝒞.admissible X _ (hC.mem X _ (hO.mem_a X))) (hO.creator_a X)
    · rw [hO'n X hX]
      exact ⟨h𝒞.admissible X _ (Submodule.zero_mem _), zero_mul _, fun b ↦
        HasColumn.zero fun _ ↦ hta X b⟩
  have hLO' : ∀ X, lowCut h I Λ X * O' X = 0 := fun X ↦ by
    by_cases hX : Sm X
    · rw [hO's X hX]
      exact hLconj X hX _ (fun h0 ↦ by rw [h0, hOa0]) (hO.low_a X)
    · rw [hO'n X hX, mul_zero]
  have hsa0 : ∀ X, 0 ≤ ∑ b, ta X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ hta X b
  have hO'1 : ∀ X, HasColumn (energyLabel h I X) 1 (O' X) fun _ ↦ (∑ b, ta X b) / J := fun X ↦ by
    by_cases hX : Sm X
    · exact (hO'c X).one_column (hLO' X) hJ fun x hx ↦ hp.gap_small X x hX hx
    · rw [hO'n X hX]
      exact HasColumn.zero fun _ ↦ div_nonneg (hsa0 X) hJ.le
  -- the operators of the two equations
  let W := withShift h I q V d
  let W' := fromShift h I q V d
  have hdP : ∀ X, (d X : ℂ) • vacCut h I q X ∈ 𝒞 X := fun X ↦ by
    have h1 := h𝒞.vacCut_mul_mem q (hdm X)
    rwa [mul_smul_comm, mul_one] at h1
  have hWm : ∀ X, W X ∈ 𝒞 X := fun X ↦ Submodule.add_mem _ (hV.mem X) (hdP X)
  have hW'm : ∀ X, W' X ∈ 𝒞 X := fun X ↦ Submodule.sub_mem _ (hWm X) (hdm X)
  let D : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun Y ↦
    if Sm Y then W' Y - conj C (W Y) else 0
  have hDm : ∀ X, D X ∈ 𝒞 X := fun X ↦ by
    change (if Sm X then _ else _) ∈ _
    split_ifs
    exacts [Submodule.sub_mem _ (hW'm X) (hC.mem X _ (hWm X)), Submodule.zero_mem _]
  have hDcol : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (D Y)
      fun l ↦ 2 * (m * v Y) * excess ω h I q Y l + 3 * |d Y| := fun Y hY ↦ by
    have h1 : D Y = (V Y - conj C (V Y) + ((0 : ℝ) : ℂ) • vacCut h I q Y - ((0 : ℝ) : ℂ) • 1) +
        ((d Y : ℂ) • vacCut h I q Y + ((-(d Y : ℂ)) • 1 + (-(d Y : ℂ)) • vacCut h I a Y)) := by
      change (if Sm Y then _ else _) = _
      rw [ite_eq_left hY]
      change V Y + (d Y : ℂ) • vacCut h I q Y - (d Y : ℂ) • 1 -
        conj C (V Y + (d Y : ℂ) • vacCut h I q Y) = _
      rw [conj_add, conj_smul, hC.conj_vacCut' hY, Complex.ofReal_zero, zero_smul, zero_smul,
        neg_smul, neg_smul]
      abel
    have hVL' : (V Y - conj C (V Y)) * lowCut h I Λ Y = 0 := by
      rw [sub_mul, hVL, hLconj' Y hY _ (fun h0 ↦ by rw [h0, hV0]) (hVL Y), sub_zero]
    have h2 := hasColumn_withShift_small (δ := 0) hp hJ hY (mul_nonneg hm0 (hv0 Y)) (hVδ Y hY) hVL'
    have h3 := HasColumn.add ((hasColumn_vacCut (h := h) (I := I) q Y).smul (d Y : ℂ))
      (HasColumn.add ((hasColumn_one (h := h) (I := I) Y).smul (-(d Y : ℂ)))
        ((hasColumn_vacCut (h := h) (I := I) a Y).smul (-(d Y : ℂ))) fun _ ↦ zero_le_one)
          fun _ ↦ zero_le_one
    rw [h1]
    refine (HasColumn.add h2 h3 fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_zero]
    ring
  -- the source of the equation
  have hwa0 : ∀ Z, weightedEnergy ω (energyLabel h I Z a) = 0 := fun Z ↦ by
    rw [hp.label_zero]; simp [weightedEnergy]
  let φ : Finset 𝔼 → (B → ℝ) → ℝ := fun Z l ↦ weightedEnergy ω (f Z l) - weightedEnergy ω l +
    weightedEnergy ω (energyLabel h I Z q)
  have hφ : ∀ Z, Sm Z → ∀ x, |φ Z (energyLabel h I Z x)| ≤ 2 * (μ * Z.card) := fun Z hZ x ↦ by
    have h1 := hC.energy Z hZ x
    have h2 := hC.energy Z hZ a
    rw [hC.vacuum Z hZ, hwa0, sub_zero] at h2
    exact (abs_add_le _ _).trans (by linarith)
  let M : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun Z ↦
    if hZ : Sm Z then mulOp (fun x ↦ φ Z (energyLabel h I Z x)) (2 * (μ * Z.card)) (hφ Z hZ) else 0
  have hMa : ∀ Z, Sm Z → ∀ ψ x, M Z ψ x = (φ Z (energyLabel h I Z x) : ℂ) * ψ x :=
    fun Z hZ ψ x ↦ by
    change (if hZ : Sm Z then _ else _ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ x = _
    rw [dite_eq_left hZ]; rfl
  let G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun Z ↦
    if Sm Z then (K Z - conj C (K Z)) * vacCut h I q Z - linearTermAt h I q Sm D O' Z +
      M Z * O' Z else 0
  let g : Finset 𝔼 → ℝ := fun Z ↦ m * (k Z * J) +
    commSize (fun X ↦ ∑ b, ta X b) (fun Y ↦ 3 * m * (v Y + r Y)) Z +
      2 * m * (Z.card * ∑ b, ta Z b)
  have hdJ : ∀ Y, |d Y| / J ≤ m * r Y := fun Y ↦ by
    rw [div_le_iff₀ hJ]
    calc |d Y| ≤ μ * r Y := hd Y
      _ = _ := by rw [← hmJ]; ring
  have hvr0 : ∀ Y, 0 ≤ 3 * m * (v Y + r Y) := fun Y ↦ by
    have := hv0 Y; have := hr Y; positivity
  have hg0 : ∀ Z, 0 ≤ g Z := fun Z ↦ by
    have h1 := commSize_nonneg hsa0 hvr0 Z
    have h2 := hk0 Z
    have h3 := hsa0 Z
    positivity
  -- products with the cut on the low configurations
  have hcomm : ∀ (p : 𝔼 → κ) (X Z : Finset 𝔼),
      lowCut h I Λ Z * vacCut h I p X = vacCut h I p X * lowCut h I Λ Z := fun p X Z ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change lowCut h I Λ Z (labelCut _ _ ψ) x = labelCut _ _ (lowCut h I Λ Z ψ) x
    by_cases hx : energyLabel h I Z x ∈ Λ Z
    · rw [lowCut_apply_of_mem hx, labelCut_apply, labelCut_apply, lowCut_apply_of_mem hx]
    · rw [lowCut_apply_of_notMem hx, labelCut_apply, lowCut_apply_of_notMem hx, ite_self]
  have hLV : ∀ X, lowCut h I Λ X * V X = 0 := fun X ↦ by
    have h1 := congrArg star (hVL X)
    rwa [star_mul, IsVacuumPair.star_lowCut, (hVs X).star_eq, star_zero] at h1
  have hdS : ∀ X ∉ 𝒮, d X = 0 := fun X hX ↦ h𝒞.eq_zero_of_notMem hX (hdm X)
  have hVS : ∀ X ∉ 𝒮, V X = 0 := fun X hX ↦ h𝒞.eq_zero X hX _ (hV.mem X)
  have hlowT : ∀ (X Y : Finset 𝔼) (e e' : ℂ) (p : 𝔼 → κ) (N T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      (X ∩ Y).Nonempty → (Y ∉ 𝒮 → N = 0 ∧ e = 0 ∧ e' = 0) → lowCut h I Λ Y * N = 0 →
        lowCut h I Λ X * T = 0 →
        lowCut h I Λ (X ∪ Y) * ((N + e • vacCut h I p Y - e' • 1) * T) = 0 :=
    fun X Y e e' p N T hXY hY0 hN hT ↦ by
    by_cases hX : X ∈ 𝒮
    swap
    · rw [hp.lowCut_of_notMem hX, one_mul] at hT
      rw [hT, mul_zero, mul_zero]
    by_cases hY : Y ∈ 𝒮
    swap
    · obtain ⟨h1, h2, h3⟩ := hY0 hY
      rw [h1, h2, h3, zero_smul, zero_smul, add_zero, sub_zero, zero_mul, mul_zero]
    have hU := h𝒞.union_mem X hX Y hY hXY
    have h1 := hp.lowCut_mul_eq_zero hU (Finset.subset_union_right (s₁ := X)) hN
    have h2 := hp.lowCut_mul_eq_zero hU (Finset.subset_union_left (s₂ := Y)) hT
    rw [sub_mul, add_mul, mul_sub, mul_add, ← mul_assoc, h1, zero_mul, zero_add, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc, hcomm, mul_assoc, h2, mul_zero, smul_zero, smul_mul_assoc,
      one_mul, mul_smul_comm, h2, smul_zero, sub_zero]
  have hΛW : ∀ X Y, (X ∩ Y).Nonempty → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * T = 0 → lowCut h I Λ (X ∪ Y) * (W Y * T) = 0 := fun X Y hXY T hT ↦ by
    have h1 := hlowT X Y (d Y) 0 q (V Y) T hXY
      (fun hY ↦ ⟨hVS Y hY, by rw [hdS Y hY, Complex.ofReal_zero], rfl⟩) (hLV Y) hT
    rwa [zero_smul, sub_zero] at h1
  have hΛW' : ∀ X Y, (X ∩ Y).Nonempty → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * T = 0 → lowCut h I Λ (X ∪ Y) * (W' Y * T) = 0 := fun X Y hXY T hT ↦
    hlowT X Y (d Y) (d Y) q (V Y) T hXY (fun hY ↦ ⟨hVS Y hY, by
      rw [hdS Y hY, Complex.ofReal_zero], by rw [hdS Y hY, Complex.ofReal_zero]⟩) (hLV Y) hT
  have hΛVD : ∀ X Y, (X ∩ Y).Nonempty → Sm (X ∪ Y) → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * T = 0 → lowCut h I Λ (X ∪ Y) * (D Y * T) = 0 := by
    intro X Y hne hXY T hT
    have hY := hp.small_mono Y _ Finset.subset_union_right hXY
    have h1 := hlowT X Y (d Y) 0 a (conj C (V Y)) T hne
      (fun hY ↦ ⟨by rw [hVS Y hY, hc00], by rw [hdS Y hY, Complex.ofReal_zero], rfl⟩)
      (hLconj Y hY _ (fun h0 ↦ by rw [h0, hV0]) (hLV Y)) hT
    have h2 : D Y = W' Y - conj C (W Y) := ite_eq_left hY
    have h3 : conj C (W Y) = conj C (V Y) + (d Y : ℂ) • vacCut h I a Y - (0 : ℂ) • 1 := by
      change conj C (V Y + (d Y : ℂ) • vacCut h I q Y) = _
      rw [conj_add, conj_smul, hC.conj_vacCut' hY, zero_smul, sub_zero]
    rw [h2, sub_mul, mul_sub, hΛW' X Y hne T hT, h3, h1, sub_zero]
  have hMcomm : ∀ Z, Sm Z → ∀ (l : B → ℝ), labelCut (energyLabel h I Z) l * M Z =
      M Z * labelCut (energyLabel h I Z) l := fun Z hZ l ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change labelCut _ l (M Z ψ) x = M Z (labelCut _ l ψ) x
    rw [labelCut_apply, hMa Z hZ, hMa Z hZ, labelCut_apply]
    split_ifs
    · rfl
    · rw [mul_zero]
  have hLM : ∀ Z, Sm Z → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, lowCut h I Λ Z * T = 0 →
      lowCut h I Λ Z * (M Z * T) = 0 := fun Z hZ T hT ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change lowCut h I Λ Z (M Z (T ψ)) x = 0
    by_cases hx : energyLabel h I Z x ∈ Λ Z
    · have h1 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) hT
      change lowCut h I Λ Z (T ψ) x = 0 at h1
      rw [lowCut_apply_of_mem hx] at h1
      rw [lowCut_apply_of_mem hx, hMa Z hZ, h1, mul_zero]
    · exact lowCut_apply_of_notMem hx _
  have hLlin : ∀ Z, lowCut h I Λ Z * linearTermAt h I q Sm D O' Z = 0 :=
    lowCut_mul_linearTermAt hΛVD hLO'
  have hLKK : ∀ Z, Sm Z → lowCut h I Λ Z * (K Z - conj C (K Z)) = 0 := fun Z hZ ↦ by
    rw [mul_sub, hLK, hLconj Z hZ _ (fun h0 ↦ by rw [h0, hK0]) (hLK Z), sub_zero]
  have hGs : ∀ Z, Sm Z → G Z = (K Z - conj C (K Z)) * vacCut h I q Z -
      linearTermAt h I q Sm D O' Z + M Z * O' Z := fun Z hZ ↦ ite_eq_left hZ
  have hGn : ∀ Z, ¬Sm Z → G Z = 0 := fun Z hZ ↦ ite_eq_right hZ
  have hGL : ∀ Z, lowCut h I Λ Z * G Z = 0 := by
    intro Z
    by_cases hZ : Sm Z
    · rw [hGs Z hZ, mul_add, mul_sub, ← mul_assoc, hLKK Z hZ, zero_mul, hLlin, sub_zero, zero_add]
      exact hLM Z hZ _ (hLO' Z)
    · rw [hGn Z hZ, mul_zero]
  have hDlin : ∀ Z, HasColumn (energyLabel h I Z) 1 (linearTermAt h I q Sm D O' Z)
      fun _ ↦ commSize (fun X ↦ ∑ b, ta X b) (fun Y ↦ 3 * m * (v Y + r Y)) Z := by
    intro Z
    have h2 := hasColumn_linearTermAt hJ (V := D) (O := O') (v := fun Y ↦ 2 * (m * v Y))
      (w := fun Y ↦ 3 * |d Y|) (fun Y ↦ h𝒞.admissible Y _ (hDm Y))
      (fun Y ↦ mul_nonneg zero_le_two (mul_nonneg hm0 (hv0 Y)))
      (fun Y ↦ mul_nonneg (by norm_num) (abs_nonneg _)) hp.small_mono hDcol
      (Λ := fun X ↦ if Sm X then Λ X else Set.univ) (p := q) (t := ta) (fun X x hx ↦ by
        by_cases hX : Sm X
        · rw [ite_eq_left hX] at hx; exact hp.gap_small X x hX hx
        · rw [ite_eq_right hX] at hx; exact absurd (Set.mem_univ _) hx) hO'c (fun X ↦ by
        by_cases hX : Sm X
        · have h3 : lowCut h I (fun X ↦ if Sm X then Λ X else Set.univ) X = lowCut h I Λ X := by
            rw [lowCut, lowCut, ite_eq_left hX]
          rw [h3]; exact hLO' X
        · rw [hO'n X hX, mul_zero]) Z
    have h3 : linearSizeAt I Sm J (fun Y ↦ 2 * (m * v Y)) (fun Y ↦ 3 * |d Y|) ta Z ≤
        commSize (fun X ↦ ∑ b, ta X b) (fun Y ↦ 3 * m * (v Y + r Y)) Z := by
      refine (linearSizeAt_le_commSize hJ (fun Y ↦ mul_nonneg zero_le_two (mul_nonneg hm0 (hv0 Y)))
        (fun Y ↦ mul_nonneg (by norm_num) (abs_nonneg _)) hta Z).trans ?_
      refine Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦ ?_
      split_ifs
      · refine mul_le_mul_of_nonneg_left ?_ (hsa0 X)
        have h4 := hdJ Y
        have h5 : 3 * |d Y| / J = 3 * (|d Y| / J) := by ring
        have h6 := mul_nonneg hm0 (hv0 Y)
        change 2 * (m * v Y) + 3 * |d Y| / J ≤ 3 * m * (v Y + r Y)
        rw [h5]
        linarith
      · exact le_rfl
    exact h2.mono fun _ ↦ h3
  have hGcol : ∀ Z, HasColumn (energyLabel h I Z) 1 (G Z) fun _ ↦ g Z := by
    intro Z
    by_cases hZ : Sm Z
    swap
    · rw [hGn Z hZ]; exact HasColumn.zero fun _ ↦ hg0 Z
    have h1 := hasColumn_mul_vacCut (p := q) (hKδ Z hZ)
    have h2' := hDlin Z
    have h4 : HasColumn (energyLabel h I Z) 1 (M Z * O' Z)
        fun _ ↦ 2 * m * (Z.card * ∑ b, ta Z b) := fun l F ↦ by
      have h5 : ‖M Z‖ ≤ 2 * (μ * Z.card) := by
        have h6 : M Z = mulOp (fun x ↦ φ Z (energyLabel h I Z x)) (2 * (μ * Z.card)) (hφ Z hZ) :=
          dite_eq_left hZ
        rw [h6, mulOp]
        refine (LinearMap.mkContinuous_norm_le' _ _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        exact max_le le_rfl (by positivity)
      have h6 := hO'1 Z l F
      simp only [Pi.one_apply, one_mul] at h6 ⊢
      calc _ ≤ ∑ k' ∈ F, 2 * (μ * Z.card) * ‖labelCut (energyLabel h I Z) k' * O' Z *
              labelCut (energyLabel h I Z) l‖ := by
            refine Finset.sum_le_sum fun k' _ ↦ ?_
            rw [← mul_assoc, hMcomm Z hZ, mul_assoc, mul_assoc, ← mul_assoc (labelCut _ k')]
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
        _ ≤ 2 * (μ * Z.card) * ((∑ b, ta Z b) / J) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by rw [← hmJ]; field_simp
    have h7 := HasColumn.add (HasColumn.add h1 (HasColumn.smul h2' (-1))
      fun _ ↦ zero_le_one) h4 fun _ ↦ zero_le_one
    rw [neg_one_smul, ← sub_eq_add_neg] at h7
    rw [hGs Z hZ]
    exact h7.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one, one_mul])
  have hcsw : HasWeight (c - δ) (commSize (fun X ↦ ∑ b, ta X b) fun Y ↦ 3 * m * (v Y + r Y))
      (2 * (m * (u * J / δ))) := by
    have h2 : HasWeight c (fun Y ↦ 3 * m * (v Y + r Y)) (3 * m * (A + ρ)) :=
      (hvw.add hrw).const_mul (by positivity)
    refine (hasWeight_commSize (c := c) (by linarith) hδ hsa0 hvr0 hO.weight_a h2
      (by positivity) (by positivity)).mono (fun Z ↦ commSize_nonneg hsa0 hvr0 Z) le_rfl ?_
    have h7 : 2 * (4 * (u * J)) * (3 * m * (A + ρ)) / δ = 24 * (A + ρ) * (m * (u * J / δ)) := by
      ring
    rw [h7]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hgw : ∀ e, ∑ Z with e ∈ Z, Real.exp ((c - δ) * Z.card) * g Z ≤ 11 * (m * (u * J / δ)) := by
    intro e
    have h1 : HasWeight (c - δ) (fun Z ↦ m * J * k Z) (m * J * u) :=
      (hkw.mono hk0 (by linarith) le_rfl).const_mul (by positivity)
    have h2 : HasWeight c (fun Y ↦ 3 * m * (v Y + r Y)) (3 * m * (A + ρ)) :=
      (hvw.add hrw).const_mul (by positivity)
    have h3 := hasWeight_commSize (c := c) (by linarith) hδ hsa0 hvr0 hO.weight_a h2
      (by positivity) (by positivity)
    have h4 : HasWeight (c - δ) (fun Z ↦ 2 * m * (Z.card * ∑ b, ta Z b))
        (2 * m * (4 * (u * J) / δ)) :=
      ((show HasWeight c (fun X ↦ ∑ b, ta X b) (4 * (u * J)) from hO.weight_a).card_mul hsa0
        hδ).const_mul (by positivity)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun Z _ ↦ ?_))
      ((((h1.add h3).add h4) e).trans ?_)
    · simp only [g]; ring
    · have h5 : 0 ≤ m * (u * J) := mul_nonneg hm0 huJ
      have h6 : m * (u * J) ≤ m * (u * J) / δ := by rw [le_div_iff₀ hδ]; nlinarith
      have h7 : 2 * (4 * (u * J)) * (3 * m * (A + ρ)) / δ = 24 * (A + ρ) * (m * (u * J) / δ) := by
        ring
      have h8 : 0 ≤ m * (u * J) / δ := by positivity
      have h9 : 24 * (A + ρ) * (m * (u * J) / δ) ≤ 24 * (1 / 16) * (m * (u * J) / δ) :=
        mul_le_mul_of_nonneg_right (by linarith) h8
      rw [h7]
      calc _ ≤ m * (u * J) / δ + 24 * (1 / 16) * (m * (u * J) / δ) +
            8 * (m * (u * J) / δ) := by
            exact add_le_add (add_le_add (le_trans (le_of_eq (by ring)) h6) h9)
              (le_of_eq (by ring))
        _ ≤ _ := by
            have h10 : m * (u * J / δ) = m * (u * J) / δ := by ring
            rw [h10]; linarith
  -- the hypotheses of the linear equation above `q`
  let Λ' : Finset 𝔼 → Set (B → ℝ) := fun X ↦ if Sm X then Λ X else Set.univ
  have hΛs : ∀ X, Sm X → lowCut h I Λ' X = lowCut h I Λ X := fun X hX ↦ by
    have h1 : Λ' X = Λ X := ite_eq_left hX
    rw [lowCut, lowCut, h1]
  have hΛ'mem : ∀ X x, energyLabel h I X x ∉ Λ' X → Sm X ∧ energyLabel h I X x ∉ Λ X :=
    fun X x hx ↦ by
    change _ ∉ (if Sm X then Λ X else Set.univ) at hx
    by_cases hX : Sm X
    · rw [ite_eq_left hX] at hx; exact ⟨hX, hx⟩
    · rw [ite_eq_right hX] at hx; exact absurd (Set.mem_univ _) hx
  have hΛz : ∀ X (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), lowCut h I Λ X * T = 0 →
      (¬Sm X → T = 0) → lowCut h I Λ' X * T = 0 := fun X T hT hT0 ↦ by
    by_cases hX : Sm X
    · rw [hΛs X hX]; exact hT
    · rw [hT0 hX, mul_zero]
  have hc1 : 0 ≤ c - δ := by linarith
  have hc2 : c - δ ≤ c := by linarith
  have hgap : ∀ X x, energyLabel h I X x ∉ Λ' X → J ≤ excess ω h I q X (energyLabel h I X x) :=
    fun X x hx ↦ hp.gap_small X x (hΛ'mem X x hx).1 (hΛ'mem X x hx).2
  have hch : ∀ X, ∀ A ∈ 𝒞 X, A * vacCut h I q X = A → ∀ ψ x, A ψ x ≠ 0 →
      energyLabel h I X x ∉ Λ' X → excess ω h I q X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) -
          weightedEnergy ω (energyLabel h I X q)) := fun X A hA hAq ψ x hψ hx ↦
    h𝒞.change X (hΛ'mem X x hx).1 A hA hAq ψ x hψ fun h0 ↦ (hΛ'mem X x hx).2 (hp.mem_a X h0)
  have hvq0 : ∀ Y, 0 ≤ 2 * v Y + r Y / θ := fun Y ↦
    add_nonneg (mul_nonneg zero_le_two (hv0 Y)) (div_nonneg (hr Y) hθ.le)
  have hW'col : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (W' Y)
      fun l ↦ (2 * v Y + r Y / θ) * excess ω h I q Y l + 0 := fun Y hY ↦ by
    by_cases h0 : Y ∈ 𝒮 ∧ Y.Nonempty
    · exact hasColumn_fromShift hp hJ hθ hθ1 hμ h0.1 h0.2 hY (hv0 Y) (hr Y) (hV.column Y) (hVL Y)
        (hd Y)
    · have h1 : W' Y = 0 := by
        change V Y + (d Y : ℂ) • vacCut h I q Y - (d Y : ℂ) • 1 = 0
        by_cases h2 : Y ∈ 𝒮
        · rw [Finset.not_nonempty_iff_eq_empty.1 fun h3 ↦ h0 ⟨h2, h3⟩, hV0, hde,
            Complex.ofReal_zero, zero_smul, zero_smul, sub_zero, add_zero]
        · rw [hVS Y h2, hdS Y h2, Complex.ofReal_zero, zero_smul, zero_smul, sub_zero, add_zero]
      rw [h1]
      refine HasColumn.zero fun l ↦ ?_
      have := excess_nonneg (ω := ω) (h := h) (I := I) (p := q) (X := Y) l
      have := hvq0 Y
      positivity
  have hΛ'W : ∀ X Y, (X ∩ Y).Nonempty → Sm (X ∪ Y) → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ' X * T = 0 → lowCut h I Λ' (X ∪ Y) * (W' Y * T) = 0 := fun X Y hne hXY T hT ↦ by
    have h1 := hp.small_mono X _ (Finset.subset_union_left (s₂ := Y)) hXY
    rw [hΛs _ hXY]
    rw [hΛs _ h1] at hT
    exact hΛW' X Y hne T hT
  have hvw1 : HasWeight (c - δ) (fun Y ↦ 2 * v Y + r Y / θ) (2 * A + ρ / θ) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw.mono hv0 hc2 le_rfl).const_mul (r := 2) zero_le_two).add
        ((hrw.mono hr hc2 le_rfl).const_mul (r := θ⁻¹) (by positivity)) e).trans (le_of_eq ?_))
    · ring
    · ring
  have hvw2 : HasWeight (c - δ) (fun Y ↦ Y.card * (2 * v Y + r Y / θ)) (2 * A + ρ / θ) :=
    fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw'.mono (fun X ↦ mul_nonneg (Nat.cast_nonneg _) (hv0 X)) hc2 le_rfl).const_mul
        (r := 2) zero_le_two).add ((hrw'.mono (fun X ↦ mul_nonneg (Nat.cast_nonneg _) (hr X)) hc2
          le_rfl).const_mul (r := θ⁻¹) (by positivity)) e).trans (le_of_eq ?_))
    · ring
    · ring
  have hinvm : ∀ Z, ∀ T ∈ 𝒞 Z, invChange ω h I q Z J hJ * T ∈ 𝒞 Z := fun Z T hT ↦
    h𝒞.diagonal_mul Z T hT _ (fun l ↦ ((max (weightedEnergy ω l -
      weightedEnergy ω (energyLabel h I Z q))
      (J / 2))⁻¹ : ℝ)) fun ψ x ↦ invChange_apply hJ ψ x
  have hprod : ∀ X Y, (X ∩ Y).Nonempty → ∀ T ∈ 𝒞 X, W' Y * T * vacCut h I q (X ∪ Y) ∈
      𝒞 (X ∪ Y) := fun X Y hXY T hT ↦ h𝒞.mul_vacCut_mem q (by
    rw [Finset.union_comm]
    exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hW'm Y) _ hT)
  have hlinD : ∀ Z, linearTermAt h I q Sm D O' Z ∈ 𝒞 Z := fun Z ↦ by
    refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
    split_ifs with h1
    · obtain ⟨rfl, h2, -⟩ := h1
      refine h𝒞.mul_vacCut_mem q ?_
      rw [Finset.union_comm]
      exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hDm Y) _ (hO'm X)
    · exact Submodule.zero_mem _
  have hGm : ∀ Z, G Z ∈ 𝒞 Z := fun Z ↦ by
    by_cases hZ : Sm Z
    · rw [hGs Z hZ]
      refine Submodule.add_mem _ (Submodule.sub_mem _ (h𝒞.mul_vacCut_mem q
        (Submodule.sub_mem _ (hK Z) (hC.mem Z _ (hK Z)))) (hlinD Z)) ?_
      exact h𝒞.diagonal_mul Z _ (hO'm Z) _ (fun l ↦ (φ Z l : ℂ)) (hMa Z hZ)
    · rw [hGn Z hZ]; exact Submodule.zero_mem _
  have hGP : ∀ Z, G Z * vacCut h I q Z = G Z := fun Z ↦ by
    by_cases hZ : Sm Z
    · rw [hGs Z hZ, add_mul, sub_mul, mul_assoc, vacCut_mul_self, linearTermAt_mul_vacCut,
        mul_assoc, (hO'c Z).mul_vac]
    · rw [hGn Z hZ, zero_mul]
  have hLG : ∀ Z, lowCut h I Λ' Z * G Z = 0 := fun Z ↦ hΛz Z _ (hGL Z) (hGn Z)
  have hn0 : 0 ≤ 11 * (m * (u * J / δ)) := by positivity
  obtain ⟨E', t', hE'm, hE'c, hLE', hE'w, hE'e, -⟩ := exists_linear_solutionAt (h := h) (I := I)
    (p := q) (Sm := Sm) (Λ := Λ') (V := W') (K := G) (v := fun Y ↦ 2 * v Y + r Y / θ)
    (w := fun _ ↦ 0) (k := g) (a := 2 * A + ρ / θ) (a' := 2 * A + ρ / θ)
    (n := 11 * (m * (u * J / δ))) (W := 0) (q := 0) (w₁ := 0) hc1 hJ hI hp.small_mono hgap
    (fun Y ↦ h𝒞.admissible Y _ (hW'm Y)) hvq0 (fun _ ↦ le_rfl) hW'col hΛ'W hvw1 hvw2
    (by positivity) (fun e ↦ by simp) le_rfl (fun X _ ↦ by simp) (fun e ↦ by simp) (by linarith)
    𝒞 hch h𝒞.isClosed h𝒞.admissible hinvm hprod hGm hGP hLG hGcol hgw hn0
  -- the difference solves the same equation
  let E : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦ Oq X - O' X
  have hEn : ∀ X, ¬Sm X → E X = 0 := fun X hX ↦ by
    change Oq X - O' X = 0
    rw [hO.small_q X hX, hO'n X hX, sub_zero]
  have hLE : ∀ X, lowCut h I Λ X * E X = 0 := fun X ↦ by
    change _ * (Oq X - O' X) = 0
    rw [mul_sub, hO.low_q, hLO', sub_zero]
  have hlinConj : ∀ Z, Sm Z → conj C (linearTermAt h I a (fun _ ↦ True) W Oa Z) =
      linearTermAt h I q Sm (fun Y ↦ conj C (W Y)) O' Z := by
    intro Z hZ
    simp only [linearTermAt]
    rw [conj_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [conj_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
    · rw [ite_eq_left ⟨hXY.1, hXY.2, trivial⟩, ite_eq_left ⟨hXY.1, hXY.2, hZ⟩, conj_mul hCC,
        conj_mul hCC, hC.conj_vacCut hZ,
        hO's X (hp.small_mono X Z (hXY.1 ▸ Finset.subset_union_left) hZ)]
    · rw [ite_eq_right fun h0 ↦ hXY ⟨h0.1, h0.2.1⟩, ite_eq_right fun h0 ↦ hXY ⟨h0.1, h0.2.1⟩,
        hc00]
  have hlinDiff : ∀ Z, Sm Z → linearTermAt h I q Sm D O' Z = linearTermAt h I q Sm W' O' Z -
      linearTermAt h I q Sm (fun Y ↦ conj C (W Y)) O' Z := by
    intro Z hZ
    simp only [linearTermAt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z
    · have hY := hp.small_mono Y Z (hXY.1 ▸ Finset.subset_union_right) hZ
      have h1 : D Y = W' Y - conj C (W Y) := ite_eq_left hY
      simp only [ite_eq_left hXY]
      rw [h1, sub_mul, sub_mul]
    · simp only [ite_eq_right hXY, sub_zero]
  have hEeq : ∀ Z, E Z = invChange ω h I q Z J hJ * (G Z - linearTermAt h I q Sm W' E Z) := by
    intro Z
    by_cases hZ : Sm Z
    swap
    · have h1 : linearTermAt h I q Sm W' E Z = 0 :=
        Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ hZ h0.2.2
      rw [hEn Z hZ, hGn Z hZ, h1, sub_zero, mul_zero]
    let La := linearTermAt h I a (fun _ ↦ True) W Oa
    have hLe : Z = ∅ → K Z * vacCut h I a Z - La Z = 0 := by
      rintro rfl
      have h1 : La ∅ = 0 := by
        refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
        have h1 := h0.2.1.mono (Finset.inter_subset_left.trans
          (Finset.subset_union_left (s₂ := Y)))
        rw [h0.1] at h1
        exact Finset.not_nonempty_empty h1
      rw [hK0, h1, zero_mul, sub_zero]
    have hLLa : lowCut h I Λ Z * (K Z * vacCut h I a Z - La Z) = 0 := by
      rw [mul_sub, ← mul_assoc, hLK, zero_mul,
        lowCut_mul_linearTermAt (fun X Y hXY _ T hT ↦ hΛW X Y hXY T hT) hO.low_a, sub_zero]
    -- the conjugated equation of the vacuum
    have hconj : conj C (K Z * vacCut h I a Z - La Z) = conj C (K Z) * vacCut h I q Z -
        linearTermAt h I q Sm (fun Y ↦ conj C (W Y)) O' Z := by
      rw [conj_sub, conj_mul hCC, hC.conj_vacCut hZ]
      rw [hlinConj Z hZ]
    have hO'eq : O' Z = invChange ω h I q Z J hJ *
        (conj C (K Z * vacCut h I a Z - La Z) - M Z * O' Z) := by
      set N := K Z * vacCut h I a Z - La Z with hN
      have h1 : O' Z = conj C (invChange ω h I a Z (θ * J) hθJ) * conj C N := by
        rw [hO's Z hZ, ← conj_mul hCC, ← hO.eq_a Z]
      have h2 := hLconj Z hZ N hLe hLLa
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
      change O' Z ψ x = invChange ω h I q Z J hJ ((conj C N - M Z * O' Z) ψ) x
      rw [invChange_apply]
      change _ = _ * (conj C N ψ x - M Z (O' Z ψ) x)
      rw [hMa Z hZ]
      have h3 : O' Z ψ x = ((max (weightedEnergy ω (f Z (energyLabel h I Z x)) -
          weightedEnergy ω (energyLabel h I Z a)) (θ * J / 2))⁻¹ : ℝ) * conj C N ψ x := by
        rw [h1]
        exact hC.conj_diagonal hZ (g := fun l ↦ ((max (weightedEnergy ω l -
          weightedEnergy ω (energyLabel h I Z a)) (θ * J / 2))⁻¹ : ℝ))
          (fun ψ x ↦ invChange_apply hθJ ψ x) _ x
      by_cases h0 : O' Z ψ x = 0
      · -- a configuration that is not reached
        have h4 : conj C N ψ x = 0 := by
          rw [h0] at h3
          refine (mul_eq_zero.1 h3.symm).resolve_left (Complex.ofReal_ne_zero.2 ?_)
          exact (inv_pos.2 ((half_pos hθJ).trans_le (le_max_right _ _))).ne'
        rw [h0, h4, mul_zero, sub_zero, mul_zero]
      · have hx : energyLabel h I Z x ∉ Λ Z := fun hx ↦ h0 (by
          have h4 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) (hLO' Z)
          change lowCut h I Λ Z (O' Z ψ) x = 0 at h4
          rwa [lowCut_apply_of_mem hx] at h4)
        have h4 := hp.gap_small Z x hZ hx
        have h5 := h𝒞.change Z hZ _ (hO'm Z) (hO'c Z).mul_vac ψ x h0
          fun h6 ↦ hx (hp.mem_a Z h6)
        have h6 : J ≤ weightedEnergy ω (f Z (energyLabel h I Z x)) := by
          rw [← hp.excess_eq Z, ← hC.excess_eq hZ, hC.involutive Z]
          exact h4
        rw [hwa0, sub_zero, max_eq_left (by nlinarith)] at h3
        set y := weightedEnergy ω (f Z (energyLabel h I Z x)) with hy
        set y' := weightedEnergy ω (energyLabel h I Z x) -
          weightedEnergy ω (energyLabel h I Z q) with hy'
        have h9 : φ Z (energyLabel h I Z x) = y - y' := by simp only [φ, hy, hy']; ring
        have h10 : (y : ℂ) ≠ 0 := by exact_mod_cast (hJ.trans_le h6).ne'
        have h11 : (y' : ℂ) ≠ 0 := by
          exact_mod_cast (show (0 : ℝ) < y' by linarith).ne'
        have h12 : conj C N ψ x = y * O' Z ψ x := by
          rw [h3]
          push_cast
          rw [← mul_assoc, mul_inv_cancel₀ h10, one_mul]
        rw [max_eq_left (show J / 2 ≤ y' by linarith), h9, h12]
        push_cast
        field_simp
        ring
    have hEsub : linearTermAt h I q Sm W' E Z =
        linearTermAt h I q Sm W' Oq Z - linearTermAt h I q Sm W' O' Z :=
      linearTermAt_sub q W' Oq O' Z
    have hDsub := hlinDiff Z hZ
    have hOqe : Oq Z = invChange ω h I q Z J hJ *
        (K Z * vacCut h I q Z - linearTermAt h I q Sm W' Oq Z) := by
      have h1 := hO.eq_q Z
      rwa [show smallPart h I q Sm K Z = K Z * vacCut h I q Z from ite_eq_left hZ] at h1
    change Oq Z - O' Z = _
    conv_lhs => rw [hOqe, hO'eq]
    rw [← mul_sub, hEsub, hGs Z hZ, hDsub, hconj]
    congr 1
    rw [sub_mul]
    abel
  have hEc : ∀ X, IsCreatorAt ω h I q X (E X) (tq X + ta X) := fun X ↦ (hO.creator_q X).sub (hO'c X)
  have hEm : ∀ X, E X ∈ 𝒞 X := fun X ↦ Submodule.sub_mem _ (hO.mem_q X) (hO'm X)
  -- the solution is unique
  have hE'n : ∀ X, ¬Sm X → E' X = 0 := fun X hX ↦ by
    have h1 := hLE' X
    have h2 : lowCut h I Λ' X = 1 := by
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
      refine lowCut_apply_of_mem ?_ ψ
      change _ ∈ (if Sm X then Λ X else Set.univ)
      rw [ite_eq_right hX]; trivial
    rwa [h2, one_mul] at h1
  have hsum1 : ∀ e, ∑ X with e ∈ X, Real.exp ((c - δ) * X.card) * ∑ b, (tq X + ta X + t' X) b ≤
      8 * (u * J) + 4 * (11 * (m * (u * J / δ))) := fun e ↦ by
    have h1 : ∀ (t : Finset 𝔼 → B → ℝ), (∀ X b, 0 ≤ t X b) → (∀ e, ∑ X with e ∈ X,
        Real.exp (c * X.card) * ∑ b, t X b ≤ 4 * (u * J)) → ∑ X with e ∈ X,
          Real.exp ((c - δ) * X.card) * ∑ b, t X b ≤ 4 * (u * J) := fun t ht hw ↦
      HasWeight.mono (v := fun X ↦ ∑ b, t X b) hw
        (fun X ↦ Finset.sum_nonneg fun b _ ↦ ht X b) hc2 le_rfl e
    have h2 := h1 tq htq hO.weight_q
    have h3 := h1 ta hta hO.weight_a
    have h4 := hE'w e
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h2 h3) h4 |>.trans (le_of_eq (by ring)))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  have huniq : ∀ X, E X - E' X = 0 := by
    refine linear_solutionAt_unique (h := h) (I := I) (p := q) (Sm := Sm) (Λ := Λ') (V := W')
      (D := fun X ↦ E X - E' X) (v := fun Y ↦ 2 * v Y + r Y / θ) (w := fun _ ↦ 0)
      (a := 2 * A + ρ / θ) (a' := 2 * A + ρ / θ) (W := 0) (q := 0) (w₁ := 0) hc1 hJ hI
      hp.small_mono hgap (fun Y ↦ h𝒞.admissible Y _ (hW'm Y)) hvq0 (fun _ ↦ le_rfl) hW'col hΛ'W
      hvw1 hvw2 (by positivity) (fun e ↦ by simp) le_rfl (fun X _ ↦ by simp) (fun e ↦ by simp)
      (by linarith) 𝒞 hch h𝒞.isClosed h𝒞.admissible hinvm hprod (by positivity)
      (fun X ↦ Submodule.sub_mem _ (hEm X) (hE'm X)) (fun X ↦ (hEc X).sub (hE'c X)) (fun X ↦ ?_)
      hsum1 fun Z ↦ ?_
    · rw [mul_sub, hLE' X, hΛz X _ (hLE X) (hEn X), sub_zero]
    · rw [linearTermAt_sub]
      conv_lhs => rw [hEeq Z, hE'e Z]
      rw [← mul_sub, ← mul_neg]
      congr 1
      abel
  have hEE : ∀ X, E X = E' X := fun X ↦ sub_eq_zero.1 (huniq X)
  have hE'c' : ∀ X, IsCreatorAt ω h I q X (E X) (t' X) := fun X ↦ (hEE X) ▸ hE'c X
  have ht' : ∀ X b, 0 ≤ t' X b := fun X b ↦ (hE'c X).nonneg b
  let zE := linearSizeAt I Sm J (fun Y ↦ 2 * v Y + r Y / θ) (fun _ ↦ 0) t'
  have hzE : ∀ Z, HasColumn (energyLabel h I Z) 1 (linearTermAt h I q Sm W' E Z) fun _ ↦ zE Z :=
    hasColumn_linearTermAt hJ (fun Y ↦ h𝒞.admissible Y _ (hW'm Y))
      hvq0 (fun _ ↦ le_rfl) hp.small_mono hW'col hgap
      hE'c' fun X ↦ hΛz X _ (hLE X) (hEn X)
  have hzEw : HasWeight (c - δ) zE (11 * (m * (u * J / δ))) := fun e ↦ by
    refine (sum_linearSizeAt_le hc1 hJ hI hvq0 (fun _ ↦ le_rfl) ht' hvw1 hvw2 hE'w (by positivity)
      (by positivity) le_rfl (W := 0) (w₁ := 0) (fun e ↦ by simp) (fun X _ ↦ by simp)
      (fun e ↦ by simp) hp.small_mono e).trans ?_
    calc _ ≤ 1 / 4 * (4 * (11 * (m * (u * J / δ)))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨E, t', fun Z ↦ zE Z + commSize (fun X ↦ ∑ b, ta X b) (fun Y ↦ 3 * m * (v Y + r Y)) Z,
    fun X ↦ ?_, hEm, hE'c', hLE, fun e ↦ (hE'w e).trans (le_of_eq (by ring)), fun Z ↦
    add_nonneg ((hzE Z).nonneg 0) (commSize_nonneg hsa0 hvr0 Z),
    fun e ↦ ((hzEw.add hcsw) e).trans (le_of_eq (by ring)), fun Z hZ ↦ ?_⟩
  · by_cases hX : Sm X
    · rw [ite_eq_left hX, ← hO's X hX]
    · rw [ite_eq_right hX, hEn X hX]
  · -- the terms of the equations
    refine (congrArg (fun T ↦ HasColumn (energyLabel h I Z) 1 T _) ?_).mpr
      (HasColumn.add (hzE Z) (hDlin Z) fun _ ↦ zero_le_one)
    rw [hlinDiff Z hZ, linearTermAt_sub q W' Oq O' Z, hlinConj Z hZ]
    change linearTermAt h I q Sm W' Oq Z - _ = _
    abel

end PatternGap

end LGT

end
