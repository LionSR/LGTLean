/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumPairGenerator

/-!
# A reference state that need not have the least energy

Let `h_b ≥ 0` be energies of the configurations, and let `Ω` be a state on the configurations with
the energies of one configuration `q`. In a lattice gauge theory `Ω` is for example the state of a
string between two static charges: every link of the string has `N²` colour states, and `Ω` is the
one gauge-invariant superposition of them. `Ω` need not have the least energy.

`LGT.PatternGap.IsReference` contains the conditions for a block-diagonalization above `Ω` on small
sets. In comparison with `LGT.PatternGap.IsVacuumPair` there is no second vacuum and no symmetry,
and the local operators need to be constants on the configurations with the energies of `q` only up
to a projection `Q`, for example the projection on the gauge-invariant states. All local operators
are supposed to contain this projection, `Q A = A = A Q`.

* `LGT.PatternGap.IsReference.exists_parts`: a local operator on a small set is the sum of a
  multiple of `Q`, a creator of energy from `q`, its adjoint, and an operator that vanishes on `q`.
* `LGT.PatternGap.IsReference.exists_generator`: the generator of one step of the
  block-diagonalization, from the linear equation `LGT.PatternGap.exists_linear_solutionAt`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {q : 𝔼 → κ} {X Z : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J τ : ℝ}
  {Sm : Finset 𝔼 → Prop} {ω : B → ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Ω : ConfigL2 𝔼 κ}

/-- **A reference state `Ω`** on the configurations with the energies of `q`. The energy of a
configuration is `∑_b ω_b h_b`. Inside a small set the energies of a configuration are those of `q`
or differ from them by at least `J`, and a configuration that a local operator reaches from `q` has
an energy that is larger by at least half of the sum of the changes. On the configurations with the
energies of `q` a local operator on a small set is a multiple of `Q`. -/
structure IsReference (ω : B → ℝ) (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ) (q : 𝔼 → κ)
    (Sm : Finset 𝔼 → Prop) (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Ω : ConfigL2 𝔼 κ) : Prop
    extends IsLocalSpace h I 𝒞 where
  one_le : ∀ b, 1 ≤ ω b
  nonneg : ∀ b x, 0 ≤ h b x
  small_mono : ∀ X Z, X ⊆ Z → Sm Z → Sm X
  gap : ∀ X x, Sm X → energyLabel h I X x ≠ energyLabel h I X q →
    J ≤ excess ω h I q X (energyLabel h I X x)
  cap : ∀ X, Sm X → labelEnergy (energyLabel h I X q) ≤ J
  unit_mul : ∀ X, ∀ A ∈ 𝒞 X, Q * A = A
  mul_unit : ∀ X, ∀ A ∈ 𝒞 X, A * Q = A
  isSelfAdjoint_unit : IsSelfAdjoint Q
  unit_column : ∀ X, HasColumn (energyLabel h I X) 1 Q fun _ ↦ 1
  /-- The products with the functions of the energies. -/
  diagonal_mul : ∀ X, ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g : (B → ℝ) → ℂ),
    (∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) → D * A ∈ 𝒞 X
  /-- The constants on `q`. -/
  const : ∀ X, Sm X → ∀ A ∈ 𝒞 X, IsSelfAdjoint A → ∃ c : ℝ,
    vacCut h I q X * A * vacCut h I q X = (c : ℂ) • (vacCut h I q X * Q) ∧ (c : ℂ) • Q ∈ 𝒞 X
  /-- The change of the energy from `q`. -/
  change : ∀ X, Sm X → ∀ A ∈ 𝒞 X, A * vacCut h I q X = A → ∀ ψ x, A ψ x ≠ 0 →
    energyLabel h I X x ≠ energyLabel h I X q → excess ω h I q X (energyLabel h I X x) ≤
      2 * (weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X q))
  norm_state : ‖Ω‖ = 1
  unit_state : Q Ω = Ω
  state : ∀ x, Ω x ≠ 0 → ∀ b, h b x = h b q

/-- The labels of the reference: that of `q` for the small sets, and all labels for the others. -/
def refLow (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (q : 𝔼 → κ) (Sm : Finset 𝔼 → Prop)
    (X : Finset 𝔼) : Set (B → ℝ) := {l | Sm X → l = energyLabel h I X q}

omit [Fintype 𝔼] [Fintype B] in
theorem lowCut_refLow (hX : Sm X) : lowCut h I (refLow h I q Sm) X = vacCut h I q X := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [vacCut, labelCut_apply]
  split_ifs with hx
  · exact lowCut_apply_of_mem (fun _ ↦ hx) ψ
  · exact lowCut_apply_of_notMem (fun h0 : Sm X → _ ↦ hx (h0 hX)) ψ

omit [Fintype 𝔼] [Fintype B] in
theorem lowCut_refLow_of_not (hX : ¬Sm X) : lowCut h I (refLow h I q Sm) X = 1 :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun _ ↦
    lowCut_apply_of_mem (fun h0 ↦ absurd h0 hX) ψ)

omit [Fintype 𝔼] [Fintype B] in
theorem notMem_refLow {x : 𝔼 → κ} (hx : energyLabel h I X x ∉ refLow h I q Sm X) :
    Sm X ∧ energyLabel h I X x ≠ energyLabel h I X q := by
  rw [refLow, Set.mem_ofPred_eq, Classical.not_imp] at hx
  exact hx

/-- The creators from `q` in a local operator. -/
def refCreator (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (q : 𝔼 → κ) (X : Finset 𝔼)
    (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (1 - vacCut h I q X) * T * vacCut h I q X

namespace IsReference

variable (hR : IsReference ω h I J q Sm 𝒞 Q Ω)

include hR

theorem vacCut_mul_mem (hT : T ∈ 𝒞 X) : vacCut h I q X * T ∈ 𝒞 X := by
  classical
  refine hR.diagonal_mul X T hT _ (fun l ↦ if l = energyLabel h I X q then 1 else 0) fun ψ x ↦ ?_
  rw [vacCut, labelCut_apply]
  split_ifs <;> simp

theorem mul_vacCut_mem (hT : T ∈ 𝒞 X) : T * vacCut h I q X ∈ 𝒞 X := by
  have h1 := hR.star_mem X _ (hR.vacCut_mul_mem (hR.star_mem X T hT))
  rwa [star_mul, star_star, star_vacCut] at h1

theorem refCreator_mem (hT : T ∈ 𝒞 X) : refCreator h I q X T ∈ 𝒞 X := by
  refine hR.mul_vacCut_mem ?_
  rw [sub_mul, one_mul]
  exact Submodule.sub_mem _ hT (hR.vacCut_mul_mem hT)

theorem vacCut_state (X : Finset 𝔼) : vacCut h I q X Ω = Ω := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [vacCut, labelCut_apply]
  split_ifs with hx
  · rfl
  · by_contra h0
    refine hx (funext fun b ↦ ?_)
    rw [energyLabel, energyLabel, hR.state x (Ne.symm h0) b]

/-- The size of the constant. -/
theorem abs_const_le (hX : Sm X) (hτ : 0 ≤ τ) (hTτ : HasEnergyColumn h I J X T τ) {c : ℝ}
    (hc : vacCut h I q X * T * vacCut h I q X = (c : ℂ) • (vacCut h I q X * Q)) :
    |c| ≤ τ * J := by
  have h1 := norm_vacCut_mul_le (p := q) (q := q) hτ hTτ (hR.cap X hX)
  have h2 := (vacCut h I q X * T * vacCut h I q X).le_opNorm Ω
  rw [hR.norm_state, mul_one] at h2
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  rw [hc]
  change |c| = ‖(c : ℂ) • vacCut h I q X (Q Ω)‖
  rw [hR.unit_state, hR.vacCut_state, norm_smul, hR.norm_state, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

open Classical in
/-- **The parts of a local operator.** On a small set there are a multiple of `Q`, a creator from
`q` and its adjoint, and an operator that vanishes on `q`; on the other sets only the last part. -/
theorem exists_parts (hJ : 0 < J) (hT : T ∈ 𝒞 X) (hTs : IsSelfAdjoint T) (hτ : 0 ≤ τ)
    (hTτ : HasEnergyColumn h I J X T τ) :
    ∃ (c : ℝ) (N : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      T = (c : ℂ) • Q + ((if Sm X then refCreator h I q X T else 0) +
        star (if Sm X then refCreator h I q X T else 0)) + N ∧
      N ∈ 𝒞 X ∧ IsSelfAdjoint N ∧ (Sm X → N * vacCut h I q X = 0) ∧
      HasEnergyColumn h I J X N (2 * τ) := by
  by_cases hX : Sm X
  swap
  · refine ⟨0, T, by simp [hX], hT, hTs, fun h0 ↦ absurd h0 hX, hTτ.mono fun l ↦ ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (hJ.le.trans (le_max_right _ _))
  set P := vacCut h I q X with hP
  have hPP : P * P = P := vacCut_mul_self
  have hPs : star P = P := star_vacCut
  obtain ⟨c, hc, hcm⟩ := hR.const X hX T hT hTs
  have hcτ := hR.abs_const_le hX hτ hTτ hc
  have hc' : P * T * P = (c : ℂ) • (Q * P) := by
    have h1 := congrArg star hc
    rwa [star_mul, star_mul, hPs, hTs.star_eq, star_smul, star_mul, hPs,
      hR.isSelfAdjoint_unit.star_eq, Complex.star_def, Complex.conj_ofReal, ← mul_assoc] at h1
  have hcP : (c : ℂ) • (Q * P) = (c : ℂ) • (P * Q) := hc'.symm.trans hc
  set T' := T - (c : ℂ) • Q with hT'
  have hT'm : T' ∈ 𝒞 X := Submodule.sub_mem _ hT hcm
  have hT's : IsSelfAdjoint T' :=
    hTs.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) hR.isSelfAdjoint_unit)
  have hT'c : HasEnergyColumn h I J X T' (2 * τ) := by
    have h1 := HasColumn.add hTτ (HasColumn.smul (hR.unit_column X) (-(c : ℂ)))
      fun _ ↦ zero_le_one
    rw [neg_smul, ← sub_eq_add_neg] at h1
    refine h1.mono fun l ↦ ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_one]
    have h2 : τ * J ≤ τ * max (labelEnergy l) J :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hτ
    linarith
  -- the operator between the other labels
  set N := (1 - P) * T' * (1 - P) with hN
  have hNm : N ∈ 𝒞 X := by
    have h1 : (1 - P) * T' ∈ 𝒞 X := by
      rw [sub_mul, one_mul]
      exact Submodule.sub_mem _ hT'm (hR.vacCut_mul_mem hT'm)
    rw [hN, mul_sub, mul_one]
    exact Submodule.sub_mem _ h1 (hR.mul_vacCut_mem h1)
  refine ⟨c, N, ?_, hNm, ?_, fun _ ↦ ?_, ?_⟩
  · rw [ite_eq_left hX]
    have h1 : star (refCreator h I q X T) = P * T * (1 - P) := by
      rw [refCreator, star_mul, star_mul, star_sub, star_one, hPs, hTs.star_eq, mul_assoc]
    have h2 : N = (1 - P) * T * (1 - P) - (c : ℂ) • Q + (c : ℂ) • (P * Q) := by
      have h3 : (1 - P) * ((c : ℂ) • Q) * (1 - P) = (c : ℂ) • Q - (c : ℂ) • (P * Q) := by
        have h4 : (1 - P) * ((c : ℂ) • Q) * (1 - P) = (c : ℂ) • Q - (c : ℂ) • (P * Q) -
            ((c : ℂ) • (Q * P) - P * ((c : ℂ) • (Q * P))) := by
          simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, one_mul, mul_one, smul_sub,
            mul_assoc]
        rw [h4, hcP, mul_smul_comm, ← mul_assoc, hPP, sub_self, sub_zero]
      rw [hN, hT', mul_sub (1 - P), sub_mul ((1 - P) * T), h3]
      abel
    have h5 : T = P * T * P + ((1 - P) * T * P + P * T * (1 - P)) + (1 - P) * T * (1 - P) := by
      noncomm_ring
    rw [h1, h2]
    conv_lhs => rw [h5, hc]
    rw [refCreator]
    abel
  · rw [IsSelfAdjoint, hN, star_mul, star_mul, star_sub, star_one, hPs, hT's.star_eq, mul_assoc]
  · have h1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
    rw [hN, mul_assoc, h1, mul_zero]
  · -- the columns
    have hlow : P = lowCut h I (refLow h I q Sm) X := (lowCut_refLow hX).symm
    have h1 := hasColumn_sub_lowCut_mul (Λ := refLow h I q Sm) (fun _ ↦ zero_le_one) hT'c
    rw [← hlow] at h1
    intro l F
    refine le_trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le_one) (h1 l F)
    have h2 : (1 - P) * labelCut (energyLabel h I X) l =
        if l = energyLabel h I X q then 0 else labelCut (energyLabel h I X) l := by
      rw [sub_mul, one_mul, hP, vacCut_mul_labelCut]
      split_ifs
      exacts [sub_self _, sub_zero _]
    rw [hN, mul_assoc, mul_assoc _ (1 - P), h2, ← mul_assoc]
    split_ifs
    · rw [mul_zero, norm_zero]; exact norm_nonneg _
    · exact le_rfl

/-- An operator that vanishes on `q` is bounded by the excess. -/
theorem hasColumn_excess (hX : Sm X) (hJ : 0 < J) (hτ : 0 ≤ τ)
    (hT : HasEnergyColumn h I J X T τ) (hTP : T * vacCut h I q X = 0) :
    HasColumn (energyLabel h I X) 1 T fun l ↦ 2 * τ * excess ω h I q X l + 0 := by
  classical
  have hzero : ∀ l : B → ℝ, 0 ≤ 2 * τ * excess ω h I q X l + 0 := fun l ↦ by
    have := excess_nonneg (ω := ω) (h := h) (I := I) (p := q) (X := X) l
    positivity
  intro l F
  by_cases hl : ∃ x, energyLabel h I X x = l
  swap
  · have h2 : labelCut (energyLabel h I X) l = 0 :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [labelCut_apply, ite_eq_right fun h3 ↦ hl ⟨x, h3⟩]; rfl)
    simp only [h2, mul_zero, norm_zero, Finset.sum_const_zero]
    exact hzero l
  obtain ⟨x, rfl⟩ := hl
  by_cases hq : energyLabel h I X x = energyLabel h I X q
  · have h3 : labelCut (energyLabel h I X) (energyLabel h I X x) = vacCut h I q X := by
      rw [hq]; rfl
    simp only [h3, mul_assoc, hTP, mul_zero, norm_zero, Finset.sum_const_zero]
    exact (hzero _).trans_eq (by ring)
  · refine (hT _ F).trans ?_
    have h3 := hR.gap X x hX hq
    have h4 := labelEnergy_le_excess_add (h := h) (I := I) (p := q) (X := X) hR.one_le
      (energyLabel h I X x)
    have h5 := hR.cap X hX
    calc τ * max (labelEnergy (energyLabel h I X x)) J
        ≤ τ * (2 * excess ω h I q X (energyLabel h I X x)) :=
          mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hτ
      _ = _ := by ring

variable {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u : ℝ}

/-- **The generator.** Let `V_X` vanish on `q` for the small sets, and let `K_X` create energy from
`q` on small sets. If `V` is small, there are anti-self-adjoint local operators `S_X`, of size
`12 u` if `K` has the size `u`, and creators `L_Z` of size `u`, such that

* `[S, H₀] = -∑_X (M_X + M_X^*)` with `M_X = K_X - L_X`;
* `[S, V]_Z + L_Z + L_Z^*` vanishes on `q` for the small sets `Z`. -/
theorem exists_generator (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X))
    (hVP : ∀ X, Sm X → V X * vacCut h I q X = 0) (hvw : HasWeight c v A)
    (hvw' : HasWeight c (fun X ↦ X.card * v X) A) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 16)
    (hK : ∀ X, K X ∈ 𝒞 X) (hK0 : ∀ X, ¬Sm X → K X = 0) (hKP : ∀ X, K X * vacCut h I q X = K X)
    (hPK : ∀ X, vacCut h I q X * K X = 0)
    (hk : ∀ X, HasColumn (energyLabel h I X) 1 (K X) fun _ ↦ k X * J) (hkw : HasWeight c k u)
    (hu : 0 ≤ u) :
    ∃ (S L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (o l : Finset 𝔼 → ℝ),
      (∀ X, S X ∈ 𝒞 X) ∧ (∀ X, star (S X) = -S X) ∧ (∀ X, 0 ≤ o X) ∧
      (∀ X, HasRaise h I J X (S X) (o X)) ∧ HasWeight c o (12 * u) ∧
      (∀ X, L X ∈ 𝒞 X) ∧ (∀ X, L X * vacCut h I q X = L X) ∧ (∀ X, 0 ≤ l X) ∧
      (∀ X, HasColumn (energyLabel h I X) 1 (L X) fun _ ↦ l X * J) ∧ HasWeight c l u ∧
      HasEnergyCommutator (fun x ↦ ∑ b, ω b * h b x) (∑ X, S X)
        (∑ X, -(K X - L X + star (K X - L X))) ∧
      ∀ Z, Sm Z → (commFamily S V Z + (L Z + star (L Z))) * vacCut h I q Z = 0 := by
  have hv0 := hV.nonneg
  set Λ := refLow h I q Sm with hΛ
  have hPV : ∀ X, Sm X → vacCut h I q X * V X = 0 := fun X hX ↦ by
    have h1 := congrArg star (hVP X hX)
    rwa [star_mul, star_vacCut, (hVs X).star_eq, star_zero] at h1
  have hPZ : ∀ X Z, X ⊆ Z → vacCut h I q Z * vacCut h I q X = vacCut h I q Z := fun X Z hXZ ↦ by
    have h1 := congrArg star (vacCut_mul_vacCut (h := h) (I := I) (p := q) hXZ)
    rwa [star_mul, star_vacCut, star_vacCut] at h1
  have hinvm : ∀ Z, ∀ T ∈ 𝒞 Z, invChange ω h I q Z J hJ * T ∈ 𝒞 Z := fun Z T hT ↦
    hR.diagonal_mul Z T hT _ (fun l ↦ ((max (weightedEnergy ω l -
      weightedEnergy ω (energyLabel h I Z q)) (J / 2))⁻¹ : ℝ)) fun ψ x ↦ invChange_apply hJ ψ x
  have hgap : ∀ X x, energyLabel h I X x ∉ Λ X → J ≤ excess ω h I q X (energyLabel h I X x) :=
    fun X x hx ↦ hR.gap X x (notMem_refLow hx).1 (notMem_refLow hx).2
  have hch : ∀ X, ∀ A ∈ 𝒞 X, A * vacCut h I q X = A → ∀ ψ x, A ψ x ≠ 0 →
      energyLabel h I X x ∉ Λ X → excess ω h I q X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) -
          weightedEnergy ω (energyLabel h I X q)) := fun X A hA hAq ψ x hψ hx ↦
    hR.change X (notMem_refLow hx).1 A hA hAq ψ x hψ (notMem_refLow hx).2
  have hlowK : ∀ X, lowCut h I Λ X * K X = 0 := fun X ↦ by
    by_cases hX : Sm X
    · rw [hΛ, lowCut_refLow hX, hPK]
    · rw [hK0 X hX, mul_zero]
  have huJ : 0 ≤ u * J := mul_nonneg hu hJ.le
  have hkJ : ∀ e, ∑ Z with e ∈ Z, Real.exp (c * Z.card) * (k Z * J) ≤ u * J := fun e ↦ by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hkw e) hJ.le)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ ↦ by ring
  have hVcol : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (V Y)
      fun l ↦ 2 * v Y * excess ω h I q Y l + 0 := fun Y hY ↦
    hR.hasColumn_excess hY hJ (hv0 Y) (hV.column Y) (hVP Y hY)
  have hv2 : ∀ Y, 0 ≤ 2 * v Y := fun Y ↦ mul_nonneg zero_le_two (hv0 Y)
  have hvw2 : HasWeight c (fun Y ↦ 2 * v Y) (2 * A) := hvw.const_mul zero_le_two
  have hvw2' : HasWeight c (fun Y ↦ Y.card * (2 * v Y)) (2 * A) := fun e ↦
    le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ by ring))
      ((hvw'.const_mul (r := 2) zero_le_two) e)
  have hΛV : ∀ X Y, (X ∩ Y).Nonempty → Sm (X ∪ Y) → ∀ T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * T = 0 → lowCut h I Λ (X ∪ Y) * (V Y * T) = 0 := fun X Y _ hXY T _ ↦ by
    rw [hΛ, lowCut_refLow hXY, ← hPZ Y _ Finset.subset_union_right, mul_assoc,
      ← mul_assoc (vacCut h I q Y), hPV Y (hR.small_mono Y _ Finset.subset_union_right hXY),
      zero_mul, mul_zero]
  have hVm : ∀ X Y, (X ∩ Y).Nonempty → ∀ T ∈ 𝒞 X, V Y * T * vacCut h I q (X ∪ Y) ∈ 𝒞 (X ∪ Y) :=
    fun X Y hXY T hT ↦ hR.mul_vacCut_mem (by
      rw [Finset.union_comm]
      exact hR.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hV.mem Y) _ hT)
  obtain ⟨O, t, hOm, hOc, hLO, hOw, hOe, hOl⟩ := exists_linear_solutionAt (h := h) (I := I)
    (p := q) (Sm := Sm) (Λ := Λ) (V := V) (K := K) (v := fun Y ↦ 2 * v Y) (w := fun _ ↦ 0)
    (k := fun X ↦ k X * J) (a := 2 * A) (a' := 2 * A) (n := u * J) (W := 0) (q := 0) (w₁ := 0)
    hc hJ hI hR.small_mono hgap (fun Y ↦ hR.admissible Y _ (hV.mem Y)) hv2 (fun _ ↦ le_rfl) hVcol
    hΛV hvw2 hvw2' (by positivity) (fun e ↦ by simp) le_rfl (fun X _ ↦ by simp) (fun e ↦ by simp)
    (by linarith) 𝒞 hch hR.isClosed hR.admissible hinvm hVm hK hKP hlowK hk hkJ huJ
  have hO0 : ∀ X, ¬Sm X → O X = 0 := fun X hX ↦ by
    have h1 := hLO X
    rwa [hΛ, lowCut_refLow_of_not hX, one_mul] at h1
  have hPO : ∀ X, vacCut h I q X * O X = 0 := fun X ↦ by
    by_cases hX : Sm X
    · rw [← lowCut_refLow (Sm := Sm) hX]; exact hLO X
    · rw [hO0 X hX, mul_zero]
  -- the terms of the equation
  let L := linearTermAt h I q Sm V O
  have hL0 : ∀ Z, ¬Sm Z → L Z = 0 := fun Z hZ ↦
    Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ hZ h0.2.2
  have hLP : ∀ Z, L Z * vacCut h I q Z = L Z := linearTermAt_mul_vacCut V O
  have hPL : ∀ Z, Sm Z → vacCut h I q Z * L Z = 0 := fun Z hZ ↦ by
    rw [← lowCut_refLow (Sm := Sm) hZ]
    exact lowCut_mul_linearTermAt hΛV hLO Z
  have hLm : ∀ Z, L Z ∈ 𝒞 Z := fun Z ↦ by
    refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
    split_ifs with h1
    · obtain ⟨rfl, h2, -⟩ := h1
      exact hVm X Y h2 _ (hOm X)
    · exact Submodule.zero_mem _
  have ht : ∀ X b, 0 ≤ t X b := fun X b ↦ (hOc X).nonneg b
  let z := linearSizeAt I Sm J (fun Y ↦ 2 * v Y) (fun _ ↦ 0) t
  have hLc : ∀ Z, HasColumn (energyLabel h I Z) 1 (L Z) fun _ ↦ z Z :=
    hasColumn_linearTermAt hJ (fun Y ↦ hR.admissible Y _ (hV.mem Y)) hv2 (fun _ ↦ le_rfl)
      hR.small_mono hVcol hgap hOc hLO
  have hz0 : ∀ Z, 0 ≤ z Z := fun Z ↦ (hLc Z).nonneg 0
  have hzw : HasWeight c z (u * J) := fun e ↦ by
    refine (sum_linearSizeAt_le hc hJ hI hv2 (fun _ ↦ le_rfl) ht hvw2 hvw2' hOw (by positivity)
      (by positivity) le_rfl (W := 0) (w₁ := 0) (fun e ↦ by simp) (fun X _ ↦ by simp)
      (fun e ↦ by simp) hR.small_mono e).trans ?_
    calc _ ≤ 1 / 4 * (4 * (u * J)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = u * J := by ring
  have hs0 : ∀ X, 0 ≤ ∑ b, t X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ ht X b
  let o : Finset 𝔼 → ℝ := fun X ↦ 3 * ((∑ b, t X b) / J)
  have ho0 : ∀ X, 0 ≤ o X := fun X ↦ by have := hs0 X; positivity
  have hRO : ∀ X, HasRaise h I J X (O X - star (O X)) (o X) := fun X ↦ by
    by_cases hX : Sm X
    · exact (hOc X).hasRaise (hLO X) hJ (hgap X) fun x ↦
        (labelEnergy_le_excess_add hR.one_le _).trans (add_le_add le_rfl (hR.cap X hX))
    · rw [hO0 X hX, star_zero, sub_zero]
      exact ⟨HasColumn.zero fun _ ↦ ho0 X, HasColumn.zero fun l ↦
        mul_nonneg (ho0 X) (hJ.le.trans (le_max_right _ _))⟩
  refine ⟨fun X ↦ O X - star (O X), L, o, fun X ↦ z X / J, fun X ↦
    Submodule.sub_mem _ (hOm X) (hR.star_mem X _ (hOm X)), fun X ↦ ?_, ho0, hRO, fun e ↦ ?_, hLm,
    hLP, fun X ↦ div_nonneg (hz0 X) hJ.le, fun X ↦ ?_, fun e ↦ ?_, ?_, fun Z hZ ↦ ?_⟩
  · rw [star_sub, star_star, neg_sub]
  · have h1 : ∑ X with e ∈ X, Real.exp (c * X.card) * o X =
        3 / J * ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by simp only [o]; ring
    rw [h1]
    calc _ ≤ 3 / J * (4 * (u * J)) := mul_le_mul_of_nonneg_left (hOw e) (by positivity)
      _ = 12 * u := by field_simp; ring
  · exact (hLc X).mono fun _ ↦ le_of_eq (by field_simp)
  · have h1 : ∑ X with e ∈ X, Real.exp (c * X.card) * (z X / J) =
        J⁻¹ * ∑ X with e ∈ X, Real.exp (c * X.card) * z X := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by ring
    rw [h1]
    calc _ ≤ J⁻¹ * (u * J) := mul_le_mul_of_nonneg_left (hzw e) (by positivity)
      _ = u := by field_simp
  · -- the commutator with the energy
    refine HasEnergyCommutator.sum _ fun X _ ↦ ?_
    exact hasEnergyCommutator_creatorAt (hR.admissible X _ (hOm X)) (hOc X).mul_vac hR.nonneg
      (fun b ↦ zero_le_one.trans (hR.one_le b)) (change_mul_apply hJ (hOe X) (hOl X) (hgap X)
        (hch X _ (Submodule.sub_mem _ (hK X) (hLm X)) (by rw [sub_mul, hKP, hLP])))
  · -- the terms of first order
    have hSP : ∀ X ⊆ Z, (O X - star (O X)) * vacCut h I q Z = O X * vacCut h I q Z :=
      fun X hXZ ↦ by
      have h1 : star (O X) * vacCut h I q X = 0 := by
        have h2 := congrArg star (hPO X)
        rwa [star_mul, star_vacCut, star_zero] at h2
      rw [sub_mul, ← vacCut_mul_vacCut hXZ, ← mul_assoc (star (O X)), h1, zero_mul, sub_zero]
    have hVZ : ∀ Y ⊆ Z, V Y * vacCut h I q Z = 0 := fun Y hYZ ↦ by
      rw [← vacCut_mul_vacCut hYZ, ← mul_assoc, hVP Y (hR.small_mono Y Z hYZ hZ), zero_mul]
    have hcq : commFamily (fun X ↦ O X - star (O X)) V Z * vacCut h I q Z = -L Z := by
      simp only [commFamily, L, linearTermAt]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
      · have hXZ : X ⊆ Z := hXY.1 ▸ Finset.subset_union_left
        have hYZ : Y ⊆ Z := hXY.1 ▸ Finset.subset_union_right
        rw [ite_eq_left hXY, ite_eq_left ⟨hXY.1, hXY.2, hZ⟩, sub_mul, mul_assoc,
          hVZ Y hYZ, mul_zero, zero_sub, mul_assoc, hSP X hXZ, mul_assoc]
      · rw [ite_eq_right hXY, ite_eq_right fun h0 ↦ hXY ⟨h0.1, h0.2.1⟩, zero_mul, neg_zero]
    have hstar : star (L Z) * vacCut h I q Z = 0 := by
      have h2 := congrArg star (hPL Z hZ)
      rwa [star_mul, star_vacCut, star_zero] at h2
    rw [add_mul, add_mul, hcq, hstar, hLP, add_zero, neg_add_cancel]

end IsReference

end PatternGap

end LGT

end
