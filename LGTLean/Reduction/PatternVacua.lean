/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LowEigenvectors
import LGTLean.Reduction.PatternGap

/-!
# The low states above several patterns

Let `H = ∑_b h_b + ∑_X V_X` be as in `LGT.PatternGap.exists_gap`: energies `h_b` of the
configurations of finitely many sites with finitely many common ground states `p_i`, `i ∈ ι`, the
**patterns**, and an interaction that is small relative to the energy and that neither distinguishes
nor connects the patterns unless it acts on at least `n₀` sites.

`LGT.PatternGap.exists_isGappedGroundSpaceOn`: **`H` has `|ι|` orthonormal eigenvectors with
energies in an interval of length `2 η`, `η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`, and the gap
`(1 - C a) Δ₀` above it. In all their linear combinations the energy of the `h_b` inside a set `X₀`
is at most `e^{κ₀ |X₀|} (C a J + 6 η)`.** So every single `h_b` is small in all low states, and
not only the mean value of the `h_b`. The statement holds in a closed subspace `F` that contains the
patterns and that the interaction preserves, for example the space of the gauge-invariant states.

The constants depend on `κ₀` only. It is not claimed that the eigenvectors are close in norm to
combinations of the patterns.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.UniformTrotter Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {J : ℝ} {X₀ : Finset 𝔼}

/-- The energy inside `X₀`, cut off at `M`. -/
def cutEnergy (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X₀ : Finset 𝔼) (M : ℝ) (hM : 0 ≤ M) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  mulOp (fun x ↦ min (labelEnergy (energyLabel h I X₀ x)) M) M fun x ↦ by
    rw [abs_of_nonneg (le_min (labelEnergy_nonneg _) hM)]
    exact min_le_right _ _

theorem cutEnergy_apply {M : ℝ} (hM : 0 ≤ M) (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    cutEnergy h I X₀ M hM ψ x = (min (labelEnergy (energyLabel h I X₀ x)) M : ℝ) * ψ x := rfl

theorem isSelfAdjoint_cutEnergy {M : ℝ} (hM : 0 ≤ M) : IsSelfAdjoint (cutEnergy h I X₀ M hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  refine (lp.inner_eq_tsum _ _).trans (Eq.trans (tsum_congr fun x ↦ ?_) (lp.inner_eq_tsum _ _).symm)
  change ⟪cutEnergy h I X₀ M hM ψ x, φ x⟫_ℂ = ⟪ψ x, cutEnergy h I X₀ M hM φ x⟫_ℂ
  rw [cutEnergy_apply, cutEnergy_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

theorem cutEnergy_mul_patternCut {M : ℝ} (hM : 0 ≤ M) :
    cutEnergy h I X₀ M hM * patternCut h I X₀ = 0 := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change cutEnergy h I X₀ M hM (labelCut (energyLabel h I X₀) 0 ψ) x = 0
  rw [cutEnergy_apply, labelCut_apply]
  split_ifs with hx
  · rw [hx, labelEnergy_zero, min_eq_left hM]
    simp
  · rw [mul_zero]

theorem hasEnergyColumn_cutEnergy {M : ℝ} (hM : 0 ≤ M) :
    HasEnergyColumn h I J X₀ (cutEnergy h I X₀ M hM) 1 := by
  classical
  intro l F
  have h1 : cutEnergy h I X₀ M hM * labelCut (energyLabel h I X₀) l =
      ((min (labelEnergy l) M : ℝ) : ℂ) • labelCut (energyLabel h I X₀) l := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change cutEnergy h I X₀ M hM (labelCut (energyLabel h I X₀) l ψ) x =
      ((min (labelEnergy l) M : ℝ) : ℂ) * labelCut (energyLabel h I X₀) l ψ x
    rw [cutEnergy_apply, labelCut_apply]
    split_ifs with hx
    · rw [hx]
    · rw [mul_zero, mul_zero]
  have h0 : 0 ≤ min (labelEnergy l) M := le_min (labelEnergy_nonneg _) hM
  have h2 : ∀ k, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X₀) k *
      cutEnergy h I X₀ M hM * labelCut (energyLabel h I X₀) l‖ ≤
        if k = l then min (labelEnergy l) M else 0 := fun k ↦ by
    rw [Pi.one_apply, one_mul, mul_assoc, h1, mul_smul_comm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg h0]
    split_ifs with hk
    · subst hk
      rw [labelCut_mul_self]
      exact mul_le_of_le_one_right h0 (norm_labelCut_le _)
    · rw [labelCut_mul_of_ne hk, norm_zero, mul_zero]
  refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
  rw [Finset.sum_ite_eq']
  change _ ≤ 1 * max (labelEnergy l) J
  rw [one_mul]
  split_ifs
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact (labelEnergy_nonneg l).trans (le_max_left _ _)

/-- A bound of the energy inside `X₀` from bounds with a cutoff. -/
theorem tsum_labelEnergy_le {ψ : ConfigL2 𝔼 κ} {R : ℝ}
    (hR : ∀ M (hM : 0 ≤ M), (⟪ψ, cutEnergy h I X₀ M hM ψ⟫_ℂ).re ≤ R) :
    Summable (fun x ↦ labelEnergy (energyLabel h I X₀ x) * ‖ψ x‖ ^ 2) ∧
      ∑' x, labelEnergy (energyLabel h I X₀ x) * ‖ψ x‖ ^ 2 ≤ R := by
  have h0 : ∀ x, 0 ≤ labelEnergy (energyLabel h I X₀ x) * ‖ψ x‖ ^ 2 := fun x ↦
    mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _)
  have key : ∀ s : Finset (𝔼 → κ),
      ∑ x ∈ s, labelEnergy (energyLabel h I X₀ x) * ‖ψ x‖ ^ 2 ≤ R := fun s ↦ by
    set M := ∑ x ∈ s, labelEnergy (energyLabel h I X₀ x) with hMdef
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ labelEnergy_nonneg _
    have h1 : HasSum (fun x ↦ min (labelEnergy (energyLabel h I X₀ x)) M * ‖ψ x‖ ^ 2)
        (⟪ψ, cutEnergy h I X₀ M hM ψ⟫_ℂ).re := by
      refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) ψ _)).congr_fun fun x ↦ ?_
      rw [cutEnergy_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx ↦ ?_)) ((sum_le_hasSum s (fun x _ ↦
      mul_nonneg (le_min (labelEnergy_nonneg _) hM) (sq_nonneg _)) h1).trans (hR M hM))
    rw [min_eq_left (Finset.single_le_sum
      (f := fun x ↦ labelEnergy (energyLabel h I X₀ x)) (fun _ _ ↦ labelEnergy_nonneg _) hx)]
  have h1 := summable_of_sum_le h0 key
  exact ⟨h1, h1.tsum_le_of_sum_le key⟩

/-- If `U` preserves every closed subspace that the spaces `𝒞_X` preserve, then so does `U*`. -/
theorem star_apply_mem_of_forall {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, star A ∈ 𝒞 X)
    (hU : ∀ F : Submodule ℂ (ConfigL2 𝔼 κ), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F)
    {F : Submodule ℂ (ConfigL2 𝔼 κ)} (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ)))
    (hF𝒞 : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) : ∀ ψ ∈ F, star U ψ ∈ F := by
  have : CompleteSpace F := hFc.completeSpace_coe
  have h1 : ∀ φ ∈ Fᗮ, U φ ∈ Fᗮ := hU Fᗮ F.isClosed_orthogonal fun X T hT ψ hψ ↦ by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h2 := (Submodule.mem_orthogonal _ _).1 hψ _ (hF𝒞 X _ (h𝒞 X T hT) u hu)
    rwa [show ⟪star T u, ψ⟫_ℂ = ⟪u, T ψ⟫_ℂ from ContinuousLinearMap.adjoint_inner_left T ψ u]
      at h2
  intro ψ hψ
  rw [← F.orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro φ hφ
  rw [show ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ from ContinuousLinearMap.adjoint_inner_left U φ ψ]
  exact (Submodule.mem_orthogonal _ _).1 (h1 φ hφ) ψ hψ

/-- **The low states above several patterns from the transformation.** The conclusions of
`LGT.PatternGap.exists_isGappedGroundSpaceOn_unitary` for a transformation as in
`LGT.PatternGap.IsTransform`, with the error `η` and the size `r`. The lower end `E - η` of the
window of the low energies does not depend on the subspace `F`. -/
theorem IsTransform.exists_isGappedGroundSpaceOn_window {ι : Type*} [Fintype 𝔼] [Fintype ι]
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {κ₀ η r E : ℝ} {n₀ : ℕ}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : IsTransform h I J 𝒞 V κ₀ η r U E) (hκ : 0 < κ₀)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hVm : ∀ X, V X ∈ 𝒞 X) (hVs : ∀ X, IsSelfAdjoint (V X))
    {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
    {D : ℕ → Set (𝔼 → κ)} {Δ₀ : ℝ}
    (hp : Function.Injective p) (hpat : ∀ x, (∀ b, h b x = 0) ↔ ∃ i, p i = x)
    (hFc : IsClosed (F : Set (ConfigL2 𝔼 κ))) (hpF : ∀ i, ketL2 (p i) ∈ F)
    (hF𝒞 : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F)
    (hphase : ∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F)
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = ∑ b, h b x)
    (hFS : ∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) (hD : ∀ M, (D M).Finite) (hDmono : Monotone D)
    (hDex : ∀ x, ∃ M, x ∈ D M) (hΔ₀ : 0 ≤ Δ₀)
    (hgap : ∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
      Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) (hηΔ : 2 * η < (1 - r) * Δ₀) :
    ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E' : ι → ℝ),
      IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E' (E - η) (2 * η)
        ((1 - r) * Δ₀) ∧
      (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
        Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
        ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
          Real.exp (κ₀ * X₀.card) * (r * J + 6 * η) * ‖w‖ ^ 2) ∧
      (∀ i, star U (ketL2 (p i)) ∈ F) ∧
      ∀ w ∈ Submodule.span ℂ (Set.range fun i ↦ star U (ketL2 (p i))), ∃ φ : ConfigL2 𝔼 κ,
        ‖φ‖ ≤ η * ‖w‖ ∧
        ∀ x, (∑ b, h b x : ℝ) * w x + (∑ X, V X) w x = (E - η + η : ℝ) * w x + φ x := by
  classical
  obtain ⟨hU, hUF, hlow, -, -, hN⟩ := id hT
  obtain ⟨hlb, hUgap, hobs⟩ := hT.gap_observable hκ hJ hh hr0 hr1
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have : CompleteSpace F := hFc.completeSpace_coe
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2
  have hadj : ∀ ψ φ, ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ := fun ψ φ ↦
    ContinuousLinearMap.adjoint_inner_left U φ ψ
  -- the inverse preserves `F`
  have hUF' : ∀ ψ ∈ F, star U ψ ∈ F :=
    star_apply_mem_of_forall h𝒞.star_mem hUF hFc hF𝒞
  -- the trial states
  let e : ι → ConfigL2 𝔼 κ := fun i ↦ star U (ketL2 (p i))
  have hUe : ∀ i, U (e i) = ketL2 (p i) := fun i ↦ hU1 _
  have he : LinearIndependent ℂ e := by
    refine LinearIndependent.of_comp (U : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) ?_
    have h1 : (U : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) ∘ e = fun i ↦ ketL2 (p i) := funext hUe
    rw [h1, Fintype.linearIndependent_iff]
    intro g hg i
    have h2 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ⟪ketL2 (p i), ψ⟫_ℂ) hg
    simp only [inner_sum, inner_smul_right, inner_ketL2, inner_zero_right] at h2
    have h3 : ∀ j, g j * ketL2 (p j) (p i) = if j = i then g j else 0 := fun j ↦ by
      rw [ketL2_apply]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, hp.eq_iff, Ne.symm hj]
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2
  have heL : ∀ w ∈ Submodule.span ℂ (Set.range e), ∀ x, (∃ b, h b x ≠ 0) → U w x = 0 := by
    intro w hw x hx
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hUe, ketL2_apply, ite_eq_right]
      rintro rfl
      obtain ⟨b, hb⟩ := hx
      exact hb ((hpat _).2 ⟨i, rfl⟩ b)
    | zero => rw [map_zero]; rfl
    | add y z _ _ hy hz => rw [map_add, lp.coeFn_add, Pi.add_apply, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, lp.coeFn_smul, Pi.smul_apply, hy, smul_zero]
  have hTF : ∀ ψ ∈ F, (∑ X, V X) ψ ∈ F := fun ψ hψ ↦ by
    rw [_root_.sum_apply]
    exact Submodule.sum_mem _ fun X _ ↦ hF𝒞 X _ (hVm X) ψ hψ
  have hTs : IsSelfAdjoint (∑ X, V X) := isSelfAdjoint_sum _ fun X _ ↦ hVs X
  -- a vector in the domain
  have hdom : ∀ {w z : ConfigL2 𝔼 κ}, (∀ x, z x = (∑ b, h b x : ℝ) * w x + (∑ X, V X) w x) →
      ∀ x, (z - (∑ X, V X) w) x = (∑ b, h b x : ℝ) * w x := fun hz x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
  obtain ⟨Ψ, E', hΨ⟩ := exists_isGappedGroundSpaceOn_of_trialStates (K := F)
    (d := fun x ↦ ∑ b, h b x) (T := ∑ X, V X) hd' hdd hFS hTs hTF hphase hD hDmono hDex
    (fun i ↦ hUF' _ (hpF i)) he (m := E - η) (μ := E + η) (γ := E + (1 - r) * Δ₀ - η)
    (by linarith)
    (fun w hw ↦ by
      obtain ⟨φ, hφ, hφ'⟩ := hlow w (heL w hw)
      refine ⟨(E : ℂ) • w + φ, fun x ↦ (hφ' x).symm, ?_⟩
      have h1 : (⟪w, φ⟫_ℂ).re ≤ η * ‖w‖ ^ 2 :=
        (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hφ (norm_nonneg _)).trans (le_of_eq (by ring))))
      rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
        ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [← RCLike.re_eq_complex_re] at h1
      linarith)
    (fun w _ z hz ↦ by simpa using hlb w _ (hdom hz))
    (fun w hwF hwe z hz ↦ by
      have h1 := hUgap F Δ₀ hFc hF𝒞 hΔ₀ (fun χ hχ hχp ↦
        hgap χ hχ fun i ↦ hχp _ ((hpat _).2 ⟨i, rfl⟩)) w hwF (fun x hx ↦ by
          obtain ⟨i, rfl⟩ := (hpat x).1 hx
          rw [← inner_ketL2, ← hadj]
          exact hwe i) _ (hdom hz)
      simpa using h1)
  refine ⟨Ψ, E', ?_, fun w hw X₀ hX₀ h1𝒞 ↦ ?_, fun i ↦ hUF' _ (hpF i),
    fun w hw ↦ by rw [sub_add_cancel]; exact hlow w (heL w hw)⟩
  · convert hΨ using 1 <;> ring
  · -- the local energy
    obtain ⟨z, -, hz, hzE⟩ := exists_energy_le_of_mem_span hΨ.orthonormal hΨ.eigen
      (μ := E + η) (fun j ↦ by linarith [hΨ.energy_le j]) hw
    have h1 := tsum_labelEnergy_le (h := h) (I := I) (X₀ := X₀) (ψ := w)
      (R := Real.exp (κ₀ * X₀.card) * (r * J + 6 * η) * ‖w‖ ^ 2) fun M hM ↦ by
        have h2 := hobs X₀ (cutEnergy h I X₀ M hM) 1 hX₀ (by
          have h3 := h𝒞.diagonal_mul X₀ 1 h1𝒞 (cutEnergy h I X₀ M hM)
            (fun l ↦ ((min (labelEnergy l) M : ℝ) : ℂ)) fun ψ x ↦ cutEnergy_apply hM ψ x
          rwa [mul_one] at h3) (isSelfAdjoint_cutEnergy hM) zero_le_one
          (hasEnergyColumn_cutEnergy hM) (cutEnergy_mul_patternCut hM) w _ (hdom hz)
        rw [sub_add_cancel, one_mul] at h2
        refine (le_abs_self _).trans (h2.trans ?_)
        rw [mul_assoc (Real.exp _) (r * J + 6 * η)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    simpa only [labelEnergy_energyLabel hpos] using h1

/-- **The low states above several patterns, with the transformation.** The setting is that of
`LGT.PatternGap.exists_isGappedGroundSpaceOn`. In addition to its conclusions there is a unitary
operator `U`, nearly local with the size `C a` (`LGT.PatternGap.IsNearlyLocal`), such that the
vectors `U* 1_{p_i}` are in `F` and `‖H w - (E₀ + η) w‖ ≤ η ‖w‖` for every `w` in their span. -/
theorem exists_isGappedGroundSpaceOn_unitary {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] [Fintype ι] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      Function.Injective p → (∀ x, (∀ b, h b x = 0) ↔ ∃ i, p i = x) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → (∀ i, ketL2 (p i) ∈ F) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E : ι → ℝ) (E₀ : ℝ)
        (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
          Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
          ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
            Real.exp (κ₀ * X₀.card) * (C * a * J + 6 * η) * ‖w‖ ^ 2) ∧
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧ IsNearlyLocal 𝒞 (C * a) U ∧
        (∀ i, star U (ketL2 (p i)) ∈ F) ∧
        ∀ w ∈ Submodule.span ℂ (Set.range fun i ↦ star U (ketL2 (p i))), ∃ φ : ConfigL2 𝔼 κ,
          ‖φ‖ ≤ η * ‖w‖ ∧
          ∀ x, (∑ b, h b x : ℝ) * w x + (∑ X, V X) w x = (E₀ + η : ℝ) * w x + φ x := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_two_sided hκ
  refine ⟨a₀, C, ha₀, hC, hCa.trans (by norm_num), ?_⟩
  intro 𝔼 κ B ι _ _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha p F d' S D Δ₀ η hp hpat
    hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀ hgap hη hηΔ
  obtain ⟨U, E, hU, hUF, hlow, hform, hQ, hN, -⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  rw [← hη] at hlow hform
  have hT : IsTransform h I J 𝒞 V κ₀ η (C * a) U E := ⟨hU, hUF, hlow, hform, hQ, hN⟩
  obtain ⟨Ψ, E', h1, h2, h3, h4⟩ := hT.exists_isGappedGroundSpaceOn_window hκ hJ hh
    (mul_nonneg hC ha0) ((mul_le_mul_of_nonneg_left ha hC).trans hCa) h𝒞 hV.mem hVs hp hpat
    hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀ hgap hηΔ
  exact ⟨Ψ, E', _, U, h1, h2, hU, hN, h3, h4⟩

/-- **The low states above several patterns.** For every `κ₀ > 0` there are `a₀ > 0` and `C ≥ 0`
with `C a₀ ≤ 1` and the following property. Let `h`, `𝒞`, `V` and `a ≤ a₀` be as in
`LGT.PatternGap.exists_gap`, and let `p_i`, `i ∈ ι`, be the finitely many patterns, the
configurations in which all `h_b` vanish. Let `F` be a closed subspace of `ℓ²` that contains the
functions `1_{p_i}` and that is invariant under all `𝒞_X`, the phases of `H₀ = ∑_b h_b` and the
restrictions to finite sets that exhaust the configurations; on the configurations that occur in
`F`, let `H₀` agree with a function that tends to infinity. Let `Δ₀` be a lower bound of `H₀` on the
functions in `F` that vanish on the patterns, and `2 η < (1 - C a) Δ₀` for
`η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`. Then for `H = H₀ + ∑_X V_X` there are a number `E₀` and orthonormal
eigenvectors `Ψ_i` in `F`, `i ∈ ι`, such that

* the eigenvalues are in `[E₀, E₀ + 2 η]`, and `H ≥ E₀ + (1 - C a) Δ₀` on the finitely supported
  functions in `F` that are orthogonal to all `Ψ_i`;
* for every `w` in the span of the `Ψ_i` and every `X₀ ≠ ∅` with `1 ∈ 𝒞_{X₀}` the energy of the
  `h_b` inside `X₀` is at most `e^{κ₀ |X₀|} (C a J + 6 η) ‖w‖²`. -/
theorem exists_isGappedGroundSpaceOn {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] [Fintype ι] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      Function.Injective p → (∀ x, (∀ b, h b x = 0) ↔ ∃ i, p i = x) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → (∀ i, ketL2 (p i) ∈ F) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E : ι → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
          Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
          ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
            Real.exp (κ₀ * X₀.card) * (C * a * J + 6 * η) * ‖w‖ ^ 2 := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_isGappedGroundSpaceOn_unitary hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B ι _ _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha p F d' S D Δ₀ η hp hpat
    hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀ hgap hη hηΔ
  obtain ⟨Ψ, E, E₀, -, h1, h2, -⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha hp hpat hFc hpF hF𝒞 hphase
    hd' hdd hFS hD hDmono hDex hΔ₀ hgap hη hηΔ
  exact ⟨Ψ, E, E₀, h1, h2⟩

end PatternGap

end LGT

end
