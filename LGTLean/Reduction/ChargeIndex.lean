/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ChargeEnds

/-!
# The phase of the charge of a region in a gapped state

Let `H = d + ∑_k h_k` have a unique ground state `Ω` on a closed subspace `𝒦`, with a gap, and let
`C` be the charge of a set `Γ` of sites that only the terms near two ends change
(`LGTLean/Reduction/ChargeEnds.lean`).

* `LGT.ChargeEnds.norm_filter_charge_sub_le`: the filtered charge is nearly `C + K₁ + K₂`, with an
  operator `K_i` for each end.
* `LGT.ChargeEnds.filter_charge_apply`: **`Ω` is an eigenvector of the filtered charge**, with the
  mean charge `⟨Ω, C Ω⟩` as eigenvalue. This is where the gap enters.
* `LGT.ChargeEnds.norm_ends_apply_sub_le`: on an eigenvector of the filtered charge the product of
  the operators of the two ends is nearly the phase of the eigenvalue.
* `LGT.ChargeEnds.norm_mul_sub_exp_le`: let the phase `e^{-iφ C}` be the product `ζ₁ ζ₂` of two
  operators near the ends on the vectors of `𝒦`. Then `⟨M₁⟩ ⟨M₂⟩` is nearly `e^{-iφ⟨C⟩}` in the
  state `Ω`, where `M_i` is the product of `ζ_i` and the operator of the end `i`, if `M₁` and `M₂`
  are nearly uncorrelated.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalCutoff

namespace ChargeEnds

variable {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K] [DecidableEq K] {w : 𝔼 → κ → ℝ}
  {c₀ : ℝ} (hw : ∀ e l, |w e l| ≤ c₀) {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {S : K → Finset 𝔼} {Φ : 𝔄.Interaction S} {d : (𝔼 → κ) → ℝ} {s : ℝ} (hs : 0 < s) {Γ : Finset 𝔼}

/-- **Two sets of terms near the two ends of `Γ`.** The terms in `B₁` and in `B₂` change the charge
of `Γ`, all others do not; `F_i` contains the terms that are reached from a term in `B_i` in fewer
than `R` steps, and no term of `B_{3-i}`. -/
structure HasEnds (Φ : 𝔄.Interaction S) (hw : ∀ e l, |w e l| ≤ c₀) (Γ : Finset 𝔼)
    (B₁ B₂ F₁ F₂ : Finset K) (R : ℕ) : Prop where
  disjoint : Disjoint B₁ B₂
  current_eq_zero : ∀ k ∉ B₁ ∪ B₂, UnitaryFlow.current (Φ.term k) (chargeOp hw Γ) = 0
  subset₁ : B₁ ⊆ F₁
  subset₂ : B₂ ⊆ F₂
  disjoint₁ : Disjoint F₁ B₂
  disjoint₂ : Disjoint F₂ B₁
  ball₁ : ∀ k ∈ B₁, ball S (S k) R ⊆ F₁
  ball₂ : ∀ k ∈ B₂, ball S (S k) R ⊆ F₂

/-- The current of the terms of `F` is that of the terms in `B`. -/
theorem HasEnds.current_eq {B₁ B₂ F₁ F₂ : Finset K} {R : ℕ} (h : HasEnds Φ hw Γ B₁ B₂ F₁ F₂ R) :
    UnitaryFlow.current (Φ.hamiltonianOn F₁) (chargeOp hw Γ) =
        UnitaryFlow.current (Φ.hamiltonianOn B₁) (chargeOp hw Γ) ∧
      UnitaryFlow.current (Φ.hamiltonianOn F₂) (chargeOp hw Γ) =
        UnitaryFlow.current (Φ.hamiltonianOn B₂) (chargeOp hw Γ) ∧
      UnitaryFlow.current (Φ.hamiltonianOn Finset.univ) (chargeOp hw Γ) =
        UnitaryFlow.current (Φ.hamiltonianOn B₁) (chargeOp hw Γ) +
          UnitaryFlow.current (Φ.hamiltonianOn B₂) (chargeOp hw Γ) := by
  simp only [current_hamiltonianOn]
  refine ⟨(Finset.sum_subset h.subset₁ fun k hk hkB ↦ h.current_eq_zero k ?_).symm,
    (Finset.sum_subset h.subset₂ fun k hk hkB ↦ h.current_eq_zero k ?_).symm, ?_⟩
  · rw [Finset.mem_union, not_or]
    exact ⟨hkB, Finset.disjoint_left.1 h.disjoint₁ hk⟩
  · rw [Finset.mem_union, not_or]
    exact ⟨Finset.disjoint_left.1 h.disjoint₂ hk, hkB⟩
  · rw [← Finset.sum_union h.disjoint]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ h.current_eq_zero k hk).symm

/-- The currents evolve nearly locally. -/
theorem norm_conj_current_sub_le {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J) (hd : IsOnSite 𝔄 d)
    (h𝔄 : IsSiteNet 𝔄) {j₀ : ℝ}
    (hj : ∀ k, ‖UnitaryFlow.current (Φ.term k) (chargeOp hw Γ)‖ ≤ j₀) {B F F' : Finset K} {R : ℕ}
    (hF : ∀ k ∈ B, ball S (S k) R ⊆ F) (hF' : ∀ k ∈ B, ball S (S k) R ⊆ F') (t : ℝ) :
    ‖(flowOn d hU.isSelfAdjoint_term F).conj t
        (UnitaryFlow.current (Φ.hamiltonianOn B) (chargeOp hw Γ)) -
      (flowOn d hU.isSelfAdjoint_term F').conj t
        (UnitaryFlow.current (Φ.hamiltonianOn B) (chargeOp hw Γ))‖ ≤
      B.card * (j₀ * (4 * (q * n) * Real.exp (filterSpeed n q J * |t| - 1 * R))) := by
  have hone : ∀ k ∈ B, ‖(flowOn d hU.isSelfAdjoint_term F).conj t
        (UnitaryFlow.current (Φ.term k) (chargeOp hw Γ)) -
      (flowOn d hU.isSelfAdjoint_term F').conj t
        (UnitaryFlow.current (Φ.term k) (chargeOp hw Γ))‖ ≤
      j₀ * (4 * (q * n) * Real.exp (filterSpeed n q J * |t| - 1 * R)) := fun k hk ↦ by
    have hmem := current_chargeOp_mem hw h𝔄 (Φ.mem k) Γ
    have hj0 : 0 ≤ j₀ := (norm_nonneg _).trans (hj k)
    have h1 : ∀ F, ball S (S k) R ⊆ F → ‖(flowOn d hU.isSelfAdjoint_term F).conj t
        (UnitaryFlow.current (Φ.term k) (chargeOp hw Γ)) -
      (flowOn d hU.isSelfAdjoint_term (ball S (S k) R)).conj t
        (UnitaryFlow.current (Φ.term k) (chargeOp hw Γ))‖ ≤
        j₀ * (2 * (q * n) * Real.exp (filterSpeed n q J * |t| - 1 * R)) := fun F hF ↦ by
      rw [conj_perturb_eq_heisenberg, conj_perturb_eq_heisenberg]
      refine (norm_localDynamics_sub_ball_le_min hU hd hmem hF t).trans ?_
      refine mul_le_mul (hj k) ((min_le_right _ _).trans ?_) (by positivity) hj0
      have h2 : ((S k).card : ℝ) ≤ q := by exact_mod_cast hU.card_le k
      gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((flowOn d hU.isSelfAdjoint_term
      (ball S (S k) R)).conj t (UnitaryFlow.current (Φ.term k) (chargeOp hw Γ))) _).trans ?_
    have h2 := h1 F (hF k hk)
    have h3 := h1 F' (hF' k hk)
    rw [norm_sub_rev] at h3
    linarith
  have hsum : ∀ V : UnitaryFlow (ConfigL2 𝔼 κ),
      V.conj t (UnitaryFlow.current (Φ.hamiltonianOn B) (chargeOp hw Γ)) =
        ∑ k ∈ B, V.conj t (UnitaryFlow.current (Φ.term k) (chargeOp hw Γ)) := fun V ↦ by
    rw [current_hamiltonianOn]
    simp only [UnitaryFlow.conj, Finset.mul_sum, Finset.sum_mul]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hone).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **The filtered charge is nearly the charge and one operator for each end.** The error is
exponentially small in a power of `R`, with a prefactor that is linear in the numbers of the sites
and of the terms that change the charge. -/
theorem norm_filter_charge_sub_le {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J) (hd : IsOnSite 𝔄 d)
    (h𝔄 : IsSiteNet 𝔄) {j₀ : ℝ} (hj0 : 0 ≤ j₀)
    (hj : ∀ k, ‖UnitaryFlow.current (Φ.term k) (chargeOp hw Γ)‖ ≤ j₀)
    {B₁ B₂ F₁ F₂ : Finset K} {R : ℕ} (h : HasEnds Φ hw Γ B₁ B₂ F₁ F₂ R) :
    ‖(flowOn d hU.isSelfAdjoint_term Finset.univ).filter
        (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ) - chargeOp hw Γ -
      (endCharge hw d hU.isSelfAdjoint_term hs F₁ Γ +
        endCharge hw d hU.isSelfAdjoint_term hs F₂ Γ)‖ ≤
      (3 * ‖chargeOp hw Γ‖ + (B₁.card + B₂.card) * j₀) *
        (filterLocalityConst 1 s (4 * (q * n)) 1 * Real.exp
          (-(filterLocalityRate 1 s (filterSpeed n q J + 1) 1 * (R : ℝ) ^ kernelExponent 1))) := by
  obtain ⟨e₁, e₂, e₃⟩ := h.current_eq
  have hv := filterSpeed_pos hU.bound_nonneg n q
  set C := chargeOp hw Γ with hC
  set M := 3 * ‖C‖ + (B₁.card + B₂.card) * j₀ with hM
  have hM0 : 0 ≤ M := by positivity
  let U (F : Finset K) := flowOn d hU.isSelfAdjoint_term F
  let D (t : ℝ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := (U Finset.univ).conj t C - C -
    (((U F₁).conj t C - C) + ((U F₂).conj t C - C))
  have hD : ∀ t, ‖D t‖ ≤ M * min 2 (4 * (q * n) *
      Real.exp ((filterSpeed n q J + 1) * |t| - 1 * R)) := fun t ↦ by
    have ht := abs_nonneg t
    rw [mul_min_of_nonneg _ _ hM0]
    refine le_min ?_ ?_
    · have h1 : ∀ F, ‖(U F).conj t C - C‖ ≤ 2 * ‖C‖ := fun F ↦
        (norm_sub_le _ _).trans (by linarith [(U F).norm_conj_le t C])
      have h2 : ‖D t‖ ≤ 2 * ‖C‖ + (2 * ‖C‖ + 2 * ‖C‖) := (norm_sub_le _ _).trans
        (add_le_add (h1 _) ((norm_add_le _ _).trans (add_le_add (h1 _) (h1 _))))
      have h3 : 0 ≤ ((B₁.card : ℝ) + B₂.card) * j₀ := by positivity
      linarith
    · have hexp : ∀ s, |s| ≤ |t| → ∀ B : Finset K, (B.card : ℝ) * (j₀ * (4 * (q * n) *
          Real.exp (filterSpeed n q J * |s| - 1 * R))) ≤ B.card * (j₀ * (4 * (q * n) *
            Real.exp (filterSpeed n q J * |t| - 1 * R))) := fun s hs B ↦ by gcongr
      have h1 := (diagonalFlow d).norm_conj_sub_add_le
        (isSymmetric_of_isSelfAdjoint (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn
          hU.isSelfAdjoint_term Finset.univ))
        (isSymmetric_of_isSelfAdjoint (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn
          hU.isSelfAdjoint_term F₁))
        (isSymmetric_of_isSelfAdjoint (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn
          hU.isSelfAdjoint_term F₂)) (C := C) (fun t x ↦ chargeOp_phase hw Γ d t x)
        (by rw [e₁, e₂, e₃]) (t := t)
        (fun s hs ↦ (by
          rw [e₁]
          exact (norm_conj_current_sub_le hw hU hd h𝔄 hj (fun k _ ↦ Finset.subset_univ _)
            h.ball₁ s).trans (hexp s hs B₁)))
        (fun s hs ↦ (by
          rw [e₂]
          exact (norm_conj_current_sub_le hw hU hd h𝔄 hj (fun k _ ↦ Finset.subset_univ _)
            h.ball₂ s).trans (hexp s hs B₂)))
      refine h1.trans ?_
      have h2 : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
      have h3 : 0 ≤ (3 : ℝ) * ‖C‖ := by positivity
      calc _ = ((B₁.card + B₂.card) * j₀) * (4 * (q * n) *
            (Real.exp (filterSpeed n q J * |t| - 1 * R) * |t|)) := by ring
        _ ≤ M * (4 * (q * n) * (Real.exp (filterSpeed n q J * |t| - 1 * R) * Real.exp |t|)) := by
            gcongr
            linarith
        _ = _ := by
            rw [← Real.exp_add]
            congr 3
            ring
  have hint := (integrable_abs_spectralKernel_mul_min (p := 1) le_rfl hs
    (by positivity : (0 : ℝ) ≤ 4 * (q * n)) (filterSpeed n q J + 1) 1 R).const_mul M
  refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (M := ∫ t, M * (|spectralKernel 1 s t| *
    min 2 (4 * (q * n) * Real.exp ((filterSpeed n q J + 1) * |t| - 1 * R))))
      (integral_nonneg fun t ↦ by positivity) fun x ↦ ?_) ?_
  · have hi : ∀ F, Integrable fun t : ℝ ↦
        (spectralKernel 1 s t : ℂ) • ((U F).conj t C - C) x := fun F ↦ by
      have h1 : Integrable fun t : ℝ ↦ (spectralKernel 1 s t : ℂ) • C x :=
        (Complex.ofRealCLM.integrable_comp
          (integrable_spectralKernel (p := 1) le_rfl hs)).smul_const _
      exact (((U F).integrable_conj (integrable_spectralKernel (p := 1) le_rfl hs) C x).sub
        h1).congr (.of_forall fun t ↦ by simp only [Pi.sub_apply, sub_apply, smul_sub])
    have h1 : ((U Finset.univ).filter (integrable_spectralKernel (p := 1) le_rfl hs) C - C -
        (endCharge hw d hU.isSelfAdjoint_term hs F₁ Γ +
          endCharge hw d hU.isSelfAdjoint_term hs F₂ Γ)) x =
        ∫ t : ℝ, (spectralKernel 1 s t : ℂ) • D t x := by
      rw [sub_apply, add_apply, endCharge, endCharge, ← hC,
        UnitaryFlow.filter_sub_apply _ le_rfl hs, UnitaryFlow.filter_sub_apply _ le_rfl hs,
        UnitaryFlow.filter_sub_apply _ le_rfl hs]
      refine (congrArg₂ (· - ·) rfl (integral_add (hi F₁) (hi F₂)).symm).trans
        ((integral_sub (hi _) ((hi F₁).add (hi F₂))).symm.trans
          (integral_congr_ae (.of_forall fun t ↦ ?_)))
      simp only [D, Pi.add_apply, sub_apply, add_apply, smul_sub, smul_add]
    rw [h1, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hint.mul_const _) (.of_forall fun t ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |spectralKernel 1 s t| * (M * min 2 (4 * (q * n) *
          Real.exp ((filterSpeed n q J + 1) * |t| - 1 * R)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((D t).le_of_opNorm_le (hD t) x) (abs_nonneg _)
      _ = _ := by ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_spectralKernel_mul_le le_rfl hs (by positivity)
      (by positivity) one_pos (Nat.cast_nonneg R)) hM0

/-! ### The ground state -/

variable {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} {Ω : ConfigL2 𝔼 κ} {E₀ Δ : ℝ}

/-- The mean charge of `Γ`. -/
def meanCharge (w : 𝔼 → κ → ℝ) (Ω : ConfigL2 𝔼 κ) (Γ : Finset 𝔼) : ℝ :=
  ∑' x, chargeFn w Γ x * ‖Ω x‖ ^ 2

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem inner_chargeOp (Ω : ConfigL2 𝔼 κ) (Γ : Finset 𝔼) :
    ⟪Ω, chargeOp hw Γ Ω⟫_ℂ = meanCharge w Ω Γ := by
  rw [lp.inner_eq_tsum, meanCharge, Complex.ofReal_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [chargeOp_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

/-- **The ground state is an eigenvector of the filtered charge**, with the mean charge. -/
theorem filter_charge_apply [𝒦.HasOrthogonalProjection] {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hT : IsSelfAdjoint T) (hΩ : IsGappedGroundStateOn 𝒦 d T Ω E₀ Δ) (hsΔ : s < Δ)
    {B : ℕ → Set (𝔼 → κ)} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ 𝒦, cut (B M) ψ ∈ 𝒦) (hTK : ∀ ψ ∈ 𝒦, T ψ ∈ 𝒦)
    (hdK : ∀ s, ∀ ψ ∈ 𝒦, phase d s ψ ∈ 𝒦) (hCK : ∀ ψ ∈ 𝒦, chargeOp hw Γ ψ ∈ 𝒦) :
    (diagonalAddFlow d hT).filter (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ) Ω =
      (meanCharge w Ω Γ : ℂ) • Ω := by
  have hspace : IsGappedGroundSpaceOn 𝒦 d T (fun _ : Unit ↦ Ω) (fun _ ↦ E₀) E₀ 0 Δ :=
    { mem := fun _ ↦ hΩ.mem
      orthonormal := ⟨fun _ ↦ hΩ.norm_eq_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
      eigen := fun _ ↦ hΩ.eigen
      le_energy := fun _ ↦ le_rfl
      energy_le := fun _ ↦ (add_zero E₀).ge
      gap := fun y hy hs h0 ↦ hΩ.gap y hy hs (h0 ()) }
  have h1 := hspace.filter_mem hB hmono hex hBK hT hTK hdK (p := 1) le_rfl hs (by linarith) hCK
    (Submodule.subset_span ⟨(), rfl⟩)
  rw [Set.range_const] at h1
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h1
  have hgraph := (mem_graph_diagonalAddFlow (d := d) hT (x := Ω) (y := (E₀ : ℂ) • Ω)).2
    fun x ↦ (hΩ.eigen x).symm
  have h2 := UnitaryFlow.inner_filter_of_mem_graph _ (p := 1) le_rfl hs (chargeOp hw Γ) hgraph
    hgraph
  rw [← hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ.norm_eq_one, sub_self,
    spectralCutoff_zero 1 hs, inner_chargeOp] at h2
  rw [← hz]
  congr 1
  simpa using h2

/-- **The operators of the two ends on an eigenvector of the filtered charge.** Let the phase
`e^{-iφ C}` of the charge of `Γ` be `ζ₁ ζ₂` on `𝒦`, with operators on the disjoint sets `Z₁`, `Z₂`,
which contain the supports of the terms of `F₁` and of `F₂`. If the filtered charge is
`C + K₁ + K₂` up to `ε` and has the unit vector `x` as eigenvector with the eigenvalue `r`, then
`‖M₁ M₂ x - e^{-iφr} x‖ ≤ ε |φ|`, where `M_i` is `ζ_i` times the operator of the end `i`. -/
theorem norm_ends_apply_sub_le (h𝔄 : IsSiteNet 𝔄) (hcomm : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d)
    (hq : IsOnSite 𝔄 (chargeFn w Γ)) (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) {F₁ F₂ : Finset K}
    {Z₁ Z₂ : Finset 𝔼} (hF₁ : ∀ k ∈ F₁, S k ⊆ Z₁) (hF₂ : ∀ k ∈ F₂, S k ⊆ Z₂) (hZ : Disjoint Z₁ Z₂)
    (hΩ : ‖Ω‖ = 1) (hΩK : Ω ∈ 𝒦) {φ ε r : ℝ}
    (hfilter : (flowOn d hΦ Finset.univ).filter (integrable_spectralKernel (p := 1) le_rfl hs)
      (chargeOp hw Γ) Ω = (r : ℂ) • Ω)
    (hε : ‖(flowOn d hΦ Finset.univ).filter (integrable_spectralKernel (p := 1) le_rfl hs)
      (chargeOp hw Γ) - chargeOp hw Γ -
        (endCharge hw d hΦ hs F₁ Γ + endCharge hw d hΦ hs F₂ Γ)‖ ≤ ε)
    {ζ₁ ζ₂ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hζ₂ : ζ₂ ∈ 𝔄.region Z₂)
    (hζ : ∀ ψ ∈ 𝒦, phase (chargeFn w Γ) φ ψ = ζ₁ (ζ₂ ψ))
    (hXK : ∀ F, ∀ ψ ∈ 𝒦, endOp hw d hΦ hs F Γ φ ψ ∈ 𝒦) :
    ‖((ζ₁ * endOp hw d hΦ hs F₁ Γ φ) * (ζ₂ * endOp hw d hΦ hs F₂ Γ φ)) Ω -
      Complex.exp (-(φ * r) * Complex.I) • Ω‖ ≤ ε * |φ| := by
  set K₁ := endCharge hw d hΦ hs F₁ Γ with hK₁
  set K₂ := endCharge hw d hΦ hs F₂ Γ with hK₂
  set X₁ := endOp hw d hΦ hs F₁ Γ φ with hX₁
  set X₂ := endOp hw d hΦ hs F₂ Γ φ with hX₂
  have hs₁ := isSelfAdjoint_endCharge hw (d := d) hΦ hs F₁ Γ
  have hs₂ := isSelfAdjoint_endCharge hw (d := d) hΦ hs F₂ Γ
  have hs₁₂ := isSymmetric_of_isSelfAdjoint (hs₁.add hs₂)
  set P := diagonalFlow (chargeFn w Γ) with hP
  -- the evolution with the sum of the ends
  have hprod := P.relative_perturb_add (isSymmetric_of_isSelfAdjoint hs₁)
    (isSymmetric_of_isSelfAdjoint hs₂) hs₁₂ (fun t ↦ by
      rw [conj_diagonalFlow]
      exact 𝔄.commute_of_disjoint (D := Z₁) (D' := Z₂) hZ
        (endOp_mem_region hw h𝔄 hΦ hs F₁ Γ hcomm hd hq hF₁ t)
        (hq (endCharge_mem_region hw h𝔄 hΦ hs F₂ Γ hcomm hd hF₂) t)) φ
  have hVΩ : P.perturb (K₁ + K₂) hs₁₂ φ Ω = ((ζ₁ * X₁) * (ζ₂ * X₂)) Ω := by
    have h1 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ P φ (A Ω)) hprod
    change P φ (P (-φ) (P.perturb (K₁ + K₂) hs₁₂ φ Ω)) = P φ (X₁ (X₂ Ω)) at h1
    rw [P.apply_neg_apply, hP, ← phase_eq_diagonalFlow, hζ _ (hXK F₁ _ (hXK F₂ _ hΩK))] at h1
    have h2 : Commute ζ₂ X₁ := 𝔄.commute_of_disjoint (D := Z₂) (D' := Z₁) hZ.symm hζ₂
      (endOp_mem_region hw h𝔄 hΦ hs F₁ Γ hcomm hd hq hF₁ φ)
    have h3 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (X₂ Ω)) h2.eq
    change ζ₂ (X₁ (X₂ Ω)) = X₁ (ζ₂ (X₂ Ω)) at h3
    rw [hP, h1, h3]
    rfl
  -- the ground state is nearly an eigenvector
  have hder : HasDerivAt (fun t ↦ P t Ω) (-Complex.I • chargeOp hw Γ Ω) 0 := by
    have h1 := hasDerivAt_phase_apply (f := chargeFn w Γ) 1 (hasDerivAt_const (0 : ℝ) Ω)
      (φ := chargeOp hw Γ Ω) (fun x ↦ chargeOp_apply hw Γ Ω x)
    simp only [one_mul, phase_eq_diagonalFlow, UnitaryFlow.map_zero] at h1
    refine h1.congr_deriv ?_
    push_cast
    module
  rw [← hVΩ]
  exact P.norm_perturb_apply_sub_le hs₁₂ hder (q := r) (ε := ε) (by
    have h1 : -Complex.I • chargeOp hw Γ Ω - Complex.I • (K₁ + K₂) Ω + (Complex.I * r) • Ω =
        Complex.I • ((flowOn d hΦ Finset.univ).filter
          (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ) - chargeOp hw Γ -
            (K₁ + K₂)) Ω := by
      have h2 : ((flowOn d hΦ Finset.univ).filter
          (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ) - chargeOp hw Γ -
            (K₁ + K₂)) Ω = (r : ℂ) • Ω - chargeOp hw Γ Ω - (K₁ + K₂) Ω := by
        rw [← hfilter]
        rfl
      rw [h2]
      module
    rw [h1, norm_smul, Complex.norm_I, one_mul]
    simpa [hΩ] using ContinuousLinearMap.le_of_opNorm_le _ hε Ω) φ

/-- **The phase of the mean charge from the two ends.** Let the phase `e^{-iφ C}` of the charge of
`Γ` be `ζ₁ ζ₂` on `𝒦`, with operators on the disjoint sets `Z₁`, `Z₂`, which contain the supports of
the terms of `F₁` and of `F₂`. If the operators `M_i = ζ_i X_i`, with the operators `X_i` of the
ends, are uncorrelated in `Ω` up to `η`, and the filtered charge is `C + K₁ + K₂` up to `ε`, then
`|⟨M₁⟩ ⟨M₂⟩ - e^{-iφ⟨C⟩}| ≤ η + ε |φ|`. -/
theorem norm_mul_sub_exp_le (h𝔄 : IsSiteNet 𝔄) (hcomm : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d)
    (hq : IsOnSite 𝔄 (chargeFn w Γ)) (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) {F₁ F₂ : Finset K}
    {Z₁ Z₂ : Finset 𝔼} (hF₁ : ∀ k ∈ F₁, S k ⊆ Z₁) (hF₂ : ∀ k ∈ F₂, S k ⊆ Z₂) (hZ : Disjoint Z₁ Z₂)
    (hΩ : ‖Ω‖ = 1) (hΩK : Ω ∈ 𝒦) {φ ε η : ℝ}
    (hfilter : (flowOn d hΦ Finset.univ).filter (integrable_spectralKernel (p := 1) le_rfl hs)
      (chargeOp hw Γ) Ω = (meanCharge w Ω Γ : ℂ) • Ω)
    (hε : ‖(flowOn d hΦ Finset.univ).filter (integrable_spectralKernel (p := 1) le_rfl hs)
      (chargeOp hw Γ) - chargeOp hw Γ -
        (endCharge hw d hΦ hs F₁ Γ + endCharge hw d hΦ hs F₂ Γ)‖ ≤ ε)
    {ζ₁ ζ₂ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hζ₂ : ζ₂ ∈ 𝔄.region Z₂)
    (hζ : ∀ ψ ∈ 𝒦, phase (chargeFn w Γ) φ ψ = ζ₁ (ζ₂ ψ))
    (hXK : ∀ F, ∀ ψ ∈ 𝒦, endOp hw d hΦ hs F Γ φ ψ ∈ 𝒦)
    (hη : ‖⟪Ω, ((ζ₁ * endOp hw d hΦ hs F₁ Γ φ) * (ζ₂ * endOp hw d hΦ hs F₂ Γ φ)) Ω⟫_ℂ -
      ⟪Ω, (ζ₁ * endOp hw d hΦ hs F₁ Γ φ) Ω⟫_ℂ * ⟪Ω, (ζ₂ * endOp hw d hΦ hs F₂ Γ φ) Ω⟫_ℂ‖ ≤ η) :
    ‖⟪Ω, (ζ₁ * endOp hw d hΦ hs F₁ Γ φ) Ω⟫_ℂ * ⟪Ω, (ζ₂ * endOp hw d hΦ hs F₂ Γ φ) Ω⟫_ℂ -
      Complex.exp (-(φ * meanCharge w Ω Γ) * Complex.I)‖ ≤ η + ε * |φ| := by
  have h1 := norm_ends_apply_sub_le hw hs h𝔄 hcomm hd hq hΦ hF₁ hF₂ hZ hΩ hΩK hfilter hε hζ₂ hζ hXK
  set M := (ζ₁ * endOp hw d hΦ hs F₁ Γ φ) * (ζ₂ * endOp hw d hΦ hs F₂ Γ φ)
  have h2 : ‖⟪Ω, M Ω⟫_ℂ - Complex.exp (-(φ * meanCharge w Ω Γ) * Complex.I)‖ ≤ ε * |φ| := by
    have h3 : ⟪Ω, M Ω⟫_ℂ - Complex.exp (-(φ * meanCharge w Ω Γ) * Complex.I) =
        ⟪Ω, M Ω - Complex.exp (-(φ * meanCharge w Ω Γ) * Complex.I) • Ω⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    rw [h3]
    refine (norm_inner_le_norm _ _).trans ?_
    rwa [hΩ, one_mul]
  rw [norm_sub_rev] at hη
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hη h2)

end ChargeEnds

end LGT

end
