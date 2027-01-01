/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChargeTransport
import LGTLean.Reduction.LocalRelativeEvolution
import LGTLean.Reduction.SiteNet

/-!
# The charge of a region and its two ends

Let `H = d + ∑_k h_k` on `ℓ²(𝔼 → κ)` with an on-site function `d` that may be unbounded and bounded
local terms `h_k`, and let `C_Γ = ∑_{e ∈ Γ} w_e(x_e)` be the charge of a set `Γ` of sites, a bounded
function of the configuration. For a set `F` of terms let

`K_F(Γ) = ∫ f(t) e^{itH_F} C_Γ e^{-itH_F} dt - C_Γ` (`LGT.ChargeEnds.endCharge`),

with the filter `f`, `∫ f = 1`, and `X_F(Γ) = e^{iφ C_Γ} e^{-iφ (C_Γ + K_F(Γ))}`
(`LGT.ChargeEnds.endOp`).

* `LGT.ChargeEnds.endCharge_mem_region`, `LGT.ChargeEnds.endOp_mem_region`: `K_F(Γ)` and `X_F(Γ)`
  are operators on the supports of the terms of `F`, however large `Γ` is. Only the terms that
  change the charge of `Γ` contribute.
* `LGT.ChargeEnds.endOp_congr`: they depend only on the part of `Γ` in these supports.
* `LGT.ChargeEnds.intertwine_endOp`: a symmetry of the Hamiltonian maps them to those of the moved
  sets.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (V : UnitaryFlow E)

/-- A charge without a current does not change. -/
theorem conj_eq_of_current_eq_zero {W C : E →L[ℂ] E} (hW : (W : E →ₗ[ℂ] E).IsSymmetric)
    (hC : ∀ t x, C (V t x) = V t (C x)) (h : current W C = 0) (t : ℝ) :
    (V.perturb W hW).conj t C = C := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  have hd : ∀ s, HasDerivAt (fun t ↦ ⟪y, (V.perturb W hW).conj t C x⟫_ℂ) 0 s := fun s ↦ by
    refine (V.hasDerivAt_inner_conj hW hC x y s).congr_deriv ?_
    rw [h, conj_apply]
    simp
  have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  simpa only [conj_apply, neg_zero, (V.perturb W hW).map_zero] using h1

variable {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)

/-- The change of an operator under the filter is the filtered change. -/
theorem filter_sub_apply (C : E →L[ℂ] E) (x : E) :
    (V.filter (integrable_spectralKernel hp hs) C - C) x =
      ∫ t : ℝ, (spectralKernel p s t : ℂ) • (V.conj t C - C) x := by
  have h1 : ∫ t : ℝ, (spectralKernel p s t : ℂ) = 1 := by
    have h2 := integral_spectralKernel_mul_exp hp hs 0
    simpa [spectralCutoff_zero p hs] using h2
  have h3 : Integrable fun t : ℝ ↦ (spectralKernel p s t : ℂ) • C x :=
    (Complex.ofRealCLM.integrable_comp (integrable_spectralKernel hp hs)).smul_const _
  have h4 : C x = ∫ t : ℝ, (spectralKernel p s t : ℂ) • C x := by
    rw [integral_smul_const, h1, one_smul]
  rw [sub_apply, filter_apply]
  nth_rw 1 [h4]
  rw [← integral_sub (V.integrable_conj (integrable_spectralKernel hp hs) C x) h3]
  exact integral_congr_ae (.of_forall fun t ↦ by simp only [sub_apply, smul_sub])

theorem commute_filter_sub {A C : E →L[ℂ] E} (hA : ∀ t, Commute A (V.conj t C - C)) :
    Commute A (V.filter (integrable_spectralKernel hp hs) C - C) := by
  have hint : ∀ x, Integrable fun t : ℝ ↦ (spectralKernel p s t : ℂ) • (V.conj t C - C) x :=
    fun x ↦ by
      have h1 : Integrable fun t : ℝ ↦ (spectralKernel p s t : ℂ) • C x :=
        (Complex.ofRealCLM.integrable_comp (integrable_spectralKernel hp hs)).smul_const _
      exact ((V.integrable_conj (integrable_spectralKernel hp hs) C x).sub h1).congr
        (.of_forall fun t ↦ by simp only [Pi.sub_apply, sub_apply, smul_sub])
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change A ((V.filter (integrable_spectralKernel hp hs) C - C) x) =
    (V.filter (integrable_spectralKernel hp hs) C - C) (A x)
  rw [V.filter_sub_apply hp hs, V.filter_sub_apply hp hs, ← A.integral_comp_comm (hint x)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 := congrArg (fun B : E →L[ℂ] E ↦ B x) (hA t).eq
  change A ((V.conj t C - C) x) = (V.conj t C - C) (A x) at h1
  simp only [map_smul, h1]

end ManyBody.UnitaryFlow

namespace LGT

open FluxTail UniformTrotter LocalCutoff

namespace ChargeEnds

theorem conj_diagonalFlow {X : Type*} (q : X → ℝ) (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    (diagonalFlow q).conj t A = phaseConj q t A :=
  ContinuousLinearMap.ext fun ψ ↦ by
    rw [UnitaryFlow.conj_apply, ← phase_eq_diagonalFlow, ← phase_eq_diagonalFlow]
    rfl

variable {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {w : 𝔼 → κ → ℝ} {c₀ : ℝ}

/-! ### The charge of a set of sites -/

/-- The charge of the sites of `Γ` in a configuration. -/
def chargeFn (w : 𝔼 → κ → ℝ) (Γ : Finset 𝔼) (x : 𝔼 → κ) : ℝ := ∑ e ∈ Γ, w e (x e)

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem abs_chargeFn_le (hw : ∀ e l, |w e l| ≤ c₀) (Γ : Finset 𝔼) (x : 𝔼 → κ) :
    |chargeFn w Γ x| ≤ Γ.card * c₀ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ ↦ hw e (x e)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **The charge of the sites of `Γ`**, a multiplication operator. -/
def chargeOp (hw : ∀ e l, |w e l| ≤ c₀) (Γ : Finset 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  mulOp (chargeFn w Γ) _ (abs_chargeFn_le hw Γ)

variable (hw : ∀ e l, |w e l| ≤ c₀)

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem chargeOp_apply (Γ : Finset 𝔼) (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    chargeOp hw Γ ψ x = (chargeFn w Γ x : ℂ) * ψ x := rfl

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem isSelfAdjoint_chargeOp (Γ : Finset 𝔼) : IsSelfAdjoint (chargeOp hw Γ) :=
  isSelfAdjoint_mulOp _ _ _

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem norm_chargeOp_le (hc₀ : 0 ≤ c₀) (Γ : Finset 𝔼) : ‖chargeOp hw Γ‖ ≤ Γ.card * c₀ := by
  have h0 : 0 ≤ (Γ.card : ℝ) * c₀ := by positivity
  have h1 : ‖chargeOp hw Γ‖ ≤ |(Γ.card : ℝ) * c₀| := by
    unfold chargeOp mulOp
    exact LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _
  rwa [abs_of_nonneg h0] at h1

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem chargeOp_phase (Γ : Finset 𝔼) (d : (𝔼 → κ) → ℝ) (t : ℝ) (ψ : ConfigL2 𝔼 κ) :
    chargeOp hw Γ (diagonalFlow d t ψ) = diagonalFlow d t (chargeOp hw Γ ψ) :=
  lp.ext (funext fun x ↦ by
    rw [chargeOp_apply, diagonalFlow_apply, diagonalFlow_apply, chargeOp_apply]
    ring)

omit [Fintype 𝔼] in
theorem chargeOp_eq_sum (Γ : Finset 𝔼) : chargeOp hw Γ = ∑ e ∈ Γ, chargeOp hw {e} := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, chargeOp_apply, chargeFn]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [chargeOp_apply, chargeFn, Finset.sum_singleton]

omit [Fintype 𝔼] in
/-- The charge of the parts inside and outside of a set. -/
theorem chargeOp_inter_add_sdiff (Γ Z : Finset 𝔼) :
    chargeOp hw (Γ ∩ Z) + chargeOp hw (Γ \ Z) = chargeOp hw Γ := by
  rw [chargeOp_eq_sum hw (Γ ∩ Z), chargeOp_eq_sum hw (Γ \ Z), chargeOp_eq_sum hw Γ,
    Finset.sum_inter_add_sum_sdiff]

variable {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (h𝔄 : IsSiteNet 𝔄)

include h𝔄

theorem chargeOp_mem_region {Γ Z : Finset 𝔼} (h : Γ ⊆ Z) : chargeOp hw Γ ∈ 𝔄.region Z := by
  rw [chargeOp_eq_sum]
  refine sum_mem fun e he ↦ 𝔄.mem_region_of_subset (Finset.singleton_subset_iff.2 (h he))
    (h𝔄.mulOp_mem e _ fun x x' hx ↦ ?_)
  simp only [chargeFn, Finset.sum_singleton, hx]

theorem phase_chargeFn_mem {Γ Z : Finset 𝔼} (h : Γ ⊆ Z) (t : ℝ) :
    phase (chargeFn w Γ) t ∈ 𝔄.region Z := by
  induction Γ using Finset.induction_on with
  | empty =>
    have h1 : phase (chargeFn w (∅ : Finset 𝔼)) t = 1 := ContinuousLinearMap.ext fun ψ ↦
      lp.ext (funext fun x ↦ by simp [phase_apply, chargeFn])
    rw [h1]
    exact one_mem _
  | insert e Γ he ih =>
    have h1 : chargeFn w (insert e Γ) = fun x ↦ w e (x e) + chargeFn w Γ x :=
      funext fun x ↦ Finset.sum_insert he
    rw [h1, phase_add]
    refine mul_mem (phase_mem (fun θ hθ ↦ ?_) t) (ih ((Finset.subset_insert e Γ).trans h))
    exact 𝔄.mem_region_of_subset (Finset.singleton_subset_iff.2 (h (Finset.mem_insert_self e Γ)))
      (h𝔄.mulOp_mem e _ fun x x' hx ↦ by rw [hx])

/-- The current of a local operator contains only the charge in its region. -/
theorem current_chargeOp_eq {Z : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ 𝔄.region Z) (Γ : Finset 𝔼) :
    UnitaryFlow.current A (chargeOp hw Γ) = UnitaryFlow.current A (chargeOp hw (Γ ∩ Z)) := by
  have h1 : Commute A (chargeOp hw (Γ \ Z)) := 𝔄.commute_of_disjoint (D := Z) (D' := Γ \ Z)
    Finset.disjoint_sdiff hA (chargeOp_mem_region hw h𝔄 subset_rfl)
  rw [← chargeOp_inter_add_sdiff hw Γ Z, UnitaryFlow.current, UnitaryFlow.current, mul_add, add_mul,
    h1.eq, add_sub_add_right_eq_sub]

theorem current_chargeOp_mem {Z : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : A ∈ 𝔄.region Z) (Γ : Finset 𝔼) :
    UnitaryFlow.current A (chargeOp hw Γ) ∈ 𝔄.region Z := by
  rw [current_chargeOp_eq hw h𝔄 hA]
  have h1 := chargeOp_mem_region hw h𝔄 (Finset.inter_subset_right (s₁ := Γ) (s₂ := Z))
  exact Subalgebra.smul_mem _ (sub_mem (mul_mem hA h1) (mul_mem h1 hA)) _

/-! ### The ends -/

variable {S : K → Finset 𝔼} {Φ : 𝔄.Interaction S} {d : (𝔼 → κ) → ℝ}
  (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) {s : ℝ} (hs : 0 < s) (F : Finset K) (Γ : Finset 𝔼)

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
variable (d) in
/-- **The change of the charge of `Γ`** under the filtered evolution with the terms of `F`. -/
def endCharge : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (flowOn d hΦ F).filter (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ) -
    chargeOp hw Γ

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
theorem isSelfAdjoint_endCharge : IsSelfAdjoint (endCharge hw d hΦ hs F Γ) :=
  (UnitaryFlow.isSelfAdjoint_filter _ _ (isSelfAdjoint_chargeOp hw Γ)).sub
    (isSelfAdjoint_chargeOp hw Γ)

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
theorem current_hamiltonianOn (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    UnitaryFlow.current (Φ.hamiltonianOn F) C = ∑ k ∈ F, UnitaryFlow.current (Φ.term k) C := by
  simp only [UnitaryFlow.current, LocalNet.Interaction.hamiltonianOn, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

/-- **The change of the charge is an operator on the supports of the terms.** -/
theorem endCharge_mem_region (hcomm : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d) {Z : Finset 𝔼}
    (hF : ∀ k ∈ F, S k ⊆ Z) : endCharge hw d hΦ hs F Γ ∈ 𝔄.region Z :=
  hcomm.mem_of_commute fun A hA ↦ UnitaryFlow.commute_filter_sub (flowOn d hΦ F) le_rfl hs
    fun t ↦ UnitaryFlow.commute_conj_sub _ (isSymmetric_of_isSelfAdjoint
      (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F))
        (fun t x ↦ chargeOp_phase hw Γ d t x) (fun t ↦ by
      rw [conj_perturb_eq_heisenberg (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F)]
      refine hA _ (localDynamics_mem_region hΦ hcomm hd hF subset_rfl ?_ t)
      rw [current_hamiltonianOn]
      exact sum_mem fun k hk ↦ 𝔄.mem_region_of_subset (hF k hk)
        (current_chargeOp_mem hw h𝔄 (Φ.mem k) Γ)) t

/-- The change of the charge contains only the charge in the supports of the terms. -/
theorem endCharge_congr {Γ' Z : Finset 𝔼} (hF : ∀ k ∈ F, S k ⊆ Z) (h : Γ ∩ Z = Γ' ∩ Z) :
    endCharge hw d hΦ hs F Γ = endCharge hw d hΦ hs F Γ' := by
  have hTF := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F
  set D := chargeOp hw Γ - chargeOp hw Γ' with hD
  have h0 : UnitaryFlow.current (Φ.hamiltonianOn F) D = 0 := by
    have h1 : UnitaryFlow.current (Φ.hamiltonianOn F) D =
        UnitaryFlow.current (Φ.hamiltonianOn F) (chargeOp hw Γ) -
          UnitaryFlow.current (Φ.hamiltonianOn F) (chargeOp hw Γ') := by
      simp only [hD, UnitaryFlow.current, ← smul_sub]
      congr 1
      noncomm_ring
    rw [h1, current_hamiltonianOn, current_hamiltonianOn, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have h2 : Γ ∩ S k = Γ' ∩ S k := by
      rw [← Finset.inter_eq_right.2 (hF k hk), ← Finset.inter_assoc, ← Finset.inter_assoc, h]
    rw [current_chargeOp_eq hw h𝔄 (Φ.mem k) Γ, current_chargeOp_eq hw h𝔄 (Φ.mem k) Γ', h2, sub_self]
  have h1 : ∀ t, (flowOn d hΦ F).conj t D = D := fun t ↦
    UnitaryFlow.conj_eq_of_current_eq_zero _ (isSymmetric_of_isSelfAdjoint hTF) (fun t x ↦ by
      simp only [hD, sub_apply, chargeOp_phase, map_sub]) h0 t
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [endCharge, endCharge, UnitaryFlow.filter_sub_apply _ le_rfl hs,
    UnitaryFlow.filter_sub_apply _ le_rfl hs]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h2 : (flowOn d hΦ F).conj t (chargeOp hw Γ) - (flowOn d hΦ F).conj t (chargeOp hw Γ') =
      chargeOp hw Γ - chargeOp hw Γ' := by
    rw [← hD, ← h1 t, hD]
    simp only [UnitaryFlow.conj, mul_sub, sub_mul]
  have h3 : (flowOn d hΦ F).conj t (chargeOp hw Γ) - chargeOp hw Γ =
      (flowOn d hΦ F).conj t (chargeOp hw Γ') - chargeOp hw Γ' := by
    rw [sub_eq_sub_iff_add_eq_add]
    rw [sub_eq_sub_iff_add_eq_add] at h2
    rw [h2, add_comm]
  simp only [h3]

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
variable (d) in
/-- **The operator of an end**, `e^{iφ C_Γ} e^{-iφ (C_Γ + K_F(Γ))}`. -/
def endOp (φ : ℝ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (diagonalFlow (chargeFn w Γ)).relative ((diagonalFlow (chargeFn w Γ)).perturb
    (endCharge hw d hΦ hs F Γ)
      (isSymmetric_of_isSelfAdjoint (isSelfAdjoint_endCharge hw hΦ hs F Γ))) φ

/-! ### The operators of the ends -/

theorem endOp_mem_region (hcomm : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d)
    (hq : IsOnSite 𝔄 (chargeFn w Γ)) {Z : Finset 𝔼} (hF : ∀ k ∈ F, S k ⊆ Z) (φ : ℝ) :
    endOp hw d hΦ hs F Γ φ ∈ 𝔄.region Z :=
  hcomm.mem_of_commute fun A hA ↦ UnitaryFlow.commute_relative _ _ (fun t ↦ by
    rw [conj_diagonalFlow]
    exact hA _ (hq (endCharge_mem_region hw h𝔄 hΦ hs F Γ hcomm hd hF) t)) φ

/-- **The operator of an end depends only on the charge in the supports of the terms.** -/
theorem endOp_congr (hcomm : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d) {Γ' Z : Finset 𝔼}
    (hF : ∀ k ∈ F, S k ⊆ Z) (h : Γ ∩ Z = Γ' ∩ Z) (φ : ℝ) :
    endOp hw d hΦ hs F Γ φ = endOp hw d hΦ hs F Γ' φ := by
  have hK := endCharge_congr hw h𝔄 hΦ hs F Γ hF h (d := d)
  have hKmem := endCharge_mem_region hw h𝔄 hΦ hs F Γ' hcomm hd hF
  -- the phases of the charge outside of `Z` commute with the operator
  have hconj : ∀ (Γ : Finset 𝔼) (t : ℝ), phaseConj (chargeFn w Γ) t (endCharge hw d hΦ hs F Γ') =
      phaseConj (chargeFn w (Γ ∩ Z)) t (endCharge hw d hΦ hs F Γ') := fun Γ t ↦ by
    have h1 : chargeFn w Γ = fun x ↦ chargeFn w (Γ ∩ Z) x + chargeFn w (Γ \ Z) x :=
      funext fun x ↦ (Finset.sum_inter_add_sum_sdiff Γ Z _).symm
    have h2 : ∀ t, Commute (endCharge hw d hΦ hs F Γ') (phase (chargeFn w (Γ \ Z)) t) := fun t ↦
      𝔄.commute_of_disjoint (D := Z) (D' := Γ \ Z) Finset.disjoint_sdiff hKmem
        (phase_chargeFn_mem h𝔄 subset_rfl t)
    have h3 : ∀ t t', Commute (phase (chargeFn w (Γ ∩ Z)) t) (phase (chargeFn w (Γ \ Z)) t') :=
      fun t t' ↦ 𝔄.commute_of_disjoint (D := Z) (D' := Γ \ Z) Finset.disjoint_sdiff
        (phase_chargeFn_mem h𝔄 Finset.inter_subset_right t) (phase_chargeFn_mem h𝔄 subset_rfl t')
    have h4 : phase (chargeFn w (Γ \ Z)) (-t) * phase (chargeFn w (Γ \ Z)) t = 1 :=
      ContinuousLinearMap.ext fun ψ ↦ by
        change phase _ (-t) (phase _ t ψ) = ψ
        rw [phase_phase, neg_add_cancel, phase_zero]
    rw [phaseConj, phaseConj, h1, phase_add, phase_add]
    calc _ = phase (chargeFn w (Γ ∩ Z)) (-t) * (phase (chargeFn w (Γ \ Z)) (-t) *
          endCharge hw d hΦ hs F Γ') * (phase (chargeFn w (Γ ∩ Z)) t *
            phase (chargeFn w (Γ \ Z)) t) := by simp only [mul_assoc]
      _ = phase (chargeFn w (Γ ∩ Z)) (-t) * endCharge hw d hΦ hs F Γ' *
          (phase (chargeFn w (Γ \ Z)) (-t) * phase (chargeFn w (Γ \ Z)) t) *
            phase (chargeFn w (Γ ∩ Z)) t := by
          rw [← (h2 (-t)).eq, (h3 t t).eq]
          simp only [mul_assoc]
      _ = _ := by rw [h4, mul_one]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  exact UnitaryFlow.intertwine_relative (diagonalFlow (chargeFn w Γ)) (diagonalFlow (chargeFn w Γ'))
    (isSymmetric_of_isSelfAdjoint (isSelfAdjoint_endCharge hw hΦ hs F Γ))
    (isSymmetric_of_isSelfAdjoint (isSelfAdjoint_endCharge hw hΦ hs F Γ')) (A := 1) (fun t x ↦ by
      change (diagonalFlow (chargeFn w Γ)).conj t (endCharge hw d hΦ hs F Γ) x =
        (diagonalFlow (chargeFn w Γ')).conj t (endCharge hw d hΦ hs F Γ') x
      rw [conj_diagonalFlow, conj_diagonalFlow, hK, hconj Γ, hconj Γ', h]) φ x

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
theorem norm_endOp_le (φ : ℝ) : ‖endOp hw d hΦ hs F Γ φ‖ ≤ 1 :=
  UnitaryFlow.norm_relative_le _ _ _

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
/-- **The symmetries**: an operator that commutes with the terms of `F`, with the energy and with
the charge commutes with the operator of an end. -/
theorem commute_endOp {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hd : ∀ t, Commute A (phase d t))
    (hA : ∀ k ∈ F, Commute A (Φ.term k)) (hq : Commute A (chargeOp hw Γ))
    (hq' : ∀ t, Commute A (phase (chargeFn w Γ) t)) (φ : ℝ) :
    Commute A (endOp hw d hΦ hs F Γ φ) := by
  have h1 : Commute A (endCharge hw d hΦ hs F Γ) :=
    (commute_localFilter hΦ _ hd hA hq).sub_right hq
  refine UnitaryFlow.commute_relative _ _ (fun t ↦ ?_) φ
  rw [conj_diagonalFlow, phaseConj]
  exact ((hq' _).mul_right h1).mul_right (hq' _)

/-! ### Translations -/

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
variable (Φ d) in
/-- **A symmetry of the Hamiltonian that moves the sites** by `σ` and the terms by `σK`, and maps
the charge of a set of sites to that of the moved set. -/
structure IsChargeSymmetry (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (σ : 𝔼 ≃ 𝔼) (σK : K ≃ K) :
    Prop where
  /-- It commutes with the energy. -/
  phase_energy : ∀ t ψ, U (phase d t ψ) = phase d t (U ψ)
  /-- It permutes the terms. -/
  term : ∀ k ψ, U (Φ.term k ψ) = Φ.term (σK k) (U ψ)
  /-- It moves the charge. -/
  charge : ∀ Γ ψ, U (chargeOp hw Γ ψ) = chargeOp hw (Γ.map σ.toEmbedding) (U ψ)
  /-- It moves the phases of the charge. -/
  phase_charge : ∀ Γ t ψ, U (phase (chargeFn w Γ) t ψ) =
    phase (chargeFn w (Γ.map σ.toEmbedding)) t (U ψ)

omit h𝔄 [Fintype 𝔼] [DecidableEq 𝔼] in
/-- **The operator of an end moves with the end.** -/
theorem IsChargeSymmetry.intertwine_endOp {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {σ : 𝔼 ≃ 𝔼}
    {σK : K ≃ K} (h : IsChargeSymmetry hw Φ d U σ σK) (φ : ℝ) (ψ : ConfigL2 𝔼 κ) :
    U (endOp hw d hΦ hs F Γ φ ψ) =
      endOp hw d hΦ hs (F.map σK.toEmbedding) (Γ.map σ.toEmbedding) φ (U ψ) := by
  set F' := F.map σK.toEmbedding with hF'
  set Γ' := Γ.map σ.toEmbedding with hΓ'
  have hTF := isSymmetric_of_isSelfAdjoint
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F)
  have hTF' := isSymmetric_of_isSelfAdjoint
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F')
  have hflow : ∀ t x, U (flowOn d hΦ F t x) = flowOn d hΦ F' t (U x) :=
    UnitaryFlow.intertwine_perturb _ _ hTF hTF' (fun t x ↦ by
      rw [← phase_eq_diagonalFlow, h.phase_energy, phase_eq_diagonalFlow]) fun x ↦ by
        simp only [LocalNet.Interaction.hamiltonianOn, _root_.sum_apply, map_sum, hF',
          Finset.sum_map]
        exact Finset.sum_congr rfl fun k _ ↦ h.term k x
  have hK : ∀ x, U (endCharge hw d hΦ hs F Γ x) = endCharge hw d hΦ hs F' Γ' (U x) := fun x ↦ by
    have h1 : ∀ x, U ((flowOn d hΦ F).filter (integrable_spectralKernel (p := 1) le_rfl hs)
        (chargeOp hw Γ) x) = (flowOn d hΦ F').filter
          (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ') (U x) := fun x ↦ by
      rw [UnitaryFlow.filter_apply, UnitaryFlow.filter_apply]
      refine (U.integral_comp_comm (UnitaryFlow.integrable_conj _
        (integrable_spectralKernel (p := 1) le_rfl hs) _ x)).symm.trans
          (integral_congr_ae (.of_forall fun t ↦ ?_))
      simp only [map_smul, UnitaryFlow.conj_apply, hflow, h.charge, hΓ']
    rw [endCharge, endCharge, sub_apply, sub_apply, map_sub, h1, h.charge]
  exact UnitaryFlow.intertwine_relative _ _ _ _ (fun t x ↦ by
    simp only [UnitaryFlow.conj_apply, ← phase_eq_diagonalFlow, h.phase_charge, hK, hΓ']) φ ψ

end ChargeEnds

end LGT

end
