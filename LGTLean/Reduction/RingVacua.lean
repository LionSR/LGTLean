/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LowDeterminant
import LGTLean.Reduction.LowSpaceClustering
import LGTLean.Reduction.RingFilling
import LGTLean.Gauge.Lattices.TorusDistance

/-!
# The charge of one step of a ring with several vacua

Let `H` be a Hamiltonian on a ring of length `L` with the properties of
`LGTLean/Reduction/RingFilling.lean`: a conserved charge, a translation by one step, and the phase
`e^{-iφ C}` of the charge of one step as a product of operators at its two boundaries. Now let `H`
have `q` orthonormal eigenstates `Ψ_1, …, Ψ_q` in `𝒦` with energies in `[E₀, E₀ + δ]`, and a gap
`Δ > 2 δ` above them. Let `ν_i` be the mean charge of one step in the state `Ψ_i`.

`LGT.ChargeEnds.exists_norm_exp_sum_meanCharge_sub_one_le`: **`e^{-iφ (ν_1 + ⋯ + ν_q)}` is one
up to `q! q² C (|𝔼| + 1) (1 + |φ|) e^{-c L^α}`**, if the translation preserves the span of the
`Ψ_i`. If all `ν_i` are `ν`, the number `q` of the vacua and the filling `ν` satisfy `φ q ν ∈ 2π ℤ`,
up to an error that vanishes for large `L`. The splitting `δ` need not be small, and nothing is
assumed about local order parameters. By `LGT.ChargeEnds.IsChargedRing.inf_charge` the gap is needed
only on the states of `𝒦` with a given total charge.

*Proof.* The filtered charge of an arc maps the span `W` of the `Ψ_i` to itself. So the matrix of
the product `M₁ M₂` of the operators at the two ends of the arc is nearly that of `e^{-iφ C̃}`,
whose determinant is `e^{-iφ tr_W C}`. The states orthogonal to `W` contribute little to `M₁ M₂`
(`LGTLean/Reduction/LowSpaceClustering.lean`), so that the determinant is nearly
`det ⟨Ψ_i, M₁ Ψ_j⟩ det ⟨Ψ_i, M₂ Ψ_j⟩`. For the arc without its first step the second factor is the
same, and so is the first, since the translation acts on `W` as a unitary matrix.

The theorem for spins with bounded terms and a charge with integer values is arXiv:2001.06458v3,
`thm:Index` (lines 416–424) and `cor:LSM` (lines 778–786). The proof with determinants follows its
main argument.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT.AbelianDuality (cycleDist cycleDist_comm cycleDist_triangle)
open Filter ManyBody MeasureTheory SpectralFilter Topology LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalCutoff

namespace ChargeEnds

variable {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K] [DecidableEq K] {L : ℕ}
  [NeZero L] {w : 𝔼 → κ → ℝ} {c₀ : ℝ} {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {S : K → Finset 𝔼} {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
  {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
  {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K}

/-- The sites that are reached from a window stay away from a distant window. -/
theorem IsChargedRing.disjoint_ball (h : IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK) (a : ZMod L)
    {l m r : ℕ} (hl : 2 * l ≤ L) (hr : 2 * m + r < l) :
    Disjoint (window ρ a m ∪ (ball S (window ρ a m) r).biUnion S)
      (window ρ (a + (l : ZMod L)) m) := by
  have hreach : ∀ r, ∀ k ∈ reach S (window ρ a m) r, ∀ e ∈ S k, cycleDist (ρ e) a ≤ m + r + 1 := by
    intro r
    induction r with
    | zero =>
      intro k hk e he
      obtain ⟨e', h1, h2⟩ := Finset.not_disjoint_iff.1 (mem_reach_zero.1 hk)
      have h3 := h.ringDist_le_one k he h1
      have h4 := (mem_window ρ).1 h2
      have h5 := cycleDist_triangle (ρ e) (ρ e') a
      omega
    | succ r ih =>
      intro k hk e he
      obtain ⟨i, hi, h1⟩ := mem_reach_succ.1 hk
      obtain ⟨e', h2, h3⟩ := Finset.not_disjoint_iff.1 (mem_near.1 h1)
      have h4 := ih i hi e' h2
      have h5 := h.ringDist_le_one k he h3
      have h6 := cycleDist_triangle (ρ e) (ρ e') a
      omega
  refine Finset.disjoint_left.2 fun e he he' ↦ ?_
  have h1 : cycleDist (ρ e) a ≤ m + r := by
    rcases Finset.mem_union.1 he with h2 | h2
    · exact ((mem_window ρ).1 h2).trans (by omega)
    · obtain ⟨k, hk, hek⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨r', hr', hk'⟩ := mem_ball.1 hk
      exact (hreach r' k hk' e hek).trans (by omega)
  have h2 := (mem_window ρ).1 he'
  have h3 := cycleDist_triangle (a + (l : ZMod L)) (ρ e) a
  rw [ringDist_add_natCast a hl, cycleDist_comm (a + (l : ZMod L))] at h3
  omega

/-! ### The states with a given charge -/

/-- **The vectors with the total charge `r`.** -/
def chargeSpace (hw : ∀ e l, |w e l| ≤ c₀) (r : ℝ) : Submodule ℂ (ConfigL2 𝔼 κ) :=
  (chargeOp hw Finset.univ - (r : ℂ) • 1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ).ker

omit [DecidableEq 𝔼] in
theorem mem_chargeSpace {r : ℝ} {ψ : ConfigL2 𝔼 κ} :
    ψ ∈ chargeSpace hw r ↔ chargeOp hw Finset.univ ψ = (r : ℂ) • ψ := by
  change chargeOp hw Finset.univ ψ - (r : ℂ) • ψ = 0 ↔ _
  rw [sub_eq_zero]

instance (r : ℝ) : (𝒦 ⊓ chargeSpace hw r).HasOrthogonalProjection := by
  have h1 : IsClosed ((𝒦 ⊓ chargeSpace hw r : Submodule ℂ (ConfigL2 𝔼 κ)) :
      Set (ConfigL2 𝔼 κ)) := by
    refine IsClosed.inter ?_ (ContinuousLinearMap.isClosed_ker _)
    rw [← 𝒦.orthogonal_orthogonal]
    exact Submodule.isClosed_orthogonal _
  have := h1.completeSpace_coe
  infer_instance

/-- An operator that commutes with the projection onto `𝒦` and with the total charge commutes with
the projection onto the vectors of `𝒦` with a given charge. -/
theorem commute_starProjection_inf {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : Commute 𝒦.starProjection A) (hC : Commute (chargeOp hw Finset.univ) A) (r : ℝ) :
    Commute (𝒦 ⊓ chargeSpace hw r).starProjection A := by
  have hstar : ∀ {P : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, IsSelfAdjoint P → Commute P A →
      Commute P (star A) := fun {P} hP h ↦ by
    have h1 := h.star_star
    rwa [hP.star_eq] at h1
  have key : ∀ {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, Commute 𝒦.starProjection A →
      Commute (chargeOp hw Finset.univ) A → ∀ ψ ∈ 𝒦 ⊓ chargeSpace hw r,
        A ψ ∈ 𝒦 ⊓ chargeSpace hw r := fun {A} hA hC ψ hψ ↦ by
    refine ⟨IsChargedRing.apply_mem hA hψ.1, mem_chargeSpace.2 ?_⟩
    have h1 := DFunLike.congr_fun hC.eq ψ
    change chargeOp hw Finset.univ (A ψ) = A (chargeOp hw Finset.univ ψ) at h1
    rw [h1, mem_chargeSpace.1 hψ.2, map_smul]
  exact commute_starProjection_of_mapsTo (key hA hC)
    (key (hstar (isSelfAdjoint_starProjection 𝒦) hA)
      (hstar (isSelfAdjoint_chargeOp hw Finset.univ) hC))

/-- **The restriction to a total charge.** If the operators at the boundaries commute with the total
charge, the conditions hold on the vectors of `𝒦` with the total charge `r`. -/
theorem IsChargedRing.inf_charge (h : IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK) (r : ℝ)
    (hζ : ∀ x, Commute (chargeOp hw Finset.univ) (ζ x) ∧
      Commute (chargeOp hw Finset.univ) (η x)) :
    IsChargedRing Φ u hw (𝒦 ⊓ chargeSpace hw r) ρ φ ζ η U σ σK := by
  have hdiag : ∀ (f : (𝔼 → κ) → ℝ) t, Commute (chargeOp hw Finset.univ) (phase f t) := fun f t ↦
    ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, chargeOp_apply, phase_apply, phase_apply,
        chargeOp_apply]
      ring)
  have hcut : ∀ (B : Set (𝔼 → κ)), (∀ ψ ∈ 𝒦, cut B ψ ∈ 𝒦) → ∀ ψ ∈ 𝒦 ⊓ chargeSpace hw r,
      cut B ψ ∈ 𝒦 ⊓ chargeSpace hw r := fun B hB ψ hψ ↦ by
    refine ⟨hB ψ hψ.1, mem_chargeSpace.2 (lp.ext (funext fun x ↦ ?_))⟩
    have h1 := congrArg (fun φ : ConfigL2 𝔼 κ ↦ φ x) (mem_chargeSpace.1 hψ.2)
    simp only [chargeOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    by_cases hx : x ∈ B
    · rw [cut_apply_of_mem hx, h1]
    · rw [cut_apply_of_notMem hx, mul_zero, mul_zero]
  obtain ⟨b, hb1, hb2, hb3⟩ := h.exists_boxes
  exact
    { h with
      commute_term := fun k ↦ commute_starProjection_inf (h.commute_term k)
        (by
          have h1 := h.conserved k
          rw [UnitaryFlow.current, smul_eq_zero, sub_eq_zero] at h1
          exact (h1.resolve_left Complex.I_ne_zero).symm) r
      commute_energy := fun t ↦ commute_starProjection_inf (h.commute_energy t) (hdiag _ t) r
      commute_charge := fun Γ ↦ commute_starProjection_inf (h.commute_charge Γ)
        (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
          rw [mul_apply_eq_comp, mul_apply_eq_comp, chargeOp_apply, chargeOp_apply, chargeOp_apply,
            chargeOp_apply]
          ring)) r
      commute_phase := fun Γ t ↦ commute_starProjection_inf (h.commute_phase Γ t) (hdiag _ t) r
      cut_level := fun c ↦ hcut _ (h.cut_level c)
      exists_boxes := ⟨b, hb1, hb2, fun M ↦ hcut _ (hb3 M)⟩
      defect_commute := fun x ↦ ⟨commute_starProjection_inf (h.defect_commute x).1 (hζ x).1 r,
        commute_starProjection_inf (h.defect_commute x).2 (hζ x).2 r⟩
      defect := fun x ψ hψ ↦ h.defect x ψ hψ.1 }

/-! ### The estimates -/

/-- **The estimate for one arc with several vacua.** -/
theorem exists_norm_det_arc_le (n q : ℕ) {J s : ℝ} (hJ : 0 ≤ J) (hs : 0 < s) (hc₀ : 0 ≤ c₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {𝔼 κ K I : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K]
      [DecidableEq K] [Fintype I] [DecidableEq I] [Nonempty I] {L : ℕ} [NeZero L] {w : 𝔼 → κ → ℝ}
      {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
      {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
      {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
      {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K} {Ψ : I → ConfigL2 𝔼 κ} {E : I → ℝ} {E₀ δ Δ : ℝ}
      (hU : Φ.IsUniform n q J), 2 * δ + 2 * s < Δ → IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK →
      IsGappedGroundSpaceOn 𝒦 (fun x ↦ ∑ e, u e (x e)) (Φ.hamiltonianOn Finset.univ) Ψ E E₀ δ Δ →
      ∀ (a : ZMod L) {l R : ℕ}, 2 * l ≤ L → 2 * (R + 1) + R < l →
        ‖(lowMatrix Ψ (ζ a * endOp hw (fun x ↦ ∑ e, u e (x e)) hU.isSelfAdjoint_term hs
            (nearTerms S ρ a (R + 1)) (arc ρ a l) φ)).det *
          (lowMatrix Ψ (η (a + (l : ZMod L)) * endOp hw (fun x ↦ ∑ e, u e (x e))
            hU.isSelfAdjoint_term hs (nearTerms S ρ (a + (l : ZMod L)) (R + 1))
              (arc ρ a l) φ)).det -
          Complex.exp (-(φ * (∑ i, meanCharge w (Ψ i) (arc ρ a l) : ℝ)) * Complex.I)‖ ≤
        (Fintype.card I).factorial * (Fintype.card I : ℝ) ^ 2 * (C * (Fintype.card 𝔼 + 1) *
          (1 + |φ|)) * Real.exp (-(c * (R : ℝ) ^ kernelExponent 1)) := by
  set κ₁ := lowRate 1 s n q J with hκ₁
  have hκ₁0 : 0 < κ₁ := lowRate_pos le_rfl hs n q hJ
  set C₁ := lowConst 1 s n q J with hC₁
  have hC₁0 : 0 ≤ C₁ := lowConst_nonneg hs n q J
  set κ₂ := filterLocalityRate 1 s (filterSpeed n q J + 1) 1 with hκ₂
  have hκ₂0 : 0 < κ₂ := filterLocalityRate_pos le_rfl hs
    (by have := filterSpeed_pos hJ n q; positivity) one_pos
  set C₂ := filterLocalityConst 1 s (4 * (q * n)) 1 with hC₂
  have hC₂0 : 0 ≤ C₂ := filterLocalityConst_nonneg 1 hs (by positivity) 1
  set A := 3 * c₀ + 2 * n * (2 * J * (q * c₀)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C₁ + A * C₂, min κ₁ κ₂, by positivity, lt_min hκ₁0 hκ₂0, ?_⟩
  intro 𝔼 κ K I _ _ _ _ _ _ _ L _ w 𝔄 S Φ u hw 𝒦 _ ρ φ ζ η U σ σK Ψ E E₀ δ Δ hU hsΔ h hΨ a l R hl
    hR
  set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ e, u e (x e) with hd
  set b := a + (l : ZMod L) with hb
  set Γ := arc ρ a l with hΓ
  have h𝔄 := h.isSiteNet
  have honsite : IsOnSite 𝔄 d := h.isOnSite u
  have hq : IsOnSite 𝔄 (chargeFn w Γ) := by
    have h1 := h.isOnSite fun e l ↦ if e ∈ Γ then w e l else 0
    refine (congrArg (IsOnSite 𝔄) (funext fun x ↦ ?_)).mp h1
    rw [chargeFn, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hends := h.hasEnds a hl (by omega : 2 * (R + 1) < l)
  have hdisj := disjoint_window (ρ := ρ) a hl (by omega : 2 * (R + 1) < l)
  have hcard : (0 : ℝ) ≤ Fintype.card 𝔼 := Nat.cast_nonneg _
  have hδ : 0 ≤ δ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    linarith [hΨ.le_energy i, hΨ.energy_le i]
  -- the boxes
  obtain ⟨bx, hbmono, hbex, hbK⟩ := h.exists_boxes
  have hB1 : ∀ M, (Set.range (boxConfig (bx M))).Finite := fun M ↦ Set.finite_range _
  have hB2 : Monotone fun M ↦ Set.range (boxConfig (bx M)) := fun M M' hM ↦
    BoxEntropy.range_boxConfig_mono (hbmono M M' hM)
  have hB3 : ∀ x, ∃ M, x ∈ Set.range (boxConfig (bx M)) := fun x ↦
    (hbex x).imp fun M hM ↦ BoxEntropy.mem_range_boxConfig.2 hM
  have hTK : ∀ ψ ∈ 𝒦, Φ.hamiltonianOn Finset.univ ψ ∈ 𝒦 := fun ψ hψ ↦
    IsChargedRing.apply_mem (Commute.sum_right _ _ _ fun k _ ↦ h.commute_term k) hψ
  have hdK : ∀ t, ∀ ψ ∈ 𝒦, phase d t ψ ∈ 𝒦 := fun t ψ hψ ↦
    IsChargedRing.apply_mem (h.commute_energy t) hψ
  have hCK : ∀ ψ ∈ 𝒦, chargeOp hw Γ ψ ∈ 𝒦 := fun ψ hψ ↦
    IsChargedRing.apply_mem (h.commute_charge Γ) hψ
  have hWK : Submodule.span ℂ (Set.range Ψ) ≤ 𝒦 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hΨ.mem i
  -- the filtered charge
  have hTs := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hU.isSelfAdjoint_term Finset.univ
  set Ct := (flowOn d hU.isSelfAdjoint_term Finset.univ).filter
    (integrable_spectralKernel (p := 1) le_rfl hs) (chargeOp hw Γ) with hCt
  have hCts : IsSelfAdjoint Ct := UnitaryFlow.isSelfAdjoint_filter _ _
    (isSelfAdjoint_chargeOp hw Γ)
  have hCtW : ∀ i, Ct (Ψ i) ∈ Submodule.span ℂ (Set.range Ψ) := fun i ↦
    hΨ.filter_mem hB1 hB2 hB3 hbK hTs hTK hdK (p := 1) le_rfl hs (by linarith) hCK
      (Submodule.subset_span ⟨i, rfl⟩)
  have hε := norm_filter_charge_sub_le hw hs hU honsite h𝔄
    (by positivity : 0 ≤ 2 * J * (q * c₀))
    (fun k ↦ IsChargedRing.norm_current_le hU h𝔄 hc₀ Γ k) hends
  -- the operators at the ends
  have hF₁ : ∀ k ∈ nearTerms S ρ a (R + 1), S k ⊆ window ρ a (R + 1) := fun k hk ↦
    (Finset.mem_filter.1 hk).2
  have hF₂ : ∀ k ∈ nearTerms S ρ b (R + 1), S k ⊆ window ρ b (R + 1) := fun k hk ↦
    (Finset.mem_filter.1 hk).2
  have hwin : ∀ y, window ρ y 1 ⊆ window ρ y (R + 1) := fun y e he ↦
    (mem_window ρ).2 (((mem_window ρ).1 he).trans (by omega))
  set X₁ := endOp hw d hU.isSelfAdjoint_term hs (nearTerms S ρ a (R + 1)) Γ φ with hX₁
  set X₂ := endOp hw d hU.isSelfAdjoint_term hs (nearTerms S ρ b (R + 1)) Γ φ with hX₂
  have hX₁m : X₁ ∈ 𝔄.region (window ρ a (R + 1)) := endOp_mem_region hw h𝔄 _ _ _ _
    h.isCommutantNet honsite hq hF₁ φ
  have hX₂m : X₂ ∈ 𝔄.region (window ρ b (R + 1)) := endOp_mem_region hw h𝔄 _ _ _ _
    h.isCommutantNet honsite hq hF₂ φ
  have hζm := 𝔄.mem_region_of_subset (hwin a) (h.defect_mem a).1
  have hηm := 𝔄.mem_region_of_subset (hwin b) (h.defect_mem b).2
  have hM₁ : ‖ζ a * X₁‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_mul (h.defect_norm a).1
    (norm_endOp_le _ _ _ _ _ _) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hM₂ : ‖η b * X₂‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_mul (h.defect_norm b).2
    (norm_endOp_le _ _ _ _ _ _) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hM₁K : ∀ ψ ∈ 𝒦, (ζ a * X₁) ψ ∈ 𝒦 := fun ψ hψ ↦
    IsChargedRing.apply_mem ((h.defect_commute a).1.mul_right (h.commute_endOp hU _ _ _)) hψ
  have hM₂K : ∀ ψ ∈ 𝒦, (η b * X₂) ψ ∈ 𝒦 := fun ψ hψ ↦
    IsChargedRing.apply_mem ((h.defect_commute b).2.mul_right (h.commute_endOp hU _ _ _)) hψ
  -- the determinant of the product
  have hdet := norm_det_lowMatrix_sub_exp_le hΨ.orthonormal hCts hCtW
    (M := (ζ a * X₁) * (η b * X₂)) ((norm_mul_le _ _).trans ((mul_le_mul hM₁ hM₂ (norm_nonneg _)
      zero_le_one).trans (one_mul 1).le)) (φ := φ) fun x hx hx1 r hr ↦
    norm_ends_apply_sub_le hw hs h𝔄 h.isCommutantNet honsite hq hU.isSelfAdjoint_term hF₁ hF₂
      hdisj hx1 (hWK hx) hr hε hηm (ζ₁ := ζ a) (φ := φ) (fun ψ hψ ↦ by
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        exact h.phase_arc a l' (by omega) ψ hψ)
      fun F ψ hψ ↦ IsChargedRing.apply_mem (h.commute_endOp hU _ F Γ) hψ
  have htr : (lowMatrix Ψ Ct).trace = ((∑ i, meanCharge w (Ψ i) Γ : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgraph := (mem_graph_diagonalAddFlow (d := d) hTs (x := Ψ i) (y := (E i : ℂ) • Ψ i)).2
      fun x ↦ (hΨ.eigen i x).symm
    have h2 := UnitaryFlow.inner_filter_of_mem_graph _ (p := 1) le_rfl hs (chargeOp hw Γ) hgraph
      hgraph
    rw [sub_self, spectralCutoff_zero 1 hs, inner_chargeOp, Complex.ofReal_one, one_mul] at h2
    exact h2
  rw [htr] at hdet
  -- the states in between
  set ϑ : ℝ := (Fintype.card 𝔼 + 1) * (C₁ * Real.exp (-(κ₁ * (R : ℝ) ^ kernelExponent 1))) with hϑ
  have hhigh : ∀ i j, ‖⟪Ψ i, (ζ a * X₁) (highPart Ψ ((η b * X₂) (Ψ j)))⟫_ℂ‖ ≤ ϑ := fun i j ↦ by
    have h1 := hΨ.norm_inner_mul_highPart_le_exp hU hB1 hB2 hB3 hbK hTK hdK (p := 1) le_rfl hs
      hsΔ h.isCommutantNet honsite (mul_mem hζm hX₁m) (mul_mem hηm hX₂m) hM₁K hM₂K
      (h.disjoint_ball a hl hR) i j
    refine h1.trans ?_
    have h2 : ((window ρ a (R + 1)).card : ℝ) ≤ Fintype.card 𝔼 := by
      exact_mod_cast Finset.card_le_univ _
    calc _ ≤ 1 * 1 * ((Fintype.card 𝔼 : ℝ) + 1) * (C₁ *
          Real.exp (-(κ₁ * (R : ℝ) ^ kernelExponent 1))) := by gcongr
      _ = _ := by rw [hϑ]; ring
  have hmul : ∀ i j, (lowMatrix Ψ (ζ a * X₁) * lowMatrix Ψ (η b * X₂)) i j =
      ⟪Ψ i, (ζ a * X₁) ((η b * X₂) (Ψ j) - highPart Ψ ((η b * X₂) (Ψ j)))⟫_ℂ := fun i j ↦ by
    rw [highPart, sub_sub_cancel, map_sum, inner_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  have hn : ∀ i, ‖Ψ i‖ = 1 := hΨ.orthonormal.1
  have hdet2 := norm_det_sub_det_le (A := lowMatrix Ψ (ζ a * X₁) * lowMatrix Ψ (η b * X₂))
    (B := lowMatrix Ψ ((ζ a * X₁) * (η b * X₂))) (ε := ϑ) (fun i j ↦ by
      rw [hmul]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hn, one_mul]
      refine ((ζ a * X₁).le_of_opNorm_le hM₁ _).trans ?_
      rw [one_mul]
      refine (hΨ.norm_sub_highPart_le _).trans (((η b * X₂).le_of_opNorm_le hM₂ _).trans ?_)
      rw [hn, one_mul])
    (norm_lowMatrix_le hΨ.orthonormal ((norm_mul_le _ _).trans ((mul_le_mul hM₁ hM₂
      (norm_nonneg _) zero_le_one).trans (one_mul 1).le)))
    (fun i j ↦ by
      rw [hmul, map_sub, inner_sub_right, ← norm_neg]
      refine le_trans (le_of_eq (congrArg norm ?_)) (hhigh i j)
      change -(⟪Ψ i, (ζ a * X₁) ((η b * X₂) (Ψ j))⟫_ℂ - _ -
        ⟪Ψ i, (ζ a * X₁) ((η b * X₂) (Ψ j))⟫_ℂ) = _
      ring)
  rw [Matrix.det_mul] at hdet2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hdet2 hdet).trans ?_)
  -- the constants
  have hφ := abs_nonneg φ
  set x := Real.exp (-(min κ₁ κ₂ * (R : ℝ) ^ kernelExponent 1)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have e1 : Real.exp (-(κ₁ * (R : ℝ) ^ kernelExponent 1)) ≤ x :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  have e2 : Real.exp (-(κ₂ * (R : ℝ) ^ kernelExponent 1)) ≤ x :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
  have e4 : 3 * ‖chargeOp hw Γ‖ + ((crossingTerms S ρ a).card + (crossingTerms S ρ b).card) *
      (2 * J * (q * c₀)) ≤ A * (Fintype.card 𝔼 + 1) := by
    have h1 : ‖chargeOp hw Γ‖ ≤ Fintype.card 𝔼 * c₀ := (norm_chargeOp_le hw hc₀ Γ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hc₀)
    have h2 := add_le_add (h.card_crossingTerms_le hU a) (h.card_crossingTerms_le hU b)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * J * (q * c₀))
    rw [hA]
    nlinarith [(by positivity : 0 ≤ 3 * c₀ + 2 * n * (2 * J * (q * c₀)))]
  set F : ℝ := ((Fintype.card I).factorial : ℝ) with hF
  set Q : ℝ := (Fintype.card I : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact_mod_cast Fintype.card_pos (α := I)
  have hF0 : 0 ≤ F := Nat.cast_nonneg _
  have t1 : Q * ϑ ≤ Q ^ 2 * (C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x) := by
    calc Q * ϑ ≤ Q * (((Fintype.card 𝔼 : ℝ) + 1) * (C₁ * x)) := by rw [hϑ]; gcongr
      _ = Q * 1 * (C₁ * (Fintype.card 𝔼 + 1) * 1 * x) := by ring
      _ ≤ Q * Q * (C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x) := by gcongr; linarith
      _ = _ := by ring
  have t2 : (3 * ‖chargeOp hw Γ‖ + ((crossingTerms S ρ a).card + (crossingTerms S ρ b).card) *
      (2 * J * (q * c₀))) * (C₂ * Real.exp (-(κ₂ * (R : ℝ) ^ kernelExponent 1))) * |φ| ≤
      A * C₂ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x := by
    calc _ ≤ A * (Fintype.card 𝔼 + 1) * (C₂ * x) * (1 + |φ|) := by gcongr; linarith
      _ = _ := by ring
  have t3 := mul_le_mul_of_nonneg_left t2 (sq_nonneg Q)
  calc _ ≤ F * (Q ^ 2 * (C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x)) +
        F * (Q ^ 2 * (A * C₂ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left t1 hF0) (mul_le_mul_of_nonneg_left ?_ hF0)
        rw [← mul_assoc, ← sq]
        exact t3
    _ = _ := by ring

/-- **The charge of one step of a ring with several vacua.** Let a system on a ring of length `L`
have the orthonormal eigenstates `Ψ_i`, `i ∈ I`, in `𝒦` with energies in `[E₀, E₀ + δ]` and a gap
`Δ` above them, `2 δ + 2 s < Δ`, and let the translation preserve their span. Let `ν` be the sum
over the `Ψ_i` of the mean charge, divided by `L`. Then
`|e^{-iφν} - 1| ≤ q! q² C (|𝔼| + 1) (1 + |φ|) e^{-c L^α}`, `q = |I|`, where `C`, `c` depend on `s`,
the bounds `n`, `q`, `J` of the local terms and the bound `c₀` of the charge of a site only. -/
theorem exists_norm_exp_sum_meanCharge_sub_one_le (n q : ℕ) {J s : ℝ} (hJ : 0 ≤ J) (hs : 0 < s)
    (hc₀ : 0 ≤ c₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {𝔼 κ K I : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K]
      [DecidableEq K] [Fintype I] [Nonempty I] {L : ℕ} [NeZero L] {w : 𝔼 → κ → ℝ}
      {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
      {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
      {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
      {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K} {Ψ : I → ConfigL2 𝔼 κ} {E : I → ℝ} {E₀ δ Δ : ℝ},
      Φ.IsUniform n q J → 2 * δ + 2 * s < Δ → IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK →
      IsGappedGroundSpaceOn 𝒦 (fun x ↦ ∑ e, u e (x e)) (Φ.hamiltonianOn Finset.univ) Ψ E E₀ δ Δ →
      (∀ i, U (Ψ i) ∈ Submodule.span ℂ (Set.range Ψ)) →
        ‖Complex.exp (-(φ * ((∑ i, meanCharge w (Ψ i) Finset.univ) / L : ℝ)) * Complex.I) - 1‖ ≤
          (Fintype.card I).factorial * (Fintype.card I : ℝ) ^ 2 * (C * (Fintype.card 𝔼 + 1) *
            (1 + |φ|)) * Real.exp (-(c * (L : ℝ) ^ kernelExponent 1)) := by
  classical
  obtain ⟨C, c, hC, hc, H⟩ := exists_norm_det_arc_le (c₀ := c₀) n q hJ hs hc₀
  have hα0 : 0 < kernelExponent 1 := kernelExponent_pos le_rfl
  have hα1 : kernelExponent 1 ≤ 1 := kernelExponent_le_one 1
  set α := kernelExponent 1 with hα
  refine ⟨2 * C + 2 * Real.exp (c / 32 * 16), c / 32, by positivity, by positivity, ?_⟩
  intro 𝔼 κ K I _ _ _ _ _ _ L _ w 𝔄 S Φ u hw 𝒦 _ ρ φ ζ η U σ σK Ψ E E₀ δ Δ hU hsΔ h hΨ hUΨ
  -- the sum of the mean charges of one step
  have hstep : ∑ i, meanCharge w (Ψ i) (arc ρ 0 1) =
      (∑ i, meanCharge w (Ψ i) Finset.univ) / L :=
    eq_div_of_additive ρ (g := fun Γ ↦ ∑ i, meanCharge w (Ψ i) Γ) (fun Γ Γ' hd ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ meanCharge_union hw (Ψ i) hd) fun x ↦ by
        have h2 := trace_lowMatrix_eq_of_translate hΨ.orthonormal h.norm_symmetry hUΨ
          fun i ↦ h.symmetry.charge (arc ρ x 1) (Ψ i)
        rw [map_arc h.coordinate] at h2
        have h3 : ∀ Γ, (lowMatrix Ψ (chargeOp hw Γ)).trace =
            ((∑ i, meanCharge w (Ψ i) Γ : ℝ) : ℂ) := fun Γ ↦ by
          rw [Matrix.trace, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ inner_chargeOp hw (Ψ i) Γ
        rw [h3, h3] at h2
        exact (Complex.ofReal_injective h2).symm
  rw [← hstep]
  have hcard : (0 : ℝ) ≤ Fintype.card 𝔼 := Nat.cast_nonneg _
  have hφ := abs_nonneg φ
  set F : ℝ := (Fintype.card I).factorial * (Fintype.card I : ℝ) ^ 2 with hF
  have hF1 : 1 ≤ F := by
    have h1 : (1 : ℝ) ≤ (Fintype.card I).factorial := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ h2)
  have hP : 1 ≤ ((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|) := by nlinarith
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hLα : (L : ℝ) ^ α ≤ L := by
    calc (L : ℝ) ^ α ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLpos hα1
      _ = L := Real.rpow_one _
  set y := Real.exp (-(c / 32 * (L : ℝ) ^ α)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hexp1 : ∀ t : ℝ, ‖Complex.exp (-(φ * t) * Complex.I)‖ = 1 := fun t ↦ by
    have := Complex.norm_exp_ofReal_mul_I (-(φ * t))
    rwa [Complex.ofReal_neg, Complex.ofReal_mul] at this
  rcases lt_or_ge L 16 with hL | hL
  · -- a short ring
    have h1 : 1 ≤ Real.exp (c / 32 * 16) * y := by
      rw [hy, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 : (L : ℝ) ≤ 16 := by exact_mod_cast hL.le
      nlinarith
    refine ((norm_sub_le _ _).trans (by rw [hexp1, norm_one])).trans ?_
    have h4 : 1 ≤ F * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|)) * (Real.exp (c / 32 * 16) * y) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF1 hP) h1
    have h5 : 0 ≤ F * (C * (Fintype.card 𝔼 + 1) * (1 + |φ|)) * y := by positivity
    calc (1 : ℝ) + 1 ≤ 2 * (F * (C * (Fintype.card 𝔼 + 1) * (1 + |φ|)) * y) +
          2 * (F * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|)) * (Real.exp (c / 32 * 16) * y)) := by
          linarith
      _ = _ := by ring
  · -- a long ring
    obtain ⟨l, hl⟩ : ∃ l, L / 2 = l + 1 := ⟨L / 2 - 1, by omega⟩
    set R := L / 16 with hR
    have hR1 : 2 * (R + 1) + R < l := by omega
    set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ e, u e (x e) with hd
    have hdon : IsOnSite 𝔄 d := h.isOnSite u
    set b : ZMod L := 0 + ((l + 1 : ℕ) : ZMod L) with hb
    have hb' : (1 : ZMod L) + (l : ZMod L) = b := by rw [hb]; push_cast; ring
    have k1 := H hU hsΔ h hΨ 0 (l := l + 1) (R := R) (by omega) (by omega)
    have k2 := H hU hsΔ h hΨ 1 (l := l) (R := R) (by omega) hR1
    rw [← hb] at k1
    rw [hb'] at k2
    have hnear : ∀ x, ∀ k ∈ nearTerms S ρ x (R + 1), S k ⊆ window ρ x (R + 1) := fun x k hk ↦
      (Finset.mem_filter.1 hk).2
    have e1 := endOp_congr hw h.isSiteNet hU.isSelfAdjoint_term hs
      (nearTerms S ρ b (R + 1)) (arc ρ 0 (l + 1)) h.isCommutantNet hdon (hnear b)
      (Γ' := arc ρ 1 l) (by
        have := arc_inter_window_upper (ρ := ρ) (0 : ZMod L) (l := l) (r := R + 1) (by omega)
          (by omega)
        rwa [zero_add (1 : ZMod L), ← hb] at this) φ
    have e2 := endOp_congr hw h.isSiteNet hU.isSelfAdjoint_term hs
      (nearTerms S ρ 0 (R + 1)) (arc ρ 0 (l + 1)) h.isCommutantNet hdon (hnear 0)
      (Γ' := arc ρ 0 l) (arc_inter_window_eq (ρ := ρ) (0 : ZMod L) (by omega) (by omega)
        (by omega) (by omega)) φ
    have e3 := det_lowMatrix_eq_of_translate hΨ.orthonormal h.norm_symmetry hUΨ
      (A := ζ 0 * endOp hw d hU.isSelfAdjoint_term hs (nearTerms S ρ 0 (R + 1)) (arc ρ 0 l) φ)
      (A' := ζ 1 * endOp hw d hU.isSelfAdjoint_term hs (nearTerms S ρ 1 (R + 1)) (arc ρ 1 l) φ)
      (fun i ↦ by
        rw [mul_apply_eq_comp, h.symmetry_defect,
          h.symmetry.intertwine_endOp hw, h.map_nearTerms, map_arc h.coordinate,
          zero_add, mul_apply_eq_comp])
    rw [e1, e2, e3] at k1
    have hun := (arc_eq_first_union ρ (0 : ZMod L) (by omega : l < L))
    rw [zero_add] at hun
    have hsum : ∑ i, meanCharge w (Ψ i) (arc ρ 0 (l + 1)) =
        ∑ i, meanCharge w (Ψ i) (arc ρ 0 1) + ∑ i, meanCharge w (Ψ i) (arc ρ 1 l) := by
      rw [hun.1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ meanCharge_union hw (Ψ i) hun.2
    rw [hsum] at k1
    set m := ∑ i, meanCharge w (Ψ i) (arc ρ 0 1)
    set m' := ∑ i, meanCharge w (Ψ i) (arc ρ 1 l)
    have hRα : (L : ℝ) ^ α / 32 ≤ (R : ℝ) ^ α := by
      have h1 : (L : ℝ) / 32 ≤ R := by
        have h1 : L ≤ 32 * R := by omega
        have h2 : (L : ℝ) ≤ 32 * R := by exact_mod_cast h1
        linarith
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 hα0.le)
      rw [Real.div_rpow (by positivity) (by norm_num)]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (32 : ℝ) ^ α ≤ (32 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 32 := Real.rpow_one _
    have x2 : Real.exp (-(c * (R : ℝ) ^ α)) ≤ y := Real.exp_le_exp.2 (by nlinarith)
    have hCP : 0 ≤ F * (C * (Fintype.card 𝔼 + 1) * (1 + |φ|)) := by positivity
    have k1' := k1.trans (mul_le_mul_of_nonneg_left x2 hCP)
    have k2' := k2.trans (mul_le_mul_of_nonneg_left x2 hCP)
    have k3 := (norm_sub_le _ _).trans (add_le_add k2' k1')
    rw [sub_sub_sub_cancel_left] at k3
    have k4 : Complex.exp (-(φ * (m + m' : ℝ)) * Complex.I) - Complex.exp (-(φ * m') * Complex.I) =
        (Complex.exp (-(φ * m) * Complex.I) - 1) * Complex.exp (-(φ * m') * Complex.I) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [k4, norm_mul, hexp1, mul_one] at k3
    refine k3.trans ?_
    have h5 : 0 ≤ F * (2 * Real.exp (c / 32 * 16) * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|))) *
        y := by positivity
    calc _ = F * (2 * C * (Fintype.card 𝔼 + 1) * (1 + |φ|)) * y := by ring
      _ ≤ F * (2 * C * (Fintype.card 𝔼 + 1) * (1 + |φ|)) * y +
          F * (2 * Real.exp (c / 32 * 16) * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|))) * y := by
          linarith
      _ = _ := by ring

end ChargeEnds

end LGT

end
