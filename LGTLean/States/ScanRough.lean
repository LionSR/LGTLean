/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.ChargeEnergyScales
import LGTLean.States.PEPS.SiteDimensions.EndpointRoughBudget
import LGTLean.States.ScanReplicas
import LGTLean.States.ScanScales
import LGTLean.States.ScanThresholds

/-!
# The selected charge in the scan of a collar

This file proves the parts (a) and (b) of the conclusion of the scan
(`LGT.AreaLawInterface.ScanConclusion`) at a selected charge, if the number of replicas is large.
The defects of the entropy at the charges, summed over the stages and integrated over an interval
`[p₀, p₁]`, are bounded by the difference of the logarithms of the norms at the beginning and at the
end of the scan. So there are a stage and a parameter `p ∈ [p₀, p₁]` with a small defect, and there

* (a) the excess `δ` of the energy is bounded by the eigenvalue `e` and by the defect;
* (b) for the total weight `W = 4`, the upper and the lower bound of the norm of the filtered vector
  give the rough comparison of the entropy of the target with the budget.

## Main results

* `LGT.AreaLawInterface.eventually_exists_rough` — **(a) and (b) at a selected charge**, with the
  number `δ` of `LGT.AreaLawInterface.chargeExcess`. The coefficient `c` is any number above the two
  coefficients of `LGT.AreaLawInterface.exists_scanThresholds`.

The hypotheses are those of the scan (`LGT.AreaLawInterface.ScanInputs`), the inequalities between
the scales (`LGT.AreaLawInterface.ScanThresholds`), the transport bound of TNLean for one round
(`FiniteFamilyTransportBound`, which `exists_finiteFamilyTransportBound` proves for some constants),
and a sequence of labels. The remainders, which tend to zero with the number of replicas, are
absorbed into `η`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean (`sourceTarget_selected_actualCharge_density_energy_explicit`,
  `sourceTarget_selected_actualCharge_rough_comparison_explicit`). The manuscript was not consulted
  for this file; the number is that recorded in TNLean.
-/

open Matrix ManyBody TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- The entropy after the projection to the selected eigenvectors is nonnegative. -/
theorem selectedEntropy_nonneg {V : Type} [Fintype V] [DecidableEq V] {β : V → Type}
    [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] (Ψ : EuclideanSpace ℂ (∀ v, β v)) (X : Finset V)
    (E : Finset (RegionConfig β X))
    (hz : 0 < (regionState_isHermitian X Ψ).spectralRestrictionMass E) :
    0 ≤ selectedEntropy Ψ X E := by
  set ΨX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ψ with hΨX
  have hρ : regionState Ψ X = partialTraceRight (vecMulVec ΨX (star ΨX)) :=
    regionState_eq_partialTraceRight_cutVector X Ψ
  have hselected := entropy_compressedTypicalPureState_equivFin_swap ΨX E
    (by simpa only [← hρ] using hz)
  refine le_of_le_of_eq (vonNeumannEntropy_nonneg_of_posSemidef_trace_one
    (PosSemidef.normalizedSpectralRestriction_posSemidef
      (posSemidef_vecMulVec_self_star ΨX).partialTraceRight E
      (by simpa only [← hρ] using hz)) ?_) hselected.symm
  exact IsHermitian.trace_normalizedSpectralRestriction _ E
    (by simpa only [← hρ] using hz.ne')

section Rough

variable {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)]
  {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} {A : Finset ↥Λ} {n r₀ μ₀ : ℕ} {κ κ' : Type} [Fintype κ]
  [LinearOrder κ] [Fintype κ'] {e g : ℝ} {F : ScannerExponents}

/-- The bound `⌊e^{λ₀}⌋` of the dimensions. -/
theorem one_le_floor_exp {lam₀ : ℝ} (h : 0 ≤ lam₀) :
    1 ≤ ⌊Real.exp lam₀⌋₊ ∧ Real.log ⌊Real.exp lam₀⌋₊ ≤ lam₀ := by
  have h1 : 1 ≤ ⌊Real.exp lam₀⌋₊ := (Nat.one_le_floor_iff _).2 (Real.one_le_exp h)
  refine ⟨h1, ?_⟩
  rw [Real.log_le_iff_le_exp (by exact_mod_cast h1)]
  exact Nat.floor_le (Real.exp_pos _).le

variable {t : LocalTerms Ψ (A.filter fun x ↦ x.val ∈ ambientDilation T (F.L n)) r₀ κ κ' e g}
  {C_T lam₀ b_sh : ℝ}
  {E : Finset (RegionConfig (fun v ↦ Fin (q v)) (A.filter fun x ↦ x.val ∈ T))}

omit [LinearOrder κ] in
/-- The dimensions within distance `2 r₀` of the compact set are at most `⌊e^{λ₀}⌋`. -/
private theorem ScanInputs.dim_le (hin : ScanInputs Ψ A T n (F.L n) r₀ μ₀ t C_T lam₀ b_sh E) :
    ∀ y ∈ A.filter fun x ↦ x.val ∈ ambientDilation T (F.L n),
      ∀ x, (planeDomainGraph Λ).edist y x ≤ (2 * r₀ : ℕ) → q x ≤ ⌊Real.exp lam₀⌋₊ :=
  fun y hy x hxy ↦ by
    have h1 := hin.log_dim_le x ⟨y, hy, by rw [SimpleGraph.edist_comm]; exact hxy⟩
    have h2 : (0 : ℝ) < q x := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    exact Nat.le_floor ((Real.log_le_iff_le_exp h2).1 h1)

omit [LinearOrder κ] [∀ v, NeZero (q v)] in
/-- The entropies of the sites of the scan with depth in `[1, j]`. -/
private theorem ScanInputs.entropy_prefix_le (hT : T.Nonempty)
    (hin : ScanInputs Ψ A T n (F.L n) r₀ μ₀ t C_T lam₀ b_sh E) (j : Fin (F.L n + 1)) :
    regionEntropy Ψ (positiveDepthPrefix A (fun x ↦ ambientDepth T hT x.val) (j.val : ℤ)) ≤
      b_sh := by
  refine le_of_eq_of_le (congrArg _ (Finset.filter_congr fun x _ ↦ ?_))
    (hin.entropy_shell_le j.val (Nat.le_of_lt_succ j.isLt))
  rw [Finset.mem_sdiff, ambientDepth_le_iff_mem_ambientDilation, and_comm, ← not_le]
  have h0 := ambientDepth_le_iff_mem_ambientDilation T hT x.val 0
  rw [ambientDilation_zero] at h0
  exact and_congr_right fun _ ↦ not_congr (by simpa using h0)

/-- The bound of the energy in the form of the conclusion. -/
private theorem energy_bound_le {c₀ c V x y p p₁ : ℝ} (hc : c₀ ≤ c) (hc0 : 0 ≤ c) (hV : 0 ≤ V)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpp : p ≤ p₁) :
    c₀ * V * ((1 - p) * x + (1 - p) * y + p) ≤ c * V * (x + y + p₁) := by
  have h1 := mul_nonneg hp hx
  have h2 := mul_nonneg hp hy
  have h3 : 0 ≤ (1 - p) * x + (1 - p) * y + p :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hp1) hx) (mul_nonneg (sub_nonneg.2 hp1) hy)) hp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hV) h3).trans
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 hV))

/-- The bound of the density of the defect, with the bounds of the budget and of the rates. -/
private theorem density_le {x f B B' m₀ r r' R : ℝ} (hf : 0 ≤ f) (hm₀ : 0 ≤ m₀) (hB : B ≤ B')
    (hr : r ≤ r') (h : x ≤ f * (B + m₀ * r + R)) : x ≤ f * (B' + m₀ * r') + f * R := by
  rw [← mul_add]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hf)
  linarith [mul_le_mul_of_nonneg_left hr hm₀]

/-- The rate of the entropy of a round. -/
private theorem rate_le {Cent a K W ℓ eent c : ℝ} (ha : 0 ≤ a) (hW : 0 ≤ W) (hWa : a * K = W)
    (hℓ : 1 ≤ ℓ) (hc : |Cent| * ℓ ^ eent ≤ c) :
    Cent * a * K * a ^ (1 / 4 : ℝ) * ℓ ^ eent ≤ c * W * a ^ (1 / 4 : ℝ) := by
  have h1 : Cent * ℓ ^ eent ≤ c := (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg (zero_le_one.trans hℓ) _)).trans hc
  calc _ = Cent * ℓ ^ eent * (W * a ^ (1 / 4 : ℝ)) := by rw [← hWa]; ring
    _ ≤ c * (W * a ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

omit t C_T lam₀ b_sh E in
open Classical in
/-- **A selected charge**, parts (a) and (b) of `ScanConclusion`. For all large numbers of replicas
there are a stage `s` and a parameter `p ∈ [p₀, p₁]` with the bound of the energy `g δ`, and for the
weight `W = 4` with the rough comparison, up to an error `η`. -/
theorem eventually_exists_rough (hT : T.Nonempty)
    (t : LocalTerms Ψ (A.filter fun x ↦ x.val ∈ ambientDilation T (F.L n)) r₀ κ κ' e g)
    (hg : 0 < g) {C_T lam₀ b_sh P : ℝ} (hC_T : 0 ≤ C_T) (hlam₀ : 0 ≤ lam₀)
    (E : Finset (RegionConfig (fun v ↦ Fin (q v)) (A.filter fun x ↦ x.val ∈ T))) [NeZero E.card]
    (hin : ScanInputs Ψ A T n (F.L n) r₀ μ₀ t C_T lam₀ b_sh E)
    (hsc : ScanThresholds F C_T P n r₀ μ₀)
    {ct Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {W : ℝ} (hW : 0 < W) (hhalf : W / (F.K n : ℝ) ≤ 1 / 2)
    (hsmall : W / (F.K n : ℝ) * transportLogDimBound ⌊Real.exp lam₀⌋₊ r₀ ≤ ct)
    {c : ℝ} (hc : actualChargeEnergyCoefficient ⌊Real.exp lam₀⌋₊ (radiusConstant r₀ n) μ₀ Cen een *
      Real.log n ^ transportLogExponent een (een + 1 / 8) ≤ c)
    (hc' : |Cent| * transportLogDimBound ⌊Real.exp lam₀⌋₊ r₀ ^ eent ≤ c)
    (hm : 0 < (scanOf hT A t.anchor F n r₀ μ₀).m) (hM : 0 < (scanOf hT A t.anchor F n r₀ μ₀).M)
    {ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))}
    (hell : IsLabelSequence Ψ (A.filter fun x ↦ x.val ∈ T) E ell)
    (heig : ∀ k : ℕ, 0 < k → replicaVector Ψ E.card ell k ≠ 0 ∧
      replicaVector Ψ E.card ell k ∈ symmetricSubspace k
        (fun v ↦ Fin (SiteDimensions.augmentedDims q (fun _ ↦ E.card) v)) ∧
      (t.energy E.card).replicaEnergy k *ᵥ replicaVector Ψ E.card ell k =
        (e : ℂ) • replicaVector Ψ E.card ell k)
    {p₀ p₁ η : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1) (hη : 0 < η) :
    let S := scanOf hT A t.anchor F n r₀ μ₀
    let D : ℝ := S.D
    let a := W / (S.K : ℝ)
    let logd := Real.log E.card
    let z := (regionState_isHermitian (X := fun v ↦ Fin (q v))
      (A.filter fun x ↦ x.val ∈ T) Ψ).spectralRestrictionMass E
    let logz := Real.log z
    let budget := b_sh / z + (1 + 3 * (n : ℝ) * D * lam₀)
    let Q := 2 * (S.C₁ + 1) / (W * ((n : ℝ) * S.m) * (p₁ - p₀)) *
      (2 * logd - logz + W * budget + 2 * (n : ℝ) * S.m * (c * W * a ^ (1 / 4 : ℝ)))
    let Sent := selectedEntropy Ψ (A.filter fun x ↦ x.val ∈ T) E
    ∀ᶠ k : ℕ in atTop, ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
      let δ := chargeExcess S hm hM t E.card ell W k s p
      0 ≤ δ ∧
      g * δ ≤ e + c * W ^ 2 * (n : ℝ) ^ F.ell * D ^ 2 *
        (Q ^ (1 / 8 : ℝ) + (n : ℝ) ^ (-P) + p₁) + η ∧
      (W = 4 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
        4 * Sent - 6 * (τ * logd + Real.binEntropy τ / a) - 6 * (δ / τ) * Sent ≤
          2 * logd - logz + 4 * budget + η) := by
  classical
  intro S D a logd z logz budget Q Sent
  let X := A.filter fun x ↦ x.val ∈ T
  let q₀ := ⌊Real.exp lam₀⌋₊
  let L := F.L n
  let d := E.card
  -- the scales
  have hn : 0 < S.n := lt_of_lt_of_le two_pos hsc.two_le
  have hK : 0 < S.K := lt_of_lt_of_le (by norm_num) hsc.eight_le_K
  have hDpos : 1 ≤ S.D := hsc.one_le_D
  have hr : 2 * S.r₀ ≤ S.D := hsc.two_mul_radius_le
  have hDm : 4 * (S.D + 2 * S.r₀) ≤ S.m := hsc.four_mul_le
  have hKL : 8 * S.K * S.m ≤ L := hsc.eight_mul_le
  have hKr : (0 : ℝ) < S.K := Nat.cast_pos.2 hK
  have ha : 0 < a := div_pos hW hKr
  have hWa : a * (S.K : ℝ) = W := div_mul_cancel₀ W hKr.ne'
  have hμ : (0 : ℝ) < μ₀ := by exact_mod_cast hin.one_le_count
  have hC₁ : 0 < S.C₁ := by change (0 : ℝ) < 3 * μ₀; positivity
  have hz : 0 < z := hin.mass_pos
  -- the bound of the dimensions
  obtain ⟨hq₀1, hlogq₀⟩ : 1 ≤ q₀ ∧ Real.log q₀ ≤ lam₀ := one_le_floor_exp hlam₀
  have hS₀ := truncationSet_scanOf hT A t.anchor F n r₀ μ₀ L
  have hdim : ∀ y ∈ S.truncationSet L, ∀ x, S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → q x ≤ q₀ :=
    fun y hy ↦ hin.dim_le y (hS₀ ▸ hy)
  have hdim' : ∀ x ∈ S.truncationSet L, q x ≤ q₀ := fun x hx ↦
    hdim x hx x (by rw [SimpleGraph.edist_self]; exact zero_le)
  -- the entropies of the shells
  have hsh : ∀ j : Fin (L + 1),
      regionEntropy Ψ (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ b_sh :=
    hin.entropy_prefix_le hT
  have hclear : ∀ x ∈ T, ∀ y ∈ boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist x y : ℤ) := fun x hx y hy ↦ by
    exact_mod_cast hin.clear x hx y hy
  have hE : ∀ i, (t.nearEnergy d).support i = (designatedSupport S.graph (S.truncationSet L) S.r₀
      (S.anchor i)).map ⟨Sum.inl, Sum.inl_injective⟩ := fun i ↦ by
    rw [hS₀]
    rfl
  have hF : ∀ j, ∃ B : Finset ↥Λ, (t.farEnergy d).support j =
      B.map ⟨Sum.inl, Sum.inl_injective⟩ ∧ Disjoint B (S.truncationSet L) := fun j ↦ by
    rw [hS₀]
    exact t.farEnergy_support d j
  obtain ⟨hE0, hE1, hEs⟩ := t.nearEnergy_spec d
  obtain ⟨hF0, hF1, hFs⟩ := t.farEnergy_spec d
  -- the estimates
  obtain ⟨b, rem, Cb, -, -, hb, -, hrem, hselect⟩ :=
    exists_charge_selection_sites htransport S hT rfl rfl
      (SiteDimensions.augmentedDims q fun _ ↦ E.card) (t.nearEnergy d) (t.farEnergy d)
      hE0 hE1 hEs hF0 hF1 hFs hq₀1 hE hF hdim hsc.two_le hr hDpos (by omega) hKL hC₁ le_rfl
      hin.layer_card_le hin.count_le hclear hm hM ha hsmall
  obtain ⟨_, _, hcoef⟩ := SiteDimensions.charge_energy_coefficients_of_threshold_le F hq₀1
    (radiusConstant_pos hin.one_le_radius hsc.one_le_log) hC₁ hC_T μ₀ P Cen een hsc.energy_le κ Λ T
    hT S rfl rfl rfl rfl (roundedLogRadius_radiusConstant r₀ hsc.one_le_log).symm rfl hin.card_le
    rfl rfl hclear hin.layer_card_le hin.count_le
  obtain ⟨cU, -, hlimU, hupper⟩ := SiteDimensions.eventually_scan_suppliedPrevector_rough_upper hT
    S rfl rfl hm hM a ha hn (by omega) hDpos (by omega) L hKL hin.layer_card_le q₀ hdim' Ψ
    hin.norm_eq_one E ell b_sh hsh hz hell.mass
  obtain ⟨cR, Ci, -, -, -, hend⟩ :=
    SiteDimensions.eventually_scan_suppliedPrevector_endpoint_budget hT S rfl rfl hm hM a ha hn
      (by omega) hDpos (by omega) L hKL hin.layer_card_le q₀ hdim' Ψ hin.norm_eq_one E ell b_sh hsh
      hz (fun k hk ↦ (hell.unit k hk).2) hell.mass
  obtain ⟨cL, Cf, -, -, hlower⟩ :=
    SiteDimensions.exists_scan_suppliedPrevector_rough_lower_of_weight (V := ↥Λ) (I := κ)
      (ι := κ ⊕ κ') (q := q) (d := d) S.K a ha hhalf
  obtain ⟨hlimL, hlower⟩ := hlower S rfl hm hM t.total (t.energy d) (t.sum_energy_term d) Ψ e g
    hin.norm_eq_one t.gap hg ell Sent hell.unit hell.dim
  -- the remainders
  set nm : ℝ := ((2 * S.n * S.m : ℕ) : ℝ) with hnm
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmr : (0 : ℝ) < S.m := Nat.cast_pos.2 hm
  have hDr : (0 : ℝ) < D := Nat.cast_pos.2 hDpos
  have hwidth : 0 < p₁ - p₀ := sub_pos.2 hp₀₁
  have hc0 : 0 ≤ c := (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
    (zero_le_one.trans (one_le_transportLogDimBound hq₀1 r₀)) _)).trans hc'
  set R : ℕ → ℝ := roughEndpointRemainder d cR S.K (Ci + nm * Cb) with hR
  set f : ℝ := 2 * (S.C₁ + 1) / (W * ((n : ℝ) * S.m) * (p₁ - p₀)) with hf
  have hf0 : 0 ≤ f := by positivity
  set G : ℝ := c * W ^ 2 * (n : ℝ) ^ F.ell * D ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have hlim : Tendsto (fun k ↦ G * (Q + f * R k) ^ (1 / 8 : ℝ)) atTop
      (𝓝 (G * Q ^ (1 / 8 : ℝ))) := by
    have h1 : Tendsto (fun k ↦ Q + f * R k) atTop (𝓝 Q) := by
      simpa using ((tendsto_roughEndpointRemainder d cR S.K (Ci + nm * Cb)).const_mul f).const_add Q
    exact (h1.rpow_const (Or.inr (by norm_num))).const_mul G
  have hη2 : 0 < η / 2 := half_pos hη
  have hSent : 0 ≤ Sent := selectedEntropy_nonneg Ψ X E hz
  have hbudget : b_sh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ)) ≤ budget := by
    change _ ≤ b_sh / z + (1 + 3 * (n : ℝ) * D * lam₀)
    have h1 : 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ) ≤ 3 * (n : ℝ) * D * lam₀ :=
      mul_le_mul_of_nonneg_left hlogq₀ (by positivity)
    linarith
  filter_upwards [hupper, hend, eventually_gt_atTop 0,
    hlim.eventually_le_const (lt_add_of_pos_right _ hη2), hrem.eventually_le_const hη2,
    hlimU.eventually_le_const hη2, hlimL.eventually_le_const hη2]
    with k hupk hendk hk hGk hremk hUk hLk
  obtain ⟨hne, hsym, heigk⟩ := heig k hk
  obtain ⟨s, p, hp, hdefect, henergy⟩ := hselect k (replicaVector Ψ E.card ell k) hk hsym hne e
    heigk p₀ p₁ hp₀ hp₀₁ hp₁
  have hpI : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₀.trans_le hp.1, hp.2.trans_lt hp₁⟩
  refine ⟨s, p, hp, ?_⟩
  intro δ
  obtain ⟨-, -, hδ, hlow⟩ := (hlower k hk s p).2
  replace hδ : 0 ≤ δ := hδ
  refine ⟨hδ, ?_, fun hW4 τ hτ hτ2 ↦ ?_⟩
  · -- the defect
    set rate : ℝ := Cent * a * S.K * a ^ (1 / 4 : ℝ) * transportLogDimBound q₀ S.r₀ ^ eent
      with hrate
    have hrateLe : rate ≤ c * W * a ^ (1 / 4 : ℝ) :=
      rate_le ha.le hW.le hWa (one_le_transportLogDimBound hq₀1 S.r₀) hc'
    set Qk := S.actualChargeEntropyDefect hm hM s.val _ (t.nearEnergy E.card) (a / 2) k
      (replicaVector Ψ E.card ell k) p with hQk
    have hdensity := selected_density_of_rough_endpoint (rate := rate) (Q := Qk) hk hn hm hDpos hK
      ha hC₁ hwidth hWa cR Ci Cb hendk.2 (hb k) (by
        refine hdefect.trans_eq ?_
        rw [hrate]
        congr 2
        ring)
    have hQ : Qk / (S.K * S.n * S.D : ℝ) ≤ Q + f * R k := by
      have h1 : 2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) = f := by
        rw [hf, Nat.cast_mul]
        rfl
      have h4 : nm = 2 * (n : ℝ) * S.m := by rw [hnm]; push_cast; rfl
      have h2 : 2 * logd - logz + a * S.K *
          (b_sh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ))) ≤
          2 * logd - logz + W * budget := by
        rw [hWa]
        linarith [mul_le_mul_of_nonneg_left hbudget hW.le]
      rw [h1] at hdensity
      have h5 : f * (2 * logd - logz + W * budget + nm * (c * W * a ^ (1 / 4 : ℝ))) + f * R k ≤
          Q + f * R k := by
        rw [h4]
      exact (density_le hf0 (Nat.cast_nonneg _) h2 hrateLe hdensity).trans h5
    have hQk0 : 0 ≤ Qk / (S.K * S.n * S.D : ℝ) :=
      div_nonneg (S.actualChargeEntropyDefect_nonneg hm hM s.val _ _ ha.le k
        (replicaVector Ψ E.card ell) p) (by positivity)
    -- the energy
    have henergy' := hcoef (SiteDimensions.augmentedDims q fun _ ↦ E.card) (t.nearEnergy E.card) hE
      hdim s.val s.isLt W hW.le k (replicaVector Ψ E.card ell) hsym hne p hpI
    set err := (S.actualChargeData hm hM s.val).energyError (t.nearEnergy E.card) (a / 2) k
      (replicaVector Ψ E.card ell k) p with herr
    have herr0 : 0 ≤ err := S.charge_energyError_nonneg hm hM s.val _ _ ha.le k _ p
    have hδe : g * δ ≤ e + |Cen| * a ^ 2 * transportLogDimBound q₀ S.r₀ ^ een * err + rem k := by
      have h1 : Cen * a ^ 2 * transportLogDimBound q₀ S.r₀ ^ een * err ≤
          |Cen| * a ^ 2 * transportLogDimBound q₀ S.r₀ ^ een * err := by
        have h2 : 0 ≤ transportLogDimBound q₀ S.r₀ ^ een := Real.rpow_nonneg
          (zero_le_one.trans (one_le_transportLogDimBound hq₀1 S.r₀)) _
        gcongr
        exact le_abs_self _
      have h2 : g * δ ≤
          2 * e + Cen * a ^ 2 * transportLogDimBound q₀ S.r₀ ^ een * err + rem k - e :=
        (mul_div_cancel₀ _ hg.ne').le.trans (sub_le_sub_right henergy e)
      linarith
    have hbound : |Cen| * a ^ 2 * transportLogDimBound q₀ S.r₀ ^ een * err ≤
        G * ((Qk / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) + (n : ℝ) ^ (-P) + p₁) := by
      have h1 := energy_bound_le hc hc0
        (by positivity : 0 ≤ W ^ 2 * (n : ℝ) ^ F.ell * D ^ 2) (Real.rpow_nonneg hQk0 (1 / 8 : ℝ))
        (Real.rpow_nonneg hnr.le (-P)) hpI.1.le hpI.2.le hp.2
      have h2 : actualChargeEnergyCoefficient q₀ (radiusConstant r₀ n) μ₀ Cen een * W ^ 2 *
          (n : ℝ) ^ F.ell * D ^ 2 * Real.log n ^ transportLogExponent een (een + 1 / 8) =
          actualChargeEnergyCoefficient q₀ (radiusConstant r₀ n) μ₀ Cen een *
            Real.log n ^ transportLogExponent een (een + 1 / 8) *
              (W ^ 2 * (n : ℝ) ^ F.ell * D ^ 2) := by ring
      exact (henergy'.trans_eq (congrArg (fun x ↦ x * _) h2)).trans
        (h1.trans_eq (by rw [hG]; ring))
    have hpow : G * (Qk / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) ≤ G * Q ^ (1 / 8 : ℝ) + η / 2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQk0 hQ (by norm_num)) hG0).trans hGk
    linarith
  · -- the rough comparison
    have h1 := hlow τ hτ hτ2
    have h2 := (hupk s.val s.isLt p).2.2
    have h3 : W / 4 * (4 * Sent - 6 * (τ * logd + Real.binEntropy τ / a) -
        3 * (δ / τ) * max 0 (2 * Sent)) - roughLowerRemainderAtWeight S.K a cL Cf ell Sent k ≤
        2 * logd - logz + W *
          (b_sh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q₀ : ℝ))) +
            Real.bellOverlapRemainder E.card cU S.K k := by
      rw [← hWa]
      exact h1.trans h2
    rw [max_eq_right (by linarith : 0 ≤ 2 * Sent), hW4] at h3
    have h4 : 3 * (δ / τ) * (2 * Sent) = 6 * (δ / τ) * Sent := by ring
    have h5 := mul_le_mul_of_nonneg_left hbudget (zero_le_four (α := ℝ))
    rw [h4, div_self four_ne_zero, one_mul] at h3
    have h6 := h3.trans (add_le_add (add_le_add_right h5 (2 * logd - logz)) hUk)
    have h7 := (sub_le_iff_le_add.1 h6).trans (add_le_add_right hLk _)
    refine h7.trans_eq ?_
    ring

end Rough

end AreaLawInterface

end LGT

end
