/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeInvariantPartition
import LGTLean.Examples.LoopLawElectric
import LGTLean.Models.YangMills.StaticPotential
import LGTLean.Models.YangMills.VacuumCorrelationCircuit

/-!
# The free energy of static charges as a quotient of partition functions

Let `G` be a compact group of unitary matrices with an electric gap on a link, let the lattice be
finite, and let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` with `a_e > 0` and arbitrary `β_p`,
without a cutoff of the links.

* The gauge-invariant states with static charges in unitary representations at the vertices have an
  orthonormal basis of eigenvectors of `H`
  (`LGT.YangMills.IsLinkBasis.exists_isInvariantEigenbasis`), so that the sums in
  `LGTLean/Examples/GaugeInvariantPartition.lean` are never void statements.
* `Z = ∫ Z(g) dg` is real and positive (`LGT.YangMills.IsPureThermal.integral_loopPartition_pos`),
  and so is `Z_{xy}` if `x ≠ y` are joined by a path
  (`LGT.YangMills.IsPureThermal.staticPartition_pos`).
* `F(x, y) = -T log (Σ_j e^{-ω_j / T} / Σ_i e^{-ω'_i / T})` with the energies `ω_j` of the
  gauge-invariant states with a static quark at `x` and a static antiquark at `y`, and `ω'_i` of
  those without charges (`LGT.YangMills.IsPureThermal.staticFreeEnergy_eq`).
* On a fixed finite lattice, `F(x, y) → E_{xy} - E_0` for `T → 0`, the difference of the lowest
  energies (`LGT.YangMills.IsPureThermal.tendsto_staticFreeEnergy`). Nothing uniform in the volume
  is claimed.

*Proof of the existence.* The invariant vectors are a closed subspace of `ℓ²`, invariant under the
magnetic energy and under the bounded functions of the electric energy, because a gauge
transformation has matrix elements only between basis states of the same electric energy on every
link. Then `LGT.exists_isThermalFamily` applies.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter
open scoped InnerProductSpace lp TensorProduct Topology

noncomputable section

namespace LGT

/-! ### The free energy at low temperature

These statements mention no gauge theory and belong in QICLean. -/

section Limit

variable {J : Type*} {ω : J → ℝ} {E₀ : ℝ}

/-- **The free energy tends to the lowest energy** for `T = 1/β → 0`. -/
theorem tendsto_log_tsum_exp (hs : Summable fun j ↦ Real.exp (-(1 * ω j)))
    (hE : IsLeast (Set.range ω) E₀) :
    Tendsto (fun β : ℝ ↦ -(1 / β) * Real.log (∑' j, Real.exp (-(β * ω j)))) atTop (𝓝 E₀) := by
  obtain ⟨⟨i, hi⟩, hle⟩ := hE
  have hle : ∀ j, E₀ ≤ ω j := fun j ↦ hle ⟨j, rfl⟩
  set C := ∑' j, Real.exp (-(1 * ω j)) with hC
  have hC0 : 0 < C := hs.tsum_pos (fun j ↦ (Real.exp_pos _).le) i (Real.exp_pos _)
  have h1 : ∀ β, 1 ≤ β → ∀ j, Real.exp (-(β * ω j)) ≤
      Real.exp (-((β - 1) * E₀)) * Real.exp (-(1 * ω j)) := fun β hβ j ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (hle j) (sub_nonneg.2 hβ)]
  have h2 : ∀ β, 1 ≤ β → Summable fun j ↦ Real.exp (-(β * ω j)) := fun β hβ ↦
    Summable.of_nonneg_of_le (fun j ↦ (Real.exp_pos _).le) (h1 β hβ) (hs.mul_left _)
  have h3 : Tendsto (fun β : ℝ ↦ E₀ - 1 / β * (E₀ + Real.log C)) atTop (𝓝 E₀) := by
    have h4 : Tendsto (fun β : ℝ ↦ 1 / β) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := E₀)).sub (h4.mul_const (E₀ + Real.log C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with β hβ
    have hβ0 : 0 < β := by linarith
    have h5 : Real.log (∑' j, Real.exp (-(β * ω j))) ≤ -((β - 1) * E₀) + Real.log C := by
      rw [← Real.log_exp (-((β - 1) * E₀)), ← Real.log_mul (Real.exp_pos _).ne' hC0.ne']
      refine Real.log_le_log
        ((h2 β hβ).tsum_pos (fun j ↦ (Real.exp_pos _).le) i (Real.exp_pos _)) ?_
      rw [hC, ← tsum_mul_left]
      exact (h2 β hβ).tsum_le_tsum (h1 β hβ) (hs.mul_left _)
    have h6 := mul_le_mul_of_nonneg_left h5 (one_div_pos.2 hβ0).le
    have h7 : 1 / β * (-((β - 1) * E₀) + Real.log C) =
        -(E₀ - 1 / β * (E₀ + Real.log C)) := by
      field_simp
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with β hβ
    have hβ0 : 0 < β := by linarith
    have h5 : -(β * E₀) ≤ Real.log (∑' j, Real.exp (-(β * ω j))) := by
      rw [← Real.log_exp (-(β * E₀)), ← hi]
      exact Real.log_le_log (Real.exp_pos _)
        ((h2 β hβ).le_tsum i fun j _ ↦ (Real.exp_pos _).le)
    have h6 := mul_le_mul_of_nonneg_left h5 (one_div_pos.2 hβ0).le
    have h7 : 1 / β * -(β * E₀) = -E₀ := by field_simp
    linarith

/-- A sum of exponentials over a nonempty family is real and positive. -/
theorem pos_of_hasSum_exp [Nonempty J] {β : ℝ} {Z : ℂ}
    (h : HasSum (fun j ↦ (Real.exp (-(β * ω j)) : ℂ)) Z) :
    0 < Z.re ∧ Z.im = 0 ∧ HasSum (fun j ↦ Real.exp (-(β * ω j))) Z.re := by
  have h1 : HasSum (fun j ↦ Real.exp (-(β * ω j))) Z.re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re h
  refine ⟨?_, ?_, h1⟩
  · rw [← h1.tsum_eq]
    exact h1.summable.tsum_pos (fun j ↦ (Real.exp_pos _).le) (Classical.arbitrary J)
      (Real.exp_pos _)
  · have h2 := Complex.hasSum_im h
    simp only [Complex.ofReal_im] at h2
    exact h2.unique hasSum_zero

end Limit

namespace YangMills

universe uκ uV uE uM uK

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type uκ} {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {MM : V → Type uM} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type uK} [∀ v, Fintype (κM v)]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {β : P → ℂ}

section Existence

variable (hb : IsLinkBasis μ hD hU T b ev o c₀)

include hb

omit [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- **Gauge transformations commute with the magnetic energy.** -/
theorem chargedGaugeL2_chargedMagnetic (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g : V → G)
    (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    chargedGaugeL2 bM b Λ matter g (chargedMagnetic bM b Λ matter plaq β F) =
      chargedMagnetic bM b Λ matter plaq β (chargedGaugeL2 bM b Λ matter g F) := by
  have h0 := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) bM μ hD hU matter β plaq
    hb.haarInner_eq hb.casimir_eq fun _ ↦ 0
  have h1 : ∀ x, chargedMagnetic bM b Λ matter plaq β (toL2 (productBasis bM fun _ : E ↦ b) x) =
      toL2 (productBasis bM fun _ : E ↦ b) ((∑ p, loopTerm matter β plaq p) x) := fun x ↦
    extendL2_toL2 (h0.isL2Bounded_sum Finset.univ) x
  have h2 : Commute ((system Λ matter).gauge g : Module.End ℂ _)
      (∑ p, loopTerm matter β plaq p) :=
    Commute.sum_right _ _ _ fun p _ ↦
      ((commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((system Λ matter).conj_gauge_wilsonLoop g (plaq p).2)).smul_right _).add_right
      ((commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((system Λ matter).conj_gauge_wilsonLoop g (plaq p).2.reverse)).smul_right _)
  refine (denseRange_toL2 (productBasis bM fun _ : E ↦ b)).induction_on
    (p := fun F ↦ chargedGaugeL2 bM b Λ matter g (chargedMagnetic bM b Λ matter plaq β F) =
      chargedMagnetic bM b Λ matter plaq β (chargedGaugeL2 bM b Λ matter g F)) F
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [h1, chargedGaugeL2_toL2 hb, chargedGaugeL2_toL2 hb, h1]
  exact congrArg _ (LinearMap.congr_fun h2.eq x)

omit [μ.IsOpenPosMeasure] in
/-- **Gauge transformations commute with the bounded functions of the electric energy.** -/
theorem chargedGaugeL2_mulOp (hT : IsColourBasis T) (a : E → ℝ) (g : V → G) (w : ℝ → ℝ) (C : ℝ)
    (hC : ∀ q : (∀ v, κM v) × (E → κ), |w (∑ e, a e * ev (q.2 e))| ≤ C)
    (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    chargedGaugeL2 bM b Λ matter g (FluxTail.mulOp
      (fun q : (∀ v, κM v) × (E → κ) ↦ w (∑ e, a e * ev (q.2 e))) C hC F) =
      FluxTail.mulOp (fun q : (∀ v, κM v) × (E → κ) ↦ w (∑ e, a e * ev (q.2 e))) C hC
        (chargedGaugeL2 bM b Λ matter g F) := by
  classical
  set O := FluxTail.mulOp (fun q : (∀ v, κM v) × (E → κ) ↦ w (∑ e, a e * ev (q.2 e))) C hC with hO
  have h1 : (chargedGaugeL2 bM b Λ matter g).comp O = O.comp (chargedGaugeL2 bM b Λ matter g) := by
    refine clm_ext_basis (productBasis bM fun _ : E ↦ b) fun q ↦ lp.ext (funext fun q' ↦ ?_)
    have h2 : O (toL2 (productBasis bM fun _ : E ↦ b) (productBasis bM (fun _ : E ↦ b) q)) =
        (w (∑ e, a e * ev (q.2 e)) : ℂ) • toL2 (productBasis bM fun _ : E ↦ b)
          (productBasis bM (fun _ : E ↦ b) q) := by
      refine lp.ext (funext fun r ↦ ?_)
      rw [toL2_basis_eq_ketL2]
      change (w (∑ e, a e * ev (r.2 e)) : ℂ) * ketL2 q r = (w (∑ e, a e * ev (q.2 e)) : ℂ) *
        ketL2 q r
      by_cases h : r = q
      · rw [h]
      · rw [ketL2_apply, ite_eq_right h, mul_zero, mul_zero]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, map_smul,
      chargedGaugeL2_toL2 hb]
    change (w (∑ e, a e * ev (q.2 e)) : ℂ) * (productBasis bM fun _ : E ↦ b).repr _ q' =
      (w (∑ e, a e * ev (q'.2 e)) : ℂ) * (productBasis bM fun _ : E ↦ b).repr _ q'
    rw [repr_gauge_productBasis]
    by_cases h : ∀ e, ev (q'.2 e) = ev (q.2 e)
    · simp only [h]
    · obtain ⟨e, he⟩ := not_forall.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero, mul_zero, mul_zero]
      by_contra h3
      exact he (ev_eq_of_commute hb.casimir_eq
        ((commute_casimir_leftHom hT (g (Λ.src e))).mul_right
          (commute_casimir_rightHom T (g (Λ.dst e)))) h3)
  exact congrArg (fun S ↦ S F) h1

omit [DecidableEq E] in
/-- The electric energy of finitely many links has a finite partition function. -/
theorem IsLinkBasis.summable_exp_electric (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) {s : ℝ}
    (hs : 0 < s) : Summable fun k : E → κ ↦ Real.exp (-(s * ∑ e, a e * ev (k e))) := by
  have h1 : ∀ e, Summable fun k ↦ Real.exp (-(s * (a e * ev k))) := fun e ↦
    (summable_exp_ev hb hT (mul_pos hs (ha e))).congr fun k ↦ by rw [mul_assoc]
  exact summable_exp_neg_sum (u := fun e k ↦ a e * ev k) h1

variable (bM b Λ matter) in
/-- The gauge-invariant vectors with static charges, as a closed subspace. -/
private def fixedL2 : Submodule ℂ ℓ²((∀ v, κM v) × (E → κ), ℂ) :=
  ⨅ g : V → G, LinearMap.eqLocus (chargedGaugeL2 bM b Λ matter g).toLinearMap LinearMap.id

omit hb in
private theorem mem_fixedL2 (f : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    f ∈ fixedL2 b bM Λ matter ↔ ∀ g, chargedGaugeL2 bM b Λ matter g f = f := by
  rw [fixedL2, Submodule.mem_iInf]
  rfl

omit hb in
private theorem isClosed_fixedL2 :
    IsClosed (fixedL2 b bM Λ matter : Set ℓ²((∀ v, κM v) × (E → κ), ℂ)) := by
  have h1 : (fixedL2 b bM Λ matter : Set ℓ²((∀ v, κM v) × (E → κ), ℂ)) =
      ⋂ g, {f | chargedGaugeL2 bM b Λ matter g f = f} := by
    ext f
    simp only [SetLike.mem_coe, mem_fixedL2, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h1]
  exact isClosed_iInter fun g ↦
    isClosed_eq (chargedGaugeL2 bM b Λ matter g).continuous continuous_id

variable (bM Λ matter) in
/-- **The gauge-invariant states with static charges have an orthonormal basis of eigenvectors of
the Hamiltonian** `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, without a cutoff of the links. -/
theorem IsLinkBasis.exists_isInvariantEigenbasis (hT : IsColourBasis T) (hc : 0 < c₀)
    (plaq : P → Σ x : V, Λ.Path x x) (ha : ∀ e, 0 < a e) (β : P → ℂ) :
    ∃ (J : Type (max uV uK uE uκ)) (φ : J → ℓ²((∀ v, κM v) × (E → κ), ℂ)) (ω : J → ℝ),
      IsInvariantEigenbasis bM b Λ matter ev plaq a β φ ω := by
  classical
  by_cases h0 : fixedL2 b bM Λ matter = ⊥
  · refine ⟨PEmpty, fun j ↦ j.elim, fun j ↦ j.elim,
      ⟨⟨fun j ↦ j.elim, fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, fun f hf ↦ ?_⟩⟩
    have h1 : f = 0 := by
      have h2 := (mem_fixedL2 f).2 hf
      rwa [h0, Submodule.mem_bot] at h2
    rw [h1, norm_zero, zero_pow two_ne_zero]
    exact hasSum_empty
  have hu : ∀ q : (∀ v, κM v) × (E → κ), 0 ≤ ∑ e, a e * ev (q.2 e) := fun q ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hb.ev_nonneg hc _)
  have hs1 := hb.summable_exp_electric hT ha one_pos
  have hs : Summable fun q : (∀ v, κM v) × (E → κ) ↦ Real.exp (-(1 * ∑ e, a e * ev (q.2 e))) :=
    (summable_prod_of_nonneg fun _ ↦ (Real.exp_pos _).le).2 ⟨fun _ ↦ hs1, .of_finite⟩
  have hsa : IsSelfAdjoint (chargedMagnetic bM b Λ matter plaq β) := by
    rw [chargedMagnetic_eq hb]
    exact (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _).map (ampliation _)
  obtain ⟨J, φ, ω, p, z, h1, h2, h3, -⟩ := LGT.exists_isThermalFamily hu one_pos hs hsa _
    isClosed_fixedL2 h0
    (fun f hf ↦ (mem_fixedL2 _).2 fun g ↦ by
      rw [chargedGaugeL2_chargedMagnetic hb, (mem_fixedL2 f).1 hf])
    fun w C hC f hf ↦ (mem_fixedL2 _).2 fun g ↦ by
      rw [chargedGaugeL2_mulOp hb hT, (mem_fixedL2 f).1 hf]
  exact ⟨J, φ, ω, h1.orthonormal, h1.eigen, fun j ↦ (mem_fixedL2 _).1 (h2 j),
    fun f hf ↦ h3 f ((mem_fixedL2 f).2 hf)⟩

omit [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- A nonzero gauge-invariant state gives an eigenvector. -/
theorem IsInvariantEigenbasis.nonempty {J : Type*} {φ : J → ℓ²((∀ v, κM v) × (E → κ), ℂ)}
    {ω : J → ℝ} (hφ : IsInvariantEigenbasis bM b Λ matter ev plaq a β φ ω)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (h0 : ψ ≠ 0)
    (hψ : ψ ∈ (system Λ matter).physical) : Nonempty J := by
  by_contra h1
  rw [not_nonempty_iff] at h1
  have h2 := hφ.complete (toL2 (productBasis bM fun _ : E ↦ b) ψ) fun g ↦ by
    rw [chargedGaugeL2_toL2 hb, ((system Λ matter).mem_physical_iff ψ).1 hψ]
  have h3 := h2.unique hasSum_empty
  exact h0 (toL2_injective (productBasis bM fun _ : E ↦ b)
    (by rw [map_zero, ← norm_eq_zero, ← sq_eq_zero_iff, h3]))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- **The Gibbs state of the pure theory on all states exists** at every temperature. -/
theorem IsLinkBasis.exists_isPureThermal (hT : IsColourBasis T) (hev : ∀ k, 0 ≤ ev k)
    (plaq : P → Σ x : V, Λ.Path x x) (ha : ∀ e, 0 < a e) (β : P → ℂ) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ (η : Type (max uE uκ)) (ψ : η → ConfigL2 E κ) (lam p : η → ℝ) (z : ℝ),
      IsPureThermal hb Λ plaq a β β₀ ψ lam p z := by
  classical
  have h0 : (⊤ : Submodule ℂ (ConfigL2 E κ)) ≠ ⊥ := fun h1 ↦ by
    have h2 : (ketL2 fun _ ↦ o : ConfigL2 E κ) ∈ (⊥ : Submodule ℂ (ConfigL2 E κ)) :=
      h1 ▸ Submodule.mem_top
    have h3 := orthonormal_ketL2.1 (fun _ : E ↦ o)
    rw [(Submodule.mem_bot ℂ).1 h2, norm_zero] at h3
    exact zero_ne_one h3
  obtain ⟨η, ψ, lam, p, z, h1, -, h2, -⟩ := LGT.exists_isThermalFamily
    (T := ∑ i, hb.magneticOperator (β i) (plaq i).2.steps)
    (fun k ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev (k e))) hβ₀
    (hb.summable_exp_electric hT ha hβ₀)
    (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) ⊤
    isClosed_univ h0 (fun _ _ ↦ Submodule.mem_top) fun _ _ _ _ _ ↦ Submodule.mem_top
  exact ⟨η, ψ, lam, p, z, h1, fun x ↦ h2 x Submodule.mem_top⟩

end Existence

section Partition

variable [SecondCountableTopology G] {hb : IsLinkBasis μ hD hU T b ev o c₀} {β₀ : ℝ} {η : Type*}
  {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}

/-- **The partition function of the gauge-invariant states is real and positive.** -/
theorem IsPureThermal.integral_loopPartition_pos (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hc : 0 < c₀) (ha : ∀ e, 0 < a e) :
    0 < (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re ∧
      (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).im = 0 := by
  obtain ⟨J, φ, ω, hφ⟩ := hb.exists_isInvariantEigenbasis (noMatterBasis V) Λ (noMatter V D) hT hc
    plaq ha β
  have := hφ.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical Λ)
  have h1 := pos_of_hasSum_exp (h.hasSum_exp_gaugeInvariant hφ)
  exact ⟨h1.1, h1.2.1⟩

omit [SecondCountableTopology G] [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- There are gauge-invariant states with a static quark at `x` and a static antiquark at `y` if a
path joins the two vertices. -/
theorem IsInvariantEigenbasis.nonempty_quarkPair [Nonempty n]
    (hb : IsLinkBasis μ hD hU T b ev o c₀) {x y : V} (hxy : x ≠ y) (l : Λ.Path x y) {J : Type*}
    {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × (E → κ), ℂ)} {ω : J → ℝ}
    (hφ : IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b Λ
      (quarkPair D x y) ev plaq a β φ ω) : Nonempty J :=
  hφ.nonempty hb (pairState_pureVacuum_ne_zero Λ hD hU hxy l)
    (pairState_mem_physical Λ hxy l (pureVacuum_mem_physical Λ))

/-- **The partition function with a static quark at `x` and a static antiquark at `y`**, `x ≠ y`, is
real, and positive if a path joins the two vertices. -/
theorem IsPureThermal.staticPartition_pos [Nonempty n]
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) (hT : IsColourBasis T) (hc : 0 < c₀)
    (ha : ∀ e, 0 < a e) {x y : V} (hxy : x ≠ y) (l : Λ.Path x y) :
    0 < (staticPartition μ b Λ β₀ ψ lam x y).re ∧
      (staticPartition μ b Λ β₀ ψ lam x y).im = 0 := by
  obtain ⟨J, φ, ω, hφ⟩ := hb.exists_isInvariantEigenbasis
    (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) Λ (quarkPair D x y) hT hc plaq ha β
  have := hφ.nonempty_quarkPair hb hxy l
  have h1 := pos_of_hasSum_exp (h.hasSum_exp_quarkPair hxy hφ)
  exact ⟨h1.1, h1.2.1⟩

variable {J₀ J : Type*} {φ₀ : J₀ → ℓ²((V → Unit) × (E → κ), ℂ)} {ω₀ : J₀ → ℝ} {x y : V}
  {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × (E → κ), ℂ)} {ω : J → ℝ}

omit [DecidableEq ι] in
/-- **The free energy of static charges is the difference of the free energies** of the
gauge-invariant states with the charges and without them:
`F(x, y) = -T log (Σ_j e^{-ω_j / T} / Σ_i e^{-ω'_i / T})`, `T = 1/β₀`. -/
theorem IsPureThermal.staticFreeEnergy_eq [Nonempty n]
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) (hxy : x ≠ y) (l : Λ.Path x y)
    (hφ₀ : IsInvariantEigenbasis (noMatterBasis V) b Λ (noMatter V D) ev plaq a β φ₀ ω₀)
    (hφ : IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b Λ
      (quarkPair D x y) ev plaq a β φ ω) :
    staticFreeEnergy μ b Λ β₀ ψ lam x y = -(1 / β₀) *
      Real.log ((∑' j, Real.exp (-(β₀ * ω j))) / ∑' i, Real.exp (-(β₀ * ω₀ i))) := by
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical Λ)
  have := hφ.nonempty_quarkPair hb hxy l
  rw [(pos_of_hasSum_exp (h.hasSum_exp_gaugeInvariant hφ₀)).2.2.tsum_eq,
    (pos_of_hasSum_exp (h.hasSum_exp_quarkPair hxy hφ)).2.2.tsum_eq, staticFreeEnergy]

omit [SecondCountableTopology G] [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- **The eigenvectors of `H` give the Gibbs state at every temperature.** -/
theorem IsPureThermal.exists_of_pos (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hc : 0 < c₀) (ha : ∀ e, 0 < a e) {β₁ : ℝ} (hβ₁ : 0 < β₁) :
    ∃ p' z', IsPureThermal hb Λ plaq a β β₁ ψ lam p' z' := by
  have hs := hb.summable_exp_electric hT ha hβ₁
  have hS := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le)
    (sum_exp_neg_eigenvalue_le (fun k ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (ha e).le (hb.ev_nonneg hc _)) hβ₁ hs h.thermal.orthonormal h.thermal.eigen)
  have hη : Nonempty η := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    exact one_ne_zero (h.thermal.hasSum.unique hasSum_empty)
  have hz := hS.tsum_pos (fun k ↦ (Real.exp_pos _).le) hη.some (Real.exp_pos _)
  refine ⟨fun k ↦ Real.exp (-(β₁ * lam k)) / ∑' k, Real.exp (-(β₁ * lam k)), _,
    ⟨h.thermal.orthonormal, h.thermal.eigen, hz, fun _ ↦ rfl, ?_⟩, h.complete⟩
  have h1 := hS.hasSum.div_const (∑' k, Real.exp (-(β₁ * lam k)))
  rwa [div_self hz.ne'] at h1

/-- **The free energy of static charges tends to the difference of the lowest energies** for
`T = 1/β₀ → 0` on a fixed finite lattice: `F(x, y) → E_{xy} - E_0`. -/
theorem IsPureThermal.tendsto_staticFreeEnergy [Nonempty n]
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) (hT : IsColourBasis T) (hc : 0 < c₀)
    (ha : ∀ e, 0 < a e) (hxy : x ≠ y) (l : Λ.Path x y)
    (hφ₀ : IsInvariantEigenbasis (noMatterBasis V) b Λ (noMatter V D) ev plaq a β φ₀ ω₀)
    (hφ : IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b Λ
      (quarkPair D x y) ev plaq a β φ ω) {E₀ Exy : ℝ} (hE₀ : IsLeast (Set.range ω₀) E₀)
    (hE : IsLeast (Set.range ω) Exy) :
    Tendsto (fun β₁ ↦ staticFreeEnergy μ b Λ β₁ ψ lam x y) atTop (𝓝 (Exy - E₀)) := by
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical Λ)
  have := hφ.nonempty_quarkPair hb hxy l
  have key : ∀ β₁, 0 < β₁ → (0 < ∑' i, Real.exp (-(β₁ * ω₀ i))) ∧
      (0 < ∑' j, Real.exp (-(β₁ * ω j))) ∧ staticFreeEnergy μ b Λ β₁ ψ lam x y = -(1 / β₁) *
        Real.log ((∑' j, Real.exp (-(β₁ * ω j))) / ∑' i, Real.exp (-(β₁ * ω₀ i))) :=
    fun β₁ hβ₁ ↦ by
      obtain ⟨p', z', h'⟩ := h.exists_of_pos hT hc ha hβ₁
      have h1 := pos_of_hasSum_exp (h'.hasSum_exp_gaugeInvariant hφ₀)
      have h2 := pos_of_hasSum_exp (h'.hasSum_exp_quarkPair hxy hφ)
      exact ⟨h1.2.2.tsum_eq ▸ h1.1, h2.2.2.tsum_eq ▸ h2.1, h'.staticFreeEnergy_eq hxy l hφ₀ hφ⟩
  obtain ⟨p', z', h'⟩ := h.exists_of_pos hT hc ha one_pos
  have h1 := (pos_of_hasSum_exp (h'.hasSum_exp_gaugeInvariant hφ₀)).2.2.summable
  have h2 := (pos_of_hasSum_exp (h'.hasSum_exp_quarkPair hxy hφ)).2.2.summable
  refine ((tendsto_log_tsum_exp h2 hE).sub (tendsto_log_tsum_exp h1 hE₀)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β₁ hβ₁
  obtain ⟨h3, h4, h5⟩ := key β₁ hβ₁
  rw [h5, Real.log_div h4.ne' h3.ne']
  ring

end Partition

end YangMills

end LGT

end
