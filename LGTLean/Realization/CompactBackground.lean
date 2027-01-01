/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.BackgroundExpansion
import LGTLean.Realization.CompactLatticeL2
import LGTLean.Realization.CompactLinkAlgebra

/-!
# States expanded in background gauge-field configurations, for a compact gauge group

Let `G` be a compact group with Haar measure `μ` of total mass one, `Λ` a finite lattice with links
`E`, and `H` a complex Hilbert space, the space of the matter. A state of the matter and the links
is `|Ψ⟩ = ∫ D𝒢 |𝒢⟩ |ψ(𝒢)⟩`, a square-integrable function `ψ` on the configurations `𝒢 ∈ G^E` with
values in `H`, that is a vector of `L²(G^E; H)` for the product `D𝒢 = ∏_e dμ(𝒢(e))` of the Haar
measures. This file proves, for an arbitrary square-integrable family `ψ`:

* the matter and the links form a gauge system of the library (`LGT.CompactGroup.matterSystem`);
  a gauge transformation `k` acts by `(Θ_k Ψ)(𝒢) = k Ψ(k⁻¹·𝒢)`, `k` acting on `H` by its matter
  part (`LGT.CompactGroup.matterSystem_gauge`);
* **`|Ψ⟩` is gauge invariant exactly when `k ψ(𝒢) = ψ(k·𝒢)` for every `k` and almost every `𝒢`**
  (`LGT.CompactGroup.toLp_mem_physical_iff`), and for every `𝒢` when `ψ` is continuous
  (`LGT.CompactGroup.toLp_mem_physical_iff_of_continuous`);
* **the expectation value of a Wilson loop is `∫ D𝒢 tr D(hol_C 𝒢) p(𝒢)`** with the probability
  density `p(𝒢) = ‖ψ(𝒢)‖² / ∫ D𝒢' ‖ψ(𝒢')‖²` of `LGTLean/Realization/FibreOperator.lean`
  (`LGT.CompactGroup.expect_wilsonLoop`), and the corresponding formula for mesons
  (`LGT.CompactGroup.expect_meson`). The electric operators are in
  `LGTLean/Realization/CompactElectric.lean`.

**Finite groups.** A finite group with the discrete topology is a compact group, and its Haar
measure is the normalized counting measure. The probability of a configuration is then the
`LGT.GroupElement.configProb` of `LGTLean/Realization/BackgroundExpansion.lean`
(`LGT.CompactGroup.densityMeasure_real_singleton_eq_configProb`), so the averages of this file are
the finite sums of that file. The algebraic statements there hold over any commutative ring and for
matter spaces without an inner product.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`: `psibig` (lines 63–70), `gaugetrans` (lines
75–94), `eigst` and the Wilson loops (lines 184–206), appendix `appc` (lines 388–416), appendix
`appe` (lines 525–550).

## Main definitions

* `LGT.CompactGroup.matterSystem` — the gauge system on `L²(G^E; H)`.
* `LGT.CompactGroup.mesonOp` — the meson operators.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

namespace CompactGroup

open GroupElement (gaugeAct)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {V E : Type*} [Fintype E] [DecidableEq E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)
  {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (Λ : Lattice V E) (emb : ∀ v, AM v →ₐ[ℂ] (H →L[ℂ] H))
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- The bounded operators of a normed space as linear maps, a homomorphism of algebras. -/
def coeEnd (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    (K →L[ℂ] K) →ₐ[ℂ] Module.End ℂ K where
  __ := ContinuousLinearMap.toLinearMapRingHom
  commutes' _ := rfl

@[simp]
theorem coeEnd_apply {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (A : K →L[ℂ] K) (v : K) :
    coeEnd K A v = A v :=
  rfl

/-- **The gauge system on `L²(G^E; H)`** for a compact gauge group: the operators of the vertex `v`
act in every fibre by the image of `AM v` in the bounded operators on `H`, and the operators of a
link are `LGT.CompactGroup.linkAlgebra`. Source: arXiv:1710.11013, lines 55–60 and 63–68. -/
def matterSystem :
    GaugeSystem Λ D (fun e ↦ linkAlgebra μ H e) AM
      (Module.End ℂ (Lp H 2 (Measure.pi fun _ : E ↦ μ))) where
  linkEmb e := (coeEnd _).comp (linkAlgebra μ H e).val
  matterEmb v := (coeEnd _).comp ((constOp _).comp (emb v))
  link e := matterLink μ H hD e
  matter := matter
  link_commute _ _ h a b := (commute_linkAlgebra μ H h a.property b.property).map (coeEnd _)
  matter_commute _ _ h a b := ((hemb h a b).map (constOp _)).map (coeEnd _)
  link_matter_commute _ _ a _ := (commute_linkAlgebra_constOp μ H a.property _).map (coeEnd _)

private theorem ae_sum_mul_apply {X κ : Type*} [MeasurableSpace X] {ν : Measure X} [Fintype κ]
    (Ψ : Lp H 2 ν) (A B : κ → Module.End ℂ (Lp H 2 ν)) (f f' : κ → X → ℂ)
    (hA : ∀ i Φ, A i Φ =ᵐ[ν] fun g ↦ f i g • Φ g) (hB : ∀ i, B i Ψ =ᵐ[ν] fun g ↦ f' i g • Ψ g) :
    (∑ i, A i * B i) Ψ =ᵐ[ν] fun g ↦ (∑ i, f i g * f' i g) • Ψ g := by
  rw [LinearMap.sum_apply]
  have h1 := eventually_countable_forall.mpr fun i ↦ hA i (B i Ψ)
  have h2 := eventually_countable_forall.mpr hB
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ (A i * B i) Ψ, h1, h2] with g h0 h1 h2
  rw [h0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply_eq_comp, h1, h2, smul_smul]

/-! ### Gauge transformations -/

/-- The matter part of a gauge transformation as a bounded operator. -/
def matterPartL [Fintype V] : (V → G) →* (H →L[ℂ] H) :=
  MonoidHom.noncommPiCoprod
    (fun v ↦ ((emb v : AM v →* (H →L[ℂ] H)).comp (Units.coeHom (AM v))).comp (matter v).charge)
    fun _ _ h _ _ ↦ hemb h _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The matter part of a gauge transformation at the single vertex `v`. -/
theorem matterPartL_mulSingle [Fintype V] [DecidableEq V] (v : V) (g : G) :
    matterPartL emb hemb matter (Pi.mulSingle v g) = emb v ((matter v).charge g) :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- It is the matter part `LGT.GaugeSystem.matterPart` of the general theory. -/
theorem coeEnd_matterPartL [Fintype V] (k : V → G) :
    coeEnd H (matterPartL emb hemb matter k) =
      GaugeSystem.matterPart (fun v ↦ (coeEnd H).comp (emb v))
        (fun _ _ h a b ↦ (hemb h a b).map (coeEnd H)) matter k := by
  classical
  have h : ((coeEnd H : (H →L[ℂ] H) →* Module.End ℂ H)).comp (matterPartL emb hemb matter) =
      GaugeSystem.matterPart (fun v ↦ (coeEnd H).comp (emb v))
        (fun _ _ h a b ↦ (hemb h a b).map (coeEnd H)) matter := by
    refine MonoidHom.pi_ext fun v g ↦ ?_
    rw [MonoidHom.comp_apply, matterPartL_mulSingle]
    exact (GaugeSystem.matterPart_mulSingle (fun v ↦ (coeEnd H).comp (emb v))
      (fun _ _ h a b ↦ (hemb h a b).map (coeEnd H)) matter v g).symm
  exact DFunLike.congr_fun h k

/-- The matter part of a gauge transformation acts in every fibre. -/
theorem matterSystem_gaugeMatter [Fintype V] (k : V → G) :
    (matterSystem μ hD Λ emb hemb matter).gaugeMatter k =
      coeEnd _ (constOp _ (matterPartL emb hemb matter k)) := by
  classical
  have h : (matterSystem μ hD Λ emb hemb matter).gaugeMatter =
      (((coeEnd _).comp (constOp (H := H) (Measure.pi fun _ : E ↦ μ)) :
        (H →L[ℂ] H) →* Module.End ℂ (Lp H 2 (Measure.pi fun _ : E ↦ μ)))).comp
          (matterPartL emb hemb matter) := by
    refine MonoidHom.pi_ext fun v g ↦ ?_
    have h1 : MonoidHom.pi (matterSystem μ hD Λ emb hemb matter).matterAct (Pi.mulSingle v g) =
        Pi.mulSingle v ((matter v).charge g) := by
      funext v'
      by_cases hv : v' = v
      · subst hv
        simp [matterSystem]
      · simp [matterSystem, hv]
    rw [GaugeSystem.gaugeMatter, MonoidHom.comp_apply, h1, MonoidHom.noncommPiCoprod_mulSingle,
      MonoidHom.comp_apply, matterPartL_mulSingle]
    rfl
  exact DFunLike.congr_fun h k

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [DecidableEq E] in
private theorem measurePreserving_shiftAll [MeasurableMul G] [μ.IsMulRightInvariant]
    (h : E → G × G) :
    MeasurePreserving (fun (g : E → G) e ↦ (h e).1⁻¹ * g e * (h e).2)
      (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ) :=
  measurePreserving_pi (fun _ : E ↦ μ) (fun _ : E ↦ μ) fun e ↦
    (measurePreserving_mul_right μ (h e).2).comp (measurePreserving_mul_left μ (h e).1⁻¹)

/-- The translations of all links together. -/
private def shiftAll (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (E → G × G) →* (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)) where
  toFun h := translateOp _ (measurePreserving_shiftAll μ h)
  map_one' := by
    rw [← translateOp_id]
    exact translateOp_congr (funext fun g ↦ by simp) _ _
  map_mul' h k := by
    rw [translateOp_mul]
    exact translateOp_congr (funext fun g ↦ funext fun e ↦ by simp [mul_assoc]) _ _

/-- The link part of a gauge transformation moves the configuration. -/
theorem matterSystem_gaugeLinks (k : V → G) :
    (matterSystem μ hD Λ emb hemb matter).gaugeLinks k =
      coeEnd _ (translateOp (gaugeAct (Λ := Λ) k⁻¹) (measurePreserving_gaugeAct μ Λ k⁻¹)) := by
  set S := matterSystem μ hD Λ emb hemb matter with hS
  have h : (MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise).comp
      (MonoidHom.pi fun e ↦ (S.link e).leftRight.comp (Pi.evalMonoidHom (fun _ : E ↦ G × G) e)) =
      (coeEnd (Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
        (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)) →*
          Module.End ℂ (Lp H 2 (Measure.pi fun _ : E ↦ μ))).comp (shiftAll μ H) := by
    refine MonoidHom.pi_ext fun e h ↦ ?_
    have h1 : (MonoidHom.pi fun e ↦ (S.link e).leftRight.comp
        (Pi.evalMonoidHom (fun _ : E ↦ G × G) e)) (Pi.mulSingle e h) =
        Pi.mulSingle e ((S.link e).leftRight h) := by
      funext e'
      by_cases he : e' = e
      · subst he
        simp
      · simp [he]
    rw [MonoidHom.comp_apply, h1, MonoidHom.noncommPiCoprod_mulSingle, MonoidHom.comp_apply]
    change coeEnd _ (linkShiftOp μ H e (h.1, 1) * linkShiftOp μ H e (1, h.2)) = coeEnd _ _
    rw [← map_mul]
    congr 1
    refine translateOp_congr (funext fun g ↦ funext fun e' ↦ ?_) _ _
    by_cases he : e' = e
    · subst he
      simp [linkShift]
    · simp [linkShift, he]
  have h2 := DFunLike.congr_fun h fun e ↦ (k (Λ.src e), k (Λ.dst e))
  refine Eq.trans h2 (congrArg (coeEnd _)
    (translateOp_congr (funext fun g ↦ funext fun e ↦ ?_) _ _))
  simp [gaugeAct]

/-- **A gauge transformation acts by `(Θ_k Ψ)(𝒢) = k Ψ(k⁻¹·𝒢)`.** Source: arXiv:1710.11013,
`gaugetrans`, lines 75–94. -/
theorem matterSystem_gauge [Fintype V] (k : V → G) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    ((matterSystem μ hD Λ emb hemb matter).gauge k).val Ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ matterPartL emb hemb matter k (Ψ (gaugeAct (Λ := Λ) k⁻¹ g)) := by
  rw [GaugeSystem.coe_gauge, (GaugeSystem.commute_gaugeLinks_gaugeMatter _ k k).eq,
    matterSystem_gaugeMatter, matterSystem_gaugeLinks, mul_apply_eq_comp, coeEnd_apply,
    coeEnd_apply]
  filter_upwards [coeFn_constOp (matterPartL emb hemb matter k) (translateOp (gaugeAct (Λ := Λ) k⁻¹)
    (measurePreserving_gaugeAct μ Λ k⁻¹) Ψ), coeFn_translateOp (gaugeAct (Λ := Λ) k⁻¹)
      (measurePreserving_gaugeAct μ Λ k⁻¹) Ψ] with g h1 h2
  rw [h1, h2]

/-- **Gauge invariance of `∫ D𝒢 |𝒢⟩ |ψ(𝒢)⟩`**: the state is in the gauge-invariant subspace exactly
when every gauge transformation `k` maps `|ψ(𝒢)⟩` to `|ψ(k·𝒢)⟩` for almost every `𝒢`. The source
proves the sufficiency. Source: arXiv:1710.11013, line 70 and appendix `appc`, lines 407–416. -/
theorem toLp_mem_physical_iff [Fintype V] {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    hψ.toLp ψ ∈ (matterSystem μ hD Λ emb hemb matter).physical ↔
      ∀ k, ∀ᵐ g ∂Measure.pi fun _ : E ↦ μ,
        matterPartL emb hemb matter k (ψ g) = ψ (gaugeAct (Λ := Λ) k g) := by
  rw [GaugeSystem.mem_physical_iff]
  refine forall_congr' fun k ↦ ?_
  have hk := (measurePreserving_gaugeAct μ Λ k).quasiMeasurePreserving
  have hk' := (measurePreserving_gaugeAct μ Λ k⁻¹).quasiMeasurePreserving
  have h1 : ((matterSystem μ hD Λ emb hemb matter).gauge k).val (hψ.toLp ψ)
      =ᵐ[Measure.pi fun _ : E ↦ μ]
        fun g ↦ matterPartL emb hemb matter k (ψ (gaugeAct (Λ := Λ) k⁻¹ g)) := by
    filter_upwards [matterSystem_gauge μ hD Λ emb hemb matter k (hψ.toLp ψ),
      hk'.ae_eq_comp hψ.coeFn_toLp] with g h1 h2
    rw [h1]
    exact congrArg _ h2
  constructor
  · intro h
    rw [h] at h1
    filter_upwards [hk.ae_eq_comp (h1.symm.trans hψ.coeFn_toLp)] with g hg
    simpa [GroupElement.gaugeAct_gaugeAct, GroupElement.gaugeAct_one] using hg
  · intro h
    refine Lp.ext (h1.trans (.trans ?_ hψ.coeFn_toLp.symm))
    filter_upwards [hk'.ae h] with g hg
    rw [hg, GroupElement.gaugeAct_gaugeAct, mul_inv_cancel, GroupElement.gaugeAct_one]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype E] [DecidableEq E] in
theorem continuous_gaugeAct (k : V → G) :
    Continuous (gaugeAct (Λ := Λ) k : (E → G) → E → G) :=
  continuous_pi fun e ↦ (continuous_const.mul (continuous_apply e)).mul continuous_const

/-- **Gauge invariance for a continuous family**: `k |ψ(𝒢)⟩ = |ψ(k·𝒢)⟩` for every `k` and every
configuration `𝒢`. -/
theorem toLp_mem_physical_iff_of_continuous [Fintype V] {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) (hc : Continuous ψ) :
    hψ.toLp ψ ∈ (matterSystem μ hD Λ emb hemb matter).physical ↔
      ∀ k g, matterPartL emb hemb matter k (ψ g) = ψ (gaugeAct (Λ := Λ) k g) := by
  rw [toLp_mem_physical_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← funext_iff]
  exact Continuous.ae_eq_iff_eq _ ((matterPartL emb hemb matter k).continuous.comp hc)
    (hc.comp (continuous_gaugeAct Λ k))

omit [IsTopologicalGroup G] [DecidableEq E] [μ.IsMulLeftInvariant] [Group G]
  [InnerProductSpace ℂ H] in
/-- **A continuous family is square integrable**, for a second countable group. -/
theorem memLp_of_continuous [SecondCountableTopology G] {ψ : (E → G) → H} (hc : Continuous ψ) :
    MemLp ψ 2 (Measure.pi fun _ : E ↦ μ) :=
  hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)

/-! ### Wilson lines -/

theorem matterSystem_linkFun (e : E) (φ : C(G, ℂ)) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    (matterSystem μ hD Λ emb hemb matter).linkEmb e (linkFunMem μ H e φ) Ψ
      =ᵐ[Measure.pi fun _ : E ↦ μ] fun g ↦ φ (g e) • Ψ g :=
  coeFn_linkFun μ H e φ Ψ

/-- **A Wilson line acts in every fibre as `D` of the holonomy.** Source: arXiv:1710.11013, `eigst`,
lines 184–189. -/
theorem wilsonLine_apply (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    ∀ {x y : V} (p : Λ.Path x y) (a b : n),
      (matterSystem μ hD Λ emb hemb matter).wilsonLine p a b Ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
        fun g ↦ D (p.holonomy g) a b • Ψ g
  | _, _, .nil _, a, b => by
    by_cases h : a = b
    · subst h
      simp [Lattice.Path.holonomy]
    · simp only [Lattice.Path.holonomy, map_one, Matrix.one_apply_ne h, zero_smul]
      rw [GaugeSystem.wilsonLine_nil, Matrix.one_apply_ne h]
      exact Lp.coeFn_zero H 2 _
  | _, _, .forward e p, a, b => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply]
    simp only [Lattice.Path.holonomy, map_mul, Matrix.mul_apply]
    exact ae_sum_mul_apply Ψ _ _ (fun c g ↦ D (g e) a c) (fun c g ↦ D (p.holonomy g) c b)
      (fun c Φ ↦ matterSystem_linkFun μ hD Λ emb hemb matter e (matrixCoeff D hD a c) Φ)
      fun c ↦ wilsonLine_apply Ψ p c b
  | _, _, .backward e p, a, b => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply]
    simp only [Lattice.Path.holonomy, map_mul, Matrix.mul_apply]
    exact ae_sum_mul_apply Ψ _ _ (fun c g ↦ D (g e)⁻¹ a c) (fun c g ↦ D (p.holonomy g) c b)
      (fun c Φ ↦ matterSystem_linkFun μ hD Λ emb hemb matter e
        ((matrixCoeff D hD a c).comp ⟨(·⁻¹), continuous_inv⟩) Φ)
      fun c ↦ wilsonLine_apply Ψ p c b

/-- **A Wilson loop multiplies by the character of the holonomy.** Source: arXiv:1710.11013, lines
191–200. -/
theorem wilsonLoop_apply {x : V} (p : Λ.Path x x) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    (matterSystem μ hD Λ emb hemb matter).wilsonLoop p Ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ (D (p.holonomy g)).trace • Ψ g := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, LinearMap.sum_apply]
  have h := eventually_countable_forall.mpr fun a ↦
    wilsonLine_apply μ hD Λ emb hemb matter Ψ p a a
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun a ↦
    (matterSystem μ hD Λ emb hemb matter).wilsonLine p a a Ψ, h] with g h0 h1
  rw [Matrix.trace, Finset.sum_smul]
  exact h0.trans (Finset.sum_congr rfl fun a _ ↦ h1 a)

/-- **The meson operator** `Σ_{ab} K_{ab} W_{ab}(p)` of bounded matter operators `K_{ab}` contracted
with the Wilson line of a path. With `K_{ab} = ψ†_a(x) ψ_b(y)` this is
`ψ†_a(x) (∏_p U)_{ab} ψ_b(y)`. Source: arXiv:1710.11013, appendix `appe`, lines 530–536. -/
def mesonOp {x y : V} (p : Λ.Path x y) (K : n → n → H →L[ℂ] H) :
    Module.End ℂ (Lp H 2 (Measure.pi fun _ : E ↦ μ)) :=
  ∑ a, ∑ b, coeEnd _ (constOp _ (K a b)) * (matterSystem μ hD Λ emb hemb matter).wilsonLine p a b

theorem mesonOp_apply {x y : V} (p : Λ.Path x y) (K : n → n → H →L[ℂ] H)
    (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    mesonOp μ hD Λ emb hemb matter p K Ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ (∑ a, ∑ b, D (p.holonomy g) a b • K a b) (Ψ g) := by
  have h1 := eventually_countable_forall.mpr fun q : n × n ↦
    wilsonLine_apply μ hD Λ emb hemb matter Ψ p q.1 q.2
  have h2 := eventually_countable_forall.mpr fun q : n × n ↦
    coeFn_constOp (K q.1 q.2) ((matterSystem μ hD Λ emb hemb matter).wilsonLine p q.1 q.2 Ψ)
  have h : mesonOp μ hD Λ emb hemb matter p K Ψ = ∑ q : n × n, constOp _ (K q.1 q.2)
      ((matterSystem μ hD Λ emb hemb matter).wilsonLine p q.1 q.2 Ψ) := by
    simp only [mesonOp, LinearMap.sum_apply, Fintype.sum_prod_type]
    rfl
  rw [h]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun q : n × n ↦ constOp _ (K q.1 q.2)
    ((matterSystem μ hD Λ emb hemb matter).wilsonLine p q.1 q.2 Ψ), h1, h2] with g h0 h1 h2
  rw [h0, Fintype.sum_prod_type, sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h2 (a, b), h1 (a, b), map_smul, smul_apply]

/-! ### Expectation values -/

/-- **The expectation value of a Wilson loop** is the average over `p` of the character of its
holonomy, `⟨W(C)⟩ = ∫ D𝒢 tr D(hol_C 𝒢) p(𝒢)`. Source: arXiv:1710.11013, lines 191–206. -/
theorem expect_wilsonLoop {x : V} (p : Λ.Path x x) {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    expect ((matterSystem μ hD Λ emb hemb matter).wilsonLoop p) (hψ.toLp ψ) =
      ∫ g, (D (p.holonomy g)).trace * (density (Measure.pi fun _ : E ↦ μ) ψ g : ℂ)
        ∂Measure.pi fun _ : E ↦ μ := by
  refine expect_of_diagonal hψ ?_
  filter_upwards [wilsonLoop_apply μ hD Λ emb hemb matter p (hψ.toLp ψ), hψ.coeFn_toLp] with g h1 h2
  rw [h1, h2]

/-- **The expectation value of a meson operator** `Σ_{ab} K_{ab} W_{ab}(p)` is the average over `p`
of `Σ_{ab} D_{ab}(hol_p 𝒢) ⟨ψ(𝒢)|K_{ab}|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`. Source: arXiv:1710.11013, appendix
`appe`, lines 530–550. -/
theorem expect_meson {x y : V} (p : Λ.Path x y) (K : n → n → H →L[ℂ] H) {ψ : (E → G) → H}
    (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    expect (mesonOp μ hD Λ emb hemb matter p K) (hψ.toLp ψ) =
      ∫ g, (∑ a, ∑ b, D (p.holonomy g) a b * (⟪ψ g, K a b (ψ g)⟫_ℂ / ⟪ψ g, ψ g⟫_ℂ)) *
        (density (Measure.pi fun _ : E ↦ μ) ψ g : ℂ) ∂Measure.pi fun _ : E ↦ μ := by
  rw [expect_of_fibre hψ (K := fun g ↦ ∑ a, ∑ b, D (p.holonomy g) a b • K a b)]
  · refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Finset.sum_div, mul_div_assoc]
  · filter_upwards [mesonOp_apply μ hD Λ emb hemb matter p K (hψ.toLp ψ), hψ.coeFn_toLp]
      with g h1 h2
    rw [h1, h2]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [DecidableEq E] in
/-- **The density `p` is gauge invariant** when the family is covariant and the matter part of the
gauge transformations is isometric. -/
theorem density_gaugeAct [Fintype V] {ψ : (E → G) → H} (k : V → G)
    (hψ : ∀ g, matterPartL emb hemb matter k (ψ g) = ψ (gaugeAct (Λ := Λ) k g))
    (hu : ∀ u, ‖matterPartL emb hemb matter k u‖ = ‖u‖) (g : E → G) :
    density (Measure.pi fun _ : E ↦ μ) ψ (gaugeAct (Λ := Λ) k g) =
      density (Measure.pi fun _ : E ↦ μ) ψ g :=
  density_congr (by rw [← hψ, hu])

/-! ### Finite groups -/

/-- **For a finite group the probability measure `p D𝒢` is the distribution `p(𝒢)` of the finite
theory**, `p(𝒢) = ‖ψ(𝒢)‖² / Σ_𝒢' ‖ψ(𝒢')‖²`. -/
theorem densityMeasure_real_singleton_eq_configProb [Fintype G] [MeasurableSingletonClass G]
    {κ : Type*} (b : Module.Basis κ ℂ H) (hb : ∀ u v, basisInner b u v = ⟪u, v⟫_ℂ)
    (ψ : (E → G) → H) (g : E → G) :
    (densityMeasure (Measure.pi fun _ : E ↦ μ) ψ).real {g} = GroupElement.configProb b ψ g := by
  classical
  have hc : ∀ x : G, μ.real {x} = μ.real {1} := fun x ↦ by
    have h := (measurePreserving_mul_left μ x).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet
    rw [Measure.real, ← h, Measure.real]
    congr 2
    ext y
    simp
  have hp : ∀ g : E → G, (Measure.pi fun _ : E ↦ μ).real {g} = μ.real {1} ^ Fintype.card E :=
    fun g ↦ by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      simp only [← Measure.real_def, hc, Finset.prod_const, Finset.card_univ]
  have h0 : μ.real {(1 : G)} ^ Fintype.card E ≠ 0 := fun h ↦ by
    have h1 : ∑ x : E → G, (Measure.pi fun _ : E ↦ μ).real {x} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    simp [hp, h] at h1
  have hn : ∀ u : H, (basisInner b u u).re = ‖u‖ ^ 2 := fun u ↦ by
    rw [hb]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) u)
  rw [densityMeasure_real_singleton, density, GroupElement.configProb, integral_fintype .of_finite,
    hp]
  simp only [hp, hn, smul_eq_mul, ← Finset.mul_sum]
  rw [div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ h0]

end CompactGroup

end LGT

end
