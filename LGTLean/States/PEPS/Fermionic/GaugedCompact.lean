/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactElectric
import LGTLean.Realization.FermionFockHilbert
import LGTLean.States.PEPS.Fermionic.GaussianProbability

/-!
# Gauged fermionic projected entangled pair states for a compact gauge group

The gauged state of Zohar and Cirac for a compact gauge group `G` with Haar measure `μ` of total
mass one:

`|Ψ⟩ = ∏_e ω(e) ∏_e 𝒰(e) ∏_x A(x) |Ω⟩ ⊗ |000⟩ = ∫ D𝒢 |𝒢⟩ |ψ(𝒢)⟩`,

where `𝒰(e)` acts on the virtual modes at the source of `e` by `𝒰_{𝒢(e)}(e)` and `|000⟩` is the
constant function `1` of the gauge field. It is a vector of `L²(G^E; Λ)`, with `Λ` the Fock space of
all modes, since `ψ(𝒢)` is a continuous function of the background field
(`LGT.FermionicPEPS.continuous_backgroundState`). This file proves

* the two expressions for `|Ψ⟩` agree (`LGT.FermionicPEPS.gaugedStateL2_eq`);
* `|Ψ⟩` is gauge invariant (`LGT.FermionicPEPS.gaugedStateL2_mem_physical`), and so is the state
  with the virtual modes projected onto their vacuum;
* `⟨W(C)⟩ = ∫ D𝒢 tr D(hol_C 𝒢) p(𝒢)` for a Wilson loop, with the probability density
  `p(𝒢) = ⟨ψ(𝒢)|ψ(𝒢)⟩ / ∫ D𝒢' ⟨ψ(𝒢')|ψ(𝒢')⟩`, and the corresponding averages for the meson and
  electric observables;
* `p` is nonnegative, has integral one and is gauge invariant;
* **for a Gaussian state** `p(𝒢) = √det((1 - Γ_in(𝒢) M_D)/2) / ∫ D𝒢' √det((1 - Γ_in(𝒢') M_D)/2)`
  (`LGT.FermionicPEPS.density_gaussian`).

The states `ψ(𝒢)` in a background field, their covariance and the determinants are those of
`LGTLean/States/PEPS/Fermionic/Defs.lean` and
`LGTLean/States/PEPS/Fermionic/GaussianProbability.lean`, which hold for an arbitrary group; the
integrals are those of `LGTLean/Realization/CompactBackground.lean`, for an arbitrary
square-integrable family. For a finite group the averages are the sums of
`LGTLean/States/PEPS/Fermionic/Gauged.lean`
(`LGT.FermionicPEPS.densityMeasure_real_singleton_eq_configProb`).

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`: `gaugedstate`, `psiG` (lines 159–182), the
expectation values (lines 184–206), appendices `appc` (lines 407–416), `appd` (lines 503–522) and
`appe` (lines 525–587); Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`,
`lemma:local` (lines 1411–1446), for `U(1)`; Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115,
`SU2PEPS.tex`, lines 886–974, for `SU(2)`.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock GroupElement
open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {m : Type*} [Fintype m] [DecidableEq m] {D : G →* Matrix m m ℂ}
  {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}

/-! ### Continuity of the states in a background field -/

/-- The transformation of the virtual modes at the sources of the links is continuous in the
matrices. -/
theorem continuous_modeAct_out (v : Fock (Mode n r s)) :
    Continuous fun M : ∀ e, Matrix (r e) (r e) ℂ ↦ modeAct (1, M, 1) v := by
  refine (continuous_secondQ_apply v).comp ?_
  change Continuous fun M : ∀ e, Matrix (r e) (r e) ℂ ↦
    fromBlocks (blockDiagonal' (1 : ∀ x, Matrix (n x) (n x) ℂ)) 0 0
      (fromBlocks (blockDiagonal' M) 0 0 (blockDiagonal' (1 : ∀ e, Matrix (s e) (s e) ℂ)))
  exact Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
    (Continuous.matrix_fromBlocks (Continuous.matrix_blockDiagonal' continuous_id)
      continuous_const continuous_const continuous_const)

/-- The gauging operators of different links commute. -/
theorem commute_gaugingOp {e e' : E} (h : e ≠ e') (a b : G) :
    Commute (gaugingOp (n := n) (s := s) Dout e a) (gaugingOp Dout e' b) :=
  Commute.map (f := modeAct) (Prod.commute_iff.mpr ⟨Commute.one_left _,
    Prod.commute_iff.mpr ⟨Pi.mulSingle_commute h _ _, Commute.one_left _⟩⟩)

variable [TopologicalSpace G] [IsTopologicalGroup G] (T : FermionicPEPS Λ Dm Dout Din)

theorem continuous_gaugingOps_apply (hDout : ∀ e, Continuous (Dout e))
    (v : Fock (Mode n r s)) : Continuous fun g : E → G ↦ gaugingOps Dout g v :=
  (continuous_modeAct_out v).comp
    (continuous_pi fun e ↦ (hDout e).comp (continuous_apply e).inv)

/-- **The state in a background field is a continuous function of the field.** -/
theorem continuous_backgroundState (hDout : ∀ e, Continuous (Dout e)) :
    Continuous T.backgroundState :=
  T.linkProduct.continuous_of_finiteDimensional.comp (continuous_gaugingOps_apply hDout _)

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ]

/-- The function `𝒢 ↦ ∏_e 𝒰_{𝒢(e)}(e) v` is bounded and measurable, for the product `σ`-algebra. -/
theorem memLp_gaugingOps_apply (hDout : ∀ e, Continuous (Dout e)) (v : Fock (Mode n r s))
    (q : ℝ≥0∞) :
    MemLp (fun g : E → G ↦ gaugingOps Dout g v) q (Measure.pi fun _ : E ↦ μ) := by
  have hF : Continuous fun z : (Σ e, r e × r e) → ℂ ↦
      modeAct (n := n) (s := s) (1, fun e ↦ of fun i j ↦ z ⟨e, i, j⟩, 1) v :=
    (continuous_modeAct_out v).comp (continuous_pi fun e ↦
      continuous_matrix fun i j ↦ continuous_apply (⟨e, i, j⟩ : Σ e, r e × r e))
  have hm : Measurable fun (g : E → G) (z : Σ e, r e × r e) ↦
      Dout z.1 (g z.1)⁻¹ z.2.1 z.2.2 :=
    Measurable.of_eval fun z : Σ e, r e × r e ↦ (((hDout z.1).comp continuous_inv).matrix_elem z.2.1
      z.2.2).measurable.comp (measurable_pi_apply z.1)
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_gaugingOps_apply hDout v).norm).bddAbove
  exact MemLp.of_bound (hF.stronglyMeasurable.comp_measurable hm).aestronglyMeasurable C
    (.of_forall fun g ↦ hC ⟨g, rfl⟩)

/-- The states in the background fields are square integrable. -/
theorem memLp_backgroundState (hDout : ∀ e, Continuous (Dout e)) (q : ℝ≥0∞) :
    MemLp T.backgroundState q (Measure.pi fun _ : E ↦ μ) :=
  (LinearMap.toContinuousLinearMap T.linkProduct).comp_memLp'
    (memLp_gaugingOps_apply μ hDout (T.vertexProduct 1) q)

theorem memLp_projectedState (hDout : ∀ e, Continuous (Dout e)) (q : ℝ≥0∞) :
    MemLp T.projectedState q (Measure.pi fun _ : E ↦ μ) := by
  let P : Module.End ℂ (Fock (Mode n r s)) := emptyProj virtualModes
  have h : MemLp (fun g ↦ LinearMap.toContinuousLinearMap P (T.backgroundState g)) q
      (Measure.pi fun _ : E ↦ μ) :=
    (LinearMap.toContinuousLinearMap P).comp_memLp' (T.memLp_backgroundState μ hDout q)
  exact h

/-! ### The gauge system -/

variable (n r s) in
/-- The observables of a vertex as bounded operators on the Fock space. -/
def vertexEmb (x : V) :
    vertexAlgebra n r s x →ₐ[ℂ] (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) :=
  (Module.End.toContinuousLinearMap (Fock (Mode n r s))).toAlgHom.comp (vertexAlgebra n r s x).val

theorem commute_vertexEmb ⦃x y : V⦄ (h : x ≠ y) (a : vertexAlgebra n r s x)
    (b : vertexAlgebra n r s y) : Commute (vertexEmb n r s x a) (vertexEmb n r s y b) :=
  (commute_vertexAlgebra h a b).map (Module.End.toContinuousLinearMap (Fock (Mode n r s)))

variable [μ.IsMulLeftInvariant] (hD : Continuous D)

variable (r s Λ Dm) in
/-- **The gauge system of the fermions and the gauge field for a compact gauge group**, on
`L²(G^E; Λ)`, with the fermions of the vertices as matter. Source: arXiv:1710.11013, lines
55–94. -/
abbrev compactSystem : GaugeSystem Λ D
    (fun e : E ↦ CompactGroup.linkAlgebra μ (Fock (Mode n r s)) e)
    (fun x ↦ vertexAlgebra n r s x)
    (Module.End ℂ (Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ))) :=
  CompactGroup.matterSystem μ hD Λ (vertexEmb n r s) commute_vertexEmb (vertexMatter r s D Dm)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The matter part of a gauge transformation is the transformation of the physical modes. -/
theorem matterPartL_apply (k : V → G) (v : Fock (Mode n r s)) :
    CompactGroup.matterPartL (vertexEmb n r s) commute_vertexEmb (vertexMatter r s D Dm) k v =
      matterAct Dm k v := by
  have h : (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Fock (Mode n r s)) :
      Module.End ℂ (Fock (Mode n r s)) →* _).comp (matterAct Dm) =
        CompactGroup.matterPartL (vertexEmb n r s) commute_vertexEmb (vertexMatter r s D Dm) := by
    refine MonoidHom.pi_ext fun x g ↦ ?_
    rw [CompactGroup.matterPartL_mulSingle]
    rfl
  rw [← h]
  rfl

/-! ### The gauged state -/

variable (hDout : ∀ e, Continuous (Dout e))

/-- **The gauged state** `|Ψ⟩ = ∫ D𝒢 |𝒢⟩ |ψ(𝒢)⟩`, a vector of `L²(G^E; Λ)`. Source:
arXiv:1710.11013, `psibig`, lines 63–68, and lines 172–178. -/
def gaugedStateL2 : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) :=
  (T.memLp_backgroundState μ hDout 2).toLp T.backgroundState

/-- **The gauged state is nonzero** as soon as one of the states `|ψ(𝒢)⟩` is. -/
theorem gaugedStateL2_ne_zero_iff :
    T.gaugedStateL2 μ hDout ≠ 0 ↔ ∃ g, T.backgroundState g ≠ 0 := by
  have h := (T.memLp_backgroundState μ hDout 2).coeFn_toLp
  rw [← not_forall_not, Ne, not_congr (?_ : _ ↔ ∀ g, T.backgroundState g = 0)]
  · simp only [not_not]
  · rw [← funext_iff (g := fun _ ↦ 0), Lp.eq_zero_iff_ae_eq_zero,
      ← Continuous.ae_eq_iff_eq (Measure.pi fun _ : E ↦ μ) (T.continuous_backgroundState hDout)
        continuous_const]
    exact ⟨h.symm.trans, h.trans⟩

/-- **The gauged state is gauge invariant.** Source: arXiv:1710.11013, line 171 and appendix
`appc`, lines 407–416. -/
theorem gaugedStateL2_mem_physical :
    T.gaugedStateL2 μ hDout ∈ (compactSystem r s Λ Dm μ hD).physical :=
  (CompactGroup.toLp_mem_physical_iff μ hD Λ _ _ _ _).mpr fun k ↦ .of_forall fun g ↦ by
    rw [matterPartL_apply, T.matterAct_backgroundState]

/-- **The state with the virtual modes projected onto their vacuum is gauge invariant.** Source:
arXiv:1507.08837, Statement `lemma:local`, lines 1411–1446, for `U(1)`; arXiv:1607.08115, lines
940–974, for `SU(2)`. -/
theorem toLp_projectedState_mem_physical :
    (T.memLp_projectedState μ hDout 2).toLp T.projectedState ∈
      (compactSystem r s Λ Dm μ hD).physical :=
  (CompactGroup.toLp_mem_physical_iff μ hD Λ _ _ _ _).mpr fun k ↦ .of_forall fun g ↦ by
    rw [matterPartL_apply, T.matterAct_projectedState]

/-! ### The gauged state as a product of operators -/

variable (Dout) in
omit [μ.IsMulLeftInvariant] in
/-- The gauging operator of one link is a bounded measurable function of the gauge field. -/
theorem memLp_gaugingOp (hDout : ∀ e, Continuous (Dout e)) (e : E) :
    MemLp (fun g : E → G ↦ LinearMap.toContinuousLinearMap
      (gaugingOp (n := n) (s := s) Dout e (g e))) ∞ (Measure.pi fun _ : E ↦ μ) := by
  let F : G → Fock (Mode n r s) →L[ℂ] Fock (Mode n r s) := fun h ↦
    LinearMap.toContinuousLinearMap (gaugingOp (n := n) (s := s) Dout e h)
  have hF : Continuous F := continuous_clm_apply.mpr fun v ↦
    (continuous_modeAct_out v).comp ((continuous_mulSingle e).comp ((hDout e).comp continuous_inv))
  have := FiniteDimensional.proper ℂ (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s))
  obtain ⟨C, hC⟩ := (isCompact_range hF.norm).bddAbove
  exact MemLp.of_bound (hF.stronglyMeasurable.comp_measurable
    (measurable_pi_apply e)).aestronglyMeasurable C (.of_forall fun g ↦ hC ⟨g e, rfl⟩)

variable (n s) in
/-- **The entangling operator `𝒰(e) = ∫ dg 𝒰_g(e) ⊗ |g⟩⟨g|`** of the virtual modes at the source of
`e` and the gauge field on `e`: `(𝒰(e) Ψ)(𝒢) = 𝒰_{𝒢(e)}(e) Ψ(𝒢)`. Source: arXiv:1710.11013,
line 163 and lines 356–359. -/
def entanglerL2 (e : E) :
    Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ]
      Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) :=
  fibreOp _ (memLp_gaugingOp Dout μ hDout e)

omit [μ.IsMulLeftInvariant] in
theorem commute_entanglerL2 {e e' : E} (h : e ≠ e') :
    Commute (entanglerL2 n s μ hDout e) (entanglerL2 n s μ hDout e') :=
  commute_fibreOp _ _ fun g ↦
    (commute_gaugingOp h (g e) (g e')).map (Module.End.toContinuousLinearMap (Fock (Mode n r s)))

variable (n s) in
/-- The product of the entangling operators of all links. -/
def entanglersL2 : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ]
    Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) :=
  Finset.univ.noncommProd (entanglerL2 n s μ hDout) fun _ _ _ _ h ↦ commute_entanglerL2 μ hDout h

omit [μ.IsMulLeftInvariant] in
theorem coeFn_entanglersL2 (Ψ : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ)) :
    entanglersL2 n s μ hDout Ψ =ᵐ[Measure.pi fun _ : E ↦ μ] fun g ↦ gaugingOps Dout g (Ψ g) := by
  have key : ∀ (t : Finset E) (h1 : (t : Set E).Pairwise fun e e' ↦
        Commute (entanglerL2 n s μ hDout e) (entanglerL2 n s μ hDout e'))
      (h2 : ∀ g : E → G, (t : Set E).Pairwise fun e e' ↦
        Commute (gaugingOp (n := n) (s := s) Dout e (g e)) (gaugingOp Dout e' (g e'))),
      t.noncommProd (entanglerL2 n s μ hDout) h1 Ψ =ᵐ[Measure.pi fun _ : E ↦ μ] fun g ↦
        t.noncommProd (fun e ↦ gaugingOp (n := n) (s := s) Dout e (g e)) (h2 g) (Ψ g) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro h1 h2
      simp only [Finset.noncommProd_empty]
      exact .of_forall fun g ↦ rfl
    | insert a t ha ih =>
      intro h1 h2
      have h1' := h1.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      have h2' := fun g ↦ (h2 g).mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
      filter_upwards [ih h1' h2', coeFn_fibreOp _ (memLp_gaugingOp Dout μ hDout a)
        (t.noncommProd (entanglerL2 n s μ hDout) h1' Ψ)] with g h3 h4
      rw [Finset.noncommProd_insert_of_notMem t a _ h1 ha,
        Finset.noncommProd_insert_of_notMem t a _ (h2 g) ha, mul_apply_eq_comp, mul_apply_eq_comp,
        ← h3]
      exact h4
  refine (key Finset.univ _ fun g e _ e' _ h ↦ commute_gaugingOp h (g e) (g e')).trans
    (.of_forall fun g ↦ ?_)
  exact LinearMap.congr_fun (gaugingOps_eq_noncommProd Dout g _) (Ψ g)

omit [μ.IsMulLeftInvariant] in
/-- **The construction of the gauged state**:
`|Ψ⟩ = ∏_e ω(e) ∏_e 𝒰(e) ∏_x A(x) |Ω⟩ ⊗ |000⟩`, with `|000⟩` the constant function `1` of the gauge
field. Source: arXiv:1710.11013, `gaugedstate`, lines 159–178. -/
theorem gaugedStateL2_eq :
    T.gaugedStateL2 μ hDout =
      constOp (Measure.pi fun _ : E ↦ μ) (LinearMap.toContinuousLinearMap T.linkProduct)
        (entanglersL2 n s μ hDout
          (constOp (Measure.pi fun _ : E ↦ μ) (LinearMap.toContinuousLinearMap T.vertexProduct)
            ((memLp_const (1 : Fock (Mode n r s))).toLp fun _ ↦ 1))) := by
  refine Lp.ext ?_
  let one : Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) := (memLp_const 1).toLp fun _ ↦ 1
  filter_upwards [(T.memLp_backgroundState μ hDout 2).coeFn_toLp,
    coeFn_constOp (LinearMap.toContinuousLinearMap T.linkProduct) (entanglersL2 n s μ hDout
      (constOp (Measure.pi fun _ : E ↦ μ) (LinearMap.toContinuousLinearMap T.vertexProduct) one)),
    coeFn_entanglersL2 μ hDout
      (constOp (Measure.pi fun _ : E ↦ μ) (LinearMap.toContinuousLinearMap T.vertexProduct) one),
    coeFn_constOp (LinearMap.toContinuousLinearMap T.vertexProduct) one,
    (memLp_const (μ := Measure.pi fun _ : E ↦ μ) (p := 2) (1 : Fock (Mode n r s))).coeFn_toLp]
    with g h1 h2 h3 h4 h5
  rw [gaugedStateL2, h1, h2, h3, h4, h5]
  rfl

/-! ### Expectation values -/

include hDout in
/-- **The density `p` of the gauged state has integral one**, if one of the states `|ψ(𝒢)⟩` is
nonzero; it is nonnegative by `ManyBody.FibreL2.density_nonneg`. Source: arXiv:1710.11013, lines
201–206. -/
theorem integral_density_backgroundState (h : ∃ g, T.backgroundState g ≠ 0) :
    ∫ g, density (Measure.pi fun _ : E ↦ μ) T.backgroundState g ∂(Measure.pi fun _ : E ↦ μ) = 1 :=
  integral_density (T.memLp_backgroundState μ hDout 2)
    ((T.gaugedStateL2_ne_zero_iff μ hDout).mpr h)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
/-- **The density `p` is gauge invariant** for unitary representations of the physical modes. -/
theorem density_gaugeAct (hDm : ∀ x g, Dm x g ∈ unitaryGroup (n x) ℂ) (k : V → G) (g : E → G) :
    density (Measure.pi fun _ : E ↦ μ) T.backgroundState (gaugeAct (Λ := Λ) k g) =
      density (Measure.pi fun _ : E ↦ μ) T.backgroundState g :=
  density_congr (by
    rw [← T.matterAct_backgroundState]
    exact norm_apply_eq_of_fockInner (fockInner_matterAct hDm k) _)

/-- **Wilson loops**: `⟨W(C)⟩ = ∫ D𝒢 tr D(hol_C 𝒢) p(𝒢)`. Source: arXiv:1710.11013, lines
190–204. -/
theorem expect_wilsonLoop {x : V} (p : Λ.Path x x) :
    expect ((compactSystem r s Λ Dm μ hD).wilsonLoop p) (T.gaugedStateL2 μ hDout) =
      ∫ g, (D (p.holonomy g)).trace *
        (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ) ∂Measure.pi fun _ : E ↦ μ :=
  CompactGroup.expect_wilsonLoop μ hD Λ _ _ _ p _

/-- **Mesons**: the operator `Σ_{ac} ψ†_{α(a)}(x) W_{ac}(p) ψ_{β(c)}(y)` along a path `p` from `x`
to `y` has the expectation value
`∫ D𝒢 Σ_{ac} D_{ac}(hol_p 𝒢) ⟨ψ(𝒢)|ψ†_{α(a)}(x) ψ_{β(c)}(y)|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩ p(𝒢)`. Source:
arXiv:1710.11013, appendix `appe`, lines 531–550. -/
theorem expect_meson {x y : V} (p : Λ.Path x y) (α : m → n x) (β : m → n y) :
    expect (CompactGroup.mesonOp μ hD Λ (vertexEmb n r s) commute_vertexEmb
        (vertexMatter r s D Dm) p fun a c ↦ LinearMap.toContinuousLinearMap
          (cdag (Sum.inl ⟨x, α a⟩ : Mode n r s) * FermionFock.c (Sum.inl ⟨y, β c⟩ : Mode n r s)))
        (T.gaugedStateL2 μ hDout) =
      ∫ g, (∑ a, ∑ c, D (p.holonomy g) a c *
        (fockInner _ (T.backgroundState g)
            (cdag (Sum.inl ⟨x, α a⟩) (FermionFock.c (Sum.inl ⟨y, β c⟩) (T.backgroundState g))) /
          fockInner _ (T.backgroundState g) (T.backgroundState g))) *
        (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ) ∂Measure.pi fun _ : E ↦ μ :=
  CompactGroup.expect_meson μ hD Λ _ _ _ p _ _

/-- **Electric observables**: `∫ c(h) Θᴸ_h dμ(h)` on the link `e` has the expectation value
`∫ D𝒢 ∫ c(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ dμ(h) / ⟨ψ(𝒢)|ψ(𝒢)⟩ p(𝒢)`. Source: arXiv:1710.11013,
appendix `appe`, lines 552–587. -/
theorem expect_electric [SecondCountableTopology G] (e : E) {z : G → ℂ} (hz : Integrable z μ) :
    expect ((compactSystem r s Λ Dm μ hD).linkEmb e
        (CompactGroup.electricOp μ (Fock (Mode n r s)) e z hz)) (T.gaugedStateL2 μ hDout) =
      ∫ g, (∫ h, z h * fockInner _ (T.backgroundState (Function.update g e (h * g e)))
          (T.backgroundState g) ∂μ) /
        fockInner _ (T.backgroundState g) (T.backgroundState g) *
          (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ)
            ∂Measure.pi fun _ : E ↦ μ :=
  CompactGroup.expect_electric μ hD Λ _ _ _ e hz _

/-- **For a finite group the averages are those of the finite theory**: the measure `p D𝒢` of a
configuration is `LGT.GroupElement.configProb`. -/
theorem densityMeasure_real_singleton_eq_configProb [Fintype G] [MeasurableSingletonClass G]
    [LinearOrder (Mode n r s)] (g : E → G) :
    (densityMeasure (Measure.pi fun _ : E ↦ μ) T.backgroundState).real {g} =
      configProb (basis (Mode n r s)) T.backgroundState g :=
  CompactGroup.densityMeasure_real_singleton_eq_configProb μ _
    (fun u v ↦ by rw [inner_eq_fockInner, fockInner_eq_basisInner]) _ g

/-! ### Gaussian states -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
/-- **The probability density of a background field for a Gaussian state**: for unitary
representations of a compact group,
`p(𝒢) = √det((1 - Γ_in(𝒢) M_D)/2) / ∫ D𝒢' √det((1 - Γ_in(𝒢') M_D)/2)`. Source: arXiv:1710.11013,
lines 198–206 and appendix `appd`, lines 503–522. -/
theorem density_gaussian
    {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
    {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
    {hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
      (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ}
    {hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
      B e - (B e)ᵀ}
    (hout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (g : E → G) :
    density (Measure.pi fun _ : E ↦ μ) (gaussian T B hT hB).backgroundState g =
      overlapWeight Λ T B Dout g / ∫ g', overlapWeight Λ T B Dout g' ∂Measure.pi fun _ : E ↦ μ := by
  have h : ∀ g, ‖(gaussian T B hT hB).backgroundState g‖ ^ 2 =
      ‖vertexState Λ T‖ ^ 2 * (‖bondState B‖ ^ 2) ^ 2 * overlapWeight Λ T B Dout g := fun g ↦ by
    have h1 := fockInner_gaussian_backgroundState_of_unitary (hT := hT) (hB := hB) hout g
    simp only [← coe_norm_sq_eq_fockInner] at h1
    exact_mod_cast h1
  have h0 : ‖vertexState Λ T‖ ^ 2 * (‖bondState B‖ ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr isGaussian_vertexState.ne_zero))
      (pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr isGaussian_bondState.ne_zero)))
  simp only [density, h, integral_const_mul]
  exact mul_div_mul_left _ _ h0

end FermionicPEPS

end LGT

end
