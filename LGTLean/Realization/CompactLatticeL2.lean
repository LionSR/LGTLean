/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactFourier
import LGTLean.Realization.GroupElementGauge
import LGTLean.Realization.ProductL2
import LGTLean.Realization.RepresentationBasisSpinNetwork
import QICLean.Algebra.Module.CommonFixedSubmodule

/-!
# The pure gauge theory of a compact group on `L²(G^E)`

Let `G` be a compact group with Haar measure `μ` of total mass one and `Λ` a finite lattice with
vertices `V` and links `E`, loops and multiple links allowed. In the group element basis the wave
functions of the pure gauge theory are the square-integrable functions `f(U)` of the configurations
`U = (U_e)_{e ∈ E} ∈ G^E` for the product measure `⊗_e μ` (arXiv:1409.3085v2, lines 76–101, on
every link). This file relates this space to the representation basis on all links.

* **The representation states of all links**, `U ↦ ∏_e √(dim j_e) D^{j_e}_{m_e n_e}(U_e)`, one for
  every labelling `j : E → ι` of the links by irreducible representations and all indices
  `(m_e, n_e)`, form a Hilbert basis of `L²(G^E)`
  (`LGT.CompactGroup.IrrepFamily.labelHilbertBasis`), as products of the Peter–Weyl bases of the
  links.
* **The gauge group `V → G` acts by unitary operators**
  `(Θ_k f)(U) = f(k(src e)⁻¹ U_e k(dst e))` (`LGT.CompactGroup.gaugeL2`), that is, `Θ_k` moves the
  configuration `U` to `U_e ↦ k(src e) U_e k(dst e)⁻¹`; on products of functions of the links it is
  the left translation by `k(src e)` and the right translation by `k(dst e)` on every link
  (`LGT.CompactGroup.gaugeL2_piProd`), the transformation `gaugetr` of arXiv:1409.3085v2, lines
  356–362. The **gauge-invariant functions**, `f(k · U) = f(U)` for almost every `U` and every `k`,
  form a closed subspace (`LGT.CompactGroup.gaugeInvariantL2`).
* **The finitely supported wave functions of the representation basis**, the state space
  `LGT.RepBasis.PureSpace` of `LGTLean/Realization/RepresentationBasisSpinNetwork.lean`, are mapped
  isometrically (`LGT.CompactGroup.IrrepFamily.inner_latticeL2`) onto a dense subspace of
  `L²(G^E)` (`LGT.CompactGroup.IrrepFamily.denseRange_latticeL2`), and the gauge transformations to
  the gauge transformations (`LGT.CompactGroup.IrrepFamily.latticeL2_gauge`).
* **The gauge-invariant functions are the closure of the gauge-invariant wave functions of the
  representation basis**
  (`LGT.CompactGroup.IrrepFamily.topologicalClosure_map_physical`), and a wave function of the
  representation basis is gauge invariant exactly when its image is
  (`LGT.CompactGroup.IrrepFamily.latticeL2_mem_gaugeInvariantL2_iff`).

The last statement is not formal: a dense subspace need not have a dense intersection with the
invariants. Here the wave functions of one labelling form a finite-dimensional invariant subspace.
The orthogonal projection onto an invariant subspace commutes with the unitary operators, so it
maps an invariant function to an invariant function of that labelling, and an invariant function
orthogonal to all invariant wave functions of all labellings has all projections zero
(`LGT.CompactGroup.commonFixedSubmodule_eq_topologicalClosure_iSup`). No average over the gauge
group is needed.

The measure is the product measure on the product `σ`-algebra, so that no countability of `G` is
assumed; for a second countable group, for instance a compact Lie group, it is the Haar measure of
`G^E` on its Borel sets.

## Sources

E. Zohar, M. Burrello, arXiv:1409.3085v2: the two bases of the link space (lines 76–101), the
left and right actions (lines 103–110), the gauge transformation `gaugetr` and the physical states
(lines 356–370). The source states the bases on one link and does not discuss convergence; the
statements on `L²(G^E)` are not stated there.

The statements on fixed vectors of unitary representations mention no gauge theory and move to
QICLean with the Peter–Weyl theorem.

## Main definitions

* `LGT.CompactGroup.gaugeL2` — the unitary representation of the gauge group on `L²(G^E)`.
* `LGT.CompactGroup.gaugeInvariantL2` — the closed subspace of gauge-invariant functions.
* `LGT.CompactGroup.IrrepFamily.labelState` — the representation states of all links in `L²(G^E)`.
* `LGT.CompactGroup.IrrepFamily.labelHilbertBasis` — the Hilbert basis they form.
* `LGT.CompactGroup.IrrepFamily.latticeL2` — the finitely supported wave functions of the
  representation basis as functions on `G^E`.
-/

open Matrix MeasureTheory ManyBody
open scoped ENNReal InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace CompactGroup

/-! ### Fixed vectors of a unitary representation -/

section Fixed

variable {K H : Type*} [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (θ : K →* (H ≃ₗᵢ[ℂ] H))

/-- The common fixed vectors of a family of unitary operators form a closed subspace. -/
theorem isClosed_commonFixedSubmodule :
    IsClosed (LinearMap.commonFixedSubmodule fun k ↦ (θ k).toLinearEquiv.toLinearMap :
      Set H) := by
  have h : (LinearMap.commonFixedSubmodule fun k ↦ (θ k).toLinearEquiv.toLinearMap : Set H) =
      ⋂ k, {f | θ k f = f} := by
    ext f
    simp
  rw [h]
  exact isClosed_iInter fun k ↦ isClosed_eq (θ k).continuous continuous_id

/-- **The orthogonal projection onto an invariant subspace of a unitary representation maps fixed
vectors to fixed vectors.** -/
theorem apply_starProjection_eq_self (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    (hW : ∀ k, ∀ w ∈ W, θ k w ∈ W) {f : H} (hf : ∀ k, θ k f = f) (k : K) :
    θ k (W.starProjection f) = W.starProjection f := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW k _ (W.starProjection_apply_mem f)) fun w hw ↦ ?_).symm
  have h : w = θ k (θ k⁻¹ w) := by
    change w = (θ k * θ k⁻¹) w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h' : f - θ k (W.starProjection f) = θ k (f - W.starProjection f) := by
    rw [map_sub, hf k]
  rw [h, h', LinearIsometryEquiv.inner_map_map, W.starProjection_inner_eq_zero _ _ (hW _ _ hw)]

/-- **The fixed vectors of a unitary representation are the closure of the span of the fixed
vectors in finite-dimensional invariant subspaces**, for any family of finite-dimensional invariant
subspaces `W_i` that together span a dense subspace. -/
theorem commonFixedSubmodule_eq_topologicalClosure_iSup [CompleteSpace H] {κ : Type*}
    (W : κ → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (W i)]
    (hW : ∀ i k, ∀ w ∈ W i, θ k w ∈ W i) (hdense : (⨆ i, W i)ᗮ = ⊥) :
    LinearMap.commonFixedSubmodule (fun k ↦ (θ k).toLinearEquiv.toLinearMap) =
      (⨆ i, W i ⊓ LinearMap.commonFixedSubmodule
        fun k ↦ (θ k).toLinearEquiv.toLinearMap).topologicalClosure := by
  set I := LinearMap.commonFixedSubmodule fun k ↦ (θ k).toLinearEquiv.toLinearMap with hI
  have hle : (⨆ i, W i ⊓ I).topologicalClosure ≤ I :=
    Submodule.topologicalClosure_minimal _ (iSup_le fun _ ↦ inf_le_right)
      (isClosed_commonFixedSubmodule θ)
  have hbot : (⨆ i, W i ⊓ I).topologicalClosureᗮ ⊓ I = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
    rw [Submodule.orthogonal_closure] at hf
    obtain ⟨hf1, hf2⟩ := hf
    have hfix : ∀ k, θ k f = f := LinearMap.mem_commonFixedSubmodule_iff.1 hf2
    rw [← Submodule.mem_bot ℂ, ← hdense, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro i
    have hp : (W i).starProjection f ∈ W i ⊓ I :=
      ⟨(W i).starProjection_apply_mem f, LinearMap.mem_commonFixedSubmodule_iff.2
        (apply_starProjection_eq_self θ (W i) (hW i) hfix)⟩
    have h0 := (Submodule.mem_orthogonal _ _).1 hf1 _ (Submodule.mem_iSup_of_mem i hp)
    rw [Submodule.inner_starProjection_left_eq_right,
      ← (W i).starProjection_eq_self_iff.2 hp.1, ← Submodule.inner_starProjection_left_eq_right,
      inner_self_eq_zero] at h0
    exact (W i).starProjection_apply_eq_zero_iff.1 h0
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  rw [hbot, sup_bot_eq] at h
  exact h.symm

end Fixed

/-! ### The gauge group on `L²(G^E)` -/

section Gauge

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {V E : Type*} [Fintype E]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (Λ : Lattice V E)

/-- The gauge transformations of the configurations of group elements preserve the product of the
Haar measures. -/
theorem measurePreserving_gaugeAct (k : V → G) :
    MeasurePreserving (GroupElement.gaugeAct (Λ := Λ) k) (Measure.pi fun _ : E ↦ μ)
      (Measure.pi fun _ : E ↦ μ) :=
  measurePreserving_pi (fun _ : E ↦ μ) (fun _ : E ↦ μ) fun e ↦
    (measurePreserving_mul_right μ (k (Λ.dst e))⁻¹).comp
      (measurePreserving_mul_left μ (k (Λ.src e)))

/-- The gauge transformation `(Θ_k f)(U) = f(k⁻¹ · U)` of `L²(G^E)`, as a linear isometry. -/
def gaugeTranslate (k : V → G) :
    Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (GroupElement.gaugeAct (Λ := Λ) k⁻¹)
    (measurePreserving_gaugeAct μ Λ k⁻¹)

theorem gaugeTranslate_one (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    gaugeTranslate μ Λ 1 f = f := by
  change Lp.compMeasurePreserving _ _ f = f
  rw [compMeasurePreserving_congr (ψ := id)
    (by rw [inv_one]; exact funext GroupElement.gaugeAct_one) _ (MeasurePreserving.id _),
    Lp.compMeasurePreserving_id_apply]

theorem gaugeTranslate_mul (k k' : V → G) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    gaugeTranslate μ Λ (k * k') f = gaugeTranslate μ Λ k (gaugeTranslate μ Λ k' f) := by
  change Lp.compMeasurePreserving _ _ f =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr
    (funext fun U ↦ by
      rw [_root_.mul_inv_rev, Function.comp_apply, GroupElement.gaugeAct_gaugeAct]) _ _ f

/-- **The gauge group on `L²(G^E)`**: the unitary representation
`(Θ_k f)(U) = f(k⁻¹ · U)`, `(k⁻¹ · U)_e = k(src e)⁻¹ U_e k(dst e)`, of the group `V → G` of gauge
transformations; the transformation `gaugetr` of arXiv:1409.3085v2, lines 356–362, in the group
element basis. -/
def gaugeL2 : (V → G) →*
    (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) where
  toFun k :=
    { (gaugeTranslate μ Λ k).toLinearMap with
      invFun := gaugeTranslate μ Λ k⁻¹
      left_inv f := by
        change gaugeTranslate μ Λ k⁻¹ (gaugeTranslate μ Λ k f) = f
        rw [← gaugeTranslate_mul, inv_mul_cancel, gaugeTranslate_one]
      right_inv f := by
        change gaugeTranslate μ Λ k (gaugeTranslate μ Λ k⁻¹ f) = f
        rw [← gaugeTranslate_mul, mul_inv_cancel, gaugeTranslate_one]
      norm_map' := (gaugeTranslate μ Λ k).norm_map }
  map_one' := LinearIsometryEquiv.ext (gaugeTranslate_one μ Λ)
  map_mul' k k' := LinearIsometryEquiv.ext (gaugeTranslate_mul μ Λ k k')

/-- `(Θ_k f)(U) = f(k⁻¹ · U)` for almost every configuration `U`, with
`(k⁻¹ · U)_e = k(src e)⁻¹ U_e k(dst e)`. -/
theorem coeFn_gaugeL2 (k : V → G) (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    gaugeL2 μ Λ k f =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun U ↦ f fun e ↦ (k (Λ.src e))⁻¹ * U e * k (Λ.dst e) := by
  refine (Lp.coeFn_compMeasurePreserving f (measurePreserving_gaugeAct μ Λ k⁻¹)).trans
    (.of_forall fun U ↦ ?_)
  rw [Function.comp_apply]
  congr 1
  funext e
  rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]

/-- **The gauge-invariant functions in `L²(G^E)`**: the functions fixed by every gauge
transformation, the physical states `Θ_g |phys⟩ = |phys⟩` of arXiv:1409.3085v2, lines 367–370,
in the group element basis of a compact group. -/
def gaugeInvariantL2 : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  LinearMap.commonFixedSubmodule fun k ↦ (gaugeL2 μ Λ k).toLinearEquiv.toLinearMap

theorem mem_gaugeInvariantL2_iff (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    f ∈ gaugeInvariantL2 μ Λ ↔ ∀ k, gaugeL2 μ Λ k f = f :=
  LinearMap.mem_commonFixedSubmodule_iff

/-- **A square-integrable function is gauge invariant exactly when, for every gauge transformation
`k`, `f(k · U) = f(U)` for almost every configuration `U`**, with
`(k · U)_e = k(src e) U_e k(dst e)⁻¹`. -/
theorem mem_gaugeInvariantL2_iff_ae (f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    f ∈ gaugeInvariantL2 μ Λ ↔ ∀ k : V → G, ∀ᵐ U ∂Measure.pi fun _ : E ↦ μ,
      f (fun e ↦ k (Λ.src e) * U e * (k (Λ.dst e))⁻¹) = f U := by
  rw [mem_gaugeInvariantL2_iff]
  constructor
  · intro h k
    have h1 := coeFn_gaugeL2 μ Λ k⁻¹ f
    rw [h k⁻¹] at h1
    filter_upwards [h1] with U hU
    rw [hU]
    simp
  · intro h k
    refine Lp.ext ?_
    filter_upwards [coeFn_gaugeL2 μ Λ k f, h k⁻¹] with U h1 h2
    rw [h1, ← h2]
    simp

/-- The gauge-invariant functions form a closed subspace. -/
theorem isClosed_gaugeInvariantL2 :
    IsClosed (gaugeInvariantL2 μ Λ : Set (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))) :=
  isClosed_commonFixedSubmodule (gaugeL2 μ Λ)

/-- The gauge-invariant functions form a Hilbert space. -/
instance : CompleteSpace (gaugeInvariantL2 μ Λ) :=
  (isClosed_gaugeInvariantL2 μ Λ).completeSpace_coe

end Gauge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {V E : Type*} [Fintype E]

/-- **A gauge transformation acts on a product of functions of the links link by link**, by the
left translation by `k(src e)` and the right translation by `k(dst e)`: the left action on the
outgoing links and the right action on the incoming links of a vertex, arXiv:1409.3085v2,
`gaugetr`, lines 356–362. -/
theorem gaugeL2_piProd (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (Λ : Lattice V E) (k : V → G) (f : E → Lp ℂ 2 μ) :
    gaugeL2 μ Λ k (L2.piProd f) =
      L2.piProd fun e ↦ leftRegular μ (k (Λ.src e)) (rightRegular μ (k (Λ.dst e)) (f e)) := by
  refine (L2.compMeasurePreserving_piProd (μ := fun _ : E ↦ μ) (ν := fun _ : E ↦ μ)
    (φ := fun e u ↦ (k⁻¹) (Λ.src e) * u * ((k⁻¹) (Λ.dst e))⁻¹) (fun e ↦
      (measurePreserving_mul_right μ ((k⁻¹) (Λ.dst e))⁻¹).comp
        (measurePreserving_mul_left μ ((k⁻¹) (Λ.src e)))) f).trans ?_
  congr 1
  funext e
  rw [leftRegular_apply, rightRegular_apply, leftTranslate_apply, rightTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp) _ _ (f e)

namespace IrrepFamily

variable [CompactSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] (D : IrrepFamily G d) (μ : Measure G) [IsProbabilityMeasure μ]

/-! ### The representation states of all links -/

omit [IsTopologicalGroup G] in
/-- **The representation state `|j, a⟩` of all links** in the group element basis: the function
`U ↦ ∏_e √(dim j_e) D^{j_e}_{m_e n_e}(U_e)` of a labelling `j` of the links by irreducible
representations and indices `a_e = (m_e, n_e)`; on every link the relation `Fourier` of
arXiv:1409.3085v2, lines 93–96. -/
def labelState (p : Σ j : E → ι, ∀ e, d (j e) × d (j e)) :
    Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) :=
  L2.piProd fun e ↦ D.repState μ ⟨p.1 e, p.2 e⟩

omit [IsTopologicalGroup G] in
/-- The values of a representation state of all links. -/
theorem coeFn_labelState (p : Σ j : E → ι, ∀ e, d (j e) × d (j e)) :
    D.labelState μ p =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun U ↦ ∏ e, sqrtDim d (p.1 e) * D.rep (p.1 e) (U e) (p.2 e).1 (p.2 e).2 := by
  have h : ∀ᵐ U ∂Measure.pi fun _ : E ↦ μ, ∀ e, D.repState μ ⟨p.1 e, p.2 e⟩ (U e) =
      sqrtDim d (p.1 e) * D.rep (p.1 e) (U e) (p.2 e).1 (p.2 e).2 :=
    Filter.eventually_all.2 fun e ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : E ↦ μ)).eventually
      (D.coeFn_repState μ (p.1 e) (p.2 e).1 (p.2 e).2)
  filter_upwards [L2.coeFn_piProd fun e ↦ D.repState μ ⟨p.1 e, p.2 e⟩, h] with U h1 h2
  rw [labelState, h1]
  exact Finset.prod_congr rfl fun e _ ↦ h2 e

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype E] in
/-- A choice of a representation and of its indices on every link is a labelling of the links and
a choice of indices. -/
private def linkLabelEquiv : (E → Σ J, d J × d J) ≃ Σ j : E → ι, ∀ e, d (j e) × d (j e) where
  toFun x := ⟨fun e ↦ (x e).1, fun e ↦ (x e).2⟩
  invFun p e := ⟨p.1 e, p.2 e⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [μ.IsMulLeftInvariant]

/-- The representation states of all links are orthonormal. -/
theorem orthonormal_labelState : Orthonormal ℂ (D.labelState (E := E) μ) :=
  (L2.orthonormal_piProd fun _ : E ↦ D.orthonormal_repState μ).comp
    (linkLabelEquiv).symm (linkLabelEquiv).symm.injective

/-- Only zero is orthogonal to the representation states of all links. -/
theorem orthogonal_span_labelState :
    (Submodule.span ℂ (Set.range (D.labelState (E := E) μ)))ᗮ = ⊥ := by
  have h : Set.range (D.labelState (E := E) μ) =
      Set.range fun x : E → Σ J, d J × d J ↦ L2.piProd fun e ↦ D.repState μ (x e) :=
    (linkLabelEquiv).symm.surjective.range_comp
      fun x : E → Σ J, d J × d J ↦ L2.piProd fun e ↦ D.repState μ (x e)
  rw [h]
  exact L2.orthogonal_span_piProd_eq_bot fun _ ↦ by
    rw [span_repState, orthogonal_coeffSpanL2]

/-- **The representation states of all links form a Hilbert basis of `L²(G^E)`**: the functions
`U ↦ ∏_e √(dim j_e) D^{j_e}_{m_e n_e}(U_e)`, one for every labelling `j : E → ι` of the links by
irreducible representations and all indices `(m_e, n_e)`. This is the statement of
arXiv:1409.3085v2, lines 93–101, that the group element states and the representation states are
two bases, on all links of a lattice. -/
def labelHilbertBasis : HilbertBasis (Σ j : E → ι, ∀ e, d (j e) × d (j e)) ℂ
    (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (D.orthonormal_labelState μ) (D.orthogonal_span_labelState μ)

/-- The vectors of the Hilbert basis are the representation states of all links. -/
@[simp]
theorem coe_labelHilbertBasis : ⇑(D.labelHilbertBasis (E := E) μ) = D.labelState μ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### Finitely supported wave functions -/

variable [DecidableEq ι] [DecidableEq V] [Fintype V] [DecidableEq E]

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] [DecidableEq ι] [DecidableEq V]
  [DecidableEq E] in
variable (V) in
/-- **The finitely supported wave functions of the representation basis as functions on `G^E`**:
the linear map `Σ_{j, a} c_{j a} |j, a⟩ ↦ Σ_{j, a} c_{j a} ∏_e √(dim j_e) D^{j_e}_{a_e}(U_e)`. -/
def latticeL2 : RepBasis.PureSpace d V E →ₗ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) :=
  (RepBasis.labelBasis d V E).constr ℂ (D.labelState μ)

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] [DecidableEq ι] [DecidableEq V]
  [DecidableEq E] in
/-- The state `|j, a⟩` goes to the function `∏_e √(dim j_e) D^{j_e}_{a_e}(U_e)`. -/
@[simp]
theorem latticeL2_labelBasis (p : Σ j : E → ι, ∀ e, d (j e) × d (j e)) :
    D.latticeL2 V μ (RepBasis.labelBasis d V E p) = D.labelState μ p :=
  Module.Basis.constr_basis _ _ _ _

omit [∀ J, DecidableEq (d J)] [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- The state `|j, a⟩` is the product of the matrix units `E^{j_e}_{a_e}` on the links. -/
private theorem labelBasis_eq_tmul (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    RepBasis.labelBasis d V E ⟨j, a⟩ = basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ fun e ↦ RepBasis.unitBasis d ⟨j e, a e⟩ := by
  rw [RepBasis.labelBasis_apply, RepBasis.matterLabelBasis_apply, basisVec]
  simp only [Finsupp.coe_basisSingleOne]

omit [DecidableEq V] [DecidableEq E] in
/-- **On products of wave functions of the links the map is the product of the Fourier transforms
of the links** (`LGT.CompactGroup.IrrepFamily.linkL2`). -/
theorem latticeL2_tmul_tprod (Ψ : E → RepBasis.Space d) :
    D.latticeL2 V μ (basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ Ψ) =
      L2.piProd fun e ↦ D.linkL2 μ (Ψ e) := by
  let A : MultilinearMap (RingHom.id ℂ) (fun _ : E ↦ RepBasis.Space d)
      (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
    ((D.latticeL2 V μ).comp (TensorProduct.mk ℂ _ _ (basisVec ℂ fun _ : V ↦ ()))).compMultilinearMap
      (PiTensorProduct.tprod ℂ)
  let B : MultilinearMap (RingHom.id ℂ) (fun _ : E ↦ RepBasis.Space d)
      (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
    (L2.piProd (𝕜 := ℂ) (μ := fun _ : E ↦ μ)).toMultilinearMap.compLinearMap
      fun _ ↦ D.linkL2 μ
  have h : A = B := Module.Basis.ext_multilinear (fun _ ↦ RepBasis.unitBasis d) fun x ↦ by
    change D.latticeL2 V μ (basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ fun e ↦ RepBasis.unitBasis d (x e)) =
        L2.piProd fun e ↦ D.linkL2 μ (RepBasis.unitBasis d (x e))
    have h1 := labelBasis_eq_tmul (V := V) (d := d) (fun e ↦ (x e).1) fun e ↦ (x e).2
    rw [← h1, latticeL2_labelBasis, labelState]
    congr 1
    funext e
    rw [RepBasis.unitBasis_apply, linkL2_single_single]
  exact congrFun (congrArg DFunLike.coe h) Ψ

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- **The map preserves inner products**: the inner product of `L²(G^E)` is the inner product of
the state space of the representation basis in which the states `|j, a⟩` are orthonormal, the
product basis `LGT.RepBasis.stateBasis` of the matrix units. -/
theorem inner_latticeL2 (Ψ Φ : RepBasis.PureSpace d V E) :
    ⟪D.latticeL2 V μ Ψ, D.latticeL2 V μ Φ⟫_ℂ =
      basisInner (RepBasis.stateBasis d (fun _ : V ↦ Unit →₀ ℂ)
        (fun _ ↦ Finsupp.basisSingleOne) fun J ↦ Matrix.stdBasis ℂ (d J) (d J)) Ψ Φ := by
  classical
  have h : ((innerₛₗ ℂ).comp (D.latticeL2 (E := E) V μ)).compl₂ (D.latticeL2 V μ) =
      basisInner (RepBasis.stateBasis d (fun _ : V ↦ Unit →₀ ℂ)
        (fun _ ↦ Finsupp.basisSingleOne) fun J ↦ Matrix.stdBasis ℂ (d J) (d J)) := by
    refine (RepBasis.labelBasis d V E).ext fun p ↦ (RepBasis.labelBasis d V E).ext fun q ↦ ?_
    change ⟪D.latticeL2 V μ (RepBasis.labelBasis d V E p),
      D.latticeL2 V μ (RepBasis.labelBasis d V E q)⟫_ℂ = _
    rw [latticeL2_labelBasis, latticeL2_labelBasis,
      orthonormal_iff_ite.1 (D.orthonormal_labelState μ), RepBasis.labelBasis,
      Module.Basis.reindex_apply, Module.Basis.reindex_apply, RepBasis.matterLabelBasis,
      Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    refine Eq.trans ?_ (basisInner_basis _ _ _).symm
    simp only [EmbeddingLike.apply_eq_iff_eq]
  exact LinearMap.congr_fun₂ h Ψ Φ

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- The map is injective. -/
theorem latticeL2_injective : Function.Injective (D.latticeL2 (E := E) V μ) := by
  refine (injective_iff_map_eq_zero _).2 fun Ψ h ↦ ?_
  have h1 := D.inner_latticeL2 μ Ψ Ψ
  rw [h, inner_zero_left] at h1
  exact (basisInner_self_eq_zero_iff _).1 h1.symm

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- Only zero is orthogonal to the finitely supported wave functions. -/
theorem orthogonal_range_latticeL2 : (LinearMap.range (D.latticeL2 (E := E) V μ))ᗮ = ⊥ := by
  rw [eq_bot_iff, ← D.orthogonal_span_labelState μ]
  refine Submodule.orthogonal_le (Submodule.span_le.2 ?_)
  rintro _ ⟨p, rfl⟩
  exact ⟨_, D.latticeL2_labelBasis μ p⟩

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- **The finitely supported wave functions of the representation basis are dense in `L²(G^E)`.** -/
theorem denseRange_latticeL2 : DenseRange (D.latticeL2 (E := E) V μ) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact Submodule.topologicalClosure_eq_top_iff.2 (D.orthogonal_range_latticeL2 μ)

/-! ### Gauge transformations -/

variable {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  (C : RepBasis.Coupling D.rep Dj) (Λ : Lattice V E)

/-- **The map intertwines the gauge transformations**: the gauge transformation `Θ_k` of the
representation basis, `|j, a⟩ ↦ ⊗_e (D^∨_{j_e}(k(src e)) ⊗ D_{j_e}(k(dst e))) |j, a⟩`, becomes
`f(U) ↦ f(k⁻¹ · U)` in the group element basis. Source: arXiv:1409.3085v2, `Fourier` (lines
93–96), lines 103–110 and `gaugetr` (lines 356–362). -/
theorem latticeL2_gauge (k : V → G) (Ψ : RepBasis.PureSpace d V E) :
    D.latticeL2 V μ (((RepBasis.pureSystem C Λ).gauge k :
        Module.End ℂ (RepBasis.PureSpace d V E)) Ψ) = gaugeL2 μ Λ k (D.latticeL2 V μ Ψ) := by
  have h : D.latticeL2 V μ ∘ₗ ((RepBasis.pureSystem C Λ).gauge k :
      Module.End ℂ (RepBasis.PureSpace d V E)) =
        (gaugeL2 μ Λ k).toLinearEquiv.toLinearMap ∘ₗ D.latticeL2 V μ := by
    refine (RepBasis.labelBasis d V E).ext fun p ↦ ?_
    obtain ⟨j, a⟩ := p
    change D.latticeL2 V μ (((RepBasis.pureSystem C Λ).gauge k :
      Module.End ℂ (RepBasis.PureSpace d V E)) (RepBasis.labelBasis d V E ⟨j, a⟩)) =
        gaugeL2 μ Λ k (D.latticeL2 V μ (RepBasis.labelBasis d V E ⟨j, a⟩))
    rw [labelBasis_eq_tmul, latticeL2_tmul_tprod, gaugeL2_piProd, basisVec,
      RepBasis.pureSystem, RepBasis.matterSystem, GaugeSystem.tensor_gauge_tprod]
    refine (D.latticeL2_tmul_tprod (V := V) μ _).trans ?_
    congr 1
    funext e
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    exact (D.linkL2_leftHom μ _ _).trans (congrArg _ (D.linkL2_rightHom μ _ _))
  exact LinearMap.congr_fun h Ψ

/-- **A finitely supported wave function of the representation basis is gauge invariant exactly
when the function on `G^E` is.** -/
theorem latticeL2_mem_gaugeInvariantL2_iff (Ψ : RepBasis.PureSpace d V E) :
    D.latticeL2 V μ Ψ ∈ gaugeInvariantL2 μ Λ ↔ Ψ ∈ (RepBasis.pureSystem C Λ).physical := by
  rw [mem_gaugeInvariantL2_iff, GaugeSystem.mem_physical_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← D.latticeL2_gauge μ C Λ, (D.latticeL2_injective μ).eq_iff]

/-- **The gauge-invariant functions in `L²(G^E)` are the closure of the gauge-invariant finitely
supported wave functions of the representation basis.** -/
theorem topologicalClosure_map_physical :
    ((RepBasis.pureSystem C Λ).physical.map (D.latticeL2 V μ)).topologicalClosure =
      gaugeInvariantL2 μ Λ := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ (isClosed_gaugeInvariantL2 μ Λ)) ?_
  · rintro _ ⟨Ψ, hΨ, rfl⟩
    exact (D.latticeL2_mem_gaugeInvariantL2_iff μ C Λ Ψ).2 hΨ
  let W : (E → ι) → Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :=
    fun j ↦ (SectorBasis.sector (RepBasis.labelBasis d V E) j).map (D.latticeL2 V μ)
  have hfin : ∀ j, FiniteDimensional ℂ (W j) := fun j ↦ by
    have : FiniteDimensional ℂ (SectorBasis.sector (RepBasis.labelBasis d V E) j) :=
      LinearMap.finiteDimensional_range _
    exact inferInstanceAs
      (FiniteDimensional ℂ ((SectorBasis.sector (RepBasis.labelBasis d V E) j).map _))
  have hW : ∀ j k, ∀ w ∈ W j, gaugeL2 μ Λ k w ∈ W j := by
    rintro j k _ ⟨Ψ, hΨ, rfl⟩
    rw [← D.latticeL2_gauge μ C Λ]
    exact Submodule.mem_map_of_mem ((RepBasis.gauge_labelBasis C Λ k).mem_sector hΨ)
  have hdense : (⨆ j, W j)ᗮ = ⊥ := by
    rw [eq_bot_iff, ← D.orthogonal_span_labelState μ]
    refine Submodule.orthogonal_le (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨j, a⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem j ⟨RepBasis.labelBasis d V E ⟨j, a⟩, ?_, by simp⟩
    rw [SectorBasis.basis_eq_sectorEmb]
    exact LinearMap.mem_range_self _ _
  rw [gaugeInvariantL2, commonFixedSubmodule_eq_topologicalClosure_iSup (gaugeL2 μ Λ) W hW hdense]
  refine Submodule.topologicalClosure_mono (iSup_le fun j ↦ ?_)
  rintro _ ⟨⟨Ψ, _, rfl⟩, hΨ⟩
  exact Submodule.mem_map_of_mem ((D.latticeL2_mem_gaugeInvariantL2_iff μ C Λ Ψ).1 hΨ)

end IrrepFamily

end CompactGroup

end LGT

end
