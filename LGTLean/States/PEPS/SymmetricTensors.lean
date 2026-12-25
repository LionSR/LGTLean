/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeInvariance
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Symmetric tensors for a gauge-invariant projected entangled pair state

A projected entangled pair state on a lattice, with tensors on the vertices and the links, is
invariant under all gauge transformations if its tensors satisfy the local conditions of Zohar and
Burrello (`LGT.PEPS.gaugeOp_gpeps`): a transformation of the gauge field of a link moves to the
virtual legs of the link, and a transformation of the matter at a vertex moves to the virtual legs
at the vertex. This file proves a converse for compact groups, **without injectivity or another
condition on the tensors**, at the cost of a larger virtual space:

*every gauge-invariant state with such a network has a network whose tensors satisfy the local
conditions*, with unitary representations of the group on the virtual legs, and with the bond
dimension of a link multiplied by `|K|²`, `K` the states of the gauge field of the link
(`LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq`).

That the projection onto the gauge-invariant states is a tensor network is known (arXiv:1405.4811,
lines 479–535 and 620–625). The converse in the literature keeps the tensors and needs injectivity
(`LGTLean/States/PEPS/GaugeNecessity.lean`); it says that the given tensors are symmetric. Here the
tensors are replaced.

*Proof.* For a gauge transformation `k` the transformed state has a network of the same form, in
which the vertex tensor at `v` carries the matrix elements of the transformations of its links by
`k v` on additional virtual legs. The state is the mean over all `k`, and the integral over `k`
splits into one over the group at each vertex, which goes into the vertex tensor. By the invariance
of the Haar measure the vertex tensor is symmetric. The link tensor is averaged over the group as
well, which does not change the network.

The lattice is any finite directed multigraph. The left and the right transformations of a link
commute; nothing else is used of them for the local conditions.

## Main definitions

* `LGT.PEPS.IsSymmetric` — the local conditions, with representations on the virtual legs.
* `LGT.PEPS.symVertex`, `LGT.PEPS.symLink` — the symmetric tensors.

## Main results

* `LGT.PEPS.IsSymmetric.gaugeOp_gpeps` — symmetric tensors have a gauge-invariant state.
* `LGT.PEPS.isSymmetric_sym` — the new tensors are symmetric.
* `LGT.PEPS.gpeps_sym_eq_integral` — their state is the mean of the gauge transforms of the state.
* `LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq` — **a gauge-invariant state has symmetric tensors**.
-/

open Matrix MeasureTheory TNLean.Network.DependentBondNetwork
open scoped Kronecker

noncomputable section

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {D : E → Type*} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
  {P : V → Type*} [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)]
  {K : E → Type*} [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)] {G : Type*} [Group G]

/-! ### The local conditions -/

/-- **Symmetric tensors**: representations `Ut e` and `Uh e` of the group on the virtual legs at the
source and at the target of every link `e`, such that

* the left transformation of the gauge field of a link is `Ut` on the leg at its source;
* the right transformation is `Uh` on the leg at its target;
* at every vertex the transformation `Q` of the matter by `g` is the transformation by `g⁻¹` of all
  virtual legs at the vertex.

Without matter the last condition says that the vertex tensor is an invariant vector. The rows of
the link matrices belong to the leg at the target, so that `Uh` acts by its transpose. Sources:
arXiv:1511.08426, `eqsym1` (lines 306–311), `eqsym2` (lines 403–411); arXiv:2410.18947, `eqB`
(lines 447–455) and `eq:13` (lines 482–483). -/
structure IsSymmetric (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (Ut Uh : (e : E) → G →* Matrix (D e) (D e) ℂ) :
    Prop where
  /-- The condition on a link at its source. -/
  left : ∀ e g τ, ∑ τ', Lk e g τ τ' • B e τ' = B e τ * Ut e g
  /-- The condition on a link at its target. -/
  right : ∀ e g τ, ∑ τ', Rk e g τ τ' • B e τ' = (Uh e g)ᵀ * B e τ
  /-- The condition at a vertex. -/
  vertex : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
    ∑ η', gaugeAction Λ D (fun e g ↦ (Uh e g⁻¹)ᵀ) (fun e g ↦ Ut e g⁻¹) g v η η' * A v η' s

/-- **The state of symmetric tensors is gauge invariant.** -/
theorem IsSymmetric.gaugeOp_gpeps {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {Q : (v : V) → G →* Matrix (P v) (P v) ℂ}
    {Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ} {Ut Uh : (e : E) → G →* Matrix (D e) (D e) ℂ}
    (h : IsSymmetric Λ A B Q Lk Rk Ut Uh) (k : V → G) :
    gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) = gpeps Λ D A B :=
  LGT.PEPS.gaugeOp_gpeps Λ D A B Q Lk Rk (Vt := fun e g ↦ Ut e g) (Vh := fun e g ↦ (Uh e g)ᵀ)
    (fun e g ↦ by rw [← map_mul, mul_inv_cancel, map_one])
    (fun e g ↦ by rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one])
    h.left h.right h.vertex k

/-! ### The symmetric tensors -/

/-- The virtual labels of a link with two additional labels from the states of the gauge field. -/
abbrev SymBond (D K : E → Type*) (e : E) : Type _ := D e × K e × K e

/-- A representation on the first of the two additional labels. -/
def bondRep (D : E → Type*) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
    (W : (e : E) → G →* Matrix (K e) (K e) ℂ) (e : E) :
    G →* Matrix (SymBond D K e) (SymBond D K e) ℂ where
  toFun g := (1 : Matrix (D e) (D e) ℂ) ⊗ₖ (W e g ⊗ₖ (1 : Matrix (K e) (K e) ℂ))
  map_one' := by simp
  map_mul' g h := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, map_mul, one_mul, one_mul]

omit [Fintype E] [DecidableEq E] in
theorem bondRep_apply (W : (e : E) → G →* Matrix (K e) (K e) ℂ) (e : E) (g : G)
    (a a' : SymBond D K e) : bondRep D W e g a a' =
      (if a.1 = a'.1 then 1 else 0) * (W e g a.2.1 a'.2.1 * if a.2.2 = a'.2.2 then 1 else 0) := by
  simp only [bondRep, MonoidHom.coe_mk, OneHom.coe_mk, kroneckerMap_apply, Matrix.one_apply]

omit [Fintype E] [DecidableEq E] in
/-- A unitary representation of the gauge field gives a unitary one on the virtual labels. -/
theorem bondRep_mem_unitaryGroup {W : (e : E) → G →* Matrix (K e) (K e) ℂ} {e : E} {g : G}
    (h : W e g ∈ unitaryGroup (K e) ℂ) : bondRep D W e g ∈ unitaryGroup (SymBond D K e) ℂ :=
  kronecker_mem_unitary (one_mem _) (kronecker_mem_unitary h (one_mem _))

omit [Fintype E] [DecidableEq E] in
theorem continuous_bondRep [TopologicalSpace G] {W : (e : E) → G →* Matrix (K e) (K e) ℂ} {e : E}
    (h : Continuous (W e)) : Continuous (bondRep D W e) := by
  refine continuous_matrix fun a a' ↦ ?_
  simp only [bondRep_apply]
  exact continuous_const.mul ((h.matrix_elem _ _).mul continuous_const)

/-- The matrix element of a transformation of a link on the additional labels of an end of it: the
right one at the target, the left one at the source. -/
def endFactor (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (g : G) (p : Endpoint E)
    (a : SymBond D K p.1) : ℂ :=
  (if p.2 then Rk p.1 g else Lk p.1 g) a.2.1 a.2.2

/-- The vertex tensor of the state transformed by `g` at the vertex. -/
def twistedVertex (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ)
    (v : V) (g : G) (η : LocalConfig Λ.src Λ.dst (SymBond D K) v) (s : P v) : ℂ :=
  (∑ s', Q v g s s' * A v (fun p ↦ (η p).1) s') *
    ∏ p : IncidentEndpoint Λ.src Λ.dst v, endFactor Lk Rk g p.val (η p)

variable [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)

/-- **The symmetric vertex tensor**: the mean over the group of the twisted vertex tensors. -/
def symVertex (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ)
    (v : V) (η : LocalConfig Λ.src Λ.dst (SymBond D K) v) (s : P v) : ℂ :=
  ∫ g, twistedVertex Λ A Q Lk Rk v g η s ∂μ

/-- **The symmetric link tensor**, with the label at the target as row. -/
def symLink (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Rk : (e : E) → G →* Matrix (K e) (K e) ℂ)
    (e : E) (τ : K e) : Matrix (SymBond D K e) (SymBond D K e) ℂ :=
  .of fun h t ↦ (∫ u, Rk e u τ t.2.1 * Rk e u⁻¹ t.2.2 h.2.1 ∂μ) * B e h.2.2 h.1 t.1

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]

omit [Group G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
theorem integrable_of_continuous [IsFiniteMeasure μ] {f : G → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {μ} {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
  {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {Q : (v : V) → G →* Matrix (P v) (P v) ℂ}
  {Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ}

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [MeasurableSpace G] [Fintype V]
  [DecidableEq E] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] in
theorem continuous_twistedVertex (hQ : ∀ v, Continuous (Q v)) (hL : ∀ e, Continuous (Lk e))
    (hR : ∀ e, Continuous (Rk e)) (v : V) (η : LocalConfig Λ.src Λ.dst (SymBond D K) v)
    (s : P v) : Continuous fun g ↦ twistedVertex Λ A Q Lk Rk v g η s := by
  refine (continuous_finsetSum _ fun s' _ ↦ ((hQ v).matrix_elem _ _).mul continuous_const).mul
    (continuous_finsetProd _ fun p _ ↦ ?_)
  unfold endFactor
  split_ifs
  · exact (hR _).matrix_elem _ _
  · exact (hL _).matrix_elem _ _

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] in
/-- The link tensor between the matrix elements of a left and a right transformation gives the
transformed link tensor. -/
theorem sum_symLink (hR : ∀ e, Continuous (Rk e)) (hLR : ∀ e g h, Commute (Lk e g) (Rk e h))
    (e : E) (g h : G) (τ : K e) (a b : D e) :
    ∑ x : K e × K e, ∑ y : K e × K e,
      symLink μ B Rk e τ (a, x) (b, y) * (Lk e g y.1 y.2 * Rk e h x.1 x.2) =
        (∑ τ', (Lk e g * Rk e h) τ τ' • B e τ') a b := by
  have hc : ∀ i j i' j' : K e, Continuous fun u ↦ Rk e u i j * Rk e u⁻¹ i' j' := fun i j i' j' ↦
    ((hR e).matrix_elem _ _).mul (((hR e).comp continuous_inv).matrix_elem _ _)
  have h1 : ∀ x : K e × K e, ∑ y : K e × K e,
      symLink μ B Rk e τ (a, x) (b, y) * (Lk e g y.1 y.2 * Rk e h x.1 x.2) =
        ∫ u, (Rk e u * Lk e g * Rk e u⁻¹) τ x.1 * (Rk e h x.1 x.2 * B e x.2 a b) ∂μ := by
    intro x
    rw [integral_mul_const]
    have h2 : ∀ u, (Rk e u * Lk e g * Rk e u⁻¹) τ x.1 =
        ∑ y : K e × K e, Rk e u τ y.1 * Rk e u⁻¹ y.2 x.1 * Lk e g y.1 y.2 := fun u ↦ by
      rw [Fintype.sum_prod_type_right]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h2]
    rw [integral_finsetSum _ fun y _ ↦ (integrable_of_continuous μ (hc _ _ _ _)).mul_const _,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_mul_const]
    simp only [symLink, of_apply]
    ring
  have h3 : ∀ u, Rk e u * Lk e g * Rk e u⁻¹ = Lk e g := fun u ↦ by
    rw [← (hLR e g u).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simp only [h1, h3, integral_const, probReal_univ, one_smul]
  rw [Fintype.sum_prod_type_right, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [∀ e, DecidableEq (D e)] in
/-- **The network of the twisted vertex tensors** is that of the gauge-transformed state. -/
theorem contraction_twistedVertex (hR : ∀ e, Continuous (Rk e))
    (hLR : ∀ e g h, Commute (Lk e g) (Rk e h)) (k : V → G) (σ : (v : V) → P v)
    (τ : (e : E) → K e) :
    contraction Λ (SymBond D K) (fun v ↦ twistedVertex Λ A Q Lk Rk v (k v))
      (fun e ↦ symLink μ B Rk e (τ e)) σ = gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) σ τ := by
  rw [gaugeOp_eq_applyProduct, applyProduct_gpeps_eq, gpeps, contraction_eq_network,
    contraction_eq_network]
  unfold network
  let φ : EndpointConfig (SymBond D K) ≃
      EndpointConfig D × EndpointConfig (fun e ↦ K e × K e) :=
    { toFun := fun β ↦ (fun p ↦ (β p).1, fun p ↦ (β p).2)
      invFun := fun β p ↦ (β.1 p, β.2 p)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← φ.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h1 : ∀ γ : EndpointConfig (fun e ↦ K e × K e),
      ∏ v, twistedVertex Λ A Q Lk Rk v (k v)
        (endpointSiteEquiv Λ.src Λ.dst (SymBond D K) (φ.symm (β, γ)) v) (σ v) =
      (∏ v, ∑ s', Q v (k v) (σ v) s' * A v (endpointSiteEquiv Λ.src Λ.dst D β v) s') *
        ∏ e, (Lk e (k (Λ.src e)) (γ (e, false)).1 (γ (e, false)).2 *
          Rk e (k (Λ.dst e)) (γ (e, true)).1 (γ (e, true)).2) := by
    intro γ
    unfold twistedVertex
    rw [Finset.prod_mul_distrib]
    congr 1
    have h2 := prod_incident_eq_prod_edge Λ.src Λ.dst fun p : Endpoint E ↦
      endFactor (D := D) Lk Rk (k (endpointVertex Λ.src Λ.dst p)) p (φ.symm (β, γ) p)
    refine Eq.trans (Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_) h2
    rw [p.property]
    rfl
  simp only [h1]
  unfold bondWeight
  have h3 : ∀ γ : EndpointConfig (fun e ↦ K e × K e),
      (∏ e, symLink μ B Rk e (τ e) (φ.symm (β, γ) (e, true)) (φ.symm (β, γ) (e, false))) *
        ((∏ v, ∑ s', Q v (k v) (σ v) s' * A v (endpointSiteEquiv Λ.src Λ.dst D β v) s') *
        ∏ e, (Lk e (k (Λ.src e)) (γ (e, false)).1 (γ (e, false)).2 *
          Rk e (k (Λ.dst e)) (γ (e, true)).1 (γ (e, true)).2)) =
      (∏ e, symLink μ B Rk e (τ e) (β (e, true), γ (e, true)) (β (e, false), γ (e, false)) *
        (Lk e (k (Λ.src e)) (γ (e, false)).1 (γ (e, false)).2 *
          Rk e (k (Λ.dst e)) (γ (e, true)).1 (γ (e, true)).2)) *
        ∏ v, ∑ s', Q v (k v) (σ v) s' * A v (endpointSiteEquiv Λ.src Λ.dst D β v) s' := by
    intro γ
    rw [mul_left_comm, mul_comm]
    congr 1
    exact Finset.prod_mul_distrib.symm
  simp only [h3]
  rw [← Finset.sum_mul, sum_endpoint_prod_eq_prod_sum (fun e ↦ K e × K e) fun e x y ↦
    symLink μ B Rk e (τ e) (β (e, true), x) (β (e, false), y) *
        (Lk e (k (Λ.src e)) y.1 y.2 * Rk e (k (Λ.dst e)) x.1 x.2)]
  congr 1
  exact Finset.prod_congr rfl fun e _ ↦ sum_symLink hR hLR e _ _ _ _ _

omit [∀ e, DecidableEq (D e)] in
/-- **The state of the symmetric tensors is the mean of the gauge transforms of the state.** -/
theorem gpeps_sym_eq_integral (hQ : ∀ v, Continuous (Q v)) (hL : ∀ e, Continuous (Lk e))
    (hR : ∀ e, Continuous (Rk e)) (hLR : ∀ e g h, Commute (Lk e g) (Rk e h))
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    gpeps Λ (SymBond D K) (symVertex Λ μ A Q Lk Rk) (symLink μ B Rk) σ τ =
      ∫ k, gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) σ τ ∂Measure.pi fun _ : V ↦ μ := by
  simp only [← contraction_twistedVertex (μ := μ) Λ hR hLR]
  rw [gpeps]
  simp only [contraction_eq_network]
  unfold network
  have hint : ∀ β : EndpointConfig (SymBond D K), Integrable (fun k : V → G ↦
      ∏ v, twistedVertex Λ A Q Lk Rk v (k v)
        (endpointSiteEquiv Λ.src Λ.dst (SymBond D K) β v) (σ v)) (Measure.pi fun _ : V ↦ μ) :=
    fun β ↦ Integrable.fintype_prod (f := fun v g ↦ twistedVertex Λ A Q Lk Rk v g
      (endpointSiteEquiv Λ.src Λ.dst (SymBond D K) β v) (σ v))
      fun v ↦ integrable_of_continuous μ (continuous_twistedVertex Λ hQ hL hR v _ _)
  rw [integral_finsetSum _ fun β _ ↦ (hint β).const_mul _]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact (integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun v g ↦ twistedVertex Λ A Q Lk Rk v g
    (endpointSiteEquiv Λ.src Λ.dst (SymBond D K) β v) (σ v))).symm

/-! ### The symmetry of the tensors -/

omit [Fintype V] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [BorelSpace G] in
/-- The virtual transformation at a vertex on the matrix elements of the links at the vertex. -/
theorem sum_gaugeAction_bondRep (g u w : G) (v : V) (η : LocalConfig Λ.src Λ.dst (SymBond D K) v)
    (s : P v) :
    ∑ η', gaugeAction Λ (SymBond D K) (fun e g ↦ (bondRep D Rk e g⁻¹)ᵀ)
        (fun e g ↦ bondRep D Lk e g⁻¹) g v η η' *
        ((∑ s', Q v u s s' * A v (fun p ↦ (η' p).1) s') *
          ∏ p : IncidentEndpoint Λ.src Λ.dst v, endFactor Lk Rk w p.val (η' p)) =
      (∑ s', Q v u s s' * A v (fun p ↦ (η p).1) s') *
        ∏ p : IncidentEndpoint Λ.src Λ.dst v, endFactor Lk Rk (g⁻¹ * w) p.val (η p) := by
  let W (p : Endpoint E) (g : G) : Matrix (K p.1) (K p.1) ℂ := if p.2 then Rk p.1 g else Lk p.1 g
  have hW (p : Endpoint E) (g h : G) : W p (g * h) = W p g * W p h := by
    simp only [W]
    split_ifs <;> rw [map_mul]
  let φ : LocalConfig Λ.src Λ.dst (SymBond D K) v ≃
      LocalConfig Λ.src Λ.dst D v × LocalConfig Λ.src Λ.dst (fun e ↦ K e × K e) v :=
    { toFun := fun β ↦ (fun p ↦ (β p).1, fun p ↦ (β p).2)
      invFun := fun β p ↦ (β.1 p, β.2 p)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 (β) (γ) : gaugeAction Λ (SymBond D K) (fun e g ↦ (bondRep D Rk e g⁻¹)ᵀ)
      (fun e g ↦ bondRep D Lk e g⁻¹) g v η (φ.symm (β, γ)) =
      (if β = fun p ↦ (η p).1 then 1 else 0) *
        ∏ p, (W p.val g⁻¹ (η p).2.1 (γ p).1 * if (η p).2.2 = (γ p).2 then 1 else 0) := by
    have h2 : (if β = fun p ↦ (η p).1 then (1 : ℂ) else 0) =
        ∏ p, if (η p).1 = β p then 1 else 0 := by
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies, Finset.prod_const_one, funext_iff, eq_comm]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [W, transpose_apply]
    split_ifs with h3 <;> simp only [bondRep_apply] <;> simp [φ, *]
  rw [← φ.symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (fun p ↦ (η p).1) (fun β _ hβ ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · have h2 (γ : LocalConfig Λ.src Λ.dst (fun e ↦ K e × K e) v) :
        gaugeAction Λ (SymBond D K) (fun e g ↦ (bondRep D Rk e g⁻¹)ᵀ)
          (fun e g ↦ bondRep D Lk e g⁻¹) g v η (φ.symm (fun p ↦ (η p).1, γ)) *
          ((∑ s', Q v u s s' * A v (fun p ↦ (φ.symm (fun p ↦ (η p).1, γ) p).1) s') *
            ∏ p : IncidentEndpoint Λ.src Λ.dst v,
              endFactor Lk Rk w p.val (φ.symm (fun p ↦ (η p).1, γ) p)) =
        (∑ s', Q v u s s' * A v (fun p ↦ (η p).1) s') *
          ∏ p, ((W p.val g⁻¹ (η p).2.1 (γ p).1 * if (η p).2.2 = (γ p).2 then 1 else 0) *
            W p.val w (γ p).1 (γ p).2) := by
      rw [h1, ite_eq_left rfl, one_mul, mul_left_comm]
      congr 1
      exact Finset.prod_mul_distrib.symm
    simp only [h2]
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun (p : IncidentEndpoint Λ.src Λ.dst v)
      (x : K p.val.1 × K p.val.1) ↦
      (W p.val g⁻¹ (η p).2.1 x.1 * if (η p).2.2 = x.2 then 1 else 0) * W p.val w x.1 x.2]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    change _ = W p.val (g⁻¹ * w) (η p).2.1 (η p).2.2
    rw [hW, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [h1, ite_eq_right hβ, zero_mul, zero_mul]

omit [Fintype V] in
/-- **The new tensors are symmetric**, with the representations `LGT.PEPS.bondRep` on the virtual
legs. -/
theorem isSymmetric_sym [μ.IsMulLeftInvariant] (hQ : ∀ v, Continuous (Q v))
    (hL : ∀ e, Continuous (Lk e)) (hR : ∀ e, Continuous (Rk e))
    (hLR : ∀ e g h, Commute (Lk e g) (Rk e h)) :
    IsSymmetric Λ (symVertex Λ μ A Q Lk Rk) (symLink μ B Rk) Q Lk Rk (bondRep D Lk)
      (bondRep D Rk) := by
  have hc (e) (i j i' j' : K e) (g h : G) :
      Integrable (fun u ↦ Rk e (g * u) i j * Rk e (u⁻¹ * h) i' j') μ :=
    integrable_of_continuous μ
      ((((hR e).comp (continuous_const.mul continuous_id)).matrix_elem _ _).mul
        (((hR e).comp (continuous_inv.mul continuous_const)).matrix_elem _ _))
  have hc' (e) (i j i' j' : K e) : Integrable (fun u ↦ Rk e u i j * Rk e u⁻¹ i' j') μ := by
    simpa using hc e i j i' j' 1 1
  refine ⟨fun e g τ ↦ ?_, fun e g τ ↦ ?_, fun v g η s ↦ ?_⟩
  · ext ⟨a, x1, x2⟩ ⟨b, y1, y2⟩
    have h1 : ∑ τ', Lk e g τ τ' * ∫ u, Rk e u τ' y1 * Rk e u⁻¹ y2 x1 ∂μ =
        ∑ z, (∫ u, Rk e u τ z * Rk e u⁻¹ y2 x1 ∂μ) * Lk e g z y1 := by
      simp only [← integral_const_mul, ← integral_mul_const]
      rw [← integral_finsetSum _ fun i _ ↦ (hc' _ _ _ _ _).const_mul _,
        ← integral_finsetSum _ fun i _ ↦ (hc' _ _ _ _ _).mul_const _]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have h2 := congrFun (congrFun (hLR e g u).eq τ) y1
      rw [Matrix.mul_apply, Matrix.mul_apply] at h2
      calc _ = (∑ i, Lk e g τ i * Rk e u i y1) * Rk e u⁻¹ y2 x1 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by
            rw [h2, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, symLink, of_apply, bondRep_apply,
      Fintype.sum_prod_type]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← mul_assoc]
    rw [← Finset.sum_mul, h1, Finset.sum_mul]
    simp [Finset.sum_ite_irrel, mul_right_comm]
  · ext ⟨a, x1, x2⟩ ⟨b, y1, y2⟩
    have h1 : ∑ τ', Rk e g τ τ' * ∫ u, Rk e u τ' y1 * Rk e u⁻¹ y2 x1 ∂μ =
        ∑ z, Rk e g z x1 * ∫ u, Rk e u τ y1 * Rk e u⁻¹ y2 z ∂μ := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ ↦ (hc' _ _ _ _ _).const_mul _,
        ← integral_finsetSum _ fun i _ ↦ (hc' _ _ _ _ _).const_mul _]
      rw [← integral_mul_left_eq_self (μ := μ) (fun u ↦ ∑ z, Rk e g z x1 *
        (Rk e u τ y1 * Rk e u⁻¹ y2 z)) g]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have h2 : Rk e u⁻¹ y2 x1 = ∑ z, Rk e (g * u)⁻¹ y2 z * Rk e g z x1 := by
        rw [← Matrix.mul_apply, ← map_mul]
        group
      have h3 : Rk e (g * u) τ y1 = ∑ z, Rk e g τ z * Rk e u z y1 := by
        rw [map_mul, Matrix.mul_apply]
      calc _ = (∑ i, Rk e g τ i * Rk e u i y1) * Rk e u⁻¹ y2 x1 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by
            rw [← h3, h2, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, symLink, of_apply, transpose_apply, bondRep_apply,
      Fintype.sum_prod_type]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← mul_assoc]
    rw [← Finset.sum_mul, h1, Finset.sum_mul]
    simp [Finset.sum_ite_irrel]
  · have h1 (g u : G) : (∑ s', Q v (g * u) s s' * A v (fun p ↦ (η p).1) s') =
        ∑ s', Q v g s s' * ∑ s'', Q v u s' s'' * A v (fun p ↦ (η p).1) s'' := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hint (η') (s') : Integrable (fun u ↦ twistedVertex Λ A Q Lk Rk v u η' s') μ :=
      integrable_of_continuous μ (continuous_twistedVertex Λ hQ hL hR v η' s')
    simp only [symVertex, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ (hint _ _).const_mul _,
      ← integral_finsetSum _ fun i _ ↦ (hint _ _).const_mul _]
    simp only [twistedVertex, sum_gaugeAction_bondRep]
    rw [← integral_mul_left_eq_self (μ := μ) (fun u ↦ (∑ s', Q v u s s' *
      A v (fun p ↦ (η p).1) s') * ∏ p : IncidentEndpoint Λ.src Λ.dst v,
        endFactor Lk Rk (g⁻¹ * u) p.val (η p)) g]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp only [inv_mul_cancel_left, h1, Finset.sum_mul, mul_assoc]

/-- **Every gauge-invariant projected entangled pair state has symmetric tensors.** Let `Lk e` and
`Rk e` be commuting continuous unitary representations of a compact group on the states of the gauge
field of the link `e`, and `Q v` continuous representations on the matter at `v`. If the state of
the tensors `A`, `B` is invariant under all gauge transformations, it is the state of tensors `A'`,
`B'` that satisfy the local conditions with continuous unitary representations on the virtual legs.
The bond dimension of a link `e` is multiplied by `|K e|²`.

The tensors `A`, `B` are arbitrary; in particular injectivity is not assumed. -/
theorem exists_isSymmetric_of_gaugeOp_eq (hQ : ∀ v, Continuous (Q v))
    (hL : ∀ e, Continuous (Lk e)) (hR : ∀ e, Continuous (Rk e))
    (hLR : ∀ e g h, Commute (Lk e g) (Rk e h)) (hLU : ∀ e g, Lk e g ∈ unitaryGroup (K e) ℂ)
    (hRU : ∀ e g, Rk e g ∈ unitaryGroup (K e) ℂ)
    (hinv : ∀ k, gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ (A' : (v : V) → LocalConfig Λ.src Λ.dst (SymBond D K) v → P v → ℂ)
      (B' : (e : E) → K e → Matrix (SymBond D K e) (SymBond D K e) ℂ)
      (Ut Uh : (e : E) → G →* Matrix (SymBond D K e) (SymBond D K e) ℂ),
      gpeps Λ (SymBond D K) A' B' = gpeps Λ D A B ∧ IsSymmetric Λ A' B' Q Lk Rk Ut Uh ∧
      ∀ e, Continuous (Ut e) ∧ Continuous (Uh e) ∧
        ∀ g, Ut e g ∈ unitaryGroup _ ℂ ∧ Uh e g ∈ unitaryGroup _ ℂ := by
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩
  refine ⟨symVertex Λ μ A Q Lk Rk, symLink μ B Rk, bondRep D Lk, bondRep D Rk, ?_,
    isSymmetric_sym Λ hQ hL hR hLR, fun e ↦ ⟨continuous_bondRep (hL e), continuous_bondRep (hR e),
      fun g ↦ ⟨bondRep_mem_unitaryGroup (hLU e g), bondRep_mem_unitaryGroup (hRU e g)⟩⟩⟩
  funext σ τ
  rw [gpeps_sym_eq_integral Λ hQ hL hR hLR]
  simp [hinv]

end PEPS

end LGT

end
