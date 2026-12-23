/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Net.BasisInner
import LGTLean.Realization.RepresentationBasis
import LGTLean.Rep.Basic
import LGTLean.Rep.VertexRepresentation

/-!
# Spin networks in the representation basis

Let every link of a finite lattice carry the link space `⊕_J V_J ⊗ V_J^*` in the representation
basis (`LGT.RepBasis.Space`, finitely supported families of blocks, one for every member `D_J` of
a family of matrix representations of a group `G`), and let there be no matter. For `SU(2)` with
all spins this is the untruncated pure gauge theory on finitely supported wave functions
(`LGTLean/Models/SU2Lattice/SpinNetwork.lean`). The pure gauge system `LGT.RepBasis.pureSystem`
takes any coupling `C` for the link variable; the gauge transformations, hence the physical
subspace, do not depend on it.

The states `|j, a⟩ = ⊗_e E^{j_e}_{m_e n_e}`, a matrix unit in the block `j_e` on every link, form a
basis (`LGT.RepBasis.labelBasis`), one state for every **labelling** `j : E → ι` of the links and
every choice `a_e = (m_e, n_e)` of indices of `D_{j_e}`. The sector of the labelling `j` is the span
of its states, `⊗_e End(V_{j_e})`, the image of the coefficient arrays of `j` under
`LGT.RepBasis.sectorEmb`. This file proves:

* **the gauge action preserves every sector** and acts on it by
  `⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})` (`LGT.RepBasis.gauge_sectorEmb`), that is, after
  regrouping the indices by vertices, by the vertex representations
  `⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` (`LGT.RepBasis.gauge_sectorEmb_vertex`);
* **a state is gauge invariant exactly when its coefficient array in every sector is invariant**
  (`LGT.RepBasis.mem_physical_iff`), so that the gauge-invariant states are exactly the finite
  sums over labellings of invariant tensors of the sectors
  (`LGT.RepBasis.mem_physical_iff_exists_sum`);
* **spin-network states**, a labelling with an intertwiner at every vertex
  (`LGT.RepBasis.spinNetwork`), are gauge invariant (`LGT.RepBasis.spinNetwork_mem_physical`)
  and span the gauge-invariant subspace (`LGT.RepBasis.physical_eq_span_spinNetwork`);
* in every sector the gauge-invariant states have dimension `Π_v dim Inv_v(j)`
  (`LGT.RepBasis.finrank_physical_inf_labelSector`).

The statements hold for every group and every family of representations; the invariants of the
sectors are those of a product group acting factorwise, spanned by products of invariants for any
group (`Matrix.invariants_piKroneckerHom_eq_span`), so no averaging over the group is used.

## Conventions

The vertex transformation acts by the left translation `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` on outgoing links
and by the right translation `Ψ_J ↦ Ψ_J D_J(g)ᵀ` on incoming links (`docs/plan.md`, section 2.4;
`LGT.RepBasis.leftHom`, `LGT.RepBasis.rightHom`): the row index of a block carries the
contragredient at the source and the column index carries `D` at the target. The matrix units are
taken in the bases in which the blocks are written; for `SU(2)` these are the monomial bases, so
the intertwiners are written in coordinates of the monomial bases.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
left and right actions on the link (lines 105–110), and the gauge transformation `gaugetr` with
the physical states `Θ_{g,n} |phys⟩ = |phys⟩` (lines 356–370). Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 490–512, describe the decomposition into sectors of the Gauss law, and
lines 2199–2251 the representation basis of `SU(2)`. Haegeman et al., arXiv:1407.1025v2, line
171, relate the projector onto the gauge-invariant subspace to spin networks (citing Baez,
arXiv:gr-qc/9411007). The spin-network basis is not stated as a theorem in the local sources.

## Main definitions

* `LGT.RepBasis.pureSystem` — the pure gauge theory in the representation basis.
* `LGT.RepBasis.unitBasis` — the matrix units of the blocks, a basis of the link space.
* `LGT.RepBasis.stateBasis` — the product basis of a state space with matter from bases of the
  matter and of the blocks.
* `LGT.RepBasis.labelBasis` — the states `|j, a⟩`, a basis of the state space.
* `LGT.RepBasis.sectorEmb`, `LGT.RepBasis.coeff` — the coefficient arrays of a sector and back.
* `LGT.RepBasis.labelSector` — the sector of a labelling.
* `LGT.RepBasis.spinNetwork` — the spin-network state of a labelling and vertex tensors.
-/

open Matrix ManyBody
open scoped Kronecker TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

/-! ### The basis of matrix units -/

variable (d) in
/-- **The matrix units of the blocks**, `|J, m, n⟩ = E_{mn}` in the block `J`: a basis of the link
space. -/
def unitBasis : Module.Basis (Σ J, d J × d J) ℂ (Space d) :=
  DFinsupp.basis fun J ↦ Matrix.stdBasis ℂ (d J) (d J)

theorem unitBasis_apply (k : Σ J, d J × d J) :
    unitBasis d k = DFinsupp.single k.1 (Matrix.single k.2.1 k.2.2 1) := by
  rw [unitBasis, dfinsuppBasis_apply, Matrix.stdBasis_eq_single]

omit [∀ J, DecidableEq (d J)] in
/-- A block placed in the summand `J` is the combination of the matrix units of that block with
its entries as coefficients. -/
theorem single_eq_sum_unitBasis (J : ι) (X : Matrix (d J) (d J) ℂ) :
    (DFinsupp.single J X : Space d) = ∑ p : d J × d J, X p.1 p.2 • unitBasis d ⟨J, p⟩ := by
  classical
  have h : ∀ Y : Matrix (d J) (d J) ℂ,
      (DFinsupp.single J Y : Space d) = DFinsupp.lsingle (R := ℂ) J Y := fun _ ↦ rfl
  rw [Fintype.sum_prod_type]
  simp only [unitBasis_apply, h, ← map_smul, ← map_sum]
  congr 1
  conv_lhs => rw [matrix_eq_sum_single X]
  simp [Matrix.smul_single]

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

omit [DecidableEq ι] in
/-- **The left and right translations on a matrix unit**: `left a · right b` sends `|J, p⟩` to
`Σ_{p'} (D^∨_J(a) ⊗ D_J(b))_{p' p} |J, p'⟩`. -/
theorem leftHom_rightHom_unitBasis (a b : G) (J : ι) (p : d J × d J) :
    leftHom D a (rightHom D b (unitBasis d ⟨J, p⟩)) =
      ∑ p' : d J × d J, (dualHom (D J) a ⊗ₖ D J b) p' p • unitBasis d ⟨J, p'⟩ := by
  classical
  rw [unitBasis_apply, rightHom_single, leftHom_single, single_eq_sum_unitBasis]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  congr 1
  simp only [Matrix.mul_apply, Matrix.single_apply, kroneckerMap_apply, dualHom_apply,
    transpose_apply]
  simp [Finset.sum_ite_eq, ite_and]

/-! ### The pure gauge theory -/

variable {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E]

variable (d V E) in
/-- The state space of the pure gauge theory: a one-dimensional space at every vertex and the link
space in the representation basis at every link. -/
abbrev PureSpace : Type _ :=
  (⨂[ℂ] _ : V, (Unit →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)

variable {D}

/-- **The pure gauge theory in the representation basis**, with the link of the coupling `C` on
every link and no matter. -/
def pureSystem (C : Coupling D Dj) (Λ : Lattice V E) :
    GaugeSystem Λ Dj (fun _ ↦ Module.End ℂ (Space d)) (fun _ ↦ Module.End ℂ (Unit →₀ ℂ))
      (Module.End ℂ (PureSpace d V E)) :=
  GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) (fun _ ↦ Matter.trivial Dj _)

/-! ### The states `|j, a⟩` -/

variable (d E) in
/-- The labelled configurations: a configuration of matrix units on all links is a labelling
`j : E → ι` and a choice of indices of `D_{j_e}` on every link. -/
def labelEquiv : (E → Σ J, d J × d J) ≃ Σ j : E → ι, ∀ e, d (j e) × d (j e) where
  toFun x := ⟨fun e ↦ (x e).1, fun e ↦ (x e).2⟩
  invFun p e := ⟨p.1 e, p.2 e⟩
  left_inv _ := rfl
  right_inv _ := rfl

section ProductBasis

variable (d) (MM : V → Type*) [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

/-- **The product basis of the state space**: the products over the vertices and links of a
basis `bM v` of the matter at every vertex and, on every link, of the union over the blocks `J`
of a basis `bJ J` of the block `V_J ⊗ V_J^*`. For orthonormal `bM v` and `bJ J`,
`ManyBody.basisInner (stateBasis d MM bM bJ)` is the inner product of the state space. -/
def stateBasis [Finite V] [Finite E] {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {κ : ι → Type*} (bJ : ∀ J, Module.Basis (κ J) ℂ (Matrix (d J) (d J) ℂ)) :
    Module.Basis ((∀ v, κM v) × (E → Σ J, κ J)) ℂ
      ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :=
  (Basis.piTensorProduct bM).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ DFinsupp.basis bJ)

end ProductBasis

variable [Fintype V] [Fintype E]

variable (d V E) in
/-- **The states `|j, a⟩`**: the product of the matrix units `E^{j_e}_{a_e}` on all links, a basis
of the state space of the pure gauge theory. It is the product basis `stateBasis` for the basis
vector at every vertex and the matrix units of every block, indexed by labellings. -/
def labelBasis : Module.Basis (Σ j : E → ι, ∀ e, d (j e) × d (j e)) ℂ (PureSpace d V E) :=
  (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne)
    fun J ↦ Matrix.stdBasis ℂ (d J) (d J)).reindex
    ((Equiv.uniqueProd _ _).trans (labelEquiv d E))

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem labelBasis_apply (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    labelBasis d V E ⟨j, a⟩ =
      basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun e ↦ unitBasis d ⟨j e, a e⟩ := by
  rw [labelBasis, Module.Basis.reindex_apply]
  change (basisVecBasis ℂ fun _ : V ↦ Unit).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ unitBasis d) _ = _
  rw [Module.Basis.tensorProduct_apply', basisVecBasis_apply, Basis.piTensorProduct_apply]
  rfl

variable (C : Coupling D Dj) (Λ : Lattice V E)

/-- **A gauge transformation on the state `|j, a⟩`**: it keeps the labelling and acts on the
indices by the matrix `LGT.sectorGauge`, `Θ_k |j, a⟩ = Σ_{a'} S_j(k)_{a' a} |j, a'⟩`. -/
theorem gauge_labelBasis (k : V → G) (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) (labelBasis d V E ⟨j, a⟩) =
      ∑ a', sectorGauge D Λ j k a' a • labelBasis d V E ⟨j, a'⟩ := by
  rw [labelBasis_apply, basisVec, pureSystem, GaugeSystem.tensor_gauge_tprod]
  have hlink : ∀ e, ((C.gaugeLink.leftRight (k (Λ.src e), k (Λ.dst e)) :
      (Module.End ℂ (Space d))ˣ) : Module.End ℂ (Space d)) (unitBasis d ⟨j e, a e⟩) =
        ∑ p', (dualHom (D (j e)) (k (Λ.src e)) ⊗ₖ D (j e) (k (Λ.dst e))) p' (a e) •
          unitBasis d ⟨j e, p'⟩ := by
    intro e
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    exact leftHom_rightHom_unitBasis D _ _ _ _
  simp only [hlink, Matter.trivial]
  rw [MultilinearMap.map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, TensorProduct.tmul_smul, labelBasis_apply, sectorGauge_apply,
    piKronecker_apply]
  rfl

/-! ### Sectors -/

variable (d V E) in
/-- **The coefficient array of a state in the sector `j`**: `a ↦ ⟨j, a|Ψ⟩`. -/
def coeff (j : E → ι) : PureSpace d V E →ₗ[ℂ] (∀ e, d (j e) × d (j e)) → ℂ :=
  LinearMap.pi fun a ↦ (labelBasis d V E).coord ⟨j, a⟩

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem coeff_apply (j : E → ι) (Ψ : PureSpace d V E) (a : ∀ e, d (j e) × d (j e)) :
    coeff d V E j Ψ a = (labelBasis d V E).repr Ψ ⟨j, a⟩ :=
  rfl

variable (d V E) in
/-- **The state of a coefficient array in the sector `j`**: `c ↦ Σ_a c(a) |j, a⟩`. -/
def sectorEmb (j : E → ι) : ((∀ e, d (j e) × d (j e)) → ℂ) →ₗ[ℂ] PureSpace d V E :=
  Fintype.linearCombination ℂ fun a ↦ labelBasis d V E ⟨j, a⟩

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
theorem sectorEmb_apply (j : E → ι) (c : (∀ e, d (j e) × d (j e)) → ℂ) :
    sectorEmb d V E j c = ∑ a, c a • labelBasis d V E ⟨j, a⟩ :=
  Fintype.linearCombination_apply _ _ _

omit [DecidableEq ι] [DecidableEq V] in
theorem labelBasis_eq_sectorEmb (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    labelBasis d V E ⟨j, a⟩ = sectorEmb d V E j (Pi.single a 1) := by
  rw [sectorEmb, Fintype.linearCombination_apply_single, one_smul]

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- The coefficients of a state of the sector `j` in the sector `j` are its array. -/
theorem coeff_sectorEmb (j : E → ι) (c : (∀ e, d (j e) × d (j e)) → ℂ) :
    coeff d V E j (sectorEmb d V E j c) = c := by
  funext a
  rw [coeff_apply, sectorEmb_apply, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha']
  · simp

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- **Different sectors do not mix**: a state of the sector `j` has no coefficients in a sector
`j' ≠ j`. -/
theorem coeff_sectorEmb_of_ne {j j' : E → ι} (h : j ≠ j') (c : (∀ e, d (j e) × d (j e)) → ℂ) :
    coeff d V E j' (sectorEmb d V E j c) = 0 := by
  funext a
  rw [coeff_apply, sectorEmb_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a' _ ↦ ?_
  simp [h]

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] in
theorem sectorEmb_injective (j : E → ι) : Function.Injective (sectorEmb d V E j) :=
  Function.LeftInverse.injective (coeff_sectorEmb j)

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
/-- A state is determined by its coefficient arrays in all sectors. -/
theorem ext_coeff {Ψ Φ : PureSpace d V E} (h : ∀ j, coeff d V E j Ψ = coeff d V E j Φ) :
    Ψ = Φ :=
  (labelBasis d V E).ext_elem fun p ↦ congrFun (h p.1) p.2

omit [∀ J, DecidableEq (d J)] [DecidableEq V] in
/-- **Every state is the finite sum of its sectors**: `Ψ = Σ_j Ψ_j`, the sum running over the
finitely many labellings `j` in which `Ψ` has a nonzero coefficient. -/
theorem eq_sum_sectorEmb (Ψ : PureSpace d V E) :
    Ψ = ∑ j ∈ ((labelBasis d V E).repr Ψ).support.image Sigma.fst,
      sectorEmb d V E j (coeff d V E j Ψ) := by
  refine ext_coeff fun j' ↦ ?_
  rw [map_sum]
  by_cases hj : j' ∈ ((labelBasis d V E).repr Ψ).support.image Sigma.fst
  · rw [Finset.sum_eq_single_of_mem j' hj fun j _ hj' ↦ coeff_sectorEmb_of_ne hj' _,
      coeff_sectorEmb]
  · rw [Finset.sum_eq_zero fun j hj'' ↦ coeff_sectorEmb_of_ne (fun h : j = j' ↦ hj (h ▸ hj'')) _]
    funext a
    rw [coeff_apply, Pi.zero_apply, ← Finsupp.notMem_support_iff]
    exact fun ha ↦ hj (Finset.mem_image_of_mem Sigma.fst ha)

/-- **The gauge action preserves every sector** and acts on its coefficient arrays by
`LGT.sectorGauge`, `⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})`. -/
theorem gauge_sectorEmb (k : V → G) (j : E → ι) (c : (∀ e, d (j e) × d (j e)) → ℂ) :
    ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) (sectorEmb d V E j c) =
      sectorEmb d V E j (sectorGauge D Λ j k *ᵥ c) := by
  simp only [sectorEmb_apply, map_sum, map_smul, gauge_labelBasis, Finset.smul_sum, smul_smul,
    mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- **The gauge action on a sector, vertex by vertex**: for a coefficient array written as a
tensor `T` with its indices grouped by vertices, `Θ_k` acts by `⊗_v vertexRep_v(k_v)`, the
representation `⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` at every vertex. -/
theorem gauge_sectorEmb_vertex (k : V → G) (j : E → ι) (T : (∀ v, VertexIdx Λ d j v) → ℂ) :
    ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E))
        (sectorEmb d V E j (T ∘ vertexEquiv Λ j)) =
      sectorEmb d V E j ((piKroneckerHom (fun v ↦ vertexRep Λ D j v) k *ᵥ T) ∘
        vertexEquiv Λ j) := by
  rw [gauge_sectorEmb, sectorGauge_eq_submatrix, submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id]

/-- **The coefficients of a transformed state**: in every sector, `Θ_k` acts on the coefficient
array by `LGT.sectorGauge`. -/
theorem coeff_gauge (k : V → G) (j : E → ι) (Ψ : PureSpace d V E) :
    coeff d V E j (((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) Ψ) =
      sectorGauge D Λ j k *ᵥ coeff d V E j Ψ := by
  have h : coeff d V E j ∘ₗ ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) =
      (sectorGauge D Λ j k).mulVecLin ∘ₗ coeff d V E j := by
    refine (labelBasis d V E).ext fun p ↦ ?_
    obtain ⟨j', a⟩ := p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, labelBasis_eq_sectorEmb, gauge_sectorEmb,
      mulVecLin_apply]
    by_cases hj : j' = j
    · subst hj
      rw [coeff_sectorEmb, coeff_sectorEmb]
    · rw [coeff_sectorEmb_of_ne hj, coeff_sectorEmb_of_ne hj, mulVec_zero]
  exact LinearMap.congr_fun h Ψ

/-- **A state of the pure gauge theory is gauge invariant exactly when its coefficient array in
every sector is invariant** under `LGT.sectorGauge` (arXiv:1409.3085v2, lines 367–370). -/
theorem mem_physical_iff (Ψ : PureSpace d V E) :
    Ψ ∈ (pureSystem C Λ).physical ↔
      ∀ j, coeff d V E j Ψ ∈ (mulVecRepresentation (sectorGauge D Λ j)).invariants := by
  rw [GaugeSystem.mem_physical_iff]
  constructor
  · intro h j k
    rw [mulVecRepresentation_apply, ← coeff_gauge C Λ k j Ψ, h k]
  · intro h k
    refine ext_coeff fun j ↦ ?_
    rw [coeff_gauge]
    exact h j k

/-- **The gauge-invariant states are the finite sums over labellings of invariant tensors of the
sectors**: `Ψ` is gauge invariant exactly when `Ψ = Σ_{j ∈ S} Ψ_j` for a finite set `S` of
labellings and invariant coefficient arrays `Ψ_j` of the sectors. -/
theorem mem_physical_iff_exists_sum (Ψ : PureSpace d V E) :
    Ψ ∈ (pureSystem C Λ).physical ↔
      ∃ (S : Finset (E → ι)) (c : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ),
        (∀ j, c j ∈ (mulVecRepresentation (sectorGauge D Λ j)).invariants) ∧
          Ψ = ∑ j ∈ S, sectorEmb d V E j (c j) := by
  constructor
  · intro h
    exact ⟨_, fun j ↦ coeff d V E j Ψ, (mem_physical_iff C Λ Ψ).mp h, eq_sum_sectorEmb Ψ⟩
  · rintro ⟨S, c, hc, rfl⟩
    rw [GaugeSystem.mem_physical_iff]
    intro k
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gauge_sectorEmb, ← mulVecRepresentation_apply, hc j k]

/-! ### Spin-network states -/

variable (d V E) in
/-- **The sector of a labelling** `j : E → ι`: the states `⊗_e End(V_{j_e})` spanned by the states
`|j, a⟩`. -/
def labelSector (j : E → ι) : Submodule ℂ (PureSpace d V E) :=
  LinearMap.range (sectorEmb d V E j)

/-- The gauge action preserves the sector of every labelling. -/
theorem gauge_mem_labelSector (k : V → G) (j : E → ι) {Ψ : PureSpace d V E}
    (hΨ : Ψ ∈ labelSector d V E j) :
    ((pureSystem C Λ).gauge k : Module.End ℂ (PureSpace d V E)) Ψ ∈ labelSector d V E j := by
  obtain ⟨c, rfl⟩ := hΨ
  rw [gauge_sectorEmb]
  exact LinearMap.mem_range_self _ _

/-- **The gauge-invariant states of a sector** are the states of its invariant coefficient
arrays. -/
theorem physical_inf_labelSector (j : E → ι) :
    (pureSystem C Λ).physical ⊓ labelSector d V E j =
      (mulVecRepresentation (sectorGauge D Λ j)).invariants.map (sectorEmb d V E j) := by
  ext Ψ
  constructor
  · rintro ⟨hΨ, c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    have h := (mem_physical_iff C Λ _).mp hΨ j
    rwa [coeff_sectorEmb] at h
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(mem_physical_iff_exists_sum C Λ _).mpr
      ⟨{j}, Pi.single (M := fun j : E → ι ↦ (∀ e, d (j e) × d (j e)) → ℂ) j c,
        fun j' ↦ ?_, ?_⟩,
      LinearMap.mem_range_self _ _⟩
    · by_cases hj : j' = j
      · subst hj
        simpa using hc
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · simp

/-- **The dimension of the gauge-invariant states of a sector** is `Π_v dim Inv_v(j)`, the
product over the vertices of the numbers of independent intertwiners. -/
theorem finrank_physical_inf_labelSector (j : E → ι) :
    Module.finrank ℂ ((pureSystem C Λ).physical ⊓ labelSector d V E j : Submodule ℂ _) =
      ∏ v, Module.finrank ℂ (intertwiners Λ D j v) := by
  rw [physical_inf_labelSector, ← (Submodule.equivMapOfInjective _ (sectorEmb_injective j)
    _).finrank_eq, finrank_invariants_sectorGauge]

variable (d V E) in
/-- **The spin-network state** of a labelling `j` of the links and a family `T` of vertex tensors:
the state of the coefficient array `a ↦ Π_v T_v(a|_v)` of the sector `j`, the row index of every
link contracted with the tensor at its source and the column index with the tensor at its
target. -/
def spinNetwork (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ) : PureSpace d V E :=
  sectorEmb d V E j fun a ↦ ∏ v, T v (vertexEquiv Λ j a v)

/-- **Spin-network states are gauge invariant**: for every labelling and every family of
intertwiners, for any group and any family of representations. -/
theorem spinNetwork_mem_physical (j : E → ι) {T : ∀ v, VertexIdx Λ d j v → ℂ}
    (hT : ∀ v, T v ∈ intertwiners Λ D j v) :
    spinNetwork d V E Λ j T ∈ (pureSystem C Λ).physical :=
  (mem_physical_iff C Λ _).mpr fun j' ↦ by
    by_cases hj : j = j'
    · subst hj
      rw [spinNetwork, coeff_sectorEmb]
      exact prod_mem_invariants_sectorGauge Λ D j hT
    · rw [spinNetwork, coeff_sectorEmb_of_ne hj]
      exact Submodule.zero_mem _

/-- **Spin-network states span the gauge-invariant subspace**: every gauge-invariant state is a
finite combination of spin-network states with intertwiners at every vertex. -/
theorem physical_eq_span_spinNetwork :
    (pureSystem C Λ).physical =
      Submodule.span ℂ {Ψ | ∃ (j : E → ι) (T : ∀ v, VertexIdx Λ d j v → ℂ),
        (∀ v, T v ∈ intertwiners Λ D j v) ∧ Ψ = spinNetwork d V E Λ j T} := by
  refine le_antisymm (fun Ψ hΨ ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_sum_sectorEmb Ψ]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hj := (mem_physical_iff C Λ Ψ).mp hΨ j
    rw [invariants_sectorGauge_eq_span] at hj
    have h := Submodule.apply_mem_span_image_of_mem_span (sectorEmb d V E j) hj
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨j, T, hT, rfl⟩
  · rintro _ ⟨j, T, hT, rfl⟩
    exact spinNetwork_mem_physical C Λ j hT

end RepBasis

end LGT
