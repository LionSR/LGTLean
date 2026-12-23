/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import LGTLean.Net.OrthonormalCoordinateBasis
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Rep.VertexRescaling

/-!
# An orthonormal basis of spin-network states in the representation basis

The pure gauge theory in the representation basis (`LGT.RepBasis.pureSystem`) writes the blocks of
every link in bases `f_a` of the representation spaces, and its states `|j, a⟩` are products of
matrix units `E^{j_e}_{m_e n_e}` in these bases. The inner product of the sources is the one in
which the states `|j m n⟩` built from **orthonormal** bases of the representation spaces are
orthonormal (arXiv:1409.3085v2, lines 93–101). When the orthonormal bases are rescalings
`f_a / w_J(a)` of the bases in which the blocks are written, as the bases `x^α / √α!` of the
monomial bases of `SU(2)`, the orthonormal states of a block are the rescaled matrix units
`(w_J(m) / w_J(n)) E_{mn}`, and the inner product of the state space is
`ManyBody.basisInner` of their product basis `LGT.RepBasis.stateBasis`.

This file proves that **the gauge-invariant subspace has a basis of spin-network states that is
orthonormal for this inner product**, for any group, any family of representations and any
nonzero weights (`LGT.RepBasis.exists_basis_physical_spinNetwork`). The basis is indexed by the
labellings `j : E → ι` of the links together with one of `dim Inv_v(j)` intertwiners at every
vertex, and is infinite as soon as `ι` is.

* A state `|j, a⟩` of matrix units is `Π_v μ_v(a|_v)` times the state of rescaled matrix units,
  where `μ_v` is the vertex weight of `LGT.vertexWeight`
  (`LGT.RepBasis.labelBasis_eq_smul_stateBasis`), so the coordinates of a spin-network state
  `Ψ_{j,T}` in the rescaled basis are the products `Π_v (μ_v T_v)(a|_v)`.
* Spin-network states of different labellings are orthogonal, and
  `⟨Ψ_{j,T} | Ψ_{j,T'}⟩ = Π_v ⟨μ_v T_v | μ_v T'_v⟩` (`LGT.RepBasis.basisInner_spinNetwork`).
* Intertwiner bases orthonormal for the pairing `⟨μ_v T | μ_v T'⟩` exist
  (`LGT.RepBasis.orthonormalIntertwinerBasis`, Gram–Schmidt in `ℂ^X`); the tensors `μ_v T` are
  the intertwiners of the representations written in the rescaled bases
  (`LGT.RepBasis.vertexWeight_mul_orthonormalIntertwinerBasis_mem`), the unitary representations
  when the rescaled bases are orthonormal.
* Their spin-network states are orthonormal and span, sector by sector, the gauge-invariant states
  of the sector, whose dimension is `Π_v dim Inv_v(j)`; hence they form a basis of the
  gauge-invariant subspace (`LGT.RepBasis.orthonormalSpinNetworkBasis`).

Unitarity of the representations is not used: the inner product is defined by the rescaled basis,
and the argument only uses that the gauge transformations preserve every sector.

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier`, orthonormal by the
great orthogonality theorem (lines 93–101), the left and right actions on the link (lines
105–110), and the gauge transformation `gaugetr` with the physical states (lines 356–370).
Haegeman et al., arXiv:1407.1025v2, line 171, relate the projector onto the gauge-invariant
subspace to spin networks (citing Baez, arXiv:gr-qc/9411007). The orthonormal spin-network basis
is not stated as a theorem in the local sources.

## Main definitions

* `LGT.RepBasis.orthonormalIntertwinerBasis` — a basis of the intertwiners `Inv_v(j)`,
  orthonormal in the rescaled coordinates.
* `LGT.RepBasis.orthonormalSpinNetwork` — the spin-network states of these intertwiners.
* `LGT.RepBasis.orthonormalSpinNetworkBasis` — these states as a basis of the gauge-invariant
  subspace.

## Main results

* `LGT.RepBasis.basisInner_spinNetwork`, `LGT.RepBasis.basisInner_spinNetwork_of_ne` — the
  inner products of spin-network states.
* `LGT.RepBasis.basisInner_orthonormalSpinNetworkBasis` — the basis is orthonormal.
* `LGT.RepBasis.exists_basis_physical_spinNetwork` — **the gauge-invariant subspace has an
  orthonormal basis of spin-network states**.
-/

open Matrix ManyBody Module

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {w : ∀ J, d J → ℂ} {bJ : ∀ J, Basis (d J × d J) ℂ (Matrix (d J) (d J) ℂ)}

/-! ### The basis of rescaled matrix units -/

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- **A product of rescaled matrix units**: if the basis of every block consists of the rescaled
matrix units `(w_J(m) / w_J(n)) E_{mn}`, then the product basis `LGT.RepBasis.stateBasis` at the
labelling `j` and the indices `a_e = (m_e, n_e)` is `Π_e w_{j_e}(m_e) / w_{j_e}(n_e)` times the
state `|j, a⟩`. -/
theorem stateBasis_symm_matterLabelEquiv
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ
        (((matterLabelEquiv d E).trans
          (Equiv.sigmaCongrRight fun _ ↦ Equiv.uniqueProd _ _)).symm ⟨j, a⟩) =
      (∏ e, w (j e) (a e).1 / w (j e) (a e).2) • labelBasis d V E ⟨j, a⟩ := by
  classical
  have hl : ∀ e, DFinsupp.basis bJ ⟨j e, a e⟩ =
      (w (j e) (a e).1 / w (j e) (a e).2) • unitBasis d ⟨j e, a e⟩ := fun e ↦ by
    rw [dfinsuppBasis_apply, hb, unitBasis_apply, ← DFinsupp.single_smul, Matrix.smul_single,
      smul_eq_mul, mul_one]
  rw [labelBasis_apply, matterLabelBasis_apply]
  change (Basis.piTensorProduct fun _ : V ↦ Finsupp.basisSingleOne).tensorProduct
    (Basis.piTensorProduct fun _ : E ↦ DFinsupp.basis bJ) (default, fun e ↦ ⟨j e, a e⟩) = _
  rw [Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  simp only [hl]
  rw [MultilinearMap.map_smul_univ, TensorProduct.tmul_smul]

omit [DecidableEq ι] [DecidableEq E] in
variable (Λ : Lattice V E) in
/-- **A state of matrix units in the rescaled basis**: `|j, a⟩` is `Π_v μ_v(a|_v)` times the
corresponding vector of the product basis of rescaled matrix units, `μ_v` the vertex weight. -/
theorem labelBasis_eq_smul_stateBasis (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    labelBasis d V E ⟨j, a⟩ = (∏ v, vertexWeight Λ w j v (vertexEquiv Λ j a v)) •
      stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ
        (((matterLabelEquiv d E).trans
          (Equiv.sigmaCongrRight fun _ ↦ Equiv.uniqueProd _ _)).symm ⟨j, a⟩) := by
  rw [stateBasis_symm_matterLabelEquiv hb, smul_smul, prod_vertexWeight, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun e _ ↦ ?_, one_smul]
  have h1 := hw (j e) (a e).1
  have h2 := hw (j e) (a e).2
  field_simp

/-! ### Inner products of spin-network states -/

variable (Λ : Lattice V E)

/-- **The inner product of two states of sectors** in the basis of rescaled matrix units:
`⟨Σ_a c(a) |j, a⟩ | Σ_{a'} c'(a') |j', a'⟩⟩` is the sum of `conj(c(a) μ(a)) c'(a') μ(a')` over
`(j, a) = (j', a')`, with `μ(a) = Π_v μ_v(a|_v)`. -/
theorem basisInner_sectorEmb (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (j j' : E → ι) (c : (∀ e, d (j e) × d (j e)) → ℂ) (c' : (∀ e, d (j' e) × d (j' e)) → ℂ) :
    basisInner (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ)
        (SectorBasis.sectorEmb (labelBasis d V E) j c)
        (SectorBasis.sectorEmb (labelBasis d V E) j' c') =
      ∑ a, ∑ a', star (c a * ∏ v, vertexWeight Λ w j v (vertexEquiv Λ j a v)) *
        (c' a' * ∏ v, vertexWeight Λ w j' v (vertexEquiv Λ j' a' v)) *
          if (⟨j, a⟩ : Σ j : E → ι, ∀ e, d (j e) × d (j e)) = ⟨j', a'⟩ then 1 else 0 := by
  simp only [SectorBasis.sectorEmb_apply, labelBasis_eq_smul_stateBasis Λ hw hb, smul_smul, map_sum,
    LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, basisInner_basis,
    EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, starRingEnd_apply, RingHom.id_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  ring

omit [DecidableEq ι] [DecidableEq V] in
/-- **Spin-network states of different labellings are orthogonal** for the inner product of the
rescaled matrix units. -/
theorem basisInner_spinNetwork_of_ne (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    {j j' : E → ι} (hj : j ≠ j') (T : ∀ v, VertexIdx Λ d j v → ℂ)
    (T' : ∀ v, VertexIdx Λ d j' v → ℂ) :
    basisInner (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ)
        (spinNetwork d V E Λ j T) (spinNetwork d V E Λ j' T') = 0 := by
  classical
  rw [spinNetwork, spinNetwork, basisInner_sectorEmb Λ hw hb]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hj (congrArg Sigma.fst h)), mul_zero]

omit [DecidableEq ι] in
/-- **The inner product of two spin-network states of one labelling is the product over the
vertices of the inner products of the rescaled intertwiners**:
`⟨Ψ_{j,T} | Ψ_{j,T'}⟩ = Π_v ⟨μ_v T_v | μ_v T'_v⟩`, the coordinate pairing of `ℂ^X`. -/
theorem basisInner_spinNetwork (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (j : E → ι) (T T' : ∀ v, VertexIdx Λ d j v → ℂ) :
    basisInner (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ)
        (spinNetwork d V E Λ j T) (spinNetwork d V E Λ j T') =
      ∏ v, star (vertexWeight Λ w j v * T v) ⬝ᵥ (vertexWeight Λ w j v * T' v) := by
  classical
  rw [spinNetwork, spinNetwork, basisInner_sectorEmb Λ hw hb]
  have h : ∀ a, ∑ a', star ((∏ v, T v (vertexEquiv Λ j a v)) *
      ∏ v, vertexWeight Λ w j v (vertexEquiv Λ j a v)) *
        ((∏ v, T' v (vertexEquiv Λ j a' v)) * ∏ v, vertexWeight Λ w j v (vertexEquiv Λ j a' v)) *
          (if (⟨j, a⟩ : Σ j : E → ι, ∀ e, d (j e) × d (j e)) = ⟨j, a'⟩ then 1 else 0) =
      ∏ v, star ((vertexWeight Λ w j v * T v) (vertexEquiv Λ j a v)) *
        (vertexWeight Λ w j v * T' v) (vertexEquiv Λ j a v) := fun a ↦ by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.prod_mul_distrib, star_prod,
      Pi.mul_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [star_mul, star_mul]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ h a]
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.prod_sum (fun v b ↦ star ((vertexWeight Λ w j v * T v) b) *
    (vertexWeight Λ w j v * T' v) b)]
  exact Fintype.sum_equiv (vertexEquiv Λ j) _ _ fun _ ↦ rfl

/-! ### Orthonormal intertwiners -/

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- **A basis of the intertwiners orthonormal in the rescaled coordinates**: a basis `T_i` of
`Inv_v(j)` with `⟨μ_v T_i | μ_v T_{i'}⟩ = δ_{i i'}` for the coordinate pairing of the tensors at
`v`, chosen by Gram–Schmidt orthonormalization
(`Submodule.exists_basis_star_mul_dotProduct_eq_ite`). -/
def orthonormalIntertwinerBasis (hw : ∀ J a, w J a ≠ 0) (j : E → ι) (v : V) :
    Basis (Fin (finrank ℂ (intertwiners Λ D j v))) ℂ (intertwiners Λ D j v) :=
  (Submodule.exists_basis_star_mul_dotProduct_eq_ite (intertwiners Λ D j v)
    (vertexWeight_ne_zero (Λ := Λ) hw j v)).choose

omit [DecidableEq ι] [Fintype V] in
/-- **The intertwiner basis is orthonormal in the rescaled coordinates.** -/
theorem star_vertexWeight_mul_orthonormalIntertwinerBasis_dotProduct (hw : ∀ J a, w J a ≠ 0)
    (j : E → ι) (v : V) (i i' : Fin (finrank ℂ (intertwiners Λ D j v))) :
    star (vertexWeight Λ w j v *
        (orthonormalIntertwinerBasis Λ D hw j v i : VertexIdx Λ d j v → ℂ)) ⬝ᵥ
      (vertexWeight Λ w j v *
        (orthonormalIntertwinerBasis Λ D hw j v i' : VertexIdx Λ d j v → ℂ)) =
      if i = i' then 1 else 0 :=
  (Submodule.exists_basis_star_mul_dotProduct_eq_ite (intertwiners Λ D j v)
    (vertexWeight_ne_zero (Λ := Λ) hw j v)).choose_spec i i'

omit [DecidableEq ι] [Fintype V] in
/-- **The rescaled basis intertwiners are intertwiners of the rescaled representations**: if
`D'_J(g)_{ab} = (w_J(a) / w_J(b)) D_J(g)_{ab}` is `D_J` written in the rescaled bases, then
`μ_v T_i ∈ Inv_v(D')`, so that the tensors `μ_v T_i` form a basis of the intertwiners of `D'`
orthonormal for the coordinate pairing. -/
theorem vertexWeight_mul_orthonormalIntertwinerBasis_mem {D' : ∀ J, G →* Matrix (d J) (d J) ℂ}
    (hw : ∀ J a, w J a ≠ 0) (hD' : ∀ J g a b, D' J g a b = w J a / w J b * D J g a b)
    (j : E → ι) (v : V) (i : Fin (finrank ℂ (intertwiners Λ D j v))) :
    vertexWeight Λ w j v * (orthonormalIntertwinerBasis Λ D hw j v i : VertexIdx Λ d j v → ℂ) ∈
      intertwiners Λ D' j v := by
  rw [intertwiners_eq_map_vertexWeight hw hD']
  exact Submodule.mem_map_of_mem (orthonormalIntertwinerBasis Λ D hw j v i).2

/-! ### The orthonormal spin-network basis -/

/-- **The orthonormal spin-network states**: for a labelling `j` and a choice `i_v` of a basis
intertwiner at every vertex, the spin-network state of the intertwiners
`LGT.RepBasis.orthonormalIntertwinerBasis`. -/
def orthonormalSpinNetwork (hw : ∀ J a, w J a ≠ 0)
    (p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) : PureSpace d V E :=
  spinNetwork d V E Λ p.1 fun v ↦ orthonormalIntertwinerBasis Λ D hw p.1 v (p.2 v)

/-- **The orthonormal spin-network states are orthonormal** for the inner product in which the
rescaled matrix units are orthonormal. -/
theorem basisInner_orthonormalSpinNetwork (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (p p' : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) :
    basisInner (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ)
        (orthonormalSpinNetwork Λ D hw p) (orthonormalSpinNetwork Λ D hw p') =
      if p = p' then 1 else 0 := by
  obtain ⟨j, i⟩ := p
  obtain ⟨j', i'⟩ := p'
  by_cases hj : j = j'
  · subst hj
    rw [orthonormalSpinNetwork, orthonormalSpinNetwork, basisInner_spinNetwork Λ hw hb]
    simp only [star_vertexWeight_mul_orthonormalIntertwinerBasis_dotProduct, Fintype.prod_boole,
      Sigma.mk.inj_iff, heq_eq_eq, true_and, ← funext_iff]
  · rw [orthonormalSpinNetwork, orthonormalSpinNetwork, basisInner_spinNetwork_of_ne Λ hw hb hj]
    exact (ite_eq_right_iff.mpr fun h ↦ (hj (congrArg Sigma.fst h)).elim).symm

omit [DecidableEq ι] in
/-- The orthonormal spin-network states are linearly independent. -/
theorem linearIndependent_orthonormalSpinNetwork (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n)) :
    LinearIndependent ℂ (orthonormalSpinNetwork Λ D hw) := by
  classical
  exact linearIndependent_of_basisInner_eq_ite _ (basisInner_orthonormalSpinNetwork Λ D hw hb)

variable {D} {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  (C : Coupling D Dj)

/-- **The orthonormal spin-network states span the gauge-invariant subspace.** In every sector
they are `Π_v dim Inv_v(j)` linearly independent gauge-invariant states, as many as the dimension
of the gauge-invariant states of the sector (`LGT.RepBasis.finrank_physical_inf_sector`),
and every gauge-invariant state is a finite sum of gauge-invariant states of sectors. -/
theorem span_orthonormalSpinNetwork (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n)) :
    Submodule.span ℂ (Set.range (orthonormalSpinNetwork Λ D hw)) = (pureSystem C Λ).physical := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact spinNetwork_mem_physical C Λ p.1 fun v ↦ (orthonormalIntertwinerBasis Λ D hw p.1 v _).2
  have hsec : ∀ j, (pureSystem C Λ).physical ⊓ SectorBasis.sector (labelBasis d V E) j ≤
      Submodule.span ℂ (Set.range (orthonormalSpinNetwork Λ D hw)) := by
    intro j
    let g : (∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) → PureSpace d V E :=
      fun i ↦ orthonormalSpinNetwork Λ D hw ⟨j, i⟩
    have hg : LinearIndependent ℂ g := (linearIndependent_orthonormalSpinNetwork Λ D hw hb).comp
      _ fun i i' h ↦ eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have hle : Submodule.span ℂ (Set.range g) ≤
        (pureSystem C Λ).physical ⊓ SectorBasis.sector (labelBasis d V E) j :=
      Submodule.span_le.2 <| by
        rintro _ ⟨i, rfl⟩
        exact ⟨spinNetwork_mem_physical C Λ j fun v ↦ (orthonormalIntertwinerBasis Λ D hw j v _).2,
          LinearMap.mem_range_self _ _⟩
    have : FiniteDimensional ℂ (SectorBasis.sector (labelBasis d V E) j) :=
      LinearMap.finiteDimensional_range _
    have : FiniteDimensional ℂ ((pureSystem C Λ).physical ⊓
        SectorBasis.sector (labelBasis d V E) j : Submodule ℂ (PureSpace d V E)) :=
      Submodule.finiteDimensional_of_le inf_le_right
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hg, Fintype.card_pi, finrank_physical_inf_sector C Λ j]
      simp)
    rw [← heq]
    exact Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨⟨j, i⟩, hi⟩
  intro Ψ hΨ
  rw [SectorBasis.eq_sum_sectorEmb (labelBasis d V E) Ψ]
  refine Submodule.sum_mem _ fun j _ ↦ hsec j ?_
  rw [SectorBasis.inf_sector_eq_map (gauge_labelBasis C Λ) (GaugeSystem.mem_physical_iff _)]
  exact Submodule.mem_map_of_mem ((mem_physical_iff C Λ Ψ).1 hΨ j)

/-- **The orthonormal spin-network basis of the gauge-invariant subspace**: the states
`LGT.RepBasis.orthonormalSpinNetwork`, one for every labelling `j` of the links and every choice
of one of the `dim Inv_v(j)` basis intertwiners at each vertex, form a basis of the
gauge-invariant subspace, orthonormal for the inner product in which the rescaled matrix units are
orthonormal (`LGT.RepBasis.basisInner_orthonormalSpinNetworkBasis`). -/
def orthonormalSpinNetworkBasis (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n)) :
    Basis (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) ℂ (pureSystem C Λ).physical :=
  (Basis.span (linearIndependent_orthonormalSpinNetwork Λ D hw hb)).map
    (LinearEquiv.ofEq _ _ (span_orthonormalSpinNetwork Λ C hw hb))

/-- The vectors of the orthonormal spin-network basis are the orthonormal spin-network states. -/
theorem orthonormalSpinNetworkBasis_apply (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) :
    (orthonormalSpinNetworkBasis Λ C hw hb p : PureSpace d V E) =
      orthonormalSpinNetwork Λ D hw p := by
  rw [orthonormalSpinNetworkBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]

/-- **The orthonormal spin-network basis is orthonormal**: `⟨Ψ_p | Ψ_{p'}⟩ = δ_{p p'}`. -/
theorem basisInner_orthonormalSpinNetworkBasis (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n))
    (p p' : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) :
    basisInner (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ)
        (orthonormalSpinNetworkBasis Λ C hw hb p : PureSpace d V E)
        (orthonormalSpinNetworkBasis Λ C hw hb p') =
      if p = p' then 1 else 0 := by
  rw [orthonormalSpinNetworkBasis_apply, orthonormalSpinNetworkBasis_apply]
  exact basisInner_orthonormalSpinNetwork Λ D hw hb p p'

/-- **The gauge-invariant subspace has an orthonormal basis of spin-network states**: for any
group, any family of representations `D_J` written in bases `f_a`, and the inner product in which
the matrix units of the rescaled bases `f_a / w_J(a)` are orthonormal, there is a basis of the
gauge-invariant states, indexed by the labellings `j` of the links together with a choice of one
of `dim Inv_v(j)` intertwiners at every vertex, that is orthonormal and whose every vector is a
spin-network state `Ψ_{j,T}` with an intertwiner `T_v ∈ Inv_v(j)` at every vertex. -/
theorem exists_basis_physical_spinNetwork (hw : ∀ J a, w J a ≠ 0)
    (hb : ∀ J m n, bJ J (m, n) = Matrix.single m n (w J m / w J n)) :
    ∃ b : Basis (Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v))) ℂ
        (pureSystem C Λ).physical,
      (∀ p p', basisInner
        (stateBasis d (fun _ : V ↦ Unit →₀ ℂ) (fun _ ↦ Finsupp.basisSingleOne) bJ)
          (b p : PureSpace d V E) (b p') = if p = p' then 1 else 0) ∧
        ∀ p : Σ j : E → ι, ∀ v, Fin (finrank ℂ (intertwiners Λ D j v)),
          ∃ T : ∀ v, VertexIdx Λ d p.1 v → ℂ, (∀ v, T v ∈ intertwiners Λ D p.1 v) ∧
            (b p : PureSpace d V E) = spinNetwork d V E Λ p.1 T :=
  ⟨orthonormalSpinNetworkBasis Λ C hw hb, basisInner_orthonormalSpinNetworkBasis Λ C hw hb,
    fun p ↦ ⟨fun v ↦ orthonormalIntertwinerBasis Λ D hw p.1 v (p.2 v),
      fun v ↦ (orthonormalIntertwinerBasis Λ D hw p.1 v (p.2 v)).2,
      orthonormalSpinNetworkBasis_apply Λ C hw hb p⟩⟩

end RepBasis

end LGT
