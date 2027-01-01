/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Thermal.FluxEntropy
import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Sites.Cut
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# The area law for thermal states of lattice gauge theories

A finite system of sites (links and matter), with a local conservation law at the vertices: at every
vertex `u` the charges of the sites in its star add up to a given value in an abelian group `G`. For
`G = ℤ` or `ℤ_N` this is Gauss' law of a `U(1)` or `ℤ_N` gauge theory with static charges. The
thermal state is the Gibbs state on the configurations that obey the law.

* `LGT.Thermal.GaussLaw`: the conservation law, and `LGT.Thermal.GaussLaw.IsPhysical` the
  configurations that obey it.
* `LGT.Thermal.GaussLaw.boundary D`: the vertices whose star contains sites of the region `D` and
  sites outside. A configuration of `D` and one of the complement fit together exactly when each
  obeys the law inside and their fluxes at the boundary vertices agree
  (`LGT.Thermal.GaussLaw.isPhysical_cut_iff`).
* `LGT.Thermal.GaussLaw.regionMutualInformation_le` and
  `LGT.Thermal.GaussLaw.fluxEntropy_le_regionMutualInformation`: the mutual information `I(D : Dᶜ)`
  of the thermal state at the inverse temperature `β` satisfies

  `S_flux(D) ≤ I(D : Dᶜ) ≤ S_flux(D) + 2 β ∑_{i across the boundary} ‖Φ_i‖`,

  where `S_flux(D)` is the Shannon entropy of the fluxes at the boundary vertices.
* `LGT.Thermal.GaussLaw.regionMutualInformation_le_card_mul_log`: for a finite group,
  `S_flux(D) ≤ |∂D| log |G|`.
* `LGT.Thermal.GaussLaw.regionMutualInformation_le_sum_log`: for `G = ℤ`, the flux entropy is at
  most `∑_{u ∈ ∂D} (1 + log (3 + 2 ⟨|d_u|⟩))` with the mean absolute flux at the boundary vertices.

There is no assumption on the temperature, the coupling, the gap or the dimension.

For spin systems, where there is no conservation law and no flux entropy, the upper bound is due to
Wolf, Verstraete, Hastings and Cirac, arXiv:0704.3906. The sectors of the flux through the boundary
are those of Van Acoleyen, Bultinck, Haegeman, Marien, Scholz and Verstraete, arXiv:1511.04369, who
study what part of the entanglement can be distilled. The two-sided bound and the estimates of the
flux entropy are the library's own. The electric energies act on single sites and do not appear in
the bound, whatever their size.

The mutual information is that of the tensor product of the spaces of all sites, in which the
gauge-invariant states are a subspace. Matter is bosonic: fermions need the graded tensor product.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix ManyBody

noncomputable section

namespace LGT

namespace Thermal

variable {V U G : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] [Fintype U] [AddCommGroup G] [DecidableEq G]

/-- **Gauss' law on a system of sites.** The sites are the links and the matter sites. The basis
vector `x` of the site `s` carries the charge `charge u s x` in the abelian group `G` at the vertex
`u`: plus or minus the electric flux for the links that end at `u`, and the matter charge for the
site at `u`. The physical configurations have the total charge `background u` at every vertex. -/
structure GaussLaw (X : V → Type*) (U G : Type*) [AddCommGroup G] where
  /-- The charge at the vertex `u` of the basis vector `x` of the site `s`. -/
  charge : U → (s : V) → X s → G
  /-- The static charges. -/
  background : U → G
  /-- The sites with a charge at the vertex `u`. -/
  star : U → Finset V
  /-- The other sites have no charge at `u`. -/
  charge_eq_zero : ∀ u, ∀ s ∉ star u, ∀ x, charge u s x = 0

namespace GaussLaw

variable (𝒢 : GaussLaw X U G)

/-- The configurations that obey Gauss' law. -/
def IsPhysical (σ : Config X) : Prop := ∀ u, ∑ s, 𝒢.charge u s (σ s) = 𝒢.background u

instance : DecidablePred 𝒢.IsPhysical := fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- **The electric flux out of the region `D`** through its boundary, for a configuration of `D`:
the total charge in `D` at every vertex. -/
def regionFlux (D : Finset V) (x : RegionConfig X D) (u : U) : G := ∑ s, 𝒢.charge u s.1 (x s)

/-- The flux into the complement of the region `D`, for a configuration of the complement. -/
def complFlux (D : Finset V) (y : ComplConfig X D) (u : U) : G :=
  𝒢.background u - ∑ s, 𝒢.charge u s.1 (y s)

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [Fintype U] [DecidableEq G] in
/-- **Gauss' law says that the flux out of a region is the flux into its complement.** -/
theorem isPhysical_cut_iff (D : Finset V) (z : RegionConfig X D × ComplConfig X D) :
    𝒢.IsPhysical ((cutEquiv X D).symm z) ↔ 𝒢.regionFlux D z.1 = 𝒢.complFlux D z.2 := by
  rw [IsPhysical, funext_iff]
  refine forall_congr' fun u ↦ ?_
  rw [regionFlux, complFlux, eq_sub_iff_add_eq, ← Fintype.sum_subtype_add_sum_subtype (· ∈ D)]
  have h1 (s : {s // s ∈ D}) : (cutEquiv X D).symm z s.1 = z.1 s :=
    cutEquiv_symm_apply_mem z.1 z.2 s.2
  have h2 (s : {s // s ∉ D}) : (cutEquiv X D).symm z s.1 = z.2 s :=
    cutEquiv_symm_apply_not_mem z.1 z.2 s.2
  simp only [h1, h2]
  exact iff_of_eq (by congr!)

/-- **The boundary of a region**: the vertices with sites on both sides of the cut. -/
def boundary (D : Finset V) : Finset U := crossingTerms 𝒢.star D

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [DecidableEq G] in
/-- **The flux out of a region passes through its boundary.** At the other vertices it is the same
for all configurations that occur: it vanishes if the vertex is outside, and it is the static
charge if the vertex is inside. -/
theorem regionFlux_eq_of_notMem_boundary {D : Finset V} {u : U} (hu : u ∉ 𝒢.boundary D)
    {x x' : RegionConfig X D} {y y' : ComplConfig X D} (h : 𝒢.regionFlux D x = 𝒢.complFlux D y)
    (h' : 𝒢.regionFlux D x' = 𝒢.complFlux D y') :
    𝒢.regionFlux D x u = 𝒢.regionFlux D x' u := by
  rw [boundary, mem_crossingTerms, not_and_or] at hu
  push Not at hu
  rcases hu with hu | hu
  · have h1 (x : RegionConfig X D) : 𝒢.regionFlux D x u = 0 :=
      Finset.sum_eq_zero fun s _ ↦ 𝒢.charge_eq_zero u s.1 (fun hs ↦ hu s.1 hs s.2) _
    rw [h1, h1]
  · have h1 (y : ComplConfig X D) : 𝒢.complFlux D y u = 𝒢.background u := by
      rw [complFlux, Finset.sum_eq_zero fun s _ ↦
        𝒢.charge_eq_zero u s.1 (fun hs ↦ s.2 (hu s.1 hs)) _, sub_zero]
    rw [congrFun h u, congrFun h' u, h1, h1]

/-- **The thermal state** of the Hamiltonian `H` among the configurations that obey Gauss' law,
`P e^{-H} / Tr (P e^{-H})` with the projection `P` on them. The inverse temperature is part of
`H`. -/
def thermalState (H : Matrix (Config X) (Config X) ℂ) : Matrix (Config X) (Config X) ℂ :=
  constrainedGibbs 𝒢.IsPhysical H

end GaussLaw

/-- **The mutual information of a region and its complement** in the state `ρ`. -/
def regionMutualInformation (ρ : Matrix (Config X) (Config X) ℂ) (D : Finset V) : ℝ :=
  mutualInformation (cutOperator D ρ)

namespace GaussLaw

variable (𝒢 : GaussLaw X U G)

/-- **The entropy of the electric flux through the boundary of the region** `D` in the state `ρ`. -/
def fluxEntropy (ρ : Matrix (Config X) (Config X) ℂ) (D : Finset V) : ℝ :=
  labelEntropy (𝒢.regionFlux D) (cutOperator D ρ)

theorem cutOperator_thermalState (H : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    cutOperator D (𝒢.thermalState H) =
      constrainedGibbs (fun z ↦ 𝒢.regionFlux D z.1 = 𝒢.complFlux D z.2) (cutOperator D H) := by
  have h := constrainedGibbs_submatrix (cutEquiv X D).symm 𝒢.IsPhysical H
  refine Eq.trans h ?_
  congr!
  exact 𝒢.isPhysical_cut_iff D _

variable {𝒢} {H : Matrix (Config X) (Config X) ℂ} {D : Finset V}

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [Fintype U] [DecidableEq G] in
theorem exists_regionFlux_eq (hne : ∃ σ, 𝒢.IsPhysical σ) :
    ∃ x y, 𝒢.regionFlux D x = 𝒢.complFlux D y := by
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨_, _, (𝒢.isPhysical_cut_iff D (cutEquiv X D σ)).1 (by rwa [Equiv.symm_apply_apply])⟩

theorem posSemidef_thermalState (hne : ∃ σ, 𝒢.IsPhysical σ) (hH : H.IsHermitian) :
    (𝒢.thermalState H).PosSemidef :=
  have : Nonempty {σ // 𝒢.IsPhysical σ} := nonempty_subtype.2 hne
  posSemidef_constrainedGibbs hH

theorem trace_thermalState (hne : ∃ σ, 𝒢.IsPhysical σ) (hH : H.IsHermitian) :
    (𝒢.thermalState H).trace = 1 :=
  have : Nonempty {σ // 𝒢.IsPhysical σ} := nonempty_subtype.2 hne
  trace_constrainedGibbs hH

/-- **The mutual information is at least the entropy of the flux** through the boundary, at every
temperature and for every Hamiltonian. -/
theorem fluxEntropy_le_regionMutualInformation (hne : ∃ σ, 𝒢.IsPhysical σ) (hH : H.IsHermitian) :
    𝒢.fluxEntropy (𝒢.thermalState H) D ≤ regionMutualInformation (𝒢.thermalState H) D := by
  rw [fluxEntropy, regionMutualInformation, cutOperator_thermalState]
  exact labelEntropy_le_mutualInformation_constrainedGibbs (hH.submatrix _)
    (exists_regionFlux_eq hne)

omit [Fintype U] [AddCommGroup G] [DecidableEq G] in
/-- **The Hamiltonian in the coordinates of the cut** is a sum of terms on the region, of terms on
the complement and of the terms across the boundary. -/
theorem exists_cutOperator_hamiltonian_eq {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (Φ : ManyBody.Interaction X S) (D : Finset V) : ∃ A B,
      cutOperator D Φ.hamiltonian = A ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) +
        (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ B +
          cutOperator D (∑ i ∈ crossingTerms S D, Φ.term i) := by
  classical
  have h (i : ι) (hi : i ∉ crossingTerms S D) : ∃ A B,
      cutOperator D (Φ.term i) = A ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) +
        (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ B := by
    rw [mem_crossingTerms, not_and_or] at hi
    push Not at hi
    rcases hi with hi | hi
    · obtain ⟨B, hB⟩ := exists_eq_one_kronecker_of_mem_supportedOperators
        (Finset.disjoint_left.2 hi) (Φ.mem i)
      refine ⟨0, B, ?_⟩
      rw [zero_kronecker, zero_add, hB]
      ext x y
      simp
    · obtain ⟨K, hK⟩ := mem_supportedOperators_iff_exists_eq_place.1
        (supportedOperators_mono (show S i ⊆ D from hi) (Φ.mem i))
      exact ⟨K, 0, by rw [kronecker_zero, add_zero, hK, cutOperator_place]⟩
  have h1 : ∃ A B, cutOperator D (∑ i ∈ (crossingTerms S D)ᶜ, Φ.term i) =
      A ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) +
        (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ B := by
    refine Finset.sum_induction _ (fun M ↦ ∃ A B, cutOperator D M =
      A ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) +
        (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ B) ?_ ?_ fun i hi ↦
        h i (Finset.mem_compl.1 hi)
    · rintro M M' ⟨A, B, h⟩ ⟨A', B', h'⟩
      refine ⟨A + A', B + B', ?_⟩
      rw [add_kronecker, kronecker_add, add_add_add_comm, ← h, ← h']
      rfl
    · exact ⟨0, 0, by rw [zero_kronecker, kronecker_zero, add_zero]; rfl⟩
  obtain ⟨A, B, h1⟩ := h1
  refine ⟨A, B, ?_⟩
  rw [← h1, ManyBody.LocalInteraction.hamiltonian, ← Finset.sum_compl_add_sum (crossingTerms S D)]
  rfl

/-- **The mutual information of a region and its complement** in the thermal state is at most the
entropy of the flux through the boundary plus twice the norm of the terms across the boundary. -/
theorem regionMutualInformation_le {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (Φ : ManyBody.Interaction X S) (hne : ∃ σ, 𝒢.IsPhysical σ) (hΦ : Φ.hamiltonian.IsHermitian)
    (β : ℝ) (D : Finset V) :
    regionMutualInformation (𝒢.thermalState (β • Φ.hamiltonian)) D ≤
      𝒢.fluxEntropy (𝒢.thermalState (β • Φ.hamiltonian)) D +
        2 * |β| * ∑ i ∈ crossingTerms S D, ‖Φ.term i‖ := by
  obtain ⟨A, B, hAB⟩ := exists_cutOperator_hamiltonian_eq Φ D
  have hH : (cutOperator D (β • Φ.hamiltonian)).IsHermitian :=
    IsHermitian.submatrix (hΦ.smul (IsSelfAdjoint.all β)) _
  have h1 : cutOperator D (β • Φ.hamiltonian) =
      (β • A) ⊗ₖ (1 : Matrix (ComplConfig X D) (ComplConfig X D) ℂ) +
        (1 : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) ⊗ₖ (β • B) +
          β • cutOperator D (∑ i ∈ crossingTerms S D, Φ.term i) := by
    rw [smul_kronecker, kronecker_smul, ← smul_add, ← smul_add, ← hAB]
    rfl
  have h2 := mutualInformation_constrainedGibbs_le hH h1 (exists_regionFlux_eq (𝒢 := 𝒢) hne)
  have h3 : ‖β • cutOperator D (∑ i ∈ crossingTerms S D, Φ.term i)‖ ≤
      |β| * ∑ i ∈ crossingTerms S D, ‖Φ.term i‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact (norm_submatrix_le_of_injective (cutEquiv X D).symm.injective _).trans (norm_sum_le _ _)
  rw [fluxEntropy, regionMutualInformation, cutOperator_thermalState]
  linarith

/-- The fluxes that occur in the thermal state agree away from the boundary. -/
theorem eq_of_mem_labelSupport {u : U} (hu : u ∉ 𝒢.boundary D) {q q' : U → G}
    (hq : q ∈ labelSupport (𝒢.regionFlux D) (cutOperator D (𝒢.thermalState H)))
    (hq' : q' ∈ labelSupport (𝒢.regionFlux D) (cutOperator D (𝒢.thermalState H))) :
    q u = q' u := by
  obtain ⟨x, y, rfl, h⟩ := exists_of_mem_labelSupport hq
  obtain ⟨x', y', rfl, h'⟩ := exists_of_mem_labelSupport hq'
  rw [cutOperator_thermalState] at h h'
  exact 𝒢.regionFlux_eq_of_notMem_boundary hu
    (by_contra fun h0 ↦ h (constrainedGibbs_apply_eq_zero (.inl h0)))
    (by_contra fun h0 ↦ h' (constrainedGibbs_apply_eq_zero (.inl h0)))

/-- **The area law for a finite gauge group**: at every temperature and coupling, the mutual
information of a region and its complement is at most `log |G|` for every vertex of the boundary
plus `2 β` times the norm of the terms across the boundary. -/
theorem regionMutualInformation_le_card_mul_log [Fintype G] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (Φ : ManyBody.Interaction X S) (hne : ∃ σ, 𝒢.IsPhysical σ)
    (hΦ : Φ.hamiltonian.IsHermitian) (β : ℝ) (D : Finset V) :
    regionMutualInformation (𝒢.thermalState (β • Φ.hamiltonian)) D ≤
      (𝒢.boundary D).card * Real.log (Fintype.card G) +
        2 * |β| * ∑ i ∈ crossingTerms S D, ‖Φ.term i‖ := by
  have hH : (β • Φ.hamiltonian).IsHermitian := hΦ.smul (IsSelfAdjoint.all β)
  refine (regionMutualInformation_le Φ hne hΦ β D).trans (add_le_add_left ?_ _)
  exact labelEntropy_le_card_mul_log ((posSemidef_thermalState hne hH).submatrix _)
    ((trace_submatrix_equiv _ _).trans (trace_thermalState hne hH))
    fun u hu q hq q' hq' ↦ eq_of_mem_labelSupport hu hq hq'

end GaussLaw

/-! ### Integer fluxes -/

namespace GaussLaw

variable (𝒢 : GaussLaw X U ℤ) {H : Matrix (Config X) (Config X) ℂ} {D : Finset V}

/-- **The mean absolute flux** `⟨|d_u|⟩` out of the region `D` at the vertex `u` in the state
`ρ`. -/
def meanFlux (ρ : Matrix (Config X) (Config X) ℂ) (D : Finset V) (u : U) : ℝ :=
  ∑ σ, (ρ σ σ).re * |((∑ s ∈ D, 𝒢.charge u s (σ s) : ℤ) : ℝ)|

omit [∀ v, DecidableEq (X v)] [Fintype U] in
theorem labelAbs_cutOperator (ρ : Matrix (Config X) (Config X) ℂ) (D : Finset V) (u : U) :
    labelAbs (𝒢.regionFlux D) (cutOperator D ρ) u = 𝒢.meanFlux ρ D u := by
  rw [labelAbs, meanFlux, ← (cutEquiv X D).sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h : 𝒢.regionFlux D (cutEquiv X D σ).1 u = ∑ s ∈ D, 𝒢.charge u s (σ s) := by
    rw [regionFlux, ← Finset.sum_coe_sort D]
    rfl
  have h' : cutOperator D ρ (cutEquiv X D σ) (cutEquiv X D σ) = ρ σ σ := by
    rw [cutOperator, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [h, h']

variable {𝒢}

/-- **The area law for integer fluxes.** At every temperature and coupling, the mutual information
of a region and its complement is at most `1 + log (3 + 2 ⟨|d_u|⟩)` for every vertex `u` of the
boundary, with the mean absolute flux `⟨|d_u|⟩` there, plus `2 β` times the norm of the terms across
the boundary. The dimension of the link space does not enter. -/
theorem regionMutualInformation_le_sum_log {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (Φ : ManyBody.Interaction X S) (hne : ∃ σ, 𝒢.IsPhysical σ) (hΦ : Φ.hamiltonian.IsHermitian)
    (β : ℝ) (D : Finset V) :
    regionMutualInformation (𝒢.thermalState (β • Φ.hamiltonian)) D ≤
      ∑ u ∈ 𝒢.boundary D,
          (1 + Real.log (3 + 2 * 𝒢.meanFlux (𝒢.thermalState (β • Φ.hamiltonian)) D u)) +
        2 * |β| * ∑ i ∈ crossingTerms S D, ‖Φ.term i‖ := by
  have hH : (β • Φ.hamiltonian).IsHermitian := hΦ.smul (IsSelfAdjoint.all β)
  refine (regionMutualInformation_le Φ hne hΦ β D).trans (add_le_add_left ?_ _)
  refine (labelEntropy_le_sum_log ((posSemidef_thermalState hne hH).submatrix _)
    ((trace_submatrix_equiv _ _).trans (trace_thermalState hne hH))
    fun u hu q hq q' hq' ↦ eq_of_mem_labelSupport hu hq hq').trans_eq ?_
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← labelAbs_cutOperator]; rfl

end GaussLaw

end Thermal

end LGT
