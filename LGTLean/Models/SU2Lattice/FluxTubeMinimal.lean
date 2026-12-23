/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCut
import LGTLean.Models.SU2Lattice.FluxTubeNonzero
import LGTLean.Net.WeightVectors
import LGTLean.Realization.SU2Wigner

/-!
# The strong-coupling flux tube minimizes the electric energy between two charges

In the strong-coupling limit the Kogut–Susskind Hamiltonian reduces to its electric part
`H_E = Σ_e f(J_e)`, a function of the representation on every link of the representation basis
`⊕_J V_J ⊗ V_J^*`. With a static charge in the fundamental representation at `x` and the
opposite charge at `y`, the source asserts that "the minimal energy is obtained for the direct
line": every eigenvalue of `H_E` in this sector is at least `(g²/2) C₂(r) dist(x, y)`, attained by
the flux tube along a shortest path (arXiv:1503.02312v2, lines 1131–1157). This file proves it on
any finite lattice, for any group and any charge on which a central element acts nontrivially,
and for untruncated `SU(2)` with fermionic matter.

## The argument

`H_E` is diagonal in the configurations `r : E → ι` of irreducible representations on the links:
the projections `P_r = ⊗_e P_{r e}` (`LGT.RepBasis.configProj`) commute with `H_E` and with the
gauge transformations, `H_E P_r = (Σ_e f(r e)) P_r`, and every state is the finite sum of its
components `P_r Ψ` (`LGT.RepBasis.sum_configProj`, `LGT.RepBasis.exists_projTensor_eq`). An
eigenvalue of `H_E` on a nonzero state is therefore the energy `Σ_e f(r e)` of a configuration
`r` with `P_r Ψ ≠ 0`, and `P_r Ψ` lies in the same charge sector as `Ψ`.

Let `z` be an element of the gauge group acting as a scalar `χ_J` on every block `J`, for instance
a central element of a compact group with irreducible blocks, here `-1 ∈ SU(2)` with
`χ_J = (-1)^{2J}`. Let `z` act on the matter at `x` by a scalar `ω ≠ 1` and trivially on the matter
at every vertex other than `x` and `y`: a static charge whose `N`-ality is not trivial. For a set
`A` of vertices with `x ∈ A`, `y ∉ A`, the gauge transformation equal to `z` on `A` and `1`
elsewhere acts on a link inside `A` by `D_J(z⁻¹)ᵀ Ψ D_J(z)ᵀ = Ψ`, on a link outside `A` trivially,
on a boundary link by `χ_{r e}^{±1}`, and on the matter by `ω`. If every boundary link of `A`
carries a block with `χ_{r e} = 1`, a gauge-invariant `P_r Ψ` equals `ω P_r Ψ`, so it vanishes
(`LGT.RepBasis.configProj_eq_zero_of_cut`). Hence the links with `χ_{r e} ≠ 1` meet every cut
separating `x` from `y`, and there are at least `φ(y) - φ(x)` of them for every potential `φ` of
slope at most one (`LGT.Lattice.sub_le_card_of_forall_cut`). If `f(J) ≥ c` whenever `χ_J ≠ 1`,
and `f ≥ 0`, the eigenvalue is at least `c (φ(y) - φ(x))`.

For `SU(2)` with `z = -1`, `f(k) = (g²/2) (k/2)(k/2 + 1)` and `c = (g²/2) · 3/4`; the matter at a
vertex carries the charge of `z` through the parity `(-1)^{n_v}` (`secondQ (-1)` is the parity),
so the sector of the two charges is that of the states with odd fermion number at `x` and even
fermion number at every vertex other than `x` and `y`. The string `ψ†_x W(p) ψ_y |Ω_φ⟩` along a
path of length `φ(y) - φ(x)` lies in this sector and attains the bound
(`LGT.SU2Lattice.Untruncated.fermionHopping_vacuum_charges`).

The argument uses only the centre, so it is the statement that flux of nontrivial `N`-ality
cannot end. For a charge on which the centre acts trivially the bound fails in general: for the
two-dimensional representation `r` of the symmetric group `S₃`, which is self-dual with
`r ⊗ r ⊗ r` containing the trivial representation, a loop of flux `r` around a plaquette through
`x` screens the charge at a cost independent of `dist(x, y)`. This is formalized in
`LGTLean/Examples/S3Screening.lean`: the screened state on a rectangle has the eigenvalue
`8 f(r)` at every distance (`LGT.S3Screening.screenedState_rectangle`), so no linear bound holds
(`LGT.S3Screening.not_forall_le_eigenvalue`), and the centre of `S₃` is trivial
(`LGT.S3Screening.eq_one_of_matterEmb_charge`). Hence the hypothesis is the action of a central
element, not the nontriviality of the charge alone.

**Corrected (false-source, flux-tube minimality):** line 1136 of the source, read for a general
representation `r`, is refuted by the `S₃` counterexample and by adjoint charges of `SU(2)`
(`LGTLean/Examples/SU2AdjointScreening.lean`); the permanent corrected statement assumes a central
element acting nontrivially on the charge. See
`docs/paper-gaps/zcr16_flux_tube_minimality.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1095–1157, in particular line 1136
("The minimal energy is obtained for the direct line") and lines 1150–1157
(`E₀ = (g²/2) C₂(r) R`). The source asserts the minimality; the argument by the centre and cuts is
ours.

**Scope restriction (normalization and basis):** the `SU(2)` statements use the link variable of
`LGT.SU2Irreps.normCoupling`, as in `FluxTube.lean`; the minimality only uses the
representations on the blocks and is insensitive to the coupling. See
`docs/paper-gaps/su2_monomial_coupling.tex`.

## Main definitions

* `LGT.RepBasis.configProj` — the projection onto a configuration of representations on the
  links.

## Main results

* `LGT.RepBasis.configProj_eq_zero_of_cut` — a configuration whose boundary links of some cut
  separating the charges are all neutral under `z` does not occur in a state of the sector.
* `LGT.RepBasis.exists_mem_cut_of_configProj_ne_zero` — the links of an occurring configuration
  that are charged under `z` meet every cut separating the charges.
* `LGT.RepBasis.le_sum_of_configProj_ne_zero` — every configuration occurring in a state of the
  sector has energy at least `c (φ(y) - φ(x))`.
* `LGT.RepBasis.exists_eigenvalue_eq_and_le` — **every eigenvalue of `H_E` in the sector is at
  least `c (φ(y) - φ(x))`**, for any group and matter.
* `LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le` — for untruncated `SU(2)` with
  fermions: at least `(g²/2) · (3/4) · (φ(y) - φ(x))`.
* `LGT.SU2Lattice.Untruncated.fermionHopping_vacuum_charges`,
  `LGT.SU2Lattice.Untruncated.hasEigenvector_electric_fermionHopping_vacuum` — the string lies
  in the sector and is an eigenvector with eigenvalue `(g²/2) · (3/4) · |p|`, so a path of length
  `φ(y) - φ(x)` attains the bound.
-/

open scoped Matrix TensorProduct
open ManyBody

noncomputable section

namespace LGT

/-- Two linear maps on a tensor product of tensor products agree once they agree on the products
of product states. -/
theorem tensor_ext_tprod {𝕜 : Type*} [CommSemiring 𝕜] {V E : Type*} {MM : V → Type*}
    {ML : E → Type*} [∀ v, AddCommMonoid (MM v)] [∀ v, Module 𝕜 (MM v)]
    [∀ e, AddCommMonoid (ML e)] [∀ e, Module 𝕜 (ML e)] {N : Type*} [AddCommMonoid N]
    [Module 𝕜 N] {A B : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e) →ₗ[𝕜] N}
    (h : ∀ m l, A (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      B (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l)) : A = B := by
  refine TensorProduct.ext' fun a b ↦ ?_
  induction a using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod c' l =>
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, h]
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb']
  | add a a' ha ha' => rw [TensorProduct.add_tmul, map_add, map_add, ha, ha']

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

/-! ### Functions of the representation on one link -/

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem blockProj_apply (J : ι) (Ψ : Space d) (K : ι) :
    blockProj d J Ψ K = if K = J then Ψ K else 0 := by
  by_cases h : K = J <;> simp [blockProj, h]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- A function of the representation on the block `J` is the scalar `f J`. -/
theorem electric_mul_blockProj_eq (f : ι → ℂ) (J : ι) :
    electric f * blockProj d J = f J • blockProj d J := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun K ↦ ?_
  by_cases h : K = J
  · subst h
    simp [blockProj_apply]
  · simp [blockProj_apply, h]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The projections onto the blocks of a finite set sum to the projection onto these blocks. -/
theorem sum_blockProj (F : Finset ι) :
    ∑ J ∈ F, blockProj d J = electric fun J ↦ if J ∈ F then 1 else 0 := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun K ↦ ?_
  simp only [LinearMap.sum_apply, DFinsupp.finsetSum_apply, blockProj_apply, electric_apply]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The projection onto the blocks of `F` fixes a state supported on `F`. -/
theorem electric_indicator_eq_self [∀ J (X : Matrix (d J) (d J) ℂ), Decidable (X ≠ 0)]
    {F : Finset ι} {Ψ : Space d} (hΨ : Ψ.support ⊆ F) :
    electric (fun J ↦ if J ∈ F then 1 else 0) Ψ = Ψ := by
  refine DFinsupp.ext fun K ↦ ?_
  rw [electric_apply]
  split_ifs with hK
  · exact one_smul _ _
  · rw [zero_smul]
    exact (DFinsupp.notMem_support_iff.mp fun h ↦ hK (hΨ h)).symm

variable {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ}

omit [DecidableEq ι] in
/-- If `z` acts on the block `J` as the scalar `χ`, the left and right translations by `z`
together act trivially on that block. -/
theorem transpose_inv_mul_mul_transpose {z : G} {J : ι} {χ : ℂ} (hz : D J z = χ • 1)
    (X : Matrix (d J) (d J) ℂ) : (D J z⁻¹)ᵀ * X * (D J z)ᵀ = X := by
  have h : χ • D J z⁻¹ = 1 := by
    rw [← Matrix.mul_one (D J z⁻¹), ← Matrix.mul_smul, ← hz, ← map_mul, inv_mul_cancel, map_one]
  rw [hz, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.smul_mul, ← Matrix.transpose_smul, h, Matrix.transpose_one, Matrix.one_mul]

/-- **A gauge transformation by `z` or `1` at the ends of a link fixes a block on which `z` acts
as a scalar**, if it is the same at both ends or `z` acts trivially on the block. -/
theorem leftRight_blockProj (C : Coupling D Dj) {z : G} {J : ι} {χ : ℂ} (hz : D J z = χ • 1)
    {a b : G} (ha : a = z ∨ a = 1) (hb : b = z ∨ b = 1) (hab : a = b ∨ χ = 1) (Ψ : Space d) :
    (C.gaugeLink.leftRight (a, b) : Module.End ℂ (Space d)) (blockProj d J Ψ) =
      blockProj d J Ψ := by
  have key : (D J a⁻¹)ᵀ * Ψ J * (D J b)ᵀ = Ψ J := by
    have hz1 : χ = 1 → D J z = 1 := fun h ↦ by rw [hz, h, one_smul]
    have hzi : χ = 1 → D J z⁻¹ = 1 := fun h ↦ by
      have := map_mul (D J) z⁻¹ z
      rw [inv_mul_cancel, map_one, hz1 h, Matrix.mul_one] at this
      exact this.symm
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a b
    · exact transpose_inv_mul_mul_transpose hz _
    · rcases hab with h | h
      · rw [h]; simp
      · rw [hzi h]; simp
    · rcases hab with h | h
      · rw [← h]; simp
      · rw [hz1 h]; simp
    · simp
  refine DFinsupp.ext fun K ↦ ?_
  simp only [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply, Coupling.gaugeLink,
    MonoidHom.coe_toHomUnits, leftHom_apply, rightHom_apply, blockProj_apply]
  split_ifs with h
  · subst h
    rw [← Matrix.mul_assoc, key]
  · simp

/-! ### Configurations of representations on the links -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

variable (d MM) in
/-- **The projection onto a configuration `r` of irreducible representations on the links**:
the projection `P_{r e}` onto the block `r e` on every link `e`, the identity on the matter. -/
def configProj (r : E → ι) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :=
  LinearMap.lTensor _ (PiTensorProduct.map fun e ↦ blockProj d (r e))

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem configProj_tprod (r : E → ι) (m : ∀ v, MM v) (l : E → Space d) :
    configProj d MM r (PiTensorProduct.tprod ℂ m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ l) =
      PiTensorProduct.tprod ℂ m ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ blockProj d (r e) (l e) := by
  rw [configProj, LinearMap.lTensor_tmul, PiTensorProduct.map_tprod]

variable (d MM E) in
/-- The projection onto the configurations with values in a finite set `F` of blocks. -/
def projTensor (F : Finset ι) : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :=
  LinearMap.lTensor _ (PiTensorProduct.map fun _ : E ↦ electric (d := d)
    fun J ↦ if J ∈ F then 1 else 0)

omit [DecidableEq V] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The configuration projections with values in `F` sum to the projection onto `F`.** -/
theorem sum_configProj [Fintype E] (F : Finset ι) :
    ∑ r ∈ Fintype.piFinset fun _ : E ↦ F, configProj d MM r = projTensor d E MM F := by
  refine tensor_ext_tprod fun m l ↦ ?_
  have hl : (fun e ↦ electric (fun J ↦ if J ∈ F then (1 : ℂ) else 0) (l e)) =
      fun e ↦ ∑ J ∈ F, blockProj d J (l e) := by
    funext e
    rw [← sum_blockProj, LinearMap.sum_apply]
  rw [LinearMap.sum_apply, projTensor, LinearMap.lTensor_tmul, PiTensorProduct.map_tprod]
  simp only [configProj_tprod]
  rw [hl, MultilinearMap.map_sum_finset, TensorProduct.tmul_sum]

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem projTensor_apply_of_subset {F F' : Finset ι} (h : F ⊆ F')
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)} (hΨ : projTensor d E MM F Ψ = Ψ) :
    projTensor d E MM F' Ψ = Ψ := by
  have hmul : projTensor d E MM F' * projTensor d E MM F = projTensor d E MM F := by
    rw [projTensor, projTensor, ← LinearMap.lTensor_mul, ← PiTensorProduct.map_mul]
    congr 2
    funext e
    rw [electric_mul_electric]
    congr 1
    funext J
    simp only [Pi.mul_apply]
    split_ifs <;> simp_all [Finset.subset_iff]
  rw [← hΨ, ← Module.End.mul_apply, hmul]

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **Every state involves finitely many blocks**: it is fixed by the projection onto the
configurations with values in some finite set of blocks. -/
theorem exists_projTensor_eq [Finite E] (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :
    ∃ F : Finset ι, projTensor d E MM F Ψ = Ψ := by
  classical
  have := Fintype.ofFinite E
  induction Ψ using TensorProduct.inductionOn with
  | tmul a b =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod c l =>
      refine ⟨Finset.univ.biUnion fun e ↦ (l e).support, ?_⟩
      rw [projTensor, TensorProduct.tmul_smul, map_smul, LinearMap.lTensor_tmul,
        PiTensorProduct.map_tprod]
      congr 3
      funext e
      exact electric_indicator_eq_self
        (Finset.subset_biUnion_of_mem (fun e ↦ (l e).support) (Finset.mem_univ e))
    | add b b' hb hb' =>
      obtain ⟨F, hF⟩ := hb
      obtain ⟨F', hF'⟩ := hb'
      refine ⟨F ∪ F', ?_⟩
      rw [TensorProduct.tmul_add, map_add,
        projTensor_apply_of_subset Finset.subset_union_left hF,
        projTensor_apply_of_subset Finset.subset_union_right hF']
  | add a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨F', hF'⟩ := hb
    refine ⟨F ∪ F', ?_⟩
    rw [map_add, projTensor_apply_of_subset Finset.subset_union_left hF,
      projTensor_apply_of_subset Finset.subset_union_right hF']

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- A nonzero state has a nonzero component in some configuration of representations. -/
theorem exists_configProj_ne_zero [Finite E]
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)} (hΨ : Ψ ≠ 0) :
    ∃ r : E → ι, configProj d MM r Ψ ≠ 0 := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨F, hF⟩ := exists_projTensor_eq Ψ
  by_contra h
  push Not at h
  apply hΨ
  rw [← hF, ← sum_configProj, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun r _ ↦ h r

/-! ### The configuration projections in the gauge system -/

variable (C : Coupling D Dj) (matter : ∀ v, Matter Dj (Module.End ℂ (MM v)))

/-- An operator of a link that commutes with the projection onto `r e` commutes with the
configuration projection. -/
theorem commute_linkEmb_configProj (r : E → ι) (e : E) {K : Module.End ℂ (Space d)}
    (hK : Commute K (blockProj d (r e))) :
    Commute ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).linkEmb e K)
      (configProj d MM r) := by
  refine tensor_ext_tprod fun m l ↦ ?_
  simp only [Module.End.mul_apply, configProj_tprod, GaugeSystem.tensor_linkEmb_tprod]
  congr 2
  funext e'
  by_cases h : e' = e
  · subst h
    simp only [Function.update_self]
    exact LinearMap.congr_fun hK.eq (l e')
  · simp [Function.update_of_ne h]

/-- A link operator that is a scalar on the block `r e` multiplies the configuration projection
by that scalar. -/
theorem linkEmb_mul_configProj (r : E → ι) (e : E) {K : Module.End ℂ (Space d)} {c : ℂ}
    (hK : K * blockProj d (r e) = c • blockProj d (r e)) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).linkEmb e K * configProj d MM r =
      c • configProj d MM r := by
  refine tensor_ext_tprod fun m l ↦ ?_
  rw [Module.End.mul_apply, configProj_tprod, GaugeSystem.tensor_linkEmb_tprod,
    LinearMap.smul_apply, configProj_tprod, ← TensorProduct.tmul_smul]
  congr 1
  have h : K (blockProj d (r e) (l e)) = c • blockProj d (r e) (l e) :=
    LinearMap.congr_fun hK (l e)
  rw [h, MultilinearMap.map_update_smul]
  congr 1
  exact congrArg _ (Function.update_eq_self e _)

/-- Matter operators commute with the configuration projections. -/
theorem commute_matterEmb_configProj (r : E → ι) (v : V) (K : Module.End ℂ (MM v)) :
    Commute ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v K)
      (configProj d MM r) := by
  refine tensor_ext_tprod fun m l ↦ ?_
  simp only [Module.End.mul_apply, configProj_tprod, GaugeSystem.tensor_matterEmb_tprod]

/-- **The configuration projections are gauge invariant.** -/
theorem commute_gauge_configProj [Fintype V] [Fintype E] (r : E → ι) (g : V → G) :
    Commute ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
        Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)))
      (configProj d MM r) := by
  refine tensor_ext_tprod fun m l ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, configProj_tprod,
    GaugeSystem.tensor_gauge_tprod, GaugeSystem.tensor_gauge_tprod, configProj_tprod]
  congr 2
  funext e
  have hc : Commute (C.gaugeLink.leftRight (g (Λ.src e), g (Λ.dst e)) :
      Module.End ℂ (Space d)) (blockProj d (r e)) :=
    C.gaugeLink.commute_leftRight_of_mem_invariants (electric_mem_invariants C _) _
  exact LinearMap.congr_fun hc.eq (l e)

/-- **The electric term on a configuration** is its energy `Σ_e f(r e)`, and it commutes with
the configuration projection. -/
theorem electric_mul_configProj [Fintype E] (f : ι → ℂ) (r : E → ι) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric (fun _ ↦ electric f) *
        configProj d MM r = (∑ e, f (r e)) • configProj d MM r ∧
      Commute ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric
        (fun _ ↦ electric f)) (configProj d MM r) := by
  refine ⟨?_, ?_⟩
  · rw [GaugeSystem.electric, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ ↦
      linkEmb_mul_configProj Λ C matter r e (electric_mul_blockProj_eq f (r e))
  · rw [GaugeSystem.electric]
    exact Commute.sum_left _ _ _ fun e _ ↦
      commute_linkEmb_configProj Λ C matter r e (commute_electric f _)

/-- **The gauge transformation by `z` on a region**, applied after a configuration projection whose
boundary links of the region carry blocks on which `z` acts trivially, acts on the matter only. -/
theorem gauge_region_mul_configProj [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) (A : Set V) [DecidablePred (· ∈ A)] (r : E → ι)
    (hA : ∀ e, (Λ.src e ∈ A ↔ Λ.dst e ∉ A) → χ (r e) = 1) :
    ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge
        (fun v ↦ if v ∈ A then z else 1) :
        Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) * configProj d MM r =
      configProj d MM r * Finset.univ.noncommProd
        (fun v ↦ (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
          ((matter v).charge (if v ∈ A then z else 1)))
        (fun _ _ _ _ h ↦ (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matter_commute h _ _)
      := by
  refine tensor_ext_tprod fun m l ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, configProj_tprod,
    GaugeSystem.tensor_gauge_tprod]
  erw [GaugeSystem.tensor_noncommProd_matterEmb_tprod Λ _ matter
    (fun v ↦ ((matter v).charge (if v ∈ A then z else 1) : Module.End ℂ (MM v)))]
  rw [configProj_tprod]
  simp only [Finset.mem_univ, ite_true]
  congr 2
  funext e
  refine leftRight_blockProj C (hz (r e)) (by split_ifs <;> simp) (by split_ifs <;> simp) ?_ _
  by_cases hs : Λ.src e ∈ A <;> by_cases ht : Λ.dst e ∈ A
  · exact Or.inl (by simp [hs, ht])
  · exact Or.inr (hA e (by simp [hs, ht]))
  · exact Or.inr (hA e (by simp [hs, ht]))
  · exact Or.inl (by simp [hs, ht])

/-- **No configuration with a neutral cut occurs in the sector of two charges.** Let `z` act on
every block `J` as a scalar `χ J`, on the matter of a gauge-invariant state `Ψ` at `x` by `ω ≠ 1`,
and trivially on the matter at every vertex other than `x` and `y`. If every boundary link of a
set `A` of vertices with `x ∈ A`, `y ∉ A` carries in the configuration `r` a block on which `z`
acts trivially, then `P_r Ψ = 0`. -/
theorem configProj_eq_zero_of_cut [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {x y : V} {ω : ℂ} (hω : ω ≠ 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ)
    (r : E → ι) (A : Set V) (hxA : x ∈ A) (hyA : y ∉ A)
    (hA : ∀ e, (Λ.src e ∈ A ↔ Λ.dst e ∉ A) → χ (r e) = 1) :
    configProj d MM r Ψ = 0 := by
  classical
  have hM : Finset.univ.noncommProd
      (fun v ↦ (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
        ((matter v).charge (if v ∈ A then z else 1)))
      (fun _ _ _ _ h ↦ (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matter_commute h _ _)
      Ψ = ω • Ψ := by
    refine (noncommProd_apply_eq_smul _ _ _ Ψ (fun v ↦ if v = x then ω else 1) ?_).trans ?_
    swap
    · simp
    intro v _
    by_cases hvA : v ∈ A
    · by_cases hvx : v = x
      · subst hvx
        simpa [hvA] using hx
      · simpa [hvA, hvx] using hv v hvx (fun h ↦ hyA (h ▸ hvA))
    · have hvx : v ≠ x := fun h ↦ hvA (h ▸ hxA)
      simp [hvA, hvx]
  have hg : ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge
      (fun v ↦ if v ∈ A then z else 1) :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) (configProj d MM r Ψ) =
      configProj d MM r Ψ := by
    rw [← Module.End.mul_apply, (commute_gauge_configProj Λ C matter r _).eq,
      Module.End.mul_apply, hΨ]
  have h1 := LinearMap.congr_fun (gauge_region_mul_configProj Λ C matter hz A r hA) Ψ
  rw [Module.End.mul_apply, Module.End.mul_apply, hg, hM, map_smul] at h1
  have h2 : (ω - 1) • configProj d MM r Ψ = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hω)

/-- **The charged links meet every cut between the charges.** In a configuration `r` that occurs in
a gauge-invariant state on which `z` acts at `x` by `ω ≠ 1` and trivially at every vertex other
than `x` and `y`, the boundary of every set `A` of vertices with `x ∈ A`, `y ∉ A` contains a link
whose block carries a nontrivial charge under `z`. This is a statement on the set of links alone,
with no energies. Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem exists_mem_cut_of_configProj_ne_zero [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {x y : V} {ω : ℂ} (hω : ω ≠ 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ)
    {r : E → ι} (hr : configProj d MM r Ψ ≠ 0) (A : Set V) (hxA : x ∈ A) (hyA : y ∉ A) :
    ∃ e, χ (r e) ≠ 1 ∧ (Λ.src e ∈ A ↔ Λ.dst e ∉ A) := by
  by_contra! h
  refine hr (configProj_eq_zero_of_cut Λ C matter hz hω hΨ hx hv r A hxA hyA fun e he ↦ ?_)
  by_contra hχ
  rcases h e hχ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact he.mp h1 h2
  · exact h1 (he.mpr h2)

/-- **Every configuration occurring in the sector of two charges costs at least
`c (φ(y) - φ(x))`.** Let `z` act on every block `J` as a scalar `χ J`, and let the electric energy
`f` be nonnegative and at least `c ≥ 0` on every block on which `z` acts nontrivially. Let `Ψ` be
gauge invariant, with `z` acting at `x` by `ω ≠ 1` and trivially at every vertex other than `x`
and `y`. Then every configuration `r` with `P_r Ψ ≠ 0` has energy `Σ_e f(r e)` at least
`c (φ(y) - φ(x))` for every potential `φ` of slope at most one: the links carrying blocks charged
under `z` meet every cut separating `x` from `y`. Source: arXiv:1503.02312v2, lines 1131–1157. -/
theorem le_sum_of_configProj_ne_zero [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf0 : ∀ J, 0 ≤ f J)
    (hfc : ∀ J, χ J ≠ 1 → c ≤ f J) {x y : V} {ω : ℂ} (hω : ω ≠ 1) (φ : V → ℤ)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ)
    {r : E → ι} (hr : configProj d MM r Ψ ≠ 0) :
    c * ((φ y - φ x : ℤ) : ℝ) ≤ ∑ e, f (r e) := by
  classical
  -- the links carrying flux charged under `z` meet every cut
  set T := Finset.univ.filter fun e ↦ χ (r e) ≠ 1
  have hcut : ∀ A : Set V, x ∈ A → y ∉ A → ∃ e ∈ T, (Λ.src e ∈ A ↔ Λ.dst e ∉ A) := by
    intro A hxA hyA
    obtain ⟨e, he, h⟩ :=
      exists_mem_cut_of_configProj_ne_zero Λ C matter hz hω hΨ hx hv hr A hxA hyA
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, h⟩
  have hcard := Lattice.sub_le_card_of_forall_cut Λ T φ hφ hcut
  calc c * ((φ y - φ x : ℤ) : ℝ) ≤ c * T.card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hc
    _ = T.card • c := by rw [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ T, f (r e) := Finset.card_nsmul_le_sum _ _ _ fun e he ↦
        hfc _ (Finset.mem_filter.mp he).2
    _ ≤ ∑ e, f (r e) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun e _ _ ↦ hf0 _

/-- **The flux tube minimizes the electric energy between two charges.** Let `z` act on every
block `J` as a scalar `χ J`, and let the electric energy `f` be nonnegative and at least `c ≥ 0` on
every block on which `z` acts nontrivially. Let `Ψ` be a gauge-invariant eigenvector of
`H_E = Σ_e f(J_e)` on which `z` acts at `x` by `ω ≠ 1` and trivially at every vertex other than
`x` and `y`: a static charge at `x`, of nontrivial `N`-ality, and its partner at `y`. Then the
eigenvalue is real and at least `c (φ(y) - φ(x))` for every potential `φ` of slope at most one,
in particular at least `c · dist(x, y)`. Source: arXiv:1503.02312v2, lines 1131–1157. -/
theorem exists_eigenvalue_eq_and_le [Fintype V] [Fintype E] {z : G} {χ : ι → ℂ}
    (hz : ∀ J, D J z = χ J • 1) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf0 : ∀ J, 0 ≤ f J)
    (hfc : ∀ J, χ J ≠ 1 → c ≤ f J) {x y : V} {ω : ℂ} (hω : ω ≠ 1) (φ : V → ℤ)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)}
    (hΨ : ∀ g, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ = Ψ)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb x
      ((matter x).charge z) Ψ = ω • Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y → (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).matterEmb v
      ((matter v).charge z) Ψ = Ψ)
    {a : ℂ} (ha : Module.End.HasEigenvector
      ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric
        (fun _ ↦ electric fun J ↦ (f J : ℂ))) a Ψ) :
    ∃ t : ℝ, a = t ∧ c * ((φ y - φ x : ℤ) : ℝ) ≤ t := by
  classical
  set S := GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter
  obtain ⟨r, hr⟩ := exists_configProj_ne_zero (MM := MM) ha.2
  obtain ⟨hHP, hcomm⟩ := electric_mul_configProj Λ C matter (fun J ↦ (f J : ℂ)) r
  -- the eigenvalue is the energy of the configuration `r`
  have heq : a = ∑ e, (f (r e) : ℂ) := by
    have h1 : configProj d MM r (S.electric (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ) =
        a • configProj d MM r Ψ := by
      rw [Module.End.mem_eigenspace_iff.mp ha.1, map_smul]
    rw [← Module.End.mul_apply, ← hcomm.eq, hHP, LinearMap.smul_apply] at h1
    have h2 : (a - ∑ e, (f (r e) : ℂ)) • configProj d MM r Ψ = 0 := by
      rw [sub_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hr)
  exact ⟨∑ e, f (r e), by rw [heq]; push_cast; rfl,
    le_sum_of_configProj_ne_zero Λ C matter hz hc hf0 hfc hω φ hφ hΨ hx hv hr⟩

end RepBasis

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The second quantization of the central element `-1` is the fermion parity `(-1)^{n_v}`: the
matter at a vertex carries the charge of the centre through its parity. -/
theorem secondQ_neg_one : SU2Fermion.secondQ (-1) = SU2Fermion.parity := by
  refine LinearMap.ext fun p ↦ ?_
  simp [SU2Fermion.secondQ_apply, Matrix.det_neg, Matrix.neg_mulVec]

/-- The electric energy `(g²/2) j (j + 1)` of a real coupling is real. -/
theorem casimir_ofReal (g2 : ℝ) :
    casimir (g2 : ℂ) = fun k : ℕ ↦ ((g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) : ℝ) : ℂ) := by
  funext k
  simp [casimir]

/-- **The flux tube minimizes the electric energy of untruncated `SU(2)` between two charges.**
Let `G` contain an element `z` with `D z = -1`, as `SU(2)` does. Let `Ψ` be a gauge-invariant
eigenvector of `H_E = (g²/2) Σ_e J_e (J_e + 1)` with odd fermion number at `x`, even fermion
number at every vertex other than `x` and `y`, and `g² ≥ 0`: the sector of a fundamental charge
at `x` and its partner at `y`. Then its eigenvalue is real and at least
`(g²/2) · (3/4) · (φ(y) - φ(x))` for every potential `φ` of slope at most one, in particular at
least `(g²/2) C₂(½) dist(x, y)`. Source: arXiv:1503.02312v2, lines 1131–1157 (line 1136, "The
minimal energy is obtained for the direct line"). -/
theorem exists_eigenvalue_eq_and_le [Fintype V] [Fintype E] {z : G} (hz : D z = -1) {g2 : ℝ}
    (hg : 0 ≤ g2) {x y : V} (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    (hx : (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity Ψ = -Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v SU2Fermion.parity Ψ = Ψ)
    {a : ℂ} (ha : Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
      (fun _ ↦ LGT.RepBasis.electric (casimir g2))) a Ψ) :
    ∃ t : ℝ, a = t ∧ g2 / 2 * (3 / 4) * ((φ y - φ x : ℤ) : ℝ) ≤ t := by
  rw [casimir_ofReal] at ha
  have hpar : ((SU2Fermion.matter D).charge z : Module.End ℂ SU2Fermion.Site) =
      SU2Fermion.parity := by
    change SU2Fermion.secondQ (D z) = _
    rw [hz, secondQ_neg_one]
  refine LGT.RepBasis.exists_eigenvalue_eq_and_le Λ (normCoupling D hD)
    (fun _ ↦ SU2Fermion.matter D) (z := z) (χ := fun k ↦ (-1 : ℂ) ^ k)
    (f := fun k : ℕ ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun k ↦ by rw [irrep_apply, hz, rep_neg_one]) (by positivity) (fun k ↦ by positivity)
    (fun k hk ↦ ?_) (ω := -1) (by norm_num) φ hφ hΨ (by rw [hpar, neg_one_smul]; exact hx)
    (fun v hvx hvy ↦ by rw [hpar]; exact hv v hvx hvy) ha
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hk
    · exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable [Fintype V] [Fintype E]

include hD in
/-- An even matter state is invariant under every gauge transformation of determinant one. -/
theorem secondQ_of_parity {p : SU2Fermion.Site} (hp : SU2Fermion.parity p = p) (g : G) :
    SU2Fermion.secondQ (D g) p = p := by
  have h2 : p.2.1 = 0 := by
    have h := congrArg (fun q : SU2Fermion.Site ↦ q.2.1) hp
    simp only [SU2Fermion.parity_apply] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply] at hi
    simp only [Pi.zero_apply]
    linear_combination (-1 / 2 : ℂ) * hi
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [h2]
  · simp [hD]

variable [LinearOrder V]

/-- **The string is gauge invariant** when the matter state is even at every vertex. -/
theorem gauge_fermionHopping_vacuum {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (g : V → G) {x y : V} (p : Λ.Path x y) :
    ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  set S := RepBasis.system D (normCoupling D hD) Λ
  set u := S.gauge g
  have h := S.conj_gauge_fermionHopping (τ := τ) (fun _ ↦ SU2Fermion.parity_mem_invariants D) g p
  rw [conjAlgEquiv_apply] at h
  calc (u : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        (S.fermionHopping τ p (vacuum φ))
      = (↑u * S.fermionHopping τ p * ↑u⁻¹ * ↑u) (vacuum φ) := by
        rw [Units.inv_mul_cancel_right, Module.End.mul_apply]
    _ = S.fermionHopping τ p (vacuum φ) := by
        rw [h, Module.End.mul_apply,
          gauge_vacuum D hD Λ (fun v g ↦ secondQ_of_parity D hD (hpar v) g) g]

omit [Fintype E] in
/-- **The parity of the string at a vertex**: for an even matter state, the fermion parity at `w`
multiplies `ψ†_x W(p) ψ_y |Ω_φ⟩` by `-1` once for each of `x`, `y` equal to `w`. -/
theorem matterEmb_parity_fermionHopping_vacuum {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (w : V) {x y : V} (p : Λ.Path x y) :
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb w SU2Fermion.parity
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      ((if x = w then -1 else 1) * (if y = w then -1 else 1) : ℂ) •
        (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  set S := RepBasis.system D (normCoupling D hD) Λ
  set u : V → Module.End ℂ SU2Fermion.Site := fun v ↦ if v = w then SU2Fermion.parity else 1
  set ζ : V → ℂ := fun v ↦ if v = w then -1 else 1
  have hphase : ∀ v (A : Module.End ℂ SU2Fermion.Site),
      SU2Fermion.parity * A = -(A * SU2Fermion.parity) → IsPhased (u v) (ζ v) A := by
    intro v A hA
    by_cases hv : v = w
    · simp [IsPhased, u, ζ, hv, hA]
    · simp [IsPhased, u, ζ, hv]
  have h := S.isPhased_jwStringOn_fermionHopping τ u ζ ζ
    (fun v ↦ by by_cases hv : v = w <;> simp [u, hv])
    (fun v a ↦ hphase v _ (SU2Fermion.parity_anticomm_cdag a))
    (fun v a ↦ hphase v _ (SU2Fermion.parity_anticomm_c a)) p
  have hΓ : S.jwStringOn u Finset.univ = S.matterEmb w SU2Fermion.parity := by
    have h1 : S.jwStringOn u (Finset.univ.erase w) = 1 := by
      unfold GaugeSystem.jwStringOn
      refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun v hv ↦ ?_).trans (one_pow _)
      simp only [u, Finset.ne_of_mem_erase hv, ↓reduceIte, map_one]
    rw [S.jwStringOn_univ_eq (τ := u) w, h1, mul_one]
    simp [u]
  have hvac : S.matterEmb w SU2Fermion.parity (vacuum φ) = vacuum φ := by
    have := GaugeSystem.tensor_matterEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) w SU2Fermion.parity φ (fun _ : E ↦ linkVacuum) (c := 1)
      (by rw [hpar, one_smul])
    rwa [one_smul] at this
  rw [← Module.End.mul_apply, ← hΓ, h, LinearMap.smul_apply, Module.End.mul_apply, hΓ, hvac]

/-- **The string attains the bound.** For `x ≠ y` and a matter state even at every vertex, the
string `ψ†_x W(p) ψ_y |Ω_φ⟩` is gauge invariant, odd at `x` and `y`, and even elsewhere: it lies
in the sector of `LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le`. When it is a
nonzero eigenvector of `H_E` (for a path followed forwards, with `φ` empty at `x` and doubly
occupied at `y`, `hasEigenvector_strongCoupling_fermionHopping_vacuum` with `m = 0`), its
eigenvalue `(g²/2) · (3/4) · |p|` equals the bound for a path of length `φ(y) - φ(x)`. Source:
arXiv:1503.02312v2, footnote lines 1141–1145 and lines 1150–1157. -/
theorem fermionHopping_vacuum_charges {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) ∧
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      -(RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) ∧
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb y SU2Fermion.parity
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      -(RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) ∧
    ∀ v, v ≠ x → v ≠ y → (RepBasis.system D (normCoupling D hD) Λ).matterEmb v
        SU2Fermion.parity ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p
          (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  refine ⟨fun g ↦ gauge_fermionHopping_vacuum D hD Λ hpar g p, ?_, ?_, fun v hvx hvy ↦ ?_⟩
  · rw [matterEmb_parity_fermionHopping_vacuum D hD Λ hpar]
    simp [Ne.symm hxy]
  · rw [matterEmb_parity_fermionHopping_vacuum D hD Λ hpar]
    simp [hxy]
  · rw [matterEmb_parity_fermionHopping_vacuum D hD Λ hpar]
    simp [Ne.symm hvx, Ne.symm hvy]

/-- **The string is an eigenvector of `H_E` with the minimal energy.** For a path from `x ≠ y`
followed forwards along distinct links and a nonzero even matter state, empty at `x` and doubly
occupied at `y`, which is an eigenvector of the fermion number at every vertex, the string
`ψ†_x W(p) ψ_y |Ω_φ⟩` is a nonzero eigenvector of `H_E` with eigenvalue `(g²/2) · (3/4) · |p|`.
It lies in the sector of two charges (`fermionHopping_vacuum_charges`), so for a path of length
`φ(y) - φ(x)` it attains the bound of `exists_eigenvalue_eq_and_le`. Source:
arXiv:1503.02312v2, lines 1131–1157. -/
theorem hasEigenvector_electric_fermionHopping_vacuum (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.IsForwardSimple) (hxy : x ≠ y) {φ : V → SU2Fermion.Site} {k : V → ℂ}
    (hk : ∀ v, siteNumber (φ v) = k v • φ v) (hφ : ∀ v, φ v ≠ 0)
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (hx : (φ x).1 ≠ 0) (hy : (φ y).2.2 ≠ 0) :
    Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))) (g2 / 2 * (3 / 4) * p.length)
      ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) := by
  simpa using hasEigenvector_strongCoupling_fermionHopping_vacuum D hD Λ g2 0 p hp hxy hk hφ hpar
    hx hy

end Untruncated

end SU2Lattice

end LGT

end
