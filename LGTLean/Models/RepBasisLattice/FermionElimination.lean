/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.FermionElimination
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Irreducible

/-!
# Elimination of the fermions with links in the representation basis

The fermion elimination of Zohar and Cirac for an arbitrary gauge group `G` with a central
element `z` represented by `-1` on the fermions, such as `U(N)` and `SU(2N)` with `z = -1`
(arXiv:1805.05347, appendix A, lines 466–514), on a lattice whose links are the untruncated links
of the representation basis (`LGT.RepBasis.Coupling.gaugeLink`), for any coupling of the blocks.
The matter at every vertex is any multiplet `m` of fermions in the representation `Dj` of the
link variable, with a Jordan–Wigner string element `τ` such as its parity.

The operator `P_ℓ` is the left translation by `z`, which acts on the block `J` by `D_J(z⁻¹)ᵀ`.
When the blocks are irreducible, Schur's lemma makes `D_J(z)` a scalar `ε_J` for the central
element `z` (`LGT.RepBasis.exists_eq_smul_one_of_mem_center`), so `P_ℓ` is the function `ε_J` of
the representation on the link (`LGT.RepBasisLattice.exists_eliminationSetup_P_eq_electric`). For
`U(N)` it is `e^{iπ Q}` with `Q` the charge of the central `U(1)` in `J` (lines 475–476), for
`SU(2N)` the operator `e^{iπ√(2N(2N-1)) L_0}` of lines 477–499, and for `SU(2)` the sign
`(-1)^{2J}`. The transformed Hamiltonian is that of
`LGT.GaugeSystem.globalConj_fermionicHamiltonian`.

## Main definitions

* `LGT.RepBasis.matrixRepresentation` — the representation of `G` on `ℂ^k` of a homomorphism
  into the matrices, for the irreducibility of the blocks.
* `LGT.RepBasisLattice.system` — the gauge system with links in the representation basis and the
  matter `m` at every vertex.
* `LGT.RepBasisLattice.eliminationSetup` — its fermion elimination.
* `LGT.RepBasisLattice.unitaryRep`, `LGT.RepBasisLattice.specialUnitaryRep`,
  `LGT.RepBasisLattice.specialUnitaryNegOne` — the fundamental representations of `U(N)` and of
  `SU(2N)`, and the central element `-1` of `SU(2N)`.

## Main results

* `LGT.RepBasis.exists_eq_smul_one_of_mem_center` — Schur's lemma for a central element.
* `LGT.RepBasis.Coupling.left_eq_electric` — the left translation by `z` is the function `ε_J`
  of the representation when `D_J(z) = ε_J`.
* `LGT.RepBasisLattice.globalConj_fermionicHamiltonian` — the transformed Hamiltonian.
* `LGT.RepBasisLattice.exists_eliminationSetup_P_eq_electric`,
  `LGT.RepBasisLattice.exists_eliminationSetup_P_eq_electric_unitary`,
  `LGT.RepBasisLattice.exists_eliminationSetup_P_eq_electric_specialUnitary` — `P_ℓ = ε_{J_ℓ}`.
* `LGT.RepBasisLattice.eliminationSetup_vacuum_ne_zero` — the vacuum projection of the modes of
  type II is nonzero.

The fermion sites of `N` colours are not built in the library; the matter `m` is a hypothesis
here, realized for two colours by `LGT.SU2Fermion.matter`. Source: Zohar and Cirac,
arXiv:1805.05347, lines 196–220 and 275–302 and appendix A, lines 466–514.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

section Schur

variable {G : Type*} [Group G] {k : Type*} [Fintype k] [DecidableEq k]

/-- The representation of `G` on `ℂ^k` of a homomorphism into the `k × k` matrices. -/
abbrev matrixRepresentation (ρ : G →* Matrix k k ℂ) : Representation ℂ G (k → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix k k ℂ ≃ₐ[ℂ] Module.End ℂ (k → ℂ)).toRingEquiv.toMonoidHom.comp
    ρ

/-- **Schur's lemma for a central element**: a central element of `G` acts on an irreducible
representation as a scalar. This is why the element `z` of arXiv:1805.05347, lines 471–473, acts
on every block of the link as a sign. -/
theorem exists_eq_smul_one_of_mem_center (ρ : G →* Matrix k k ℂ)
    [(matrixRepresentation ρ).IsIrreducible] {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : ℂ, ρ z = c • 1 := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := matrixRepresentation ρ)).2
      (Representation.IntertwiningMap.centralMul (matrixRepresentation ρ) z hz)
  refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  have h := congrArg (fun f ↦ f v) hc
  simp only [Representation.IntertwiningMap.algebraMap_apply] at h
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact h.symm

end Schur

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}

/-- **The left translation by an element of order two acting as scalars** is a function of the
representation: if `D_J(z) = ε_J` on every block, the left translation by `z` is `ε_J` on the
block `J`. Source: arXiv:1805.05347, lines 471–476 and 495–499. -/
theorem Coupling.left_eq_electric (C : Coupling DJ Dj) {z : G} (hz : z * z = 1) {ε : ι → ℂ}
    (hε : ∀ J, DJ J z = ε J • 1) :
    (C.gaugeLink.left z : Module.End ℂ (Space d)) = electric ε := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  change leftHom DJ z Ψ J = _
  rw [leftHom_apply, electric_apply, hzi, hε]
  simp

/-- For irreducible blocks and a central element `z` of order two, the left translation by `z` is
the function of the representation given by the scalars `D_J(z) = ε_J` of Schur's lemma. -/
theorem Coupling.exists_left_eq_electric [∀ J, (matrixRepresentation (DJ J)).IsIrreducible]
    (C : Coupling DJ Dj) {z : G} (hzc : z ∈ Subgroup.center G) (hz : z * z = 1) :
    ∃ ε : ι → ℂ, (∀ J, DJ J z = ε J • 1) ∧
      (C.gaugeLink.left z : Module.End ℂ (Space d)) = electric ε := by
  choose ε hε using fun J ↦ exists_eq_smul_one_of_mem_center (DJ J) hzc
  exact ⟨ε, hε, C.left_eq_electric hz hε⟩

end RepBasis

namespace RepBasisLattice

open FermionElimination LGT.RepBasis

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {ι : Type*} [DecidableEq ι] {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling DJ Dj) {MM : Type*} [AddCommGroup MM]
  [Module ℂ MM] (m : Matter Dj (Module.End ℂ MM)) {τ : Module.End ℂ MM} (hτ : m.IsJWString τ)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

variable (d MM V E) in
/-- The state space: the matter space `MM` at every vertex and an untruncated link in the
representation basis at every link. -/
abbrev StateSpace : Type _ :=
  (⨂[ℂ] _ : V, MM) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)

/-- **The gauge system with links in the representation basis**: the link of the coupling `C` on
every link and the fermions `m` at every vertex. -/
def system :
    GaugeSystem Λ Dj (fun _ ↦ Module.End ℂ (Space d)) (fun _ ↦ Module.End ℂ MM)
      (Module.End ℂ (StateSpace d MM V E)) :=
  GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) (fun _ ↦ m)

variable [Fintype V] [Fintype E]

/-- **The fermion elimination with links in the representation basis**: the auxiliary modes
with the total parity `∏_v τ_v` as Klein factor, and `P_ℓ` the left translation by an element `z`
with `z² = 1`. Source: arXiv:1805.05347, lines 196–220 and appendix A, lines 466–514. -/
abbrev eliminationSetup (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    Setup O (AuxAlgebra (Module.End ℂ (StateSpace d MM V E)) V E) :=
  (system C m Λ).eliminationSetup (fun _ ↦ τ) z O (fun _ ↦ hτ.mul_self) hz

/-- **`P_ℓ = ε_{J_ℓ}`**: when `D_J(z) = ε_J` on every block, the operator `P_ℓ` is the function
`ε_J` of the representation on the link `ℓ`. Source: arXiv:1805.05347, lines 471–476 and
495–499. -/
theorem eliminationSetup_P (O : LinkOrder Λ) {z : G} (hz : z * z = 1) {ε : ι → ℂ}
    (hε : ∀ J, DJ J z = ε J • 1) (ℓ : E) :
    (eliminationSetup C m hτ Λ O hz).P ℓ =
      physEmb _ V E ((system C m Λ).linkEmb ℓ (electric ε)) := by
  rw [← C.left_eq_electric hz hε]
  rfl

/-- **`P_ℓ` for a central element and irreducible blocks**: `P_ℓ` is the function `ε_J` of the
representation on the link, with `D_J(z) = ε_J` the scalar of Schur's lemma. Source:
arXiv:1805.05347, lines 471–499. -/
theorem exists_eliminationSetup_P_eq_electric [∀ J, (matrixRepresentation (DJ J)).IsIrreducible]
    (O : LinkOrder Λ) {z : G} (hzc : z ∈ Subgroup.center G) (hz : z * z = 1) :
    ∃ ε : ι → ℂ, (∀ J, DJ J z = ε J • 1) ∧ ∀ ℓ, (eliminationSetup C m hτ Λ O hz).P ℓ =
      physEmb _ V E ((system C m Λ).linkEmb ℓ (electric ε)) := by
  choose ε hε using fun J ↦ exists_eq_smul_one_of_mem_center (DJ J) hzc
  exact ⟨ε, hε, eliminationSetup_P C m hτ Λ O hz hε⟩

variable [LinearOrder V] {P H : Type*} [Fintype P] [Fintype H]

/-- **The transformed Hamiltonian with links in the representation basis.** For an element `z`
with `z² = 1` and `D(z) = -1` on the fermions, couplings `K` whose mass terms commute with `τ`,
any order of the links and the vacuum projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`
with
`H̃ = Σ_e E_e + Σ_v M_v + Σ_p β_p c_p ξ_p Tr W(p) + Σ_h t_h c_h ξ_h η†_{x_h} W(p_h) η_{y_h}`,
where `ξ` is built from the operators `P_ℓ` of `LGT.RepBasisLattice.eliminationSetup_P`. Source:
arXiv:1805.05347, lines 275–302 and appendix A, lines 466–514. -/
theorem globalConj_fermionicHamiltonian (O : LinkOrder Λ) {z : G} (hDz : Dj z = -1)
    (hz : z * z = 1) (K : (system C m Λ).KogutSusskind P H) (hmass : ∀ v, Commute τ (K.mass v)) :
    (eliminationSetup C m hτ Λ O hz).globalConj
        (physEmb _ V E (K.fermionicHamiltonian fun _ ↦ τ)) *
        (eliminationSetup C m hτ Λ O hz).vacuum =
      (∑ e, physEmb _ V E ((system C m Λ).linkEmb e (K.electric e)) +
        (∑ v, physEmb _ V E ((system C m Λ).matterEmb v (K.mass v)) +
          (∑ p, (K.plaquetteCoupling p * O.pathCoeff (K.plaquette p).2) •
              ((eliminationSetup C m hτ Λ O hz).pathXi (K.plaquette p).2 *
                physEmb _ V E ((system C m Λ).wilsonLoop (K.plaquette p).2)) +
            ∑ h, (K.hopCoupling h * O.pathCoeff (K.hop h).2.2) •
              ((eliminationSetup C m hτ Λ O hz).pathXi (K.hop h).2.2 *
                (system C m Λ).etaHopping (fun _ ↦ τ) (K.hop h).2.2)))) *
        (eliminationSetup C m hτ Λ O hz).vacuum :=
  (system C m Λ).globalConj_fermionicHamiltonian (fun _ ↦ τ) z hDz (fun _ ↦ hτ) K hmass
    (Setup.ffDag_mul_vacuum _)

omit [LinearOrder V] in
/-- **The vacuum projection of the modes of type II is nonzero** when the matter space is a
nontrivial free module and the link space is nontrivial. Source: arXiv:1805.05347,
lines 205–220 and 257–265. -/
theorem eliminationSetup_vacuum_ne_zero [Module.Free ℂ MM] [Nontrivial MM]
    [Nontrivial (Space d)] (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    (eliminationSetup C m hτ Λ O hz).vacuum ≠ 0 := by
  have := SU2Lattice.nontrivial_tensor_of_free (V := V) (E := E) (MM := MM) (ML := Space d)
  exact (system C m Λ).eliminationSetup_vacuum_ne_zero (fun _ ↦ τ) z O _ hz

/-! ### `U(N)` and `SU(2N)` -/

section Unitary

variable (n) in
/-- The fundamental representation of `U(N)`, for `N` the cardinality of `n`. -/
abbrev unitaryRep : Matrix.unitaryGroup n ℂ →* Matrix n n ℂ :=
  (Matrix.unitaryGroup n ℂ).subtype

theorem unitaryRep_neg_one : unitaryRep n (-1) = -1 :=
  rfl

theorem neg_one_mem_center_unitaryGroup : (-1 : Matrix.unitaryGroup n ℂ) ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.2 fun g ↦ by rw [mul_neg_one, neg_one_mul]

theorem neg_one_mul_neg_one_unitaryGroup : (-1 : Matrix.unitaryGroup n ℂ) * -1 = 1 := by
  rw [neg_one_mul, neg_neg]

variable (n) in
/-- The fundamental representation of `SU(N)`, for `N` the cardinality of `n`. -/
abbrev specialUnitaryRep : Matrix.specialUnitaryGroup n ℂ →* Matrix n n ℂ :=
  (Matrix.specialUnitaryGroup n ℂ).subtype

/-- **The central element `-1` of `SU(2N)`**: `det(-1) = (-1)^{2N} = 1`. Source:
arXiv:1805.05347, lines 477–499. -/
def specialUnitaryNegOne (h : Even (Fintype.card n)) : Matrix.specialUnitaryGroup n ℂ :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by simp), by rw [Matrix.det_neg, h.neg_one_pow]; simp⟩⟩

theorem specialUnitaryRep_specialUnitaryNegOne (h : Even (Fintype.card n)) :
    specialUnitaryRep n (specialUnitaryNegOne h) = -1 :=
  rfl

theorem specialUnitaryNegOne_mem_center (h : Even (Fintype.card n)) :
    specialUnitaryNegOne h ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext (by
    change (g : Matrix n n ℂ) * -1 = -1 * g
    rw [mul_neg_one, neg_one_mul])

theorem specialUnitaryNegOne_mul_self (h : Even (Fintype.card n)) :
    specialUnitaryNegOne h * specialUnitaryNegOne h = 1 :=
  Subtype.ext (by
    change (-1 : Matrix n n ℂ) * -1 = 1
    rw [neg_one_mul, neg_neg])

end Unitary

omit [LinearOrder V] in
/-- **`P_ℓ` for `U(N)`**: for links in the representation basis with irreducible blocks, the
operator `P_ℓ` of the central element `-1` is the scalar `ε_J` of `-1` in the representation on
the link, `e^{iπ Q}` for the charge `Q` of the central `U(1)`.
With `LGT.RepBasisLattice.unitaryRep_neg_one`, `LGT.RepBasisLattice.globalConj_fermionicHamiltonian`
applies. Source: arXiv:1805.05347, lines 471–476. -/
theorem exists_eliminationSetup_P_eq_electric_unitary
    {DJ : ∀ J, Matrix.unitaryGroup n ℂ →* Matrix (d J) (d J) ℂ}
    [∀ J, (matrixRepresentation (DJ J)).IsIrreducible] (C : Coupling DJ (unitaryRep n))
    (m : Matter (unitaryRep n) (Module.End ℂ MM)) (hτ : m.IsJWString τ) (O : LinkOrder Λ) :
    ∃ ε : ι → ℂ, (∀ J, DJ J (-1) = ε J • 1) ∧
      ∀ ℓ, (eliminationSetup C m hτ Λ O neg_one_mul_neg_one_unitaryGroup).P ℓ =
        physEmb _ V E ((system C m Λ).linkEmb ℓ (electric ε)) :=
  exists_eliminationSetup_P_eq_electric C m hτ Λ O neg_one_mem_center_unitaryGroup _

omit [LinearOrder V] in
/-- **`P_ℓ` for `SU(2N)`**: for links in the representation basis with irreducible blocks, the
operator `P_ℓ` of the central element `-1` is the sign `ε_J` of `-1` in the representation on the
link. With `LGT.RepBasisLattice.specialUnitaryRep_specialUnitaryNegOne`,
`LGT.RepBasisLattice.globalConj_fermionicHamiltonian` applies. Source: arXiv:1805.05347,
lines 477–499. -/
theorem exists_eliminationSetup_P_eq_electric_specialUnitary (h : Even (Fintype.card n))
    {DJ : ∀ J, Matrix.specialUnitaryGroup n ℂ →* Matrix (d J) (d J) ℂ}
    [∀ J, (matrixRepresentation (DJ J)).IsIrreducible] (C : Coupling DJ (specialUnitaryRep n))
    (m : Matter (specialUnitaryRep n) (Module.End ℂ MM)) (hτ : m.IsJWString τ)
    (O : LinkOrder Λ) :
    ∃ ε : ι → ℂ, (∀ J, DJ J (specialUnitaryNegOne h) = ε J • 1) ∧
      ∀ ℓ, (eliminationSetup C m hτ Λ O (specialUnitaryNegOne_mul_self h)).P ℓ =
        physEmb _ V E ((system C m Λ).linkEmb ℓ (electric ε)) :=
  exists_eliminationSetup_P_eq_electric C m hτ Λ O (specialUnitaryNegOne_mem_center h) _

end RepBasisLattice

end LGT

end
