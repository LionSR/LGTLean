/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaussLaw
import LGTLean.Realization.FermionCharge

/-!
# Yang–Mills theory with fermions in the defining representation

Lattice gauge theory of a matrix group `D : G → GL_n(ℂ)` with fermions in the representation `D`:
quantum chromodynamics on a lattice for `SU(3)`. On an arbitrary finite lattice every link
carries the representative functions of the group and every vertex the Fock space of fermions
with `n` colours, and with a Jordan–Wigner ordering of the vertices the Hamiltonian is

`H = (g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†) + Σ_v m_v ψ†_v ψ_v
    + Σ_h ε_h ψ†_{x_h} W(p_h) ψ_{y_h}`.

The masses `m_v` are arbitrary, for instance staggered, `m_v = ±m`, and the hopping terms are
given by paths with coefficients, a Hermitian Hamiltonian listing every path with its reverse
and the conjugate coefficient. The colour charge vanishes on the empty vertex; for `SU(N)` this
is the charge of the source on both sublattices.

**Scope restriction (staggered charge of `U(N)`):** for `U(N)` the source subtracts the charge of a
filled vertex on the odd sublattice, the factor `det(g⁻¹)` of arXiv:1409.3085v2, `theta`
(lines 170–175), which is trivial on `SU(N)` and is not included here. See
`docs/paper-gaps/zb14_staggered_determinant.tex`.

The Hamiltonian is gauge invariant (`LGT.YangMills.commute_gauge_fermionHamiltonian`), the
Gauss-law generators with the colour charge `Q_v(X) = ψ†_v X ψ_v` are constants of motion
(`LGT.YangMills.commute_gauss_fermionHamiltonian`) and represent the Lie algebra
(`LGT.YangMills.gauss_colourCharge_lie`).

Sources: Kogut and Susskind; Zohar and Burrello, arXiv:1409.3085v2, `Hint` (lines 343–351), `mag`,
`electricp` and `gausscharge` (lines 367–407); Zohar, Cirac and Reznik, arXiv:1503.02312v2,
`eq:KS_Ham` (line 699).

## Main definitions

* `LGT.YangMills.fermions`, `LGT.YangMills.colourCharge` — the matter and its charge.
* `LGT.YangMills.fermionCouplings`, `LGT.YangMills.fermionHamiltonian`.

## Main results

* `LGT.YangMills.fermionHamiltonian_eq` — the Hamiltonian as displayed above.
* `LGT.YangMills.commute_gauge_fermionHamiltonian`,
  `LGT.YangMills.commute_gauss_fermionHamiltonian`.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [LinearOrder V] [DecidableEq E]

variable (V) in
/-- Fermions with `n` colours in the representation `D` at every vertex. -/
def fermions (D : G →* Matrix n n ℂ) : V → Matter D (Module.End ℂ (FermionFock.Fock n)) :=
  fun _ ↦ FermionFock.matter D

variable (V) in
/-- **The colour charges** `Q_v(X) = ψ†_v X ψ_v`. -/
def colourCharge (D : G →* Matrix n n ℂ) :
    V → lieAlgebra D →ₗ[ℂ] Module.End ℂ (FermionFock.Fock n) :=
  fun _ ↦ FermionFock.oneBody ∘ₗ (lieAlgebra D).toSubmodule.subtype

omit [LinearOrder V] in
theorem colourCharge_apply (D : G →* Matrix n n ℂ) (v : V) (X : lieAlgebra D) :
    colourCharge V D v X = FermionFock.oneBody X.val :=
  rfl

variable {D : G →* Matrix n n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  (Λ : Lattice V E) {P H : Type*}

/-- **The couplings of Yang–Mills theory with fermions**: the coupling constant `g2 = g²`, the
plaquettes, the masses `m` and the paths of the hopping terms with their coefficients `ε`. -/
def fermionCouplings (hT : IsColourBasis T) (g2 : ℂ) (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℂ)
    (hop : H → Σ x y : V, Λ.Path x y) (ε : H → ℂ) :
    (system Λ (fermions V D)).KogutSusskind (P ⊕ P) H where
  electric _ := (g2 / 2) • casimir T
  electric_mem _ := Subalgebra.smul_mem _ (casimir_mem_invariants hT) _
  mass v := m v • FermionFock.oneBody 1
  mass_mem _ := Subalgebra.smul_mem _ (FermionFock.oneBody_one_mem_invariants D) _
  plaquette := PureFlux.withReverse Λ plaq
  plaquetteCoupling _ := -(1 / (2 * g2))
  hop := hop
  hopCoupling := ε

variable [Fintype V] [Fintype E] [Fintype P] [Fintype H] (hT : IsColourBasis T) (g2 : ℂ)
  (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (ε : H → ℂ)

/-- **The Kogut–Susskind Hamiltonian with fermions.** -/
def fermionHamiltonian :
    Module.End ℂ ((⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (fermionCouplings Λ hT g2 plaq m hop ε).fermionicHamiltonian fun _ ↦ FermionFock.parity

/-- The Hamiltonian as the sum of its electric, magnetic, mass and hopping terms. -/
theorem fermionHamiltonian_eq :
    fermionHamiltonian Λ hT g2 plaq m hop ε =
      (g2 / 2) • ∑ e, (system Λ (fermions V D)).linkEmb e (casimir T) -
        (1 / (2 * g2)) • ∑ p, ((system Λ (fermions V D)).wilsonLoop (plaq p).2 +
          (system Λ (fermions V D)).wilsonLoop (plaq p).2.reverse) +
        ∑ v, m v • (system Λ (fermions V D)).matterEmb v (FermionFock.oneBody 1) +
        ∑ h, ε h • (system Λ (fermions V D)).fermionHopping (fun _ ↦ FermionFock.parity)
          (hop h).2.2 := by
  simp only [fermionHamiltonian, GaugeSystem.KogutSusskind.fermionicHamiltonian_eq,
    fermionCouplings, Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr,
    neg_smul, Finset.sum_neg_distrib, Finset.smul_sum, smul_add, Finset.sum_add_distrib, map_smul]
  abel

/-- **Gauge invariance of the Hamiltonian with fermions.**
Source: arXiv:1409.3085v2, lines 360–367, 397 and 407. -/
theorem commute_gauge_fermionHamiltonian (g : V → G) :
    Commute ((system Λ (fermions V D)).gauge g).val
      (fermionHamiltonian Λ hT g2 plaq m hop ε) :=
  (fermionCouplings Λ hT g2 plaq m hop ε).commute_gauge_fermionicHamiltonian _
    (fun _ ↦ FermionFock.parity_mem_invariants D) g

/-- **The Gauss-law generators commute with the Hamiltonian with fermions**: the divergence of the
electric field plus the colour charge is conserved at every vertex.
Source: arXiv:1409.3085v2, lines 367–375, 397 and 407. -/
theorem commute_gauss_fermionHamiltonian (v : V) (X : lieAlgebra D) :
    Commute (gauss Λ (fermions V D) (colourCharge V D) v X)
      (fermionHamiltonian Λ hT g2 plaq m hop ε) := by
  rw [gauss_apply]
  refine (fermionCouplings Λ hT g2 plaq m hop ε).commute_gauss_fermionicHamiltonian
    (fun _ ↦ isGenerator_gaugeLink X) (fun _ ↦ FermionFock.isGenerator_oneBody D X.val)
    (fun _ ↦ FermionFock.commute_oneBody_parity X.val)
    (fun _ ↦ (commute_casimir_leftGen hT X).symm.smul_right _)
    (fun _ ↦ (commute_casimir_rightGen T X).symm.smul_right _) (fun _ ↦ Commute.smul_right ?_ _) v
  have h := FermionFock.oneBody_mul_oneBody_sub X.val 1
  rwa [Matrix.mul_one, Matrix.one_mul, sub_self, map_zero, sub_eq_zero] at h

omit [Fintype V] in
/-- **The Gauss-law generators with fermions represent the Lie algebra.**
Source: arXiv:1409.3085v2, lines 113–120 and 311–325. -/
theorem gauss_colourCharge_lie (v : V) (X Y : lieAlgebra D) :
    gauss Λ (fermions V D) (colourCharge V D) v X * gauss Λ (fermions V D) (colourCharge V D) v Y -
        gauss Λ (fermions V D) (colourCharge V D) v Y *
          gauss Λ (fermions V D) (colourCharge V D) v X =
      gauss Λ (fermions V D) (colourCharge V D) v ⁅X, Y⁆ :=
  gauss_lie Λ _ (fun _ X Y ↦ FermionFock.oneBody_mul_oneBody_sub X.val Y.val) v X Y

end YangMills

end LGT

end
