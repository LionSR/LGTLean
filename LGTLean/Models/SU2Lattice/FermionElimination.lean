/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Untruncated
import LGTLean.Realization.SU2Wigner
import LGTLean.Reduction.FermionElimination.MajoranaVacuum
import LGTLean.Reduction.FermionElimination.SquareOrder
import LGTLean.Reduction.FermionElimination.TorusOrder

/-!
# Elimination of the fermions of `SU(2)` lattice gauge theory

The fermion elimination of Zohar and Cirac applied to `SU(2)` lattice gauge theory with
two-colour fermions, the non-abelian case of the source. On every link the operator `P_ℓ` is the
left translation by the central element `z = -1 ∈ SU(2)`, represented by `D(z) = -1` in the
fundamental representation of the link variable (`P = e^{2πi L_z}`, lines 154–169 of the
source): `P` squares to one, anticommutes with the link variable and its reverse, and commutes
with the electric energy. The string elements are the parities of the two-colour sites, which
commute with the fermion number.

The statements hold for any group `G` mapped into `SL(2, ℂ)` by `D` and any element `z` with
`z² = 1` and `D(z) = -1`, for any lattice whose links join two different vertices and any order
of the links at every vertex, and for two kinds of link:

* the untruncated link in the representation basis of `LGT.SU2Lattice.RepBasis`, for every
  coupling, in particular the Clebsch–Gordan coupling of `LGT.SU2Lattice.Untruncated`. For
  `SU(2)` the operator `P` is `(-1)^{2J}` on the block of spin `J`
  (`LGT.SU2Lattice.Untruncated.left_su2NegOne`);
* the link truncated at `j ≤ ½` of `LGT.SU2Lattice` (five states). The operator `P` is `1` on the
  block `j = 0` and `-1` on the block `j = ½` (`LGT.SU2Half.gaugeLink_left_apply_of_eq_neg_one`);
  it needs no invertibility of the link variable, so the truncation is no obstruction.

For `SU(2)` itself (`LGT.SU2Half.su2Rep`) the element is `LGT.SU2Half.su2NegOne`, the matrix
`-1`. On the square lattice on a rectangle and on a torus with the order `h, v, h', v'` of the
source the sign factors are those of `sgnfactors` and `HBtr`.

The transformed Hamiltonian, projected onto the vacuum of the modes of type II (which is
nonzero), keeps the electric and mass terms, multiplies every Wilson loop by its sign factor and
coefficient, and replaces every hopping term `t_e ψ†_x U_e ψ_y` by `-i t_e ξ_e η†_x U_e η_y` and
every `t'_e ψ†_y U_e† ψ_x` by `i t'_e ξ_e η†_y U_e† η_x`, with `η = c ψ` the two-colour
hard-core bosons.

**Scope restriction (truncation):** `LGT.SU2Lattice.globalConj_hamiltonian`,
`globalConj_hamiltonian_su2`, `globalConj_hamiltonian_rectangle`,
`globalConj_hamiltonian_torus` and `eliminationSetup_vacuum_ne_zero` are stated for the link
truncated at `j ≤ ½`; the source works with the untruncated link, for which the statements are
those in the namespaces `LGT.SU2Lattice.RepBasis` and `LGT.SU2Lattice.Untruncated`. Recorded in
`docs/paper-gaps/zc18_bulk_sign_factors.tex`.

**Scope restriction (normalization and basis):** the statements in
`LGT.SU2Lattice.Untruncated` use the coupling `LGT.SU2Irreps.normCoupling`, equal to the link
variable of the source up to a nonzero factor on every pair of blocks and a change of basis on
every block (`docs/paper-gaps/su2_monomial_coupling.tex`); the statements in
`LGT.SU2Lattice.RepBasis` hold for every coupling.

Source: Zohar and Cirac, arXiv:1805.05347, lines 154–171 (`P` for `SU(2)`), lines 196–220,
`Urtrans` (lines 244–255), `etadef` (line 267), the transformed Hamiltonian (lines 275–302), and
appendix A, lines 466–514 (`P` from the central element of `SU(2N)`).

## Main definitions

* `LGT.SU2Half.su2NegOne` — the central element `-1` of `SU(2)`.
* `LGT.SU2Lattice.eliminationSetup`, `LGT.SU2Lattice.RepBasis.eliminationSetup` — the fermion
  elimination of the truncated and of the untruncated model.

## Main results

* `LGT.SU2Lattice.RepBasis.globalConj_hamiltonian` — the transformed Hamiltonian with untruncated
  links, for every coupling, on any lattice;
  `LGT.SU2Lattice.RepBasis.globalConj_hamiltonian_rectangle`,
  `LGT.SU2Lattice.RepBasis.globalConj_hamiltonian_torus` — on the rectangle and on the torus.
* `LGT.SU2Lattice.Untruncated.globalConj_hamiltonian_su2` — the untruncated theory of `SU(2)`,
  with `LGT.SU2Lattice.Untruncated.eliminationSetup_P_su2`, `P_ℓ = (-1)^{2J_ℓ}`.
* `LGT.SU2Lattice.globalConj_hamiltonian`, `LGT.SU2Lattice.globalConj_hamiltonian_su2`,
  `LGT.SU2Lattice.globalConj_hamiltonian_rectangle`,
  `LGT.SU2Lattice.globalConj_hamiltonian_torus` — the same with links truncated at `j ≤ ½`.
* `LGT.SU2Lattice.eliminationSetup_vacuum_ne_zero`,
  `LGT.SU2Lattice.RepBasis.eliminationSetup_vacuum_ne_zero`,
  `LGT.SU2Lattice.Untruncated.eliminationSetup_vacuum_ne_zero_su2` — the vacuum projection of the
  modes of type II is nonzero.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SU2Half

/-- **The central element `-1` of `SU(2)`**, the element `z` of the source with `D(z) = -1` in the
fundamental representation. Source: arXiv:1805.05347, lines 154–169 and 477–499. -/
def su2NegOne : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_neg]⟩⟩

@[simp]
theorem su2Rep_su2NegOne : su2Rep su2NegOne = -1 :=
  rfl

theorem su2NegOne_mul_self : su2NegOne * su2NegOne = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
  simp

/-- **The left translation by an element with `D(z) = -1` on the link truncated at `j ≤ ½`** is
`1` on the block `j = 0` and `-1` on the block `j = ½`: the operator `P = e^{2πi L_z}` of the
source on the truncated link. Source: arXiv:1805.05347, lines 154–169. -/
theorem gaugeLink_left_apply_of_eq_neg_one {G : Type*} [Group G]
    {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1) {z : G} (hDz : D z = -1)
    (p : Space) : ((gaugeLink D hD).left z : Module.End ℂ Space) p = (p.1, -p.2) := by
  have hzi : D z⁻¹ = -1 := by
    have h := congrArg D (inv_mul_cancel z)
    rw [map_mul, map_one, hDz, mul_neg, mul_one] at h
    rw [← neg_neg (D z⁻¹), h]
  change leftHom D z p = _
  rw [leftHom_apply, hzi]
  simp

end SU2Half

namespace SU2Lattice

open FermionElimination

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) [Fintype V] [Fintype E]

/-! ### Links truncated at `j ≤ ½` -/

/-- **The fermion elimination of `SU(2)` lattice gauge theory with links truncated at `j ≤ ½`**:
the auxiliary modes with the total parity of the sites as Klein factor, and `P_ℓ` the left
translation by an element `z` with `z² = 1`. Source: arXiv:1805.05347, lines 196–220 and
lines 154–169. -/
abbrev eliminationSetup (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    Setup O (AuxAlgebra (Module.End ℂ (StateSpace V E)) V E) :=
  (system D hD Λ).eliminationSetup τ z O (fun _ ↦ FermionFock.parity_mul_self) hz

variable [LinearOrder V] {P : Type*} [Fintype P]

/-- **The transformed Hamiltonian of `SU(2)` lattice gauge theory with fermions**, links truncated
at `j ≤ ½`. For an element `z` with `z² = 1` and `D(z) = -1`, any order of the links and the
vacuum projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω` with
`H̃ = Σ_e (g²/2) J²_e + Σ_v m_v n_v + Σ_p β_p c_p ξ_p Tr W(p)
  + Σ_e (-i t_e) ξ_e η†_{src e} U_e η_{dst e} + Σ_e (i t'_e) ξ_e η†_{dst e} U_e† η_{src e}`.
Source: arXiv:1805.05347, lines 275–302 (`H̃_M`, `H̃_E`, `H̃_hor`, `H̃_vert`, `HBtr`). -/
theorem globalConj_hamiltonian (O : LinkOrder Λ) {z : G} (hDz : D z = -1) (hz : z * z = 1)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ) (m : V → ℂ) (t t' : E → ℂ) :
    (eliminationSetup D hD Λ O hz).globalConj
        (physEmb _ V E (hamiltonian D hD Λ plaq β g2 m t t')) *
        (eliminationSetup D hD Λ O hz).vacuum =
      (∑ e, physEmb _ V E ((system D hD Λ).linkEmb e ((g2 / 2) • SU2Half.casimirL)) +
        (∑ v, physEmb _ V E ((system D hD Λ).matterEmb v (m v • siteNumber)) +
          (∑ p, (β p * O.pathCoeff (plaq p).2) •
              ((eliminationSetup D hD Λ O hz).pathXi (plaq p).2 *
                physEmb _ V E ((system D hD Λ).wilsonLoop (plaq p).2)) +
            (∑ e, (t e * -Complex.I) •
                (((O.xiLinks e).map (eliminationSetup D hD Λ O hz).P).prod *
                  (system D hD Λ).etaHopping τ
                    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((O.xiLinks e).map (eliminationSetup D hD Λ O hz).P).prod *
                  (system D hD Λ).etaHopping τ
                    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) *
        (eliminationSetup D hD Λ O hz).vacuum := by
  have hm : ∀ v, Commute (τ v) ((couplings D hD Λ plaq β g2 m t t').mass v) := fun v ↦
    FermionFock.commute_totalNumber_parity.symm.smul_right (m v)
  have h := (system D hD Λ).globalConj_fermionicHamiltonian (O := O)
    (hτ := fun _ ↦ FermionFock.parity_mul_self) (hz := hz) τ z hDz
    (fun _ ↦ FermionFock.isJWString_parity D) (couplings D hD Λ plaq β g2 m t t') hm
    (Setup.ffDag_mul_vacuum _)
  rw [hamiltonian, h]
  simp only [couplings, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    LinkOrder.pathCoeff_forward, LinkOrder.pathCoeff_backward, Setup.pathXi_forward,
    Setup.pathXi_backward]

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- A tensor product of tensor powers of nontrivial free modules over `ℂ`, such as the state
space of a gauge system with site and link spaces of finite dimension, is nontrivial: it has
the product basis. -/
theorem nontrivial_tensor_of_free [Finite V] [Finite E] {MM ML : Type*} [AddCommGroup MM]
    [Module ℂ MM] [Module.Free ℂ MM] [Nontrivial MM] [AddCommGroup ML] [Module ℂ ML]
    [Module.Free ℂ ML] [Nontrivial ML] :
    Nontrivial ((⨂[ℂ] _ : V, MM) ⊗[ℂ] (⨂[ℂ] _ : E, ML)) := by
  obtain ⟨i⟩ := (Module.Free.chooseBasis ℂ MM).index_nonempty
  obtain ⟨j⟩ := (Module.Free.chooseBasis ℂ ML).index_nonempty
  exact nontrivial_of_ne _ 0
    (((Basis.piTensorProduct fun _ : V ↦ Module.Free.chooseBasis ℂ MM).tensorProduct
      (Basis.piTensorProduct fun _ : E ↦ Module.Free.chooseBasis ℂ ML)).ne_zero
        (fun _ ↦ i, fun _ ↦ j))

omit [LinearOrder V] in
/-- **The vacuum projection of the modes of type II is nonzero** for `SU(2)` lattice gauge
theory with links truncated at `j ≤ ½`. Source: arXiv:1805.05347, lines 205–220 and 257–265. -/
theorem eliminationSetup_vacuum_ne_zero (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    (eliminationSetup D hD Λ O hz).vacuum ≠ 0 := by
  have := nontrivial_tensor_of_free (V := V) (E := E) (MM := SU2Fermion.Site)
    (ML := SU2Half.Space)
  exact (system D hD Λ).eliminationSetup_vacuum_ne_zero τ z O _ hz

/-- **The transformed Hamiltonian of `SU(2)` lattice gauge theory with fermions**, links truncated
at `j ≤ ½`, for the group `SU(2)` itself and its central element `-1`: the instance of
`LGT.SU2Lattice.globalConj_hamiltonian` with `D` the fundamental representation. Source:
arXiv:1805.05347, lines 154–169 and 275–302. -/
theorem globalConj_hamiltonian_su2 (O : LinkOrder Λ) (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (g2 : ℂ) (m : V → ℂ) (t t' : E → ℂ) :
    (eliminationSetup SU2Half.su2Rep SU2Half.det_su2Rep Λ O SU2Half.su2NegOne_mul_self).globalConj
        (physEmb _ V E (hamiltonian SU2Half.su2Rep SU2Half.det_su2Rep Λ plaq β g2 m t t')) *
        (eliminationSetup SU2Half.su2Rep SU2Half.det_su2Rep Λ O
          SU2Half.su2NegOne_mul_self).vacuum =
      (∑ e, physEmb _ V E ((system SU2Half.su2Rep SU2Half.det_su2Rep Λ).linkEmb e
          ((g2 / 2) • SU2Half.casimirL)) +
        (∑ v, physEmb _ V E ((system SU2Half.su2Rep SU2Half.det_su2Rep Λ).matterEmb v
            (m v • siteNumber)) +
          (∑ p, (β p * O.pathCoeff (plaq p).2) •
              ((eliminationSetup SU2Half.su2Rep SU2Half.det_su2Rep Λ O
                  SU2Half.su2NegOne_mul_self).pathXi (plaq p).2 *
                physEmb _ V E ((system SU2Half.su2Rep SU2Half.det_su2Rep Λ).wilsonLoop
                  (plaq p).2)) +
            (∑ e, (t e * -Complex.I) •
                (((O.xiLinks e).map (eliminationSetup SU2Half.su2Rep SU2Half.det_su2Rep Λ O
                    SU2Half.su2NegOne_mul_self).P).prod *
                  (system SU2Half.su2Rep SU2Half.det_su2Rep Λ).etaHopping τ
                    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((O.xiLinks e).map (eliminationSetup SU2Half.su2Rep SU2Half.det_su2Rep Λ O
                    SU2Half.su2NegOne_mul_self).P).prod *
                  (system SU2Half.su2Rep SU2Half.det_su2Rep Λ).etaHopping τ
                    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) *
        (eliminationSetup SU2Half.su2Rep SU2Half.det_su2Rep Λ O
          SU2Half.su2NegOne_mul_self).vacuum :=
  globalConj_hamiltonian _ _ Λ O SU2Half.su2Rep_su2NegOne _ plaq β g2 m t t'

/-! ### Untruncated links in the representation basis -/

namespace RepBasis

open LGT.RepBasis

variable {ι : Type*} [DecidableEq ι] {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling DJ D)

/-- **The fermion elimination of lattice gauge theory with fermions and untruncated links** in
the representation basis, for the coupling `C`: the auxiliary modes with the total parity of
the sites as Klein factor, and `P_ℓ` the left translation by an element `z` with `z² = 1`, which
acts on the block `J` as `D_J(z)`. Source: arXiv:1805.05347, lines 196–220, lines 154–169 and
appendix A, lines 466–514. -/
abbrev eliminationSetup (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    Setup O (AuxAlgebra (Module.End ℂ (StateSpace d V E)) V E) :=
  (system D C Λ).eliminationSetup τ z O (fun _ ↦ FermionFock.parity_mul_self) hz

/-- **The transformed Hamiltonian of lattice gauge theory with fermions and untruncated links.**
For an element `z` with `z² = 1` and `D(z) = -1`, any order of the links and the vacuum
projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω` with
`H̃ = Σ_e f(J_e) + Σ_v m_v n_v + Σ_p β_p c_p ξ_p Tr W(p)
  + Σ_e (-i t_e) ξ_e η†_{src e} U_e η_{dst e} + Σ_e (i t'_e) ξ_e η†_{dst e} U_e† η_{src e}`.
For `SU(2)` and `z = -1` the operators `P` act as `(-1)^{2J}` on the block of spin `J`. Source:
arXiv:1805.05347, lines 275–302 (`H̃_M`, `H̃_E`, `H̃_hor`, `H̃_vert`, `HBtr`). -/
theorem globalConj_hamiltonian (O : LinkOrder Λ) {z : G} (hDz : D z = -1) (hz : z * z = 1)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : ι → ℂ) (m : V → ℂ) (t t' : E → ℂ) :
    (eliminationSetup D Λ C O hz).globalConj
        (physEmb _ V E (hamiltonian D C Λ plaq β f m t t')) *
        (eliminationSetup D Λ C O hz).vacuum =
      (∑ e, physEmb _ V E ((system D C Λ).linkEmb e (electric f)) +
        (∑ v, physEmb _ V E ((system D C Λ).matterEmb v (m v • siteNumber)) +
          (∑ p, (β p * O.pathCoeff (plaq p).2) •
              ((eliminationSetup D Λ C O hz).pathXi (plaq p).2 *
                physEmb _ V E ((system D C Λ).wilsonLoop (plaq p).2)) +
            (∑ e, (t e * -Complex.I) •
                (((O.xiLinks e).map (eliminationSetup D Λ C O hz).P).prod *
                  (system D C Λ).etaHopping τ
                    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((O.xiLinks e).map (eliminationSetup D Λ C O hz).P).prod *
                  (system D C Λ).etaHopping τ
                    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) *
        (eliminationSetup D Λ C O hz).vacuum := by
  have hm : ∀ v, Commute (τ v) ((couplings D C Λ plaq β f m t t').mass v) := fun v ↦
    FermionFock.commute_totalNumber_parity.symm.smul_right (m v)
  have h := (system D C Λ).globalConj_fermionicHamiltonian (O := O)
    (hτ := fun _ ↦ FermionFock.parity_mul_self) (hz := hz) τ z hDz
    (fun _ ↦ FermionFock.isJWString_parity D) (couplings D C Λ plaq β f m t t') hm
    (Setup.ffDag_mul_vacuum _)
  rw [hamiltonian, h]
  simp only [couplings, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    LinkOrder.pathCoeff_forward, LinkOrder.pathCoeff_backward, Setup.pathXi_forward,
    Setup.pathXi_backward]

omit [LinearOrder V] in
/-- **The vacuum projection of the modes of type II is nonzero** for untruncated links, whenever
the link space is nontrivial. Source: arXiv:1805.05347, lines 205–220 and 257–265. -/
theorem eliminationSetup_vacuum_ne_zero [Nontrivial (LGT.RepBasis.Space d)] (O : LinkOrder Λ)
    {z : G} (hz : z * z = 1) : (eliminationSetup D Λ C O hz).vacuum ≠ 0 := by
  have := nontrivial_tensor_of_free (V := V) (E := E) (MM := SU2Fermion.Site)
    (ML := LGT.RepBasis.Space d)
  exact (system D C Λ).eliminationSetup_vacuum_ne_zero τ z O _ hz

end RepBasis

namespace Untruncated

/-- The link space of the representation basis of `SU(2)` is nontrivial. -/
instance : Nontrivial (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  nontrivial_of_ne (DFinsupp.single 0 1) 0 (by simp)

/-- **The left translation by `-1` on the untruncated link of `SU(2)`** is `(-1)^{2J}` on the
block of spin `J = k/2`: the operator `P = e^{2πi L_z}` of the source, `-1` on half-integer and
`1` on integer spins. Source: arXiv:1805.05347, lines 154–169 and 497–499. -/
theorem left_su2NegOne :
    ((SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep).gaugeLink.left SU2Half.su2NegOne :
        Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) =
      LGT.RepBasis.electric fun k ↦ (-1) ^ k := by
  have hinv : SU2Half.su2NegOne⁻¹ = SU2Half.su2NegOne :=
    inv_eq_of_mul_eq_one_right SU2Half.su2NegOne_mul_self
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun k ↦ ?_
  change LGT.RepBasis.leftHom _ _ Ψ k = _
  rw [LGT.RepBasis.leftHom_apply, LGT.RepBasis.electric_apply, hinv, SU2Irreps.irrep_apply,
    SU2Half.su2Rep_su2NegOne, SU2Irreps.rep_neg_one]
  simp

omit [LinearOrder V] in
/-- **The operators `P` of the untruncated theory of `SU(2)`**: `P_ℓ = (-1)^{2J_ℓ}`, the function
of the representation on the link `ℓ`. Source: arXiv:1805.05347, lines 154–169. -/
theorem eliminationSetup_P_su2 (O : LinkOrder Λ) (ℓ : E) :
    (RepBasis.eliminationSetup SU2Half.su2Rep Λ
        (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
        SU2Half.su2NegOne_mul_self).P ℓ =
      physEmb _ V E ((RepBasis.system SU2Half.su2Rep
        (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) Λ).linkEmb ℓ
          (LGT.RepBasis.electric fun k ↦ (-1) ^ k)) := by
  rw [← left_su2NegOne]
  rfl

/-- **The transformed Hamiltonian of untruncated `SU(2)` lattice gauge theory with fermions**,
for the central element `-1`, on which `P` acts as `(-1)^{2J}` on the block of spin `J`: the
electric energy `(g²/2) J(J + 1)` and the mass terms are unchanged, the Wilson loops and hopping
terms are dressed as in `LGT.SU2Lattice.RepBasis.globalConj_hamiltonian`. Source:
arXiv:1805.05347, lines 154–171 and 275–302. -/
theorem globalConj_hamiltonian_su2 (O : LinkOrder Λ) (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (g2 : ℂ) (m : V → ℂ) (t t' : E → ℂ) :
    (RepBasis.eliminationSetup SU2Half.su2Rep Λ
        (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
        SU2Half.su2NegOne_mul_self).globalConj
        (physEmb _ V E (hamiltonian SU2Half.su2Rep SU2Half.det_su2Rep Λ plaq β g2 m t t')) *
        (RepBasis.eliminationSetup SU2Half.su2Rep Λ
          (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
          SU2Half.su2NegOne_mul_self).vacuum =
      (∑ e, physEmb _ V E ((RepBasis.system SU2Half.su2Rep
            (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) Λ).linkEmb e
          (LGT.RepBasis.electric (casimir g2))) +
        (∑ v, physEmb _ V E ((RepBasis.system SU2Half.su2Rep
            (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) Λ).matterEmb v
            (m v • siteNumber)) +
          (∑ p, (β p * O.pathCoeff (plaq p).2) •
              ((RepBasis.eliminationSetup SU2Half.su2Rep Λ
                  (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
                  SU2Half.su2NegOne_mul_self).pathXi (plaq p).2 *
                physEmb _ V E ((RepBasis.system SU2Half.su2Rep
                  (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) Λ).wilsonLoop
                    (plaq p).2)) +
            (∑ e, (t e * -Complex.I) •
                (((O.xiLinks e).map (RepBasis.eliminationSetup SU2Half.su2Rep Λ
                    (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
                    SU2Half.su2NegOne_mul_self).P).prod *
                  (RepBasis.system SU2Half.su2Rep
                    (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) Λ).etaHopping τ
                    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((O.xiLinks e).map (RepBasis.eliminationSetup SU2Half.su2Rep Λ
                    (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
                    SU2Half.su2NegOne_mul_self).P).prod *
                  (RepBasis.system SU2Half.su2Rep
                    (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) Λ).etaHopping τ
                    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) *
        (RepBasis.eliminationSetup SU2Half.su2Rep Λ
          (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
          SU2Half.su2NegOne_mul_self).vacuum :=
  RepBasis.globalConj_hamiltonian _ Λ _ O SU2Half.su2Rep_su2NegOne _ plaq β _ m t t'

omit [LinearOrder V] in
/-- **The vacuum projection of the modes of type II is nonzero** for untruncated `SU(2)`. -/
theorem eliminationSetup_vacuum_ne_zero_su2 (O : LinkOrder Λ) :
    (RepBasis.eliminationSetup SU2Half.su2Rep Λ
      (SU2Irreps.normCoupling SU2Half.su2Rep SU2Half.det_su2Rep) O
      SU2Half.su2NegOne_mul_self).vacuum ≠ 0 :=
  RepBasis.eliminationSetup_vacuum_ne_zero _ Λ _ O _

end Untruncated

/-! ### The square lattice on a rectangle -/

section Rectangle

variable {m n : ℕ} [LinearOrder (Fin (m + 1) × Fin (n + 1))]

variable {ι : Type*} [DecidableEq ι] {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : LGT.RepBasis.Coupling DJ D)

/-- **The transformed Hamiltonian of `SU(2)` lattice gauge theory with fermions on the square
lattice**, links truncated at `j ≤ ½`. For the order `h, v, h', v'` of the source, an element `z`
with `z² = 1` and `D(z) = -1` and the vacuum projection `Ω` of the modes of type II,
`𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` keeps the electric and mass terms, multiplies the Wilson loop of every
plaquette by `ξ_p = P_a P_b ∏_{M} P`, and replaces the hopping along and against every horizontal
link `h` by `-i t_h ξ_h η†_x U_h η_y` and `i t'_h ξ_h η†_y U_h† η_x` with `ξ_h` the product of `P`
over `squareXiHor h`, and likewise for the vertical links with `squareXiVert`. Source:
arXiv:1805.05347, lines 275–302 (`H̃_M`, `H̃_E`, `H̃_hor`, `H̃_vert`, `HBtr`) and `sgnfactors`
(lines 250–253). -/
theorem globalConj_hamiltonian_rectangle {z : G} (hDz : D z = -1) (hz : z * z = 1)
    (β : Fin m × Fin n → ℂ) (g2 : ℂ) (mass : Fin (m + 1) × Fin (n + 1) → ℂ)
    (t t' : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℂ) :
    (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).globalConj
        (physEmb _ _ _ (hamiltonian D hD (squareRectangle m n)
          (fun p ↦ ⟨_, rectanglePlaquette p⟩) β g2 mass t t')) *
        (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).vacuum =
      (∑ e, physEmb _ _ _ ((system D hD (squareRectangle m n)).linkEmb e
          ((g2 / 2) • SU2Half.casimirL)) +
        (∑ v, physEmb _ _ _ ((system D hD (squareRectangle m n)).matterEmb v
            (mass v • siteNumber)) +
          (∑ p, β p •
              ((eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P
                  (.inl (p.1, p.2.castSucc)) *
                (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P
                  (.inr (p.1.succ, p.2)) *
                ((squarePlaquetteM p).map
                  (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P).prod *
                physEmb _ _ _ ((system D hD (squareRectangle m n)).wilsonLoop
                  (rectanglePlaquette p))) +
            ((∑ h, (t (.inl h) * -Complex.I) •
                (((squareXiHor h).map
                    (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P).prod *
                  (system D hD (squareRectangle m n)).etaHopping τ
                    (.forward (Sum.inl h) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).src (.inl h)) ((squareRectangle m n).dst (.inl h)))) +
              ∑ v, (t (.inr v) * -Complex.I) •
                (((squareXiVert v).map
                    (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P).prod *
                  (system D hD (squareRectangle m n)).etaHopping τ
                    (.forward (Sum.inr v) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).src (.inr v)) ((squareRectangle m n).dst (.inr v))))) +
              (∑ h, (t' (.inl h) * Complex.I) •
                (((squareXiHor h).map
                    (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P).prod *
                  (system D hD (squareRectangle m n)).etaHopping τ
                    (.backward (Sum.inl h) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).dst (.inl h)) ((squareRectangle m n).src (.inl h)))) +
              ∑ v, (t' (.inr v) * Complex.I) •
                (((squareXiVert v).map
                    (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).P).prod *
                  (system D hD (squareRectangle m n)).etaHopping τ
                    (.backward (Sum.inr v) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).dst (.inr v))
                      ((squareRectangle m n).src (.inr v))))))))) *
        (eliminationSetup D hD (squareRectangle m n) (squareOrder m n) hz).vacuum := by
  rw [globalConj_hamiltonian D hD (squareRectangle m n) (squareOrder m n) hDz hz]
  simp only [Fintype.sum_sum_type (f := fun e ↦ (t e * -Complex.I) • _),
    Fintype.sum_sum_type (f := fun e ↦ (t' e * Complex.I) • _),
    squareOrder_pathCoeff_rectanglePlaquette, Setup.pathXi_rectanglePlaquette,
    squareOrder_xiLinks_inl, squareOrder_xiLinks_inr, mul_one]

/-- **The transformed Hamiltonian of lattice gauge theory with fermions and untruncated links on
the square lattice**, in the representation basis with the coupling `C`. For the order
`h, v, h', v'` of the source, an element `z` with `z² = 1` and `D(z) = -1` and the vacuum
projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` keeps the electric and mass
terms, multiplies the Wilson loop of every plaquette by `ξ_p = P_a P_b ∏_{M} P`, and replaces the
hopping along and against every horizontal link `h` by `-i t_h ξ_h η†_x U_h η_y` and
`i t'_h ξ_h η†_y U_h† η_x` with `ξ_h` the product of `P` over `squareXiHor h`, and likewise for
the vertical links with `squareXiVert`. Source: arXiv:1805.05347, lines 275–302 (`H̃_M`, `H̃_E`,
`H̃_hor`, `H̃_vert`, `HBtr`) and `sgnfactors` (lines 250–253). -/
theorem RepBasis.globalConj_hamiltonian_rectangle {z : G} (hDz : D z = -1) (hz : z * z = 1)
    (β : Fin m × Fin n → ℂ) (f : ι → ℂ) (mass : Fin (m + 1) × Fin (n + 1) → ℂ)
    (t t' : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℂ) :
    (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n) hz).globalConj
        (physEmb _ _ _ (RepBasis.hamiltonian D C (squareRectangle m n)
          (fun p ↦ ⟨_, rectanglePlaquette p⟩) β f mass t t')) *
        (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n) hz).vacuum =
      (∑ e, physEmb _ _ _ ((RepBasis.system D C (squareRectangle m n)).linkEmb e
          (LGT.RepBasis.electric f)) +
        (∑ v, physEmb _ _ _ ((RepBasis.system D C (squareRectangle m n)).matterEmb v
            (mass v • siteNumber)) +
          (∑ p, β p •
              ((RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n) hz).P
                  (.inl (p.1, p.2.castSucc)) *
                (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n) hz).P
                  (.inr (p.1.succ, p.2)) *
                ((squarePlaquetteM p).map
                  (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n)
                    hz).P).prod *
                physEmb _ _ _ ((RepBasis.system D C (squareRectangle m n)).wilsonLoop
                  (rectanglePlaquette p))) +
            ((∑ h, (t (.inl h) * -Complex.I) •
                (((squareXiHor h).map
                    (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n)
                      hz).P).prod *
                  (RepBasis.system D C (squareRectangle m n)).etaHopping τ
                    (.forward (Sum.inl h) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).src (.inl h)) ((squareRectangle m n).dst (.inl h)))) +
              ∑ v, (t (.inr v) * -Complex.I) •
                (((squareXiVert v).map
                    (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n)
                      hz).P).prod *
                  (RepBasis.system D C (squareRectangle m n)).etaHopping τ
                    (.forward (Sum.inr v) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).src (.inr v)) ((squareRectangle m n).dst (.inr v))))) +
              (∑ h, (t' (.inl h) * Complex.I) •
                (((squareXiHor h).map
                    (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n)
                      hz).P).prod *
                  (RepBasis.system D C (squareRectangle m n)).etaHopping τ
                    (.backward (Sum.inl h) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).dst (.inl h)) ((squareRectangle m n).src (.inl h)))) +
              ∑ v, (t' (.inr v) * Complex.I) •
                (((squareXiVert v).map
                    (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n)
                      hz).P).prod *
                  (RepBasis.system D C (squareRectangle m n)).etaHopping τ
                    (.backward (Sum.inr v) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).dst (.inr v))
                      ((squareRectangle m n).src (.inr v))))))))) *
        (RepBasis.eliminationSetup D (squareRectangle m n) C (squareOrder m n) hz).vacuum := by
  rw [RepBasis.globalConj_hamiltonian D (squareRectangle m n) C (squareOrder m n) hDz hz]
  simp only [Fintype.sum_sum_type (f := fun e ↦ (t e * -Complex.I) • _),
    Fintype.sum_sum_type (f := fun e ↦ (t' e * Complex.I) • _),
    squareOrder_pathCoeff_rectanglePlaquette, Setup.pathXi_rectanglePlaquette,
    squareOrder_xiLinks_inl, squareOrder_xiLinks_inr, mul_one]

end Rectangle

/-! ### The square lattice on a torus -/

section Torus

variable {L : ℕ} [Fact (1 < L)] [LinearOrder (ZMod L × ZMod L)] {ι : Type*} [DecidableEq ι]
  {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : LGT.RepBasis.Coupling DJ D)

/-- **The transformed Hamiltonian of `SU(2)` lattice gauge theory with fermions on the torus**,
links truncated at `j ≤ ½`. For the order `h, v, h', v'` of the source, an element `z` with
`z² = 1` and `D(z) = -1` and the vacuum projection `Ω` of the modes of type II,
`𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` keeps the electric and mass terms, multiplies the Wilson loop of the
plaquette at `v` by `ξ_p = P_a P_b P_e P_f`, and replaces the hopping along and against every
link `e` by `-i t_e ξ_e η†_x U_e η_y` and `i t'_e ξ_e η†_y U_e† η_x` with `ξ_e` the product of
`P` over `torusXi e`. Source: arXiv:1805.05347, lines 275–302 and `sgnfactors`
(lines 250–253). -/
theorem globalConj_hamiltonian_torus {z : G} (hDz : D z = -1) (hz : z * z = 1)
    (β : ZMod L × ZMod L → ℂ) (g2 : ℂ) (mass : ZMod L × ZMod L → ℂ)
    (t t' : (ZMod L × ZMod L) × Bool → ℂ) :
    (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).globalConj
        (physEmb _ _ _ (hamiltonian D hD (squareTorus L) (squareTorusPlaquettes L) β g2 mass
          t t')) *
        (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).vacuum =
      (∑ e, physEmb _ _ _ ((system D hD (squareTorus L)).linkEmb e
          ((g2 / 2) • SU2Half.casimirL)) +
        (∑ v, physEmb _ _ _ ((system D hD (squareTorus L)).matterEmb v
            (mass v • siteNumber)) +
          (∑ v, β v •
              ((eliminationSetup D hD (squareTorus L) (torusOrder L) hz).P (v, false) *
                (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).P
                  ((v.1 + 1, v.2), true) *
                ((torusPlaquetteM v).map
                  (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).P).prod *
                physEmb _ _ _ ((system D hD (squareTorus L)).wilsonLoop
                  (squarePlaquette v))) +
            (∑ e, (t e * -Complex.I) •
                (((torusXi e).map
                    (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).P).prod *
                  (system D hD (squareTorus L)).etaHopping τ
                    (.forward e (.nil _) : (squareTorus L).Path
                      ((squareTorus L).src e) ((squareTorus L).dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((torusXi e).map
                    (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).P).prod *
                  (system D hD (squareTorus L)).etaHopping τ
                    (.backward e (.nil _) : (squareTorus L).Path
                      ((squareTorus L).dst e) ((squareTorus L).src e))))))) *
        (eliminationSetup D hD (squareTorus L) (torusOrder L) hz).vacuum := by
  rw [globalConj_hamiltonian D hD (squareTorus L) (torusOrder L) hDz hz]
  simp only [squareTorusPlaquettes, torusOrder_pathCoeff_squarePlaquette,
    Setup.pathXi_squarePlaquette, torusOrder_xiLinks, mul_one]

/-- **The transformed Hamiltonian of lattice gauge theory with fermions and untruncated links on
the torus**, in the representation basis with the coupling `C`. For the order `h, v, h', v'`
of the source, an element `z` with `z² = 1` and `D(z) = -1` and the vacuum projection `Ω` of the
modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` keeps the electric and mass terms, multiplies the
Wilson loop of the plaquette at `v` by `ξ_p = P_a P_b P_e P_f`, and replaces the hopping along and
against every link `e` by `-i t_e ξ_e η†_x U_e η_y` and `i t'_e ξ_e η†_y U_e† η_x` with `ξ_e` the
product of `P` over `torusXi e`. Source: arXiv:1805.05347, lines 275–302 and `sgnfactors`
(lines 250–253). -/
theorem RepBasis.globalConj_hamiltonian_torus {z : G} (hDz : D z = -1) (hz : z * z = 1)
    (β : ZMod L × ZMod L → ℂ) (f : ι → ℂ) (mass : ZMod L × ZMod L → ℂ)
    (t t' : (ZMod L × ZMod L) × Bool → ℂ) :
    (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).globalConj
        (physEmb _ _ _ (RepBasis.hamiltonian D C (squareTorus L) (squareTorusPlaquettes L) β
          f mass t t')) *
        (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).vacuum =
      (∑ e, physEmb _ _ _ ((RepBasis.system D C (squareTorus L)).linkEmb e
          (LGT.RepBasis.electric f)) +
        (∑ v, physEmb _ _ _ ((RepBasis.system D C (squareTorus L)).matterEmb v
            (mass v • siteNumber)) +
          (∑ v, β v •
              ((RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).P (v, false) *
                (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).P
                  ((v.1 + 1, v.2), true) *
                ((torusPlaquetteM v).map
                  (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).P).prod *
                physEmb _ _ _ ((RepBasis.system D C (squareTorus L)).wilsonLoop
                  (squarePlaquette v))) +
            (∑ e, (t e * -Complex.I) •
                (((torusXi e).map
                    (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).P).prod *
                  (RepBasis.system D C (squareTorus L)).etaHopping τ
                    (.forward e (.nil _) : (squareTorus L).Path
                      ((squareTorus L).src e) ((squareTorus L).dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((torusXi e).map
                    (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).P).prod *
                  (RepBasis.system D C (squareTorus L)).etaHopping τ
                    (.backward e (.nil _) : (squareTorus L).Path
                      ((squareTorus L).dst e) ((squareTorus L).src e))))))) *
        (RepBasis.eliminationSetup D (squareTorus L) C (torusOrder L) hz).vacuum := by
  rw [RepBasis.globalConj_hamiltonian D (squareTorus L) C (torusOrder L) hDz hz]
  simp only [squareTorusPlaquettes, torusOrder_pathCoeff_squarePlaquette,
    Setup.pathXi_squarePlaquette, torusOrder_xiLinks, mul_one]

end Torus

end SU2Lattice

end LGT

end
