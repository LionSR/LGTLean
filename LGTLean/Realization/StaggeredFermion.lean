/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Staggered fermions of `N` colours

A site of fermions in a representation `D : G →* Matrix n n ℂ` of the gauge group carries the
gauge transformation `Θ_g = Λ(D(g)) det(D(g⁻¹))^N`, where `Λ(D(g))` is the second quantization
of `D(g)` (`LGT.FermionFock.secondQ`) and `N` is `0` on the even and `1` on the odd sublattice.
This is `LGT.FermionFock.matter` twisted by the `N`-th power of the inverse determinant
character (`LGT.FermionFock.staggeredMatter`). This file proves the transformation laws of the
states of one site:

* the vacuum is multiplied by `det(D(g⁻¹))^N`;
* the full site `|n⟩ = ψ†_1 ⋯ ψ†_n |Ω⟩` by `det(D(g)) det(D(g⁻¹))^N` (Proposition 2), because the
  second quantization of a matrix acts on the top exterior power by its determinant
  (`LGT.FermionFock.secondQ_basis_univ`);
* a single fermion `|a⟩ = ψ†_a |Ω⟩` goes to `Σ_b D_{ba}(g) det(D(g⁻¹))^N |b⟩`;
* a single hole `|a'⟩ = ψ_a |n⟩` goes to `Σ_b D_{ab}(g⁻¹) det(D(g)) det(D(g⁻¹))^N |b'⟩`, which
  for a unitary representation is `Σ_b D_{ba}(g)* det(D(g))^{1-N} |b'⟩`.

The representation `D` is arbitrary: the group is not required to be a subgroup of `U(n)`
except in the last, unitary, form of the hole law.

Source: Zohar and Burrello, arXiv:1409.3085v2, `LGT.tex`: Proposition 1 (lines 165–175, the
operator `Θ^{Q,j}_g = e^{iψ†_a q_{ab}(g) ψ_b} det(g⁻¹)^N`), the vacuum (lines 236–243),
Proposition 2 (lines 245–258, the full site, with the proof at lines 260–276) and the single
fermion and single hole (lines 284–300). The source writes the unitary part of `Θ^{Q,j}_g` as the
exponential `e^{iψ†qψ}` of the one-body operator of `q = -i log D(g)`, and shows (lines 181–221)
that it implements `ψ†_a ↦ ψ†_b D_{ba}(g)`; the library writes it as the second quantization
`Λ(D(g))`, which implements the same law (`LGT.FermionFock.secondQ_mul_cdag`) and needs no
choice of logarithm. The full site `(1/n!) ε_{i_1 ⋯ i_n} ψ†_{i_1} ⋯ ψ†_{i_n} |Ω⟩` of line 251 is
the ordered product `ψ†_1 ⋯ ψ†_n |Ω⟩`, the basis vector of the set of all colours.

## Main definitions

* `LGT.FermionFock.staggeredMatter` — the site with the gauge action `Λ(D(g)) det(D(g⁻¹))^N`.

## Main results

* `LGT.FermionFock.secondQ_basis_univ` — `Λ(M) |n⟩ = det(M) |n⟩`.
* `LGT.FermionFock.map_basisConj_staggeredMatter` — the same site in the occupation basis.
* `LGT.FermionFock.staggeredMatter_charge_one` — the vacuum law.
* `LGT.FermionFock.staggeredMatter_charge_basis_univ` — Proposition 2.
* `LGT.FermionFock.staggeredMatter_charge_cdag_one` — the single-fermion law.
* `LGT.FermionFock.staggeredMatter_charge_c_basis_univ`,
  `LGT.FermionFock.staggeredMatter_charge_c_basis_univ_of_unitary` — the single-hole law.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-! ### The second quantization on the top exterior power -/

/-- The colours in increasing order, as an equivalence with `Fin |n|`. -/
private def univEquiv : Fin (Finset.univ : Finset n).card ≃ n :=
  Equiv.ofBijective (Finset.univ.orderEmbOfFin rfl) ⟨(Finset.univ.orderEmbOfFin rfl).injective,
    fun a ↦ by
      have ha : a ∈ Set.range (Finset.univ.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_univ a)
      exact ha⟩

/-- The standard basis of `ℂⁿ`, indexed by `Fin |n|` through the increasing order. -/
private def univBasis : Module.Basis (Fin (Finset.univ : Finset n).card) ℂ (n → ℂ) :=
  (Pi.basisFun ℂ n).reindex univEquiv.symm

private theorem univBasis_apply (i : Fin (Finset.univ : Finset n).card) :
    univBasis i = (Pi.single (Finset.univ.orderEmbOfFin rfl i) 1 : n → ℂ) := by
  rw [univBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]
  rfl

/-- The full site is the exterior product of the ordered standard basis. -/
private theorem basis_univ_eq_ιMulti :
    basis n Finset.univ = ExteriorAlgebra.ιMulti ℂ _ (univBasis (n := n)) := by
  rw [basis_eq, ExteriorAlgebra.ιMulti_apply]
  simp only [univBasis_apply]

/-- An exterior product of `|n|` vectors is their determinant times the full site. -/
private theorem ιMulti_eq_det_smul (w : Fin (Finset.univ : Finset n).card → n → ℂ) :
    ExteriorAlgebra.ιMulti ℂ _ w = univBasis.det w • basis n Finset.univ := by
  rw [basis_univ_eq_ιMulti]
  refine (basis n).ext_elem fun t ↦ ?_
  have h := congrArg (fun f ↦ f w)
    ((((basis n).coord t).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)).eq_smul_basis_det
      univBasis)
  simp only [LinearMap.compAlternatingMap_apply, Module.Basis.coord_apply,
    _root_.smul_apply, smul_eq_mul] at h
  rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- **The second quantization acts on the full site by the determinant**:
`Λ(M) ψ†_1 ⋯ ψ†_n |Ω⟩ = det(M) ψ†_1 ⋯ ψ†_n |Ω⟩`. Source: arXiv:1409.3085v2, lines 260–276 (the
proof of Proposition 2). -/
theorem secondQ_basis_univ (M : Matrix n n ℂ) :
    secondQ M (basis n Finset.univ) = M.det • basis n Finset.univ := by
  conv_lhs => rw [basis_univ_eq_ιMulti]
  rw [secondQ_apply, ExteriorAlgebra.map_apply_ιMulti, ιMulti_eq_det_smul,
    Module.Basis.det_comp, Module.Basis.det_self, mul_one, Matrix.toLin'_apply',
    Matrix.det_mulVecLin]

/-! ### The staggered site -/

variable {G : Type*} [Group G] (D : G →* Matrix n n ℂ) (N : ℕ)

/-- **The staggered site of fermions with colours `n`**: the gauge transformation `g` acts by
`Θ_g = Λ(D(g)) det(D(g⁻¹))^N`, with `N = 0` on the even and `N = 1` on the odd sublattice.
Source: arXiv:1409.3085v2, Proposition 1, lines 165–175. -/
def staggeredMatter : Matter D (Module.End ℂ (Fock n)) :=
  (matter D).twist ((detChar D)⁻¹ ^ N)

/-- In the occupation basis the staggered site is `LGT.FermionFock.basisMatter` with the
character `det(D(g⁻¹))^N`. -/
theorem map_basisConj_staggeredMatter :
    (staggeredMatter D N).map (basisConj n).toAlgHom = basisMatter D ((detChar D)⁻¹ ^ N) :=
  rfl

/-- The gauge action of the staggered site: `Θ_g = det(D(g⁻¹))^N Λ(D(g))`. -/
theorem staggeredMatter_charge (g : G) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) =
      (D g⁻¹).det ^ N • secondQ (D g) := by
  change algebraMap ℂ _ (((((detChar D)⁻¹ ^ N) g : ℂˣ)) : ℂ) * secondQ (D g) = _
  rw [MonoidHom.pow_apply, MonoidHom.inv_apply, ← map_inv, Units.val_pow_eq_pow_val,
    coe_detChar, ← Algebra.smul_def]

/-- **The vacuum** is multiplied by `det(D(g⁻¹))^N`. Source: arXiv:1409.3085v2, line 241. -/
theorem staggeredMatter_charge_one (g : G) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) 1 = (D g⁻¹).det ^ N • 1 := by
  rw [staggeredMatter_charge, LinearMap.smul_apply, secondQ_apply, map_one]

/-- **Proposition 2: the full site** `|n⟩ = ψ†_1 ⋯ ψ†_n |Ω⟩` is multiplied by
`det(D(g)) det(D(g⁻¹))^N`. Source: arXiv:1409.3085v2, lines 245–258. -/
theorem staggeredMatter_charge_basis_univ (g : G) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) (basis n Finset.univ) =
      ((D g).det * (D g⁻¹).det ^ N) • basis n Finset.univ := by
  rw [staggeredMatter_charge, LinearMap.smul_apply, secondQ_basis_univ, smul_smul, mul_comm]

/-- **A single fermion** `|a⟩ = ψ†_a |Ω⟩` goes to `Σ_b D_{ba}(g) det(D(g⁻¹))^N |b⟩`. Source:
arXiv:1409.3085v2, lines 284–292. -/
theorem staggeredMatter_charge_cdag_one (g : G) (a : n) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) (cdag a 1) =
      (D g⁻¹).det ^ N • ∑ b, D g b a • cdag b 1 := by
  rw [staggeredMatter_charge, LinearMap.smul_apply, ← mul_apply_eq_comp, secondQ_mul_cdag,
    mul_apply_eq_comp, secondQ_apply, map_one, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- **A single hole** `|a'⟩ = ψ_a |n⟩` goes to `Σ_b D_{ab}(g⁻¹) det(D(g)) det(D(g⁻¹))^N |b'⟩`.
Source: arXiv:1409.3085v2, lines 293–298 (the first line of the display). -/
theorem staggeredMatter_charge_c_basis_univ (g : G) (a : n) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) (c a (basis n Finset.univ)) =
      ((D g).det * (D g⁻¹).det ^ N) • ∑ b, D g⁻¹ a b • c b (basis n Finset.univ) := by
  rw [staggeredMatter_charge, LinearMap.smul_apply, ← mul_apply_eq_comp,
    secondQ_mul_c (N := D g⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one]),
    mul_apply_eq_comp, secondQ_basis_univ, map_smul, smul_smul, LinearMap.sum_apply,
    mul_comm ((D g⁻¹).det ^ N)]
  simp only [LinearMap.smul_apply]

/-- **A single hole of a unitary representation** goes to `Σ_b D_{ba}(g)* det(D(g))^{1-N} |b'⟩`:
it transforms in the conjugate representation, with the determinant factor of the opposite
sublattice. Source: arXiv:1409.3085v2, lines 293–298 (the second line of the display). -/
theorem staggeredMatter_charge_c_basis_univ_of_unitary (hD : ∀ g, D g ∈ unitaryGroup n ℂ)
    (g : G) (a : n) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) (c a (basis n Finset.univ)) =
      ((D g).det ^ (1 - (N : ℤ))) • ∑ b, star (D g b a) • c b (basis n Finset.univ) := by
  have hinv : D g⁻¹ = star (D g) := by
    rw [← mul_one (D g⁻¹), ← Matrix.mem_unitaryGroup_iff.mp (hD g), ← Matrix.mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  have h1 : (D g⁻¹).det * (D g).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.det_one]
  have hdet : (D g).det ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hdet' : (D g⁻¹).det = ((D g).det)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [staggeredMatter_charge_c_basis_univ, hdet', inv_pow, ← zpow_natCast, ← zpow_neg,
    ← zpow_one_add₀ hdet, ← sub_eq_add_neg, hinv]
  simp only [Matrix.star_apply]

end FermionFock

end LGT
