/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Gauge.MatterMap
import LGTLean.Net.LadderPhase
import LGTLean.Realization.FermionNumber

/-!
# Fermions with `N` colours as matter of a gauge system

For a representation `D : G →* Matrix n n ℂ` the Fock space `Λ(ℂⁿ)` of `LGT.FermionFock` is a
matter site (`LGT.FermionFock.matter`): the gauge transformation `g` acts by the second
quantization `Λ(D(g))`, and the modes transform as the defining representation and its dual. The
group is arbitrary; the sources treat `U(N)` and `SU(N)` in their fundamental representations. The
parity is a Jordan–Wigner string element, and the number of fermions is gauge invariant.

Written in the occupation basis, as operators on `Finset n →₀ ℂ`, it is a matter site of the form
required by the configuration matrices of `LGT.GroupElement.matrixSystem`
(`LGT.FermionFock.basisMatter`), with the gauge action twisted by a character, such as the
determinant factor `det(D(g⁻¹))` of the staggered fermions on the odd vertices
(`LGT.FermionFock.detChar`, `LGTLean.Realization.StaggeredFermion`).

The operators themselves are in `LGTLean.Realization.FermionFock` and
`LGTLean.Realization.FermionFockBasis`, which mention no gauge theory.

Sources: Zohar and Cirac, arXiv:1805.05347, lines 66–68 and appendix A, lines 466–514; Zohar and
Burrello, arXiv:1409.3085v2, lines 143–175; Zohar, Farace, Reznik and Cirac, arXiv:1607.08121,
`DigSimLong_Final.tex`, lines 184–205.

## Main definitions

* `LGT.FermionFock.matter` — the site as matter of a gauge system.
* `LGT.FermionFock.basisMatter` — the site as matter in the occupation basis.

## Main results

* `LGT.FermionFock.isCAR`, `LGT.FermionFock.isJWString_parity` — the hypotheses of the
  fermion elimination.
* `LGT.FermionFock.totalNumber_mem_invariants` — the number of fermions is gauge invariant.
* `LGT.FermionFock.parity_mem_basisMatter_invariants`,
  `LGT.FermionFock.number_mem_basisMatter_invariants` — both are gauge invariant.
* `LGT.FermionFock.isLadder_number_ψdag`, `LGT.FermionFock.isLadder_number_ψ` — `[N, ψ†_m] = ψ†_m`
  and `[N, ψ_m] = -ψ_m`; `LGT.FermionFock.isPhased_powNumber_ψdag`,
  `LGT.FermionFock.isPhased_powNumber_ψ` — `u^N ψ†_m = u ψ†_m u^N` and `u^N ψ_m = u⁻¹ ψ_m u^N`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {G : Type*} [Group G]

section Fock

variable {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ)

/-- **The site of fermions with colours `n` as matter**: the gauge transformation `g` acts by the
second quantization of `D(g)`, and the modes transform as the defining representation `D` and its
dual. Source: arXiv:1409.3085v2, lines 148–153; arXiv:1805.05347, lines 66–68. -/
def matter : Matter D (Module.End ℂ (Fock n)) where
  charge := (chargeHom D).toHomUnits
  ψ := c
  ψdag := cdag
  charge_ψdag g := by
    funext a
    simp only [Function.comp_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    rw [MonoidHom.coe_toHomUnits]
    change secondQ (D g) * cdag a = _ * secondQ (D g)
    rw [secondQ_mul_cdag]
    congr 1
    simp only [Matrix.vecMul, dotProduct, liftMatrix_apply, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one]
  charge_ψ g := by
    funext a
    simp only [Function.comp_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    rw [MonoidHom.coe_toHomUnits]
    change secondQ (D g) * c a = _ * secondQ (D g)
    rw [secondQ_mul_c (N := D g⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])]
    simp only [Matrix.mulVec, dotProduct, liftMatrix_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

theorem parity_mem_invariants : parity ∈ (matter D).invariants :=
  (Matter.mem_invariants_iff _).mpr fun g ↦ (commute_parity_secondQ (D g)).symm

/-- The site satisfies the canonical anticommutation relations. Source: arXiv:1805.05347,
line 68. -/
theorem isCAR : (matter D).IsCAR where
  ψ_ψ := c_c
  ψdag_ψdag := cdag_cdag
  ψ_ψdag := c_cdag

/-- The parity is a Jordan–Wigner string element. -/
theorem isJWString_parity : (matter D).IsJWString parity where
  mul_self := parity_mul_self
  mem_invariants := parity_mem_invariants D
  anticomm_ψ := parity_anticomm_c
  anticomm_ψdag := parity_anticomm_cdag

/-- **The number of fermions is gauge invariant**, for every representation of every group. -/
theorem totalNumber_mem_invariants :
    totalNumber n ∈ (matter D).invariants :=
  (Matter.mem_invariants_iff _).mpr fun g ↦ (commute_totalNumber_secondQ (D g)).symm

end Fock

/-! ### The occupation basis -/

variable {n : Type*} [Fintype n] [LinearOrder n] (D : G →* Matrix n n ℂ) (χ : G →* ℂˣ)

/-- **The site of fermions with colours `n` in the occupation basis**: the matter
`LGT.FermionFock.matter` of the representation `D`, with the gauge action twisted by the
character `χ`, written as operators on `Finset n →₀ ℂ`. The gauge transformation `g` acts by
`χ(g) Λ(D(g))`. Source: arXiv:1607.08121, lines 158–163 and 189–205. -/
def basisMatter : Matter D (Module.End ℂ (Finset n →₀ ℂ)) :=
  ((matter D).twist χ).map (basisConj n).toAlgHom

/-- The annihilation multiplet in the occupation basis. -/
theorem basisMatter_ψ (a : n) : (basisMatter D χ).ψ a = basisConj n (c a) :=
  rfl

/-- The creation multiplet in the occupation basis. -/
theorem basisMatter_ψdag (a : n) : (basisMatter D χ).ψdag a = basisConj n (cdag a) :=
  rfl

/-- **`ψ†_a` is the adjoint of `ψ_a`** in the occupation basis: `⟨o|ψ†_a|o'⟩ = ⟨o'|ψ_a|o⟩*`. -/
theorem basisMatter_ψdag_single_apply (a : n) (o o' : Finset n) :
    (basisMatter D χ).ψdag a (Finsupp.single o' 1) o =
      star ((basisMatter D χ).ψ a (Finsupp.single o 1) o') :=
  basisConj_cdag_single_apply a o o'

/-- **The parity `(-1)^{|s|}` is gauge invariant.** -/
theorem parity_mem_basisMatter_invariants :
    diagEnd (fun s : Finset n ↦ (-1 : ℂ) ^ s.card) ∈ (basisMatter D χ).invariants := by
  rw [← basisConj_parity]
  exact Matter.map_mem_invariants _ _ (Matter.mem_twist_invariants _ _ (parity_mem_invariants D))

/-- **The number operator `|s|` is gauge invariant**: it is `Σ_a ψ†_a ψ_a`. Source:
arXiv:1607.08121, line 374. -/
theorem number_mem_basisMatter_invariants :
    diagEnd (fun s : Finset n ↦ (s.card : ℂ)) ∈ (basisMatter D χ).invariants := by
  have h : (basisMatter D χ).ψdag ⬝ᵥ (basisMatter D χ).ψ =
      diagEnd fun s : Finset n ↦ (s.card : ℂ) := by
    rw [← basisConj_sum_number, map_sum]
    simp only [dotProduct, basisMatter_ψ, basisMatter_ψdag, number, map_mul]
  rw [← h]
  exact (basisMatter D χ).dotProduct_ψdag_ψ_mem_invariants

/-- The gauge action of the site in the occupation basis: `χ(g) Λ(D(g))`. -/
theorem basisMatter_charge (g : G) :
    ((basisMatter D χ).charge g : Module.End ℂ (Finset n →₀ ℂ)) =
      (χ g : ℂ) • basisConj n (secondQ (D g)) := by
  change basisConj n (algebraMap ℂ _ (χ g : ℂ) * secondQ (D g)) = _
  rw [map_mul, AlgEquiv.commutes, Algebra.smul_def]

/-! ### Ladder and phase relations of the site

In the occupation basis the number `|s|` of fermions and `u^{|s|}` are diagonal, and moving them
past `ψ†_m` or `ψ_m` shifts `|s|` by `±1`. -/

/-- **The number of fermions rises by one under creation**: `[N, ψ†_m] = ψ†_m`, `N = Σ_m ψ†_m ψ_m`.
Source: arXiv:1607.08121, lines 1768–1774. -/
theorem isLadder_number_ψdag (a : n) :
    IsLadder (diagEnd fun s : Finset n ↦ (s.card : ℂ)) (1 : ℂ) ((basisMatter D χ).ψdag a) := by
  rw [IsLadder, basisMatter_ψdag, diagEnd_mul_basisConj_cdag a
    (g := fun t ↦ (t.card : ℂ) + 1) fun t ht ↦ by
      rw [Finset.card_insert_of_notMem ht]; push_cast; rfl,
    diagEnd_add_one, mul_add, mul_one, add_sub_cancel_left, one_smul]

/-- The number of fermions falls by one under annihilation: `[N, ψ_m] = -ψ_m`. -/
theorem isLadder_number_ψ (a : n) :
    IsLadder (diagEnd fun s : Finset n ↦ (s.card : ℂ)) (-1 : ℂ) ((basisMatter D χ).ψ a) := by
  have h : diagEnd (fun s : Finset n ↦ (s.card : ℂ) - 1) - diagEnd (fun s ↦ (s.card : ℂ)) =
      (-1 : ℂ) • 1 := Finsupp.lhom_ext fun s r ↦ by simp [sub_mul]
  rw [IsLadder, basisMatter_ψ, diagEnd_mul_basisConj_c a (g := fun s ↦ (s.card : ℂ) - 1)
    fun s hs ↦ by rw [← Finset.card_erase_add_one hs]; push_cast; ring, ← mul_sub, h,
    mul_smul_comm, mul_one]

/-- `u^N ψ†_m = u ψ†_m u^N`. -/
theorem isPhased_powNumber_ψdag (u : ℂ) (a : n) :
    IsPhased (powNumber n u) u ((basisMatter D χ).ψdag a) := by
  rw [IsPhased, basisMatter_ψdag, powNumber, diagEnd_mul_basisConj_cdag a
    (g := fun t ↦ u * u ^ t.card) fun t ht ↦ by rw [Finset.card_insert_of_notMem ht, pow_succ,
      mul_comm], diagEnd_const_mul, mul_smul_comm]

/-- `u^N ψ_m = u' ψ_m u^N` when `u' u = 1`. -/
theorem isPhased_powNumber_ψ {u u' : ℂ} (huu : u' * u = 1) (a : n) :
    IsPhased (powNumber n u) u' ((basisMatter D χ).ψ a) := by
  rw [IsPhased, basisMatter_ψ, powNumber, diagEnd_mul_basisConj_c a
    (g := fun s ↦ u' * u ^ s.card) fun s hs ↦ by
      rw [← Finset.card_erase_add_one hs, pow_succ, mul_left_comm, huu, mul_one],
    diagEnd_const_mul, mul_smul_comm]

end FermionFock

end LGT
