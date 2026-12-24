/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

/-!
# A site of fermions with `N` colours

A site of fermions with colours `n` has the Fock space `Λ(ℂⁿ)`, the exterior algebra of the
one-particle space. The creation operator `c†_a` is left multiplication by the basis vector
`e_a`, the annihilation operator `c_a` the contraction with the coordinate functional `e_a*`,
the parity `(-1)^{Σ_a n_a}` the grade involution, and a matrix `M` acts by its second
quantization `Λ(M)`, the algebra homomorphism of the exterior algebra extending `M`.

This file proves the canonical anticommutation relations, that the parity anticommutes with the
modes and commutes with the second quantization of every matrix, and that for any representation
`D : G →* Matrix n n ℂ` the modes transform as the defining representation and its dual:
`c†_a ↦ Σ_b c†_b D_{ba}` and `c_a ↦ Σ_b D(g⁻¹)_{ab} c_b`. The site is therefore the matter of a
gauge system for any group, in particular for `U(N)` and `SU(N)` in their fundamental
representations, with the parity as Jordan–Wigner string element. For two colours
`LGT.SU2Fermion` describes it in the basis of the sectors `ℂ ⊕ ℂ² ⊕ ℂ`.

Sources: Zohar and Cirac, arXiv:1805.05347, lines 66–72 (the fermions `ψ_{x,m}` of `N` colours
and their parity) and appendix A, lines 466–514 (the groups `U(N)` and `SU(N)`); Zohar and
Burrello, arXiv:1409.3085v2, lines 143–175 (the transformation of the matter).

## Main definitions

* `LGT.FermionFock.Fock` — the Fock space `Λ(ℂⁿ)`.
* `LGT.FermionFock.cdag`, `LGT.FermionFock.c`, `LGT.FermionFock.parity`,
  `LGT.FermionFock.secondQ`.
* `LGT.FermionFock.matter` — the site as matter of a gauge system.

## Main results

* `LGT.FermionFock.isCAR`, `LGT.FermionFock.isJWString_parity` — the hypotheses of the
  fermion elimination.
* `LGT.FermionFock.secondQ_mul_cdag`, `LGT.FermionFock.secondQ_mul_c` — the transformation of
  the modes.
-/

open Matrix CliffordAlgebra

noncomputable section

namespace LGT

namespace FermionFock

variable (n : Type*)

/-- The Fock space of fermions with colours `n`: the exterior algebra `Λ(ℂⁿ)`. -/
abbrev Fock : Type _ :=
  ExteriorAlgebra ℂ (n → ℂ)

variable {n}

/-- The coordinate functional `e_a*`. -/
abbrev coord (a : n) : Module.Dual ℂ (n → ℂ) :=
  LinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) a

/-- The annihilation operator `c_a`: the contraction with the coordinate functional `e_a*`. -/
def c (a : n) : Module.End ℂ (Fock n) :=
  contractLeft (Q := 0) (coord a)

/-- The parity `(-1)^{Σ_a n_a}`: the grade involution. -/
def parity : Module.End ℂ (Fock n) :=
  (involute : Fock n →ₐ[ℂ] Fock n).toLinearMap

theorem c_ι_mul (a : n) (m : n → ℂ) (x : Fock n) :
    c a (ExteriorAlgebra.ι ℂ m * x) = m a • x - ExteriorAlgebra.ι ℂ m * c a x :=
  contractLeft_ι_mul _ _ _

theorem parity_apply (x : Fock n) : parity x = involute x :=
  rfl

/-- `{c_a, c_b} = 0`. -/
theorem c_c (a b : n) : c a * c b + c b * c a = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  change contractLeft (Q := 0) (coord a) (contractLeft (Q := 0) (coord b) x) +
    contractLeft (Q := 0) (coord b) (contractLeft (Q := 0) (coord a) x) = 0
  rw [contractLeft_comm, neg_add_cancel]

theorem parity_mul_self : (parity : Module.End ℂ (Fock n)) * parity = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  simp [parity_apply]

/-- The grade involution anticommutes with every contraction. -/
theorem involute_contractLeft (d : Module.Dual ℂ (n → ℂ)) (x : Fock n) :
    involute (contractLeft (Q := 0) d x) = -contractLeft (Q := 0) d (involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | ι_mul m x hx =>
    rw [contractLeft_ι_mul, map_sub, map_smul, map_mul, hx, involute_ι, map_mul, involute_ι]
    simp [contractLeft_ι_mul, sub_eq_add_neg]

theorem parity_anticomm_c (a : n) : parity * c a = -(c a * parity) := by
  refine LinearMap.ext fun x ↦ ?_
  exact involute_contractLeft _ x

section DecidableEq

variable [DecidableEq n]

/-- The creation operator `c†_a`: left multiplication by `e_a`. -/
def cdag (a : n) : Module.End ℂ (Fock n) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single a 1))

theorem cdag_apply (a : n) (x : Fock n) :
    cdag a x = ExteriorAlgebra.ι ℂ (Pi.single a 1) * x :=
  rfl

/-- `{c_a, c†_b} = δ_{ab}`. Source: arXiv:1805.05347, line 68. -/
theorem c_cdag (a b : n) : c a * cdag b + cdag b * c a = if a = b then 1 else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, cdag_apply, c_ι_mul,
    sub_add_cancel, Pi.single_apply]
  split_ifs with h <;> simp

/-- `{c†_a, c†_b} = 0`. -/
theorem cdag_cdag (a b : n) : cdag a * cdag b + cdag b * cdag a = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, cdag_apply, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul, LinearMap.zero_apply]

theorem parity_anticomm_cdag (a : n) : parity * cdag a = -(cdag a * parity) := by
  refine LinearMap.ext fun x ↦ ?_
  simp [parity_apply, cdag_apply]

/-- The number operator `n_a = c†_a c_a`. -/
def number (a : n) : Module.End ℂ (Fock n) :=
  cdag a * c a

/-- The parity commutes with every number operator, so mass terms built from them are admissible
in the fermion elimination. -/
theorem commute_parity_number (a : n) : Commute parity (number a) := by
  change parity * (cdag a * c a) = cdag a * c a * parity
  rw [← mul_assoc, parity_anticomm_cdag, neg_mul, mul_assoc, parity_anticomm_c, mul_neg, neg_neg,
    mul_assoc]

/-! ### Majorana operators and the exchange of creation and annihilation -/

omit [DecidableEq n] in
/-- `c_a c_a = 0`. -/
theorem c_mul_self (a : n) : c a * c a = 0 :=
  LinearMap.ext fun x ↦ contractLeft_contractLeft (Q := 0) (coord a) x

/-- `c†_a c†_a = 0`. -/
theorem cdag_mul_self (a : n) : cdag a * cdag a = 0 :=
  LinearMap.ext fun x ↦ by
    simp [cdag_apply, ← mul_assoc]

/-- `c_a c†_a + c†_a c_a = 1`. -/
theorem c_cdag_self (a : n) : c a * cdag a + cdag a * c a = 1 := by
  simpa using c_cdag a a

/-- For distinct colours `{c_b, c†_a} = 0`. -/
theorem c_cdag_of_ne {a b : n} (h : b ≠ a) : c b * cdag a + cdag a * c b = 0 := by
  simpa [h] using c_cdag b a

/-- The number operator is a projection: `n_a n_a = n_a`. -/
theorem number_mul_self (a : n) : number a * number a = number a := by
  have h : cdag a * (c a * cdag a) * c a = cdag a * c a - cdag a * cdag a * (c a * c a) := by
    rw [← sub_eq_iff_eq_add.mpr (c_cdag_self a).symm]
    noncomm_ring
  rw [number, show cdag a * c a * (cdag a * c a) = cdag a * (c a * cdag a) * c a by noncomm_ring,
    h, c_mul_self, mul_zero, sub_zero]

/-- **The Majorana operator** `γ_a = c_a + c†_a` of the colour `a`. -/
def majorana (a : n) : Module.End ℂ (Fock n) :=
  c a + cdag a

/-- `γ_a² = 1`. -/
theorem majorana_mul_self (a : n) : majorana a * majorana a = 1 := by
  rw [show majorana a * majorana a =
      c a * c a + (c a * cdag a + cdag a * c a) + cdag a * cdag a by
    rw [majorana]; noncomm_ring, c_mul_self, cdag_mul_self, c_cdag_self, zero_add, add_zero]

/-- **Conjugation by `γ_a` exchanges `c_a` and `c†_a`**: `γ_a c_a γ_a = c†_a`. -/
theorem majorana_mul_c_mul_majorana (a : n) : majorana a * c a * majorana a = cdag a := by
  have h : majorana a * c a * majorana a =
      cdag a * (c a * cdag a + cdag a * c a) + c a * c a * (c a + cdag a) +
        cdag a * (c a * c a) - cdag a * cdag a * c a := by
    rw [majorana]; noncomm_ring
  rw [h, c_cdag_self, c_mul_self, cdag_mul_self]
  simp

/-- `γ_a c†_a γ_a = c_a`. -/
theorem majorana_mul_cdag_mul_majorana (a : n) : majorana a * cdag a * majorana a = c a := by
  have h : majorana a * cdag a * majorana a =
      c a * (cdag a * c a + c a * cdag a) - c a * c a * cdag a + c a * (cdag a * cdag a) +
        cdag a * cdag a * (c a + cdag a) := by
    rw [majorana]; noncomm_ring
  rw [h, add_comm (cdag a * c a), c_cdag_self, c_mul_self, cdag_mul_self]
  simp

/-- For distinct colours `γ_a` anticommutes with `c_b`. -/
theorem majorana_anticomm_c {a b : n} (h : a ≠ b) : majorana a * c b = -(c b * majorana a) := by
  have h1 := c_c a b
  have h2 := c_cdag_of_ne h.symm
  rw [majorana, eq_neg_iff_add_eq_zero, add_mul, mul_add, add_add_add_comm, h1, zero_add,
    add_comm, h2]

/-- For distinct colours `γ_a` anticommutes with `c†_b`. -/
theorem majorana_anticomm_cdag {a b : n} (h : a ≠ b) :
    majorana a * cdag b = -(cdag b * majorana a) := by
  have h1 := c_cdag_of_ne h
  have h2 := cdag_cdag a b
  rw [majorana, eq_neg_iff_add_eq_zero, add_mul, mul_add, add_add_add_comm, h1, h2, add_zero]

/-- **Conjugation by `γ_a` maps `n_a` to `1 - n_a`**. -/
theorem majorana_mul_number_mul_majorana (a : n) :
    majorana a * number a * majorana a = 1 - number a := by
  have h : majorana a * number a * majorana a =
      (majorana a * cdag a * majorana a) * (majorana a * c a * majorana a) := by
    rw [number, show majorana a * cdag a * majorana a * (majorana a * c a * majorana a) =
      majorana a * cdag a * (majorana a * majorana a) * c a * majorana a by noncomm_ring,
      majorana_mul_self]
    noncomm_ring
  rw [h, majorana_mul_c_mul_majorana, majorana_mul_cdag_mul_majorana, number,
    ← c_cdag_self a, add_sub_cancel_right]

/-- For distinct colours `γ_a` commutes with `n_b`. -/
theorem commute_majorana_number {a b : n} (h : a ≠ b) : Commute (majorana a) (number b) := by
  change majorana a * (cdag b * c b) = cdag b * c b * majorana a
  rw [← mul_assoc, majorana_anticomm_cdag h, neg_mul, mul_assoc, majorana_anticomm_c h, mul_neg,
    neg_neg, mul_assoc]

/-- The parity `1 - 2 n_a` of the colour `a`. -/
def colourParity (a : n) : Module.End ℂ (Fock n) :=
  1 - (2 : ℂ) • number a

theorem colourParity_mul_self (a : n) : colourParity a * colourParity a = 1 := by
  simp only [colourParity, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm,
    number_mul_self]
  module

/-- `1 - 2 n_a` anticommutes with `c_a`. -/
theorem colourParity_anticomm_c (a : n) : colourParity a * c a = -(c a * colourParity a) := by
  have h1 : number a * c a = 0 := by rw [number, mul_assoc, c_mul_self, mul_zero]
  have h2 : c a * number a = c a := by
    rw [number, ← mul_assoc, eq_sub_of_add_eq (c_cdag_self a), sub_mul, one_mul,
      mul_assoc, c_mul_self, mul_zero, sub_zero]
  rw [colourParity, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, one_mul, mul_one,
    smul_zero, sub_zero]
  module

/-- `1 - 2 n_a` anticommutes with `c†_a`. -/
theorem colourParity_anticomm_cdag (a : n) :
    colourParity a * cdag a = -(cdag a * colourParity a) := by
  have h1 : number a * cdag a = cdag a := by
    rw [number, mul_assoc, eq_sub_of_add_eq (c_cdag_self a), mul_sub, mul_one, ← mul_assoc,
      cdag_mul_self, zero_mul, sub_zero]
  have h2 : cdag a * number a = 0 := by rw [number, ← mul_assoc, cdag_mul_self, zero_mul]
  rw [colourParity, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, one_mul, mul_one,
    smul_zero, sub_zero]
  module

/-- For distinct colours `n_a` commutes with `c_b`. -/
theorem commute_number_c {a b : n} (h : a ≠ b) : Commute (number a) (c b) := by
  have h1 : c a * c b = -(c b * c a) := eq_neg_of_add_eq_zero_left (c_c a b)
  have h2 : cdag a * c b = -(c b * cdag a) := eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (c_cdag_of_ne h.symm))
  change cdag a * c a * c b = c b * (cdag a * c a)
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]

/-- For distinct colours `n_a` commutes with `c†_b`. -/
theorem commute_number_cdag {a b : n} (h : a ≠ b) : Commute (number a) (cdag b) := by
  have h1 : c a * cdag b = -(cdag b * c a) := eq_neg_of_add_eq_zero_left (c_cdag_of_ne h)
  have h2 : cdag a * cdag b = -(cdag b * cdag a) := eq_neg_of_add_eq_zero_left (cdag_cdag a b)
  change cdag a * c a * cdag b = cdag b * (cdag a * c a)
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]

/-- For distinct colours `1 - 2 n_a` commutes with `γ_b`. -/
theorem commute_colourParity_majorana {a b : n} (h : a ≠ b) :
    Commute (colourParity a) (majorana b) :=
  ((Commute.one_left _).sub_left (((commute_majorana_number h.symm).symm).smul_left _))

end DecidableEq

variable [Fintype n] [DecidableEq n]

/-- The second quantization `Λ(M)` of a matrix. -/
def secondQ (M : Matrix n n ℂ) : Module.End ℂ (Fock n) :=
  (ExteriorAlgebra.map (Matrix.toLin' M)).toLinearMap

theorem secondQ_apply (M : Matrix n n ℂ) (x : Fock n) :
    secondQ M x = ExteriorAlgebra.map (Matrix.toLin' M) x :=
  rfl

/-- `Λ(M) |Ω⟩ = |Ω⟩`. -/
@[simp]
theorem secondQ_apply_one (M : Matrix n n ℂ) : secondQ M (1 : Fock n) = 1 := by
  rw [secondQ_apply, map_one]

theorem secondQ_mul (M N : Matrix n n ℂ) : secondQ (M * N) = secondQ M * secondQ N := by
  rw [secondQ, secondQ, secondQ, Matrix.toLin'_apply', Matrix.mulVecLin_mul,
    ← ExteriorAlgebra.map_comp_map]
  rfl

theorem secondQ_one : secondQ (1 : Matrix n n ℂ) = 1 := by
  rw [secondQ, Matrix.toLin'_apply', Matrix.mulVecLin_one, ExteriorAlgebra.map_id]
  rfl

/-- The second quantization of a representation. -/
def chargeHom {G : Type*} [Group G] (D : G →* Matrix n n ℂ) : G →* Module.End ℂ (Fock n) where
  toFun g := secondQ (D g)
  map_one' := by rw [map_one, secondQ_one]
  map_mul' g h := by rw [map_mul, secondQ_mul]

theorem commute_parity_secondQ (M : Matrix n n ℂ) : Commute parity (secondQ M) := by
  have h : (involute : Fock n →ₐ[ℂ] Fock n).comp (ExteriorAlgebra.map (Matrix.toLin' M)) =
      (ExteriorAlgebra.map (Matrix.toLin' M)).comp involute := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)
    simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ι]
    exact (involute_ι _).trans (by rw [involute_ι, map_neg, ExteriorAlgebra.map_apply_ι])
  exact LinearMap.ext fun x ↦ congrArg (fun f : Fock n →ₐ[ℂ] Fock n ↦ f x) h

/-! ### The transformation of the modes -/

/-- `Λ(M) c†_a = Σ_b M_{ba} c†_b Λ(M)`: the creation operators transform as the defining
representation. -/
theorem secondQ_mul_cdag (M : Matrix n n ℂ) (a : n) :
    secondQ M * cdag a = (∑ b, M b a • cdag b) * secondQ M := by
  refine LinearMap.ext fun x ↦ ?_
  have hv : Matrix.toLin' M (Pi.single a 1) = ∑ b, M b a • Pi.single b 1 := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [mul_apply_eq_comp, cdag_apply, secondQ_apply, map_mul,
    ExteriorAlgebra.map_apply_ι, hv, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.sum_mul, smul_mul_assoc]

/-- The second quantization intertwines contractions: `Λ(M) (d ⌋ x) = (d ∘ N) ⌋ Λ(M) x` when
`N M = 1`. -/
theorem map_contractLeft {M N : Matrix n n ℂ} (h : N * M = 1) (d : Module.Dual ℂ (n → ℂ))
    (x : Fock n) :
    ExteriorAlgebra.map (Matrix.toLin' M) (contractLeft (Q := 0) d x) =
      contractLeft (Q := 0) (d ∘ₗ Matrix.toLin' N) (ExteriorAlgebra.map (Matrix.toLin' M) x) := by
  have hNM : ∀ m, Matrix.toLin' N (Matrix.toLin' M m) = m := fun m ↦ by
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
      h, Matrix.mulVecLin_one, LinearMap.id_apply]
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul m x hx =>
    rw [contractLeft_ι_mul, map_sub, map_smul, map_mul, hx, map_mul, ExteriorAlgebra.map_apply_ι,
      contractLeft_ι_mul, LinearMap.comp_apply, hNM]

/-- `Λ(M) c_a = Σ_b N_{ab} c_b Λ(M)` when `N M = 1`: the annihilation operators transform as
the dual representation. -/
theorem secondQ_mul_c {M N : Matrix n n ℂ} (h : N * M = 1) (a : n) :
    secondQ M * c a = (∑ b, N a b • c b) * secondQ M := by
  have hd : (coord a) ∘ₗ Matrix.toLin' N =
      ∑ b, N a b • coord b := by
    ext v
    simp [Matrix.mulVec, dotProduct]
  refine LinearMap.ext fun x ↦ ?_
  change ExteriorAlgebra.map (Matrix.toLin' M) (contractLeft (Q := 0) (coord a) x) = _
  rw [map_contractLeft h, hd, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  rfl

/-! ### The site as matter -/

variable {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

/-- **The site of fermions with colours `n` as matter**: the gauge transformation `g` acts by the
second quantization of `D(g)`, and the modes transform as the defining representation `D` and its
dual. Source: arXiv:1409.3085v2, lines 148–153; arXiv:1805.05347, lines 66–72. -/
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

end FermionFock

end LGT
