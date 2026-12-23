/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SU2HalfGenerators
import LGTLean.Gauge.JordanWigner
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A site of two-colour fermions

A site of fermions with two colours, `r` and `g`, has the Fock space `Λ(ℂ²) = ℂ ⊕ ℂ² ⊕ ℂ`: the
empty state, the one-particle states `|a⟩`, and the pair `|rg⟩ = c†_r c†_g |0⟩`. It is realized
here as `ℂ × (Fin 2 → ℂ) × ℂ`, colour `0 = r`, `1 = g`. The creation and annihilation operators
are `c†_a (z, v, w) = (0, z e_a, (ε v)_a)` and `c_a (z, v, w) = (v_a, w ε_a, 0)`, with
`ε = [[0, 1], [-1, 0]]`. A matrix `M` acts by `(z, v, w) ↦ (z, M v, det M · w)`, the second
quantization of `M`.

This file proves the canonical anticommutation relations, that the parity anticommutes with the
modes and commutes with the action of every matrix, and that for any representation
`D : G →* GL₂` the modes transform as the defining representation: `c†_a ↦ Σ_b c†_b D_{ba}`.
This is the matter of the `SU(2)` gauge theories of the sources, `SU(2)` acting through `D`, and
also of `U(2)`.

The colour charges `Q^α = ½ Σ_{ab} c†_a (σ_α)_{ab} c_b` satisfy `(Q^α)² = ¼ (n_r - n_g)²` for every
`α`.

Sources: Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 61–72 (two colours, `Q^α`) and
line 107 (`(Q^α)² = ¼ (n_r - n_g)²`); Zohar and Burrello, arXiv:1409.3085v2, lines 143–175 (the
transformation of the matter).

## Main definitions

* `LGT.SU2Fermion.siteBasis` — the occupation basis of the site.
* `LGT.SU2Fermion.cdag`, `LGT.SU2Fermion.c`, `LGT.SU2Fermion.parity`.
* `LGT.SU2Fermion.matter` — the site as matter of a gauge system.

## Main results

* `LGT.SU2Fermion.isCAR`, `LGT.SU2Fermion.isJWString_parity` — the hypotheses of
  `LGT.GaugeSystem.jwAnnihilation_jwCreation`.
* `LGT.SU2Fermion.chargeMatrix_siteBasis` — the site carries the representation `1 ⊕ D ⊕ det D`.
* `LGT.SU2Fermion.charge_sq` — `(Q^α)² = ¼ (n_r - n_g)²`.
-/

open Matrix

noncomputable section

namespace LGT

namespace SU2Fermion

open SU2Half (ε)

/-- The Fock space of two fermionic modes. -/
abbrev Site := ℂ × (Fin 2 → ℂ) × ℂ

/-- **The occupation basis of the site** `ℂ × ℂ² × ℂ`: the empty state (`Sum.inl ()`), the
one-particle states of the two colours (`Sum.inr (Sum.inl a)`) and the pair
(`Sum.inr (Sum.inr ())`). -/
def siteBasis : Module.Basis (Unit ⊕ Fin 2 ⊕ Unit) ℂ Site :=
  (Module.Basis.singleton Unit ℂ).prod
    ((Pi.basisFun ℂ (Fin 2)).prod (Module.Basis.singleton Unit ℂ))

/-- `c†_a`. -/
def cdag (a : Fin 2) : Module.End ℂ Site where
  toFun p := (0, p.1 • Pi.single a 1, (ε *ᵥ p.2.1) a)
  map_add' p q := by
    ext <;> simp [Matrix.mulVec_add, add_mul]
  map_smul' z p := by
    ext <;> simp [smul_smul, Matrix.mulVec_smul]

/-- `c_a`. -/
def c (a : Fin 2) : Module.End ℂ Site where
  toFun p := (p.2.1 a, p.2.2 • fun b ↦ ε a b, 0)
  map_add' p q := by
    ext <;> simp [add_mul]
  map_smul' z p := by
    ext <;> simp [smul_smul]

/-- The parity `(-1)^{n_r + n_g}`. -/
def parity : Module.End ℂ Site where
  toFun p := (p.1, -p.2.1, p.2.2)
  map_add' p q := by
    ext <;> simp [add_comm]
  map_smul' z p := by
    ext <;> simp

/-- The second quantization of a matrix: `(z, v, w) ↦ (z, M v, det M · w)`. -/
def secondQ (M : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Site where
  toFun p := (p.1, M *ᵥ p.2.1, M.det * p.2.2)
  map_add' p q := by
    ext <;> simp [Matrix.mulVec_add, mul_add]
  map_smul' z p := by
    ext <;> simp [Matrix.mulVec_smul]; ring

@[simp] theorem cdag_apply (a : Fin 2) (p : Site) :
    cdag a p = (0, p.1 • Pi.single a 1, (ε *ᵥ p.2.1) a) := rfl

@[simp] theorem c_apply (a : Fin 2) (p : Site) : c a p = (p.2.1 a, p.2.2 • fun b ↦ ε a b, 0) :=
  rfl

@[simp] theorem parity_apply (p : Site) : parity p = (p.1, -p.2.1, p.2.2) := rfl

@[simp] theorem secondQ_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (p : Site) :
    secondQ M p = (p.1, M *ᵥ p.2.1, M.det * p.2.2) := rfl

theorem secondQ_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    secondQ (M * N) = secondQ M * secondQ N := by
  refine LinearMap.ext fun p ↦ ?_
  simp [Matrix.mulVec_mulVec, Matrix.det_mul, mul_assoc]

theorem secondQ_one : secondQ 1 = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  simp

/-- The second quantization of a representation. -/
def chargeHom {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) :
    G →* Module.End ℂ Site where
  toFun g := secondQ (D g)
  map_one' := by rw [map_one, secondQ_one]
  map_mul' g h := by rw [map_mul, secondQ_mul]

/-- `{c_a, c†_b} = δ_{ab}`. -/
theorem c_cdag (a b : Fin 2) : c a * cdag b + cdag b * c a = if a = b then 1 else 0 := by
  refine LinearMap.ext fun p ↦ ?_
  fin_cases a <;> fin_cases b <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (try funext i) <;> (try fin_cases i) <;>
    simp [ε, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]

/-- `{c_a, c_b} = 0`. -/
theorem c_c (a b : Fin 2) : c a * c b + c b * c a = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  fin_cases a <;> fin_cases b <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (try funext i) <;> (try fin_cases i) <;>
    simp [ε]

/-- `{c†_a, c†_b} = 0`. -/
theorem cdag_cdag (a b : Fin 2) : cdag a * cdag b + cdag b * cdag a = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  fin_cases a <;> fin_cases b <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (try funext i) <;> (try fin_cases i) <;>
    simp [ε, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem parity_mul_self : parity * parity = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  simp

theorem parity_anticomm_c (a : Fin 2) : parity * c a = -(c a * parity) := by
  refine LinearMap.ext fun p ↦ ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

theorem parity_anticomm_cdag (a : Fin 2) : parity * cdag a = -(cdag a * parity) := by
  refine LinearMap.ext fun p ↦ ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Matrix.mulVec_neg]

theorem commute_parity_secondQ (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute parity (secondQ M) := by
  refine LinearMap.ext fun p ↦ ?_
  simp [Matrix.mulVec_neg]

/-- `M c†_a = Σ_b c†_b M_{ba} M` on the Fock space: the creation operators transform as the
defining representation, through `Mᵀ ε M = det M · ε`. -/
theorem secondQ_mul_cdag (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) :
    secondQ M * cdag a = (∑ b, M b a • cdag b) * secondQ M := by
  refine LinearMap.ext fun p ↦ ?_
  have hε := SU2Half.transpose_mul_ε_mul M
  have hε' : ∀ v : Fin 2 → ℂ, M.det * (ε *ᵥ v) a = ((Mᵀ * ε * M) *ᵥ v) a := fun v ↦ by
    rw [hε, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext i
    fin_cases i <;> fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      
  · have := hε' p.2.1
    simp only [Module.End.mul_apply, cdag_apply, secondQ_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    rw [this]
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, ε] <;> ring

/-- `M c_a = Σ_b c_b (M⁻¹)_{ab} M` for invertible `M`: the annihilation operators transform as
the dual. -/
theorem secondQ_mul_c {M N : Matrix (Fin 2) (Fin 2) ℂ} (h : N * M = 1) (a : Fin 2) :
    secondQ M * c a = (∑ b, N a b • c b) * secondQ M := by
  have hM : M * N = 1 := mul_eq_one_comm.mp h
  have hdet : N.det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hε := SU2Half.mul_ε_mul_transpose N
  -- `M ε_a = det M · (N ε)_a`, from `N ε Nᵀ = det N · ε`
  have key : M * εᵀ = M.det • (N * ε)ᵀ := by
    have e1 : N * ε = N.det • (ε * Mᵀ) := by
      calc N * ε = N * ε * (Nᵀ * Mᵀ) := by
            rw [← Matrix.transpose_mul, hM, Matrix.transpose_one, Matrix.mul_one]
        _ = N.det • (ε * Mᵀ) := by rw [← Matrix.mul_assoc, hε, Matrix.smul_mul]
    rw [e1, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, smul_smul,
      mul_comm, hdet, one_smul]
  refine LinearMap.ext fun p ↦ ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Module.End.mul_apply, c_apply, secondQ_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    rw [show ∑ x, N a x * (M *ᵥ p.2.1) x = (N *ᵥ (M *ᵥ p.2.1)) a from rfl,
      Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  · funext i
    have := congrFun (congrFun key i) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two] at this
    simp only [Module.End.mul_apply, c_apply, secondQ_apply, Fin.sum_univ_two,
      LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    linear_combination p.2.2 * this
  · simp

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- **The two-colour fermion site as matter**: the modes transform as the defining
representation `D` and its dual. Source: arXiv:1409.3085v2, lines 148–153. -/
def matter : Matter D (Module.End ℂ Site) where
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

/-- **The fermion site carries `1 ⊕ D ⊕ det D`**: in the basis `siteBasis`, the gauge
transformation `g` acts by `1` on the empty state, by `D(g)` on the one-particle states and by
`det D(g)` on the pair. -/
theorem chargeMatrix_siteBasis (g : G) :
    (matter D).chargeMatrix siteBasis g =
      fromBlocks 1 0 0 (fromBlocks (D g) 0 0 (Matrix.of fun _ _ ↦ (D g).det)) := by
  ext (i | i | i) (j | j | j) <;>
    simp [Matter.chargeMatrix, LinearMap.toMatrixAlgEquiv_apply, siteBasis, matter, chargeHom]

/-- The charge of the fermion site on the basis `siteBasis`. -/
theorem charge_siteBasis (g : G) (x : Unit ⊕ Fin 2 ⊕ Unit) :
    ((matter D).charge g : Module.End ℂ Site) (siteBasis x) =
      ∑ x', (matter D).chargeMatrix siteBasis g x' x • siteBasis x' :=
  Matter.charge_basis _ _ g x

theorem parity_mem_invariants : parity ∈ (matter D).invariants :=
  (Matter.mem_invariants_iff _).mpr fun g ↦ (commute_parity_secondQ (D g)).symm

/-- The site satisfies the canonical anticommutation relations. -/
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

/-- The colour charge `Q^α = ½ Σ_{ab} c†_a (σ_α)_{ab} c_b`. Source: arXiv:1505.04441, line 72. -/
def charge (α : Fin 3) : Module.End ℂ Site :=
  ∑ a, ∑ b, ((1 / 2 : ℂ) * SU2Half.pauli α a b) • (cdag a * c b)

/-- The number operator `n_a = c†_a c_a`. -/
def number (a : Fin 2) : Module.End ℂ Site :=
  cdag a * c a

/-- **`(Q^α)² = ¼ (n_r - n_g)²`** for every `α`. Source: arXiv:1505.04441, line 107. -/
theorem charge_sq (α : Fin 3) :
    charge α * charge α = (1 / 4 : ℂ) • ((number 0 - number 1) * (number 0 - number 1)) := by
  refine LinearMap.ext fun p ↦ ?_
  fin_cases α <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (try funext i) <;> (try fin_cases i) <;>
    simp [charge, number, SU2Half.pauli, ε, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end SU2Fermion

end LGT

end
