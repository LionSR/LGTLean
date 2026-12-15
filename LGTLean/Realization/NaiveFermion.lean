/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.FermionFockBasis

/-!
# Naive fermions: two species of one abelian charge

A vertex of the naive discretization of the Dirac field in two spatial dimensions carries two
fermion species, the components of a two-component spinor `ψ = (c, d)`, with the local charge
`Q = ψ†ψ - 1 = N^C + N^D - 1`. Both species carry the same abelian charge, so the gauge group acts
on the spinor through the character `c` times the identity matrix (`LGT.AbelianFlux.scalarRep`),
which commutes with every matrix on the spinor index, in particular with the Dirac matrices
`α_{1,2} = σ_{x,y}` and `β = σ_z` of the naive hopping and mass terms.

This file provides:

* the scalar representation `g ↦ c(g) 1` on `s` species and the gauge link for it obtained from
  a link of the character `c` (`LGT.AbelianFlux.diagonalLink`), whose link variable is the
  abelian link variable times the identity of the spinor index;
* the naive fermion site, the fermions of two colours of `LGT.FermionFock` in the occupation basis
  with the gauge action `Θ_g = χ(g)^Q`, `Q = N^C + N^D - 1` (`LGT.NaiveFermion.matter_charge`,
  `LGT.NaiveFermion.chargeOp_eq`);
* the exchange of creation and annihilation operators of the second species: the unitary
  involution `P = (1 - 2N^C)(d + d†)` maps `c ↦ c` and `d ↦ d†`, and the charge
  `N^C + N^D - 1` to `N^C - N^D` (`LGT.NaiveFermion.particleHole_mul_chargeFock_mul_particleHole`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, `progrep.tex`, lines 1937–1966 (naive
fermions in `2 + 1` dimensions: the spinor `ψ = (c, d)` at line 1945, the charge
`Q = ψ†ψ - 1 = N^C + N^D - 1` at line 1952, the exchange `d ↔ d†` giving `N^C - N^D` at
lines 1953–1957, and `H_naive` at line 1962).

## Main definitions

* `LGT.AbelianFlux.scalarRep`, `LGT.AbelianFlux.diagonalLink`.
* `LGT.NaiveFermion.matter` — the naive fermion site.
* `LGT.NaiveFermion.chargeOp` — the charge `Q = N^C + N^D - 1` in the occupation basis.
* `LGT.NaiveFermion.particleHole` — the exchange `d ↔ d†`.

## Main results

* `LGT.NaiveFermion.matter_charge` — **`Θ_g |s⟩ = χ(g)^{|s| - 1} |s⟩`**, the gauge action
  `χ(g)^Q`.
* `LGT.NaiveFermion.chargeOp_eq` — `Q = N^C + N^D - 1`.
* `LGT.NaiveFermion.particleHole_mul_chargeFock_mul_particleHole` — **after the exchange
  `d ↔ d†` the charge is `N^C - N^D`**.
-/

open Matrix

noncomputable section

namespace LGT

namespace AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) (s : Type*) [Fintype s]
  [DecidableEq s]

/-- **The character `c` on `s` species**: `g ↦ c(g) 1`. -/
def scalarRep : G →* Matrix s s 𝕜 where
  toFun g := (c g : 𝕜) • (1 : Matrix s s 𝕜)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, Units.val_mul, smul_mul_smul_comm, Matrix.mul_one]

@[simp]
theorem scalarRep_apply (g : G) : scalarRep c s g = (c g : 𝕜) • (1 : Matrix s s 𝕜) :=
  rfl

/-- Every matrix on the species index commutes with the scalar representation. -/
theorem commute_scalarRep (Γ : Matrix s s 𝕜) (g : G) : Commute Γ (scalarRep c s g) := by
  rw [scalarRep_apply]
  exact (Commute.one_right Γ).smul_right _

variable {c s} {A : Type*} [Ring A] [Algebra 𝕜 A]

theorem liftMatrix_scalarRep (g : G) :
    liftMatrix A (scalarRep c s g) = diagonal fun _ ↦ algebraMap 𝕜 A (c g) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

variable (s) in
/-- **The gauge link of `s` species** from a link of the character `c`: the same translations,
and the link variable `U 1`, the abelian link variable times the identity of the species index.
The naive hopping term `ψ†_n σ_k ψ_{n+k} U` of arXiv:1503.02312v2, line 1962, is the hopping
term of this link with the matrix `σ_k` on the species index. -/
def diagonalLink (ℓ : GaugeLink (charRep c) A) : GaugeLink (scalarRep c s) A where
  left := ℓ.left
  right := ℓ.right
  left_right_commute := ℓ.left_right_commute
  U := diagonal fun _ ↦ ℓ.U () ()
  Urev := diagonal fun _ ↦ ℓ.Urev () ()
  left_U g := by
    have h := congrFun (congrFun (ℓ.left_U g) ()) ()
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, liftMatrix_apply, charRep_apply] at h
    rw [AlgEquiv.mapMatrix_apply, diagonal_map (map_zero _), liftMatrix_scalarRep,
      diagonal_mul_diagonal, h]
  right_U g := by
    have h := congrFun (congrFun (ℓ.right_U g) ()) ()
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, liftMatrix_apply, charRep_apply] at h
    rw [AlgEquiv.mapMatrix_apply, diagonal_map (map_zero _), liftMatrix_scalarRep,
      diagonal_mul_diagonal, h]
  left_Urev g := by
    have h := congrFun (congrFun (ℓ.left_Urev g) ()) ()
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, liftMatrix_apply, charRep_apply] at h
    rw [AlgEquiv.mapMatrix_apply, diagonal_map (map_zero _), liftMatrix_scalarRep,
      diagonal_mul_diagonal, h]
  right_Urev g := by
    have h := congrFun (congrFun (ℓ.right_Urev g) ()) ()
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, liftMatrix_apply, charRep_apply] at h
    rw [AlgEquiv.mapMatrix_apply, diagonal_map (map_zero _), liftMatrix_scalarRep,
      diagonal_mul_diagonal, h]

@[simp]
theorem diagonalLink_U (ℓ : GaugeLink (charRep c) A) :
    (diagonalLink s ℓ).U = diagonal fun _ ↦ ℓ.U () () :=
  rfl

@[simp]
theorem diagonalLink_Urev (ℓ : GaugeLink (charRep c) A) :
    (diagonalLink s ℓ).Urev = diagonal fun _ ↦ ℓ.Urev () () :=
  rfl

/-- The electric terms of the link of `s` species are those of the abelian link. -/
theorem diagonalLink_invariants (ℓ : GaugeLink (charRep c) A) :
    (diagonalLink s ℓ).invariants = ℓ.invariants :=
  rfl

end AbelianFlux

namespace NaiveFermion

open AbelianFlux FermionFock

variable {G : Type*} [Group G] (χ : G →* ℂˣ)

/-- **The naive fermion site**: the two species `ψ = (c, d)` (colours `0` and `1` of
`LGT.FermionFock`) in the occupation basis, carrying the same charge, with the gauge action
`χ(g)^Q`, `Q = N^C + N^D - 1` (`LGT.NaiveFermion.matter_charge`): the second quantization of
`χ(g) 1`, twisted by `χ(g)⁻¹`. Source: arXiv:1503.02312v2, lines 1942–1952. -/
def matter : Matter (scalarRep χ (Fin 2)) (Module.End ℂ (Finset (Fin 2) →₀ ℂ)) :=
  basisMatter (scalarRep χ (Fin 2)) χ⁻¹

/-- **The charge** `Q = N^C + N^D - 1` in the occupation basis: `Q |s⟩ = (|s| - 1) |s⟩`.
Source: arXiv:1503.02312v2, line 1952. -/
def chargeOp : Module.End ℂ (Finset (Fin 2) →₀ ℂ) :=
  diagEnd fun s ↦ (s.card : ℂ) - 1

/-- `Q = N^C + N^D - 1`. -/
theorem chargeOp_eq : chargeOp = basisConj (Fin 2) (number 0 + number 1 - 1) := by
  rw [map_sub, map_one, ← Fin.sum_univ_two (f := fun a ↦ number (n := Fin 2) a),
    basisConj_sum_number]
  refine Finsupp.lhom_ext fun s r ↦ ?_
  simp [chargeOp, diagEnd_single, sub_mul, Finsupp.single_sub]

/-- **The gauge action is `χ(g)^Q`**: `Θ_g |s⟩ = χ(g)^{|s| - 1} |s⟩`, which for `U(1)` and
`χ(g) = e^{iθ}` is `e^{iθ(N^C + N^D - 1)}`. Source: arXiv:1503.02312v2, line 1952. -/
theorem matter_charge (g : G) :
    ((matter χ).charge g : Module.End ℂ (Finset (Fin 2) →₀ ℂ)) =
      diagEnd fun s ↦ ((χ g ^ ((s.card : ℤ) - 1) : ℂˣ) : ℂ) := by
  rw [matter, basisMatter_charge, scalarRep_apply, basisConj_secondQ_smul_one, powNumber,
    ← diagEnd_const_mul]
  congr 1
  funext s
  rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ (Units.ne_zero _), zpow_natCast, zpow_one,
    div_eq_mul_inv, mul_comm, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

/-- `Q = N - 1`, with `N` the number of fermions. -/
theorem chargeOp_eq_sub : chargeOp = diagEnd (fun s : Finset (Fin 2) ↦ (s.card : ℂ)) - 1 :=
  Finsupp.lhom_ext fun s r ↦ by
    simp [chargeOp, diagEnd_single, sub_mul, Finsupp.single_sub]

/-- **`[Q, ψ†_a] = ψ†_a`**: a creation operator raises the charge by one. -/
theorem isLadder_chargeOp_ψdag (a : Fin 2) : IsLadder chargeOp (1 : ℂ) ((matter χ).ψdag a) := by
  have h := (isLadder_number_ψdag (scalarRep χ (Fin 2)) χ⁻¹ a).sub_left
    (IsLadder.of_commute (Commute.one_left _))
  rw [sub_zero] at h
  rwa [chargeOp_eq_sub]

/-- **`[Q, ψ_a] = -ψ_a`**: an annihilation operator lowers the charge by one. -/
theorem isLadder_chargeOp_ψ (a : Fin 2) : IsLadder chargeOp (-1 : ℂ) ((matter χ).ψ a) := by
  have h := (isLadder_number_ψ (scalarRep χ (Fin 2)) χ⁻¹ a).sub_left
    (IsLadder.of_commute (Commute.one_left _))
  rw [sub_zero] at h
  rwa [chargeOp_eq_sub]

/-- The charge commutes with the parity: both are diagonal. -/
theorem commute_parity_chargeOp :
    Commute (diagEnd fun s : Finset (Fin 2) ↦ (-1 : ℂ) ^ s.card) chargeOp := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- The parity `(-1)^{N^C + N^D}` of the site is a string element for the Jordan–Wigner
transformation. -/
theorem parity_mem_invariants :
    diagEnd (fun s : Finset (Fin 2) ↦ (-1 : ℂ) ^ s.card) ∈ (matter χ).invariants :=
  parity_mem_basisMatter_invariants _ _

/-! ### The exchange of creation and annihilation operators of the second species -/

/-- **The exchange `d ↔ d†`** of the second species, `P = (1 - 2N^C)(d + d†)`: a unitary
involution with `P c P = c` and `P d P = d†`. Source: arXiv:1503.02312v2, lines 1953–1957. -/
def particleHole : Module.End ℂ (Fock (Fin 2)) :=
  colourParity 0 * majorana 1

theorem particleHole_mul_self : particleHole * particleHole = 1 := by
  have h := (commute_colourParity_majorana (n := Fin 2) (a := 0) (b := 1) (by decide)).eq
  rw [particleHole, mul_assoc, ← mul_assoc (majorana 1), ← h, mul_assoc, majorana_mul_self,
    mul_one, colourParity_mul_self]

/-- Conjugation by the involution `P` is multiplicative. -/
theorem particleHole_mul_mul (x y : Module.End ℂ (Fock (Fin 2))) :
    particleHole * (x * y) * particleHole =
      (particleHole * x * particleHole) * (particleHole * y * particleHole) := by
  rw [show particleHole * x * particleHole * (particleHole * y * particleHole) =
    particleHole * x * (particleHole * particleHole) * y * particleHole by noncomm_ring,
    particleHole_mul_self]
  noncomm_ring

/-- `P x P = x` for an `x` anticommuting with `d + d†` and with `1 - 2N^C`. -/
theorem particleHole_mul_mul_of_anticomm {x : Module.End ℂ (Fock (Fin 2))}
    (hγ : majorana 1 * x = -(x * majorana 1)) (hρ : colourParity 0 * x = -(x * colourParity 0)) :
    particleHole * x * particleHole = x := by
  have h2 := (commute_colourParity_majorana (n := Fin 2) (a := 0) (b := 1) (by decide)).eq
  have hγγ := majorana_mul_self (n := Fin 2) 1
  have hρρ := colourParity_mul_self (n := Fin 2) 0
  rw [particleHole]
  set ρ := colourParity (n := Fin 2) 0
  set γ := majorana (n := Fin 2) 1
  have e1 : ρ * γ * x * (ρ * γ) = -(ρ * x * (γ * ρ) * γ) := by
    rw [show ρ * γ * x * (ρ * γ) = ρ * (γ * x) * (ρ * γ) by noncomm_ring, hγ]
    noncomm_ring
  rw [e1, ← h2, show ρ * x * (ρ * γ) * γ = ρ * x * ρ * (γ * γ) by noncomm_ring, hγγ, mul_one, hρ,
    neg_mul, neg_neg, mul_assoc, hρρ, mul_one]

/-- `P c P = c`. -/
theorem particleHole_mul_c_zero : particleHole * c 0 * particleHole = c 0 :=
  particleHole_mul_mul_of_anticomm (majorana_anticomm_c (by decide)) (colourParity_anticomm_c 0)

/-- `P c† P = c†`. -/
theorem particleHole_mul_cdag_zero : particleHole * cdag 0 * particleHole = cdag 0 :=
  particleHole_mul_mul_of_anticomm (majorana_anticomm_cdag (by decide))
    (colourParity_anticomm_cdag 0)

/-- `P x P = γ_d x γ_d` for an `x` commuting with `1 - 2N^C`. -/
theorem particleHole_mul_mul_of_commute {x : Module.End ℂ (Fock (Fin 2))}
    (hx : Commute (colourParity 0) x) :
    particleHole * x * particleHole = majorana 1 * x * majorana 1 := by
  have h2 := (commute_colourParity_majorana (n := Fin 2) (a := 0) (b := 1) (by decide)).eq
  rw [particleHole, show colourParity 0 * majorana 1 * x * (colourParity 0 * majorana 1) =
    colourParity 0 * (majorana 1 * x * colourParity 0) * majorana 1 by noncomm_ring,
    show majorana 1 * x * colourParity 0 = colourParity 0 * (majorana 1 * x) by
      rw [mul_assoc, ← hx.eq, ← mul_assoc, ← h2, mul_assoc],
    ← mul_assoc, colourParity_mul_self, one_mul, mul_assoc]

theorem commute_colourParity_c_one : Commute (colourParity 0) (c (n := Fin 2) 1) :=
  (Commute.one_left _).sub_left ((commute_number_c (by decide)).smul_left _)

theorem commute_colourParity_cdag_one : Commute (colourParity 0) (cdag (n := Fin 2) 1) :=
  (Commute.one_left _).sub_left ((commute_number_cdag (by decide)).smul_left _)

/-- **`P d P = d†`**: the exchange of the annihilation and creation operators of the second
species. Source: arXiv:1503.02312v2, lines 1953–1956. -/
theorem particleHole_mul_c_one : particleHole * c 1 * particleHole = cdag 1 := by
  rw [particleHole_mul_mul_of_commute commute_colourParity_c_one, majorana_mul_c_mul_majorana]

/-- `P d† P = d`. -/
theorem particleHole_mul_cdag_one : particleHole * cdag 1 * particleHole = c 1 := by
  rw [particleHole_mul_mul_of_commute commute_colourParity_cdag_one,
    majorana_mul_cdag_mul_majorana]

/-- **After the exchange `d ↔ d†` the charge `N^C + N^D - 1` is `N^C - N^D`**, the charge of
the second-quantized Dirac field. Source: arXiv:1503.02312v2, lines 1952–1957. -/
theorem particleHole_mul_chargeFock_mul_particleHole :
    particleHole * (number 0 + number 1 - 1) * particleHole = number 0 - number (n := Fin 2) 1 := by
  have h0 : particleHole * number 0 * particleHole = number (n := Fin 2) 0 := by
    rw [number, particleHole_mul_mul, particleHole_mul_cdag_zero, particleHole_mul_c_zero]
  have h1 : particleHole * number 1 * particleHole = 1 - number (n := Fin 2) 1 := by
    rw [number, particleHole_mul_mul, particleHole_mul_cdag_one, particleHole_mul_c_one,
      eq_sub_of_add_eq (c_cdag_self 1)]
  rw [show particleHole * (number 0 + number 1 - 1) * particleHole =
      particleHole * number 0 * particleHole + particleHole * number 1 * particleHole -
        particleHole * particleHole by noncomm_ring, h0, h1, particleHole_mul_self]
  abel

end NaiveFermion

end LGT
