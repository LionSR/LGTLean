/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PhysicalDimension.NonCliffordStabilizers
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The physical space of `ℤ_N` lattice gauge theory with staggered fermions: proofs

The definitions and the statements repeat those of `Challenge.lean`. The library writes the
occupation numbers as the finite set of occupied sites; after this relabelling the physical space is
`LGT.staggeredPhysical` (`physicalSpace_eq_comap`), and the Clifford operators are the same
(`isClifford_iff`).
-/

open Matrix

namespace LGTComparator.PhysicalDimension

/-! ### The theory -/

/-- The sites of the periodic hypercubic lattice. -/
abbrev Site (L d : ℕ) : Type := Fin d → ZMod L

/-- The links: `(x, μ)` goes from `x` to `x + μ̂`. -/
abbrev Link (L d : ℕ) : Type := Site L d × Fin d

/-- The end of a link. -/
def Link.target {L d : ℕ} (e : Link L d) : Site L d := e.1 + Pi.single e.2 1

/-- The odd sublattice: the sites whose coordinates have an odd sum. For even `L` this does not
depend on the representatives in `{0, …, L - 1}`. -/
def IsOdd {L d : ℕ} (x : Site L d) : Prop := Odd (∑ i, (x i).val)

/-- The configurations: the occupation number of every site and the flux of every link. -/
abbrev Config (L d N : ℕ) : Type := (Site L d → Fin 2) × (Link L d → ZMod N)

section

variable {L d N : ℕ} [NeZero L]

open Classical in
/-- The staggered charge of a site: `n` on the even sublattice and `n - 1` on the odd one. -/
noncomputable def charge (n : Site L d → Fin 2) (v : Site L d) : ZMod N :=
  ((n v : ℕ) : ZMod N) - if IsOdd v then 1 else 0

open Classical in
/-- The divergence of the flux at a site: outgoing minus incoming flux. -/
noncomputable def divergence (l : Link L d → ZMod N) (v : Site L d) : ZMod N :=
  (∑ e, if e.1 = v then l e else 0) - ∑ e : Link L d, if e.target = v then l e else 0

/-- **The Gauss operator** of a site, a diagonal operator on wave functions.
Source: arXiv:2607.14861, equation `eq:Gauss_operators`. -/
noncomputable def gaussOperator [NeZero N] (v : Site L d) : Module.End ℂ (Config L d N → ℂ) :=
  LinearMap.mulLeft ℂ fun x : Config L d N ↦ ZMod.stdAddChar (charge x.1 v - divergence x.2 v)

variable (L d N) in
/-- **The physical space**: the states that every Gauss operator fixes. -/
noncomputable def physicalSpace [NeZero N] : Submodule ℂ (Config L d N → ℂ) :=
  ⨅ v, Module.End.eigenspace (gaussOperator v) 1

end

/-! ### Clifford operators and the binary encoding -/

/-- **The Pauli operator** `X^a Z^v` on qubits labelled by `ι`: `|y⟩ ↦ (-1)^{v · y} |y + a⟩`. -/
def pauli {ι : Type} [Fintype ι] (a v : ι → ZMod 2) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ if x = y + a then (-1) ^ (v ⬝ᵥ y).val else 0

/-- **The Clifford operators**: the unitaries that conjugate every Pauli operator to a Pauli
operator up to a phase. -/
def IsClifford {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ ∧
    ∀ a v, ∃ (c : ℂ) (a' v' : ι → ZMod 2), U * pauli a v * star U = c • pauli a' v'

/-- The qubits: one for every site and `η` for every link. -/
abbrev Qubit (L d η : ℕ) : Type := Site L d ⊕ Link L d × Fin η

/-- **The binary encoding**: the qubit of a site is its occupation number and the qubits of a link
are the binary digits of its flux.
Source: arXiv:2607.14861, Section `subsec:binary-stabilizer-1d`. -/
def decode {L d η : ℕ} (x : Qubit L d η → ZMod 2) : Config L d (2 ^ η) :=
  (fun v ↦ x (.inl v), fun e ↦ ((∑ k, (x (.inr (e, k))).val * 2 ^ (k : ℕ) : ℕ) : ZMod (2 ^ η)))

/-- **The physical space on the qubits**: the states of the qubits that are physical states of the
gauge theory in the binary encoding. -/
noncomputable def physicalSpaceQubits (L d η : ℕ) [NeZero L] :
    Submodule ℂ ((Qubit L d η → ZMod 2) → ℂ) :=
  (physicalSpace L d (2 ^ η)).map (LinearMap.funLeft ℂ ℂ decode)

section Bridge

variable {L d : ℕ} [NeZero L]

theorem isOdd_iff (hL : 2 ∣ L) (x : Site L d) : IsOdd x ↔ LGT.hypercubicParity hL x = 1 := by
  have h : LGT.hypercubicParity hL x = ((∑ i, (x i).val : ℕ) : ZMod 2) := by
    rw [LGT.hypercubicParity, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [h, IsOdd, ZMod.natCast_eq_one_iff_odd]

/-- The configurations of the library: the set of the occupied sites and the fluxes. -/
def configEquiv (L d N : ℕ) [NeZero L] :
    Finset (Site L d) × (Link L d → ZMod N) ≃ Config L d N where
  toFun x := (fun v ↦ if v ∈ x.1 then 1 else 0, x.2)
  invFun x := (Finset.univ.filter fun v ↦ x.1 v = 1, x.2)
  left_inv x := Prod.ext (by ext v; simp) rfl
  right_inv x := Prod.ext (funext fun v ↦ by
    have h (a : Fin 2) : (if a = 1 then (1 : Fin 2) else 0) = a := by revert a; decide
    simpa using h (x.1 v)) rfl

/-- The odd sublattice of the library. -/
abbrev oddSites (hL : 2 ∣ L) : Finset (Site L d) := {x | LGT.hypercubicParity hL x = 1}

theorem charge_configEquiv (hL : 2 ∣ L) {N : ℕ} (x : Finset (Site L d) × (Link L d → ZMod N))
    (v : Site L d) : charge (configEquiv L d N x).1 v =
      ((LGT.staggeredCharge (oddSites hL) x.1 v : ℤ) : ZMod N) := by
  have h1 : (((configEquiv L d N x).1 v : ℕ) : ZMod N) = if v ∈ x.1 then 1 else 0 := by
    change (((if v ∈ x.1 then 1 else 0 : Fin 2) : ℕ) : ZMod N) = _
    split_ifs <;> simp
  rw [charge, h1, LGT.staggeredCharge]
  by_cases h : IsOdd v
  · simp [h, (isOdd_iff hL v).1 h]
  · simp [h, mt (isOdd_iff hL v).2 h]

theorem divergence_eq {N : ℕ} (l : Link L d → ZMod N) (v : Site L d) :
    divergence l v = (LGT.hypercubicTorus L d).divergence l v := by
  unfold divergence LGT.Lattice.divergence Link.target
  congr

theorem physicalSpace_eq_comap (hL : 2 ∣ L) (N : ℕ) [NeZero N] : physicalSpace L d N =
    (LGT.staggeredPhysical (LGT.hypercubicTorus L d) N (oddSites hL)).comap
      (LinearEquiv.funCongrLeft ℂ ℂ (configEquiv L d N)).toLinearMap := by
  ext ψ
  simp only [physicalSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul,
    Submodule.mem_comap]
  have h (v : Site L d) (x : Finset (Site L d) × (Link L d → ZMod N)) :
      gaussOperator v ψ (configEquiv L d N x) =
        LGT.staggeredGauss (LGT.hypercubicTorus L d) N (oddSites hL) v
          (LinearEquiv.funCongrLeft ℂ ℂ (configEquiv L d N) ψ) x := by
    change ZMod.stdAddChar (charge (configEquiv L d N x).1 v -
      divergence (configEquiv L d N x).2 v) * _ = ZMod.stdAddChar _ * _
    rw [charge_configEquiv hL, divergence_eq]
    rfl
  refine ⟨fun h' v ↦ funext fun x ↦ ?_, fun h' v ↦ funext fun x ↦ ?_⟩
  · exact (h v x).symm.trans (congrFun (h' v) _)
  · obtain ⟨y, rfl⟩ := (configEquiv L d N).surjective x
    exact (h v y).trans (congrFun (h' v) y)

theorem pauli_eq {ι : Type} [Fintype ι] (a v : ι → ZMod 2) : pauli a v = LGT.pauliMatrix a v := by
  classical
  ext x y
  have h (t : ZMod 2) : (-1 : ℂ) ^ t.val = LGT.paritySign t := by
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl <;>
      simp [LGT.paritySign, ZMod.val_one]
  simp only [pauli, LGT.pauliMatrix, Matrix.of_apply, h]

theorem isClifford_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} : IsClifford U ↔ LGT.IsClifford U := by
  simp only [IsClifford, LGT.IsClifford, pauli_eq]

theorem physicalSpaceQubits_eq (hL : 2 ∣ L) (η : ℕ) : physicalSpaceQubits L d η =
    LGT.binaryPhysical (LGT.hypercubicTorus L d) η (oddSites hL) := by
  have h : (decode : (Qubit L d η → ZMod 2) → Config L d (2 ^ η)) =
      configEquiv L d (2 ^ η) ∘ LGT.binaryConfig := by
    funext x
    refine Prod.ext (funext fun v ↦ ?_) rfl
    have h1 : ∀ a : Fin 2, a = if a = 1 then (1 : Fin 2) else 0 := by decide
    change x (.inl v) = if v ∈ (LGT.binaryConfig x).1 then (1 : Fin 2) else 0
    simp only [LGT.mem_binaryConfig]
    exact h1 _
  ext φ
  simp only [physicalSpaceQubits, LGT.binaryPhysical, Submodule.mem_map, h,
    physicalSpace_eq_comap hL, Submodule.mem_comap]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨_, hψ, rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨(LinearEquiv.funCongrLeft ℂ ℂ (configEquiv L d (2 ^ η))).symm ψ, ?_, ?_⟩
    · rwa [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    funext x
    change ψ ((configEquiv L d (2 ^ η)).symm (configEquiv L d (2 ^ η) (LGT.binaryConfig x))) = _
    rw [Equiv.symm_apply_apply]
    rfl

end Bridge

/-! ### The theorems -/

/-- **The dimension of the physical space is not a power of two** for `N = 2^η ≥ 4` and more than
two sites, in any space dimension `d`. -/
theorem finrank_physicalSpace_ne_two_pow (L d η : ℕ) [NeZero L] (hL : 2 ∣ L) (hV : 2 < L ^ d)
    (hη : 2 ≤ η) (K : ℕ) : Module.finrank ℂ (physicalSpace L d (2 ^ η)) ≠ 2 ^ K := by
  obtain ⟨η, rfl⟩ := Nat.exists_eq_add_of_le' hη
  rw [physicalSpace_eq_comap hL, ((LinearEquiv.funCongrLeft ℂ ℂ
    (configEquiv L d (2 ^ (η + 2)))).ofSubmodule' _).finrank_eq]
  exact LGT.finrank_staggeredPhysical_hypercubicTorus_ne_two_pow hL hV η K

/-- **Non-Clifford stabilizers are required** for `d ≥ 2` and `η > 2`: no set of Clifford operators
on the qubits has the physical space as its common fixed space. -/
theorem physicalSpaceQubits_ne_clifford_fixed (L d η : ℕ) [NeZero L] (hL : 2 ∣ L) (hd : 2 ≤ d)
    (hη : 2 < η) (S : Set (Matrix (Qubit L d η → ZMod 2) (Qubit L d η → ZMod 2) ℂ))
    (hS : ∀ U ∈ S, IsClifford U) :
    (physicalSpaceQubits L d η : Set ((Qubit L d η → ZMod 2) → ℂ)) ≠
      {ψ | ∀ U ∈ S, U *ᵥ ψ = ψ} := by
  rw [physicalSpaceQubits_eq hL]
  exact LGT.binaryPhysical_ne_clifford_fixed hL hd hη fun U hU ↦ isClifford_iff.1 (hS U hU)

end LGTComparator.PhysicalDimension
