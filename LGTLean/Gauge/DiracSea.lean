/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The Dirac sea of a staggered mass term

Staggered fermions carry a mass `m σ_v N_v` with a sign `σ_v = ±1` that alternates on the
lattice: `(-1)^n` on a chain, `(-1)^{Σ_k n_k}` on a hypercubic lattice. The vertices of positive
sign hold particles, of mass `m`; those of negative sign hold holes, of mass `-m`. Measuring the
energy of a negative vertex from that of the full vertex, an occupied negative vertex has no
energy and a vacant one is an antiparticle of mass `m`. The state with every negative vertex
full and every positive vertex empty is the Dirac sea, the vacuum of the mass term.

This file proves, for an arbitrary set of vertices and an arbitrary sign function:

* the operator identity `m Σ_v σ_v N_v = -m N_sea + m Σ_v n_v`, where `N_sea` is the number of
  fermions of the full negative vertices and `n_v` counts the particles at a positive vertex and
  the antiparticles (holes) at a negative one; this holds in any algebra
  (`LGT.GaugeSystem.staggeredMass_eq`);
* on the tensor product of matter and link spaces, with the local number operators diagonal in
  bases of the sites, every eigenvalue of the mass term is `-m N_sea + m k` with `k ∈ ℕ` the
  number of particles and antiparticles of a configuration, and for `m ≠ 0` (in characteristic
  zero) the eigenspace of `-m N_sea` consists of the states `|sea⟩ ⊗ φ`, for an arbitrary state
  `φ` of the links (`LGT.GaugeSystem.tensor_staggeredMass_eq_smul_iff`). For `m > 0` this is the
  ground space.

The sites are general: each has a basis in which its number operator is diagonal, with a unique
empty basis state, of number `0`, and a unique full basis state, of the largest number
(`LGT.IsFilling`). A site with one fermionic mode is full with one fermion; a two-colour site of
`SU(2)` with two.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 776–792 (the staggered mass
`m Σ_n (-1)^{Σ_k n_k} ψ†_n ψ_n`, odd vertices as the Dirac sea, the energy measured from `-m`)
and lines 973–977 (for `SU(2)`, the Dirac sea has empty even and doubly occupied odd vertices);
Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:Hferm`, lines 243–248 (the mass term
`m Σ_n (-1)^n φ†_n φ_n` on a chain); Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines
74–78 (the strong-coupling vacuum, "the fermionic part of this state corresponds to the Dirac
sea").

## Main definitions

* `LGT.IsFilling` — a number function on a basis with a unique empty and a unique full state.
* `LGT.DiracSea.sea` — the Dirac sea configuration.
* `LGT.DiracSea.excitation` — the number of particles and antiparticles of a configuration.
* `LGT.GaugeSystem.staggeredMass` — the staggered mass term `m Σ_v σ_v N_v`.

## Main results

* `LGT.GaugeSystem.staggeredMass_eq` — the mass term measured from the Dirac sea.
* `LGT.DiracSea.excitation_eq_zero_iff` — only the Dirac sea has no excitation.
* `LGT.GaugeSystem.tensor_staggeredMass_tmul` — the energy of a product basis state.
* `LGT.GaugeSystem.tensor_staggeredMass_eigenvalue` — the spectrum `-m N_sea + m ℕ`.
* `LGT.GaugeSystem.tensor_staggeredMass_eq_smul_iff` — **the ground space is `|sea⟩ ⊗ φ`**.
-/

open scoped TensorProduct
open ManyBody

namespace LGT

/-- A number function on a basis of a site, with a unique empty state of number `0` and a unique
full state of the largest number. -/
structure IsFilling {X : Type*} (num : X → ℕ) (empty full : X) : Prop where
  num_empty : num empty = 0
  eq_empty : ∀ x, num x = 0 → x = empty
  le_full : ∀ x, num x ≤ num full
  eq_full : ∀ x, num x = num full → x = full

namespace DiracSea

variable {V : Type*} [Fintype V] {X : V → Type*} (σ : V → ℤˣ) (num : ∀ v, X v → ℕ)
  (empty full : ∀ v, X v)

/-- The number of fermions of the Dirac sea: the fillings `nfull v` of the vertices of negative
sign. -/
def seaNumber (nfull : V → ℕ) : ℕ :=
  ∑ v, if σ v = 1 then 0 else nfull v

/-- The Dirac sea: the vertices of positive sign empty, those of negative sign full. Source:
arXiv:1503.02312v2, lines 784–792 and 973–977. -/
def sea : ∀ v, X v :=
  fun v ↦ if σ v = 1 then empty v else full v

/-- The number of excitations of a configuration over the Dirac sea: the particles at the vertices
of positive sign and the holes, antiparticles, at those of negative sign. -/
def excitation (x : ∀ v, X v) : ℕ :=
  ∑ v, if σ v = 1 then num v (x v) else num v (full v) - num v (x v)

/-- **The energy of a configuration measured from the Dirac sea**:
`Σ_v m σ_v N_v = -m N_sea + m k`, with `k` the number of particles and antiparticles. -/
theorem energy_eq {𝕜 : Type*} [CommRing 𝕜] (hle : ∀ v x, num v x ≤ num v (full v)) (m : 𝕜)
    (x : ∀ v, X v) :
    ∑ v, m * ((σ v : ℤ) : 𝕜) * (num v (x v) : 𝕜) =
      -(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) +
        m * (excitation σ num full x : 𝕜) := by
  simp only [seaNumber, excitation, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : σ v = 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [(Int.units_eq_one_or _).resolve_left h, Nat.cast_sub (hle v (x v))]
    push_cast
    ring

/-- **Only the Dirac sea has no excitation.** -/
theorem excitation_eq_zero_iff (hf : ∀ v, IsFilling (num v) (empty v) (full v))
    (x : ∀ v, X v) : excitation σ num full x = 0 ↔ x = sea σ empty full := by
  rw [excitation, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext v
    have hv := h v (Finset.mem_univ v)
    by_cases hs : σ v = 1
    · simp only [hs, ↓reduceIte] at hv
      simpa [sea, hs] using (hf v).eq_empty _ hv
    · simp only [hs, ↓reduceIte] at hv
      simpa [sea, hs] using (hf v).eq_full _ (le_antisymm ((hf v).le_full _) (by omega))
  · rintro rfl v -
    by_cases hs : σ v = 1
    · simp [sea, hs, (hf v).num_empty]
    · simp [sea, hs]

end DiracSea

open DiracSea

namespace GaugeSystem

section Algebra

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {V E : Type*} [Fintype V] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜}
  {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜) (σ : V → ℤˣ)

/-- The staggered mass term `m Σ_v σ_v N_v`, for local number operators `N_v` and a sign `σ`.
Source: arXiv:1503.02312v2, lines 776–778 (`σ_n = (-1)^{Σ_k n_k}`); arXiv:1305.3765v2,
`eq:Hferm`, line 245 (`σ_n = (-1)^n`). -/
def staggeredMass (N : ∀ v, AM v) (m : 𝕜) : 𝒜 :=
  ∑ v, (m * ((σ v : ℤ) : 𝕜)) • S.matterEmb v (N v)

/-- The number of excitations at a vertex: the particles `N_v` at a vertex of positive sign, the
holes `n_v - N_v` at a vertex of negative sign, `n_v` being the filling of a full vertex. -/
def excitationNumber (N : ∀ v, AM v) (nfull : V → ℕ) (v : V) : 𝒜 :=
  S.matterEmb v (if σ v = 1 then N v else (nfull v : AM v) - N v)

/-- **The staggered mass term measured from the Dirac sea**:
`m Σ_v σ_v N_v = -m N_sea + m Σ_v n_v`, where `n_v` counts the particles at the vertices of
positive sign and the antiparticles, holes in the full vertices, at those of negative sign.
This is the reinterpretation of arXiv:1503.02312v2, lines 784–792: "we shift the energy by a
constant, and measure the mass of the odd vertices with respect to `-m`. Then an occupied odd
vertex corresponds to a state with zero mass … and a vacant odd vertex corresponds to an
anti-particle with mass `m`". -/
theorem staggeredMass_eq (N : ∀ v, AM v) (nfull : V → ℕ) (m : 𝕜) :
    S.staggeredMass σ N m =
      -(m * (seaNumber σ nfull : 𝕜)) • (1 : 𝒜) + m • ∑ v, S.excitationNumber σ N nfull v := by
  simp only [staggeredMass, excitationNumber, seaNumber, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hs : σ v = 1
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    have h1 : ((nfull v : ℕ) : 𝒜) = (nfull v : 𝕜) • (1 : 𝒜) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    rw [(Int.units_eq_one_or _).resolve_left hs, map_sub, map_natCast, h1]
    push_cast
    module

end Algebra

section Tensor

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n 𝕜}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v))) (σ : V → ℤˣ) {X : V → Type*}
  (b : ∀ v, Module.Basis (X v) 𝕜 (MM v)) (num : ∀ v, X v → ℕ) (N : ∀ v, Module.End 𝕜 (MM v))
  (hN : ∀ v x, N v (b v x) = (num v x : 𝕜) • b v x) (empty full : ∀ v, X v)

/-- On the tensor product of matter and link spaces, the mass term acts on the matter factor. -/
theorem tensor_staggeredMass_eq_rTensor (m : 𝕜) :
    (tensor Λ link matter).staggeredMass σ N m =
      LinearMap.rTensor _ (∑ v, (m * ((σ v : ℤ) : 𝕜)) • siteEnd v (N v)) := by
  rw [staggeredMass]
  change ∑ v, (m * ((σ v : ℤ) : 𝕜)) •
      Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e) (siteEnd v (N v)) = _
  simp only [← map_smul, ← map_sum]
  rfl

include hN in
theorem sum_smul_siteEnd_tprod (c : V → 𝕜) (x : ∀ v, X v) :
    (∑ v, c v • siteEnd v (N v)) (PiTensorProduct.tprod 𝕜 fun v ↦ b v (x v)) =
      (∑ v, c v * (num v (x v) : 𝕜)) • PiTensorProduct.tprod 𝕜 fun v ↦ b v (x v) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, siteEnd_tprod, hN,
    MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_eq_self, smul_smul,
    Finset.sum_smul]

include hN in
/-- **The energy of a product basis state**: the configuration `x` of the matter has energy
`-m N_sea + m k(x)`, with `k(x)` its number of particles and antiparticles, whatever the state
`φ` of the links. -/
theorem tensor_staggeredMass_tmul (hle : ∀ v x, num v x ≤ num v (full v)) (m : 𝕜)
    (x : ∀ v, X v) (φ : ⨂[𝕜] e, ML e) :
    (tensor Λ link matter).staggeredMass σ N m
        ((PiTensorProduct.tprod 𝕜 fun v ↦ b v (x v)) ⊗ₜ φ) =
      (-(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) + m * (excitation σ num full x : 𝕜)) •
        ((PiTensorProduct.tprod 𝕜 fun v ↦ b v (x v)) ⊗ₜ φ) := by
  rw [tensor_staggeredMass_eq_rTensor, LinearMap.rTensor_tmul, sum_smul_siteEnd_tprod b num N hN,
    ← energy_eq σ num full hle, TensorProduct.smul_tmul']

include hN in
/-- **The Dirac sea is an eigenstate of the mass term** with energy `-m N_sea`. -/
theorem tensor_staggeredMass_sea (hf : ∀ v, IsFilling (num v) (empty v) (full v)) (m : 𝕜)
    (φ : ⨂[𝕜] e, ML e) :
    (tensor Λ link matter).staggeredMass σ N m
        ((PiTensorProduct.tprod 𝕜 fun v ↦ b v (sea σ empty full v)) ⊗ₜ φ) =
      (-(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜))) •
        ((PiTensorProduct.tprod 𝕜 fun v ↦ b v (sea σ empty full v)) ⊗ₜ φ) := by
  rw [tensor_staggeredMass_tmul Λ link matter σ b num N hN full fun v ↦ (hf v).le_full,
    (excitation_eq_zero_iff σ num empty full hf _).mpr rfl, Nat.cast_zero, mul_zero, add_zero]

include hN in
/-- In the expansion `ψ = Σ_x |x⟩ ⊗ ψ_x` along the product basis of the matter, the mass term
multiplies the coefficient `ψ_x` by the energy of `x`. -/
theorem equivFinsuppOfBasisLeft_tensor_staggeredMass [∀ v, DecidableEq (X v)]
    (hle : ∀ v x, num v x ≤ num v (full v)) (m : 𝕜)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) (x : ∀ v, X v) :
    TensorProduct.equivFinsuppOfBasisLeft (Basis.piTensorProduct b)
        ((tensor Λ link matter).staggeredMass σ N m ψ) x =
      (-(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) + m * (excitation σ num full x : 𝕜)) •
        TensorProduct.equivFinsuppOfBasisLeft (Basis.piTensorProduct b) ψ x := by
  set B := Basis.piTensorProduct b
  set H := ∑ v, (m * ((σ v : ℤ) : 𝕜)) • siteEnd v (N v)
  have hB : ∀ y, H (B y) = (-(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) +
      m * (excitation σ num full y : 𝕜)) • B y := fun y ↦ by
    rw [Basis.piTensorProduct_apply, sum_smul_siteEnd_tprod b num N hN, energy_eq σ num full hle]
  have hc : B.coord x ∘ₗ H = (-(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) +
      m * (excitation σ num full x : 𝕜)) • B.coord x := B.ext fun y ↦ by
    by_cases hy : y = x
    · subst hy
      simp [hB]
    · simp [hB, hy]
  rw [tensor_staggeredMass_eq_rTensor, TensorProduct.equivFinsuppOfBasisLeft_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply, ← LinearMap.rTensor_comp_apply, hc,
    LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]

include hN in
/-- **The spectrum of the staggered mass term**: every eigenvalue is `-m N_sea + m k(x)` for a
configuration `x`, with `k(x) ∈ ℕ` its number of particles and antiparticles. -/
theorem tensor_staggeredMass_eigenvalue (hle : ∀ v x, num v x ≤ num v (full v)) {m μ : 𝕜}
    {ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)} (hψ : ψ ≠ 0)
    (h : (tensor Λ link matter).staggeredMass σ N m ψ = μ • ψ) :
    ∃ x, μ = -(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) +
      m * (excitation σ num full x : 𝕜) := by
  classical
  set F := TensorProduct.equivFinsuppOfBasisLeft (Basis.piTensorProduct b)
    (N := ⨂[𝕜] e, ML e)
  obtain ⟨x, hx⟩ : ∃ x, F ψ x ≠ 0 := by
    by_contra! h0
    exact hψ (F.map_eq_zero_iff.mp (Finsupp.ext h0))
  refine ⟨x, (smul_left_injective 𝕜 hx ?_)⟩
  have := equivFinsuppOfBasisLeft_tensor_staggeredMass Λ link matter σ b num N hN full hle m ψ x
  rw [h, map_smul, Finsupp.smul_apply] at this
  exact this

include hN in
/-- **The Dirac sea is the ground state for `m ≥ 0`** over an ordered field: every eigenvalue of
the mass term is at least `-m N_sea`. -/
theorem tensor_staggeredMass_eigenvalue_ge [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hle : ∀ v x, num v x ≤ num v (full v)) {m μ : 𝕜} (hm : 0 ≤ m)
    {ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)} (hψ : ψ ≠ 0)
    (h : (tensor Λ link matter).staggeredMass σ N m ψ = μ • ψ) :
    -(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜)) ≤ μ := by
  obtain ⟨x, rfl⟩ := tensor_staggeredMass_eigenvalue Λ link matter σ b num N hN full hle hψ h
  exact le_add_of_nonneg_right (mul_nonneg hm (Nat.cast_nonneg _))

include hN in
/-- **The ground space of the staggered mass term is the Dirac sea**: for `m ≠ 0`, in
characteristic zero, a state has the energy `-m N_sea` of the Dirac sea exactly when it is
`|sea⟩ ⊗ φ` for a state `φ` of the links. With `tensor_staggeredMass_eigenvalue_ge`, for `m > 0`
this is the ground space. Source: arXiv:1503.02312v2, lines 784–792 and 973–977;
arXiv:1505.04441, lines 74–78. -/
theorem tensor_staggeredMass_eq_smul_iff [CharZero 𝕜]
    (hf : ∀ v, IsFilling (num v) (empty v) (full v)) {m : 𝕜} (hm : m ≠ 0)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    (tensor Λ link matter).staggeredMass σ N m ψ =
        (-(m * (seaNumber σ (fun v ↦ num v (full v)) : 𝕜))) • ψ ↔
      ∃ φ, ψ = (PiTensorProduct.tprod 𝕜 fun v ↦ b v (sea σ empty full v)) ⊗ₜ φ := by
  classical
  set F := TensorProduct.equivFinsuppOfBasisLeft (Basis.piTensorProduct b)
    (N := ⨂[𝕜] e, ML e)
  constructor
  · intro h
    have hz : ∀ x, x ≠ sea σ empty full → F ψ x = 0 := fun x hx ↦ by
      have h1 := equivFinsuppOfBasisLeft_tensor_staggeredMass Λ link matter σ b num N hN full
        (fun v ↦ (hf v).le_full) m ψ x
      rw [h, map_smul, Finsupp.smul_apply, add_smul, left_eq_add] at h1
      refine (smul_eq_zero.mp h1).resolve_left (mul_ne_zero hm ?_)
      exact Nat.cast_ne_zero.mpr ((excitation_eq_zero_iff σ num empty full hf x).not.mpr hx)
    refine ⟨F ψ (sea σ empty full), F.injective (Finsupp.ext fun x ↦ ?_)⟩
    rw [← Basis.piTensorProduct_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      Module.Basis.repr_self]
    by_cases hx : x = sea σ empty full
    · subst hx
      simp
    · rw [hz x hx, Finsupp.single_eq_of_ne hx, zero_smul]
  · rintro ⟨φ, rfl⟩
    exact tensor_staggeredMass_sea Λ link matter σ b num N hN empty full hf m φ

end Tensor

end GaugeSystem

end LGT
