/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionPairing
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Pairing operators dressed with link operators

The gauging of a fermionic projected entangled pair state replaces a virtual creation operator
`c†_i` at a vertex by `Σ_k c†_k W_{ki}`, where the `W_{ki}` are operators on the links at the
vertex: the raising and lowering operators `Σ_±` of the electric flux for `U(1)`
(arXiv:1507.08837, `reps`), the entries of the link variable for `SU(2)` (arXiv:1607.08115,
`gauging1`). This file defines the dressed pairing operator
`X_W(T) = Σ_{ij} T_{ij} (Σ_k c†_k W_{k a(i)}) (Σ_l c†_l W_{l b(j)})` for a matrix `W` over any
algebra `ℬ`, shows that it is nilpotent, and computes how its exponential transforms.

The entries of `W` need not commute. They do not for a truncated link, whose raising and lowering
operators do not commute, and the exponent is then still nilpotent because each factor creates a
fermion (`LGT.FermionFock.isNilpotent_dressedPairingOf`).

The covariance law (`LGT.FermionFock.tmul_mul_exp_dressedPairingOf`): if a transformation `θ` of
the links and a change of modes `M` satisfy `M (θ W θ⁻¹) = W' N`, then `Λ(M) ⊗ θ` carries
`exp X_W(T)` to `exp X_{W'}(N T Nᵀ)`. Every symmetry of the gauged vertex state is an instance: the
exchange of a virtual for a physical transformation on one leg and the physical Gauss law.

Sources: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 1394–1467; Zohar,
Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 883–931.

## Main definitions

* `LGT.FermionFock.dressedCdag`, `LGT.FermionFock.dressedPairingOf` — the dressed operators.
* `LGT.FermionFock.dressedState` — the gauged fiducial state.

## Main results

* `LGT.FermionFock.isNilpotent_dressedPairingOf`.
* `LGT.FermionFock.tmul_mul_exp_dressedPairingOf` — covariance.
* `LGT.FermionFock.map_dressedState_of_commute` — a symmetry of the operator that fixes the state
  of the links fixes the gauged fiducial state.
-/

open Matrix CliffordAlgebra
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} {ℬ : Type*} [Ring ℬ] [Algebra ℂ ℬ]

/-! ### Nilpotency -/

variable (n ℬ) in
/-- The span of the operators `x ⊗ β`, where `x` creates `k` fermions. -/
def wedgeSpan (k : ℕ) : Submodule ℂ (Module.End ℂ (Fock n) ⊗[ℂ] ℬ) :=
  Submodule.span ℂ (Set.image2 (fun x β ↦ Algebra.lmul ℂ (Fock n) x ⊗ₜ[ℂ] β)
    (⋀[ℂ] ^ k (n → ℂ) : Submodule ℂ (Fock n)) Set.univ)

theorem wedgeSpan_eq_bot [Fintype n] {k : ℕ} (hk : Fintype.card n < k) : wedgeSpan n ℬ k = ⊥ := by
  have h : (⋀[ℂ] ^ k (n → ℂ) : Submodule ℂ (Fock n)) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.choose_eq_zero_of_lt hk]
  rw [wedgeSpan, h, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, β, -, rfl⟩
  simp [(Submodule.mem_bot ℂ).mp hx]

theorem wedgeSpan_mul_le (k l : ℕ) :
    wedgeSpan n ℬ k * wedgeSpan n ℬ l ≤ wedgeSpan n ℬ (k + l) := by
  rw [wedgeSpan, wedgeSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, β, -, rfl⟩, _, ⟨y, hy, γ, -, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨x * y, ?_, β * γ, Set.mem_univ _, ?_⟩
  · rw [ExteriorAlgebra.exteriorPower, pow_add]
    exact Submodule.mul_mem_mul hx hy
  · simp only [map_mul, Algebra.TensorProduct.tmul_mul_tmul]

variable [Fintype n] [DecidableEq n]

/-! ### The dressed operators -/

/-- **The dressed creation operator** `Σ_k c†_k W_{ki}`, for a matrix `W` of operators on the links.
Source: arXiv:1507.08837, `reps` (lines 1447–1458); arXiv:1607.08115, `gauging1`
(lines 886–900). -/
def dressedCdag (W : Matrix n n ℬ) (i : n) : Module.End ℂ (Fock n) ⊗[ℂ] ℬ :=
  ∑ k, cdag k ⊗ₜ[ℂ] W k i

/-- **The dressed pairing operator** `Σ_{ij} T_{ij} c̃†_{a(i)} c̃†_{b(j)}` of the dressed creation
operators `c̃†_i = Σ_k c†_k W_{ki}`. -/
def dressedPairingOf {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)
    (W : Matrix n n ℬ) (T : Matrix ι κ ℂ) : Module.End ℂ (Fock n) ⊗[ℂ] ℬ :=
  ∑ i, ∑ j, T i j • (dressedCdag W (a i) * dressedCdag W (b j))

theorem dressedCdag_mem (W : Matrix n n ℬ) (i : n) : dressedCdag W i ∈ wedgeSpan n ℬ 1 := by
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span
    ⟨ExteriorAlgebra.ι ℂ (Pi.single k 1), ?_, W k i, Set.mem_univ _, rfl⟩
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ _

/-- **The dressed pairing operator is nilpotent**, whether or not the entries of `W` commute:
its `k`-th power creates `2k` fermions. -/
theorem isNilpotent_dressedPairingOf {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)
    (W : Matrix n n ℬ) (T : Matrix ι κ ℂ) : IsNilpotent (dressedPairingOf a b W T) := by
  have h2 : dressedPairingOf a b W T ∈ wedgeSpan n ℬ 2 :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (wedgeSpan_mul_le 1 1 (Submodule.mul_mem_mul (dressedCdag_mem W _) (dressedCdag_mem W _)))
  have hk : ∀ k : ℕ, dressedPairingOf a b W T ^ (k + 1) ∈ wedgeSpan n ℬ (2 * k + 2) := fun k ↦ by
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      rw [pow_succ]
      exact wedgeSpan_mul_le _ 2 (Submodule.mul_mem_mul ih h2)
  refine ⟨Fintype.card n + 1, ?_⟩
  have h := hk (Fintype.card n)
  rwa [wedgeSpan_eq_bot (by lia), Submodule.mem_bot] at h

/-! ### Covariance -/

/-- The dressed pairing operator of two families of modes, as that of all modes with the matrix
`T` extended by zero. -/
theorem dressedPairingOf_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)
    (W : Matrix n n ℬ) (T : Matrix ι κ ℂ) :
    dressedPairingOf a b W T = dressedPairingOf id id W
      ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ) := by
  rw [dressedPairingOf, dressedPairingOf, ← sum_smul_sum_mul_sum _ _ _
    (fun k ↦ dressedCdag W (id k)) fun l ↦ dressedCdag W (id l)]
  simp [Matrix.one_apply]

/-- **A transformation of the modes and of the links on a dressed creation operator**: if
`Σ_l M_{kl} θ W_{li} = Σ_j N_{ji} W'_{kj} θ`, then `Λ(M) ⊗ θ` moves past the dressed operators of
`W` as `Σ_j N_{ji}` times those of `W'`. -/
theorem tmul_mul_dressedCdag {M N : Matrix n n ℂ} {θ : ℬ} {W W' : Matrix n n ℬ}
    (h : ∀ k i, ∑ l, M k l • (θ * W l i) = (∑ j, N j i • W' k j) * θ) (i : n) :
    (secondQ M ⊗ₜ[ℂ] θ) * dressedCdag W i =
      (∑ j, N j i • dressedCdag W' j) * (secondQ M ⊗ₜ[ℂ] θ) := by
  have h1 : (secondQ M ⊗ₜ[ℂ] θ) * dressedCdag W i =
      ∑ k, (cdag k * secondQ M) ⊗ₜ[ℂ] ∑ l, M k l • (θ * W l i) := by
    simp only [dressedCdag, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, secondQ_mul_cdag,
      Finset.sum_mul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, smul_mul_assoc,
      TensorProduct.smul_tmul]
    exact Finset.sum_comm
  have h2 : (∑ j, N j i • dressedCdag W' j) * (secondQ M ⊗ₜ[ℂ] θ) =
      ∑ k, (cdag k * secondQ M) ⊗ₜ[ℂ] ((∑ j, N j i • W' k j) * θ) := by
    simp only [dressedCdag, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    exact Finset.sum_comm
  rw [h1, h2]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h]

/-- **Covariance of the exponential of the dressed pairing operator**: under the hypothesis of
`tmul_mul_dressedCdag`,
`(Λ(M) ⊗ θ) exp(X_W(T)) = exp(X_{W'}(N T Nᵀ)) (Λ(M) ⊗ θ)`. -/
theorem tmul_mul_exp_dressedPairingOf {M N : Matrix n n ℂ} {θ : ℬ} {W W' : Matrix n n ℬ}
    (h : ∀ k i, ∑ l, M k l • (θ * W l i) = (∑ j, N j i • W' k j) * θ) (T : Matrix n n ℂ) :
    (secondQ M ⊗ₜ[ℂ] θ) * IsNilpotent.exp (dressedPairingOf id id W T) =
      IsNilpotent.exp (dressedPairingOf id id W' (N * T * Nᵀ)) * (secondQ M ⊗ₜ[ℂ] θ) := by
  refine mul_exp_eq_exp_mul_of_isNilpotent (isNilpotent_dressedPairingOf _ _ _ _)
    (isNilpotent_dressedPairingOf _ _ _ _) ?_
  have h1 : ∀ i j, (secondQ M ⊗ₜ[ℂ] θ) * (dressedCdag W i * dressedCdag W j) =
      ((∑ k, N k i • dressedCdag W' k) * ∑ l, N l j • dressedCdag W' l) * (secondQ M ⊗ₜ[ℂ] θ) :=
    fun i j ↦ by
      rw [← mul_assoc, tmul_mul_dressedCdag h, mul_assoc, tmul_mul_dressedCdag h, mul_assoc]
  rw [dressedPairingOf, dressedPairingOf]
  simp only [id]
  rw [← sum_smul_sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul _ _ (secondQ M ⊗ₜ[ℂ] θ), mul_smul_comm, h1,
    smul_mul_assoc]

/-! ### Commuting link operators -/

/-- The dressed creation operators anticommute when the entries of `W` commute with one another. -/
theorem dressedCdag_mul_dressedCdag {W : Matrix n n ℬ} (hW : ∀ k i l j, Commute (W k i) (W l j))
    (i j : n) : dressedCdag W i * dressedCdag W j = -(dressedCdag W j * dressedCdag W i) := by
  simp only [dressedCdag, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hW l i k j).eq, eq_neg_of_add_eq_zero_left (cdag_cdag l k), TensorProduct.neg_tmul]

/-- When the entries of `W` commute, the dressed pairing operator depends on `T - Tᵀ` only. -/
theorem dressedPairingOf_id_congr {W : Matrix n n ℬ} (hW : ∀ k i l j, Commute (W k i) (W l j))
    {T S : Matrix n n ℂ} (h : T - Tᵀ = S - Sᵀ) :
    dressedPairingOf id id W T = dressedPairingOf id id W S := by
  have hX : ∀ i j, T i j - S i j = T j i - S j i := fun i j ↦ by
    have := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.transpose_apply] at this
    linear_combination this
  have h1 : dressedPairingOf id id W T - dressedPairingOf id id W S =
      ∑ i, ∑ j, (T i j - S i j) • (dressedCdag W i * dressedCdag W j) := by
    simp only [dressedPairingOf, id, sub_smul, Finset.sum_sub_distrib]
  have h2 : ∑ i, ∑ j, (T i j - S i j) • (dressedCdag W i * dressedCdag W j) =
      -∑ i, ∑ j, (T i j - S i j) • (dressedCdag W i * dressedCdag W j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dressedCdag_mul_dressedCdag hW j i, smul_neg, hX j i]
  have h3 := add_eq_zero_iff_eq_neg.mpr h2
  rw [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero, ← h1] at h3
  exact sub_eq_zero.mp h3

/-! ### The dressed state -/

section State

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- **The gauged fiducial state** `exp(Σ_{ij} T_{ij} (Σ_k c†_k W_{k a(i)}) (Σ_l c†_l W_{l b(j)}))
|Ω⟩ ⊗ |η⟩`, for link operators `W_{ki}` on the space `H` of the links and a state `η` of the links.
Source: arXiv:1507.08837, lines 1395–1402; arXiv:1607.08115, `GFS` (lines 901–904). -/
def dressedState {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → n) (b : κ → n)
    (W : Matrix n n (Module.End ℂ H)) (T : Matrix ι κ ℂ) (η : H) : Fock n ⊗[ℂ] H :=
  Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (IsNilpotent.exp (dressedPairingOf a b W T)) (1 ⊗ₜ[ℂ] η)

/-- An operator `Λ(M) ⊗ θ` that commutes with the gauged fiducial operator, and whose factor `θ`
fixes the state `η` of the links, fixes the gauged fiducial state. -/
theorem map_dressedState_of_commute {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → n} {b : κ → n}
    {W : Matrix n n (Module.End ℂ H)} {T : Matrix ι κ ℂ} {η : H} {M : Matrix n n ℂ}
    {θ : Module.End ℂ H}
    (h : Commute (secondQ M ⊗ₜ[ℂ] θ) (IsNilpotent.exp (dressedPairingOf a b W T)))
    (hη : θ η = η) :
    TensorProduct.map (secondQ M) θ (dressedState a b W T η) = dressedState a b W T η := by
  have h1 := congrArg (fun K ↦ Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) K
    ((1 : Fock n) ⊗ₜ[ℂ] η)) h.eq
  simp only [map_mul, mul_apply_eq_comp, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, secondQ_apply_one, hη] at h1
  exact h1

end State

end FermionFock

end LGT
