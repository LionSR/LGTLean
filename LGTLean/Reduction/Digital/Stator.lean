/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.Isometry.CoisometricCompression

/-!
# Stators

A stator couples a system `A` to an ancilla `B`: a unitary `U` on `A ⊗ B` acts on `|ψ⟩ ⊗ |in⟩`,
and the result, as a function of `|ψ⟩`, is the map `S = U |in⟩` from `A` to `A ⊗ B`. A pair of
operators `Θ_A` on `A` and `Θ_B` on `B` is a pair of `S`-eigenoperators if `Θ_B S = S Θ_A`,
where `Θ_B` acts as `1 ⊗ Θ_B`. Then `e^{-iΘ_B t} S = S e^{-iΘ_A t}`: an evolution of the system
is obtained by evolving the ancilla alone, and undoing `U` afterwards returns the ancilla to
`|in⟩` and leaves the system evolved.

The spaces are `a → 𝕜` and `b → 𝕜` for finite bases `a` and `b`, the joint space is
`a × b → 𝕜` with the system first, and operators are matrices. The stator is the rectangular
matrix `S = U * attachKet v` with `attachKet v : |ψ⟩ ↦ |ψ⟩ ⊗ |v⟩`. The eigenoperator pairs form
a subalgebra of the product of the two operator algebras, so that products, sums and every
polynomial of a pair are pairs (`Matrix.statorEigenpairs`), and over `ℂ` exponentials of a pair
are a pair (`Matrix.IsStatorEigenpair.exp`). Products are taken in the same order on both
sides: with `Θ_B S = S Θ_A` and `Θ'_B S = S Θ'_A`, `Θ_B Θ'_B S = S Θ_A Θ'_A`.

Nothing here mentions a gauge theory, and this module moves to QICLean, next to the circuit
layer and `QICLean.Analysis.Exponential.KroneckerExponential`, once its interface has settled.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`,
section "Stators", lines 455–499: the stator (lines 458–463), its Kraus expansion and isometry
(lines 463–467), the eigenoperator relation `Eq:StatorRel` (lines 468–472) and its use for
digital evolution (lines 476–499).

Here both spaces are finite-dimensional, as for the matrices of the lattice constructions; the
statements for arbitrary Hilbert spaces, which the source allows, are in
`LGTLean.Reduction.Digital.StatorHilbert`. The relation `H' S = S H` with `H'` Hermitian
(line 479) is used without Hermiticity, which the identities do not need.

## Main definitions

* `Matrix.attachKet` — `|ψ⟩ ↦ |ψ⟩ ⊗ |v⟩`.
* `Matrix.stator` — the stator `S = U |v⟩`.
* `Matrix.statorKraus` — the Kraus operators `M_j` of `S = Σ_j M_j ⊗ |j⟩`.
* `Matrix.IsStatorEigenpair` — `Θ_B S = S Θ_A`.
* `Matrix.statorEigenpairs` — the subalgebra of eigenoperator pairs.

## Main results

* `Matrix.stator_mulVec` — the action of a stator on a state.
* `Matrix.sum_attachKet_single_mul_statorKraus` — the expansion `S = Σ_j M_j ⊗ |j⟩`.
* `Matrix.sum_conjTranspose_statorKraus_mul_statorKraus` — `Σ_j M_j† M_j = 1` for a unitary
  and a unit vector.
* `Matrix.IsStatorEigenpair.aeval` — `p(Θ_B) S = S p(Θ_A)` for every polynomial `p`.
* `Matrix.IsStatorEigenpair.exp` — `e^{Θ_B} S = S e^{Θ_A}`.
* `Matrix.IsStatorEigenpair.undo` — `U⁻¹ Θ_B U (|ψ⟩ ⊗ |v⟩) = (Θ_A |ψ⟩) ⊗ |v⟩`.
* `Matrix.list_prod_mul_attachKet` — steps that return the ancilla to `|v⟩` compose.
* `Matrix.IsStatorEigenpair.ancilla_conj` — a change of basis of the ancilla conjugates its
  eigenoperator (arXiv:1607.08121, lines 916–923).
* `Matrix.IsStatorEigenpair.digital_evolution` — `U† e^{cΘ_B} U` acts on `|ψ⟩ ⊗ |v⟩` as
  `e^{cΘ_A}` on the system (arXiv:1607.08121, lines 494–499).
-/

open scoped Kronecker

noncomputable section

namespace Matrix

variable {𝕜 a b : Type*}

section CommRing

variable [CommRing 𝕜] [DecidableEq a]

/-- Attaching an ancilla in the state `v`: the matrix of `|ψ⟩ ↦ |ψ⟩ ⊗ |v⟩` from `a → 𝕜` to
`a × b → 𝕜`. -/
def attachKet (v : b → 𝕜) : Matrix (a × b) a 𝕜 :=
  of fun p i ↦ if p.1 = i then v p.2 else 0

theorem attachKet_apply (v : b → 𝕜) (p : a × b) (i : a) :
    attachKet v p i = if p.1 = i then v p.2 else 0 :=
  rfl

variable [Fintype a] [Fintype b]

omit [Fintype b] in
/-- `attachKet v` sends `|ψ⟩` to `|ψ⟩ ⊗ |v⟩`. -/
theorem attachKet_mulVec (v : b → 𝕜) (ψ : a → 𝕜) :
    attachKet v *ᵥ ψ = fun p ↦ ψ p.1 * v p.2 := by
  funext p
  simp [mulVec, dotProduct, attachKet_apply, mul_comm]

/-- An operator on the system passes through the attached ancilla. -/
theorem kronecker_one_mul_attachKet [DecidableEq b] (A : Matrix a a 𝕜) (v : b → 𝕜) :
    (A ⊗ₖ (1 : Matrix b b 𝕜)) * attachKet v = attachKet v * A := by
  ext ⟨i, j⟩ k
  simp [Matrix.mul_apply, attachKet_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

/-- An operator on the ancilla acts on the attached state. -/
theorem one_kronecker_mul_attachKet (B : Matrix b b 𝕜) (v : b → 𝕜) :
    ((1 : Matrix a a 𝕜) ⊗ₖ B) * attachKet v = attachKet (B *ᵥ v) := by
  ext ⟨i, j⟩ k
  simp [Matrix.mul_apply, attachKet_apply, Fintype.sum_prod_type, Matrix.one_apply, mulVec,
    dotProduct]

/-- **The stator** `S = U |v⟩` of a unitary `U` on the system and the ancilla and an initial
state `v` of the ancilla: the matrix of `|ψ⟩ ↦ U (|ψ⟩ ⊗ |v⟩)`.
Source: arXiv:1607.08121, lines 458–463. -/
def stator (U : Matrix (a × b) (a × b) 𝕜) (v : b → 𝕜) : Matrix (a × b) a 𝕜 :=
  U * attachKet v

/-- **The action of a stator on a state**: `S |ψ⟩ = U (|ψ⟩ ⊗ |v⟩)`.
Source: arXiv:1607.08121, line 467. -/
theorem stator_mulVec (U : Matrix (a × b) (a × b) 𝕜) (v : b → 𝕜) (ψ : a → 𝕜) :
    stator U v *ᵥ ψ = U *ᵥ fun p ↦ ψ p.1 * v p.2 := by
  rw [stator, ← mulVec_mulVec, attachKet_mulVec]

omit [DecidableEq a] [Fintype a] [Fintype b] in
/-- The Kraus operators of a map `S` from `a` to `a × b`: `M_j = (1 ⊗ ⟨j|) S`. -/
def statorKraus (S : Matrix (a × b) a 𝕜) (j : b) : Matrix a a 𝕜 :=
  of fun i k ↦ S (i, j) k

omit [CommRing 𝕜] [DecidableEq a] [Fintype a] [Fintype b] in
theorem statorKraus_apply (S : Matrix (a × b) a 𝕜) (j : b) (i k : a) :
    statorKraus S j i k = S (i, j) k :=
  rfl

/-- **The expansion of a stator**, `S = Σ_j M_j ⊗ |j⟩`, where `M ⊗ |j⟩` is
`attachKet (Pi.single j 1) * M`. Source: arXiv:1607.08121, lines 460–465. -/
theorem sum_attachKet_single_mul_statorKraus [DecidableEq b] (S : Matrix (a × b) a 𝕜) :
    ∑ j, attachKet (Pi.single j (1 : 𝕜)) * statorKraus S j = S := by
  ext ⟨i, j⟩ k
  simp [Matrix.sum_apply, Matrix.mul_apply, attachKet_apply, Pi.single_apply, statorKraus_apply]

/-! ### Eigenoperator pairs -/

/-- **A pair of `S`-eigenoperators**: `Θ_B S = S Θ_A`, where `Θ_B` acts on the ancilla, that is
as `1 ⊗ Θ_B` on the joint space. Source: arXiv:1607.08121, `Eq:StatorRel`, lines 468–472. -/
def IsStatorEigenpair (S : Matrix (a × b) a 𝕜) (A : Matrix a a 𝕜) (B : Matrix b b 𝕜) : Prop :=
  ((1 : Matrix a a 𝕜) ⊗ₖ B) * S = S * A

variable {S : Matrix (a × b) a 𝕜} {A A' : Matrix a a 𝕜} {B B' : Matrix b b 𝕜}

theorem isStatorEigenpair_one [DecidableEq b] (S : Matrix (a × b) a 𝕜) :
    IsStatorEigenpair S 1 1 := by
  rw [IsStatorEigenpair, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- **Products of eigenoperator pairs are eigenoperator pairs**, in the same order on both sides:
`Θ_B Θ'_B S = Θ_B S Θ'_A = S Θ_A Θ'_A`. -/
theorem IsStatorEigenpair.mul (h : IsStatorEigenpair S A B) (h' : IsStatorEigenpair S A' B') :
    IsStatorEigenpair S (A * A') (B * B') := by
  rw [IsStatorEigenpair, ← one_mul (1 : Matrix a a 𝕜), mul_kronecker_mul, Matrix.mul_assoc,
    h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem IsStatorEigenpair.add (h : IsStatorEigenpair S A B) (h' : IsStatorEigenpair S A' B') :
    IsStatorEigenpair S (A + A') (B + B') := by
  rw [IsStatorEigenpair, kronecker_add, Matrix.add_mul, h, h', Matrix.mul_add]

theorem IsStatorEigenpair.smul (c : 𝕜) (h : IsStatorEigenpair S A B) :
    IsStatorEigenpair S (c • A) (c • B) := by
  rw [IsStatorEigenpair, kronecker_smul, Matrix.smul_mul, h, Matrix.mul_smul]

theorem isStatorEigenpair_algebraMap [DecidableEq b] (S : Matrix (a × b) a 𝕜) (c : 𝕜) :
    IsStatorEigenpair S (algebraMap 𝕜 _ c) (algebraMap 𝕜 _ c) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using (isStatorEigenpair_one S).smul c

variable (S) in
/-- **The eigenoperator pairs of a stator form a subalgebra** of the product of the operator
algebras of the system and the ancilla. -/
def statorEigenpairs [DecidableEq b] : Subalgebra 𝕜 (Matrix a a 𝕜 × Matrix b b 𝕜) where
  carrier := {x | IsStatorEigenpair S x.1 x.2}
  mul_mem' h h' := IsStatorEigenpair.mul h h'
  add_mem' h h' := IsStatorEigenpair.add h h'
  algebraMap_mem' c := isStatorEigenpair_algebraMap S c

@[simp]
theorem mem_statorEigenpairs [DecidableEq b] {x : Matrix a a 𝕜 × Matrix b b 𝕜} :
    x ∈ statorEigenpairs S ↔ IsStatorEigenpair S x.1 x.2 :=
  Iff.rfl

theorem IsStatorEigenpair.pow [DecidableEq b] (h : IsStatorEigenpair S A B) (n : ℕ) :
    IsStatorEigenpair S (A ^ n) (B ^ n) :=
  mem_statorEigenpairs.mp (pow_mem (x := (A, B)) h n)

/-- **The stator relation for every polynomial**: if `Θ_B S = S Θ_A`, then
`p(Θ_B) S = S p(Θ_A)`. Source: arXiv:1607.08121, lines 479–486. -/
theorem IsStatorEigenpair.aeval [DecidableEq b] (h : IsStatorEigenpair S A B) (p : Polynomial 𝕜) :
    IsStatorEigenpair S (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  have hmem : Polynomial.aeval (A, B) p ∈ statorEigenpairs S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
      (Polynomial.aeval_mem_adjoin_singleton 𝕜 (A, B))
  rwa [mem_statorEigenpairs, ← AlgHom.fst_apply (R := 𝕜), ← AlgHom.snd_apply (R := 𝕜),
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, AlgHom.fst_apply,
    AlgHom.snd_apply] at hmem

/-- **The stator relation on states**: `Θ_B (S |ψ⟩) = S (Θ_A |ψ⟩)`. -/
theorem IsStatorEigenpair.mulVec (h : IsStatorEigenpair S A B) (ψ : a → 𝕜) :
    ((1 : Matrix a a 𝕜) ⊗ₖ B) *ᵥ (S *ᵥ ψ) = S *ᵥ (A *ᵥ ψ) := by
  rw [mulVec_mulVec, h, mulVec_mulVec]

/-- **Undoing the stator**: if `U' U = 1` and `Θ_B (U |v⟩) = (U |v⟩) Θ_A`, then
`U' Θ_B U` acts on `|ψ⟩ ⊗ |v⟩` as `Θ_A` on the system and leaves the ancilla in `|v⟩`.
Source: arXiv:1607.08121, lines 494–499. -/
theorem IsStatorEigenpair.undo [DecidableEq b] {U U' : Matrix (a × b) (a × b) 𝕜} {v : b → 𝕜}
    (hU : U' * U = 1) (h : IsStatorEigenpair (stator U v) A B) :
    U' * ((1 : Matrix a a 𝕜) ⊗ₖ B) * U * attachKet v = attachKet v * A := by
  have := congrArg (U' * ·) h
  simpa only [IsStatorEigenpair, stator, ← Matrix.mul_assoc, hU, Matrix.one_mul] using this

/-- Undoing the stator, on states: `U' Θ_B U (|ψ⟩ ⊗ |v⟩) = (Θ_A |ψ⟩) ⊗ |v⟩`. -/
theorem IsStatorEigenpair.undo_mulVec [DecidableEq b] {U U' : Matrix (a × b) (a × b) 𝕜} {v : b → 𝕜}
    (hU : U' * U = 1) (h : IsStatorEigenpair (stator U v) A B) (ψ : a → 𝕜) :
    (U' * ((1 : Matrix a a 𝕜) ⊗ₖ B) * U) *ᵥ (fun p ↦ ψ p.1 * v p.2) =
      fun p ↦ (A *ᵥ ψ) p.1 * v p.2 := by
  rw [← attachKet_mulVec, mulVec_mulVec, h.undo hU, ← mulVec_mulVec, attachKet_mulVec]

/-- **Changing the basis of the ancilla**: if `Θ_B S = S Θ_A` and `V' V = 1`, then the stator
`(1 ⊗ V) S` pairs `Θ_A` with `V Θ_B V'`. For the Fourier transform `Ṽ_D` of the control this
turns a Q-stator into a P-stator. Source: arXiv:1607.08121, lines 916–923. -/
theorem IsStatorEigenpair.ancilla_conj [DecidableEq b] {V V' : Matrix b b 𝕜} (hV : V' * V = 1)
    (h : IsStatorEigenpair S A B) :
    IsStatorEigenpair (((1 : Matrix a a 𝕜) ⊗ₖ V) * S) A (V * B * V') := by
  rw [IsStatorEigenpair, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.mul_assoc B, hV, Matrix.mul_one,
    ← Matrix.one_mul (1 : Matrix a a 𝕜), mul_kronecker_mul, Matrix.mul_assoc, h,
    Matrix.mul_assoc, Matrix.one_mul]

/-- **Steps that each preserve the ancilla compose**: if every `W i` acts on `|ψ⟩ ⊗ |v⟩` as
`A i` on the system and returns the ancilla to `|v⟩`, then so does every product of the `W i`,
as the product of the `A i` in the same order. This is the reuse of one ancilla for a sequence
of digital steps. Source: arXiv:1607.08121, lines 494–499 and 554–556. -/
theorem list_prod_mul_attachKet [DecidableEq b] {ι : Type*} {W : ι → Matrix (a × b) (a × b) 𝕜}
    {A' : ι → Matrix a a 𝕜} {v : b → 𝕜} (h : ∀ i, W i * attachKet v = attachKet v * A' i)
    (l : List ι) : (l.map W).prod * attachKet v = attachKet v * (l.map A').prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_mul, Matrix.mul_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc, ih,
      ← Matrix.mul_assoc, h, Matrix.mul_assoc]

end CommRing

/-! ### Unitarity -/

section StarRing

variable [CommRing 𝕜] [StarRing 𝕜] [Fintype a] [Fintype b]

theorem conjTranspose_attachKet_mul_attachKet [DecidableEq a] (v : b → 𝕜) :
    (attachKet v : Matrix (a × b) a 𝕜)ᴴ * attachKet v = (star v ⬝ᵥ v) • (1 : Matrix a a 𝕜) := by
  ext i k
  by_cases hik : i = k
  · subst hik
    simp [Matrix.mul_apply, attachKet_apply, Fintype.sum_prod_type, dotProduct]
  · simp [Matrix.mul_apply, attachKet_apply, Fintype.sum_prod_type, dotProduct, hik, Ne.symm hik]

/-- The Kraus operators of `S` compose to `S† S`. -/
theorem sum_conjTranspose_statorKraus_mul (S : Matrix (a × b) a 𝕜) :
    ∑ j, (statorKraus S j)ᴴ * statorKraus S j = Sᴴ * S := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, statorKraus_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **A stator is an isometry** when `U` is unitary and `v` is a unit vector.
Source: arXiv:1607.08121, line 467. -/
theorem conjTranspose_stator_mul_stator [DecidableEq a] [DecidableEq b]
    {U : Matrix (a × b) (a × b) 𝕜} {v : b → 𝕜} (hU : Uᴴ * U = 1) (hv : star v ⬝ᵥ v = 1) :
    (stator U v)ᴴ * stator U v = 1 := by
  rw [stator, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    conjTranspose_attachKet_mul_attachKet, hv, one_smul]

/-- **The Kraus operators of a stator are normalized**, `Σ_j M_j† M_j = 1`, when `U` is unitary
and `v` is a unit vector. Source: arXiv:1607.08121, line 467. -/
theorem sum_conjTranspose_statorKraus_mul_statorKraus [DecidableEq a] [DecidableEq b]
    {U : Matrix (a × b) (a × b) 𝕜} {v : b → 𝕜} (hU : Uᴴ * U = 1) (hv : star v ⬝ᵥ v = 1) :
    ∑ j, (statorKraus (stator U v) j)ᴴ * statorKraus (stator U v) j = 1 := by
  rw [sum_conjTranspose_statorKraus_mul, conjTranspose_stator_mul_stator hU hv]

end StarRing

/-! ### Exponentials -/

variable [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

open NormedSpace in
/-- **The stator trick**: if `Θ_B S = S Θ_A`, then `e^{Θ_B} S = S e^{Θ_A}`.
Source: arXiv:1607.08121, lines 479–486. -/
theorem IsStatorEigenpair.exp {S : Matrix (a × b) a ℂ} {A : Matrix a a ℂ} {B : Matrix b b ℂ}
    (h : IsStatorEigenpair S A B) : IsStatorEigenpair S (exp A) (exp B) := by
  rw [IsStatorEigenpair, ← exp_one_kronecker]
  exact (mul_exp_eq_exp_mul_of_mul_eq S A _ h.symm).symm

open NormedSpace in
/-- **Digital evolution through an ancilla**: if `Θ_B S = S Θ_A` for the stator `S = U |v⟩` of a
unitary `U`, then creating the stator, evolving the ancilla by `e^{cΘ_B}` and undoing the stator
evolves the system by `e^{cΘ_A}` and returns the ancilla to `|v⟩`; with `c = -iτ` this is
`U† e^{-iH'τ} U |ψ⟩|in⟩ = |in⟩ ⊗ e^{-iHτ} |ψ⟩`. Source: arXiv:1607.08121, lines 476–499. -/
theorem IsStatorEigenpair.digital_evolution {U : Matrix (a × b) (a × b) ℂ} {v : b → ℂ}
    {A : Matrix a a ℂ} {B : Matrix b b ℂ} (hU : Uᴴ * U = 1)
    (h : IsStatorEigenpair (stator U v) A B) (c : ℂ) :
    Uᴴ * ((1 : Matrix a a ℂ) ⊗ₖ NormedSpace.exp (c • B)) * U * attachKet v =
      attachKet v * NormedSpace.exp (c • A) :=
  ((h.smul c).exp).undo hU

end Matrix
