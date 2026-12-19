/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
import QICLean.Kraus.Word

/-!
# Reduction of two alternating tensors to irreducible pairs

The first step of the proof of Proposition `prop:RedToNormal` of Kull, Molnár, Zohar and Cirac.
Let `A^i : ℂ^{D₂} → ℂ^{D₁}` and `B^j : ℂ^{D₁} → ℂ^{D₂}` be the matrices of two alternating
tensors, generating the matrix product vectors
`ψ^N_{AB} = Σ tr(A^{i₁}B^{j₁} ⋯ A^{i_N}B^{j_N}) |i₁ j₁ ⋯ i_N j_N⟩`. Then there are finitely many
pairs `A_χ^i = P_χ A^i Q'_χ`, `B_χ^j = Q_χ B^j P'_χ`, with `P_χ P'_χ = 1` and `Q_χ Q'_χ = 1`,
such that neither `A_χB_χ` nor `B_χA_χ` has a nontrivial invariant subspace, and
`ψ^N_{AB} = Σ_χ ψ^N_{A_χB_χ}` for every `N ≥ 1`.

The proof follows the source (lines 2229–2258). If `S ⊆ ℂ^{D₁}` is invariant under every
`A^iB^j`, then `T = Σ_j B^j S` satisfies `A^i T ⊆ S` and `B^j S ⊆ T`; if `T ⊆ ℂ^{D₂}` is
invariant under every `B^jA^i`, then `S = Σ_i A^i T` does. In bases adapted to `S` and a
complement, and to `T` and a complement, the matrices `A^i` and `B^j` are block upper
triangular, the trace of every word splits into the traces of the two diagonal blocks, and the
diagonal blocks are again alternating pairs, of smaller total bond dimension `D₁ + D₂`. The
recursion ends at pairs whose two products are irreducible, or at pairs with a zero bond
dimension, which contribute nothing to `ψ^N` for `N ≥ 1`.

**Local fix (invariant subspaces):** the source takes an orthogonal projection `P_α` onto each
minimal invariant subspace `S_α` and writes
`tr(A^{i₁}B^{j₁} ⋯) = Σ_α tr(P_α A^{i₁}B^{j₁} ⋯ P_α)`. This holds when `ℂ^{D₁}` is the direct
sum of the subspaces `S_α`, which fails for a family that is not semisimple: for the single
letter `A^1B^1 = [[1, 1], [0, 1]]` the only nontrivial invariant subspace is `span e₁`, while
`tr((A^1B^1)^N) = 2` and `tr(P (A^1B^1)^N P) = 1`. Here, as in the canonical form of one tensor
that the source cites, each invariant subspace is split off with a complement that need not be
invariant, and the trace splits along the diagonal blocks of the triangular form. The
compressions are then by matrices `P_χ`, `P'_χ` with `P_χ P'_χ = 1`, in place of a partial
isometry and its adjoint. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

The recursion is stated once for a property `Inv` of the products inherited by the compressions
and a property `R` of the final pairs (`LGT.MPS.exists_pairs_of_reduction`). The rest of the
source's proof, blocking to remove the periodicity of the transfer maps and rescaling to spectral
radius `1`, is in `LGTLean.States.ReductionToNormalBlocking`, which runs this recursion once on
the blocked pair with `Inv` a spectral condition on `E_{AB}` and `R` normality of `A_χB_χ` and
`B_χA_χ`.

The section on words of a block upper triangular family and `LGT.MPS.exists_compression`
mention no gauge theory; they belong in QICLean next to `Kraus.evalWord_compress_of_left_absorb`,
and move with the next pin.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Proposition `prop:RedToNormal`
(line 1161, proof at lines 2229–2269).

## Main results

* `Kraus.trace_evalWord_eq_add_of_triangular` — the trace of a word of a block upper triangular
  family is the sum of the traces of the words of its two diagonal blocks.
* `LGT.MPS.exists_pairs_of_reduction` — the recursion, for a property inherited by
  compressions and a property of the final pairs.
* `LGT.MPS.exists_irreducible_pairs` — the reduction of two alternating tensors to pairs with
  `A_χB_χ` and `B_χA_χ` irreducible.
-/

open Matrix

/-! ### Words of a block upper triangular family -/

namespace Kraus

variable {ι : Type*} {D k : ℕ}

/-- **Compression onto an invariant range.** If `E F = 1` and the range of `F` is invariant under
every letter, `F E M^i F = M^i F`, then the compressed letters `E M^i F` multiply out to the
compression of the product. -/
theorem evalWord_compress_of_range (M : ι → Matrix (Fin D) (Fin D) ℂ)
    (E : Matrix (Fin k) (Fin D) ℂ) (F : Matrix (Fin D) (Fin k) ℂ) (hEF : E * F = 1)
    (h : ∀ i, F * E * M i * F = M i * F) (w : List ι) :
    evalWord (fun i ↦ E * M i * F) w = E * evalWord M w * F := by
  have hF : ∀ X : Matrix (Fin k) (Fin k) ℂ, E * (F * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hEF, Matrix.one_mul]
  have key : ∀ w, F * (E * (evalWord M w * F)) = evalWord M w * F := by
    intro w
    induction w with
    | nil => simp [hEF]
    | cons a w ih =>
      have ha : F * (E * (M a * F)) = M a * F := by simpa [Matrix.mul_assoc] using h a
      simp only [evalWord_cons, Matrix.mul_assoc]
      rw [← ih, ← Matrix.mul_assoc (M a) F, ← ha]
      simp only [Matrix.mul_assoc, hF]
  induction w with
  | nil => simp [hEF]
  | cons a w ih =>
    rw [evalWord_cons, ih]
    simp only [evalWord_cons, Matrix.mul_assoc]
    rw [key]

/-- **Compression onto an invariant kernel.** If `E F = 1` and the kernel of `E` is invariant
under every letter, `E M^i F E = E M^i`, then the compressed letters `E M^i F` multiply out to
the compression of the product. -/
theorem evalWord_compress_of_ker (M : ι → Matrix (Fin D) (Fin D) ℂ)
    (E : Matrix (Fin k) (Fin D) ℂ) (F : Matrix (Fin D) (Fin k) ℂ) (hEF : E * F = 1)
    (h : ∀ i, E * M i * F * E = E * M i) (w : List ι) :
    evalWord (fun i ↦ E * M i * F) w = E * evalWord M w * F := by
  induction w with
  | nil => simp [hEF]
  | cons a w ih =>
    rw [evalWord_cons, evalWord_cons, ih,
      show E * M a * F * (E * evalWord M w * F) = E * M a * F * E * evalWord M w * F by
        simp only [Matrix.mul_assoc], h]
    simp only [Matrix.mul_assoc]

/-- In a basis adapted to the range `S` of `F` and a complement, a matrix `M` with vanishing
lower left block, `E' M F = 0`, maps `S` into itself: `F E M F = M F`. -/
theorem range_invariant_of_triangular {k' : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    {E : Matrix (Fin k) (Fin D) ℂ} {F : Matrix (Fin D) (Fin k) ℂ}
    {E' : Matrix (Fin k') (Fin D) ℂ} {F' : Matrix (Fin D) (Fin k') ℂ}
    (hsum : F * E + F' * E' = 1) (hM : E' * M * F = 0) : F * E * M * F = M * F := by
  rw [eq_sub_of_add_eq hsum, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc F' E' M, Matrix.mul_assoc F' (E' * M) F, hM, Matrix.mul_zero, sub_zero]

/-- In a basis adapted to the range `S` of `F` and a complement, a matrix `M` with vanishing
lower left block, `E' M F = 0`, leaves the kernel `S` of `E'` invariant: `E' M F' E' = E' M`. -/
theorem ker_invariant_of_triangular {k' : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    {E : Matrix (Fin k) (Fin D) ℂ} {F : Matrix (Fin D) (Fin k) ℂ}
    {E' : Matrix (Fin k') (Fin D) ℂ} {F' : Matrix (Fin D) (Fin k') ℂ}
    (hsum : F * E + F' * E' = 1) (hM : E' * M * F = 0) : E' * M * F' * E' = E' * M := by
  rw [Matrix.mul_assoc _ F', eq_sub_of_add_eq' hsum, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc _ F, hM, Matrix.zero_mul, sub_zero]

/-- **The trace of a word of a block upper triangular family.** Let `E F = 1`, `E' F' = 1` and
`F E + F' E' = 1`, so that the columns of `F` and `F'` form a basis adapted to the range `S` of
`F` and a complement. If every letter maps `S` into itself, `E' M^i F = 0`, then the trace of every
word is the sum of the traces of the words of the diagonal blocks `E M^i F` and `E' M^i F'`.

Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2231–2240, with the local fix
of the module docstring. -/
theorem trace_evalWord_eq_add_of_triangular {k' : ℕ} (M : ι → Matrix (Fin D) (Fin D) ℂ)
    {E : Matrix (Fin k) (Fin D) ℂ} {F : Matrix (Fin D) (Fin k) ℂ}
    {E' : Matrix (Fin k') (Fin D) ℂ} {F' : Matrix (Fin D) (Fin k') ℂ} (hEF : E * F = 1)
    (hEF' : E' * F' = 1) (hsum : F * E + F' * E' = 1) (hM : ∀ i, E' * M i * F = 0)
    (w : List ι) :
    trace (evalWord M w) =
      trace (evalWord (fun i ↦ E * M i * F) w) + trace (evalWord (fun i ↦ E' * M i * F') w) := by
  rw [evalWord_compress_of_range M E F hEF fun i ↦ range_invariant_of_triangular hsum (hM i),
    evalWord_compress_of_ker M E' F' hEF' fun i ↦ ker_invariant_of_triangular hsum (hM i),
    Matrix.mul_assoc E, Matrix.trace_mul_comm E, Matrix.mul_assoc E', Matrix.trace_mul_comm E',
    ← Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hsum,
    Matrix.mul_one]

end Kraus

namespace LGT.MPS

/-! ### Bases adapted to a subspace and a complement -/

/-- **Compressions along a subspace and a complement.** For a subspace `S ⊆ ℂ^m` there are
matrices `F : ℂ^k → ℂ^m`, `F' : ℂ^{k'} → ℂ^m` whose columns form a basis of `S` and of a
complement, with left inverses `E` and `E'` and `F E + F' E' = 1`, so that `E'` vanishes on `S`.
-/
theorem exists_compression {m : ℕ} (S : Submodule ℂ (Fin m → ℂ)) :
    ∃ (k k' : ℕ) (E : Matrix (Fin k) (Fin m) ℂ) (F : Matrix (Fin m) (Fin k) ℂ)
      (E' : Matrix (Fin k') (Fin m) ℂ) (F' : Matrix (Fin m) (Fin k') ℂ),
      k = Module.finrank ℂ S ∧ k + k' = m ∧ E * F = 1 ∧ E' * F' = 1 ∧ F * E + F' * E' = 1 ∧
        (∀ x, F *ᵥ x ∈ S) ∧ ∀ v ∈ S, E' *ᵥ v = 0 := by
  obtain ⟨S', h⟩ := Submodule.exists_isCompl S
  let b := Module.finBasis ℂ S
  let b' := Module.finBasis ℂ S'
  refine ⟨_, _, LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ S.projectionOnto S' h),
    LinearMap.toMatrix' (S.subtype ∘ₗ b.equivFun.symm.toLinearMap),
    LinearMap.toMatrix' (b'.equivFun.toLinearMap ∘ₗ S'.projectionOnto S h.symm),
    LinearMap.toMatrix' (S'.subtype ∘ₗ b'.equivFun.symm.toLinearMap), rfl, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [Submodule.finrank_add_eq_of_isCompl h, Module.finrank_fin_fun]
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun x ↦ by ext j; simp [Finsupp.single_apply]
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun x ↦ by ext j; simp [Finsupp.single_apply]
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add,
      ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun x ↦ by
      simp [Submodule.coe_projectionOnto_apply, Submodule.projection_add_projection_eq_self]
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.coe_mem _
  · intro v hv
    rw [LinearMap.toMatrix'_mulVec]
    simp [Submodule.projectionOnto_apply_of_mem_right h.symm hv]

/-! ### Splitting an alternating pair -/

variable {α κ : Type*}

/-- The conclusion of the reduction for the pair `(A, B)` and a property `R` of pairs:
compressions `A_χ^i = P_χ A^i Q'_χ` and `B_χ^j = Q_χ B^j P'_χ` onto positive bond dimensions
with `R (A_χ, B_χ)`, whose words of positive length have traces summing to those of `AB`. -/
private def HasPairs
    (R : ∀ d₁ d₂ : ℕ, (α → Matrix (Fin d₁) (Fin d₂) ℂ) → (κ → Matrix (Fin d₂) (Fin d₁) ℂ) → Prop)
    {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∃ (χ : Type) (_ : Fintype χ) (d₁ d₂ : χ → ℕ) (P : ∀ c, Matrix (Fin (d₁ c)) (Fin m) ℂ)
    (P' : ∀ c, Matrix (Fin m) (Fin (d₁ c)) ℂ) (Q : ∀ c, Matrix (Fin (d₂ c)) (Fin n) ℂ)
    (Q' : ∀ c, Matrix (Fin n) (Fin (d₂ c)) ℂ),
    (∀ c, P c * P' c = 1 ∧ Q c * Q' c = 1 ∧ 0 < d₁ c ∧ 0 < d₂ c ∧
      R (d₁ c) (d₂ c) (fun i ↦ P c * A i * Q' c) (fun j ↦ Q c * B j * P' c)) ∧
    ∀ w : List (α × κ), w ≠ [] →
      trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) =
        ∑ c, trace (Kraus.evalWord (fun q ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) w)

section Triangular

variable {m n k₁ k₂ k₁' k₂' : ℕ} {A : α → Matrix (Fin m) (Fin n) ℂ}
    {B : κ → Matrix (Fin n) (Fin m) ℂ}
    {E₁ : Matrix (Fin k₁) (Fin m) ℂ} {F₁ : Matrix (Fin m) (Fin k₁) ℂ}
    {E₁' : Matrix (Fin k₁') (Fin m) ℂ} {F₁' : Matrix (Fin m) (Fin k₁') ℂ}
    {E₂ : Matrix (Fin k₂) (Fin n) ℂ} {F₂ : Matrix (Fin n) (Fin k₂) ℂ}
    {E₂' : Matrix (Fin k₂') (Fin n) ℂ} {F₂' : Matrix (Fin n) (Fin k₂') ℂ}

/-- The first diagonal block of `A^iB^j` is the product of the first diagonal blocks. -/
theorem pair_block_mul (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (hB : ∀ j, E₂' * B j * F₁ = 0)
    (i : α) (j : κ) : E₁ * A i * F₂ * (E₂ * B j * F₁) = E₁ * (A i * B j) * F₁ := by
  rw [show E₁ * A i * F₂ * (E₂ * B j * F₁) = E₁ * A i * (F₂ * E₂) * B j * F₁ by
      simp only [Matrix.mul_assoc], eq_sub_of_add_eq hs₂, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.mul_one,
    show E₁ * A i * (F₂' * E₂') * B j * F₁ = E₁ * A i * F₂' * (E₂' * B j * F₁) by
      simp only [Matrix.mul_assoc], hB, Matrix.mul_zero, sub_zero, Matrix.mul_assoc E₁]

/-- The second diagonal block of `A^iB^j` is the product of the second diagonal blocks. -/
theorem pair_block_mul' (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (hA : ∀ i, E₁' * A i * F₂ = 0)
    (i : α) (j : κ) : E₁' * A i * F₂' * (E₂' * B j * F₁') = E₁' * (A i * B j) * F₁' := by
  rw [show E₁' * A i * F₂' * (E₂' * B j * F₁') = E₁' * A i * (F₂' * E₂') * B j * F₁' by
      simp only [Matrix.mul_assoc], eq_sub_of_add_eq' hs₂, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.mul_one,
    show E₁' * A i * (F₂ * E₂) * B j * F₁' = E₁' * A i * F₂ * (E₂ * B j * F₁') by
      simp only [Matrix.mul_assoc], hA, Matrix.zero_mul, sub_zero, Matrix.mul_assoc E₁']

/-- The lower left block of `A^iB^j` vanishes. -/
theorem pair_lower_eq_zero (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (hA : ∀ i, E₁' * A i * F₂ = 0)
    (hB : ∀ j, E₂' * B j * F₁ = 0) (i : α) (j : κ) : E₁' * (A i * B j) * F₁ = 0 := by
  calc E₁' * (A i * B j) * F₁ = E₁' * A i * (F₂ * E₂ + F₂' * E₂') * B j * F₁ := by
        rw [hs₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = E₁' * A i * F₂ * (E₂ * B j * F₁) + E₁' * A i * F₂' * (E₂' * B j * F₁) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, hB, Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- **The trace of an alternating word in triangular form.** If `A^i` maps the range `T` of `F₂`
into the range `S` of `F₁`, and `B^j` maps `S` into `T`, then every word of `AB` has the trace
of the word of the first diagonal blocks plus that of the second.

Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2231–2255, with the local fix
of the module docstring. -/
theorem trace_evalWord_pair_eq_add (h₁ : E₁ * F₁ = 1) (h₁' : E₁' * F₁' = 1)
    (hs₁ : F₁ * E₁ + F₁' * E₁' = 1) (hs₂ : F₂ * E₂ + F₂' * E₂' = 1)
    (hA : ∀ i, E₁' * A i * F₂ = 0) (hB : ∀ j, E₂' * B j * F₁ = 0) (w : List (α × κ)) :
    trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) =
      trace (Kraus.evalWord (fun q ↦ E₁ * A q.1 * F₂ * (E₂ * B q.2 * F₁)) w) +
        trace (Kraus.evalWord (fun q ↦ E₁' * A q.1 * F₂' * (E₂' * B q.2 * F₁')) w) := by
  rw [funext fun q : α × κ ↦ pair_block_mul (E₁ := E₁) hs₂ hB q.1 q.2,
    funext fun q : α × κ ↦ pair_block_mul' (F₁' := F₁') hs₂ hA q.1 q.2]
  exact Kraus.trace_evalWord_eq_add_of_triangular (fun q : α × κ ↦ A q.1 * B q.2) h₁ h₁' hs₁
    (fun q ↦ pair_lower_eq_zero hs₂ hA hB q.1 q.2) w

end Triangular

/-- The reductions of the two diagonal blocks of a triangular form combine to one of the pair. -/
private theorem hasPairs_of_split
    {R : ∀ d₁ d₂ : ℕ, (α → Matrix (Fin d₁) (Fin d₂) ℂ) → (κ → Matrix (Fin d₂) (Fin d₁) ℂ) → Prop}
    {m n k₁ k₂ k₁' k₂' : ℕ} {A : α → Matrix (Fin m) (Fin n) ℂ}
    {B : κ → Matrix (Fin n) (Fin m) ℂ}
    {E₁ : Matrix (Fin k₁) (Fin m) ℂ} {F₁ : Matrix (Fin m) (Fin k₁) ℂ}
    {E₁' : Matrix (Fin k₁') (Fin m) ℂ} {F₁' : Matrix (Fin m) (Fin k₁') ℂ}
    {E₂ : Matrix (Fin k₂) (Fin n) ℂ} {F₂ : Matrix (Fin n) (Fin k₂) ℂ}
    {E₂' : Matrix (Fin k₂') (Fin n) ℂ} {F₂' : Matrix (Fin n) (Fin k₂') ℂ}
    (h₁ : E₁ * F₁ = 1) (h₁' : E₁' * F₁' = 1) (hs₁ : F₁ * E₁ + F₁' * E₁' = 1)
    (h₂ : E₂ * F₂ = 1) (h₂' : E₂' * F₂' = 1) (hs₂ : F₂ * E₂ + F₂' * E₂' = 1)
    (hA : ∀ i, E₁' * A i * F₂ = 0) (hB : ∀ j, E₂' * B j * F₁ = 0)
    (H : HasPairs R (fun i ↦ E₁ * A i * F₂) (fun j ↦ E₂ * B j * F₁))
    (H' : HasPairs R (fun i ↦ E₁' * A i * F₂') (fun j ↦ E₂' * B j * F₁')) :
    HasPairs R A B := by
  obtain ⟨χ, _, d₁, d₂, P, P', Q, Q', hc, hw⟩ := H
  obtain ⟨χ', _, e₁, e₂, R', R'', T, T', hc', hw'⟩ := H'
  refine ⟨χ ⊕ χ', inferInstance, Sum.elim d₁ e₁, Sum.elim d₂ e₂,
    Sum.rec (motive := fun c ↦ Matrix (Fin (Sum.elim d₁ e₁ c)) (Fin m) ℂ)
      (fun c ↦ P c * E₁) (fun c ↦ R' c * E₁'),
    Sum.rec (motive := fun c ↦ Matrix (Fin m) (Fin (Sum.elim d₁ e₁ c)) ℂ)
      (fun c ↦ F₁ * P' c) (fun c ↦ F₁' * R'' c),
    Sum.rec (motive := fun c ↦ Matrix (Fin (Sum.elim d₂ e₂ c)) (Fin n) ℂ)
      (fun c ↦ Q c * E₂) (fun c ↦ T c * E₂'),
    Sum.rec (motive := fun c ↦ Matrix (Fin n) (Fin (Sum.elim d₂ e₂ c)) ℂ)
      (fun c ↦ F₂ * Q' c) (fun c ↦ F₂' * T' c), ?_, ?_⟩
  · rintro (c | c)
    · obtain ⟨hP, hQ, hd₁, hd₂, hR⟩ := hc c
      refine ⟨?_, ?_, hd₁, hd₂, ?_⟩
      · change P c * E₁ * (F₁ * P' c) = 1
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₁, h₁, Matrix.one_mul, hP]
      · change Q c * E₂ * (F₂ * Q' c) = 1
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₂, h₂, Matrix.one_mul, hQ]
      · change R _ _ (fun i ↦ P c * E₁ * A i * (F₂ * Q' c))
          (fun j ↦ Q c * E₂ * B j * (F₁ * P' c))
        convert hR using 2 <;> simp only [Matrix.mul_assoc]
    · obtain ⟨hP, hQ, hd₁, hd₂, hR⟩ := hc' c
      refine ⟨?_, ?_, hd₁, hd₂, ?_⟩
      · change R' c * E₁' * (F₁' * R'' c) = 1
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₁', h₁', Matrix.one_mul, hP]
      · change T c * E₂' * (F₂' * T' c) = 1
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₂', h₂', Matrix.one_mul, hQ]
      · change R _ _ (fun i ↦ R' c * E₁' * A i * (F₂' * T' c))
          (fun j ↦ T c * E₂' * B j * (F₁' * R'' c))
        convert hR using 2 <;> simp only [Matrix.mul_assoc]
  · intro w hw₀
    rw [Fintype.sum_sum_type, trace_evalWord_pair_eq_add h₁ h₁' hs₁ hs₂ hA hB, hw w hw₀,
      hw' w hw₀]
    congr 1 <;> refine Finset.sum_congr rfl fun c _ ↦ ?_
    · change _ = trace (Kraus.evalWord
        (fun q ↦ P c * E₁ * A q.1 * (F₂ * Q' c) * (Q c * E₂ * B q.2 * (F₁ * P' c))) w)
      simp only [Matrix.mul_assoc]
    · change _ = trace (Kraus.evalWord
        (fun q ↦ R' c * E₁' * A q.1 * (F₂' * T' c) * (T c * E₂' * B q.2 * (F₁' * R'' c))) w)
      simp only [Matrix.mul_assoc]

/-! ### The reduction -/

section Reduction

variable
    (Inv : ∀ d : ℕ, (α × κ → Matrix (Fin d) (Fin d) ℂ) → Prop)
    (R : ∀ d₁ d₂ : ℕ, (α → Matrix (Fin d₁) (Fin d₂) ℂ) → (κ → Matrix (Fin d₂) (Fin d₁) ℂ) → Prop)

private theorem hasPairs_aux
    (hran : ∀ (d k : ℕ) (M : α × κ → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin k) (Fin d) ℂ)
      (F : Matrix (Fin d) (Fin k) ℂ), E * F = 1 → (∀ q, F * E * M q * F = M q * F) →
      Inv d M → Inv k fun q ↦ E * M q * F)
    (hker : ∀ (d k : ℕ) (M : α × κ → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin k) (Fin d) ℂ)
      (F : Matrix (Fin d) (Fin k) ℂ), E * F = 1 → (∀ q, E * M q * F * E = E * M q) →
      Inv d M → Inv k fun q ↦ E * M q * F)
    (hirr : ∀ (d₁ d₂ : ℕ) (A : α → Matrix (Fin d₁) (Fin d₂) ℂ)
      (B : κ → Matrix (Fin d₂) (Fin d₁) ℂ), 0 < d₁ → 0 < d₂ → Inv d₁ (fun q ↦ A q.1 * B q.2) →
      IsIrreducibleAction (fun q : α × κ ↦ A q.1 * B q.2) →
      IsIrreducibleAction (fun q : κ × α ↦ B q.1 * A q.2) →
      R d₁ d₂ A B ∨ ∀ w : List (α × κ), w ≠ [] →
        trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) = 0)
    (N : ℕ) : ∀ {m n : ℕ}, m + n = N →
    ∀ (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ),
      Inv m (fun q ↦ A q.1 * B q.2) → HasPairs R A B := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n hN A B hInv
  have split : ∀ (S : Submodule ℂ (Fin m → ℂ)) (T : Submodule ℂ (Fin n → ℂ)),
      (∀ i, ∀ v ∈ T, A i *ᵥ v ∈ S) → (∀ j, ∀ v ∈ S, B j *ᵥ v ∈ T) →
      Module.finrank ℂ S + Module.finrank ℂ T < m + n →
      0 < Module.finrank ℂ S + Module.finrank ℂ T → HasPairs R A B := by
    intro S T hA hB hlt hpos
    obtain ⟨k₁, k₁', E₁, F₁, E₁', F₁', rfl, hk₁, h₁, h₁', hs₁, hF₁, hE₁'⟩ :=
      exists_compression S
    obtain ⟨k₂, k₂', E₂, F₂, E₂', F₂', rfl, hk₂, h₂, h₂', hs₂, hF₂, hE₂'⟩ :=
      exists_compression T
    have hA' : ∀ i, E₁' * A i * F₂ = 0 := fun i ↦ by
      refine Matrix.ext_of_mulVec_single fun x ↦ ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hE₁' _ (hA i _ (hF₂ _))
    have hB' : ∀ j, E₂' * B j * F₁ = 0 := fun j ↦ by
      refine Matrix.ext_of_mulVec_single fun x ↦ ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hE₂' _ (hB j _ (hF₁ _))
    have hM : ∀ q : α × κ, E₁' * (A q.1 * B q.2) * F₁ = 0 := fun q ↦
      pair_lower_eq_zero hs₂ hA' hB' q.1 q.2
    have hInv₁ : Inv _ fun q : α × κ ↦ E₁ * A q.1 * F₂ * (E₂ * B q.2 * F₁) := by
      rw [funext fun q : α × κ ↦ pair_block_mul (E₁ := E₁) hs₂ hB' q.1 q.2]
      exact hran _ _ _ _ _ h₁ (fun q ↦ Kraus.range_invariant_of_triangular hs₁ (hM q)) hInv
    have hInv₂ : Inv _ fun q : α × κ ↦ E₁' * A q.1 * F₂' * (E₂' * B q.2 * F₁') := by
      rw [funext fun q : α × κ ↦ pair_block_mul' (F₁' := F₁') hs₂ hA' q.1 q.2]
      exact hker _ _ _ _ _ h₁' (fun q ↦ Kraus.ker_invariant_of_triangular hs₁ (hM q)) hInv
    exact hasPairs_of_split h₁ h₁' hs₁ h₂ h₂' hs₂ hA' hB'
      (ih _ (by omega) rfl _ _ hInv₁) (ih _ (by omega) rfl _ _ hInv₂)
  have hempty : (∀ w : List (α × κ), w ≠ [] →
      trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) = 0) → HasPairs R A B := fun h ↦
    ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun c ↦ c.elim, fun c ↦ c.elim,
      fun c ↦ c.elim, fun c ↦ c.elim, fun c ↦ c.elim, fun w hw ↦ by simp [h w hw]⟩
  by_cases h0 : m = 0 ∨ n = 0
  · refine hempty fun w hw ↦ ?_
    obtain ⟨q, w, rfl⟩ := List.exists_cons_of_ne_nil hw
    rcases h0 with rfl | rfl
    · simp [Matrix.trace]
    · simp
  push Not at h0
  obtain ⟨hm, hn⟩ := h0
  have hfin : ∀ {l : ℕ} (U : Submodule ℂ (Fin l → ℂ)), Module.finrank ℂ U ≤ l := fun U ↦ by
    simpa using U.finrank_le
  have hlt : ∀ {l : ℕ} (U : Submodule ℂ (Fin l → ℂ)), U ≠ ⊤ → Module.finrank ℂ U < l :=
    fun U hU ↦ by simpa using Submodule.finrank_lt hU
  have hpos : ∀ {l : ℕ} (U : Submodule ℂ (Fin l → ℂ)), U ≠ ⊥ → 0 < Module.finrank ℂ U :=
    fun U hU ↦ Nat.pos_of_ne_zero fun h ↦ hU (Submodule.finrank_eq_zero.1 h)
  by_cases hAB : IsIrreducibleAction fun q : α × κ ↦ A q.1 * B q.2
  · by_cases hBA : IsIrreducibleAction fun q : κ × α ↦ B q.1 * A q.2
    · rcases hirr m n A B (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hInv hAB hBA with
        hR | hR
      · refine ⟨Unit, inferInstance, fun _ ↦ m, fun _ ↦ n, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
          fun _ ↦ 1, fun _ ↦ ⟨Matrix.mul_one _, Matrix.mul_one _, Nat.pos_of_ne_zero hm,
            Nat.pos_of_ne_zero hn, by simpa using hR⟩, fun w _ ↦ by simp⟩
      · exact hempty hR
    · unfold IsIrreducibleAction at hBA
      push Not at hBA
      obtain ⟨T, hT, hT₀, hT₁⟩ := hBA
      have hle : ∀ j, (⨆ i, T.map (A i).mulVecLin) ≤ T.comap (B j).mulVecLin := fun j ↦
        iSup_le fun i ↦ Submodule.map_le_iff_le_comap.2 fun u hu ↦ by
          simpa [Matrix.mulVec_mulVec] using hT (j, i) u hu
      refine split (⨆ i, T.map (A i).mulVecLin) T
        (fun i v hv ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hv))
        (fun j v hv ↦ hle j hv) ?_ ?_
      · have := hfin (⨆ i, T.map (A i).mulVecLin)
        have := hlt T hT₁
        omega
      · have := hpos T hT₀
        omega
  · unfold IsIrreducibleAction at hAB
    push Not at hAB
    obtain ⟨S, hS, hS₀, hS₁⟩ := hAB
    have hle : ∀ i, (⨆ j, S.map (B j).mulVecLin) ≤ S.comap (A i).mulVecLin := fun i ↦
      iSup_le fun j ↦ Submodule.map_le_iff_le_comap.2 fun u hu ↦ by
        simpa [Matrix.mulVec_mulVec] using hS (i, j) u hu
    refine split S (⨆ j, S.map (B j).mulVecLin) (fun i v hv ↦ hle i hv)
      (fun j v hv ↦ Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hv)) ?_ ?_
    · have := hfin (⨆ j, S.map (B j).mulVecLin)
      have := hlt S hS₁
      omega
    · have := hpos S hS₀
      omega

/-- **The reduction to irreducible pairs, for a property of the pairs.** Let `Inv` be a property
of square families inherited by compressions onto an invariant range and onto an invariant
kernel, and let `R` be a property of pairs `(A, B)` that holds, whenever `Inv (AB)` holds and both
`AB` and `BA` are irreducible on positive bond dimensions, unless all words of positive length of
`AB` are traceless. Then, if `Inv (AB)` holds, there are finitely many pairs of compressions
`A_χ^i = P_χ A^i Q'_χ`, `B_χ^j = Q_χ B^j P'_χ`, with `P_χ P'_χ = 1`, `Q_χ Q'_χ = 1`, positive bond
dimensions and `R (A_χ, B_χ)`, such that every word of positive length of the letters `A^iB^j`
has the trace of the sum of the corresponding words of the `A_χ^iB_χ^j`.

This is the recursion of the source's proof of `prop:RedToNormal`, with the local fix of the
module docstring. Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2229–2258. -/
theorem exists_pairs_of_reduction
    (hran : ∀ (d k : ℕ) (M : α × κ → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin k) (Fin d) ℂ)
      (F : Matrix (Fin d) (Fin k) ℂ), E * F = 1 → (∀ q, F * E * M q * F = M q * F) →
      Inv d M → Inv k fun q ↦ E * M q * F)
    (hker : ∀ (d k : ℕ) (M : α × κ → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin k) (Fin d) ℂ)
      (F : Matrix (Fin d) (Fin k) ℂ), E * F = 1 → (∀ q, E * M q * F * E = E * M q) →
      Inv d M → Inv k fun q ↦ E * M q * F)
    (hirr : ∀ (d₁ d₂ : ℕ) (A : α → Matrix (Fin d₁) (Fin d₂) ℂ)
      (B : κ → Matrix (Fin d₂) (Fin d₁) ℂ), 0 < d₁ → 0 < d₂ → Inv d₁ (fun q ↦ A q.1 * B q.2) →
      IsIrreducibleAction (fun q : α × κ ↦ A q.1 * B q.2) →
      IsIrreducibleAction (fun q : κ × α ↦ B q.1 * A q.2) →
      R d₁ d₂ A B ∨ ∀ w : List (α × κ), w ≠ [] →
        trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) = 0)
    {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ)
    (hInv : Inv m fun q ↦ A q.1 * B q.2) :
    ∃ (χ : Type) (_ : Fintype χ) (d₁ d₂ : χ → ℕ) (P : ∀ c, Matrix (Fin (d₁ c)) (Fin m) ℂ)
      (P' : ∀ c, Matrix (Fin m) (Fin (d₁ c)) ℂ) (Q : ∀ c, Matrix (Fin (d₂ c)) (Fin n) ℂ)
      (Q' : ∀ c, Matrix (Fin n) (Fin (d₂ c)) ℂ),
      (∀ c, P c * P' c = 1 ∧ Q c * Q' c = 1 ∧ 0 < d₁ c ∧ 0 < d₂ c ∧
        R (d₁ c) (d₂ c) (fun i ↦ P c * A i * Q' c) (fun j ↦ Q c * B j * P' c)) ∧
      ∀ w : List (α × κ), w ≠ [] →
        trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) =
          ∑ c, trace (Kraus.evalWord (fun q ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) w) :=
  hasPairs_aux Inv R hran hker hirr _ rfl A B hInv

end Reduction

/-- **Reduction of two alternating tensors to irreducible pairs.** For tensors
`A^i : ℂ^n → ℂ^m` and `B^j : ℂ^m → ℂ^n` there are finitely many pairs of compressions
`A_χ^i = P_χ A^i Q'_χ` and `B_χ^j = Q_χ B^j P'_χ`, with `P_χ P'_χ = 1`, `Q_χ Q'_χ = 1` and positive
bond dimensions, such that the families `A_χB_χ` and `B_χA_χ` have no nontrivial invariant
subspace, and every word of positive length of the letters `A^iB^j` has the trace of the sum of
the corresponding words of the `A_χ^iB_χ^j`; that is, `ψ^N_{AB} = Σ_χ ψ^N_{A_χB_χ}` for every
`N ≥ 1`.

This is the first step of the proof of `prop:RedToNormal`, before blocking and rescaling; with
the local fix of the module docstring.

Source: arXiv:1708.00362v2, Proposition `prop:RedToNormal` (line 1161), proof at lines
2229–2258. -/
theorem exists_irreducible_pairs {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ)
    (B : κ → Matrix (Fin n) (Fin m) ℂ) :
    ∃ (χ : Type) (_ : Fintype χ) (d₁ d₂ : χ → ℕ) (P : ∀ c, Matrix (Fin (d₁ c)) (Fin m) ℂ)
      (P' : ∀ c, Matrix (Fin m) (Fin (d₁ c)) ℂ) (Q : ∀ c, Matrix (Fin (d₂ c)) (Fin n) ℂ)
      (Q' : ∀ c, Matrix (Fin n) (Fin (d₂ c)) ℂ),
      (∀ c, P c * P' c = 1 ∧ Q c * Q' c = 1 ∧ 0 < d₁ c ∧ 0 < d₂ c ∧
        IsIrreducibleAction (fun q : α × κ ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) ∧
        IsIrreducibleAction (fun q : κ × α ↦ Q c * B q.1 * P' c * (P c * A q.2 * Q' c))) ∧
      ∀ w : List (α × κ), w ≠ [] →
        trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) =
          ∑ c, trace (Kraus.evalWord (fun q ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) w) :=
  exists_pairs_of_reduction (fun _ _ ↦ True)
    (fun _ _ A B ↦ IsIrreducibleAction (fun q : α × κ ↦ A q.1 * B q.2) ∧
      IsIrreducibleAction (fun q : κ × α ↦ B q.1 * A q.2))
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ hAB hBA ↦ Or.inl ⟨hAB, hBA⟩) A B trivial

end LGT.MPS
