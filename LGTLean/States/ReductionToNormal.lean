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

The sections on block upper triangular families and on `LGT.MPS.exists_compression` mention no
gauge theory; they belong in QICLean next to `Kraus.evalWord_compress_of_left_absorb`, and move
with the next pin.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Proposition `prop:RedToNormal`
(line 1161, proof at lines 2229–2269).

## Main results

* `LGT.MPS.PairCompression`, `LGT.MPS.HasReduction` — a pair of compressions `(A_χ, B_χ)`, and the
  conclusion of the reduction, for a property `R` of the final pairs.
* `Kraus.trace_evalWord_eq_add_of_triangular` — the trace of a word of a block upper triangular
  family is the sum of the traces of the words of its two diagonal blocks.
* `LGT.MPS.exists_pairs_of_reduction` — the recursion, for a property inherited by
  compressions and a property of the final pairs.
* `LGT.MPS.exists_irreducible_pairs` — the reduction of two alternating tensors to pairs with
  `A_χB_χ` and `B_χA_χ` irreducible.
-/

open Matrix

/-! ### Block upper triangular families -/

section Triangular

variable {R : Type*} [Ring R] {l l' m n k₁ k₂ k₁' k₂' : Type*} [Fintype m] [Fintype n]
  [DecidableEq n] [Fintype k₂] [Fintype k₂'] {A : Matrix m n R} {B : Matrix n l' R}
  {E₁ : Matrix k₁ m R} {F₁ : Matrix l' k₁ R} {E₁' : Matrix k₁' m R} {F₁' : Matrix l' k₁' R}
  [Fintype l'] {E₂ : Matrix k₂ n R} {F₂ : Matrix n k₂ R} {E₂' : Matrix k₂' n R}
  {F₂' : Matrix n k₂' R}

/-- Inserting a decomposition of the identity between two factors. -/
theorem Matrix.mul_mul_mul_add_mul_mul_mul (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (E : Matrix k₁ m R)
    (F : Matrix l' k₁' R) :
    E * A * F₂ * (E₂ * B * F) + E * A * F₂' * (E₂' * B * F) = E * (A * B) * F := by
  calc _ = E * A * (F₂ * E₂ + F₂' * E₂') * B * F := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [hs₂]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- The first diagonal block of a product of block upper triangular matrices is the product of
the first diagonal blocks. -/
theorem Matrix.triangular_block_mul (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (hB : E₂' * B * F₁ = 0) :
    E₁ * A * F₂ * (E₂ * B * F₁) = E₁ * (A * B) * F₁ := by
  rw [← mul_mul_mul_add_mul_mul_mul hs₂, hB, Matrix.mul_zero, add_zero]

/-- The second diagonal block of a product of block upper triangular matrices is the product of
the second diagonal blocks. -/
theorem Matrix.triangular_block_mul' (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (hA : E₁' * A * F₂ = 0) :
    E₁' * A * F₂' * (E₂' * B * F₁') = E₁' * (A * B) * F₁' := by
  rw [← mul_mul_mul_add_mul_mul_mul hs₂, hA, Matrix.zero_mul, zero_add]

/-- The lower left block of a product of block upper triangular matrices vanishes. -/
theorem Matrix.triangular_lower_eq_zero (hs₂ : F₂ * E₂ + F₂' * E₂' = 1) (hA : E₁' * A * F₂ = 0)
    (hB : E₂' * B * F₁ = 0) : E₁' * (A * B) * F₁ = 0 := by
  rw [← mul_mul_mul_add_mul_mul_mul hs₂, hA, hB, Matrix.zero_mul, Matrix.mul_zero, add_zero]

end Triangular

/-- **The trace of a word of a block upper triangular family.** Let `E F = 1`, `E' F' = 1` and
`F E + F' E' = 1`, so that the columns of `F` and `F'` form a basis adapted to the range `S` of
`F` and a complement. If every letter maps `S` into itself, `E' M^i F = 0`, then the trace of every
word is the sum of the traces of the words of the diagonal blocks `E M^i F` and `E' M^i F'`.

Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2231–2240, with the local fix
of the module docstring. -/
theorem Kraus.trace_evalWord_eq_add_of_triangular {ι : Type*} {D k k' : ℕ}
    (M : ι → Matrix (Fin D) (Fin D) ℂ) {E : Matrix (Fin k) (Fin D) ℂ}
    {F : Matrix (Fin D) (Fin k) ℂ} {E' : Matrix (Fin k') (Fin D) ℂ} {F' : Matrix (Fin D) (Fin k') ℂ}
    (hEF : E * F = 1) (hEF' : E' * F' = 1) (hsum : F * E + F' * E' = 1)
    (hM : ∀ i, E' * M i * F = 0) (w : List ι) :
    trace (evalWord M w) =
      trace (evalWord (fun i ↦ E * M i * F) w) + trace (evalWord (fun i ↦ E' * M i * F') w) := by
  have key : evalWord (fun i ↦ E * M i * F) w = E * evalWord M w * F ∧
      evalWord (fun i ↦ E' * M i * F') w = E' * evalWord M w * F' ∧ E' * evalWord M w * F = 0 := by
    induction w with
    | nil =>
      refine ⟨by simp [hEF], by simp [hEF'], ?_⟩
      have h := congrArg (E' * · * F) hsum
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hEF] at h
      rw [← Matrix.mul_assoc E' F', hEF'] at h
      simpa using h
    | cons a w ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      simp only [evalWord_cons, h₁, h₂]
      exact ⟨triangular_block_mul hsum h₃, triangular_block_mul' hsum (hM a),
        triangular_lower_eq_zero hsum (hM a) h₃⟩
  rw [key.1, key.2.1, Matrix.mul_assoc E, Matrix.trace_mul_comm E, Matrix.mul_assoc E',
    Matrix.trace_mul_comm E', ← Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_add, hsum, Matrix.mul_one]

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

/-! ### Compressions of an alternating pair -/

variable {α κ : Type*}

/-- **A compression of an alternating pair** with bond dimensions `m` and `n` to positive bond
dimensions `d₁` and `d₂`: matrices with `P P' = 1` and `Q Q' = 1`, giving `A_χ^i = P A^i Q'` and
`B_χ^j = Q B^j P'`. Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2241–2258, with
the local fix of the module docstring. -/
structure PairCompression (m n : ℕ) where
  /-- The first bond dimension. -/
  d₁ : ℕ
  /-- The second bond dimension. -/
  d₂ : ℕ
  /-- The compression of the first bond space. -/
  P : Matrix (Fin d₁) (Fin m) ℂ
  /-- The inclusion into the first bond space. -/
  P' : Matrix (Fin m) (Fin d₁) ℂ
  /-- The compression of the second bond space. -/
  Q : Matrix (Fin d₂) (Fin n) ℂ
  /-- The inclusion into the second bond space. -/
  Q' : Matrix (Fin n) (Fin d₂) ℂ
  P_mul_P' : P * P' = 1
  Q_mul_Q' : Q * Q' = 1
  pos₁ : 0 < d₁
  pos₂ : 0 < d₂

namespace PairCompression

variable {m n : ℕ}

/-- The compressed tensor `A_χ^i = P A^i Q'`. -/
def left (c : PairCompression m n) (A : α → Matrix (Fin m) (Fin n) ℂ) :
    α → Matrix (Fin c.d₁) (Fin c.d₂) ℂ := fun i ↦ c.P * A i * c.Q'

/-- The compressed tensor `B_χ^j = Q B^j P'`. -/
def right (c : PairCompression m n) (B : κ → Matrix (Fin n) (Fin m) ℂ) :
    κ → Matrix (Fin c.d₂) (Fin c.d₁) ℂ := fun j ↦ c.Q * B j * c.P'

/-- A compression of a compression. -/
private def comp {k₁ k₂ : ℕ} {E₁ : Matrix (Fin k₁) (Fin m) ℂ} {F₁ : Matrix (Fin m) (Fin k₁) ℂ}
    {E₂ : Matrix (Fin k₂) (Fin n) ℂ} {F₂ : Matrix (Fin n) (Fin k₂) ℂ} (h₁ : E₁ * F₁ = 1)
    (h₂ : E₂ * F₂ = 1) (c : PairCompression k₁ k₂) : PairCompression m n where
  __ := c
  P := c.P * E₁
  P' := F₁ * c.P'
  Q := c.Q * E₂
  Q' := F₂ * c.Q'
  P_mul_P' := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₁, h₁, Matrix.one_mul, c.P_mul_P']
  Q_mul_Q' := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₂, h₂, Matrix.one_mul, c.Q_mul_Q']

section comp

variable {k₁ k₂ : ℕ} {E₁ : Matrix (Fin k₁) (Fin m) ℂ} {F₁ : Matrix (Fin m) (Fin k₁) ℂ}
  {E₂ : Matrix (Fin k₂) (Fin n) ℂ} {F₂ : Matrix (Fin n) (Fin k₂) ℂ} (h₁ : E₁ * F₁ = 1)
  (h₂ : E₂ * F₂ = 1) (c : PairCompression k₁ k₂)

private theorem comp_left (A : α → Matrix (Fin m) (Fin n) ℂ) :
    (c.comp h₁ h₂).left A = c.left fun i ↦ E₁ * A i * F₂ := funext fun i ↦ by
  change c.P * E₁ * A i * (F₂ * c.Q') = c.P * (E₁ * A i * F₂) * c.Q'
  simp only [Matrix.mul_assoc]

private theorem comp_right (B : κ → Matrix (Fin n) (Fin m) ℂ) :
    (c.comp h₁ h₂).right B = c.right fun j ↦ E₂ * B j * F₁ := funext fun j ↦ by
  change c.Q * E₂ * B j * (F₁ * c.P') = c.Q * (E₂ * B j * F₁) * c.P'
  simp only [Matrix.mul_assoc]

end comp

end PairCompression

/-- **The conclusion of the reduction** of the pair `(A, B)`, for a property `R` of pairs: finitely
many compressions `(A_χ, B_χ)` with `R (A_χ, B_χ)`, such that every word of positive length of the
letters `A^iB^j` has the trace of the sum of the corresponding words of the `A_χ^iB_χ^j`; that is,
`ψ^N_{AB} = Σ_χ ψ^N_{A_χB_χ}` for every `N ≥ 1`. Source: arXiv:1708.00362v2, proof of
`prop:RedToNormal`, lines 2229–2258. -/
def HasReduction
    (R : ∀ d₁ d₂ : ℕ, (α → Matrix (Fin d₁) (Fin d₂) ℂ) → (κ → Matrix (Fin d₂) (Fin d₁) ℂ) → Prop)
    {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∃ (χ : Type) (_ : Fintype χ) (c : χ → PairCompression m n),
    (∀ x, R (c x).d₁ (c x).d₂ ((c x).left A) ((c x).right B)) ∧
    ∀ w : List (α × κ), w ≠ [] → trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) =
      ∑ x, trace (Kraus.evalWord (fun q ↦ (c x).left A q.1 * (c x).right B q.2) w)

/-- The reductions of the two diagonal blocks of a triangular form combine to one of the pair. -/
private theorem hasReduction_of_split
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
    (H : HasReduction R (fun i ↦ E₁ * A i * F₂) (fun j ↦ E₂ * B j * F₁))
    (H' : HasReduction R (fun i ↦ E₁' * A i * F₂') (fun j ↦ E₂' * B j * F₁')) :
    HasReduction R A B := by
  obtain ⟨χ, _, c, hc, hw⟩ := H
  obtain ⟨χ', _, c', hc', hw'⟩ := H'
  refine ⟨χ ⊕ χ', inferInstance, Sum.elim (fun x ↦ (c x).comp h₁ h₂) fun x ↦ (c' x).comp h₁' h₂',
    ?_, fun w hw₀ ↦ ?_⟩
  · rintro (x | x)
    · change R _ _ (((c x).comp h₁ h₂).left A) (((c x).comp h₁ h₂).right B)
      rw [PairCompression.comp_left, PairCompression.comp_right]
      exact hc x
    · change R _ _ (((c' x).comp h₁' h₂').left A) (((c' x).comp h₁' h₂').right B)
      rw [PairCompression.comp_left, PairCompression.comp_right]
      exact hc' x
  · have hM : ∀ q : α × κ, E₁' * (A q.1 * B q.2) * F₁ = 0 := fun q ↦
      triangular_lower_eq_zero hs₂ (hA q.1) (hB q.2)
    rw [Fintype.sum_sum_type, Kraus.trace_evalWord_eq_add_of_triangular _ h₁ h₁' hs₁ hM]
    simp only [Sum.elim_inl, Sum.elim_inr, PairCompression.comp_left, PairCompression.comp_right]
    have h := congrArg₂ (· + ·) (hw w hw₀) (hw' w hw₀)
    simp only [triangular_block_mul hs₂ (hB _), triangular_block_mul' hs₂ (hA _)] at h
    exact h

/-! ### The reduction -/

/-- If `AB` has a nontrivial invariant subspace `S`, then with `T = Σ_j B^j S` every `A^i` maps
`T` into `S` and every `B^j` maps `S` into `T`. -/
private theorem exists_invariant_pair {m n : ℕ} {A : α → Matrix (Fin m) (Fin n) ℂ}
    {B : κ → Matrix (Fin n) (Fin m) ℂ}
    (h : ¬ IsIrreducibleAction fun q : α × κ ↦ A q.1 * B q.2) :
    ∃ (S : Submodule ℂ (Fin m → ℂ)) (T : Submodule ℂ (Fin n → ℂ)), S ≠ ⊥ ∧ S ≠ ⊤ ∧
      (∀ i, ∀ v ∈ T, A i *ᵥ v ∈ S) ∧ ∀ j, ∀ v ∈ S, B j *ᵥ v ∈ T := by
  unfold IsIrreducibleAction at h
  push Not at h
  obtain ⟨S, hS, hS₀, hS₁⟩ := h
  have hle : ∀ i, (⨆ j, S.map (B j).mulVecLin) ≤ S.comap (A i).mulVecLin := fun i ↦
    iSup_le fun j ↦ Submodule.map_le_iff_le_comap.2 fun u hu ↦ by
      simpa [Matrix.mulVec_mulVec] using hS (i, j) u hu
  exact ⟨S, ⨆ j, S.map (B j).mulVecLin, hS₀, hS₁, fun i v hv ↦ hle i hv,
    fun j v hv ↦ Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hv)⟩

/-- **The reduction to irreducible pairs, for a property of the pairs.** Let `Inv` be a property
of square families inherited by compressions onto an invariant range and onto an invariant
kernel, and let `R` be a property of pairs `(A, B)` that holds, whenever `Inv (AB)` holds and both
`AB` and `BA` are irreducible on positive bond dimensions, unless all words of positive length of
`AB` are traceless. Then, if `Inv (AB)` holds, `(A, B)` reduces to finitely many compressions with
the property `R`.

This is the recursion of the source's proof of `prop:RedToNormal`, with the local fix of the
module docstring. Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2229–2258. -/
theorem exists_pairs_of_reduction
    (Inv : ∀ d : ℕ, (α × κ → Matrix (Fin d) (Fin d) ℂ) → Prop)
    (R : ∀ d₁ d₂ : ℕ, (α → Matrix (Fin d₁) (Fin d₂) ℂ) → (κ → Matrix (Fin d₂) (Fin d₁) ℂ) → Prop)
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
    (hInv : Inv m fun q ↦ A q.1 * B q.2) : HasReduction R A B := by
  induction hN : m + n using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  subst hN
  have split : ∀ (S : Submodule ℂ (Fin m → ℂ)) (T : Submodule ℂ (Fin n → ℂ)),
      (∀ i, ∀ v ∈ T, A i *ᵥ v ∈ S) → (∀ j, ∀ v ∈ S, B j *ᵥ v ∈ T) →
      (S ≠ ⊥ ∧ S ≠ ⊤ ∨ T ≠ ⊥ ∧ T ≠ ⊤) → HasReduction R A B := by
    intro S T hA hB hST
    have hfin : ∀ {l : ℕ} (U : Submodule ℂ (Fin l → ℂ)), Module.finrank ℂ U ≤ l ∧
        (U ≠ ⊥ ∧ U ≠ ⊤ → 0 < Module.finrank ℂ U ∧ Module.finrank ℂ U < l) := fun U ↦
      ⟨by simpa using U.finrank_le, fun hU ↦ ⟨Nat.pos_of_ne_zero fun h ↦
        hU.1 (Submodule.finrank_eq_zero.1 h), by simpa using Submodule.finrank_lt hU.2⟩⟩
    have hdim : 0 < Module.finrank ℂ S + Module.finrank ℂ T ∧
        Module.finrank ℂ S + Module.finrank ℂ T < m + n := by
      have h₁ := hfin S
      have h₂ := hfin T
      rcases hST with h | h
      · have := h₁.2 h; omega
      · have := h₂.2 h; omega
    obtain ⟨k₁, k₁', E₁, F₁, E₁', F₁', rfl, hk₁, h₁, h₁', hs₁, hF₁, hE₁'⟩ :=
      exists_compression S
    obtain ⟨k₂, k₂', E₂, F₂, E₂', F₂', rfl, hk₂, h₂, h₂', hs₂, hF₂, hE₂'⟩ :=
      exists_compression T
    have hA' : ∀ i, E₁' * A i * F₂ = 0 := fun i ↦ Matrix.ext_of_mulVec_single fun x ↦ by
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hE₁' _ (hA i _ (hF₂ _))
    have hB' : ∀ j, E₂' * B j * F₁ = 0 := fun j ↦ Matrix.ext_of_mulVec_single fun x ↦ by
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hE₂' _ (hB j _ (hF₁ _))
    have hM : ∀ q : α × κ, E₁' * (A q.1 * B q.2) * F₁ = 0 := fun q ↦
      triangular_lower_eq_zero hs₂ (hA' q.1) (hB' q.2)
    refine hasReduction_of_split h₁ h₁' hs₁ h₂ h₂' hs₂ hA' hB' (ih _ (by omega) _ _ ?_ rfl)
      (ih _ (by omega) _ _ ?_ rfl)
    · simp only [triangular_block_mul hs₂ (hB' _)]
      refine hran _ _ _ _ _ h₁ (fun q ↦ ?_) hInv
      rw [eq_sub_of_add_eq hs₁, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc F₁' E₁', Matrix.mul_assoc F₁' (E₁' * _) F₁, hM, Matrix.mul_zero, sub_zero]
    · simp only [triangular_block_mul' hs₂ (hA' _)]
      refine hker _ _ _ _ _ h₁' (fun q ↦ ?_) hInv
      rw [Matrix.mul_assoc _ F₁', eq_sub_of_add_eq' hs₁, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc _ F₁, hM, Matrix.zero_mul, sub_zero]
  have hempty : (∀ w : List (α × κ), w ≠ [] →
      trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) = 0) → HasReduction R A B := fun h ↦
    ⟨Empty, inferInstance, Empty.elim, fun x ↦ x.elim, fun w hw ↦ by simp [h w hw]⟩
  by_cases h0 : m = 0 ∨ n = 0
  · refine hempty fun w hw ↦ ?_
    obtain ⟨q, w, rfl⟩ := List.exists_cons_of_ne_nil hw
    rcases h0 with rfl | rfl
    · simp [Matrix.trace]
    · simp
  push Not at h0
  obtain ⟨hm, hn⟩ := And.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero h0
  by_cases hAB : IsIrreducibleAction fun q : α × κ ↦ A q.1 * B q.2
  · by_cases hBA : IsIrreducibleAction fun q : κ × α ↦ B q.1 * A q.2
    · refine (hirr m n A B hm hn hInv hAB hBA).elim (fun hR ↦ ?_) hempty
      have hA : (fun i ↦ (1 : Matrix _ _ ℂ) * A i * (1 : Matrix _ _ ℂ)) = A :=
        funext fun i ↦ by simp
      have hB : (fun j ↦ (1 : Matrix _ _ ℂ) * B j * (1 : Matrix _ _ ℂ)) = B :=
        funext fun j ↦ by simp
      refine ⟨Unit, inferInstance, fun _ ↦ ⟨m, n, 1, 1, 1, 1, Matrix.mul_one 1, Matrix.mul_one 1,
        hm, hn⟩, fun _ ↦ ?_, fun w _ ↦ by simp [PairCompression.left, PairCompression.right]⟩
      change R m n (fun i ↦ 1 * A i * 1) fun j ↦ 1 * B j * 1
      rwa [hA, hB]
    · obtain ⟨T, S, hT₀, hT₁, hB, hA⟩ := exists_invariant_pair hBA
      exact split S T hA hB (.inr ⟨hT₀, hT₁⟩)
  · obtain ⟨S, T, hS₀, hS₁, hA, hB⟩ := exists_invariant_pair hAB
    exact split S T hA hB (.inl ⟨hS₀, hS₁⟩)

/-- **Reduction of two alternating tensors to irreducible pairs.** For tensors
`A^i : ℂ^n → ℂ^m` and `B^j : ℂ^m → ℂ^n` there are finitely many pairs of compressions
`A_χ^i = P_χ A^i Q'_χ` and `B_χ^j = Q_χ B^j P'_χ`, with `P_χ P'_χ = 1`, `Q_χ Q'_χ = 1` and positive
bond dimensions, such that the families `A_χB_χ` and `B_χA_χ` have no nontrivial invariant
subspace, and `ψ^N_{AB} = Σ_χ ψ^N_{A_χB_χ}` for every `N ≥ 1`.

This is the first step of the proof of `prop:RedToNormal`, before blocking and rescaling; with
the local fix of the module docstring.

Source: arXiv:1708.00362v2, Proposition `prop:RedToNormal` (line 1161), proof at lines
2229–2258. -/
theorem exists_irreducible_pairs {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ)
    (B : κ → Matrix (Fin n) (Fin m) ℂ) :
    HasReduction (fun _ _ A B ↦ IsIrreducibleAction (fun q : α × κ ↦ A q.1 * B q.2) ∧
      IsIrreducibleAction (fun q : κ × α ↦ B q.1 * A q.2)) A B :=
  exists_pairs_of_reduction (fun _ _ ↦ True) _ (fun _ _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ hAB hBA ↦ Or.inl ⟨hAB, hBA⟩) A B trivial

end LGT.MPS
