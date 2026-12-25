/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GaugeTensorBlocks

/-!
# Elementary blocks of the matter tensor

A matter tensor `A` with components `A^i` (matrices `D₁ × D₂`) transforms under the gauge group
as `Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)` (`eq:AGroupTrans`, Theorem
`thm:VirtualGroupTrans`). Read as the matrix `𝒜_{i,(α,β)} = A^i_{αβ}` with the physical index
as row and the pair of virtual indices as column, this is the intertwining relation

* `𝓒(g) 𝒜 = 𝒜 (X^∨(g) ⊗ Y(g))`, with `X^∨(g) = (X(g)⁻¹)ᵀ` the contragredient,

so `𝒜` is an intertwiner from `X^∨ ⊗ Y` to `𝓒` (the vector-operator relation `eq:VecOpDef`,
which the source reaches by complex conjugation). The generalized Wigner–Eckart theorem
`thm:GenWigEck` describes such intertwiners for irreducible `𝓒 = D^{J₀}`: decompose
`X^∨ ⊗ Y` into irreducibles by a change of basis `U`, the Clebsch–Gordan map with entries
`U_{(J,M),(m,n)} = ⟨J, M | j̄, m; l, n⟩`; the blocks equal to `D^{J₀}` are indexed by `𝔍₀`, the
others are irreducible and inequivalent to `D^{J₀}`. Then the intertwiners are exactly

* `𝒜_{M,(m,n)} = Σ_{J ∈ 𝔍₀} α_J ⟨J, M | j̄, m; l, n⟩`,

which is Proposition `lem:WigEckClassA` for an elementary block (`def:ElementaryAblock`).

The Wigner–Eckart theorem is proved here in matrix form for families indexed by any type
(`Matrix.IsIrreducibleAction.intertwines_iff_exists_eq_sum`): it is Schur's lemma applied to
each block of the decomposition. Neither the group structure, nor unitarity, nor the multipliers
are used; the change of basis `U` need only be invertible, so "Clebsch–Gordan coefficients" may
be the entries of any decomposition of `X^∨ ⊗ Y` into blocks of this form. When `𝔍₀` is empty,
that is, when `D^{J₀}` does not occur in `X^∨ ⊗ Y`, the block vanishes. The statements hold
for every decomposition supplied. Its existence (complete reducibility of `X^∨ ⊗ Y`), which the
source takes from the literature, is proved for compact groups and continuous representations
(finite groups with the discrete topology) in `LGTLean.States.CompleteReducibility`, which states
the proposition without it.

The first section mentions no gauge theory; like the Schur section of
`LGTLean.States.GaugeTensorBlocks`, it belongs in QICLean next to `Matrix.IsIrreducibleAction`
and moves there with the next QICLean pin.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `def:VecOp` (line 547),
`thm:GenWigEck` (line 560), `rem:uniqueCoice` (line 583), `eq:AGroupTrans` (line 1146),
Definition `def:ElementaryAblock` (line 1191) and Proposition `lem:WigEckClassA` (line 1200,
proof at lines 2320–2336).

**Local fix (multiplier of `Y`, contragredient, decomposition data):** the statement at
line 1203 takes `Y(g) = D^l_{γ⁻¹}(g)`; by Theorem `thm:VirtualGroupTrans` (line 1125) `Y` has the
multiplier `γ` of `X` (compare lines 579 and 1000), and only then does `\overline{X} ⊗ Y` have
the trivial multiplier of `𝓒`. The proof at line 2333 writes `D^j = D^{J₀}` for
`D^J = D^{J₀}`. The formal statements carry no multipliers, so neither misprint enters them.
The source decomposes `\overline{X} ⊗ Y`; here the contragredient `X^∨ = (X⁻¹)ᵀ` is decomposed,
which is `\overline{X}` for unitary `X`
(`LGT.MPS.mem_elementaryABlocks_iff_exists_eq_sum_of_unitary`).
The source's convention of one representative in each class (`rem:uniqueCoice`) is the
hypothesis that every block of the decomposition is `D^{J₀}` itself or irreducible and not
equivalent to it (by an invertible intertwiner, as in
`LGT.MPS.eq_zero_or_equiv_of_elementaryBlock`).
Irreducibility of `X` and `Y` is not used. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

## Main definitions

* `Matrix.IsotypicDecomposition` — a decomposition of a family of matrices into copies of one
  irreducible family and irreducible families not equivalent to it.
* `LGT.MPS.elementaryABlocks` — the space of solutions of `eq:AGroupTrans`.
* `LGT.MPS.HasClebschGordanForm` — the conclusion of Proposition `lem:WigEckClassA`; it is proved
  from complete reducibility in `LGTLean.States.CompleteReducibility`.

## Main results

* `Matrix.IsIrreducibleAction.intertwines_iff_exists_eq_sum` — the Wigner–Eckart theorem
  `thm:GenWigEck` in matrix form; `Matrix.IsotypicDecomposition.eq_of_forall_sum_mul_eq` — its
  coefficients are unique.
* `LGT.MPS.vectorOperator_eq_zero_of_multiplier_ne`, `LGT.MPS.vectorOperator_iff_exists_eq_sum` —
  `thm:GenWigEck` for vector operators, both parts, as printed.
* `LGT.MPS.sum_smul_eq_mul_mul_iff` — the transformation law `eq:AGroupTrans` as an
  intertwining relation of `𝒜`.
* `LGT.MPS.mem_elementaryABlocks_iff_exists_eq_sum` — Proposition `lem:WigEckClassA` with the
  contragredient, as an equivalence; `LGT.MPS.finrank_elementaryABlocks` — the dimension of the
  space of solutions is the multiplicity of `D^{J₀}`.
* `LGT.MPS.mem_elementaryABlocks_iff_exists_eq_sum_of_unitary` — Proposition `lem:WigEckClassA`
  with `\overline{X}` for unitary `X`.
-/

open Matrix
open scoped Kronecker

/-! ### The Wigner–Eckart theorem in matrix form -/

namespace Matrix

variable {G ι : Type*} {d : ℕ}

/-- **A decomposition into copies of `Θ` and other irreducible blocks.** An invertible `U` brings
the family `ρ` to the block form `U ρ(g) U⁻¹ = (⊕_{J ∈ 𝔍₀} Θ(g)) ⊕ (⊕_{J ∈ 𝔍₁} D^J(g))`, with every
`D^J` irreducible and not equivalent to `Θ`. For `ρ = D^{j̄} ⊗ D^l` and `Θ = D^{J₀}` the rows
`U_{(M,J),x}` are the Clebsch–Gordan coefficients. Source: arXiv:1708.00362v2, `thm:GenWigEck`
(line 560), with the convention `rem:uniqueCoice` (line 583) of one representative in each
class. -/
structure IsotypicDecomposition [Fintype ι] [DecidableEq ι] (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (ρ : G → Matrix ι ι ℂ) (𝔍₀ 𝔍₁ : Type*) [Fintype 𝔍₀] [DecidableEq 𝔍₀] [Fintype 𝔍₁]
    [DecidableEq 𝔍₁] where
  /-- The dimension of `D^J`. -/
  n : 𝔍₁ → ℕ
  /-- The blocks not equivalent to `Θ`. -/
  D : ∀ J, G → Matrix (Fin (n J)) (Fin (n J)) ℂ
  /-- The change of basis. -/
  U : Matrix ((Fin d × 𝔍₀) ⊕ (Σ J, Fin (n J))) ι ℂ
  /-- The inverse of `U`. -/
  V : Matrix ι ((Fin d × 𝔍₀) ⊕ (Σ J, Fin (n J))) ℂ
  irreducible : ∀ J, IsIrreducibleAction (D J)
  not_equivalent : ∀ J, ¬ IsEquivalentAction Θ (D J)
  U_mul_V : U * V = 1
  V_mul_U : V * U = 1
  mul_eq : ∀ g, U * ρ g =
    fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) * U

variable [Fintype ι] [DecidableEq ι] {𝔍₀ 𝔍₁ : Type*} [Fintype 𝔍₀] [DecidableEq 𝔍₀] [Fintype 𝔍₁]
  [DecidableEq 𝔍₁] {Θ : G → Matrix (Fin d) (Fin d) ℂ} {ρ : G → Matrix ι ι ℂ}

/-- **The generalized Wigner–Eckart theorem, matrix form.** Let `Θ` be an irreducible family
on `ℂ^d`, and let `U` decompose the family `ρ` into copies of `Θ` indexed by `𝔍₀` and other
irreducible blocks. Then the intertwiners `Θ(g) T = T ρ(g)` are exactly the matrices
`T_{M,x} = Σ_{J ∈ 𝔍₀} c_J U_{(M,J),x}`. Schur's lemma applied to each block of `T U⁻¹`: a block
`J ∈ 𝔍₀` commutes with `Θ`, so it is a scalar, and a block `J ∈ 𝔍₁` vanishes. Source:
arXiv:1708.00362v2, `thm:GenWigEck` (line 560, `eq:WignerEckartVectorOP`), with the rows
`U_{(M,J),x}` in place of the Clebsch–Gordan coefficients; for families indexed by any type. -/
theorem IsIrreducibleAction.intertwines_iff_exists_eq_sum (hΘ : IsIrreducibleAction Θ)
    (E : IsotypicDecomposition Θ ρ 𝔍₀ 𝔍₁) {T : Matrix (Fin d) ι ℂ} :
    (∀ g, Θ g * T = T * ρ g) ↔
      ∃ c : 𝔍₀ → ℂ, ∀ M x, T M x = ∑ J, c J * E.U (Sum.inl (M, J)) x := by
  obtain ⟨n, D, U, V, hD, hne, hUV, hVU, hU⟩ := E
  constructor
  · intro hT
    set S := T * V with hS
    have hblock : ∀ g, Θ g * S =
        S * fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) := by
      intro g
      calc Θ g * S = T * ρ g * V := by rw [hS, ← Matrix.mul_assoc, hT]
        _ = T * (V * U) * ρ g * V := by rw [hVU, Matrix.mul_one]
        _ = S * (U * ρ g) * V := by simp only [hS, Matrix.mul_assoc]
        _ = S * fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) := by
          rw [hU]
          simp only [hS, Matrix.mul_assoc, hUV, Matrix.mul_one]
    have h₀ : ∀ J, ∃ c : ℂ, Matrix.of (fun M M' ↦ S M (Sum.inl (M', J))) = c • 1 := by
      intro J
      refine hΘ.exists_eq_smul_one fun g ↦ ?_
      ext M M'
      have h := congrFun (congrFun (hblock g) M) (Sum.inl (M', J))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, blockDiagonal_apply,
        eq_comm] using h
    have h₁ : ∀ J, Matrix.of (fun M μ ↦ S M (Sum.inr ⟨J, μ⟩)) = 0 := by
      intro J
      refine ((hD J).eq_zero_or_exists_inverse hΘ fun g ↦ ?_).resolve_right fun ⟨Q, hPQ, hQP⟩ ↦
        hne J ⟨_, Q, hPQ, hQP, fun g ↦ ?_⟩
      all_goals
        ext M μ
        have h := congrFun (congrFun (hblock g) M) (Sum.inr ⟨J, μ⟩)
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma,
          blockDiagonal'_apply] using h
    choose c hc using h₀
    refine ⟨c, fun M x ↦ ?_⟩
    have hTS : T = S * U := by rw [hS, Matrix.mul_assoc, hVU, Matrix.mul_one]
    have hc' : ∀ M M' J, S M (Sum.inl (M', J)) = if M = M' then c J else 0 := fun M M' J ↦ by
      simpa [Matrix.one_apply] using congrFun (congrFun (hc J) M) M'
    have h₁' : ∀ J μ, S M (Sum.inr ⟨J, μ⟩) = 0 := fun J μ ↦ by
      simpa using congrFun (congrFun (h₁ J) M) μ
    rw [hTS, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
    simp [hc', h₁']
  · rintro ⟨c, hc⟩ g
    let E : Matrix (Fin d) ((Fin d × 𝔍₀) ⊕ (Σ J, Fin (n J))) ℂ :=
      Matrix.of fun M y ↦ Sum.elim (fun p ↦ if M = p.1 then c p.2 else 0) (fun _ ↦ 0) y
    have hTE : T = E * U := by
      ext M x
      rw [hc, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [E]
    have hE : E * fromBlocks (blockDiagonal fun _ ↦ Θ g) 0 0 (blockDiagonal' fun J ↦ D J g) =
        Θ g * E := by
      ext M (⟨M', J⟩ | ⟨J, μ⟩)
      · simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, blockDiagonal_apply,
          mul_comm]
      · simp [E, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hTE, ← Matrix.mul_assoc, Matrix.mul_assoc E U, hU, ← Matrix.mul_assoc E, hE]

/-- **The coefficients of the Wigner–Eckart theorem are unique.** For `d > 0`, the constants `c_J`
are determined by the matrix `T_{M,x} = Σ_J c_J U_{(M,J),x}`: pair the row `M` with the column
`(M, J)` of `U⁻¹`. -/
theorem IsotypicDecomposition.eq_of_forall_sum_mul_eq [NeZero d]
    (E : IsotypicDecomposition Θ ρ 𝔍₀ 𝔍₁) {c c' : 𝔍₀ → ℂ}
    (h : ∀ M x, ∑ J, c J * E.U (.inl (M, J)) x = ∑ J, c' J * E.U (.inl (M, J)) x) : c = c' := by
  funext J₀
  have key : ∀ c : 𝔍₀ → ℂ,
      ∑ x, (∑ J, c J * E.U (.inl (0, J)) x) * E.V x (.inl (0, J₀)) = c J₀ := fun c ↦ by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, E.U_mul_V, Matrix.one_apply]
    simp
  rw [← key c, ← key c']
  simp only [h]

end Matrix

/-! ### Elementary blocks of the matter tensor -/

namespace LGT

namespace MPS

section VectorOperator

variable {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]

/-- **The transformation law of the matter tensor as an intertwining relation.** For the matrix
`𝒜_{i,(a,b)} = A^i_{ab}`, the relations `Σ_{i'} Θ_{ii'} A^{i'} = W A^i Y` for all `i` are the
single relation `Θ 𝒜 = 𝒜 (Wᵀ ⊗ Y)`. With `W = X(g)⁻¹` this is `eq:AGroupTrans` as the statement
that `𝒜` intertwines `X^∨ ⊗ Y` with `𝓒`, the vector-operator relation `eq:VecOpDef`. Source:
arXiv:1708.00362v2, `def:VecOp` (line 547) and the proof of `lem:WigEckClassA`
(lines 2320–2331), where the same relation is reached for `\overline{A}` by complex
conjugation. -/
theorem sum_smul_eq_mul_mul_iff {Θ : Matrix α α ℂ} {W : Matrix β₁ β₁ ℂ} {Y : Matrix β₂ β₂ ℂ}
    {A : α → Matrix β₁ β₂ ℂ} :
    (∀ i, ∑ i', Θ i i' • A i' = W * A i * Y) ↔
      Θ * Matrix.of (fun i (p : β₁ × β₂) ↦ A i p.1 p.2) =
        Matrix.of (fun i (p : β₁ × β₂) ↦ A i p.1 p.2) * (Wᵀ ⊗ₖ Y) := by
  have h₁ : ∀ i a b, (Θ * Matrix.of (fun i (p : β₁ × β₂) ↦ A i p.1 p.2)) i (a, b) =
      (∑ i', Θ i i' • A i') a b := fun i a b ↦ by
    simp [Matrix.mul_apply, Matrix.sum_apply]
  have h₂ : ∀ i a b, (Matrix.of (fun i (p : β₁ × β₂) ↦ A i p.1 p.2) * (Wᵀ ⊗ₖ Y)) i (a, b) =
      (W * A i * Y) a b := fun i a b ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply, kroneckerMap_apply,
      transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro h
    ext i ⟨a, b⟩
    rw [h₁, h₂, h]
  · intro h i
    ext a b
    rw [← h₁, ← h₂, h]

end VectorOperator

section ElementaryABlock

variable {G 𝔍₀ 𝔍₁ : Type*} [Fintype 𝔍₀] [DecidableEq 𝔍₀] [Fintype 𝔍₁] [DecidableEq 𝔍₁]
  {d D₁ D₂ : ℕ} {Θ : G → Matrix (Fin d) (Fin d) ℂ} {X : G → GL (Fin D₁) ℂ}
  {Y : G → Matrix (Fin D₂) (Fin D₂) ℂ}

variable (Θ X Y) in
/-- **The elementary blocks of the matter tensor**: the space of the `A` with
`Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)` for all `g` and `i`, the solutions of `eq:AGroupTrans`.
Source: arXiv:1708.00362v2, `eq:AGroupTrans` (line 1146) and `def:ElementaryAblock`
(line 1191). -/
def elementaryABlocks : Submodule ℂ (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ) where
  carrier := {A | ∀ g i, ∑ i', Θ g i i' • A i' =
    (↑(X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * Y g}
  add_mem' hA hB g i := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA g i, hB g i, Matrix.mul_add,
      Matrix.add_mul]
  zero_mem' g i := by simp
  smul_mem' c A hA g i := by
    simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, hA g i, Matrix.mul_smul,
      Matrix.smul_mul]

theorem mem_elementaryABlocks {A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ} :
    A ∈ elementaryABlocks Θ X Y ↔ ∀ g i, ∑ i', Θ g i i' • A i' =
      (↑(X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * Y g :=
  Iff.rfl

/-- **Proposition `lem:WigEckClassA`.** Let `𝓒 = D^{J₀}` be irreducible, and let the invertible
`U` decompose `X^∨ ⊗ Y`, `X^∨(g) = (X(g)⁻¹)ᵀ`, into copies of `D^{J₀}` indexed by `𝔍₀` and
irreducible blocks `D^J`, `J ∈ 𝔍₁`, not equivalent to `D^{J₀}`. Then `A` satisfies
`Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)` (`eq:AGroupTrans`) if and only if
`A^M_{mn} = Σ_{J ∈ 𝔍₀} α_J U_{(M,J),(m,n)}` for some constants `α_J`; the entries
`U_{(M,J),(m,n)}` play the part of the Clebsch–Gordan coefficients `⟨J, M | j̄, m; l, n⟩`. The
multipliers and the irreducibility of `X` and `Y` are not used. Source: arXiv:1708.00362v2,
`def:ElementaryAblock` (line 1191) and `lem:WigEckClassA` (line 1200, proof at
lines 2320–2336), with `thm:GenWigEck` (line 560). -/
theorem mem_elementaryABlocks_iff_exists_eq_sum (hΘ : IsIrreducibleAction Θ)
    (E : IsotypicDecomposition Θ
      (fun g ↦ (↑(X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ Y g) 𝔍₀ 𝔍₁)
    {A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ} :
    A ∈ elementaryABlocks Θ X Y ↔
      ∃ c : 𝔍₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * E.U (Sum.inl (M, J)) (m, n) := by
  simp only [mem_elementaryABlocks, sum_smul_eq_mul_mul_iff]
  rw [hΘ.intertwines_iff_exists_eq_sum E]
  simp only [Prod.forall, of_apply]

/-- **Proposition `lem:WigEckClassA` as printed**, for unitary `X`: the decomposition is that of
`\overline{X} ⊗ Y`, and `A^M_{mn} = Σ_{J ∈ 𝔍₀} α_J U_{(M,J),(m,n)}`. Source: arXiv:1708.00362v2,
`lem:WigEckClassA` (line 1200, proof at lines 2320–2336); the representations of the source are
unitary (lines 459–463). -/
theorem mem_elementaryABlocks_iff_exists_eq_sum_of_unitary (hΘ : IsIrreducibleAction Θ)
    (hXu : ∀ g, (X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ unitaryGroup (Fin D₁) ℂ)
    (E : IsotypicDecomposition Θ
      (fun g ↦ (X g : Matrix (Fin D₁) (Fin D₁) ℂ).map (starRingEnd ℂ) ⊗ₖ Y g) 𝔍₀ 𝔍₁)
    {A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ} :
    A ∈ elementaryABlocks Θ X Y ↔
      ∃ c : 𝔍₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * E.U (Sum.inl (M, J)) (m, n) :=
  mem_elementaryABlocks_iff_exists_eq_sum hΘ
    { E with mul_eq := fun g ↦ by rw [inv_transpose_eq_map_conj (hXu g)]; exact E.mul_eq g }

/-- **The multiplicity in Proposition `lem:WigEckClassA`.** For `𝓒` of positive dimension the
solutions `A` of `eq:AGroupTrans` form a space of dimension `|𝔍₀|`, the multiplicity of `D^{J₀}`
in `X^∨ ⊗ Y`: the constants `α_J` are unique. Source: arXiv:1708.00362v2, `lem:WigEckClassA`
(line 1200), where the `α_J` are "arbitrary constants", one for each copy of `D^{J₀}`. -/
theorem finrank_elementaryABlocks [NeZero d] (hΘ : IsIrreducibleAction Θ)
    (E : IsotypicDecomposition Θ
      (fun g ↦ (↑(X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)ᵀ ⊗ₖ Y g) 𝔍₀ 𝔍₁) :
    Module.finrank ℂ (elementaryABlocks Θ X Y) = Fintype.card 𝔍₀ := by
  let L : (𝔍₀ → ℂ) →ₗ[ℂ] (Fin d → Matrix (Fin D₁) (Fin D₂) ℂ) :=
    { toFun := fun c M ↦ Matrix.of fun m n ↦ ∑ J, c J * E.U (.inl (M, J)) (m, n)
      map_add' := fun c c' ↦ by
        ext M m n
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext M m n
        simp [Finset.mul_sum, mul_assoc] }
  have hL : Function.Injective L := fun c c' h ↦ E.eq_of_forall_sum_mul_eq fun M x ↦ by
    simpa [L] using congrFun (congrFun (congrFun h M) x.1) x.2
  have hSL : elementaryABlocks Θ X Y = LinearMap.range L := by
    ext A
    rw [mem_elementaryABlocks_iff_exists_eq_sum hΘ E, LinearMap.mem_range]
    exact exists_congr fun c ↦ ⟨fun hc ↦ funext fun M ↦ Matrix.ext fun m n ↦ (hc M m n).symm,
      fun h M m n ↦ by rw [← h]; rfl⟩
  rw [hSL, LinearMap.finrank_range_of_inj hL, Module.finrank_fintype_fun_eq_card]

variable (Θ X Y) in
/-- **The conclusion of Proposition `lem:WigEckClassA`**, for a representation `ρ` that is
`X^∨ ⊗ Y`, `X^∨(g) = (X(g)⁻¹)ᵀ`, or, for unitary `X`, `\overline{X} ⊗ Y`. There is a
decomposition `U` of `ρ` into `k₀` copies of `𝓒 = D^{J₀}` and irreducible blocks `D^J` of positive
dimension not equivalent to `D^{J₀}`, and `A` satisfies
`Σ_{i'} 𝓒(g)_{ii'} A^{i'} = X(g)⁻¹ A^i Y(g)` (`eq:AGroupTrans`) if and only if
`A^M_{mn} = Σ_{J < k₀} α_J U_{(M,J),(m,n)}` for some constants `α_J`. When `𝓒` has positive
dimension the solutions `A` form a space whose dimension is the multiplicity `k₀` of `D^{J₀}` in
`ρ`, so the `α_J` are unique. Source: arXiv:1708.00362v2, `def:ElementaryAblock` (line 1191) and
`lem:WigEckClassA` (line 1200). -/
def HasClebschGordanForm (ρ : G → Matrix (Fin D₁ × Fin D₂) (Fin D₁ × Fin D₂) ℂ) : Prop :=
  ∃ (k₀ k₁ : ℕ) (E : IsotypicDecomposition Θ ρ (Fin k₀) (Fin k₁)), (∀ J, 0 < E.n J) ∧
    (∀ A, A ∈ elementaryABlocks Θ X Y ↔
      ∃ c : Fin k₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * E.U (.inl (M, J)) (m, n)) ∧
    (d ≠ 0 → Module.finrank ℂ (elementaryABlocks Θ X Y) = k₀)

end ElementaryABlock

/-! ### The Wigner–Eckart theorem for vector operators -/

section WignerEckart

variable {G : Type*} {d D₁ D₂ : ℕ} {A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ}

/-- **The Wigner–Eckart theorem, incompatible multipliers**: let `κ`, `π`, `η` be projective
representations with multipliers `γ`, `γ'`, `γ''`. If `γ γ'' ≠ γ'`, every vector operator
`Σ_{i'} κ(g)_{i'i} A^{i'} = π(g) A^i η(g)⁻¹` vanishes. Irreducibility is not used. Source:
arXiv:1708.00362v2, `thm:GenWigEck` (line 560), first part, with `def:VecOp` (line 547) for the
basis vectors `v`. -/
theorem vectorOperator_eq_zero_of_multiplier_ne [Mul G] {κ : G → Matrix (Fin d) (Fin d) ℂ}
    {π : G → GL (Fin D₁) ℂ} {η : G → GL (Fin D₂) ℂ} {γ γ' γ'' : G → G → ℂ}
    (hκ : ∀ g h, κ g * κ h = γ g h • κ (g * h))
    (hπ : ∀ g h, (π g * π h : Matrix (Fin D₁) (Fin D₁) ℂ) = γ' g h • ↑(π (g * h)))
    (hη : ∀ g h, (η g * η h : Matrix (Fin D₂) (Fin D₂) ℂ) = γ'' g h • ↑(η (g * h)))
    (hne : ∃ g h, γ g h * γ'' g h ≠ γ' g h)
    (hA : ∀ g i, ∑ i', κ g i' i • A i' =
      (π g : Matrix (Fin D₁) (Fin D₁) ℂ) * A i * (↑(η g)⁻¹ : Matrix (Fin D₂) (Fin D₂) ℂ))
    (i : Fin d) : A i = 0 := by
  obtain ⟨g, h, hgh⟩ := hne
  -- the law without inverses
  have hA' : ∀ g i, (∑ i', κ g i' i • A i') * (η g : Matrix (Fin D₂) (Fin D₂) ℂ) =
      (π g : Matrix (Fin D₁) (Fin D₁) ℂ) * A i := fun g i ↦ by
    rw [hA, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have h1 : (∑ i', (κ g * κ h) i' i • A i') * (η g * η h : Matrix (Fin D₂) (Fin D₂) ℂ) =
      (π g * π h : Matrix (Fin D₁) (Fin D₁) ℂ) * A i := by
    have : ∑ i', (κ g * κ h) i' i • A i' = ∑ k, κ h k i • ∑ i', κ g i' k • A i' := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    rw [this, ← Matrix.mul_assoc, Matrix.sum_mul]
    simp only [Matrix.smul_mul, hA']
    rw [Matrix.mul_assoc, ← hA' h i, ← Matrix.mul_assoc, Matrix.mul_sum]
    simp only [Matrix.mul_smul]
  rw [hκ, hπ, hη] at h1
  have h2 : ((γ g h * γ'' g h - γ' g h) • ((π (g * h) : Matrix (Fin D₁) (Fin D₁) ℂ) * A i)) =
      0 := by
    rw [sub_smul, sub_eq_zero, ← Matrix.smul_mul (γ' g h), ← h1, ← hA' (g * h) i]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.smul_mul,
      Matrix.mul_smul]
    rw [smul_comm]
  have h3 := (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hgh)
  calc A i = (↑(π (g * h))⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) *
        ((π (g * h) : Matrix (Fin D₁) (Fin D₁) ℂ) * A i) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = 0 := by rw [h3, Matrix.mul_zero]

variable {𝔍₀ 𝔍₁ : Type*} [Fintype 𝔍₀] [DecidableEq 𝔍₀] [Fintype 𝔍₁] [DecidableEq 𝔍₁]

/-- **The Wigner–Eckart theorem for vector operators**, as printed: let `κ = D^{J₀}` be irreducible
and unitary, `π` and `η` unitary, and let the invertible `E.U`, with entries
`U_{(M,J),(m,n)} = ⟨J, M | j, m; l̄, n⟩`, decompose `π ⊗ \overline{η}` into copies of `D^{J₀}`
indexed by `𝔍₀` and irreducible blocks not equivalent to it. Then `A` is a vector operator,
`Σ_{i'} κ(g)_{i'i} A^{i'} = π(g) A^i η(g)⁻¹`, if and only if
`A^M = Σ_J α_J Σ_{m,n} ⟨j, m; l̄, n | J, M⟩ |m⟩⟨n|`. Source: arXiv:1708.00362v2, `thm:GenWigEck`
(line 560, `eq:WignerEckartVectorOP`), second part; there `π` and `η` are irreducible, which is
not used. -/
theorem vectorOperator_iff_exists_eq_sum {κ : G → Matrix (Fin d) (Fin d) ℂ}
    (hκ : IsIrreducibleAction κ) (hκu : ∀ g, κ g ∈ unitaryGroup (Fin d) ℂ)
    {π : G → Matrix (Fin D₁) (Fin D₁) ℂ} (hπ : ∀ g, π g ∈ unitaryGroup (Fin D₁) ℂ)
    {η : G → Matrix (Fin D₂) (Fin D₂) ℂ} (hη : ∀ g, η g ∈ unitaryGroup (Fin D₂) ℂ)
    (E : IsotypicDecomposition κ (fun g ↦ π g ⊗ₖ (η g).map (starRingEnd ℂ)) 𝔍₀ 𝔍₁) :
    (∀ g i, ∑ i', κ g i' i • A i' = π g * A i * (η g)ᴴ) ↔
      ∃ c : 𝔍₀ → ℂ, ∀ M m n, A M m n = ∑ J, c J * star (E.U (Sum.inl (M, J)) (m, n)) := by
  let T : Matrix (Fin d) (Fin D₁ × Fin D₂) ℂ := Matrix.of fun i p ↦ star (A i p.1 p.2)
  have hT : T.map (starRingEnd ℂ) = Matrix.of fun i p ↦ A i p.1 p.2 := by
    ext i p
    simp [T]
  have key : ∀ g, (∀ i, ∑ i', (κ g)ᵀ i i' • A i' = π g * A i * (η g)ᴴ) ↔
      κ g * T = T * (π g ⊗ₖ (η g).map (starRingEnd ℂ)) := fun g ↦ by
    rw [sum_smul_eq_mul_mul_iff, ← hT]
    have hK : (π g ⊗ₖ (η g).map (starRingEnd ℂ)) ∈ unitaryGroup (Fin D₁ × Fin D₂) ℂ :=
      Matrix.kronecker_mem_unitary (hπ g) (Matrix.map_star_mem_unitaryGroup_iff.2 (hη g))
    have hconj : (κ g)ᵀ * T.map (starRingEnd ℂ) = ((κ g)ᴴ * T).map (starRingEnd ℂ) := by
      rw [Matrix.map_mul]
      congr 1
      ext i j
      simp
    have hconj' : T.map (starRingEnd ℂ) * ((π g)ᵀ ⊗ₖ (η g)ᴴ) =
        (T * (π g ⊗ₖ (η g).map (starRingEnd ℂ))ᴴ).map (starRingEnd ℂ) := by
      rw [Matrix.map_mul]
      congr 1
      ext i j
      simp
    rw [hconj, hconj', (Matrix.map_injective (starRingEnd ℂ).injective).eq_iff]
    generalize π g ⊗ₖ (η g).map (starRingEnd ℂ) = K at hK
    have hκ1 : κ g * (κ g)ᴴ = 1 := mem_unitaryGroup_iff.1 (hκu g)
    have hκ2 : (κ g)ᴴ * κ g = 1 := mem_unitaryGroup_iff'.1 (hκu g)
    have hK1 : K * Kᴴ = 1 := mem_unitaryGroup_iff.1 hK
    have hK2 : Kᴴ * K = 1 := mem_unitaryGroup_iff'.1 hK
    constructor <;> intro h
    · calc κ g * T = κ g * (T * Kᴴ) * K := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc T, hK2, Matrix.mul_one]
        _ = T * K := by rw [← h, ← Matrix.mul_assoc, hκ1, Matrix.one_mul]
    · calc (κ g)ᴴ * T = (κ g)ᴴ * (T * K) * Kᴴ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc T, hK1, Matrix.mul_one]
        _ = T * Kᴴ := by rw [← h, ← Matrix.mul_assoc, hκ2, Matrix.one_mul]
  refine (forall_congr' key).trans ((hκ.intertwines_iff_exists_eq_sum E).trans ?_)
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun J ↦ star (c J), fun M m n ↦ ?_⟩
    have h := congrArg star (hc M (m, n))
    simpa [T, mul_comm] using h
  · rintro ⟨c, hc⟩
    refine ⟨fun J ↦ star (c J), fun M x ↦ ?_⟩
    simp [T, hc]

end WignerEckart

end MPS

end LGT
