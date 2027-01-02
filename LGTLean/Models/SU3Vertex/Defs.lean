/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialFock
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The loop-string-hadron states of a trivalent `SU(3)` vertex

Each of the three legs `I` of the vertex carries a triplet of bosons `a(I)` and an antitriplet
`b(I)`. The Fock space is the space of polynomials in the `18` creation operators, with the
inner product of `LGTLean/Net/PolynomialFock.lean`. The two species are indexed by `Bool`:
`false` is `a` and `true` is `b`, so that conjugation exchanges `s` and `!s`.

The irreducible Schwinger bosons are, with `P`, `Q` the numbers of `a` and `b` bosons of the leg,

  `A†_c = a†_c - (P + Q + 1)⁻¹ (a†·b†) b_c`,   `B†_c = b†_c - (P + Q + 1)⁻¹ (a†·b†) a_c`,

and `A_c`, `B_c` are their adjoints. The gauge-invariant operators are `L†_{IJ} = A†(I)·B†(J)`,
`T_A† = ε A†(0) A†(1) A†(2)` and `T_B† = ε B†(0) B†(1) B†(2)`; the naive loop-string-hadron kets are
the products of the `L†_{IJ}`, `I ≠ J`, and of the powers of one of `T_A†`, `T_B†`, applied to
the vacuum. The legs `1, 2, 3` of the source are `0, 1, 2` here.

Source: Kadam, Naskar, Raychowdhury and Stryker, arXiv:2407.19181v2, equations `eq: Adagg-def` and
`eq: Bdagg-def` (the irreducible Schwinger bosons), `eq: su3singlets`, `eq:naive basis kets` and
`eq:PQ from llllllt` (the kets and their labels), and lines 832–836 (the operator `C_T`).

## Main definitions

* `LGT.SU3Vertex.create`, `LGT.SU3Vertex.annihilate` — the irreducible Schwinger bosons.
* `LGT.SU3Vertex.linkCreate` — `L†_{IJ}`.
* `LGT.SU3Vertex.tripleCreate`, `LGT.SU3Vertex.tripleAnnihilate` — `T_A†`, `T_B†` and
  `T_A`, `T_B`.
* `LGT.SU3Vertex.ket`, `LGT.SU3Vertex.label`, `LGT.SU3Vertex.sector` — the naive kets, their
  labels `(p_I, q_I)`, and the span of the kets with given labels.
* `LGT.SU3Vertex.seventhCasimir` — `C_T = (T_A T_B)† T_A T_B`.
-/

open MvPolynomial

noncomputable section

namespace LGT

namespace SU3Vertex

/-- The modes `(s, I, c)`: species `s` (`false` for `a`, `true` for `b`), leg `I`, colour `c`. -/
abbrev Mode : Type := Bool × Fin 3 × Fin 3

/-- The Fock space of the vertex: complex polynomials in the `18` creation operators `X (s, I, c)`.
The vacuum is the constant polynomial `1`. -/
abbrev Fock : Type := MvPolynomial Mode ℂ

/-- The number `P + Q` of bosons of the leg `I` in a monomial. -/
def legNumber (I : Fin 3) (α : Mode →₀ ℕ) : ℕ := ∑ s : Bool, ∑ c, α (s, I, c)

/-- The operator `(P + Q + n)⁻¹` of the leg `I`: it multiplies a monomial with `P + Q` bosons on the
leg `I` by `(P + Q + n)⁻¹` (by zero if `P + Q + n = 0`). -/
def legScale (I : Fin 3) (n : ℕ) : Fock →ₗ[ℂ] Fock :=
  (basisMonomials Mode ℂ).constr ℂ fun α ↦ monomial α ((legNumber I α + n : ℂ)⁻¹)

/-- The pairing `∑_c a†_c(I) b†_c(J)`, with `a` the species `s` and `b` the other one. -/
def pair (s : Bool) (I J : Fin 3) : Fock := ∑ c, X (s, I, c) * X (!s, J, c)

/-- The trace operator `a(I)·b(I) = ∑_c ∂_{a_c(I)} ∂_{b_c(I)}`. -/
def trace (I : Fin 3) : Fock →ₗ[ℂ] Fock :=
  ∑ c, (pderiv (false, I, c)).toLinearMap ∘ₗ (pderiv (true, I, c)).toLinearMap

/-- **The irreducible Schwinger boson creation operators** `A†_c(I)` (`s = false`) and `B†_c(I)`
(`s = true`). -/
def create (s : Bool) (I c : Fin 3) : Fock →ₗ[ℂ] Fock :=
  LinearMap.mulLeft ℂ (X (s, I, c)) -
    legScale I 1 ∘ₗ LinearMap.mulLeft ℂ (pair false I I) ∘ₗ (pderiv (!s, I, c)).toLinearMap

/-- **The irreducible Schwinger boson annihilation operators** `A_c(I)` and `B_c(I)`. -/
def annihilate (s : Bool) (I c : Fin 3) : Fock →ₗ[ℂ] Fock :=
  (pderiv (s, I, c)).toLinearMap -
    LinearMap.mulLeft ℂ (X (!s, I, c)) ∘ₗ trace I ∘ₗ legScale I 1

/-- The gauge-invariant operator `L†_{IJ} = A†(I)·B†(J)`, which creates a link from the leg `I` to
the leg `J`. -/
def linkCreate (I J : Fin 3) : Module.End ℂ Fock :=
  ∑ c, create false I c ∘ₗ create true J c

/-- The determinants of irreducible creation operators `T_A† = ε A†(0) A†(1) A†(2)` (`s = false`)
and `T_B† = ε B†(0) B†(1) B†(2)` (`s = true`), where `ε` contracts the colours of the three legs. -/
def tripleCreate (s : Bool) : Module.End ℂ Fock :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
    (create s 0 (τ 0) ∘ₗ create s 1 (τ 1) ∘ₗ create s 2 (τ 2))

/-- The determinants of irreducible annihilation operators `T_A = ε A(1) A(2) A(3)` (`s = false`)
and `T_B = ε B(1) B(2) B(3)` (`s = true`). -/
def tripleAnnihilate (s : Bool) : Module.End ℂ Fock :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
    (annihilate s 0 (τ 0) ∘ₗ annihilate s 1 (τ 1) ∘ₗ annihilate s 2 (τ 2))

/-- **The naive loop-string-hadron ket** with `n I J` quanta of `L†_{IJ}` for `I ≠ J`, and `t`
quanta of `T_A†` (`s = false`) or `T_B†` (`s = true`). The diagonal values of `n` are not used. -/
def ket (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) : Fock :=
  (linkCreate 0 1 ^ n 0 1 * linkCreate 1 2 ^ n 1 2 * linkCreate 2 0 ^ n 2 0 *
    linkCreate 1 0 ^ n 1 0 * linkCreate 2 1 ^ n 2 1 * linkCreate 0 2 ^ n 0 2 *
    tripleCreate s ^ t) 1

/-- The labels of a naive ket: `p_I` at `(false, I)` and `q_I` at `(true, I)`. -/
def label (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) : Bool × Fin 3 → ℕ
  | (false, I) => ∑ J ∈ Finset.univ.erase I, n I J + if s = false then t else 0
  | (true, J) => ∑ I ∈ Finset.univ.erase J, n I J + if s = true then t else 0

/-- **The sector** `(p₀, q₀, p₁, q₁, p₂, q₂)`: the span of the naive kets with these labels. -/
def sector (w : Bool × Fin 3 → ℕ) : Submodule ℂ Fock :=
  Submodule.span ℂ {v | ∃ n s t, label n s t = w ∧ v = ket n s t}

/-- **The seventh Casimir operator** `C_T = (T_A T_B)† T_A T_B` of the source. -/
def seventhCasimir : Module.End ℂ Fock :=
  tripleCreate true * tripleCreate false * (tripleAnnihilate false * tripleAnnihilate true)

end SU3Vertex

end LGT
