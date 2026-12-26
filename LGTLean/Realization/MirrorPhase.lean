/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.MirrorHalf

/-!
# Phases in the mirror image of the fermions

The reflection of fermions may contain a phase `ζ_v` for every vertex, so that the mirror image of
`ψ†_v` is `ζ_v ψ_v` and that of `ψ_v` is `ζ̄_v ψ†_v`. The unitary matrix is
`LGT.RepFunctions.mirrorHalfPhase`, the product of `LGT.RepFunctions.mirrorHalf` with the diagonal
matrix `∏_v ζ_v^{n_v}`. Operators that preserve the number of fermions at every vertex have the same
mirror images as without the phases.

With `ζ_v = ± i` a hopping term with a real amplitude across the plane of reflection becomes
`± i A ⊗ A'` with the mirror image `A'` of `A`, which is the form that is needed for reflection
positivity.
-/

open Matrix ManyBody MeasureTheory
open scoped Kronecker

noncomputable section

namespace LGT

theorem IsReflected.mul_right_of_eq {X : Type*} [Fintype X] {M R B B' B'' : Matrix X X ℂ}
    (h : IsReflected M B B') (hR : B' * R = R * B'') : IsReflected (M * R) B B'' := by
  unfold IsReflected at h ⊢
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hR, Matrix.mul_assoc]

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n] {V : Type*} [Fintype V] [DecidableEq V]

variable (n) in
/-- The phase `z^{n_v}` of a vertex. -/
def cardPhase (z : ℂ) : Matrix (Finset n) (Finset n) ℂ := diagonal fun s ↦ z ^ s.card

theorem fockMatrix_c_mul_cardPhase (a : n) (z : ℂ) :
    fockMatrix (c a) * cardPhase n z = z • (cardPhase n z * fockMatrix (c a)) := by
  ext s t
  rw [cardPhase, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, fockMatrix_apply]
  by_cases ha : a ∈ t
  · rw [c_basis_of_mem ha, map_smul, Finsupp.smul_apply, (basis n).repr_self, Finsupp.single_apply]
    split_ifs with hs
    · rw [← hs, ← Finset.card_erase_add_one ha]
      simp only [smul_eq_mul]
      ring
    · simp
  · rw [c_basis_of_notMem ha]
    simp

theorem fockMatrix_cdag_mul_cardPhase (a : n) {z : ℂ} (hz : star z * z = 1) :
    fockMatrix (cdag a) * cardPhase n z = star z • (cardPhase n z * fockMatrix (cdag a)) := by
  ext s t
  rw [cardPhase, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, fockMatrix_apply]
  by_cases ha : a ∈ t
  · rw [cdag_basis_of_mem ha]
    simp
  · rw [cdag_basis_of_notMem ha, map_smul, Finsupp.smul_apply, (basis n).repr_self,
      Finsupp.single_apply]
    split_ifs with hs
    · rw [← hs, Finset.card_insert_of_notMem ha]
      simp only [smul_eq_mul, mul_one]
      linear_combination (-(insertSign a t : ℂ) * z ^ t.card) * hz
    · simp

theorem fockMatrix_parity_mul_cardPhase (z : ℂ) :
    fockMatrix parity * cardPhase n z = cardPhase n z * fockMatrix parity := by
  ext s t
  rw [cardPhase, Matrix.mul_diagonal, Matrix.diagonal_mul, fockMatrix_apply, parity_apply,
    involute_basis, map_smul, Finsupp.smul_apply, (basis n).repr_self, Finsupp.single_apply]
  split_ifs with hs
  · rw [hs, mul_comm]
  · simp

variable (n) in
/-- **The phases of all vertices**, `∏_v ζ_v^{n_v}`. -/
def phaseMatrix (ζ : V → ℂ) : Matrix (V → Finset n) (V → Finset n) ℂ :=
  piKronecker fun v ↦ cardPhase n (ζ v)

theorem phaseMatrix_conjTranspose_mul_self {ζ : V → ℂ} (hζ : ∀ v, star (ζ v) * ζ v = 1) :
    (phaseMatrix n ζ)ᴴ * phaseMatrix n ζ = 1 := by
  have h : ∀ v, (cardPhase n (ζ v))ᴴ * cardPhase n (ζ v) = 1 := fun v ↦ by
    rw [cardPhase, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext s
    rw [Pi.star_apply, star_pow, ← mul_pow, hζ, one_pow]
  rw [phaseMatrix, conjTranspose_piKronecker, piKronecker_mul]
  simp only [h, piKronecker_one]

theorem stringMatrix_mul_phaseMatrix (r : V → ℕ) (v : V) {A : Module.End ℂ (Fock n)} {ζ : V → ℂ}
    {χ : ℂ} (h : fockMatrix A * cardPhase n (ζ v) = χ • (cardPhase n (ζ v) * fockMatrix A)) :
    stringMatrix r v A * phaseMatrix n ζ = phaseMatrix n ζ * (χ • stringMatrix r v A) := by
  have h1 : ∀ u, fockMatrix (if u = v then A else if r u < r v then parity else 1) *
      cardPhase n (ζ u) = (if u = v then χ else 1) • (cardPhase n (ζ u) *
        fockMatrix (if u = v then A else if r u < r v then parity else 1)) := fun u ↦ by
    by_cases hu : u = v
    · subst hu
      simpa using h
    · simp only [hu, ite_false, one_smul]
      split_ifs
      · exact fockMatrix_parity_mul_cardPhase _
      · rw [map_one, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_smul, stringMatrix, phaseMatrix, piKronecker_mul, piKronecker_mul]
  simp only [h1]
  ext x y
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Second quantized matrices preserve the number of fermions. -/
theorem fockMatrix_secondQ_mul_cardPhase (M : Matrix n n ℂ) (z : ℂ) :
    fockMatrix (secondQ M) * cardPhase n z = cardPhase n z * fockMatrix (secondQ M) := by
  have h : cardPhase n z = fockMatrix (secondQ (z • (1 : Matrix n n ℂ))) := by
    ext s t
    rw [fockMatrix_apply, secondQ_smul_one_basis, map_smul, Finsupp.smul_apply,
      (basis n).repr_self, Finsupp.single_apply, cardPhase, diagonal_apply]
    by_cases hs : s = t
    · simp [hs]
    · simp [hs, Ne.symm hs]
  rw [h, ← map_mul, ← map_mul, ← secondQ_mul, ← secondQ_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem siteMatrix_mul_phaseMatrix (v : V) {A : Module.End ℂ (Fock n)} {ζ : V → ℂ}
    (h : fockMatrix A * cardPhase n (ζ v) = cardPhase n (ζ v) * fockMatrix A) :
    siteMatrix v A * phaseMatrix n ζ = phaseMatrix n ζ * siteMatrix v A := by
  rw [siteMatrix, phaseMatrix, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (funext fun u ↦ ?_)
  split_ifs with hu
  · rw [hu, h]
  · rw [map_one, Matrix.one_mul, Matrix.mul_one]

end FermionFock

namespace RepFunctions

open FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (ev : κ → ℝ) (r : ℝ) {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] (rk : V → ℕ) (σ : E → Bool) (ζ : V → ℂ)
  [Fintype {k // ev k ≤ r}]

/-- **The mirror image of one half of a lattice with phases** `ζ_v` at the vertices. -/
def mirrorHalfPhase :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  mirrorHalf b hU ev r rk σ * vertexPart ev r (phaseMatrix n ζ)

variable {b hU ev r rk σ ζ}

omit [LinearOrder n] in
theorem vertexPart_mul
    (A B : Matrix (V → Finset n) (V → Finset n) ℂ) :
    vertexPart (E := E) ev r (A * B) = vertexPart ev r A * vertexPart ev r B := by
  rw [vertexPart, vertexPart, vertexPart, ← mul_kronecker_mul, Matrix.one_mul]

/-- A link operator has the same mirror image as without phases. -/
theorem isReflected_linkPart_phase {e e' : E} {A A' : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ}
    (h : IsReflected (mirrorHalf (V := V) b hU ev r rk σ) (linkPart ev r e A)
      (linkPart ev r e' A')) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (linkPart ev r e A) (linkPart ev r e' A') :=
  h.mul_right_of_eq (by
    rw [linkPart, vertexPart, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one])

/-- **An annihilation operator goes to a creation operator**, `ψ†_v ↦ ζ_v ψ_v`. -/
theorem isReflected_c_phase (v : V) (a : n) :
    IsReflected (mirrorHalfPhase (E := E) b hU ev r rk σ ζ)
      (vertexPart ev r (stringMatrix rk v (cdag a)))
      (ζ v • vertexPart ev r (stringMatrix rk v (c a))) :=
  (isReflected_c v a).mul_right_of_eq (by
    rw [← vertexPart_mul, stringMatrix_mul_phaseMatrix rk v (fockMatrix_c_mul_cardPhase a (ζ v)),
      vertexPart_mul]
    congr 1
    ext x y
    simp [vertexPart, mul_assoc])

/-- **A creation operator goes to an annihilation operator**, `ψ_v ↦ ζ̄_v ψ†_v`. -/
theorem isReflected_cdag_phase (hζ : ∀ v, star (ζ v) * ζ v = 1) (v : V) (a : n) :
    IsReflected (mirrorHalfPhase (E := E) b hU ev r rk σ ζ)
      (vertexPart ev r (stringMatrix rk v (c a)))
      (star (ζ v) • vertexPart ev r (stringMatrix rk v (cdag a))) :=
  (isReflected_cdag v a).mul_right_of_eq (by
    rw [← vertexPart_mul, stringMatrix_mul_phaseMatrix rk v
      (fockMatrix_cdag_mul_cardPhase a (hζ v)), vertexPart_mul]
    congr 1
    ext x y
    simp [vertexPart, mul_assoc])

/-- The gauge transformations of the fermions, of determinant one. -/
theorem isReflected_secondQ_phase (hdet : ∀ g, (D g).det = 1) (v : V) (g : G) :
    IsReflected (mirrorHalfPhase (E := E) b hU ev r rk σ ζ)
      (vertexPart ev r (siteMatrix v (secondQ (D g))))
      (vertexPart ev r (siteMatrix v (secondQ (D g)))) :=
  (isReflected_secondQ hdet v g).mul_right_of_eq (by
    rw [← vertexPart_mul, ← vertexPart_mul,
      siteMatrix_mul_phaseMatrix v (fockMatrix_secondQ_mul_cardPhase _ _)])

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D}

include hD in
/-- **The mirror image with phases is unitary.** -/
theorem mirrorHalfPhase_conjTranspose_mul_self (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (hζ : ∀ v, star (ζ v) * ζ v = 1) :
    (mirrorHalfPhase (E := E) b hU ev r rk σ ζ)ᴴ * mirrorHalfPhase b hU ev r rk σ ζ = 1 := by
  have h1 : (vertexPart (E := E) ev r (phaseMatrix n ζ))ᴴ * vertexPart ev r (phaseMatrix n ζ) =
      1 := by
    rw [vertexPart, conjTranspose_kronecker, ← mul_kronecker_mul,
      phaseMatrix_conjTranspose_mul_self hζ, conjTranspose_one, Matrix.one_mul, one_kronecker_one]
  rw [mirrorHalfPhase, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (mirrorHalf b hU ev r rk σ),
    mirrorHalf_conjTranspose_mul_self hT hTh hev hb, Matrix.one_mul, h1]

end RepFunctions

end LGT

end
