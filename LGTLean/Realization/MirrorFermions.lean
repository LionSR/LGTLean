/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GluedHalves
import LGTLean.Realization.MirrorVertex

/-!
# The mirror image of the fermions of several vertices

The fermions of the vertices `V` of one half of a lattice are ordered by a rank `r`. An operator `A`
of the vertex `v` that is odd acts on all of them with a Jordan–Wigner string
(`LGT.FermionFock.stringMatrix`): `A` at `v` and the parity at the vertices before `v`.

The exchange of particles and holes at a vertex with `N` modes changes the parity by `(-1)^N`. So
the strings give a sign that depends on the number of vertices before `v`. It is compensated by the
choice of the sign at each vertex, and the product `Θ` (`LGT.FermionFock.mirrorVertices`) satisfies

`Θ ψ_{v,a} = ψ†_{v,a} Θ`, `Θ ψ†_{v,a} = ψ_{v,a} Θ`

with the same sign for all vertices (`mirrorVertices_mul_c`, `mirrorVertices_mul_cdag`). The
matrices of `ψ` and `ψ†` are real (`conjMatrix_stringMatrix`), so the mirror image of `ψ_{v,a}` is
`ψ†_{v,a}`. Gauge transformations of determinant one go to those with the complex conjugate matrix
(`mirrorVertices_mul_secondQ`).
-/

open Matrix ManyBody
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-! ### One vertex -/

/-- The matrix of an operator of a vertex in the occupation basis. -/
def fockMatrix : Module.End ℂ (Fock n) →ₐ[ℂ] Matrix (Finset n) (Finset n) ℂ :=
  (LinearMap.toMatrixAlgEquiv (basis n)).toAlgHom

theorem fockMatrix_apply (A : Module.End ℂ (Fock n)) (s t : Finset n) :
    fockMatrix A s t = (basis n).repr (A (basis n t)) s :=
  LinearMap.toMatrixAlgEquiv_apply _ _ _ _

theorem conjMatrix_fockMatrix (A : Module.End ℂ (Fock n)) :
    conjMatrix (fockMatrix A) = fockMatrix (conjEnd (basis n) A) := by
  ext s t
  rw [conjMatrix_apply, fockMatrix_apply, fockMatrix_apply, repr_conjEnd]

theorem fockMatrix_mirrorVertex_conjTranspose_mul_self (σ : Bool) :
    (fockMatrix (mirrorVertex n σ))ᴴ * fockMatrix (mirrorVertex n σ) = 1 := by
  ext s t
  have h := basisInner_mirrorVertex σ (basis n s) (basis n t)
  rw [basisInner_eq_sum (basis n) (s := Finset.univ) (Finset.subset_univ _), basisInner_basis] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [conjTranspose_apply, fockMatrix_apply, fockMatrix_apply]

theorem mirrorVertex_mul_parity (σ : Bool) :
    mirrorVertex n σ * parity = (-1 : ℂ) ^ Fintype.card n • (parity * mirrorVertex n σ) := by
  have h : particleHole ((Finset.univ : Finset n).sort (· ≤ ·)) * parity =
      (-1 : ℂ) ^ Fintype.card n •
        (parity * particleHole ((Finset.univ : Finset n).sort (· ≤ ·))) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, parity_particleHole,
      Finset.length_sort, Finset.card_univ, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
  unfold mirrorVertex
  split_ifs
  · rw [mul_one, h]
  · rw [← mul_assoc, ← smul_mul_assoc, ← h]

/-! ### Several vertices -/

variable {V : Type*} [Fintype V] [DecidableEq V] (r : V → ℕ)

/-- An operator of the vertex `v` with the parity at the vertices before `v`. -/
def stringMatrix (v : V) (A : Module.End ℂ (Fock n)) :
    Matrix (V → Finset n) (V → Finset n) ℂ :=
  piKronecker fun u ↦ fockMatrix (if u = v then A else if r u < r v then parity else 1)

/-- An operator of the vertex `v` without a string. -/
def siteMatrix (v : V) (A : Module.End ℂ (Fock n)) : Matrix (V → Finset n) (V → Finset n) ℂ :=
  piKronecker fun u ↦ fockMatrix (if u = v then A else 1)

variable (n) in
/-- The sign at the vertex `v`: whether `N` times the number of the vertices before `v` is odd. -/
def stringSign (v : V) : Bool :=
  decide (Odd (Fintype.card n * (Finset.univ.filter fun u ↦ r u < r v).card))

variable (n) in
/-- **The mirror image of the fermions**: the exchange of particles and holes at all vertices. -/
def mirrorVertices : Matrix (V → Finset n) (V → Finset n) ℂ :=
  piKronecker fun v ↦ fockMatrix (mirrorVertex n (stringSign n r v))

theorem mirrorVertices_conjTranspose_mul_self :
    (mirrorVertices n r)ᴴ * mirrorVertices n r = 1 := by
  rw [mirrorVertices, conjTranspose_piKronecker, piKronecker_mul]
  simp only [fockMatrix_mirrorVertex_conjTranspose_mul_self, piKronecker_one]

/-- Operators that a mirror image exchanges, with the strings. -/
theorem mirrorVertices_mul_stringMatrix {v : V} {A B : Module.End ℂ (Fock n)}
    (h : ∀ σ, mirrorVertex n σ * A = (if σ then -B else B) * mirrorVertex n σ) :
    mirrorVertices n r * stringMatrix r v A = stringMatrix r v B * mirrorVertices n r := by
  -- the signs at the vertices
  let s : V → ℂ := fun u ↦ (if u = v then (if stringSign n r v then -1 else 1) else 1) *
    if r u < r v then (-1) ^ Fintype.card n else 1
  have hs : ∏ u, s u = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ v, ite_eq_left (Finset.mem_univ v),
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← pow_mul, stringSign]
    rcases Nat.even_or_odd (Fintype.card n * (Finset.univ.filter fun u ↦ r u < r v).card)
      with h1 | h1
    · simp [h1.neg_one_pow, Nat.not_odd_iff_even.2 h1]
    · simp [h1.neg_one_pow, h1]
  have h1 : ∀ u, mirrorVertex n (stringSign n r u) *
      (if u = v then A else if r u < r v then parity else 1) =
      s u • ((if u = v then B else if r u < r v then parity else 1) *
        mirrorVertex n (stringSign n r u)) := fun u ↦ by
    by_cases huv : u = v
    · subst huv
      simp only [s, ite_true, lt_irrefl, ite_false, mul_one]
      rw [h]
      split_ifs <;> simp
    · simp only [s, huv, ite_false, one_mul]
      split_ifs
      · exact mirrorVertex_mul_parity _
      · rw [mul_one, one_mul, one_smul]
  rw [mirrorVertices, stringMatrix, stringMatrix, piKronecker_mul, piKronecker_mul]
  simp only [← map_mul, h1, map_smul]
  ext x y
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hs,
    one_mul]

omit [Fintype n] [LinearOrder n] [DecidableEq V] in
theorem conjMatrix_piKronecker (A : V → Matrix (Finset n) (Finset n) ℂ) :
    conjMatrix (piKronecker A) = piKronecker fun v ↦ conjMatrix (A v) := by
  ext x y
  simp only [conjMatrix_apply, piKronecker_apply, star_prod]

theorem conjEnd_parity : conjEnd (basis n) parity = parity :=
  LinearMap.ext fun x ↦ by
    have h : (conjVec (basis n)).comp parity = parity.comp (conjVec (basis n)) :=
      (basis n).ext fun s ↦ by
        simp only [LinearMap.comp_apply, conjVec_basis, parity_apply, involute_basis,
          map_smulₛₗ]
        congr 1
        simp
    have h1 := LinearMap.congr_fun h (conjVec (basis n) x)
    simp only [LinearMap.comp_apply, conjVec_conjVec] at h1
    exact h1

/-- The matrices of the fermions are real. -/
theorem conjMatrix_stringMatrix (v : V) {A : Module.End ℂ (Fock n)}
    (hA : conjEnd (basis n) A = A) : conjMatrix (stringMatrix r v A) = stringMatrix r v A := by
  rw [stringMatrix, conjMatrix_piKronecker]
  refine congrArg _ (funext fun u ↦ ?_)
  rw [conjMatrix_fockMatrix]
  split_ifs
  · rw [hA]
  · rw [conjEnd_parity]
  · rw [conjEnd_one]

/-- **The mirror image of an annihilation operator is a creation operator.** -/
theorem mirrorVertices_mul_c (v : V) (a : n) :
    mirrorVertices n r * stringMatrix r v (c a) =
      stringMatrix r v (cdag a) * mirrorVertices n r :=
  mirrorVertices_mul_stringMatrix r fun σ ↦ mirrorVertex_mul_c σ a

/-- **The mirror image of a creation operator is an annihilation operator.** -/
theorem mirrorVertices_mul_cdag (v : V) (a : n) :
    mirrorVertices n r * stringMatrix r v (cdag a) =
      stringMatrix r v (c a) * mirrorVertices n r :=
  mirrorVertices_mul_stringMatrix r fun σ ↦ mirrorVertex_mul_cdag σ a

theorem mirrorVertices_mul_siteMatrix {v : V} {A B : Module.End ℂ (Fock n)}
    (h : ∀ σ, mirrorVertex n σ * A = B * mirrorVertex n σ) :
    mirrorVertices n r * siteMatrix v A = siteMatrix v B * mirrorVertices n r := by
  rw [mirrorVertices, siteMatrix, siteMatrix, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (funext fun u ↦ ?_)
  rw [← map_mul, ← map_mul]
  split_ifs
  · rw [h]
  · rw [mul_one, one_mul]

/-- **The gauge transformations of determinant one.** -/
theorem mirrorVertices_mul_secondQ (v : V) {D : Matrix n n ℂ} (hD : D ∈ unitaryGroup n ℂ)
    (hdet : D.det = 1) :
    conjMatrix (siteMatrix v (secondQ D)) * mirrorVertices n r =
      mirrorVertices n r * siteMatrix v (secondQ D) := by
  rw [mirrorVertices_mul_siteMatrix r fun σ ↦ mirrorVertex_mul_secondQ σ hD hdet]
  congr 1
  rw [siteMatrix, siteMatrix, conjMatrix_piKronecker]
  refine congrArg _ (funext fun u ↦ ?_)
  rw [conjMatrix_fockMatrix]
  split_ifs
  · rw [conjEnd_secondQ]
  · rw [conjEnd_one]

/-! ### The parity of one half -/

variable (n V) in
/-- The parity of all vertices. -/
def parityMatrix : Matrix (V → Finset n) (V → Finset n) ℂ :=
  piKronecker fun _ ↦ fockMatrix parity

theorem parityMatrix_mul_self : parityMatrix n V * parityMatrix n V = 1 := by
  rw [parityMatrix, piKronecker_mul]
  simp only [← map_mul, parity_mul_self, map_one, piKronecker_one]

/-- An odd operator of a vertex with its string anticommutes with the parity. -/
theorem parityMatrix_mul_stringMatrix {v : V} {A : Module.End ℂ (Fock n)}
    (hA : parity * A = -(A * parity)) :
    parityMatrix n V * stringMatrix r v A = -(stringMatrix r v A * parityMatrix n V) := by
  have h1 : ∀ u, parity * (if u = v then A else if r u < r v then parity else 1) =
      (if u = v then (-1 : ℂ) else 1) •
        ((if u = v then A else if r u < r v then parity else 1) * parity) := fun u ↦ by
    split_ifs
    · rw [hA, neg_one_smul]
    · rw [one_smul]
    · rw [one_smul, mul_one, one_mul]
  rw [parityMatrix, stringMatrix, piKronecker_mul, piKronecker_mul]
  simp only [← map_mul, h1, map_smul]
  ext x y
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, Matrix.neg_apply, neg_one_mul]

/-- An even operator of a vertex commutes with the parity. -/
theorem commute_parityMatrix_siteMatrix {v : V} {A : Module.End ℂ (Fock n)}
    (hA : Commute parity A) : Commute (parityMatrix n V) (siteMatrix v A) := by
  rw [Commute, SemiconjBy, parityMatrix, siteMatrix, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (funext fun u ↦ ?_)
  rw [← map_mul, ← map_mul]
  split_ifs
  · rw [hA.eq]
  · rw [mul_one, one_mul]

end FermionFock

end LGT

end
