/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElement
import LGTLean.Realization.RepresentationBasis
import LGTLean.Rep.MatrixRepresentation
import QICLean.Algebra.MatrixAlgebra.MatrixAlgHomCentralizer
import QICLean.Representation.Permutation.IrrepLabels
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.RepresentationTheory.Irreducible

/-!
# The non-Abelian Fourier transform of a finite group

For a finite group `G` the link space has two bases: the group elements `|g⟩` and the
representation states `|J m n⟩`, one for every irreducible representation `J` and every pair of
indices of `D_J`. They are related by the non-Abelian Fourier transform
`⟨g | J m n⟩ = √(dim J / |G|) D^J_{mn}(g)` (arXiv:1409.3085v2, equation `Fourier`,
lines 93–101), whose normalization "follows from the great orthogonality theorem" and which is
square because `Σ_J (dim J)² = |G|` (lines 98–101, citing Serre).

This file proves both facts and the relation of the two bases, on the link spaces of the
library: the representation basis `LGT.RepBasis.Space` (blocks `Ψ_J` of matrices, with the
translations `LGT.RepBasis.leftHom`, `LGT.RepBasis.rightHom`) and the group-element basis
`G →₀ ℂ` (with `LGT.GroupElement.leftHom`, `LGT.GroupElement.rightHom` and the link variable of
`LGT.GroupElement.gaugeLink`).

## The irreducible representations

The family of irreducible representations is a finite family `D_J` of unitary matrix
representations, and the results are stated under the bijectivity of the map
`a ↦ (Σ_g a(g) D_J(g))_J` from functions on `G` to `Π_J M_{dim J}(ℂ)`
(`LGT.FiniteFourier.groupAlgebraMap`). This is the source's reading of "the irreducible
representations `j`" (`LGT.FiniteFourier.bijective_groupAlgebraMap_iff`): for nonzero `D_J` the
map is bijective exactly when the representations `v ↦ D_J(g) v` of `G` on `ℂ^{dim J}`
(`Matrix.mulVecRepresentation`) are irreducible (`Representation.IsIrreducible`), pairwise
inequivalent (no `Representation.Equiv` between them), and every irreducible representation of
`G` on a complex vector space of finite dimension is equivalent to one of them. Surjectivity is
Burnside's theorem for the family, proved from Schur's lemma by the orthogonality of matrix
coefficients (`LGT.FiniteFourier.surjective_groupAlgebraMap_of_isIrreducible`); injectivity is
the dimension count against the Artin–Wedderburn representations, and completeness may equally
be given as `Σ_J (dim J)² = |G|`. Every theorem below therefore holds under the source's
hypotheses, through `(bijective_groupAlgebraMap_iff D).2 ⟨hirr, hineq, hcomp⟩`. Surjectivity
alone, that is irreducibility and pairwise inequivalence, already gives the great orthogonality
theorem; injectivity is the completeness of the family. Such a family exists for every finite
group (`LGT.FiniteFourier.exists_unitary_complete`): it is read off the Artin–Wedderburn isomorphism
`IrrepLabel.wedderburnEquiv` of QICLean and made unitary by conjugation with the square root of
`Σ_g D(g)† D(g)`.

The source states `Fourier` for any finite or compact Lie group. This file treats finite groups,
where `|G|` and `Σ_g` have their literal meaning; every compact group, with the Haar measure, is
treated in `LGTLean/Realization/CompactFourier.lean` and
`LGTLean/Realization/CompactLinkVariable.lean`.

**Local fix (multiplicity labels):** the evaluation `Uj` of Proposition 3 (lines 480–482) is
printed without a multiplicity label and holds as printed only when `K` occurs in `J ⊗ j` at most
once; it is formalized with the sum over an orthonormal basis of the intertwiners of `J ⊗ j` with
`K` (`LGT.FiniteFourier.fourierAdjoint_U_fourier_single_eq_sum`), and as printed in the
multiplicity-free case (`LGT.FiniteFourier.fourierAdjoint_U_fourier_single_eq_mul`). Recorded in
`docs/paper-gaps/zb14_finite_fourier_scope.tex`.

The great orthogonality theorem, Burnside's theorem for a family, and the unitarization mention
no gauge theory and belong in QICLean next to `IrrepLabel`; they are stated here until the
Fourier transform of a finite group moves there together with the Peter–Weyl theorem.

## Main definitions

* `LGT.FiniteFourier.groupAlgebraMap` — `a ↦ (Σ_g a(g) D_J(g))_J`.
* `LGT.FiniteFourier.fourierMatrix` — the matrix `⟨g | J m n⟩ = √(dim J / |G|) D^J_{mn}(g)`.
* `LGT.FiniteFourier.fourier` — the transform from the representation basis to the
  group-element basis, and `LGT.FiniteFourier.fourierAdjoint` the transform back by the
  conjugate transpose.
* `LGT.FiniteFourier.fourierEquiv` — the transform as a linear equivalence.

## Main results

* `LGT.FiniteFourier.sum_twirl_eq_zero`, `LGT.FiniteFourier.sum_twirl_self` — Schur's lemma for
  the twirl `Σ_g D_K(g) X D_J(g⁻¹)`.
* `LGT.FiniteFourier.sum_mul_star_of_ne`, `LGT.FiniteFourier.sum_mul_star_self` — the great
  orthogonality theorem.
* `LGT.FiniteFourier.sum_card_sq` — `Σ_J (dim J)² = |G|`.
* `LGT.FiniteFourier.surjective_groupAlgebraMap_of_isIrreducible` — Burnside's theorem for a
  family of irreducible, pairwise inequivalent representations.
* `LGT.FiniteFourier.bijective_groupAlgebraMap_iff` — bijectivity of `groupAlgebraMap` is
  irreducibility, pairwise inequivalence and completeness; with
  `LGT.FiniteFourier.bijective_groupAlgebraMap_of_isIrreducible_of_sum_card_sq` for completeness
  given as `Σ_J (dim J)² = |G|`.
* `LGT.FiniteFourier.fourierMatrix_conjTranspose_mul_self`,
  `LGT.FiniteFourier.fourierMatrix_mul_conjTranspose` — the Fourier matrix is unitary
  (arXiv:1409.3085v2, `Fourier`).
* `LGT.FiniteFourier.fourier_single` — `⟨g | J m n⟩ = √(dim J / |G|) D^J_{mn}(g)`.
* `LGT.FiniteFourier.fourier_leftHom`, `LGT.FiniteFourier.fourier_rightHom` — the transform
  intertwines the translations of the two bases. In the representation basis the left
  translation is `|n l⟩ ↦ Σ_m D^*_{mn}(g) |m l⟩` and the right translation
  `|l m⟩ ↦ Σ_n D_{mn}(g) |l n⟩`, the operators of Proposition 4 (`Ltransf`, `Rtransf`,
  lines 490–493), so the two links are the same link written in two bases.
* `LGT.FiniteFourier.fourierAdjoint_U_fourier_single` — the link variable `U^j_{mm'}` of the
  group-element basis (`gUh`) in the representation basis:
  `⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J dim K)/|G| Σ_g D^{K*}_{NN'}(g) D^j_{mm'}(g) D^J_{MM'}(g)`,
  the matrix element from which the proof of Proposition 3 (lines 469–483) starts, before the
  Clebsch–Gordan series is used.
* `LGT.FiniteFourier.fourierAdjoint_U_fourier_single_eq_sum` — Proposition 3 (`Uj`) with
  multiplicity labels:
  `⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J / dim K) Σ_α ⟨J M j m | K N α⟩ ⟨K N' α | J M' j m'⟩`.
* `LGT.FiniteFourier.exists_unitary_complete` — every finite group has a complete family of
  unitary irreducible representations in the above sense.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace LGT

namespace FiniteFourier

variable {G : Type*} [Group G] [Fintype G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)]

/-! ### Schur's lemma and the great orthogonality theorem -/

section Orthogonality

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- The map `a ↦ (Σ_g a(g) D_J(g))_J` of the group algebra to the product of the matrix
algebras of the representations `D_J`. It is surjective exactly when the `D_J` are irreducible
and pairwise inequivalent (Burnside), and bijective when moreover every irreducible
representation occurs (Artin–Wedderburn). -/
def groupAlgebraMap : (G → ℂ) →ₗ[ℂ] ∀ J, Matrix (d J) (d J) ℂ where
  toFun a J := ∑ g, a g • D J g
  map_add' a b := by
    funext J
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' z a := by
    funext J
    simp [Finset.smul_sum, smul_smul]

theorem groupAlgebraMap_apply (a : G → ℂ) (J : ι) :
    groupAlgebraMap D a J = ∑ g, a g • D J g :=
  rfl

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The twirl `Σ_g B(g) X A(g⁻¹)` intertwines `A` with `B`. -/
theorem mul_sum_twirl {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ) (X : Matrix n m ℂ) (h : G) :
    B h * ∑ g, B g * X * A g⁻¹ = (∑ g, B g * X * A g⁻¹) * A h := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hinv : A (h * g)⁻¹ * A h = A g⁻¹ := by
    rw [← map_mul]
    congr 1
    group
  rw [Equiv.coe_mulLeft, Matrix.mul_assoc _ (A (h * g)⁻¹), hinv, map_mul]
  simp only [Matrix.mul_assoc]

/-- An intertwiner of `D_J` with `D_K` intertwines the images of the group algebra. -/
theorem groupAlgebraMap_mul_of_intertwine {J K : ι} {T : Matrix (d K) (d J) ℂ}
    (hT : ∀ h, D K h * T = T * D J h) (a : G → ℂ) :
    groupAlgebraMap D a K * T = T * groupAlgebraMap D a J := by
  simp only [groupAlgebraMap_apply, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, hT]

/-- Under surjectivity of `groupAlgebraMap`, every intertwiner `T` of `D_J` with `D_K`,
`D_K(h) T = T D_J(h)`, vanishes for `J ≠ K` (Schur's lemma for inequivalent representations). -/
theorem eq_zero_of_intertwine (hD : Function.Surjective (groupAlgebraMap D)) {J K : ι}
    (hJK : J ≠ K) {T : Matrix (d K) (d J) ℂ} (hT : ∀ h, D K h * T = T * D J h) : T = 0 := by
  classical
  obtain ⟨a, ha⟩ := hD (Pi.single K 1)
  have h := groupAlgebraMap_mul_of_intertwine D hT a
  rwa [ha, Pi.single_eq_same, Pi.single_eq_of_ne hJK, Matrix.one_mul, Matrix.mul_zero] at h

/-- Under surjectivity of `groupAlgebraMap`, every matrix commuting with `D_J` is a scalar
(Schur's lemma for one representation). -/
theorem mem_range_scalar_of_commute (hD : Function.Surjective (groupAlgebraMap D)) {J : ι}
    {X : Matrix (d J) (d J) ℂ} (hX : ∀ h, D J h * X = X * D J h) :
    X ∈ Set.range (scalar (d J)) := by
  classical
  refine mem_range_scalar_iff_commute_single'.mpr fun i j ↦ ?_
  obtain ⟨a, ha⟩ := hD (Pi.single J (Matrix.single i j 1))
  have h := groupAlgebraMap_mul_of_intertwine D hX a
  rw [ha, Pi.single_eq_same] at h
  exact h

/-- The twirl `Σ_g D_K(g) X D_J(g⁻¹)` vanishes when every intertwiner of `D_J` with `D_K`
does. -/
theorem sum_twirl_eq_zero_of_forall_intertwine {J K : ι}
    (hJK : ∀ T : Matrix (d K) (d J) ℂ, (∀ h, D K h * T = T * D J h) → T = 0)
    (X : Matrix (d K) (d J) ℂ) : ∑ g, D K g * X * D J g⁻¹ = 0 :=
  hJK _ (mul_sum_twirl (D J) (D K) X)

/-- The twirl `Σ_g D_J(g) X D_J(g⁻¹)` is the scalar `|G| tr X / dim J` when every matrix
commuting with `D_J` is a scalar. -/
theorem sum_twirl_self_of_forall_commute {J : ι}
    (hJ : ∀ X : Matrix (d J) (d J) ℂ, (∀ h, D J h * X = X * D J h) →
      X ∈ Set.range (scalar (d J)))
    (X : Matrix (d J) (d J) ℂ) :
    ∑ g, D J g * X * D J g⁻¹ = ((Fintype.card G : ℂ) * X.trace / Fintype.card (d J)) • 1 := by
  rcases isEmpty_or_nonempty (d J) with hJ' | hJ'
  · exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := hJ _ (mul_sum_twirl (D J) (D J) X)
  have htr : (∑ g, D J g * X * D J g⁻¹).trace = Fintype.card G * X.trace := by
    rw [Matrix.trace_sum]
    have hg : ∀ g, (D J g * X * D J g⁻¹).trace = X.trace := fun g ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_mul]
    simp [hg]
  have hcard : (Fintype.card (d J) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr' : (Fintype.card (d J) : ℂ) * c = Fintype.card G * X.trace := by
    rw [← htr, ← hc]
    simp [Matrix.trace_diagonal]
  rw [← hc, ← htr', mul_div_cancel_left₀ _ hcard]
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- **Schur's lemma, inequivalent representations**: the twirl `Σ_g D_K(g) X D_J(g⁻¹)` vanishes
for `J ≠ K`. -/
theorem sum_twirl_eq_zero (hD : Function.Surjective (groupAlgebraMap D)) {J K : ι}
    (hJK : J ≠ K) (X : Matrix (d K) (d J) ℂ) : ∑ g, D K g * X * D J g⁻¹ = 0 :=
  sum_twirl_eq_zero_of_forall_intertwine D (fun _ hT ↦ eq_zero_of_intertwine D hD hJK hT) X

/-- **Schur's lemma, one representation**: the twirl `Σ_g D_J(g) X D_J(g⁻¹)` is the scalar
`|G| tr X / dim J`. -/
theorem sum_twirl_self (hD : Function.Surjective (groupAlgebraMap D)) (J : ι)
    (X : Matrix (d J) (d J) ℂ) :
    ∑ g, D J g * X * D J g⁻¹ = ((Fintype.card G : ℂ) * X.trace / Fintype.card (d J)) • 1 :=
  sum_twirl_self_of_forall_commute D (fun _ hX ↦ mem_range_scalar_of_commute D hD hX) X

private theorem mul_single_one_mul_apply {l m n p : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix n p ℂ) (i : m) (j : n) (x : l) (y : p) :
    (A * Matrix.single i j (1 : ℂ) * B) x y = A x i * B j y := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq]

/-- **The orthogonality of matrix coefficients, inequivalent representations**:
`Σ_g D^K_{m'n'}(g) D^J_{nm}(g⁻¹) = 0` when every intertwiner of `D_J` with `D_K` vanishes. -/
theorem sum_mul_inv_of_forall_intertwine {J K : ι}
    (hJK : ∀ T : Matrix (d K) (d J) ℂ, (∀ h, D K h * T = T * D J h) → T = 0) (m n : d J)
    (m' n' : d K) : ∑ g, D K g m' n' * D J g⁻¹ n m = 0 := by
  have h := congrFun₂ (sum_twirl_eq_zero_of_forall_intertwine D hJK
    (Matrix.single n' n (1 : ℂ))) m' m
  simpa [Matrix.sum_apply, mul_single_one_mul_apply] using h

/-- **The orthogonality of matrix coefficients, one representation**:
`Σ_g D^J_{m'n'}(g) D^J_{nm}(g⁻¹) = (|G| / dim J) δ_{m'm} δ_{n'n}` when every matrix commuting
with `D_J` is a scalar. -/
theorem sum_mul_inv_self_of_forall_commute {J : ι}
    (hJ : ∀ X : Matrix (d J) (d J) ℂ, (∀ h, D J h * X = X * D J h) →
      X ∈ Set.range (scalar (d J)))
    (m n m' n' : d J) :
    ∑ g, D J g m' n' * D J g⁻¹ n m =
      if m' = m ∧ n' = n then (Fintype.card G : ℂ) / Fintype.card (d J) else 0 := by
  have h := congrFun₂ (sum_twirl_self_of_forall_commute D hJ (Matrix.single n' n (1 : ℂ))) m' m
  simp only [Matrix.sum_apply, mul_single_one_mul_apply] at h
  rw [h]
  by_cases hn : n' = n
  · subst hn
    by_cases hm : m' = m
    · subst hm
      simp [Matrix.trace_single_eq_same]
    · simp [hm, Matrix.trace_single_eq_same]
  · simp [hn, Matrix.trace_single_eq_of_ne _ _ _ hn]

/-- **Burnside's theorem for a family of representations**: if every matrix commuting with `D_J`
is a scalar and every intertwiner of `D_J` with `D_K` vanishes for `J ≠ K` (the conclusions of
Schur's lemma for irreducible, pairwise inequivalent representations), then
`a ↦ (Σ_g a(g) D_J(g))_J` is onto `Π_J M_{dim J}(ℂ)`. The preimage of `(X_J)_J` is
`a(g) = Σ_J (dim J / |G|) tr(X_J D_J(g⁻¹))`, by the orthogonality of matrix coefficients. -/
theorem surjective_groupAlgebraMap_of_forall [Finite ι]
    (hself : ∀ J (X : Matrix (d J) (d J) ℂ), (∀ h, D J h * X = X * D J h) →
      X ∈ Set.range (scalar (d J)))
    (hne : Pairwise fun J K ↦ ∀ T : Matrix (d K) (d J) ℂ, (∀ h, D K h * T = T * D J h) → T = 0) :
    Function.Surjective (groupAlgebraMap D) := by
  classical
  have := Fintype.ofFinite ι
  intro X
  refine ⟨fun g ↦ ∑ J, (Fintype.card (d J) : ℂ) / Fintype.card G *
    ∑ m, ∑ n, X J m n * D J g⁻¹ n m, ?_⟩
  funext K
  ext m' n'
  have hJ : ∀ J, ∑ g, (Fintype.card (d J) : ℂ) / Fintype.card G *
      (∑ m, ∑ n, X J m n * D J g⁻¹ n m) * D K g m' n' =
      (Fintype.card (d J) : ℂ) / Fintype.card G *
        ∑ m, ∑ n, X J m n * ∑ g, D K g m' n' * D J g⁻¹ n m := by
    intro J
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    ring
  simp only [groupAlgebraMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single K]
  · rw [hJ]
    simp only [sum_mul_inv_self_of_forall_commute D (hself K), mul_ite, mul_zero, ite_and]
    rw [Finset.sum_eq_single m' (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp),
      Finset.sum_eq_single n' (fun n _ hn ↦ by simp [Ne.symm hn]) (by simp)]
    simp only [ite_true]
    have : Nonempty (d K) := ⟨m'⟩
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcardK : (Fintype.card (d K) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · intro J _ hJK
    rw [hJ]
    simp [sum_mul_inv_of_forall_intertwine D (hne hJK)]
  · simp

/-- The image of a surjective `groupAlgebraMap` has dimension at most `|G|`:
`Σ_J (dim J)² ≤ |G|`. -/
theorem sum_card_sq_le [Fintype ι] (hD : Function.Surjective (groupAlgebraMap D)) :
    ∑ J, Fintype.card (d J) ^ 2 ≤ Fintype.card G := by
  classical
  have h := LinearMap.finrank_le_finrank_of_surjective hD
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at h
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at h
  simpa [sq] using h

/-- **Completeness by the dimension count**: a surjective `groupAlgebraMap` with
`Σ_J (dim J)² = |G|` is bijective. -/
theorem bijective_groupAlgebraMap_of_sum_card_sq [Fintype ι]
    (hD : Function.Surjective (groupAlgebraMap D))
    (hcard : ∑ J, Fintype.card (d J) ^ 2 = Fintype.card G) :
    Function.Bijective (groupAlgebraMap D) := by
  classical
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hD, hD⟩
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one]
  rw [← hcard]
  simp [sq]

variable {D}

omit [Fintype G] in
/-- For a unitary representation `D(g⁻¹) = D(g)†`. -/
theorem map_inv_eq_conjTranspose (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) (J : ι) (g : G) :
    D J g⁻¹ = (D J g)ᴴ := by
  have h1 : D J g⁻¹ * D J g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : D J g * (D J g)ᴴ = 1 := (mem_unitaryGroup_iff.mp (hU J g))
  calc D J g⁻¹ = D J g⁻¹ * (D J g * (D J g)ᴴ) := by rw [h2, Matrix.mul_one]
    _ = (D J g)ᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **The great orthogonality theorem, inequivalent representations**:
`Σ_g D^K_{m'n'}(g) D^J_{mn}(g)^* = 0` for `J ≠ K`. -/
theorem sum_mul_star_of_ne (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) {J K : ι} (hJK : J ≠ K) (m n : d J)
    (m' n' : d K) : ∑ g, D K g m' n' * star (D J g m n) = 0 := by
  simpa [map_inv_eq_conjTranspose hU] using
    sum_mul_inv_of_forall_intertwine D (fun _ hT ↦ eq_zero_of_intertwine D hD hJK hT) m n m' n'

/-- **The great orthogonality theorem, one representation**:
`Σ_g D^J_{m'n'}(g) D^J_{mn}(g)^* = (|G| / dim J) δ_{m'm} δ_{n'n}`. -/
theorem sum_mul_star_self (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (J : ι) (m n m' n' : d J) :
    ∑ g, D J g m' n' * star (D J g m n) =
      if m' = m ∧ n' = n then (Fintype.card G : ℂ) / Fintype.card (d J) else 0 := by
  rw [← sum_mul_inv_self_of_forall_commute D (fun _ hX ↦ mem_range_scalar_of_commute D hD hX)]
  simp [map_inv_eq_conjTranspose hU]

/-- **`Σ_J (dim J)² = |G|`** for a complete family (arXiv:1409.3085v2, lines 98–101, citing
Serre): the dimension count of the bijection `groupAlgebraMap`. -/
theorem sum_card_sq [Fintype ι] (hD : Function.Bijective (groupAlgebraMap D)) :
    ∑ J, Fintype.card (d J) ^ 2 = Fintype.card G := by
  classical
  have h := (LinearEquiv.ofBijective _ hD).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at h
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at h
  rw [h]
  simp [sq]

/-- The representation states are as many as the group elements. -/
theorem card_sigma_eq [Fintype ι] (hD : Function.Bijective (groupAlgebraMap D)) :
    Fintype.card (Σ J, d J × d J) = Fintype.card G := by
  rw [← sum_card_sq hD, Fintype.card_sigma]
  simp [sq]

end Orthogonality

/-! ### The Fourier matrix -/

section FourierMatrix

omit [Group G] [∀ J, DecidableEq (d J)] in
variable (G d) in
/-- The normalization `√(dim J / |G|)` of the Fourier transform. -/
def coeff (J : ι) : ℂ :=
  ((√((Fintype.card (d J) : ℝ) / Fintype.card G) : ℝ) : ℂ)

omit [Group G] [∀ J, DecidableEq (d J)] in
@[simp]
theorem star_coeff (J : ι) : star (coeff G d J) = coeff G d J := by
  simp [coeff]

omit [Group G] [∀ J, DecidableEq (d J)] in
theorem coeff_mul_coeff_self (J : ι) :
    coeff G d J * coeff G d J = (Fintype.card (d J) : ℂ) / Fintype.card G := by
  rw [coeff, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

omit [Group G] [∀ J, DecidableEq (d J)] in
/-- `√(dim J / |G|) √(dim K / |G|) = √(dim J dim K) / |G|`. -/
theorem coeff_mul_coeff (J K : ι) :
    coeff G d J * coeff G d K =
      ((√((Fintype.card (d J) : ℝ) * Fintype.card (d K)) / Fintype.card G : ℝ) : ℂ) := by
  rw [coeff, coeff, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), div_mul_div_comm, Real.mul_self_sqrt (by positivity)]

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- **The Fourier matrix** `⟨g | J m n⟩ = √(dim J / |G|) D^J_{mn}(g)`, arXiv:1409.3085v2,
equation `Fourier`, lines 93–96. -/
def fourierMatrix : Matrix G (Σ J, d J × d J) ℂ :=
  Matrix.of fun g x ↦ coeff G d x.1 * D x.1 g x.2.1 x.2.2

@[simp]
theorem fourierMatrix_apply (g : G) (J : ι) (m n : d J) :
    fourierMatrix D g ⟨J, (m, n)⟩ = coeff G d J * D J g m n :=
  rfl

variable {D} [DecidableEq ι]

/-- **The representation states are orthonormal**: the columns of the Fourier matrix are
orthonormal. This is the normalization of arXiv:1409.3085v2, `Fourier`, which "follows from the
great orthogonality theorem" (lines 97–98); it needs only irreducibility and pairwise
inequivalence. -/
theorem fourierMatrix_conjTranspose_mul_self (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) :
    (fourierMatrix D)ᴴ * fourierMatrix D = 1 := by
  ext ⟨J, m, n⟩ ⟨K, m', n'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierMatrix_apply, star_mul', star_coeff]
  have hsum : ∑ g, coeff G d J * star (D J g m n) * (coeff G d K * D K g m' n') =
      coeff G d J * coeff G d K * ∑ g, D K g m' n' * star (D J g m n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hsum]
  by_cases hJK : J = K
  · subst hJK
    rw [sum_mul_star_self hU hD, coeff_mul_coeff_self]
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have : Nonempty (d J) := ⟨m⟩
    have hcardJ : (Fintype.card (d J) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases h : m' = m ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.one_apply_eq]
      simp only [and_self, ite_true]
      field_simp
    · have hx : (⟨J, (m, n)⟩ : Σ J, d J × d J) ≠ ⟨J, (m', n')⟩ := by
        intro hx
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at hx
        exact h ⟨hx.1.symm, hx.2.symm⟩
      rw [Matrix.one_apply_ne hx]
      simp [h]
  · rw [sum_mul_star_of_ne hU hD hJK, mul_zero, Matrix.one_apply_ne]
    intro hx
    exact hJK (congrArg Sigma.fst hx)

omit [DecidableEq ι] in
/-- **The Fourier matrix is unitary**: its rows are orthonormal as well, by the dimension count
`Σ_J (dim J)² = |G|`. Together with `fourierMatrix_conjTranspose_mul_self` this is the
statement of arXiv:1409.3085v2, lines 93–101, that `|g⟩` and `|J m n⟩` are two orthonormal bases
of the link space related by `Fourier`. -/
theorem fourierMatrix_mul_conjTranspose [Fintype ι] [DecidableEq G]
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    fourierMatrix D * (fourierMatrix D)ᴴ = 1 := by
  classical
  let e : (Σ J, d J × d J) ≃ G := Fintype.equivOfCardEq (card_sigma_eq hD)
  set Φ := fourierMatrix D
  have h1 : (Φ.submatrix (Equiv.refl G) e.symm)ᴴ * Φ.submatrix (Equiv.refl G) e.symm = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv,
      fourierMatrix_conjTranspose_mul_self hU hD.2, submatrix_one_equiv]
  have h2 := mul_eq_one_comm.mp h1
  rwa [conjTranspose_submatrix, submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id] at h2

end FourierMatrix

/-! ### The Fourier transform of the link space -/

section Link

variable [Fintype ι]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
variable (d) in
/-- The coordinates `Ψ_J(m, n)` of a wave function in the representation basis `|J m n⟩`. -/
def flatEquiv : RepBasis.Space d ≃ₗ[ℂ] ((Σ J, d J × d J) → ℂ) where
  toFun Ψ x := Ψ x.1 x.2.1 x.2.2
  invFun v := DFinsupp.equivFunOnFintype.symm fun J ↦ Matrix.of fun m n ↦ v ⟨J, (m, n)⟩
  map_add' Ψ Φ := by
    funext x
    simp
  map_smul' z Ψ := by
    funext x
    simp
  left_inv Ψ := by
    ext J m n
    rfl
  right_inv v := by
    funext ⟨J, m, n⟩
    rfl

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The block `J` of the wave function with coordinates `v`. -/
theorem flatEquiv_symm_apply (v : (Σ J, d J × d J) → ℂ) (J : ι) :
    (flatEquiv d).symm v J = Matrix.of fun m n ↦ v ⟨J, (m, n)⟩ :=
  rfl

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- **The Fourier transform** from the representation basis to the group-element basis:
`|J m n⟩ ↦ Σ_g √(dim J / |G|) D^J_{mn}(g) |g⟩`, arXiv:1409.3085v2, `Fourier`. -/
def fourier : RepBasis.Space d →ₗ[ℂ] (G →₀ ℂ) :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm.toLinearMap ∘ₗ (fourierMatrix D).mulVecLin ∘ₗ
    (flatEquiv d).toLinearMap

/-- The transform back, by the conjugate transpose of the Fourier matrix:
`|g⟩ ↦ Σ_{J m n} √(dim J / |G|) D^J_{mn}(g)^* |J m n⟩`. -/
def fourierAdjoint : (G →₀ ℂ) →ₗ[ℂ] RepBasis.Space d :=
  (flatEquiv d).symm.toLinearMap ∘ₗ (fourierMatrix D)ᴴ.mulVecLin ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℂ ℂ G).toLinearMap

private theorem trace_transpose_mul {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    (Xᵀ * Y).trace = ∑ m, ∑ k, X m k * Y m k := by
  rw [Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply]

/-- The Fourier transform of a wave function: `(F Ψ)(g) = Σ_J √(dim J / |G|) tr(Ψ_Jᵀ D_J(g))`. -/
theorem fourier_apply (Ψ : RepBasis.Space d) (g : G) :
    fourier D Ψ g = ∑ J, coeff G d J * ((Ψ J)ᵀ * D J g).trace := by
  simp only [fourier, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, trace_transpose_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  simp [flatEquiv]
  ring

/-- `⟨K N N'| F† f⟩ = √(dim K / |G|) Σ_g D^K_{NN'}(g)^* f(g)`. -/
theorem fourierAdjoint_apply (f : G →₀ ℂ) (K : ι) (N N' : d K) :
    fourierAdjoint D f K N N' = coeff G d K * ∑ g, star (D K g N N') * f g := by
  simp only [fourierAdjoint, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    flatEquiv_symm_apply, Matrix.of_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, conjTranspose_apply, fourierMatrix_apply, star_mul', star_coeff]
  simp [mul_assoc]

/-- **The Fourier coefficients** `⟨g | J m n⟩ = √(dim J / |G|) D^J_{mn}(g)`,
arXiv:1409.3085v2, equation `Fourier`, lines 93–96. -/
theorem fourier_single [DecidableEq ι] (J : ι) (m n : d J) (g : G) :
    fourier D (DFinsupp.single J (Matrix.single m n 1)) g = coeff G d J * D J g m n := by
  rw [fourier_apply, Finset.sum_eq_single J]
  · rw [DFinsupp.single_eq_same, trace_transpose_mul]
    simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  · intro K _ hK
    simp [DFinsupp.single_eq_of_ne hK]
  · simp

variable {D}

/-- The transform back is a right inverse: the rows of the Fourier matrix are orthonormal. -/
theorem fourier_fourierAdjoint (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (f : G →₀ ℂ) :
    fourier D (fourierAdjoint D f) = f := by
  classical
  simp [Matrix.one_mulVec, fourier, fourierAdjoint, Matrix.mulVec_mulVec,
    fourierMatrix_mul_conjTranspose hU hD]

/-- The transform back is a left inverse: the representation states are orthonormal. -/
theorem fourierAdjoint_fourier (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (Ψ : RepBasis.Space d) :
    fourierAdjoint D (fourier D Ψ) = Ψ := by
  classical
  simp [fourier, fourierAdjoint, Matrix.mulVec_mulVec,
    fourierMatrix_conjTranspose_mul_self hU hD]

/-- **The Fourier transform as a linear equivalence** of the link space in the representation
basis with the link space in the group-element basis, with inverse its conjugate transpose. -/
def fourierEquiv (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) : RepBasis.Space d ≃ₗ[ℂ] (G →₀ ℂ) :=
  LinearEquiv.ofLinearMap (fourier D) (fourierAdjoint D)
    (LinearMap.ext (fourier_fourierAdjoint hU hD))
    (LinearMap.ext (fourierAdjoint_fourier hU hD.2))

@[simp]
theorem fourierEquiv_apply (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (Ψ : RepBasis.Space d) :
    fourierEquiv hU hD Ψ = fourier D Ψ :=
  rfl

@[simp]
theorem fourierEquiv_symm_apply (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) (f : G →₀ ℂ) :
    (fourierEquiv hU hD).symm f = fourierAdjoint D f :=
  rfl

variable (D)

/-- **The Fourier transform intertwines the left translations**: the left translation
`Ψ_J ↦ D_J(h⁻¹)ᵀ Ψ_J` of the representation basis becomes `|g⟩ ↦ |h g⟩`. -/
theorem fourier_leftHom (h : G) (Ψ : RepBasis.Space d) :
    fourier D (RepBasis.leftHom D h Ψ) = GroupElement.leftHom ℂ G h (fourier D Ψ) := by
  ext g
  rw [GroupElement.leftHom_apply, fourier_apply, fourier_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [RepBasis.leftHom_apply, map_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

/-- **The Fourier transform intertwines the right translations**: the right translation
`Ψ_J ↦ Ψ_J D_J(h)ᵀ` of the representation basis becomes `|g⟩ ↦ |g h⁻¹⟩`. -/
theorem fourier_rightHom (h : G) (Ψ : RepBasis.Space d) :
    fourier D (RepBasis.rightHom D h Ψ) = GroupElement.rightHom ℂ G h (fourier D Ψ) := by
  ext g
  rw [GroupElement.rightHom_apply, fourier_apply, fourier_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 1
  rw [RepBasis.rightHom_apply, transpose_mul, transpose_transpose, map_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle (Ψ J)ᵀ]

/-- **The link variable in the representation basis** (arXiv:1409.3085v2, Proposition 3, the
matrix element from which the proof starts, lines 469–474): the link variable `U^j_{mm'}` of
the group-element basis, `⟨g| U^j_{mm'} |h⟩ = D^j_{mm'}(g) δ_{gh}` (`gUh`), has the matrix
elements
`⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J dim K)/|G| Σ_g D^K_{NN'}(g)^* D^j_{mm'}(g) D^J_{MM'}(g)`.
The source then evaluates the sum by the Clebsch–Gordan series:
`fourierAdjoint_U_fourier_single_eq_sum`. -/
theorem fourierAdjoint_U_fourier_single [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) (m m' : n) (J : ι) (M M' : d J) (K : ι) (N N' : d K) :
    fourierAdjoint D ((GroupElement.gaugeLink Dj).U m m'
        (fourier D (DFinsupp.single J (Matrix.single M M' 1)))) K N N' =
      ((√((Fintype.card (d J) : ℝ) * Fintype.card (d K)) / Fintype.card G : ℝ) : ℂ) *
        ∑ g, star (D K g N N') * Dj g m m' * D J g M M' := by
  rw [fourierAdjoint_apply, ← coeff_mul_coeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change coeff G d K * (star (D K g N N') * diagEnd (fun h ↦ Dj h m m') _ g) = _
  rw [diagEnd_apply, fourier_single]
  ring

/-- **The link variable in the representation basis with Clebsch–Gordan coefficients**
(arXiv:1409.3085v2, Proposition 3, equation `Uj`, lines 480–482, with multiplicity labels):
let `C_α`, `α` the multiplicity label, be the Clebsch–Gordan coefficients
`⟨K N α | J M j m⟩ = C_α(N, (M, m))` of `K` in `J ⊗ j`, that is, a basis of the intertwiners
`D_K(g) C = C (D_J(g) ⊗ D^j(g))`, orthonormal in the normalization
`Σ_{N M m} ⟨J M j m | K N α⟩ ⟨K N β | J M j m⟩ = dim K δ_{αβ}` of an isometric embedding of `K`
into `J ⊗ j`. Then
`⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J / dim K) Σ_α ⟨J M j m | K N α⟩ ⟨K N' α | J M' j m'⟩`.
The source writes `Uj` without the label `α`, which is correct when `K` occurs in `J ⊗ j` at most
once. The proof is the source's: the twirl of a matrix unit is the orthogonal projection onto
the intertwiners, expanded in the basis `C_α`. -/
theorem fourierAdjoint_U_fourier_single_eq_sum [DecidableEq ι]
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι) {α : Type*}
    [Fintype α] [DecidableEq α] (C : α → Matrix (d K) (d J × n) ℂ)
    (hC : ∀ a g, D K g * C a = C a * (D J g ⊗ₖ Dj g))
    (hCorth : ∀ a b, ((C a)ᴴ * C b).trace = if a = b then (Fintype.card (d K) : ℂ) else 0)
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ, (∀ g, D K g * T = T * (D J g ⊗ₖ Dj g)) →
      T ∈ Submodule.span ℂ (Set.range C))
    (m m' : n) (M M' : d J) (N N' : d K) :
    fourierAdjoint D ((GroupElement.gaugeLink Dj).U m m'
        (fourier D (DFinsupp.single J (Matrix.single M M' 1)))) K N N' =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) *
        ∑ a, star (C a N (M, m)) * C a N' (M', m') := by
  classical
  -- the representation `J ⊗ j`
  let E : G →* Matrix (d J × n) (d J × n) ℂ :=
    { toFun := fun g ↦ D J g ⊗ₖ Dj g
      map_one' := by simp
      map_mul' := fun g h ↦ by simp [Matrix.mul_kronecker_mul] }
  have hE : ∀ g, E g = D J g ⊗ₖ Dj g := fun _ ↦ rfl
  have hinvj : ∀ g, Dj g⁻¹ = (Dj g)ᴴ :=
    map_inv_eq_conjTranspose (D := fun _ : Unit ↦ Dj) (fun _ ↦ hUj) ()
  have hEinv : ∀ g, E g⁻¹ = (E g)ᴴ := fun g ↦ by
    rw [hE, hE, map_inv_eq_conjTranspose hU, hinvj, Matrix.conjTranspose_kronecker]
  have hCE : ∀ a g, D K g * C a = C a * E g := hC
  have hC' : ∀ a g, (C a)ᴴ = E g⁻¹ * (C a)ᴴ * D K g := fun a g ↦ by
    have h1 : D K g⁻¹ * C a * E g = C a := by
      rw [hCE, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
    conv_lhs => rw [← h1]
    rw [conjTranspose_mul, conjTranspose_mul, ← hEinv, map_inv_eq_conjTranspose hU,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  -- the twirl of the matrix unit `X`
  set X : Matrix (d K) (d J × n) ℂ := Matrix.single N' (M', m') 1
  set P := ∑ g, D K g * X * E g⁻¹ with hP
  have hPint : ∀ g, D K g * P = P * (D J g ⊗ₖ Dj g) := mul_sum_twirl E (D K) X
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hCspan P hPint)
  have htr : ∀ b, ((C b)ᴴ * P).trace = Fintype.card G * star (C b N' (M', m')) := by
    intro b
    have hX : ((C b)ᴴ * X).trace = star (C b N' (M', m')) := by
      simp only [X, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.diag_apply,
        conjTranspose_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (M', m') (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
        ite_eq_right fun h ↦ hi h.2.symm) (by simp)]
      rw [Finset.sum_eq_single N' (fun j _ hj ↦ ite_eq_right fun h ↦ hj h.1.symm) (by simp)]
      simp
    rw [← hX, hP, Matrix.mul_sum, Matrix.trace_sum]
    have hg : ∀ g, ((C b)ᴴ * (D K g * X * E g⁻¹)).trace = ((C b)ᴴ * X).trace := fun g ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← hC']
    simp [hg]
  have hcard : (Fintype.card (d K) : ℂ) ≠ 0 := by
    have : Nonempty (d K) := ⟨N⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc' : ∀ b, c b = Fintype.card G * star (C b N' (M', m')) / Fintype.card (d K) := by
    intro b
    have h := htr b
    rw [← hc, Matrix.mul_sum, Matrix.trace_sum] at h
    simp only [Matrix.mul_smul, Matrix.trace_smul, hCorth, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h]
    field_simp
  -- the entry `(N, (M, m))` of the twirl
  have hentry : ∑ g, star (D K g N N') * (D J g M M' * Dj g m m') =
      ∑ a, Fintype.card G * C a N' (M', m') / Fintype.card (d K) * star (C a N (M, m)) := by
    have h := congrFun₂ hc N (M, m)
    rw [hP, Matrix.sum_apply, Matrix.sum_apply] at h
    simp only [X, mul_single_one_mul_apply, hEinv, conjTranspose_apply, hE,
      Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, hc'] at h
    have h' := congrArg star h
    simp only [star_sum, star_mul', star_star, star_div₀, star_natCast] at h'
    rw [← h']
  rw [fourierAdjoint_U_fourier_single]
  have hsum : ∑ g, star (D K g N N') * Dj g m m' * D J g M M' =
      ∑ g, star (D K g N N') * (D J g M M' * Dj g m m') :=
    Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hsum, hentry, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdK : (0 : ℝ) < Fintype.card (d K) := by
    have : Nonempty (d K) := ⟨N⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ((√((Fintype.card (d J) : ℝ) * Fintype.card (d K)) / Fintype.card G : ℝ) : ℂ) *
      (Fintype.card G / Fintype.card (d K)) =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) := by
    rw [Real.sqrt_div' _ hdK.le, Real.sqrt_mul' _ hdK.le]
    have ht : (√(Fintype.card (d K) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hdK).ne'
    have ht2 : ((√(Fintype.card (d K) : ℝ) : ℝ) : ℂ) ^ 2 = (Fintype.card (d K) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hdK.le]
      push_cast
      rfl
    rw [← ht2]
    push_cast
    have ht' : ((√(Fintype.card (d K) : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    field_simp
  rw [← hsq]
  ring

/-- **Proposition 3 of arXiv:1409.3085v2 as printed** (`Uj`, lines 480–482), for `K` occurring
in `J ⊗ j` once: if the Clebsch–Gordan coefficients `⟨K N | J M j m⟩ = C(N, (M, m))` span the
intertwiners of `J ⊗ j` with `K`, normalized by `Σ_{N M m} |⟨K N | J M j m⟩|² = dim K`, then
`⟨K N N'| U^j_{mm'} |J M M'⟩ = √(dim J / dim K) ⟨J M j m | K N⟩ ⟨K N' | J M' j m'⟩`. -/
theorem fourierAdjoint_U_fourier_single_eq_mul [DecidableEq ι]
    (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι)
    (C : Matrix (d K) (d J × n) ℂ) (hC : ∀ g, D K g * C = C * (D J g ⊗ₖ Dj g))
    (hCorth : (Cᴴ * C).trace = Fintype.card (d K))
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ, (∀ g, D K g * T = T * (D J g ⊗ₖ Dj g)) →
      T ∈ ℂ ∙ C)
    (m m' : n) (M M' : d J) (N N' : d K) :
    fourierAdjoint D ((GroupElement.gaugeLink Dj).U m m'
        (fourier D (DFinsupp.single J (Matrix.single M M' 1)))) K N N' =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) *
        (star (C N (M, m)) * C N' (M', m')) := by
  rw [fourierAdjoint_U_fourier_single_eq_sum D hU Dj hUj J K (fun _ : Unit ↦ C)
    (fun _ ↦ hC) (fun _ _ ↦ by simpa using hCorth)
    (fun T hT ↦ by simpa [Set.range_const] using hCspan T hT)]
  simp

end Link

/-! ### Existence of a complete family of unitary irreducible representations -/

section Existence

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype G] in
/-- **Unitarization**: every representation of a finite group is conjugate to a unitary one, by
the square root of `P = Σ_g D(g)† D(g)`, which satisfies `D(g)† P D(g) = P`. -/
theorem exists_unit_conj_mem_unitaryGroup [Finite G] (A : G →* Matrix n n ℂ) :
    ∃ u : (Matrix n n ℂ)ˣ, ∀ g, conjAlgEquiv ℂ u (A g) ∈ unitaryGroup n ℂ := by
  classical
  have := Fintype.ofFinite G
  set P : Matrix n n ℂ := ∑ g, (A g)ᴴ * A g with hP
  have hPinv : ∀ g, (A g)ᴴ * P * A g = P := by
    intro g
    rw [hP, Matrix.mul_sum, Matrix.sum_mul]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight g)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [map_mul, conjTranspose_mul, Matrix.mul_assoc]
  have hPpd : P.PosDef := by
    rw [hP, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    simp only [map_one, conjTranspose_one, Matrix.one_mul]
    exact Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_sum _ fun g _ ↦ posSemidef_conjTranspose_mul_self _)
  have hP0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr hPpd.posSemidef
  set S := CFC.sqrt P with hS
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP0
  have hSh : Sᴴ = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have hSu : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h : IsUnit (S.det * S.det) := by
      rw [← Matrix.det_mul, hSS, isUnit_iff_ne_zero]
      exact hPpd.det_pos.ne'
    exact isUnit_of_mul_isUnit_left h
  refine ⟨hSu.unit, fun g ↦ ?_⟩
  set T : Matrix n n ℂ := ↑hSu.unit⁻¹
  have hu : (hSu.unit : Matrix n n ℂ) = S := hSu.unit_spec
  have h1 : S * T = 1 := by rw [← hu]; exact hSu.unit.mul_inv
  have h2 : Tᴴ * S = 1 := by
    rw [← hSh, ← conjTranspose_mul, h1, conjTranspose_one]
  rw [conjAlgEquiv_apply, hu, mem_unitaryGroup_iff', star_eq_conjTranspose]
  calc (S * A g * T)ᴴ * (S * A g * T) = Tᴴ * ((A g)ᴴ * (Sᴴ * S) * A g) * T := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Tᴴ * S * (S * T) := by
        rw [hSh, hSS, hPinv, ← hSS]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, h2, Matrix.mul_one]

variable (G) in
/-- The representation of `G` on the factor `l` of the Artin–Wedderburn isomorphism
`ℂ[G] ≃ ∏_λ M_{d_λ}(ℂ)` of QICLean (`IrrepLabel.wedderburnEquiv`). -/
def wedderburnRep (l : IrrepLabel G) : G →* Matrix (Fin l.dim) (Fin l.dim) ℂ :=
  (Pi.evalMonoidHom (fun l : IrrepLabel G ↦ Matrix (Fin l.dim) (Fin l.dim) ℂ) l).comp
    ((IrrepLabel.wedderburnEquiv G).toMonoidHom.comp (MonoidAlgebra.of ℂ G))

/-- The group-algebra map of the Artin–Wedderburn representations is the isomorphism
`ℂ[G] ≃ ∏_λ M_{d_λ}(ℂ)`, hence bijective. -/
theorem bijective_groupAlgebraMap_wedderburnRep :
    Function.Bijective (groupAlgebraMap (wedderburnRep G)) := by
  have h : ⇑(groupAlgebraMap (wedderburnRep G)) =
      ⇑((MonoidAlgebra.basis G ℂ).equivFun.symm.trans
        (IrrepLabel.wedderburnEquiv G).toLinearEquiv) := by
    funext a
    funext l
    simp only [groupAlgebraMap_apply, wedderburnRep, Module.Basis.equivFun_symm_apply,
      LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, MonoidHom.coe_comp, Function.comp_apply,
      Pi.evalMonoidHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.basis_apply]
    rfl
  rw [h]
  exact LinearEquiv.bijective _

/-- **Every finite group has a complete family of unitary irreducible representations**,
indexed by the labels `IrrepLabel G` of QICLean: unitary representations whose group-algebra
map is bijective. They are the representations of the Artin–Wedderburn factors of `ℂ[G]`, made
unitary by conjugation. -/
theorem exists_unitary_complete :
    ∃ D : ∀ l : IrrepLabel G, G →* Matrix (Fin l.dim) (Fin l.dim) ℂ,
      (∀ l g, D l g ∈ unitaryGroup (Fin l.dim) ℂ) ∧ Function.Bijective (groupAlgebraMap D) := by
  choose u hu using fun l ↦ exists_unit_conj_mem_unitaryGroup (G := G) (wedderburnRep G l)
  refine ⟨fun l ↦ (conjAlgEquiv ℂ (u l)).toAlgHom.toMonoidHom.comp (wedderburnRep G l),
    fun l g ↦ hu l g, ?_⟩
  have h : ⇑(groupAlgebraMap fun l ↦
      (conjAlgEquiv ℂ (u l)).toAlgHom.toMonoidHom.comp (wedderburnRep G l)) =
      ⇑(Equiv.piCongrRight fun l ↦ (conjAlgEquiv ℂ (u l)).toEquiv) ∘
        ⇑(groupAlgebraMap (wedderburnRep G)) := by
    funext a
    funext l
    simp [groupAlgebraMap_apply, map_sum, map_smul]
  rw [h]
  exact (Equiv.bijective _).comp bijective_groupAlgebraMap_wedderburnRep

end Existence

/-! ### Irreducible, pairwise inequivalent and complete families -/

section Irreducible

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype G] in
/-- The intertwining map `v ↦ T v` of matrix representations given by a matrix `T` with
`B(h) T = T A(h)`. -/
private def intertwiningMapOfMatrix (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)
    (T : Matrix n m ℂ) (hT : ∀ h, B h * T = T * A h) :
    (mulVecRepresentation A).IntertwiningMap (mulVecRepresentation B) where
  toLinearMap := Matrix.toLin' T
  isIntertwining' h := LinearMap.ext fun v ↦ by
    simp [Matrix.mulVec_mulVec, hT]

omit [Fintype G] in
/-- **Schur's lemma**: every matrix commuting with an irreducible matrix representation over `ℂ`
is a scalar. -/
theorem mem_range_scalar_of_isIrreducible (A : G →* Matrix n n ℂ)
    [(mulVecRepresentation A).IsIrreducible] {X : Matrix n n ℂ}
    (hX : ∀ h, A h * X = X * A h) : X ∈ Set.range (scalar n) := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := mulVecRepresentation A)).2 (intertwiningMapOfMatrix A A X hX)
  refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  have h := congrArg
    (fun f : (mulVecRepresentation A).IntertwiningMap (mulVecRepresentation A) ↦ f v) hc
  simp only [Representation.IntertwiningMap.algebraMap_apply] at h
  simp only [intertwiningMapOfMatrix] at h
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact h

omit [Fintype G] in
/-- **Schur's lemma**: every intertwiner `B(h) T = T A(h)` of inequivalent irreducible matrix
representations vanishes. -/
theorem eq_zero_of_isEmpty_equiv (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)
    [(mulVecRepresentation A).IsIrreducible] [(mulVecRepresentation B).IsIrreducible]
    [IsEmpty ((mulVecRepresentation A).Equiv (mulVecRepresentation B))] {T : Matrix n m ℂ}
    (hT : ∀ h, B h * T = T * A h) : T = 0 := by
  have h := congrArg Representation.IntertwiningMap.toLinearMap
    (Subsingleton.elim (intertwiningMapOfMatrix A B T hT) 0)
  rw [Representation.IntertwiningMap.zero_toLinearMap] at h
  exact Matrix.toLin'.injective (h.trans (map_zero _).symm)

variable (D : ∀ J, G →* Matrix (d J) (d J) ℂ)

/-- **Burnside's theorem for a family of irreducible representations**: for irreducible,
pairwise inequivalent representations `D_J` the map `a ↦ (Σ_g a(g) D_J(g))_J` is onto
`Π_J M_{dim J}(ℂ)`. -/
theorem surjective_groupAlgebraMap_of_isIrreducible [Finite ι]
    (hirr : ∀ J, (mulVecRepresentation (D J)).IsIrreducible)
    (hineq : Pairwise fun J K ↦
      IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation (D K)))) :
    Function.Surjective (groupAlgebraMap D) :=
  surjective_groupAlgebraMap_of_forall D
    (fun J _ hX ↦ haveI := hirr J; mem_range_scalar_of_isIrreducible (D J) hX)
    fun J K hJK _ hT ↦ haveI := hirr J; haveI := hirr K; haveI := hineq hJK
      eq_zero_of_isEmpty_equiv (D J) (D K) hT

/-- Every nonzero `D_J` of a family with surjective `groupAlgebraMap` is irreducible: a
subrepresentation is invariant under every matrix, hence `0` or everything. -/
theorem isIrreducible_of_surjective (hD : Function.Surjective (groupAlgebraMap D)) (J : ι)
    [Nonempty (d J)] : (mulVecRepresentation (D J)).IsIrreducible := by
  classical
  have hinv : ∀ (W : Subrepresentation (mulVecRepresentation (D J)))
      (M : Matrix (d J) (d J) ℂ) (v : d J → ℂ),
      v ∈ W.toSubmodule → M *ᵥ v ∈ W.toSubmodule := by
    intro W M v hv
    obtain ⟨a, ha⟩ := hD (Pi.single J M)
    have hM : ∑ g, a g • D J g = M := by
      have h := congrFun ha J
      rwa [Pi.single_eq_same] at h
    rw [← hM, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [Matrix.smul_mulVec]
    refine Submodule.smul_mem _ _ ?_
    have h := W.apply_mem_toSubmodule g hv
    rwa [mulVecRepresentation_apply] at h
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun W ↦ ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h'
  · let S : Submodule (Matrix (d J) (d J) ℂ) (d J → ℂ) :=
      { carrier := W.toSubmodule
        add_mem' := W.toSubmodule.add_mem
        zero_mem' := W.toSubmodule.zero_mem
        smul_mem' := fun M v hv ↦ hinv W M v hv }
    have : IsSimpleModule (Matrix (d J) (d J) ℂ) (d J → ℂ) := Matrix.isSimpleModule_pi
    rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
    · exact Or.inl (Subrepresentation.ext (Submodule.ext fun v ↦ Submodule.ext_iff.mp h v))
    · exact Or.inr (Subrepresentation.ext (Submodule.ext fun v ↦ Submodule.ext_iff.mp h v))

/-- Two nonzero members `D_J`, `D_K`, `J ≠ K`, of a family with surjective `groupAlgebraMap` are
inequivalent. -/
theorem isEmpty_equiv_of_surjective (hD : Function.Surjective (groupAlgebraMap D)) {J K : ι}
    (hJK : J ≠ K) [Nonempty (d J)] :
    IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation (D K))) := by
  refine ⟨fun φ ↦ ?_⟩
  set T : Matrix (d K) (d J) ℂ := LinearMap.toMatrix' φ.toLinearMap
  have hφ : ∀ w, T *ᵥ w = φ w := fun w ↦ by
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    rfl
  have hT : ∀ h, D K h * T = T * D J h := fun h ↦ by
    refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hφ, hφ, ← mulVecRepresentation_apply,
      ← mulVecRepresentation_apply]
    exact (Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap h v).symm
  have hT0 := eq_zero_of_intertwine D hD hJK hT
  obtain ⟨j⟩ := ‹Nonempty (d J)›
  have h0 : φ (Pi.single j 1) = φ 0 := by
    rw [← hφ, hT0, Matrix.zero_mulVec, map_zero]
  have := EquivLike.injective φ h0
  simp at this

/-- **Completeness from bijectivity**: if `groupAlgebraMap` is bijective and every `D_J` is
nonzero, every irreducible representation of `G` is equivalent to one of the `D_J`. Otherwise
the twirls `Σ_g σ(g) L D_J(g⁻¹)` vanish by Schur's lemma, so the matrix coefficients
`g ↦ φ(σ(g⁻¹) w)` lie in the kernel of `groupAlgebraMap`. -/
theorem exists_equiv_of_bijective (hD : Function.Bijective (groupAlgebraMap D))
    [∀ J, Nonempty (d J)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) [Representation.IsIrreducible σ] :
    ∃ J, Nonempty (Representation.Equiv σ (mulVecRepresentation (D J))) := by
  classical
  by_contra hcon
  have htw : ∀ (J : ι) (n m : d J) (w : V), ∑ g, D J g⁻¹ n m • σ g w = 0 := by
    intro J n m w
    have := isIrreducible_of_surjective D hD.2 J
    have : IsEmpty ((mulVecRepresentation (D J)).Equiv σ) :=
      ⟨fun φ ↦ hcon ⟨J, ⟨φ.symm⟩⟩⟩
    let L : (d J → ℂ) →ₗ[ℂ] V := (LinearMap.proj n).smulRight w
    let f : (mulVecRepresentation (D J)).IntertwiningMap σ :=
      { toLinearMap := ∑ g, σ g ∘ₗ L ∘ₗ (mulVecRepresentation (D J)) g⁻¹
        isIntertwining' := fun h ↦ by
          refine LinearMap.ext fun v ↦ ?_
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
          conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          simp only [Equiv.coe_mulLeft, map_mul, _root_.mul_inv_rev, mul_apply_eq_comp,
            Representation.inv_self_apply] }
    have hf : f = 0 := Subsingleton.elim _ _
    have h := congrArg (fun f : (mulVecRepresentation (D J)).IntertwiningMap σ ↦
      f.toLinearMap (Pi.single m 1)) hf
    simp only [Representation.IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply] at h
    rw [← h]
    simp [f, L, LinearMap.sum_apply]
  have hw : ∀ w : V, w = 0 := by
    intro w
    refine (Module.forall_dual_apply_eq_zero_iff ℂ w).1 fun φ ↦ ?_
    have ha : groupAlgebraMap D (fun g ↦ φ (σ g⁻¹ w)) = 0 := by
      funext J
      ext n m
      have h := congrArg φ (htw J n m w)
      rw [map_sum, map_zero, ← Equiv.sum_comp (Equiv.inv G)] at h
      simp only [Equiv.inv_apply, inv_inv, map_smul, smul_eq_mul] at h
      simp only [groupAlgebraMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
    have h0 := congrFun (hD.1 (ha.trans (map_zero _).symm)) 1
    simpa using h0
  refine bot_ne_top (α := Subrepresentation σ)
    (Subrepresentation.ext (Submodule.ext fun w ↦ ?_))
  rw [hw w]
  exact iff_of_true (zero_mem _) (zero_mem _)

/-- The counting step of completeness: if every irreducible representation is equivalent to one
of the `D_J`, then `|G| ≤ Σ_J (dim J)²`. The Artin–Wedderburn representations of QICLean are
irreducible and pairwise inequivalent, with `Σ_λ d_λ² = |G|`, and each is equivalent to a
different `D_J`. -/
private theorem card_le_sum_card_sq [Fintype ι]
    (hcomp : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (σ : Representation ℂ G V), Representation.IsIrreducible σ →
        ∃ J, Nonempty (Representation.Equiv σ (mulVecRepresentation (D J)))) :
    Fintype.card G ≤ ∑ J, Fintype.card (d J) ^ 2 := by
  classical
  have hW := bijective_groupAlgebraMap_wedderburnRep (G := G)
  have hJ : ∀ l : IrrepLabel G, ∃ J, Nonempty (Representation.Equiv
      (mulVecRepresentation (wedderburnRep G l)) (mulVecRepresentation (D J))) := fun l ↦
    hcomp _ _ (isIrreducible_of_surjective (wedderburnRep G) hW.2 l)
  choose J e using hJ
  have hinj : Function.Injective J := by
    intro l l' hll'
    by_contra hne
    have e' := (e l').some
    rw [← hll'] at e'
    exact (isEmpty_equiv_of_surjective (wedderburnRep G) hW.2 hne).false
      ((e l).some.trans e'.symm)
  have hdim : ∀ l, Fintype.card (d (J l)) = Fintype.card (Fin l.dim) := fun l ↦ by
    have h := (e l).some.toLinearEquiv.finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, eq_comm] at h
  calc Fintype.card G = ∑ l : IrrepLabel G, Fintype.card (Fin l.dim) ^ 2 := (sum_card_sq hW).symm
    _ = ∑ K ∈ Finset.univ.image J, Fintype.card (d K) ^ 2 := by
        rw [Finset.sum_image fun l _ l' _ h ↦ hinj h]
        simp only [hdim]
    _ ≤ ∑ K, Fintype.card (d K) ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **A family of irreducible, pairwise inequivalent representations that represents every
irreducible representation has bijective `groupAlgebraMap`** (Burnside's theorem and the
dimension count). This is the reading of "the irreducible representations `j`" of
arXiv:1409.3085v2, lines 93–101; completeness is asked of the irreducible representations on
complex vector spaces of finite dimension. -/
theorem bijective_groupAlgebraMap_of_isIrreducible [Finite ι]
    (hirr : ∀ J, (mulVecRepresentation (D J)).IsIrreducible)
    (hineq : Pairwise fun J K ↦
      IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation (D K))))
    (hcomp : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (σ : Representation ℂ G V), Representation.IsIrreducible σ →
        ∃ J, Nonempty (Representation.Equiv σ (mulVecRepresentation (D J)))) :
    Function.Bijective (groupAlgebraMap D) := by
  have := Fintype.ofFinite ι
  have hD := surjective_groupAlgebraMap_of_isIrreducible D hirr hineq
  exact bijective_groupAlgebraMap_of_sum_card_sq D hD
    ((sum_card_sq_le D hD).antisymm (card_le_sum_card_sq D hcomp))

/-- **Irreducible, pairwise inequivalent representations with `Σ_J (dim J)² = |G|` have
bijective `groupAlgebraMap`**, the completeness criterion quoted from Serre in
arXiv:1409.3085v2, lines 98–101. -/
theorem bijective_groupAlgebraMap_of_isIrreducible_of_sum_card_sq [Fintype ι]
    (hirr : ∀ J, (mulVecRepresentation (D J)).IsIrreducible)
    (hineq : Pairwise fun J K ↦
      IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation (D K))))
    (hcard : ∑ J, Fintype.card (d J) ^ 2 = Fintype.card G) :
    Function.Bijective (groupAlgebraMap D) :=
  bijective_groupAlgebraMap_of_sum_card_sq D
    (surjective_groupAlgebraMap_of_isIrreducible D hirr hineq) hcard

/-- **The complete families of irreducible representations** (arXiv:1409.3085v2,
lines 93–101): for nonzero matrix representations `D_J`, the map `a ↦ (Σ_g a(g) D_J(g))_J` is
bijective exactly when the `D_J` are irreducible, pairwise inequivalent, and every irreducible
representation of `G` on a complex vector space of finite dimension is equivalent to one of
them. -/
theorem bijective_groupAlgebraMap_iff [Finite ι] [∀ J, Nonempty (d J)] :
    Function.Bijective (groupAlgebraMap D) ↔
      (∀ J, (mulVecRepresentation (D J)).IsIrreducible) ∧
      (Pairwise fun J K ↦
        IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation (D K)))) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (σ : Representation ℂ G V), Representation.IsIrreducible σ →
          ∃ J, Nonempty (Representation.Equiv σ (mulVecRepresentation (D J))) := by
  refine ⟨fun hD ↦ ⟨fun J ↦ isIrreducible_of_surjective D hD.2 J,
    fun J K hJK ↦ isEmpty_equiv_of_surjective D hD.2 hJK,
    fun V _ _ _ σ hσ ↦ exists_equiv_of_bijective D hD σ⟩, fun ⟨hirr, hineq, hcomp⟩ ↦
      bijective_groupAlgebraMap_of_isIrreducible D hirr hineq hcomp⟩

end Irreducible

end FiniteFourier

end LGT
