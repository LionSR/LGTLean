/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLinkGap
import LGTLean.Realization.MirrorHalf

/-!
# Cut links in both directions

On a torus a plane of reflection has a second intersection with the lattice, where the links run
from the right half to the left one. The inversion `f(U) ↦ f(U⁻¹)` reverses a link. With it a link
in either direction, `ρ = false` from left to right and `ρ = true` from right to left, has a
splitting `w` (`LGT.RepFunctions.cutMatrixDir`) in which the first half is on the left side.

The variable from the left end to the right one is `U` or `U†`
(`LGT.RepFunctions.outward`), and that in the opposite direction `U†` or `U`
(`LGT.RepFunctions.inward`). In terms of these the statements of
`LGTLean/Realization/CutLink.lean` hold for both directions.
-/

open Matrix MeasureTheory ManyBody
open scoped Kronecker

noncomputable section

namespace LGT

namespace RepFunctions

section Algebra

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-- The link variable from the left end of a cut link to the right one. -/
def outward (D : G →* Matrix n n ℂ) (ρ : Bool) (i j : n) : Module.End ℂ (Space D) :=
  if ρ then linkUrev D i j else linkU D i j

/-- The link variable from the right end of a cut link to the left one. -/
def inward (D : G →* Matrix n n ℂ) (ρ : Bool) (i j : n) : Module.End ℂ (Space D) :=
  if ρ then linkU D i j else linkUrev D i j

/-- The gauge transformation at the left end of a cut link. -/
def leftEnd (D : G →* Matrix n n ℂ) (ρ : Bool) (g : G) : Module.End ℂ (Space D) :=
  if ρ then rightHom D g else leftHom D g

/-- The gauge transformation at the right end of a cut link. -/
def rightEnd (D : G →* Matrix n n ℂ) (ρ : Bool) (g : G) : Module.End ℂ (Space D) :=
  if ρ then leftHom D g else rightHom D g

variable {D : G →* Matrix n n ℂ} {κ : Type*} (b : Module.Basis κ ℂ (Space D))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (ev : κ → ℝ) (r : ℝ) [Fintype {k // ev k ≤ r}]

/-- The reversal of a link below the cutoff. -/
def reversal : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ :=
  boxMatrix b (ev · ≤ r) (inversion D).toLinearMap

/-- **The splitting of a cut link in the direction `ρ`.** -/
def cutMatrixDir (ρ : Bool) : Matrix ({k // ev k ≤ r} × {k // ev k ≤ r}) {k // ev k ≤ r} ℂ :=
  if ρ then cutMatrix b hU ev r * reversal b ev r else cutMatrix b hU ev r

variable {b hU ev r} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

omit [DecidableEq ι] in
/-- The restriction to the cutoff of a product whose second factor preserves the energy. -/
theorem boxMatrix_mul_of_commute_right (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (A : Module.End ℂ (Space D)) {N : Module.End ℂ (Space D)} (hN : Commute (casimir T) N) :
    boxMatrix b (ev · ≤ r) (A * N) = boxMatrix b (ev · ≤ r) A * boxMatrix b (ev · ≤ r) N := by
  ext k l
  exact repr_apply_eq_sum (fun k hk ↦ repr_eq_zero_of_commute hev hN fun h ↦
    hk (h ▸ l.property)) A k

omit [DecidableEq ι] in
/-- The restriction to the cutoff of a product whose first factor preserves the energy. -/
theorem boxMatrix_mul_of_commute_left (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {N : Module.End ℂ (Space D)} (hN : Commute (casimir T) N) (A : Module.End ℂ (Space D)) :
    boxMatrix b (ev · ≤ r) (N * A) = boxMatrix b (ev · ≤ r) N * boxMatrix b (ev · ≤ r) A := by
  classical
  ext k l
  have h : Finsupp.lapply (k : κ) ∘ₗ b.repr.toLinearMap ∘ₗ N =
      ∑ j : {k // ev k ≤ r}, boxMatrix b (ev · ≤ r) N k j •
        (Finsupp.lapply (j : κ) ∘ₗ b.repr.toLinearMap) := b.ext fun l ↦ by
    rw [LinearMap.sum_apply]
    change b.repr (N (b l)) k =
      ∑ j : {k // ev k ≤ r}, boxMatrix b (ev · ≤ r) N k j * b.repr (b l) j
    simp only [b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hl : ev l ≤ r
    · rw [Finset.sum_eq_single (⟨l, hl⟩ : {k // ev k ≤ r})
        (fun k _ hk ↦ ite_eq_right fun h1 ↦ hk (Subtype.ext h1.symm))
        (fun h1 ↦ absurd (Finset.mem_univ _) h1), ite_eq_left rfl]
      rfl
    · rw [repr_eq_zero_of_commute hev hN fun h1 ↦ hl (h1 ▸ k.property)]
      refine (Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_).symm
      rintro rfl
      exact hl k.property
  have h1 := LinearMap.congr_fun h (A (b l))
  rw [LinearMap.sum_apply] at h1
  exact h1

omit [Fintype {k // ev k ≤ r}] in
theorem commute_casimir_inversion (hT : IsColourBasis T) :
    Commute (casimir T) (inversion D).toLinearMap :=
  LinearMap.ext fun f ↦ casimir_inversion hT f

/-- The reversal exchanges operators that the inversion exchanges. -/
theorem reversal_mul (hT : IsColourBasis T) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {A A' : Module.End ℂ (Space D)} (h : ∀ f, inversion D (A f) = A' (inversion D f)) :
    reversal b ev r * boxMatrix b (ev · ≤ r) A = boxMatrix b (ev · ≤ r) A' * reversal b ev r := by
  rw [reversal, ← boxMatrix_mul_of_commute_left hev (commute_casimir_inversion hT),
    ← boxMatrix_mul_of_commute_right hev _ (commute_casimir_inversion hT)]
  exact congrArg _ (LinearMap.ext h)

theorem reversal_mul_self [DecidableEq κ] (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) : reversal b ev r * reversal b ev r = 1 := by
  rw [reversal, ← boxMatrix_mul_of_commute_left hev (commute_casimir_inversion hT),
    ← boxMatrix_one (b := b)]
  exact congrArg _ (LinearMap.ext inversion_inversion)

/-- A splitting relation for the reversed link. -/
theorem mul_cutMatrixDir_of_inversion (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {A A' : Module.End ℂ (Space D)}
    (h : ∀ f, inversion D (A f) = A' (inversion D f))
    {X : Matrix ({k // ev k ≤ r} × {k // ev k ≤ r}) ({k // ev k ≤ r} × {k // ev k ≤ r}) ℂ}
    (hX : X * cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) A') :
    X * (cutMatrix b hU ev r * reversal b ev r) =
      cutMatrix b hU ev r * reversal b ev r * boxMatrix b (ev · ≤ r) A := by
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, Matrix.mul_assoc, reversal_mul hT hev h]

theorem inversion_linkU (i j : n) (f : Space D) :
    inversion D (linkU D i j f) = linkUrev D i j (inversion D f) := by
  change inversion D (coeff D i j * f) = coeffInv D i j * inversion D f
  rw [map_mul, inversion_coeff]

theorem inversion_linkUrev (i j : n) (f : Space D) :
    inversion D (linkUrev D i j f) = linkU D i j (inversion D f) := by
  change inversion D (coeffInv D i j * f) = coeff D i j * inversion D f
  rw [map_mul, inversion_coeffInv]

theorem inversion_leftHom (g : G) (f : Space D) :
    inversion D (leftHom D g f) = rightHom D g (inversion D f) := ext fun x ↦ by simp

theorem inversion_rightHom (g : G) (f : Space D) :
    inversion D (rightHom D g f) = leftHom D g (inversion D f) := ext fun x ↦ by simp

variable (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hT hTh hev

/-- **The variable from left to right is split.** -/
theorem isSplitBy_outward (ρ : Bool) :
    IsSplitBy (cutMatrixDir b hU ev r ρ) (fun a c ↦ boxMatrix b (ev · ≤ r) (outward D ρ a c))
      fun a i ↦ boxMatrix b (ev · ≤ r) (linkU D a i) := fun a c ↦ by
  cases ρ
  · exact isSplitBy_linkU hT hTh hev a c
  · exact mul_cutMatrixDir_of_inversion hT hev (inversion_linkUrev a c)
      (isSplitBy_linkU hT hTh hev a c)

/-- **The variable from right to left is split.** -/
theorem isSplitBy_inward (ρ : Bool) :
    IsSplitBy (cutMatrixDir b hU ev r ρ) (fun a c ↦ boxMatrix b (ev · ≤ r) (inward D ρ c a))
      fun a i ↦ boxMatrix b (ev · ≤ r) (linkUrev D i a) := fun a c ↦ by
  cases ρ
  · exact isSplitBy_linkUrev hT hTh hev a c
  · exact mul_cutMatrixDir_of_inversion hT hev (inversion_linkU c a)
      (isSplitBy_linkUrev hT hTh hev a c)

variable [DecidableEq κ]

theorem casimir_cutMatrixDir_left (ρ : Bool) :
    (boxMatrix b (ev · ≤ r) (casimir T) ⊗ₖ (1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ)) *
      cutMatrixDir b hU ev r ρ = cutMatrixDir b hU ev r ρ * boxMatrix b (ev · ≤ r) (casimir T) := by
  cases ρ
  · exact casimir_cutMatrix_left hT hTh hev
  · exact mul_cutMatrixDir_of_inversion hT hev (fun f ↦ (casimir_inversion hT f).symm)
      (casimir_cutMatrix_left hT hTh hev)

theorem casimir_cutMatrixDir_right (ρ : Bool) :
    ((1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) ⊗ₖ
      conjMatrix (boxMatrix b (ev · ≤ r) (casimir T))) *
      cutMatrixDir b hU ev r ρ = cutMatrixDir b hU ev r ρ * boxMatrix b (ev · ≤ r) (casimir T) := by
  cases ρ
  · exact casimir_cutMatrix_right hT hTh hev
  · exact mul_cutMatrixDir_of_inversion hT hev (fun f ↦ (casimir_inversion hT f).symm)
      (casimir_cutMatrix_right hT hTh hev)

/-- The gauge transformations at the left end. -/
theorem leftEnd_cutMatrixDir (ρ : Bool) (g : G) :
    (boxMatrix b (ev · ≤ r) (leftHom D g) ⊗ₖ (1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ)) *
      cutMatrixDir b hU ev r ρ =
        cutMatrixDir b hU ev r ρ * boxMatrix b (ev · ≤ r) (leftEnd D ρ g) := by
  cases ρ
  · exact leftHom_cutMatrix hT hTh hev g
  · exact mul_cutMatrixDir_of_inversion hT hev (inversion_rightHom g)
      (leftHom_cutMatrix hT hTh hev g)

/-- The gauge transformations at the right end, the mirror images of those at the left end. -/
theorem rightEnd_cutMatrixDir (ρ : Bool) (g : G) :
    ((1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) ⊗ₖ
      conjMatrix (boxMatrix b (ev · ≤ r) (leftHom D g))) *
      cutMatrixDir b hU ev r ρ =
        cutMatrixDir b hU ev r ρ * boxMatrix b (ev · ≤ r) (rightEnd D ρ g) := by
  cases ρ
  · exact rightHom_cutMatrix hT hTh hev g
  · exact mul_cutMatrixDir_of_inversion hT hev (inversion_leftHom g)
      (rightHom_cutMatrix hT hTh hev g)

end Algebra

/-! ### The isometry and its range -/

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {r : ℝ} [Fintype {k // ev k ≤ r}]

omit [DecidableEq κ] [Fintype {k // ev k ≤ r}] [μ.IsMulRightInvariant] in
include hD hU in
theorem reversal_conjTranspose (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') :
    (reversal b ev r)ᴴ = reversal b ev r := by
  ext k l
  rw [conjTranspose_apply, reversal, boxMatrix_apply, boxMatrix_apply, ← basisInner_basis_right,
    ← basisInner_basis_left, ← hb, ← hb]
  change haarInner μ hD hU (inversion D (b k)) (b l) = haarInner μ hD hU (b k) (inversion D (b l))
  rw [← haarInner_inversion (b k), inversion_inversion]

variable (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')

include hT hTh hev hb hD

/-- **The splitting is an isometry**, for both directions. -/
theorem cutMatrixDir_conjTranspose_mul_self (ρ : Bool) :
    (cutMatrixDir b hU ev r ρ)ᴴ * cutMatrixDir b hU ev r ρ = 1 := by
  have h := cutMatrix_conjTranspose_mul_self (r := r) hT hTh hev hb
  cases ρ
  · exact h
  · simp only [cutMatrixDir, ite_true]
    rw [conjTranspose_mul, reversal_conjTranspose hb, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (cutMatrix b hU ev r), h, Matrix.one_mul, reversal_mul_self hT hev]

omit [DecidableEq κ] in
/-- **The range of the splitting**, for both directions. -/
theorem exists_cutMatrixDir_mul_conjTranspose (ρ : Bool) :
    ∃ (F : Finset κ) (Q : F → Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ),
      cutMatrixDir b hU ev r ρ * (cutMatrixDir b hU ev r ρ)ᴴ =
        ∑ i, Q i ⊗ₖ conjMatrix (Q i) := by
  classical
  obtain ⟨F, Q, h⟩ := exists_cutMatrix_mul_conjTranspose (r := r) hT hTh hev hb
  refine ⟨F, Q, ?_⟩
  cases ρ
  · exact h
  · simp only [cutMatrixDir, ite_true]
    rw [conjTranspose_mul, reversal_conjTranspose hb, Matrix.mul_assoc,
      ← Matrix.mul_assoc (reversal b ev r), reversal_mul_self hT hev, Matrix.one_mul, h]

end Haar

end RepFunctions

end LGT

end
