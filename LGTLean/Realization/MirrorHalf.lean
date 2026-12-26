/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CutLink
import LGTLean.Realization.MirrorFermions

/-!
# The mirror image of one half of a lattice

One half of a lattice has vertices `V` with fermions and links `E`, whose states are restricted to
an electric energy of at most `r`. Its mirror image is a unitary matrix `M`
(`LGT.RepFunctions.mirrorHalf`), the product of the exchange of particles and holes at the vertices
and of the mirror images of the links, some of which are reversed.

An operator `B'` is the **mirror image** of `B` (`LGT.IsReflected`) if `B̄ M = M B'`. This relation
is compatible with sums, products and multiples with complex conjugate factors, so that it has to be
checked on generators only:

* `ψ_{v,a}` and `ψ†_{v,a}` are exchanged (`isReflected_c`, `isReflected_cdag`);
* the link variables go to those of the mirror image, `U_{ij} ↦ (U†)_{ji}` for a link that keeps its
  direction and `U_{ij} ↦ U_{ji}` for one that is reversed (`isReflected_linkU`, …);
* the electric energies and the gauge transformations with `det D = 1` go to themselves, with the
  two ends exchanged for a reversed link.

The restriction to the cutoff is exact.
-/

open Matrix MeasureTheory ManyBody
open scoped Kronecker

noncomputable section

namespace LGT

/-! ### Mirror images of operators -/

section Reflected

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **`B'` is the mirror image of `B`** for the unitary matrix `M`. -/
def IsReflected (M B B' : Matrix X X ℂ) : Prop := conjMatrix B * M = M * B'

namespace IsReflected

variable {M A A' B B' : Matrix X X ℂ}

omit [DecidableEq X] in
theorem mul (hA : IsReflected M A A') (hB : IsReflected M B B') :
    IsReflected M (A * B) (A' * B') := by
  unfold IsReflected at hA hB ⊢
  rw [conjMatrix_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

theorem one : IsReflected M 1 1 := by
  rw [IsReflected, conjMatrix_one, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq X] in
theorem add (hA : IsReflected M A A') (hB : IsReflected M B B') :
    IsReflected M (A + B) (A' + B') := by
  unfold IsReflected at hA hB ⊢
  rw [Matrix.mul_add, ← hA, ← hB, ← Matrix.add_mul]
  congr 1
  ext i j
  simp

omit [DecidableEq X] in
/-- The reflection is antilinear. -/
theorem smul (hA : IsReflected M A A') (c : ℂ) : IsReflected M (c • A) (star c • A') := by
  unfold IsReflected at hA ⊢
  rw [Matrix.mul_smul, ← hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  simp

omit [DecidableEq X] in
theorem sum {ι : Type*} (s : Finset ι) {A A' : ι → Matrix X X ℂ}
    (h : ∀ i ∈ s, IsReflected M (A i) (A' i)) : IsReflected M (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  unfold IsReflected
  rw [conjMatrix_sum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl h

end IsReflected

end Reflected

namespace RepFunctions

/-! ### The mirror image of a link below the cutoff -/

section Link

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {r : ℝ}

/-- The map of the group under the mirror image: the inversion if the link is reversed. -/
def flipMap (D : G →* Matrix n n ℂ) (σ : Bool) : Space D →ₐ[ℂ] Space D :=
  if σ then inversion D else AlgHom.id ℂ (Space D)

/-- **The mirror image of a link** as a matrix on the states below the cutoff; the link is reversed
for `σ = true`. -/
def mirrorMatrix (ev : κ → ℝ) (r : ℝ) (σ : Bool) :
    Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ :=
  boxMatrix b (ev · ≤ r) (mirrorLink b hU (flipMap D σ))

variable {b hU}

theorem repr_eq_zero_of_casimir_eq (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {f : Space D}
    {t : ℝ} (hf : casimir T f = (t : ℂ) • f) {k : κ} (h : ev k ≠ t) : b.repr f k = 0 := by
  classical
  have h2 : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ casimir T =
      (ev k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
    change b.repr (casimir T (b j)) k = (ev k : ℂ) * b.repr (b j) k
    rw [hev, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hj
    · rw [hj]
    · rw [mul_zero, mul_zero]
  have h3 : b.repr (casimir T f) k = (ev k : ℂ) * b.repr f k := LinearMap.congr_fun h2 f
  rw [hf, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
  by_contra h0
  exact h (Complex.ofReal_injective (mul_right_cancel₀ h0 h3)).symm

/-- The mirror image of a link has the same energy. -/
theorem repr_mirrorLink_eq_zero [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (σ : Bool)
    {k l : κ} (h : ev k ≠ ev l) : b.repr (mirrorLink b hU (flipMap D σ) (b l)) k = 0 := by
  have h1 : IsMirror hU (flipMap D σ) (casimir T) (casimir T) := by
    cases σ
    · exact isMirror_casimir hTh
    · exact isMirror_casimir_inversion hT hTh
  have h2 := h1.mirrorLink (b := b) (b l)
  have hA : ∀ k, conjEnd b (casimir T) (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [conjEnd_apply, conjVec_basis, hev, map_smulₛₗ, conjVec_basis]
    simp
  have h3 : conjEnd b (casimir T) = casimir T := b.ext fun k ↦ by rw [hA, hev]
  rw [hev, map_smul, h3] at h2
  exact repr_eq_zero_of_casimir_eq hev h2.symm h

variable [Fintype {k // ev k ≤ r}]

/-- The coefficients of an image, for a vector below the cutoff. -/
theorem repr_apply_eq_sum {f : Space D} (hf : ∀ k, ¬ ev k ≤ r → b.repr f k = 0)
    (A : Module.End ℂ (Space D)) (k : {k // ev k ≤ r}) :
    b.repr (A f) k = ∑ j, boxMatrix b (ev · ≤ r) A k j * b.repr f j := by
  have h1 := eq_sum_of_repr_eq_zero (b := b) (p := (ev · ≤ r)) hf
  have h2 := map_sum (Finsupp.lapply (k : κ) ∘ₗ b.repr.toLinearMap ∘ₗ A)
    (fun j : {k // ev k ≤ r} ↦ b.repr f j • b j) Finset.univ
  rw [← h1] at h2
  refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  change b.repr (A (b.repr f j • b j)) k = _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The mirror image of an arbitrary state, at the states below the cutoff. -/
theorem repr_mirrorLink [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (σ : Bool)
    (f : Space D) (k : {k // ev k ≤ r}) :
    b.repr (mirrorLink b hU (flipMap D σ) f) k =
      ∑ j, mirrorMatrix b hU ev r σ k j * b.repr f j := by
  classical
  have h : Finsupp.lapply (k : κ) ∘ₗ b.repr.toLinearMap ∘ₗ mirrorLink b hU (flipMap D σ) =
      ∑ j : {k // ev k ≤ r}, mirrorMatrix b hU ev r σ k j •
        (Finsupp.lapply (j : κ) ∘ₗ b.repr.toLinearMap) := b.ext fun l ↦ by
    rw [LinearMap.sum_apply]
    change b.repr (mirrorLink b hU (flipMap D σ) (b l)) k =
      ∑ j : {k // ev k ≤ r}, mirrorMatrix b hU ev r σ k j * b.repr (b l) j
    simp only [b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hl : ev l ≤ r
    · rw [Finset.sum_eq_single (⟨l, hl⟩ : {k // ev k ≤ r})
        (fun k _ hk ↦ ite_eq_right fun h1 ↦ hk (Subtype.ext h1.symm))
        (fun h1 ↦ absurd (Finset.mem_univ _) h1), ite_eq_left rfl]
      rfl
    · rw [repr_mirrorLink_eq_zero hT hTh hev σ fun h1 ↦ hl (h1 ▸ k.property)]
      refine (Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_).symm
      rintro rfl
      exact hl k.property
  have h1 := LinearMap.congr_fun h f
  rw [LinearMap.sum_apply] at h1
  exact h1

/-- **The operators of a link and their mirror images**, below the cutoff. -/
theorem isReflected_boxMatrix [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {σ : Bool}
    {A A' : Module.End ℂ (Space D)} (h : IsMirror hU (flipMap D σ) A A') :
    IsReflected (mirrorMatrix b hU ev r σ) (boxMatrix b (ev · ≤ r) A)
      (boxMatrix b (ev · ≤ r) A') := by
  ext k l
  have h1 := h.mirrorLink (b := b) (b l)
  have h2 := repr_mirrorLink (hU := hU) hT hTh hev σ (A' (b l)) k
  rw [h1, repr_apply_eq_sum fun k hk ↦ repr_mirrorLink_eq_zero hT hTh hev σ fun h3 ↦
    hk (h3 ▸ l.property), boxMatrix_conjEnd] at h2
  exact h2

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D}

include hD in
theorem mirrorMatrix_conjTranspose_mul_self [DecidableEq κ] [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (σ : Bool) :
    (mirrorMatrix b hU ev r σ)ᴴ * mirrorMatrix b hU ev r σ = 1 := by
  ext l l'
  have hφ : ∀ f f', haarInner μ hD hU (flipMap D σ f) (flipMap D σ f') =
      haarInner μ hD hU f f' := by
    cases σ
    · exact fun f f' ↦ rfl
    · exact haarInner_inversion
  have h1 := basisInner_mirrorLink hb hφ (b l) (b l')
  conv_lhs at h1 =>
    rw [eq_sum_of_repr_eq_zero (b := b) (p := (ev · ≤ r)) (x := mirrorLink b hU _ (b l)) fun k hk ↦
      repr_mirrorLink_eq_zero hT hTh hev σ fun h3 ↦ hk (h3 ▸ l.property)]
  rw [map_sum, LinearMap.sum_apply] at h1
  rw [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) (h1.trans ?_)
  · rw [map_smulₛₗ, LinearMap.smul_apply, basisInner_basis_left]
    rfl
  · rw [basisInner_basis_left, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp [Subtype.ext_iff, eq_comm]

end Link

/-! ### One half of a lattice -/

section Half

open FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (ev : κ → ℝ) (r : ℝ) {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (rk : V → ℕ) (σ : E → Bool)

/-- An operator of the fermions, on the states of one half of a lattice. -/
def vertexPart (A : Matrix (V → Finset n) (V → Finset n) ℂ) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  A ⊗ₖ 1

/-- An operator of the link `e`, on the states of one half of a lattice. -/
def linkPart (e : E) (A : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  1 ⊗ₖ piKronecker fun e' ↦ if e' = e then A else 1

/-- **The mirror image of one half of a lattice.** -/
def mirrorHalf :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  mirrorVertices n rk ⊗ₖ piKronecker fun e ↦ mirrorMatrix b hU ev r (σ e)

variable {b hU ev r rk σ} [Fintype {k // ev k ≤ r}]

theorem isReflected_vertexPart {A A' : Matrix (V → Finset n) (V → Finset n) ℂ}
    (h : conjMatrix A * mirrorVertices n rk = mirrorVertices n rk * A') :
    IsReflected (mirrorHalf b hU ev r rk σ) (vertexPart ev r A) (vertexPart ev r A') := by
  have h1 : conjMatrix (vertexPart (E := E) ev r A) = conjMatrix A ⊗ₖ 1 := by
    ext p q
    simp only [vertexPart, conjMatrix_apply, kroneckerMap_apply, star_mul', Matrix.one_apply]
    split_ifs <;> simp
  rw [IsReflected, h1, mirrorHalf, vertexPart, ← mul_kronecker_mul, ← mul_kronecker_mul, h,
    Matrix.one_mul, Matrix.mul_one]

theorem isReflected_linkPart {e : E} {A A' : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ}
    (h : IsReflected (mirrorMatrix b hU ev r (σ e)) A A') :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ) (linkPart ev r e A) (linkPart ev r e A') := by
  have h1 : conjMatrix (linkPart (V := V) (n := n) ev r e A) =
      1 ⊗ₖ piKronecker fun e' ↦ if e' = e then conjMatrix A else 1 := by
    ext p q
    simp only [linkPart, conjMatrix_apply, kroneckerMap_apply, star_mul', piKronecker_apply,
      star_prod]
    congr 1
    · rw [Matrix.one_apply]
      split_ifs <;> simp
    · refine Finset.prod_congr rfl fun e' _ ↦ ?_
      split_ifs
      · rfl
      · rw [Matrix.one_apply]
        split_ifs <;> simp
  rw [IsReflected, h1, mirrorHalf, linkPart, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (congrArg _ (funext fun e' ↦ ?_))
  split_ifs with he
  · rw [he]
    exact h
  · rw [Matrix.one_mul, Matrix.mul_one]

/-- **An annihilation operator goes to a creation operator.** -/
theorem isReflected_c (v : V) (a : n) : IsReflected (mirrorHalf b hU ev r rk σ)
    (vertexPart ev r (stringMatrix rk v (cdag a))) (vertexPart ev r (stringMatrix rk v (c a))) :=
  isReflected_vertexPart (by
    rw [conjMatrix_stringMatrix rk v (conjEnd_cdag a), mirrorVertices_mul_c])

/-- **A creation operator goes to an annihilation operator.** -/
theorem isReflected_cdag (v : V) (a : n) : IsReflected (mirrorHalf b hU ev r rk σ)
    (vertexPart ev r (stringMatrix rk v (c a))) (vertexPart ev r (stringMatrix rk v (cdag a))) :=
  isReflected_vertexPart (by
    rw [conjMatrix_stringMatrix rk v (conjEnd_c a), mirrorVertices_mul_cdag])

/-- **The gauge transformations of the fermions**, of determinant one. -/
theorem isReflected_secondQ (hdet : ∀ g, (D g).det = 1) (v : V) (g : G) :
    IsReflected (mirrorHalf b hU ev r rk σ) (vertexPart ev r (siteMatrix v (secondQ (D g))))
      (vertexPart ev r (siteMatrix v (secondQ (D g)))) :=
  isReflected_vertexPart (mirrorVertices_mul_secondQ rk v (hU g) (hdet g))

variable (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hT hTh hev

/-- An operator of a link and its mirror image, below the cutoff. -/
theorem isReflected_linkPart_boxMatrix {e : E} {A A' : Module.End ℂ (Space D)}
    (h : IsMirror hU (flipMap D (σ e)) A A') :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ) (linkPart ev r e (boxMatrix b (ev · ≤ r) A))
      (linkPart ev r e (boxMatrix b (ev · ≤ r) A')) :=
  isReflected_linkPart (isReflected_boxMatrix hT hTh hev h)

/-- **The link variables**, for both directions of the mirror image. -/
theorem isReflected_linkU (e : E) (i j : n) :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ)
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (if σ e then linkU D j i else linkUrev D j i)))
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (linkU D i j))) := by
  refine isReflected_linkPart_boxMatrix hT hTh hev ?_
  cases σ e
  · exact isMirror_linkU i j
  · exact isMirror_linkU_inversion i j

/-- **The reversed link variables**, for both directions of the mirror image. -/
theorem isReflected_linkUrev (e : E) (i j : n) :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ)
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (if σ e then linkUrev D j i else linkU D j i)))
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (linkUrev D i j))) := by
  refine isReflected_linkPart_boxMatrix hT hTh hev ?_
  cases σ e
  · exact isMirror_linkUrev i j
  · exact isMirror_linkUrev_inversion i j

/-- **The electric energy.** -/
theorem isReflected_casimir (e : E) :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ)
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (casimir T)))
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (casimir T))) := by
  refine isReflected_linkPart_boxMatrix hT hTh hev ?_
  cases σ e
  · exact isMirror_casimir hTh
  · exact isMirror_casimir_inversion hT hTh

/-- **The gauge transformations at the source of the mirror image.** -/
theorem isReflected_leftHom (e : E) (g : G) :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ)
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (if σ e then rightHom D g else leftHom D g)))
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (leftHom D g))) := by
  refine isReflected_linkPart_boxMatrix hT hTh hev ?_
  cases σ e
  · exact isMirror_leftHom g
  · exact isMirror_leftHom_inversion g

/-- **The gauge transformations at the target of the mirror image.** -/
theorem isReflected_rightHom (e : E) (g : G) :
    IsReflected (mirrorHalf (V := V) b hU ev r rk σ)
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (if σ e then leftHom D g else rightHom D g)))
      (linkPart ev r e (boxMatrix b (ev · ≤ r) (rightHom D g))) := by
  refine isReflected_linkPart_boxMatrix hT hTh hev ?_
  cases σ e
  · exact isMirror_rightHom g
  · exact isMirror_rightHom_inversion g

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D}

include hD in
/-- **The mirror image of one half of a lattice is unitary.** -/
theorem mirrorHalf_conjTranspose_mul_self
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') :
    (mirrorHalf (V := V) b hU ev r rk σ)ᴴ * mirrorHalf b hU ev r rk σ = 1 := by
  rw [mirrorHalf, conjTranspose_kronecker, ← mul_kronecker_mul,
    mirrorVertices_conjTranspose_mul_self, conjTranspose_piKronecker, piKronecker_mul]
  simp only [mirrorMatrix_conjTranspose_mul_self hT hTh hev hb, piKronecker_one, one_kronecker_one]

end Half

end RepFunctions

end LGT

end
