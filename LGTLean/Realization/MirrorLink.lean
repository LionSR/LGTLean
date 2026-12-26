/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Realization.CompactRegularRep
import LGTLean.Realization.RepresentativeFunctionsCasimir
import LGTLean.Realization.RepresentativeFunctionsHaar

/-!
# The mirror image of a link

A reflection of a lattice maps the wave function `f(U)` of a link to the complex conjugate function
on the image of the link. A link parallel to the plane keeps its direction, and one perpendicular to
the plane is reversed, `f(U) ↦ conj f(U⁻¹)`. In the abstract theorem on reflection positivity
(`LGTLean/Net/ReflectionPositivity.lean`) the image of an operator `A` is the complex conjugate `Ā`
of its **matrix in an orthonormal basis `b`** (`LGT.conjEnd`), which is not conjugation of
functions. The two differ by a unitary operator (`LGT.RepFunctions.mirrorLink`), and

`mirrorLink (A' f) = Ā (mirrorLink f)`

whenever `A'` is `A` conjugated with the reflection of functions
(`LGT.RepFunctions.IsMirror.mirrorLink`). The pairs `A`, `A'` are

| | same direction | reversed |
|---|---|---|
| `A' = U_{ab}` | `A = (U†)_{ba}` | `A = U_{ba}` |
| `A'` a left translation | the same | the right translation |
| `A' = E²` | `A = E²` | `A = E²` |

This is used with `LGTLean/Realization/SplitLink.lean`, see
`docs/conjectures/chiral_order_temperature.md`.
-/

open ManyBody MeasureTheory

noncomputable section

namespace LGT

/-! ### Complex conjugation in a basis -/

section ConjBasis

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- The vector with the complex conjugate coefficients in the basis `b`. -/
def conjVec : M →ₗ⋆[ℂ] M where
  toFun x := b.repr.symm ((b.repr x).mapRange star (star_zero ℂ))
  map_add' x y := b.repr.injective <| Finsupp.ext fun k ↦ by simp
  map_smul' c x := b.repr.injective <| Finsupp.ext fun k ↦ by simp

@[simp]
theorem repr_conjVec (x : M) (k : κ) : b.repr (conjVec b x) k = star (b.repr x k) := by
  simp [conjVec]

@[simp]
theorem conjVec_conjVec (x : M) : conjVec b (conjVec b x) = x :=
  b.repr.injective <| Finsupp.ext fun k ↦ by simp

@[simp]
theorem conjVec_basis (k : κ) : conjVec b (b k) = b k := by
  classical
  refine b.repr.injective <| Finsupp.ext fun l ↦ ?_
  rw [repr_conjVec, b.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

theorem basisInner_conjVec (x y : M) :
    basisInner b (conjVec b x) (conjVec b y) = star (basisInner b x y) := by
  classical
  rw [basisInner_eq_sum b (s := (b.repr x).support ∪ (b.repr (conjVec b x)).support)
      Finset.subset_union_right,
    basisInner_eq_sum b (s := (b.repr x).support ∪ (b.repr (conjVec b x)).support)
      Finset.subset_union_left, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- **The operator with the complex conjugate matrix** in the basis `b`. -/
def conjEnd (A : Module.End ℂ M) : Module.End ℂ M where
  toFun x := conjVec b (A (conjVec b x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp

theorem conjEnd_apply (A : Module.End ℂ M) (x : M) :
    conjEnd b A x = conjVec b (A (conjVec b x)) := rfl

/-- The matrix of `conjEnd b A` is the complex conjugate of that of `A`. -/
theorem repr_conjEnd (A : Module.End ℂ M) (k l : κ) :
    b.repr (conjEnd b A (b l)) k = star (b.repr (A (b l)) k) := by
  rw [conjEnd_apply, repr_conjVec, conjVec_basis]

theorem conjEnd_mul (A B : Module.End ℂ M) : conjEnd b (A * B) = conjEnd b A * conjEnd b B :=
  LinearMap.ext fun x ↦ by simp [conjEnd_apply]

theorem conjEnd_one : conjEnd b (1 : Module.End ℂ M) = 1 :=
  LinearMap.ext fun x ↦ by simp [conjEnd_apply]

end ConjBasis

namespace RepFunctions

section Mirror

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (φ : Space D →ₐ[ℂ] Space D)

/-- **The mirror image of a link**: complex conjugation of the functions and then of the
coefficients in the basis `b`. The map `φ` is the identity for a link that keeps its direction and
the inversion for one that is reversed. -/
def mirrorLink : Module.End ℂ (Space D) where
  toFun f := conjVec b (conj hU (φ f))
  map_add' f f' := by rw [map_add, conj_add, map_add]
  map_smul' c f := by rw [map_smul, conj_smul, map_smulₛₗ]; simp

theorem mirrorLink_apply (f : Space D) : mirrorLink b hU φ f = conjVec b (conj hU (φ f)) := rfl

/-- `A'` is the operator `A` conjugated with the reflection of the functions. -/
def IsMirror (A A' : Module.End ℂ (Space D)) : Prop :=
  ∀ f, conj hU (φ (A' f)) = A (conj hU (φ f))

variable {b hU φ}

/-- **The mirror image maps `A'` to the operator with the complex conjugate matrix of `A`.** -/
theorem IsMirror.mirrorLink {A A' : Module.End ℂ (Space D)} (h : IsMirror hU φ A A')
    (f : Space D) : mirrorLink b hU φ (A' f) = conjEnd b A (mirrorLink b hU φ f) := by
  rw [mirrorLink_apply, h, mirrorLink_apply, conjEnd_apply, conjVec_conjVec]

theorem IsMirror.mul {A A' B B' : Module.End ℂ (Space D)} (hA : IsMirror hU φ A A')
    (hB : IsMirror hU φ B B') : IsMirror hU φ (A * B) (A' * B') := fun f ↦ by
  rw [mul_apply_eq_comp, hA, hB, mul_apply_eq_comp]

/-! ### Links that keep their direction -/

theorem isMirror_linkU (i j : n) :
    IsMirror hU (AlgHom.id ℂ (Space D)) (linkUrev D j i) (linkU D i j) := fun f ↦ by
  change conj hU (coeff D i j * f) = coeffInv D j i * conj hU f
  rw [conj_mul, conj_coeff]

theorem isMirror_linkUrev (i j : n) :
    IsMirror hU (AlgHom.id ℂ (Space D)) (linkU D j i) (linkUrev D i j) := fun f ↦ by
  change conj hU (coeffInv D i j * f) = coeff D j i * conj hU f
  rw [conj_mul, conj_coeffInv]

theorem isMirror_leftHom (g : G) :
    IsMirror hU (AlgHom.id ℂ (Space D)) (leftHom D g) (leftHom D g) := fun f ↦
  ext fun x ↦ by simp

theorem isMirror_rightHom (g : G) :
    IsMirror hU (AlgHom.id ℂ (Space D)) (rightHom D g) (rightHom D g) := fun f ↦
  ext fun x ↦ by simp

/-! ### Links that are reversed -/

theorem isMirror_linkU_inversion (i j : n) :
    IsMirror hU (inversion D) (linkU D j i) (linkU D i j) := fun f ↦ by
  change conj hU (inversion D (coeff D i j * f)) = coeff D j i * conj hU (inversion D f)
  rw [map_mul, conj_mul, inversion_coeff, conj_coeffInv]

theorem isMirror_linkUrev_inversion (i j : n) :
    IsMirror hU (inversion D) (linkUrev D j i) (linkUrev D i j) := fun f ↦ by
  change conj hU (inversion D (coeffInv D i j * f)) = coeffInv D j i * conj hU (inversion D f)
  rw [map_mul, conj_mul, inversion_coeffInv, conj_coeff]

theorem isMirror_leftHom_inversion (g : G) :
    IsMirror hU (inversion D) (rightHom D g) (leftHom D g) := fun f ↦
  ext fun x ↦ by simp

theorem isMirror_rightHom_inversion (g : G) :
    IsMirror hU (inversion D) (leftHom D g) (rightHom D g) := fun f ↦
  ext fun x ↦ by simp

/-! ### The electric energy -/

variable {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

theorem casimir_conj (hTh : ∀ a, (T a).val.IsHermitian) (f : Space D) :
    casimir T (conj hU f) = conj hU (casimir T f) := by
  have h1 : ∀ s : Finset ι, ∀ F : ι → Space D, conj hU (∑ a ∈ s, F a) = ∑ a ∈ s, conj hU (F a) :=
    fun s F ↦ ext fun g ↦ by simp [sum_apply]
  have h2 : ∀ f, conj hU (-f) = -conj hU f := fun f ↦ ext fun g ↦ by simp
  rw [casimir_apply, casimir_apply, h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [leftGen_conj hU (hTh a), map_neg, leftGen_conj hU (hTh a), neg_neg]

theorem isMirror_casimir (hTh : ∀ a, (T a).val.IsHermitian) :
    IsMirror hU (AlgHom.id ℂ (Space D)) (casimir T) (casimir T) := fun f ↦
  (casimir_conj hTh f).symm

theorem isMirror_casimir_inversion [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) :
    IsMirror hU (inversion D) (casimir T) (casimir T) := fun f ↦ by
  rw [casimir_conj hTh]
  congr 1
  have h1 := LinearMap.congr_fun (sum_rightGen_mul_self hT) (inversion D f)
  rw [← h1, casimir_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_apply_eq_comp, rightGen_apply, rightGen_apply, inversion_inversion, inversion_inversion]

end Mirror

/-! ### The mirror image is an isometry -/

section Isometry

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)}

omit [μ.IsMulLeftInvariant] in
theorem basisInner_mirrorLink (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    {φ : Space D →ₐ[ℂ] Space D}
    (hφ : ∀ f f', haarInner μ hD hU (φ f) (φ f') = haarInner μ hD hU f f') (f f' : Space D) :
    basisInner b (mirrorLink b hU φ f) (mirrorLink b hU φ f') = basisInner b f f' := by
  rw [mirrorLink_apply, mirrorLink_apply, basisInner_conjVec, ← hb, ← hb, ← hφ f f',
    star_haarInner, haarInner_eq, haarInner_eq]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp [mul_comm]

/-- The inversion of the group is unitary. -/
theorem haarInner_inversion (f f' : Space D) :
    haarInner μ hD hU (inversion D f) (inversion D f') = haarInner μ hD hU f f' := by
  rw [haarInner_eq, haarInner_eq]
  exact integral_inv_eq_self (fun g ↦ star (f.val g) * f'.val g) μ

omit [μ.IsMulLeftInvariant] in
/-- **The mirror image of a link is an isometry**, with and without reversal of the link. -/
theorem basisInner_mirrorLink_id (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (f f' : Space D) : basisInner b (mirrorLink b hU (AlgHom.id ℂ _) f)
      (mirrorLink b hU (AlgHom.id ℂ _) f') = basisInner b f f' :=
  basisInner_mirrorLink hb (φ := AlgHom.id ℂ (Space D))
    (fun f f' ↦ by rw [AlgHom.id_apply, AlgHom.id_apply]) f f'

theorem basisInner_mirrorLink_inversion
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (f f' : Space D) :
    basisInner b (mirrorLink b hU (inversion D) f) (mirrorLink b hU (inversion D) f') =
      basisInner b f f' :=
  basisInner_mirrorLink hb haarInner_inversion f f'

end Isometry

end RepFunctions

end LGT

end
