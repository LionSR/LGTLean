/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import LGTLean.Net.BasisCompression

/-!
# The truncation of a gauge link to a finite part of an orthonormal basis

Let `ℓ` be a gauge link on a space with the basis `b`, for example the states `|j m n⟩` of all
representations of a compact group, and `ι : X → κ` an injective map from a finite set whose range
is preserved by the left and right translations, for example the states of finitely many
representations. The compressions of the translations and of the link variables form a gauge link on
`ℂ^X`, with the same transformation laws (`LGT.GaugeLink.compress`). The truncated link variable is
not unitary, but if the link variable of `ℓ` is unitary, that is `U' U = 1` with `U'` the matrix of
adjoints, then the truncated one is a contraction as an `n × n` matrix of operators, of any
dimension `n` and for any truncation (`LGT.GaugeLink.isUnitaryLink_compress`).

Source: arXiv:1409.3085v2, `LGT.tex`, lines 569–573, for the transformation laws of a link truncated
in the representation basis.

## Main definitions

* `LGT.GaugeLink.compress` — the truncated link.
* `LGT.GaugeLink.IsUnitaryLink` — a link on `ℂ^X` with unitary translations, adjoint link variables
  and a link variable that is a contraction.

## Main results

* `LGT.GaugeLink.isUnitaryLink_compress`.
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace GaugeLink

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ M X : Type*} [AddCommGroup M] [Module ℂ M]

section Compress

variable (b : Module.Basis κ ℂ M) {ι : X → κ} (hι : Function.Injective ι)

private def compressHom (φ : G →* (Module.End ℂ M)ˣ)
    (h : ∀ g, PreservesRange b ι (φ g : Module.End ℂ M)) : G →* (Module.End ℂ (X →₀ ℂ))ˣ :=
  MonoidHom.toHomUnits
    { toFun g := basisCompression b hι (φ g)
      map_one' := by rw [map_one, Units.val_one, basisCompression_one]
      map_mul' g g' := by rw [map_mul, Units.val_mul, basisCompression_mul_of_left hι (h g)] }

private theorem conj_compressHom {φ : G →* (Module.End ℂ M)ˣ}
    (h : ∀ g, PreservesRange b ι (φ g : Module.End ℂ M)) {g : G}
    {A B : Matrix n n (Module.End ℂ M)} (hAB : (conjAlgEquiv ℂ (φ g)).mapMatrix A = B) :
    (conjAlgEquiv ℂ (compressHom b hι φ h g)).mapMatrix (A.map (basisCompression b hι)) =
      B.map (basisCompression b hι) := by
  ext i j : 1
  rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
  refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
  change basisCompression b hι (φ g) * _ = _ * basisCompression b hι (φ g)
  rw [← basisCompression_mul_of_left hι (h g), ← basisCompression_mul_of_right hι (h g), ← hAB,
    AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_apply, mul_assoc, mul_assoc,
    Units.inv_mul, mul_one]

private theorem map_liftMatrix_mul (z : Matrix n n ℂ) (A : Matrix n n (Module.End ℂ M)) :
    (liftMatrix (Module.End ℂ M) z * A).map (basisCompression b hι) =
      liftMatrix (Module.End ℂ (X →₀ ℂ)) z * A.map (basisCompression b hι) := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.mul_apply, liftMatrix_apply, ← Algebra.smul_def, map_sum,
    map_smul]

private theorem map_mul_liftMatrix (z : Matrix n n ℂ) (A : Matrix n n (Module.End ℂ M)) :
    (A * liftMatrix (Module.End ℂ M) z).map (basisCompression b hι) =
      A.map (basisCompression b hι) * liftMatrix (Module.End ℂ (X →₀ ℂ)) z := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.mul_apply, liftMatrix_apply, ← Algebra.commutes,
    ← Algebra.smul_def, map_sum, map_smul]

variable (ℓ : GaugeLink D (Module.End ℂ M))
  (hL : ∀ g, PreservesRange b ι (ℓ.left g : Module.End ℂ M))
  (hR : ∀ g, PreservesRange b ι (ℓ.right g : Module.End ℂ M))

/-- **The truncation of a gauge link** to the span of the basis vectors `b_{ι x}`, which the left
and right translations preserve. Source: arXiv:1409.3085v2, lines 569–573. -/
def compress : GaugeLink D (Module.End ℂ (X →₀ ℂ)) where
  left := compressHom b hι ℓ.left hL
  right := compressHom b hι ℓ.right hR
  left_right_commute g h := Units.ext <| by
    change basisCompression b hι _ * basisCompression b hι _ =
      basisCompression b hι _ * basisCompression b hι _
    rw [← basisCompression_mul_of_left hι (hL g), ← basisCompression_mul_of_left hι (hR h),
      ← Units.val_mul, ← Units.val_mul, (ℓ.left_right_commute g h).eq]
  U := ℓ.U.map (basisCompression b hι)
  Urev := ℓ.Urev.map (basisCompression b hι)
  left_U g := (conj_compressHom b hι hL (ℓ.left_U g)).trans (map_liftMatrix_mul b hι _ _)
  right_U g := (conj_compressHom b hι hR (ℓ.right_U g)).trans (map_mul_liftMatrix b hι _ _)
  left_Urev g := (conj_compressHom b hι hL (ℓ.left_Urev g)).trans (map_mul_liftMatrix b hι _ _)
  right_Urev g := (conj_compressHom b hι hR (ℓ.right_Urev g)).trans (map_liftMatrix_mul b hι _ _)

theorem compress_left (g : G) :
    ((ℓ.compress b hι hL hR).left g : Module.End ℂ (X →₀ ℂ)) =
      basisCompression b hι (ℓ.left g) := rfl

theorem compress_right (g : G) :
    ((ℓ.compress b hι hL hR).right g : Module.End ℂ (X →₀ ℂ)) =
      basisCompression b hι (ℓ.right g) := rfl

theorem compress_U (i j : n) :
    (ℓ.compress b hι hL hR).U i j = basisCompression b hι (ℓ.U i j) := rfl

theorem compress_Urev (i j : n) :
    (ℓ.compress b hι hL hR).Urev i j = basisCompression b hι (ℓ.Urev i j) := rfl

end Compress

open scoped Matrix.Norms.L2Operator in
/-- **A link on `ℂ^X` with unitary translations and a contractive link variable**: in the basis of
`ℂ^X` the matrix of `Θ_{g⁻¹}` is the adjoint of that of `Θ_g`, for left and right translations,
that of `U'_{ba}` is the adjoint of that of `U_{ab}`, and the matrix `⟨x|U_{ab}|y⟩` of the link
variable on `ℂⁿ ⊗ ℂ^X` has operator norm at most one. -/
structure IsUnitaryLink [Fintype X] [DecidableEq X]
    (ℓ : GaugeLink D (Module.End ℂ (X →₀ ℂ))) : Prop where
  /-- The left translations are unitary. -/
  left : ∀ g x y, (ℓ.left g⁻¹ : Module.End ℂ (X →₀ ℂ)) (Finsupp.single y 1) x =
    star ((ℓ.left g : Module.End ℂ (X →₀ ℂ)) (Finsupp.single x 1) y)
  /-- The right translations are unitary. -/
  right : ∀ g x y, (ℓ.right g⁻¹ : Module.End ℂ (X →₀ ℂ)) (Finsupp.single y 1) x =
    star ((ℓ.right g : Module.End ℂ (X →₀ ℂ)) (Finsupp.single x 1) y)
  /-- The reverse link variables are the adjoints. -/
  Urev : ∀ a c x y, ℓ.Urev c a (Finsupp.single y 1) x = star (ℓ.U a c (Finsupp.single x 1) y)
  /-- The link variable is a contraction. -/
  norm_U_le_one : ‖(Matrix.of fun p q ↦ ℓ.U p.1 q.1 (Finsupp.single q.2 1) p.2 :
    Matrix (n × X) (n × X) ℂ)‖ ≤ 1

/-- **Every truncation of a unitary link is a link with unitary translations and a contractive link
variable.** -/
theorem isUnitaryLink_compress [Fintype X] [DecidableEq X] {b : Module.Basis κ ℂ M} {ι : X → κ}
    (hι : Function.Injective ι) {ℓ : GaugeLink D (Module.End ℂ M)}
    (hL : ∀ g, PreservesRange b ι (ℓ.left g : Module.End ℂ M))
    (hR : ∀ g, PreservesRange b ι (ℓ.right g : Module.End ℂ M))
    (hL' : ∀ g, IsAdjoint b (ℓ.left g : Module.End ℂ M) (ℓ.left g⁻¹ : (Module.End ℂ M)ˣ))
    (hR' : ∀ g, IsAdjoint b (ℓ.right g : Module.End ℂ M) (ℓ.right g⁻¹ : (Module.End ℂ M)ˣ))
    (hU : ∀ i j, IsAdjoint b (ℓ.U i j) (ℓ.Urev j i)) (h1 : ℓ.Urev * ℓ.U = 1) :
    (ℓ.compress b hι hL hR).IsUnitaryLink where
  left g x y := basisCompression_adjoint hι (hL' g) x y
  right g x y := basisCompression_adjoint hι (hR' g) x y
  Urev i j x y := basisCompression_adjoint hι (hU i j) x y
  norm_U_le_one := l2_opNorm_basisCompression_le_one hι hU h1

end GaugeLink

end LGT
