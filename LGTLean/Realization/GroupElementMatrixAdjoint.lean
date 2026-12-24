/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementMatrix
import LGTLean.Realization.HardCoreFermion
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Hermitian conjugates on the configuration matrices

In the gauge system of a finite group on the matrices of the configurations
(`LGT.GroupElement.matrixSystem`), an operator `K` of the vertex `v` is the matrix whose entry at
the configurations `(q, q')` is the matrix entry `⟨q_v|K|q'_v⟩` of `K` when `q` and `q'` agree away
from `v`, and `0` otherwise (`LGT.GroupElement.matrixSystem_matterEmb_apply`), and similarly for a
link (`LGT.GroupElement.matrixSystem_linkEmb_apply`). The product basis is orthonormal for the
matrix adjoint, so the embeddings commute with Hermitian conjugation: if the matrix of `K'` in
the basis of the site is the conjugate transpose of that of `K`, then the embedded `K'` is the
conjugate transpose of the embedded `K` (`LGT.GroupElement.conjTranspose_matrixSystem_matterEmb`,
`LGT.GroupElement.conjTranspose_matrixSystem_linkEmb`).

For a two-state fermionic site the creation operator is the adjoint of the annihilation operator,
and the number operator and the parity are self-adjoint, in this sense. So on the configuration
matrices `ψ†_x` is the conjugate transpose of `ψ_x`, as in the source.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`, the
Hamiltonian with its Hermitian conjugates (lines 389–425) and the group-element basis
(lines 220–231).

## Main results

* `ManyBody.siteEnd_basisVec_eq_sum` — an operator of one site on a product basis state.
* `LGT.GroupElement.matrixSystem_matterEmb_apply`,
  `LGT.GroupElement.matrixSystem_linkEmb_apply` — the entries of the embedded operators.
* `LGT.GroupElement.matrixSystem_matterEmb_diagEnd`,
  `LGT.GroupElement.matrixSystem_jwStringOn_diagEnd` — diagonal operators of the vertices, and
  their products over a set of vertices, are diagonal matrices.
* `LGT.GroupElement.conjTranspose_matrixSystem_matterEmb`,
  `LGT.GroupElement.conjTranspose_matrixSystem_linkEmb` — the embeddings commute with the adjoint.
* `LGT.HardCoreBoson.create_single_apply_eq_star` — `a†` is the adjoint of `a` on a site.
-/

open scoped TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {XM : V → Type*} [∀ v, Fintype (XM v)]
  [∀ v, DecidableEq (XM v)]
  (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- **The entries of an operator of a vertex**: the entry of `K` at the vertex `v` between the
configurations `q` and `q'` is `⟨q_v|K|q'_v⟩` when `q` and `q'` agree on the links and on every
other vertex, and `0` otherwise. -/
theorem matrixSystem_matterEmb_apply (v : V) (K : Module.End 𝕜 (XM v →₀ 𝕜))
    (q q' : (E → G) × (∀ v, XM v)) :
    (matrixSystem Λ matter).matterEmb v K q q' =
      if q.1 = q'.1 ∧ ∀ w, w ≠ v → q.2 w = q'.2 w then
        K (Finsupp.single (q'.2 v) 1) (q.2 v) else 0 :=
  configurationSystem_matterEmb_apply (XL := fun _ : E ↦ G) Λ _ matter v K q q'

/-- **The entries of an operator of a link**: the entry of `K` at the link `e` between the
configurations `q` and `q'` is `⟨q_e|K|q'_e⟩` when `q` and `q'` agree on the matter and on every
other link, and `0` otherwise. -/
theorem matrixSystem_linkEmb_apply (e : E) (K : Module.End 𝕜 (G →₀ 𝕜))
    (q q' : (E → G) × (∀ v, XM v)) :
    (matrixSystem Λ matter).linkEmb e K q q' =
      if q.2 = q'.2 ∧ ∀ f, f ≠ e → q.1 f = q'.1 f then
        K (Finsupp.single (q'.1 e) 1) (q.1 e) else 0 :=
  configurationSystem_linkEmb_apply (XL := fun _ : E ↦ G) Λ _ matter e K q q'

/-- **An operator of a vertex diagonal in its basis is a diagonal matrix**: `diagEnd f` at the
vertex `v` is the diagonal matrix of `(g, m) ↦ f (m v)`. -/
theorem matrixSystem_matterEmb_diagEnd (v : V) (f : XM v → 𝕜) :
    (matrixSystem Λ matter).matterEmb v (diagEnd f) = Matrix.diagonal fun q ↦ f (q.2 v) :=
  configurationSystem_matterEmb_diagEnd (XL := fun _ : E ↦ G) Λ _ matter v f

/-- **A product of diagonal operators of the vertices is a diagonal matrix**: `Π_{v ∈ s} f_v`
is the diagonal matrix of `(g, m) ↦ Π_{v ∈ s} f_v (m v)`. -/
theorem matrixSystem_jwStringOn_diagEnd (f : ∀ v, XM v → 𝕜) (s : Finset V) :
    (matrixSystem Λ matter).jwStringOn (fun v ↦ diagEnd (f v)) s =
      Matrix.diagonal fun q ↦ ∏ v ∈ s, f v (q.2 v) := by
  induction s using Finset.induction_on with
  | empty => simp [GaugeSystem.jwStringOn_empty]
  | insert a s ha ih =>
    rw [Finset.insert_eq, GaugeSystem.jwStringOn_union _ _ (Finset.disjoint_singleton_left.mpr ha),
      GaugeSystem.jwStringOn_singleton, ih, matrixSystem_matterEmb_diagEnd,
      Matrix.diagonal_mul_diagonal, ← Finset.insert_eq]
    simp only [Finset.prod_insert ha]

variable [StarRing 𝕜]

/-- **The operators of a vertex commute with the adjoint**: if the matrix of `K'` in the basis of
the vertex is the conjugate transpose of that of `K`, `⟨o|K'|o'⟩ = ⟨o'|K|o⟩*`, then on the
configuration matrices the operator `K'` at `v` is the conjugate transpose of `K` at `v`. -/
theorem conjTranspose_matrixSystem_matterEmb (v : V) {K K' : Module.End 𝕜 (XM v →₀ 𝕜)}
    (h : ∀ o o', K' (Finsupp.single o' 1) o = star (K (Finsupp.single o 1) o')) :
    ((matrixSystem Λ matter).matterEmb v K)ᴴ = (matrixSystem Λ matter).matterEmb v K' :=
  conjTranspose_configurationSystem_matterEmb (XL := fun _ : E ↦ G) Λ _ matter v h

/-- **The operators of a link commute with the adjoint**: if `⟨g|K'|g'⟩ = ⟨g'|K|g⟩*`, then on
the configuration matrices the operator `K'` at `e` is the conjugate transpose of `K` at `e`. -/
theorem conjTranspose_matrixSystem_linkEmb (e : E) {K K' : Module.End 𝕜 (G →₀ 𝕜)}
    (h : ∀ g g', K' (Finsupp.single g' 1) g = star (K (Finsupp.single g 1) g')) :
    ((matrixSystem Λ matter).linkEmb e K)ᴴ = (matrixSystem Λ matter).linkEmb e K' :=
  conjTranspose_configurationSystem_linkEmb (XL := fun _ : E ↦ G) Λ _ matter e h

/-- A diagonal operator of a vertex with self-conjugate eigenvalues is self-adjoint on the
configuration matrices. -/
theorem isHermitian_matrixSystem_matterEmb_diagEnd (v : V) {f : XM v → 𝕜}
    (hf : ∀ o, star (f o) = f o) :
    Matrix.IsHermitian ((matrixSystem Λ matter).matterEmb v (diagEnd f)) :=
  conjTranspose_matrixSystem_matterEmb Λ matter v fun o o' ↦ by
    simp only [diagEnd_single, mul_one, Finsupp.single_apply]
    by_cases h : o' = o
    · subst h
      simp [hf]
    · simp [h, Ne.symm h]

end GroupElement

namespace HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- **The creation operator is the adjoint of the annihilation operator** on a two-state site:
`⟨o|a†|o'⟩ = ⟨o'|a|o⟩*`. -/
theorem create_single_apply_eq_star (o o' : Bool) :
    create 𝕜 (Finsupp.single o' 1) o = star (annihilate 𝕜 (Finsupp.single o 1) o') := by
  cases o <;> cases o' <;> simp

/-- The annihilation operator is the adjoint of the creation operator. -/
theorem annihilate_single_apply_eq_star (o o' : Bool) :
    annihilate 𝕜 (Finsupp.single o' 1) o = star (create 𝕜 (Finsupp.single o 1) o') := by
  cases o <;> cases o' <;> simp

end HardCoreBoson

end LGT
