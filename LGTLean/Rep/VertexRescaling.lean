/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.VertexRepresentation

/-!
# Rescaling the bases of the representations at a vertex

Let the representations `D_J` of the blocks of the link space be written in bases `f_a`, and let
`f'_a = f_a / w_J(a)` be the rescaled bases, for nonzero numbers `w_J(a)`. In the new bases the
representations are `D'_J(g) = diag(w_J) D_J(g) diag(w_J)⁻¹`, entrywise
`D'_J(g)_{ab} = (w_J(a) / w_J(b)) D_J(g)_{ab}`. A matrix unit `E_{ab}` of the block `J` is then
`(w_J(a) / w_J(b))⁻¹` times the matrix unit of the new bases, with respect to the action of the
link: a block `Y` has the coordinates `diag(w)⁻¹ Y diag(w)` in the new bases.

A tensor at a vertex `v` carries the contragredient on the row index of every outgoing link and the
representation itself on the column index of every incoming link (`LGT.vertexRep`), so its
coordinates change by the **vertex weight**

`μ_v(b) = Π_{e out of v} w_{j_e}(b_e)⁻¹ · Π_{e into v} w_{j_e}(b_e)` (`LGT.vertexWeight`),

the vertex representation of `D'` is `diag(μ_v) vertexRep_v(D) diag(μ_v)⁻¹`
(`LGT.vertexRep_apply_of_rescale`), and the intertwiners of `D'` are the intertwiners of `D`
multiplied by `μ_v` (`LGT.intertwiners_eq_map_vertexWeight`). Over all vertices the weights
multiply to `Π_e w_{j_e}(n_e) / w_{j_e}(m_e)` (`LGT.prod_vertexWeight`), the inverse of the factor
relating a state `|j, a⟩` of matrix units in the old bases to the one in the new bases.

For `SU(2)` the monomial bases of the spaces of spin `J/2` rescaled by the Fischer norms
`√((J - a)! a!)` are orthonormal, and `D'` is the Wigner representation, unitary on `SU(2)`
(`LGTLean/Models/SU2Lattice/OrthonormalSpinNetwork.lean`).

## Sources

Zohar and Burrello, arXiv:1409.3085v2: the representation basis `Fourier` (lines 93–101), the
left and right actions on the link (lines 105–110) and the gauge transformation `gaugetr` (lines
356–370), in which the matrices `D^j` are taken unitary; the change of bases is not displayed in
the sources.

## Main definitions

* `LGT.vertexWeight` — the factor `μ_v` by which the coordinates of a vertex tensor change.

## Main results

* `LGT.prod_vertexWeight` — the vertex weights multiply to `Π_e w(n_e) / w(m_e)`.
* `LGT.vertexRep_apply_of_rescale` — the vertex representation in the rescaled bases.
* `LGT.intertwiners_eq_map_vertexWeight` — the intertwiners in the rescaled bases.
-/

open Matrix

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} {V E : Type*} (Λ : Lattice V E)
  [Fintype E] [DecidableEq V]

/-- **The vertex weight** `μ_v(b) = Π_{e out of v} w_{j_e}(b_e)⁻¹ · Π_{e into v} w_{j_e}(b_e)`: the
factor by which the coordinates of a tensor at `v` change when the bases of the representations
are divided by `w`. -/
def vertexWeight (w : ∀ J, d J → ℂ) (j : E → ι) (v : V) (b : VertexIdx Λ d j v) : ℂ :=
  (∏ e : {e // Λ.src e = v}, (w (j e.val) (b (.inl e)))⁻¹) *
    ∏ e : {e // Λ.dst e = v}, w (j e.val) (b (.inr e))

variable {Λ} {w : ∀ J, d J → ℂ}

/-- The vertex weights of nonzero weights do not vanish. -/
theorem vertexWeight_ne_zero (hw : ∀ J a, w J a ≠ 0) (j : E → ι) (v : V)
    (b : VertexIdx Λ d j v) : vertexWeight Λ w j v b ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ ↦ inv_ne_zero (hw _ _))
    (Finset.prod_ne_zero_iff.2 fun _ _ ↦ hw _ _)

variable (Λ w) in
/-- **The vertex weights multiply to the link factors**: for the indices `a_e = (m_e, n_e)` of all
links, regrouped by vertices, `Π_v μ_v(a|_v) = Π_e w_{j_e}(n_e) / w_{j_e}(m_e)`. -/
theorem prod_vertexWeight [Fintype V] (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    ∏ v, vertexWeight Λ w j v (vertexEquiv Λ j a v) = ∏ e, w (j e) (a e).2 / w (j e) (a e).1 := by
  simp only [vertexWeight, Finset.prod_mul_distrib, vertexEquiv_inl, vertexEquiv_inr]
  rw [prod_prod_fiber Λ.src fun e _ ↦ (w (j e) (a e).1)⁻¹,
    prod_prod_fiber Λ.dst fun e _ ↦ w (j e) (a e).2, ← Finset.prod_mul_distrib]
  simp only [div_eq_mul_inv, mul_comm]

variable [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq E]
  {D D' : ∀ J, G →* Matrix (d J) (d J) ℂ}

/-- **The vertex representation in the rescaled bases**: if
`D'_J(g)_{ab} = (w_J(a) / w_J(b)) D_J(g)_{ab}`, then
`vertexRep_v(D')(h)_{b b'} = (μ_v(b) / μ_v(b')) vertexRep_v(D)(h)_{b b'}`. -/
theorem vertexRep_apply_of_rescale (hD' : ∀ J g a b, D' J g a b = w J a / w J b * D J g a b)
    (j : E → ι) (v : V) (h : G) (b b' : VertexIdx Λ d j v) :
    vertexRep Λ D' j v h b b' =
      vertexWeight Λ w j v b / vertexWeight Λ w j v b' * vertexRep Λ D j v h b b' := by
  simp only [vertexRep_apply, piKronecker_apply, Fintype.prod_sum_type, vertexWeight]
  have hout : ∀ e : {e // Λ.src e = v},
      legRep Λ D' j (.inl e) h (b (.inl e)) (b' (.inl e)) =
        (w (j e.val) (b (.inl e)))⁻¹ / (w (j e.val) (b' (.inl e)))⁻¹ *
          legRep Λ D j (.inl e) h (b (.inl e)) (b' (.inl e)) := fun e ↦ by
    change D' (j e.val) h⁻¹ (b' (.inl e)) (b (.inl e)) =
      _ * D (j e.val) h⁻¹ (b' (.inl e)) (b (.inl e))
    exact (hD' (j e.val) h⁻¹ (b' (.inl e)) (b (.inl e))).trans (by rw [inv_div_inv])
  have hin : ∀ e : {e // Λ.dst e = v},
      legRep Λ D' j (.inr e) h (b (.inr e)) (b' (.inr e)) =
        w (j e.val) (b (.inr e)) / w (j e.val) (b' (.inr e)) *
          legRep Λ D j (.inr e) h (b (.inr e)) (b' (.inr e)) := fun e ↦ hD' _ _ _ _
  rw [Finset.prod_congr rfl fun e _ ↦ hout e, Finset.prod_congr rfl fun e _ ↦ hin e]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_inv_distrib]
  ring

/-- **The vertex representation of the rescaled bases on a rescaled tensor**:
`vertexRep_v(D')(h) (μ_v T) = μ_v (vertexRep_v(D)(h) T)`. -/
theorem vertexRep_mulVec_vertexWeight_mul (hw : ∀ J a, w J a ≠ 0)
    (hD' : ∀ J g a b, D' J g a b = w J a / w J b * D J g a b) (j : E → ι) (v : V) (h : G)
    (T : VertexIdx Λ d j v → ℂ) :
    vertexRep Λ D' j v h *ᵥ (vertexWeight Λ w j v * T) =
      vertexWeight Λ w j v * (vertexRep Λ D j v h *ᵥ T) := by
  funext b
  simp only [mulVec, dotProduct, Pi.mul_apply, vertexRep_apply_of_rescale hD', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  have := vertexWeight_ne_zero hw j v b'
  field_simp

/-- **The intertwiners in the rescaled bases** are the intertwiners multiplied by the vertex
weight: `Inv_v(D') = μ_v · Inv_v(D)`. -/
theorem intertwiners_eq_map_vertexWeight (hw : ∀ J a, w J a ≠ 0)
    (hD' : ∀ J g a b, D' J g a b = w J a / w J b * D J g a b) (j : E → ι) (v : V) :
    intertwiners Λ D' j v =
      (intertwiners Λ D j v).map (LinearMap.mulLeft ℂ (vertexWeight Λ w j v)) := by
  have hμ := vertexWeight_ne_zero (Λ := Λ) hw j v
  have key : ∀ T : VertexIdx Λ d j v → ℂ,
      vertexWeight Λ w j v * T ∈ intertwiners Λ D' j v ↔ T ∈ intertwiners Λ D j v := by
    intro T
    simp only [intertwiners, Representation.mem_invariants, mulVecRepresentation_apply,
      vertexRep_mulVec_vertexWeight_mul hw hD']
    refine forall_congr' fun h ↦ ⟨fun hT ↦ ?_, fun hT ↦ by rw [hT]⟩
    funext b
    exact mul_left_cancel₀ (hμ b) (congrFun hT b)
  ext T'
  rw [Submodule.mem_map]
  constructor
  · intro hT'
    have hT : vertexWeight Λ w j v * ((vertexWeight Λ w j v)⁻¹ * T') = T' := by
      funext b
      simp [hμ b]
    refine ⟨(vertexWeight Λ w j v)⁻¹ * T', (key _).1 (by rwa [hT]), hT⟩
  · rintro ⟨T, hT, rfl⟩
    exact (key T).2 hT

end LGT
