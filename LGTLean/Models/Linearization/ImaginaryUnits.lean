/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.LatticePolygon
import LGTLean.Models.Linearization.QuaternionLinearization

/-!
# `S²` with the vertex units restricted to `i, j, k`

`LGTLean/Models/Linearization/QuaternionLinearization.lean` proves that the linearization identity of
M. Skopenkov, arXiv:2012.02591, Proposition `prop-linearization-intro`, holds for links in `S²` when
`H` runs over all maps from the nonboundary vertices to `{1, i, j, k}`, as written there. In
Definition `def-linearized-gauge-general` of the source the vertex units are the units contained in
the group; for `S²` these are `i, j, k` only. With the sum restricted to them the identity is false:
`s2_linearization_imaginary_fails` shows it for the hexagon `polygon24` with side two, the
observable `1`, boundary values `1` and every `β ≠ 0`. The centre of the hexagon is not joined to
the boundary, so there are maps `H` with the value `1` at the centre and different values at the
ends of every edge, and their terms are missing.
-/

open Finset MeasureTheory

namespace LGT.Euclidean.OrientedTriangulation

variable {V E F : Type*} {T : OrientedTriangulation V E F} [Fintype F] [DecidableEq E]

theorem re_quatLink_im_sq (U : T.LinkField ImLabel) (e : {e // T.InnerEdge e}) (a b : QuatLabel) :
    (star (quatUnit a) * T.quatLink Subtype.val 1 U e * quatUnit b).re ^ 2 =
      coord Subtype.val (U e) (a + b) ^ 2 := by
  have h1 : (1 : E → Quaternion ℝ) = fun e => quatUnit ((0 : V → QuatLabel) (T.src e)) *
      star (quatUnit ((0 : V → QuatLabel) (T.tgt e))) := by
    funext e; simp [quatUnit_zero]
  rw [h1, quatLink_eq, re_star_mul_mul_sq, linkCoord_of_inner _ _ _ e.2]

theorem coord_im (x : UnitSphere ImLabel) (i : ImLabel) :
    coord Subtype.val x i.1 = x.1 i := by
  rw [coord, Fintype.sum_eq_single i fun k hk => by simp [Subtype.val_inj, hk]]
  simp

theorem continuous_coord_im (a : QuatLabel) :
    Continuous fun x : UnitSphere ImLabel => coord Subtype.val x a := by
  unfold coord
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases h : i.1 = a
  · simp only [h, ite_true]; exact continuous_coord i
  · simp only [h, ite_false]; exact continuous_const

variable [Fintype E]

theorem integrable_prod_coord_im (c : {e // T.InnerEdge e} → QuatLabel) :
    Integrable (fun U : T.LinkField ImLabel => ∏ e, coord Subtype.val (U e) (c e) ^ 2)
      (T.linkMeasure ImLabel) := by
  have h : Continuous fun U : T.LinkField ImLabel => ∏ e, coord Subtype.val (U e) (c e) ^ 2 :=
    continuous_finsetProd _ fun e _ => ((continuous_coord_im (c e)).comp (continuous_apply e)).pow 2
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_prod_coord_im_pos {c : {e // T.InnerEdge e} → QuatLabel} (hc : ∀ e, c e ≠ 0) :
    0 < ∫ U : T.LinkField ImLabel, ∏ e, coord Subtype.val (U e) (c e) ^ 2
      ∂T.linkMeasure ImLabel := by
  rw [linkMeasure, integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun e (x : UnitSphere ImLabel) => coord Subtype.val x (c e) ^ 2)]
  refine prod_pos fun e _ => ?_
  simp only [fun x => coord_im x ⟨c e, hc e⟩]
  rw [integral_sq_sphereMeasure]
  have : 0 < Fintype.card ImLabel := Fintype.card_pos
  positivity

theorem integral_sum_im (β : ℝ) (S : Finset ({v // ¬ T.BdryVertex v} → QuatLabel)) :
    ∫ U, (1 + β ^ Fintype.card F * ∑ H ∈ S,
        ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend 0 H (T.src e))) *
          T.quatLink Subtype.val 1 U e * quatUnit (T.extend 0 H (T.tgt e))).re ^ 2)
            ∂T.linkMeasure ImLabel =
      1 + β ^ Fintype.card F * ∑ H ∈ S, ∫ U : T.LinkField ImLabel,
        ∏ e, coord Subtype.val (U e) (T.cobdry (T.extend 0 H) e) ^ 2 ∂T.linkMeasure ImLabel := by
  simp only [re_quatLink_im_sq]
  have hi (H : {v // ¬ T.BdryVertex v} → QuatLabel) := integrable_prod_coord_im (T := T)
    fun e => T.extend 0 H (T.src e) + T.extend 0 H (T.tgt e)
  rw [integral_add (integrable_const _)
    ((integrable_finsetSum _ fun H _ => hi H).const_mul _), integral_const_mul,
    integral_finsetSum _ fun H _ => hi H]
  simp [cobdry]

/-- A sum of nonnegative numbers over the elements with a property differs from the full sum if a
term without the property is positive. -/
theorem sum_filter_ne_sum {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p] {f : ι → ℝ}
    (i : ι) (hi : ¬ p i) (h0 : 0 < f i) (hf : ∀ j, 0 ≤ f j) : ∑ j with p j, f j ≠ ∑ j, f j :=
  (sum_lt_sum_of_subset (filter_subset _ _) (mem_univ i) (fun h => hi (mem_filter.mp h).2) h0
    fun j _ _ => hf j).ne

/-- The value `1` at the centre of `polygon24`, and `i`, `j` alternating around it. -/
def centreColouring : Fin 19 → QuatLabel :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1, 0), (0, 1), (0, 1), 0, (1, 0), (1, 0), (0, 1)]

/-- **The identity fails for `S²` with the vertex units `i, j, k` only**: Proposition
`prop-linearization-intro` of arXiv:2012.02591 with links in `S²`, boundary values `1`, and `H`
running over the maps from the nonboundary vertices to `{i, j, k}`, is false on the hexagon with 24
faces for every `β ≠ 0`. -/
theorem s2_linearization_imaginary_fails {β : ℝ} (hβ : β ≠ 0) :
    ∃ g : polygon24.LinkField ImLabel → ℝ, Integrable g (polygon24.linkMeasure ImLabel) ∧
      polygon24.ReflectionInvariant g ∧
      ∫ U, g U * ∏ f, (1 + β * (polygon24.quatLink Subtype.val 1 U (polygon24.side f 0) *
          polygon24.quatLink Subtype.val 1 U (polygon24.side f 1) *
          polygon24.quatLink Subtype.val 1 U (polygon24.side f 2)).re)
            ∂polygon24.linkMeasure ImLabel ≠
        ∫ U, g U * (1 + β ^ Fintype.card (Fin 24) *
          ∑ H : {v // ¬ polygon24.BdryVertex v} → QuatLabel with ∀ v, H v ≠ 0,
            ∏ e : {e // polygon24.InnerEdge e},
              (star (quatUnit (polygon24.extend 0 H (polygon24.src e))) *
                polygon24.quatLink Subtype.val 1 U e *
                  quatUnit (polygon24.extend 0 H (polygon24.tgt e))).re ^ 2)
                    ∂polygon24.linkMeasure ImLabel := by
  refine ⟨fun _ => 1, integrable_const _, fun _ _ _ => rfl, ?_⟩
  rw [polygon24_isDisc.s2_linearization_one β (integrable_const _) fun _ _ _ => rfl]
  simp only [one_mul]
  rw [integral_sum_im, integral_sum_im]
  intro h
  have h' := mul_left_cancel₀ (pow_ne_zero _ hβ) (add_left_cancel h)
  have hv15 : ¬ polygon24.BdryVertex 15 := by decide +kernel
  refine sum_filter_ne_sum (fun v => centreColouring v.1) ?_ ?_ (fun H => ?_) h'.symm
  · intro hH
    exact hH ⟨15, hv15⟩ rfl
  · have hext : polygon24.extend 0 (fun v => centreColouring v.1) = centreColouring := by
      funext v
      by_cases hb : polygon24.BdryVertex v
      · rw [extend_of_bdry hb]
        have : ∀ v, polygon24.BdryVertex v → (0 : QuatLabel) = centreColouring v := by
          decide +kernel
        exact this v hb
      · rw [extend_of_not_bdry hb]
    have hc : ∀ e, polygon24.InnerEdge e → polygon24.cobdry centreColouring e ≠ 0 := by
      decide +kernel
    rw [hext]
    exact integral_prod_coord_im_pos fun e => hc e.1 e.2
  · exact integral_nonneg fun U => prod_nonneg fun e _ => sq_nonneg _

end LGT.Euclidean.OrientedTriangulation
