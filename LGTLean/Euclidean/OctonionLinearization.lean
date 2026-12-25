/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Euclidean.LatticePolygon
import LGTLean.Euclidean.Octonion

/-!
# The linearization identity fails for `S⁷`

M. Skopenkov, arXiv:2012.02591, conjectures in the remark after Definition `def-lattice-gauge` that
Proposition `prop-linearization-intro` does not remain true literally for `SU(2)` replaced by `S⁷`.
This is so: `octonion_linearization_fails` shows that on the polygon with 13 faces
`LGT.Euclidean.OrientedTriangulation.polygon13` and for every `β ≠ 0` the two sides differ already
for the observable `g = 1`. With boundary values `1` and the sum over all maps `H` from the
nonboundary vertices to the eight units, the left side minus the right side is `-336 β¹³ / 8¹⁵`
(`polygon13_octonion_defect`).

On any triangulated disc the difference for `g = 1` is
`β^|F| / 8^|E| * ∑_H (s(H) - 1)`, where `s(H) = ± 1` is the product over the faces `ABC` of the
signs of `(u(AB) u(BC)) u(CA)` for the units `u(AB) = ± H(A) H(B)`
(`IsDisc.octonion_defect`). For the quaternions Lemma `l-plus` of the source gives `s(H) = 1`; on
`polygon13` the octonions have `s(H) = 1` for 344 of the 512 maps `H` and `s(H) = -1` for 168.
-/

open Finset MeasureTheory

namespace LGT.Euclidean

namespace OrientedTriangulation

variable {V E F : Type*} (T : OrientedTriangulation V E F)
variable [Fintype F] [DecidableEq E]

/-- The octonion on each oriented edge: the point `∑ x_a a` of `S⁷` on a nonboundary edge, and `1`
on a boundary edge. -/
noncomputable def octLink (U : T.LinkField OctLabel) (e : E) : Octonion :=
  if h : T.InnerEdge e then ∑ a, (U ⟨e, h⟩).1 a • octUnit a else 1

variable {T}

theorem octLink_eq (U : T.LinkField OctLabel) (e : E) :
    T.octLink U e =
      ∑ a, T.linkCoord id (fun _ a => if a = 0 then 1 else 0) U e a • octUnit a := by
  by_cases he : T.InnerEdge e
  · rw [octLink, dite_eq_left he]
    simp [linkCoord_of_inner id _ _ he, coord]
  · rw [octLink, dite_eq_right he]
    simp [linkCoord_of_not_inner id _ _ he, octUnit_zero]

theorem octCoeffInt_eq_zero (a b c : OctLabel) (h : a + b + c ≠ 0) : octCoeffInt a b c = 0 := by
  rw [octCoeffInt, ite_eq_right h]

theorem octCoeffInt_sq (a b : OctLabel) : octCoeffInt a (a + b) b ^ 2 = 1 := by
  decide +kernel +revert

/-- `Re ((a* x) b)` is, up to a sign, the coordinate of `x` along the unit `± a b*`. -/
theorem re_star_octUnit_mul_mul_sq (a b : OctLabel) (x : OctLabel → ℝ) :
    Octonion.re (star (octUnit a) * (∑ c, x c • octUnit c) * octUnit b) ^ 2 = x (a + b) ^ 2 := by
  have h : Octonion.re (octUnit a * (∑ c, x c • octUnit c) * octUnit b) =
      x (a + b) * octCoeffInt a (a + b) b := by
    rw [mul_sum, sum_mul, map_sum, Fintype.sum_eq_single (a + b)]
    · rw [mul_smul_comm, smul_mul_assoc, map_smul, re_octUnit_mul_mul, smul_eq_mul]
    · intro c hc
      have : a + c + b ≠ 0 := by
        intro h0
        apply hc
        rw [← add_eq_zero_iff_eq_of_zmod, ← h0]; abel
      rw [mul_smul_comm, smul_mul_assoc, map_smul, re_octUnit_mul_mul,
        octCoeffInt_eq_zero _ _ _ this]
      simp
  have hs : ((octCoeffInt a (a + b) b : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast octCoeffInt_sq a b
  rcases star_octUnit a with h' | h' <;> rw [h']
  · rw [h, mul_pow, hs, mul_one]
  · rw [neg_mul, neg_mul, map_neg, h, neg_sq, mul_pow, hs, mul_one]

/-- The product over the faces of the signs of `(u(AB) u(BC)) u(CA)` for the edge labels
`u(AB) = H(A) + H(B)`. -/
def octSign (T : OrientedTriangulation V E F) (H : V → OctLabel) : ℤ :=
  ∏ f, octCoeffInt (T.cobdry H (T.side f 0)) (T.cobdry H (T.side f 1)) (T.cobdry H (T.side f 2))

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] [DecidableEq V] in
theorem integral_prod_sq (c : {e // T.InnerEdge e} → OctLabel) :
    ∫ U : T.LinkField OctLabel, ∏ e, (U e).1 (c e) ^ 2 ∂T.linkMeasure OctLabel =
      ((8 : ℝ)⁻¹) ^ Fintype.card {e // T.InnerEdge e} := by
  rw [linkMeasure, integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun e (x : UnitSphere OctLabel) => x.1 (c e) ^ 2)]
  simp only [integral_sq_sphereMeasure]
  rw [prod_const, card_univ]
  congr 2

omit [Fintype V] [DecidableEq V] in
theorem integrable_prod_sq (c : {e // T.InnerEdge e} → OctLabel) :
    Integrable (fun U : T.LinkField OctLabel => ∏ e, (U e).1 (c e) ^ 2)
      (T.linkMeasure OctLabel) := by
  have h : Continuous fun U : T.LinkField OctLabel => ∏ e, (U e).1 (c e) ^ 2 :=
    continuous_finsetProd _ fun e _ =>
      ((continuous_coord (c e)).comp (continuous_apply e)).pow 2
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The integral of the product over the faces, for links in `S⁷` and boundary values `1`. -/
theorem IsDisc.integral_prod_octonion (hT : T.IsDisc) (β : ℝ) :
    ∫ U, ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) * T.octLink U (T.side f 1) *
        T.octLink U (T.side f 2))) ∂T.linkMeasure OctLabel =
      1 + β ^ Fintype.card F * ((8 : ℝ)⁻¹ ^ Fintype.card {e // T.InnerEdge e} *
        ∑ H : {v // ¬ T.BdryVertex v} → OctLabel, (T.octSign (T.extend 0 H) : ℝ)) := by
  set b : E → OctLabel → ℝ := fun _ a => if a = 0 then 1 else 0 with hb
  set σ : OctLabel → OctLabel → OctLabel → ℝ := fun a b c =>
    Octonion.re (octUnit a * octUnit b * octUnit c) with hσ
  have hσ0 (a b c : OctLabel) (h : a + b + c ≠ 0) : σ a b c = 0 := by
    rw [hσ]; simp only [re_octUnit_mul_mul, octCoeffInt_eq_zero a b c h, Int.cast_zero]
  have key := hT.integral_linearization σ β id b (g := fun _ => 1) (integrable_const _)
    (fun _ _ _ => rfl)
  simp only [one_mul] at key
  have hL (U : T.LinkField OctLabel) : ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) *
      T.octLink U (T.side f 1) * T.octLink U (T.side f 2))) =
      ∏ f, (1 + β * T.faceVal σ (T.linkCoord id b U) f) := by
    refine prod_congr rfl fun f _ => ?_
    rw [faceVal_eq, octLink_eq, octLink_eq, octLink_eq]
  have hnot {e : E} (he : T.BdryEdge e) : ¬ T.InnerEdge e := by
    rw [BdryEdge] at he; rw [InnerEdge, he]; decide
  have hR (U : T.LinkField OctLabel) : ∑ u : E → OctLabel, T.faceSign σ u *
      ∏ e, T.linkCoord id b U e (u e) ^ (T.flags e).card =
      ∑ H : {v // ¬ T.BdryVertex v} → OctLabel, (T.octSign (T.extend 0 H) : ℝ) *
        ∏ e : {e // T.InnerEdge e}, (U e).1 (T.cobdry (T.extend 0 H) e) ^ 2 := by
    rw [hT.sum_prod_eq_sum_vertex hσ0 0 fun e he a ha => by
      rw [linkCoord_of_not_inner id b U (hnot he), hb]
      have : a ≠ 0 := fun h => ha (by rw [h]; simp [cobdry])
      simp [this]]
    refine sum_congr rfl fun H _ => ?_
    congr 1
    · rw [faceSign, octSign, Int.cast_prod]
      exact prod_congr rfl fun f _ => re_octUnit_mul_mul _ _ _
    · rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => T.InnerEdge e),
        prod_eq_one (s := (univ : Finset {e // ¬ T.InnerEdge e})), mul_one]
      · refine prod_congr rfl fun e _ => ?_
        rw [e.2, linkCoord_of_inner id b U e.2]
        simp [coord]
      · intro e _
        have he := (hT.bdry_or_inner e.1).resolve_right e.2
        rw [linkCoord_of_not_inner id b U e.2, cobdry_extend_of_bdry he, hb]
        simp [cobdry]
  simp only [hL]
  rw [key]
  simp only [hR]
  have hi (H : {v // ¬ T.BdryVertex v} → OctLabel) := (integrable_prod_sq (T := T)
    fun e => T.cobdry (T.extend 0 H) e).const_mul (T.octSign (T.extend 0 H) : ℝ)
  rw [integral_add (integrable_const _)
    ((integrable_finsetSum _ fun H _ => hi H).const_mul _), integral_const_mul,
    integral_finsetSum _ fun H _ => hi H]
  simp only [integral_const_mul, integral_prod_sq]
  rw [← sum_mul]
  simp [mul_comm]

/-- The integral of the right side of the linearization identity, for links in `S⁷`. -/
theorem integral_sum_octonion (β : ℝ) :
    ∫ U, (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → OctLabel,
        ∏ e : {e // T.InnerEdge e}, Octonion.re (star (octUnit (T.extend 0 H (T.src e))) *
          T.octLink U e * octUnit (T.extend 0 H (T.tgt e))) ^ 2) ∂T.linkMeasure OctLabel =
      1 + β ^ Fintype.card F * ((8 : ℝ)⁻¹ ^ Fintype.card {e // T.InnerEdge e} *
        ∑ _H : {v // ¬ T.BdryVertex v} → OctLabel, (1 : ℝ)) := by
  have hU (U : T.LinkField OctLabel) (e : {e // T.InnerEdge e}) (a b : OctLabel) :
      Octonion.re (star (octUnit a) * T.octLink U e * octUnit b) ^ 2 = (U e).1 (a + b) ^ 2 := by
    rw [octLink, dite_eq_left e.2, re_star_octUnit_mul_mul_sq]
  simp only [hU]
  have hi (H : {v // ¬ T.BdryVertex v} → OctLabel) := integrable_prod_sq (T := T)
    fun e => T.extend 0 H (T.src e) + T.extend 0 H (T.tgt e)
  rw [integral_add (integrable_const _)
    ((integrable_finsetSum _ fun H _ => hi H).const_mul _), integral_const_mul,
    integral_finsetSum _ fun H _ => hi H]
  simp only [integral_prod_sq]
  simp [mul_comm]

/-- **The defect of the linearization identity for `S⁷`** on a triangulated disc, for the observable
`g = 1` and boundary values `1`. -/
theorem IsDisc.octonion_defect (hT : T.IsDisc) (β : ℝ) :
    ∫ U, ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) * T.octLink U (T.side f 1) *
        T.octLink U (T.side f 2))) ∂T.linkMeasure OctLabel -
      ∫ U, (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → OctLabel,
        ∏ e : {e // T.InnerEdge e}, Octonion.re (star (octUnit (T.extend 0 H (T.src e))) *
          T.octLink U e * octUnit (T.extend 0 H (T.tgt e))) ^ 2) ∂T.linkMeasure OctLabel =
      β ^ Fintype.card F * (8 : ℝ)⁻¹ ^ Fintype.card {e // T.InnerEdge e} *
        ((∑ H : {v // ¬ T.BdryVertex v} → OctLabel, (T.octSign (T.extend 0 H) - 1) : ℤ) : ℝ) := by
  rw [hT.integral_prod_octonion, integral_sum_octonion]
  push_cast
  rw [sum_sub_distrib]
  ring

/-- The sum of the signs over the `8³` labellings of the three nonboundary vertices of `polygon13`:
344 are `1` and 168 are `-1`. -/
theorem sum_octSign_polygon13 :
    ∑ H : {v // ¬ polygon13.BdryVertex v} → OctLabel,
      (polygon13.octSign (polygon13.extend 0 H) - 1) = -336 := by
  have hv : ∀ v : Fin 12, ¬ polygon13.BdryVertex v ↔ v = 9 ∨ v = 10 ∨ v = 11 := by
    decide +kernel
  let φ : ({v // ¬ polygon13.BdryVertex v} → OctLabel) ≃ OctLabel × OctLabel × OctLabel :=
    { toFun := fun H => (H ⟨9, (hv _).mpr (by decide)⟩, H ⟨10, (hv _).mpr (by decide)⟩,
        H ⟨11, (hv _).mpr (by decide)⟩)
      invFun := fun p v => if v.1 = 9 then p.1 else if v.1 = 10 then p.2.1 else p.2.2
      left_inv := fun H => by
        funext ⟨v, h⟩
        rcases (hv v).mp h with rfl | rfl | rfl <;> simp
      right_inv := fun p => by simp }
  have hφ (H) : polygon13.extend 0 H =
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, (φ H).1, (φ H).2.1, (φ H).2.2] := by
    funext v
    by_cases h : polygon13.BdryVertex v
    · rw [extend_of_bdry h]
      have h' : ¬ (v = 9 ∨ v = 10 ∨ v = 11) := fun h' => (hv v).mpr h' h
      revert h'
      fin_cases v <;> simp
    · rw [extend_of_not_bdry h]
      rcases (hv v).mp h with rfl | rfl | rfl <;> rfl
  simp only [hφ]
  rw [φ.sum_comp (fun p => polygon13.octSign ![0, 0, 0, 0, 0, 0, 0, 0, 0, p.1, p.2.1, p.2.2] - 1)]
  decide +kernel

/-- On the polygon with 13 faces the two sides of the linearization identity for `S⁷` with `g = 1`
differ by `-336 β¹³ / 8¹⁵`. -/
theorem polygon13_octonion_defect (β : ℝ) :
    ∫ U, ∏ f, (1 + β * Octonion.re (polygon13.octLink U (polygon13.side f 0) *
        polygon13.octLink U (polygon13.side f 1) * polygon13.octLink U (polygon13.side f 2)))
          ∂polygon13.linkMeasure OctLabel -
      ∫ U, (1 + β ^ 13 * ∑ H : {v // ¬ polygon13.BdryVertex v} → OctLabel,
        ∏ e : {e // polygon13.InnerEdge e},
          Octonion.re (star (octUnit (polygon13.extend 0 H (polygon13.src e))) *
            polygon13.octLink U e * octUnit (polygon13.extend 0 H (polygon13.tgt e))) ^ 2)
              ∂polygon13.linkMeasure OctLabel = -336 * β ^ 13 / 8 ^ 15 := by
  have hc : Fintype.card {e // polygon13.InnerEdge e} = 15 := by decide +kernel
  have hs : (β ^ Fintype.card (Fin 13) * (8 : ℝ)⁻¹ ^ Fintype.card {e // polygon13.InnerEdge e} *
      ((-336 : ℤ) : ℝ)) = -336 * β ^ 13 / 8 ^ 15 := by
    rw [hc, Fintype.card_fin]
    push_cast
    ring
  rw [← hs, ← sum_octSign_polygon13]
  exact polygon13_isDisc.octonion_defect β

/-- **The linearization identity fails for `S⁷`.** Proposition `prop-linearization-intro` of
arXiv:2012.02591 with `SU(2)` replaced by `S⁷`, the units `1, i, j, k` by the eight octonion units,
and nothing else changed, is false on the polygon with 13 faces for every `β ≠ 0`: there is an
integrable reflection invariant observable for which the two sides differ. This proves the
conjecture on `S⁷` in the remark after Definition `def-lattice-gauge` there. -/
theorem octonion_linearization_fails {β : ℝ} (hβ : β ≠ 0) :
    ∃ g : polygon13.LinkField OctLabel → ℝ, Integrable g (polygon13.linkMeasure OctLabel) ∧
      polygon13.ReflectionInvariant g ∧
      ∫ U, g U * ∏ f, (1 + β * Octonion.re (polygon13.octLink U (polygon13.side f 0) *
          polygon13.octLink U (polygon13.side f 1) * polygon13.octLink U (polygon13.side f 2)))
            ∂polygon13.linkMeasure OctLabel ≠
        ∫ U, g U * (1 + β ^ 13 * ∑ H : {v // ¬ polygon13.BdryVertex v} → OctLabel,
          ∏ e : {e // polygon13.InnerEdge e},
            Octonion.re (star (octUnit (polygon13.extend 0 H (polygon13.src e))) *
              polygon13.octLink U e * octUnit (polygon13.extend 0 H (polygon13.tgt e))) ^ 2)
                ∂polygon13.linkMeasure OctLabel := by
  refine ⟨fun _ => 1, integrable_const _, fun _ _ _ => rfl, ?_⟩
  simp only [one_mul]
  rw [← sub_ne_zero, polygon13_octonion_defect]
  have := pow_ne_zero 13 hβ
  positivity

end OrientedTriangulation

end LGT.Euclidean
