/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.Octonion

/-!
# The linearization identity for `S⁷` with signs

M. Skopenkov, arXiv:2012.02591, Proposition `prop-linearization-intro`, with `SU(2)` replaced by
`S⁷`, the units `1, i, j, k` by the eight octonion units, and boundary values `1`. The identity
becomes true if the term of every map `H` from the nonboundary vertices to the units is given the
sign `octSign H = ± 1`, the product over the faces `ABC` of the signs of `(u(AB) u(BC)) u(CA)` for
the units `u(AB) = ± H(A) H(B)` (`IsDisc.octonion_linearization_signed`). For the quaternions Lemma
`l-plus` of the source gives the sign `1`. Without the signs the two sides differ for the observable
`1` by `β^|F| / 8^|E| * ∑_H (octSign H - 1)` (`IsDisc.octonion_defect`).

`LGTLean/Models/Linearization/OctonionCounterexample.lean` evaluates the signs.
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

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem re_octLink_sq (U : T.LinkField OctLabel) (e : {e // T.InnerEdge e}) (a b : OctLabel) :
    Octonion.re (star (octUnit a) * T.octLink U e * octUnit b) ^ 2 = (U e).1 (a + b) ^ 2 := by
  rw [octLink, dite_eq_left e.2, re_star_octUnit_mul_mul_sq]

/-- **The linearization identity for `S⁷` with signs**, on every triangulated disc, for boundary
values `1`: the term of `H` carries the sign `octSign H`. For quaternions this sign is `1`. -/
theorem IsDisc.octonion_linearization_signed (hT : T.IsDisc) (β : ℝ)
    {g : T.LinkField OctLabel → ℝ} (hg : Integrable g (T.linkMeasure OctLabel))
    (hinv : T.ReflectionInvariant g) :
    ∫ U, g U * ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) * T.octLink U (T.side f 1) *
        T.octLink U (T.side f 2))) ∂T.linkMeasure OctLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → OctLabel,
        (T.octSign (T.extend 0 H) : ℝ) *
          ∏ e : {e // T.InnerEdge e}, Octonion.re (star (octUnit (T.extend 0 H (T.src e))) *
            T.octLink U e * octUnit (T.extend 0 H (T.tgt e))) ^ 2) ∂T.linkMeasure OctLabel := by
  set b : E → OctLabel → ℝ := fun _ a => if a = 0 then 1 else 0 with hb
  set σ : OctLabel → OctLabel → OctLabel → ℝ := fun a b c =>
    Octonion.re (octUnit a * octUnit b * octUnit c) with hσ
  have hσ0 (a b c : OctLabel) (h : a + b + c ≠ 0) : σ a b c = 0 := by
    rw [hσ]; simp only [re_octUnit_mul_mul, octCoeffInt_eq_zero a b c h, Int.cast_zero]
  have hL (U : T.LinkField OctLabel) : ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) *
      T.octLink U (T.side f 1) * T.octLink U (T.side f 2))) =
      ∏ f, (1 + β * T.faceVal σ (T.linkCoord id b U) f) := by
    refine prod_congr rfl fun f _ => ?_
    rw [faceVal_eq, octLink_eq, octLink_eq, octLink_eq]
  have hnot {e : E} (he : T.BdryEdge e) : ¬ T.InnerEdge e := by
    rw [BdryEdge] at he; rw [InnerEdge, he]; decide
  simp only [hL, re_octLink_sq]
  rw [hT.integral_linearization σ β id b hg hinv]
  refine integral_congr_ae (.of_forall fun U => ?_)
  refine congrArg (fun s : ℝ => g U * (1 + β ^ Fintype.card F * s)) ?_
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
      simp [coord, cobdry]
    · intro e _
      have he := (hT.bdry_or_inner e.1).resolve_right e.2
      rw [linkCoord_of_not_inner id b U e.2, cobdry_extend_of_bdry he, hb]
      simp [cobdry]

/-- The integral of the product over the faces, for links in `S⁷` and boundary values `1`. -/
theorem IsDisc.integral_prod_octonion (hT : T.IsDisc) (β : ℝ) :
    ∫ U, ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) * T.octLink U (T.side f 1) *
        T.octLink U (T.side f 2))) ∂T.linkMeasure OctLabel =
      1 + β ^ Fintype.card F * ((8 : ℝ)⁻¹ ^ Fintype.card {e // T.InnerEdge e} *
        ∑ H : {v // ¬ T.BdryVertex v} → OctLabel, (T.octSign (T.extend 0 H) : ℝ)) := by
  have key := hT.octonion_linearization_signed β (g := fun _ => 1) (integrable_const _)
    (fun _ _ _ => rfl)
  simp only [one_mul, re_octLink_sq] at key
  rw [key]
  have hi (H : {v // ¬ T.BdryVertex v} → OctLabel) := (integrable_prod_sq (T := T)
    fun e => T.extend 0 H (T.src e) + T.extend 0 H (T.tgt e)).const_mul
      (T.octSign (T.extend 0 H) : ℝ)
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
  simp only [re_octLink_sq]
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

end OrientedTriangulation

end LGT.Euclidean
