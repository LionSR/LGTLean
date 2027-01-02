/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.LatticePolygon
import LGTLean.Models.Linearization.OctonionLinearization

/-!
# The linearization identity fails for `S⁷`

M. Skopenkov, arXiv:2012.02591, conjectures in the remark after Definition `def-lattice-gauge` that
Proposition `prop-linearization-intro` does not remain true literally for `SU(2)` replaced by `S⁷`.
This is so: `octonion_linearization_fails` shows that on the polygon with 13 faces
`LGT.Euclidean.OrientedTriangulation.polygon13` and for every `β ≠ 0` the two sides differ already
for the observable `g = 1`. With boundary values `1` and the sum over all maps `H` from the
nonboundary vertices to the eight units, the left side minus the right side is `-336 β¹³ / 8¹⁵`
(`polygon13_octonion_defect`): the sign is `1` for 344 of the 512 maps `H` and `-1` for 168.

The sign of `H` is the product over the faces `ABC` of `octAssocSign (H A) (H B) (H C)`
(`IsDisc.octSign_extend`), which is `1` if one of the three units is `1`. Hence the identity holds,
for every observable, if every face has a boundary vertex
(`IsDisc.octonion_linearization_of_bdryVertex`), and on a disc whose faces are determined by their
vertices it fails as soon as one face has three distinct nonboundary vertices
(`IsDisc.octonion_linearization_ne`).
-/

open Finset MeasureTheory

namespace LGT.Euclidean

/-- The sign with which `a b*` is an octonion unit. -/
def octSignStar (a b : OctLabel) : ℤ := (if b = 0 then 1 else -1) * octMulSign a b

/-- The sign that a face with the units `a, b, c` at its vertices contributes, after removal of the
signs of its edges. It is `1` when one of the units is `1`. -/
def octAssocSign (a b c : OctLabel) : ℤ :=
  octCoeffInt (a + b) (b + c) (c + a) * (octSignStar a b * octSignStar b c * octSignStar c a)

theorem octSignStar_sq (a b : OctLabel) : octSignStar a b ^ 2 = 1 := by decide +kernel +revert

theorem octSignStar_zero : octSignStar 0 0 = 1 := by decide

theorem octAssocSign_of_eq_zero (a b c : OctLabel) (h : a = 0 ∨ b = 0 ∨ c = 0) :
    octAssocSign a b c = 1 := by decide +kernel +revert

theorem octAssocSign_eq_or (a b c : OctLabel) :
    octAssocSign a b c = 1 ∨ octAssocSign a b c = -1 := by decide +kernel +revert

theorem octCoeffInt_cobdry (a b c : OctLabel) : octCoeffInt (a + b) (b + c) (c + a) =
    octAssocSign a b c * (octSignStar a b * octSignStar b c * octSignStar c a) := by
  have h : (octSignStar a b * octSignStar b c * octSignStar c a) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, octSignStar_sq, octSignStar_sq, octSignStar_sq]; rfl
  rw [octAssocSign, mul_assoc, ← pow_two, h, mul_one]

namespace OrientedTriangulation

section General

variable {V E F : Type*} {T : OrientedTriangulation V E F}
variable [Fintype F] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]

omit [DecidableEq V] in
/-- The sign of a map `H` is the product of the signs `octAssocSign` of the faces. -/
theorem IsDisc.octSign_extend (hT : T.IsDisc) (H : {v // ¬ T.BdryVertex v} → OctLabel) :
    T.octSign (T.extend 0 H) = ∏ f, octAssocSign (T.extend 0 H (T.src (T.side f 0)))
      (T.extend 0 H (T.src (T.side f 1))) (T.extend 0 H (T.src (T.side f 2))) := by
  set K := T.extend 0 H with hK
  have hf (f : F) : octCoeffInt (T.cobdry K (T.side f 0)) (T.cobdry K (T.side f 1))
      (T.cobdry K (T.side f 2)) = octAssocSign (K (T.src (T.side f 0))) (K (T.src (T.side f 1)))
        (K (T.src (T.side f 2))) *
        ((fun e => octSignStar (K (T.src e)) (K (T.tgt e))) (T.side f 0) *
          (fun e => octSignStar (K (T.src e)) (K (T.tgt e))) (T.side f 1) *
          (fun e => octSignStar (K (T.src e)) (K (T.tgt e))) (T.side f 2)) := by
    have h0 := T.tgt_side f 0
    have h1 := T.tgt_side f 1
    have h2 := T.tgt_side f 2
    simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2
    simp only [cobdry, h0, h1, h2]
    exact octCoeffInt_cobdry _ _ _
  rw [octSign, prod_congr rfl fun f _ => hf f, prod_mul_distrib]
  have hedge := prod_faces_eq_prod_edges T
    fun e => ((octSignStar (K (T.src e)) (K (T.tgt e)) : ℤ) : ℝ)
  have hone : ∏ e, ((octSignStar (K (T.src e)) (K (T.tgt e)) : ℤ) : ℝ) ^ (T.flags e).card = 1 := by
    refine prod_eq_one fun e _ => ?_
    rcases hT.bdry_or_inner e with he | he
    · rw [hK, extend_of_bdry ⟨e, he, .inl rfl⟩, extend_of_bdry ⟨e, he, .inr rfl⟩]
      simp [octSignStar_zero]
    · rw [he]
      exact_mod_cast octSignStar_sq _ _
  rw [hone] at hedge
  have : ∏ f, ((fun e => octSignStar (K (T.src e)) (K (T.tgt e))) (T.side f 0) *
      (fun e => octSignStar (K (T.src e)) (K (T.tgt e))) (T.side f 1) *
      (fun e => octSignStar (K (T.src e)) (K (T.tgt e))) (T.side f 2)) = 1 := by
    exact_mod_cast hedge
  rw [this, mul_one]

omit [DecidableEq V] in
theorem IsDisc.octSign_le_one (hT : T.IsDisc) (H : {v // ¬ T.BdryVertex v} → OctLabel) :
    T.octSign (T.extend 0 H) ≤ 1 := by
  rw [hT.octSign_extend]
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  refine (prod_eq_one fun f _ => ?_).le
  rcases octAssocSign_eq_or (T.extend 0 H (T.src (T.side f 0))) (T.extend 0 H (T.src (T.side f 1)))
    (T.extend 0 H (T.src (T.side f 2))) with h | h <;> rw [h] <;> rfl

/-- **The linearization identity holds for `S⁷`** and every reflection invariant observable on a
disc in which every face has a boundary vertex, for boundary values `1`. -/
theorem IsDisc.octonion_linearization_of_bdryVertex (hT : T.IsDisc)
    (hb : ∀ f, ∃ i, T.BdryVertex (T.src (T.side f i))) (β : ℝ)
    {g : T.LinkField OctLabel → ℝ} (hg : Integrable g (T.linkMeasure OctLabel))
    (hinv : T.ReflectionInvariant g) :
    ∫ U, g U * ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) * T.octLink U (T.side f 1) *
        T.octLink U (T.side f 2))) ∂T.linkMeasure OctLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → OctLabel,
        ∏ e : {e // T.InnerEdge e}, Octonion.re (star (octUnit (T.extend 0 H (T.src e))) *
          T.octLink U e * octUnit (T.extend 0 H (T.tgt e))) ^ 2) ∂T.linkMeasure OctLabel := by
  rw [hT.octonion_linearization_signed β hg hinv]
  have h1 (H : {v // ¬ T.BdryVertex v} → OctLabel) : T.octSign (T.extend 0 H) = 1 := by
    rw [hT.octSign_extend]
    refine prod_eq_one fun f _ => octAssocSign_of_eq_zero _ _ _ ?_
    obtain ⟨i, hi⟩ := hb f
    have h0 : T.extend 0 H (T.src (T.side f i)) = 0 := extend_of_bdry hi
    fin_cases i
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr h0)
  simp only [h1, Int.cast_one, one_mul]

/-- **The linearization identity fails for `S⁷`** on every triangulated disc that has a face with
three distinct nonboundary vertices and no second face with the same vertices, for the observable
`1`, boundary values `1` and every `β ≠ 0`. -/
theorem IsDisc.octonion_linearization_ne (hT : T.IsDisc) (f₀ : F)
    (hin : ∀ i, ¬ T.BdryVertex (T.src (T.side f₀ i)))
    (hinj : Function.Injective fun i => T.src (T.side f₀ i))
    (huniq : ∀ f, (∀ i, ∃ j, T.src (T.side f i) = T.src (T.side f₀ j)) → f = f₀)
    {β : ℝ} (hβ : β ≠ 0) :
    ∫ U, ∏ f, (1 + β * Octonion.re (T.octLink U (T.side f 0) * T.octLink U (T.side f 1) *
        T.octLink U (T.side f 2))) ∂T.linkMeasure OctLabel ≠
      ∫ U, (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → OctLabel,
        ∏ e : {e // T.InnerEdge e}, Octonion.re (star (octUnit (T.extend 0 H (T.src e))) *
          T.octLink U e * octUnit (T.extend 0 H (T.tgt e))) ^ 2) ∂T.linkMeasure OctLabel := by
  rw [← sub_ne_zero, hT.octonion_defect]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hβ) (by positivity)) ?_
  rw [Int.cast_ne_zero]
  refine (sum_neg' (fun H _ => sub_nonpos.mpr (hT.octSign_le_one H)) ?_).ne
  set v : Fin 3 → V := fun i => T.src (T.side f₀ i) with hv
  let w : V → OctLabel := fun x => if x = v 0 then ((1, 0), 0) else
    if x = v 1 then ((0, 1), 0) else if x = v 2 then ((0, 0), 1) else 0
  have hw0 : w (v 0) = ((1, 0), 0) := by simp [w]
  have hw1 : w (v 1) = ((0, 1), 0) := by simp [w, hinj.ne (show (1 : Fin 3) ≠ 0 by decide)]
  have hw2 : w (v 2) = ((0, 0), 1) := by
    simp [w, hinj.ne (show (2 : Fin 3) ≠ 0 by decide), hinj.ne (show (2 : Fin 3) ≠ 1 by decide)]
  have hwz (x : V) (hx : ∀ j, x ≠ v j) : w x = 0 := by simp [w, hx]
  refine ⟨fun x => w x.1, mem_univ _, ?_⟩
  have hext : T.extend 0 (fun x : {x // ¬ T.BdryVertex x} => w x.1) = w := by
    funext x
    by_cases hb : T.BdryVertex x
    · rw [extend_of_bdry hb, hwz x fun j hj => hin j (by rw [hj] at hb; exact hb)]; rfl
    · rw [extend_of_not_bdry hb]
  rw [hT.octSign_extend, hext, Fintype.prod_eq_single f₀]
  · change octAssocSign (w (v 0)) (w (v 1)) (w (v 2)) - 1 < 0
    rw [hw0, hw1, hw2]
    decide +kernel
  · intro f hf
    have : ∃ i, ∀ j, T.src (T.side f i) ≠ v j := by
      by_contra hcon
      push Not at hcon
      exact hf (huniq f hcon)
    obtain ⟨i, hi⟩ := this
    have h0 := hwz _ hi
    refine octAssocSign_of_eq_zero _ _ _ ?_
    fin_cases i
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr h0)

end General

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
  have hb : ∀ f, f ≠ 6 → ∃ i, polygon13.BdryVertex (polygon13.src (polygon13.side f i)) := by
    decide +kernel
  have hsign (H) : polygon13.octSign (polygon13.extend 0 H) =
      octAssocSign (φ H).1 (φ H).2.1 (φ H).2.2 := by
    rw [polygon13_isDisc.octSign_extend, Fintype.prod_eq_single 6]
    · change octAssocSign (polygon13.extend 0 H 9) (polygon13.extend 0 H 10)
        (polygon13.extend 0 H 11) = _
      rw [extend_of_not_bdry ((hv _).mpr (by decide)), extend_of_not_bdry ((hv _).mpr (by decide)),
        extend_of_not_bdry ((hv _).mpr (by decide))]
      rfl
    · intro f hf
      obtain ⟨i, hi⟩ := hb f hf
      have h0 : polygon13.extend 0 H (polygon13.src (polygon13.side f i)) = 0 := extend_of_bdry hi
      refine octAssocSign_of_eq_zero _ _ _ ?_
      fin_cases i
      · exact .inl h0
      · exact .inr (.inl h0)
      · exact .inr (.inr h0)
  simp only [hsign]
  rw [φ.sum_comp (fun p => octAssocSign p.1 p.2.1 p.2.2 - 1)]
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
