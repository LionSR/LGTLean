/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.SphereAverage
import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.FinCases

/-!
# The linearization identity for `SU(2)` and for `S²`

M. Skopenkov, arXiv:2012.02591, Propositions `prop-linearization-intro` and `prop-linearization`:
on a triangulated polygon with links in the unit quaternions, and for an integrable function `g` of
the links that is invariant under every coordinate reflection,

`∫ g(U) ∏_{ABC} (1 + β Re (U(AB) U(BC) U(CA))) dU`
`  = ∫ g(U) (1 + β^|F| ∑_H ∏_{AB} Re² (H(A)* U(AB) H(B))) dU`,

where `H` runs over the maps from the nonboundary vertices to `{1, i, j, k}`.

* `IsDisc.su2_linearization`: the identity for `SU(2)` with boundary values `h(A) h(B)*`, on every
  triangulated disc; `IsDisc.su2_linearization_one` is the case of boundary values `1`.
* `IsDisc.s2_linearization_one`: the same identity, with the same sum over
  `H : V → {1, i, j, k}`, for links in `S² = {z ∈ ℍ : |z| = 1, Re z = 0}` and boundary values `1`.
* `IsDisc.s2_linearization`: the same for boundary values `h(A) h(B)*`.
* `IsDisc.s2_linearization_antiferromagnetic`: Proposition `th-split-S2`, where `h(A) ≠ h(B)` on
  the boundary edges and the sum runs over the `H` with `H(A) ≠ H(B)` on all edges. The remaining
  terms of the full sum vanish, since they contain a factor `Re² (± U(AB)) = 0`.

The remark after Definition `def-lattice-gauge` conjectures that Proposition
`prop-linearization-intro` does not remain true literally for `S²`. With the boundary values `1` of
that proposition, or with those of `th-split-S2`, and the sum over `H : V → {1, i, j, k}`, it does.

All cases are instances of `IsDisc.quaternion_linearization`, where the links lie in the unit sphere
of the span of any nonempty subset of `{1, i, j, k}`.

The units are labelled by `ZMod 2 × ZMod 2`, as in the source: `{± 1, ± i, ± j, ± k} / {± 1}` is
this group.
-/

open Finset MeasureTheory
open scoped Quaternion

namespace LGT.Euclidean

/-- The labels of the quaternion units `1, i, j, k`: the quotient of the quaternion group by its
centre. -/
abbrev QuatLabel : Type := ZMod 2 × ZMod 2

/-- The quaternion units: `(0, 0) ↦ 1`, `(1, 0) ↦ i`, `(0, 1) ↦ j`, `(1, 1) ↦ k`. -/
def quatUnit (a : QuatLabel) : ℍ[ℝ] :=
  ⟨if a = (0, 0) then 1 else 0, if a = (1, 0) then 1 else 0,
    if a = (0, 1) then 1 else 0, if a = (1, 1) then 1 else 0⟩

theorem quatUnit_00 : quatUnit (0, 0) = ⟨1, 0, 0, 0⟩ := by simp [quatUnit]

theorem quatUnit_10 : quatUnit (1, 0) = ⟨0, 1, 0, 0⟩ := by simp [quatUnit]

theorem quatUnit_01 : quatUnit (0, 1) = ⟨0, 0, 1, 0⟩ := by simp [quatUnit]

theorem quatUnit_11 : quatUnit (1, 1) = ⟨0, 0, 0, 1⟩ := by simp [quatUnit]

theorem quatLabel_cases (a : QuatLabel) : a = (0, 0) ∨ a = (1, 0) ∨ a = (0, 1) ∨ a = (1, 1) := by
  decide +revert

theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := rfl

theorem sum_quatLabel {M : Type*} [AddCommMonoid M] (f : QuatLabel → M) :
    ∑ a, f a = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]
  exact (Fin.sum_univ_two _).trans (congrArg₂ _ (Fin.sum_univ_two _) (Fin.sum_univ_two _))

theorem sum_smul_quatUnit (x : QuatLabel → ℝ) :
    ∑ a, x a • quatUnit a = ⟨x (0, 0), x (1, 0), x (0, 1), x (1, 1)⟩ := by
  rw [sum_quatLabel]
  ext <;> simp [quatUnit]

/-- The real part as a linear map. -/
def quatRe : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quatUnit_zero : quatUnit 0 = 1 := quatUnit_00

theorem star_quatUnit_mul (a : QuatLabel) : star (quatUnit a) * quatUnit a = 1 := by
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;> ext <;>
    simp [quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11]

/-- The sign with which `a b*` is a unit. -/
def quatSign (a b : QuatLabel) : ℝ := (quatUnit a * star (quatUnit b) * star (quatUnit (a + b))).re

theorem quatUnit_mul_star (a b : QuatLabel) :
    quatUnit a * star (quatUnit b) = quatSign a b • quatUnit (a + b) := by
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    rcases quatLabel_cases b with rfl | rfl | rfl | rfl <;> ext <;>
    simp [quatSign, quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11,
      one_add_one_zmod_two]

theorem quatSign_mul_self (a b : QuatLabel) : quatSign a b * quatSign a b = 1 := by
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    rcases quatLabel_cases b with rfl | rfl | rfl | rfl <;>
    simp [quatSign, quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11,
      one_add_one_zmod_two]

theorem quatUnit_add (a b : QuatLabel) :
    quatUnit (a + b) = quatSign a b • (quatUnit a * star (quatUnit b)) := by
  rw [quatUnit_mul_star, smul_smul, quatSign_mul_self, one_smul]

/-- The structure constants `Re (a b c)` of the units. -/
def quatCoeff (a b c : QuatLabel) : ℝ := quatRe (quatUnit a * quatUnit b * quatUnit c)

theorem quatCoeff_eq_zero (a b c : QuatLabel) (h : a + b + c ≠ 0) : quatCoeff a b c = 0 := by
  revert h
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    rcases quatLabel_cases b with rfl | rfl | rfl | rfl <;>
    rcases quatLabel_cases c with rfl | rfl | rfl | rfl <;> simp [quatCoeff, quatRe,
    quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11, one_add_one_zmod_two]

/-- The computation for one face in Lemma `l-plus` of arXiv:2012.02591. -/
theorem quatCoeff_cobdry (a b c : QuatLabel) :
    quatCoeff (a + b) (b + c) (c + a) = quatSign a b * quatSign b c * quatSign c a := by
  have h : quatUnit a * star (quatUnit b) * (quatUnit b * star (quatUnit c)) *
      (quatUnit c * star (quatUnit a)) = 1 := by
    have hs (d : QuatLabel) : quatUnit d * star (quatUnit d) = 1 := by
      rcases quatLabel_cases d with rfl | rfl | rfl | rfl <;> ext <;>
    simp [quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11]
    calc _ = quatUnit a * (star (quatUnit b) * quatUnit b) * (star (quatUnit c) * quatUnit c) *
          star (quatUnit a) := by noncomm_ring
      _ = 1 := by rw [star_quatUnit_mul, star_quatUnit_mul, mul_one, mul_one, hs]
  rw [quatCoeff, quatUnit_add, quatUnit_add, quatUnit_add]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, h, smul_eq_mul]
  simp [quatRe]
  ring

/-- `Re (a* x b)` is, up to a sign, the coordinate of `x` along the unit `± a b*`. -/
theorem re_star_mul_mul_sq (a b : QuatLabel) (x : QuatLabel → ℝ) :
    (star (quatUnit a) * (∑ c, x c • quatUnit c) * quatUnit b).re ^ 2 = x (a + b) ^ 2 := by
  rw [sum_smul_quatUnit]
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    rcases quatLabel_cases b with rfl | rfl | rfl | rfl <;>
    simp [quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11,
    one_add_one_zmod_two]

namespace OrientedTriangulation

variable {V E F ι : Type*} (T : OrientedTriangulation V E F)
variable [Fintype F] [DecidableEq E] [Fintype ι]

/-- The quaternion on each oriented edge: the point `∑ x_i j(i)` of the sphere on a nonboundary
edge, and the prescribed value `u` on a boundary edge. -/
noncomputable def quatLink (j : ι → QuatLabel) (u : E → ℍ[ℝ]) (U : T.LinkField ι) (e : E) : ℍ[ℝ] :=
  if h : T.InnerEdge e then ∑ i, (U ⟨e, h⟩).1 i • quatUnit (j i) else u e

variable {T}

theorem quatLink_eq (j : ι → QuatLabel) (h : V → QuatLabel) (U : T.LinkField ι) (e : E) :
    T.quatLink j (fun e => quatUnit (h (T.src e)) * star (quatUnit (h (T.tgt e)))) U e =
      ∑ a, T.linkCoord j (fun e a => if a = T.cobdry h e then
        quatSign (h (T.src e)) (h (T.tgt e)) else 0) U e a • quatUnit a := by
  by_cases he : T.InnerEdge e
  · rw [quatLink, dite_eq_left he]
    simp only [linkCoord_of_inner j _ _ he, coord, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single (j i) fun a ha => by simp [ha.symm]]
    simp
  · rw [quatLink, dite_eq_right he]
    simp only [linkCoord_of_not_inner j _ _ he]
    rw [Fintype.sum_eq_single (T.cobdry h e) fun a ha => by simp [ha]]
    simp [quatUnit_mul_star, cobdry]

/-- The signs of the faces cancel: the content of Lemma `l-plus` of arXiv:2012.02591. -/
theorem faceSign_quatCoeff_cobdry [Fintype E] (H : V → QuatLabel) :
    T.faceSign quatCoeff (T.cobdry H) =
      ∏ e, quatSign (H (T.src e)) (H (T.tgt e)) ^ (T.flags e).card := by
  rw [← prod_faces_eq_prod_edges, faceSign]
  refine prod_congr rfl fun f _ => ?_
  have h0 := T.tgt_side f 0
  have h1 := T.tgt_side f 1
  have h2 := T.tgt_side f 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2
  simp only [cobdry, h0, h1, h2, quatCoeff_cobdry]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- **The linearization identity in the quaternions.** The links lie in the unit sphere of the span
of the units `j i`; the boundary values are `h(A) h(B)*`. -/
theorem IsDisc.quaternion_linearization [Nonempty ι] [DecidableEq ι] (hT : T.IsDisc) (β : ℝ)
    (j : ι → QuatLabel) (h : V → QuatLabel) {g : T.LinkField ι → ℝ}
    (hg : Integrable g (T.linkMeasure ι)) (hinv : T.ReflectionInvariant g)
    {u : E → ℍ[ℝ]} (hu : u = fun e => quatUnit (h (T.src e)) * star (quatUnit (h (T.tgt e)))) :
    ∫ U, g U * ∏ f, (1 + β * (T.quatLink j u U (T.side f 0) * T.quatLink j u U (T.side f 1) *
        T.quatLink j u U (T.side f 2)).re) ∂T.linkMeasure ι =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel,
        ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend h H (T.src e))) *
          T.quatLink j u U e * quatUnit (T.extend h H (T.tgt e))).re ^ 2) ∂T.linkMeasure ι := by
  subst hu
  set b : E → QuatLabel → ℝ := fun e a => if a = T.cobdry h e then
    quatSign (h (T.src e)) (h (T.tgt e)) else 0 with hb
  have key := hT.integral_linearization quatCoeff β j b hg hinv
  have hface (U : T.LinkField ι) (f : F) := faceVal_eq (T := T) quatUnit quatRe
    (T.linkCoord j b U) f
  simp only [quatLink_eq]
  refine Eq.trans (Eq.trans ?_ key) ?_
  · refine integral_congr_ae (.of_forall fun U => ?_)
    exact congrArg (g U * ·) (prod_congr rfl fun f _ => by
      rw [show T.faceVal quatCoeff (T.linkCoord j b U) f = _ from hface U f]; rfl)
  refine integral_congr_ae (.of_forall fun U => ?_)
  refine congrArg (fun s : ℝ => g U * (1 + β ^ Fintype.card F * s)) ?_
  have hnot {e : E} (he : T.BdryEdge e) : ¬ T.InnerEdge e := by
    rw [BdryEdge] at he; rw [InnerEdge, he]; decide
  rw [hT.sum_prod_eq_sum_vertex quatCoeff_eq_zero h fun e he a ha => by
    rw [linkCoord_of_not_inner j b U (hnot he), hb]; simp [ha]]
  refine sum_congr rfl fun H _ => ?_
  rw [faceSign_quatCoeff_cobdry, ← prod_mul_distrib,
    ← Fintype.prod_subtype_mul_prod_subtype (fun e => T.InnerEdge e)]
  rw [prod_eq_one (s := (univ : Finset {e // ¬ T.InnerEdge e})), mul_one]
  · refine prod_congr rfl fun e _ => ?_
    rw [e.2, re_star_mul_mul_sq, pow_two (quatSign _ _), quatSign_mul_self, one_mul]
    rfl
  · intro e _
    have he := (hT.bdry_or_inner e.1).resolve_right e.2
    rw [he, pow_one, pow_one, linkCoord_of_not_inner j b U e.2, cobdry_extend_of_bdry he, hb,
      extend_of_bdry ⟨e.1, he, .inl rfl⟩, extend_of_bdry ⟨e.1, he, .inr rfl⟩]
    simp [quatSign_mul_self]

end OrientedTriangulation

/-! ### The links in `SU(2)` -/

/-- The coordinates of a quaternion. -/
def quatCoord (q : ℍ[ℝ]) (a : QuatLabel) : ℝ :=
  if a = (0, 0) then q.re else if a = (1, 0) then q.imI else if a = (0, 1) then q.imJ else q.imK

theorem sum_quatCoord (q : ℍ[ℝ]) : ∑ a, quatCoord q a • quatUnit a = q := by
  rw [sum_smul_quatUnit]
  ext <;> simp [quatCoord]

theorem quatCoord_sum (x : QuatLabel → ℝ) : quatCoord (∑ a, x a • quatUnit a) = x := by
  rw [sum_smul_quatUnit]
  funext a
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;> simp [quatCoord]

theorem sum_quatCoord_sq {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ∑ a, quatCoord q a ^ 2 = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', hq] at h
  rw [sum_quatLabel]
  simp only [quatCoord]
  simp
  linarith

/-- Every unit quaternion is the value of exactly one point of the sphere with coordinates
labelled by `1, i, j, k`. -/
theorem existsUnique_unitSphere_quat {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    ∃! x : UnitSphere QuatLabel, ∑ a, x.1 a • quatUnit a = q := by
  refine ⟨⟨WithLp.toLp 2 (quatCoord q), ?_⟩, sum_quatCoord q, fun x hx => ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa only [Real.norm_eq_abs, sq_abs] using sum_quatCoord_sq hq
  · refine Subtype.ext (PiLp.ext fun a => ?_)
    rw [← congrFun (quatCoord_sum x.1) a, hx]

namespace OrientedTriangulation

variable {V E F : Type*} {T : OrientedTriangulation V E F}
variable [Fintype F] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]

/-- **arXiv:2012.02591, Proposition `prop-linearization` for `SU(2)`**, before division by the
normalization constants, on every triangulated disc: links in the unit quaternions, boundary values
`h(A) h(B)*` with `h` in `{1, i, j, k}`. -/
theorem IsDisc.su2_linearization (hT : T.IsDisc) (β : ℝ) (h : V → QuatLabel)
    {g : T.LinkField QuatLabel → ℝ} (hg : Integrable g (T.linkMeasure QuatLabel))
    (hinv : T.ReflectionInvariant g)
    {u : E → ℍ[ℝ]} (hu : u = fun e => quatUnit (h (T.src e)) * star (quatUnit (h (T.tgt e)))) :
    ∫ U, g U * ∏ f, (1 + β * (T.quatLink id u U (T.side f 0) * T.quatLink id u U (T.side f 1) *
        T.quatLink id u U (T.side f 2)).re) ∂T.linkMeasure QuatLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel,
        ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend h H (T.src e))) *
          T.quatLink id u U e * quatUnit (T.extend h H (T.tgt e))).re ^ 2)
            ∂T.linkMeasure QuatLabel :=
  hT.quaternion_linearization β id h hg hinv hu

/-- **arXiv:2012.02591, Proposition `prop-linearization-intro` for `SU(2)`**, on every triangulated
disc: the links and the vertex units on the boundary are `1`. -/
theorem IsDisc.su2_linearization_one (hT : T.IsDisc) (β : ℝ)
    {g : T.LinkField QuatLabel → ℝ} (hg : Integrable g (T.linkMeasure QuatLabel))
    (hinv : T.ReflectionInvariant g) :
    ∫ U, g U * ∏ f, (1 + β * (T.quatLink id 1 U (T.side f 0) * T.quatLink id 1 U (T.side f 1) *
        T.quatLink id 1 U (T.side f 2)).re) ∂T.linkMeasure QuatLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel,
        ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend 0 H (T.src e))) *
          T.quatLink id 1 U e * quatUnit (T.extend 0 H (T.tgt e))).re ^ 2)
            ∂T.linkMeasure QuatLabel :=
  hT.quaternion_linearization β id 0 hg hinv (by funext e; simp [quatUnit_zero])

end OrientedTriangulation

/-! ### The links in `S²` -/

/-- The labels of the imaginary units `i, j, k`. -/
abbrev ImLabel : Type := {a : QuatLabel // a ≠ 0}

instance : Nonempty ImLabel := ⟨⟨(1, 0), by decide⟩⟩

/-- The points of the sphere with coordinates labelled by `i, j, k` are quaternions without real
part. -/
theorem re_sum_imLabel (x : ImLabel → ℝ) : (∑ i, x i • quatUnit i.1).re = 0 := by
  rw [show ∀ q : ℍ[ℝ], q.re = quatRe q from fun _ => rfl, map_sum]
  refine sum_eq_zero fun i _ => ?_
  have : i.1 ≠ (0, 0) := i.2
  simp [quatRe, quatUnit, this]

theorem sum_imLabel {M : Type*} [AddCommMonoid M] (f : QuatLabel → M) (h0 : f 0 = 0) :
    ∑ i : ImLabel, f i.1 = ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ≠ 0) f,
    sum_eq_zero (s := (univ : Finset {a : QuatLabel // ¬ a ≠ 0})), add_zero]
  intro a _
  rw [not_not.mp a.2, h0]

/-- Every unit quaternion without real part is the value of exactly one point of the sphere with
coordinates labelled by `i, j, k`. -/
theorem existsUnique_unitSphere_im {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (hre : q.re = 0) :
    ∃! x : UnitSphere ImLabel, ∑ i, x.1 i • quatUnit i.1 = q := by
  have h0 : quatCoord q 0 = 0 := hre
  refine ⟨⟨WithLp.toLp 2 fun i => quatCoord q i.1, ?_⟩, ?_, fun x hx => ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [sum_imLabel (fun a => quatCoord q a ^ 2) (by simp [h0]), sum_quatCoord_sq hq]
  · change ∑ i : ImLabel, quatCoord q i.1 • quatUnit i.1 = q
    rw [sum_imLabel (fun a => quatCoord q a • quatUnit a) (by simp [h0]), sum_quatCoord]
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    let y : QuatLabel → ℝ := fun a => if h : a ≠ 0 then x.1 ⟨a, h⟩ else 0
    have hy (i : ImLabel) : y i.1 = x.1 i := by simp only [y]; rw [dite_eq_left i.2]
    have hs : ∑ a, y a • quatUnit a = q := by
      rw [← sum_imLabel (fun a => y a • quatUnit a) (by simp [y]), ← hx]
      exact sum_congr rfl fun i _ => by rw [hy]
    rw [← hy, ← congrFun (quatCoord_sum y) i.1, hs]

theorem re_star_mul_mul_self (a : QuatLabel) (q : ℍ[ℝ]) :
    (star (quatUnit a) * q * quatUnit a).re = q.re := by
  rcases quatLabel_cases a with rfl | rfl | rfl | rfl <;>
    simp [quatUnit_00, quatUnit_10, quatUnit_01, quatUnit_11]

namespace OrientedTriangulation

variable {V E F : Type*} {T : OrientedTriangulation V E F}
variable [Fintype F] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]

/-- **The linearization identity remains true for `S²`**, with boundary values `h(A) h(B)*` and the
same sum over all maps `H` from the nonboundary vertices to `{1, i, j, k}`. -/
theorem IsDisc.s2_linearization (hT : T.IsDisc) (β : ℝ) (h : V → QuatLabel)
    {g : T.LinkField ImLabel → ℝ} (hg : Integrable g (T.linkMeasure ImLabel))
    (hinv : T.ReflectionInvariant g)
    {u : E → ℍ[ℝ]} (hu : u = fun e => quatUnit (h (T.src e)) * star (quatUnit (h (T.tgt e)))) :
    ∫ U, g U * ∏ f, (1 + β * (T.quatLink Subtype.val u U (T.side f 0) *
        T.quatLink Subtype.val u U (T.side f 1) *
        T.quatLink Subtype.val u U (T.side f 2)).re) ∂T.linkMeasure ImLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel,
        ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend h H (T.src e))) *
          T.quatLink Subtype.val u U e * quatUnit (T.extend h H (T.tgt e))).re ^ 2)
            ∂T.linkMeasure ImLabel :=
  hT.quaternion_linearization β Subtype.val h hg hinv hu

/-- **arXiv:2012.02591, Proposition `prop-linearization-intro` with `SU(2)` replaced by `S²`**, and
nothing else changed: the links and the vertex units on the boundary are `1`, and `H` runs over all
maps from the nonboundary vertices to `{1, i, j, k}`. The remark after Definition
`def-lattice-gauge` there conjectures that this fails. -/
theorem IsDisc.s2_linearization_one (hT : T.IsDisc) (β : ℝ)
    {g : T.LinkField ImLabel → ℝ} (hg : Integrable g (T.linkMeasure ImLabel))
    (hinv : T.ReflectionInvariant g) :
    ∫ U, g U * ∏ f, (1 + β * (T.quatLink Subtype.val 1 U (T.side f 0) *
        T.quatLink Subtype.val 1 U (T.side f 1) *
        T.quatLink Subtype.val 1 U (T.side f 2)).re) ∂T.linkMeasure ImLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel,
        ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend 0 H (T.src e))) *
          T.quatLink Subtype.val 1 U e * quatUnit (T.extend 0 H (T.tgt e))).re ^ 2)
            ∂T.linkMeasure ImLabel :=
  hT.quaternion_linearization β Subtype.val 0 hg hinv (by funext e; simp [quatUnit_zero])

omit [Fintype V] [DecidableEq V] in
/-- For links in `S²` the terms with equal units at the ends of a nonboundary edge vanish. -/
theorem prod_re_sq_eq_zero (u : E → ℍ[ℝ]) (U : T.LinkField ImLabel) {H : V → QuatLabel}
    {e : E} (he : T.InnerEdge e) (h : H (T.src e) = H (T.tgt e)) :
    ∏ e : {e // T.InnerEdge e}, (star (quatUnit (H (T.src e))) *
      T.quatLink Subtype.val u U e * quatUnit (H (T.tgt e))).re ^ 2 = 0 := by
  refine prod_eq_zero (mem_univ ⟨e, he⟩) ?_
  rw [quatLink, dite_eq_left he, ← h, re_star_mul_mul_self, re_sum_imLabel]
  norm_num

/-- **arXiv:2012.02591, Proposition `th-split-S2`**, on every triangulated disc: links in `S²`,
boundary values `h(A) h(B)*` with `h(A) ≠ h(B)`, and the sum over the maps `H` that extend `h` and
take different values at the ends of every edge (the antiferromagnetic 4-state Potts model). -/
theorem IsDisc.s2_linearization_antiferromagnetic (hT : T.IsDisc) (β : ℝ) (h : V → QuatLabel)
    (hne : ∀ e, T.BdryEdge e → h (T.src e) ≠ h (T.tgt e))
    {g : T.LinkField ImLabel → ℝ} (hg : Integrable g (T.linkMeasure ImLabel))
    (hinv : T.ReflectionInvariant g)
    {u : E → ℍ[ℝ]} (hu : u = fun e => quatUnit (h (T.src e)) * star (quatUnit (h (T.tgt e)))) :
    ∫ U, g U * ∏ f, (1 + β * (T.quatLink Subtype.val u U (T.side f 0) *
        T.quatLink Subtype.val u U (T.side f 1) *
        T.quatLink Subtype.val u U (T.side f 2)).re) ∂T.linkMeasure ImLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F *
        ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel with
            ∀ e, T.extend h H (T.src e) ≠ T.extend h H (T.tgt e),
          ∏ e : {e // T.InnerEdge e}, (star (quatUnit (T.extend h H (T.src e))) *
            T.quatLink Subtype.val u U e * quatUnit (T.extend h H (T.tgt e))).re ^ 2)
              ∂T.linkMeasure ImLabel := by
  rw [hT.s2_linearization β h hg hinv hu]
  refine integral_congr_ae (.of_forall fun U => ?_)
  refine congrArg (fun s : ℝ => g U * (1 + β ^ Fintype.card F * s)) ?_
  refine (sum_filter_of_ne fun H _ hH => ?_).symm
  intro e he
  refine hH ?_
  rcases hT.bdry_or_inner e with hb | hi
  · rw [extend_of_bdry ⟨e, hb, .inl rfl⟩, extend_of_bdry ⟨e, hb, .inr rfl⟩] at he
    exact absurd he (hne e hb)
  · exact prod_re_sq_eq_zero u U hi he

end OrientedTriangulation

end LGT.Euclidean
