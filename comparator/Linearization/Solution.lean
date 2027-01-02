/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.ImaginaryUnits
import LGTLean.Models.Linearization.OctonionCounterexample

/-!
# Linearization of lattice gauge theory on a polygon, for links in `S⁷` and in `S²`: proofs

The definitions and the statements repeat those of `Challenge.lean`. The library treats octonions as
a type with a product; the lemmas below identify it with the pairs of quaternions used here. The
polygons are `LGT.Euclidean.OrientedTriangulation.polygon13` and `polygon24`, and the proofs are
`octonion_linearization_fails`, `IsDisc.s2_linearization_one` and `s2_linearization_imaginary_fails`
in the namespace `LGT.Euclidean.OrientedTriangulation`.
-/

open Finset MeasureTheory

open scoped Quaternion

namespace LGTComparator.Linearization

/-! ### Triangulated polygons -/

/-- A triangulated oriented surface: oriented edges with their endpoints, and faces with their three
sides in cyclic order. -/
structure OrientedTriangulation (V E F : Type) where
  /-- The start of an edge. -/
  src : E → V
  /-- The end of an edge. -/
  tgt : E → V
  /-- The three sides of a face, in cyclic order. -/
  side : F → Fin 3 → E
  /-- The sides of a face form an oriented cycle. -/
  tgt_side : ∀ f i, tgt (side f i) = src (side f (i + 1))

namespace OrientedTriangulation

variable {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]
  (T : OrientedTriangulation V E F)

/-- The faces having the edge `e` as a side, with the position of the side. -/
def flags (e : E) : Finset (F × Fin 3) := univ.filter fun p ↦ T.side p.1 p.2 = e

/-- A boundary edge is a side of one face. -/
abbrev BdryEdge (e : E) : Prop := (T.flags e).card = 1

/-- A nonboundary edge is a side of two faces. -/
abbrev InnerEdge (e : E) : Prop := (T.flags e).card = 2

/-- A boundary vertex is an endpoint of a boundary edge. -/
abbrev BdryVertex (v : V) : Prop := ∃ e, T.BdryEdge e ∧ (T.src e = v ∨ T.tgt e = v)

omit [DecidableEq V] in
/-- The triangulation is a disc: every edge is a side of one or two faces, any two faces are joined
through common edges, the graph of vertices and edges is connected, the boundary is nonempty and
connected, and the Euler characteristic is `1`. -/
structure IsDisc : Prop where
  bdry_or_inner : ∀ e, T.BdryEdge e ∨ T.InnerEdge e
  face_connected : ∀ p : F → Prop, (∃ f, p f) →
    (∀ f i f' i', T.side f i = T.side f' i' → p f → p f') → ∀ f, p f
  vertex_connected : ∀ p : V → Prop, (∃ v, p v) →
    (∀ e, p (T.src e) ↔ p (T.tgt e)) → ∀ v, p v
  exists_bdry : ∃ e, T.BdryEdge e
  bdry_connected : ∀ p : V → Prop, (∃ v, T.BdryVertex v ∧ p v) →
    (∀ e, T.BdryEdge e → (p (T.src e) ↔ p (T.tgt e))) → ∀ v, T.BdryVertex v → p v
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 1

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] in
/-- The faces are regular triangles of the triangular lattice: the vertices are distinct points
`a + b ω`, written `(a, b)`, for a cubic root of unity `ω ≠ 1`, and the three sides of every face
are steps along `1`, `ω` and `ω² = -1 - ω`. -/
def IsRegular : Prop :=
  ∃ pos : V → ℤ × ℤ, Function.Injective pos ∧
    ∀ f, univ.image (fun i ↦ pos (T.tgt (T.side f i)) - pos (T.src (T.side f i))) =
      {(1, 0), (0, 1), (-1, -1)}

/-- A map on the nonboundary vertices extended by `0`, the label of the unit `1`, to the boundary
vertices. -/
def extend {A : Type} [Zero A] (H : {v // ¬ T.BdryVertex v} → A) (v : V) : A :=
  if hv : T.BdryVertex v then 0 else H ⟨v, hv⟩

/-! ### Links in a unit sphere -/

/-- The unit sphere of the Euclidean space with coordinates labelled by `ι`. -/
abbrev UnitSphere (ι : Type) [Fintype ι] : Type := Metric.sphere (0 : EuclideanSpace ℝ ι) 1

/-- The rotation invariant probability measure on the unit sphere. -/
noncomputable def sphereMeasure (ι : Type) [Fintype ι] : Measure (UnitSphere ι) :=
  ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere

/-- A field of links: a point of the sphere on every nonboundary edge. -/
abbrev LinkField (ι : Type) [Fintype ι] : Type := {e // T.InnerEdge e} → UnitSphere ι

/-- The product `dU` of the uniform measures on the nonboundary edges. -/
noncomputable def linkMeasure (ι : Type) [Fintype ι] : Measure (T.LinkField ι) :=
  Measure.pi fun _ ↦ sphereMeasure ι

/-- An observable `g` is invariant under the reflections in the coordinate hyperplanes: it has equal
values on two fields that differ by the sign of one coordinate of one link. -/
def ReflectionInvariant {ι : Type} [Fintype ι] (g : T.LinkField ι → ℝ) : Prop :=
  ∀ (e : {e // T.InnerEdge e}) (i : ι) (U U' : T.LinkField ι),
    (U' e).val i = -(U e).val i → (∀ e' i', (e', i') ≠ (e, i) → (U' e').val i' = (U e').val i') →
      g U' = g U

/-! ### Links in `S⁷` -/

/-- The labels of the quaternion units: `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` for `1`, `i`, `j`,
`k`. -/
abbrev QuatLabel : Type := ZMod 2 × ZMod 2

/-- The quaternion with the given coordinates. -/
def quatOf (x : QuatLabel → ℝ) : ℍ[ℝ] := ⟨x (0, 0), x (1, 0), x (0, 1), x (1, 1)⟩

/-- The octonions as pairs of quaternions. -/
abbrev Octonion : Type := ℍ[ℝ] × ℍ[ℝ]

/-- The product of octonions, `(a, b) (c, d) = (a c - d* b, d a + b c*)` (Cayley–Dickson). -/
def octMul (x y : Octonion) : Octonion :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- The conjugation of octonions, `(a, b)* = (a*, -b)`. -/
def octConj (x : Octonion) : Octonion := (star x.1, -x.2)

/-- The real part of an octonion. -/
def octRe (x : Octonion) : ℝ := x.1.re

/-- The labels of the octonion units: `(a, 0)` for `(a, 0)` and `(a, 1)` for `(0, a)`, where `a` is
a quaternion unit. -/
abbrev OctLabel : Type := QuatLabel × ZMod 2

/-- The octonion with the given coordinates. -/
def octOf (x : OctLabel → ℝ) : Octonion := (quatOf fun a ↦ x (a, 0), quatOf fun a ↦ x (a, 1))

/-- The octonion unit with the label `a`. -/
def octUnit (a : OctLabel) : Octonion := octOf (Pi.single a 1)

/-- The octonion `U(AB)` of an edge, `1` on the boundary. -/
noncomputable def octLink (U : T.LinkField OctLabel) (e : E) : Octonion :=
  if h : T.InnerEdge e then octOf fun a ↦ (U ⟨e, h⟩).val a else octUnit 0

/-- **The identity for `S⁷`** with the coupling `β`: the equation of Proposition
`prop-linearization-intro` of arXiv:2012.02591 with octonions of norm one in place of `SU(2)` and
the eight octonion units in place of `{1, i, j, k}`. -/
def OctonionIdentity (β : ℝ) : Prop :=
  ∀ g : T.LinkField OctLabel → ℝ, Integrable g (T.linkMeasure OctLabel) → T.ReflectionInvariant g →
    ∫ U, g U * ∏ f, (1 + β * octRe (octMul (octMul (T.octLink U (T.side f 0))
        (T.octLink U (T.side f 1))) (T.octLink U (T.side f 2)))) ∂T.linkMeasure OctLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ H : {v // ¬ T.BdryVertex v} → OctLabel,
        ∏ e : {e // T.InnerEdge e},
          octRe (octMul (octMul (octConj (octUnit (T.extend H (T.src e)))) (T.octLink U e))
            (octUnit (T.extend H (T.tgt e)))) ^ 2) ∂T.linkMeasure OctLabel

/-! ### Links in `S²` -/

/-- The labels of the imaginary units `i`, `j`, `k`. -/
abbrev ImLabel : Type := {a : QuatLabel // a ≠ 0}

/-- The quaternion unit with the label `a`. -/
def quatUnit (a : QuatLabel) : ℍ[ℝ] := quatOf (Pi.single a 1)

/-- The quaternion `U(AB)` of an edge: an imaginary quaternion of norm one, and `1` on the
boundary. -/
noncomputable def imLink (U : T.LinkField ImLabel) (e : E) : ℍ[ℝ] :=
  if h : T.InnerEdge e then quatOf fun a ↦ if ha : a ≠ 0 then (U ⟨e, h⟩).val ⟨a, ha⟩ else 0 else 1

/-- **The identity for `S²`** with the coupling `β` and the units with labels in `S`: the equation
of Proposition `prop-linearization-intro` of arXiv:2012.02591 with imaginary quaternions of norm one
in place of `SU(2)` and the sum over the maps from the nonboundary vertices to `S`. -/
def ImaginaryIdentity (S : Finset QuatLabel) (β : ℝ) : Prop :=
  ∀ g : T.LinkField ImLabel → ℝ, Integrable g (T.linkMeasure ImLabel) → T.ReflectionInvariant g →
    ∫ U, g U * ∏ f, (1 + β * (T.imLink U (T.side f 0) * T.imLink U (T.side f 1) *
        T.imLink U (T.side f 2)).re) ∂T.linkMeasure ImLabel =
      ∫ U, g U * (1 + β ^ Fintype.card F *
        ∑ H : {v // ¬ T.BdryVertex v} → QuatLabel with ∀ v, H v ∈ S,
          ∏ e : {e // T.InnerEdge e},
            (star (quatUnit (T.extend H (T.src e))) * T.imLink U e *
              quatUnit (T.extend H (T.tgt e))).re ^ 2) ∂T.linkMeasure ImLabel

/-! ### Comparison with the library -/

section Bridge

/-- The triangulation as one of the library. -/
def toLib {V E F : Type} (T : OrientedTriangulation V E F) :
    LGT.Euclidean.OrientedTriangulation V E F :=
  ⟨T.src, T.tgt, T.side, T.tgt_side⟩

/-- A triangulation of the library. -/
def ofLib {V E F : Type} (T : LGT.Euclidean.OrientedTriangulation V E F) :
    OrientedTriangulation V E F :=
  ⟨T.src, T.tgt, T.side, T.tgt_side⟩

omit [DecidableEq V] in
theorem isDisc_iff : T.IsDisc ↔ T.toLib.IsDisc :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

omit [Fintype V] in
theorem extend_eq {A : Type} [AddCommGroup A] (H : {v // ¬ T.BdryVertex v} → A) (v : V) :
    T.extend H v = T.toLib.extend 0 H v := by
  have h (T' : LGT.Euclidean.OrientedTriangulation V E F) (H : {v // ¬ T'.BdryVertex v} → A) :
      (if hv : T'.BdryVertex v then 0 else H ⟨v, hv⟩) = T'.extend 0 H v := by
    by_cases hv : T'.BdryVertex v
    · rw [dite_eq_left hv, LGT.Euclidean.OrientedTriangulation.extend_of_bdry hv, Pi.zero_apply]
    · rw [dite_eq_right hv, LGT.Euclidean.OrientedTriangulation.extend_of_not_bdry hv]
  exact h T.toLib H

theorem quatOf_eq (x : QuatLabel → ℝ) : quatOf x = ∑ a, x a • LGT.Euclidean.quatUnit a :=
  (LGT.Euclidean.sum_smul_quatUnit x).symm

theorem quatUnit_eq (a : QuatLabel) : quatUnit a = LGT.Euclidean.quatUnit a := by
  rw [quatUnit, quatOf_eq, Fintype.sum_eq_single a fun b hb ↦ by simp [hb], Pi.single_eq_same,
    one_smul]

theorem octOf_eq (x : OctLabel → ℝ) : octOf x = ∑ a, x a • LGT.Euclidean.octUnit a := by
  rw [LGT.Euclidean.sum_smul_octUnit, octOf, quatOf_eq, quatOf_eq]
  rfl

theorem octUnit_eq (a : OctLabel) : octUnit a = LGT.Euclidean.octUnit a := by
  rw [octUnit, octOf_eq, Fintype.sum_eq_single a fun b hb ↦ by simp [hb], Pi.single_eq_same,
    one_smul]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem octLink_eq (U : T.LinkField OctLabel) (e : E) : T.octLink U e = T.toLib.octLink U e := by
  unfold octLink LGT.Euclidean.OrientedTriangulation.octLink
  rw [octUnit_eq, LGT.Euclidean.octUnit_zero]
  simp only [octOf_eq]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem imLink_eq (U : T.LinkField ImLabel) (e : E) :
    T.imLink U e = T.toLib.quatLink Subtype.val 1 U e := by
  unfold imLink LGT.Euclidean.OrientedTriangulation.quatLink
  refine dite_congr rfl (fun h ↦ ?_) fun h ↦ rfl
  rw [quatOf_eq, ← LGT.Euclidean.sum_imLabel _ (by simp)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left i.property]; rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem reflectionInvariant_iff {ι : Type} [Fintype ι] [DecidableEq ι] (g : T.LinkField ι → ℝ) :
    T.ReflectionInvariant g ↔ T.toLib.ReflectionInvariant g := by
  have h (T' : LGT.Euclidean.OrientedTriangulation V E F) (g : T'.LinkField ι → ℝ) :
      (∀ (e : {e // T'.InnerEdge e}) (i : ι) (U U' : T'.LinkField ι),
        (U' e).val i = -(U e).val i →
          (∀ e' i', (e', i') ≠ (e, i) → (U' e').val i' = (U e').val i') → g U' = g U) ↔
        T'.ReflectionInvariant g := by
    constructor
    · intro h e i U
      refine h e i U _ ?_ fun e' i' h' ↦ ?_
      · rw [Function.update_self, LGT.Euclidean.reflectCoord_apply, ite_eq_left rfl]
      · by_cases he : e' = e
        · subst he
          rw [Function.update_self, LGT.Euclidean.reflectCoord_apply,
            ite_eq_right fun hi ↦ h' (by rw [hi])]
        · rw [Function.update_of_ne he]
    · intro h e i U U' h1 h2
      rw [← h e i U]
      congr 1
      funext e'
      ext i'
      by_cases he : e' = e
      · subst he
        rw [Function.update_self, LGT.Euclidean.reflectCoord_apply]
        split_ifs with hi
        · rw [hi, h1]
        · exact h2 e' i' fun h ↦ hi (congrArg Prod.snd h)
      · rw [Function.update_of_ne he]
        exact h2 e' i' fun h ↦ he (congrArg Prod.fst h)
  exact h T.toLib g

end Bridge

open LGT.Euclidean.OrientedTriangulation (polygon13 polygon13_isDisc polygon13_lattice polygon24
  polygon24_isDisc polygon24_lattice)

/-! ### The theorems -/

/-- **The identity fails for `S⁷`**: there is a polygon with 13 faces, triangulated by regular
triangles, for which it is false for every `β ≠ 0`. -/
theorem octonionIdentity_fails : ∃ T : OrientedTriangulation (Fin 12) (Fin 24) (Fin 13),
    T.IsDisc ∧ T.IsRegular ∧ ∀ β : ℝ, β ≠ 0 → ¬ T.OctonionIdentity β := by
  refine ⟨ofLib polygon13,
    (isDisc_iff _).2 polygon13_isDisc,
    ⟨_, polygon13_lattice⟩, fun β hβ h ↦ ?_⟩
  obtain ⟨g, hg, hr, h1⟩ :=
    LGT.Euclidean.OrientedTriangulation.octonion_linearization_fails hβ
  have h2 := h g hg ((reflectionInvariant_iff (ofLib polygon13) g).2 hr)
  simp only [octLink_eq, octUnit_eq, extend_eq] at h2
  exact h1 h2

/-- **The identity holds for `S²`** with the sum over all maps to `{1, i, j, k}`, on every
triangulated disc and for every `β`. -/
theorem imaginaryIdentity_univ (hT : T.IsDisc) (β : ℝ) : T.ImaginaryIdentity univ β := by
  intro g hg hr
  have h := ((isDisc_iff T).1 hT).s2_linearization_one β hg ((reflectionInvariant_iff T g).1 hr)
  simp only [imLink_eq, quatUnit_eq, extend_eq, Finset.mem_univ, implies_true, Finset.filter_true]
  exact h

/-- **The identity fails for `S²`** with the sum over the maps to `{i, j, k}`: there is a polygon
with 24 faces, triangulated by regular triangles, for which it is false for every `β ≠ 0`. -/
theorem imaginaryIdentity_imaginary_fails :
    ∃ T : OrientedTriangulation (Fin 19) (Fin 42) (Fin 24),
      T.IsDisc ∧ T.IsRegular ∧ ∀ β : ℝ, β ≠ 0 → ¬ T.ImaginaryIdentity {a | a ≠ 0} β := by
  refine ⟨ofLib polygon24,
    (isDisc_iff _).2 polygon24_isDisc,
    ⟨_, polygon24_lattice⟩, fun β hβ h ↦ ?_⟩
  obtain ⟨g, hg, hr, h1⟩ :=
    LGT.Euclidean.OrientedTriangulation.s2_linearization_imaginary_fails hβ
  have h2 := h g hg ((reflectionInvariant_iff (ofLib polygon24) g).2 hr)
  simp only [imLink_eq, quatUnit_eq, extend_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h2
  exact h1 h2

end OrientedTriangulation

end LGTComparator.Linearization
