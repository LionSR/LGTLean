/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Linearization of lattice gauge theory on a polygon, for links in `S⁷` and in `S²`

M. Skopenkov, arXiv:2012.02591, proves for a polygon triangulated by regular triangles and links
`U(AB)` in `SU(2) = S³` that
```
∫ dU g(U) ∏_{ABC} (1 + β Re (U(AB) U(BC) U(CA)))
  = ∫ dU g(U) (1 + β^{|F|} Σ_H ∏_{AB} Re² (H(A)* U(AB) H(B)))
```
for every integrable `g` that is invariant under the reflections in the coordinate hyperplanes.
Here `H` runs over the maps from the nonboundary vertices to the units `{1, i, j, k}`, and `U` and
`H` are `1` on the boundary (Proposition `prop-linearization-intro`). The source adds: "we
conjecture that Proposition […] does not remain true literally for `SU(2)` replaced by `S⁷` or
`S²`", where `S⁷` is the set of octonions of norm one and `S²` the set of imaginary quaternions of
norm one.

**The statements.**
* For `S⁷` with the eight octonion units the conjecture is true: on a polygon with 13 faces the
  identity fails for every `β ≠ 0`.
* For `S²` with the links replaced and the sum still over all maps to `{1, i, j, k}` the conjecture
  is false: the identity holds on every triangulated disc.
* For `S²` with the sum over the maps to the units contained in `S²`, which are `i, j, k`, the
  conjecture is true: on a polygon with 24 faces the identity fails for every `β ≠ 0`.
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

/-! ### The statements -/

/-- **The identity fails for `S⁷`**: there is a polygon with 13 faces, triangulated by regular
triangles, for which it is false for every `β ≠ 0`. -/
theorem octonionIdentity_fails : ∃ T : OrientedTriangulation (Fin 12) (Fin 24) (Fin 13),
    T.IsDisc ∧ T.IsRegular ∧ ∀ β : ℝ, β ≠ 0 → ¬ T.OctonionIdentity β := by
  sorry

/-- **The identity holds for `S²`** with the sum over all maps to `{1, i, j, k}`, on every
triangulated disc and for every `β`. -/
theorem imaginaryIdentity_univ (hT : T.IsDisc) (β : ℝ) : T.ImaginaryIdentity univ β := by
  sorry

/-- **The identity fails for `S²`** with the sum over the maps to `{i, j, k}`: there is a polygon
with 24 faces, triangulated by regular triangles, for which it is false for every `β ≠ 0`. -/
theorem imaginaryIdentity_imaginary_fails :
    ∃ T : OrientedTriangulation (Fin 19) (Fin 42) (Fin 24),
      T.IsDisc ∧ T.IsRegular ∧ ∀ β : ℝ, β ≠ 0 → ¬ T.ImaginaryIdentity {a | a ≠ 0} β := by
  sorry

end OrientedTriangulation

end LGTComparator.Linearization
