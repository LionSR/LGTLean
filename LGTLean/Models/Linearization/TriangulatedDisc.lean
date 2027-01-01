/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Oriented triangulated discs

The polygons of M. Skopenkov, arXiv:2012.02591, Definition `def-lattice-gauge`, are triangulated
by regular triangles, and every edge is oriented along one of the three cubic roots of `1`, so
that the three sides of each face form an oriented cycle. `LGT.Euclidean.OrientedTriangulation`
keeps only the incidence of vertices, oriented edges and faces.
`LGT.Euclidean.OrientedTriangulation.IsDisc` says that it is a disc: a strongly connected surface
with nonempty connected boundary and Euler characteristic `1`.

The result used in the linearization identity is the `homological argument` of the proof of
Proposition `prop-linearization` there: a labelling of the edges by an elementary abelian
`2`-group that is closed on every face and is a coboundary `h A + h B` on the boundary edges is
the coboundary of exactly one labelling of the vertices that extends `h`
(`IsDisc.exists_cobdry_eq`, `IsDisc.cobdry_extend_injective`). The vanishing of the first
cohomology is derived from the Euler characteristic by counting dimensions over `ZMod 2`.

The modules under `LGTLean/Models/Linearization/` treat the Euclidean formulation, which is outside the scope
of `docs/plan.md`; no other module of the library imports them.
-/

open Finset

namespace LGT.Euclidean

variable {V E F : Type*}

/-- Vertices `V`, oriented edges `E` and faces `F`; the sides `AB`, `BC`, `CA` of a face are
`side f 0`, `side f 1`, `side f 2`, and each ends where the next one starts. -/
structure OrientedTriangulation (V E F : Type*) where
  /-- The start of an edge. -/
  src : E → V
  /-- The end of an edge. -/
  tgt : E → V
  /-- The three sides of a face, in cyclic order. -/
  side : F → Fin 3 → E
  /-- The sides of a face form an oriented cycle. -/
  tgt_side : ∀ f i, tgt (side f i) = src (side f (i + 1))

namespace OrientedTriangulation

variable (T : OrientedTriangulation V E F)

section Defs

variable [Fintype F] [DecidableEq E]

/-- The pairs of a face and a side of it that is the edge `e`. -/
def flags (e : E) : Finset (F × Fin 3) := univ.filter fun p => T.side p.1 p.2 = e

/-- A boundary edge is a side of one face. -/
abbrev BdryEdge (e : E) : Prop := (T.flags e).card = 1

/-- A nonboundary edge is a side of two faces. -/
abbrev InnerEdge (e : E) : Prop := (T.flags e).card = 2

/-- A boundary vertex is an endpoint of a boundary edge. -/
abbrev BdryVertex (v : V) : Prop := ∃ e, T.BdryEdge e ∧ (T.src e = v ∨ T.tgt e = v)

/-- The triangulation is a disc: every edge is a side of one or two faces, any two faces are
joined through common edges, the graph of vertices and edges is connected, the boundary is
nonempty and connected, and the Euler characteristic is `1`. By the classification of surfaces
these are exactly the triangulated discs. -/
structure IsDisc [Fintype V] [Fintype E] : Prop where
  bdry_or_inner : ∀ e, T.BdryEdge e ∨ T.InnerEdge e
  face_connected : ∀ p : F → Prop, (∃ f, p f) →
    (∀ f i f' i', T.side f i = T.side f' i' → p f → p f') → ∀ f, p f
  vertex_connected : ∀ p : V → Prop, (∃ v, p v) →
    (∀ e, p (T.src e) ↔ p (T.tgt e)) → ∀ v, p v
  exists_bdry : ∃ e, T.BdryEdge e
  bdry_connected : ∀ p : V → Prop, (∃ v, T.BdryVertex v ∧ p v) →
    (∀ e, T.BdryEdge e → (p (T.src e) ↔ p (T.tgt e))) → ∀ v, T.BdryVertex v → p v
  euler : Fintype.card V + Fintype.card F = Fintype.card E + 1

variable {T}

@[simp] theorem mem_flags {e : E} {p : F × Fin 3} : p ∈ T.flags e ↔ T.side p.1 p.2 = e := by
  simp [flags]

end Defs

variable {A : Type*} [AddCommGroup A]

/-- The coboundary of a labelling of the vertices. The labels lie in a group of exponent two, so
no sign is needed. -/
def cobdry (H : V → A) (e : E) : A := H (T.src e) + H (T.tgt e)

/-- The sum of the labels of the sides of a face. -/
def curl (u : E → A) (f : F) : A := u (T.side f 0) + u (T.side f 1) + u (T.side f 2)

section Module

variable [Module (ZMod 2) A]

theorem add_eq_zero_iff_eq_of_zmod {a b : A} : a + b = 0 ↔ a = b := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

theorem curl_cobdry (H : V → A) (f : F) : T.curl (T.cobdry H) f = 0 := by
  have h0 := T.tgt_side f 0
  have h1 := T.tgt_side f 1
  have h2 := T.tgt_side f 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2
  simp only [curl, cobdry, h0, h1, h2]
  have := ZModModule.add_self (H (T.src (T.side f 0)))
  have h' := ZModModule.add_self (H (T.src (T.side f 1)))
  have h'' := ZModModule.add_self (H (T.src (T.side f 2)))
  calc _ = (H (T.src (T.side f 0)) + H (T.src (T.side f 0)))
        + (H (T.src (T.side f 1)) + H (T.src (T.side f 1)))
        + (H (T.src (T.side f 2)) + H (T.src (T.side f 2))) := by abel
    _ = 0 := by rw [this, h', h'']; simp

variable (A) in
/-- `cobdry` as a linear map. -/
def cobdryₗ : (V → A) →ₗ[ZMod 2] (E → A) where
  toFun := T.cobdry
  map_add' _ _ := by ext; simp only [cobdry, Pi.add_apply]; abel
  map_smul' _ _ := by ext; simp [cobdry]

variable (A) in
/-- `curl` as a linear map. -/
def curlₗ : (E → A) →ₗ[ZMod 2] (F → A) where
  toFun := T.curl
  map_add' _ _ := by ext; simp only [curl, Pi.add_apply]; abel
  map_smul' _ _ := by ext; simp [curl]

end Module

namespace IsDisc

variable {T} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]

theorem eq_of_cobdry_eq_zero [Module (ZMod 2) A] (hT : T.IsDisc) {c : V → A}
    (hc : T.cobdry c = 0) (v w : V) : c v = c w := by
  refine hT.vertex_connected (fun v => c v = c w) ⟨w, rfl⟩ (fun e => ?_) v
  have h : c (T.src e) + c (T.tgt e) = 0 := congrFun hc e
  rw [add_eq_zero_iff_eq_of_zmod.mp h]

theorem curlₗ_surjective (hT : T.IsDisc) : Function.Surjective (T.curlₗ (ZMod 2)) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne : _ < (⊤ : Submodule _ _))
  set t : F → ZMod 2 := fun f => φ (Pi.single f 1) with ht
  have hφt (y : F → ZMod 2) : φ y = ∑ f, y f * t f := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [← smul_eq_mul, ht, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have key (e : E) : ∑ p ∈ T.flags e, t p.1 = 0 := by
    have h : φ (T.curlₗ (ZMod 2) (Pi.single e 1)) = 0 := hle ⟨_, rfl⟩
    rw [hφt] at h
    rw [← h, flags, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    change _ = T.curl _ f * t f
    simp only [curl, Fin.sum_univ_three, Pi.single_apply, add_mul, ite_mul, one_mul, zero_mul]
  have hstep : ∀ f i f' i', T.side f i = T.side f' i' → t f = 0 → t f' = 0 := by
    intro f i f' i' hs hf
    by_cases hp : (f, i) = (f', i')
    · obtain ⟨rfl, -⟩ := Prod.mk.inj hp
      exact hf
    have hsub : ({(f, i), (f', i')} : Finset _) ⊆ T.flags (T.side f i) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · rw [mem_singleton.mp hq]; simp [hs]
    have hcard : (T.flags (T.side f i)).card ≤ 2 := by
      rcases hT.bdry_or_inner (T.side f i) with h | h <;> omega
    have := key (T.side f i)
    rw [← eq_of_subset_of_card_le hsub (by rw [card_pair hp]; exact hcard), sum_pair hp] at this
    simpa [hf] using this
  have hzero : ∀ f, t f = 0 := by
    refine hT.face_connected (fun f => t f = 0) ?_ hstep
    obtain ⟨e, he⟩ := hT.exists_bdry
    obtain ⟨p, hp⟩ := card_eq_one.mp he
    exact ⟨p.1, by simpa [hp] using key e⟩
  exact hφ (LinearMap.ext fun y => by simp [hφt, hzero])

/-- The first cohomology of a disc with coefficients in `ZMod 2` vanishes. -/
theorem exists_cobdry_zmod (hT : T.IsDisc) {u : E → ZMod 2} (hu : T.curl u = 0) :
    ∃ c : V → ZMod 2, T.cobdry c = u := by
  classical
  have hle : LinearMap.range (T.cobdryₗ (ZMod 2)) ≤ LinearMap.ker (T.curlₗ (ZMod 2)) := by
    rintro _ ⟨c, rfl⟩
    exact funext fun f => T.curl_cobdry c f
  obtain ⟨e, -⟩ := hT.exists_bdry
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (T.cobdryₗ (ZMod 2))) = 1 := by
    refine finrank_eq_one_iff'.mpr
      ⟨⟨fun _ => 1, funext fun e => ZModModule.add_self _⟩, fun h => ?_, fun w => ?_⟩
    · exact one_ne_zero (congrFun (congrArg Subtype.val h) (T.src e))
    · refine ⟨w.1 (T.src e), Subtype.ext (funext fun v => ?_)⟩
      simpa using hT.eq_of_cobdry_eq_zero w.2 (T.src e) v
  have h0 := LinearMap.finrank_range_add_finrank_ker (T.cobdryₗ (ZMod 2))
  have h1 := LinearMap.finrank_range_add_finrank_ker (T.curlₗ (ZMod 2))
  rw [LinearMap.range_eq_top.mpr hT.curlₗ_surjective, finrank_top] at h1
  simp only [Module.finrank_fintype_fun_eq_card] at h0 h1
  have he := hT.euler
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have : u ∈ LinearMap.range (T.cobdryₗ (ZMod 2)) := heq ▸ hu
  exact this

/-- The first cohomology of a disc with coefficients in a finite elementary abelian `2`-group
vanishes. -/
theorem exists_cobdry [Finite A] [Module (ZMod 2) A] (hT : T.IsDisc) {u : E → A}
    (hu : T.curl u = 0) : ∃ c : V → A, T.cobdry c = u := by
  let b := Module.finBasis (ZMod 2) A
  have h (j) : ∃ c : V → ZMod 2, T.cobdry c = fun e => b.repr (u e) j := by
    refine hT.exists_cobdry_zmod (funext fun f => ?_)
    have := congrArg (fun a => b.repr a j) (congrFun hu f)
    simpa [curl] using this
  choose c hc using h
  refine ⟨fun v => ∑ j, c j v • b j, funext fun e => ?_⟩
  rw [← b.sum_repr (u e)]
  simp only [cobdry, ← sum_add_distrib, ← add_smul]
  exact sum_congr rfl fun j _ => by rw [← congrFun (hc j) e]; rfl

end IsDisc

section Extend

variable [Fintype F] [DecidableEq E]

open Classical in
/-- The labelling of all vertices that is `h` on the boundary and `H` inside. -/
noncomputable def extend (h : V → A) (H : {v // ¬ T.BdryVertex v} → A) (v : V) : A :=
  if hv : T.BdryVertex v then h v else H ⟨v, hv⟩

variable {T}

omit [AddCommGroup A] in
theorem extend_of_bdry {h : V → A} {H : {v // ¬ T.BdryVertex v} → A} {v : V}
    (hv : T.BdryVertex v) : T.extend h H v = h v := by
  simp only [extend, dite_eq_left hv]

omit [AddCommGroup A] in
theorem extend_of_not_bdry {h : V → A} {H : {v // ¬ T.BdryVertex v} → A} {v : V}
    (hv : ¬ T.BdryVertex v) : T.extend h H v = H ⟨v, hv⟩ := by
  simp only [extend, dite_eq_right hv]

theorem cobdry_extend_of_bdry {h : V → A} {H : {v // ¬ T.BdryVertex v} → A} {e : E}
    (he : T.BdryEdge e) : T.cobdry (T.extend h H) e = T.cobdry h e := by
  rw [cobdry, cobdry, extend_of_bdry ⟨e, he, .inl rfl⟩, extend_of_bdry ⟨e, he, .inr rfl⟩]

variable [Fintype V] [Fintype E] [Module (ZMod 2) A]

/-- A closed edge labelling that is the coboundary of `h` on the boundary is the coboundary of an
extension of `h`. -/
theorem IsDisc.exists_cobdry_eq [Finite A] (hT : T.IsDisc) (h : V → A) {u : E → A}
    (hu : T.curl u = 0) (hb : ∀ e, T.BdryEdge e → u e = T.cobdry h e) :
    ∃ H, T.cobdry (T.extend h H) = u := by
  obtain ⟨c, rfl⟩ := hT.exists_cobdry hu
  obtain ⟨e₀, he₀⟩ := hT.exists_bdry
  set k := c (T.src e₀) + h (T.src e₀) with hk
  have hconst : ∀ v, T.BdryVertex v → c v + h v = k := by
    refine hT.bdry_connected _ ⟨_, ⟨e₀, he₀, .inl rfl⟩, rfl⟩ fun e he => ?_
    have h1 : c (T.src e) + c (T.tgt e) = h (T.src e) + h (T.tgt e) := hb e he
    have : c (T.src e) + h (T.src e) = c (T.tgt e) + h (T.tgt e) := by
      rw [← add_eq_zero_iff_eq_of_zmod] at h1 ⊢
      rw [← h1]; abel
    rw [this]
  refine ⟨fun v => c v + k, ?_⟩
  have hext : T.extend h (fun v => c v + k) = fun v => c v + k := by
    funext v
    by_cases hv : T.BdryVertex v
    · rw [extend_of_bdry hv, ← hconst v hv, ← add_assoc, ZModModule.add_self, zero_add]
    · rw [extend_of_not_bdry hv]
  rw [hext]
  funext e
  have : c (T.src e) + k + (c (T.tgt e) + k) = c (T.src e) + c (T.tgt e) + (k + k) := by abel
  rw [cobdry, this, ZModModule.add_self, add_zero, cobdry]

theorem IsDisc.cobdry_extend_injective (hT : T.IsDisc) (h : V → A) :
    Function.Injective fun H => T.cobdry (T.extend h H) := by
  intro H H' hH
  obtain ⟨e₀, he₀⟩ := hT.exists_bdry
  have hv₀ : T.BdryVertex (T.src e₀) := ⟨e₀, he₀, .inl rfl⟩
  have h0 : T.cobdry (T.extend h H - T.extend h H') = 0 := by
    have := (T.cobdryₗ A).map_sub (T.extend h H) (T.extend h H')
    exact this.trans (sub_eq_zero.mpr hH)
  funext v
  have := hT.eq_of_cobdry_eq_zero h0 v.1 (T.src e₀)
  simpa [extend_of_bdry hv₀, extend_of_not_bdry v.2, sub_eq_zero] using this

end Extend

end OrientedTriangulation

end LGT.Euclidean
