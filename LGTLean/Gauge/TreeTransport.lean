/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Forest
import LGTLean.Gauge.FundamentalGroup
import LGTLean.Gauge.SpanningTree

/-!
# Parallel transport along a spanning tree

A configuration `u` of group elements on the links of a lattice with a spanning tree gives every
vertex `v` the element `g_v(u)`, the holonomy of the path of the tree from the root to `v`. The
configuration is then determined, up to the gauge transformation with the values `g_v(u)`, by the
holonomies `ℓ_f(u) = g_{src f} u_f g_{dst f}⁻¹` of the closed paths at the root that follow the
links `f` outside the tree (`LGT.Lattice.SpanningTree.gauge_transport_inv`). The holonomy of a path
from `x` to `y` is `g_x⁻¹ h g_y`, with `h` the holonomy in the lattice with the tree contracted, a
bouquet of loops at the root (`LGT.Lattice.SpanningTree.holonomy_eq`). When every link belongs to
the tree there are no loops; a spanning tree of a forest is of this kind
(`LGT.Lattice.SpanningTree.mem_links_of_isForest`).

Source: arXiv:1805.05190, `Cond` (lines 619–622) and `tranf` (lines 625–628), for the open chain.

## Main definitions

* `LGT.Lattice.SpanningTree.transport`, `LGT.Lattice.SpanningTree.loops`.
* `LGT.Lattice.SpanningTree.bouquet` — the lattice with the tree contracted.
* `LGT.Lattice.SpanningTree.collapse` — the image of a path in it.

## Main results

* `LGT.Lattice.SpanningTree.eq_mul_holonomy` — a function on the vertices is determined by its
  increments along the links of the tree.
-/

namespace LGT

namespace Lattice.SpanningTree

variable {V E : Type*} {Λ : Lattice V E} (T : Λ.SpanningTree) {G : Type*} [Group G]

/-- **The parallel transport from the root to the vertex `v`** along the tree, in the configuration
`u`. Source: arXiv:1805.05190, `tranf`, lines 625–628, on an open chain. -/
def transport (u : E → G) (v : V) : G :=
  (T.path v).holonomy u

/-- Along a link of the tree `g_{dst e} = g_{src e} u_e`.
Source: arXiv:1805.05190, `Cond`, lines 619–622. -/
theorem transport_dst (u : E → G) {e : E} (he : e ∈ T.links) :
    T.transport u (Λ.dst e) = T.transport u (Λ.src e) * u e := by
  rw [transport, transport, Path.holonomy_eq_lift_word, Path.holonomy_eq_lift_word,
    ← T.word_path_mul e he, map_mul, FreeGroup.lift_apply_of]

/-- A function `k` on the vertices with `k(dst f) = k(src f) c_f` on the links of the tree is
`k(v) = k(r) hol_v(c)`, with `hol_v` the holonomy of the path of the tree to `v`. -/
theorem eq_mul_holonomy {k : V → G} {c : E → G}
    (h : ∀ f ∈ T.links, k (Λ.dst f) = k (Λ.src f) * c f) (v : V) :
    k v = k T.root * T.transport c v := by
  have h1 : T.transport c v = T.transport (fun f ↦ (k (Λ.src f))⁻¹ * k (Λ.dst f)) v := by
    rw [transport, transport, Path.holonomy_eq_lift_word, Path.holonomy_eq_lift_word]
    have h2 : Subgroup.closure (FreeGroup.of '' T.links) ≤ (FreeGroup.lift c).eqLocus
        (FreeGroup.lift fun f ↦ (k (Λ.src f))⁻¹ * k (Λ.dst f)) := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨f, hf, rfl⟩
      change FreeGroup.lift c (FreeGroup.of f) = FreeGroup.lift _ (FreeGroup.of f)
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, h f hf, inv_mul_cancel_left]
    exact h2 (T.word_path_mem v)
  have h3 := (T.path v).holonomy_conj (fun w ↦ (k w)⁻¹) (1 : E → G)
  have h4 : (T.path v).holonomy (1 : E → G) = 1 :=
    (T.path v).holonomy_map (1 : G →* G) (1 : E → G)
  simp only [Pi.one_apply, mul_one, inv_inv, h4] at h3
  rw [h1, transport, h3, mul_inv_cancel_left]

/-- The transport to the root is trivial. -/
@[simp]
theorem transport_root (u : E → G) : T.transport u T.root = 1 := by
  simpa using T.eq_mul_holonomy (k := T.transport u) (fun f hf ↦ T.transport_dst u hf) T.root

/-- The transport depends only on the links of the tree. -/
theorem transport_congr {u u' : E → G} (h : ∀ f ∈ T.links, u f = u' f) (v : V) :
    T.transport u v = T.transport u' v := by
  simpa using T.eq_mul_holonomy (k := T.transport u) (c := u')
    (fun f hf ↦ by rw [T.transport_dst u hf, h f hf]) v

theorem transport_eq_one {u : E → G} (h : ∀ f ∈ T.links, u f = 1) (v : V) :
    T.transport u v = 1 := by
  have h1 := T.eq_mul_holonomy (k := fun _ ↦ (1 : G)) (c := u)
    (fun f hf ↦ by rw [h f hf, mul_one]) v
  rwa [one_mul, eq_comm] at h1

/-- **The holonomy at the root of the closed path that follows the link `f`**:
`g_{src f} u_f g_{dst f}⁻¹`. It is trivial for the links of the tree. -/
def loopHolonomy (u : E → G) (f : E) : G :=
  T.transport u (Λ.src f) * u f * (T.transport u (Λ.dst f))⁻¹

theorem loopHolonomy_of_mem (u : E → G) {f : E} (hf : f ∈ T.links) : T.loopHolonomy u f = 1 := by
  rw [loopHolonomy, T.transport_dst u hf, mul_inv_cancel]

/-- The number of times that a path follows a link, counted with sign, is the exponent of the
link in the word of the path. -/
theorem _root_.LGT.Lattice.Path.ofAdd_flow [DecidableEq E] (e : E) : ∀ {x y : V} (p : Λ.Path x y),
    Multiplicative.ofAdd (p.flow e) =
      p.holonomy fun e' ↦ Multiplicative.ofAdd ((Pi.single e' 1 : E → ℤ) e)
  | _, _, .nil _ => rfl
  | _, _, .forward e' p => by
    rw [Path.holonomy, ← Path.ofAdd_flow e p, Path.flow, Pi.add_apply, ofAdd_add]
  | _, _, .backward e' p => by
    rw [Path.holonomy, ← Path.ofAdd_flow e p, Path.flow, Pi.add_apply, ofAdd_add, Pi.neg_apply,
      ofAdd_neg]

/-- The paths of the tree do not follow a link outside the tree, counted with sign. -/
theorem flow_path_eq_zero [DecidableEq E] {e : E} (he : e ∉ T.links) (v : V) :
    (T.path v).flow e = 0 := by
  refine Multiplicative.ofAdd.injective ?_
  rw [Path.ofAdd_flow, Path.holonomy_eq_lift_word]
  have h : Subgroup.closure (FreeGroup.of '' T.links) ≤ (FreeGroup.lift
      fun e' ↦ Multiplicative.ofAdd ((Pi.single e' 1 : E → ℤ) e)).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨e', he', rfl⟩
    have hne : e ≠ e' := fun h ↦ he (h ▸ he')
    simp [MonoidHom.mem_ker, Pi.single_eq_of_ne hne]
  exact h (T.word_path_mem v)

/-- **A spanning tree of a forest contains every link**: a further link would close a path with
nonzero flow. -/
theorem mem_links_of_isForest [DecidableEq E] [Finite V] [Finite E] (hΛ : Λ.IsForest) (e : E) :
    e ∈ T.links := by
  by_contra he
  have h := congrFun (hΛ.flow_eq_zero _
    ((T.path (Λ.src e)).append (.forward e (T.path (Λ.dst e)).reverse))) e
  rw [Path.flow_append, Path.flow, Path.flow_reverse] at h
  simp [T.flow_path_eq_zero he] at h

/-- The number of times that the path to `dst e` follows `e'` exceeds that of the path to `src e`
by one for `e' = e`, and is the same otherwise. -/
theorem flow_path_dst [DecidableEq E] {e : E} (he : e ∈ T.links) (e' : E) :
    (T.path (Λ.dst e)).flow e' = (T.path (Λ.src e)).flow e' + (Pi.single e 1 : E → ℤ) e' := by
  refine Multiplicative.ofAdd.injective ?_
  rw [ofAdd_add, Path.ofAdd_flow, Path.ofAdd_flow]
  exact T.transport_dst _ he

theorem transport_mulSingle [DecidableEq E] (e : E) (s : G) (v : V) :
    T.transport (Pi.mulSingle e s) v = s ^ (T.path v).flow e := by
  have h := (T.path v).holonomy_map (zpowersHom G s)
    (fun e' ↦ Multiplicative.ofAdd ((Pi.single e' 1 : E → ℤ) e))
  rw [← Path.ofAdd_flow] at h
  refine Eq.trans ?_ (h.trans (zpowersHom_apply G s _))
  rw [transport]
  congr 1
  funext e'
  by_cases he : e' = e
  · subst he
    simp
  · simp [Pi.single_eq_of_ne' he, Pi.mulSingle_eq_of_ne he]

/-- **A gauge transformation of the transport**: `g_v ↦ h_r⁻¹ g_v h_v`, with `r` the root. -/
theorem transport_gauge (h : V → G) (u : E → G) (v : V) :
    T.transport (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) v =
      (h T.root)⁻¹ * T.transport u v * h v := by
  have := (T.path v).holonomy_conj (fun w ↦ (h w)⁻¹) u
  simp only [inv_inv] at this
  exact this

/-! ### The loops of a spanning tree -/

/-- The links outside the tree. -/
def Cotree : Type _ :=
  {e : E // e ∉ T.links}

instance [DecidableEq E] : DecidableEq T.Cotree :=
  inferInstanceAs (DecidableEq {e : E // e ∉ T.links})

noncomputable instance [Fintype E] : Fintype T.Cotree := by
  classical exact inferInstanceAs (Fintype {e : E // e ∉ T.links})

theorem isEmpty_cotree (hT : ∀ e, e ∈ T.links) : IsEmpty T.Cotree :=
  ⟨fun f ↦ f.property (hT _)⟩

/-- **The lattice with the tree contracted**: the links outside the tree, all of them loops at the
root. The vertices are kept, for the matter that they carry. -/
abbrev bouquet : Lattice V T.Cotree where
  src _ := T.root
  dst _ := T.root

/-- The holonomies at the root of the closed paths that follow the links outside the tree. -/
def loops (u : E → G) : T.Cotree → G :=
  fun f ↦ T.loopHolonomy u f.val

open Classical in
/-- The configuration with the given values outside the tree and `1` on the tree. -/
noncomputable def extend (c : T.Cotree → G) : E → G :=
  fun e ↦ if h : e ∈ T.links then 1 else c ⟨e, h⟩

theorem extend_of_mem (c : T.Cotree → G) {e : E} (he : e ∈ T.links) : T.extend c e = 1 := by
  rw [extend, dite_eq_left he]

theorem extend_cotree (c : T.Cotree → G) (f : T.Cotree) : T.extend c f.val = c f := by
  rw [extend, dite_eq_right f.property]
  rfl

@[simp]
theorem transport_extend (c : T.Cotree → G) : T.transport (T.extend c) = 1 :=
  funext fun v ↦ T.transport_eq_one (fun _ hf ↦ T.extend_of_mem c hf) v

@[simp]
theorem loops_extend (c : T.Cotree → G) : T.loops (T.extend c) = c := by
  funext f
  rw [loops, loopHolonomy, transport_extend, extend_cotree]
  simp

/-- The gauge transformation by the inverse transports brings every configuration to the one that
is `1` on the tree and has the loops of `u` outside it. -/
theorem gauge_transport_inv (u : E → G) :
    (fun e ↦ ((T.transport u)⁻¹ (Λ.src e))⁻¹ * u e * (T.transport u)⁻¹ (Λ.dst e)) =
      T.extend (T.loops u) := by
  funext e
  rw [Pi.inv_apply, Pi.inv_apply, inv_inv]
  by_cases he : e ∈ T.links
  · rw [T.extend_of_mem _ he]
    exact T.loopHolonomy_of_mem u he
  · exact (T.extend_cotree (T.loops u) ⟨e, he⟩).symm

/-- A gauge transformation conjugates the loops by its value at the root. -/
theorem loops_gauge (h : V → G) (u : E → G) :
    T.loops (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) =
      fun f ↦ (h T.root)⁻¹ * T.loops u f * h T.root := by
  funext f
  simp only [loops, loopHolonomy, transport_gauge]
  group

open Classical in
/-- **The path of the contracted lattice** that follows the links of `p` outside the tree. -/
noncomputable def collapse : ∀ {x y : V}, Λ.Path x y → T.bouquet.Path T.root T.root
  | _, _, .nil _ => .nil _
  | _, _, .forward e p => if h : e ∈ T.links then collapse p else
      .forward (Λ := T.bouquet) ⟨e, h⟩ (collapse p)
  | _, _, .backward e p => if h : e ∈ T.links then collapse p else
      .backward (Λ := T.bouquet) ⟨e, h⟩ (collapse p)

/-- **The holonomy of a path in terms of the loops**: `hol p = g_x⁻¹ hol_{p̂}(ℓ) g_y`. -/
theorem holonomy_eq (u : E → G) : ∀ {x y : V} (p : Λ.Path x y),
    p.holonomy u =
      (T.transport u x)⁻¹ * (T.collapse p).holonomy (T.loops u) * T.transport u y
  | _, _, .nil _ => by simp [Path.holonomy, collapse]
  | _, _, .forward e p => by
    rw [Path.holonomy, holonomy_eq u p, collapse]
    split_ifs with h
    · rw [T.transport_dst u h]
      group
    · change _ = _ * (T.transport u (Λ.src e) * u e * (T.transport u (Λ.dst e))⁻¹ * _) * _
      group
  | _, _, .backward e p => by
    rw [Path.holonomy, holonomy_eq u p, collapse]
    split_ifs with h
    · rw [T.transport_dst u h]
      group
    · change _ = _ * ((T.transport u (Λ.src e) * u e * (T.transport u (Λ.dst e))⁻¹)⁻¹ * _) * _
      group

/-- When every link belongs to the tree, `g_x hol(p) g_y⁻¹ = 1` for every path `p` from `x` to
`y`. -/
theorem loopHolonomy_of_path (hT : ∀ e, e ∈ T.links) (u : E → G) {x y : V} (p : Λ.Path x y) :
    T.transport u x * p.holonomy u * (T.transport u y)⁻¹ = 1 := by
  have h : T.loops u = 1 := funext fun f ↦ T.loopHolonomy_of_mem u (hT _)
  have h1 : (T.collapse p).holonomy (T.loops u) = 1 := by
    rw [h]
    exact (T.collapse p).holonomy_map (1 : G →* G) (1 : T.Cotree → G)
  rw [T.holonomy_eq u p, h1]
  group

end Lattice.SpanningTree

end LGT
