/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Forest
import LGTLean.Gauge.FundamentalGroup
import LGTLean.Realization.ConfigurationValue
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The electric field on functions of the holonomies of a tree

Let `Λ` be a lattice with a spanning tree `T` that contains every link, a finite tree with a root.
A configuration `u` of group elements on the links gives every vertex `v` the element `g_v(u)`, the
holonomy of the path of the tree from the root to `v`. On an open chain with sites `0, 1, …` and
the root `0` this is `g_v = u_0 u_1 ⋯ u_{v-1}`, the element by which arXiv:1805.05190, `tranf`,
rotates the matter at `v`.

The left electric field `E^L_X` of the link `e` acts on a function of `g_v` by the left generator
of `g_{src e} X g_{src e}⁻¹`, times the number of times that the path to `v` follows `e`, counted
with sign: `1`, `-1` or `0` (`LGT.RepFunctions.hasLinkDeriv_holonomy`). For a representation `ρ` of
the group with the charge `Q` as derivative (`LGT.RepFunctions.IsCharge`),

`E^L_{e,X} ρ(g_v) = -flow_v(e) Q(g_{src e} X g_{src e}⁻¹) ρ(g_v)`

(`LGT.RepFunctions.IsCharge.hasLinkDeriv`), which is the transformation `Ltransf` of the electric
field in the source. The adjoint matrices of the source are the maps `X ↦ g X g⁻¹` here.

## Main definitions

* `LGT.RepFunctions.IsRegularRep` — a representation whose matrix elements are representative
  functions.
* `LGT.RepFunctions.IsCharge` — the charge `Q` of a representation, its derivative.

## Main results

* `LGT.RepFunctions.hasLinkDeriv_matrix_holonomy`, `LGT.RepFunctions.hasLinkDeriv_holonomy`.
* `LGT.RepFunctions.IsCharge.hasLinkDeriv`, `LGT.RepFunctions.IsRegularRep.hasLinkDeriv_zero`.
* `LGT.RepFunctions.hasLinkDeriv_Ad_holonomy` — the element `g_{src e} X g_{src e}⁻¹` does not
  change along `E^L_{e,X}`.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace Lattice.SpanningTree

variable {V E : Type*} {Λ : Lattice V E} (T : Λ.SpanningTree) {G : Type*} [Group G]

/-- **The parallel transport from the root to the vertex `v`** along the tree, in the configuration
`u`. Source: arXiv:1805.05190, `tranf`, line 627, on an open chain. -/
def transport (u : E → G) (v : V) : G :=
  (T.path v).holonomy u

/-- Along a link of the tree `g_{dst e} = g_{src e} u_e`.
Source: arXiv:1805.05190, `Cond`, line 621. -/
theorem transport_dst (u : E → G) {e : E} (he : e ∈ T.links) :
    T.transport u (Λ.dst e) = T.transport u (Λ.src e) * u e := by
  rw [transport, transport, Path.holonomy_eq_lift_word, Path.holonomy_eq_lift_word,
    ← T.word_path_mul e he, map_mul, FreeGroup.lift_apply_of]

/-- When every link belongs to the tree, the holonomy of a path from `x` to `y` is
`g_x⁻¹ g_y`. -/
theorem holonomy_eq (hT : ∀ e, e ∈ T.links) (u : E → G) : ∀ {x y : V} (p : Λ.Path x y),
    p.holonomy u = (T.transport u x)⁻¹ * T.transport u y
  | _, _, .nil _ => by simp [Path.holonomy]
  | _, _, .forward e p => by
    rw [Path.holonomy, holonomy_eq hT u p, T.transport_dst u (hT e)]
    group
  | _, _, .backward e p => by
    rw [Path.holonomy, holonomy_eq hT u p, T.transport_dst u (hT e)]
    group

/-- The transport to the root is trivial. -/
theorem transport_root (hT : ∀ e, e ∈ T.links) (u : E → G) : T.transport u T.root = 1 := by
  have h := T.holonomy_eq hT u (T.path T.root)
  rwa [inv_mul_cancel] at h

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

end Lattice.SpanningTree

namespace RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {V E : Type*} {Λ : Lattice V E} [Fintype E] [DecidableEq E]
  {T : Λ.SpanningTree}

theorem map_inv_mul_map (g : G) : D g⁻¹ * D g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem map_mul_map_inv (g : G) : D g * D g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-! ### Holonomies -/

/-- **The derivative of the holonomy of a path** from `x` to `y`:
`E^L_{e,X} D(hol p) = -flow_p(e) D(g_x)⁻¹ (g_{src e} X g_{src e}⁻¹) D(g_x) D(hol p)`. -/
theorem hasLinkDeriv_matrix_holonomy (hT : ∀ e, e ∈ T.links) (e : E) (X : lieAlgebra D) :
    ∀ {x y : V} (p : Λ.Path x y), HasLinkDeriv e X (fun u : E → G ↦ D (p.holonomy u))
      fun u ↦ -p.flow e • (D (T.transport u x)⁻¹ * (Ad D (T.transport u (Λ.src e)) X).1 *
        D (T.transport u x) * D (p.holonomy u))
  | _, _, .nil _ => by
    simpa [Lattice.Path.holonomy, Lattice.Path.flow] using HasLinkDeriv.const e X (1 : Matrix n n 𝕜)
  | _, _, .forward e' p => by
    refine ((hasLinkDeriv_matrix e e' X).mul (hasLinkDeriv_matrix_holonomy hT e X p)).congr
      (fun u ↦ by rw [Lattice.Path.holonomy, map_mul]) fun u ↦ ?_
    have h1 : D (u e') * D (T.transport u (Λ.dst e'))⁻¹ = D (T.transport u (Λ.src e'))⁻¹ := by
      rw [← map_mul, T.transport_dst u (hT e')]
      congr 1
      group
    have h2 : D (T.transport u (Λ.dst e')) = D (T.transport u (Λ.src e')) * D (u e') := by
      rw [← map_mul, T.transport_dst u (hT e')]
    rw [mul_smul_comm, Lattice.Path.flow, Pi.add_apply, Lattice.Path.holonomy, map_mul, neg_add,
      add_smul, add_comm]
    congr 1
    · split_ifs with h
      · subst h
        rw [Pi.single_eq_same, coe_Ad]
        simp only [← Matrix.mul_assoc, map_inv_mul_map, Matrix.one_mul]
        simp only [Matrix.mul_assoc _ (D (T.transport u (Λ.src e'))⁻¹)
          (D (T.transport u (Λ.src e'))), map_inv_mul_map, Matrix.mul_one]
        simp
      · rw [Pi.single_eq_of_ne' h]
        simp
    · congr 1
      rw [h2]
      simp only [← Matrix.mul_assoc]
      rw [h1]
  | _, _, .backward e' p => by
    refine ((hasLinkDeriv_matrix_inv e e' X).mul (hasLinkDeriv_matrix_holonomy hT e X p)).congr
      (fun u ↦ by rw [Lattice.Path.holonomy, map_mul]) fun u ↦ ?_
    have h1 : D (u e')⁻¹ * D (T.transport u (Λ.src e'))⁻¹ = D (T.transport u (Λ.dst e'))⁻¹ := by
      rw [← map_mul, T.transport_dst u (hT e'), _root_.mul_inv_rev]
    have h2 : D (T.transport u (Λ.src e')) = D (T.transport u (Λ.dst e')) * D (u e')⁻¹ := by
      rw [← map_mul, T.transport_dst u (hT e'), mul_inv_cancel_right]
    rw [mul_smul_comm, Lattice.Path.flow, Pi.add_apply, Lattice.Path.holonomy, map_mul, neg_add,
      add_smul, add_comm]
    congr 1
    · split_ifs with h
      · subst h
        rw [Pi.neg_apply, Pi.single_eq_same, neg_neg, one_smul, coe_Ad, ← h1]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (D (T.transport u (Λ.dst e'))), ← h2,
          ← Matrix.mul_assoc (D (T.transport u (Λ.src e'))⁻¹) (D (T.transport u (Λ.src e'))),
          map_inv_mul_map, Matrix.one_mul, ← Matrix.mul_assoc (D (T.transport u (Λ.src e'))⁻¹),
          map_inv_mul_map, Matrix.one_mul]
      · rw [Pi.neg_apply, Pi.single_eq_of_ne' h]
        simp
    · congr 1
      rw [h2]
      simp only [← Matrix.mul_assoc]
      rw [h1]

/-- **The derivative of a representative function of the transport `g_v`**:
`E^L_{e,X} f(g_v) = flow_v(e) (E^L_{Y} f)(g_v)` with `Y = g_{src e} X g_{src e}⁻¹`. -/
theorem hasLinkDeriv_holonomy (hT : ∀ e, e ∈ T.links) (e : E) (X : lieAlgebra D) (v : V)
    (f : Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ f.1 (T.transport u v)) fun u ↦
      (T.path v).flow e • (leftGen D (Ad D (T.transport u (Λ.src e)) X) f).1 (T.transport u v) := by
  induction f using induction with
  | coeff a b =>
    refine ((hasLinkDeriv_matrix_holonomy hT e X (T.path v)).map
      (Matrix.entryLinearMap 𝕜 𝕜 a b)).congr (fun u ↦ rfl) fun u ↦ ?_
    rw [T.transport_root hT, inv_one, map_one, Matrix.one_mul, Matrix.mul_one,
      leftGen_coeff_apply, smul_neg, neg_smul]
    rfl
  | coeffInv a b =>
    refine ((hasLinkDeriv_matrix_holonomy hT e X (T.path v).reverse).map
      (Matrix.entryLinearMap 𝕜 𝕜 a b)).congr (fun u ↦ ?_) fun u ↦ ?_
    · rw [Lattice.Path.holonomy_reverse]
      rfl
    · rw [Lattice.Path.holonomy_reverse, Lattice.Path.flow_reverse, Pi.neg_apply, neg_neg,
        leftGen_coeffInv_apply, Matrix.mul_assoc]
      change (Matrix.entryLinearMap 𝕜 𝕜 a b) (_ • (_ * (D (T.transport u v) *
        D (T.transport u v)⁻¹))) = _
      rw [map_mul_map_inv, Matrix.mul_one]
      rfl
  | algebraMap r => simpa using HasLinkDeriv.const e X r
  | add f f' hf hf' =>
    refine (hf.add hf').congr (fun u ↦ rfl) fun u ↦ ?_
    rw [map_add, add_apply, smul_add]
  | mul f f' hf hf' =>
    refine (hf.mul hf').congr (fun u ↦ rfl) fun u ↦ ?_
    rw [leftGen_mul, add_apply, mul_apply, mul_apply, smul_add, mul_smul_comm, smul_mul_assoc,
      mul_comm (f'.1 _)]

/-- **The transported generator `g_{src e} X g_{src e}⁻¹` does not change along `E^L_{e,X}`**: its
derivative is a multiple of its commutator with itself. -/
theorem hasLinkDeriv_Ad_holonomy (hT : ∀ e, e ∈ T.links) (e : E) (X : lieAlgebra D) :
    HasLinkDeriv e X (fun u : E → G ↦ (Ad D (T.transport u (Λ.src e)) X).1) fun _ ↦ 0 := by
  have h1 := hasLinkDeriv_matrix_holonomy hT e X (T.path (Λ.src e))
  have h2 := hasLinkDeriv_matrix_holonomy hT e X (T.path (Λ.src e)).reverse
  refine ((h1.mul (HasLinkDeriv.const e X X.1)).mul h2).congr (fun u ↦ ?_) fun u ↦ ?_
  · rw [Lattice.Path.holonomy_reverse]
    rfl
  · have hc : ∀ Y : Matrix n n 𝕜, D (T.transport u (Λ.src e))⁻¹ *
        (D (T.transport u (Λ.src e)) * Y) = Y := fun Y ↦ by
      rw [← Matrix.mul_assoc, map_inv_mul_map, Matrix.one_mul]
    rw [Lattice.Path.holonomy_reverse, Lattice.Path.flow_reverse, T.transport_root hT, inv_one,
      map_one, Matrix.one_mul, Matrix.mul_one, coe_Ad,
      show (T.path (Λ.src e)).holonomy u = T.transport u (Λ.src e) from rfl]
    simp only [Pi.neg_apply, neg_neg, mul_smul_comm, smul_mul_assoc, mul_zero, zero_add, neg_smul,
      neg_mul, Matrix.mul_assoc, hc, add_neg_cancel]

/-! ### Representations -/

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M]

variable (D) in
/-- **A regular representation of the matrix group `D`**: a representation `ρ` all of whose matrix
elements `g ↦ φ(ρ(g) m)` are representative functions, polynomials in the entries of `D(g)` and
`D(g⁻¹)`. For `SU(N)` in the defining representation these are the continuous representations; the
fermions and the static charges have this property. -/
def IsRegularRep (ρ : G →* Module.End 𝕜 M) : Prop :=
  ∀ (m : M) (φ : Module.Dual 𝕜 M), (fun g ↦ φ (ρ g m)) ∈ functions D

/-- The matrix element `g ↦ φ(ρ(g) m)` as an element of the link space. -/
def IsRegularRep.matrixElement {ρ : G →* Module.End 𝕜 M} (hρ : IsRegularRep D ρ) (m : M)
    (φ : Module.Dual 𝕜 M) : Space D :=
  ⟨fun g ↦ φ (ρ g m), hρ m φ⟩

/-- **The charge of a representation** `ρ`: the operators `Q(X)`, linear in the element `X` of the
Lie algebra, with `E^L_X ρ(g) = -Q(X) ρ(g)`. They are the derivative of `ρ`, that is
`ρ(exp(iα·T)) = exp(iα·Q)` for the generators `T` and `Q_a = Q(T_a)`, stated algebraically. -/
structure IsCharge (ρ : G →* Module.End 𝕜 M) (Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M) : Prop where
  /-- The representation is regular. -/
  isRegularRep : IsRegularRep D ρ
  /-- `E^L_X ρ(g) = -Q(X) ρ(g)`, for every matrix element. -/
  leftGen_matrixElement : ∀ X m φ g,
    (leftGen D X (isRegularRep.matrixElement m φ)).1 g = -φ (Q X (ρ g m))

/-- A function with values in the operators of a finite-dimensional space is differentiated
matrix element by matrix element. -/
theorem HasLinkDeriv.end [Module.Finite 𝕜 M] {e : E} {X : lieAlgebra D}
    {F F' : (E → G) → Module.End 𝕜 M}
    (h : ∀ m (φ : Module.Dual 𝕜 M), HasLinkDeriv e X (fun u ↦ φ (F u m)) fun u ↦ φ (F' u m)) :
    HasLinkDeriv e X F F' := by
  classical
  let b := Module.finBasis 𝕜 M
  have h1 : HasLinkDeriv e X (fun u ↦ LinearMap.toMatrix b b (F u))
      fun u ↦ LinearMap.toMatrix b b (F' u) :=
    .matrix fun i j ↦ (h (b j) (b.coord i)).congr
      (fun u ↦ by rw [LinearMap.toMatrix_apply]; rfl)
      fun u ↦ by rw [LinearMap.toMatrix_apply]; rfl
  refine (h1.map (LinearMap.toMatrix b b).symm.toLinearMap).congr (fun u ↦ ?_) fun u ↦ ?_ <;>
    simp

/-- The matrix elements of a regular representation at the transport `g_v` have a derivative. -/
theorem IsRegularRep.hasLinkDeriv_zero [Module.Finite 𝕜 M] {ρ : G →* Module.End 𝕜 M}
    (hρ : IsRegularRep D ρ) (hT : ∀ e, e ∈ T.links) (e : E) (v : V) :
    HasLinkDeriv e (0 : lieAlgebra D) (fun u : E → G ↦ ρ (T.transport u v)) fun _ ↦ 0 := by
  refine .end fun m φ ↦ (hasLinkDeriv_holonomy hT e 0 v (hρ.matrixElement m φ)).congr
    (fun u ↦ rfl) fun u ↦ ?_
  rw [map_zero, leftGen, map_zero]
  simp

/-- The matrix elements of a regular representation at the inverse of the transport `g_v` have a
derivative. -/
theorem IsRegularRep.hasLinkDeriv_inv_zero [Module.Finite 𝕜 M] {ρ : G →* Module.End 𝕜 M}
    (hρ : IsRegularRep D ρ) (hT : ∀ e, e ∈ T.links) (e : E) (v : V) :
    HasLinkDeriv e (0 : lieAlgebra D) (fun u : E → G ↦ ρ (T.transport u v)⁻¹) fun _ ↦ 0 := by
  refine .end fun m φ ↦ (hasLinkDeriv_holonomy hT e 0 v
    (inversion D (hρ.matrixElement m φ))).congr (fun u ↦ rfl) fun u ↦ ?_
  rw [map_zero, leftGen, map_zero]
  simp

/-- **The derivative of a representation at the transport `g_v`**:
`E^L_{e,X} ρ(g_v) = -flow_v(e) Q(g_{src e} X g_{src e}⁻¹) ρ(g_v)`.
Source: arXiv:1805.05190, `Ltransf`, line 641. -/
theorem IsCharge.hasLinkDeriv [Module.Finite 𝕜 M] {ρ : G →* Module.End 𝕜 M}
    {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M} (hρ : IsCharge ρ Q) (hT : ∀ e, e ∈ T.links) (e : E)
    (X : lieAlgebra D) (v : V) :
    HasLinkDeriv e X (fun u : E → G ↦ ρ (T.transport u v)) fun u ↦
      -((T.path v).flow e • Q (Ad D (T.transport u (Λ.src e)) X)) * ρ (T.transport u v) := by
  refine .end fun m φ ↦ (hasLinkDeriv_holonomy hT e X v
    (hρ.isRegularRep.matrixElement m φ)).congr (fun u ↦ rfl) fun u ↦ ?_
  rw [hρ.leftGen_matrixElement]
  simp

end RepFunctions

end LGT

end
