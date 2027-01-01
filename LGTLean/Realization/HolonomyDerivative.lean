/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TreeTransport
import LGTLean.Realization.ConfigurationValue
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The electric field on functions of holonomies

Let `Λ` be a connected finite lattice with a spanning tree `T`, whose root is `r`. A configuration
`u` of group elements on the links gives every vertex `v` the element `g_v(u)`, the holonomy of the
path of the tree from `r` to `v`, and every link `f` outside the tree the holonomy
`ℓ_f(u) = g_{src f} u_f g_{dst f}⁻¹` of the closed path at `r` that follows `f`. On an open chain
with sites `0, 1, …` and the root `0` there are no such links, and `g_v = u_0 u_1 ⋯ u_{v-1}` is the
element by which arXiv:1805.05190, `tranf`, rotates the matter at `v`.

The left electric field `E^L_X` of a link `e` acts on the holonomy of any path by a matrix
`N_p(u)`, `E^L_X D(hol p) = -N_p D(hol p)` (`LGT.RepFunctions.hasLinkDeriv_matrix_holonomy`). The
pairs `(N_p, hol p)` are themselves the holonomies of a configuration in the semidirect product of
the additive group of the matrices with `G` (`LGT.RepFunctions.linkForm`), so `N_p` depends only on
the word of `p`. For the paths of the tree, with `Z = g_{src e} X g_{src e}⁻¹`,

* `E^L_{e,X} f(g_v) = flow_v(e) (E^L_Z f)(g_v)`, where `flow_v(e)` is the number of times that the
  path to `v` follows `e`, counted with sign (`LGT.RepFunctions.hasLinkDeriv_transport`);
* `E^L_{e,X} f(ℓ_c) = (flow_{src c}(e) + δ_{ec}) (E^L_Z f)(ℓ_c) + flow_{dst c}(e) (E^R_Z f)(ℓ_c)`
  (`LGT.RepFunctions.hasLinkDeriv_loopHolonomy`);
* `E^L_{e,X} Z = 0` (`LGT.RepFunctions.hasLinkDeriv_Ad_transport`).

For a representation `ρ` of the group with the charge `Q` as derivative
(`LGT.RepFunctions.IsCharge`), `E^L_{e,X} ρ(g_v) = -flow_v(e) Q(Z) ρ(g_v)`
(`LGT.RepFunctions.IsCharge.hasOpDeriv`), which is the transformation `Ltransf` of the electric
field in the source. The adjoint matrices of the source are the maps `X ↦ g X g⁻¹` here. The group,
the field and the dimension of the representation are arbitrary.

## Main definitions

* `LGT.RepFunctions.linkForm` — the matrix `N_p`.
* `LGT.RepFunctions.IsRegularRep` — a representation whose orbit maps are representative
  functions.
* `LGT.RepFunctions.IsCharge` — the charge `Q` of a representation, its derivative.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

section SiteValue

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {M : Type*} [AddCommGroup M] [Module 𝕜 M]

/-- The value at the group element `g` of a function on the group with values in `M`. -/
def siteValue (g : G) : M ⊗[𝕜] Space D →ₗ[𝕜] M :=
  (TensorProduct.rid 𝕜 M).toLinearMap ∘ₗ LinearMap.lTensor M (eval g).toLinearMap

@[simp]
theorem siteValue_tmul (g : G) (m : M) (f : Space D) :
    siteValue g (m ⊗ₜ[𝕜] f) = f.val g • m := by
  simp [siteValue]

end SiteValue

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {V E : Type*} {Λ : Lattice V E} [Fintype E] [DecidableEq E]
  {T : Λ.SpanningTree}

theorem map_inv_mul_map (g : G) : D g⁻¹ * D g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem map_mul_map_inv (g : G) : D g * D g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-! ### The derivative of the holonomy of a path -/

variable (D) in
/-- The action `N ↦ D(g) N D(g⁻¹)` of the group on the additive group of the matrices. -/
def conjHom : G →* MulAut (Multiplicative (Matrix n n 𝕜)) where
  toFun g :=
    { toFun N := Multiplicative.ofAdd (D g * N.toAdd * D g⁻¹)
      invFun N := Multiplicative.ofAdd (D g⁻¹ * N.toAdd * D g)
      left_inv N := congrArg Multiplicative.ofAdd (by
        change D g⁻¹ * (D g * N.toAdd * D g⁻¹) * D g = N.toAdd
        simp only [← Matrix.mul_assoc, map_inv_mul_map, Matrix.one_mul]
        rw [Matrix.mul_assoc, map_inv_mul_map, Matrix.mul_one])
      right_inv N := congrArg Multiplicative.ofAdd (by
        change D g * (D g⁻¹ * N.toAdd * D g) * D g⁻¹ = N.toAdd
        simp only [← Matrix.mul_assoc, map_mul_map_inv, Matrix.one_mul]
        rw [Matrix.mul_assoc, map_mul_map_inv, Matrix.mul_one])
      map_mul' N N' := congrArg Multiplicative.ofAdd (by
        rw [toAdd_mul, Matrix.mul_add, Matrix.add_mul]
        rfl) }
  map_one' := MulEquiv.ext fun N ↦ congrArg Multiplicative.ofAdd (by simp)
  map_mul' g h := MulEquiv.ext fun N ↦ congrArg Multiplicative.ofAdd (by
    change D (g * h) * N.toAdd * D (g * h)⁻¹ = D g * (D h * N.toAdd * D h⁻¹) * D g⁻¹
    simp [Matrix.mul_assoc])

/-- The configuration `f ↦ (δ_{ef} X, u_f)` in the semidirect product of the matrices with the
group. Its holonomies are the pairs of the derivative and the holonomy of a path. -/
def linkConfig (e : E) (X : lieAlgebra D) (u : E → G) (f : E) :
    Multiplicative (Matrix n n 𝕜) ⋊[conjHom D] G :=
  ⟨Multiplicative.ofAdd (if f = e then X.val else 0), u f⟩

/-- **The matrix `N_p(u)`** by which the electric field `E^L_X` of the link `e` acts on the
holonomy of the path `p`: `E^L_X D(hol p) = -N_p D(hol p)`. -/
def linkForm (e : E) (X : lieAlgebra D) (u : E → G) {x y : V} (p : Λ.Path x y) : Matrix n n 𝕜 :=
  (p.holonomy (linkConfig e X u)).left.toAdd

omit [Fintype E] in
theorem right_holonomy_linkConfig (e : E) (X : lieAlgebra D) (u : E → G) {x y : V}
    (p : Λ.Path x y) : (p.holonomy (linkConfig e X u)).right = p.holonomy u :=
  (p.holonomy_map SemidirectProduct.rightHom (linkConfig e X u)).symm

omit [Fintype E] in
theorem linkForm_append (e : E) (X : lieAlgebra D) (u : E → G) {x y z : V} (p : Λ.Path x y)
    (q : Λ.Path y z) :
    linkForm e X u (p.append q) =
      linkForm e X u p + D (p.holonomy u) * linkForm e X u q * D (p.holonomy u)⁻¹ := by
  rw [linkForm, Lattice.Path.holonomy_append, SemidirectProduct.mul_left,
    right_holonomy_linkConfig, toAdd_mul]
  rfl

omit [Fintype E] in
theorem linkForm_reverse (e : E) (X : lieAlgebra D) (u : E → G) {x y : V} (p : Λ.Path x y) :
    linkForm e X u p.reverse = -(D (p.holonomy u)⁻¹ * linkForm e X u p * D (p.holonomy u)) := by
  rw [linkForm, Lattice.Path.holonomy_reverse, SemidirectProduct.inv_left,
    right_holonomy_linkConfig]
  change D (p.holonomy u)⁻¹ * -linkForm e X u p * D ((p.holonomy u)⁻¹)⁻¹ = _
  rw [inv_inv, Matrix.mul_neg, Matrix.neg_mul]

/-- **The derivative of the holonomy of a path**: `E^L_{e,X} D(hol p) = -N_p D(hol p)`. -/
theorem hasLinkDeriv_matrix_holonomy (e : E) (X : lieAlgebra D) :
    ∀ {x y : V} (p : Λ.Path x y), HasLinkDeriv e X (fun u : E → G ↦ D (p.holonomy u))
      fun u ↦ -(linkForm e X u p * D (p.holonomy u))
  | _, _, .nil _ => by
    refine (HasLinkDeriv.const e X (1 : Matrix n n 𝕜)).congr (fun u ↦ ?_) fun u ↦ ?_
    · rw [Lattice.Path.holonomy, map_one]
    · rw [show linkForm e X u (.nil _ : Λ.Path _ _) = 0 from rfl, Matrix.zero_mul, neg_zero]
  | _, _, .forward e' p => by
    refine ((hasLinkDeriv_matrix e e' X).mul (hasLinkDeriv_matrix_holonomy e X p)).congr
      (fun u ↦ by rw [Lattice.Path.holonomy, map_mul]) fun u ↦ ?_
    have h1 : linkForm e X u (.forward e' p) =
        (if e' = e then X.val else 0) + D (u e') * linkForm e X u p * D (u e')⁻¹ := rfl
    have h2 : D (u e')⁻¹ * (D (u e') * D (p.holonomy u)) = D (p.holonomy u) := by
      rw [← Matrix.mul_assoc, map_inv_mul_map, Matrix.one_mul]
    rw [h1, Lattice.Path.holonomy, map_mul, Matrix.add_mul, neg_add, add_comm,
      Matrix.mul_assoc _ _ (_ * _), h2]
    congr 1
    · split_ifs with h
      · subst h
        rw [Matrix.neg_mul, Matrix.mul_assoc]
      · simp
    · rw [Matrix.mul_neg, Matrix.mul_assoc]
  | _, _, .backward e' p => by
    refine ((hasLinkDeriv_matrix_inv e e' X).mul (hasLinkDeriv_matrix_holonomy e X p)).congr
      (fun u ↦ by rw [Lattice.Path.holonomy, map_mul]) fun u ↦ ?_
    have h1 : linkForm e X u (.backward e' p) =
        D (u e')⁻¹ * -(if e' = e then X.val else 0) * D (u e')⁻¹⁻¹ +
          D (u e')⁻¹ * linkForm e X u p * D (u e')⁻¹⁻¹ := rfl
    have h2 : D (u e') * (D (u e')⁻¹ * D (p.holonomy u)) = D (p.holonomy u) := by
      rw [← Matrix.mul_assoc, map_mul_map_inv, Matrix.one_mul]
    rw [h1, Lattice.Path.holonomy, map_mul, inv_inv, Matrix.add_mul, neg_add, add_comm,
      Matrix.mul_assoc _ _ (_ * _), h2]
    congr 1
    · split_ifs with h
      · subst h
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      · simp
    · simp only [Matrix.mul_neg, Matrix.mul_assoc, h2]

/-- The derivative of the inverse holonomy: `E^L_{e,X} D(hol p⁻¹) = D(hol p⁻¹) N_p`. -/
theorem hasLinkDeriv_matrix_holonomy_inv (e : E) (X : lieAlgebra D) {x y : V} (p : Λ.Path x y) :
    HasLinkDeriv e X (fun u : E → G ↦ D (p.holonomy u)⁻¹)
      fun u ↦ D (p.holonomy u)⁻¹ * linkForm e X u p := by
  refine (hasLinkDeriv_matrix_holonomy e X p.reverse).congr
    (fun u ↦ by rw [Lattice.Path.holonomy_reverse]) fun u ↦ ?_
  rw [linkForm_reverse, Lattice.Path.holonomy_reverse, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
    map_mul_map_inv, Matrix.mul_one]

/-- **The derivative of a representative function of a holonomy**: when `N_p(u)` is the element
`Y(u)` of the Lie algebra, `E^L_{e,X} f(hol p) = (E^L_Y f)(hol p)`. -/
theorem hasLinkDeriv_holonomy (e : E) (X : lieAlgebra D) {x y : V} (p : Λ.Path x y)
    {Y : (E → G) → lieAlgebra D} (hY : ∀ u, linkForm e X u p = (Y u).val) (f : Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ f.val (p.holonomy u))
      fun u ↦ (leftGen D (Y u) f).val (p.holonomy u) := by
  induction f using induction with
  | coeff a b =>
    refine ((hasLinkDeriv_matrix_holonomy e X p).map
      (Matrix.entryLinearMap 𝕜 𝕜 a b)).congr (fun u ↦ rfl) fun u ↦ ?_
    rw [leftGen_coeff_apply, hY]
    rfl
  | coeffInv a b =>
    refine ((hasLinkDeriv_matrix_holonomy_inv e X p).map
      (Matrix.entryLinearMap 𝕜 𝕜 a b)).congr (fun u ↦ rfl) fun u ↦ ?_
    rw [leftGen_coeffInv_apply, hY]
    rfl
  | algebraMap r => simpa using HasLinkDeriv.const e X r
  | add f f' hf hf' =>
    refine (hf.add hf').congr (fun u ↦ rfl) fun u ↦ ?_
    rw [map_add, add_apply]
  | mul f f' hf hf' =>
    refine (hf.mul hf').congr (fun u ↦ rfl) fun u ↦ ?_
    rw [leftGen_mul, add_apply, mul_apply, mul_apply, mul_comm (f'.val _)]

/-! ### The holonomies of a spanning tree -/

omit [Fintype E] in
/-- **The path of the tree to `v`**: `N_v = flow_v(e) g_{src e} X g_{src e}⁻¹`. -/
theorem linkForm_path (e : E) (X : lieAlgebra D) (u : E → G) (v : V) :
    linkForm e X u (T.path v) =
      ((T.path v).flow e • Ad D (T.transport u (Λ.src e)) X : lieAlgebra D).val := by
  let H := Multiplicative (Matrix n n 𝕜) ⋊[conjHom D] G
  let u₀ : E → H := fun f ↦ SemidirectProduct.inr (u f)
  let s : H := SemidirectProduct.inl
    (Multiplicative.ofAdd (Ad D (T.transport u (Λ.src e)) X).val)
  have h0 : ∀ w, T.transport u₀ w = SemidirectProduct.inr (T.transport u w) := fun w ↦
    (T.path w).holonomy_map SemidirectProduct.inr u
  have h1 := T.eq_mul_holonomy (c := Pi.mulSingle e s)
    (k := fun w ↦ T.transport (linkConfig e X u) w * (T.transport u₀ w)⁻¹) (fun f hf ↦ by
      rw [T.transport_dst _ hf, T.transport_dst _ hf, h0]
      have h2 : linkConfig e X u f = SemidirectProduct.inl
          (Multiplicative.ofAdd (if f = e then X.val else 0)) * u₀ f :=
        (SemidirectProduct.inl_left_mul_inr_right _).symm
      by_cases hfe : f = e
      · subst hfe
        have h3 : s = SemidirectProduct.inr (T.transport u (Λ.src f)) *
            SemidirectProduct.inl (Multiplicative.ofAdd X.val) *
              (SemidirectProduct.inr (T.transport u (Λ.src f)))⁻¹ := by
          rw [← map_inv, ← SemidirectProduct.inl_aut]
          rfl
        rw [Pi.mulSingle_eq_same, h3, h2, ite_eq_left rfl]
        group
      · rw [Pi.mulSingle_eq_of_ne hfe, h2, ite_eq_right hfe, ofAdd_zero, map_one]
        group) v
  rw [T.transport_mulSingle, T.transport_root, T.transport_root, inv_one, mul_one, one_mul,
    mul_inv_eq_iff_eq_mul, h0, ← map_zpow] at h1
  have h4 := congrArg (fun z : H ↦ z.left.toAdd) h1
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    map_one, mul_one] at h4
  exact h4

/-- **The derivative of a representative function of the transport `g_v`**:
`E^L_{e,X} f(g_v) = flow_v(e) (E^L_Z f)(g_v)` with `Z = g_{src e} X g_{src e}⁻¹`. -/
theorem hasLinkDeriv_transport (e : E) (X : lieAlgebra D) (v : V) (f : Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ f.val (T.transport u v)) fun u ↦
      (T.path v).flow e •
        (leftGen D (Ad D (T.transport u (Λ.src e)) X) f).val (T.transport u v) := by
  refine (hasLinkDeriv_holonomy e X (T.path v) (fun u ↦ linkForm_path e X u v) f).congr
    (fun u ↦ rfl) fun u ↦ ?_
  rw [← leftGenₗ_apply, map_zsmul, leftGenₗ_apply]
  exact map_zsmul (eval (T.transport u v)) _ _

/-- **The derivative of a representative function of the holonomy `ℓ_c` of a link `c` outside the
tree**, with `Z = g_{src e} X g_{src e}⁻¹`:
`E^L_{e,X} f(ℓ_c) = (flow_{src c}(e) + δ_{ec}) (E^L_Z f)(ℓ_c) + flow_{dst c}(e) (E^R_Z f)(ℓ_c)`. -/
theorem hasLinkDeriv_loopHolonomy (e : E) (X : lieAlgebra D) (c : E) (f : Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ f.val (T.loopHolonomy u c)) fun u ↦
      ((T.path (Λ.src c)).flow e + if c = e then 1 else 0) •
          (leftGen D (Ad D (T.transport u (Λ.src e)) X) f).val (T.loopHolonomy u c) +
        (T.path (Λ.dst c)).flow e •
          (rightGen D (Ad D (T.transport u (Λ.src e)) X) f).val (T.loopHolonomy u c) := by
  let p : Λ.Path T.root T.root :=
    (T.path (Λ.src c)).append (.forward c (T.path (Λ.dst c)).reverse)
  have hp : ∀ u : E → G, p.holonomy u = T.loopHolonomy u c := fun u ↦ by
    rw [Lattice.Path.holonomy_append, Lattice.Path.holonomy, Lattice.Path.holonomy_reverse,
      ← mul_assoc]
    rfl
  let Z : (E → G) → lieAlgebra D := fun u ↦ Ad D (T.transport u (Λ.src e)) X
  let Y : (E → G) → lieAlgebra D := fun u ↦
    ((T.path (Λ.src c)).flow e + if c = e then 1 else 0) • Z u -
      (T.path (Λ.dst c)).flow e • Ad D (T.loopHolonomy u c) (Z u)
  have hY : ∀ u, linkForm e X u p = (Y u).val := fun u ↦ by
    have h1 : linkForm e X u (.forward c (T.path (Λ.dst c)).reverse) =
        (if c = e then X.val else 0) +
          D (u c) * linkForm e X u (T.path (Λ.dst c)).reverse * D (u c)⁻¹ := rfl
    have h2 : D (T.transport u (Λ.src c)) * (if c = e then X.val else 0) *
        D (T.transport u (Λ.src c))⁻¹ = (if c = e then (1 : ℤ) else 0) • (Z u).val := by
      split_ifs with h
      · subst h
        rw [one_smul, coe_Ad]
      · simp
    have h3 : (Y u).val = (T.path (Λ.src c)).flow e • (Z u).val +
        (if c = e then (1 : ℤ) else 0) • (Z u).val -
          (T.path (Λ.dst c)).flow e •
            (D (T.loopHolonomy u c) * (Z u).val * D (T.loopHolonomy u c)⁻¹) := by
      rw [← add_smul, ← coe_Ad]
      rfl
    rw [linkForm_append, h1, Matrix.mul_add, Matrix.add_mul,
      show (T.path (Λ.src c)).holonomy u = T.transport u (Λ.src c) from rfl, h2, linkForm_reverse,
      linkForm_path, linkForm_path, h3, ← add_assoc, sub_eq_add_neg]
    congr 1
    rw [show (T.path (Λ.dst c)).holonomy u = T.transport u (Λ.dst c) from rfl,
      Lattice.SpanningTree.loopHolonomy, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    simp only [map_mul]
    change D (T.transport u (Λ.src c)) * (D (u c) * -(D (T.transport u (Λ.dst c))⁻¹ *
      ((T.path (Λ.dst c)).flow e • (Z u).val) * D (T.transport u (Λ.dst c))) * D (u c)⁻¹) *
        D (T.transport u (Λ.src c))⁻¹ = _
    simp only [Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
  refine (hasLinkDeriv_holonomy e X p hY f).congr (fun u ↦ by rw [hp]) fun u ↦ ?_
  have h4 : leftGen D (Y u) f =
      ((T.path (Λ.src c)).flow e + if c = e then 1 else 0) • leftGen D (Z u) f -
        (T.path (Λ.dst c)).flow e • leftGen D (Ad D (T.loopHolonomy u c) (Z u)) f := by
    simp only [← leftGenₗ_apply, Y, map_sub, map_zsmul]
    rfl
  rw [hp, h4, ← eval_apply, map_sub, map_zsmul, map_zsmul, eval_apply, eval_apply,
    rightGen_apply_apply, smul_neg, sub_eq_add_neg]

/-- **The transported generator `g_{src e} X g_{src e}⁻¹` does not change along `E^L_{e,X}`**: its
derivative is a multiple of its commutator with itself. -/
theorem hasLinkDeriv_Ad_transport (e : E) (X : lieAlgebra D) :
    HasLinkDeriv e X (fun u : E → G ↦ (Ad D (T.transport u (Λ.src e)) X).val) fun _ ↦ 0 := by
  have h1 := hasLinkDeriv_matrix_holonomy e X (T.path (Λ.src e))
  have h2 := hasLinkDeriv_matrix_holonomy_inv e X (T.path (Λ.src e))
  refine ((h1.mul (HasLinkDeriv.const e X X.val)).mul h2).congr (fun u ↦ rfl) fun u ↦ ?_
  have hZ : (Ad D (T.transport u (Λ.src e)) X).val =
      D ((T.path (Λ.src e)).holonomy u) * X.val * D ((T.path (Λ.src e)).holonomy u)⁻¹ := rfl
  rw [linkForm_path, Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.neg_mul,
    ← Matrix.mul_assoc, ← hZ, Matrix.mul_assoc (_ : Matrix n n 𝕜) _ X.val,
    Matrix.mul_assoc (_ : Matrix n n 𝕜) (_ * X.val), ← hZ]
  change (Ad D (T.transport u (Λ.src e)) X).val *
    ((T.path (Λ.src e)).flow e • (Ad D (T.transport u (Λ.src e)) X).val) +
      -(((T.path (Λ.src e)).flow e • (Ad D (T.transport u (Λ.src e)) X).val) *
        (Ad D (T.transport u (Λ.src e)) X).val) = 0
  rw [mul_smul_comm, smul_mul_assoc, add_neg_cancel]

/-! ### Representations -/

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M]

variable (D) in
/-- **A regular representation of the matrix group `D`**: a representation `ρ` whose orbit maps
`g ↦ ρ(g) m` are functions of `M ⊗ Space D`. For a space of finite dimension this says that the
matrix elements are representative functions, polynomials in the entries of `D(g)` and `D(g⁻¹)`
(`LGT.RepFunctions.IsCharge.of_exists`). The dimension may be infinite. The fermions and the static
charges have this property. -/
def IsRegularRep (ρ : G →* Module.End 𝕜 M) : Prop :=
  ∀ m, ∃ x : M ⊗[𝕜] Space D, ∀ g, siteValue g x = ρ g m

/-- **The charge of a representation** `ρ`: the operators `Q(X)`, linear in the element `X` of the
Lie algebra, with `E^L_X ρ(g) = -Q(X) ρ(g)`. They are the derivative of `ρ`, that is
`ρ(exp(iα·T)) = exp(iα·Q)` for the generators `T` and `Q_a = Q(T_a)`, stated algebraically. -/
def IsCharge (ρ : G →* Module.End 𝕜 M) (Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M) : Prop :=
  ∀ m, ∃ x : M ⊗[𝕜] Space D, (∀ g, siteValue g x = ρ g m) ∧
    ∀ X g, siteValue g ((leftGen D X).lTensor M x) = -Q X (ρ g m)

theorem IsCharge.isRegularRep {ρ : G →* Module.End 𝕜 M}
    {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M} (h : IsCharge ρ Q) : IsRegularRep D ρ :=
  fun m ↦ (h m).imp fun _ hx ↦ hx.1

/-- The derivative of a function of one link with values in a module. -/
theorem hasLinkDeriv_siteValue (e : E) (X : lieAlgebra D) (x : M ⊗[𝕜] Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ siteValue (u e) x)
      fun u ↦ siteValue (u e) ((leftGen D X).lTensor M x) := by
  induction x with
  | add x y hx hy =>
    exact (hx.add hy).congr (fun u ↦ (map_add _ _ _).symm) fun u ↦ by rw [map_add, map_add]
  | tmul m f =>
    exact ((hasLinkDeriv_apply e e X f).map (LinearMap.toSpanSingleton 𝕜 M m)).congr
      (fun u ↦ by simp) fun u ↦ by simp

/-- The derivative of a function of the transport `g_v` with values in a module. -/
theorem hasLinkDeriv_siteValue_transport (e : E) (X : lieAlgebra D) (v : V)
    (x : M ⊗[𝕜] Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ siteValue (T.transport u v) x) fun u ↦
      (T.path v).flow e • siteValue (T.transport u v)
        ((leftGen D (Ad D (T.transport u (Λ.src e)) X)).lTensor M x) := by
  induction x with
  | add x y hx hy =>
    exact (hx.add hy).congr (fun u ↦ (map_add _ _ _).symm) fun u ↦ by
      rw [map_add, map_add, smul_add]
  | tmul m f =>
    refine ((hasLinkDeriv_transport (T := T) e X v f).map (LinearMap.toSpanSingleton 𝕜 M m)).congr
      (fun u ↦ by simp) fun u ↦ ?_
    simp only [LinearMap.lTensor_tmul, siteValue_tmul]
    exact smul_assoc _ _ _

omit [DecidableEq E] in
/-- A function of the inverse of the transport `g_v` with values in a module has a derivative. -/
theorem isRegular_siteValue_transport_inv (v : V) (x : M ⊗[𝕜] Space D) :
    IsRegular D fun u : E → G ↦ siteValue (T.transport u v)⁻¹ x := by
  classical
  refine HasLinkDeriv.isRegular fun e ↦ (hasLinkDeriv_siteValue_transport (T := T) e 0 v
    ((inversion D).toLinearMap.lTensor M x)).congr (fun u ↦ ?_) fun u ↦ rfl
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul m f => simp

/-- **The derivative of a representation at the transport `g_v`**:
`E^L_{e,X} ρ(g_v) = -flow_v(e) Q(g_{src e} X g_{src e}⁻¹) ρ(g_v)`.
Source: arXiv:1805.05190, `Ltransf`, lines 641–643. -/
theorem IsCharge.hasOpDeriv {ρ : G →* Module.End 𝕜 M}
    {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M} (hρ : IsCharge ρ Q) (e : E)
    (X : lieAlgebra D) (v : V) :
    HasOpDeriv e X (fun u : E → G ↦ ρ (T.transport u v)) fun u ↦
      -((T.path v).flow e • Q (Ad D (T.transport u (Λ.src e)) X)) * ρ (T.transport u v) := by
  intro m
  obtain ⟨x, hx, hx'⟩ := hρ m
  refine (hasLinkDeriv_siteValue_transport (T := T) e X v x).congr (fun u ↦ hx _) fun u ↦ ?_
  rw [hx']
  simp

end RepFunctions

end LGT

end
