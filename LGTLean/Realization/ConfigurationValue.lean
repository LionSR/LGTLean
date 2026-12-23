/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TensorSites
import LGTLean.Realization.RepresentativeFunctionsLie
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# States as functions of the configurations of group elements on the links

Let every link `e` of a finite set `E` carry the representative functions of a matrix group
`D : G → GL_n`. An element of `N ⊗ (⨂_e Space D)` is a function of the configurations `u : E → G`
with values in the module `N`: for the space `N` of the matter it is a state, for the operators
`N = End M` an operator of the matter that depends on the links. This file proves that the
function determines the element (`LGT.RepFunctions.value_ext`), so that identities between
operators can be checked at every configuration.

* A function `F` of the configurations with values in `End M` acts by multiplication when it is
  *regular*, that is the function of an element of `End M ⊗ (⨂_e Space D)`
  (`LGT.RepFunctions.mulOp`).
* The left electric field `E^L_X` of the link `e` acts on regular functions as a derivative.
  `LGT.RepFunctions.HasLinkDeriv e X F F'` says that `F` is regular and that `E^L_X` at `e` sends
  it to `F'`. There are a sum rule, a product rule for every bilinear map, and the derivatives of
  the matrix entries, `u_e ↦ -X D(u_e)`. No topology is used: the field and the group are
  arbitrary.

## Main definitions

* `LGT.RepFunctions.value` — the value at a configuration.
* `LGT.RepFunctions.mulOp` — the multiplication by an operator-valued function.
* `LGT.RepFunctions.HasLinkDeriv` — the derivative along a link.

## Main results

* `LGT.RepFunctions.value_ext` — an element is determined by its values.
* `LGT.RepFunctions.HasLinkDeriv.bilin` — the product rule.
* `LGT.RepFunctions.HasLinkDeriv.piTensorMap` — the derivative of a tensor product of operators.
* `LGT.RepFunctions.HasLinkDeriv.exists_value` — differentiable functions are regular.
* `LGT.RepFunctions.hasLinkDeriv_matrix`, `LGT.RepFunctions.hasLinkDeriv_matrix_inv` — the
  derivatives of `D(u_e)` and `D(u_e⁻¹)`.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {E : Type*} [Fintype E]

/-! ### Values -/

/-- The product functional `⨂_e f_e ↦ Π_e φ_e(f_e)` on the link spaces. -/
def linkFunctional (φ : E → Module.Dual 𝕜 (Space D)) : (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] 𝕜 :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra 𝕜 E 𝕜).compLinearMap φ)

@[simp]
theorem linkFunctional_tprod (φ : E → Module.Dual 𝕜 (Space D)) (f : E → Space D) :
    linkFunctional φ (PiTensorProduct.tprod 𝕜 f) = ∏ e, φ e (f e) := by
  simp [linkFunctional]

/-- The value of a wave function of the links at the configuration `u`. -/
def linkEval (u : E → G) : (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] 𝕜 :=
  linkFunctional fun e ↦ (eval (u e)).toLinearMap

@[simp]
theorem linkEval_tprod (u : E → G) (f : E → Space D) :
    linkEval u (PiTensorProduct.tprod 𝕜 f) = ∏ e, (f e).1 (u e) := by
  simp [linkEval]

/-- **A wave function of the links that vanishes at every configuration is zero.** -/
theorem eq_zero_of_linkEval_eq_zero {l : ⨂[𝕜] _ : E, Space D} (h : ∀ u : E → G, linkEval u l = 0) :
    l = 0 := by
  classical
  have key : ∀ (s : Finset E) (φ : E → Module.Dual 𝕜 (Space D)),
      (∀ e ∉ s, ∃ g : G, φ e = (eval g).toLinearMap) → linkFunctional φ l = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro φ hφ
      choose u hu using fun e ↦ hφ e (Finset.notMem_empty e)
      rw [show φ = fun e ↦ (eval (u e)).toLinearMap from funext hu]
      exact h u
    | insert a s ha ih =>
      intro φ hφ
      let C : (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] Space D := PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra 𝕜 E (Space D)).compLinearMap fun e ↦
          if e = a then LinearMap.id else (Algebra.linearMap 𝕜 (Space D)).comp (φ e))
      have hC : ∀ χ : Module.Dual 𝕜 (Space D),
          χ ∘ₗ C = linkFunctional (Function.update φ a χ) := fun χ ↦ by
        refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
        have h1 : ∀ e ∈ Finset.univ.erase a, (if e = a then LinearMap.id else
            (Algebra.linearMap 𝕜 (Space D)).comp (φ e)) (f e) =
              algebraMap 𝕜 (Space D) (φ e (f e)) := fun e he ↦ by
          simp [Finset.ne_of_mem_erase he]
        have h2 : ∀ e ∈ Finset.univ.erase a, Function.update φ a χ e (f e) = φ e (f e) :=
          fun e he ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          linkFunctional_tprod, C, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
          MultilinearMap.mkPiAlgebra_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Finset.prod_congr rfl h1,
          Finset.prod_congr rfl h2, ← map_prod, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
          Function.update_self, smul_eq_mul, mul_comm]
        simp
      have hCl : C l = 0 := ext fun g ↦ by
        have := LinearMap.congr_fun (hC (eval g).toLinearMap) l
        refine this.trans ((ih _ fun e he ↦ ?_).trans rfl)
        by_cases hea : e = a
        · subst hea
          exact ⟨g, Function.update_self ..⟩
        · obtain ⟨g', hg'⟩ := hφ e (by simp [hea, he])
          exact ⟨g', by rw [Function.update_of_ne hea, hg']⟩
      have := LinearMap.congr_fun (hC (φ a)) l
      rw [Function.update_eq_self] at this
      rw [← this, LinearMap.comp_apply, hCl, map_zero]
  let b := Module.Basis.ofVectorSpace 𝕜 (Space D)
  refine (Basis.piTensorProduct fun _ : E ↦ b).ext_elem fun p ↦ ?_
  rw [map_zero, Finsupp.zero_apply, ← key Finset.univ (fun e ↦ b.coord (p e)) (by simp)]
  have h1 : (Finsupp.lapply p).comp (Basis.piTensorProduct fun _ : E ↦ b).repr.toLinearMap =
      linkFunctional fun e ↦ b.coord (p e) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
    simp [Basis.piTensorProduct_repr_tprod_apply]
  exact LinearMap.congr_fun h1 l

section Value

variable {N N' N'' : Type*} [AddCommGroup N] [Module 𝕜 N] [AddCommGroup N'] [Module 𝕜 N']
  [AddCommGroup N''] [Module 𝕜 N'']

/-- **The value at the configuration `u`** of a function of the links with values in the
module `N`. -/
def value (u : E → G) : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] N :=
  (TensorProduct.rid 𝕜 N).toLinearMap ∘ₗ LinearMap.lTensor N (linkEval u)

@[simp]
theorem value_tmul (u : E → G) (m : N) (l : ⨂[𝕜] _ : E, Space D) :
    value u (m ⊗ₜ[𝕜] l) = linkEval u l • m := by
  simp [value]

theorem value_tmul_tprod (u : E → G) (m : N) (f : E → Space D) :
    value u (m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 f) = (∏ e, (f e).1 (u e)) • m := by
  simp

/-- A linear map of the values acts at every configuration. -/
theorem value_rTensor (u : E → G) (φ : N →ₗ[𝕜] N') (x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (φ.rTensor _ x) = φ (value u x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul m l => simp

/-- **A function of the links with values in a module is determined by its values** at the
configurations of group elements. -/
theorem value_ext {x y : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)} (h : ∀ u : E → G, value u x = value u y) :
    x = y := by
  classical
  let b := Module.Basis.ofVectorSpace 𝕜 N
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  have h1 : ∀ u : E → G, linkEval u ∘ₗ (TensorProduct.lid 𝕜 (⨂[𝕜] _ : E, Space D)).toLinearMap ∘ₗ
      (b.coord i).rTensor (⨂[𝕜] _ : E, Space D) = b.coord i ∘ₗ value u := fun u ↦
    TensorProduct.ext' fun m l ↦ by simp [mul_comm]
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  refine sub_eq_zero.1 (eq_zero_of_linkEval_eq_zero fun u ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact (LinearMap.congr_fun (h1 u) x).trans
    ((congrArg (b.coord i) (h u)).trans (LinearMap.congr_fun (h1 u) y).symm)

/-- The constant function with the value `m`. -/
def constant : N →ₗ[𝕜] N ⊗[𝕜] (⨂[𝕜] _ : E, Space D) :=
  (TensorProduct.mk 𝕜 N (⨂[𝕜] _ : E, Space D)).flip (PiTensorProduct.tprod 𝕜 fun _ ↦ 1)

omit [Fintype E] in
theorem constant_apply (m : N) :
    constant (D := D) (E := E) m = m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 fun _ ↦ 1 :=
  rfl

@[simp]
theorem value_constant (u : E → G) (m : N) : value u (constant (D := D) m) = m := by
  simp [constant_apply]

/-- The pointwise product of two functions of the links along a bilinear map of their values. -/
def pointwise (β : N →ₗ[𝕜] N' →ₗ[𝕜] N'') :
    N ⊗[𝕜] (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] N' ⊗[𝕜] (⨂[𝕜] _ : E, Space D) →ₗ[𝕜]
      N'' ⊗[𝕜] (⨂[𝕜] _ : E, Space D) :=
  TensorProduct.map₂ β PiTensorProduct.mul

theorem linkEval_mul (u : E → G) (l l' : ⨂[𝕜] _ : E, Space D) :
    linkEval u (l * l') = linkEval u l * linkEval u l' := by
  have h : (PiTensorProduct.mul (R := 𝕜) (A := fun _ : E ↦ Space D)).compr₂ (linkEval u) =
      (LinearMap.mul 𝕜 𝕜).compl₁₂ (linkEval u) (linkEval u) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ PiTensorProduct.ext
      (MultilinearMap.ext fun f' ↦ ?_))
    simp [Finset.prod_mul_distrib]
  exact LinearMap.congr_fun₂ h l l'

@[simp]
theorem value_pointwise (u : E → G) (β : N →ₗ[𝕜] N' →ₗ[𝕜] N'')
    (x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) (y : N' ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (pointwise β x y) = β (value u x) (value u y) := by
  induction x with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul m l =>
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul m' l' => simp [pointwise, ← PiTensorProduct.mul_def, linkEval_mul, smul_smul, mul_comm]

/-- **The multiplication by an operator-valued function of the links.** -/
def mulOp (F : Module.End 𝕜 N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    Module.End 𝕜 (N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  pointwise LinearMap.id F

@[simp]
theorem value_mulOp (u : E → G) (F : Module.End 𝕜 N ⊗[𝕜] (⨂[𝕜] _ : E, Space D))
    (x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (mulOp F x) = (value u F : Module.End 𝕜 N) (value u x) :=
  value_pointwise u _ F x

/-! ### The derivative along a link -/

variable [DecidableEq E]

/-- The left electric field `E^L_X` of the link `e` on the functions of the links with values
in `N`. -/
def linkGen (N : Type*) [AddCommGroup N] [Module 𝕜 N] (e : E) (X : lieAlgebra D) :
    Module.End 𝕜 (N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  LinearMap.lTensor N (siteEnd e (leftGen D X))

omit [Fintype E] in
/-- The Leibniz rule for the electric field of a link. -/
theorem siteEnd_leftGen_mul (e : E) (X : lieAlgebra D) (l l' : ⨂[𝕜] _ : E, Space D) :
    siteEnd e (leftGen D X) (l * l') =
      l * siteEnd e (leftGen D X) l' + siteEnd e (leftGen D X) l * l' := by
  have h : (PiTensorProduct.mul (R := 𝕜) (A := fun _ : E ↦ Space D)).compr₂ (siteEnd e (leftGen D X)) =
      (PiTensorProduct.mul (R := 𝕜) (A := fun _ : E ↦ Space D)).compl₂ (siteEnd e (leftGen D X)) +
        (PiTensorProduct.mul (R := 𝕜) (A := fun _ : E ↦ Space D)).comp (siteEnd e (leftGen D X)) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ PiTensorProduct.ext
      (MultilinearMap.ext fun f' ↦ ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂_apply, LinearMap.add_apply,
      LinearMap.compl₂_apply, LinearMap.comp_apply,
      PiTensorProduct.mul_tprod_tprod, siteEnd_tprod, Pi.mul_apply, leftGen_mul,
      MultilinearMap.map_update_add]
    congr 2
    · funext e'
      by_cases h : e' = e
      · subst h
        simp
      · simp [h]
    · funext e'
      by_cases h : e' = e
      · subst h
        simp [mul_comm]
      · simp [h]
  exact LinearMap.congr_fun₂ h l l'

omit [Fintype E] in
/-- The Leibniz rule for the pointwise product. -/
theorem linkGen_pointwise (e : E) (X : lieAlgebra D) (β : N →ₗ[𝕜] N' →ₗ[𝕜] N'')
    (x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) (y : N' ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    linkGen N'' e X (pointwise β x y) =
      pointwise β x (linkGen N' e X y) + pointwise β (linkGen N e X x) y := by
  induction x with
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    abel
  | tmul m l =>
    induction y with
    | add y y' hy hy' =>
      simp only [map_add, hy, hy']
      abel
    | tmul m' l' =>
      simp [pointwise, linkGen, ← PiTensorProduct.mul_def, siteEnd_leftGen_mul, TensorProduct.tmul_add]

/-- **The derivative along a link**: the function `F` of the configurations is regular, and the
left electric field `E^L_X` of the link `e` sends it to `F'`. -/
def HasLinkDeriv (e : E) (X : lieAlgebra D) (F F' : (E → G) → N) : Prop :=
  ∃ x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D), (∀ u, value u x = F u) ∧
    ∀ u, value u (linkGen N e X x) = F' u

namespace HasLinkDeriv

variable {e : E} {X : lieAlgebra D} {F F' : (E → G) → N}

/-- The electric field of the link applied to a function with a known derivative. -/
theorem value_linkGen (h : HasLinkDeriv e X F F') {x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)}
    (hx : ∀ u, value u x = F u) (u : E → G) : value u (linkGen N e X x) = F' u := by
  obtain ⟨y, hy, hy'⟩ := h
  rw [value_ext fun u ↦ (hx u).trans (hy u).symm, hy']

theorem congr (h : HasLinkDeriv e X F F') {H H' : (E → G) → N} (hF : ∀ u, F u = H u)
    (hF' : ∀ u, F' u = H' u) : HasLinkDeriv e X H H' := by
  rwa [← funext hF, ← funext hF']

variable (e X) in
theorem const (m : N) : HasLinkDeriv (D := D) e X (fun _ ↦ m) fun _ ↦ 0 := by
  refine ⟨constant m, fun u ↦ by simp, fun u ↦ ?_⟩
  rw [constant_apply, linkGen, LinearMap.lTensor_tmul, siteEnd_tprod, value_tmul_tprod,
    Finset.prod_eq_zero (Finset.mem_univ e) (by simp), zero_smul]

theorem map (h : HasLinkDeriv e X F F') (φ : N →ₗ[𝕜] N') :
    HasLinkDeriv e X (fun u ↦ φ (F u)) fun u ↦ φ (F' u) := by
  obtain ⟨x, hx, hx'⟩ := h
  refine ⟨φ.rTensor _ x, fun u ↦ by rw [value_rTensor, hx], fun u ↦ ?_⟩
  beta_reduce
  rw [← hx', ← value_rTensor]
  exact congrArg (value u) (LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
    (LinearMap.rTensor_comp_lTensor _ _ _).symm) x)

theorem add {H H' : (E → G) → N} (h : HasLinkDeriv e X F F') (h' : HasLinkDeriv e X H H') :
    HasLinkDeriv e X (fun u ↦ F u + H u) fun u ↦ F' u + H' u := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := h'
  exact ⟨x + y, fun u ↦ by rw [map_add, hx, hy], fun u ↦ by rw [map_add, map_add, hx', hy']⟩

theorem sum {ι : Type*} (s : Finset ι) {F F' : ι → (E → G) → N}
    (h : ∀ i ∈ s, HasLinkDeriv e X (F i) (F' i)) :
    HasLinkDeriv e X (fun u ↦ ∑ i ∈ s, F i u) fun u ↦ ∑ i ∈ s, F' i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const e X (0 : N)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **The product rule**, for the product along any bilinear map. -/
theorem bilin {H H' : (E → G) → N'} (h : HasLinkDeriv e X F F') (h' : HasLinkDeriv e X H H')
    (β : N →ₗ[𝕜] N' →ₗ[𝕜] N'') :
    HasLinkDeriv e X (fun u ↦ β (F u) (H u)) fun u ↦ β (F u) (H' u) + β (F' u) (H u) := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := h'
  exact ⟨pointwise β x y, fun u ↦ by rw [value_pointwise, hx, hy], fun u ↦ by
    rw [linkGen_pointwise, map_add, value_pointwise, value_pointwise, hx, hy, hx', hy']⟩

/-- The product rule in an algebra. -/
theorem mul {A : Type*} [Ring A] [Algebra 𝕜 A] {F F' H H' : (E → G) → A}
    (h : HasLinkDeriv e X F F') (h' : HasLinkDeriv e X H H') :
    HasLinkDeriv e X (fun u ↦ F u * H u) fun u ↦ F u * H' u + F' u * H u :=
  h.bilin h' (LinearMap.mul 𝕜 A)

/-- A matrix-valued function is differentiated entry by entry. -/
theorem matrix {κ : Type*} [Fintype κ] [DecidableEq κ] {F F' : (E → G) → Matrix κ κ 𝕜}
    (h : ∀ a b, HasLinkDeriv e X (fun u ↦ F u a b) fun u ↦ F' u a b) : HasLinkDeriv e X F F' := by
  have h1 := sum Finset.univ fun a _ ↦ sum Finset.univ fun b _ ↦
    (h a b).map (Matrix.singleLinearMap 𝕜 a b)
  refine h1.congr (fun u ↦ ?_) fun u ↦ ?_
  · exact (Matrix.matrix_eq_sum_single (F u)).symm
  · exact (Matrix.matrix_eq_sum_single (F' u)).symm

/-- A function with a derivative along every link is regular: it is the function of an element of
`N ⊗ (⨂_e Space D)`. For a set of links without elements every function is constant. -/
theorem exists_value {F : (E → G) → N} {F' : E → (E → G) → N}
    (h : ∀ e, HasLinkDeriv e (0 : lieAlgebra D) F (F' e)) :
    ∃ x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D), ∀ u, value u x = F u := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
  · exact ⟨constant (F 1), fun u ↦ by rw [value_constant, Subsingleton.elim u 1]⟩
  · exact (h e).imp fun x hx ↦ hx.1

section Sites

variable {S : Type*} [DecidableEq S] {MM : S → Type*} [∀ s, AddCommGroup (MM s)]
  [∀ s, Module 𝕜 (MM s)]

theorem siteEnd_mul_map_ite (K : ∀ s, Module.End 𝕜 (MM s)) {a : S} {t : Finset S}
    (ha : a ∉ t) :
    siteEnd a (K a) * PiTensorProduct.map (fun s ↦ if s ∈ t then K s else 1) =
      PiTensorProduct.map fun s ↦ if s ∈ insert a t then K s else 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, Module.End.mul_apply,
    siteEnd_tprod]
  congr 1
  funext s
  by_cases hs : s = a
  · subst hs
    simp [ha]
  · simp [hs]

/-- **The derivative of a tensor product of operators** `K_s` with `K_s' = -J_s K_s`: it is
`-(Σ_s J_s) ⨂_s K_s`, the operator `J_s` acting on the factor `s`. -/
theorem piTensorMap [Fintype S] {K J : ∀ s, (E → G) → Module.End 𝕜 (MM s)}
    (h : ∀ s, HasLinkDeriv e X (K s) fun u ↦ -(J s u) * K s u) :
    HasLinkDeriv e X (fun u ↦ PiTensorProduct.map fun s ↦ K s u)
      fun u ↦ -(∑ s, siteEnd s (J s u)) * PiTensorProduct.map fun s ↦ K s u := by
  have key : ∀ t : Finset S,
      HasLinkDeriv e X (fun u ↦ PiTensorProduct.map fun s ↦ if s ∈ t then K s u else 1)
        fun u ↦ -(∑ s ∈ t, siteEnd s (J s u)) *
          PiTensorProduct.map fun s ↦ if s ∈ t then K s u else 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using const e X (PiTensorProduct.map fun s ↦ (1 : Module.End 𝕜 (MM s)))
    | insert a t ha ih =>
      refine (((h a).map (siteEnd a).toLinearMap).mul ih).congr
        (fun u ↦ siteEnd_mul_map_ite (fun s ↦ K s u) ha) fun u ↦ ?_
      rw [← siteEnd_mul_map_ite (fun s ↦ K s u) ha, Finset.sum_insert ha]
      simp only [AlgHom.toLinearMap_apply, map_mul, map_neg]
      have hc : Commute (siteEnd a (K a u)) (∑ s ∈ t, siteEnd s (J s u)) :=
        Commute.sum_right _ _ _ fun s hs ↦
          commute_siteEnd (ne_of_mem_of_not_mem hs ha).symm _ _
      have hr : ∀ {R : Type _} [Ring R] {A B J P : R}, Commute A B →
          A * (-B * P) + -J * A * P = -(J + B) * (A * P) := fun h ↦ by
        rw [neg_mul, mul_neg, ← mul_assoc, h.eq]
        noncomm_ring
      exact hr hc
  exact (key Finset.univ).congr (fun u ↦ by simp) fun u ↦ by simp

end Sites

end HasLinkDeriv

/-- **The derivative of a representative function of one link.** -/
theorem hasLinkDeriv_apply (e e' : E) (X : lieAlgebra D) (f : Space D) :
    HasLinkDeriv e X (fun u : E → G ↦ f.1 (u e'))
      fun u ↦ if e' = e then (leftGen D X f).1 (u e) else 0 := by
  refine ⟨1 ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 (Pi.mulSingle e' f), fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [value_tmul_tprod, Finset.prod_eq_single e' (fun e'' _ h ↦ by simp [h]) (by simp)]
    simp
  · rw [linkGen, LinearMap.lTensor_tmul, siteEnd_tprod, value_tmul_tprod, smul_eq_mul, mul_one]
    split_ifs with h
    · subst h
      rw [Finset.prod_eq_single e' (fun e'' _ h ↦ by simp [h]) (by simp)]
      simp
    · exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [Pi.mulSingle_eq_of_ne' h])

/-- **The derivative of the link variable**: `E^L_X D(u_e) = -X D(u_e)`. -/
theorem hasLinkDeriv_matrix (e e' : E) (X : lieAlgebra D) :
    HasLinkDeriv e X (fun u : E → G ↦ D (u e')) fun u ↦ if e' = e then -(X.1 * D (u e)) else 0 :=
  .matrix fun a b ↦ (hasLinkDeriv_apply e e' X (coeff D a b)).congr (fun _ ↦ rfl) fun u ↦ by
    split_ifs
    · rw [leftGen_coeff_apply, Matrix.neg_apply]
    · rfl

/-- The derivative of the inverse link variable: `E^L_X D(u_e⁻¹) = D(u_e⁻¹) X`. -/
theorem hasLinkDeriv_matrix_inv (e e' : E) (X : lieAlgebra D) :
    HasLinkDeriv e X (fun u : E → G ↦ D (u e')⁻¹) fun u ↦ if e' = e then D (u e)⁻¹ * X.1 else 0 :=
  .matrix fun a b ↦ (hasLinkDeriv_apply e e' X (coeffInv D a b)).congr (fun _ ↦ rfl) fun u ↦ by
    split_ifs
    · rw [leftGen_coeffInv_apply]
    · rfl

end Value

end RepFunctions

end LGT

end
