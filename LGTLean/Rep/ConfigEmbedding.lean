/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AdjointPair
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Rep.Basic
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.ManyBody.Sites.Config

/-!
# Finitely many states on every link of a tensor-product gauge system

The state space of a tensor-product gauge system is `M ⊗ (⨂_e L_e)`, with `M` the space of the
matter. Choose finitely many states `s_e(a)`, `a ∈ X_e`, of every link, for instance the states
`|j m n⟩` of the representation basis with `j` below a cutoff. The functions on the
configurations `y ∈ ∏_e X_e` are mapped to the state space by `f ↦ Σ_y f(y) ⨂_e s_e(y_e)`. This
file relates operators on the state space to matrices on the configurations.

* An operator of the links that preserves the span of the chosen states acts by its matrix, on
  the second factor of `M ⊗ ℂ^Ω`.
* A gauge transformation acts by `Q ⊗ (⊗_e w_e)`, where `w_e` is the matrix of the left and right
  translation of the link `e` on the chosen states
  (`LGT.GaugeSystem.gauge_lTensor_configEmb`). So a matrix that commutes with `⊗_e w_e` preserves
  gauge invariance (`LGT.GaugeSystem.mem_physical_of_commute`).
* The Wilson lines act on the links only, by an operator that does not depend on the matter
  (`LGT.GaugeSystem.tensor_wilsonLine_apply`).

Source of the tensor-product gauge system: arXiv:1409.3085v2, lines 356–370. The passage to
matrices is ours.

## Main definitions

* `LGT.configEmb` — the state of a function on the configurations.
* `LGT.configCoord` — the coefficients of a state on the configurations, the adjoint map.
* `LGT.linkLine` — the Wilson line as a matrix of operators on the links.
* `LGT.matterComponent` — the component of a state of `M ⊗ W` along a functional of the matter.
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

/-! ### Components along the matter -/

section Component

variable {M W W' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

/-- The component of a state of `M ⊗ W` along a functional `f` of `M`. -/
def matterComponent (f : M →ₗ[ℂ] ℂ) : M ⊗[ℂ] W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap ∘ₗ f.rTensor W

@[simp]
theorem matterComponent_tmul (f : M →ₗ[ℂ] ℂ) (m : M) (w : W) :
    matterComponent f (m ⊗ₜ[ℂ] w) = f m • w := by
  simp [matterComponent]

theorem matterComponent_lTensor (f : M →ₗ[ℂ] ℂ) (T : W →ₗ[ℂ] W') (Ψ : M ⊗[ℂ] W) :
    matterComponent f (T.lTensor M Ψ) = T (matterComponent f Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul m w => simp
  | add Ψ Ψ' h h' => simp only [map_add, h, h']

/-- The coefficients of a state in a product basis are those of its components. -/
theorem repr_matterComponent {κ κ' : Type*} (b : Module.Basis κ ℂ M) (b' : Module.Basis κ' ℂ W)
    (Ψ : M ⊗[ℂ] W) (k : κ) (l : κ') :
    (b.tensorProduct b').repr Ψ (k, l) = b'.repr (matterComponent (b.coord k) Ψ) l := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul m w => simp [mul_comm]
  | add Ψ Ψ' h h' => simp only [map_add, Finsupp.add_apply, h, h']

/-- A nonzero state has a nonzero component along some basis vector of the matter. -/
theorem exists_matterComponent_ne_zero {κ : Type*} (b : Module.Basis κ ℂ M) {Ψ : M ⊗[ℂ] W}
    (hΨ : Ψ ≠ 0) : ∃ k, matterComponent (b.coord k) Ψ ≠ 0 := by
  by_contra! h
  refine hΨ ((b.tensorProduct (Module.Free.chooseBasis ℂ W)).ext_elem fun ⟨k, l⟩ ↦ ?_)
  rw [repr_matterComponent, h, map_zero, map_zero]
  rfl

theorem tmul_right_injective_of_ne_zero {m₀ : M} (h0 : m₀ ≠ 0) {w w' : W}
    (h : m₀ ⊗ₜ[ℂ] w = m₀ ⊗ₜ[ℂ] w') : w = w' := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ h0
  have h1 := congrArg (matterComponent f) h
  simpa [hf] using h1

theorem lTensor_injective_of_injective {T : W →ₗ[ℂ] W'} (hT : Function.Injective T) :
    Function.Injective (T.lTensor M) := by
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  refine Function.LeftInverse.injective (g := R.lTensor M) fun Ψ ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hR, LinearMap.lTensor_id,
    LinearMap.id_apply]

end Component

/-! ### The states of the configurations -/

section Config

variable {E : Type*} [Fintype E] [DecidableEq E] {ML : E → Type*} [∀ e, AddCommGroup (ML e)]
  [∀ e, Module ℂ (ML e)] {X : E → Type*} [∀ e, Fintype (X e)] (s : ∀ e, X e → ML e)

/-- **The state of a function on the configurations**: `f ↦ Σ_y f(y) ⨂_e s_e(y_e)`. -/
def configEmb : (Config X → ℂ) →ₗ[ℂ] ⨂[ℂ] e, ML e :=
  Fintype.linearCombination ℂ fun y ↦ PiTensorProduct.tprod ℂ fun e ↦ s e (y e)

theorem configEmb_apply (f : Config X → ℂ) :
    configEmb s f = ∑ y, f y • PiTensorProduct.tprod ℂ fun e ↦ s e (y e) :=
  Fintype.linearCombination_apply _ _ _

theorem configEmb_single [∀ e, DecidableEq (X e)] (y : Config X) :
    configEmb s (Pi.single y 1) = PiTensorProduct.tprod ℂ fun e ↦ s e (y e) := by
  rw [configEmb, Fintype.linearCombination_apply_single, one_smul]

variable {s}

/-- A product of combinations of the selected states is the state of a function on the
configurations. -/
theorem tprod_mem_range_configEmb {f : ∀ e, ML e}
    (hf : ∀ e, f e ∈ Submodule.span ℂ (Set.range (s e))) :
    PiTensorProduct.tprod ℂ f ∈ LinearMap.range (configEmb s) := by
  classical
  choose c hc using fun e ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hf e)
  have h : f = fun e ↦ ∑ a, c e a • s e a := funext fun e ↦ (hc e).symm
  rw [h, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, ← configEmb_single]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- An operator with the matrix `A` on the states of the configurations acts by `A`. -/
theorem apply_configEmb {T : Module.End ℂ (⨂[ℂ] e, ML e)} {A : Matrix (Config X) (Config X) ℂ}
    (hT : ∀ y, T (PiTensorProduct.tprod ℂ fun e ↦ s e (y e)) =
      ∑ z, A z y • PiTensorProduct.tprod ℂ fun e ↦ s e (z e)) (f : Config X → ℂ) :
    T (configEmb s f) = configEmb s (A *ᵥ f) := by
  rw [configEmb_apply, configEmb_apply, map_sum]
  simp only [map_smul, hT, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- **A product operator acts by a product matrix**: if `B_e s_e(a) = Σ_b w_e(b, a) s_e(b)`, the
operator `⨂_e B_e` acts by `⨂_e w_e`. -/
theorem map_configEmb {B : ∀ e, Module.End ℂ (ML e)} {w : ∀ e, Matrix (X e) (X e) ℂ}
    (hB : ∀ e a, B e (s e a) = ∑ b, w e b a • s e b) (f : Config X → ℂ) :
    PiTensorProduct.map B (configEmb s f) = configEmb s (Matrix.piKronecker w *ᵥ f) := by
  refine apply_configEmb (fun y ↦ ?_) f
  rw [PiTensorProduct.map_tprod]
  simp only [hB, Matrix.piKronecker_apply]
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun z _ ↦ MultilinearMap.map_smul_univ _ _ _

section Basis

variable {κL : E → Type*} (bL : ∀ e, Module.Basis (κL e) ℂ (ML e)) {t : ∀ e, X e → κL e}
  (ht : ∀ e, Function.Injective (t e))

include ht in
/-- For states taken from a basis, `f` is the function of the coefficients of its state. -/
theorem repr_configEmb (f : Config X → ℂ) (y : Config X) :
    (Basis.piTensorProduct bL).repr (configEmb (fun e a ↦ bL e (t e a)) f) (fun e ↦ t e (y e)) =
      f y := by
  have h1 : ∀ z : Config X, (PiTensorProduct.tprod ℂ fun e ↦ bL e (t e (z e))) =
      Basis.piTensorProduct bL fun e ↦ t e (z e) := fun z ↦ (Basis.piTensorProduct_apply _ _).symm
  simp only [configEmb_apply, h1, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    rw [Finsupp.single_eq_of_ne, mul_zero]
    exact fun h ↦ hz (funext fun e ↦ ht e (congrFun h e).symm)
  · simp

/-- The coefficients of the state of a function vanish on the other basis states. -/
theorem repr_configEmb_eq_zero (f : Config X → ℂ) {k : ∀ e, κL e}
    (hk : ∀ y : Config X, (fun e ↦ t e (y e)) ≠ k) :
    (Basis.piTensorProduct bL).repr (configEmb (fun e a ↦ bL e (t e a)) f) k = 0 := by
  have h1 : ∀ z : Config X, (PiTensorProduct.tprod ℂ fun e ↦ bL e (t e (z e))) =
      Basis.piTensorProduct bL fun e ↦ t e (z e) := fun z ↦ (Basis.piTensorProduct_apply _ _).symm
  simp only [configEmb_apply, h1, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [Finsupp.single_eq_of_ne (hk z).symm, mul_zero]

include ht in
theorem configEmb_injective : Function.Injective (configEmb fun e a ↦ bL e (t e a)) :=
  fun f f' h ↦ funext fun y ↦ by rw [← repr_configEmb bL ht f, h, repr_configEmb bL ht]

variable (t) in
/-- **The coefficients of a state on the configurations**: `Ψ ↦ (y ↦ ⟨y|Ψ⟩)`, for states taken
from a basis; the adjoint of `LGT.configEmb`. -/
def configCoord : (⨂[ℂ] e, ML e) →ₗ[ℂ] (Config X → ℂ) :=
  LinearMap.pi fun y ↦ (Basis.piTensorProduct bL).coord fun e ↦ t e (y e)

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem configCoord_apply (Ψ : ⨂[ℂ] e, ML e) (y : Config X) :
    configCoord bL t Ψ y = (Basis.piTensorProduct bL).repr Ψ fun e ↦ t e (y e) :=
  rfl

include ht in
theorem configCoord_configEmb (f : Config X → ℂ) :
    configCoord bL t (configEmb (fun e a ↦ bL e (t e a)) f) = f :=
  funext fun y ↦ repr_configEmb bL ht f y

include ht in
/-- **The compression of a product operator is a product matrix**, if every factor `B_e` has no
matrix entry from the other basis states of the link `e` to the selected ones. -/
theorem configCoord_map {B : ∀ e, Module.End ℂ (ML e)} {w : ∀ e, Matrix (X e) (X e) ℂ}
    (hB : ∀ e a b, (bL e).repr (B e (bL e (t e a))) (t e b) = w e b a)
    (hB' : ∀ e, ∀ k ∉ Set.range (t e), ∀ b, (bL e).repr (B e (bL e k)) (t e b) = 0)
    (Ψ : ⨂[ℂ] e, ML e) :
    configCoord bL t (PiTensorProduct.map B Ψ) =
      Matrix.piKronecker w *ᵥ configCoord bL t Ψ := by
  classical
  have h : configCoord bL t ∘ₗ PiTensorProduct.map B =
      (Matrix.piKronecker w).mulVecLin ∘ₗ configCoord bL t := by
    refine (Basis.piTensorProduct bL).ext fun k ↦ funext fun y ↦ ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [configCoord_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
      Basis.piTensorProduct_repr_tprod_apply]
    by_cases hk : ∀ e, k e ∈ Set.range (t e)
    · choose z hz using hk
      obtain rfl : (fun e ↦ t e (z e)) = k := funext hz
      have h1 : configCoord bL t (PiTensorProduct.tprod ℂ fun e ↦ bL e (t e (z e))) =
          Pi.single z 1 := by
        rw [← configEmb_single (fun e a ↦ bL e (t e a)), configCoord_configEmb bL ht]
      rw [h1, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.piKronecker_apply]
      exact Finset.prod_congr rfl fun e _ ↦ hB e _ _
    · push Not at hk
      obtain ⟨e, he⟩ := hk
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (hB' e _ he _), Matrix.mulVec, dotProduct,
        Finset.sum_eq_zero]
      intro z _
      rw [configCoord_apply, Basis.piTensorProduct_repr_tprod_apply,
        Finset.prod_eq_zero (Finset.mem_univ e), mul_zero]
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      exact fun h ↦ he ⟨z e, h⟩
  exact LinearMap.congr_fun h Ψ

section Inner

variable {M κ : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

omit [DecidableEq E] [∀ e, Fintype (X e)] in
/-- The coefficients of a state of `M ⊗ (⨂_e M_e)` on the configurations. -/
theorem repr_lTensor_configCoord [∀ e, Finite (X e)] (Ψ : M ⊗[ℂ] (⨂[ℂ] e, ML e)) (m : κ)
    (y : Config X) :
    (b.tensorProduct (Pi.basisFun ℂ (Config X))).repr ((configCoord bL t).lTensor M Ψ) (m, y) =
      (b.tensorProduct (Basis.piTensorProduct bL)).repr Ψ (m, fun e ↦ t e (y e)) := by
  rw [repr_matterComponent, repr_matterComponent, matterComponent_lTensor]
  rfl

/-- **`LGT.configCoord` is the adjoint of `LGT.configEmb`**, for the inner products in which the
bases are orthonormal. -/
theorem basisInner_lTensor_configEmb (Φ : M ⊗[ℂ] (Config X → ℂ)) (Ψ : M ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    basisInner (b.tensorProduct (Basis.piTensorProduct bL))
        ((configEmb fun e a ↦ bL e (t e a)).lTensor M Φ) Ψ =
      basisInner (b.tensorProduct (Pi.basisFun ℂ (Config X))) Φ
        ((configCoord bL t).lTensor M Ψ) := by
  classical
  have h : (basisInner (b.tensorProduct (Basis.piTensorProduct bL))).comp
        ((configEmb fun e a ↦ bL e (t e a)).lTensor M) =
      (basisInner (b.tensorProduct (Pi.basisFun ℂ (Config X)))).compl₂
        ((configCoord bL t).lTensor M) := by
    refine (b.tensorProduct (Pi.basisFun ℂ (Config X))).ext fun ⟨m, y⟩ ↦ LinearMap.ext fun Ψ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, basisInner_basis_left,
      repr_lTensor_configCoord, ← basisInner_basis_left, Module.Basis.tensorProduct_apply',
      Module.Basis.tensorProduct_apply', LinearMap.lTensor_tmul, Pi.basisFun_apply,
      configEmb_single, Basis.piTensorProduct_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun h Φ) Ψ

include ht in
omit b in
/-- The coefficients of the state of a function on the configurations are the function. -/
theorem lTensor_configCoord_configEmb (Φ : M ⊗[ℂ] (Config X → ℂ)) :
    (configCoord bL t).lTensor M ((configEmb fun e a ↦ bL e (t e a)).lTensor M Φ) = Φ := by
  have h : configCoord bL t ∘ₗ configEmb (fun e a ↦ bL e (t e a)) = LinearMap.id :=
    LinearMap.ext fun f ↦ configCoord_configEmb bL ht f
  exact (LinearMap.lTensor_comp_apply _ _ _ Φ).symm.trans
    (by rw [h, LinearMap.lTensor_id, LinearMap.id_apply])

include ht in
/-- The states of the functions on the configurations are embedded isometrically. -/
theorem basisInner_lTensor_configEmb_configEmb (Φ Φ' : M ⊗[ℂ] (Config X → ℂ)) :
    basisInner (b.tensorProduct (Basis.piTensorProduct bL))
        ((configEmb fun e a ↦ bL e (t e a)).lTensor M Φ)
        ((configEmb fun e a ↦ bL e (t e a)).lTensor M Φ') =
      basisInner (b.tensorProduct (Pi.basisFun ℂ (Config X))) Φ Φ' := by
  rw [basisInner_lTensor_configEmb, lTensor_configCoord_configEmb bL ht]

include ht in
/-- The coefficients of the state of a function on the configurations. -/
theorem repr_lTensor_configEmb (Φ : M ⊗[ℂ] (Config X → ℂ)) (m : κ) (y : Config X) :
    (b.tensorProduct (Basis.piTensorProduct bL)).repr
        ((configEmb fun e a ↦ bL e (t e a)).lTensor M Φ) (m, fun e ↦ t e (y e)) =
      matterComponent (b.coord m) Φ y := by
  rw [repr_matterComponent, matterComponent_lTensor]
  exact repr_configEmb bL ht _ y

/-- **The states of the functions on the configurations are the states whose components have labels
in the image of `t` on every link.** -/
theorem mem_range_lTensor_configEmb_iff {Ψ : M ⊗[ℂ] (⨂[ℂ] e, ML e)} :
    Ψ ∈ LinearMap.range ((configEmb fun e a ↦ bL e (t e a)).lTensor M) ↔
      ∀ m k, (b.tensorProduct (Basis.piTensorProduct bL)).repr Ψ (m, k) ≠ 0 →
        ∀ e, k e ∈ Set.range (t e) := by
  classical
  constructor
  · rintro ⟨Φ, rfl⟩ m k h e
    by_contra he
    refine h ?_
    rw [repr_matterComponent, matterComponent_lTensor]
    exact repr_configEmb_eq_zero bL _ fun y hy ↦ he ⟨y e, congrFun hy e⟩
  · intro h
    rw [← (b.tensorProduct (Basis.piTensorProduct bL)).linearCombination_repr Ψ,
      Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun ⟨m, k⟩ hk ↦ Submodule.smul_mem _ _ ?_
    choose r hr using h m k (Finsupp.mem_support_iff.mp hk)
    refine ⟨b m ⊗ₜ[ℂ] Pi.single r 1, ?_⟩
    rw [LinearMap.lTensor_tmul, configEmb_single, Module.Basis.tensorProduct_apply',
      Basis.piTensorProduct_apply]
    simp only [hr]

end Inner

end Basis

end Config

/-! ### The Wilson lines on the links -/

section LinkLine

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E}
  {ML : E → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))

/-- **The Wilson line as a matrix of operators on the links alone.** -/
def linkLine : ∀ {x y : V}, Λ.Path x y → Matrix n n (Module.End ℂ (⨂[ℂ] e, ML e))
  | _, _, .nil _ => 1
  | _, _, .forward e p => (siteEnd e).mapMatrix (link e).U * linkLine p
  | _, _, .backward e p => (siteEnd e).mapMatrix (link e).Urev * linkLine p

variable [DecidableEq V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- **The Wilson lines act on the links only**, by an operator that does not depend on the
matter. -/
theorem GaugeSystem.tensor_wilsonLine : ∀ {x y : V} (p : Λ.Path x y),
    (GaugeSystem.tensor Λ link matter).wilsonLine p =
      (Module.End.lTensorAlgHom ℂ (⨂[ℂ] e, ML e) (⨂[ℂ] v, MM v)).mapMatrix (linkLine link p)
  | _, _, .nil _ => by rw [wilsonLine_nil, linkLine, map_one]
  | _, _, .forward e p => by
    rw [wilsonLine_forward, linkLine, map_mul, tensor_wilsonLine p]
    rfl
  | _, _, .backward e p => by
    rw [wilsonLine_backward, linkLine, map_mul, tensor_wilsonLine p]
    rfl

theorem GaugeSystem.tensor_wilsonLoop {x : V} (p : Λ.Path x x) :
    (GaugeSystem.tensor Λ link matter).wilsonLoop p =
      (linkLine link p).trace.lTensor (⨂[ℂ] v, MM v) := by
  rw [wilsonLoop, tensor_wilsonLine]
  exact (AddMonoidHom.map_trace
    (Module.End.lTensorAlgHom ℂ (⨂[ℂ] e, ML e) (⨂[ℂ] v, MM v)).toAddMonoidHom _).symm

variable [Fintype V] [Fintype E]

/-- **A gauge transformation is the product of its action on the matter and on the links.** -/
theorem GaugeSystem.tensor_gauge_eq_map (g : V → G) :
    ((GaugeSystem.tensor Λ link matter).gauge g : Module.End ℂ _) = TensorProduct.map
      (PiTensorProduct.map fun v ↦ ((matter v).charge (g v) : Module.End ℂ (MM v)))
      (PiTensorProduct.map fun e ↦
        ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e))) := by
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun m ↦
    PiTensorProduct.ext (MultilinearMap.ext fun l ↦ ?_)))
  refine (GaugeSystem.tensor_gauge_tprod Λ link matter g m l).trans ?_
  simp

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- The Wilson loops on the links are gauge invariant. -/
theorem map_leftRight_comp_trace_linkLine [Finite V] [Finite E] (g : V → G) {x : V}
    (p : Λ.Path x x) :
    (PiTensorProduct.map fun e ↦
        ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e))) ∘ₗ
        (linkLine link p).trace =
      (linkLine link p).trace ∘ₗ PiTensorProduct.map fun e ↦
        ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e)) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  let matter : ∀ _ : V, Matter D (Module.End ℂ (Unit →₀ ℂ)) := fun _ ↦ Matter.trivial D _
  have h := (GaugeSystem.tensor Λ link matter).conj_gauge_wilsonLoop g p
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul, GaugeSystem.tensor_wilsonLoop,
    GaugeSystem.tensor_gauge_eq_map] at h
  have h0 : (basisVec ℂ (fun _ : V ↦ ()) : ⨂[ℂ] _ : V, (Unit →₀ ℂ)) ≠ 0 := by
    rw [← basisVecBasis_apply]
    exact Module.Basis.ne_zero _ _
  refine LinearMap.ext fun w ↦ tmul_right_injective_of_ne_zero h0 ?_
  have h' := LinearMap.congr_fun h (basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ] w)
  have h1 : (PiTensorProduct.map fun v ↦ ((matter v).charge (g v) :
      Module.End ℂ (Unit →₀ ℂ))) (basisVec ℂ fun _ : V ↦ ()) = basisVec ℂ fun _ : V ↦ () := by
    rw [basisVec, PiTensorProduct.map_tprod]
    rfl
  simpa [Module.End.mul_apply, h1] using h'

section Physical

variable {X : E → Type*} [∀ e, Fintype (X e)] {s : ∀ e, X e → ML e}
  {w : (V → G) → ∀ e, Matrix (X e) (X e) ℂ}
  (hw : ∀ g e a, ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e)) (s e a) =
    ∑ b, w g e b a • s e b)

include hw

/-- **A gauge transformation acts by a matrix on the configurations.** -/
theorem GaugeSystem.gauge_lTensor_configEmb (g : V → G)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config X → ℂ)) :
    ((GaugeSystem.tensor Λ link matter).gauge g : Module.End ℂ _)
        ((configEmb s).lTensor (⨂[ℂ] v, MM v) Φ) =
      (configEmb s).lTensor (⨂[ℂ] v, MM v) (TensorProduct.map
        (PiTensorProduct.map fun v ↦ ((matter v).charge (g v) : Module.End ℂ (MM v)))
        (Matrix.piKronecker (w g)).mulVecLin Φ) := by
  rw [tensor_gauge_eq_map]
  induction Φ using TensorProduct.inductionOn with
  | tmul m f =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, map_configEmb (hw g),
      Matrix.mulVecLin_apply]
  | add Φ Φ' h h' => simp only [map_add, h, h']

variable (hs : Function.Injective (configEmb s))

include hs

/-- **A matrix that commutes with the gauge transformations of the links preserves gauge
invariance.** -/
theorem GaugeSystem.mem_physical_of_commute {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ g, Commute (Matrix.piKronecker (w g)) A) {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config X → ℂ)}
    (hΦ : (configEmb s).lTensor (⨂[ℂ] v, MM v) Φ ∈ (GaugeSystem.tensor Λ link matter).physical) :
    (configEmb s).lTensor (⨂[ℂ] v, MM v) (A.mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) ∈
      (GaugeSystem.tensor Λ link matter).physical := by
  rw [mem_physical_iff] at hΦ ⊢
  intro g
  have h := hΦ g
  rw [gauge_lTensor_configEmb link matter hw] at h ⊢
  have h' := lTensor_injective_of_injective hs h
  congr 1
  conv_rhs => rw [← h']
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_mul, (hA g).eq]

end Physical

omit [DecidableEq V] [Fintype V] in
/-- **The compression of a Wilson loop commutes with the gauge transformations of the links**, if
these do not mix the selected basis states with the others. -/
theorem commute_piKronecker_of_configCoord [Finite V] {X : E → Type*} [∀ e, Fintype (X e)]
    {κL : E → Type*} (bL : ∀ e, Module.Basis (κL e) ℂ (ML e)) {t : ∀ e, X e → κL e}
    (ht : ∀ e, Function.Injective (t e)) (g : V → G) {w : ∀ e, Matrix (X e) (X e) ℂ}
    (hw : ∀ e a, ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e))
      (bL e (t e a)) = ∑ b, w e b a • bL e (t e b))
    (hw' : ∀ e, ∀ k ∉ Set.range (t e), ∀ b, (bL e).repr (((link e).leftRight
      (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e)) (bL e k)) (t e b) = 0)
    {x : V} (p : Λ.Path x x) {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ f, configCoord bL t ((linkLine link p).trace
      (configEmb (fun e a ↦ bL e (t e a)) f)) = A *ᵥ f) :
    Commute (Matrix.piKronecker w) A := by
  classical
  have h := map_leftRight_comp_trace_linkLine link g p
  refine Matrix.ext_of_mulVec_single fun y ↦ ?_
  have h' := congrArg (configCoord bL t) (LinearMap.congr_fun h
    (configEmb (fun e a ↦ bL e (t e a)) (Pi.single y 1)))
  simp only [LinearMap.comp_apply] at h'
  rwa [configCoord_map bL ht (fun e a b ↦ ?_) hw', hA, map_configEmb hw, hA, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at h'
  rw [hw]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, (ht e).eq_iff, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]


end LinkLine

end LGT

end
