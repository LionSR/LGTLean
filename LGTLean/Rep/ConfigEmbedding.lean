/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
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

omit [DecidableEq V] [Fintype V] in
/-- The matrix of a Wilson loop commutes with the gauge transformations of the links. -/
theorem commute_piKronecker_of_trace_linkLine [Finite V] {x : V} (p : Λ.Path x x)
    {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ f, (linkLine link p).trace (configEmb s f) = configEmb s (A *ᵥ f)) (g : V → G) :
    Commute (Matrix.piKronecker (w g)) A := by
  classical
  have h := map_leftRight_comp_trace_linkLine link g p
  refine Matrix.ext_of_mulVec_single fun y ↦ hs ?_
  have h' := LinearMap.congr_fun h (configEmb s (Pi.single y 1))
  simp only [LinearMap.comp_apply] at h'
  rwa [hA, map_configEmb (hw g), map_configEmb (hw g), hA, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at h'

end Physical

end LinkLine

end LGT

end
