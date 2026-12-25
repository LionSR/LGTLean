/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.SU2Lattice.LinkBound
import LGTLean.Models.SU2Lattice.StrongCouplingGap
import LGTLean.Reduction.ProductVacuum.Symmetry
import LGTLean.Rep.ConfigEmbedding

/-!
# Truncated `SU(2)` lattice gauge theory as matrices on the configurations

The states with `j_e ≤ N/2` on every link, with any matter on the vertices, are the image of
`M ⊗ ℂ^Ω`, where `M` is the space of the matter and `Ω` the finite set of the configurations of the
states `|j m n⟩` on the links. On these states the operators of the pure gauge theory act by
matrices on `ℂ^Ω`:

* the Wilson loop of `p` by `LGT.SU2Lattice.Untruncated.truncatedLoop`, whose adjoint is the matrix
  of the reversed loop (`LGT.SU2Lattice.Untruncated.conjTranspose_loopMatrix`);
* the electric energy by a diagonal matrix;
* a gauge transformation by a product over the links of matrices that preserve the spin
  (`LGT.SU2Lattice.Untruncated.gaugeMatrix`), tensored with its action on the matter. These
  product matrices fix the configuration without flux and commute with the matrices of the Wilson
  loops.

Source of the Hilbert space and of the link variables: arXiv:1503.02312v2, lines 921–960 and
2226–2284. The passage to matrices is ours.

## Main definitions

* `LGT.SU2Lattice.Untruncated.truncatedStates` — the states with `j_e ≤ N/2` on every link.
* `LGT.SU2Lattice.Untruncated.gaugeMatrix` — a gauge transformation on the states of a link.
* `LGT.SU2Lattice.Untruncated.zeroFlux` — the configuration without flux.
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} (Λ : Lattice V E)

/-! ### The truncated states -/

section States

variable [Finite V] [Fintype E] [DecidableEq E]

variable (E) in
/-- The state of a function on the configurations `|j m n⟩`, `j ≤ N/2`, of the links. -/
abbrev configState (N : ℕ) : (Config (fun _ : E ↦ TruncatedLabel N) → ℂ) →ₗ[ℂ]
    ⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1) :=
  configEmb fun (_ : E) (a : TruncatedLabel N) ↦ linkBasis a.toLabel

theorem configState_injective (N : ℕ) : Function.Injective (configState E N) :=
  configEmb_injective (fun _ : E ↦ linkBasis) fun _ ↦ TruncatedLabel.toLabel_injective

section Matter

variable (MM : V → Type*) [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

variable (E) in
/-- **The truncated states**: the states of the theory with matter `MM` on the vertices that are
combinations of the configurations `|j m n⟩` of the links with `j_e ≤ N/2`. -/
def truncatedStates (N : ℕ) : Submodule ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :=
  LinearMap.range ((configState E N).lTensor (⨂[ℂ] v, MM v))

variable {MM} {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- The coefficients of a truncated state. -/
theorem repr_lTensor_configState {N : ℕ}
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) (m : ∀ v, κM v)
    (y : Config fun _ : E ↦ TruncatedLabel N) :
    (productBasis bM fun _ : E ↦ linkBasis).repr
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) (m, fun e ↦ (y e).toLabel) =
      matterComponent ((Basis.piTensorProduct bM).coord m) Φ y := by
  rw [productBasis, repr_matterComponent, matterComponent_lTensor]
  exact repr_configEmb (fun _ : E ↦ linkBasis) (fun _ ↦ TruncatedLabel.toLabel_injective) _ y

/-- **The truncated states are those whose components have `j_e ≤ N/2` on every link.** -/
theorem mem_truncatedStates_iff {N : ℕ}
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))} :
    Ψ ∈ truncatedStates E MM N ↔
      ∀ m k, (productBasis bM fun _ : E ↦ linkBasis).repr Ψ (m, k) ≠ 0 → ∀ e, (k e).1 ≤ N := by
  constructor
  · rintro ⟨Φ, rfl⟩ m k h e
    by_contra he
    refine h ?_
    rw [productBasis, repr_matterComponent, matterComponent_lTensor]
    exact repr_configEmb_eq_zero (fun _ : E ↦ linkBasis) _ fun y hy ↦
      he (TruncatedLabel.exists_toLabel_eq_iff.mp ⟨y e, congrFun hy e⟩)
  · intro h
    rw [← (productBasis bM fun _ : E ↦ linkBasis).linearCombination_repr Ψ,
      Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun ⟨m, k⟩ hk ↦ Submodule.smul_mem _ _ ?_
    choose r hr using fun e ↦
      TruncatedLabel.exists_toLabel_eq_iff.mpr (h m k (Finsupp.mem_support_iff.mp hk) e)
    refine ⟨PiTensorProduct.tprod ℂ (fun v ↦ bM v (m v)) ⊗ₜ[ℂ] Pi.single r 1, ?_⟩
    rw [LinearMap.lTensor_tmul, configState, configEmb_single, productBasis_apply]
    simp only [hr]

/-! ### The operators of the links -/

variable [DecidableEq V]

variable (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

section Loops

variable {V : Type*} (Λ : Lattice V E) [Fintype V] [DecidableEq V] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- The Wilson loop on the links alone acts on the truncated configurations by its matrix. -/
theorem trace_linkLine_configState (N : ℕ) {x : V} (p : Λ.Path x x)
    (f : Config (fun _ : E ↦ TruncatedLabel N) → ℂ) :
    (linkLine (fun _ ↦ (truncatedCoupling D hD N).gaugeLink) p).trace (configState E N f) =
      configState E N (truncatedLoop D hD Λ N p *ᵥ f) := by
  refine apply_configEmb (fun y ↦ ?_) f
  let m₀ : ⨂[ℂ] _ : V, (Unit →₀ ℂ) :=
    PiTensorProduct.tprod ℂ fun _ ↦ Finsupp.basisSingleOne (R := ℂ) (ι := Unit) ()
  have h0 : m₀ ≠ 0 := by
    have h1 : m₀ = Basis.piTensorProduct (fun _ : V ↦ Finsupp.basisSingleOne (R := ℂ) (ι := Unit))
        fun _ ↦ () := (Basis.piTensorProduct_apply _ _).symm
    rw [h1]
    exact Module.Basis.ne_zero _ _
  have hb : ∀ z : Config fun _ : E ↦ TruncatedLabel N, pureBasis V E (truncatedIndex V z) =
      m₀ ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun e ↦ linkBasis (z e).toLabel := fun z ↦
    productBasis_apply _ _ _
  have h := wilsonLoop_pureBasis_truncatedIndex D hD Λ N p y
  rw [RepBasis.pureSystem, RepBasis.matterSystem, GaugeSystem.tensor_wilsonLoop] at h
  simp only [hb] at h
  refine tmul_right_injective_of_ne_zero h0 ?_
  rw [TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_smul]
  exact h

/-- **The compression of a Wilson loop on the links alone** to the truncated configurations, for any
coupling of the links. -/
theorem configCoord_trace_linkLine
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (N : ℕ) {x : V}
    (p : Λ.Path x x) (f : Config (fun _ : E ↦ TruncatedLabel N) → ℂ) :
    configCoord (fun _ : E ↦ linkBasis) (fun _ ↦ TruncatedLabel.toLabel)
        ((linkLine (fun _ ↦ C.gaugeLink) p).trace (configState E N f)) =
      loopMatrix D Λ C N p *ᵥ f := by
  have h : configCoord (fun _ : E ↦ linkBasis) (fun _ ↦ TruncatedLabel.toLabel) ∘ₗ
      (linkLine (fun _ ↦ C.gaugeLink) p).trace ∘ₗ configState E N =
        (loopMatrix D Λ C N p).mulVecLin := by
    refine LinearMap.pi_ext' fun y ↦ LinearMap.ext_ring (funext fun z ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_single_one, Matrix.col_apply, configState, configEmb_single, loopMatrix,
      Matrix.of_apply, RepBasis.pureSystem, RepBasis.matterSystem,
      GaugeSystem.tensor_wilsonLoop, pureBasis, productBasis_apply, LinearMap.lTensor_tmul,
      configCoord_apply, productBasis]
    refine Eq.symm ((repr_matterComponent _ _ _ _ _).trans ?_)
    rw [matterComponent_tmul, ← Basis.piTensorProduct_apply]
    simp [truncatedIndex]
  exact LinearMap.congr_fun h f

/-- **The compression of a Wilson loop** to the truncated states, for any coupling of the links and
any matter. -/
theorem configCoord_wilsonLoop_lTensor_configState
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (N : ℕ) {x : V}
    (p : Λ.Path x x) (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    (configCoord (fun _ : E ↦ linkBasis) fun _ ↦ TruncatedLabel.toLabel).lTensor (⨂[ℂ] v, MM v)
        ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLoop p
          ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ)) =
      (loopMatrix D Λ C N p).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ := by
  rw [GaugeSystem.tensor_wilsonLoop, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  congr 2
  exact LinearMap.ext fun f ↦ configCoord_trace_linkLine D Λ C N p f

/-- **A Wilson loop acts on the truncated states by its matrix**, for any matter. -/
theorem wilsonLoop_lTensor_configState (N : ℕ) {x : V} (p : Λ.Path x x)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    (GaugeSystem.tensor Λ (fun _ ↦ (truncatedCoupling D hD N).gaugeLink) matter).wilsonLoop p
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) =
      (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((truncatedLoop D hD Λ N p).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) := by
  rw [GaugeSystem.tensor_wilsonLoop, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  congr 2
  exact LinearMap.ext fun f ↦ trace_linkLine_configState D hD Λ N p f

end Loops

omit [Finite V] in
/-- **The electric energy acts on the truncated states by a diagonal matrix.** -/
theorem electric_lTensor_configState (N : ℕ) (f : ℕ → ℂ)
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric (fun _ ↦ RepBasis.electric f)
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) =
      (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((Matrix.diagonal fun y : Config (fun _ : E ↦ TruncatedLabel N) ↦
          ∑ e, f (y e).1).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) := by
  have h1 : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric
      (fun _ ↦ RepBasis.electric f) =
      (∑ e : E, siteEnd e (RepBasis.electric f)).lTensor (⨂[ℂ] v, MM v) := by
    exact (map_sum (LinearMap.lTensorHom (R := ℂ) (⨂[ℂ] v, MM v)) _ _).symm
  rw [h1, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  congr 2
  refine LinearMap.ext fun φ ↦ apply_configEmb
    (T := ∑ e : E, siteEnd e (RepBasis.electric f)) (fun y ↦ ?_) φ
  rw [Finset.sum_eq_single y (fun z _ hz ↦ by rw [Matrix.diagonal_apply_ne _ hz, zero_smul])
    (by simp), Matrix.diagonal_apply_eq, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h2 : RepBasis.electric f (linkBasis (y e).toLabel) =
      f (y e).1 • linkBasis (y e).toLabel := by
    rw [linkBasis_apply, RepBasis.electric_single, DFinsupp.single_smul]
    rfl
  rw [siteEnd_tprod, h2, MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_eq_self]

end Matter

end States

/-! ### Gauge transformations -/

/-- The left and right translations of a link do not mix the spins. -/
theorem repr_leftRight_linkBasis_of_ne
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (g h : G)
    {k r : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)} (hkr : r.1 ≠ k.1) :
    linkBasis.repr ((C.gaugeLink.leftRight (g, h) :
      Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis k)) r = 0 := by
  obtain ⟨K, r⟩ := r
  have h1 : (C.gaugeLink.leftRight (g, h) :
      Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis k) =
      RepBasis.leftHom (irrep D) g (RepBasis.rightHom (irrep D) h (linkBasis k)) := rfl
  rw [h1, linkBasis_apply, RepBasis.rightHom_single, RepBasis.leftHom_single,
    linkBasis_repr_apply, DFinsupp.single_eq_of_ne hkr, toOrthonormal_zero, Matrix.zero_apply]

/-- The left and right translations of a link fix the state of spin zero. -/
theorem leftRight_linkBasis_zero
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (g h : G)
    (a : Fin (0 + 1) × Fin (0 + 1)) :
    (C.gaugeLink.leftRight (g, h) :
      Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis ⟨0, a⟩) =
      linkBasis ⟨0, a⟩ := by
  have h1 : (C.gaugeLink.leftRight (g, h) :
      Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis ⟨0, a⟩) =
      RepBasis.leftHom (irrep D) g (RepBasis.rightHom (irrep D) h (linkBasis ⟨0, a⟩)) := rfl
  rw [h1, linkBasis_apply, RepBasis.rightHom_single, RepBasis.leftHom_single, irrep_apply,
    irrep_apply, rep_zero, rep_zero]
  simp

/-- **A gauge transformation on the states `|j m n⟩` of the links with `j ≤ N/2`**: the matrix of
the left translation by `g(src e)` and the right translation by `g(dst e)`. -/
def gaugeMatrix (N : ℕ) (g : V → G) (e : E) : Matrix (TruncatedLabel N) (TruncatedLabel N) ℂ :=
  Matrix.of fun b a ↦ linkBasis.repr (((truncatedCoupling D hD N).gaugeLink.leftRight
    (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))
      (linkBasis a.toLabel)) b.toLabel

theorem leftRight_linkBasis (N : ℕ) (g : V → G) (e : E) (a : TruncatedLabel N) :
    ((truncatedCoupling D hD N).gaugeLink.leftRight (g (Λ.src e), g (Λ.dst e)) :
        Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis a.toLabel) =
      ∑ b, gaugeMatrix D hD Λ N g e b a • linkBasis b.toLabel := by
  refine linkBasis.ext_elem fun r ↦ ?_
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hr : r.1 ≤ N
  · obtain ⟨b, rfl⟩ := TruncatedLabel.exists_toLabel_eq_iff.mpr hr
    simp only [TruncatedLabel.toLabel_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rfl
  · rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦
      hr (TruncatedLabel.exists_toLabel_eq_iff.mp ⟨b, h⟩)]
    refine repr_leftRight_linkBasis_of_ne D _ _ _ fun h ↦ hr ?_
    rw [h]
    exact TruncatedLabel.exists_toLabel_eq_iff.mp ⟨a, rfl⟩

/-- A gauge transformation does not mix the spins of a link. -/
theorem fst_eq_of_gaugeMatrix_ne_zero {N : ℕ} {g : V → G} {e : E} {b a : TruncatedLabel N}
    (h : gaugeMatrix D hD Λ N g e b a ≠ 0) : b.1 = a.1 := by
  by_contra hne
  exact h (repr_leftRight_linkBasis_of_ne D _ _ _ fun h' ↦ hne (Fin.ext h'))

variable (E) in
/-- The configuration without flux: spin zero on every link. -/
def zeroFlux (N : ℕ) : Config fun _ : E ↦ TruncatedLabel N :=
  fun _ ↦ ⟨0, 0, 0⟩

theorem eq_zeroFlux_iff {N : ℕ} {e : E} {a : TruncatedLabel N} :
    a = zeroFlux E N e ↔ a.toLabel.1 = 0 := by
  constructor
  · rintro rfl
    rfl
  · obtain ⟨⟨K, hK⟩, a, b⟩ := a
    intro h
    obtain rfl : K = 0 := h
    have h1 : ∀ c : Fin (0 + 1), c = 0 := fun c ↦ Subsingleton.elim (α := Fin 1) _ _
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (h1 a) (h1 b)))

/-- **Gauge transformations fix the configuration without flux.** -/
theorem fixesVacuum_gaugeMatrix (N : ℕ) (g : V → G) :
    ProductVacuum.FixesVacuum (zeroFlux E N) (gaugeMatrix D hD Λ N g) where
  apply_right e a := by
    have h : linkBasis.repr (((truncatedCoupling D hD N).gaugeLink.leftRight
        (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))
          (linkBasis (zeroFlux E N e).toLabel)) a.toLabel =
        linkBasis.repr (linkBasis (zeroFlux E N e).toLabel) a.toLabel :=
      congrArg (fun Ψ ↦ linkBasis.repr Ψ a.toLabel) (leftRight_linkBasis_zero D _ _ _ (0, 0))
    refine h.trans ?_
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr ((TruncatedLabel.toLabel_injective.eq_iff).trans eq_comm) rfl rfl
  apply_left e a := by
    split_ifs with h
    · subst h
      have h' : linkBasis.repr (((truncatedCoupling D hD N).gaugeLink.leftRight
          (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))
            (linkBasis (zeroFlux E N e).toLabel)) (zeroFlux E N e).toLabel =
          linkBasis.repr (linkBasis (zeroFlux E N e).toLabel) (zeroFlux E N e).toLabel :=
        congrArg (fun Ψ ↦ linkBasis.repr Ψ _) (leftRight_linkBasis_zero D _ _ _ (0, 0))
      refine h'.trans ?_
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    · by_contra hne
      refine h (eq_zeroFlux_iff.mpr ?_)
      exact (congrArg Fin.val (fst_eq_of_gaugeMatrix_ne_zero D hD Λ hne)).symm

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The matrices of the Wilson loops are gauge invariant**, for any coupling of the links. -/
theorem commute_gaugeMatrix_loopMatrix
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D) (N : ℕ) (g : V → G) {x : V}
    (p : Λ.Path x x) :
    Commute (Matrix.piKronecker (gaugeMatrix D hD Λ N g)) (loopMatrix D Λ C N p) :=
  commute_piKronecker_of_configCoord (fun _ ↦ C.gaugeLink) (fun _ ↦ linkBasis)
    (fun _ ↦ TruncatedLabel.toLabel_injective) g (leftRight_linkBasis D hD Λ N g)
    (fun _ _ hk b ↦ repr_leftRight_linkBasis_of_ne D C _ _ fun h ↦
      hk (TruncatedLabel.exists_toLabel_eq_iff.mpr
        (h ▸ TruncatedLabel.exists_toLabel_eq_iff.mp ⟨b, rfl⟩)))
    p (configCoord_trace_linkLine D Λ C N p)

/-! ### Hermiticity -/

/-- The reverse of the link variable is its adjoint: `U'_{mm'} = (U_{m'm})†`. -/
theorem isAdjoint_normCoupling_U (m m' : Fin 2) :
    IsAdjoint linkBasis ((normCoupling D hD).U m m') ((normCoupling D hD).Urev m' m) :=
  IsAdjoint.symm fun Ψ Φ ↦ by
    rw [← linkInnerHom_eq_basisInner, ← linkInnerHom_eq_basisInner, linkInnerHom_Urev]

/-- The reverse of the truncated link variable is its adjoint: `U'_{mm'} = (U_{m'm})†`. -/
theorem isAdjoint_truncatedCoupling_U (N : ℕ) (m m' : Fin 2) :
    IsAdjoint linkBasis ((truncatedCoupling D hD N).U m m')
      ((truncatedCoupling D hD N).Urev m' m) := by
  have h := isAdjoint_normCoupling_U D hD m m'
  rw [isAdjoint_iff] at h ⊢
  intro k r
  rw [repr_truncatedCoupling_U, repr_truncatedCoupling_Urev, apply_ite star, star_zero, h]
  exact if_congr and_comm rfl rfl

/-- **The matrix of the Wilson loop of the reversed path is the adjoint matrix**, if the reverse
link variables are the adjoints of the link variables. -/
theorem conjTranspose_loopMatrix
    {C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D}
    (hC : ∀ m m', IsAdjoint linkBasis (C.U m m') (C.Urev m' m)) (N : ℕ) {x : V}
    (p : Λ.Path x x) : (loopMatrix D Λ C N p)ᴴ = loopMatrix D Λ C N p.reverse := by
  have h := isAdjoint_iff.mp (GaugeSystem.isAdjoint_wilsonLoop (Λ := Λ)
    (bM := fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) (bL := fun _ : E ↦ linkBasis)
    (link := fun _ ↦ C.gaugeLink) (matter := fun _ ↦ Matter.trivial D _)
    (fun _ a b ↦ hC a b) (fun _ a b ↦ (hC b a).symm) p)
  ext z y
  exact h (truncatedIndex V z) (truncatedIndex V y)

end Untruncated

end SU2Lattice

end LGT

end
