/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.BackgroundExpansion
import LGTLean.Realization.FermionFockInner
import LGTLean.States.PEPS.Fermionic.Defs
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Gauged fermionic projected entangled pair states

The gauged state of Zohar and Cirac for a finite gauge group `G`:

`|Ψ⟩ = |G|^{|E|/2} ∏_e ω(e) ∏_e 𝒰(e) ∏_x A(x) |Ω⟩ ⊗ |000⟩`,

where `𝒰(e) = Σ_g 𝒰_g(e) ⊗ |g⟩⟨g|` entangles the virtual modes at the source of `e` with the
gauge field on `e`, and `|000⟩` is the trivial representation `|G|^{-1/2} Σ_g |g⟩` on every link.
This file proves

* `|Ψ⟩ = Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩`, with the states `|ψ(𝒢)⟩` in a background field of
  `LGTLean.States.PEPS.Fermionic.Defs`;
* `|Ψ⟩` is gauge invariant: it lies in the gauge-invariant subspace
  (`LGT.GaugeSystem.physical`) of the library's gauge system with group-element links and the
  fermions of the vertices as matter;
* `𝒰(e)` rotates the virtual creation operators at the source of `e` by the matrix of the gauge
  field;
* `⟨W(C)⟩ = Σ_𝒢 tr D(hol_C 𝒢) p(𝒢)` for a Wilson loop, with
  `p(𝒢) = ⟨ψ(𝒢)|ψ(𝒢)⟩ / Σ_𝒢' ⟨ψ(𝒢')|ψ(𝒢')⟩ ≥ 0` and `Σ_𝒢 p(𝒢) = 1`, and the corresponding
  averages for the meson and electric observables.

**The matter algebra of a vertex.** Fermion operators of different vertices anticommute, so the
local observables of a vertex are the even operators of its physical modes, and these are the
matter algebra of the gauge system. The gauge action is `Λ(D_x(g))`, which is even. The
multiplets `ψ`, `ψ†` of `LGT.Matter`, which would be odd, are set to zero; they enter only the
hopping terms of a Hamiltonian, not the gauge transformations. The operators `ψ†_a(x)`, `ψ_b(y)`
act on the Fock space, and a meson `ψ†_a(x) U_{ab} ψ_b(y)` is built from their products in
`LGT.FermionicPEPS.stateExpect_meson`.

The inner product is that of an arbitrary basis `b` of the Fock space declared orthonormal; the
occupation basis (`LGT.FermionFock.basis`) is the source's, and needs an ordering of the modes.

**Scope restriction (finite gauge group and finite lattice):** the source also allows a compact
Lie group, with an integral over `𝒢`; see `docs/paper-gaps/zc17_gauged_fermionic_peps.tex`.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`: `gaugedstate`, `psiG` (lines 159–182), the
expectation values (lines 184–206), appendix `appb` (lines 353–371), appendix `appc`
(lines 407–416) and appendix `appe` (lines 525–587); Zohar, Wahl, Burrello and Cirac,
arXiv:1607.08115, `SU2PEPS.tex`, `gauging1`, `GFS` (lines 886–907).

## Main definitions

* `LGT.FermionicPEPS.vertexMatter` — the matter of a vertex; `LGT.FermionicPEPS.system` — the
  gauge system.
* `LGT.FermionicPEPS.entangler` — the operator `𝒰(e)`.
* `LGT.FermionicPEPS.gaugedState` — the gauged state `|Ψ⟩`.

## Main results

* `LGT.FermionicPEPS.gaugedState_eq_configState` — the expansion `psibig`.
* `LGT.FermionicPEPS.gaugedState_mem_physical` — **gauge invariance**.
* `LGT.FermionicPEPS.entangler_mul_cdag` — the rotation of the virtual creation operators.
* `LGT.FermionicPEPS.configProb_gaugeAct` — `p(𝒢)` is gauge invariant.
* `LGT.FermionicPEPS.stateExpect_wilsonLoop`, `LGT.FermionicPEPS.stateExpect_meson`,
  `LGT.FermionicPEPS.stateExpect_electric`.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

open FermionFock GroupElement

/-- Matter with a gauge action and no multiplets. With the trivial action this is
`LGT.Matter.trivial`. -/
def Matter.ofCharge {𝕜 G n A : Type*} [CommRing 𝕜] [Group G] [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n 𝕜) [Ring A] [Algebra 𝕜 A] (θ : G →* Aˣ) : Matter D A where
  charge := θ
  ψ := 0
  ψdag := 0
  charge_ψdag g := by
    ext a
    simp
  charge_ψ g := by
    ext a
    simp

namespace FermionicPEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {m : Type*} [Fintype m] [DecidableEq m] (D : G →* Matrix m m ℂ)
  (Λ : Lattice V E) (Dm : ∀ x, G →* Matrix (n x) (n x) ℂ)

/-! ### The gauge system -/

variable (n r s) in
/-- The observables of the vertex `x`: the even operators of its physical modes. -/
abbrev vertexAlgebra (x : V) : Subalgebra ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  evenModeAlgebra (physicalModes (n := n) (r := r) (s := s) x)

theorem matterAct_mulSingle_mem (x : V) (g : G) :
    matterAct (r := r) (s := s) Dm (Pi.mulSingle x g) ∈ vertexAlgebra n r s x := by
  refine secondQ_mem_evenModeAlgebra (isOneOn_localMatrix (fun y i h ↦ ?_) (fun _ _ _ ↦ rfl)
    fun _ _ _ ↦ rfl)
  have hy : y ≠ x := by
    rintro rfl
    exact h ⟨i, rfl⟩
  simp [hy]

variable (r s) in
/-- The gauge action `g ↦ Λ(D_x(g))` on the observables of the vertex `x`. -/
def vertexCharge (x : V) : G →* (vertexAlgebra n r s x)ˣ :=
  MonoidHom.toHomUnits
    (((matterAct Dm).comp (MonoidHom.mulSingle (fun _ : V ↦ G) x)).codRestrict
      (evenModeAlgebra (physicalModes x)) fun g ↦ matterAct_mulSingle_mem Dm x g)

variable (r s) in
/-- **The fermions of a vertex as matter**: the even operators of the physical modes with the
gauge action `Λ(D_x(g))`. -/
def vertexMatter (x : V) : Matter D (vertexAlgebra n r s x) :=
  Matter.ofCharge D (vertexCharge r s Dm x)

omit [Fintype V] [Fintype E] [∀ x, Fintype (n x)] [∀ e, Fintype (r e)] [∀ e, Fintype (s e)] in
/-- The observables of different vertices commute. -/
theorem commute_vertexAlgebra ⦃x y : V⦄ (h : x ≠ y) (a : vertexAlgebra n r s x)
    (b : vertexAlgebra n r s y) :
    Commute ((vertexAlgebra n r s x).val a) ((vertexAlgebra n r s y).val b) :=
  commute_of_mem_evenModeAlgebra (disjoint_physicalModes h) a.property
    (mem_evenModeAlgebra_iff.mp b.property).1

variable (r s) in
/-- **The gauge system of the fermions and the gauge field**: links in the group-element basis,
and the fermions of the vertices as matter. The virtual modes are part of the Fock space and
invariant. Source: arXiv:1710.11013, lines 55–94. -/
abbrev system : GaugeSystem Λ D (fun _ : E ↦ Module.End ℂ (G →₀ ℂ)) (fun x ↦ vertexAlgebra n r s x)
    (Module.End ℂ (Fock (Mode n r s) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)))) :=
  backgroundSystem Λ (fun x ↦ (vertexAlgebra n r s x).val) commute_vertexAlgebra
    (vertexMatter r s D Dm)

/-- The matter part of a gauge transformation is the transformation of the physical modes. -/
theorem matterPart_eq_matterAct :
    GaugeSystem.matterPart (fun x ↦ (vertexAlgebra n r s x).val) commute_vertexAlgebra
      (vertexMatter r s D Dm) = matterAct Dm := by
  refine MonoidHom.pi_ext fun x g ↦ ?_
  rw [GaugeSystem.matterPart_mulSingle]
  rfl

/-! ### The gauged state -/

variable {Λ Dm} (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}

/-- The gauging operator of all links is the product of those of the links, in any order. -/
theorem gaugingOps_eq_noncommProd (g : E → G)
    (comm : ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (gaugingOp (n := n) (s := s) Dout e (g e)) (gaugingOp Dout e' (g e'))) :
    Finset.univ.noncommProd (fun e ↦ gaugingOp (n := n) (s := s) Dout e (g e)) comm =
      gaugingOps Dout g := by
  let H : (∀ e, Matrix (r e) (r e) ℂ) →* Module.End ℂ (Fock (Mode n r s)) :=
    modeAct.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))
  have h := Finset.map_noncommProd Finset.univ
    (fun e ↦ Pi.mulSingle (M := fun e ↦ Matrix (r e) (r e) ℂ) e (Dout e (g e)⁻¹))
    (fun e _ e' _ h ↦ Pi.mulSingle_commute h _ _) H
  rw [Finset.noncommProd_mulSingle] at h
  exact h.symm

variable [Fintype G]

/-- **The entangling operator `𝒰(e) = Σ_g 𝒰_g(e) ⊗ |g⟩⟨g|`** of the virtual modes at the source of
`e` and the gauge field on `e`. Source: arXiv:1710.11013, line 163 and lines 356–359. -/
def entangler (e : E) : Module.End ℂ (Fock (Mode n r s) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  ∑ g, TensorProduct.map (gaugingOp Dout e g)
    (siteEnd e (diagEnd ((Set.indicator {g} 1 : G → ℂ))))

theorem entangler_tmul_basisVec (e : E) (φ : Fock (Mode n r s)) (g : E → G) :
    entangler Dout e (φ ⊗ₜ basisVec ℂ g) = gaugingOp Dout e (g e) φ ⊗ₜ basisVec ℂ g := by
  classical
  have h : ∀ a, siteEnd e (diagEnd ((Set.indicator {a} 1 : G → ℂ))) (basisVec ℂ g) =
      (if g e = a then (1 : ℂ) else 0) • basisVec ℂ g := fun a ↦ by
    rw [siteEnd_basisVec e _ g (g e) (if g e = a then (1 : ℂ) else 0), Function.update_eq_self]
    rw [diagEnd_single, mul_one]
    simp [Set.indicator_apply]
  simp only [entangler, LinearMap.sum_apply, TensorProduct.map_tmul, h, ite_smul,
    one_smul, zero_smul]
  rw [Finset.sum_eq_single (g e)]
  · rw [ite_eq_left rfl]
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha), TensorProduct.tmul_zero]
  · simp

omit [Group G] [Fintype E] [DecidableEq E] [Fintype G] in
/-- Two operators on the fermions and the gauge field that agree on all `φ ⊗ |𝒢⟩` are equal. -/
theorem ext_tmul_basisVec [Finite E] [Finite G] {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {X Y : M ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)) →ₗ[ℂ] N}
    (h : ∀ φ g, X (φ ⊗ₜ basisVec ℂ g) = Y (φ ⊗ₜ basisVec ℂ g)) : X = Y := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite G
  refine LinearMap.ext fun Ψ ↦ ?_
  obtain ⟨ψ, rfl, -⟩ := existsUnique_configState Ψ
  simp only [configState_def, map_sum, h]

theorem commute_entangler {e e' : E} (h : e ≠ e') :
    Commute (entangler (n := n) (s := s) Dout e) (entangler Dout e') := by
  refine ext_tmul_basisVec fun φ g ↦ ?_
  have hc : Commute (gaugingOp (n := n) (s := s) Dout e (g e)) (gaugingOp Dout e' (g e')) := by
    refine Commute.map (f := modeAct) ?_
    exact Prod.commute_iff.mpr ⟨Commute.one_left _,
      Prod.commute_iff.mpr ⟨Pi.mulSingle_commute h _ _, Commute.one_left _⟩⟩
  simp only [mul_apply_eq_comp, entangler_tmul_basisVec]
  rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp]

/-- The product of the entangling operators of all links. -/
def entanglers : Module.End ℂ (Fock (Mode n r s) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  Finset.univ.noncommProd (entangler Dout) fun _ _ _ _ h ↦ commute_entangler Dout h

theorem entanglers_tmul_basisVec (φ : Fock (Mode n r s)) (g : E → G) :
    entanglers Dout (φ ⊗ₜ basisVec ℂ g) = gaugingOps Dout g φ ⊗ₜ basisVec ℂ g := by
  have hc : ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (gaugingOp (n := n) (s := s) Dout e (g e)) (gaugingOp Dout e' (g e')) :=
    fun e _ e' _ h ↦ Commute.map (f := modeAct) (Prod.commute_iff.mpr ⟨Commute.one_left _,
      Prod.commute_iff.mpr ⟨Pi.mulSingle_commute h _ _, Commute.one_left _⟩⟩)
  rw [← gaugingOps_eq_noncommProd Dout g hc, entanglers]
  have key : ∀ (t : Finset E) (h1 : (t : Set E).Pairwise fun e e' ↦
        Commute (entangler (n := n) (s := s) Dout e) (entangler Dout e'))
      (h2 : (t : Set E).Pairwise fun e e' ↦
        Commute (gaugingOp (n := n) (s := s) Dout e (g e)) (gaugingOp Dout e' (g e'))),
      t.noncommProd (entangler Dout) h1 (φ ⊗ₜ basisVec ℂ g) =
        t.noncommProd (fun e ↦ gaugingOp (n := n) (s := s) Dout e (g e)) h2 φ ⊗ₜ
          basisVec ℂ g := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro h1 h2
      rw [Finset.noncommProd_empty, Finset.noncommProd_empty]
      rfl
    | insert a t ha ih =>
      intro h1 h2
      rw [Finset.noncommProd_insert_of_notMem t a (entangler Dout) h1 ha,
        Finset.noncommProd_insert_of_notMem t a _ h2 ha, mul_apply_eq_comp, ih,
        entangler_tmul_basisVec, mul_apply_eq_comp]
  exact key Finset.univ _ _

/-- **The entangling operator rotates the virtual creation operators at the source of `e`** by the
matrix of the gauge field on `e`:
`𝒰(e) (c†_a ⊗ 1) = (Σ_b c†_b ⊗ Dout_e(g⁻¹)_{ba}) 𝒰(e)`. For the contragredient
`Dout_e(g) = D(g⁻¹)ᵀ` of the even vertices the coefficient is `D(g)_{ab} = U_{ab}`, and for
`Dout_e = D` with `D` unitary, of the odd vertices, it is `Ū_{ab}`. Source: arXiv:1710.11013,
appendix `appb`, lines 367–369; arXiv:1607.08115, `gauging1`. -/
theorem entangler_mul_cdag (e : E) (a : r e) :
    entangler (n := n) (s := s) Dout e *
        TensorProduct.map (cdag (Sum.inr (Sum.inl ⟨e, a⟩))) LinearMap.id =
      (∑ b, TensorProduct.map (cdag (Sum.inr (Sum.inl ⟨e, b⟩)))
        (siteEnd e (diagEnd fun g ↦ Dout e g⁻¹ b a))) * entangler Dout e := by
  refine ext_tmul_basisVec fun φ g ↦ ?_
  have h : ∀ b, siteEnd e (diagEnd fun g ↦ Dout e g⁻¹ b a) (basisVec ℂ g) =
      Dout e (g e)⁻¹ b a • basisVec ℂ g := fun b ↦ by
    rw [siteEnd_basisVec e _ g (g e) (Dout e (g e)⁻¹ b a), Function.update_eq_self]
    rw [diagEnd_single, mul_one]
  have hU : gaugingOp (n := n) (s := s) Dout e (g e) * cdag (Sum.inr (Sum.inl ⟨e, a⟩)) =
      (∑ b, Dout e (g e)⁻¹ b a • cdag (Sum.inr (Sum.inl ⟨e, b⟩))) *
        gaugingOp Dout e (g e) := by
    rw [gaugingOp, modeAct_apply, secondQ_mul_cdag]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
      Fintype.sum_sigma, Finset.sum_eq_zero, zero_add]
    · rw [Finset.sum_eq_single e]
      · simp [localMatrix]
      · intro e' _ he'
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [localMatrix, blockDiagonal'_apply_ne _ _ _ he']
      · simp
    · intro x _
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [localMatrix]
  simp only [mul_apply_eq_comp, TensorProduct.map_tmul, LinearMap.id_apply,
    entangler_tmul_basisVec, LinearMap.sum_apply, h, TensorProduct.tmul_smul]
  rw [← mul_apply_eq_comp, hU, mul_apply_eq_comp, LinearMap.sum_apply,
    TensorProduct.sum_tmul]
  simp only [LinearMap.smul_apply, TensorProduct.smul_tmul']

variable (E G) in
/-- **The trivial representation state `|000⟩` on every link**, `|G|^{-1/2} Σ_g |g⟩`. Source:
arXiv:1710.11013, lines 75 and 172. -/
def trivialLinkState : ⨂[ℂ] _ : E, (G →₀ ℂ) :=
  PiTensorProduct.tprod ℂ fun _ ↦ ((√(Fintype.card G) : ℝ) : ℂ)⁻¹ • ∑ g, Finsupp.single g 1

omit [Group G] in
theorem trivialLinkState_eq :
    trivialLinkState E G =
      (((√(Fintype.card G) : ℝ) : ℂ)⁻¹) ^ Fintype.card E • ∑ g, basisVec ℂ g := by
  classical
  rw [trivialLinkState, MultilinearMap.map_smul_univ, MultilinearMap.map_sum]
  simp [basisVec]

variable {Dout} (T : FermionicPEPS Λ Dm Dout Din)

/-- **The gauged state**
`|Ψ⟩ = |G|^{|E|/2} ∏_e ω(e) ∏_e 𝒰(e) ∏_x A(x) |Ω⟩ ⊗ |000⟩`. Source: arXiv:1710.11013,
`gaugedstate`, lines 164–170, and `GS`, lines 361–365. -/
def gaugedState : Fock (Mode n r s) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)) :=
  ((√(Fintype.card G) : ℝ) : ℂ) ^ Fintype.card E •
    TensorProduct.map T.linkProduct LinearMap.id
      (entanglers Dout (T.vertexProduct 1 ⊗ₜ trivialLinkState E G))

/-- **The gauged state is `Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩`** with the states in a background field. Source:
arXiv:1710.11013, lines 172–178. -/
theorem gaugedState_eq_configState : T.gaugedState = configState ℂ T.backgroundState := by
  have h0 : ((√(Fintype.card G) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg _), Nat.cast_eq_zero]
    exact Fintype.card_ne_zero
  rw [gaugedState, trivialLinkState_eq, TensorProduct.tmul_smul, map_smul, map_smul, smul_smul,
    ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_smul, TensorProduct.tmul_sum, map_sum, map_sum]
  simp only [entanglers_tmul_basisVec, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

/-- **The gauged state is gauge invariant.** Source: arXiv:1710.11013, line 171 and appendix
`appc`, lines 407–416. -/
theorem gaugedState_mem_physical : T.gaugedState ∈ (system r s D Λ Dm).physical := by
  rw [gaugedState_eq_configState]
  refine (configState_mem_physical_iff Λ _ _ _ _).mpr fun k g ↦ ?_
  rw [matterPart_eq_matterAct, T.matterAct_backgroundState]

/-- The state with the virtual modes projected onto their vacuum is gauge invariant. Source:
arXiv:1507.08837, Statement `lemma:local`, lines 1411–1446; arXiv:1607.08115, lines 940–974. -/
theorem configState_projectedState_mem_physical :
    configState ℂ T.projectedState ∈ (system r s D Λ Dm).physical := by
  refine (configState_mem_physical_iff Λ _ _ _ _).mpr fun k g ↦ ?_
  rw [matterPart_eq_matterAct, T.matterAct_projectedState]

/-! ### Expectation values -/

variable {κ : Type*} (b : Module.Basis κ ℂ (Fock (Mode n r s)))

/-- **The probabilities `p(𝒢)` of the gauged state sum to one**, if the state is nonzero; they are
nonnegative by `LGT.GroupElement.configProb_nonneg`. Source: arXiv:1710.11013,
lines 201–206. -/
theorem sum_configProb (hT : T.gaugedState ≠ 0) :
    ∑ g, configProb b T.backgroundState g = 1 :=
  GroupElement.sum_configProb b (T.gaugedState_eq_configState ▸ hT)

omit [Fintype G] in
/-- **The transformation of the physical modes preserves the inner product** for unitary
representations. -/
theorem fockInner_matterAct (hDm : ∀ x g, Dm x g ∈ unitaryGroup (n x) ℂ) (k : V → G)
    (u v : Fock (Mode n r s)) :
    fockInner _ (matterAct (r := r) (s := s) Dm k u) (matterAct Dm k v) = fockInner _ u v := by
  refine fockInner_secondQ_secondQ ?_ u v
  have h : ((localMatrix (n := n) (r := r) (s := s) (fun x ↦ Dm x (k x), 1, 1)))ᴴ =
      localMatrix (fun x ↦ (Dm x (k x))ᴴ, 1, 1) := by
    simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_conjTranspose,
      conjTranspose_zero, blockDiagonal'_conjTranspose, Pi.one_apply, conjTranspose_one]
    rfl
  rw [h, ← map_mul, ← map_one localMatrix]
  congr 1
  refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (mul_one _) (mul_one _))
  exact mem_unitaryGroup_iff'.mp (hDm x (k x))

/-- **The probability `p(𝒢)` is gauge invariant** for unitary representations of the physical
modes: `p(k·𝒢) = p(𝒢)`. The occupation basis is taken for an arbitrary order of the modes. Source:
arXiv:1710.11013, appendix `appc`, lines 388–400 (the states of gauge-equivalent backgrounds are
physically equivalent). -/
theorem configProb_gaugeAct [LinearOrder (Mode n r s)]
    (hDm : ∀ x g, Dm x g ∈ unitaryGroup (n x) ℂ) (k : V → G) (g : E → G) :
    configProb (basis (Mode n r s)) T.backgroundState (GroupElement.gaugeAct (Λ := Λ) k g) =
      configProb (basis (Mode n r s)) T.backgroundState g := by
  rw [configProb, ← T.matterAct_backgroundState, ← fockInner_eq_basisInner,
    fockInner_matterAct hDm, configProb, fockInner_eq_basisInner]

/-- **Every observable diagonal in the group-element basis is an average over `p`**:
`⟨Ψ|X|Ψ⟩ / ⟨Ψ|Ψ⟩ = Σ_𝒢 F(𝒢) p(𝒢)`. Source: arXiv:1710.11013, lines 184–206. -/
theorem stateExpect_of_diagonal
    {X : Module.End ℂ (Fock (Mode n r s) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)))} {F : (E → G) → ℂ}
    (hX : ∀ φ g, X (φ ⊗ₜ basisVec ℂ g) = F g • (φ ⊗ₜ basisVec ℂ g)) :
    stateExpect b X T.gaugedState = ∑ g, F g * (configProb b T.backgroundState g : ℂ) := by
  rw [gaugedState_eq_configState, GroupElement.stateExpect_of_diagonal b hX]

/-- **Wilson loops**: `⟨W(C)⟩ = Σ_𝒢 tr D(hol_C 𝒢) p(𝒢)`. Source: arXiv:1710.11013,
lines 190–204. -/
theorem stateExpect_wilsonLoop {x : V} (p : Λ.Path x x) :
    stateExpect b ((system r s D Λ Dm).wilsonLoop p) T.gaugedState =
      ∑ g, (D (p.holonomy g)).trace * (configProb b T.backgroundState g : ℂ) := by
  rw [gaugedState_eq_configState, GroupElement.stateExpect_wilsonLoop]

/-- **Mesons**: the operator `Σ_{ac} ψ†_{α(a)}(x) W_{ac}(p) ψ_{β(c)}(y)` along a path `p` from `x`
to `y`, for colours `α(a)`, `β(c)` of the physical modes of `x` and `y`, has the expectation value
`Σ_𝒢 Σ_{ac} D_{ac}(hol_p 𝒢) ⟨ψ(𝒢)|ψ†_{α(a)}(x) ψ_{β(c)}(y)|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩ p(𝒢)`. Source:
arXiv:1710.11013, appendix `appe`, lines 531–550. -/
theorem stateExpect_meson {x y : V} (p : Λ.Path x y) (α : m → n x) (β : m → n y) :
    stateExpect b (mesonOp Λ (fun x ↦ (vertexAlgebra n r s x).val) commute_vertexAlgebra
        (vertexMatter r s D Dm) p
        fun a c ↦ cdag (Sum.inl ⟨x, α a⟩ : Mode n r s) *
          FermionFock.c (Sum.inl ⟨y, β c⟩ : Mode n r s)) T.gaugedState =
      ∑ g, (∑ a, ∑ c, D (p.holonomy g) a c *
        (basisInner b (T.backgroundState g)
            (cdag (Sum.inl ⟨x, α a⟩) (FermionFock.c (Sum.inl ⟨y, β c⟩) (T.backgroundState g))) /
          basisInner b (T.backgroundState g) (T.backgroundState g))) *
        (configProb b T.backgroundState g : ℂ) := by
  rw [gaugedState_eq_configState, GroupElement.stateExpect_meson]
  rfl

/-- **Electric observables**: `Σ_h c(h) Θᴸ_h` on the link `e`, in particular every function of the
irreducible representation, has the expectation value
`Σ_𝒢 Σ_h c(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩ p(𝒢)`. Source: arXiv:1710.11013,
appendix `appe`, lines 552–587. -/
theorem stateExpect_electric (e : E) (z : G → ℂ) :
    stateExpect b ((system r s D Λ Dm).linkEmb e (electric ℂ z)) T.gaugedState =
      ∑ g, (∑ h, z h * basisInner b (T.backgroundState (Function.update g e (h * g e)))
          (T.backgroundState g)) /
        basisInner b (T.backgroundState g) (T.backgroundState g) *
          (configProb b T.backgroundState g : ℂ) := by
  rw [gaugedState_eq_configState, GroupElement.stateExpect_electric]

end FermionicPEPS

end LGT

end
