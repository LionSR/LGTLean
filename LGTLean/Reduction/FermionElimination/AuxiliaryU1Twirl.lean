/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.AuxiliaryU1Physical

/-!
# The twirl over the auxiliary `U(1)`, and the image and kernel of the evaluation at `φ = 0`

Zohar and Cirac map a physical state `ψ` of an `SU(N)` theory to the state
`|Ψ⟩ = 𝒩^{-1/2} ∫ 𝒟α e^{-i√(2N) Σ_x (D_0(x) - Q_0(x)) α(x)} |ψ⟩ ⊗ |{φ = 0}⟩` of the theory
enlarged by an auxiliary `U(1)` field (arXiv:1905.00652, `Psi`, lines 782–790): the average over
the auxiliary `U(1)` gauge transformations of `ψ ⊗ |{φ = 0}⟩`. On the finitely supported states
of the enlarged theory the average `Π` over `U(1)^V` is algebraic: a state of definite auxiliary
weight `r`, on which the transformation `(1, a)` acts by `∏_v a_v^{r_v}`, is kept if `r = 0` and
annihilated otherwise, since `∫ dα e^{i r α} = δ_{r, 0}`. This file defines `Π` as this
projection, when the states of the original theory are sums of states of definite auxiliary
charges, and completes the description of the evaluation `ev = ⟨{φ = 0}|`
(`LGT.GaugeSystem.evalPhiZero`) on the physical states begun in `AuxiliaryU1Physical.lean`.

* **The twirl.** Writing a state of the enlarged theory as `χ = Σ_k m_k ⊗ |k⟩` in the flux basis
  of the auxiliary field, `Π χ = Σ_k P_{div k} m_k ⊗ |k⟩`, with `P_q` the projection onto the
  states of auxiliary charges `q`: the component `P_q m_k ⊗ |k⟩` has weight `q - div k`. `Π` is
  the projection onto the states invariant under every `(1, a)`, annihilates the states of
  nonzero weight, and commutes with every operator commuting with the auxiliary transformations,
  in particular with all gauge transformations of `G × U(1)` and with `H_{U(N)}`. It maps the
  states invariant under `G` to physical states, and `ev ∘ Π = ev` on the physical states.
* **The image.** When the states of the original theory are sums of states of definite
  auxiliary charges (for fermions coupled by `θ^{n}`, the occupation number basis), every
  physical state of total charge zero is a sum of physical states of definite charges of total
  charge zero, so `ev` maps the physical states of the enlarged theory onto the physical states
  of total charge zero, on a lattice in which every vertex is joined to a root.
* **The kernel.** On any finite lattice and for any coupling, the physical states in the kernel
  of `ev` are spanned by the states `ψ ⊗ (|k⟩ - |k + flow p⟩)` with `p` a closed path, `ψ`
  physical of auxiliary charges `div k`: the components of a physical state in the kernel cancel
  within each charge, and two fluxes of the same divergence differ by a sum of integer multiples
  of flows of closed paths (`LGT.Lattice.IsDivergenceFree.exists_eq_sum_zsmul_flow`).

So the physical states of total charge zero are the quotient of the physical states of the
enlarged theory by the span of the loop-flux differences, through the linear equivalence
`[χ] ↦ ev χ`; on a forest that span is zero, which is the isomorphism of arXiv:1905.00652,
lines 828–833.

## Main definitions

* `LGT.GaugeSystem.auxChargeSpace` — the states of definite auxiliary charges `q`.
* `LGT.GaugeSystem.auxChargeProj` — the projection onto them along the other charges.
* `LGT.GaugeSystem.auxGauge` — the transformations `(1, a)` acting on `M ⊗ ℱ`.
* `LGT.GaugeSystem.auxTwirl` — the twirl `Π` over the auxiliary `U(1)`.
* `LGT.GaugeSystem.loopFluxDifferences` — the states `ψ ⊗ (|k⟩ - |k + flow p⟩)`.
* `LGT.GaugeSystem.physicalChargeZero` — the physical states of total auxiliary charge zero.
* `LGT.GaugeSystem.evalPhiZeroQuotEquiv`, `LGT.GaugeSystem.evalPhiZeroQuotEquivChargeZero` —
  the physical states modulo the loop-flux differences, identified by `ev` with the image of `ev`
  and with the physical states of total charge zero.
* `LGT.GaugeSystem.evalPhiZeroEquivOfIsForest` — on a tree, `ev` itself as a linear equivalence.

## Main results

* `LGT.GaugeSystem.iSupIndep_auxChargeSpace` — the subspaces of distinct charges are
  independent.
* `LGT.GaugeSystem.auxTwirl_eq_self_iff`, `LGT.GaugeSystem.range_auxTwirl`,
  `LGT.GaugeSystem.auxTwirl_eq_zero_of_mem_sector` — **`Π` is the projection onto the
  weight-zero subspace** of the auxiliary transformations, along the nonzero weights.
* `LGT.GaugeSystem.commute_auxTwirl`, `LGT.GaugeSystem.commute_auxTwirl_gauge`,
  `LGT.GaugeSystem.commute_auxTwirl_fermionicHamiltonian` — `Π` commutes with the operators
  commuting with the auxiliary transformations, with the gauge transformations and with
  `H_{U(N)}`.
* `LGT.GaugeSystem.auxTwirl_mem_physical`, `LGT.GaugeSystem.evalPhiZero_auxTwirl` — `Π` maps the
  states invariant under `G` to physical states, and `ev ∘ Π = ev` on physical states.
* `LGT.GaugeSystem.mem_map_evalPhiZero_physical_iff` — **the image of `ev` is the space of
  physical states of total charge zero**.
* `LGT.GaugeSystem.mem_physical_iff_coeffs` — a state is physical exactly when its components in
  the flux basis are physical with the charges of their fluxes.
* `LGT.GaugeSystem.physical_inf_ker_evalPhiZero` — **the physical states in the kernel of `ev`
  are spanned by the loop-flux differences**.
* `LGT.GaugeSystem.evalPhiZeroQuotEquivChargeZero` — **the quotient isomorphism**: physical
  states modulo the loop-flux differences `≃` physical states of total charge zero.

## Deviations from the source

Recorded in `docs/paper-gaps/zc19_auxiliary_u1_average.tex`.

* **Local fix (normalization `δ(0)`):** as in `AuxiliaryU1.lean`, the state `|Ψ⟩` is not
  finitely supported; the average is the projection `Π` on the finitely supported states, and
  `|Ψ⟩` enters through `ev`.
* The twirl and the image are stated for a system whose states are sums of states of definite
  auxiliary charges (`⨆ q, auxChargeSpace q = ⊤`). The source's matter is fermionic, with the
  charge `θ^{n}` diagonal in the occupation number basis, so its states have this property; the
  hypothesis is needed here because the library's gauge systems act on an arbitrary module, on
  which a homomorphism of `U(1)` need not be diagonalizable. It is proved for the source's
  system, fermion Fock sites with arbitrary links, in `AuxiliaryU1Fock.lean`
  (`LGT.GaugeSystem.iSup_auxChargeSpace_tensor_fock_eq_top`), where the results hold without it.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

open AuxiliaryU1

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] (GS : GaugeSystem Λ D AL AM (Module.End ℂ M))
  (c : ∀ v, (GS.matter v).AuxCharge circleRep) [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- The coefficients `m_k` of a state `Σ_k m_k ⊗ |k⟩` in the flux basis of the auxiliary
field. -/
local notation "coeffs" =>
  TensorProduct.equivFinsuppOfBasisRight (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ)

/-! ### States of definite auxiliary charges -/

/-- **The states of definite auxiliary charges** `q : V → ℤ`, the sector of the character
`a ↦ ∏_v a_v^{q_v}` of the auxiliary charges (`LGT.GaugeSystem.HasAuxCharge`). For fermions
coupled by `θ^{n}` these are the states with `q_v` fermions at `v` (arXiv:1905.00652,
lines 508–513). -/
def auxChargeSpace (q : V → ℤ) : Submodule ℂ M :=
  sector (GS.auxCharges c).toHomUnits (chargeCharUnits q)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem mem_auxChargeSpace_iff {q : V → ℤ} {ψ : M} :
    ψ ∈ GS.auxChargeSpace c q ↔ GS.HasAuxCharge c q ψ :=
  Iff.rfl

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The subspaces of distinct auxiliary charges are independent**: weight vectors of distinct
characters of `U(1)^V`. -/
theorem iSupIndep_auxChargeSpace : iSupIndep (GS.auxChargeSpace c) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s m hm hs q hq ↦ ?_
  have hm' : ∀ q (a : V → Circle), (GS.auxCharges c a : Module.End ℂ M)
      (if q ∈ s then m q else 0) = ((chargeChar q a : Circle) : ℂ) • (if q ∈ s then m q else 0) :=
    fun q a ↦ by
      split_ifs with h
      · exact hm q h a
      · simp
  have hs' : ∑ q ∈ s, (if q ∈ s then m q else 0) = 0 := by
    rw [← hs]
    exact Finset.sum_congr rfl fun q hq ↦ by simp [hq]
  have h := eq_zero_of_sum_eq_zero_of_weight (fun a ↦ (GS.auxCharges c a : Module.End ℂ M))
    (fun q a ↦ ((chargeChar q a : Circle) : ℂ))
    (fun q _ q' _ h ↦ chargeChar_injective (funext fun a ↦ Subtype.ext (congrFun h a))) hm' hs'
    q hq
  simpa [hq] using h

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- States of distinct auxiliary charges summing to zero vanish. -/
theorem eq_zero_of_sum_mem_auxChargeSpace {s : Finset (V → ℤ)} {m : (V → ℤ) → M}
    (hm : ∀ q ∈ s, m q ∈ GS.auxChargeSpace c q) (hs : ∑ q ∈ s, m q = 0) : ∀ q ∈ s, m q = 0 :=
  (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (GS.iSupIndep_auxChargeSpace c) s m hm hs

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **An operator commuting with the auxiliary charges fixes the components of a vector it
fixes**: if `T` commutes with every `∏_v c_v(a_v)` and fixes `Σ_{q ∈ s} m_q`, with `m_q` of
charges `q`, then it fixes every `m_q`. -/
theorem apply_eq_self_of_sum_eq {T : Module.End ℂ M}
    (hT : ∀ a, Commute (GS.auxCharges c a : Module.End ℂ M) T) {s : Finset (V → ℤ)}
    {m : (V → ℤ) → M} (hm : ∀ q ∈ s, m q ∈ GS.auxChargeSpace c q)
    (h : T (∑ q ∈ s, m q) = ∑ q ∈ s, m q) : ∀ q ∈ s, T (m q) = m q := by
  have h0 := GS.eq_zero_of_sum_mem_auxChargeSpace c (m := fun q ↦ T (m q) - m q)
    (fun q hq ↦ Submodule.sub_mem _ (mapsTo_sector_of_commute _ hT _ (hm q hq)) (hm q hq))
    (by rw [Finset.sum_sub_distrib, ← map_sum, h, sub_self])
  exact fun q hq ↦ sub_eq_zero.1 (h0 q hq)

/-! ### The image of the evaluation -/

omit [DecidableEq V] in
/-- **The image of `ev` is the space of physical states of total charge zero.** If the states of
the original theory are sums of states of definite auxiliary charges and every vertex is joined
to a root `r` by a path, a state `ψ` is the evaluation at `φ = 0` of a physical state of the
enlarged theory exactly when it is physical and invariant under the global auxiliary charge,
`∏_v c_v(θ) ψ = ψ`. A physical state of total charge zero is the sum of its components of
definite charges, which are physical and of total charge zero; each is the image of
`ψ_q ⊗ |Σ_v q_v • flow(v → r)⟩`. This is the map `|ψ⟩ ↦ |Ψ⟩` of arXiv:1905.00652, `Psi`
(lines 782–790), read through `ev`, with the condition `Q_tot = 0` used at lines 806–810. -/
theorem mem_map_evalPhiZero_physical_iff (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) (ψ : M) :
    ψ ∈ (GS.u1ExtensionRep c).physical.map (evalPhiZero E M) ↔
      ψ ∈ GS.physical ∧ ∀ θ : Circle, (GS.auxCharges c (fun _ ↦ θ) : Module.End ℂ M) ψ = ψ := by
  refine ⟨?_, fun ⟨hψ, htot⟩ ↦ ?_⟩
  · rintro ⟨χ, hχ, rfl⟩
    exact ⟨GS.evalPhiZero_mem_physical c hχ, GS.auxCharges_const_evalPhiZero c hχ⟩
  have hmem : ψ ∈ ⨆ q, GS.auxChargeSpace c q := by
    rw [hW]
    exact Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ ψ).1 hmem
  have hf' : ∀ q ∈ f.support, f q ∈ GS.auxChargeSpace c q := fun q _ ↦ hf q
  refine GS.span_le_map_evalPhiZero_physical c p
    (Submodule.sum_mem _ fun q hq ↦ Submodule.subset_span ⟨?_, q, ?_, hf q⟩)
  · refine (GS.mem_physical_iff _).2 fun g ↦ GS.apply_eq_self_of_sum_eq c
      (fun a ↦ (GS.commute_gauge_auxCharges c g a).symm) hf' ?_ q hq
    exact (GS.mem_physical_iff _).1 hψ g
  · exact GS.sum_eq_zero_of_hasAuxCharge_of_const c (hf q) (Finsupp.mem_support_iff.1 hq)
      fun θ ↦ GS.apply_eq_self_of_sum_eq c
        (fun a ↦ (Commute.all a (fun _ ↦ θ)).map (GS.auxCharges c)) hf' (htot θ) q hq

/-! ### The auxiliary transformations on `M ⊗ ℱ` -/

/-- **The transformations `(1, a)` of the auxiliary group** on the states `M ⊗ ℱ` of the
enlarged theory. -/
abbrev auxGauge : (V → Circle) →* (Module.End ℂ (M ⊗[ℂ] FluxSpace E))ˣ :=
  (GS.u1ExtensionRep c).gauge.comp (MonoidHom.compLeft (MonoidHom.inr G Circle) V)

omit [DecidableEq V] [DecidableEq E] in
theorem coeffs_injective {χ χ' : M ⊗[ℂ] FluxSpace E} (h : ∀ k, coeffs χ k = coeffs χ' k) :
    χ = χ' :=
  (coeffs).injective (Finsupp.ext h)

/-- The coefficients of `Θ'_{(1, a)} χ`: the coefficient of `|k⟩` is acted on by the auxiliary
charges and multiplied by `(∏_v a_v^{div_v k})⁻¹`. -/
theorem coeffs_auxGauge (a : V → Circle) (χ : M ⊗[ℂ] FluxSpace E) (k : E → ℤ) :
    coeffs ((GS.auxGauge c a : Module.End ℂ (M ⊗[ℂ] FluxSpace E)) χ) k =
      (((chargeChar (Λ.divergence k) a)⁻¹ : Circle) : ℂ) •
        (GS.auxCharges c a : Module.End ℂ M) (coeffs χ k) := by
  change coeffs (((GS.u1ExtensionRep c).gauge (fun v ↦ ((1 : G), a v)) :
    Module.End ℂ (M ⊗[ℂ] FluxSpace E)) χ) k = _
  rw [coe_map_gauge, coe_auxExtension_gauge_inr, equivFinsupp_tensorRep_auxFlux]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem inv_smul_eq_iff_circle (z : Circle) (x y : M) :
    ((z⁻¹ : Circle) : ℂ) • x = y ↔ x = (z : ℂ) • y := by
  constructor
  · rintro rfl
    rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  · rintro rfl
    rw [smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]

/-- **The states of auxiliary weight `r`**: `Θ'_{(1, a)} χ = ∏_v a_v^{r_v} χ` for every `a`
exactly when the coefficient of every `|k⟩` has the auxiliary charges `r + div k`. -/
theorem mem_sector_auxGauge_iff (r : V → ℤ) (χ : M ⊗[ℂ] FluxSpace E) :
    χ ∈ sector (GS.auxGauge c) (chargeCharUnits r) ↔
      ∀ k, coeffs χ k ∈ GS.auxChargeSpace c (r + Λ.divergence k) := by
  rw [mem_sector_iff]
  constructor
  · intro h k a
    have hk := congrArg (fun y ↦ coeffs y k) (h a)
    simp only [coeffs_auxGauge, map_smul, Finsupp.smul_apply, coe_chargeCharUnits] at hk
    rw [inv_smul_eq_iff_circle, smul_smul, ← Circle.coe_mul] at hk
    change (GS.auxCharges c a : Module.End ℂ M) (coeffs χ k) =
      ((chargeChar (r + Λ.divergence k) a : Circle) : ℂ) • coeffs χ k
    rw [hk, chargeChar_add, mul_comm]
  · intro h a
    refine coeffs_injective fun k ↦ ?_
    have hk : (GS.auxCharges c a : Module.End ℂ M) (coeffs χ k) =
        ((chargeChar (r + Λ.divergence k) a : Circle) : ℂ) • coeffs χ k := h k a
    rw [coeffs_auxGauge, hk, map_smul, Finsupp.smul_apply, coe_chargeCharUnits,
      inv_smul_eq_iff_circle, smul_smul, ← Circle.coe_mul, chargeChar_add, mul_comm]

/-- `m ⊗ |k⟩` with `m` of auxiliary charges `q` has weight `q - div k`. -/
theorem tmul_basisVec_mem_sector {q : V → ℤ} {m : M} (hm : m ∈ GS.auxChargeSpace c q)
    (k : E → ℤ) :
    m ⊗ₜ ManyBody.basisVec ℂ k ∈ sector (GS.auxGauge c) (chargeCharUnits (q - Λ.divergence k)) := by
  rw [mem_sector_auxGauge_iff]
  intro j
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, ← ManyBody.basisVecBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rwa [one_smul, sub_add_cancel]
  · rw [zero_smul]
    exact Submodule.zero_mem _

/-! ### The projections onto definite charges -/

section Twirl

variable (hW : ⨆ q, GS.auxChargeSpace c q = ⊤)
include hW

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The states are the internal direct sum of the subspaces of definite auxiliary charges. -/
theorem isInternal_auxChargeSpace : DirectSum.IsInternal (GS.auxChargeSpace c) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (GS.iSupIndep_auxChargeSpace c) hW

/-- **The projection onto the states of auxiliary charges `q`**, along the states of the other
charges. -/
def auxChargeProj (q : V → ℤ) : Module.End ℂ M :=
  (GS.auxChargeSpace c q).subtype ∘ₗ
    DirectSum.component ℂ (V → ℤ) (fun q ↦ GS.auxChargeSpace c q) q ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (GS.auxChargeSpace c))
        (GS.isInternal_auxChargeSpace c hW)).symm.toLinearMap

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem auxChargeProj_apply (q : V → ℤ) (ψ : M) :
    GS.auxChargeProj c hW q ψ =
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap (GS.auxChargeSpace c))
      (GS.isInternal_auxChargeSpace c hW)).symm ψ q : M) :=
  rfl

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem auxChargeProj_mem (q : V → ℤ) (ψ : M) :
    GS.auxChargeProj c hW q ψ ∈ GS.auxChargeSpace c q :=
  Submodule.coe_mem _

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem auxChargeProj_of_mem {q : V → ℤ} {ψ : M} (hψ : ψ ∈ GS.auxChargeSpace c q) :
    GS.auxChargeProj c hW q ψ = ψ := by
  rw [auxChargeProj_apply, (GS.isInternal_auxChargeSpace c hW).ofBijective_coeLinearMap_of_mem hψ]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem auxChargeProj_of_mem_ne {q q' : V → ℤ} (hqq' : q' ≠ q) {ψ : M}
    (hψ : ψ ∈ GS.auxChargeSpace c q') : GS.auxChargeProj c hW q ψ = 0 := by
  rw [auxChargeProj_apply,
    (GS.isInternal_auxChargeSpace c hW).ofBijective_coeLinearMap_of_mem_ne hqq' hψ,
    Submodule.coe_zero]

/-! ### The twirl -/

/-- **The twirl over the auxiliary `U(1)`**, `Π (Σ_k m_k ⊗ |k⟩) = Σ_k P_{div k} m_k ⊗ |k⟩`: the
average of arXiv:1905.00652, `Psi` (lines 782–790), `∫ 𝒟α e^{-i√(2N) Σ_x (D_0 - Q_0) α}`, over
the auxiliary transformations, on the finitely supported states, where it keeps the components
of weight zero, `P_q m_k ⊗ |k⟩` with `q = div k`, and annihilates the others. -/
def auxTwirl : Module.End ℂ (M ⊗[ℂ] FluxSpace E) :=
  (coeffs).symm.toLinearMap ∘ₗ
    Finsupp.lsum ℂ (fun k ↦ Finsupp.lsingle k ∘ₗ GS.auxChargeProj c hW (Λ.divergence k)) ∘ₗ
      (coeffs).toLinearMap

omit [DecidableEq E] in
/-- The coefficients of `Π χ`: `P_{div k} m_k`. -/
theorem coeffs_auxTwirl (χ : M ⊗[ℂ] FluxSpace E) (k : E → ℤ) :
    coeffs (GS.auxTwirl c hW χ) k = GS.auxChargeProj c hW (Λ.divergence k) (coeffs χ k) := by
  simp only [auxTwirl, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, Finsupp.lsum_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.lsingle_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]

/-- **The twirl lands in the states of weight zero**, invariant under every `(1, a)`. -/
theorem auxTwirl_mem_sector_one (χ : M ⊗[ℂ] FluxSpace E) :
    GS.auxTwirl c hW χ ∈ sector (GS.auxGauge c) 1 := by
  rw [← chargeCharUnits_zero, mem_sector_auxGauge_iff]
  intro k
  rw [coeffs_auxTwirl, zero_add]
  exact GS.auxChargeProj_mem c hW _ _

/-- **The twirl fixes the states of weight zero.** -/
theorem auxTwirl_of_mem_sector_one {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ sector (GS.auxGauge c) 1) : GS.auxTwirl c hW χ = χ := by
  rw [← chargeCharUnits_zero, mem_sector_auxGauge_iff] at hχ
  refine coeffs_injective fun k ↦ ?_
  rw [coeffs_auxTwirl, GS.auxChargeProj_of_mem c hW (by simpa using hχ k)]

/-- **The twirl annihilates the states of nonzero weight**: `∫ dα e^{i r α} = 0` for `r ≠ 0`. -/
theorem auxTwirl_eq_zero_of_mem_sector {r : V → ℤ} (hr : r ≠ 0) {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ sector (GS.auxGauge c) (chargeCharUnits r)) : GS.auxTwirl c hW χ = 0 := by
  rw [mem_sector_auxGauge_iff] at hχ
  refine coeffs_injective fun k ↦ ?_
  rw [coeffs_auxTwirl, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    GS.auxChargeProj_of_mem_ne c hW (fun h ↦ hr (by simpa using h)) (hχ k)]

/-- **The twirl is the projection onto the weight-zero subspace**: `Π χ = χ` exactly for the
states invariant under every auxiliary transformation `(1, a)`. -/
theorem auxTwirl_eq_self_iff (χ : M ⊗[ℂ] FluxSpace E) :
    GS.auxTwirl c hW χ = χ ↔ χ ∈ sector (GS.auxGauge c) 1 :=
  ⟨fun h ↦ h ▸ GS.auxTwirl_mem_sector_one c hW χ, GS.auxTwirl_of_mem_sector_one c hW⟩

omit [DecidableEq E] in
theorem auxTwirl_auxTwirl (χ : M ⊗[ℂ] FluxSpace E) :
    GS.auxTwirl c hW (GS.auxTwirl c hW χ) = GS.auxTwirl c hW χ := by
  classical
  exact GS.auxTwirl_of_mem_sector_one c hW (GS.auxTwirl_mem_sector_one c hW χ)

theorem range_auxTwirl : LinearMap.range (GS.auxTwirl c hW) = sector (GS.auxGauge c) 1 :=
  le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun χ _ ↦
      GS.auxTwirl_mem_sector_one c hW χ))
    fun χ hχ ↦ ⟨χ, GS.auxTwirl_of_mem_sector_one c hW hχ⟩

/-- **The twirl commutes with every operator commuting with the auxiliary transformations**:
such an operator preserves the weights, the states `m ⊗ |k⟩` with `m` of definite charges are
weight vectors, and they span. -/
theorem commute_auxTwirl {T : Module.End ℂ (M ⊗[ℂ] FluxSpace E)}
    (hT : ∀ a, Commute (GS.auxGauge c a : Module.End ℂ (M ⊗[ℂ] FluxSpace E)) T) :
    Commute (GS.auxTwirl c hW) T := by
  have key : ∀ r χ, χ ∈ sector (GS.auxGauge c) (chargeCharUnits r) →
      GS.auxTwirl c hW (T χ) = T (GS.auxTwirl c hW χ) := by
    intro r χ hχ
    have hTχ := mapsTo_sector_of_commute _ hT _ hχ
    by_cases hr : r = 0
    · subst hr
      rw [chargeCharUnits_zero] at hχ hTχ
      rw [GS.auxTwirl_of_mem_sector_one c hW hχ, GS.auxTwirl_of_mem_sector_one c hW hTχ]
    · rw [GS.auxTwirl_eq_zero_of_mem_sector c hW hr hχ,
        GS.auxTwirl_eq_zero_of_mem_sector c hW hr hTχ, map_zero]
  have hcomp : GS.auxTwirl c hW ∘ₗ T = T ∘ₗ GS.auxTwirl c hW := by
    refine TensorProduct.ext' fun m y ↦ ?_
    refine LinearMap.congr_fun ((ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).ext
      (f₁ := GS.auxTwirl c hW ∘ₗ T ∘ₗ TensorProduct.mk ℂ M (FluxSpace E) m)
      (f₂ := T ∘ₗ GS.auxTwirl c hW ∘ₗ TensorProduct.mk ℂ M (FluxSpace E) m) fun k ↦ ?_) y
    have hmem : m ∈ ⨆ q, GS.auxChargeSpace c q := by
      rw [hW]
      exact Submodule.mem_top
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      ManyBody.basisVecBasis_apply]
    refine Submodule.iSup_induction _ (motive := fun m ↦ GS.auxTwirl c hW
        (T (m ⊗ₜ ManyBody.basisVec ℂ k)) = T (GS.auxTwirl c hW (m ⊗ₜ ManyBody.basisVec ℂ k)))
      hmem (fun q m hm ↦ key _ _ (GS.tmul_basisVec_mem_sector c hm k)) (by simp) ?_
    intro x y hx hy
    simp only [TensorProduct.add_tmul, map_add, hx, hy]
  change GS.auxTwirl c hW * T = T * GS.auxTwirl c hW
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, hcomp]

/-- **The twirl commutes with the gauge transformations of `G × U(1)`.** -/
theorem commute_auxTwirl_gauge (x : V → G × Circle) :
    Commute (GS.auxTwirl c hW)
      ((GS.u1ExtensionRep c).gauge x : Module.End ℂ (M ⊗[ℂ] FluxSpace E)) := by
  refine GS.commute_auxTwirl c hW fun a ↦ ?_
  have hc : Commute (MonoidHom.compLeft (MonoidHom.inr G Circle) V a) x := by
    change _ * _ = _ * _
    funext v
    refine Prod.ext ?_ ?_ <;> simp [MonoidHom.compLeft, mul_comm]
  exact (hc.map (GS.u1ExtensionRep c).gauge).units_val

/-- **The twirl commutes with the enlarged Hamiltonian** `H_{U(N)}`, which is invariant under
`G × U(1)` (arXiv:1905.00652, lines 778–781). -/
theorem commute_auxTwirl_fermionicHamiltonian [LinearOrder V] {P H : Type*} [Fintype P]
    [Fintype H] (τ : ∀ v, AM v) (K : GS.KogutSusskind P H)
    (hmass : ∀ v x, Commute (K.mass v) ((c v).charge x))
    (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) (hτc : ∀ v x, Commute (τ v) ((c v).charge x)) :
    Commute (GS.auxTwirl c hW)
      (tensorRep M E ((K.u1Extension c hmass).fermionicHamiltonian τ)) := by
  refine GS.commute_auxTwirl c hW fun a ↦ ?_
  rw [MonoidHom.comp_apply, coe_map_gauge]
  exact (K.commute_gauge_auxExtension_fermionicHamiltonian (μ := AuxiliaryU1.link) (c := c)
    (q := fluxSite E) (hq := fluxSite_commute E) (τ := τ) (hmass := hmass) hJW hτc _).map
    (tensorRep M E)

/-- **The twirl of a state invariant under `G` is physical**: it is invariant under `(1, a)`,
and `Π` commutes with `(g, 1)`. With `Π χ = χ` for physical `χ`, the physical states are the
twirls of the states invariant under `G`. -/
theorem auxTwirl_mem_physical {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : ∀ g : V → G, ((GS.u1ExtensionRep c).gauge (fun v ↦ (g v, (1 : Circle))) :
      Module.End ℂ (M ⊗[ℂ] FluxSpace E)) χ = χ) :
    GS.auxTwirl c hW χ ∈ (GS.u1ExtensionRep c).physical := by
  refine ((GS.u1ExtensionRep c).mem_physical_iff _).2 fun x ↦ ?_
  have h1 : ((GS.u1ExtensionRep c).gauge (fun v ↦ ((1 : G), (x v).2)) :
      Module.End ℂ (M ⊗[ℂ] FluxSpace E)) (GS.auxTwirl c hW χ) = GS.auxTwirl c hW χ :=
    (mem_sector_one_iff _ _).1 (GS.auxTwirl_mem_sector_one c hW χ) fun v ↦ (x v).2
  rw [u1ExtensionRep_gauge_eq_mul, mul_apply_eq_comp, h1, ← mul_apply_eq_comp,
    ← (GS.commute_auxTwirl_gauge c hW _).eq, mul_apply_eq_comp, hχ]

/-- **`ev ∘ Π = ev` on the physical states** of the enlarged theory, which have weight zero. -/
theorem evalPhiZero_auxTwirl {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ (GS.u1ExtensionRep c).physical) :
    evalPhiZero E M (GS.auxTwirl c hW χ) = evalPhiZero E M χ := by
  rw [GS.auxTwirl_of_mem_sector_one c hW
    ((mem_sector_one_iff _ _).2 fun a ↦ ((GS.u1ExtensionRep c).mem_physical_iff χ).1 hχ _)]

end Twirl

/-! ### The kernel of the evaluation on the physical states -/

omit [DecidableEq V] [DecidableEq E] in
/-- The coefficients of `(X ⊗ 1) χ`: `X m_k`. -/
theorem coeffs_tensorRep_tmul_one (X : Module.End ℂ M) (χ : M ⊗[ℂ] FluxSpace E) (k : E → ℤ) :
    coeffs (tensorRep M E (X ⊗ₜ 1) χ) k = X (coeffs χ k) := by
  induction χ using TensorProduct.inductionOn with
  | tmul m y =>
    rw [tensorRep, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, one_apply_eq_self, map_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- **A state of the enlarged theory is physical exactly when its components are**: `Σ_k m_k ⊗ |k⟩`
is physical if and only if every `m_k` is physical with auxiliary charges `div k`. -/
theorem mem_physical_iff_coeffs (χ : M ⊗[ℂ] FluxSpace E) :
    χ ∈ (GS.u1ExtensionRep c).physical ↔
      ∀ k, coeffs χ k ∈ GS.physical ∧ GS.HasAuxCharge c (Λ.divergence k) (coeffs χ k) := by
  constructor
  · intro hχ k
    refine ⟨(GS.mem_physical_iff _).2 fun g ↦ ?_, GS.hasAuxCharge_equivFinsupp c hχ k⟩
    have h := congrArg (fun y ↦ coeffs y k)
      (((GS.u1ExtensionRep c).mem_physical_iff χ).1 hχ (fun v ↦ (g v, (1 : Circle))))
    simp only [coe_map_gauge, coe_auxExtension_gauge_inl, coeffs_tensorRep_tmul_one] at h
    exact h
  · intro h
    rw [← (coeffs).symm_apply_apply χ, TensorProduct.equivFinsuppOfBasisRight_symm_apply,
      Finsupp.sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [ManyBody.basisVecBasis_apply]
    exact GS.tmul_basisVec_mem_physical c (h k).1 (h k).2

/-- **The loop-flux differences**: the states `ψ ⊗ (|k⟩ - |k + flow p⟩)` for a closed path `p`
and a physical state `ψ` of auxiliary charges `div k`. They are physical and evaluate to zero at
`φ = 0`: the auxiliary flux around a closed path is invisible to `ev`. -/
def loopFluxDifferences : Set (M ⊗[ℂ] FluxSpace E) :=
  {χ | ∃ ψ ∈ GS.physical, ∃ k : E → ℤ, GS.HasAuxCharge c (Λ.divergence k) ψ ∧
    ∃ (x : V) (p : Λ.Path x x),
      χ = ψ ⊗ₜ (ManyBody.basisVec ℂ k - ManyBody.basisVec ℂ (k + p.flow))}

omit [Fintype V] [DecidableEq E] in
theorem divergence_add_of_isDivergenceFree (k : E → ℤ) {l : E → ℤ}
    (hl : Λ.IsDivergenceFree l) : Λ.divergence (k + l) = Λ.divergence k :=
  funext fun v ↦ by rw [Lattice.divergence_add, hl v, add_zero]

/-- **The difference of two fluxes of the same divergence is a combination of loop-flux
differences**: `ψ ⊗ (|k⟩ - |k + l⟩)` with `l` divergence free lies in their span, since `l` is a
sum of integer multiples of flows of closed paths. -/
theorem tmul_sub_mem_span_loopFluxDifferences {ψ : M} (hψ : ψ ∈ GS.physical) {k : E → ℤ}
    (hk : GS.HasAuxCharge c (Λ.divergence k) ψ) {l : E → ℤ} (hl : Λ.IsDivergenceFree l) :
    ψ ⊗ₜ (ManyBody.basisVec ℂ k - ManyBody.basisVec ℂ (k + l)) ∈
      Submodule.span ℂ (GS.loopFluxDifferences c) := by
  let S := Submodule.span ℂ (GS.loopFluxDifferences c)
  let H : AddSubgroup (E → ℤ) :=
    { carrier := {l | Λ.IsDivergenceFree l ∧ ∀ j, Λ.divergence j = Λ.divergence k →
        ψ ⊗ₜ (ManyBody.basisVec ℂ j - ManyBody.basisVec ℂ (j + l)) ∈ S}
      add_mem' := by
        rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
        refine ⟨fun v ↦ by rw [Lattice.divergence_add, ha v, hb v, add_zero], fun j hj ↦ ?_⟩
        have hj' : Λ.divergence (j + a) = Λ.divergence k := by
          rw [divergence_add_of_isDivergenceFree j ha, hj]
        have h := S.add_mem (hA j hj) (hB (j + a) hj')
        rwa [← TensorProduct.tmul_add, sub_add_sub_cancel, add_assoc] at h
      zero_mem' := ⟨fun v ↦ Lattice.divergence_zero v, fun j _ ↦ by simp⟩
      neg_mem' := by
        rintro a ⟨ha, hA⟩
        refine ⟨fun v ↦ by rw [Lattice.divergence_neg, ha v, neg_zero], fun j hj ↦ ?_⟩
        have hj' : Λ.divergence (j + -a) = Λ.divergence k := by
          rw [divergence_add_of_isDivergenceFree j (fun v ↦ by
            rw [Lattice.divergence_neg, ha v, neg_zero]), hj]
        have h := S.neg_mem (hA (j + -a) hj')
        rwa [← TensorProduct.tmul_neg, neg_sub, neg_add_cancel_right] at h }
  have hflow : ∀ (x : V) (p : Λ.Path x x), p.flow ∈ H := fun x p ↦
    ⟨p.isDivergenceFree_flow, fun j hj ↦
      Submodule.subset_span ⟨ψ, hψ, j, by rw [hj]; exact hk, x, p, rfl⟩⟩
  obtain ⟨cs, rfl, -⟩ := hl.exists_eq_sum_zsmul_flow
  refine (H.list_sum_mem fun f hf ↦ ?_).2 k rfl
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hf
  have hd : (fun e ↦ d.1.2.flow e • d.2) = d.2 • d.1.2.flow :=
    funext fun e ↦ by simp [mul_comm]
  rw [hd]
  exact H.zsmul_mem (hflow d.1.1 d.1.2) d.2

/-- **The physical states in the kernel of `ev` are spanned by the loop-flux differences.** The
components `m_k` of a physical state `χ = Σ_k m_k ⊗ |k⟩` have the charges `div k`, so
`ev χ = Σ_k m_k = 0` forces `Σ_{div k = q} m_k = 0` for every `q`; subtracting
`(Σ_{div k = q} m_k) ⊗ |k_q⟩` for one flux `k_q` of each divergence leaves a sum of differences
`m_k ⊗ (|k⟩ - |k_q⟩)` of fluxes of the same divergence. This is the kernel of the map of
arXiv:1905.00652, lines 828–833, on a lattice with closed paths. -/
theorem physical_inf_ker_evalPhiZero :
    (GS.u1ExtensionRep c).physical ⊓ LinearMap.ker (evalPhiZero E M) =
      Submodule.span ℂ (GS.loopFluxDifferences c) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro χ ⟨hχ, h0⟩
    replace h0 : evalPhiZero E M χ = 0 := h0
    set f := coeffs χ with hf
    have hcomp := (GS.mem_physical_iff_coeffs c χ).1 hχ
    -- the components of each charge cancel
    have hfib : ∀ q, ∑ k ∈ f.support with Λ.divergence k = q, f k = 0 := by
      have hmem : ∀ q ∈ f.support.image Λ.divergence,
          ∑ k ∈ f.support with Λ.divergence k = q, f k ∈ GS.auxChargeSpace c q :=
        fun q _ ↦ Submodule.sum_mem _ fun k hk ↦ by
          rw [← (Finset.mem_filter.1 hk).2]
          exact (hcomp k).2
      have hsum : ∑ q ∈ f.support.image Λ.divergence,
          ∑ k ∈ f.support with Λ.divergence k = q, f k = 0 := by
        rw [Finset.sum_fiberwise_of_maps_to fun k hk ↦ Finset.mem_image_of_mem _ hk, ← h0,
          evalPhiZero_eq_sum, Finsupp.sum]
      intro q
      by_cases hq : q ∈ f.support.image Λ.divergence
      · exact GS.eq_zero_of_sum_mem_auxChargeSpace c hmem hsum q hq
      · refine Finset.sum_eq_zero fun k hk ↦ absurd ?_ hq
        rw [← (Finset.mem_filter.1 hk).2]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hk).1
    -- one flux of each divergence
    let rep : (V → ℤ) → E → ℤ := fun q ↦
      if h : ∃ k ∈ f.support, Λ.divergence k = q then h.choose else 0
    have hrep : ∀ k ∈ f.support, Λ.divergence (rep (Λ.divergence k)) = Λ.divergence k :=
      fun k hk ↦ by
        have h : ∃ k' ∈ f.support, Λ.divergence k' = Λ.divergence k := ⟨k, hk, rfl⟩
        simp only [rep, h, ↓reduceDIte]
        exact h.choose_spec.2
    have hχeq : χ = ∑ k ∈ f.support, f k ⊗ₜ ManyBody.basisVec ℂ k := by
      calc χ = (coeffs).symm f := ((coeffs).symm_apply_apply χ).symm
        _ = _ := by
          rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]
          simp only [ManyBody.basisVecBasis_apply]
    have hzero : ∑ k ∈ f.support, f k ⊗ₜ[ℂ] ManyBody.basisVec ℂ (rep (Λ.divergence k)) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Λ.divergence)
        (t := f.support.image Λ.divergence) fun k hk ↦ Finset.mem_image_of_mem _ hk]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2],
        ← TensorProduct.sum_tmul, hfib q, TensorProduct.zero_tmul]
    have hsplit : χ = ∑ k ∈ f.support,
        f k ⊗ₜ (ManyBody.basisVec ℂ k - ManyBody.basisVec ℂ (rep (Λ.divergence k))) := by
      rw [hχeq, ← sub_zero (∑ k ∈ f.support, f k ⊗ₜ ManyBody.basisVec ℂ k), ← hzero,
        ← Finset.sum_sub_distrib]
      simp only [TensorProduct.tmul_sub]
    rw [hsplit]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hl : Λ.IsDivergenceFree (rep (Λ.divergence k) - k) := fun v ↦ by
      rw [Lattice.divergence_sub, hrep k hk, sub_self]
    have h := GS.tmul_sub_mem_span_loopFluxDifferences c (hcomp k).1 (hcomp k).2 hl
    rwa [add_sub_cancel] at h
  · rintro _ ⟨ψ, hψ, k, hk, x, p, rfl⟩
    have hdiv : Λ.divergence (k + p.flow) = Λ.divergence k :=
      divergence_add_of_isDivergenceFree k p.isDivergenceFree_flow
    refine ⟨?_, ?_⟩
    · rw [TensorProduct.tmul_sub]
      exact Submodule.sub_mem _ (GS.tmul_basisVec_mem_physical c hψ hk)
        (GS.tmul_basisVec_mem_physical c hψ (by rwa [hdiv]))
    · rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.tmul_sub, map_sub, evalPhiZero_tmul,
        evalPhiZero_tmul, phiZeroAll_basisVec, phiZeroAll_basisVec, sub_self]

/-! ### The quotient by the loop-flux differences -/

/-- **The physical states of total auxiliary charge zero**: physical states `ψ` with
`∏_v c_v(θ) ψ = ψ` for every `θ`, the states with `Q_tot = 0` of arXiv:1905.00652,
lines 806–810. -/
def physicalChargeZero : Submodule ℂ M :=
  GS.physical ⊓ ⨅ θ : Circle, LinearMap.eqLocus (GS.auxCharges c fun _ ↦ θ) LinearMap.id

omit [DecidableEq V] [DecidableEq E] in
theorem mem_physicalChargeZero_iff (ψ : M) :
    ψ ∈ GS.physicalChargeZero c ↔
      ψ ∈ GS.physical ∧ ∀ θ : Circle, (GS.auxCharges c (fun _ ↦ θ) : Module.End ℂ M) ψ = ψ := by
  simp [physicalChargeZero, LinearMap.mem_eqLocus]

omit [DecidableEq V] in
/-- **The image of the physical states under `ev`** is the space of physical states of total
charge zero, when the states are sums of states of definite auxiliary charges and every vertex
is joined to a root (`LGT.GaugeSystem.mem_map_evalPhiZero_physical_iff`). -/
theorem map_evalPhiZero_physical (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) :
    (GS.u1ExtensionRep c).physical.map (evalPhiZero E M) = GS.physicalChargeZero c :=
  Submodule.ext fun ψ ↦ (GS.mem_map_evalPhiZero_physical_iff c hW p ψ).trans
    (GS.mem_physicalChargeZero_iff c ψ).symm

/-- The kernel of `ev` on the physical states, as a subspace of the physical states: the span of
the loop-flux differences (`LGT.GaugeSystem.physical_inf_ker_evalPhiZero`). -/
theorem ker_domRestrict_evalPhiZero :
    LinearMap.ker ((evalPhiZero E M).domRestrict (GS.u1ExtensionRep c).physical) =
      (Submodule.span ℂ (GS.loopFluxDifferences c)).comap
        (GS.u1ExtensionRep c).physical.subtype := by
  ext χ
  rw [LinearMap.mem_ker, Submodule.mem_comap, ← GS.physical_inf_ker_evalPhiZero c]
  simp [χ.property]

/-- **The physical states modulo the loop-flux differences are the image of `ev`**, on any
finite lattice and for any coupling: the linear equivalence induced by `ev`, the first
isomorphism theorem for `ev` on the physical states with its kernel
`LGT.GaugeSystem.physical_inf_ker_evalPhiZero`. -/
def evalPhiZeroQuotEquiv :
    ((GS.u1ExtensionRep c).physical ⧸ (Submodule.span ℂ (GS.loopFluxDifferences c)).comap
        (GS.u1ExtensionRep c).physical.subtype) ≃ₗ[ℂ]
      (GS.u1ExtensionRep c).physical.map (evalPhiZero E M) :=
  (Submodule.quotEquivOfEq _ _ (GS.ker_domRestrict_evalPhiZero c).symm).trans
    ((LinearMap.quotKerEquivRange _).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _)))

theorem evalPhiZeroQuotEquiv_mk (χ : (GS.u1ExtensionRep c).physical) :
    (GS.evalPhiZeroQuotEquiv c (Submodule.Quotient.mk χ) : M) = evalPhiZero E M χ :=
  rfl

/-- **The physical states modulo the loop-flux differences are the physical states of total
charge zero**: `[χ] ↦ ev χ` is a linear equivalence, when the states are sums of states of
definite auxiliary charges and every vertex is joined to a root `r`. This is the corrected form
of the isomorphism of arXiv:1905.00652, lines 828–833, on any lattice: the source's map
`ψ ↦ Ψ` is dual to `ev`, and the physical space of `H_{U(N)}` is replaced by its quotient by the
states that `ev` cannot see, the auxiliary fluxes around closed paths. -/
def evalPhiZeroQuotEquivChargeZero (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) :
    ((GS.u1ExtensionRep c).physical ⧸ (Submodule.span ℂ (GS.loopFluxDifferences c)).comap
        (GS.u1ExtensionRep c).physical.subtype) ≃ₗ[ℂ] GS.physicalChargeZero c :=
  (GS.evalPhiZeroQuotEquiv c).trans (LinearEquiv.ofEq _ _ (GS.map_evalPhiZero_physical c hW p))

theorem evalPhiZeroQuotEquivChargeZero_mk (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) (χ : (GS.u1ExtensionRep c).physical) :
    (GS.evalPhiZeroQuotEquivChargeZero c hW p (Submodule.Quotient.mk χ) : M) =
      evalPhiZero E M χ :=
  rfl

omit [DecidableEq V] in
/-- **On a tree, `ev` is an isomorphism** from the physical states of the enlarged theory onto
the physical states of total charge zero, when the states are sums of states of definite
auxiliary charges: the isomorphism of arXiv:1905.00652, lines 828–833, which holds exactly on
forests (`LGT.GaugeSystem.injOn_evalPhiZero_physical_iff`). -/
def evalPhiZeroEquivOfIsForest (hΛ : Λ.IsForest) (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V}
    (p : ∀ v, Λ.Path v r) :
    (GS.u1ExtensionRep c).physical ≃ₗ[ℂ] GS.physicalChargeZero c :=
  (LinearEquiv.ofInjective _ fun χ χ' h ↦ Subtype.ext
    (GS.injOn_evalPhiZero_physical c hΛ χ.property χ'.property h)).trans
    ((LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _)).trans
      (LinearEquiv.ofEq _ _ (GS.map_evalPhiZero_physical c hW p)))

omit [DecidableEq V] in
theorem evalPhiZeroEquivOfIsForest_apply (hΛ : Λ.IsForest)
    (hW : ⨆ q, GS.auxChargeSpace c q = ⊤) {r : V} (p : ∀ v, Λ.Path v r)
    (χ : (GS.u1ExtensionRep c).physical) :
    (GS.evalPhiZeroEquivOfIsForest c hΛ hW p χ : M) = evalPhiZero E M χ :=
  rfl

end GaugeSystem

end LGT
