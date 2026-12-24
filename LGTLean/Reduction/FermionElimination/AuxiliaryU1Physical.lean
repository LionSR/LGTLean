/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.WeightVectors
import LGTLean.Reduction.FermionElimination.AuxiliaryU1

/-!
# The physical states of the theory enlarged by the auxiliary `U(1)` field

Zohar and Cirac compare the physical states of an `SU(N)` theory with those of the `U(N)` theory
obtained by an auxiliary `U(1)` field on every link (arXiv:1905.00652, lines 782–833), and
conclude that "the physical Hilbert spaces of the `SU(N)` theory and the `U(N)` one are
isomorphic" for open boundary conditions (lines 828–833). This file determines the evaluation
`ev = ⟨{φ = 0}|` of the auxiliary field (`LGT.GaugeSystem.evalPhiZero`) on the physical states of
the enlarged theory, in the flux basis of the auxiliary field and for any group `G` and any
coupling `c` of the matter to `U(1)`.

A state `ψ` of the original theory has auxiliary charges `q : V → ℤ` when
`∏_v c_v(a_v) ψ = ∏_v a_v^{q_v} ψ` for every configuration `a : V → U(1)`
(`LGT.GaugeSystem.HasAuxCharge`); for fermions with `c(θ) = θ^{n}` these are the states of
definite occupation numbers at every site. The transformation `(1, a)` of the enlarged system
multiplies `ψ ⊗ |k⟩` by `(∏_v a_v^{div_v k})⁻¹ ∏_v a_v^{q_v}`, so `ψ ⊗ |k⟩` is physical exactly
when `ψ` is physical for `G` and the fluxes `k` of the auxiliary field obey the Gauss law
`div k = q`.

* **Image.** The global transformation `(1, θ)` acts on the auxiliary field trivially, so every
  state `ev χ` with `χ` physical is invariant under the global auxiliary charge,
  `∏_v c_v(θ) ev χ = ev χ`: it has total charge zero. Conversely, on a lattice in which every
  vertex is joined to a root by a path, a physical state of total charge zero with charges `q` is
  `ev (ψ ⊗ |k⟩)` for the flux `k = Σ_v q_v • flow(v → root)` of divergence `q`.
* **Kernel.** The components of a physical state `χ = Σ_k m_k ⊗ |k⟩` have the charges `div k`,
  and `ev χ = Σ_k m_k`. On a forest the flux is determined by its divergence, the components have
  pairwise distinct charges, and `ev χ = 0` forces `χ = 0`: `ev` is injective on the physical
  states. On a lattice with a cycle `p` the state `ψ ⊗ (|k⟩ - |k + flow p⟩)` is physical,
  nonzero, and has `ev = 0`.

Hence `ev` identifies the physical states of the enlarged theory with the physical states of
total charge zero of the original theory exactly when the lattice is a forest; on a lattice with
closed paths, the physical states of total charge zero are the quotient of the enlarged physical
states by the kernel of `ev`, which consists of the auxiliary fluxes around closed paths.
The twirl over the auxiliary `U(1)`, the whole image and the whole kernel are in
`AuxiliaryU1Twirl.lean`, the linear equivalence in `AuxiliaryU1Equiv.lean`.

## Main definitions

* `LGT.GaugeSystem.HasAuxCharge` — a state with definite auxiliary charges `q : V → ℤ`.

## Main results

* `LGT.GaugeSystem.u1ExtensionRep_gauge_inr_tmul_basisVec` — the transformation `(1, a)` on
  `m ⊗ |k⟩`.
* `LGT.GaugeSystem.tmul_basisVec_mem_physical` — `ψ ⊗ |k⟩` is physical when `ψ` is physical with
  charges `div k`.
* `LGT.GaugeSystem.auxCharges_const_evalPhiZero` — **necessity of total charge zero**:
  `∏_v c_v(θ) ev χ = ev χ` for physical `χ`; `LGT.GaugeSystem.sum_eq_zero_of_hasAuxCharge` for
  a state of definite charges, from `LGT.GaugeSystem.sum_eq_zero_of_hasAuxCharge_of_const`.
* `LGT.GaugeSystem.exists_mem_physical_evalPhiZero_eq`,
  `LGT.GaugeSystem.span_le_map_evalPhiZero_physical` — **surjectivity of `ev`** onto the physical
  states of total charge zero spanned by states of definite charges.
* `LGT.GaugeSystem.eq_zero_of_evalPhiZero_eq_zero`, `LGT.GaugeSystem.injOn_evalPhiZero_physical` —
  **injectivity of `ev` on the physical states of a forest**.
* `LGT.GaugeSystem.evalPhiZero_cycle_eq_zero` — **the kernel on a lattice with a cycle**.
* `LGT.GaugeSystem.injOn_evalPhiZero_physical_iff` — `ev` is injective on the physical states
  exactly on forests, when the original theory has a nonzero physical state of definite charges
  admitting a flux.

## Deviations from the source

Recorded in `docs/paper-gaps/zc19_auxiliary_u1_average.tex`.

* **Corrected (false-source, isomorphism on lattices with loops):** the isomorphism of the
  physical spaces (arXiv:1905.00652, lines 828–833) is formalized on forests, where it holds,
  with the image the physical states of total charge zero; on a lattice with a closed path the
  map has a nonzero kernel (`LGT.GaugeSystem.evalPhiZero_cycle_eq_zero`), and the source's
  statement for open boundary conditions on a two-dimensional lattice, which has plaquettes, is
  false as an isomorphism and true as the quotient by that kernel.
* **Local fix (total charge zero):** the image consists of the states of total charge zero, a
  condition the source uses at lines 806–810 without stating it.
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

/-- **A state of definite auxiliary charges** `q : V → ℤ`: the auxiliary charges act on it by the
character of `q`, `∏_v c_v(a_v) ψ = ∏_v a_v^{q_v} ψ`. For fermions coupled by `c(θ) = θ^{n}`
these are the states with `q_v` fermions at `v`, the charge `Q_0` of arXiv:1905.00652,
lines 508–513, up to its static part. -/
def HasAuxCharge (q : V → ℤ) (ψ : M) : Prop :=
  ∀ a : V → Circle, (GS.auxCharges c a : Module.End ℂ M) ψ = (chargeChar q a : ℂ) • ψ

/-- **The transformation `(1, a)` on `m ⊗ |k⟩`**: the auxiliary charges act on `m`, and the
auxiliary field contributes `(∏_v a_v^{div_v k})⁻¹`. -/
theorem u1ExtensionRep_gauge_inr_tmul_basisVec (a : V → Circle) (m : M) (k : E → ℤ) :
    ((GS.u1ExtensionRep c).gauge (fun v ↦ ((1 : G), a v)) :
        Module.End ℂ (M ⊗[ℂ] FluxSpace E)) (m ⊗ₜ ManyBody.basisVec ℂ k) =
      (((chargeChar (Λ.divergence k) a)⁻¹ : Circle) : ℂ) •
        ((GS.auxCharges c a : Module.End ℂ M) m ⊗ₜ ManyBody.basisVec ℂ k) := by
  rw [coe_map_gauge, coe_auxExtension_gauge_inr, tensorRep, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, auxFlux_basisVec, TensorProduct.tmul_smul]

omit [DecidableEq V] in
/-- The transformation `(g, 1)` on `m ⊗ x` acts on `m` alone. -/
theorem u1ExtensionRep_gauge_inl_tmul (g : V → G) (m : M) (x : FluxSpace E) :
    ((GS.u1ExtensionRep c).gauge (fun v ↦ (g v, (1 : Circle))) :
        Module.End ℂ (M ⊗[ℂ] FluxSpace E)) (m ⊗ₜ x) = (GS.gauge g : Module.End ℂ M) m ⊗ₜ x := by
  classical
  rw [coe_map_gauge, coe_auxExtension_gauge_inl, tensorRep, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply]

omit [DecidableEq V] in
/-- A gauge transformation of `G × U(1)` is the product of one of `G` and one of `U(1)`. -/
theorem u1ExtensionRep_gauge_eq_mul (g : V → G × Circle) :
    ((GS.u1ExtensionRep c).gauge g : Module.End ℂ (M ⊗[ℂ] FluxSpace E)) =
      ((GS.u1ExtensionRep c).gauge (fun v ↦ ((g v).1, (1 : Circle))) :
          Module.End ℂ (M ⊗[ℂ] FluxSpace E)) *
        ((GS.u1ExtensionRep c).gauge (fun v ↦ ((1 : G), (g v).2))) := by
  classical
  rw [← Units.val_mul, ← map_mul]
  congr 3
  funext v
  ext <;> simp

/-- **`ψ ⊗ |k⟩` is physical** when `ψ` is physical for `G` with auxiliary charges `div k`: the
Gauss laws of `G` and of the auxiliary `U(1)` (arXiv:1905.00652, lines 766–772). -/
theorem tmul_basisVec_mem_physical {ψ : M} (hψ : ψ ∈ GS.physical) {k : E → ℤ}
    (hk : GS.HasAuxCharge c (Λ.divergence k) ψ) :
    ψ ⊗ₜ ManyBody.basisVec ℂ k ∈ (GS.u1ExtensionRep c).physical := by
  refine ((GS.u1ExtensionRep c).mem_physical_iff _).2 fun g ↦ ?_
  rw [u1ExtensionRep_gauge_eq_mul, Module.End.mul_apply,
    u1ExtensionRep_gauge_inr_tmul_basisVec, hk, TensorProduct.smul_tmul', smul_smul,
    ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul, u1ExtensionRep_gauge_inl_tmul,
    (GS.mem_physical_iff ψ).1 hψ]

omit [DecidableEq V] in
/-- **Necessity of total charge zero**: the evaluation at `φ = 0` of a physical state of the
enlarged theory is invariant under the global auxiliary charge, `∏_v c_v(θ) ev χ = ev χ`. The
Gauss laws of the auxiliary field summed over all vertices give `Q_tot = 0`, the condition the
source uses at arXiv:1905.00652, lines 806–810. -/
theorem auxCharges_const_evalPhiZero {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ (GS.u1ExtensionRep c).physical) (θ : Circle) :
    (GS.auxCharges c (fun _ ↦ θ) : Module.End ℂ M) (evalPhiZero E M χ) = evalPhiZero E M χ := by
  classical
  have h := LinearMap.congr_fun (evalPhiZero_comp_tensorRep (E := E)
    (GS.auxCharges c (fun _ ↦ θ)) (LinearMap.comp_id (phiZeroAll E))) χ
  simp only [LinearMap.coe_comp, Function.comp_apply] at h
  -- every link carries the translation by `θ` at both ends
  have hflux : auxFlux Λ AuxiliaryU1.link (fluxSite E) (fluxSite_commute E) (fun _ ↦ θ) = 1 :=
    (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).ext fun k ↦ by
      rw [ManyBody.basisVecBasis_apply, auxFlux_basisVec, chargeChar_const,
        Lattice.sum_divergence, zpow_zero, inv_one, Circle.coe_one, one_smul, Module.End.one_apply]
  rw [← h, ← Module.End.one_eq_id, ← hflux, ← coe_auxExtension_gauge_inr, ← coe_map_gauge,
    ((GS.u1ExtensionRep c).mem_physical_iff χ).1 hχ]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **A nonzero state of definite charges invariant under the global auxiliary charge has total
charge zero**: `∏_v c_v(θ)` multiplies it by `θ^{Σ_v q_v}`. -/
theorem sum_eq_zero_of_hasAuxCharge_of_const {q : V → ℤ} {ψ : M} (hq : GS.HasAuxCharge c q ψ)
    (hψ : ψ ≠ 0) (h : ∀ θ : Circle, (GS.auxCharges c (fun _ ↦ θ) : Module.End ℂ M) ψ = ψ) :
    ∑ v, q v = 0 := by
  by_contra hs
  obtain ⟨θ, hθ⟩ := exists_zpow_ne_one hs
  have h1 := h θ
  rw [hq, chargeChar_const] at h1
  have h2 : (((θ ^ ∑ v, q v : Circle) : ℂ) - 1) • ψ = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  exact hθ (Circle.ext (by simpa [sub_eq_zero] using (smul_eq_zero.1 h2).resolve_right hψ))

omit [DecidableEq V] in
/-- **A state of definite charges in the image has total charge zero.** -/
theorem sum_eq_zero_of_hasAuxCharge {q : V → ℤ} {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ (GS.u1ExtensionRep c).physical) (hq : GS.HasAuxCharge c q (evalPhiZero E M χ))
    (hne : evalPhiZero E M χ ≠ 0) : ∑ v, q v = 0 :=
  GS.sum_eq_zero_of_hasAuxCharge_of_const c hq hne (GS.auxCharges_const_evalPhiZero c hχ)

omit [DecidableEq V] in
/-- **Surjectivity onto a state of definite charges of total charge zero.** On a lattice with a
path `p v` from every vertex to a root, a physical state `ψ` of the original theory with
auxiliary charges `q`, `Σ_v q_v = 0`, is the evaluation at `φ = 0` of the physical state
`ψ ⊗ |k⟩` of the enlarged theory, `k = Σ_v q_v • flow(p v)`. This is the image of
`|ψ⟩ ↦ |Ψ⟩` of arXiv:1905.00652, `Psi` (lines 782–790), read through `ev`. -/
theorem exists_mem_physical_evalPhiZero_eq {r : V} (p : ∀ v, Λ.Path v r) {ψ : M}
    (hψ : ψ ∈ GS.physical) {q : V → ℤ} (hq : GS.HasAuxCharge c q ψ) (hsum : ∑ v, q v = 0) :
    ∃ χ ∈ (GS.u1ExtensionRep c).physical, evalPhiZero E M χ = ψ := by
  classical
  have hk : Λ.divergence (∑ v, q v • (p v).flow) = q :=
    funext (Lattice.divergence_sum_zsmul_flow p hsum)
  refine ⟨ψ ⊗ₜ ManyBody.basisVec ℂ (∑ v, q v • (p v).flow),
    GS.tmul_basisVec_mem_physical c hψ (by rwa [hk]), ?_⟩
  rw [evalPhiZero_tmul, phiZeroAll_basisVec, one_smul]

omit [DecidableEq V] in
/-- **The image of the physical states contains the physical states of total charge zero
spanned by states of definite charges**, on a lattice with a path from every vertex to a root. -/
theorem span_le_map_evalPhiZero_physical {r : V} (p : ∀ v, Λ.Path v r) :
    Submodule.span ℂ {ψ | ψ ∈ GS.physical ∧ ∃ q : V → ℤ, ∑ v, q v = 0 ∧ GS.HasAuxCharge c q ψ} ≤
      (GS.u1ExtensionRep c).physical.map (evalPhiZero E M) := by
  classical
  refine Submodule.span_le.2 fun ψ ⟨hψ, q, hsum, hq⟩ ↦ ?_
  obtain ⟨χ, hχ, rfl⟩ := GS.exists_mem_physical_evalPhiZero_eq c p hψ hq hsum
  exact Submodule.mem_map_of_mem hχ

/-! ### The kernel of the evaluation -/

/-- The flux transformation is diagonal in the flux basis: the coefficient of `|k⟩` is multiplied
by `(∏_v a_v^{div_v k})⁻¹`. -/
theorem repr_auxFlux (a : V → Circle) (x : FluxSpace E) (k : E → ℤ) :
    (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).repr
        (auxFlux Λ AuxiliaryU1.link (fluxSite E) (fluxSite_commute E) a x) k =
      (((chargeChar (Λ.divergence k) a)⁻¹ : Circle) : ℂ) *
        (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).repr x k := by
  have h := (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).ext
    (f₁ := (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).coord k ∘ₗ
      auxFlux Λ AuxiliaryU1.link (fluxSite E) (fluxSite_commute E) a)
    (f₂ := (((chargeChar (Λ.divergence k) a)⁻¹ : Circle) : ℂ) •
      (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ).coord k) fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.coord_apply, ManyBody.basisVecBasis_apply, auxFlux_basisVec, map_smul,
        ← ManyBody.basisVecBasis_apply, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        smul_eq_mul]
      by_cases hjk : j = k
      · rw [hjk]
      · simp [hjk]
  exact LinearMap.congr_fun h x

/-- The coefficients of `(X ⊗ Θ_flux(a)) x` in the flux basis. -/
theorem equivFinsupp_tensorRep_auxFlux (X : Module.End ℂ M) (a : V → Circle)
    (x : M ⊗[ℂ] FluxSpace E) (k : E → ℤ) :
    TensorProduct.equivFinsuppOfBasisRight (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ)
        (tensorRep M E (X ⊗ₜ auxFlux Λ AuxiliaryU1.link (fluxSite E) (fluxSite_commute E) a) x) k =
      (((chargeChar (Λ.divergence k) a)⁻¹ : Circle) : ℂ) •
        X (TensorProduct.equivFinsuppOfBasisRight (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ) x k)
    := by
  induction x using TensorProduct.inductionOn with
  | tmul m y =>
    rw [tensorRep, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, repr_auxFlux, map_smul,
      smul_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, smul_add]

/-- **The components of a physical state have the charges of their fluxes**: if
`χ = Σ_k m_k ⊗ |k⟩` is physical, then `m_k` has auxiliary charges `div k`. -/
theorem hasAuxCharge_equivFinsupp {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ (GS.u1ExtensionRep c).physical) (k : E → ℤ) :
    GS.HasAuxCharge c (Λ.divergence k)
      (TensorProduct.equivFinsuppOfBasisRight (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ) χ k) := by
  intro a
  have h := congrArg (fun y ↦ TensorProduct.equivFinsuppOfBasisRight
    (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ) y k)
    (((GS.u1ExtensionRep c).mem_physical_iff χ).1 hχ (fun v ↦ ((1 : G), a v)))
  simp only [coe_map_gauge, coe_auxExtension_gauge_inr, equivFinsupp_tensorRep_auxFlux] at h
  conv_rhs => rw [← h]
  rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]

omit [DecidableEq E] in
/-- The evaluation at `φ = 0` is the sum of the components in the flux basis. -/
theorem evalPhiZero_eq_sum (χ : M ⊗[ℂ] FluxSpace E) :
    evalPhiZero E M χ =
      (TensorProduct.equivFinsuppOfBasisRight (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ) χ).sum
        fun _ m ↦ m := by
  set 𝒞 := ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisRight 𝒞).symm_apply_apply χ,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalPhiZero_tmul, ManyBody.basisVecBasis_apply, phiZeroAll_basisVec, one_smul]

omit [DecidableEq V] in
/-- **On a forest the evaluation at `φ = 0` has no kernel on the physical states**: the
components `m_k` of a physical state have the charges `div k`, pairwise distinct on a forest, and
their sum `ev χ` vanishes only if all of them do. -/
theorem eq_zero_of_evalPhiZero_eq_zero (hΛ : Λ.IsForest) {χ : M ⊗[ℂ] FluxSpace E}
    (hχ : χ ∈ (GS.u1ExtensionRep c).physical) (h0 : evalPhiZero E M χ = 0) : χ = 0 := by
  classical
  set 𝒞 := ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ
  set b := TensorProduct.equivFinsuppOfBasisRight 𝒞 χ with hb
  have hinj : Set.InjOn (fun (k : E → ℤ) (a : V → Circle) ↦
      ((chargeChar (Λ.divergence k) a : Circle) : ℂ)) b.support := by
    intro k _ k' _ hkk'
    refine hΛ.divergence_injective (chargeChar_injective (funext fun a ↦ ?_))
    exact Subtype.ext (congrFun hkk' a)
  have hzero := eq_zero_of_sum_eq_zero_of_weight
    (fun a ↦ (GS.auxCharges c a : Module.End ℂ M)) _ hinj
    (m := b) (fun k a ↦ GS.hasAuxCharge_equivFinsupp c hχ k a)
    (by rw [← h0, evalPhiZero_eq_sum, Finsupp.sum])
  have hb0 : b = 0 := Finsupp.ext fun k ↦ by
    by_cases hk : k ∈ b.support
    · exact hzero k hk
    · simpa using hk
  rw [← (TensorProduct.equivFinsuppOfBasisRight 𝒞).map_eq_zero_iff, ← hb, hb0]

omit [DecidableEq V] in
/-- **The evaluation at `φ = 0` is injective on the physical states of a forest**: on a lattice
without cycles, such as a chain with open boundaries, it identifies the physical states of the
enlarged theory with their image, the isomorphism of arXiv:1905.00652, lines 828–833. -/
theorem injOn_evalPhiZero_physical (hΛ : Λ.IsForest) :
    Set.InjOn (evalPhiZero E M) (GS.u1ExtensionRep c).physical := by
  classical
  intro χ hχ χ' hχ' h
  rw [← sub_eq_zero]
  refine GS.eq_zero_of_evalPhiZero_eq_zero c hΛ (Submodule.sub_mem _ hχ hχ') ?_
  rw [map_sub, h, sub_self]

/-- **The kernel on a lattice with a cycle**: for a closed path `p` of positive length following
no link twice, a nonzero physical state `ψ` with charges `div k` gives the nonzero physical state
`ψ ⊗ (|k⟩ - |k + flow p⟩)` of the enlarged theory, a flux around `p`, whose evaluation at `φ = 0`
vanishes. -/
theorem evalPhiZero_cycle_eq_zero {ψ : M} (hψ : ψ ∈ GS.physical) (hψ0 : ψ ≠ 0) {k : E → ℤ}
    (hk : GS.HasAuxCharge c (Λ.divergence k) ψ) {x : V} {p : Λ.Path x x} (hpos : 0 < p.length)
    (hcard : p.links.card = p.length) :
    ψ ⊗ₜ[ℂ] (ManyBody.basisVec ℂ k - ManyBody.basisVec ℂ (k + p.flow)) ∈
        (GS.u1ExtensionRep c).physical ∧
      ψ ⊗ₜ[ℂ] (ManyBody.basisVec ℂ k - ManyBody.basisVec ℂ (k + p.flow)) ≠ 0 ∧
      evalPhiZero E M (ψ ⊗ₜ[ℂ] (ManyBody.basisVec ℂ k - ManyBody.basisVec ℂ (k + p.flow))) = 0 := by
  have hdiv : Λ.divergence (k + p.flow) = Λ.divergence k :=
    funext fun v ↦ by rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [TensorProduct.tmul_sub]
    exact Submodule.sub_mem _ (GS.tmul_basisVec_mem_physical c hψ hk)
      (GS.tmul_basisVec_mem_physical c hψ (by rwa [hdiv]))
  · intro h
    have hne : k ≠ k + p.flow := fun h' ↦
      Lattice.Path.flow_ne_zero hpos hcard (by simpa using (congrArg (· - k) h').symm)
    have h1 := congrArg (fun y ↦ TensorProduct.equivFinsuppOfBasisRight
      (ManyBody.basisVecBasis ℂ fun _ : E ↦ ℤ) y k) h
    simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_zero,
      Finsupp.zero_apply, ← ManyBody.basisVecBasis_apply, map_sub, Module.Basis.repr_self,
      Finsupp.sub_apply, Finsupp.single_apply, hne.symm, ite_true, ite_false] at h1
    exact hψ0 (by simpa using h1)
  · rw [TensorProduct.tmul_sub, map_sub, evalPhiZero_tmul, evalPhiZero_tmul, phiZeroAll_basisVec,
      phiZeroAll_basisVec, sub_self]

/-- **`ev` is injective on the physical states exactly on forests**, when the original theory has
a nonzero physical state of definite charges `div k` for some flux `k` (for instance the state
without fermions and `k = 0`). On a forest this is the isomorphism of arXiv:1905.00652,
lines 828–833; on a lattice with a cycle the isomorphism fails. -/
theorem injOn_evalPhiZero_physical_iff {ψ : M} (hψ : ψ ∈ GS.physical) (hψ0 : ψ ≠ 0)
    {k : E → ℤ} (hk : GS.HasAuxCharge c (Λ.divergence k) ψ) :
    Set.InjOn (evalPhiZero E M) (GS.u1ExtensionRep c).physical ↔ Λ.IsForest := by
  refine ⟨fun hinj ↦ ?_, GS.injOn_evalPhiZero_physical c⟩
  by_contra hΛ
  simp only [Lattice.IsForest, not_forall] at hΛ
  obtain ⟨x, p, hcard, hpos⟩ := hΛ
  obtain ⟨hmem, hne, hev⟩ :=
    GS.evalPhiZero_cycle_eq_zero c hψ hψ0 hk (Nat.pos_of_ne_zero hpos) hcard
  exact hne (hinj hmem (Submodule.zero_mem _) (by rw [hev, map_zero]))

end GaugeSystem

end LGT
