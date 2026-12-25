/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaussLaw
import LGTLean.Reduction.ControlledPermutation
import Mathlib.Logic.Equiv.Bool

/-!
# The unitary removing hard-core matter from a `U(1)` lattice gauge theory

For integer flux and hard-core matter on any lattice, Zohar and Cirac remove the matter by the
unitary `𝒰 = Π_x σ_x(x)^{G(x)}`, with `G(x) = D(x) + s(x)` the Gauss charge: at every vertex the
matter is flipped when the Gauss charge is odd. On the product basis
`𝒰 |occ⟩ ⊗ |l⟩ = |occ'⟩ ⊗ |l⟩` with `occ' x = occ x` for even `G(x)` and `¬ occ x` for odd
`G(x)`, a permutation of the product basis, so `𝒰` is unitary, and it is the product of the
commuting local factors `σ_x(x)^{G(x)}` (`LGT.controlledMatterPerm_add`).

On a state satisfying the Gauss law `G(x) = n(x)`, the matter goes to the empty configuration:
`𝒰 W' = W₀`, with `W'` the map of `LGTLean.Models.FluxMatter.MatterElimination` and `W₀` sending
an admissible configuration of fluxes `l` to `|empty⟩ ⊗ |l⟩`. The Gauss charges are unchanged,
`σ_z(x)` goes to `(-1)^{G(x)} σ_z(x)` (`ztrans`), the transformed states have no particle and
satisfy `G(x)(G(x) - 1) = 0` (`GGG`), and the transformed Hamiltonian on them is the Hamiltonian
`H'` of the gauge field alone: `𝒰 H 𝒰† W₀ = W₀ H'`.

Source: Zohar and Cirac, arXiv:1905.00652v2, Section "Staggered Hard-Core Bosonic matter",
lines 341–402: `u(x) = σ_x(x)`, `𝒰(x) = σ_x(x)^{G(x)}`, `ztrans`, `GGG`, `n |ψ̃⟩ = 0`,
`spinintrans` and the final Hamiltonian; the general scheme `Uxdef`, `Udef`, `Utrans`,
lines 198–247.

**Local fix (order of the projectors in `Hspinphys`):** the Hamiltonian `H'` has the projectors
of the hopping term on the side of the configuration they describe, as in
`LGT.FluxMatter.fluxHamiltonian`; see `docs/paper-gaps/zc19_hardcore_projector_order.tex`.

## Main definitions

* `LGT.FluxMatter.matterRemoval` — the unitary `𝒰`.
* `LGT.FluxMatter.embedEmpty` — the map `W₀` to the states with no particle.
* `LGT.FluxMatter.gaussChargeOp` — the Gauss charge `G(x)` as an operator.

## Main results

* `LGT.FluxMatter.tensorPairing_matterRemoval` — `𝒰` is unitary.
* `LGT.FluxMatter.matterRemoval_comp_embedFlux` — **`Utrans`**: `𝒰 W' = W₀`.
* `LGT.FluxMatter.matterRemoval_mem_range_of_gaussLaw` — every state satisfying the Gauss law
  goes to a state with no particle.
* `LGT.FluxMatter.conj_matterRemoval_gaussChargeOp`, `LGT.FluxMatter.conj_matterRemoval_sigmaZ` —
  `𝒰 G 𝒰† = G` and `ztrans`.
* `LGT.FluxMatter.number_comp_embedEmpty`, `LGT.FluxMatter.gaussCharge_constraint_comp_embedEmpty`
  — `n |ψ̃⟩ = 0` and `GGG`.
* `LGT.FluxMatter.conj_matterRemoval_hamiltonian_comp_embedEmpty` — the final Hamiltonian.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

variable (𝕜) in
/-- **The unitary removing the matter**, `𝒰 = Π_x σ_x(x)^{G(x)}`: the occupation of every
vertex is flipped `G(x)` times, `G(x)` the Gauss charge of the fluxes. Source:
arXiv:1905.00652v2, lines 341–347. -/
def matterRemoval : StateSpace 𝕜 ℤ V E ≃ₗ[𝕜] StateSpace 𝕜 ℤ V E :=
  tensorPerm 𝕜 (controlledMatterPerm (fun _ : E ↦ ℤ) (fun _ : V ↦ Equiv.boolNot)
    fun v l ↦ gaussCharge Λ s l v)

/-- The flip `σ_x^k` of an occupation: the identity for even `k`, the flip for odd `k`. -/
theorem boolNot_zpow_apply (k : ℤ) (b : Bool) :
    (Equiv.boolNot ^ k) b = if Even k then b else !b := by
  rw [zpow_apply_of_involutive _ (fun b ↦ Bool.not_not b)]
  rfl

omit [DecidableEq E] in
theorem matterRemoval_tensorBasis (occ : V → Bool) (l : E → ℤ) :
    matterRemoval 𝕜 Λ s (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 (fun v ↦ if Even (gaussCharge Λ s l v) then occ v else !occ v) l := by
  simp only [matterRemoval, tensorPerm_tensorBasis, controlledMatterPerm_apply,
    boolNot_zpow_apply]

omit [DecidableEq E] in
/-- **`𝒰` is unitary**: it preserves the `ℓ²` pairing of the product basis. -/
theorem tensorPairing_matterRemoval [StarRing 𝕜] (φ ψ : StateSpace 𝕜 ℤ V E) :
    tensorPairing 𝕜 (matterRemoval 𝕜 Λ s φ) (matterRemoval 𝕜 Λ s ψ) = tensorPairing 𝕜 φ ψ :=
  tensorPairing_tensorPerm _ φ ψ

variable (𝕜) in
/-- The map `W₀` from the gauge field alone to the states with no particle: an admissible
configuration of fluxes `l` goes to `|empty⟩ ⊗ |l⟩`. -/
def embedEmpty : (AdmissibleFlux Λ s →₀ 𝕜) →ₗ[𝕜] StateSpace 𝕜 ℤ V E :=
  Finsupp.linearCombination 𝕜 fun l ↦ tensorBasis 𝕜 (fun _ ↦ false) l.val

omit [DecidableEq E] [Fintype V] in
@[simp]
theorem embedEmpty_single (l : AdmissibleFlux Λ s) (a : 𝕜) :
    embedEmpty 𝕜 Λ s (Finsupp.single l a) = a • tensorBasis 𝕜 (fun _ ↦ false) l.val := by
  simp only [embedEmpty, Finsupp.linearCombination_single]

omit [DecidableEq E] in
/-- **The matter is removed from the Gauss-law states** (`Utrans`): `𝒰` sends
`|occ(l)⟩ ⊗ |l⟩` to `|empty⟩ ⊗ |l⟩` for every admissible configuration `l`, since
`σ_x^{n} |n⟩ = |0⟩` (`udef0`) and `G(x) = n(x)`. Source: arXiv:1905.00652v2, lines 202–247 and
341–371. -/
theorem matterRemoval_comp_embedFlux :
    (matterRemoval 𝕜 Λ s).toLinearMap ∘ₗ embedFlux 𝕜 Λ s = embedEmpty 𝕜 Λ s := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have h := controlledMatterPerm_apply_of_gaussLaw (XL := fun _ : E ↦ ℤ)
    (fun _ : V ↦ Equiv.boolNot) (fun v l ↦ gaussCharge Λ s l v)
    (fun _ b ↦ if b then 1 else 0) (fun _ ↦ false)
    (fun _ b ↦ by cases b <;> simp) (occOf Λ s l.val) l.val
    (fun v ↦ by rcases l.property v with h | h <;> simp [occOf, h])
  rw [LinearMap.comp_apply, embedFlux_single, LinearEquiv.coe_toLinearMap, map_smul, matterRemoval,
    tensorPerm_tensorBasis, h, embedEmpty_single]

/-- **Every state satisfying the Gauss law goes to a state with no particle**: over a field of
characteristic zero, a state on which the Gauss law holds at every vertex is sent by `𝒰` into
the range of `W₀`. Source: arXiv:1905.00652v2, `Utrans`, lines 202–247. -/
theorem matterRemoval_mem_range_of_gaussLaw [IsDomain 𝕜] [CharZero 𝕜]
    (ψ : StateSpace 𝕜 ℤ V E) (hψ : ∀ v, gaussOp c Λ s v ψ = 0) :
    matterRemoval 𝕜 Λ s ψ ∈ LinearMap.range (embedEmpty 𝕜 Λ s) := by
  obtain ⟨φ, rfl⟩ := mem_range_embedFlux_of_gaussLaw c Λ s ψ hψ
  exact ⟨φ, by rw [← matterRemoval_comp_embedFlux]; rfl⟩

omit [Fintype V] in
/-- **The transformed states have no particle**: `n(x) 𝒰 W' = 0`. Source: arXiv:1905.00652v2,
lines 369–371. -/
theorem number_comp_embedEmpty (v : V) :
    (system (integerPairing c) 1 (integerPairing_one c) Λ s).matterEmb v (number 𝕜) ∘ₗ
      embedEmpty 𝕜 Λ s = 0 := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  rw [LinearMap.comp_apply, embedEmpty_single, map_smul, number_tensorBasis]
  simp

/-! ### The transformation of the operators -/

variable (𝕜) in
/-- The Gauss charge `G(x) = D(x) + s(x)` of the vertex `x`, as an operator diagonal in the
product basis. Source: arXiv:1905.00652v2, `Gdef`. -/
def gaussChargeOp (v : V) : Module.End 𝕜 (StateSpace 𝕜 ℤ V E) :=
  tensorDiag 𝕜 (XM := fun _ : V ↦ Bool) (XL := fun _ : E ↦ ℤ) fun p ↦
    (gaussCharge Λ s p.2 v : 𝕜)

/-- The Gauss-law operator is `G(x) - n(x)`. -/
theorem gaussOp_eq (v : V) :
    gaussOp c Λ s v = gaussChargeOp 𝕜 Λ s v -
      (system (integerPairing c) 1 (integerPairing_one c) Λ s).matterEmb v (number 𝕜) :=
  (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).ext fun p ↦ by
    rw [tensorBasisBasis_apply, gaussOp_tensorBasis, LinearMap.sub_apply, gaussChargeOp,
      tensorDiag_tensorBasis, number_tensorBasis, Int.cast_sub]
    split_ifs <;> (push_cast; module)

omit [DecidableEq E] in
/-- **The Gauss charges are unchanged** by `𝒰`. Source: arXiv:1905.00652v2, line 347. -/
theorem conj_matterRemoval_gaussChargeOp (v : V) :
    (matterRemoval 𝕜 Λ s).conj (gaussChargeOp 𝕜 Λ s v) = gaussChargeOp 𝕜 Λ s v :=
  conj_controlledMatter_linkDiag _ _ fun l ↦ (gaussCharge Λ s l v : 𝕜)

/-- **`ztrans`**: `𝒰 σ_z(x) 𝒰† = (-1)^{G(x)} σ_z(x)`, with `σ_z = 2 n - 1` and
`(-1)^{G(x)}` the operator diagonal in the product basis. Source: arXiv:1905.00652v2,
line 347. -/
theorem conj_matterRemoval_sigmaZ (v : V) :
    (matterRemoval 𝕜 Λ s).conj
        ((system (integerPairing c) 1 (integerPairing_one c) Λ s).matterEmb v
          (diagEnd fun b ↦ if b then 1 else -1)) =
      tensorDiag 𝕜 (XM := fun _ : V ↦ Bool) (XL := fun _ : E ↦ ℤ)
          (fun p ↦ if Even (gaussCharge Λ s p.2 v) then 1 else -1) *
        (system (integerPairing c) 1 (integerPairing_one c) Λ s).matterEmb v
          (diagEnd fun b ↦ if b then 1 else -1) := by
  have hz : (system (integerPairing c) 1 (integerPairing_one c) Λ s).matterEmb v
      (diagEnd fun b ↦ if b then (1 : 𝕜) else -1) =
      tensorDiag 𝕜 (XM := fun _ : V ↦ Bool) (XL := fun _ : E ↦ ℤ)
        (fun p ↦ if p.1 v then 1 else -1) :=
    eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ by
      have h := matterEmb_tensorBasis (integerPairing c) 1 (integerPairing_one c) Λ s v
        (diagEnd fun b ↦ if b then (1 : 𝕜) else -1) occ l (occ v)
        (if occ v then 1 else -1) (by rw [diagEnd_single, mul_one])
      rwa [Function.update_eq_self] at h
  rw [hz, matterRemoval, conj_tensorPerm_tensorDiag]
  refine (eq_tensorDiag_of_tensorBasis _ _ fun occ l ↦ ?_).symm
  rw [mul_apply_eq_comp, tensorDiag_tensorBasis, map_smul, tensorDiag_tensorBasis, smul_smul]
  simp only [Function.comp_apply, controlledMatterPerm_symm_apply, boolNot_zpow_apply,
    even_neg]
  split_ifs <;> simp_all <;> module

omit [DecidableEq E] in
/-- **`GGG`**: the transformed states satisfy `G(x)(G(x) - 1) = 0`, which is not implied by a
Gauss law any longer. Source: arXiv:1905.00652v2, `GGG`, lines 356–361. -/
theorem gaussCharge_constraint_comp_embedEmpty (v : V) :
    (gaussChargeOp 𝕜 Λ s v * (gaussChargeOp 𝕜 Λ s v - 1)) ∘ₗ embedEmpty 𝕜 Λ s = 0 := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  rw [LinearMap.comp_apply, embedEmpty_single, map_smul, mul_apply_eq_comp,
    LinearMap.sub_apply]
  rcases l.property v with h | h <;> simp [gaussChargeOp, h]

/-- **The final Hamiltonian** (lines 386–400): the transformed Hamiltonian on the states with no
particle is the Hamiltonian `H'` of the gauge field alone, `𝒰 H 𝒰† W₀ = W₀ H'`: the
Kogut–Susskind terms, the mass term as a function of the Gauss charges (`HMM`) and the hopping
term between projectors on the Gauss charges, in the corrected order. Source:
arXiv:1905.00652v2, `spinintrans` and lines 383–400. -/
theorem conj_matterRemoval_hamiltonian_comp_embedEmpty (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → ℤ → 𝕜)
    (m : V → 𝕜) (t t' : E → 𝕜) :
    (matterRemoval 𝕜 Λ s).conj
        (hamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t t') ∘ₗ
        embedEmpty 𝕜 Λ s =
      embedEmpty 𝕜 Λ s ∘ₗ fluxHamiltonian hloop plaq β f m t t' := by
  rw [← matterRemoval_comp_embedFlux]
  refine LinearMap.ext fun φ ↦ ?_
  have h := LinearMap.congr_fun (hamiltonian_comp_embedFlux c hloop plaq β f m t t') φ
  simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h ⊢
  rw [h]

end FluxMatter

end LGT

end
