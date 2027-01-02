/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OnSiteDynamics
import LGTLean.Net.StatesProjection

/-!
# The C*-algebra of the quasi-local operators and its dynamics

Let `𝔼` be a set of sites, possibly infinite, and `κ` the set of labels at a site. On the Hilbert
space `ℓ²(𝔼 → κ)` (`ManyBody.ConfigL2 𝔼 κ`) the operators on finitely many sites form the net
`ManyBody.configNet 𝔼 κ`, and the closure of their union in the operator norm is the quasi-local
algebra `(configNet 𝔼 κ).quasiLocal`. Here this algebra, which is defined as a subalgebra, is made a
C*-algebra with its spectral order, so that the theory of states applies.

A decaying potential `Φ` (`ManyBody.IsDecayingPotential`) and on-site energies `E : 𝔼 → κ → ℝ`,
possibly unbounded, define a dynamics `τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}` of the quasi-local
algebra by `LGTLean/Net/OnSiteDynamics.lean`. This file restates it as a `*`-homomorphism of the
C*-algebra, and shows that a bijection of the site sets maps one quasi-local algebra into the other.

## Main definitions

* `ManyBody.quasiLocalStarAlgebra 𝔼 κ`: the quasi-local operators as a `*`-subalgebra.
* `ManyBody.IsDecayingPotential.starDynamics`: the `*`-homomorphism `τ_t`.

## Main results

* `ManyBody.relabelOperator_mem_quasiLocal`: a relabelling of the sites preserves quasi-locality.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

/-- **The C*-algebra of the quasi-local operators** on `ℓ²(𝔼 → κ)`: the norm closure of the
operators on finitely many sites, as a `*`-subalgebra of the bounded operators. -/
def quasiLocalStarAlgebra (𝔼 κ : Type*) : StarSubalgebra ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  { (configNet 𝔼 κ).quasiLocal with star_mem' := star_mem_configNet_quasiLocal }

variable {𝔼 κ : Type*}

theorem mem_quasiLocalStarAlgebra {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} :
    X ∈ quasiLocalStarAlgebra 𝔼 κ ↔ X ∈ (configNet 𝔼 κ).quasiLocal :=
  Iff.rfl

instance isClosed_quasiLocalStarAlgebra : IsClosed
    (quasiLocalStarAlgebra 𝔼 κ : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) :=
  (configNet 𝔼 κ).isClosed_quasiLocal

/-- The order of a C*-algebra: the positive elements are the `X* X`. -/
instance (priority := high) : PartialOrder (quasiLocalStarAlgebra 𝔼 κ) :=
  CStarAlgebra.spectralOrder _

instance (priority := high) : StarOrderedRing (quasiLocalStarAlgebra 𝔼 κ) :=
  CStarAlgebra.spectralOrderedRing _

variable [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

namespace IsDecayingPotential

variable (h : IsDecayingPotential Φ) (E : 𝔼 → κ → ℝ) (t : ℝ)

/-- The dynamics on the elements of the C*-algebra of the quasi-local operators. -/
private def dynamicsAux (X : quasiLocalStarAlgebra 𝔼 κ) : quasiLocalStarAlgebra 𝔼 κ :=
  ⟨(h.dynamics E t ⟨X.val, X.property⟩).val, (h.dynamics E t ⟨X.val, X.property⟩).property⟩

private theorem dynamicsAux_eq (X Y : quasiLocalStarAlgebra 𝔼 κ) (Z : (configNet 𝔼 κ).quasiLocal)
    (hZ : Z = ⟨X.val, X.property⟩) (hY : (h.dynamics E t Z).val = Y.val) :
    h.dynamicsAux E t X = Y :=
  Subtype.ext (by rw [← hY, hZ]; rfl)

/-- The dynamics `τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}` of a decaying potential with the on-site
energies `E`, as a `*`-homomorphism of the C*-algebra of the quasi-local operators to itself. -/
def starDynamics : quasiLocalStarAlgebra 𝔼 κ →⋆ₐ[ℂ] quasiLocalStarAlgebra 𝔼 κ where
  toFun := h.dynamicsAux E t
  map_one' := h.dynamicsAux_eq E t _ _ 1 rfl (by rw [map_one]; rfl)
  map_mul' X Y := h.dynamicsAux_eq E t _ _ (⟨X.val, X.property⟩ * ⟨Y.val, Y.property⟩) rfl
    (by rw [map_mul]; rfl)
  map_zero' := h.dynamicsAux_eq E t _ _ 0 rfl (by rw [map_zero]; rfl)
  map_add' X Y := h.dynamicsAux_eq E t _ _ (⟨X.val, X.property⟩ + ⟨Y.val, Y.property⟩) rfl
    (by rw [map_add]; rfl)
  commutes' r := h.dynamicsAux_eq E t _ _ (algebraMap ℂ _ r) rfl
    (by rw [AlgEquiv.commutes]; rfl)
  map_star' X := h.dynamicsAux_eq E t _ _ ⟨(star X).val, (star X).property⟩ rfl
    (h.dynamics_star E t (X := ⟨X.val, X.property⟩) rfl)

theorem starDynamics_apply (X : quasiLocalStarAlgebra 𝔼 κ) :
    (h.starDynamics E t X).val = (h.dynamics E t ⟨X.val, X.property⟩).val := rfl

end IsDecayingPotential

/-! ### Relabelling of the sites -/

/-- For a bijection `e : E ≃ E'` of site sets, the relabelling of a quasi-local operator on
`ℓ²(E → κ)` is a quasi-local operator on `ℓ²(E' → κ)`. -/
theorem relabelOperator_mem_quasiLocal {E E' : Type*} (e : E ≃ E')
    {X : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hX : X ∈ (configNet E κ).quasiLocal) :
    relabelOperator e X ∈ (configNet E' κ).quasiLocal := by
  rw [← SetLike.mem_coe, LocalNet.coe_quasiLocal] at hX ⊢
  have hcont : Continuous fun X : ConfigL2 E κ →L[ℂ] ConfigL2 E κ ↦ relabelOperator e X :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  refine map_mem_closure hcont hX fun O hO ↦ ?_
  obtain ⟨A, hA⟩ := Set.mem_iUnion.1 hO
  exact Set.mem_iUnion.2 ⟨_, relabelOperator_mem e hA⟩

end ManyBody

end
