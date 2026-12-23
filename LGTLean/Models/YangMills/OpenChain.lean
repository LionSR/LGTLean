/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.ChainTree
import LGTLean.Models.YangMills.Fermions
import LGTLean.Models.YangMills.ReducedHamiltonian
import LGTLean.Realization.RepresentationCharge

/-!
# The nonabelian gauge theory on an open chain without the gauge field

The theorems of `LGTLean.Models.YangMills.ReducedHamiltonian` for the open chain with the sites
`0, …, L` and the root `0`. The transformation `Θ` rotates the matter at the site `n` by the product
`u_0 ⋯ u_{n-1}` of the link variables to its left (`LGT.YangMills.value_removal_chainTree`). On the
states without total charge the electric energy `Σ_e κ E_e²` becomes

`κ Σ_e Σ_a (Σ_{n ≤ e} Q_n(T_a))² = -(κ/2) Σ_{n,m} |n - m| Σ_a Q_n(T_a) Q_m(T_a)`

(`LGT.YangMills.treeElectric_chainTree`, `LGT.YangMills.treeElectric_chainTree_eq_coulomb`); with
`κ = g²/2` the coefficient is `-g²/4`. The charges `Q_n` are those of any matter, so that static
charges are included as matter at their sites. The Hamiltonian with fermions in the defining
representation of any matrix group, for instance of `SU(N)`, becomes

`-(g²/4) Σ_{n,m} |n - m| Q_n · Q_m + Σ_n m_n ψ†_n ψ_n + Σ_n (ε_n ψ†_n ψ_{n+1} + ε'_n ψ†_{n+1} ψ_n)`

(`LGT.YangMills.fermionHamiltonian_chain`).

A chain with free ends has the Gauss law at every site, and the total charge must vanish. A boundary
field `R_0` in a representation of the group is a static charge at the site `0`; a boundary field
that is not restricted by a Gauss law leaves all states of the matter
(`LGT.YangMills.forall_gauge_eq_iff_of_tree`), and then the electric field of the link `e` is
the charge to its right, transported to the root (`LGT.YangMills.value_electric_embed`).

Source: arXiv:1805.05190, `thetamod`, `H`, `He` (lines 223–243) and appendix `app:Elim` up to `HQT`
(line 685).
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

open Schwinger (chain chainTree transport_chainTree flow_chainTree mem_links_chainTree)

section Chain

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {L : ℕ} {MM : Fin (L + 1) → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module 𝕜 (MM v)] {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}

/-- **The transformation `Θ` on the open chain** rotates the matter at the site `n` by the product
`u_0 u_1 ⋯ u_{n-1}` of the link variables to its left.
Source: arXiv:1805.05190, `thetamod`, line 227, and `tranf`, line 627. -/
theorem value_removal_chainTree (hρ : ∀ v, IsRegularRep D (matter v).representation)
    (u : Fin L → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : Fin L, Space D)) :
    value u (removal (chainTree L) hρ ψ) =
      PiTensorProduct.map (fun v ↦ (matter v).representation (Fin.partialProd u v))
        (value u ψ) := by
  rw [value_removal, transport_chainTree, coe_gauge_matterSystem]
  rfl

/-- **The distance on the chain**: `Σ_e (flow_v(e) - flow_w(e))² = |v - w|`. -/
theorem sum_flow_sub_sq_chainTree (v w : Fin (L + 1)) :
    ∑ e, ((((chainTree L).path v).flow e : 𝕜) - (((chainTree L).path w).flow e : 𝕜)) ^ 2 =
      (((v : ℤ) - w).natAbs : 𝕜) := by
  have key : ∀ v w : Fin (L + 1), v ≤ w →
      ∑ e, ((((chainTree L).path v).flow e : 𝕜) - (((chainTree L).path w).flow e : 𝕜)) ^ 2 =
        (((v : ℤ) - w).natAbs : 𝕜) := fun v w h ↦ by
    have h1 : ∀ e : Fin L,
        ((((chainTree L).path v).flow e : 𝕜) - (((chainTree L).path w).flow e : 𝕜)) ^ 2 =
          if (v : ℕ) ≤ e ∧ (e : ℕ) < w then 1 else 0 := fun e ↦ by
      have h' : (v : ℕ) ≤ w := h
      rw [flow_chainTree, flow_chainTree]
      simp only [Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun e _ ↦ h1 e, Fin.sum_univ_eq_sum_range
      (fun e ↦ if (v : ℕ) ≤ e ∧ e < w then (1 : 𝕜) else 0) L, Finset.sum_boole]
    congr 1
    have h2 : {e ∈ Finset.range L | (v : ℕ) ≤ e ∧ e < w} = Finset.Ico (v : ℕ) w := by
      ext e
      have := w.is_lt
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have h' : (v : ℕ) ≤ w := h
    rw [h2, Nat.card_Ico]
    omega
  rcases le_total v w with h | h
  · exact key v w h
  · rw [← Int.natAbs_neg, neg_sub, ← key w v h]
    exact Finset.sum_congr rfl fun e _ ↦ by ring

variable [CharZero 𝕜] {ι : Type*} [Fintype ι]
  {Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)}
  (hQ : ∀ v, IsCharge (matter v).representation (Q v)) (t : ι → lieAlgebra D)
  {m : ⨂[𝕜] v, MM v} (hm : m ∈ matterInvariants matter)

include hQ hm in
/-- **The electric energy of the open chain** on the states without total charge: the field of the
link `e` is the charge to its left, `Σ_e c_e E_e² ↦ Σ_e c_e Σ_a (Σ_{n ≤ e} Q_n(T_a))²`.
Source: arXiv:1805.05190, appendix `app:Elim`, lines 641–672. -/
theorem treeElectric_chainTree (c : Fin L → 𝕜) :
    treeElectric (chainTree L) Q c t m =
      ∑ e, c e • ∑ a, ((∑ v with v ≤ e.castSucc, siteEnd v (Q v (t a))) *
        ∑ v with v ≤ e.castSucc, siteEnd v (Q v (t a))) m := by
  simp only [treeElectric, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  have h0 := sum_charge_apply_eq_zero hQ hm (t a)
  have hc := commute_siteEnd_charge (Q := Q) (t a)
  have h1 : ∑ v with v ≤ e.castSucc, siteEnd v (Q v (t a)) =
      ∑ v, (if v ≤ e.castSucc then 1 else 0 : 𝕜) • siteEnd v (Q v (t a)) := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_filter]
  rw [h1, sum_smul_mul_self_apply hc _ h0, sum_smul_mul_self_apply hc _ h0]
  refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_)
  congr 1
  rw [flow_chainTree, flow_chainTree]
  simp only [← not_le]
  split_ifs <;> simp

include hQ hm in
/-- **The Coulomb interaction on the open chain**: on the states without total charge
`κ Σ_e E_e² ↦ -(κ/2) Σ_{n,m} |n - m| Σ_a Q_n(T_a) Q_m(T_a)`.
Source: arXiv:1805.05190, `He`, line 241, with `V_{n,m} = -|n - m|/2`. -/
theorem treeElectric_chainTree_eq_coulomb (κ : 𝕜) :
    treeElectric (chainTree L) Q (fun _ ↦ κ) t m =
      -(κ / 2) • ∑ v : Fin (L + 1), ∑ w : Fin (L + 1), (((v : ℤ) - w).natAbs : 𝕜) •
        (∑ a, siteEnd v (Q v (t a)) * siteEnd w (Q w (t a))) m := by
  rw [treeElectric_apply_eq_coulomb (chainTree L) hQ _ t hm]
  simp only [← Finset.mul_sum, sum_flow_sub_sq_chainTree, mul_smul, ← Finset.smul_sum]
  rw [← mul_smul]
  congr 1
  ring

end Chain

/-! ### Fermions -/

section Fermions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → lieAlgebra D}

theorem isCharge_fermions (v : V) :
    IsCharge (fermions V D v).representation (colourCharge V D v) :=
  FermionFock.isCharge_chargeHom D

variable (L) in
/-- The paths of the hopping terms between neighbouring sites, to the left and to the right. -/
def neighbourHops : Fin L ⊕ Fin L → Σ x y : Fin (L + 1), (chain L).Path x y
  | .inl e => ⟨_, _, .forward (Λ := chain L) e (.nil _)⟩
  | .inr e => ⟨_, _, .backward (Λ := chain L) e (.nil _)⟩

variable (t) in
/-- **The Hamiltonian of the fermions alone**:
`-(g²/4) Σ_{n,m} |n - m| Q_n · Q_m + Σ_n m_n ψ†_n ψ_n + Σ_n (ε_n ψ†_n ψ_{n+1} + ε'_n ψ†_{n+1} ψ_n)`. -/
def coulombHamiltonian (g2 : ℂ) (m : Fin (L + 1) → ℂ) (ε : Fin L ⊕ Fin L → ℂ) :
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock n) :=
  -(g2 / 4) • ∑ v : Fin (L + 1), ∑ w : Fin (L + 1), (((v : ℤ) - w).natAbs : ℂ) •
      ∑ a, siteEnd v (colourCharge _ D v (t a)) * siteEnd w (colourCharge _ D w (t a)) +
    ∑ v, m v • siteEnd v (FermionFock.oneBody 1) +
    ∑ e, (ε (.inl e) • ((matterSystem (fermions (Fin (L + 1)) D)).jwCreation (fun _ ↦ FermionFock.parity) e.castSucc ⬝ᵥ
          (matterSystem (fermions (Fin (L + 1)) D)).jwAnnihilation (fun _ ↦ FermionFock.parity) e.succ) +
        ε (.inr e) • ((matterSystem (fermions (Fin (L + 1)) D)).jwCreation (fun _ ↦ FermionFock.parity) e.succ ⬝ᵥ
          (matterSystem (fermions (Fin (L + 1)) D)).jwAnnihilation (fun _ ↦ FermionFock.parity) e.castSucc))

/-- **The gauge field of the open chain is eliminated**: on the gauge-invariant states
`Θ⁻¹(χ ⊗ 1)`, with `χ` a state of the fermions without total charge
(`LGT.YangMills.physicalEquivOfTree`), the Kogut–Susskind Hamiltonian acts as the Hamiltonian of
fermions with a Coulomb interaction linear in the distance. The group is any matrix group with
normalized generators `T_a`, for instance `SU(N)`.
Source: arXiv:1805.05190, `H`, `He` (lines 230–243) and `HQT` (line 685). -/
theorem fermionHamiltonian_chain (ht : IsColourBasis t) (g2 : ℂ) (m : Fin (L + 1) → ℂ)
    (ε : Fin L ⊕ Fin L → ℂ) {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock n}
    (hχ : χ ∈ matterInvariants (fermions (Fin (L + 1)) D)) :
    fermionHamiltonian (chain L) ht g2 (P := Empty) Empty.elim m (neighbourHops L) ε
        ((removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm (constant χ)) =
      (removal (chainTree L) fun v ↦ (isCharge_fermions v).isRegularRep).symm
        (constant (coulombHamiltonian t g2 m ε χ)) := by
  refine (fermionicHamiltonian_removal_symm_constant (chainTree L) _ isCharge_fermions ht
    (c := fun _ ↦ g2 / 2) (fun _ ↦ rfl) (fun _ ↦ FermionFock.parity_mem_invariants D)
      mem_links_chainTree χ).trans ?_
  refine congrArg (fun x ↦ (removal (chainTree L) _).symm (constant x)) ?_
  rw [treeHamiltonian, LinearMap.add_apply,
    treeElectric_chainTree_eq_coulomb isCharge_fermions t hχ, coulombHamiltonian]
  simp only [fermionCouplings, neighbourHops, Fintype.sum_sum_type, Finset.univ_eq_empty,
    Finset.sum_empty, zero_mul, zero_smul, zero_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 2
  ring

end Fermions

end YangMills

end LGT

end
