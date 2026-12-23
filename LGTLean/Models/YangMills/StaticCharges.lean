/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ReducedHamiltonian
import LGTLean.Realization.SpinDecoupling

/-!
# Two static charges of `SU(2)`

On a tree, and in particular on the open chain, the gauge field of a Kogut–Susskind Hamiltonian is
eliminated by `Θ` (`LGTLean/Models/YangMills/ReducedHamiltonian.lean`). What remains is an operator
of the matter that is invariant under the constant gauge transformations. For `SU(2)` and two spins
`1/2` at different vertices, for instance two static charges, the transformations `V₁` and `V₂` of
`LGTLean/Realization/SpinDecoupling.lean` therefore apply: after `Θ`, `V₁` and `V₂` the operators
`σ₁^x` and `σ₂^z` are conserved.

The states of the matter that come from gauge-invariant states have no total charge. They satisfy
`U(-1) = 1`, so that the restriction in the statement on `σ₂^z` holds for all of them.

Source: arXiv:1805.05190v2, Section "Decoupling the static charges", lines 347–444.

## Main definitions

* `LGT.YangMills.twoSpins` — two spins `1/2` at two vertices, for any matter.
* `LGT.YangMills.decoupledHamiltonian` — the Hamiltonian in the new frame.

The fermions with two static charges are in `LGTLean/Models/YangMills/StaticFermions.lean`.

## Main results

* `LGT.YangMills.commute_decoupled_σ₁`, `LGT.YangMills.decoupled_σ₂` — the conserved quantities.
* `LGT.YangMills.fermionicHamiltonian_decoupled` — the Hamiltonian of the gauge theory in the new
  frame.
-/

open Matrix ManyBody SpinCover
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

/-! ### Any matter that contains two spins -/

section TwoSpins

variable {n : Type*} [Fintype n] [DecidableEq n] {D : specialUnitaryGroup (Fin 2) ℂ →* Matrix n n ℂ}
  {V : Type*} [DecidableEq V] [Fintype V] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]

/-- The matrices `s` form a spin `1/2` at a site: the gauge group rotates them by conjugation. -/
def IsSpin {F : Type*} [AddCommGroup F] [Module ℂ F] (m : Matter D (Module.End ℂ F))
    (s : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ F) : Prop :=
  ∀ g (a : Matrix (Fin 2) (Fin 2) ℂ), m.representation g * s a =
    s (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) * m.representation g

variable (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- The constant gauge transformations of the matter. -/
def constantGauge : specialUnitaryGroup (Fin 2) ℂ →* Module.End ℂ (⨂[ℂ] v, MM v) :=
  (Units.coeHom _).comp ((matterSystem matter).gauge.comp (Pi.constMonoidHom V _))

theorem constantGauge_mul_siteEnd {v : V} {s : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (MM v)}
    (hs : IsSpin (matter v) s) (g : specialUnitaryGroup (Fin 2) ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    constantGauge matter g * siteEnd v (s a) =
      siteEnd v (s (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ))) * constantGauge matter g := by
  have h1 : conjAlgEquiv ℂ ((matter v).charge g) (s a) =
      s (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) := conjAlgEquiv_eq_of_mul_eq (hs g a)
  have h := (matterSystem matter).conj_gauge_matterEmb (fun _ ↦ g) v (s a)
  rw [GaugeSystem.matterAct_apply] at h
  have h2 := h.trans (congrArg (siteEnd v) h1)
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h2
  exact h2

variable {matter}

/-- **Two spins `1/2` at different vertices**, with an invariant square root `N` of the constant
gauge transformation `-1`. For fermions `N` is `i^𝒩` (`LGT.YangMills.numberPhase`). -/
def twoSpins {v₁ v₂ : V} (hv : v₁ ≠ v₂)
    {s₁ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (MM v₁)} (h₁ : IsSpin (matter v₁) s₁)
    {s₂ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (MM v₂)} (h₂ : IsSpin (matter v₂) s₂)
    {N : Module.End ℂ (⨂[ℂ] v, MM v)} (hN : N * N = constantGauge matter fullTurn)
    (hNU : ∀ g, Commute N (constantGauge matter g)) (hN₁ : ∀ a, Commute N (siteEnd v₁ (s₁ a)))
    (hN₂ : ∀ a, Commute N (siteEnd v₂ (s₂ a))) : TwoSpins (Module.End ℂ (⨂[ℂ] v, MM v)) where
  U := constantGauge matter
  σ₁ := (siteEnd v₁).comp s₁
  σ₂ := (siteEnd v₂).comp s₂
  N := N
  commute_σ _ _ := commute_siteEnd hv _ _
  U_mul_σ₁ := constantGauge_mul_siteEnd matter h₁
  U_mul_σ₂ := constantGauge_mul_siteEnd matter h₂
  N_mul_self := hN
  commute_N_U := hNU
  commute_N_σ₁ := hN₁
  commute_N_σ₂ := hN₂

end TwoSpins

section Hamiltonian

variable {n : Type*} [Fintype n] [DecidableEq n] {D : specialUnitaryGroup (Fin 2) ℂ →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {P H : Type*} [Fintype P] [Fintype H]
  {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)}
  {Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)} {c : E → ℂ} {t : ι → lieAlgebra D}
  (hρ : ∀ v, IsRegularRep D (matter v).representation)
  (hQ : ∀ v, IsCharge (matter v).representation (Q v)) (ht : IsColourBasis t)
  (hK : ∀ e, K.electric e = c e • casimir t) (hτ : ∀ v, τ v ∈ (matter v).invariants)
  (hT : ∀ e, e ∈ T.links) {S : TwoSpins (Module.End ℂ (⨂[ℂ] v, MM v))}
  (hS : S.U = constantGauge matter) (hN : Commute (treeHamiltonian T K τ Q c t) S.N)

variable (K τ Q c t S) in
/-- **The Hamiltonian in the new frame**, `V₂ V₁ H V₁⁻¹ V₂⁻¹` for the Hamiltonian `H` of the matter
that the elimination of the gauge field leaves. -/
def decoupledHamiltonian : Module.End ℂ (⨂[ℂ] v, MM v) :=
  conjAlgEquiv ℂ S.decoupling (treeHamiltonian T K τ Q c t)

include hρ hQ ht hK hτ hT hS

theorem commute_treeHamiltonian_U (g : specialUnitaryGroup (Fin 2) ℂ) :
    Commute (treeHamiltonian T K τ Q c t) (S.U g) := by
  rw [hS]
  exact (commute_gauge_treeHamiltonian T hρ hQ ht hK hτ hT g).symm

include hN in
/-- **`σ₁^x` is conserved in the new frame.** Source: arXiv:1805.05190v2, lines 374–378. -/
theorem commute_decoupled_σ₁ :
    Commute (decoupledHamiltonian T K τ Q c t S) (S.σ₁ (pauli 0)) :=
  TwoSpins.commute_decoupling_σ₁ (commute_treeHamiltonian_U T hρ hQ ht hK hτ hT hS) hN

/-- **`σ₂^z` is conserved in the new frame** on the states invariant under `U(-1)`, for fermions
those with an even number of particles. Source: arXiv:1805.05190v2, lines 403–412. -/
theorem decoupled_σ₂ {m : ⨂[ℂ] v, MM v} (hm : S.U fullTurn m = m) :
    decoupledHamiltonian T K τ Q c t S (S.σ₂ (pauli 2) m) =
      S.σ₂ (pauli 2) (decoupledHamiltonian T K τ Q c t S m) := by
  have h1 : S.even m = (2 : ℂ) • m := by
    rw [TwoSpins.even, LinearMap.add_apply, hm, Module.End.one_apply, two_smul]
  have h := LinearMap.congr_fun (TwoSpins.decoupling_mul_σ₂
    (commute_treeHamiltonian_U T hρ hQ ht hK hτ hT hS)) m
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, h1,
    map_smul, map_smul, map_smul, map_smul] at h
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h

omit hS in
/-- **The Hamiltonian of the gauge theory in the new frame**:
`H Θ⁻¹ V₁⁻¹ V₂⁻¹ (m ⊗ 1) = Θ⁻¹ V₁⁻¹ V₂⁻¹ (H' m ⊗ 1)`. Source: arXiv:1805.05190v2, line 344 and
`HSU2dec`. -/
theorem fermionicHamiltonian_decoupled (m : ⨂[ℂ] v, MM v) :
    K.fermionicHamiltonian τ ((removal T hρ).symm (constant ((S.decoupling⁻¹).1 m))) =
      (removal T hρ).symm (constant ((S.decoupling⁻¹).1
        (decoupledHamiltonian T K τ Q c t S m))) := by
  rw [fermionicHamiltonian_removal_symm_constant T hρ hQ ht hK hτ hT, decoupledHamiltonian,
    conjAlgEquiv_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, mul_assoc,
    Units.inv_mul_cancel_left]

omit hρ hQ ht hK hτ hT in
/-- The states of the matter that come from gauge-invariant states satisfy the condition of
`LGT.YangMills.decoupled_σ₂` in the new frame. -/
theorem U_fullTurn_decoupling_apply {m : ⨂[ℂ] v, MM v} (hm : m ∈ matterInvariants matter) :
    S.U fullTurn (S.decoupling.1 m) = S.decoupling.1 m := by
  have h1 : S.U fullTurn m = m := by
    rw [hS]
    exact (mem_sector_one_iff _ _).1 hm fullTurn
  have h2 : Commute (S.U fullTurn) S.decoupling.1 := by
    have h3 : Commute S.even S.decoupling.1 :=
      (((commute_halfTurn S.J₂_mul_self S.commute_J₂_even).mul_left
        (commute_halfTurn S.J₁_mul_self S.commute_J₁_even))).symm
    have h4 := h3.sub_left (Commute.one_left _)
    rwa [TwoSpins.even, add_sub_cancel_left] at h4
  rw [← Module.End.mul_apply, h2.eq, Module.End.mul_apply, h1]

end Hamiltonian

end YangMills

end LGT

end
