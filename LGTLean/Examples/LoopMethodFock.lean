/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodTorus
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.FermionFockBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The loop method on the Fock space and the flux basis

The operators of the loop method (`LGT.LoopMethodSeries.FluxFermions`) are realized on
`Λ(ℂ^{σ × V}) ⊗ (ℤ^E →₀ ℂ)`, the Fock space of the auxiliary fermions tensored with the finitely
supported wave functions of the integer fluxes: the flux is not cut off and the electric energy is
unbounded. The penalty is diagonal in the occupation basis, so it has a reduced resolvent, and the
effective Hamiltonian of the source through fourth order holds on the filled states with given
static charges.

Source: Zohar, Cirac, Reznik, arXiv:1303.5040v3, lines 1031–1134.

## Main definitions

* `LGT.LoopMethodSeries.fockFlux` — the fermions and the gauge field.

## Main results

* `LGT.LoopMethodSeries.exists_resolvent` — the penalty has a reduced resolvent.
* `LGT.LoopMethodSeries.loopMethod_torus` — the Kogut–Susskind Hamiltonian of compact QED on the
  torus from the loop method, with the corrected renormalization of the electric energy, and the
  failure of the printed one.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace LoopMethodSeries

open FermionHopping FermionFock

variable (σ V E : Type*) [DecidableEq σ] [DecidableEq V]

/-- **The space of the loop method**: the Fock space of the fermions `ψ_{s,v}` tensored with the
finitely supported wave functions of the integer fluxes on the links. No flux is cut off. -/
abbrev FockFlux : Type _ :=
  Fock (σ × V) ⊗[ℂ] ((E → ℤ) →₀ ℂ)

theorem rTensor_commute_lTensor {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (f : Module.End ℂ A) (g : Module.End ℂ B) :
    Commute (LinearMap.rTensor B f) (LinearMap.lTensor A g) :=
  (LinearMap.rTensor_comp_lTensor ..).trans (LinearMap.lTensor_comp_rTensor ..).symm

/-- **The fermions and the gauge field of the loop method.** Source: arXiv:1303.5040v3,
lines 1037–1046, with unitary link operators (`N₀ → ∞`). -/
def fockFlux : FluxFermions σ V E (FockFlux σ V E) where
  c p := LinearMap.rTensor _ (FermionFock.c p)
  cdag p := LinearMap.rTensor _ (FermionFock.cdag p)
  shift :=
    { toFun w := LinearMap.lTensor _ (AbelianFlux.raise w.toAdd)
      map_one' := by
        ext1; ext; simp
      map_mul' w w' := by
        ext1; ext; simp [add_comm, add_left_comm] }
  field e := LinearMap.lTensor _ (diagEnd fun k ↦ (k e : ℂ))
  isCAR := by
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
      simp only [← LinearMap.rTensor_mul, ← LinearMap.rTensor_add]
    · rw [c_c, LinearMap.rTensor_zero]
    · rw [cdag_cdag, LinearMap.rTensor_zero]
    · rw [c_cdag]
      split_ifs
      · exact LinearMap.rTensor_id _ _
      · exact LinearMap.rTensor_zero _
  shift_mem w := mem_modeCommutant.2
    ⟨fun _ ↦ rTensor_commute_lTensor _ _, fun _ ↦ rTensor_commute_lTensor _ _⟩
  field_mem e := mem_modeCommutant.2
    ⟨fun _ ↦ rTensor_commute_lTensor _ _, fun _ ↦ rTensor_commute_lTensor _ _⟩
  commute_field e e' := by
    rw [Commute, SemiconjBy, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, diagEnd_mul,
      diagEnd_mul, mul_comm]
  field_mul_shift e w := by
    ext1; ext; simp [TensorProduct.tmul_add, ← TensorProduct.tmul_smul]

variable {σ V E}

section Basis

variable [Finite σ] [Finite V]

/-- **The occupation and flux basis**: `|t⟩ ⊗ |k⟩`, with the modes of `t` occupied and the integer
flux `k` on the links. -/
theorem exists_basis : ∃ b : Module.Basis (Finset (σ × V) × (E → ℤ)) ℂ (FockFlux σ V E),
    ∀ t k, (∀ p ∈ t, (fockFlux σ V E).cdag p (b (t, k)) = 0) ∧
      (∀ p ∉ t, (fockFlux σ V E).c p (b (t, k)) = 0) ∧
      ∀ e, (fockFlux σ V E).field e (b (t, k)) = (k e : ℂ) • b (t, k) := by
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite V
  let _ : LinearOrder (σ × V) := LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  refine ⟨(basis (σ × V)).tensorProduct (Finsupp.basisSingleOne), fun t k ↦
    ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun e ↦ ?_⟩⟩ <;>
    simp only [fockFlux, Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, Finsupp.coe_basisSingleOne, diagEnd_single]
  · have h := cdag_basis_of_mem hp
    rw [show FermionFock.cdag p (basis (σ × V) t) = 0 by convert h, TensorProduct.zero_tmul]
  · rw [c_basis_of_notMem hp, TensorProduct.zero_tmul]
  · rw [← TensorProduct.tmul_smul, Finsupp.smul_single, smul_eq_mul]

/-- The penalty has a reduced resolvent on the untruncated space. -/
theorem exists_resolvent (S : Finset (σ × V)) (l : ℂ) : ∃ P K, IsReducedResolvent
    (l • holes (fockFlux σ V E).c (fockFlux σ V E).cdag S) P K := by
  obtain ⟨b, hb⟩ := exists_basis (σ := σ) (V := V) (E := E)
  refine exists_isReducedResolvent b (w := fun i ↦ l * ∑ r ∈ S, if r ∈ i.1 then 0 else 1)
    fun ⟨t, k⟩ ↦ ?_
  rw [LinearMap.smul_apply, mul_smul, holes, LinearMap.sum_apply, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply]
  split_ifs with hr
  · have h := LinearMap.congr_fun ((fockFlux σ V E).isCAR.c_cdag r r) (b (t, k))
    rw [ite_eq_left rfl] at h
    simp only [LinearMap.add_apply, Module.End.mul_apply, (hb t k).1 r hr, map_zero, zero_add,
      Module.End.one_apply] at h
    rw [h, sub_self, zero_smul]
  · rw [(hb t k).2.1 r hr, map_zero, sub_zero, one_smul]

end Basis

/-! ### The torus -/

variable {L : ℕ} [NeZero L] (hL : 2 ∣ L)

/-- The static charges of the filled state with the flux `k`. -/
def staticCharge (k : (ZMod L × ZMod L) × Bool → ℤ) (v : ZMod L × ZMod L) : ℂ :=
  ((squareTorus L).divergence k v : ℤ) - if (torusRest hL v).isSome then 1 else 0

/-- For every flux `k` there is a filled state with the flux `k`, and it obeys the Gauss law. -/
theorem exists_mem_staticFilled (k : (ZMod L × ZMod L) × Bool → ℤ) :
    ∃ x ∈ (fockFlux (ZMod 2) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)).staticFilled hL
      (staticCharge hL k), x ≠ 0 ∧ ∀ e, (fockFlux _ _ _).field e x = (k e : ℂ) • x := by
  obtain ⟨b, hb⟩ := exists_basis (σ := ZMod 2) (V := ZMod L × ZMod L)
    (E := (ZMod L × ZMod L) × Bool)
  set F := fockFlux (ZMod 2) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
  obtain ⟨h1, h2, h3⟩ := hb (restModes (torusRest hL)) k
  have hf : b (restModes (torusRest hL), k) ∈ filled F.c F.cdag (restModes (torusRest hL)) :=
    mem_filled.2 ⟨h2, h1⟩
  refine ⟨_, (F.mem_staticFilled hL).2 ⟨hf, fun v ↦ ?_⟩, b.ne_zero _, h3⟩
  rw [FluxFermions.gauss, LinearMap.sub_apply, F.divergence_apply_of_field h3, F.sum_number_apply
    hf,
    ← sub_smul, staticCharge]

/-- **The loop method for compact QED on the torus, untruncated.** The penalty of strength `λ` has
a reduced resolvent; for every integer flux `k` there is a nonzero filled state with that flux that
obeys the Gauss law; on all filled states with the same static charges the effective Hamiltonian
through fourth order is, up to a constant, `(1 - 4 μ ε² / λ³) H_E - (2 ε⁴ / λ³) Σ_p (U_p + U_p†)`;
and with the coefficient printed for `δH_E` the fourth order is wrong for every choice of the
constant. Source: arXiv:1303.5040v3, lines 1031–1134.

**Local fix (coefficient of `δH_E`):** the source prints `δH_E = +(μ² ε² / λ³) Σ_e L_e²`; the
coefficient is `-4 μ² ε² / λ³`. See `docs/paper-gaps/zcr13_loop_electric_term.tex`. -/
theorem loopMethod_torus (h4 : 4 < L) {l ε μ : ℂ} (hl : l ≠ 0) (hμ : μ ≠ 0) (hε : ε ≠ 0) :
    let F := fockFlux (ZMod 2) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
    let V := F.electric μ + ε • F.hopping (squareTorus L)
    let W := ∑ v : ZMod L × ZMod L,
      (F.raiseBy (squarePlaquette v).flow + F.raiseBy (-(squarePlaquette v).flow))
    ∃ P K, IsReducedResolvent (l • holes F.c F.cdag (restModes (torusRest hL))) P K ∧
      ∀ k : (ZMod L × ZMod L) × Bool → ℤ,
        (∃ x ∈ F.staticFilled hL (staticCharge hL k), x ≠ 0 ∧ ∀ e, F.field e x = (k e : ℂ) • x) ∧
        (∃ C : ℂ, ∀ y ∈ F.staticFilled hL (staticCharge hL k),
          (EffectiveSeries.first P V + EffectiveSeries.second P K V +
              EffectiveSeries.third P K V + EffectiveSeries.fourth P K V) y =
            C • y + (1 - 4 * μ * ε ^ 2 / l ^ 3) • F.electric μ y -
              (2 * ε ^ 4 / l ^ 3) • W y) ∧
        ¬ ∃ C : ℂ, ∀ y ∈ F.staticFilled hL (staticCharge hL k),
          EffectiveSeries.fourth P K V y =
            C • y + (μ ^ 2 * ε ^ 2 / l ^ 3) • (∑ e, F.field e * F.field e) y -
              (2 * ε ^ 4 / l ^ 3) • W y := by
  intro F V W
  obtain ⟨P, K, hK⟩ := exists_resolvent (E := (ZMod L × ZMod L) × Bool)
    (restModes (torusRest hL)) l
  refine ⟨P, K, hK, fun k ↦ ⟨exists_mem_staticFilled hL k,
    ⟨_, fun y hy ↦ F.effective_torus hL h4 hK hl hy⟩, ?_⟩⟩
  obtain ⟨x, hx, hx0, hk⟩ := exists_mem_staticFilled hL k
  exact F.not_fourth_eq_printed hL h4 hK hl hμ hε hx hx0 hk

end LoopMethodSeries

end LGT
