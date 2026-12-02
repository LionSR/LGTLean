/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Defs
import LGTLean.Models.Schwinger.Flux
import Mathlib.Algebra.Module.BigOperators

/-!
# Elimination of the gauge field in the lattice Schwinger model

On an open chain the Gauss law determines the flux on every link from the occupations of the
sites. The states in which every flux has this value are labelled by the occupations alone, and
the Hamiltonian maps them to one another. Restricted to them it is a Hamiltonian of the matter
alone, in which the electric term has become a long-range interaction between the charges.

Precisely, let `W` send the basis state `|occ⟩` of the matter to the product basis state
`|occ⟩ ⊗ |flux(occ)⟩`. Then `H ∘ W = W ∘ H_eff`, where `H` is the Hamiltonian of the lattice
Schwinger model with its untruncated links of integer flux and

`H_eff = Σ_n κ (Σ_{k ≤ n} Q_k)² + Σ_n m_n N_n + x Σ_n (a†_n a_{n+1} + a†_{n+1} a_n)`.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:H`, lines 279–285, where the
statement is asserted by citation; the hopping term there is `σ⁺_n σ⁻_{n+1} + σ⁻_n σ⁺_{n+1}`
and the electric term `Σ_n [ℓ + ½ Σ_{k ≤ n} ((-1)^k + σᶻ_k)]²`. The boundary field `ℓ` is part of
the background charge of the first site here.

## Main definitions

* `LGT.Schwinger.embed` — the map `W` from matter configurations to states of the gauge theory.
* `LGT.Schwinger.effectiveHamiltonian` — the Hamiltonian `H_eff` of the matter alone.

## Main results

* `LGT.Schwinger.hamiltonian_comp_embed` — **elimination of the gauge field**:
  `H ∘ W = W ∘ H_eff`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {L : ℕ}
  (bg : Fin (L + 1) → ℤ)

/-! ### The action of the terms on product basis states -/

theorem system_linkEmb_tensorBasis (e : Fin L) (K : Module.End 𝕜 (ℤ →₀ 𝕜))
    (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) (x : ℤ) (a : 𝕜)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single x a) :
    (system c bg).linkEmb e K (tensorBasis 𝕜 occ l) =
      a • tensorBasis 𝕜 occ (Function.update l e x) :=
  GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : Fin L ↦ ℤ)
    (XM := fun _ : Fin (L + 1) ↦ Bool) _ _ _ e K occ l x a hK

theorem system_matterEmb_tensorBasis (v : Fin (L + 1)) (K : Module.End 𝕜 (Bool →₀ 𝕜))
    (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) (b : Bool) (a : 𝕜)
    (hK : K (Finsupp.single (occ v) 1) = Finsupp.single b a) :
    (system c bg).matterEmb v K (tensorBasis 𝕜 occ l) =
      a • tensorBasis 𝕜 (Function.update occ v b) l :=
  GaugeSystem.tensor_matterEmb_tensorBasis (XL := fun _ : Fin L ↦ ℤ)
    (XM := fun _ : Fin (L + 1) ↦ Bool) _ _ _ v K occ l b a hK

theorem fluxOperator_tensorBasis (e : Fin L) (f : ℤ → 𝕜) (occ : Fin (L + 1) → Bool)
    (l : Fin L → ℤ) :
    (system c bg).linkEmb e (fluxOperator f) (tensorBasis 𝕜 occ l) =
      f (l e) • tensorBasis 𝕜 occ l := by
  have h := system_linkEmb_tensorBasis c bg e (fluxOperator f) occ l (l e) (f (l e))
    (by simp only [fluxOperator, diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

theorem number_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).matterEmb v (number 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 1 else 0 : 𝕜) • tensorBasis 𝕜 occ l := by
  have h := system_matterEmb_tensorBasis c bg v (number 𝕜) occ l (occ v)
    (if occ v then 1 else 0) (number_single _ _)
  rwa [Function.update_eq_self] at h

theorem annihilate_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).matterEmb v (annihilate 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 1 else 0 : 𝕜) • tensorBasis 𝕜 (Function.update occ v false) l :=
  system_matterEmb_tensorBasis c bg v _ occ l false _ (by cases occ v <;> simp)

theorem create_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).matterEmb v (create 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 0 else 1 : 𝕜) • tensorBasis 𝕜 (Function.update occ v true) l :=
  system_matterEmb_tensorBasis c bg v _ occ l true _ (by cases occ v <;> simp)

theorem raise_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).linkEmb e (raise (1 : ℤ)) (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (Function.update l e (l e + 1)) := by
  rw [system_linkEmb_tensorBasis c bg e _ occ l (l e + 1) 1 (raise_single _ _ _), one_smul]

theorem lower_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).linkEmb e (lower (1 : ℤ)) (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (Function.update l e (l e - 1)) := by
  rw [system_linkEmb_tensorBasis c bg e _ occ l (l e - 1) 1 (lower_single _ _ _), one_smul]

/-! ### The hopping terms -/

/-- The hopping term of the link `e` followed forwards: a particle moves from the target of `e`
to its source and the flux on `e` rises by one. -/
theorem hopping_forward (e : Fin L) :
    (system c bg).hopping
        (.forward e (.nil (Fin.succ e)) : (chain L).Path (Fin.castSucc e) (Fin.succ e)) =
      (system c bg).matterEmb (Fin.castSucc e) (create 𝕜) *
        ((system c bg).linkEmb e (raise (1 : ℤ)) *
          (system c bg).matterEmb (Fin.succ e) (annihilate 𝕜)) := by
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

/-- The hopping term of the link `e` followed backwards: a particle moves from the source of `e`
to its target and the flux on `e` falls by one. -/
theorem hopping_backward (e : Fin L) :
    (system c bg).hopping
        (.backward e (.nil (Fin.castSucc e)) : (chain L).Path (Fin.succ e) (Fin.castSucc e)) =
      (system c bg).matterEmb (Fin.succ e) (create 𝕜) *
        ((system c bg).linkEmb e (lower (1 : ℤ)) *
          (system c bg).matterEmb (Fin.castSucc e) (annihilate 𝕜)) := by
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

/-- The configuration after a particle has moved from the target of `e` to its source. -/
def hopForwardCfg (e : Fin L) (occ : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  Function.update (Function.update occ (Fin.succ e) false) (Fin.castSucc e) true

/-- The configuration after a particle has moved from the source of `e` to its target. -/
def hopBackwardCfg (e : Fin L) (occ : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  Function.update (Function.update occ (Fin.castSucc e) false) (Fin.succ e) true

/-- The amplitude of the forward hop: one if the target of `e` is occupied and its source
empty, zero otherwise. -/
def hopForwardAmp (𝕜 : Type*) [CommRing 𝕜] (e : Fin L) (occ : Fin (L + 1) → Bool) : 𝕜 :=
  (if occ (Fin.succ e) then 1 else 0) * (if occ (Fin.castSucc e) then 0 else 1)

/-- The amplitude of the backward hop: one if the source of `e` is occupied and its target
empty, zero otherwise. -/
def hopBackwardAmp (𝕜 : Type*) [CommRing 𝕜] (e : Fin L) (occ : Fin (L + 1) → Bool) : 𝕜 :=
  (if occ (Fin.castSucc e) then 1 else 0) * (if occ (Fin.succ e) then 0 else 1)

theorem hopping_forward_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).hopping
        (.forward e (.nil (Fin.succ e)) : (chain L).Path (Fin.castSucc e) (Fin.succ e))
        (tensorBasis 𝕜 occ l) =
      hopForwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopForwardCfg e occ) (Function.update l e (l e + 1)) := by
  have hne : Fin.castSucc e ≠ Fin.succ e := (Fin.castSucc_lt_succ).ne
  rw [hopping_forward, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis,
    map_smul, raise_tensorBasis, map_smul, create_tensorBasis, smul_smul,
    Function.update_of_ne hne]
  rfl

theorem hopping_backward_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    (system c bg).hopping
        (.backward e (.nil (Fin.castSucc e)) : (chain L).Path (Fin.succ e) (Fin.castSucc e))
        (tensorBasis 𝕜 occ l) =
      hopBackwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopBackwardCfg e occ) (Function.update l e (l e - 1)) := by
  have hne : Fin.succ e ≠ Fin.castSucc e := (Fin.castSucc_lt_succ).ne'
  rw [hopping_backward, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis,
    map_smul, lower_tensorBasis, map_smul, create_tensorBasis, smul_smul,
    Function.update_of_ne hne]
  rfl

/-- After a forward hop with nonzero amplitude, the flux of the Gauss law is the old flux raised
by one on the link `e`. -/
theorem hopForwardAmp_smul_flux (e : Fin L) (occ : Fin (L + 1) → Bool) :
    hopForwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopForwardCfg e occ)
          (Function.update (flux bg occ) e (flux bg occ e + 1)) =
      hopForwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopForwardCfg e occ) (flux bg (hopForwardCfg e occ)) := by
  rcases h1 : occ (Fin.succ e) with _ | _
  · simp [hopForwardAmp, h1]
  · rcases h0 : occ (Fin.castSucc e) with _ | _
    · rw [hopForwardCfg, flux_hopForward bg occ e h1 h0]
    · simp [hopForwardAmp, h0]

/-- After a backward hop with nonzero amplitude, the flux of the Gauss law is the old flux
lowered by one on the link `e`. -/
theorem hopBackwardAmp_smul_flux (e : Fin L) (occ : Fin (L + 1) → Bool) :
    hopBackwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopBackwardCfg e occ)
          (Function.update (flux bg occ) e (flux bg occ e - 1)) =
      hopBackwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopBackwardCfg e occ) (flux bg (hopBackwardCfg e occ)) := by
  rcases h1 : occ (Fin.castSucc e) with _ | _
  · simp [hopBackwardAmp, h1]
  · rcases h0 : occ (Fin.succ e) with _ | _
    · rw [hopBackwardCfg, flux_hopBackward bg occ e h1 h0]
    · simp [hopBackwardAmp, h0]

/-! ### The effective Hamiltonian and the embedding -/

/-- The map `W` from the matter alone to the gauge theory: the configuration `occ` goes to the
product basis state with occupations `occ` and the flux that the Gauss law determines. -/
def embed (𝕜 : Type*) [CommRing 𝕜] (bg : Fin (L + 1) → ℤ) :
    ((Fin (L + 1) → Bool) →₀ 𝕜) →ₗ[𝕜] StateSpace 𝕜 L :=
  Finsupp.linearCombination 𝕜 fun occ ↦ tensorBasis 𝕜 occ (flux bg occ)

@[simp]
theorem embed_single (occ : Fin (L + 1) → Bool) (a : 𝕜) :
    embed 𝕜 bg (Finsupp.single occ a) = a • tensorBasis 𝕜 occ (flux bg occ) := by
  simp [embed, Finsupp.linearCombination_single]

/-- The forward hop on the matter alone: `a†_n a_{n+1}` for the link `e` from `n` to `n + 1`. -/
def hopForwardEff (𝕜 : Type*) [CommRing 𝕜] (e : Fin L) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  shiftEnd 𝕜 (hopForwardCfg e) * diagEnd (hopForwardAmp 𝕜 e)

/-- The backward hop on the matter alone: `a†_{n+1} a_n`. -/
def hopBackwardEff (𝕜 : Type*) [CommRing 𝕜] (e : Fin L) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  shiftEnd 𝕜 (hopBackwardCfg e) * diagEnd (hopBackwardAmp 𝕜 e)

/-- **The effective Hamiltonian of the matter alone**: the electric energy of the flux that the
Gauss law determines, a long-range interaction between the charges; the mass term; and the
hopping term without link variables. Source: arXiv:1305.3765v2, `eq:H`, lines 279–285. -/
def effectiveHamiltonian (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  diagEnd (fun occ ↦ ∑ e, κ * (flux bg occ e : 𝕜) ^ 2) +
    (diagEnd (fun occ ↦ ∑ v, m v * if occ v then 1 else 0) +
      x • ∑ e, (hopForwardEff 𝕜 e + hopBackwardEff 𝕜 e))

/-- The Hamiltonian of the lattice Schwinger model as a sum of its terms. -/
theorem hamiltonian_eq (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian c bg x κ m =
      ∑ e, (system c bg).linkEmb e (κ • fluxOperator fun l : ℤ ↦ (l : 𝕜) ^ 2) +
        (∑ v, (system c bg).matterEmb v (m v • number 𝕜) +
          x • ∑ e, ((system c bg).hopping
              (.forward e (.nil (Fin.succ e)) : (chain L).Path (Fin.castSucc e) (Fin.succ e)) +
            (system c bg).hopping
              (.backward e (.nil (Fin.castSucc e)) :
                (chain L).Path (Fin.succ e) (Fin.castSucc e)))) := by
  simp only [hamiltonian, LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
    Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, couplings, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add, Sum.elim_inl, Sum.elim_inr, Finset.smul_sum, smul_add,
    Finset.sum_add_distrib]

/-- **Elimination of the gauge field on an open chain.** The Hamiltonian of the lattice Schwinger
model, with untruncated links of integer flux, maps the states in which the flux is the one
determined by the Gauss law to one another, and acts on them as the effective Hamiltonian of the
matter alone: `H ∘ W = W ∘ H_eff`.
Source: arXiv:1305.3765v2, `eq:Hspin` and `eq:H`, lines 272–285. -/
theorem hamiltonian_comp_embed (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian c bg x κ m ∘ₗ embed 𝕜 bg = embed 𝕜 bg ∘ₗ effectiveHamiltonian bg x κ m := by
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  have key : hamiltonian c bg x κ m (tensorBasis 𝕜 occ (flux bg occ)) =
      embed 𝕜 bg (effectiveHamiltonian bg x κ m (Finsupp.single occ 1)) := by
    simp only [hamiltonian_eq, effectiveHamiltonian, hopForwardEff, hopBackwardEff,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
      fluxOperator_tensorBasis, number_tensorBasis, hopping_forward_tensorBasis,
      hopping_backward_tensorBasis, diagEnd_single, shiftEnd_single, mul_one, map_add, map_sum,
      map_smul, embed_single, Finset.sum_smul, smul_smul, hopForwardAmp_smul_flux,
      hopBackwardAmp_smul_flux]
  have ha : (Finsupp.single occ a : (Fin (L + 1) → Bool) →₀ 𝕜) = a • Finsupp.single occ 1 := by
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, map_smul, key, ha, map_smul,
    map_smul]

end Schwinger

end LGT

end
