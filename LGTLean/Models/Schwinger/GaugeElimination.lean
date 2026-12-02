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
Schwinger model and

`H_eff = Σ_n f(Σ_{k ≤ n} Q_k) + Σ_n m_n N_n + x Σ_n (a†_n a_{n+1} + a†_{n+1} a_n)`,

with `f` the electric energy as a function of the flux; for integer flux and `f(l) = κ l²` the
electric term is the long-range interaction `Σ_n κ (Σ_{k ≤ n} Q_k)²`. The statement holds for
fluxes in any additive group, so it covers the `ℤ_M` theories as well.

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
* `LGT.Schwinger.integerHamiltonian_comp_embed` — the same for the untruncated `U(1)` theory with
  electric energy `κ l²`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-! ### The action of the terms on product basis states -/

theorem system_linkEmb_tensorBasis (e : Fin L) (K : Module.End 𝕜 (Λ →₀ 𝕜))
    (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) (y : Λ) (a : 𝕜)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (system χ u hc bg).linkEmb e K (tensorBasis 𝕜 occ l) =
      a • tensorBasis 𝕜 occ (Function.update l e y) :=
  GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : Fin L ↦ Λ)
    (XM := fun _ : Fin (L + 1) ↦ Bool) _ _ _ e K occ l y a hK

theorem system_matterEmb_tensorBasis (v : Fin (L + 1)) (K : Module.End 𝕜 (Bool →₀ 𝕜))
    (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) (b : Bool) (a : 𝕜)
    (hK : K (Finsupp.single (occ v) 1) = Finsupp.single b a) :
    (system χ u hc bg).matterEmb v K (tensorBasis 𝕜 occ l) =
      a • tensorBasis 𝕜 (Function.update occ v b) l :=
  GaugeSystem.tensor_matterEmb_tensorBasis (XL := fun _ : Fin L ↦ Λ)
    (XM := fun _ : Fin (L + 1) ↦ Bool) _ _ _ v K occ l b a hK

theorem fluxOperator_tensorBasis (e : Fin L) (f : Λ → 𝕜) (occ : Fin (L + 1) → Bool)
    (l : Fin L → Λ) :
    (system χ u hc bg).linkEmb e (fluxOperator f) (tensorBasis 𝕜 occ l) =
      f (l e) • tensorBasis 𝕜 occ l := by
  have h := system_linkEmb_tensorBasis χ u hc bg e (fluxOperator f) occ l (l e) (f (l e))
    (by simp only [fluxOperator, diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

theorem number_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).matterEmb v (number 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 1 else 0 : 𝕜) • tensorBasis 𝕜 occ l := by
  have h := system_matterEmb_tensorBasis χ u hc bg v (number 𝕜) occ l (occ v)
    (if occ v then 1 else 0) (number_single _ _)
  rwa [Function.update_eq_self] at h

theorem annihilate_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).matterEmb v (annihilate 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 1 else 0 : 𝕜) • tensorBasis 𝕜 (Function.update occ v false) l :=
  system_matterEmb_tensorBasis χ u hc bg v _ occ l false _ (by cases occ v <;> simp)

theorem create_tensorBasis (v : Fin (L + 1)) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).matterEmb v (create 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 0 else 1 : 𝕜) • tensorBasis 𝕜 (Function.update occ v true) l :=
  system_matterEmb_tensorBasis χ u hc bg v _ occ l true _ (by cases occ v <;> simp)

theorem raise_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).linkEmb e (raise u) (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (Function.update l e (l e + u)) := by
  rw [system_linkEmb_tensorBasis χ u hc bg e _ occ l (l e + u) 1 (raise_single _ _ _), one_smul]

theorem lower_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).linkEmb e (lower u) (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (Function.update l e (l e - u)) := by
  rw [system_linkEmb_tensorBasis χ u hc bg e _ occ l (l e - u) 1 (lower_single _ _ _), one_smul]

/-! ### The hopping terms -/

/-- The hopping term of the link `e` followed forwards: a particle moves from the target of `e`
to its source and the flux on `e` rises by one. -/
theorem hopping_forward (e : Fin L) :
    (system χ u hc bg).hopping
        (.forward e (.nil (Fin.succ e)) : (chain L).Path (Fin.castSucc e) (Fin.succ e)) =
      (system χ u hc bg).matterEmb (Fin.castSucc e) (create 𝕜) *
        ((system χ u hc bg).linkEmb e (raise u) *
          (system χ u hc bg).matterEmb (Fin.succ e) (annihilate 𝕜)) := by
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

/-- The hopping term of the link `e` followed backwards: a particle moves from the source of `e`
to its target and the flux on `e` falls by one. -/
theorem hopping_backward (e : Fin L) :
    (system χ u hc bg).hopping
        (.backward e (.nil (Fin.castSucc e)) : (chain L).Path (Fin.succ e) (Fin.castSucc e)) =
      (system χ u hc bg).matterEmb (Fin.succ e) (create 𝕜) *
        ((system χ u hc bg).linkEmb e (lower u) *
          (system χ u hc bg).matterEmb (Fin.castSucc e) (annihilate 𝕜)) := by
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

theorem hopping_forward_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).hopping
        (.forward e (.nil (Fin.succ e)) : (chain L).Path (Fin.castSucc e) (Fin.succ e))
        (tensorBasis 𝕜 occ l) =
      hopForwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopForwardCfg e occ) (Function.update l e (l e + u)) := by
  have hne : Fin.castSucc e ≠ Fin.succ e := (Fin.castSucc_lt_succ).ne
  rw [hopping_forward, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis,
    map_smul, raise_tensorBasis, map_smul, create_tensorBasis, smul_smul,
    Function.update_of_ne hne]
  rfl

theorem hopping_backward_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).hopping
        (.backward e (.nil (Fin.castSucc e)) : (chain L).Path (Fin.succ e) (Fin.castSucc e))
        (tensorBasis 𝕜 occ l) =
      hopBackwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopBackwardCfg e occ) (Function.update l e (l e - u)) := by
  have hne : Fin.succ e ≠ Fin.castSucc e := (Fin.castSucc_lt_succ).ne'
  rw [hopping_backward, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis,
    map_smul, lower_tensorBasis, map_smul, create_tensorBasis, smul_smul,
    Function.update_of_ne hne]
  rfl

/-- The flux in `Λ` determined by the Gauss law: the integer flux in units of `u`. -/
def fluxIn (occ : Fin (L + 1) → Bool) (e : Fin L) : Λ :=
  flux bg occ e • u

/-- After a forward hop with nonzero amplitude, the flux of the Gauss law is the old flux raised
by `u` on the link `e`. -/
theorem hopForwardAmp_smul_fluxIn (e : Fin L) (occ : Fin (L + 1) → Bool) :
    hopForwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopForwardCfg e occ)
          (Function.update (fluxIn u bg occ) e (fluxIn u bg occ e + u)) =
      hopForwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopForwardCfg e occ) (fluxIn u bg (hopForwardCfg e occ)) := by
  rcases h1 : occ (Fin.succ e) with _ | _
  · simp [hopForwardAmp, h1]
  · rcases h0 : occ (Fin.castSucc e) with _ | _
    · have h : fluxIn u bg (hopForwardCfg e occ) =
          Function.update (fluxIn u bg occ) e (fluxIn u bg occ e + u) := by
        funext e'
        rw [fluxIn, hopForwardCfg, flux_hopForward bg occ e h1 h0]
        by_cases he : e' = e
        · subst he
          simp [fluxIn, add_smul]
        · simp [fluxIn, he]
      rw [h]
    · simp [hopForwardAmp, h0]

/-- After a backward hop with nonzero amplitude, the flux of the Gauss law is the old flux
lowered by `u` on the link `e`. -/
theorem hopBackwardAmp_smul_fluxIn (e : Fin L) (occ : Fin (L + 1) → Bool) :
    hopBackwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopBackwardCfg e occ)
          (Function.update (fluxIn u bg occ) e (fluxIn u bg occ e - u)) =
      hopBackwardAmp 𝕜 e occ •
        tensorBasis 𝕜 (hopBackwardCfg e occ) (fluxIn u bg (hopBackwardCfg e occ)) := by
  rcases h1 : occ (Fin.castSucc e) with _ | _
  · simp [hopBackwardAmp, h1]
  · rcases h0 : occ (Fin.succ e) with _ | _
    · have h : fluxIn u bg (hopBackwardCfg e occ) =
          Function.update (fluxIn u bg occ) e (fluxIn u bg occ e - u) := by
        funext e'
        rw [fluxIn, hopBackwardCfg, flux_hopBackward bg occ e h1 h0]
        by_cases he : e' = e
        · subst he
          simp [fluxIn, sub_smul]
        · simp [fluxIn, he]
      rw [h]
    · simp [hopBackwardAmp, h0]

/-! ### The effective Hamiltonian and the embedding -/

/-- The map `W` from the matter alone to the gauge theory: the configuration `occ` goes to the
product basis state with occupations `occ` and the flux that the Gauss law determines. -/
def embed (𝕜 : Type*) [CommRing 𝕜] (u : Λ) (bg : Fin (L + 1) → ℤ) :
    ((Fin (L + 1) → Bool) →₀ 𝕜) →ₗ[𝕜] StateSpace 𝕜 Λ L :=
  Finsupp.linearCombination 𝕜 fun occ ↦ tensorBasis 𝕜 occ (fluxIn u bg occ)

@[simp]
theorem embed_single (occ : Fin (L + 1) → Bool) (a : 𝕜) :
    embed 𝕜 u bg (Finsupp.single occ a) = a • tensorBasis 𝕜 occ (fluxIn u bg occ) := by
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
def effectiveHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  diagEnd (fun occ ↦ ∑ e, f (fluxIn u bg occ e)) +
    (diagEnd (fun occ ↦ ∑ v, m v * if occ v then 1 else 0) +
      x • ∑ e, (hopForwardEff 𝕜 e + hopBackwardEff 𝕜 e))

/-- The Hamiltonian of the lattice Schwinger model as a sum of its terms. -/
theorem hamiltonian_eq (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian χ u hc bg x f m =
      ∑ e, (system χ u hc bg).linkEmb e (fluxOperator f) +
        (∑ v, (system χ u hc bg).matterEmb v (m v • number 𝕜) +
          x • ∑ e, ((system χ u hc bg).hopping
              (.forward e (.nil (Fin.succ e)) : (chain L).Path (Fin.castSucc e) (Fin.succ e)) +
            (system χ u hc bg).hopping
              (.backward e (.nil (Fin.castSucc e)) :
                (chain L).Path (Fin.succ e) (Fin.castSucc e)))) := by
  simp only [hamiltonian, LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
    Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, couplings, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add, Sum.elim_inl, Sum.elim_inr, Finset.smul_sum, smul_add,
    Finset.sum_add_distrib]

/-- **Elimination of the gauge field on an open chain.** The Hamiltonian of the lattice Schwinger
model maps the states in which the flux is the one determined by the Gauss law to one another,
and acts on them as the effective Hamiltonian of the matter alone: `H ∘ W = W ∘ H_eff`. The
fluxes form an arbitrary additive group; for integer flux the links are untruncated.
Source: arXiv:1305.3765v2, `eq:Hspin` and `eq:H`, lines 272–285. -/
theorem hamiltonian_comp_embed (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian χ u hc bg x f m ∘ₗ embed 𝕜 u bg =
      embed 𝕜 u bg ∘ₗ effectiveHamiltonian u bg x f m := by
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  have key : hamiltonian χ u hc bg x f m (tensorBasis 𝕜 occ (fluxIn u bg occ)) =
      embed 𝕜 u bg (effectiveHamiltonian u bg x f m (Finsupp.single occ 1)) := by
    simp only [hamiltonian_eq, effectiveHamiltonian, hopForwardEff, hopBackwardEff,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
      fluxOperator_tensorBasis, number_tensorBasis, hopping_forward_tensorBasis,
      hopping_backward_tensorBasis, diagEnd_single, shiftEnd_single, mul_one, map_add, map_sum,
      map_smul, embed_single, Finset.sum_smul, smul_smul, hopForwardAmp_smul_fluxIn,
      hopBackwardAmp_smul_fluxIn]
  have ha : (Finsupp.single occ a : (Fin (L + 1) → Bool) →₀ 𝕜) = a • Finsupp.single occ 1 := by
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, map_smul, key, ha, map_smul,
    map_smul]

/-- **Elimination of the gauge field in the lattice Schwinger model with integer flux**: for the
untruncated `U(1)` theory with electric energy `κ l²`, the effective Hamiltonian of the matter
has the electric term `Σ_n κ (Σ_{k ≤ n} Q_k)²`.
Source: arXiv:1305.3765v2, `eq:H`, lines 279–285. -/
theorem integerHamiltonian_comp_embed (c : G →* 𝕜ˣ) (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    integerHamiltonian c bg x κ m ∘ₗ embed 𝕜 (1 : ℤ) bg =
      embed 𝕜 (1 : ℤ) bg ∘ₗ effectiveHamiltonian (1 : ℤ) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m :=
  hamiltonian_comp_embed _ _ _ bg x _ m

end Schwinger

end LGT

end
