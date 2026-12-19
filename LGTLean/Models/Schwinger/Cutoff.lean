/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaugeElimination
import LGTLean.Models.Schwinger.Truncation
import LGTLean.Realization.CutoffFlux

/-!
# The lattice Schwinger model with a flux cutoff

The links of the lattice Schwinger model are truncated to a set `K` of fluxes: the link variable
is the truncated raising operator, `|l⟩ ↦ |l + u⟩` when `l, l + u ∈ K` and `0` otherwise
(`LGT.AbelianFlux.cutoffLink`). The truncated model is still gauge invariant, and once the cutoff
contains every flux that the Gauss law produces, the elimination of the gauge field gives the
same effective Hamiltonian of the matter as for the untruncated links: `H_K ∘ W = W ∘ H_eff`.
For integer flux every Gauss-law flux is bounded by `fluxBound` (`LGT.Schwinger.abs_flux_le`), so
the cutoff `|l| ≤ fluxBound` suffices.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 569–573 (the truncated link); Banerjee,
Cirac et al., arXiv:1305.3765v2, `eq:H` (the effective Hamiltonian).

## Main definitions

* `LGT.Schwinger.cutoffSystem`, `LGT.Schwinger.cutoffHamiltonian`.

## Main results

* `LGT.Schwinger.commute_gauge_cutoffHamiltonian` — gauge invariance.
* `LGT.Schwinger.cutoffHamiltonian_comp_embed` — `H_K ∘ W = W ∘ H_eff`.
* `LGT.Schwinger.hopForward_cutoff`, `LGT.Schwinger.hopBackward_cutoff` — on Gauss-law states
  the truncated hops act as the untruncated ones.
* `LGT.Schwinger.integerCutoffHamiltonian_comp_embed` — the integer cutoff `|l| ≤ fluxBound`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  (K : Set Λ) [DecidablePred (· ∈ K)] {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The gauge system of the Schwinger model with the links truncated to the fluxes in `K`. -/
def cutoffSystem :
    GaugeSystem (chain L) (charRep c) (fun _ : Fin L ↦ Module.End 𝕜 (Λ →₀ 𝕜))
      (fun _ : Fin (L + 1) ↦ Module.End 𝕜 (Bool →₀ 𝕜)) (Module.End 𝕜 (StateSpace 𝕜 Λ L)) :=
  GaugeSystem.tensor (ML := fun _ ↦ Λ →₀ 𝕜) (MM := fun _ ↦ Bool →₀ 𝕜) (chain L)
    (fun _ ↦ cutoffLink χ u K hc) (fun v ↦ HardCoreBoson.matter c (bg v))

/-- The terms of the truncated model: the electric energy `f` on every link, the mass `m` at
every vertex and the hopping amplitude `x` along and against every link. -/
def cutoffCouplings (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    (cutoffSystem χ u hc K bg).KogutSusskind Empty (Fin L ⊕ Fin L) where
  electric _ := fluxOperator f
  electric_mem _ := fluxOperator_mem_invariants_cutoff χ u K hc f
  mass v := m v • HardCoreBoson.number 𝕜
  mass_mem v := Subalgebra.smul_mem _ (HardCoreBoson.number_mem_invariants c (bg v)) _
  plaquette := Empty.elim
  plaquetteCoupling := Empty.elim
  hop := Sum.elim
    (fun e ↦ ⟨(chain L).src e, (chain L).dst e, .forward e (.nil ((chain L).dst e))⟩)
    (fun e ↦ ⟨(chain L).dst e, (chain L).src e, .backward e (.nil ((chain L).src e))⟩)
  hopCoupling _ := x

/-- The Hamiltonian of the truncated lattice Schwinger model. -/
def cutoffHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 (StateSpace 𝕜 Λ L) :=
  (cutoffCouplings χ u hc K bg x f m).interaction.hamiltonian

/-- **The truncated Hamiltonian is gauge invariant.** -/
theorem commute_gauge_cutoffHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜)
    (g : Fin (L + 1) → G) :
    Commute ((cutoffSystem χ u hc K bg).gauge g : Module.End 𝕜 (StateSpace 𝕜 Λ L))
      (cutoffHamiltonian χ u hc K bg x f m) :=
  (cutoffCouplings χ u hc K bg x f m).commute_gauge_hamiltonian g

/-- The truncated Hamiltonian as a sum of its terms. -/
theorem cutoffHamiltonian_eq (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    cutoffHamiltonian χ u hc K bg x f m =
      ∑ e, (cutoffSystem χ u hc K bg).linkEmb e (fluxOperator f) +
        (∑ v, (cutoffSystem χ u hc K bg).matterEmb v (m v • number 𝕜) +
          (∑ e, x • ((cutoffSystem χ u hc K bg).matterEmb (Fin.castSucc e) (create 𝕜) *
              ((cutoffSystem χ u hc K bg).linkEmb e (raiseIn u K) *
                (cutoffSystem χ u hc K bg).matterEmb (Fin.succ e) (annihilate 𝕜))) +
            ∑ e, x • ((cutoffSystem χ u hc K bg).matterEmb (Fin.succ e) (create 𝕜) *
              ((cutoffSystem χ u hc K bg).linkEmb e (lowerIn u K) *
                (cutoffSystem χ u hc K bg).matterEmb (Fin.castSucc e) (annihilate 𝕜))))) := by
  simp only [cutoffHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type,
    GaugeSystem.KogutSusskind.term, cutoffCouplings, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, GaugeSystem.hopping, dotProduct,
    Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton, GaugeSystem.wilsonLine_forward,
    GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil, Matrix.mul_one]
  rfl

/-! ### Elimination of the gauge field -/

theorem raiseIn_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).linkEmb e (raiseIn u K) (tensorBasis 𝕜 occ l) =
      if l e ∈ K ∧ l e + u ∈ K then tensorBasis 𝕜 occ (Function.update l e (l e + u)) else 0 := by
  split_ifs with h
  · rw [FluxMatter.linkEmb_tensorBasis χ u hc (chain L) bg e _ occ l (l e + u) 1
      (by rw [raiseIn_single]; simp [h]), one_smul]
  · rw [FluxMatter.linkEmb_tensorBasis χ u hc (chain L) bg e _ occ l (l e) 0
      (by rw [raiseIn_single]; simp [h]), zero_smul]

theorem lowerIn_tensorBasis (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) :
    (system χ u hc bg).linkEmb e (lowerIn u K) (tensorBasis 𝕜 occ l) =
      if l e ∈ K ∧ l e - u ∈ K then tensorBasis 𝕜 occ (Function.update l e (l e - u)) else 0 := by
  split_ifs with h
  · rw [FluxMatter.linkEmb_tensorBasis χ u hc (chain L) bg e _ occ l (l e - u) 1
      (by rw [lowerIn_single]; simp [h]), one_smul]
  · rw [FluxMatter.linkEmb_tensorBasis χ u hc (chain L) bg e _ occ l (l e) 0
      (by rw [lowerIn_single]; simp [h]), zero_smul]

variable {K}

/-- On a state whose flux is that of the Gauss law, the truncated forward hop acts as the
untruncated one, when the cutoff contains every Gauss-law flux. -/
theorem hopForward_cutoff (hK : ∀ occ e, fluxIn u bg occ e ∈ K) (e : Fin L)
    (occ : Fin (L + 1) → Bool) :
    (system χ u hc bg).matterEmb (Fin.castSucc e) (create 𝕜)
        ((system χ u hc bg).linkEmb e (raiseIn u K)
          ((system χ u hc bg).matterEmb (Fin.succ e) (annihilate 𝕜)
            (tensorBasis 𝕜 occ (fluxIn u bg occ)))) =
      (system χ u hc bg).matterEmb (Fin.castSucc e) (create 𝕜)
        ((system χ u hc bg).linkEmb e (raise u)
          ((system χ u hc bg).matterEmb (Fin.succ e) (annihilate 𝕜)
            (tensorBasis 𝕜 occ (fluxIn u bg occ)))) := by
  rw [FluxMatter.annihilate_tensorBasis, map_smul, map_smul, map_smul, map_smul,
    raiseIn_tensorBasis, FluxMatter.raise_tensorBasis]
  rcases h1 : occ (Fin.succ e) with _ | _
  · simp
  · simp only [ite_true, one_smul]
    by_cases hcond : fluxIn u bg occ e ∈ K ∧ fluxIn u bg occ e + u ∈ K
    · simp only [hcond, and_self, ite_true]
    · simp only [hcond, ite_false, map_zero]
      rw [FluxMatter.create_tensorBasis]
      have hne : Fin.castSucc e ≠ Fin.succ e := (Fin.castSucc_lt_succ).ne
      rw [Function.update_of_ne hne]
      rcases h0 : occ (Fin.castSucc e) with _ | _
      · exfalso
        refine hcond ⟨hK occ e, ?_⟩
        have := hK (Function.update (Function.update occ (Fin.succ e) false) (Fin.castSucc e)
          true) e
        simp only [fluxIn] at this ⊢
        rwa [flux_hopForward bg occ e h1 h0, Function.update_self, add_smul, one_smul] at this
      · simp

/-- On a state whose flux is that of the Gauss law, the truncated backward hop acts as the
untruncated one, when the cutoff contains every Gauss-law flux. -/
theorem hopBackward_cutoff (hK : ∀ occ e, fluxIn u bg occ e ∈ K) (e : Fin L)
    (occ : Fin (L + 1) → Bool) :
    (system χ u hc bg).matterEmb (Fin.succ e) (create 𝕜)
        ((system χ u hc bg).linkEmb e (lowerIn u K)
          ((system χ u hc bg).matterEmb (Fin.castSucc e) (annihilate 𝕜)
            (tensorBasis 𝕜 occ (fluxIn u bg occ)))) =
      (system χ u hc bg).matterEmb (Fin.succ e) (create 𝕜)
        ((system χ u hc bg).linkEmb e (lower u)
          ((system χ u hc bg).matterEmb (Fin.castSucc e) (annihilate 𝕜)
            (tensorBasis 𝕜 occ (fluxIn u bg occ)))) := by
  rw [FluxMatter.annihilate_tensorBasis, map_smul, map_smul, map_smul, map_smul,
    lowerIn_tensorBasis, FluxMatter.lower_tensorBasis]
  rcases h1 : occ (Fin.castSucc e) with _ | _
  · simp
  · simp only [ite_true, one_smul]
    by_cases hcond : fluxIn u bg occ e ∈ K ∧ fluxIn u bg occ e - u ∈ K
    · simp only [hcond, and_self, ite_true]
    · simp only [hcond, ite_false, map_zero]
      rw [FluxMatter.create_tensorBasis]
      have hne : Fin.succ e ≠ Fin.castSucc e := (Fin.castSucc_lt_succ).ne'
      rw [Function.update_of_ne hne]
      rcases h0 : occ (Fin.succ e) with _ | _
      · exfalso
        refine hcond ⟨hK occ e, ?_⟩
        have := hK (Function.update (Function.update occ (Fin.castSucc e) false) (Fin.succ e)
          true) e
        simp only [fluxIn] at this ⊢
        rwa [flux_hopBackward bg occ e h1 h0, Function.update_self, sub_smul, one_smul] at this
      · simp

/-- **Elimination of the gauge field with a flux cutoff.** If the cutoff `K` contains every flux
of the Gauss law, the truncated Hamiltonian maps the Gauss-law states to one another and acts on
them as the effective Hamiltonian of the untruncated theory: `H_K ∘ W = W ∘ H_eff`. -/
theorem cutoffHamiltonian_comp_embed (hK : ∀ occ e, fluxIn u bg occ e ∈ K) (x : 𝕜)
    (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    cutoffHamiltonian χ u hc K bg x f m ∘ₗ embed 𝕜 u bg =
      embed 𝕜 u bg ∘ₗ effectiveHamiltonian u bg x f m := by
  rw [← hamiltonian_comp_embed χ u hc bg x f m]
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  simp only [LinearMap.comp_apply, embed_single, map_smul]
  congr 1
  rw [cutoffHamiltonian_eq, hamiltonian, FluxMatter.hamiltonian_eq]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  change _ + (_ + (∑ e, x • (system χ u hc bg).matterEmb (Fin.castSucc e) (create 𝕜)
        ((system χ u hc bg).linkEmb e (raiseIn u K)
          ((system χ u hc bg).matterEmb (Fin.succ e) (annihilate 𝕜) _)) +
      ∑ e, x • (system χ u hc bg).matterEmb (Fin.succ e) (create 𝕜)
        ((system χ u hc bg).linkEmb e (lowerIn u K)
          ((system χ u hc bg).matterEmb (Fin.castSucc e) (annihilate 𝕜) _)))) = _
  simp only [hopForward_cutoff χ u hc bg hK, hopBackward_cutoff χ u hc bg hK]
  have hF : ∀ e : Fin L, (FluxMatter.system χ u hc (chain L) bg).hopping
      (.forward e (.nil e.succ) : (chain L).Path e.castSucc e.succ) =
      (FluxMatter.system χ u hc (chain L) bg).matterEmb e.castSucc (create 𝕜) *
        ((FluxMatter.system χ u hc (chain L) bg).linkEmb e (raise u) *
          (FluxMatter.system χ u hc (chain L) bg).matterEmb e.succ (annihilate 𝕜)) :=
    fun e ↦ FluxMatter.hopping_forward χ u hc (chain L) bg e
  have hB : ∀ e : Fin L, (FluxMatter.system χ u hc (chain L) bg).hopping
      (.backward e (.nil e.castSucc) : (chain L).Path e.succ e.castSucc) =
      (FluxMatter.system χ u hc (chain L) bg).matterEmb e.succ (create 𝕜) *
        ((FluxMatter.system χ u hc (chain L) bg).linkEmb e (lower u) *
          (FluxMatter.system χ u hc (chain L) bg).matterEmb e.castSucc (annihilate 𝕜)) :=
    fun e ↦ FluxMatter.hopping_backward χ u hc (chain L) bg e
  simp only [hF, hB, Module.End.mul_apply]
  rfl

/-- **The integer flux cutoff `|l| ≤ fluxBound` suffices**: for the `U(1)` theory with links
truncated to the fluxes of absolute value at most `fluxBound bg`, the elimination of the gauge
field gives the effective Hamiltonian of the untruncated theory. -/
theorem integerCutoffHamiltonian_comp_embed (c : G →* 𝕜ˣ) (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    cutoffHamiltonian (integerPairing c) 1 (integerPairing_one c) {l : ℤ | |l| ≤ fluxBound bg} bg
        x (fun l ↦ κ * (l : 𝕜) ^ 2) m ∘ₗ embed 𝕜 (1 : ℤ) bg =
      embed 𝕜 (1 : ℤ) bg ∘ₗ effectiveHamiltonian (1 : ℤ) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m :=
  cutoffHamiltonian_comp_embed _ _ _ bg (fun occ e ↦ by
    simpa [fluxIn] using abs_flux_le bg occ e) x _ m

end Schwinger

end LGT

end
