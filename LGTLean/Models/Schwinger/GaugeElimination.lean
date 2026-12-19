/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Defs
import LGTLean.Models.Schwinger.Flux
import LGTLean.Rep.Intertwiner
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

open AbelianFlux HardCoreBoson FluxMatter

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The flux in `Λ` determined by the Gauss law: the integer flux in units of `u`. -/
def fluxIn (occ : Fin (L + 1) → Bool) (e : Fin L) : Λ :=
  flux bg occ e • u

/-- After a forward hop with nonzero amplitude, the flux of the Gauss law is the old flux raised
by `u` on the link `e`. -/
theorem hopAmp_smul_fluxIn_forward (e : Fin L) (occ : Fin (L + 1) → Bool) :
    hopAmp 𝕜 (Fin.castSucc e) (Fin.succ e) occ •
        tensorBasis 𝕜 (hopCfg (Fin.castSucc e) (Fin.succ e) occ)
          (Function.update (fluxIn u bg occ) e (fluxIn u bg occ e + u)) =
      hopAmp 𝕜 (Fin.castSucc e) (Fin.succ e) occ •
        tensorBasis 𝕜 (hopCfg (Fin.castSucc e) (Fin.succ e) occ)
          (fluxIn u bg (hopCfg (Fin.castSucc e) (Fin.succ e) occ)) := by
  rcases h1 : occ (Fin.succ e) with _ | _
  · simp [hopAmp, h1]
  · rcases h0 : occ (Fin.castSucc e) with _ | _
    · have h : fluxIn u bg (hopCfg (Fin.castSucc e) (Fin.succ e) occ) =
          Function.update (fluxIn u bg occ) e (fluxIn u bg occ e + u) := by
        funext e'
        change flux bg (Function.update (Function.update occ (Fin.succ e) false)
          (Fin.castSucc e) true) e' • u = _
        rw [flux_hopForward bg occ e h1 h0]
        by_cases he : e' = e
        · subst he
          simp [fluxIn, add_smul]
        · simp [fluxIn, he]
      rw [h]
    · simp [hopAmp, h0]

/-- After a backward hop with nonzero amplitude, the flux of the Gauss law is the old flux
lowered by `u` on the link `e`. -/
theorem hopAmp_smul_fluxIn_backward (e : Fin L) (occ : Fin (L + 1) → Bool) :
    hopAmp 𝕜 (Fin.succ e) (Fin.castSucc e) occ •
        tensorBasis 𝕜 (hopCfg (Fin.succ e) (Fin.castSucc e) occ)
          (Function.update (fluxIn u bg occ) e (fluxIn u bg occ e - u)) =
      hopAmp 𝕜 (Fin.succ e) (Fin.castSucc e) occ •
        tensorBasis 𝕜 (hopCfg (Fin.succ e) (Fin.castSucc e) occ)
          (fluxIn u bg (hopCfg (Fin.succ e) (Fin.castSucc e) occ)) := by
  rcases h1 : occ (Fin.castSucc e) with _ | _
  · simp [hopAmp, h1]
  · rcases h0 : occ (Fin.succ e) with _ | _
    · have h : fluxIn u bg (hopCfg (Fin.succ e) (Fin.castSucc e) occ) =
          Function.update (fluxIn u bg occ) e (fluxIn u bg occ e - u) := by
        funext e'
        change flux bg (Function.update (Function.update occ (Fin.castSucc e) false)
          (Fin.succ e) true) e' • u = _
        rw [flux_hopBackward bg occ e h1 h0]
        by_cases he : e' = e
        · subst he
          simp [fluxIn, sub_smul]
        · simp [fluxIn, he]
      rw [h]
    · simp [hopAmp, h0]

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

/-- **The map `W` is injective**: distinct configurations of the matter go to linearly
independent states of the gauge theory. -/
theorem embed_injective : Function.Injective (embed 𝕜 u bg) :=
  (linearIndependent_tensorBasis (𝕜 := 𝕜) (XM := fun _ : Fin (L + 1) ↦ Bool)
    (XL := fun _ : Fin L ↦ Λ)).comp (fun occ ↦ (occ, fluxIn u bg occ))
    (fun _ _ h ↦ congrArg Prod.fst h)

/-- The hop on the matter alone from the site `y` to the site `x`: `a†_x a_y`. -/
def hopEff (𝕜 : Type*) [CommRing 𝕜] (x y : Fin (L + 1)) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  shiftEnd 𝕜 (hopCfg x y) * diagEnd (hopAmp 𝕜 x y)

/-- **The effective Hamiltonian of the matter alone**: the electric energy of the flux that the
Gauss law determines, a long-range interaction between the charges; the mass term; and the
hopping term without link variables. Source: arXiv:1305.3765v2, `eq:H`, lines 279–285. -/
def effectiveHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 ((Fin (L + 1) → Bool) →₀ 𝕜) :=
  diagEnd (fun occ ↦ ∑ e, f (fluxIn u bg occ e)) +
    (diagEnd (fun occ ↦ ∑ v, m v * if occ v then 1 else 0) +
      (∑ e : Fin L, x • hopEff 𝕜 ((chain L).src e) ((chain L).dst e) +
        ∑ e : Fin L, x • hopEff 𝕜 ((chain L).dst e) ((chain L).src e)))

/-- **Elimination of the gauge field on an open chain.** The Hamiltonian of the lattice Schwinger
model maps the states in which the flux is the one determined by the Gauss law to one another,
and acts on them as the effective Hamiltonian of the matter alone: `H ∘ W = W ∘ H_eff`. The
fluxes form an arbitrary additive group; for integer flux the links are untruncated.
Source: arXiv:1305.3765v2, `eq:Hspin` and `eq:H`, lines 272–285. -/
theorem hamiltonian_comp_embed (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian χ u hc bg x f m ∘ₗ embed 𝕜 u bg =
      embed 𝕜 u bg ∘ₗ effectiveHamiltonian u bg x f m := by
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  have hF := fun (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) ↦
    hopping_forward_tensorBasis (𝕜 := 𝕜) χ u hc (chain L) bg e (chain_src_ne_dst e) occ l
  have hB := fun (e : Fin L) (occ : Fin (L + 1) → Bool) (l : Fin L → Λ) ↦
    hopping_backward_tensorBasis (𝕜 := 𝕜) χ u hc (chain L) bg e (chain_src_ne_dst e) occ l
  have key : hamiltonian χ u hc bg x f m (tensorBasis 𝕜 occ (fluxIn u bg occ)) =
      embed 𝕜 u bg (effectiveHamiltonian u bg x f m (Finsupp.single occ 1)) := by
    simp only [hamiltonian, FluxMatter.hamiltonian_eq, effectiveHamiltonian, hopEff,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
      fluxOperator_tensorBasis, number_tensorBasis, hF, hB, hopAmp_smul_fluxIn_forward,
      hopAmp_smul_fluxIn_backward, diagEnd_single, shiftEnd_single, mul_one, map_add, map_sum,
      map_smul, embed_single, Finset.sum_smul, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    simp only [smul_smul]
  have ha : (Finsupp.single occ a : (Fin (L + 1) → Bool) →₀ 𝕜) = a • Finsupp.single occ 1 := by
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, map_smul, key, ha, map_smul,
    map_smul]

/-- **The spectrum of the effective Hamiltonian is that of the gauge theory on its Gauss-law
states**: the eigenspace of the effective Hamiltonian for `μ` is the preimage under `W` of the
eigenspace of the Hamiltonian of the gauge theory. -/
theorem eigenspace_effectiveHamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) (μ : 𝕜) :
    Module.End.eigenspace (effectiveHamiltonian u bg x f m) μ =
      (Module.End.eigenspace (hamiltonian χ u hc bg x f m) μ).comap (embed 𝕜 u bg) :=
  LinearMap.eigenspace_eq_comap_of_comp_eq (hamiltonian_comp_embed χ u hc bg x f m)
    (embed_injective u bg) μ

/-- Every eigenvalue of the effective Hamiltonian is an eigenvalue of the Hamiltonian of the
gauge theory. -/
theorem hasEigenvalue_hamiltonian_of_effective (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜)
    {μ : 𝕜} (hμ : Module.End.HasEigenvalue (effectiveHamiltonian u bg x f m) μ) :
    Module.End.HasEigenvalue (hamiltonian χ u hc bg x f m) μ :=
  LinearMap.hasEigenvalue_of_comp_eq (hamiltonian_comp_embed χ u hc bg x f m)
    (embed_injective u bg) hμ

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
