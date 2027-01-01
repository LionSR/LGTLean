/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaussLaw

/-!
# Elimination of the gauge field of the Schwinger model with several flavours

The abelian gauge theory of `LGT.SpeciesMatter` on the open chain: matter with any number of
species of one charge on every site, with a charge `q_v(x)` of every basis state `x` of the site
`v`, hopping matrices on the species index and any neutral operators on the sites, over any
commutative ring and with fluxes in any additive group. The map `W` sends a configuration of the
matter to the product basis state with the fluxes that the Gauss law determines, and
`H ∘ W = W ∘ H_eff`, where
`H_eff = Σ_e f_e(Σ_{k ≤ e} Q_k) + Σ_v M_v + Σ_e ψ†_{e} t_e ψ_{e+1} + Σ_e ψ†_{e+1} t'_e ψ_e`
acts on the matter alone (`LGT.matterAlone`), with the same fermions without the link variables.
Global symmetries of the gauge theory on the species index descend to `H_eff`.

The hard-core bosons of `LGT.Schwinger.hamiltonian_comp_embed` are the other instance of the same
elimination (`LGTLean.Models.Schwinger.ChargeTransport`).

Source: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, from equation `hamiltonian` to
`spin_hamiltonian_raw`, where the gauge field is eliminated with the Gauss law on an open chain.

## Main definitions

* `LGT.Schwinger.speciesHamiltonian` — the Hamiltonian on the open chain.
* `LGT.Schwinger.speciesEmbed` — the map `W`.
* `LGT.Schwinger.speciesEffectiveHamiltonian` — `H_eff`.

## Main results

* `LGT.Schwinger.speciesHamiltonian_comp_speciesEmbed` — **`H ∘ W = W ∘ H_eff`**.
* `LGT.Schwinger.mem_range_speciesEmbed_iff` — for integer fluxes the range of `W` is the space of
  states that satisfy the Gauss law.
* `LGT.Schwinger.commute_globalGenerator_speciesEffectiveHamiltonian` — the symmetries on the
  species index of the matter alone.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux
open SpeciesMatter (Transports Lifts IsCharge siteCharge intertwine_add intertwine_sum
  transports_siteOp_of_neutral transports_jwCreation transports_jwAnnihilation lifts_matterEmb
  lifts_diracHopping_forward lifts_diracHopping_backward fluxOperator_tensorBasis)

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]

/-! ### The model on the open chain -/

variable {Λ : Type*} [AddCommGroup Λ] (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ}
  (hc : χ (Multiplicative.ofAdd u) = c) {L : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {X : Fin (L + 1) → Type*} (site : ∀ v, Matter (scalarRep c n) (Module.End 𝕜 (X v →₀ 𝕜)))
  (τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)) (q : ∀ v, X v → ℤ)

/-- **The Hamiltonian of the Schwinger model with several species** on the open chain: electric
energies `f` of the links, operators `M` of the sites, and hopping matrices `t` along and `t'`
against the links. Source: arXiv:1611.00705, equation `hamiltonian`. -/
def speciesHamiltonian (f : Fin L → Λ → 𝕜) (M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜))
    (t t' : Fin L → Matrix n n 𝕜) :
    Module.End 𝕜 (SpeciesMatter.StateSpace 𝕜 Λ X (Fin L)) :=
  SpeciesMatter.hamiltonian χ u hc (chain L) site τ (P := Empty) Empty.elim Empty.elim f M t t'

/-- **The map `W`** from the matter alone to the gauge theory. -/
def speciesEmbed : ((∀ v, X v) →₀ 𝕜) →ₗ[𝕜] SpeciesMatter.StateSpace 𝕜 Λ X (Fin L) :=
  gaussEmbed (tensorBasis 𝕜) (siteCharge q) u

theorem speciesEmbed_injective : Function.Injective (speciesEmbed (𝕜 := 𝕜) u q) :=
  gaussEmbed_injective _ _ _ linearIndependent_tensorBasis

/-- **The effective Hamiltonian of the matter alone**: the electric energies of the fluxes that
the Gauss law determines, the operators of the sites, and the hopping terms without link
variables. Source: arXiv:1611.00705, `spin_hamiltonian_raw`, before the Jordan–Wigner
transformation. -/
def speciesEffectiveHamiltonian (f : Fin L → Λ → 𝕜) (M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜))
    (t t' : Fin L → Matrix n n 𝕜) : Module.End 𝕜 ((∀ v, X v) →₀ 𝕜) :=
  diagEnd (fun s ↦ ∑ e, f e (gaussFlux (siteCharge q s) e • u)) +
    (∑ v, siteOp v (M v) +
      (∑ e : Fin L, ∑ b, ∑ a, t e a b • ((matterAlone site).jwCreation τ (Fin.castSucc e) a *
          (matterAlone site).jwAnnihilation τ (Fin.succ e) b) +
        ∑ e : Fin L, ∑ b, ∑ a, t' e a b • ((matterAlone site).jwCreation τ (Fin.succ e) a *
          (matterAlone site).jwAnnihilation τ (Fin.castSucc e) b)))

/-! ### The elimination -/

variable {site τ q}

/-- **Elimination of the gauge field on an open chain with several species of matter.** The
Hamiltonian of the gauge theory maps the states with the fluxes determined by the Gauss law to
one another and acts on them as the effective Hamiltonian of the matter alone: `H ∘ W = W ∘ H_eff`.
Source: arXiv:1611.00705, from `hamiltonian` to `spin_hamiltonian_raw`. -/
theorem speciesHamiltonian_comp_speciesEmbed (hq : ∀ v, IsCharge (site v) (τ v) (q v))
    (f : Fin L → Λ → 𝕜) {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Transports (q v) 0 (M v))
    (t t' : Fin L → Matrix n n 𝕜) :
    speciesHamiltonian χ u hc site τ f M t t' ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ speciesEffectiveHamiltonian u site τ q f M t t' := by
  set S := SpeciesMatter.system χ u hc (chain L) site
  have hE : ∀ e, S.linkEmb e (fluxOperator (f e)) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ diagEnd fun s ↦ f e (gaussFlux (siteCharge q s) e • u) := fun e ↦
    comp_gaussEmbed_flux (f := fun l ↦ f e (l e)) fun s l ↦
      fluxOperator_tensorBasis χ u hc (chain L) site e (f e) s l
  have hS : ∀ v, S.matterEmb v (M v) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ siteOp v (M v) := fun v ↦
    comp_gaussEmbed_of_neutral (lifts_matterEmb χ u hc (chain L) site v (M v))
      (transports_siteOp_of_neutral (hM v))
  have hF : ∀ e, S.diracHopping τ (t e) (.forward e (.nil ((chain L).dst e)) :
        (chain L).Path ((chain L).src e) ((chain L).dst e)) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ ∑ b, ∑ a, t e a b • ((matterAlone site).jwCreation τ (Fin.castSucc e) a *
        (matterAlone site).jwAnnihilation τ (Fin.succ e) b) := fun e ↦ by
    refine comp_gaussEmbed_forward (e := e) ?_ (Transports.sum _ fun b _ ↦
      Transports.sum _ fun a _ ↦ Transports.smul ?_ _)
    · exact lifts_diracHopping_forward χ u hc (chain L) site τ (t e) e
    · rw [sub_eq_add_neg]
      exact (transports_jwCreation hq _ a).mul (transports_jwAnnihilation hq _ b)
  have hB : ∀ e, S.diracHopping τ (t' e) (.backward e (.nil ((chain L).src e)) :
        (chain L).Path ((chain L).dst e) ((chain L).src e)) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ ∑ b, ∑ a, t' e a b • ((matterAlone site).jwCreation τ (Fin.succ e) a *
        (matterAlone site).jwAnnihilation τ (Fin.castSucc e) b) := fun e ↦ by
    refine comp_gaussEmbed_backward (e := e) ?_ (Transports.sum _ fun b _ ↦
      Transports.sum _ fun a _ ↦ Transports.smul ?_ _)
    · exact lifts_diracHopping_backward χ u hc (chain L) site τ (t' e) e
    · rw [sub_eq_add_neg]
      exact (transports_jwCreation hq _ a).mul (transports_jwAnnihilation hq _ b)
  rw [speciesHamiltonian, SpeciesMatter.hamiltonian, speciesEffectiveHamiltonian, diagEnd_sum]
  rw [Finset.univ_eq_empty (α := Empty), Finset.sum_empty, zero_add]
  refine intertwine_add (intertwine_sum _ fun e _ ↦ ?_) (intertwine_add
    (intertwine_sum _ fun v _ ↦ ?_) (intertwine_add (intertwine_sum _ fun e _ ↦ ?_)
      (intertwine_sum _ fun e _ ↦ ?_)))
  · exact hE e
  · exact hS v
  · convert hF e using 2
  · convert hB e using 2

/-- Every eigenvalue of the effective Hamiltonian is an eigenvalue of the gauge theory. -/
theorem hasEigenvalue_speciesHamiltonian_of_effective
    (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (f : Fin L → Λ → 𝕜)
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Transports (q v) 0 (M v))
    (t t' : Fin L → Matrix n n 𝕜) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (speciesEffectiveHamiltonian u site τ q f M t t') μ) :
    Module.End.HasEigenvalue (speciesHamiltonian χ u hc site τ f M t t') μ :=
  LinearMap.hasEigenvalue_of_comp_eq
    (speciesHamiltonian_comp_speciesEmbed χ u hc hq f hM t t') (speciesEmbed_injective u q) hμ

/-! ### The Gauss law -/

variable (site q)

/-- **The states that satisfy the Gauss law are the range of `W`**: for integer fluxes over a
domain of characteristic zero, a state is in the range of `W` if and only if the flux operators
of consecutive links differ by the charge operator of the site between them, and the flux on the
first link is the charge of the first site. Source: arXiv:1611.00705, the Gauss law
`L_n - L_{n-1} = Q_n` and its solution on the open chain. -/
theorem mem_range_speciesEmbed_iff [IsDomain 𝕜] [CharZero 𝕜] {χ : Multiplicative ℤ →* G →* 𝕜ˣ}
    (hc : χ (Multiplicative.ofAdd 1) = c) (ψ : SpeciesMatter.StateSpace 𝕜 ℤ X (Fin L)) :
    ψ ∈ LinearMap.range (speciesEmbed (𝕜 := 𝕜) (1 : ℤ) q) ↔
      (∀ e : Fin L, (e : ℕ) = 0 →
        ((SpeciesMatter.system χ 1 hc (chain L) site).linkEmb e (fluxOperator fun l ↦ (l : 𝕜)) -
          (SpeciesMatter.system χ 1 hc (chain L) site).matterEmb (Fin.castSucc e)
            (diagEnd fun x ↦ (q _ x : 𝕜))) ψ = 0) ∧
      ∀ e e' : Fin L, (e : ℕ) = (e' : ℕ) + 1 →
        ((SpeciesMatter.system χ 1 hc (chain L) site).linkEmb e (fluxOperator fun l ↦ (l : 𝕜)) -
          (SpeciesMatter.system χ 1 hc (chain L) site).linkEmb e' (fluxOperator fun l ↦ (l : 𝕜)) -
          (SpeciesMatter.system χ 1 hc (chain L) site).matterEmb (Fin.castSucc e)
            (diagEnd fun x ↦ (q _ x : 𝕜))) ψ = 0 := by
  set S := SpeciesMatter.system χ 1 hc (chain L) site
  set B := tensorBasisBasis 𝕜 X fun _ : Fin L ↦ ℤ
  have hW : speciesEmbed (𝕜 := 𝕜) (1 : ℤ) q =
      gaussEmbed (𝕜 := 𝕜) (fun s l ↦ B (s, l)) (siteCharge q) (1 : ℤ) := by
    simp only [B, tensorBasisBasis_apply]
    rfl
  have hN : ∀ e s l, S.linkEmb e (fluxOperator fun l ↦ (l : 𝕜)) (B (s, l)) =
      (l e : 𝕜) • B (s, l) := fun e s l ↦ by
    simp only [B, tensorBasisBasis_apply]
    exact fluxOperator_tensorBasis χ 1 hc (chain L) site e _ s l
  have hC : ∀ v s l, S.matterEmb v (diagEnd fun x ↦ (q v x : 𝕜)) (B (s, l)) =
      (siteCharge q s v : 𝕜) • B (s, l) := fun v s l ↦ by
    simp only [B, tensorBasisBasis_apply]
    rw [lifts_matterEmb χ 1 hc (chain L) site v _ s l, siteOp_single, diagEnd_single, mul_one,
      Finsupp.mapDomain_single, Function.update_eq_self, Finsupp.linearCombination_single]
    rfl
  rw [hW]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨h1, h2⟩ := gaussLaw_comp_gaussEmbed B hN hC
    exact ⟨fun e h ↦ LinearMap.congr_fun (h1 e h) φ,
      fun e e' h ↦ LinearMap.congr_fun (h2 e e' h) φ⟩
  · rintro ⟨h1, h2⟩
    exact mem_range_gaussEmbed_of_gaussLaw B hN hC ψ h1 h2

/-! ### Symmetries on the species index -/

variable {site q}

/-- **The symmetries of the matter alone on the species index.** If `Y` commutes with the hopping
matrices and `T_v`, which acts on the multiplets by `Y` and preserves the charge, with `M_v` and
`τ_v`, then `Σ_v T_v` commutes with the effective Hamiltonian. It follows from the symmetry of the
gauge theory, because `W` is injective and intertwines both operators. -/
theorem commute_globalGenerator_speciesEffectiveHamiltonian
    (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (f : Fin L → Λ → 𝕜)
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Transports (q v) 0 (M v))
    {t t' : Fin L → Matrix n n 𝕜} {Y : Matrix n n 𝕜} {T : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)}
    (hT : ∀ v, (site v).IsGenerator Y (T v)) (hTq : ∀ v, Transports (q v) 0 (T v))
    (hTτ : ∀ v, Commute (T v) (τ v)) (hTM : ∀ v, Commute (T v) (M v))
    (ht : ∀ e, Commute Y (t e)) (ht' : ∀ e, Commute Y (t' e))
    (χ : Multiplicative Λ →* G →* 𝕜ˣ) (hc : χ (Multiplicative.ofAdd u) = c) :
    Commute ((matterAlone site).globalGenerator T)
      (speciesEffectiveHamiltonian u site τ q f M t t') := by
  set S := SpeciesMatter.system χ u hc (chain L) site
  have hH := speciesHamiltonian_comp_speciesEmbed χ u hc hq f hM t t'
  have hG : S.globalGenerator T ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ (matterAlone site).globalGenerator T :=
    comp_gaussEmbed_of_neutral
      (Lifts.sum _ fun v _ ↦ lifts_matterEmb χ u hc (chain L) site v (T v))
      (Transports.sum _ fun v _ ↦ transports_siteOp_of_neutral (hTq v))
  have hc' := SpeciesMatter.commute_globalGenerator_hamiltonian χ u hc (chain L) hT hTτ
    (P := Empty) Empty.elim Empty.elim f hTM ht ht'
  refine LinearMap.ext fun φ ↦ speciesEmbed_injective u q ?_
  have hH' := fun φ ↦ LinearMap.congr_fun hH φ
  have hG' := fun φ ↦ LinearMap.congr_fun hG φ
  simp only [LinearMap.comp_apply] at hH' hG'
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hG', ← hH', ← hH', ← hG']
  exact LinearMap.congr_fun hc'.eq _

end Schwinger

end LGT

end
