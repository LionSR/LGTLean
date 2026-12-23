/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterAlone
import LGTLean.Models.FluxMatter.Species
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

* `LGT.Schwinger.IsCharge` — the operators of a site change its charge by `±1`.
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

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]

/-! ### Charges of the sites -/

section Charge

variable {Y : Type*} {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜}

/-- The operator `K` of a site changes the charge `q` by `d`. -/
def Shifts (q : Y → ℤ) (d : ℤ) (K : Module.End 𝕜 (Y →₀ 𝕜)) : Prop :=
  ∀ x x', K (Finsupp.single x 1) x' ≠ 0 → q x' = q x + d

/-- **`q` is the charge of the site**: the creation operators raise it by one, the annihilation
operators lower it by one, and the string element `τ` preserves it. -/
structure IsCharge (m : Matter D (Module.End 𝕜 (Y →₀ 𝕜))) (τ : Module.End 𝕜 (Y →₀ 𝕜))
    (q : Y → ℤ) : Prop where
  ψdag : ∀ a, Shifts q 1 (m.ψdag a)
  ψ : ∀ a, Shifts q (-1) (m.ψ a)
  string : Shifts q 0 τ

/-- A diagonal operator preserves every charge. -/
theorem shifts_diagEnd (q : Y → ℤ) (g : Y → 𝕜) : Shifts q 0 (diagEnd g) := by
  classical
  intro x x' h
  rw [diagEnd_single, Finsupp.single_apply] at h
  rw [add_zero, (ite_ne_right_iff.mp h).1]

variable {L : ℕ} {X : Fin (L + 1) → Type*} (q : ∀ v, X v → ℤ)

/-- The charges of the sites in a configuration. -/
def siteCharge (s : ∀ v, X v) (v : Fin (L + 1)) : ℤ :=
  q v (s v)

variable {q}

theorem transports_siteOp {v : Fin (L + 1)} {d : ℤ} {K : Module.End 𝕜 (X v →₀ 𝕜)}
    (hK : Shifts (q v) d K) : Transports (siteCharge q) (Pi.single v d) (siteOp v K) := by
  classical
  intro s s' h
  rw [siteOp_single] at h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  have hq := hK (s v) x (Finsupp.mem_support_iff.mp hx)
  funext w
  rw [siteCharge, Pi.add_apply, siteCharge]
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self, Pi.single_eq_same, hq]
  · rw [Function.update_of_ne hw, Pi.single_eq_of_ne hw, add_zero]

theorem transports_siteOp_of_neutral {v : Fin (L + 1)} {K : Module.End 𝕜 (X v →₀ 𝕜)}
    (hK : Shifts (q v) 0 K) : Transports (siteCharge q) 0 (siteOp v K) := by
  have h := transports_siteOp hK
  rwa [Pi.single_zero] at h

variable {site : ∀ v, Matter D (Module.End 𝕜 (X v →₀ 𝕜))} {τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)}

theorem transports_jwString (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (x : Fin (L + 1)) :
    Transports (siteCharge q) 0 ((matterAlone site).jwString τ x) :=
  Transports.noncommProd _ _ fun v _ ↦ transports_siteOp_of_neutral (hq v).string

/-- A creation operator of the matter alone adds a unit of charge at its site. -/
theorem transports_jwCreation (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (x : Fin (L + 1)) (a : n) :
    Transports (siteCharge q) (Pi.single x 1) ((matterAlone site).jwCreation τ x a) := by
  have h := (transports_jwString hq x).mul (transports_siteOp ((hq x).ψdag a))
  rw [zero_add] at h
  exact h

/-- An annihilation operator of the matter alone removes a unit of charge at its site. -/
theorem transports_jwAnnihilation (hq : ∀ v, IsCharge (site v) (τ v) (q v)) (x : Fin (L + 1))
    (a : n) :
    Transports (siteCharge q) (-Pi.single x 1) ((matterAlone site).jwAnnihilation τ x a) := by
  have h := (transports_jwString hq x).mul (transports_siteOp ((hq x).ψ a))
  rw [zero_add, Pi.single_neg] at h
  exact h

end Charge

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

/-! ### The operators of the gauge theory on the product basis states -/

section Lifts

variable {X : Fin (L + 1) → Type*} (site : ∀ v, Matter (scalarRep c n) (Module.End 𝕜 (X v →₀ 𝕜)))
  (τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜))

theorem lifts_matterEmb (v : Fin (L + 1)) (K : Module.End 𝕜 (X v →₀ 𝕜)) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc (chain L) site).matterEmb v K)
      (siteOp v K) := fun s l ↦
  tensor_matterEmb_eq (chain L) _ site v K s l

theorem lifts_jwStringOn (J : Finset (Fin (L + 1))) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc (chain L) site).jwStringOn τ J)
      ((matterAlone site).jwStringOn τ J) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro s l
    simp [GaugeSystem.jwStringOn_empty]
  | insert v J hv ih =>
    have hd := Finset.disjoint_singleton_left.mpr hv
    rw [Finset.insert_eq, GaugeSystem.jwStringOn_union _ _ hd, GaugeSystem.jwStringOn_union _ _ hd,
      GaugeSystem.jwStringOn_singleton, GaugeSystem.jwStringOn_singleton]
    exact (lifts_matterEmb χ u hc site v (τ v)).mul ih

theorem lifts_jwCreation (x : Fin (L + 1)) (a : n) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc (chain L) site).jwCreation τ x a)
      ((matterAlone site).jwCreation τ x a) :=
  (lifts_jwStringOn χ u hc site τ _).mul (lifts_matterEmb χ u hc site x _)

theorem lifts_jwAnnihilation (x : Fin (L + 1)) (a : n) :
    Lifts (tensorBasis 𝕜) id ((SpeciesMatter.system χ u hc (chain L) site).jwAnnihilation τ x a)
      ((matterAlone site).jwAnnihilation τ x a) :=
  (lifts_jwStringOn χ u hc site τ _).mul (lifts_matterEmb χ u hc site x _)

theorem lifts_raise (e : Fin L) :
    Lifts (tensorBasis 𝕜) (fun l ↦ Function.update l e (l e + u))
      ((SpeciesMatter.system χ u hc (chain L) site).linkEmb e (raise u)) 1 := fun s l ↦ by
  rw [Module.End.one_apply, Finsupp.linearCombination_single]
  exact GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ Λ) (chain L) _ site e (raise u) s l
    (l e + u) 1 (raise_single _ _ _)

theorem lifts_lower (e : Fin L) :
    Lifts (tensorBasis 𝕜) (fun l ↦ Function.update l e (l e - u))
      ((SpeciesMatter.system χ u hc (chain L) site).linkEmb e (lower u)) 1 := fun s l ↦ by
  rw [Module.End.one_apply, Finsupp.linearCombination_single]
  exact GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ Λ) (chain L) _ site e (lower u) s l
    (l e - u) 1 (lower_single _ _ _)

theorem fluxOperator_tensorBasis (e : Fin L) (f : Λ → 𝕜) (s : ∀ v, X v) (l : Fin L → Λ) :
    (SpeciesMatter.system χ u hc (chain L) site).linkEmb e (fluxOperator f) (tensorBasis 𝕜 s l) =
      f (l e) • tensorBasis 𝕜 s l := by
  have h := GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : Fin L ↦ Λ) (chain L)
    (fun _ ↦ diagonalLink n (gaugeLink χ u hc)) site e (fluxOperator f) s l (l e) (f (l e))
    (by simp only [fluxOperator, diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

end Lifts

/-! ### The elimination -/

variable {site τ q}

/-- **Elimination of the gauge field on an open chain with several species of matter.** The
Hamiltonian of the gauge theory maps the states with the fluxes determined by the Gauss law to
one another and acts on them as the effective Hamiltonian of the matter alone: `H ∘ W = W ∘ H_eff`.
Source: arXiv:1611.00705, from `hamiltonian` to `spin_hamiltonian_raw`. -/
theorem speciesHamiltonian_comp_speciesEmbed (hq : ∀ v, IsCharge (site v) (τ v) (q v))
    (f : Fin L → Λ → 𝕜) {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Shifts (q v) 0 (M v))
    (t t' : Fin L → Matrix n n 𝕜) :
    speciesHamiltonian χ u hc site τ f M t t' ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ speciesEffectiveHamiltonian u site τ q f M t t' := by
  set S := SpeciesMatter.system χ u hc (chain L) site
  have hE : ∀ e, S.linkEmb e (fluxOperator (f e)) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ diagEnd fun s ↦ f e (gaussFlux (siteCharge q s) e • u) := fun e ↦
    comp_gaussEmbed_flux (f := fun l ↦ f e (l e)) fun s l ↦
      fluxOperator_tensorBasis χ u hc site e (f e) s l
  have hS : ∀ v, S.matterEmb v (M v) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ siteOp v (M v) := fun v ↦
    comp_gaussEmbed_of_neutral (lifts_matterEmb χ u hc site v (M v))
      (transports_siteOp_of_neutral (hM v))
  have hF : ∀ e, S.diracHopping τ (t e) (.forward e (.nil ((chain L).dst e)) :
        (chain L).Path ((chain L).src e) ((chain L).dst e)) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ ∑ b, ∑ a, t e a b • ((matterAlone site).jwCreation τ (Fin.castSucc e) a *
        (matterAlone site).jwAnnihilation τ (Fin.succ e) b) := fun e ↦ by
    refine comp_gaussEmbed_forward (e := e) ?_ (Transports.sum _ fun b _ ↦
      Transports.sum _ fun a _ ↦ Transports.smul ?_ _)
    · rw [SpeciesMatter.diracHopping_forward]
      refine Lifts.sum _ fun b _ ↦ Lifts.sum _ fun a _ ↦ Lifts.smul ?_ _
      have h := (lifts_jwCreation χ u hc site τ (Fin.castSucc e) a).mul
        ((lifts_raise χ u hc site e).mul (lifts_jwAnnihilation χ u hc site τ (Fin.succ e) b))
      rw [one_mul] at h
      exact h
    · rw [sub_eq_add_neg]
      exact (transports_jwCreation hq _ a).mul (transports_jwAnnihilation hq _ b)
  have hB : ∀ e, S.diracHopping τ (t' e) (.backward e (.nil ((chain L).src e)) :
        (chain L).Path ((chain L).dst e) ((chain L).src e)) ∘ₗ speciesEmbed u q =
      speciesEmbed u q ∘ₗ ∑ b, ∑ a, t' e a b • ((matterAlone site).jwCreation τ (Fin.succ e) a *
        (matterAlone site).jwAnnihilation τ (Fin.castSucc e) b) := fun e ↦ by
    refine comp_gaussEmbed_backward (e := e) ?_ (Transports.sum _ fun b _ ↦
      Transports.sum _ fun a _ ↦ Transports.smul ?_ _)
    · rw [SpeciesMatter.diracHopping_backward]
      refine Lifts.sum _ fun b _ ↦ Lifts.sum _ fun a _ ↦ Lifts.smul ?_ _
      have h := (lifts_jwCreation χ u hc site τ (Fin.succ e) a).mul
        ((lifts_lower χ u hc site e).mul (lifts_jwAnnihilation χ u hc site τ (Fin.castSucc e) b))
      rw [one_mul] at h
      exact h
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
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Shifts (q v) 0 (M v))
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
    exact fluxOperator_tensorBasis χ 1 hc site e _ s l
  have hC : ∀ v s l, S.matterEmb v (diagEnd fun x ↦ (q v x : 𝕜)) (B (s, l)) =
      (siteCharge q s v : 𝕜) • B (s, l) := fun v s l ↦ by
    simp only [B, tensorBasisBasis_apply]
    rw [lifts_matterEmb χ 1 hc site v _ s l, siteOp_single, diagEnd_single, mul_one,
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
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Shifts (q v) 0 (M v))
    {t t' : Fin L → Matrix n n 𝕜} {Y : Matrix n n 𝕜} {T : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)}
    (hT : ∀ v, (site v).IsGenerator Y (T v)) (hTq : ∀ v, Shifts (q v) 0 (T v))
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
      (Lifts.sum _ fun v _ ↦ lifts_matterEmb χ u hc site v (T v))
      (Transports.sum _ fun v _ ↦ transports_siteOp_of_neutral (hTq v))
  have hc' := SpeciesMatter.commute_globalGenerator_hamiltonian χ u hc (chain L) hT hTτ
    (P := Empty) Empty.elim Empty.elim f hTM ht ht'
  refine LinearMap.ext fun φ ↦ speciesEmbed_injective u q ?_
  have hH' := fun φ ↦ LinearMap.congr_fun hH φ
  have hG' := fun φ ↦ LinearMap.congr_fun hG φ
  simp only [LinearMap.comp_apply] at hH' hG'
  rw [Module.End.mul_apply, Module.End.mul_apply, ← hG', ← hH', ← hH', ← hG']
  exact LinearMap.congr_fun hc'.eq _

end Schwinger

end LGT

end
