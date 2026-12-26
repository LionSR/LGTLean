/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaussProtection
import LGTLean.Net.Leakage.Resonance

/-!
# No linear protection of `U(1)` uniform in the flux

The threshold of the linear protection in `LGTLean.Models.FluxMatter.GaussProtection` grows with
the background flux. This cannot be avoided. Let `e` be a link from `x` to `y`, and let the
perturbation be the transition
```
W = δ (|l⟩⟨l + 1| + |l + 1⟩⟨l|)
```
of its flux, a symmetric term of norm `δ` that changes the flux by one and violates the Gauss laws
at `x` and `y`. The energy of the transition in `λ Σ_v a_v Q_v + Σ_e (g²/2) E_e² + Σ_v m_v n_v` is
`λ (a_x - a_y) + g² (l + 1/2)`. For given `a_x ≠ a_y` it vanishes for arbitrarily large `λ`, with
the flux `l` of order `λ / g²`. Then a state of flux `l` on `e` in which the Gauss law `Q_x = n`
holds is mapped after the time `π / (2 δ)` to a state in which `Q_x = n + 1`
(`gaussLaw_violation_of_resonance`): the violation is complete, for arbitrarily small `δ` and
arbitrarily large `λ` (`exists_resonance`). A theorem with a threshold for `λ` that does not depend
on the flux is therefore false for every choice of the coefficients that distinguishes the two ends
of a link; if the coefficients agree, the transition costs only the energy `g² (l + 1/2)`.

This shows that the linear growth of the threshold with the flux is necessary. The quadratic term in
the *spread* `w` of the fluxes in `LGT.FluxMatter.abs_electric_sub_background_le` is not covered.

Source for the protection: arXiv:2007.00668, lines 148–280, where the links have finitely many
states.

## Main definitions

* `LGT.FluxMatter.fluxTransition` — the transition between two values of the flux.

## Main results

* `LGT.FluxMatter.isPerturbation_fluxTransition`.
* `LGT.FluxMatter.gaussLaw_violation_of_resonance`, `LGT.FluxMatter.exists_resonance`.
-/

open Finset ManyBody
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson GaugeSystem

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [LinearOrder V] [DecidableEq E]
  (Λ : Lattice V E) (s : V → ℤ)

local notation "𝕊" => system (integerPairing c) 1 (integerPairing_one c) Λ s

/-- The exchange of the fluxes `l` and `l + 1`, zero on the other fluxes. -/
def fluxExchange (l : ℤ) : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (Equiv.swap l (l + 1)) ∘ₗ
    fluxOperator fun j ↦ if j = l ∨ j = l + 1 then 1 else 0

/-- **The transition `δ (|l⟩⟨l + 1| + |l + 1⟩⟨l|)` of the flux of the link `e`.** -/
def fluxTransition (e : E) (l : ℤ) (δ : ℝ) : Module.End ℂ (StateSpace ℂ ℤ V E) :=
  (δ : ℂ) • (𝕊).linkEmb e (fluxExchange l)

/-- The transition exchanges two fluxes of the link. -/
theorem isAdjointPair_fluxTransition [Finite V] [Finite E] (e : E) (l : ℤ) (δ : ℝ) :
    IsAdjointPair (configBasis ℤ V E) (fluxTransition c Λ s e l δ) (fluxTransition c Λ s e l δ)
      (fun q ↦ (δ : ℂ) * if q.2 e = l ∨ q.2 e = l + 1 then 1 else 0)
      (fun q ↦ (δ : ℂ) * if q.2 e = l ∨ q.2 e = l + 1 then 1 else 0)
      (fun q ↦ (q.1, Function.update q.2 e (Equiv.swap l (l + 1) (q.2 e))))
      (fun q ↦ (q.1, Function.update q.2 e (Equiv.swap l (l + 1) (q.2 e)))) := by
  have h1 : ∀ q : Config ℤ V E, fluxTransition c Λ s e l δ (configBasis ℤ V E q) =
      ((δ : ℂ) * if q.2 e = l ∨ q.2 e = l + 1 then 1 else 0) •
        configBasis ℤ V E (q.1, Function.update q.2 e (Equiv.swap l (l + 1) (q.2 e))) := fun q ↦ by
    rw [configBasis_apply, configBasis_apply, fluxTransition, LinearMap.smul_apply,
      linkEmb_tensorBasis _ _ _ Λ s e (fluxExchange l) q.1 q.2 (Equiv.swap l (l + 1) (q.2 e))
        (if q.2 e = l ∨ q.2 e = l + 1 then 1 else 0), smul_smul]
    rw [fluxExchange, LinearMap.comp_apply, fluxOperator, diagEnd_single, mul_one,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have h2 : ∀ q : Config ℤ V E,
      ((δ : ℂ) * if q.2 e = l ∨ q.2 e = l + 1 then 1 else 0) ≠ 0 →
      Function.update (Function.update q.2 e (Equiv.swap l (l + 1) (q.2 e))) e
        (Equiv.swap l (l + 1) (Function.update q.2 e (Equiv.swap l (l + 1) (q.2 e)) e)) = q.2 ∧
      ((δ : ℂ) * if Equiv.swap l (l + 1) (q.2 e) = l ∨ Equiv.swap l (l + 1) (q.2 e) = l + 1
        then 1 else 0) = star ((δ : ℂ) * if q.2 e = l ∨ q.2 e = l + 1 then 1 else 0) := by
    intro q hq
    have h3 : q.2 e = l ∨ q.2 e = l + 1 := by
      by_contra h
      simp [h] at hq
    refine ⟨by simp, ?_⟩
    rcases h3 with h | h <;> simp [h]
  refine ⟨h1, h1, fun q hq ↦ ⟨Prod.ext rfl (h2 q hq).1, ?_⟩,
    fun q hq ↦ ⟨Prod.ext rfl (h2 q hq).1, ?_⟩⟩
  all_goals simpa using (h2 q hq).2

variable [Fintype V] [Fintype E]

/-- **The transition is a perturbation** localized in the two ends of the link, of norm `|δ|`, that
changes the flux by at most one. -/
theorem isPerturbation_fluxTransition (e : E) (l : ℤ) (δ : ℝ) :
    IsPerturbation c Λ s (fun _ : Unit ↦ Λ.linkEnds e) (fun _ ↦ fluxTransition c Λ s e l δ)
      (fun _ ↦ |δ|) 1 where
  mem _ := Subalgebra.smul_mem _ (linkEmb_mem_vertexNet (S := 𝕊) (fun _ ↦ parity_mul_self)
    (isGaussLaw_gaussOp c Λ s) (e := e) subset_rfl _) _
  nonneg _ := abs_nonneg _
  bounded _ := (isAdjointPair_fluxTransition c Λ s e l δ).isL2Bounded (abs_nonneg _) fun q ↦ by
    split_ifs <;> simp
  symm _ := (isAdjointPair_fluxTransition c Λ s e l δ).basisInner_apply
  flux_le _ e' q q' h := by
    rw [(isAdjointPair_fluxTransition c Λ s e l δ).left, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at h
    have h1 := left_ne_zero_of_mul h
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.mp (right_ne_zero_of_mul h)
    have h3 : q.2 e = l ∨ q.2 e = l + 1 := by
      by_contra h
      simp [h] at h1
    by_cases he : e' = e
    · subst he
      rcases h3 with h | h <;> simp [h]
    · simp [Function.update_of_ne he]

/-- **A complete violation of the Gauss law at a resonance.** Let the link `e` have the flux `l` in
the configuration `q`, and let the energy `λ (a_x - a_y) + f_e(l + 1) - f_e(l)` of the transition of
the flux of `e` to `l + 1` vanish, where `x` and `y` are the ends of `e`. Under
`λ Σ_v a_v Q_v + Σ_e f_e(E_e) + Σ_v m_v n_v + δ (|l⟩⟨l + 1| + h.c.)_e` with `δ > 0` the state `q`
evolves in the time `π / (2 δ)` into a state in which `Q_x` has increased by one: the part of the
state that violates the Gauss law at `x` has norm one. -/
theorem gaussLaw_violation_of_resonance {e : E} {a : V → ℤ} {lam δ : ℝ}
    (hδ : 0 < δ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (f : E → ℤ → ℝ)
    (m : V → ℝ) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (q : Config ℤ V E)
    (hres : lam * (a (Λ.src e) - a (Λ.dst e)) + (f e (q.2 e + 1) - f e (q.2 e)) = 0)
    {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
    (hU : IsGeneratedBy (configBasis ℤ V E) U (lam • ∑ v, (a v : ℝ) • gaussOp c Λ s v +
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
        plaq 0 f m 0 + fluxTransition c Λ s e (q.2 e) δ))) :
    ‖U (Real.pi / (2 * δ)) (toL2 (configBasis ℤ V E) (configBasis ℤ V E q)) -
      (cutoffSpace fun q' ↦ gaussValue Λ s (Λ.src e) q' = gaussValue Λ s (Λ.src e) q).starProjection
        (U (Real.pi / (2 * δ)) (toL2 (configBasis ℤ V E) (configBasis ℤ V E q)))‖ = 1 := by
  classical
  let q' : Config ℤ V E := (q.1, Function.update q.2 e (q.2 e + 1))
  have hg : ∀ v, gaussValue Λ s v q' = gaussValue Λ s v q +
      ((if Λ.src e = v then 1 else 0) - if Λ.dst e = v then 1 else 0) := fun v ↦ by
    change gaussCharge Λ s (Function.update q.2 e (q.2 e + 1)) v - _ = _
    rw [gaussCharge_update, gaussValue]
    ring
  -- the energies agree
  let ω : Config ℤ V E → ℝ := fun q ↦ lam * ∑ v, (a v : ℝ) * gaussValue Λ s v q + diagEnergy f m q
  have h1 : ∑ v, (a v : ℝ) * gaussValue Λ s v q' =
      ∑ v, (a v : ℝ) * gaussValue Λ s v q + (a (Λ.src e) - a (Λ.dst e)) := by
    simp only [hg, Int.cast_add, Int.cast_sub, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ite_true]
  have h2 : diagEnergy f m q' = diagEnergy f m q + (f e (q.2 e + 1) - f e (q.2 e)) := by
    have h3 : ∑ e', f e' (Function.update q.2 e (q.2 e + 1) e') =
        ∑ e', f e' (q.2 e') + (f e (q.2 e + 1) - f e (q.2 e)) := by
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single e (fun e' _ he' ↦ by
        rw [Function.update_of_ne he', sub_self]) (fun h ↦ absurd (mem_univ _) h),
        Function.update_self]
    change ∑ e', f e' (Function.update q.2 e (q.2 e + 1) e') + _ = _
    rw [h3, diagEnergy]
    ring
  have hω : ω q' = ω q := by
    change lam * _ + _ = lam * _ + _
    rw [h1, h2]
    linarith
  -- the action of the Hamiltonian
  have hH : ∀ q₀ : Config ℤ V E, (lam • ∑ v, (a v : ℝ) • gaussOp c Λ s v +
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
        plaq 0 f m 0 + fluxTransition c Λ s e (q.2 e) δ)) (configBasis ℤ V E q₀) =
      (ω q₀ : ℂ) • configBasis ℤ V E q₀ +
        fluxTransition c Λ s e (q.2 e) δ (configBasis ℤ V E q₀) := fun q₀ ↦ by
    have h3 := (isDiagonalAddTerms_fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c)
      Λ s plaq 0 f m 0 hloop).apply_basis q₀
    have h4 : ∀ i, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq 0 0
        (fermionHops (integerPairing c) 1 (integerPairing_one c) Λ s).1
        (fermionHops (integerPairing c) 1 (integerPairing_one c) Λ s).2 i = 0 := by
      rintro (i | i) <;> simp [flowTerms]
    simp only [h4, LinearMap.zero_apply, sum_const_zero, add_zero] at h3
    rw [LinearMap.add_apply, LinearMap.add_apply, h3, ← add_assoc]
    refine (congrArg (· + _ + _) (WindowTerms.smul_sum_smul_apply_basis
      (gaussOp_configBasis c Λ s) lam a q₀)).trans ?_
    rw [← add_smul, ← Complex.ofReal_add]
  have hW := isAdjointPair_fluxTransition c Λ s e (q.2 e) δ
  have h3 := hU.apply_pi_div_two_of_resonance hδ.ne' (i := q) (j := q') (ω := ω q)
    (by
      rw [hH, hW.left]
      simp only [true_or, ite_true, mul_one, Equiv.swap_apply_left, q'])
    (by
      rw [hH, hω, hW.left]
      simp only [q', Function.update_self, or_true, ite_true, mul_one, Equiv.swap_apply_right,
        Function.update_idem, Function.update_eq_self])
  have h4 : gaussValue Λ s (Λ.src e) q' ≠ gaussValue Λ s (Λ.src e) q := by
    rw [hg, ite_eq_left rfl, ite_eq_right (hloop e).symm]
    lia
  rw [sub_starProjection_cutoffSpace, h3, map_smul, diagonalL2_toL2_basis _ (C := 1)
    (fun q ↦ by split_ifs <;> simp), ite_eq_right h4, one_smul, norm_smul, norm_mul, norm_neg,
    Complex.norm_I, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_toL2_basis]

/-- **Resonances exist for arbitrarily large `λ`**, for the electric energy `(g²/2) E²` and
coefficients that differ at the ends of the link. -/
theorem exists_resonance {g : ℝ} (hg : g ≠ 0) {a₁ a₂ : ℤ} (ha : a₁ ≠ a₂) (lam₀ : ℝ) :
    ∃ lam ≥ lam₀, ∃ l : ℤ,
      lam * (a₁ - a₂) + (g ^ 2 / 2 * ((l + 1 : ℤ) : ℝ) ^ 2 - g ^ 2 / 2 * (l : ℝ) ^ 2) = 0 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hd : (a₂ : ℝ) - a₁ ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast ha.symm
  have hd1 : 1 ≤ |(a₂ : ℝ) - a₁| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ha.symm)
  obtain ⟨N, hN⟩ := exists_nat_ge (lam₀ / g ^ 2 + 1 / 2)
  refine ⟨g ^ 2 * (N + 1 / (2 * ((a₂ : ℝ) - a₁))), ?_, (a₂ - a₁) * N, ?_⟩
  · have h1 : |1 / (2 * ((a₂ : ℝ) - a₁))| ≤ 1 / 2 := by
      rw [abs_div, abs_one, abs_mul, abs_two]
      exact one_div_le_one_div_of_le two_pos (by linarith)
    have h2 := (abs_le.mp h1).1
    have h3 : lam₀ / g ^ 2 ≤ N + 1 / (2 * ((a₂ : ℝ) - a₁)) := by linarith
    exact (div_le_iff₀' hg2).mp h3
  · push_cast
    field_simp
    ring

end FluxMatter

end LGT

end
