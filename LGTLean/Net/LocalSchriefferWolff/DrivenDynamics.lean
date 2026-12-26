/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratedNet
import LGTLean.Net.LocalSchriefferWolff.InfiniteDynamics
import LGTLean.Net.QuasiLocalPropagator

/-!
# The dynamics of a driven infinite system

Let `𝔄` be a net of local algebras in a C*-algebra over an arbitrary set `V` of sites. A drive is a
time-dependent local potential: self-adjoint operators `H_Z(t)`, strongly measurable in `t`, with
```
sup_x Σ_{Z ∋ x} e^{κ |Z|} sup_t ‖H_Z(t)‖ < ∞
```
for one `κ > 0` (`ManyBody.IsDynamicalDrive`). In a finite region `Λ` it has the Hamiltonian
`H_Λ(t) = Σ_{Z ⊆ Λ} H_Z(t)` and the evolution `U_Λ(t) = 1 - i ∫₀ᵗ H_Λ(s) U_Λ(s) ds`. This file
proves that for all times `s`, `t` the evolution of quasi-local observables from `s` to `t`
converges in norm as `Λ` increases (`ManyBody.IsDynamicalDrive.hasPropagator`). The limits
`α_{s,t}` are isometric automorphisms of the quasi-local algebra with
`α_{r,s} ∘ α_{s,t} = α_{r,t}`, jointly continuous in `s` and `t`
(`ManyBody.IsDynamicalDrive.continuous_propagator`), and for a local `X`
```
α_{s,t}(X) - X = ∫_s^t α_{s,r}(δ_r(X)) dr,    δ_r(X) = Σ_Z i [H_Z(r), X]
```
(`ManyBody.IsDynamicalDrive.propagator_sub_eq_integral`; here the set of sites is countable, as the
limit is taken under the integral). The drive need not be periodic, nor continuous in time.

**Method.** Let `F` be a local potential and `C` a bound of the norm above. There are potentials
`Ψ(t)`, the same for all `Λ`, with `U_Λ(t) F_Λ U_Λ(t)* = Ψ(t)_Λ` for every `Λ`; they are determined
by these equations, by recursion over the subsets of `Λ`. As `Ψ' = -i [H, Ψ]` as potentials, the sum
```
Σ_{Z ⊆ Λ} e^{(κ - 2 C t) |Z|} ‖Ψ(t)_Z‖
```
does not increase in `0 ≤ t ≤ κ / (2 C)` (`ManyBody.exists_evolved_potential`): a term on `Z`
spreads with a rate at most `2 C |Z|`, and this is the derivative of the weight. If `F` has a
single term, `Σ_Z ‖Ψ(t)_Z‖` is finite and `Ψ(t)_Λ` converges. The evolution over a longer time is a
product of such steps. No Lieb–Robinson bound is used.

This file mentions no gauge theory and belongs in QICLean.

Sources: arXiv:1509.05386, lines 630–653, for the drive and its evolution in a finite volume; the
infinite volume is not treated there. For Hamiltonians that do not depend on time the existence of
the dynamics is Bratteli and Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
Theorem 6.2.4.

## Main definitions

* `ManyBody.IsDynamicalDrive` — time-dependent potentials that generate a dynamics.
* `ManyBody.Potential.ofTotal` — the potential with given operators in the finite regions.

## Main results

* `ManyBody.exists_evolved_potential` — the evolution of a potential, with its decay.
* `ManyBody.IsDynamicalDrive.hasPropagator` — the existence of the dynamics.
* `ManyBody.IsDynamicalDrive.continuous_propagator`,
  `ManyBody.IsDynamicalDrive.propagator_sub_eq_integral` — continuity and the equation of motion.
* `ManyBody.IsDynamicalDrive.propagator_periodic` — periodic drives.
* `ManyBody.IsDynamicalPotential.propagator_eq_dynamics` — a drive that does not depend on time.
-/

open Finset Filter Topology NormedSpace MeasureTheory LGT.PeriodicAverage

namespace ManyBody

variable {V : Type*} [DecidableEq V] {A : Type*}

/-! ### Potentials with given operators -/

namespace Potential

section OfTotal

variable [AddCommGroup A]

/-- **The potential `Φ` with `Σ_{Z ⊆ Λ} Φ_Z = X_Λ`** for every `Λ`, by recursion. -/
def ofTotal (X : Finset V → A) (Z : Finset V) : A :=
  X Z - ∑ W : {W // W ∈ Z.ssubsets}, ofTotal X W
termination_by #Z
decreasing_by exact card_lt_card (mem_ssubsets.mp W.property)

theorem ofTotal_eq (X : Finset V → A) (Z : Finset V) :
    ofTotal X Z = X Z - ∑ W ∈ Z.ssubsets, ofTotal X W := by
  rw [ofTotal, ← sum_coe_sort Z.ssubsets]

theorem totalOn_eq_add_sum_ssubsets (Φ : Finset V → A) (Λ : Finset V) :
    totalOn Λ Φ = Φ Λ + ∑ W ∈ Λ.ssubsets, Φ W :=
  (add_sum_erase _ _ (mem_powerset_self Λ)).symm

@[simp]
theorem totalOn_ofTotal (X : Finset V → A) (Λ : Finset V) : totalOn Λ (ofTotal X) = X Λ := by
  rw [totalOn_eq_add_sum_ssubsets, ofTotal_eq, sub_add_cancel]

omit [DecidableEq V] in
/-- **A potential is determined by its operators in the finite regions.** -/
theorem ext_of_totalOn {Φ Ψ : Finset V → A} (h : ∀ Λ, totalOn Λ Φ = totalOn Λ Ψ) : Φ = Ψ := by
  classical
  funext Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    have h1 := h Z
    rw [totalOn_eq_add_sum_ssubsets, totalOn_eq_add_sum_ssubsets,
      sum_congr rfl fun W hW ↦ ih W (mem_ssubsets.mp hW)] at h1
    exact add_right_cancel h1

end OfTotal

theorem isLocal_ofTotal [Ring A] [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} {X : Finset V → A}
    (hX : ∀ Z, X Z ∈ 𝔄.region Z) : IsLocal 𝔄 (ofTotal X) := by
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    rw [ofTotal_eq]
    exact sub_mem (hX Z) (sum_mem fun W hW ↦
      𝔄.mono (mem_ssubsets.mp hW).subset (ih W (mem_ssubsets.mp hW)))

theorem continuous_ofTotal [NormedAddCommGroup A] {X : ℝ → Finset V → A}
    (hX : ∀ Z, Continuous fun t ↦ X t Z) (Z : Finset V) : Continuous fun t ↦ ofTotal (X t) Z := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    simp only [ofTotal_eq _ Z]
    exact (hX Z).sub (continuous_finsetSum _ fun W hW ↦ ih W (mem_ssubsets.mp hW))

end Potential

open Potential

/-! ### The decay of an evolved potential -/

/-- The pairs of regions that meet and have the union `Z`. -/
private def pairs (Z : Finset V) : Finset (Finset V × Finset V) :=
  (Z.powerset ×ˢ Z.powerset).filter fun p ↦ ¬Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Z

/-- The spreading of the terms is compensated by the derivative of the weight. -/
private theorem sum_pairs_le {b w : Finset V → ℝ} (hb : ∀ Z, 0 ≤ b Z) (hw : ∀ Z, 0 ≤ w Z)
    {κ θ C : ℝ} (hθ : 0 ≤ θ) (hθκ : θ ≤ κ) (hC : NormLE κ b C) (Λ : Finset V) :
    ∑ Z ∈ Λ.powerset, Real.exp (θ * #Z) * ∑ p ∈ pairs Z, 2 * (b p.1 * w p.2) ≤
      ∑ Z ∈ Λ.powerset, 2 * C * #Z * (Real.exp (θ * #Z) * w Z) := by
  have hf : ∀ Z, 0 ≤ Real.exp (θ * #Z) * b Z := fun Z ↦ mul_nonneg (Real.exp_pos _).le (hb Z)
  have hy : ∀ y : V, ∑ Z ∈ Λ.powerset with y ∈ Z, Real.exp (θ * #Z) * b Z ≤ C := fun y ↦ by
    have h1 := (hC.mono_rate .one hθκ) y Λ
    simpa only [Pi.one_apply, one_mul, Real.norm_of_nonneg (hb _)] using h1
  calc _ = ∑ Z ∈ Λ.powerset, ∑ p ∈ pairs Z, Real.exp (θ * #Z) * (2 * (b p.1 * w p.2)) := by
        simp only [mul_sum]
    _ = ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2,
          Real.exp (θ * #(p.1 ∪ p.2)) * (2 * (b p.1 * w p.2)) :=
        sum_powerset_pairs Λ fun Z p ↦ Real.exp (θ * #Z) * (2 * (b p.1 * w p.2))
    _ ≤ ∑ p ∈ Λ.powerset ×ˢ Λ.powerset with ¬Disjoint p.1 p.2,
          Real.exp (θ * #p.1) * b p.1 * (2 * (Real.exp (θ * #p.2) * w p.2)) := by
        refine sum_le_sum fun p _ ↦ ?_
        have h1 : Real.exp (θ * #(p.1 ∪ p.2)) ≤ Real.exp (θ * #p.1) * Real.exp (θ * #p.2) := by
          rw [← Real.exp_add, ← mul_add]
          gcongr
          exact_mod_cast card_union_le p.1 p.2
        have h2 := mul_nonneg (hb p.1) (hw p.2)
        calc _ ≤ Real.exp (θ * #p.1) * Real.exp (θ * #p.2) * (2 * (b p.1 * w p.2)) := by gcongr
          _ = _ := by ring
    _ = ∑ Z₂ ∈ Λ.powerset, (∑ Z₁ ∈ Λ.powerset with ¬Disjoint Z₁ Z₂, Real.exp (θ * #Z₁) * b Z₁) *
          (2 * (Real.exp (θ * #Z₂) * w Z₂)) := by
        rw [sum_filter, sum_product_right]
        refine sum_congr rfl fun Z₂ _ ↦ ?_
        rw [sum_mul, sum_filter]
    _ ≤ ∑ Z₂ ∈ Λ.powerset, #Z₂ * C * (2 * (Real.exp (θ * #Z₂) * w Z₂)) := by
        refine sum_le_sum fun Z₂ _ ↦ mul_le_mul_of_nonneg_right ?_
          (mul_nonneg zero_le_two (mul_nonneg (Real.exp_pos _).le (hw Z₂)))
        refine (sum_not_disjoint_le_sum hf Z₂).trans ?_
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun y _ ↦ hy y
    _ = _ := sum_congr rfl fun Z _ ↦ by ring

/-- The weighted sum of a solution of the system of differential inequalities does not increase. -/
private theorem weighted_sum_le {b : Finset V → ℝ} {w g : Finset V → ℝ → ℝ} (hb : ∀ Z, 0 ≤ b Z)
    (hw : ∀ Z t, 0 ≤ t → 0 ≤ w Z t) (hd : ∀ Z t, HasDerivAt (w Z) (g Z t) t)
    (hg : ∀ Z t, 0 ≤ t → g Z t ≤ ∑ p ∈ pairs Z, 2 * (b p.1 * w p.2 t)) {κ C : ℝ} (hC0 : 0 ≤ C)
    (hC : NormLE κ b C) (Λ : Finset V) {t : ℝ} (ht : 0 ≤ t) (htκ : 2 * C * t ≤ κ) :
    ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * t) * #Z) * w Z t ≤
      ∑ Z ∈ Λ.powerset, Real.exp (κ * #Z) * w Z 0 := by
  set f : ℝ → ℝ := fun s ↦ ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * s) * #Z) * w Z s with hf
  have h1 : ∀ s, HasDerivAt f (∑ Z ∈ Λ.powerset,
      (Real.exp ((κ - 2 * C * s) * #Z) * (-(2 * C) * #Z) * w Z s +
        Real.exp ((κ - 2 * C * s) * #Z) * g Z s)) s := fun s ↦ by
    refine HasDerivAt.fun_sum fun Z _ ↦ HasDerivAt.fun_mul ?_ (hd Z s)
    have h2 : HasDerivAt (fun s ↦ (κ - 2 * C * s) * #Z) (-(2 * C) * #Z) s := by
      simpa using (((hasDerivAt_id s).const_mul (2 * C)).const_sub κ).mul_const (#Z : ℝ)
    exact h2.exp
  have h2 : AntitoneOn f (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (h1 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h1 s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(h1 s).deriv]
    have hs0 : 0 ≤ s := hs.1.le
    have h3 : 2 * C * s ≤ 2 * C * t := by
      have := hs.2.le
      gcongr
    have h4 : 0 ≤ 2 * C * s := by positivity
    have h5 := sum_pairs_le hb (fun Z ↦ hw Z s hs0) (θ := κ - 2 * C * s) (by linarith) (by linarith)
      hC Λ
    have h6 : ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * s) * #Z) * g Z s ≤
        ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * s) * #Z) *
          ∑ p ∈ pairs Z, 2 * (b p.1 * w p.2 s) := by
      refine sum_le_sum fun Z _ ↦ ?_
      gcongr
      exact hg Z s hs0
    have h7 : ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * s) * #Z) * (-(2 * C) * #Z) * w Z s =
        -∑ Z ∈ Λ.powerset, 2 * C * #Z * (Real.exp ((κ - 2 * C * s) * #Z) * w Z s) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun Z _ ↦ by ring
    rw [sum_add_distrib, h7]
    linarith
  have h3 := h2 (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa only [hf, mul_zero, sub_zero] using h3

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}

section Evolved

variable {H : Finset V → ℝ → A} {b : Finset V → ℝ}
  (hm : ∀ Z, AEStronglyMeasurable (H Z) volume) (hs : ∀ Z t, IsSelfAdjoint (H Z t))
  (hb : ∀ Z t, ‖H Z t‖ ≤ b Z)

include hm in
omit [DecidableEq V] in
private theorem aestronglyMeasurable_hamiltonian (Λ : Finset V) :
    AEStronglyMeasurable (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) volume :=
  aestronglyMeasurable_fun_sum _ fun Z _ ↦ hm Z

include hb in
omit [DecidableEq V] in
private theorem norm_hamiltonian_le (Λ : Finset V) (t : ℝ) :
    ‖∑ Z ∈ Λ.powerset, H Z t‖ ≤ ∑ Z ∈ Λ.powerset, b Z :=
  norm_sum_le_of_le _ fun Z _ ↦ hb Z t

include hs in
omit [DecidableEq V] in
private theorem isSelfAdjoint_hamiltonian (Λ : Finset V) (t : ℝ) :
    IsSelfAdjoint (∑ Z ∈ Λ.powerset, H Z t) :=
  isSelfAdjoint_sum _ fun Z _ ↦ hs Z t

include hm hs hb in
/-- **The evolution of a local potential** under a drive with
`sup_x Σ_{Z ∋ x} e^{κ |Z|} sup_t ‖H_Z(t)‖ ≤ C`: there are local potentials `Ψ(t)` with
`Ψ(t)_Λ = U_Λ(t) F_Λ U_Λ(t)*` in every finite region `Λ`, and for `0 ≤ t ≤ κ / (2 C)`
`Σ_{Z ⊆ Λ} e^{(κ - 2 C t) |Z|} ‖Ψ(t)_Z‖ ≤ Σ_{Z ⊆ Λ} e^{κ |Z|} ‖F_Z‖`. -/
theorem exists_evolved_potential (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hl : ∀ Z t, H Z t ∈ 𝔄.region Z) {κ C : ℝ} (hC0 : 0 ≤ C) (hC : NormLE κ b C)
    {U : Finset V → ℝ → A} (hU : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) (U Λ))
    {F : Finset V → A} (hF : IsLocal 𝔄 F) :
    ∃ Ψ : ℝ → Finset V → A, (∀ t, IsLocal 𝔄 (Ψ t)) ∧
      (∀ t Λ, totalOn Λ (Ψ t) = U Λ t * totalOn Λ F * star (U Λ t)) ∧
      ∀ t, 0 ≤ t → 2 * C * t ≤ κ → ∀ Λ : Finset V,
        ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * t) * #Z) * ‖Ψ t Z‖ ≤
          ∑ Z ∈ Λ.powerset, Real.exp (κ * #Z) * ‖F Z‖ := by
  have hKm := aestronglyMeasurable_hamiltonian hm
  have hKn := norm_hamiltonian_le hb
  have hKs := isSelfAdjoint_hamiltonian hs
  have hb0 : ∀ Z, 0 ≤ b Z := fun Z ↦ (norm_nonneg _).trans (hb Z 0)
  have hKl : ∀ Λ t, ∑ Z ∈ Λ.powerset, H Z t ∈ 𝔄.region Λ := fun Λ t ↦
    IsLocal.totalOn_mem (Φ := fun Z ↦ H Z t) (fun Z ↦ hl Z t) Λ
  have hUm : ∀ Λ t, U Λ t ∈ 𝔄.region Λ := fun Λ ↦
    (hU Λ).mem (hKm Λ) (hKn Λ) (hKs Λ) (hcl Λ) (hKl Λ)
  set X : ℝ → Finset V → A := fun t Λ ↦ U Λ t * totalOn Λ F * star (U Λ t) with hX
  have hXl : ∀ t Λ, X t Λ ∈ 𝔄.region Λ := fun t Λ ↦ by
    have h2 := (hU Λ).star_mem (hKm Λ) (hKn Λ) (hKs Λ) (hcl Λ) (hKl Λ) t
    exact mul_mem (mul_mem (hUm Λ t) (hF.totalOn_mem Λ)) h2
  set Ψ : ℝ → Finset V → A := fun t ↦ ofTotal (X t) with hΨ
  have hΨt : ∀ t Λ, totalOn Λ (Ψ t) = X t Λ := fun t Λ ↦ totalOn_ofTotal _ _
  have hΨl : ∀ t, IsLocal 𝔄 (Ψ t) := fun t ↦ isLocal_ofTotal (hXl t)
  have hΨc : ∀ Z, Continuous fun t ↦ Ψ t Z := continuous_ofTotal fun Λ ↦ by
    have := (hU Λ).continuous
    fun_prop
  refine ⟨Ψ, hΨl, hΨt, fun t ht htκ Λ ↦ ?_⟩
  -- the bound of the commutator with the drive
  set g : Finset V → ℝ → ℝ := fun Z s ↦ ∑ p ∈ pairs Z, 2 * (b p.1 * ‖Ψ s p.2‖) with hg
  have hgc : ∀ Z, Continuous (g Z) := fun Z ↦ continuous_finsetSum _ fun p _ ↦ by
    have := hΨc p.2
    fun_prop
  have hg0 : ∀ Z s, 0 ≤ g Z s := fun Z s ↦ sum_nonneg fun p _ ↦
    mul_nonneg zero_le_two (mul_nonneg (hb0 _) (norm_nonneg _))
  have hadn : ∀ Z s, ‖adPot (fun W ↦ H W s) (Ψ s) Z‖ ≤ g Z s := fun Z s ↦
    (norm_adPot_le _ _ Z).trans (sum_le_sum fun p _ ↦ by
      gcongr
      exact hb _ _)
  have hadm : ∀ Z, AEStronglyMeasurable (fun s ↦ adPot (fun W ↦ H W s) (Ψ s) Z) volume := fun Z ↦
    aestronglyMeasurable_fun_sum _ fun p _ ↦
      ((hm p.1).mul (hΨc p.2).aestronglyMeasurable).sub
        ((hΨc p.2).aestronglyMeasurable.mul (hm p.1))
  -- the equation of motion of the potential
  have hode : ∀ s, Ψ s = fun Z ↦ F Z - Complex.I • ∫ r in (0 : ℝ)..s,
      adPot (fun W ↦ H W r) (Ψ r) Z := fun s ↦ by
    refine ext_of_totalOn fun Λ ↦ ?_
    have h1 := (hU Λ).conj_star_sub_eq (hKm Λ) (hKn Λ) (hKs Λ) (totalOn Λ F) s
    rw [hΨt]
    change U Λ s * totalOn Λ F * star (U Λ s) = _
    rw [sub_eq_iff_eq_add'.mp h1, ← sub_eq_add_neg]
    simp only [totalOn, sum_sub_distrib, ← smul_sum]
    rw [← intervalIntegral.integral_finsetSum fun Z _ ↦
      intervalIntegrable_of_norm_le (hadm Z) (hgc Z) (hadn Z) _ _]
    congr 2
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have h2 := totalOn_adPot (𝔄 := 𝔄) (Q := fun W ↦ H W r) (fun Z ↦ hl Z r) (hΨl r) Λ
    rw [hΨt] at h2
    exact h2.symm
  set w : Finset V → ℝ → ℝ := fun Z s ↦ ‖F Z‖ + ∫ r in (0 : ℝ)..s, g Z r with hw
  have hΨw : ∀ Z s, 0 ≤ s → ‖Ψ s Z‖ ≤ w Z s := fun Z s hs0 ↦ by
    rw [hode s]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hs0 (.of_forall fun r _ ↦ hadn Z r)
      ((hgc Z).intervalIntegrable _ _)
  have h1 := weighted_sum_le (w := w) (g := g) hb0
    (fun Z s hs0 ↦ (norm_nonneg _).trans (hΨw Z s hs0))
    (fun Z s ↦ ((hgc Z).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _)
    (fun Z s hs0 ↦ sum_le_sum fun p _ ↦ by
      have h2 := hb0 p.1
      gcongr
      exact hΨw _ _ hs0) hC0 hC Λ ht htκ
  refine (sum_le_sum fun Z _ ↦ ?_).trans (h1.trans_eq ?_)
  · gcongr
    exact hΨw Z t ht
  · simp [hw]

include hm hs hb in
/-- Convergence after a unit of time, for a weak drive. -/
private theorem exists_tendsto_conj_one (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hl : ∀ Z t, H Z t ∈ 𝔄.region Z) {κ C : ℝ} (hC0 : 0 ≤ C) (hC : NormLE κ b C) (hκ : 2 * C ≤ κ)
    {U : Finset V → ℝ → A} (hU : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) (U Λ))
    {S : Finset V} {X : A} (hX : X ∈ 𝔄.region S) :
    ∃ Y, Tendsto (fun Λ ↦ U Λ 1 * X * star (U Λ 1)) atTop (𝓝 Y) := by
  set F : Finset V → A := Pi.single S X with hF
  have hFl : IsLocal 𝔄 F := fun Z ↦ by
    by_cases hZ : Z = S
    · subst hZ
      rwa [hF, Pi.single_eq_same]
    · rw [hF, Pi.single_eq_of_ne hZ]
      exact zero_mem _
  obtain ⟨Ψ, -, h1, h2⟩ := exists_evolved_potential hm hs hb hcl hl hC0 hC hU hFl
  have h3 : ∀ Λ : Finset V, ∑ Z ∈ Λ.powerset, ‖Ψ 1 Z‖ ≤ Real.exp (κ * #S) * ‖X‖ := fun Λ ↦ by
    calc _ ≤ ∑ Z ∈ Λ.powerset, Real.exp ((κ - 2 * C * 1) * #Z) * ‖Ψ 1 Z‖ :=
          sum_le_sum fun Z _ ↦ le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
            (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
      _ ≤ ∑ Z ∈ Λ.powerset, Real.exp (κ * #Z) * ‖F Z‖ := h2 1 zero_le_one (by linarith) Λ
      _ ≤ ∑ Z ∈ Λ.powerset, if Z = S then Real.exp (κ * #S) * ‖X‖ else 0 := by
          refine sum_le_sum fun Z _ ↦ ?_
          split_ifs with hZ
          · rw [hZ, hF, Pi.single_eq_same]
          · rw [hF, Pi.single_eq_of_ne hZ, norm_zero, mul_zero]
      _ ≤ _ := by
          rw [sum_ite_eq']
          split_ifs
          exacts [le_rfl, by positivity]
  refine ⟨_, (tendsto_totalOn (summable_of_sum_powerset_le h3)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop S] with Λ hΛ
  have h5 : totalOn Λ F = X := by
    rw [totalOn, sum_eq_single S (fun Z _ hZ ↦ by rw [hF, Pi.single_eq_of_ne hZ])
      (fun h ↦ absurd (mem_powerset.mpr hΛ) h), hF, Pi.single_eq_same]
  rw [h1, h5]

end Evolved

/-! ### Drives -/

omit [DecidableEq V] in
/-- The quasi-local algebra contains the closures of the local algebras. -/
theorem LocalNet.closure_region_le_quasiLocal (𝔄 : LocalNet ℂ V A) (Λ : Finset V) :
    𝔄.closure.region Λ ≤ 𝔄.quasiLocal :=
  Subalgebra.topologicalClosure_minimal (𝔄.region_le_quasiLocal Λ) 𝔄.isClosed_quasiLocal

private theorem normLE_of_norm_le_apply {H : Finset V → ℝ → A}
    {b : Finset V → ℝ} {κ C : ℝ} (hC : NormLE κ b C) (hb : ∀ Z t, ‖H Z t‖ ≤ b Z) (t : ℝ) :
    NormLE κ (fun Z ↦ H Z t) C := fun x Λ ↦ by
  refine (sum_le_sum fun Z _ ↦ ?_).trans (hC x Λ)
  rw [Pi.one_apply, one_mul, one_mul]
  have := (hb Z t).trans (Real.le_norm_self _)
  gcongr

/-- **Drives that generate a dynamics**: time-dependent potentials whose terms are local,
self-adjoint and strongly measurable functions of time, with
`sup_x Σ_{Z ∋ x} e^{κ |Z|} sup_t ‖H_Z(t)‖ < ∞` for one `κ > 0`. -/
structure IsDynamicalDrive (𝔄 : LocalNet ℂ V A) (H : Finset V → ℝ → A) : Prop where
  /-- The terms are strongly measurable functions of time. -/
  aestronglyMeasurable : ∀ Z, AEStronglyMeasurable (H Z) volume
  /-- The terms are local. -/
  isLocal : ∀ Z t, H Z t ∈ 𝔄.region Z
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ Z t, IsSelfAdjoint (H Z t)
  /-- The terms have bounds `b_Z`, uniform in time, with a finite norm of positive decay rate. -/
  finite : ∃ κ > 0, ∃ b : Finset V → ℝ, HasFiniteNorm κ b ∧ ∀ Z t, ‖H Z t‖ ≤ b Z

/-- A potential that does not depend on time is a drive. -/
theorem IsDynamicalPotential.isDynamicalDrive {Φ : Finset V → A}
    (h : IsDynamicalPotential 𝔄 Φ) : IsDynamicalDrive 𝔄 fun Z _ ↦ Φ Z where
  aestronglyMeasurable _ := aestronglyMeasurable_const
  isLocal Z _ := h.isLocal Z
  isSelfAdjoint Z _ := congrFun h.star_eq Z
  finite := by
    obtain ⟨κ, hκ, C, hC⟩ := h.finite
    exact ⟨κ, hκ, fun Z ↦ ‖Φ Z‖, ⟨C, fun x Λ ↦ by simpa only [norm_norm] using hC x Λ⟩,
      fun _ _ ↦ le_rfl⟩

namespace IsDynamicalDrive

variable {H H' : Finset V → ℝ → A}

theorem add (h : IsDynamicalDrive 𝔄 H) (h' : IsDynamicalDrive 𝔄 H') :
    IsDynamicalDrive 𝔄 fun Z t ↦ H Z t + H' Z t where
  aestronglyMeasurable Z := (h.aestronglyMeasurable Z).add (h'.aestronglyMeasurable Z)
  isLocal Z t := add_mem (h.isLocal Z t) (h'.isLocal Z t)
  isSelfAdjoint Z t := (h.isSelfAdjoint Z t).add (h'.isSelfAdjoint Z t)
  finite := by
    obtain ⟨κ, hκ, b, hf, hb⟩ := h.finite
    obtain ⟨κ', hκ', b', hf', hb'⟩ := h'.finite
    exact ⟨min κ κ', lt_min hκ hκ', b + b', (((hf.mono_rate (min_le_left _ _)).normLE).add
      ((hf'.mono_rate (min_le_right _ _)).normLE) .one).hasFiniteNorm,
      fun Z t ↦ (norm_add_le _ _).trans (add_le_add (hb Z t) (hb' Z t))⟩

variable (h : IsDynamicalDrive 𝔄 H)
include h

/-- At every time the drive is a potential with a dynamics of its own. -/
theorem isDynamicalPotential (t : ℝ) : IsDynamicalPotential 𝔄 fun Z ↦ H Z t := by
  obtain ⟨κ, hκ, b, ⟨C, hC⟩, hb⟩ := h.finite
  exact ⟨fun Z ↦ h.isLocal Z t, funext fun Z ↦ h.isSelfAdjoint Z t, κ, hκ, C,
    normLE_of_norm_le_apply hC hb t⟩

theorem aestronglyMeasurable_sum (Λ : Finset V) :
    AEStronglyMeasurable (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) volume :=
  aestronglyMeasurable_hamiltonian h.aestronglyMeasurable Λ

theorem exists_norm_sum_le (Λ : Finset V) : ∃ M, ∀ t, ‖∑ Z ∈ Λ.powerset, H Z t‖ ≤ M := by
  obtain ⟨κ, -, b, -, hb⟩ := h.finite
  exact ⟨_, norm_hamiltonian_le hb Λ⟩

theorem isSelfAdjoint_sum (Λ : Finset V) (t : ℝ) : IsSelfAdjoint (∑ Z ∈ Λ.powerset, H Z t) :=
  isSelfAdjoint_hamiltonian h.isSelfAdjoint Λ t

/-- The drive has an evolution in every finite region. -/
theorem exists_isEvolution (Λ : Finset V) :
    ∃ U, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) U :=
  let ⟨_, hM⟩ := h.exists_norm_sum_le Λ
  ManyBody.exists_isEvolution (h.aestronglyMeasurable_sum Λ) hM

variable {U : Finset V → ℝ → A}
  (hU : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) (U Λ))
include hU

theorem mem_unitary (Λ : Finset V) (t : ℝ) : U Λ t ∈ unitary A :=
  let ⟨_, hM⟩ := h.exists_norm_sum_le Λ
  (hU Λ).mem_unitary (h.aestronglyMeasurable_sum Λ) hM (h.isSelfAdjoint_sum Λ) t

/-- The evolution between two times as an evolution, with another clock. -/
private theorem isEvolution_affine (Λ : Finset V) (a r : ℝ) :
    IsEvolution (fun s ↦ ∑ Z ∈ Λ.powerset, r • H Z (a + r * s))
      (fun s ↦ U Λ (a + r * s) * star (U Λ a)) := by
  obtain ⟨M, hM⟩ := h.exists_norm_sum_le Λ
  simpa only [smul_sum] using
    (hU Λ).comp_affine (h.aestronglyMeasurable_sum Λ) hM (h.isSelfAdjoint_sum Λ) a r

/-- **The conjugations converge for a small step in time.** -/
private theorem conjConverges_step {κ C : ℝ} {b : Finset V → ℝ} (hC0 : 0 ≤ C)
    (hC : NormLE κ b C) (hb : ∀ Z t, ‖H Z t‖ ≤ b Z) (a r : ℝ) (hr : 2 * (|r| * C) ≤ κ) :
    ConjConverges 𝔄.quasiLocal (fun Λ ↦ U Λ (a + r) * star (U Λ a)) atTop := by
  have hEv := fun Λ ↦ h.isEvolution_affine hU Λ a r
  have hm : ∀ Z, AEStronglyMeasurable (fun s ↦ r • H Z (a + r * s)) volume := fun Z ↦
    (aestronglyMeasurable_comp_affine (h.aestronglyMeasurable Z) a r).const_smul r
  have hs : ∀ Z s, IsSelfAdjoint (r • H Z (a + r * s)) := fun Z s ↦
    (IsSelfAdjoint.all r).smul (h.isSelfAdjoint Z _)
  have hb' : ∀ Z s, ‖r • H Z (a + r * s)‖ ≤ |r| * b Z := fun Z s ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact hb Z _
  have hl : ∀ Z s, r • H Z (a + r * s) ∈ 𝔄.closure.region Z := fun Z s ↦ by
    rw [← Complex.coe_smul]
    exact (𝔄.closure.region Z).smul_mem (𝔄.region_le_closure Z (h.isLocal Z _)) _
  have hC' : NormLE κ (fun Z ↦ |r| * b Z) (|r| * C) :=
    hC.of_norm_le_mul (abs_nonneg r) .one fun Z ↦ by rw [norm_mul, Real.norm_eq_abs, abs_abs]
  have hKl : ∀ Λ s, ∑ Z ∈ Λ.powerset, r • H Z (a + r * s) ∈ 𝔄.closure.region Λ := fun Λ s ↦
    IsLocal.totalOn_mem (Φ := fun Z ↦ r • H Z (a + r * s)) (fun Z ↦ hl Z s) Λ
  refine .of_dense (fun Λ ↦ mul_mem (h.mem_unitary hU Λ _)
    (Unitary.star_mem (h.mem_unitary hU Λ _))) 𝔄.isClosed_quasiLocal (fun Λ X hX ↦ ?_)
    𝔄.coe_quasiLocal.subset fun X hX ↦ ?_
  · have h1 := (hEv Λ).mem (aestronglyMeasurable_hamiltonian hm Λ) (norm_hamiltonian_le hb' Λ)
      (isSelfAdjoint_hamiltonian hs Λ) (𝔄.isClosed_closure Λ) (hKl Λ) 1
    have h2 := (hEv Λ).star_mem (aestronglyMeasurable_hamiltonian hm Λ) (norm_hamiltonian_le hb' Λ)
      (isSelfAdjoint_hamiltonian hs Λ) (𝔄.isClosed_closure Λ) (hKl Λ) 1
    rw [mul_one] at h1 h2
    exact mul_mem (mul_mem (𝔄.closure_region_le_quasiLocal Λ h1) hX)
      (𝔄.closure_region_le_quasiLocal Λ h2)
  · obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hX
    simpa only [mul_one] using exists_tendsto_conj_one hm hs hb' 𝔄.isClosed_closure hl
      (mul_nonneg (abs_nonneg r) hC0) hC' hr hEv (𝔄.region_le_closure S hS)

/-- **The existence of the dynamics of a driven infinite system.** For a drive with
`sup_x Σ_{Z ∋ x} e^{κ |Z|} sup_t ‖H_Z(t)‖ < ∞`, `κ > 0`, the evolutions of quasi-local observables
in the finite regions converge in norm, for all initial and final times. -/
theorem hasPropagator : HasPropagator 𝔄 U := by
  refine ⟨h.mem_unitary hU, fun s t ↦ ?_⟩
  obtain ⟨κ, hκ, b, ⟨C, hC⟩, hb⟩ := h.finite
  have hC' := hC.mono (le_max_right 0 C)
  set C' := max 0 C
  have hC0 : 0 ≤ C' := le_max_left _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (|s - t| * C') / κ)
  have hn0 : (0 : ℝ) < n := (by positivity : 0 ≤ 2 * (|s - t| * C') / κ).trans_lt hn
  have hr : 2 * (|(s - t) / n| * C') ≤ κ := by
    rw [div_lt_iff₀ hκ] at hn
    rw [abs_div, abs_of_pos hn0, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hn0]
    linarith
  have hu := h.mem_unitary hU
  have h1 : ∀ j : ℕ, ConjConverges 𝔄.quasiLocal
      (fun Λ ↦ U Λ (t + j * ((s - t) / n)) * star (U Λ t)) atTop := fun j ↦ by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, (Unitary.mem_iff.mp (hu _ t)).2]
      exact .one
    | succ j ih =>
      have h2 := ih.mul (h.conjConverges_step hU hC0 hC' hb (t + j * ((s - t) / n)) _ hr)
        fun Λ ↦ mul_mem (hu Λ _) (Unitary.star_mem (hu Λ _))
      have h3 : ∀ Λ, U Λ (t + j * ((s - t) / n) + (s - t) / n) *
          star (U Λ (t + j * ((s - t) / n))) * (U Λ (t + j * ((s - t) / n)) * star (U Λ t)) =
            U Λ (t + (j + 1 : ℕ) * ((s - t) / n)) * star (U Λ t) := fun Λ ↦ by
        rw [mul_assoc, ← mul_assoc (star _), (Unitary.mem_iff.mp (hu Λ _)).1, one_mul]
        congr 2
        push_cast
        ring
      simpa only [h3] using h2
  have h4 := h1 n
  rwa [mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at h4

/-! ### Continuity and the equation of motion -/

/-- The evolution of a local observable is Lipschitz in time, uniformly in the finite region. -/
private theorem exists_norm_conj_sub_le {S : Finset V} {X : A} (hX : X ∈ 𝔄.region S) :
    ∃ K, 0 ≤ K ∧ ∀ (Λ : Finset V) (s t : ℝ),
      ‖U Λ s * star (U Λ t) * X * star (U Λ s * star (U Λ t)) - X‖ ≤ |s - t| * K := by
  obtain ⟨κ, hκ, b, ⟨C, hC⟩, hb⟩ := h.finite
  refine ⟨max 0 (2 * ‖X‖ * #S * C), le_max_left _ _, fun Λ s t ↦ ?_⟩
  obtain ⟨M, hM⟩ := h.exists_norm_sum_le Λ
  have h1 := (hU Λ).comp_affine (h.aestronglyMeasurable_sum Λ) hM (h.isSelfAdjoint_sum Λ) s (t - s)
  have h2 : ∀ r, ‖⁅(t - s) • ∑ Z ∈ Λ.powerset, H Z (s + (t - s) * r), X⁆‖ ≤
      |s - t| * max 0 (2 * ‖X‖ * #S * C) := fun r ↦ by
    have h3 : ⁅(t - s) • ∑ Z ∈ Λ.powerset, H Z (s + (t - s) * r), X⁆ =
        (t - s) • ∑ Z ∈ Λ.powerset, ⁅H Z (s + (t - s) * r), X⁆ := by
      simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib, smul_sub, smul_mul_assoc,
        mul_smul_comm]
    rw [h3, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) (abs_nonneg _)
    exact (norm_sum_le _ _).trans (sum_norm_lie_le_card (fun Z ↦ h.isLocal Z _) hX
      ((normLE_of_norm_le_apply hC hb _).mono_rate .one hκ.le) Λ)
  have h4 := h1.norm_conj_sub_le
    ((aestronglyMeasurable_comp_affine (h.aestronglyMeasurable_sum Λ) s (t - s)).const_smul _)
    (M := |t - s| * M) (fun r ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      gcongr
      exact hM _) (fun r ↦ (IsSelfAdjoint.all (t - s)).smul (h.isSelfAdjoint_sum Λ _)) X h2 1
  rw [abs_one, one_mul, mul_one, add_sub_cancel] at h4
  simpa only [star_mul, star_star] using h4

/-- The evolution between two times that are close is close to the identity. -/
private theorem exists_norm_propagator_sub_lt (X : 𝔄.quasiLocal) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t, |s - t| < δ → ‖((h.hasPropagator hU).propagator s t X : A) - X‖ < ε := by
  have g := h.hasPropagator hU
  obtain ⟨X', hX', hd⟩ := Metric.mem_closure_iff.mp (𝔄.coe_quasiLocal.subset X.property) (ε / 3)
    (by positivity)
  obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hX'
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_conj_sub_le hU hS
  set Y : 𝔄.quasiLocal := ⟨X', 𝔄.region_le_quasiLocal S hS⟩ with hY
  rw [dist_eq_norm] at hd
  refine ⟨ε / (3 * (K + 1)), by positivity, fun s t hst ↦ ?_⟩
  have h1 : ‖(g.propagator s t X : A) - g.propagator s t Y‖ < ε / 3 := by
    have h2 := g.norm_propagator s t (X - Y)
    rw [map_sub] at h2
    exact h2.trans_lt hd
  have h3 : ‖(g.propagator s t Y : A) - X'‖ ≤ |s - t| * K :=
    le_of_tendsto ((g.tendsto_propagator s t Y).sub_const _).norm (.of_forall fun Λ ↦ hK Λ s t)
  have h4 : |s - t| * K < ε / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hst
    nlinarith [abs_nonneg (s - t)]
  rw [norm_sub_rev] at hd
  have h5 : (g.propagator s t X : A) - X = ((g.propagator s t X : A) - g.propagator s t Y) +
      ((g.propagator s t Y : A) - X') + (X' - X) := by abel
  rw [h5]
  linarith [norm_add₃_le (a := (g.propagator s t X : A) - g.propagator s t Y)
    (b := (g.propagator s t Y : A) - X') (c := X' - X)]

/-- **Strong continuity**: `(s, t) ↦ α_{s,t}(X)` is continuous for every quasi-local `X`. -/
theorem continuous_propagator (X : 𝔄.quasiLocal) :
    Continuous fun p : ℝ × ℝ ↦ ((h.hasPropagator hU).propagator p.1 p.2 X : A) := by
  have g := h.hasPropagator hU
  refine Metric.continuous_iff.mpr fun ⟨s₀, t₀⟩ ε hε ↦ ?_
  set Y := g.propagator s₀ t₀ X with hY
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_norm_propagator_sub_lt hU X (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := h.exists_norm_propagator_sub_lt hU Y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, t⟩ hst ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hst
  have h3 := h1 t₀ t (by
    rw [abs_sub_comm]
    exact hst.2.trans_le (min_le_left _ _))
  have h4 := h2 s s₀ (hst.1.trans_le (min_le_right _ _))
  have h5 : g.propagator s t X - Y =
      g.propagator s t₀ (g.propagator t₀ t X - X) + (g.propagator s s₀ Y - Y) := by
    rw [map_sub, g.propagator_propagator, hY, g.propagator_propagator]
    abel
  have h6 := g.norm_propagator s t₀ (g.propagator t₀ t X - X)
  have h7 := congrArg (Subtype.val) h5
  rw [dist_eq_norm]
  calc _ = ‖((g.propagator s t₀ (g.propagator t₀ t X - X) : 𝔄.quasiLocal) : A) +
        ((g.propagator s s₀ Y : A) - Y)‖ := congrArg norm h7
    _ ≤ ‖((g.propagator t₀ t X : 𝔄.quasiLocal) : A) - X‖ + ‖(g.propagator s s₀ Y : A) - Y‖ :=
        (norm_add_le _ _).trans (add_le_add h6.le le_rfl)
    _ < ε := by linarith

/-- **The equation of motion of the driven dynamics**, in integrated form: for a local observable
`X`, `α_{s,t}(X) - X = ∫_s^t α_{s,r}(δ_r(X)) dr`, where `δ_r(X) = Σ_Z i [H_Z(r), X]` is the
derivation of the potential at the time `r`. -/
theorem propagator_sub_eq_integral [Countable V] {S : Finset V} {X : A} (hX : X ∈ 𝔄.region S)
    (s t : ℝ) :
    ((h.hasPropagator hU).propagator s t ⟨X, 𝔄.region_le_quasiLocal S hX⟩ : A) - X =
      ∫ r in s..t, ((h.hasPropagator hU).propagator s r
        ⟨IsDynamicalPotential.derivation (fun Z ↦ H Z r) X,
          (h.isDynamicalPotential r).derivation_mem hX⟩ : A) := by
  have g := h.hasPropagator hU
  set Y : 𝔄.quasiLocal := ⟨X, 𝔄.region_le_quasiLocal S hX⟩ with hY
  set δ : ℝ → 𝔄.quasiLocal := fun r ↦ ⟨IsDynamicalPotential.derivation (fun Z ↦ H Z r) X,
    (h.isDynamicalPotential r).derivation_mem hX⟩ with hδ
  obtain ⟨κ, hκ, b, ⟨C, hC⟩, hb⟩ := h.finite
  set f : Finset V → ℝ → A := fun Λ r ↦ U Λ s * star (U Λ r) *
    ⁅Complex.I • ∑ Z ∈ Λ.powerset, H Z r, X⁆ * star (U Λ s * star (U Λ r)) with hf
  have h1 : ∀ Λ, U Λ s * star (U Λ t) * X * star (U Λ s * star (U Λ t)) - X =
      ∫ r in s..t, f Λ r := fun Λ ↦ by
    obtain ⟨M, hM⟩ := h.exists_norm_sum_le Λ
    have h2 := (hU Λ).comp_affine (h.aestronglyMeasurable_sum Λ) hM (h.isSelfAdjoint_sum Λ) s 1
    have h3 := h2.star_conj_sub_eq
      ((aestronglyMeasurable_comp_affine (h.aestronglyMeasurable_sum Λ) s 1).const_smul _)
      (M := M) (fun r ↦ by
        rw [Pi.smul_apply, one_smul]
        exact hM _) (fun r ↦ (IsSelfAdjoint.all (1 : ℝ)).smul (h.isSelfAdjoint_sum Λ _)) X (t - s)
    simp only [one_mul, one_smul, add_sub_cancel, star_mul, star_star] at h3
    simp only [star_mul, star_star]
    rw [h3]
    have h4 := intervalIntegral.integral_comp_add_left (a := 0) (b := t - s) (f Λ) s
    rw [add_zero, add_sub_cancel] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [hf, smul_lie', star_mul, star_star, mul_smul_comm, smul_mul_assoc]
  have hu := h.mem_unitary hU
  have h2 : ∀ r, Tendsto (fun Λ ↦ f Λ r) atTop (𝓝 (g.propagator s r (δ r) : A)) := fun r ↦ by
    have h3 := g.tendsto_propagator s r (δ r)
    have h4 := (h.isDynamicalPotential r).tendsto_lie hX
    have h5 : Tendsto (fun Λ ↦ U Λ s * star (U Λ r) *
        (⁅Complex.I • ∑ Z ∈ Λ.powerset, H Z r, X⁆ - (δ r : A)) * star (U Λ s * star (U Λ r))) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_unitary_conj_eq (g.mul_star_mem_unitary s r _)]
      exact tendsto_iff_norm_sub_tendsto_zero.mp h4
    have h6 := h5.add h3
    rw [zero_add] at h6
    refine h6.congr fun Λ ↦ ?_
    simp only [hf]
    noncomm_ring
  have h3 := (g.tendsto_propagator s t Y).sub_const X
  simp only [hY, h1] at h3
  refine tendsto_nhds_unique h3 (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ 2 * ‖X‖ * #S * C) (.of_forall fun Λ ↦ ?_) (.of_forall fun Λ ↦ .of_forall fun r _ ↦ ?_)
    intervalIntegrable_const (.of_forall fun r _ ↦ h2 r))
  · have h4 := (hU Λ).continuous
    have h5 := (h.aestronglyMeasurable_sum Λ).const_smul Complex.I
    have h6 : Continuous fun r ↦ U Λ s * star (U Λ r) := by fun_prop
    exact ((h6.aestronglyMeasurable.mul ((h5.mul aestronglyMeasurable_const).sub
      (aestronglyMeasurable_const.mul h5))).mul h6.star.aestronglyMeasurable).restrict
  · rw [hf, norm_unitary_conj_eq (g.mul_star_mem_unitary s r _), smul_lie', norm_smul,
      Complex.norm_I, one_mul]
    have h4 : ⁅∑ Z ∈ Λ.powerset, H Z r, X⁆ = ∑ Z ∈ Λ.powerset, ⁅H Z r, X⁆ := by
      simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib]
    rw [h4]
    exact (norm_sum_le _ _).trans (sum_norm_lie_le_card (fun Z ↦ h.isLocal Z r) hX
      ((normLE_of_norm_le_apply hC hb r).mono_rate .one hκ.le) Λ)

/-- The evolution of a periodic drive over a period more. -/
theorem evolution_add_period {T : ℝ} (hT : ∀ Z, Function.Periodic (H Z) T) (Λ : Finset V) (t : ℝ) :
    U Λ (t + T) = U Λ t * U Λ T := by
  obtain ⟨M, hM⟩ := h.exists_norm_sum_le Λ
  exact (hU Λ).add_period (h.aestronglyMeasurable_sum Λ) hM (h.isSelfAdjoint_sum Λ)
    (fun s ↦ sum_congr rfl fun Z _ ↦ hT Z s) t

/-- **The dynamics of a periodic drive is periodic**: `α_{s+T,t+T} = α_{s,t}`. -/
theorem propagator_periodic {T : ℝ} (hT : ∀ Z, Function.Periodic (H Z) T) (s t : ℝ) :
    (h.hasPropagator hU).propagator (s + T) (t + T) = (h.hasPropagator hU).propagator s t :=
  (h.hasPropagator hU).propagator_add_period (h.evolution_add_period hU hT) s t

/-- **The stroboscopic dynamics of a periodic drive**: `α_{0,kT} = (α_{0,T})^k`. -/
theorem propagator_stroboscopic {T : ℝ} (hT : ∀ Z, Function.Periodic (H Z) T) (k : ℕ)
    (X : 𝔄.quasiLocal) : (h.hasPropagator hU).propagator 0 (k * T) X =
      ((h.hasPropagator hU).propagator 0 T)^[k] X :=
  (h.hasPropagator hU).propagator_zero_nat_mul (h.evolution_add_period hU hT) k X

end IsDynamicalDrive

/-- **A drive that does not depend on time** has the dynamics `α_{s,t} = τ_{t-s}` of its
potential. -/
theorem IsDynamicalPotential.propagator_eq_dynamics {Φ : Finset V → A}
    (h : IsDynamicalPotential 𝔄 Φ) {U : Finset V → ℝ → A}
    (hU : ∀ Λ, IsEvolution (fun _ ↦ ∑ Z ∈ Λ.powerset, Φ Z) (U Λ)) (s t : ℝ) :
    (h.isDynamicalDrive.hasPropagator hU).propagator s t = h.hasDynamics.dynamics (t - s) :=
  HasPropagator.propagator_eq_dynamics _ h.hasDynamics (fun Λ t ↦ congrFun
    ((hU Λ).unique aestronglyMeasurable_const (fun _ ↦ le_rfl)
      (fun _ ↦ isSelfAdjoint_totalOn h.star_eq Λ) (isEvolution_exp (totalOn Λ Φ))) t) s t

end ManyBody
