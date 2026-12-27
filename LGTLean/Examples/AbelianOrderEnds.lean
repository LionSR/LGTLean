/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTopologicalOrder
import LGTLean.Net.LoopDecay
import LGTLean.Net.LoopTraces

/-!
# The end of the topological order for every finite abelian gauge group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, on the gauge-invariant states of the `L × L`
torus, for a finite abelian group `G` with more than one element.

* `LGT.AbelianPotts.decays_of_hasTopologicalOrder`: **if there is topological order at `a`, then the
  random clusters of the dual Potts model decay exponentially at every `a' < a`.**
* `LGT.AbelianPotts.exists_criticalCoupling_iff`: so **there is `a_c > 0` with topological order for
  all `0 < a < a_c` and for no `a > a_c`**, and `a_c` is the point where the clusters cease to
  decay.
* `LGT.AbelianPotts.exists_criticalRatio`: **`a_c = λ b`** with a number `λ > 0` that depends on
  the group only.

Topological order (`LGT.AbelianPotts.HasTopologicalOrder`) means `|G|²` levels with exponentially
close energies, a gap that is uniform in `L`, and no local operator that distinguishes them. Of this
only the energies are used here (`LGT.AbelianPotts.HasLevels`). So for `a > a_c` the
energies of the electric fluxes are not exponentially close, or there is no uniform gap (this is
`¬HasLevels` in `LGT.AbelianPotts.exists_criticalCoupling_iff`); the theorem does not say which.

*Proof.* On a torus with `T = k L²` units of time the traces of `e^{-T H}` over the gauge-invariant
states with and without an electric flux are equal up to a factor `1 - e^{-c L}`. In terms of the
clusters this says that a loop around the torus has a probability of at most `C e^{-c L}`
(`LGT.SpaceTime.eventually_prob_loop_le`). Then the clusters decay below `a`
(`LGT.SpaceTime.decays_of_loops`). The uniqueness of an infinite cluster is not used.

**Limits.** Topological order is a statement for all large `L`. For `a > a_c` it is not excluded
here that the levels are of this form along a sequence of sizes `L`. Nothing is said at `a = a_c`;
for `ℤ₂` there is no order there (`LGTLean/Examples/Z2Square/AbelianComparison.lean`). A string
tension for `a > a_c` is not proved here; for groups of large order see
`LGTLean/Examples/LargeAbelianPhaseDiagram.lean`.
-/

open Finset Filter Matrix
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts
open SpaceTime (pottsMatrix Decays)

/-! ### Real eigenvectors -/

/-- A real matrix with a complex eigenvector for a real eigenvalue has a real one, with the same
linear symmetries. -/
theorem exists_real_eigenvector {Y ι : Type*} [Fintype Y] {A : Matrix Y Y ℝ} {w : Y → ℂ}
    (hw : w ≠ 0) {x : ℝ} (h : A.map ((↑) : ℝ → ℂ) *ᵥ w = (x : ℂ) • w) (m : ι → Y → Y)
    (hm : ∀ i y, w (m i y) = w y) :
    ∃ r : Y → ℝ, r ≠ 0 ∧ (∀ i y, r (m i y) = r y) ∧ A *ᵥ r = x • r := by
  have hre : A *ᵥ (fun y ↦ (w y).re) = x • fun y ↦ (w y).re := funext fun y ↦ by
    have h1 := congrArg Complex.re (congrFun h y)
    simpa [mulVec, dotProduct] using h1
  have him : A *ᵥ (fun y ↦ (w y).im) = x • fun y ↦ (w y).im := funext fun y ↦ by
    have h1 := congrArg Complex.im (congrFun h y)
    simpa [mulVec, dotProduct] using h1
  by_cases h0 : (fun y ↦ (w y).re) = 0
  · refine ⟨fun y ↦ (w y).im, fun h1 ↦ hw (funext fun y ↦ Complex.ext (congrFun h0 y)
      (congrFun h1 y)), fun i y ↦ congrArg Complex.im (hm i y), him⟩
  · exact ⟨_, h0, fun i y ↦ congrArg Complex.re (hm i y), hre⟩

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The eigenvectors of the gauge theory in a flux sector, in the dual model. -/
theorem exists_dual_eigenvector {γ : Dual G × Dual G} {f : (TorusLink L L → G) → ℂ}
    (hf : f ∈ fluxSector L L γ) (hf0 : f ≠ 0) {a b : ℝ} {E : ℝ}
    (hE : gaugeHamiltonian a b f = (E : ℂ) • f) :
    ∃ r : ((Fin 2 → ZMod L) → Dual G) → ℝ, r ≠ 0 ∧
      (∀ (k : Dual G) s, r (fun v ↦ k * s v) = r s) ∧
        pottsMatrix (spaceTwists γ) a b *ᵥ r = ((2 * a + b) * (L : ℝ) ^ 2 - E) • r := by
  obtain ⟨φ, hφ, rfl⟩ := exists_dualMap_eq hf
  have h1 : hamiltonian γ a b φ = (E : ℂ) • φ := by
    refine dualMap_injOn γ (hamiltonian_mem_invariant γ a b hφ) (Submodule.smul_mem _ _ hφ) ?_
    rw [← gaugeHamiltonian_dualMap, hE, map_smul]
  refine exists_real_eigenvector (w := fun s ↦ φ (configEquiv (Dual G) L s))
    (fun h ↦ hf0 ?_) (funext fun s ↦ ?_) (fun (k : Dual G) s v ↦ k * s v) fun k s ↦ ?_
  · have h2 : φ = 0 := funext fun t ↦ by
      obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
      exact congrFun h s
    rw [h2, map_zero]
  · rw [pottsMatrix_mulVec, h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · exact hφ k (configEquiv (Dual G) L s)

/-- A function in one flux sector that is a combination of functions of all sectors. -/
theorem eq_smul_of_mem_span {ψ : Dual G × Dual G → (TorusLink L L → G) → ℂ}
    (hψ : ∀ γ, ψ γ ∈ fluxSector L L γ) {γ₀ : Dual G × Dual G} {f : (TorusLink L L → G) → ℂ}
    (hf : f ∈ fluxSector L L γ₀) (h : f ∈ Submodule.span ℂ (Set.range ψ)) :
    ∃ c : ℂ, f = c • ψ γ₀ := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
  refine ⟨c γ₀, sub_eq_zero.1 (dot_self_eq_zero ?_)⟩
  set h := f - c γ₀ • ψ γ₀ with hh
  have h1 : h ∈ fluxSector L L γ₀ :=
    Submodule.sub_mem _ hf (Submodule.smul_mem _ _ (hψ γ₀))
  have h2 : h = ∑ γ ∈ univ.erase γ₀, c γ • ψ γ := by
    rw [hh, ← hc, ← add_sum_erase univ _ (mem_univ γ₀), add_sub_cancel_left]
  have h3 : dot h (∑ γ ∈ univ.erase γ₀, c γ • ψ γ) = 0 := by
    have h4 : dot h (∑ γ ∈ univ.erase γ₀, c γ • ψ γ) =
        ∑ γ ∈ univ.erase γ₀, c γ * dot h (ψ γ) := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun g _ ↦ by ring
    rw [h4]
    exact sum_eq_zero fun γ hγ ↦ by
      rw [dot_eq_zero_of_ne (ne_of_mem_erase hγ).symm h1 (hψ γ), mul_zero]
  rwa [← h2] at h3

/-- **The levels of the gauge theory in the dual model.** With the energies `E_γ`, for all `γ` the
matrix `X_γ` of the Potts model with a twist has a real invariant eigenvector for `C - E_γ`, and for
`γ = 1` it is the only one above `C - E_1 - g`. -/
theorem exists_dual_levels {a b g : ℝ} (hg : 0 < g) {E : Dual G × Dual G → ℝ}
    {ψ : Dual G × Dual G → TorusState G L L} (hli : LinearIndependent ℂ ψ)
    (hψ : ∀ γ, groupFun G _ _ (ψ γ) ∈ fluxSector L L γ ∧
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b (ψ γ) =
        (E γ : ℂ) • ψ γ)
    (hgap : ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical,
      ∀ z : ℂ, φ ≠ 0 → projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ =
        z • φ → z.re < E 1 + g → φ ∈ Submodule.span ℂ (Set.range ψ)) :
    ∃ r : Dual G × Dual G → ((Fin 2 → ZMod L) → Dual G) → ℝ,
      (∀ γ, r γ ≠ 0 ∧ (∀ (k : Dual G) s, r γ (fun v ↦ k * s v) = r γ s) ∧
        pottsMatrix (spaceTwists γ) a b *ᵥ r γ = ((2 * a + b) * (L : ℝ) ^ 2 - E γ) • r γ) ∧
      ∀ (u : ((Fin 2 → ZMod L) → Dual G) → ℝ) (x : ℝ),
        (∀ (k : Dual G) s, u (fun v ↦ k * s v) = u s) →
          pottsMatrix (spaceTwists 1) a b *ᵥ u = x • u →
            (2 * a + b) * (L : ℝ) ^ 2 - E 1 - g < x → ∃ c : ℝ, u = c • r 1 := by
  set F := groupFun G (ZMod L × ZMod L) (TorusLink L L) with hF
  have hf0 : ∀ γ, F (ψ γ) ≠ 0 := fun γ h ↦ hli.ne_zero γ (F.map_eq_zero_iff.1 h)
  have hfE : ∀ γ, gaugeHamiltonian a b (F (ψ γ)) = (E γ : ℂ) • F (ψ γ) := fun γ ↦ by
    rw [hF, ← groupFun_projectionHamiltonian, (hψ γ).2, map_smul]
  choose r hr using fun γ ↦ exists_dual_eigenvector (hψ γ).1 (hf0 γ) (hfE γ)
  refine ⟨r, hr, fun u x hu hx hlt ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ := exists_dualMap_eq (hψ 1).1
  -- every such function is a multiple of one complex function
  have key : ∀ (u : ((Fin 2 → ZMod L) → Dual G) → ℝ) (x : ℝ),
      (∀ (k : Dual G) s, u (fun v ↦ k * s v) = u s) →
        pottsMatrix (spaceTwists 1) a b *ᵥ u = x • u →
          (2 * a + b) * (L : ℝ) ^ 2 - E 1 - g < x →
            ∃ c : ℂ, ∀ s, (u s : ℂ) = c * φ₁ (configEquiv (Dual G) L s) := fun u x hu hx hlt ↦ by
    set φ : (ZMod L × ZMod L → Dual G) → ℂ := fun t ↦
      (u ((configEquiv (Dual G) L).symm t) : ℂ) with hφ
    have hφu : ∀ s, φ (configEquiv (Dual G) L s) = (u s : ℂ) := fun s ↦ by
      simp only [hφ, Equiv.symm_apply_apply]
    have hφinv : φ ∈ invariant (Dual G) L L := fun k t ↦ by
      obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
      have h1 : (fun v ↦ k * configEquiv (Dual G) L s v) =
          configEquiv (Dual G) L fun v ↦ k * s v := rfl
      rw [h1, hφu, hφu, hu]
    have hH : hamiltonian 1 a b φ = (((2 * a + b) * (L : ℝ) ^ 2 - x : ℝ) : ℂ) • φ := by
      funext t
      obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
      have h1 := pottsMatrix_mulVec (L := L) (1 : Dual G × Dual G) a b φ s
      have h2 : ((pottsMatrix (spaceTwists 1) a b).map ((↑) : ℝ → ℂ) *ᵥ
          fun s ↦ φ (configEquiv (Dual G) L s)) s = (x : ℂ) * u s := by
        simp only [hφu]
        have h3 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hx s)
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h3 ⊢
        push_cast at h3
        exact h3
      rw [h2, hφu] at h1
      rw [Pi.smul_apply, smul_eq_mul, hφu]
      push_cast at h1 ⊢
      linear_combination h1
    by_cases h0 : φ = 0
    · refine ⟨0, fun s ↦ ?_⟩
      rw [← hφu, h0, zero_mul]
      rfl
    have hne : F.symm (dualMap 1 φ) ≠ 0 := fun h ↦ h0
      (dualMap_injOn 1 hφinv (Submodule.zero_mem _) (by
        rw [map_zero]
        exact F.symm.map_eq_zero_iff.1 h))
    have hsec := dualMap_mem_fluxSector (M := L) (N := L) 1 φ
    have h1 := hgap (F.symm (dualMap 1 φ)) (mem_physical_iff.2 (by
      rw [← hF, LinearEquiv.apply_symm_apply]
      exact hsec.1)) (((2 * a + b) * (L : ℝ) ^ 2 - x : ℝ) : ℂ) hne (F.injective (by
        rw [hF, groupFun_projectionHamiltonian, ← hF, map_smul, LinearEquiv.apply_symm_apply,
          gaugeHamiltonian_dualMap, hH, map_smul])) (by rw [Complex.ofReal_re]; linarith)
    have h2 := Submodule.mem_map_of_mem (f := F.toLinearMap) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    have h3 : F.toLinearMap (F.symm (dualMap 1 φ)) = dualMap 1 φ := F.apply_symm_apply _
    rw [h3] at h2
    obtain ⟨c, hc⟩ := eq_smul_of_mem_span (ψ := fun γ ↦ F (ψ γ)) (fun γ ↦ (hψ γ).1) hsec h2
    refine ⟨c, fun s ↦ ?_⟩
    have h4 : φ = c • φ₁ := dualMap_injOn 1 hφinv (Submodule.smul_mem _ c hφ₁) (by
      rw [map_smul, hφ₁']
      exact hc)
    rw [← hφu, h4]
    rfl
  obtain ⟨c, hc⟩ := key u x hu hx hlt
  obtain ⟨c₁, hc₁⟩ := key (r 1) _ (hr 1).2.1 (hr 1).2.2 (by linarith)
  have hc0 : c₁ ≠ 0 := fun h ↦ (hr 1).1 (funext fun s ↦ by
    have h1 := hc₁ s
    rw [h, zero_mul] at h1
    exact Complex.ofReal_eq_zero.1 h1)
  refine ⟨(c / c₁).re, funext fun s ↦ ?_⟩
  have h1 : (u s : ℂ) = c / c₁ * (r 1 s : ℂ) := by
    rw [hc, hc₁]
    field_simp
  have h2 := congrArg Complex.re h1
  rwa [Complex.ofReal_re, Complex.re_mul_ofReal] at h2

/-! ### Loops -/

/-- The bound for the loops, from the splitting `C e^{-c L}` and the gap `g`, with `k L²` units of
time. -/
theorem eventually_loop_bound {q C c g : ℝ} (hq : 1 ≤ q) (hc : 0 < c) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ x : ℝ, |x| ≤ C * Real.exp (-(c * L)) →
      q * (1 + q ^ (L ^ 2) * Real.exp (-((k * L ^ 2 : ℕ) * g)) -
        Real.exp (-((k * L ^ 2 : ℕ) * |x|))) + Real.exp (-(min (c / 2) 1 * L)) ≤
          (2 * q + 1) * Real.exp (-(min (c / 2) 1 * L)) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((Real.log q + 1) / g)
  have hk1 : Real.log q + 1 ≤ k * g := (div_le_iff₀ hg).1 hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have := Real.log_nonneg hq
      norm_num at hk1
      linarith
    · exact h
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (SpaceTime.eventually_mul_pow_le (show c / 2 < c by linarith) (k * C) 2)
  refine ⟨k, hk0, max L₀ 1, fun L hL x hx ↦ ?_⟩
  have h1 := hL₀ L ((le_max_left _ _).trans hL)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  have hm1 := min_le_left (c / 2) 1
  have hm2 := min_le_right (c / 2) 1
  -- the entropy
  have h2 : q ^ (L ^ 2) * Real.exp (-((k * L ^ 2 : ℕ) * g)) ≤ Real.exp (-(min (c / 2) 1 * L)) := by
    have h3 : q ^ (L ^ 2) = Real.exp ((L : ℝ) ^ 2 * Real.log q) := by
      have h4 := Real.exp_natCast_mul (L ^ 2) (Real.log q)
      rw [Real.exp_log hq0] at h4
      rw [← h4]
      push_cast
      rfl
    rw [h3, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hk1 (sq_nonneg (L : ℝ)),
      mul_le_mul_of_nonneg_right hm2 (zero_le_one.trans hL1)]
  -- the splitting
  have h3 : 1 - Real.exp (-((k * L ^ 2 : ℕ) * |x|)) ≤ Real.exp (-(min (c / 2) 1 * L)) := by
    have h4 := Real.add_one_le_exp (-((k * L ^ 2 : ℕ) * |x|))
    have h5 : ((k * L ^ 2 : ℕ) : ℝ) * |x| ≤ (k * L ^ 2 : ℕ) * (C * Real.exp (-(c * L))) :=
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    have h6 : Real.exp (-(c / 2 * L)) ≤ Real.exp (-(min (c / 2) 1 * L)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hm1 (zero_le_one.trans hL1)))
    push_cast at h4 h5 ⊢
    nlinarith
  nlinarith

variable (G) in
/-- **`|G|²` levels and a gap**: the part of topological order
(`LGT.AbelianPotts.HasTopologicalOrder`) that is about the energies. -/
def HasLevels (a b : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (E : Dual G × Dual G → ℝ) (ψ : Dual G × Dual G → TorusState G L L),
      LinearIndependent ℂ ψ ∧
      (∀ γ, ψ γ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical ∧
        groupFun G _ _ (ψ γ) ∈ fluxSector L L γ ∧
        projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b (ψ γ) =
          (E γ : ℂ) • ψ γ ∧ |E γ - E 1| ≤ C * Real.exp (-(c * L))) ∧
      ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical, ∀ z : ℂ,
        φ ≠ 0 → projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ =
          z • φ → z.re < E 1 + g → φ ∈ Submodule.span ℂ (Set.range ψ)

theorem HasTopologicalOrder.hasLevels {a b : ℝ} (H : HasTopologicalOrder G a b) :
    HasLevels G a b := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  refine ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E, ψ, h1, h2, h3, -⟩ := h L hL
  exact ⟨E, ψ, h1, h2, h3⟩

/-- **The levels and the gap at `a` imply that the clusters decay below `a`.** See the module
docstring. -/
theorem decays_of_hasLevels [Nontrivial G] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : HasLevels G a b) {t : ℝ} (ht : t < Real.log (a / b) / 2) :
    Decays (Dual G) 2 (Fintype.card (Dual G)) b b t := by
  have hq : (0 : ℝ) < Fintype.card (Dual G) := Nat.cast_pos.2 Fintype.card_pos
  set t₂ := Real.log (a / b) / 2 with ht₂
  -- the couplings on the curve
  have ht2 : Real.exp t₂ * Real.exp t₂ = a / b := by
    rw [← Real.exp_add, ht₂, add_halves, Real.exp_log (div_pos ha hb)]
  set ρ := Real.exp (-t₂) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have h4 : b * Real.exp t₂ = ρ * a := by
    have h5 : a = b * (Real.exp t₂ * Real.exp t₂) := by rw [ht2]; field_simp
    rw [h5, hρ, Real.exp_neg]
    field_simp
  have hmat : ∀ {L : ℕ} [NeZero L] (γ : Fin 2 → Dual G),
      pottsMatrix (M := L) γ (b * Real.exp t₂) (b * ρ) = ρ • pottsMatrix γ a b := fun γ ↦ by
    rw [h4, mul_comm b, pottsMatrix, pottsMatrix, smul_add, smul_smul, smul_smul]
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  -- a twist that is not trivial in both directions
  have : Nontrivial (Dual G) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, card_dual]
    exact Fintype.one_lt_card
  obtain ⟨χ, hχ⟩ := exists_ne (1 : Dual G)
  set γ : Dual G × Dual G := (χ, χ) with hγ
  have hγi : ∀ i, spaceTwists γ i ≠ 1 := fun i ↦ by
    fin_cases i
    · exact hχ
    · exact inv_ne_one.2 hχ
  have hone : spaceTwists (1 : Dual G × Dual G) = 1 := by
    funext i
    fin_cases i <;> simp [spaceTwists]
  have hq1 : (1 : ℝ) ≤ Fintype.card (Dual G) := by exact_mod_cast Fintype.card_pos
  obtain ⟨k, hk0, L₁, hL₁⟩ := eventually_loop_bound (C := ρ * C) hq1 hc (mul_pos hρ0 hg)
  have hmin : 0 < min (c / 2) 1 := lt_min (by positivity) one_pos
  refine SpaceTime.decays_of_loops (C := 2 * Fintype.card (Dual G) + 1) (c := min (c / 2) 1)
    (L₀ := max L₀ L₁) hq hb hb ht hmin fun L _ hL ↦ ?_
  obtain ⟨E, ψ, hli, hψ, hgap⟩ := h L ((le_max_left _ _).trans hL)
  obtain ⟨r, hr, huniq⟩ := exists_dual_levels hg hli (fun γ ↦ ⟨(hψ γ).2.1, (hψ γ).2.2.1⟩) hgap
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN : NeZero (k * L ^ 2) := ⟨(Nat.mul_pos hk0 (pow_pos hLpos 2)).ne'⟩
  refine ⟨k * L ^ 2, hN, ?_, fun i ↦ ?_⟩
  · calc L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
      _ ≤ k * L ^ 2 := Nat.le_mul_of_pos_left _ hk0
  set c₀ := (2 * a + b) * (L : ℝ) ^ 2 with hc₀
  have h1 := SpaceTime.eventually_prob_loop_le (M := L) (γ := spaceTwists γ) (hγi i)
    (mul_pos hb (Real.exp_pos t₂)) (mul_pos hb hρ0) (r := r 1) (rγ := r γ)
    (lam := ρ * (c₀ - E 1)) (lamγ := ρ * (c₀ - E γ)) (g := ρ * g)
    (hr 1).2.1 (hr 1).1 (hr γ).2.1 (hr γ).1
    (by rw [hmat, ← hone, smul_mulVec, (hr 1).2.2, smul_smul])
    (by rw [hmat, smul_mulVec, (hr γ).2.2, smul_smul])
    (fun u x hu hx hlt ↦ huniq u (ρ⁻¹ * x) hu (by
      rw [hone]
      rw [hmat, smul_mulVec] at hx
      have h2 := congrArg (ρ⁻¹ • ·) hx
      simp only [smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul] at h2
      exact h2) (by
      rw [lt_inv_mul_iff₀ hρ0]
      linarith)) (k * L ^ 2) (Real.exp_pos (-(min (c / 2) 1 * L)))
  refine h1.mono fun m hm ↦ hm.trans ?_
  refine hL₁ L ((le_max_right _ _).trans hL) _ ?_
  have h2 : ρ * (c₀ - E 1) - ρ * (c₀ - E γ) = ρ * (E γ - E 1) := by ring
  rw [h2, abs_mul, abs_of_pos hρ0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hψ γ).2.2.2 hρ0.le

/-- **Topological order at `a` implies that the clusters decay below `a`.** -/
theorem decays_of_hasTopologicalOrder [Nontrivial G] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : HasTopologicalOrder G a b) {t : ℝ} (ht : t < Real.log (a / b) / 2) :
    Decays (Dual G) 2 (Fintype.card (Dual G)) b b t := decays_of_hasLevels ha hb H.hasLevels ht

/-! ### The critical coupling -/

/-- **The end of the topological order.** For every finite abelian group with more than one element
and every `b > 0` there is `a_c > 0` such that there is topological order for all `0 < a < a_c` and
for no `a > a_c`; there already the energies are not those of topological order
(`¬HasLevels`). And `a_c` is the point where the clusters of the dual Potts model cease to
decay. -/
theorem exists_criticalCoupling_iff [Nontrivial G] {b : ℝ} (hb : 0 < b) : ∃ ac : ℝ, 0 < ac ∧
    (∀ a, 0 < a → a < ac → HasTopologicalOrder G a b ∧
      Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) ∧
    ∀ a, ac < a → ¬HasLevels G a b ∧ ¬HasTopologicalOrder G a b ∧
      ¬Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2) := by
  obtain ⟨ac, hac, h1, h2⟩ := exists_criticalCoupling (G := G) hb
  have h3 : ∀ a, ac < a →
      ¬Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2) := fun a ha ↦ by
    obtain ⟨κ, -, h3⟩ := h2 a ha
    exact (h3 a ha le_rfl).1
  have h0 : ∀ a, ac < a → ¬HasLevels G a b := fun a ha H ↦ ?_
  · exact ⟨ac, hac, h1, fun a ha ↦ ⟨h0 a ha, fun H ↦ h0 a ha H.hasLevels, h3 a ha⟩⟩
  obtain ⟨a', h4, h5⟩ := exists_between ha
  have ha' := hac.trans h4
  refine h3 a' h4 (decays_of_hasLevels (hac.trans ha) hb H ?_)
  have h6 := Real.log_lt_log (div_pos ha' hb) (div_lt_div_of_pos_right h5 hb)
  linarith

variable (G) in
/-- **The critical coupling is proportional to `b`**: there is one number `λ > 0` for the group,
with topological order for `0 < a < λ b` and not for `a > λ b`. -/
theorem exists_criticalRatio [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    (a < lam * b → HasTopologicalOrder G a b) ∧ (lam * b < a → ¬HasTopologicalOrder G a b) := by
  obtain ⟨lam, hlam, h1, h2⟩ := exists_criticalCoupling_iff (G := G) one_pos
  refine ⟨lam, hlam, fun a b ha hb ↦ ⟨fun hlt ↦ ?_, fun hlt H ↦ ?_⟩⟩
  · refine HasTopologicalOrder.of_mul (r := b⁻¹) (inv_pos.2 hb) ?_
    rw [inv_mul_cancel₀ hb.ne']
    refine (h1 _ (by positivity) ?_).1
    rwa [inv_mul_lt_iff₀ hb, mul_comm]
  · refine (h2 (b⁻¹ * a) ?_).2.1 (HasTopologicalOrder.of_mul (r := b) hb ?_)
    · rwa [lt_inv_mul_iff₀ hb, mul_comm]
    · rwa [mul_inv_cancel_left₀ hb.ne', mul_one]

end LGT.AbelianPotts

end
