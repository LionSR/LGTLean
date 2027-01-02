/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingFluxTension
import LGTLean.Examples.Z2Square.TopologicalOrder

/-!
# The two phases of the `ℤ₂` gauge theory in two dimensions

`H = κ Σ_e (1 - X_e) - b Σ_p W_p`, `κ, b > 0`, on the gauge-invariant states of the `L × L` torus,
`E₀` the lowest energy. There is **one** number `l ∈ (0, ∞)` such that with `b = 2 |β|`
(`LGT.Z2.exists_sharp_phases`)

* **for `κ < l |β|`**: topological order (`LGT.Z2.HasTopologicalOrder`), and one plaquette with the
  reversed sign of its coupling costs an energy of at least `g > 0`, uniformly in `L`
  (`LGT.Z2.HasFrustrationGap`);
* **for `κ > l |β|`**: for all large even `L` the energy in the three sectors with an electric flux
  around the torus is at least `E₀ + σ L`, `σ > 0` (`LGT.Z2.HasFluxTension`), so there is no
  topological order;
* **for `κ ≥ l |β|`**, the critical point included: with the reversed sign at one plaquette the
  lowest energy is at most `E₀ + m` for every `m > 0` with `m² ⌊L/2⌋ > 64 b (2 κ + 1)`
  (`LGT.Z2.exists_frustrated_le`). So the energy of a reversed plaquette, that is of one magnetic
  excitation, closes at the critical point and vanishes at least like `L^{-1/2}` above it.

*Proof.* In the dual Ising model a reversed plaquette exchanges the states that are even and odd
under the flip of all spins (`LGT.Z2.dualFourier_frustrated`), and an electric flux gives
antiperiodic boundary conditions. The statements for the Ising model are
`LGT.Ising.exists_sharp_oddGap` and `LGT.Ising.flux_tension_of_lt`.

**Scope.** Two space dimensions and the group `ℤ₂`. The flux energy is proved for even `L`, since
the infrared bound uses reflections. That there is no topological order at the critical point itself
is `LGT.Z2.exists_topologicalOrder_iff` (`LGTLean/Examples/Z2Square/CriticalPoint.lean`). It is not
proved that the even states have a gap for `κ > l |β|`. The identification with
the charges of `LGT.GroupElement.HasLinearEnergyLimit` is that of
`LGTLean/Examples/Z2Square/StaticCharges.lean`.

## Main definitions

* `LGT.Z2.IsLowestEnergy`, `LGT.Z2.frustratedHamiltonian`, `LGT.Z2.HasFluxTension`,
  `LGT.Z2.HasFrustrationGap`.

## Main results

* `LGT.Z2.exists_sharp_phases` — the two phases.
* `LGT.Z2.HasFluxTension.not_hasTopologicalOrder`, `LGT.Z2.hasFrustrationGap_of_criterion`,
  `LGT.Z2.exists_frustrated_le`.
-/

open LGT.GroupElement (sgn)
open Finset Filter LGT.Ising LGT.FieldResponse

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

/-- `E₀` is the lowest energy of the gauge-invariant states. -/
def IsLowestEnergy (L : ℕ) [NeZero L] (κ b E₀ : ℝ) : Prop :=
  (∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧
    (couplings (L := L) κ b).interaction.hamiltonian φ = (E₀ : ℂ) • φ) ∧
  ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
    (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ → ∃ x : ℝ, μ = x ∧ E₀ ≤ x

/-- **The electric flux around the torus has an energy proportional to its length**, on large tori
of even side. -/
def HasFluxTension (κ b : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ E₀ : ℝ,
    IsLowestEnergy L κ b E₀ → ∀ s : ℤˣ × ℤˣ, s ≠ 1 → ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 →
      (∀ w, tHooftLoop L w φ = ((sectorSign s w : ℤ) : ℂ) • φ) → ∀ μ : ℂ,
        (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ →
          ∃ x : ℝ, μ = x ∧ E₀ + σ * L ≤ x

variable (L) in
/-- **The Hamiltonian with the reversed sign at the plaquette `p`**, `-b W_p` replaced by `b W_p`.
-/
def frustratedHamiltonian (κ b : ℂ) (p : ZMod L × ZMod L) :
    Module.End ℂ (StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  (couplings (L := L) κ b).interaction.hamiltonian +
    (2 * b) • (system (L := L)).wilsonLoop (squarePlaquette p)

/-- **A reversed plaquette costs energy**, uniformly in the size of the torus. -/
def HasFrustrationGap (κ b : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ E₀ : ℝ, IsLowestEnergy L κ b E₀ →
    ∀ p, ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
      frustratedHamiltonian L κ b p φ = μ • φ → ∃ x : ℝ, μ = x ∧ E₀ + g ≤ x

/-! ### The lowest energy -/

/-- The components of a gauge-invariant eigenvector in the four sectors. -/
theorem exists_components (κ b : ℝ) {φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hφ : φ ∈ (system (L := L)).physical) (hφ0 : φ ≠ 0) {μ : ℂ}
    (h : (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ) :
    ∃ x : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L), (∀ s, x s ∈ dualConstraint L) ∧
      torusDualitySum x = φ ∧ (∀ s, twistedDualHamiltonian s κ b (x s) = μ • x s) ∧
        ∃ s, x s ≠ 0 := by
  have hH := fun s x ↦ LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s κ b) x
  simp only [LinearMap.comp_apply] at hH
  obtain ⟨x, hx, rfl⟩ := exists_torusDualitySum_eq hφ
  have hsum : torusDualitySum (fun s ↦ twistedDualHamiltonian s κ b (x s) - μ • x s) = 0 := by
    simp only [torusDualitySum_apply, map_sum, map_sub, map_smul, ← hH] at h ⊢
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h, sub_self]
  have hzero := torusDualitySum_eq_zero (fun s ↦ Submodule.sub_mem _
    (twistedDualHamiltonian_mem_dualConstraint s κ b (hx s))
    (Submodule.smul_mem _ μ (hx s))) hsum
  refine ⟨x, hx, rfl, fun s ↦ sub_eq_zero.1 (congrFun hzero s), ?_⟩
  by_contra! h1
  exact hφ0 (by rw [show x = 0 from funext h1, map_zero])

/-- Antiperiodic boundary conditions do not lower the lowest energy. -/
theorem exists_sectorEigenvalue_ge {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (s : Fin 2 → ℤˣ)
    (i : (Fin 2 → ZMod L) → ℤ₂) :
    ∃ j, sectorEigenvalue (L := L) κ b s i ≤ sectorEigenvalue (L := L) κ b 1 j := by
  obtain ⟨j, hj⟩ := TraceSpectrum.exists_ge_of_trace_ge (μ := sectorEigenvalue (L := L) κ b 1)
    (Λ := sectorEigenvalue (L := L) κ b s i) (Δ := 0) 1 fun T hT ↦ by
      have : NeZero T := ⟨by omega⟩
      have h1 := twistedTrace_le (l := L) (torusSign s) hκ hb T
      rw [← torusSign_one, twistedTrace_eq_sum, twistedTrace_eq_sum] at h1
      rw [zero_mul, neg_zero, Real.exp_zero, one_mul]
      exact (single_le_sum (f := fun i ↦ Real.exp (T * sectorEigenvalue (L := L) κ b s i))
        (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i)).trans h1
  exact ⟨j, by rwa [sub_zero] at hj⟩

/-- The largest eigenvalue with periodic boundary conditions gives a physical
ground state, for every side length. -/
theorem isLowestEnergy_of_max {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod L) → ℤ₂} (hi₀ : ∀ i, sectorEigenvalue (L := L) κ b 1 i ≤
      sectorEigenvalue (L := L) κ b 1 i₀) :
    IsLowestEnergy L κ b (-sectorEigenvalue (L := L) κ b 1 i₀ - b * L ^ 2) := by
  have hone : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
    funext i
    fin_cases i <;> rfl
  have hlt := (twistedMatrix_top (l := L) (torusSign 1) κ hb hi₀).1
  have hc : sectorState (L := L) κ b 1 i₀ ∈ dualConstraint L := by
    refine sectorState_mem hb.le 1 fun i hi ↦ ?_
    rw [hone]
    exact hlt i hi
  have hH := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) 1 κ b)
    (sectorState κ b 1 i₀)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedDualHamiltonian_sectorState, map_smul,
    hone] at hH
  refine ⟨⟨_, torusDualityMap_mem_physical 1 _,
    fun h0 ↦ sectorState_ne_zero κ b 1 i₀ (torusDualityMap_injective 1 hc h0), hH⟩, ?_⟩
  intro φ hφ hφ0 μ hev
  obtain ⟨y, -, -, hy, s, hs⟩ := exists_components κ b hφ hφ0 hev
  obtain ⟨i, hi, -⟩ := eq_smul_sectorState s hs (hy s)
  obtain ⟨j, hj⟩ := exists_sectorEigenvalue_ge hκ hb ![s.2, s.1] i
  exact ⟨_, hi, by linarith only [hj, hi₀ j]⟩

/-- A physical ground energy exists on each finite square torus. -/
theorem exists_isLowestEnergy (L : ℕ) [NeZero L] {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) :
    ∃ E₀, IsLowestEnergy L κ b E₀ := by
  obtain ⟨i, hi⟩ := Finite.exists_max (sectorEigenvalue (L := L) κ b 1)
  exact ⟨_, isLowestEnergy_of_max hκ hb hi⟩

/-- The largest eigenvalue of the periodic Ising model and the lowest energy. -/
theorem isGreatest_of_isLowestEnergy {κ b E₀ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (h : IsLowestEnergy L κ b E₀) :
    IsGreatest (Set.range (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) κ b).eigenvalues)
      (-E₀ - b * L ^ 2) := by
  have key : ∀ J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ, J = (fun _ ↦ 1) →
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := L) J κ b).eigenvalues)
        (-E₀ - b * L ^ 2) →
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) κ b).eigenvalues)
        (-E₀ - b * L ^ 2) := by
    rintro J rfl h
    exact h
  refine key (torusSign 1) torusSign_one ?_
  change IsGreatest (Set.range (sectorEigenvalue (L := L) κ b 1)) _
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (sectorEigenvalue (L := L) κ b 1)
  obtain ⟨⟨φ, hφ, hφ0, hev⟩, hmin⟩ := h
  obtain ⟨⟨ψ, hψ, hψ0, hw⟩, hl⟩ := isLowestEnergy_of_max hκ hb hi₀
  obtain ⟨x, hx, hEx⟩ := hmin _ hψ hψ0 _ hw
  obtain ⟨y, hy, hEy⟩ := hl _ hφ hφ0 _ hev
  have h1 := Complex.ofReal_injective hx
  have h2 := Complex.ofReal_injective hy
  have h4 : -E₀ - b * L ^ 2 = sectorEigenvalue (L := L) κ b 1 i₀ := by linarith
  rw [h4]
  exact ⟨⟨i₀, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi₀ j⟩

/-! ### The electric flux -/

/-- The states of one sector have only one component. -/
theorem components_eq_zero {x : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L)}
    (hx : ∀ s, x s ∈ dualConstraint L) {s : ℤˣ × ℤˣ}
    (h : ∀ w, tHooftLoop L w (torusDualitySum x) =
      ((sectorSign s w : ℤ) : ℂ) • torusDualitySum x) {s' : ℤˣ × ℤˣ} (hs' : s' ≠ s) :
    x s' = 0 := by
  have hT := fun w s y ↦ LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap (L := L) w s) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hT
  obtain ⟨w, hw⟩ : ∃ w, sectorSign s' w ≠ sectorSign s w := by
    have h1 : ∀ s s' : ℤˣ × ℤˣ, s' ≠ s → ∃ w, sectorSign s' w ≠ sectorSign s w := by
      unfold sectorSign signPairing
      decide
    exact h1 s s' hs'
  have h1 := torusDualitySum_eq_zero (x := fun s' ↦ (((sectorSign s' w : ℤ) : ℂ) -
      ((sectorSign s w : ℤ) : ℂ)) • x s') (fun s' ↦ Submodule.smul_mem _ _ (hx s')) (by
    have h2 := h w
    rw [torusDualitySum_apply, map_sum] at h2
    rw [torusDualitySum_apply]
    simp only [hT, map_sub, map_smul, sub_smul, sum_sub_distrib] at h2 ⊢
    rw [h2, smul_sum, sub_self])
  have h2 := congrFun h1 s'
  refine (smul_eq_zero.1 h2).resolve_left fun h3 ↦ hw ?_
  have h4 := sub_eq_zero.1 h3
  exact Units.ext (by exact_mod_cast h4)

/-- **The flux energy** from the energy of the seam in the Ising model. -/
theorem hasFluxTension_of {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) [NeZero l], Even l → L₀ ≤ l → ∀ Λ : ℝ,
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a
        (-(2 * β))).eigenvalues) Λ → ∀ (s : Fin 2 → ℤˣ) (ν : Fin 2), s ν = -1 → ∀ i,
          sectorEigenvalue (L := l) a (-(2 * β)) s i ≤ Λ - σ * l) :
    HasFluxTension a (-(2 * β)) := by
  obtain ⟨σ, hσ, L₀, h⟩ := h
  have hb : 0 < -(2 * β) := by linarith
  refine ⟨σ, hσ, L₀, fun L _ hL hL₀ E₀ hE₀ s hs φ hφ hφ0 hsec μ hμ ↦ ?_⟩
  obtain ⟨x, hx, rfl, hev, s₀, hs₀⟩ := exists_components a (-(2 * β)) hφ hφ0 hμ
  have hs0 : s₀ = s := by
    by_contra hne
    exact hs₀ (components_eq_zero hx hsec hne)
  subst hs0
  obtain ⟨i, hi, -⟩ := eq_smul_sectorState s₀ hs₀ (hev s₀)
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 2, (![s₀.2, s₀.1] : Fin 2 → ℤˣ) ν = -1 := by
    have h1 : ∀ s : ℤˣ × ℤˣ, s ≠ 1 → ∃ ν : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) ν = -1 := by decide
    exact h1 s₀ hs
  have h1 := h L hL hL₀ _ (isGreatest_of_isLowestEnergy ha hb hE₀) _ ν hν i
  exact ⟨_, hi, by linarith⟩

/-- **A flux energy excludes topological order.** -/
theorem HasFluxTension.not_hasTopologicalOrder {κ b : ℝ} (h : HasFluxTension κ b) :
    ¬ HasTopologicalOrder κ b := by
  rintro ⟨C, c, g, hc, -, L₁, h1⟩
  obtain ⟨σ, hσ, L₀, h⟩ := h
  obtain ⟨L₂, hL₂⟩ := eventually_decay_lt C hc hσ
  set L := 2 * (L₀ + L₁ + L₂ + 1) with hL
  have : NeZero L := ⟨by omega⟩
  obtain ⟨E₀, E, ψ, hli, hE1, hψ, hlow⟩ := h1 L (by omega)
  have hE₀ : IsLowestEnergy L κ b E₀ := by
    refine ⟨⟨ψ 1, (hψ 1).1, hli.ne_zero 1, ?_⟩, fun φ hφ hφ0 μ hμ ↦ ?_⟩
    · rw [(hψ 1).2.1, hE1]
    · obtain ⟨x, hx, hE, -⟩ := hlow φ hφ hφ0 μ hμ
      exact ⟨x, hx, hE⟩
  have hs : ((-1, 1) : ℤˣ × ℤˣ) ≠ 1 := by decide
  obtain ⟨h2, h3, h4, -, h5⟩ := hψ (-1, 1)
  obtain ⟨x, hx, h6⟩ := h L ⟨L₀ + L₁ + L₂ + 1, by omega⟩ (by omega) E₀ hE₀ (-1, 1) hs _ h2
    (hli.ne_zero _) h4 _ h3
  have h7 : E (-1, 1) = x := by exact_mod_cast hx
  have h8 := hL₂ L (by omega)
  have h9 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  nlinarith

/-! ### One reversed plaquette -/

/-- **One reversed plaquette** in the basis of the couplings: multiplication with the spin at `p`
turns the Hamiltonian into that without the reversed sign. -/
theorem dualFourier_frustrated (s : ℤˣ × ℤˣ) (κ b : ℝ) (p : ZMod L × ZMod L)
    (x : DualSpace (ZMod L × ZMod L)) (U : (Fin 2 → ZMod L) → ℤ₂) :
    (sgn (U (vertexEquiv L p)) : ℂ) *
      dualFourier (twistedDualHamiltonian s κ b x + (2 * (b : ℂ)) • dualZ p x) U =
      -((twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b).map ((↑) : ℝ → ℂ)).mulVec
        (fun U ↦ (sgn (U (vertexEquiv L p)) : ℂ) * dualFourier x U) U -
          ((b * L ^ 2 : ℝ) : ℂ) * ((sgn (U (vertexEquiv L p)) : ℂ) * dualFourier x U) := by
  set P := vertexEquiv L p with hP
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, dualFourier_dualZ,
    dualFourier_twistedDualHamiltonian, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    twistedMatrix_mulVec, twistedMatrix_mulVec, smul_eq_mul, smul_eq_mul, ← hP]
  have h1 : ∑ q, ((sgn (U P) : ℂ) * dualFourier x U -
      (sgn (flipSpin q U P) : ℂ) * dualFourier x (flipSpin q U)) =
        (sgn (U P) : ℂ) * ∑ q, (dualFourier x U - dualFourier x (flipSpin q U)) +
          2 * (sgn (U P) : ℂ) * dualFourier x (flipSpin P U) := by
    rw [mul_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single P]
    · rw [flipSpin, Function.update_self, signR_ofAdd_mul]
      push_cast
      ring
    · intro q _ hq
      rw [show flipSpin q U P = U P from Function.update_of_ne (Ne.symm hq) _ _]
      ring
    · exact fun h ↦ (h (mem_univ _)).elim
  rw [h1]
  push_cast
  ring

/-- The Hamiltonian with a reversed plaquette and the duality map. -/
theorem frustratedHamiltonian_torusDualityMap (s : ℤˣ × ℤˣ) (κ b : ℂ) (p : ZMod L × ZMod L)
    (x : DualSpace (ZMod L × ZMod L)) :
    frustratedHamiltonian L κ b p (torusDualityMap s x) =
      torusDualityMap s (twistedDualHamiltonian s κ b x + (2 * b) • dualZ p x) := by
  have h1 := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s κ b) x
  have h2 := LinearMap.congr_fun (wilsonLoop_comp_torusDualityMap (L := L) s p) x
  simp only [LinearMap.comp_apply] at h1 h2
  rw [frustratedHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, map_add, map_smul]

theorem signR_mul_self (g : ℤ₂) : (sgn g : ℂ) * sgn g = 1 := by
  rcases GroupElement.sgn_eq g with h | h <;> rw [h] <;> norm_num

theorem dualFourier_even {x : DualSpace (ZMod L × ZMod L)} (hx : x ∈ dualConstraint L)
    (U : (Fin 2 → ZMod L) → ℤ₂) : dualFourier x (flipAll U) = dualFourier x U := by
  rw [dualFourier_apply, dualFourier_apply]
  refine sum_congr rfl fun μ _ ↦ ?_
  by_cases h : (dualBasis (ZMod L × ZMod L)).repr x μ = 0
  · rw [h, mul_zero, mul_zero]
  · rw [spinCharacter_flipAll, (mem_dualConstraint_iff x).1 hx μ h, one_mul]

/-- Every physical eigenvalue with one plaquette reversed comes from an
odd vector in one of the four Ising sectors. -/
theorem exists_frustrated_odd {a b : ℝ} {p : ZMod L × ZMod L}
    {φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hφ : φ ∈ (system (L := L)).physical) (hφ0 : φ ≠ 0) {μ : ℂ}
    (hμ : frustratedHamiltonian L a b p φ = μ • φ) :
    ∃ (s : ℤˣ × ℤˣ) (f : ((Fin 2 → ZMod L) → ℤ₂) → ℂ), f ≠ 0 ∧
      (∀ U, f (flipAll U) = -f U) ∧
      ((twistedMatrix (l := L) (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ)).mulVec f =
        (-μ - ((b * L ^ 2 : ℝ) : ℂ)) • f := by
  -- the components
  obtain ⟨x, hx, rfl⟩ := exists_torusDualitySum_eq hφ
  have hzero := torusDualitySum_eq_zero (x := fun s ↦ twistedDualHamiltonian s a b (x s) +
      (2 * (b : ℂ)) • dualZ p (x s) - μ • x s) (fun s ↦ Submodule.sub_mem _
        (Submodule.add_mem _ (twistedDualHamiltonian_mem_dualConstraint s a b (hx s))
          (Submodule.smul_mem _ _ (dualZ_mem_dualConstraint p (hx s))))
        (Submodule.smul_mem _ μ (hx s))) (by
    rw [torusDualitySum_apply] at hμ ⊢
    simp only [map_sub, map_smul, sum_sub_distrib, ← frustratedHamiltonian_torusDualityMap]
    rw [map_sum] at hμ
    rw [hμ, smul_sum, sub_self])
  obtain ⟨s, hs⟩ : ∃ s, x s ≠ 0 := by
    by_contra! h1
    exact hφ0 (by rw [show x = 0 from funext h1, map_zero])
  have hev : twistedDualHamiltonian s a b (x s) + (2 * (b : ℂ)) • dualZ p (x s) = μ • x s :=
    sub_eq_zero.1 (congrFun hzero s)
  -- an odd eigenvector of the Ising model
  set P := vertexEquiv L p with hP
  set f : ((Fin 2 → ZMod L) → ℤ₂) → ℂ := fun U ↦ (sgn (U P) : ℂ) * dualFourier (x s) U with hf
  have hodd : ∀ U, f (flipAll U) = -f U := fun U ↦ by
    have h1 : sgn (flipAll U P) = -sgn (U P) := signR_ofAdd_mul _
    rw [hf]
    dsimp only
    rw [dualFourier_even (hx s), h1]
    push_cast
    ring
  have hf0 : f ≠ 0 := fun h0 ↦ hs (dualFourier_injective (funext fun U ↦ by
    have h1 := congrArg ((sgn (U P) : ℂ) * ·) (congrFun h0 U)
    simp only [hf, ← mul_assoc, signR_mul_self, one_mul, Pi.zero_apply, mul_zero] at h1
    rw [h1, map_zero, Pi.zero_apply]))
  have hMf : ((twistedMatrix (torusSign (l := L) ![s.2, s.1]) a b).map
      ((↑) : ℝ → ℂ)).mulVec f = (-μ - ((b * L ^ 2 : ℝ) : ℂ)) • f := funext fun U ↦ by
    have h1 := dualFourier_frustrated s a b p (x s) U
    rw [hev, map_smul, Pi.smul_apply, smul_eq_mul, ← hP] at h1
    change _ = -_ - _ * f U at h1
    rw [Pi.smul_apply, smul_eq_mul]
    have h2 : (sgn (U P) : ℂ) * (μ * dualFourier (x s) U) = μ * f U := by rw [hf]; ring
    rw [h2] at h1
    linear_combination h1
  exact ⟨s, f, hf0, hodd, hMf⟩

/-- **The energy of a reversed plaquette in the deconfined phase.** -/
theorem hasFrustrationGap_of_criterion {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : HasFrustrationGap a (-(2 * β)) := by
  obtain ⟨C, c, g, hc, hg, l₀, hl₀⟩ := exists_low_spectrum ha hβ h
  obtain ⟨l₁, hl₁⟩ := eventually_decay_lt C hc hg
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  refine ⟨g, hg, max l₀ l₁, fun L _ hL E₀ hE₀ p φ hφ hφ0 μ hμ ↦ ?_⟩
  have hΛ := isGreatest_of_isLowestEnergy ha hb hE₀
  obtain ⟨s, f, hf0, hodd, hMf⟩ := exists_frustrated_odd hφ hφ0 hμ
  have hM := isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) a b
  obtain ⟨i, hi, htop⟩ := hM.eq_eigenvalue_of_complex hf0 hMf
  refine ⟨-hM.eigenvalues i - b * L ^ 2, ?_, ?_⟩
  · push_cast at hi ⊢
    linear_combination -hi
  · obtain ⟨i₀, -, hlow, hgap⟩ := hl₀ L ((le_max_left _ _).trans hL) _ hΛ ![s.2, s.1]
    have hsmall := hl₁ L ((le_max_right _ _).trans hL)
    by_contra! hlt
    -- otherwise it is the ground state, which is even
    obtain ⟨-, h1⟩ := htop i₀ fun j hj ↦ by
      have h2 := hgap j hj
      have h3 : (-μ - ((b * L ^ 2 : ℝ) : ℂ)).re = hM.eigenvalues i := by rw [hi, Complex.ofReal_re]
      rw [h3]
      linarith
    have heven := hM.top_comp_eq (i₀ := i₀) (fun j hj ↦ by
      have h2 := hgap j hj
      linarith) (twistedMatrix_nonneg _ a hb.le) flipAll (twistedMatrix_flipAll _ a b)
    refine hf0 (funext fun U ↦ ?_)
    have h2 : f (flipAll U) = f U := by
      rw [congrFun h1 (flipAll U), congrFun h1 U]
      rw [heven U]
    rw [hodd] at h2
    rw [Pi.zero_apply]
    linear_combination (-1 / 2 : ℂ) * h2

/-- Failure of a lower bound on the odd gap gives a physical energy
strictly below the corresponding threshold after a single reversal. -/
theorem exists_frustrated_lt {κ b E₀ m : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hE₀ : IsLowestEnergy L κ b E₀) (h : ¬ HasOddGap L κ b m) (p : ZMod L × ZMod L) :
    ∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧ ∃ x : ℝ, x < E₀ + m ∧
      frustratedHamiltonian L κ b p φ = (x : ℂ) • φ := by
  have hM := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) κ b
  have hΛ := isGreatest_of_isLowestEnergy hκ hb hE₀
  -- an odd eigenvector
  obtain ⟨i, hi, U₀, hU₀⟩ : ∃ i, -E₀ - b * L ^ 2 - m < hM.eigenvalues i ∧
      ∃ U, hM.eigenfunction i U - hM.eigenfunction i (flipAll U) ≠ 0 := by
    by_contra! hno
    refine h fun Λ hΛ' o ho ↦ ?_
    have hΛe : Λ = -E₀ - b * L ^ 2 := hΛ'.unique hΛ
    rw [form, hM.sum_mul_mulVec, hM.sum_sq, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : -E₀ - b * L ^ 2 - m < hM.eigenvalues i
    · have h1 : hM.realCoefficient o i = 0 := by
        have h2 : hM.realCoefficient o i = -hM.realCoefficient o i := by
          conv_lhs => rw [Matrix.IsHermitian.realCoefficient, ← Equiv.sum_comp flipAll]
          rw [Matrix.IsHermitian.realCoefficient, ← sum_neg_distrib]
          refine sum_congr rfl fun U _ ↦ ?_
          rw [ho, ← sub_eq_zero.1 (hno i hi U)]
          ring
        linarith
      rw [h1]
      norm_num
    · push Not at hi
      rw [hΛe]
      exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  set o : ((Fin 2 → ZMod L) → ℤ₂) → ℝ :=
    fun U ↦ hM.eigenfunction i U - hM.eigenfunction i (flipAll U) with ho
  have hoodd : ∀ U, o (flipAll U) = -o U := fun U ↦ by
    simp only [ho, flipAll_flipAll]
    ring
  have hMo : ∀ U, (twistedMatrix (l := L) (fun _ ↦ 1) κ b).mulVec o U =
      hM.eigenvalues i * o U := fun U ↦ by
    have h1 := congrFun (hM.mulVec_eigenfunction i)
    have h2 : (twistedMatrix (l := L) (fun _ ↦ 1) κ b).mulVec
        (fun U ↦ hM.eigenfunction i (flipAll U)) U =
        (twistedMatrix (l := L) (fun _ ↦ 1) κ b).mulVec (hM.eigenfunction i) (flipAll U) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp flipAll]
      refine sum_congr rfl fun U' _ ↦ ?_
      rw [flipAll_flipAll, ← twistedMatrix_flipAll _ κ b U, flipAll_flipAll]
    have h3 : o = hM.eigenfunction i - fun U ↦ hM.eigenfunction i (flipAll U) := rfl
    rw [h3, Matrix.mulVec_sub, Pi.sub_apply, h2, h1, h1]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  -- the state of the gauge theory
  set P := vertexEquiv L p with hP
  set y : DualSpace (ZMod L × ZMod L) :=
    dualFourierEquiv.symm fun U ↦ (sgn (U P) : ℂ) * (o U : ℂ) with hy
  have hyf : dualFourier y = fun U ↦ (sgn (U P) : ℂ) * (o U : ℂ) :=
    dualFourierEquiv.apply_symm_apply _
  have hyc : y ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
    have h1 : sgn (flipAll U P) = -sgn (U P) := signR_ofAdd_mul _
    rw [hyf]
    dsimp only
    rw [h1, hoodd]
    push_cast
    ring
  have hy0 : y ≠ 0 := fun h0 ↦ hU₀ (by
    have h1 := congrFun hyf U₀
    rw [h0, map_zero, Pi.zero_apply] at h1
    have h2 := congrArg ((sgn (U₀ P) : ℂ) * ·) h1
    simp only [mul_zero, ← mul_assoc, signR_mul_self, one_mul] at h2
    exact Complex.ofReal_eq_zero.1 h2.symm)
  refine ⟨torusDualityMap 1 y, torusDualityMap_mem_physical 1 y,
    fun h0 ↦ hy0 (torusDualityMap_injective 1 hyc h0), -hM.eigenvalues i - b * L ^ 2,
    by linarith, ?_⟩
  rw [frustratedHamiltonian_torusDualityMap]
  refine Eq.trans (congrArg (torusDualityMap 1) (dualFourier_injective (funext fun U ↦ ?_)))
    (map_smul (torusDualityMap 1) (((-hM.eigenvalues i - b * L ^ 2 : ℝ)) : ℂ) y)
  have h1 := dualFourier_frustrated 1 κ b p y U
  have hone : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
    funext i
    fin_cases i <;> rfl
  have h2 : (fun U ↦ (sgn (U P) : ℂ) * dualFourier y U) = fun U ↦ (o U : ℂ) := funext fun U ↦ by
    rw [hyf]
    dsimp only
    rw [← mul_assoc, signR_mul_self, one_mul]
  have h3 : ((twistedMatrix (l := L) (fun _ ↦ 1) κ b).map ((↑) : ℝ → ℂ)).mulVec
      (fun U ↦ (o U : ℂ)) U =
      ((hM.eigenvalues i * o U : ℝ) : ℂ) := by
    rw [← hMo]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rfl
  rw [← hP, hone, torusSign_one, h2, h3, congrFun h2 U] at h1
  have h4 := congrArg ((sgn (U P) : ℂ) * ·) h1
  simp only [← mul_assoc, signR_mul_self, one_mul] at h4
  rw [h4, map_smul, Pi.smul_apply, smul_eq_mul, hyf]
  push_cast
  ring

/-- **The energy of a reversed plaquette closes**: if the odd states of the Ising model have no gap
`m`, there is a gauge-invariant state of an energy of at most `E₀ + m` with the reversed sign at any
one plaquette. -/
theorem exists_frustrated_le {κ b E₀ m : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hE₀ : IsLowestEnergy L κ b E₀) (h : ¬ HasOddGap L κ b m) (p : ZMod L × ZMod L) :
    ∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧ ∃ x : ℝ, x ≤ E₀ + m ∧
      frustratedHamiltonian L κ b p φ = (x : ℂ) • φ := by
  obtain ⟨φ, hφ, hφ0, x, hx, he⟩ := exists_frustrated_lt hκ hb hE₀ h p
  exact ⟨φ, hφ, hφ0, x, hx.le, he⟩

/-! ### The phase diagram -/

/-- **The two phases of the `ℤ₂` gauge theory in two dimensions**, for
`H = a Σ_e (1 - X_e) - 2 |β| Σ_p W_p`. There is one number `l ∈ (0, ∞)` such that

* for `a < l |β|`: topological order, a uniform energy of a reversed plaquette, and a bounded energy
  of two static charges;
* for `a > l |β|`: an energy proportional to `L` of the electric flux around the torus, no
  topological order, and linear confinement of static charges on large tori;
* for `a ≥ l |β|`: on every torus the lowest energy with one reversed plaquette is at most `E₀ + m`
  for every `m > 0` with `m² ⌊L/2⌋ > 128 |β| (2 a + 1)`. -/
theorem exists_sharp_phases : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (a < l * |β| → HasTopologicalOrder a (2 * |β|) ∧ HasFrustrationGap a (2 * |β|) ∧
      HasBoundedEnergy a β) ∧
    (l * |β| < a → HasFluxTension a (2 * |β|) ∧ ¬ HasTopologicalOrder a (2 * |β|) ∧
      HasLinearEnergyLimit a β) ∧
    (l * |β| ≤ a → ∀ (L : ℕ) [NeZero L] (E₀ m : ℝ), IsLowestEnergy L a (2 * |β|) E₀ → 0 < m →
      64 * (2 * |β|) * (2 * a + 1) < m ^ 2 * (L / 2 : ℕ) → ∀ p,
        ∃ φ ∈ (system (L := L)).physical, φ ≠ 0 ∧ ∃ x : ℝ, x ≤ E₀ + m ∧
          frustratedHamiltonian L a ((2 * |β| : ℝ) : ℂ) p φ = (x : ℂ) • φ) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_oddGap
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 L _ E₀ m hE₀ hm hlt p ↦ ?_⟩⟩
  · have hcrit : HasFiniteCriterion a β :=
      hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((h ha hβ).1 h2).1) ha hβ h1
    have h2 := hasTopologicalOrder_of_criterion ha.le hβ hcrit
    have h3 := hasFrustrationGap_of_criterion ha.le hβ hcrit
    refine ⟨?_, ?_, ((h ha hβ).1 h1).1⟩ <;> rw [abs_of_neg hβ, mul_neg]
    exacts [h2, h3]
  · have h2 := hasFluxTension_of ha.le hβ (flux_tension_of_lt hl
      (fun ha hβ ↦ (h ha hβ).2.1) hβ h1)
    have h3 : HasFluxTension a (2 * |β|) := by
      rw [abs_of_neg hβ, mul_neg]
      exact h2
    exact ⟨h3, h3.not_hasTopologicalOrder, (h ha hβ).2.1 h1⟩
  · have hb : 0 < 2 * |β| := mul_pos two_pos (abs_pos.2 hβ.ne)
    exact exists_frustrated_le ha.le hb hE₀
      (fun h2 ↦ absurd ((h ha hβ).2.2 h1 L m hm h2) (not_le.2 hlt)) p

end LGT.Z2

end
