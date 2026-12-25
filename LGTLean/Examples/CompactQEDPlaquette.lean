/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDThermodynamicLimit
import LGTLean.Reduction.EnergyDerivative

/-!
# The mean plaquette of `ℤ_N` ground states and that of compact QED

The mean plaquette `L^{-d} Σ_p ⟨(U_p + U_p†)/2⟩` of the ground state is the quantity that numerical
work and quantum simulations of lattice gauge theories report as a function of the coupling. Let
`e(g)` be the ground state energy density of compact QED in infinite volume
(`LGT.CompactQED.energyDensity`), in any dimension `d`. For every `g > 0` at which `e` is
differentiable, which excludes at most countably many couplings
(`LGT.CompactQED.countable_not_differentiableAt_energyDensity`):

* in ground states of the `ℤ_{N}` theories on the open hypercubic lattices of side `L`, when `N` and
  `L` tend to infinity **in any way**, the mean plaquette tends to `g² (g e'(g) - 2 e(g))/4` and the
  mean electric energy, in units of `g²`, to `(2 e(g) + g e'(g))/(4 g²)`
  (`LGT.ZNLimit.tendsto_electricDensity_plaquetteDensity`);
* the same limits are obtained for compact QED itself when `L → ∞`
  (`LGT.CompactQED.tendsto_electricDensity_plaquetteDensity`).

So the mean plaquette of the simulated theory converges to that of the theory with a continuous
gauge group, whatever the relative rate of the two limits. The states need not be ground states: it
is enough that their energy density exceeds that of the ground state by `δ → 0`, as for a state
prepared with a small error of the energy density. No gap and no uniqueness of the ground state is
assumed, and static charges are allowed in the states. At the excluded couplings, the possible first
order transitions, the mean plaquette of the ground state in infinite volume need not be unique.

At strong coupling `e ≈ -n/(4 g⁶)` with `n = d (d - 1)/2` squares per vertex, by perturbation theory
of second order, and the formulas give the mean plaquette `n/(2 g⁴)`, as does the state of first order;
this check is not part of the formal statements.

The argument is that of Griffiths for the magnetization (`LGTLean/Reduction/EnergyDerivative.lean`)
together with the joint limit of the energy density (`LGT.ZNLimit.tendsto_cubeEnergy`). It gives
no rate. The Hamiltonians are those of arXiv:1503.02312, `eq:abKS` (line 726) and lines 856–866;
the statements are the library's own.

## Main definitions

* `LGT.CompactQED.electricDensity`, `LGT.CompactQED.plaquetteDensity`,
  `LGT.ZNLimit.electricDensity`, `LGT.ZNLimit.plaquetteDensity` — the mean values per vertex.

## Main results

* `LGT.CompactQED.countable_not_differentiableAt_energyDensity` — the excluded couplings.
* `LGT.CompactQED.tendsto_electricDensity_plaquetteDensity`,
  `LGT.ZNLimit.tendsto_electricDensity_plaquetteDensity` — **the limits of the mean values**.
-/

open scoped lp

noncomputable section

namespace LGT

open Finset FluxTail Real Filter Topology

variable {g : ℝ} {d L : ℕ}

/-! ### Compact QED -/

namespace CompactQED

/-- **The mean electric energy per vertex** `L^{-d} ⟨Σ_e l_e²/2⟩`, in units of `g²`. -/
def electricDensity (y : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)) : ℝ :=
  meanDiag (fun z : ℤ ↦ (z : ℝ) ^ 2 / 2) y / (L : ℝ) ^ d

/-- **The mean plaquette per vertex** `L^{-d} Σ_p ⟨(U_p + U_p†)/2⟩`. -/
def plaquetteDensity (y : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)) : ℝ :=
  meanShift (fun p : HypercubicOpenSquare L d ↦ (hypercubicOpenSquare p).2.flow) y / (L : ℝ) ^ d

/-- The energy density of a state: `g² D - Q/g²`, `D` the mean electric energy in units of `g²` and
`Q` the mean plaquette. -/
theorem energy_div_eq (g : ℝ) (y : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)) :
    energy (hopData (hypercubicOpen L d) hypercubicOpenSquare g).diag
      (hoppingPart (hopData (hypercubicOpen L d) hypercubicOpenSquare g)) y / (L : ℝ) ^ d =
        g ^ 2 * electricDensity y - plaquetteDensity y / g ^ 2 := by
  have h1 : meanDiag (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) y =
      g ^ 2 * meanDiag (fun z : ℤ ↦ (z : ℝ) ^ 2 / 2) y := by
    rw [meanDiag, meanDiag, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [← mul_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun e _ ↦ by ring
  rw [isFluxSystem.energy_eq_mean, h1, electricDensity, plaquetteDensity]
  ring

/-- The ground state energy bounds the energy densities of a normalized state at all couplings. -/
theorem cubeEnergy_div_le_of_state (hL : 0 < L) {t : ℝ} (ht : 0 < t)
    {y : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)} (hy1 : ‖y‖ = 1)
    (hy : Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l) 2) :
    cubeEnergy d t L / (L : ℝ) ^ d ≤ t ^ 2 * electricDensity y - plaquetteDensity y / t ^ 2 := by
  have h0 : (fun l ↦ ((hopData (hypercubicOpen L d) hypercubicOpenSquare t).diag l : ℂ) * y l) =
      fun l ↦ ((t ^ 2 / 2 : ℝ) : ℂ) * (((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l) := funext fun l ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul]
    rfl
  have h1 := HopData.groundEnergy_mul_norm_sq_le (hopData (hypercubicOpen L d)
    hypercubicOpenSquare t) (isFluxSystem.zero_le_diag fun z ↦ by positivity) (y := y) (by
      rw [h0]
      exact hy.const_mul _)
  rw [hy1, one_pow, mul_one] at h1
  rw [← energy_div_eq, cubeEnergy, groundEnergy_gauss ht.ne']
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- **The energy density is differentiable at all couplings but countably many.** -/
theorem countable_not_differentiableAt_energyDensity (d : ℕ) :
    {t | 0 < t ∧ ¬DifferentiableAt ℝ (energyDensity d) t}.Countable := by
  refine LGT.countable_not_differentiableAt_energyDensity (l := atTop)
    (ℰ := fun (L : ℕ) t ↦ cubeEnergy d t (L + 1) / ((L + 1 : ℕ) : ℝ) ^ d)
    (fun t ht ↦ (tendsto_cubeEnergy ht.ne' d).comp (tendsto_add_atTop_nat 1))
    fun L t ht η hη ↦ ?_
  have hL : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) ^ d := by positivity
  obtain ⟨_, ⟨y, ⟨hy, hy1⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt
    (nonempty_energy (hopData (hypercubicOpen (L + 1) d) hypercubicOpenSquare t).diag
      (hoppingPart (hopData (hypercubicOpen (L + 1) d) hypercubicOpenSquare t)) Set.univ_nonempty)
    (lt_add_of_pos_right (groundEnergy
      (hopData (hypercubicOpen (L + 1) d) hypercubicOpenSquare t).diag
      (hoppingPart (hopData (hypercubicOpen (L + 1) d) hypercubicOpenSquare t)) Set.univ)
      (mul_pos hη hL))
  refine ⟨electricDensity y, plaquetteDensity y, fun s hs ↦
    cubeEnergy_div_le_of_state L.succ_pos hs hy1 ?_, ?_⟩
  · exact memℓp_two_iff.2 (summable_of_hasFiniteSupport
      (hy.1.subset fun l hl h ↦ hl (by simp [h])))
  · rw [← energy_div_eq, div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne', cubeEnergy,
      groundEnergy_gauss ht.ne']
    exact h.le

/-- **The mean plaquette and the mean electric energy of compact QED in infinite volume.** Let the
energy density `e` have the derivative `e'` at `g > 0`, and let `y_i` be states of compact QED on
the open hypercubic lattices of side `L_i → ∞`, in the domain of the Hamiltonian, whose energy
exceeds that of the ground state by at most `δ_i L_i^d`, `δ_i → 0`. Then the mean electric energy
per vertex in units of `g²` tends to `(2 e + g e')/(4 g²)` and the mean plaquette per vertex to
`g² (g e' - 2 e)/4`. -/
theorem tendsto_electricDensity_plaquetteDensity {I : Type*} {l : Filter I} (hg : 0 < g) {e' : ℝ}
    (he : HasDerivAt (energyDensity d) e' g) {L : I → ℕ} (hL : Tendsto L l atTop)
    (y : ∀ i, ℓ²(HypercubicOpenLink (L i) d → ℤ, ℂ))
    (hy : ∀ i, Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y i l) 2) (hy1 : ∀ i, ‖y i‖ = 1)
    {δ : I → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hE : ∀ᶠ i in l, energy (hopData (hypercubicOpen (L i) d) hypercubicOpenSquare g).diag
      (hoppingPart (hopData (hypercubicOpen (L i) d) hypercubicOpenSquare g)) (y i) ≤
        cubeEnergy d g (L i) + δ i * (L i : ℝ) ^ d) :
    Tendsto (fun i ↦ electricDensity (y i)) l
        (𝓝 ((2 * energyDensity d g + g * e') / (4 * g ^ 2))) ∧
      Tendsto (fun i ↦ plaquetteDensity (y i)) l
        (𝓝 (g ^ 2 * (g * e' - 2 * energyDensity d g) / 4)) := by
  refine tendsto_of_energyDensity (ℰ := fun i t ↦ cubeEnergy d t (L i) / (L i : ℝ) ^ d) hg
    (fun t ht ↦ (tendsto_cubeEnergy ht.ne' d).comp hL) he ?_ ?_ hδ
  · filter_upwards [hL.eventually_gt_atTop 0] with i hi t ht
    exact cubeEnergy_div_le_of_state hi ht (hy1 i) (hy i)
  · filter_upwards [hL.eventually_gt_atTop 0, hE] with i hi h
    have hi' : (0 : ℝ) < (L i : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hi) d
    rw [← energy_div_eq, div_le_iff₀ hi', add_mul, div_mul_cancel₀ _ hi'.ne']
    exact h

end CompactQED

/-! ### The `ℤ_N` theory -/

namespace ZNLimit

variable {N : ℕ}

/-- **The mean electric energy per vertex** of the `ℤ_N` theory in units of `g²`,
`L^{-d} (N²/(4π²)) ⟨Σ_e (1 - cos(2πl_e/N))⟩`. -/
def electricDensity (y : ℓ²(HypercubicOpenLink L d → ZMod N, ℂ)) : ℝ :=
  meanDiag (fun z : ZMod N ↦ coupling N 1 * (1 - cos (2 * π / N * z.val))) y / (L : ℝ) ^ d

/-- **The mean plaquette per vertex** `L^{-d} Σ_p ⟨(U_p + U_p†)/2⟩` of the `ℤ_N` theory. -/
def plaquetteDensity (y : ℓ²(HypercubicOpenLink L d → ZMod N, ℂ)) : ℝ :=
  meanShift (fun p : HypercubicOpenSquare L d ↦ reduce _ N (hypercubicOpenSquare p).2.flow) y /
    (L : ℝ) ^ d

theorem energy_div_eq (g : ℝ) (y : ℓ²(HypercubicOpenLink L d → ZMod N, ℂ)) :
    energy (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).diag
      (hoppingPart (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g)) y / (L : ℝ) ^ d =
        g ^ 2 * electricDensity y - plaquetteDensity y / g ^ 2 := by
  have h1 : meanDiag (fun z : ZMod N ↦ coupling N g * (1 - cos (2 * π / N * z.val))) y =
      g ^ 2 * meanDiag (fun z : ZMod N ↦ coupling N 1 * (1 - cos (2 * π / N * z.val))) y := by
    rw [meanDiag, meanDiag, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [← mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    rw [coupling, coupling]
    ring
  rw [(isFluxSystem N).energy_eq_mean, h1, electricDensity, plaquetteDensity]
  ring

theorem cubeEnergy_div_le_of_state [NeZero N] (t : ℝ)
    {y : ℓ²(HypercubicOpenLink L d → ZMod N, ℂ)} (hy1 : ‖y‖ = 1) :
    cubeEnergy d t N L / (L : ℝ) ^ d ≤ t ^ 2 * electricDensity y - plaquetteDensity y / t ^ 2 := by
  have h1 := groundEnergy_mul_le
    (d := (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N t).diag) (d₀ := 0)
    diag_hopDataZN_nonneg
    (hoppingPart (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N t)) (S := Set.univ) (y := y)
    ⟨Set.toFinite _, Set.subset_univ _⟩
  rw [hy1, one_pow, mul_one] at h1
  rw [← energy_div_eq, cubeEnergy, groundEnergy_gauss]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- **The mean plaquette of the `ℤ_N` theories tends to that of compact QED in infinite volume.**
Let the energy density `e` of compact QED have the derivative `e'` at `g > 0`, and let `y_i` be
states of the `ℤ_{N_i}` theories on the open hypercubic lattices of side `L_i`, whose energy exceeds
that of the ground state by at most `δ_i L_i^d`, `δ_i → 0`. If `N_i → ∞` and `L_i → ∞`, in any way,
the mean electric energy per vertex in units of `g²` tends to `(2 e + g e')/(4 g²)` and the mean
plaquette per vertex to `g² (g e' - 2 e)/4`, the values of compact QED
(`LGT.CompactQED.tendsto_electricDensity_plaquetteDensity`). -/
theorem tendsto_electricDensity_plaquetteDensity {I : Type*} {l : Filter I} (hg : 0 < g) {e' : ℝ}
    (he : HasDerivAt (CompactQED.energyDensity d) e' g) {N L : I → ℕ} [∀ i, NeZero (N i)]
    (hN : Tendsto N l atTop) (hL : Tendsto L l atTop)
    (y : ∀ i, ℓ²(HypercubicOpenLink (L i) d → ZMod (N i), ℂ)) (hy1 : ∀ i, ‖y i‖ = 1)
    {δ : I → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hE : ∀ᶠ i in l, energy (hopDataZN (hypercubicOpen (L i) d) hypercubicOpenSquare (N i) g).diag
      (hoppingPart (hopDataZN (hypercubicOpen (L i) d) hypercubicOpenSquare (N i) g)) (y i) ≤
        cubeEnergy d g (N i) (L i) + δ i * (L i : ℝ) ^ d) :
    Tendsto (fun i ↦ electricDensity (y i)) l
        (𝓝 ((2 * CompactQED.energyDensity d g + g * e') / (4 * g ^ 2))) ∧
      Tendsto (fun i ↦ plaquetteDensity (y i)) l
        (𝓝 (g ^ 2 * (g * e' - 2 * CompactQED.energyDensity d g) / 4)) := by
  have hlim : ∀ t > 0, Tendsto (fun i ↦ cubeEnergy d t (N i) (L i) / (L i : ℝ) ^ d) l
      (𝓝 (CompactQED.energyDensity d t)) := fun t ht ↦ by
    have h := (tendsto_cubeEnergy (g := t) ht.ne' d).comp (hN.prodMk hL)
    simpa only [Function.comp_def] using h
  refine tendsto_of_energyDensity hg hlim he ?_ ?_ hδ
  · exact Eventually.of_forall fun i t _ ↦ cubeEnergy_div_le_of_state t (hy1 i)
  · filter_upwards [hL.eventually_gt_atTop 0, hE] with i hi h
    have hi' : (0 : ℝ) < (L i : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hi) d
    rw [← energy_div_eq, div_le_iff₀ hi', add_mul, div_mul_cancel₀ _ hi'.ne']
    exact h

end ZNLimit

end LGT
