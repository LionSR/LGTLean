/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Duality
import LGTLean.Models.PureGauge.StrongCouplingGap

/-!
# The gap of the `ℤ₂` gauge theory at strong coupling, with the plaquette term

The pure `ℤ₂` gauge theory `H = κ Σ_e (1 - X_e) - β Σ_p W_p` on the gauge-invariant states. At
`β = 0` the ground state is the state without electric flux and the gap is `8κ`, the energy of one
plaquette of flux (`LGTLean/Examples/Z2Square/StrongCoupling.lean`). This file proves that the
ground state stays unique and the gap stays open for small `β`, with constants that do not depend
on the size of the lattice:

* on the `L × L` torus for every `L ≥ 4`, and on every open rectangle, for `|β| ≤ (2/5) κ` the
  gap above the unique gauge-invariant ground state is at least `8 (κ - |β|)`; on the torus of
  any size, `L ≤ 3` included, it is at least `2 (κ - 4 |β|)` for `|β| ≤ κ / 10`;
* on the open hypercubic lattice in `d` dimensions, for `(d - 1) |β| ≤ (2/5) κ`, it is at least
  `8 (κ - (d - 1) |β|)`.

On an arbitrary lattice the constants depend on two numbers: the largest number `n` of plaquettes
that contain a link and the smallest number `m` of links of a closed loop
(`LGT.Z2.hasGroundStateGap_lattice`). The gap is that of all gauge-invariant states; on the torus
this includes the fluxes winding around it.

The theorems are those of an arbitrary finite gauge group,
`LGTLean/Models/PureGauge/StrongCouplingGap.lean`, with the constants of `ℤ₂`: the operator
`κ (1 - X)` is `2κ` on the nontrivial representation, the flip has the coefficient `κ`, and the
function `W_p` of the configuration, a product of signs, has norm one. The Hamiltonian is that of
arXiv:1409.3085v2, `mag` (lines 387–390) and `electricp` (lines 403–407), for `G = ℤ₂`; the sources
of the method are in the module docstring of `LGTLean/Reduction/ProductGroundGap.lean`.

## Main results

* `LGT.Z2.isGappedKernel_electricFunction` — the electric operator `κ (1 - X)` of a link.
* `LGT.Z2.hasGroundStateGap_lattice` — the gap on an arbitrary lattice.
* `LGT.Z2.hasGroundStateGap_torus`, `LGT.Z2.hasGroundStateGap_torus_all`,
  `LGT.Z2.hasGroundStateGap_rectangle`, `LGT.Z2.hasGroundStateGap_hypercubicOpen` — the gap on
  the torus, the rectangle and the open hypercubic lattice, uniformly in the size.
-/

open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

section Lattice

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- **The electric operator `κ (1 - X)` of a link** vanishes on the state without flux and is `2κ`
on the state with flux. -/
theorem isGappedKernel_electricFunction {κ : ℝ} (hκ : 0 < κ) :
    IsGappedKernel ((κ : ℂ) • electricFunction) (2 * κ) := by
  have h := (GroupElement.isGappedKernel_averageKernel (G := ℤˣ)).smul
    (mul_pos two_pos hκ : 0 < 2 * κ)
  rw [mul_one] at h
  convert h using 1
  funext u
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [electricFunction, GroupElement.averageKernel]
    ring
  · simp [electricFunction, GroupElement.averageKernel]
    ring

/-- The coefficient of the flip in `κ (1 - X)` has modulus `κ`. -/
theorem sum_norm_electricFunction {κ : ℝ} (hκ : 0 < κ) :
    ∑ h ∈ univ.erase (1 : ℤˣ), ‖((κ : ℂ) • electricFunction) h‖ = κ := by
  rw [show univ.erase (1 : ℤˣ) = {-1} by decide, sum_singleton]
  simp [electricFunction, abs_of_pos hκ]

/-- The sign representation is unitary. -/
theorem sign_mem_unitaryGroup (u : ℤˣ) : sign u ∈ Matrix.unitaryGroup Unit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, sign_apply]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- **The gap of the `ℤ₂` gauge theory at strong coupling on an arbitrary lattice.** Let every
link lie on at most `n` plaquettes and let every nonempty bridgeless set of links, such as the links
of a closed electric flux, have at least `m > 0` links. If `n |β| (2 + t) ≤ 2 m κ t (1 - t)` with
`0 ≤ t ≤ 1`, then `κ Σ_e (1 - X_e) - β Σ_p W_p` has a gauge-invariant ground state `Ω` of energy
`E₀`, and every gauge-invariant eigenvector is a multiple of `Ω` or has an energy at least
`E₀ + 2 m κ (1 - t)`. -/
theorem hasGroundStateGap_lattice {κ β t : ℝ} {m n : ℕ} (hκ : 0 < κ) (hm : 0 < m)
    (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → m ≤ #X)
    (hn : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hβ : n * |β| * (2 + t) ≤ 2 * m * κ * t * (1 - t)) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian Λ - (β : ℂ) • magneticHamiltonian Λ plaq)
      (latticeSystem Λ).physical (2 * m * κ * (1 - t)) := by
  have h := GroupElement.hasGroundStateGap_strongCoupling_param sign plaq (m := m) (k := n)
    (w := |β|) (ρ := 1) (t := t) (v := fun _ u ↦ (β : ℂ) * (sign u).trace)
    (isGappedKernel_electricFunction hκ) hm hmin hn
    (fun _ u ↦ by simp [trace_sign])
    (fun _ u u' ↦ by rw [mul_comm u' u, mul_inv_cancel_right]) (abs_nonneg β)
    (fun p ↦ by
      refine (fourierNorm_smul (β : ℂ)
        fun g : E → ℤˣ ↦ (sign ((plaq p).2.holonomy g)).trace).le.trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg β) ?_
      simpa [Matrix.trace] using
        GroupElement.fourierNorm_apply_holonomy_le sign_mem_unitaryGroup (plaq p).2 () ())
    zero_le_one (by rw [sum_norm_electricFunction hκ, one_mul]) ht (by rwa [one_mul])
    (by rw [one_mul]; linarith)
  have h1 : (∑ e, (latticeSystem Λ).linkEmb e
        (GroupElement.electric ℂ ((κ : ℂ) • electricFunction)) -
        ∑ p, GroupElement.holonomyOp (plaq p).2 fun u ↦ (β : ℂ) * (sign u).trace) =
      (κ : ℂ) • electricHamiltonian Λ - (β : ℂ) • magneticHamiltonian Λ plaq := by
    have h2 : GroupElement.electric ℂ ((κ : ℂ) • electricFunction) =
        (κ : ℂ) • GroupElement.electric ℂ electricFunction := by
      simp only [GroupElement.electric, Pi.smul_apply, smul_assoc, smul_sum]
    have h3 : ∀ p, GroupElement.holonomyOp (plaq p).2 (fun u ↦ (β : ℂ) * (sign u).trace) =
        (β : ℂ) • (latticeSystem Λ).wilsonLoop (plaq p).2 := fun p ↦ by
      rw [GroupElement.wilsonLoop_eq_holonomyOp]
      refine (GroupElement.pureBasis ℂ ℤˣ V E).ext fun q ↦ ?_
      rw [LinearMap.smul_apply, GroupElement.holonomyOp_pureBasis,
        GroupElement.holonomyOp_pureBasis, smul_smul]
    simp only [h2, h3, map_smul, electricHamiltonian, magneticHamiltonian, smul_sum]
  rw [h1] at h
  convert h using 1
  ring

/-- **The gap when every closed loop has at least four links and every link lies on at most `2 s`
plaquettes**: for `s |β| ≤ (2/5) κ` the gap is at least `8 (κ - s |β|)`. -/
theorem hasGroundStateGap_lattice_four {κ β : ℝ} (s : ℕ) (hκ : 0 < κ)
    (hmin : ∀ X : Finset E, Λ.IsBridgeless (· ∈ X) → X.Nonempty → 4 ≤ #X)
    (hn : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ 2 * s) (hβ : s * |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian Λ - (β : ℂ) • magneticHamiltonian Λ plaq)
      (latticeSystem Λ).physical (8 * (κ - s * |β|)) := by
  have ht0 : 0 ≤ s * |β| / κ := by positivity
  have ht1 : s * |β| / κ ≤ 2 / 5 := (div_le_iff₀ hκ).mpr hβ
  have hts : κ * (s * |β| / κ) = s * |β| := mul_div_cancel₀ _ hκ.ne'
  have h := hasGroundStateGap_lattice Λ plaq (β := β) (t := s * |β| / κ) (m := 4) hκ
    (by norm_num) hmin hn ht0 (by linarith) (by
      have h1 := mul_nonneg (mul_nonneg hκ.le ht0) (sub_nonneg.mpr ht1)
      push_cast
      calc _ = 2 * (κ * (s * |β| / κ)) * (2 + s * |β| / κ) := by rw [hts, mul_assoc 2]
        _ ≤ _ := by linarith)
  have h2 : 2 * ((4 : ℕ) : ℝ) * κ * (1 - s * |β| / κ) = 8 * (κ - s * |β|) := by
    push_cast
    linear_combination -8 * hts
  rwa [h2] at h

end Lattice

section Torus

variable {L : ℕ} [NeZero L]

/-- **The gap of the `ℤ₂` gauge theory on the torus at strong coupling, uniformly in the size.**
For `κ > 0` and `|β| ≤ (2/5) κ`, and for every `L ≥ 4`, the Hamiltonian
`κ Σ_e (1 - X_e) - β Σ_p W_p` on the `L × L` torus has a unique gauge-invariant ground state, and
every other gauge-invariant energy exceeds the ground state energy by at least `8 (κ - |β|)`. At
`β = 0` this is the exact gap `8κ` of `LGT.Z2.strongCoupling_gap`. -/
theorem hasGroundStateGap_torus (hL : 4 ≤ L) {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap (couplings (L := L) κ β).interaction.hamiltonian
      (system (L := L)).physical (8 * (κ - |β|)) := by
  have h := hasGroundStateGap_lattice_four (squareTorus L) (squareTorusPlaquettes L) (β := β) 1 hκ
    (fun X hX ⟨e, he⟩ ↦ by simpa using four_le_card_of_isBridgeless hL hX ⟨e, he⟩)
    card_filter_mem_links_squarePlaquette_le
    (by simpa using hβ)
  rw [Nat.cast_one, one_mul] at h
  rw [hamiltonian_eq]
  exact h

/-- **The gap on the torus of any size.** On a torus with `L ≤ 3` the shortest closed flux winds
around the torus and has fewer than four links. With no use of the length of the closed fluxes,
the gap above the unique gauge-invariant ground state is at least `2 (κ - 4 |β|)` for every
`L ≥ 1` and `|β| ≤ κ / 10`. -/
theorem hasGroundStateGap_torus_all {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ κ / 10) :
    HasGroundStateGap (couplings (L := L) κ β).interaction.hamiltonian
      (system (L := L)).physical (2 * (κ - 4 * |β|)) := by
  have ht0 : 0 ≤ |β| / κ := by positivity
  have ht1 : |β| / κ ≤ 1 / 10 := (div_le_iff₀ hκ).mpr (by linarith)
  have hts : κ * (|β| / κ) = |β| := mul_div_cancel₀ _ hκ.ne'
  have h := hasGroundStateGap_lattice (squareTorus L) (squareTorusPlaquettes L) (β := β)
    (t := 4 * (|β| / κ)) (m := 1) hκ one_pos
    (fun X _ hX ↦ hX.card_pos) card_filter_mem_links_squarePlaquette_le
    (by linarith) (by linarith) (by
      have h1 := mul_nonneg (mul_nonneg hκ.le ht0) (sub_nonneg.mpr ht1)
      push_cast
      calc _ = 2 * (κ * (|β| / κ)) * (2 + 4 * (|β| / κ)) := by rw [hts]
        _ ≤ _ := by linarith)
  have h2 : 2 * ((1 : ℕ) : ℝ) * κ * (1 - 4 * (|β| / κ)) = 2 * (κ - 4 * |β|) := by
    push_cast
    linear_combination -8 * hts
  rw [h2] at h
  rw [hamiltonian_eq]
  exact h

end Torus

section Rectangle

variable {m n : ℕ}

/-- **The gap on the open rectangle at strong coupling, uniformly in the size**: for `κ > 0` and
`|β| ≤ (2/5) κ`, on every `m × n` rectangle, the gauge-invariant ground state is unique and every
other gauge-invariant energy is at least `8 (κ - |β|)` above it. -/
theorem hasGroundStateGap_rectangle (m n : ℕ) {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian (squareRectangle m n) -
        (β : ℂ) • magneticHamiltonian (squareRectangle m n) (squareRectanglePlaquettes m n))
      (latticeSystem (squareRectangle m n)).physical (8 * (κ - |β|)) := by
  have h := hasGroundStateGap_lattice_four (squareRectangle m n) (squareRectanglePlaquettes m n)
    (β := β) 1 hκ (fun X hX ⟨e, he⟩ ↦ by simpa using four_le_card_rectangle hX ⟨e, he⟩)
    card_filter_mem_links_rectanglePlaquette_le (by simpa using hβ)
  rw [Nat.cast_one, one_mul] at h
  exact h

end Rectangle

section Hypercubic

variable {d L : ℕ}

/-- **The gap on the open hypercubic lattice at strong coupling, in every dimension and uniformly
in the size.** The plaquettes `(x, μ, ν)` with `μ ≠ ν` list every square twice, once for each
orientation, so the coupling of a square is `β` when each term has the coupling `β / 2`. For
`κ > 0` and `(d - 1) |β| ≤ (2/5) κ` the gauge-invariant ground state is unique and every other
gauge-invariant energy is at least `8 (κ - (d - 1) |β|)` above it. -/
theorem hasGroundStateGap_hypercubicOpen (d L : ℕ) {κ β : ℝ} (hκ : 0 < κ)
    (hβ : (d - 1 : ℕ) * |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian (hypercubicOpen L d) - ((β / 2 : ℝ) : ℂ) •
        magneticHamiltonian (hypercubicOpen L d)
          fun p : HypercubicOpenPlaquetteIndex L d ↦ ⟨_, hypercubicOpenPlaquette p⟩)
      (latticeSystem (hypercubicOpen L d)).physical (8 * (κ - (d - 1 : ℕ) * |β|)) := by
  have hs : ((2 * (d - 1) : ℕ) : ℝ) * |β / 2| = (d - 1 : ℕ) * |β| := by
    rw [abs_div, abs_two]
    push_cast
    ring
  have h := hasGroundStateGap_lattice_four (hypercubicOpen L d)
    (fun p : HypercubicOpenPlaquetteIndex L d ↦ ⟨_, hypercubicOpenPlaquette p⟩) (β := β / 2)
    (2 * (d - 1)) hκ
    (fun X hX ⟨e, he⟩ ↦ by simpa using four_le_card_hypercubicOpen hX ⟨e, he⟩)
    (fun e ↦ (card_filter_mem_links_hypercubicOpenPlaquette_le e).trans (by omega))
    (by rw [hs]; exact hβ)
  rw [hs] at h
  exact h

end Hypercubic

end Z2

end LGT

end
