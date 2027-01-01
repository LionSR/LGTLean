/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteCQED
import LGTLean.Reduction.WeylPerturbation

/-!
# Plaquettes from a Gauss-law penalty: the rotor limit as an operator statement

In the bosonic proposal of `LGT.PenaltyPlaquette` the links carry condensates of `N₀` atoms, the
excess `δ_e = n_e - N₀` is the electric field, and "in a limit where the expectation value, as
well as the uncertainty of `δ` are much smaller than `N₀`, a quantum-rotor approximation may be
introduced", `a ≈ √N₀ e^{iθ}` (arXiv:1503.02312, lines 1786–1793). "Local scattering processes
are responsible to the electric Hamiltonian" (lines 1809–1811), and "the atomic excess must be
small comparing to the mean population" (lines 1858–1860). `LGTLean.Examples.PenaltyPlaquetteRotor`
compares the second-order effective Hamiltonian `-(2λ)⁻¹ P V² P` of the hops of amplitudes
`t_k / N₀` with that of the rotor hops `t_k U_p U_q†` on vectors supported within `δ` of `N₀`.
This file turns that estimate into comparisons of spectra, in both directions and with
multiplicity.

On the gauge-invariant subspace `K` of the sector of `N` atoms, add the electric energy
`g Σ_e δ_e²` of the proposal to both effective Hamiltonians:

  `H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²`, `H_rot = -(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²`

(`LGT.PenaltyPlaquette.atomicEffective`, `LGT.PenaltyPlaquette.rotorEffective`). The electric
energy is the same operator in both variables: `Σ_e δ_e²` on the atoms is the pullback of
`Σ_e E_e²` of the flux basis (`LGT.PenaltyPlaquette.fluxPullback_electricEnergy`), and it is
unchanged by the canonical transformation `eq:cantrans`
(`LGT.PenaltyPlaquette.conj_stagger_electric`). `H_rot` is the compact-QED Hamiltonian, plaquette
and electric terms, in the variables of the atoms (on the sector of `N` atoms, where the fluxes
are the excesses `δ_e ≥ -N₀` with fixed sum). Let `K_δ ⊆ K` be the gauge-invariant vectors
supported on occupations within `δ` of `N₀` at every link (`LGT.PenaltyPlaquette.nearGauge`).
It is the range of the coordinate projection `W_δ` (`LGT.PenaltyPlaquette.windowSector`), which
is diagonal in the number basis, so it commutes with the Gauss generators and with the electric
energy and maps `K` into `K`.

*The truncated theories.* The compressions of `H_at` and `H_rot` to `K_δ` differ in operator
norm by at most `η(δ) / (2λ)`, `η(δ) = |t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1))` with
`|t| = Σ_k |t_k|` and `ε(δ) = (2δ + 1) / N₀ + δ (δ + 1) / N₀²` the rotor error, so by Weyl's
bound their sorted eigenvalues agree to `η(δ) / (2λ) = O(|t|² δ / (λ N₀))` index by index, for
every `g`. The compression of `H_rot` to `K_δ` is compact QED with the electric field truncated to
`|δ_e| ≤ δ`: a truncation of the untruncated rotor theory, as a compression of it.

*The untruncated theories.* The difference `H_rot - H_at` is not small on all of `K`: states with
few atoms on a link are in the sector and far from the rotor. The electric energy confines the
low-energy states: `Σ_e δ_e² ≥ δ²` off `K_δ`, so a vector in the span of the eigenvectors of
`H_at` with eigenvalues at most `e` has `‖x - P_{K_δ} x‖ ≤ √((e + s) / (g δ²)) ‖x‖`, where
`s = |t|² (C² + 4) / (8λ)` bounds both second-order terms on the sector of `N + 1 ≤ C N₀`
atoms. Hence, sorting decreasingly,
`|λ_i(H_at) - λ_i(H_rot)| ≤ η(δ) / (2λ) + 4 s √((max (λ_i(H_at), λ_i(H_rot)) + s) / (g δ²))`
for every `δ > 0` and `g > 0`: the low spectra of the atomic and of the rotor effective theories
agree in both directions, with multiplicity. For eigenvalues at most `E` and `δ ~ √N₀` the error
is `O(N₀^{-1/2})` at fixed `λ`, `g`, `E` and lattice.

**Scope restriction (rotor limit of the effective theories, window of `δ`, fixed lattice):** the
spectral comparison is between the second-order effective Hamiltonians on the gauge-invariant
subspace, with the electric energy `g Σ_e δ_e²` added to them; the electric energy is not part of
the atomic Hamiltonian `H_G + V` here, and `LGTLean.Examples.PenaltyPlaquetteElectric` includes
it. The comparison of the compressions to `K_δ` holds for every `g`; that
of the untruncated effective theories needs `g > 0`, and its error is small only for eigenvalues
small compared with `g δ²`. The constants grow with the number of links (`|t|` and `C ≳ |E|`),
so nothing is uniform in the size of the lattice. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 1773–1793 (condensates of `N₀` atoms,
`N = N₀ + δ`, `a ≈ √N₀ e^{iθ}`), lines 1809–1811 (the electric energy from local scattering),
lines 1858–1860 (the atomic excess small compared with `N₀`), `eq:HG` (lines 1749–1760),
`fig:Generation-of-plaquette` (lines 1815–1834) and `eq:cantrans` (line 1850).

## Main definitions

* `LGT.PenaltyPlaquette.electricEnergy`, `LGT.PenaltyPlaquette.electricSector`,
  `LGT.PenaltyPlaquette.electricOn` — the electric energy `Σ_e δ_e²` on the Fock space, on the
  sector of `N` atoms and on its gauge-invariant subspace.
* `LGT.PenaltyPlaquette.windowSector`, `LGT.PenaltyPlaquette.nearGauge` — the coordinate
  projection `W_δ` onto the occupations within `δ` of `N₀`, and its gauge-invariant range.
* `LGT.PenaltyPlaquette.atomicEffective`, `LGT.PenaltyPlaquette.rotorEffective` — the effective
  Hamiltonians of the atoms and of the rotor, with the electric energy.

## Main results

* `LGT.PenaltyPlaquette.fluxPullback_electricEnergy` — the electric energy of the atoms is
  `Σ_e E_e²` of the flux basis.
* `LGT.PenaltyPlaquette.sq_mul_norm_sub_starProjection_nearGauge_le` — `Σ_e δ_e² ≥ δ²` off the
  window.
* `LGT.PenaltyPlaquette.norm_rotorEffective_sub_atomicEffective_le`,
  `LGT.PenaltyPlaquette.norm_secondOrder_le` — the two effective Hamiltonians agree on the
  window, and their second-order terms are bounded uniformly in `N₀`.
* `LGT.PenaltyPlaquette.abs_eigenvalues_compressOn_rotorEffective_sub_le` — the truncated
  theories, both directions.
* `LGT.PenaltyPlaquette.abs_eigenvalues_atomicEffective_sub_rotorEffective_le` — the untruncated
  effective theories with the electric energy, both directions.
-/

namespace LGT

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound Compression Module.End Perturbation Submodule

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The electric energy -/

section Electric

/-- **The electric energy `Σ_e δ_e²`** of the atoms, `δ_e = n_e - N₀`, diagonal in the number
basis. Source: arXiv:1503.02312, lines 1776–1784 (`δ` represents the electric field) and
1809–1811 ("local scattering processes are responsible to the electric Hamiltonian"). -/
noncomputable def electricEnergy (N₀ : ℕ) : Module.End ℂ (Fock E) :=
  diagEnd fun n ↦ ∑ e, ((excess N₀ n e : ℤ) : ℂ) ^ 2

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- **The electric energy of the atoms is `Σ_e E_e²` of the flux basis**, read on the atoms
(no truncation at zero atoms occurs for a diagonal operator). Source: arXiv:1503.02312,
lines 1776–1793. -/
theorem fluxPullback_electricEnergy (N₀ : ℕ) :
    fluxPullback N₀ (diagEnd fun l : E → ℤ ↦ ∑ e, ((l e : ℤ) : ℂ) ^ 2) = electricEnergy N₀ :=
  fluxPullback_diagEnd N₀ _

variable (E) in
/-- The electric energy on the sector of `N` atoms: the compression of
`LGT.PenaltyPlaquette.electricEnergy`. -/
noncomputable def electricSector (N N₀ : ℕ) : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (electricEnergy N₀)

omit [Fintype V] [DecidableEq V] in
/-- The electric energy on the sector, as a real weight. -/
theorem electricSector_apply (N N₀ : ℕ) (x : EuclideanSpace ℂ (sector E N)) (c : sector E N) :
    electricSector E N N₀ x c =
      ((∑ e, (((c : E → ℕ) e : ℝ) - N₀) ^ 2 : ℝ) : ℂ) * x c := by
  rw [electricSector, electricEnergy, compress_diagEnd_apply]
  simp [excess]

omit [Fintype V] [DecidableEq V] in
/-- The electric energy on the sector is symmetric. -/
theorem isSymmetric_electricSector (N N₀ : ℕ) : (electricSector E N N₀).IsSymmetric :=
  isSymmetric_compress_diagEnd fun c _ ↦ by simp [map_sum]

variable (Λ : Lattice V E)

omit [Fintype V] in
/-- **A diagonal operator maps the gauge-invariant subspace of the sector into itself**: it
commutes with the Gauss generators, which are diagonal. -/
theorem compress_diagEnd_mem_gaugeInvariant (d : V → ℤ) (N : ℕ) (f : (E → ℕ) → ℂ)
    {x : EuclideanSpace ℂ (sector E N)} (hx : x ∈ gaugeSector Λ d N) :
    compress (sector E N) (diagEnd f) x ∈ gaugeSector Λ d N := by
  rw [mem_gaugeInvariant] at hx ⊢
  intro v
  have h := hx v
  rw [gaussSector_eq] at h ⊢
  rw [compress_diagEnd_comm, h, map_zero]

/-- **The electric energy on the gauge-invariant subspace** of the sector of `N` atoms. -/
noncomputable def electricOn (d : V → ℤ) (N N₀ : ℕ) :
    Module.End ℂ (gaugeSector Λ d N) :=
  (electricSector E N N₀).restrict fun _ hx ↦ compress_diagEnd_mem_gaugeInvariant Λ d N _ hx

omit [Fintype V] in
/-- The electric energy on the gauge-invariant subspace is symmetric. -/
theorem isSymmetric_electricOn (d : V → ℤ) (N N₀ : ℕ) : (electricOn Λ d N N₀).IsSymmetric :=
  (isSymmetric_electricSector N N₀).restrict_invariant _

end Electric

/-! ### The window `|δ_e| ≤ δ` -/

section Window

variable (E) in
open scoped Classical in
/-- **The coordinate projection `W_δ` onto the occupations within `δ` of `N₀`** on the sector of
`N` atoms, the compression of a diagonal operator. -/
noncomputable def windowSector (N N₀ : ℕ) (δ : ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (diagEnd fun n ↦ if IsNear N₀ δ n then 1 else 0)

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
/-- `W_δ` keeps the coordinates within `δ` of `N₀` and removes the others. -/
theorem windowSector_apply (N N₀ : ℕ) (δ : ℝ) (x : EuclideanSpace ℂ (sector E N))
    (c : sector E N) :
    windowSector E N N₀ δ x c = if IsNear N₀ δ (c : E → ℕ) then x c else 0 := by
  rw [windowSector, compress_diagEnd_apply]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- `W_δ` takes values in the vectors supported within `δ` of `N₀`. -/
theorem windowSector_mem_nearSubspace (N N₀ : ℕ) (δ : ℝ) (x : EuclideanSpace ℂ (sector E N)) :
    windowSector E N N₀ δ x ∈ nearSubspace E N N₀ δ := fun c hc ↦ by
  simp only [windowSector_apply, hc, ↓reduceIte]

variable (Λ : Lattice V E)

/-- **The gauge-invariant vectors supported within `δ` of `N₀`**, a subspace of the
gauge-invariant subspace of the sector of `N` atoms: the range of `W_δ` on it. -/
noncomputable def nearGauge (d : V → ℤ) (N N₀ : ℕ) (δ : ℝ) :
    Submodule ℂ (gaugeSector Λ d N) :=
  (nearSubspace E N N₀ δ).comap (gaugeSector Λ d N).subtype

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Off the window the electric energy is at least `δ²`. -/
theorem sq_le_sum_sq_of_not_isNear {N₀ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {n : E → ℕ}
    (hn : ¬ IsNear N₀ δ n) : δ ^ 2 ≤ ∑ e, ((n e : ℝ) - N₀) ^ 2 := by
  obtain ⟨e, he⟩ := not_forall.mp hn
  have h : δ ^ 2 < ((n e : ℝ) - N₀) ^ 2 := by
    rw [← sq_abs ((n e : ℝ) - N₀)]
    exact pow_lt_pow_left₀ (lt_of_not_ge he) hδ two_ne_zero
  exact h.le.trans (Finset.single_le_sum (f := fun e ↦ ((n e : ℝ) - N₀) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e))

omit [Fintype V] in
/-- **The electric energy confines to the window**: for a gauge-invariant `x`,
`δ² ‖x - P x‖² ≤ ⟨x, Σ_e δ_e² x⟩`, with `P` the orthogonal projection onto the gauge-invariant
vectors supported within `δ` of `N₀`. -/
theorem sq_mul_norm_sub_starProjection_nearGauge_le (d : V → ℤ) (N N₀ : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : gaugeSector Λ d N) :
    δ ^ 2 * ‖x - (nearGauge Λ d N N₀ δ).starProjection x‖ ^ 2 ≤
      RCLike.re ⟪x, electricOn Λ d N N₀ x⟫_ℂ := by
  classical
  set y := windowSector E N N₀ δ (x : EuclideanSpace ℂ (sector E N))
  have hyK : y ∈ gaugeSector Λ d N :=
    compress_diagEnd_mem_gaugeInvariant Λ d N _ x.property
  have hyU : (⟨y, hyK⟩ : gaugeSector Λ d N) ∈ nearGauge Λ d N N₀ δ :=
    windowSector_mem_nearSubspace N N₀ δ _
  have hmin : ‖x - (nearGauge Λ d N N₀ δ).starProjection x‖ ≤
      ‖(x : EuclideanSpace ℂ (sector E N)) - y‖ := by
    rw [starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨⟨y, hyK⟩, hyU⟩ : nearGauge Λ d N N₀ δ)
  have hcoord : δ ^ 2 * ‖(x : EuclideanSpace ℂ (sector E N)) - y‖ ^ 2 ≤
      RCLike.re ⟪(x : EuclideanSpace ℂ (sector E N)), electricSector E N N₀ x⟫_ℂ := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    set w := ∑ e, (((c : E → ℕ) e : ℝ) - N₀) ^ 2
    have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hre : RCLike.re ⟪(x : EuclideanSpace ℂ (sector E N)) c,
        electricSector E N N₀ x c⟫_ℂ = w * ‖(x : EuclideanSpace ℂ (sector E N)) c‖ ^ 2 := by
      rw [electricSector_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
      simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      rfl
    rw [hre, PiLp.sub_apply, windowSector_apply]
    split_ifs with hc
    · exact (by simp : _ = (0 : ℝ)).trans_le (mul_nonneg hw (sq_nonneg _))
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (sq_le_sum_sq_of_not_isNear hδ hc) (sq_nonneg _)
  calc δ ^ 2 * ‖x - (nearGauge Λ d N N₀ δ).starProjection x‖ ^ 2
      ≤ δ ^ 2 * ‖(x : EuclideanSpace ℂ (sector E N)) - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmin 2) (sq_nonneg _)
    _ ≤ _ := hcoord

end Window

/-! ### The effective Hamiltonians with the electric energy -/

section Effective

variable {Λ : Lattice V E} {κ : Type*} [Fintype κ] (h : HopFamily Λ κ) (d : V → ℤ)

/-- **The effective Hamiltonian of the atoms with the electric energy**:
`-(2λ)⁻¹ P V² P + g Σ_e δ_e²` on the gauge-invariant subspace of the sector of `N` atoms, for the
hops `V` of amplitudes `t_k / N₀`. Source: arXiv:1503.02312, lines 1749–1760, 1809–1811 and
1815–1834. -/
noncomputable def atomicEffective (N N₀ : ℕ) (l g : ℝ) : Module.End ℂ (gaugeSector Λ d N) :=
  (h.scale (N₀ : ℝ)⁻¹).secondOrder d N l + (g : ℂ) • electricOn Λ d N N₀

/-- **The effective Hamiltonian of the quantum rotor with the electric energy**:
`-(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²` on the gauge-invariant subspace of the sector of `N` atoms,
`V_rot = Σ_k t_k U_{p k} U_{q k}†`: the compact-QED Hamiltonian, plaquette and electric terms, in
the variables of the atoms. Source: arXiv:1503.02312, lines 1786–1793, 1809–1811 and
1815–1834. -/
noncomputable def rotorEffective (N N₀ : ℕ) (l g : ℝ) : Module.End ℂ (gaugeSector Λ d N) :=
  h.rotorSecondOrder d N N₀ l + (g : ℂ) • electricOn Λ d N N₀

/-- The effective Hamiltonian of the atoms is symmetric. -/
theorem isSymmetric_atomicEffective (N N₀ : ℕ) (l g : ℝ) :
    (atomicEffective h d N N₀ l g).IsSymmetric :=
  ((h.scale (N₀ : ℝ)⁻¹).isSymmetric_secondOrder d N l).add
    ((isSymmetric_electricOn Λ d N N₀).smul (Complex.conj_ofReal g))

/-- The effective Hamiltonian of the rotor is symmetric. -/
theorem isSymmetric_rotorEffective (N N₀ : ℕ) (l g : ℝ) :
    (rotorEffective h d N N₀ l g).IsSymmetric :=
  (Feshbach.isSymmetric_effectiveOn_smul_one (h.isSymmetric_rotorHops N N₀)
    (by rw [map_inv₀, Complex.conj_ofReal])).add
    ((isSymmetric_electricOn Λ d N N₀).smul (Complex.conj_ofReal g))

variable {N N₀ : ℕ} {l : ℝ} (hl : 0 < l) (g : ℝ)
include hl

/-- **The two effective Hamiltonians agree up to `η(δ) / (2λ)` on the window**: on gauge-invariant
vectors supported within `δ` of `N₀`. The electric energies cancel. -/
theorem norm_rotorEffective_sub_atomicEffective_le (hN₀ : 0 < N₀) {δ : ℝ} (hδ : 0 ≤ δ)
    {φ : gaugeSector Λ d N} (hφ : φ ∈ nearGauge Λ d N N₀ δ) :
    ‖(rotorEffective h d N N₀ l g - atomicEffective h d N N₀ l g) φ‖ ≤
      h.rotorDefect N₀ δ / (2 * l) * ‖φ‖ := by
  rw [rotorEffective, atomicEffective, add_sub_add_right_eq_sub, LinearMap.sub_apply,
    norm_sub_rev]
  exact norm_secondOrder_sub_rotorSecondOrder_le h d hN₀ hδ hl hφ

/-- **Both second-order terms are bounded uniformly in `N₀`**: on the sector of `N + 1 ≤ C N₀`
atoms, `-(2λ)⁻¹ P V² P` and `-(2λ)⁻¹ P V_rot² P` have norm at most
`s = |t|² (C² + 4) / (8λ)`, with `|t| = Σ_k |t_k|`. -/
theorem norm_secondOrder_le {C : ℝ} (hN : (N + 1 : ℝ) ≤ C * N₀) (φ : gaugeSector Λ d N) :
    ‖(atomicEffective h d N N₀ l g - (g : ℂ) • electricOn Λ d N N₀) φ‖ ≤
        h.weight ^ 2 * (C ^ 2 + 4) / (8 * l) * ‖φ‖ ∧
      ‖(rotorEffective h d N N₀ l g - (g : ℂ) • electricOn Λ d N N₀) φ‖ ≤
        h.weight ^ 2 * (C ^ 2 + 4) / (8 * l) * ‖φ‖ := by
  have hw := h.weight_nonneg
  have key : ∀ (W : Module.End ℂ (EuclideanSpace ℂ (sector E N))) (v : ℝ), 0 ≤ v →
      (∀ x, ‖W x‖ ≤ v * ‖x‖) → 4 * v ^ 2 ≤ h.weight ^ 2 * (C ^ 2 + 4) →
      ‖Feshbach.effectiveOn (gaugeSector Λ d N) W (((l * 2 : ℝ) : ℂ)⁻¹ • 1) φ‖ ≤
        h.weight ^ 2 * (C ^ 2 + 4) / (8 * l) * ‖φ‖ := by
    intro W v hv0 hv hvs
    refine (Feshbach.norm_effectiveOn_smul_one_le hv0 hv _ φ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hvs hl.le]
  constructor
  · rw [atomicEffective, add_sub_cancel_right]
    have hv := h.weight_scale_inv_le N hN
    exact key _ _ (((h.scale _).bound_nonneg N).trans hv)
      ((h.scale (N₀ : ℝ)⁻¹).norm_hops_le_of_le N hv) (by linarith [sq_nonneg h.weight])
  · rw [rotorEffective, add_sub_cancel_right]
    have := mul_nonneg (sq_nonneg h.weight) (sq_nonneg C)
    exact key _ _ hw (h.norm_rotorHops_le N N₀) (by linarith)

/-! ### The spectra in both directions -/

/-- **The truncated atomic and rotor theories have the same spectrum up to `O(δ / N₀)`**, in both
directions and with multiplicity. Compress the effective Hamiltonians with the electric energy,
`H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` and `H_rot = -(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²`, to the
gauge-invariant vectors supported within `δ` of `N₀` at every link (the compression of `H_rot` is
compact QED with the electric field truncated to `|δ_e| ≤ δ`, in the variables of the atoms).
Sorting the eigenvalues of both compressions decreasingly, the `i`-th ones differ by at most
`|t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) / (2λ)`, `ε` the rotor error, for every `g`. Source:
arXiv:1503.02312, lines 1786–1793 (the quantum-rotor approximation for `δ` small compared with
`N₀`), 1809–1811 and 1815–1834. -/
theorem abs_eigenvalues_compressOn_rotorEffective_sub_le (hN₀ : 0 < N₀) {δ : ℝ} (hδ : 0 ≤ δ)
    {n : ℕ} (hn : Module.finrank ℂ (nearGauge Λ d N N₀ δ) = n) (i : Fin n) :
    |(isSymmetric_compressOn (U := nearGauge Λ d N N₀ δ)
          (isSymmetric_atomicEffective h d N N₀ l g)).eigenvalues hn i -
        (isSymmetric_compressOn (U := nearGauge Λ d N N₀ δ)
          (isSymmetric_rotorEffective h d N N₀ l g)).eigenvalues hn i| ≤
      h.rotorDefect N₀ δ / (2 * l) := by
  refine abs_eigenvalues_sub_le _ _ hn (fun y ↦ ?_) i
  have h1 := norm_rotorEffective_sub_atomicEffective_le h d hl g hN₀ hδ y.property
  rw [norm_coe] at h1
  exact (norm_compressOn_sub_le (atomicEffective h d N N₀ l g) (rotorEffective h d N N₀ l g)
    y).trans h1

/-- **The atomic and rotor effective theories with the electric energy have the same low
spectrum**, in both directions and with multiplicity. On the gauge-invariant subspace of the
sector of `N` atoms with `N + 1 ≤ C N₀`, let `H_at = -(2λ)⁻¹ P V² P + g Σ_e δ_e²` (hops of
amplitudes `t_k / N₀`) and `H_rot = -(2λ)⁻¹ P V_rot² P + g Σ_e δ_e²` (rotor hops of amplitudes
`t_k`, the compact-QED Hamiltonian in the variables of the atoms), with `g > 0`. Sorting the
eigenvalues decreasingly, for every `δ > 0`,
`|λ_i(H_at) - λ_i(H_rot)| ≤ η(δ) / (2λ) + 4 s √((max (λ_i(H_at), λ_i(H_rot)) + s) / (g δ²))`,
with `η(δ) = |t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1))`, `ε` the rotor error, and
`s = |t|² (C² + 4) / (8λ)`. The first term is the rotor approximation on the window
`|δ_e| ≤ δ`; the second is the weight that the electric energy leaves outside it. For
eigenvalues at most `E`, `δ ~ √N₀` makes both of order `N₀^{-1/2}`. Source: arXiv:1503.02312,
lines 1786–1793 ("the expectation value, as well as the uncertainty of `δ` are much smaller
than `N₀`"), 1809–1811 (the electric energy), 1815–1834 and 1858–1860. -/
theorem abs_eigenvalues_atomicEffective_sub_rotorEffective_le (hN₀ : 0 < N₀) {C : ℝ}
    (hN : (N + 1 : ℝ) ≤ C * N₀) (hg : 0 < g) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : Module.finrank ℂ (gaugeSector Λ d N) = n) (i : Fin n) :
    |(isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hn i -
        (isSymmetric_rotorEffective h d N N₀ l g).eigenvalues hn i| ≤
      h.rotorDefect N₀ δ / (2 * l) + 4 * (h.weight ^ 2 * (C ^ 2 + 4) / (8 * l)) *
          √((max ((isSymmetric_atomicEffective h d N N₀ l g).eigenvalues hn i)
              ((isSymmetric_rotorEffective h d N N₀ l g).eigenvalues hn i) +
            h.weight ^ 2 * (C ^ 2 + 4) / (8 * l)) / (g * δ ^ 2)) :=
  abs_eigenvalues_sub_le_of_tail (nearGauge Λ d N N₀ δ) _ _ hn
    (div_nonneg (h.rotorDefect_nonneg N₀ hδ.le) (by positivity)) (by positivity) hg (by positivity)
    (fun _ hy ↦ norm_rotorEffective_sub_atomicEffective_le h d hl g hN₀ hδ.le hy)
    (fun φ ↦ (norm_secondOrder_le h d hl g hN φ).1)
    (fun φ ↦ (norm_secondOrder_le h d hl g hN φ).2)
    (sq_mul_norm_sub_starProjection_nearGauge_le Λ d N N₀ hδ.le) i

end Effective

end PenaltyPlaquette

end LGT
