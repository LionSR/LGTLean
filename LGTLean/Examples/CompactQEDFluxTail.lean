/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimit
import LGTLean.Reduction.FluxTailDynamics

/-!
# Compact QED: exponential flux tails, uniformly in the lattice and at weak coupling

The Kogut–Susskind Hamiltonian of compact QED on an arbitrary finite lattice,
`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)` (`LGT.ZNLimit.hamiltonianKS`), acts on the
square-summable functions of the integer fluxes `l : E → ℤ`, with no truncation, by

`(H ψ)(l) = (g²/2) (Σ_e l_e²) ψ(l) - (1/(2g²)) Σ_p (ψ(l + w_p) + ψ(l - w_p))`

(`LGT.CompactQED.hamiltonianKS_apply`), `w_p` the flow of the loop `p`. Let `W` be a low-energy
window: a subspace of `ℓ²` on which `H - E₀` acts with norm at most `ω`, `E₀` a lower bound of the
energy, for example the span of orthonormal eigenvectors of energy in `[E₀, E₀ + ω]`
(`LGT.FluxTail.isWindow_span`). For a link `e` in at most `n` plaquettes and
`ω ≤ g² Λ₀² / 4`, every `ψ ∈ W` satisfies

`Σ_{|l_e| ≥ 2Λ₀} |ψ(l)|² ≤ 8 exp(-4 Λ₀ arsinh(g² Λ₀ / (4 √(2n)))) ‖ψ‖²`

(`LGT.CompactQED.tsum_flux_tail_le`). The bound does not see the size of the lattice. With
`Λ = 2Λ₀`, the amplitude outside `|l_e| < Λ` is at most
`2√2 exp(-Λ arsinh(g² Λ / (8 √(2n))))`: Gaussian, `exp(-c g² Λ²)`, for `g² Λ ≲ 1`, and factorial,
`exp(-Λ log(c g² Λ))`, beyond. A cutoff `Λ = O(g⁻¹ √log(1/ε) + log(1/ε))` therefore suffices for
an error `ε` on every link, also at weak coupling.

The Hamiltonian truncated to `|l_e| < 2Λ₀` on every link reproduces the evolution of a low-energy
state for all times `t` up to `(1 + |P| |t| / g²) √(8 |E|)` times the amplitude bound of one link
(`LGT.CompactQED.norm_evolution_sub_truncated_le`); so `Λ` grows only logarithmically in the time
and in the size of the lattice.

Source of the Hamiltonian: arXiv:1503.02312, `eq:abKS` (line 726).

## Main definitions

* `LGT.CompactQED.hopData` — the Hamiltonian as a diagonal operator plus shifts.

## Main results

* `LGT.CompactQED.hamiltonianKS_apply` — the action on functions of the flux.
* `LGT.CompactQED.isFluxCoordinate` — the flux of a link is a flux coordinate.
* `LGT.CompactQED.tsum_flux_tail_le` — **the exponential flux tail**.
* `LGT.CompactQED.norm_evolution_sub_truncated_le` — **the flux truncation of the dynamics**: the
  error grows at most linearly in time.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open AbelianFlux FluxTail ZNLimit

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ)

/-- **Compact QED in the flux basis**: the electric energy `(g²/2) Σ_e l_e²` and, for every
plaquette, the shift of the fluxes by the flow of its loop with coefficient `-1/(2g²)`. -/
def hopData : HopData (E → ℤ) P where
  diag l := g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
  perm p := Equiv.addRight (plaq p).2.flow
  coeff _ _ := ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)
  bound _ := (g ^ 2)⁻¹ / 2
  norm_coeff_le _ _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

theorem raise_apply {X : Type*} [AddCommGroup X] (w : X) (y : X →₀ ℂ) (l : X) :
    raise w y l = y (l - w) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single x a =>
    rw [raise_single, Finsupp.single_apply, Finsupp.single_apply]
    simp only [sub_eq_iff_eq_add]

theorem lower_apply {X : Type*} [AddCommGroup X] (w : X) (y : X →₀ ℂ) (l : X) :
    lower w y l = y (l + w) := by
  rw [← AbelianFlux.raise_neg, raise_apply, sub_neg_eq_add]

/-- **The Hamiltonian on functions of the flux.** On the finitely supported functions, the
Kogut–Susskind Hamiltonian of the library is the operator of `LGT.CompactQED.hopData`. -/
theorem hamiltonianKS_apply (y : (E → ℤ) →₀ ℂ) (l : E → ℤ) :
    hamiltonianKS Λ plaq g y l = (hopData Λ plaq g).act y l := by
  rw [hamiltonianKS_eq, HopData.act]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, diagEnd_apply, raise_apply, lower_apply,
    hopData, smul_eq_mul, Equiv.coe_addRight, Equiv.addRight_symm, Complex.conj_ofReal]
  congr 1
  · push_cast
    ring
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [← sub_eq_add_neg]; ring

/-- The quadratic form of a finitely supported state is `Re ⟨y, H y⟩`. -/
theorem form_eq (y : (E → ℤ) →₀ ℂ) :
    (hopData Λ plaq g).form y = (∑ l ∈ y.support, conj (y l) * hamiltonianKS Λ plaq g y l).re := by
  have hy : ∀ z : (E → ℤ) →₀ ℂ, Memℓp (z : (E → ℤ) → ℂ) 2 := fun z ↦
    memℓp_two_iff.2 (summable_of_ne_finset_zero (s := z.support) fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.1 hx])
  have h := hy (hamiltonianKS Λ plaq g y)
  rw [show ⇑(hamiltonianKS Λ plaq g y) = (hopData Λ plaq g).act y from
    funext (hamiltonianKS_apply Λ plaq g y)] at h
  rw [form_eq_re_tsum _ (hy y) h, tsum_eq_sum (s := y.support) fun l hl ↦ by
    simp [Finsupp.notMem_support_iff.1 hl]]
  simp only [hamiltonianKS_apply]

variable {Λ plaq g}

open Finset Filter in
omit [Fintype V] [DecidableEq V] [Fintype P] in
/-- The electric energy tends to infinity: there are finitely many fluxes below every energy. -/
theorem tendsto_diag_cofinite (hg : g ≠ 0) :
    Tendsto (hopData Λ plaq g).diag cofinite atTop := by
  have hg2 : 0 < g ^ 2 := by positivity
  refine tendsto_atTop.2 fun C ↦ ?_
  rw [eventually_cofinite]
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * C / g ^ 2 + 1)
  refine (Set.Finite.pi' fun _ : E ↦ Set.finite_Icc (-(m : ℤ)) m).subset fun l hl e ↦ ?_
  have h1 : g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 < C := not_le.1 hl
  have h2 : (l e : ℝ) ^ 2 ≤ ∑ e, (l e : ℝ) ^ 2 :=
    single_le_sum (f := fun e ↦ (l e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ e)
  have h3 : (l e : ℝ) ^ 2 < m := by
    have h4 : (l e : ℝ) ^ 2 < 2 * C / g ^ 2 := by
      rw [lt_div_iff₀ hg2]
      nlinarith [mul_le_mul_of_nonneg_left h2 hg2.le]
    linarith
  have h5 : (l e) ^ 2 < (m : ℤ) := by exact_mod_cast h3
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (l e), sq_nonneg (l e - 1), sq_nonneg (l e + 1)]

/-- A lower bound of the energy of the finitely supported states. -/
theorem isLowerBound_iff {E₀ : ℝ} : (hopData Λ plaq g).IsLowerBound E₀ ↔
    ∀ y : (E → ℤ) →₀ ℂ, E₀ * ∑ l ∈ y.support, ‖y l‖ ^ 2 ≤
      (∑ l ∈ y.support, conj (y l) * hamiltonianKS Λ plaq g y l).re := by
  refine forall_congr' fun y ↦ ?_
  rw [form_eq, tsum_eq_sum (s := y.support) fun l hl ↦ by simp [Finsupp.notMem_support_iff.1 hl]]

omit [Fintype V] [DecidableEq V] in
/-- **The flux of a link is a flux coordinate**, with `v = n / (2g²)` for a link in at most `n`
plaquettes, each passing it at most once. -/
theorem isFluxCoordinate (e : E) (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) :
    IsFluxCoordinate (hopData Λ plaq g) (fun l ↦ l e) (g ^ 2) (n / (2 * g ^ 2)) where
  exists_shift j := by
    refine ⟨Equiv.addRight (Pi.single e j), fun p l ↦ ?_, fun _ _ ↦ rfl, fun l ↦ ?_⟩
    · simp only [hopData, Equiv.coe_addRight]
      abel
    · have hsum : ∑ e', (((l e' + (Pi.single e j : E → ℤ) e' : ℤ) : ℝ) ^ 2 - (l e' : ℝ) ^ 2) =
          ((l e : ℝ) + j) ^ 2 - (l e : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ he'
          simp [Pi.single_eq_of_ne he']
        · simp
      rw [Finset.sum_sub_distrib] at hsum
      simp only [hopData, Equiv.coe_addRight, Pi.add_apply]
      linear_combination g ^ 2 / 2 * hsum
  abs_sub_le p l := by
    simp only [hopData, Equiv.coe_addRight, Pi.add_apply]
    rw [sub_add_cancel_left, abs_neg]
    exact hflow p
  exists_sum_le := by
    refine ⟨Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0, fun p hp l ↦ ?_, ?_⟩
    · simpa [hopData] using hp
    · simp only [hopData, Finset.sum_const, nsmul_eq_mul]
      have h : ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) ≤ n := by
        exact_mod_cast hn
      calc _ ≤ (n : ℝ) * ((g ^ 2)⁻¹ / 2) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

private theorem rate_eq {g : ℝ} (hg : g ≠ 0) (n Λ₀ : ℕ) :
    √(g ^ 2 / (n / (2 * g ^ 2))) * Λ₀ / 8 = g ^ 2 * Λ₀ / (4 * √(2 * n)) := by
  have h : √(g ^ 2 / (n / (2 * g ^ 2))) = 2 * g ^ 2 / √(2 * n) := by
    rw [show g ^ 2 / (n / (2 * g ^ 2)) = (2 * g ^ 2) ^ 2 / (2 * n) by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [h]
  ring

omit [Fintype V] [DecidableEq V] in
/-- **Exponential flux tails of the low-energy states of compact QED**, on an arbitrary finite
lattice and with no truncation. Let the link `e` lie in at most `n` of the plaquettes, each
passing at most once, let `E₀` be a lower bound of the energy and `W` a window of width
`ω ≤ g² Λ₀² / 4` above it. Then every `ψ ∈ W` has
`Σ_{|l_e| ≥ 2Λ₀} |ψ(l)|² ≤ 8 exp(-4 Λ₀ arsinh(g² Λ₀ / (4 √(2n)))) ‖ψ‖²`. -/
theorem tsum_flux_tail_le (hg : g ≠ 0) {E₀ ω : ℝ} (hE : (hopData Λ plaq g).IsLowerBound E₀)
    {W : Submodule ℂ ℓ²(E → ℤ, ℂ)} (hW : (hopData Λ plaq g).IsWindow W E₀ ω) (e : E)
    (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1) {n : ℕ} (hn0 : 0 < n)
    (hn : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀)
    (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4) {ψ : ℓ²(E → ℤ, ℂ)} (hψ : ψ ∈ W) :
    ∑' l, {l : E → ℤ | 2 * (Λ₀ : ℤ) ≤ |l e|}.indicator (fun l ↦ ‖ψ l‖ ^ 2) l ≤
      8 * Real.exp (-(4 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))))) * ‖ψ‖ ^ 2 := by
  rw [← rate_eq hg]
  exact (isFluxCoordinate e hflow hn).tsum_tail_le (by positivity) (by positivity) hE hW hΛ₀ hω hψ

omit [Fintype V] [DecidableEq V] in
/-- **Flux truncation of the dynamics of compact QED.** Let `ψ_j` be orthonormal eigenvectors of
the untruncated Hamiltonian with energies `ε_j ∈ [E₀, E₀ + ω]`, `E₀` a lower bound of the energy,
and let `u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let `H_Λ` be the Hamiltonian truncated to fluxes
`|l_e| < 2Λ₀` on every link, `ω ≤ g² Λ₀² / 4`. Then, for all times,

`‖u(t) - e^{-i t H_Λ} 1_Λ u(0)‖ ≤
  (1 + |P| |t| / g²) √(8 |E|) exp(-2Λ₀ arsinh(g² Λ₀ / (4 √(2n)))) ‖u(0)‖`. -/
theorem norm_evolution_sub_truncated_le (hg : g ≠ 0) {E₀ ω : ℝ}
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn0 : 0 < n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω0 : 0 ≤ ω) (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4) {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²(E → ℤ, ℂ)} (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ i l, (hopData Λ plaq g).act (ψ i) l = ε i * ψ i l) (h0 : ∀ i, E₀ ≤ ε i)
    (h1 : ∀ i, ε i ≤ E₀ + ω) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ l ∈ box (fun (e : E) (l : E → ℤ) ↦ l e) Λ₀, |(hopData Λ plaq g).diag l| ≤ C)
    (c : ι → ℂ) (t : ℝ) :
    ‖evolution ψ ε c t - NormedSpace.exp ((-t : ℂ) •
        (Complex.I • truncated (hopData Λ plaq g) (box (fun e l ↦ l e) Λ₀) hC hB))
          (cut (box (fun e l ↦ l e) Λ₀) (evolution ψ ε c 0))‖ ≤
      (1 + Fintype.card P * |t| / g ^ 2) * (√(8 * Fintype.card E) *
        Real.exp (-(2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))))) *
          ‖evolution ψ ε c 0‖) := by
  rw [← rate_eq hg]
  refine (FluxTail.norm_evolution_sub_truncated_le
    (fun e ↦ isFluxCoordinate e (fun p ↦ hflow p e) (hn e)) (by positivity) (by positivity) hE hΛ₀
    hω0 hω ho hε h0 h1 hC hB c t).trans (le_of_eq ?_)
  have hb : 2 * ∑ k, |(hopData Λ plaq g).bound k| = Fintype.card P / g ^ 2 := by
    simp only [hopData, abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hb, div_mul_eq_mul_div]

end CompactQED

end LGT
