/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDTrotter
import LGTLean.Reduction.UniformTrotter.TruncatedGates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Compact QED on a finite register: the error of a digital simulation, uniformly in the coupling

The digital simulation of the Kogut–Susskind Hamiltonian of pure `U(1)` gauge theory runs on links
with finitely many flux values, `|l_e| < M`. One step of length `τ` is the circuit

`S_M(τ) = (Π_e e^{-i τ g² l_e² / 4}) (Π_p e^{-i τ h_p^M}) (Π_e e^{-i τ g² l_e² / 4})`,

with `h_p^M = -(1/(2g²)) (U_p + U_p†)` on the truncated links of the plaquette `p`
(`LGT.UniformTrotter.truncStep`). The plaquette gates may stand in any order. The circuit acts on
the `(2M - 1)^{|E|}` configurations of the register, that is on `log₂(2M - 1)` qubits for each
link.

The file compares it with the exact dynamics of the *untruncated* theory. Let `u(t)` be the
evolution of a state of energy at most `ω` above the ground state, on any finite lattice with at
most `n` plaquettes at a link and `q` links in a plaquette, `n q τ ≤ 1`. For every `δ > 0` and
every register with

`M ≥ 6 √n / g² + 4 √ω / |g| + 1/g² + 3 log(1 + 4κ/δ) + 3`, `κ = 2 |P| √q t / g² + √|E|`,

the circuit of `r` steps, `t = r τ`, started from the part of `u(0)` in the register satisfies

`‖S_M(τ)^r 1_M u(0) - u(t)‖ ≤ ((nq/2) t τ² (ω + |E|/2 + (3 + max(1, g²)) q |P| / 2) + δ) ‖u(0)‖`

(`LGT.CompactQED.norm_circuit_sub_le_of_register`). For `g ≤ 1` the number of steps does not depend
on `g`, and the number of qubits for a link grows only as `log(1/g²)` and doubly logarithmically in
the accuracy. The bound takes in both errors of the simulation, of the time steps and of the
finite register; the initial state and the compilation of the gates are not part of it.

The Hamiltonian is that of arXiv:1503.02312, `eq:abKS`; for the digital simulation see
arXiv:1607.03656. The bounds are the library's own statements.

## Main results

* `LGT.CompactQED.norm_circuit_sub_le` — the error of the circuit in terms of the flux tails.
* `LGT.CompactQED.norm_circuit_sub_le_of_register` — **the error of the circuit on a register**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail UniformTrotter

/-- The evolution from the time `s` is the evolution of the coefficients at the time `s`. -/
theorem evolution_add {X ι : Type*} [Fintype ι] (ψ : ι → ℓ²(X, ℂ)) (ε : ι → ℝ) (c : ι → ℂ)
    (s t : ℝ) : evolution ψ ε c (s + t) =
      evolution ψ ε (fun j ↦ c j * Complex.exp (-Complex.I * ε j * s)) t := by
  rw [evolution, evolution]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc (c j), ← Complex.exp_add]
  congr 3
  push_cast
  ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem sum_cellEnergy :
    ∑ p, cellEnergy g (plaq p).2.flow = hoppingPart (hopData Λ plaq g) :=
  sum_plaquetteEnergy

omit [Fintype V] [DecidableEq V] in
/-- **The error of the digital simulation in terms of the flux tails.** With links truncated at
`|l_e| < 2Λ₀ + D + 1`, `ω ≤ g² Λ₀² / 4`, and the plaquette gates in the order of the list `l`, the
error is that of the time steps plus
`((2 |P| √q / g²) (rτ) (exp(sinh(1) n τ / g² - D) + η) + √|E| η) ‖u(0)‖`,
`η = 2√2 exp(-2Λ₀ arsinh(g² Λ₀ / (4 √(2n))))` the flux tail of a link. -/
theorem norm_circuit_sub_le (hg : g ≠ 0) {E₀ ω : ℝ}
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn1 : 1 ≤ n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq2 : 2 ≤ q) (hq : ∀ p, (plaq p).2.length ≤ q) (hω : 0 ≤ ω) {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²(E → ℤ, ℂ)} (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ i l, (hopData Λ plaq g).act (ψ i) l = ε i * ψ i l) (h0 : ∀ i, E₀ ≤ ε i)
    (h1 : ∀ i, ε i ≤ E₀ + ω) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1)
    {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hωΛ : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4) (D : ℕ) {l : List P} (hl : l.Nodup)
    (hl' : ∀ p, p ∈ l) {η : ℝ}
    (hη : η = 2 * √2 * Real.exp (-(2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))))))
    (r : ℕ) :
    ‖(truncStep (hopData Λ plaq g).diag g (fun p ↦ (plaq p).2.flow) l (2 * Λ₀ + D + 1) τ ^ r)
        (cut (register E (2 * Λ₀ + D + 1)) (evolution ψ ε c 0)) - evolution ψ ε c (r * τ)‖ ≤
      (n * q / 2 * (r * τ) * τ ^ 2 *
          (ω + Fintype.card E / 2 + (3 + max 1 (g ^ 2)) * q * Fintype.card P / 2) +
        (2 * Fintype.card P * √q / g ^ 2 * (r * τ) *
          (Real.exp (Real.sinh 1 * (n * τ / g ^ 2) - D) + η) + √(Fintype.card E) * η)) *
          ‖evolution ψ ε c 0‖ := by
  set M := 2 * Λ₀ + D + 1 with hM
  set ν := ‖evolution ψ ε c 0‖ with hν
  set S := truncStep (hopData Λ plaq g).diag g (fun p ↦ (plaq p).2.flow) l M τ with hS
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hν0 : 0 ≤ ν := norm_nonneg _
  have hw := PureFlux.isSparse_flow hflow hn hq
  -- the flux tails along the evolution
  have htail : ∀ t e, ‖cut {x | ((2 * Λ₀ : ℕ) : ℤ) ≤ |x e|} (evolution ψ ε c t)‖ ≤ η * ν :=
    fun t e ↦ by
      have h := tsum_flux_tail_le hg hE (isWindow_span _ ho hε h0 h1 hω) e (fun p ↦ hflow p e)
        (by omega) (hn e) hΛ₀ hωΛ (evolution_mem_span ψ ε c t)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [norm_cut_sq]
      push_cast
      refine h.trans (le_of_eq ?_)
      rw [norm_evolution ho, hη, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        ← Real.exp_natCast_mul]
      congr 2
      · norm_num
      · congr 1
        push_cast
        ring
  -- one step along the evolution
  set δ₁ := n * q / 2 * τ * τ ^ 2 *
    (ω + Fintype.card E / 2 + (3 + max 1 (g ^ 2)) * q * Fintype.card P / 2) * ν with hδ₁
  set δ₂ := Fintype.card P * (2 * (g ^ 2)⁻¹ *
    (√q * (Real.exp (Real.sinh 1 * (n * τ / g ^ 2) - D) * ν + η * ν)) * τ) with hδ₂
  have hstep : ∀ k : ℕ, ‖S (evolution ψ ε c (k * τ)) - evolution ψ ε c ((k + 1 : ℕ) * τ)‖ ≤
      δ₂ + δ₁ := fun k ↦ by
    have h2 := norm_truncStep_sub_le (hopData Λ plaq g).diag (g := g) hw hτ
      (η := η * ν) (by positivity) (a := 2 * Λ₀) (D := D) (φ := evolution ψ ε c (k * τ))
      (htail _) hl hl'
    rw [sum_cellEnergy, norm_evolution ho] at h2
    have h3 := norm_trotter_evolution_sub_le hg hE hflow hn1 hn hq2 hq hω ho hε h1
      (fun j ↦ c j * Complex.exp (-Complex.I * ε j * (k * τ : ℝ))) hτ hτ1 1
    rw [← evolution_add, ← evolution_add, add_zero, pow_one, norm_evolution ho] at h3
    have h4 : (k : ℝ) * τ + ((1 : ℕ) : ℝ) * τ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    rw [h4] at h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (strangStep (hopData Λ plaq g).diag
      (hoppingPart (hopData Λ plaq g)) τ (evolution ψ ε c (k * τ))) _).trans (add_le_add h2 ?_)
    refine h3.trans (le_of_eq ?_)
    rw [hδ₁, Nat.cast_one, one_mul]
  have hiter := norm_pow_sub_le_of_step (U := S) (fun χ ↦ (norm_truncStep_apply _ _ _ _ χ).le)
    (y := fun k ↦ evolution ψ ε c (k * τ)) hstep r
  simp only [Nat.cast_zero, zero_mul] at hiter
  -- the initial state
  have hSr : ∀ (r : ℕ) (χ : ℓ²(E → ℤ, ℂ)), ‖(S ^ r) χ‖ = ‖χ‖ := fun r χ ↦ by
    induction r generalizing χ with
    | zero => simp
    | succ r ih => rw [pow_succ, mul_apply_eq_comp, ih, hS, norm_truncStep_apply]
  have hinit : ‖cut (register E M)ᶜ (evolution ψ ε c 0)‖ ≤ √(Fintype.card E) * η * ν := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    refine (norm_sq_cut_le_sum (S := fun e ↦ {x | ((2 * Λ₀ : ℕ) : ℤ) ≤ |x e|}) (fun x hx ↦ ?_)
      _).trans ?_
    · obtain ⟨e, he⟩ : ∃ e, (M : ℤ) ≤ |x e| := by simpa [register, not_forall] using hx
      refine ⟨e, le_trans ?_ he⟩
      rw [hM]
      push_cast
      linarith [Int.natCast_nonneg D]
    · refine (Finset.sum_le_sum fun e _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (htail 0 e) 2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, mul_pow (√_),
        Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsplit : (S ^ r) (cut (register E M) (evolution ψ ε c 0)) - evolution ψ ε c (r * τ) =
      ((S ^ r) (evolution ψ ε c 0) - evolution ψ ε c (r * τ)) -
        (S ^ r) (cut (register E M)ᶜ (evolution ψ ε c 0)) := by
    rw [← sub_cut_apply, map_sub]
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [hSr]
  refine (add_le_add hiter hinit).trans (le_of_eq ?_)
  rw [hδ₁, hδ₂]
  ring

/-- `1/2 ≤ arsinh y` for `y ≥ 3/(4√2)`. -/
private theorem half_le_arsinh {y : ℝ} (hy : 3 / (4 * √2) ≤ y) : 1 / 2 ≤ Real.arsinh y := by
  have h2 : (0.53 : ℝ) ≤ 3 / (4 * √2) := by
    rw [le_div_iff₀ (by positivity)]
    have : √2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have he : Real.exp (1 / 2) ≤ 1.6488 := by
    have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h4 := Real.exp_one_lt_d9
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [h3]
    linarith
  have he' : (0.6 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
  linarith

/-- The choice of the flux cutoff `2Λ₀` and of the margin `D` for a given register. -/
private theorem exists_cutoff {g ω A s δ y : ℝ} {n M : ℕ} (hg : g ≠ 0) (hn1 : 1 ≤ n) (hω : 0 ≤ ω)
    (hA0 : 0 ≤ A) (hs : 0 ≤ s) (hδ : 0 < δ) (hy0 : 0 ≤ y) (hy : 2 * y ≤ 1)
    (hM : 6 * √n / g ^ 2 + 4 * √ω / |g| + 1 / g ^ 2 + 3 * Real.log (1 + 4 * (A + s) / δ) + 3 ≤ M) :
    ∃ Λ₀ D : ℕ, M = 2 * Λ₀ + D + 1 ∧ 0 < Λ₀ ∧ ω ≤ g ^ 2 * Λ₀ ^ 2 / 4 ∧
      A * (Real.exp (Real.sinh 1 * (y / g ^ 2) - D) +
          2 * √2 * Real.exp (-(2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n)))))) +
        s * (2 * √2 * Real.exp (-(2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n)))))) ≤ δ := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hga : 0 < |g| := abs_pos.2 hg
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set κ : ℝ := A + s with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set L : ℝ := Real.log (1 + 4 * κ / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [show 0 ≤ 4 * κ / δ by positivity])
  have hexpL : Real.exp (-L) * (1 + 4 * κ / δ) = 1 := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity), inv_mul_cancel₀ (by positivity)]
  -- the flux cutoff and the margin
  set a : ℝ := 3 * √n / g ^ 2 + 2 * √ω / |g| + L with ha
  have ha1 : 0 < 3 * √n / g ^ 2 := by positivity
  have ha2 : 0 ≤ 2 * √ω / |g| := by positivity
  have ha0 : 0 < a := by linarith
  set Λ₀ : ℕ := ⌈a⌉₊ with hΛ
  have hΛ₀ : 0 < Λ₀ := Nat.ceil_pos.2 ha0
  have hΛa : a ≤ Λ₀ := Nat.le_ceil a
  have hΛb : (Λ₀ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0.le
  have hM' : 2 * a + 1 / g ^ 2 + L + 3 ≤ M := by
    refine le_trans (le_of_eq ?_) hM
    rw [ha]
    ring
  have hg1 : 0 < 1 / g ^ 2 := by positivity
  obtain ⟨D, hD⟩ : ∃ D, M = 2 * Λ₀ + D + 1 := by
    have h2 : 2 * Λ₀ + 1 ≤ M := by
      have : ((2 * Λ₀ + 1 : ℕ) : ℝ) ≤ M := by
        push_cast
        linarith
      exact_mod_cast this
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le h2
    exact ⟨D, by omega⟩
  have hDr : 1 / g ^ 2 + L ≤ D := by
    have h2 : (M : ℝ) = 2 * Λ₀ + D + 1 := by exact_mod_cast hD
    linarith
  have hωΛ : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4 := by
    have h2 : 2 * √ω ≤ |g| * Λ₀ := by
      have h3 : 2 * √ω / |g| ≤ Λ₀ := by linarith
      rw [div_le_iff₀ hga] at h3
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hω, sq_abs] at h3
    linarith
  -- the flux tail
  set η : ℝ := 2 * √2 * Real.exp (-(2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))))) with hη
  have hηL : η ≤ 3 * Real.exp (-L) := by
    have h2 : 3 / (4 * √2) ≤ g ^ 2 * Λ₀ / (4 * √(2 * n)) := by
      have h3 : 3 * √n ≤ g ^ 2 * Λ₀ := by
        have h4 : 3 * √n / g ^ 2 ≤ Λ₀ := by linarith
        rw [div_le_iff₀ hg2] at h4
        linarith
      rw [Real.sqrt_mul zero_le_two, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_nonneg (2 : ℝ), mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg 2)]
    have h3 := half_le_arsinh h2
    have h4 : √2 ≤ 1.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
    have h5 : (Λ₀ : ℝ) ≤ 2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Λ₀]
    linarith
  -- the margin
  have hDL : Real.exp (Real.sinh 1 * (y / g ^ 2) - D) ≤ Real.exp (-L) := by
    refine Real.exp_le_exp.2 ?_
    have h2 : Real.sinh 1 ≤ 2 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_one_lt_d9, Real.exp_pos (-1)]
    have h4 : Real.sinh 1 * (y / g ^ 2) ≤ 1 / g ^ 2 := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hg2.le
      exact (mul_le_mul_of_nonneg_right h2 hy0).trans hy
    linarith
  refine ⟨Λ₀, D, hD, hΛ₀, hωΛ, ?_⟩
  have hexp0 := Real.exp_pos (-L)
  calc A * (Real.exp (Real.sinh 1 * (y / g ^ 2) - D) + η) + s * η
      ≤ A * (Real.exp (-L) + 3 * Real.exp (-L)) + s * (3 * Real.exp (-L)) := by
        gcongr
    _ ≤ 4 * κ * Real.exp (-L) := by
        rw [hκ]
        nlinarith [mul_nonneg hs hexp0.le]
    _ ≤ δ := by
        have h2 : δ * Real.exp (-L) + 4 * κ * Real.exp (-L) = δ := by
          have h3 : δ * (Real.exp (-L) * (1 + 4 * κ / δ)) = δ := by rw [hexpL, mul_one]
          field_simp at h3
          linarith
        nlinarith

omit [Fintype V] [DecidableEq V] in
/-- **The error of a digital simulation of compact QED on a finite register, uniformly in the
coupling.** Let `ψ_j` be orthonormal eigenvectors of the Kogut–Susskind Hamiltonian, with no
truncation of the fluxes, with energies `ε_j ∈ [E₀, E₀ + ω]`, `E₀` a lower bound of the energy, and
let `u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let every link lie in at most `n ≥ 1` plaquettes, each
passing it at most once, let the plaquettes have at most `q ≥ 2` links, and let `n q τ ≤ 1`. Let
the links of the register have the fluxes `|l_e| < M`, with

`M ≥ 6 √n / g² + 4 √ω / |g| + 1/g² + 3 log(1 + 4κ/δ) + 3`, `κ = 2 |P| √q (rτ) / g² + √|E|`.

Then the circuit of `r` steps, with the plaquette gates in the order of the list `l`, satisfies

`‖S_M(τ)^r 1_M u(0) - u(rτ)‖ ≤
  ((nq/2) (rτ) τ² (ω + |E|/2 + (3 + max(1, g²)) q |P| / 2) + δ) ‖u(0)‖`. -/
theorem norm_circuit_sub_le_of_register (hg : g ≠ 0) {E₀ ω : ℝ}
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn1 : 1 ≤ n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq2 : 2 ≤ q) (hq : ∀ p, (plaq p).2.length ≤ q) (hω : 0 ≤ ω) {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²(E → ℤ, ℂ)} (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ i l, (hopData Λ plaq g).act (ψ i) l = ε i * ψ i l) (h0 : ∀ i, E₀ ≤ ε i)
    (h1 : ∀ i, ε i ≤ E₀ + ω) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1) {l : List P}
    (hl : l.Nodup) (hl' : ∀ p, p ∈ l) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) {M : ℕ}
    (hM : 6 * √n / g ^ 2 + 4 * √ω / |g| + 1 / g ^ 2 + 3 * Real.log (1 + 4 *
      (2 * Fintype.card P * √q / g ^ 2 * (r * τ) + √(Fintype.card E)) / δ) + 3 ≤ M) :
    ‖(truncStep (hopData Λ plaq g).diag g (fun p ↦ (plaq p).2.flow) l M τ ^ r)
        (cut (register E M) (evolution ψ ε c 0)) - evolution ψ ε c (r * τ)‖ ≤
      (n * q / 2 * (r * τ) * τ ^ 2 *
          (ω + Fintype.card E / 2 + (3 + max 1 (g ^ 2)) * q * Fintype.card P / 2) + δ) *
          ‖evolution ψ ε c 0‖ := by
  have hn' : (0 : ℝ) ≤ n * τ := by positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  obtain ⟨Λ₀, D, rfl, hΛ₀, hωΛ, hle⟩ := exists_cutoff hg hn1 hω
    (A := 2 * Fintype.card P * √q / g ^ 2 * (r * τ)) (s := √(Fintype.card E)) (y := n * τ)
    (by positivity) (by positivity) hδ hn' (by nlinarith) hM
  exact (norm_circuit_sub_le hg hE hflow hn1 hn hq2 hq hω ho hε h0 h1 c hτ hτ1 hΛ₀ hωΛ D hl hl'
    rfl r).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hle) (norm_nonneg _))

end CompactQED

end LGT
