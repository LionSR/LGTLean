/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPhysicalEnergy
import LGTLean.Reduction.BlockEnergy

/-!
# A background electric field does not lower the energy of compact QED

Let `H = (g²/2) Σ_e l_e² - (1/2g²) Σ_p (U_p + U_p†)` be the Hamiltonian of compact QED on a finite
lattice, with any loops as plaquettes, and `E₀` its ground state energy. For every real function `a`
of the links

`(g²/2) Σ_e (l_e - a_e)² - (1/2g²) Σ_p (U_p + U_p†) ≥ E₀`

(`LGT.CompactQED.groundEnergy_mul_le_background`). In the variables of the group, `l_e = -i ∂/∂θ_e`,
this is the diamagnetic inequality for the constant vector potential `a`. The integers have no
translations by real numbers, so that the shift by `a` cannot be undone in the flux basis; it can
for the `ℤ_N` theory, where it multiplies characters by phases
(`LGT.FluxTail.groundEnergy_univ_mul_le_of_phases`), and the limit `N → ∞` gives the inequality for
compact QED.

Choosing for `a` the mean values of the fluxes in a normalized state `y` gives

`⟨y, H y⟩ ≥ E₀ + (g²/2) Σ_e ⟨l_e⟩²`

(`LGT.CompactQED.sum_meanFlux_sq_le`): **the energy of a state above the ground state is at least
the classical energy of its mean electric field.** This holds on every lattice, at every coupling
and for every state; there is no error term and no constant depends on the volume.

The Hamiltonian is that of arXiv:1503.02312, `eq:abKS` (line 726). The inequality for the shift is
the diamagnetic inequality, a standard tool for Schrödinger operators; the statement for the mean
electric field is the library's own.

## Main definitions

* `LGT.CompactQED.backgroundData` — compact QED in a background electric field.
* `LGT.CompactQED.meanFlux` — the mean flux `Σ_l l_e |y(l)|²` of a link.

## Main results

* `LGT.ZNLimit.groundEnergy_mul_le_background`, `LGT.CompactQED.groundEnergy_mul_le_background` —
  **a background field does not lower the energy**.
* `LGT.CompactQED.sum_meanFlux_sq_le` — **the excitation energy bounds the mean electric field**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset FluxTail Real Filter Topology

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

/-! ### The `ℤ_N` theory -/

namespace ZNLimit

variable {N : ℕ}

/-- The electric energy of the `ℤ_N` theory in a background field, `λ Σ_e (1 - cos(2πl_e/N - θ_e))`,
written with the character `e^{2πi l_e/N}`. -/
def backgroundDiag (N : ℕ) [NeZero N] (g : ℝ) (θ : E → ℝ) (l : E → ZMod N) : ℝ :=
  coupling N g * Fintype.card E -
    ∑ e, coupling N g * (Complex.exp (-(θ e) * Complex.I) * ZMod.stdAddChar (l e)).re

omit [DecidableEq E] in
theorem backgroundDiag_reduce [NeZero N] (θ : E → ℝ) (l : E → ℤ) :
    backgroundDiag N g θ (reduce E N l) =
      ∑ e, coupling N g * (1 - cos (2 * π / N * l e - θ e)) := by
  have h : ∀ e, (Complex.exp (-(θ e) * Complex.I) * ZMod.stdAddChar (reduce E N l e)).re =
      cos (2 * π / N * l e - θ e) := fun e ↦ by
    rw [reduce_apply, ZMod.stdAddChar_coe, ← Complex.exp_add,
      show -(θ e : ℂ) * Complex.I + 2 * π * Complex.I * (l e : ℤ) / N =
        ((2 * π / N * l e - θ e : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [backgroundDiag, h, mul_sub, mul_one]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm]

omit [Fintype V] [DecidableEq V] in
/-- **A background field does not lower the energy of the `ℤ_N` theory.** -/
theorem groundEnergy_mul_le_background [NeZero N] (θ : E → ℝ) (y : ℓ²(E → ZMod N, ℂ)) :
    (hopDataZN Λ plaq N g).groundEnergy Set.univ * ‖y‖ ^ 2 ≤
      energy (backgroundDiag N g θ) (hoppingPart (hopDataZN Λ plaq N g)) y := by
  have hcpl : 0 ≤ coupling N g := by
    unfold coupling
    positivity
  refine groundEnergy_univ_mul_le_of_phases (hopDataZN Λ plaq N g)
    (w := fun p ↦ reduce E N (plaq p).2.flow)
    (c := fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (c₀ := coupling N g * Fintype.card E) (α := fun _ : E ↦ coupling N g) (fun _ ↦ hcpl)
    (χ := fun e ↦ (ZMod.stdAddChar (N := N)).compAddMonoidHom
      (Pi.evalAddMonoidHom (fun _ : E ↦ ZMod N) e)) (fun l ↦ ?_)
    (u := fun e ↦ Complex.exp (-(θ e) * Complex.I)) (fun e ↦ ?_) y
  · have h : ∀ z : ZMod N, (ZMod.stdAddChar z).re = cos (2 * π / N * z.val) := fun z ↦ by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, show 2 * (π : ℂ) * Complex.I * z.val / N =
        ((2 * π / N * z.val : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    change coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) =
      _ - ∑ e, coupling N g * (ZMod.stdAddChar (l e)).re
    simp_rw [h]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sub, mul_sum]
  · rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

omit [Fintype V] [DecidableEq V] [Fintype P] in
/-- **The plaquette terms agree at small fluxes**: they have the same matrix elements between fluxes
`|l_e| ≤ M` as soon as `2 M + K < N`, `K` a bound of the flows of the plaquettes. -/
theorem kernel_hop_reduce_of_flow_le {M K : ℕ} (hN : 2 * M + K < N)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ K) (p : P) {x z : E → ℤ} (hx : ∀ e, |x e| ≤ M)
    (hz : ∀ e, |z e| ≤ M) :
    kernel (hop (hopDataZN Λ plaq N g) p) (reduce E N x) (reduce E N z) =
      kernel (hop (CompactQED.hopData Λ plaq g) p) x z := by
  have h1 : ∀ w : E → ℤ, (∀ e, |w e| ≤ K) →
      (lp.single 2 (reduce E N z) (1 : ℂ) : ℓ²(E → ZMod N, ℂ)) (reduce E N x + reduce E N w) =
        (lp.single 2 z (1 : ℂ) : ℓ²(E → ℤ, ℂ)) (x + w) := fun w hw ↦ by
    have h2 := reduce_add_eq_iff hN hw hx hz
    by_cases h : x + w = z
    · rw [h2.2 h, h, lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ fun h' ↦ h (h2.1 h')]
  rw [kernel, kernel, FluxTail.hop_apply, FluxTail.hop_apply]
  simp only [hopDataZN, CompactQED.hopData, Equiv.coe_addRight, Equiv.addRight_symm, ← map_neg]
  rw [h1 _ (hflow p), h1 (-(plaq p).2.flow) fun e ↦ by
    rw [Pi.neg_apply, abs_neg]
    exact hflow p e]

end ZNLimit

/-! ### Compact QED -/

namespace CompactQED

open ZNLimit Compression

/-- The ground state energies of the `ℤ_N` theories tend to that of compact QED. -/
theorem tendsto_groundEnergy_hopDataZN (hg : g ≠ 0) :
    Tendsto (fun N ↦ (hopDataZN Λ plaq N g).groundEnergy Set.univ) atTop
      (𝓝 ((hopData Λ plaq g).groundEnergy Set.univ)) := by
  have hd : ∀ l, 0 ≤ (hopData Λ plaq g).diag l := fun l ↦ by
    change 0 ≤ g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
    positivity
  rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ plaq g) hd Set.univ_nonempty]
  refine (tendsto_minMaxValue_hamiltonianZN Λ plaq hg 0).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  exact minMaxValue_zero_eq_groundEnergy (fun y l ↦ hamiltonianZN_apply N g y l)
    diag_hopDataZN_nonneg Set.univ_nonempty

variable (Λ plaq g) in
/-- **Compact QED in a background electric field** `a`: the electric energy
`(g²/2) Σ_e (l_e - a_e)²` and the plaquette terms of `LGT.CompactQED.hopData`. -/
def backgroundData (a : E → ℝ) : HopData (E → ℤ) P where
  __ := hopData Λ plaq g
  diag l := g ^ 2 / 2 * ∑ e, ((l e : ℝ) - a e) ^ 2

omit [Fintype V] [DecidableEq V] [Fintype P] in
theorem diag_backgroundData_nonneg (a : E → ℝ) (l : E → ℤ) :
    0 ≤ (backgroundData Λ plaq g a).diag l := by
  change 0 ≤ g ^ 2 / 2 * ∑ e, ((l e : ℝ) - a e) ^ 2
  positivity

omit [Fintype V] [DecidableEq V] [Fintype P] in
/-- The electric energies of the two theories in a background field at bounded fluxes. -/
theorem abs_backgroundDiag_sub_le {N : ℕ} [NeZero N] (a : E → ℝ) {M : ℕ} {l : E → ℤ}
    (hl : ∀ e, |l e| ≤ M) :
    |(backgroundData Λ plaq g a).diag l -
      backgroundDiag N g (fun e ↦ 2 * π / N * a e) (reduce E N l)| ≤
        (∑ e, (M + |a e|) ^ 4) * (g ^ 2 * (2 * π / N) ^ 2 / 24) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [backgroundDiag_reduce]
  change |g ^ 2 / 2 * ∑ e, ((l e : ℝ) - a e) ^ 2 - _| ≤ _
  rw [mul_sum, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  have h1 := abs_electric_link_le g (δ := 2 * π / N) (by positivity) ((l e : ℝ) - a e)
  rw [mul_sub (2 * π / N : ℝ)] at h1
  refine h1.trans ?_
  have h2 : |(l e : ℝ) - a e| ≤ M + |a e| := by
    have h3 : |(l e : ℝ)| ≤ M := by exact_mod_cast hl e
    exact (abs_sub _ _).trans (by linarith)
  have h4 : ((l e : ℝ) - a e) ^ 4 ≤ (M + |a e|) ^ 4 := by
    rw [← Even.pow_abs ⟨2, rfl⟩]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 4
  calc _ = ((l e : ℝ) - a e) ^ 4 * (g ^ 2 * (2 * π / N) ^ 2 / 24) := by ring
    _ ≤ _ := by gcongr

/-- **A background electric field does not lower the ground state energy of compact QED**, on any
finite lattice and with any loops as plaquettes. -/
theorem groundEnergy_le_background (hg : g ≠ 0) (a : E → ℝ) :
    (hopData Λ plaq g).groundEnergy Set.univ ≤
      (backgroundData Λ plaq g a).groundEnergy Set.univ := by
  -- a bound of the flows of the plaquettes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ p e, |(plaq p).2.flow e| ≤ K :=
    ⟨∑ p, ∑ e, ((plaq p).2.flow e).natAbs, fun p e ↦ by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (single_le_sum (f := fun e ↦ ((plaq p).2.flow e).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ e)).trans (single_le_sum
          (f := fun p ↦ ∑ e, ((plaq p).2.flow e).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ p))⟩
  have hd := diag_backgroundData_nonneg (Λ := Λ) (plaq := plaq) (g := g) a
  refine le_groundEnergy Set.univ_nonempty fun y hy ↦ ?_
  -- a box containing the support
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ l, y l ≠ 0 → ∀ e, |l e| ≤ M := by
    refine ⟨∑ l ∈ hy.1.toFinset, ∑ e, (l e).natAbs, fun l hl e ↦ ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (single_le_sum (f := fun e ↦ (l e).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ e)).trans (single_le_sum
        (f := fun l : E → ℤ ↦ ∑ e, (l e).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (hy.1.mem_toFinset.2 hl))
  set B : Set (E → ℤ) := {l | ∀ e, |l e| ≤ M} with hB
  have hB0 : B.Nonempty := ⟨0, fun e ↦ by simp⟩
  have hbox : (hopData Λ plaq g).groundEnergy Set.univ ≤
      groundEnergy (backgroundData Λ plaq g a).diag (hoppingPart (hopData Λ plaq g)) B := by
    have hδ : Tendsto (fun N : ℕ ↦ (∑ e, (M + |a e|) ^ 4) * (g ^ 2 * (2 * π / N) ^ 2 / 24)) atTop
        (𝓝 0) := by
      have h := (((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).pow 2).const_mul
        (g ^ 2)).div_const 24 |>.const_mul (∑ e, (M + |a e|) ^ 4)
      simpa using h
    have h1 := (tendsto_groundEnergy_hopDataZN (Λ := Λ) (plaq := plaq) hg).sub hδ
    rw [sub_zero] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_gt_atTop (2 * M + K)] with N hN
    have : NeZero N := ⟨by omega⟩
    have hsum : ∀ (k : P → ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) x z,
        kernel (∑ p, k p) x z = ∑ p, kernel (k p) x z := fun k x z ↦ by
      simp only [kernel, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have hsum' : ∀ (k : P → ℓ²(E → ZMod N, ℂ) →L[ℂ] ℓ²(E → ZMod N, ℂ)) x z,
        kernel (∑ p, k p) x z = ∑ p, kernel (k p) x z := fun k x z ↦ by
      simp only [kernel, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have hr : Set.InjOn (reduce E N) B := fun x hx z hz h ↦ by
      refine (reduce_eq_reduce_iff fun e ↦ ?_).1 h
      have h3 := abs_le.1 (hx e)
      have h4 := abs_le.1 (hz e)
      rw [abs_lt]
      constructor <;> omega
    obtain ⟨d₀, hd0⟩ : ∃ d₀, ∀ l, d₀ ≤ backgroundDiag N g (fun e ↦ 2 * π / N * a e) l :=
      ⟨-∑ l, |backgroundDiag N g (fun e ↦ 2 * π / N * a e) l|, fun l ↦
        neg_le.1 ((neg_le_abs _).trans (single_le_sum
          (f := fun l ↦ |backgroundDiag N g (fun e ↦ 2 * π / N * a e) l|)
          (fun _ _ ↦ abs_nonneg _) (mem_univ l)))⟩
    have h2 := abs_le.1 (abs_groundEnergy_sub_le_of_kernel hr hB0 hd hd0
      (A := hoppingPart (hopData Λ plaq g)) (A' := hoppingPart (hopDataZN Λ plaq N g))
      (fun x hx z hz ↦ by
        rw [hoppingPart_eq_sum_hop, hoppingPart_eq_sum_hop, hsum, hsum']
        exact sum_congr rfl fun p _ ↦ kernel_hop_reduce_of_flow_le hN hK p hx hz)
      (fun l hl ↦ abs_backgroundDiag_sub_le a hl))
    have h3 : (hopDataZN Λ plaq N g).groundEnergy Set.univ ≤
        groundEnergy (backgroundDiag N g fun e ↦ 2 * π / N * a e)
          (hoppingPart (hopDataZN Λ plaq N g)) (reduce E N '' B) :=
      le_groundEnergy (hB0.image _) fun z _ ↦ groundEnergy_mul_le_background _ z
    linarith [h2.1]
  exact (mul_le_mul_of_nonneg_right hbox (by positivity)).trans
    (groundEnergy_mul_le hd _ ⟨hy.1, fun l hl ↦ hM l hl⟩)

/-! ### The mean electric field -/

omit [Fintype E] [DecidableEq E] in
/-- **The mean flux of a link** in a state, `Σ_l l_e |y(l)|²`. -/
def meanFlux (y : ℓ²(E → ℤ, ℂ)) (e : E) : ℝ :=
  ∑' l, (l e : ℝ) * ‖y l‖ ^ 2

omit [DecidableEq E] in
/-- The mean electric energy is finite in the domain of the Hamiltonian. -/
theorem summable_sum_sq_mul_norm_sq {y : ℓ²(E → ℤ, ℂ)}
    (hy : Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l) 2) :
    Summable fun l ↦ (∑ e, (l e : ℝ) ^ 2) * ‖y l‖ ^ 2 := by
  have h := (summable_conj_mul (lp.memℓp y) hy).norm
  refine h.congr fun l ↦ ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

omit [DecidableEq E] in
theorem summable_flux_mul_norm_sq {y : ℓ²(E → ℤ, ℂ)}
    (hy : Summable fun l ↦ (∑ e, (l e : ℝ) ^ 2) * ‖y l‖ ^ 2) (e : E) :
    Summable fun l ↦ (l e : ℝ) * ‖y l‖ ^ 2 := by
  refine Summable.of_norm_bounded hy fun l ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖y l‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : |(l e : ℝ)| ≤ (l e : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne (l e) 0 with h | h
    · simp [h]
    · have h2 : (1 : ℝ) ≤ |(l e : ℝ)| := by exact_mod_cast Int.one_le_abs h
      nlinarith
  exact h1.trans (single_le_sum (f := fun e ↦ (l e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ e))

omit [Fintype V] [DecidableEq V] in
/-- The energy in a background field. -/
theorem energy_backgroundData (a : E → ℝ) {y : ℓ²(E → ℤ, ℂ)}
    (hy : Summable fun l ↦ (∑ e, (l e : ℝ) ^ 2) * ‖y l‖ ^ 2) :
    energy (backgroundData Λ plaq g a).diag (hoppingPart (backgroundData Λ plaq g a)) y =
      energy (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) y -
        g ^ 2 * ∑ e, a e * meanFlux y e + g ^ 2 / 2 * (∑ e, a e ^ 2) * ‖y‖ ^ 2 := by
  have h1 : Summable fun l : E → ℤ ↦ ∑ e, a e * ((l e : ℝ) * ‖y l‖ ^ 2) :=
    summable_sum fun e _ ↦ (summable_flux_mul_norm_sq hy e).mul_left _
  have h2 : ∑' l, (backgroundData Λ plaq g a).diag l * ‖y l‖ ^ 2 =
      ∑' l, (hopData Λ plaq g).diag l * ‖y l‖ ^ 2 - g ^ 2 * ∑ e, a e * meanFlux y e +
        g ^ 2 / 2 * (∑ e, a e ^ 2) * ‖y‖ ^ 2 := by
    have h3 : ∑ e, a e * meanFlux y e = ∑' l : E → ℤ, ∑ e, a e * ((l e : ℝ) * ‖y l‖ ^ 2) := by
      rw [Summable.tsum_finsetSum fun e _ ↦ (summable_flux_mul_norm_sq hy e).mul_left _]
      exact sum_congr rfl fun e _ ↦ by rw [meanFlux, tsum_mul_left]
    have h4 : Summable fun l ↦ (hopData Λ plaq g).diag l * ‖y l‖ ^ 2 :=
      (hy.mul_left (g ^ 2 / 2)).congr fun l ↦ (mul_assoc _ _ _).symm
    rw [h3, ← tsum_norm_sq, ← tsum_mul_left, ← tsum_mul_left, ← h4.tsum_sub (h1.mul_left _),
      ← (h4.sub (h1.mul_left _)).tsum_add ((summable_norm_sq y).mul_left _)]
    refine tsum_congr fun l ↦ ?_
    change g ^ 2 / 2 * (∑ e, ((l e : ℝ) - a e) ^ 2) * ‖y l‖ ^ 2 =
      g ^ 2 / 2 * (∑ e, (l e : ℝ) ^ 2) * ‖y l‖ ^ 2 - _ + _
    have h5 : ∑ e, a e * ((l e : ℝ) * ‖y l‖ ^ 2) = (∑ e, a e * (l e : ℝ)) * ‖y l‖ ^ 2 := by
      rw [sum_mul]
      exact sum_congr rfl fun e _ ↦ by ring
    have h6 : ∑ e, ((l e : ℝ) - a e) ^ 2 =
        ∑ e, (l e : ℝ) ^ 2 - 2 * ∑ e, a e * (l e : ℝ) + ∑ e, a e ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h5, h6]
    ring
  rw [energy, energy, h2]
  change _ + (inner ℂ y (hoppingPart (hopData Λ plaq g) y)).re = _
  ring

/-- **A background electric field does not lower the energy**, for all states in the domain of the
Hamiltonian. -/
theorem groundEnergy_mul_le_background (hg : g ≠ 0) (a : E → ℝ) {y : ℓ²(E → ℤ, ℂ)}
    (hy : Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l) 2) :
    (hopData Λ plaq g).groundEnergy Set.univ * ‖y‖ ^ 2 ≤
      energy (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) y -
        g ^ 2 * ∑ e, a e * meanFlux y e + g ^ 2 / 2 * (∑ e, a e ^ 2) * ‖y‖ ^ 2 := by
  rw [← energy_backgroundData a (summable_sum_sq_mul_norm_sq hy)]
  refine (mul_le_mul_of_nonneg_right (groundEnergy_le_background hg a) (by positivity)).trans
    (HopData.groundEnergy_mul_norm_sq_le _ (diag_backgroundData_nonneg a) ?_)
  -- the electric energy in the background field is bounded by the electric energy plus a constant
  refine memℓp_two_iff.2 (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
    (((memℓp_two_iff.1 hy).mul_left (2 * g ^ 4)).add
      ((summable_norm_sq y).mul_left (2 * g ^ 4 * (∑ e, a e ^ 2) ^ 2))))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (diag_backgroundData_nonneg a l), Real.norm_of_nonneg (by positivity)]
  change (g ^ 2 / 2 * (∑ e, ((l e : ℝ) - a e) ^ 2) * ‖y l‖) ^ 2 ≤ _
  have h1 : ∑ e, ((l e : ℝ) - a e) ^ 2 ≤ 2 * ∑ e, (l e : ℝ) ^ 2 + 2 * ∑ e, a e ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun e _ ↦ by nlinarith [sq_nonneg ((l e : ℝ) + a e)]
  have h2 : 0 ≤ ∑ e, ((l e : ℝ) - a e) ^ 2 := by positivity
  set S := ∑ e, (l e : ℝ) ^ 2
  set T := ∑ e, a e ^ 2
  have h3 : (∑ e, ((l e : ℝ) - a e) ^ 2) ^ 2 ≤ 8 * S ^ 2 + 8 * T ^ 2 :=
    (pow_le_pow_left₀ h2 h1 2).trans (by nlinarith [sq_nonneg (S - T)])
  calc _ = g ^ 4 / 4 * ‖y l‖ ^ 2 * (∑ e, ((l e : ℝ) - a e) ^ 2) ^ 2 := by ring
    _ ≤ g ^ 4 / 4 * ‖y l‖ ^ 2 * (8 * S ^ 2 + 8 * T ^ 2) := by gcongr
    _ = _ := by ring

/-- **The excitation energy bounds the mean electric field.** For every state `y` in the domain of
the Hamiltonian of compact QED, on any finite lattice and with any loops as plaquettes,
`(g²/2) Σ_e ⟨l_e⟩² ≤ (⟨y, H y⟩ - E₀ ‖y‖²) ‖y‖²`, `E₀` the ground state energy; for `‖y‖ = 1` the
energy above the ground state is at least the classical energy of the mean electric field. -/
theorem sum_meanFlux_sq_le (hg : g ≠ 0) {y : ℓ²(E → ℤ, ℂ)}
    (hy : Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l) 2) :
    g ^ 2 / 2 * ∑ e, meanFlux y e ^ 2 ≤
      (energy (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) y -
        (hopData Λ plaq g).groundEnergy Set.univ * ‖y‖ ^ 2) * ‖y‖ ^ 2 := by
  by_cases h0 : y = 0
  · have h1 : ∀ e, meanFlux y e = 0 := fun e ↦ by simp [meanFlux, h0]
    simp_rw [h1]
    simp [h0]
  have hn : 0 < ‖y‖ ^ 2 := by
    have := norm_pos_iff.2 h0
    positivity
  have h1 := groundEnergy_mul_le_background (Λ := Λ) (plaq := plaq) hg
    (fun e ↦ meanFlux y e / ‖y‖ ^ 2) hy
  have h2 : ∑ e, meanFlux y e / ‖y‖ ^ 2 * meanFlux y e = (∑ e, meanFlux y e ^ 2) / ‖y‖ ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun e _ ↦ by ring
  have h3 : (∑ e, (meanFlux y e / ‖y‖ ^ 2) ^ 2) * ‖y‖ ^ 2 =
      (∑ e, meanFlux y e ^ 2) / ‖y‖ ^ 2 := by
    simp_rw [div_pow]
    rw [← sum_div]
    field_simp
  rw [h2, mul_assoc, h3] at h1
  rw [← div_le_iff₀ hn]
  calc _ = g ^ 2 / 2 * ((∑ e, meanFlux y e ^ 2) / ‖y‖ ^ 2) := by ring
    _ ≤ _ := by linarith

end CompactQED

end LGT
