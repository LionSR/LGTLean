/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxSpread
import LGTLean.Reduction.UniformTrotter.FluxShift

/-!
# Gates of truncated links

On `ℓ²(E → ℤ)`, the wave functions of the fluxes of finitely many links, let
`h_p = -(1/(2g²)) (T_p + T_p†)`, `T_p` the translation by `w_p`, be the magnetic energy of one
plaquette, and `e^{-i s h_p}` its gate. On a register the flux of a link has finitely many values
`|x_e| < M`, and the translation is replaced by the product of the truncated raising and lowering
operators of its links, which vanishes on a state that it would carry out of the register. The gate
of the register is `e^{-i s h_p^M}`, `h_p^M` the energy `h_p` between the configurations with
`|x_e| < M` on the links of `p` (`LGT.UniformTrotter.truncCell`): it acts on the links of `p` only,
and it keeps the register (`LGT.UniformTrotter.commute_cut_truncGate`).

The gates `e^{-i s h_p^M}` of different plaquettes do not commute at the edge of the register, so
that their product depends on the order. Its error is bounded for every order
(`LGT.UniformTrotter.norm_prod_truncGate_sub_le`): if the flux of a link is at least `a` with
amplitude at most `η` in the state `φ`, every link lies in at most `n` plaquettes, every plaquette
has at most `q` links, and `M = a + D + 1`, then the circuit of the truncated gates of time `τ`
differs from the circuit of the exact ones on `φ` by at most

`(2 √q N τ / g²) (η + exp(sinh(1) n τ / g² - D)) ‖φ‖`,

`N` the number of the gates. The margin `D` contains the fluxes that the gates themselves create
(`LGT.FluxTail.norm_cut_le_of_support`); it is logarithmic in the accuracy.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.cellEnergy`, `LGT.UniformTrotter.cellGate` — the magnetic energy of a
  plaquette and its gate.
* `LGT.UniformTrotter.truncCell`, `LGT.UniformTrotter.truncGate` — the same with truncated links.
* `LGT.UniformTrotter.register`, `LGT.UniformTrotter.truncStep` — the register of the truncated
  links, and one step of the product formula on it.

## Main results

* `LGT.UniformTrotter.norm_cut_prod_cellGate_le` — the fluxes created by the gates.
* `LGT.UniformTrotter.norm_truncGate_sub_le` — the error of one truncated gate.
* `LGT.UniformTrotter.norm_prod_truncGate_sub_le` — **the error of a circuit of truncated gates**.
* `LGT.UniformTrotter.commute_cut_truncStep` — the circuit acts on the register.
* `LGT.UniformTrotter.norm_truncStep_sub_le` — the error of one step with truncated links.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

/-! ### Truncation of a bounded operator -/

section General

variable {X : Type*}

/-- If `T` maps functions supported in `A` to functions supported in `B`, `A ⊆ B`, then `1_B T 1_B`
and `T` differ on `χ` by at most `2 ‖T‖` times the norm of `χ` outside `A`. -/
theorem norm_cut_mul_cut_sub_le {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A B : Set X} (hAB : A ⊆ B)
    (hT : ∀ χ : ℓ²(X, ℂ), (∀ x ∉ A, χ x = 0) → ∀ x ∉ B, T χ x = 0) (χ : ℓ²(X, ℂ)) :
    ‖(cut B * T * cut B) χ - T χ‖ ≤ 2 * ‖T‖ * ‖cut Aᶜ χ‖ := by
  have h1 : (cut B * T * cut B) χ - T χ = -(cut B (T (cut Bᶜ χ)) + cut Bᶜ (T (cut Aᶜ χ))) := by
    have h2 : cut Bᶜ (T (cut A χ)) = 0 := lp.ext <| funext fun x ↦ by
      by_cases hx : x ∈ B
      · exact cut_apply_of_notMem (by simpa using hx) _
      · rw [cut_apply_of_mem (by simpa using hx)]
        exact hT _ (fun y hy ↦ cut_apply_of_notMem hy _) x hx
    have h3 : cut Bᶜ (T (cut Aᶜ χ)) = cut Bᶜ (T χ) := by
      rw [← sub_cut_apply A χ, map_sub, map_sub, h2, sub_zero]
    rw [h3, ← sub_cut_apply B χ, ← sub_cut_apply B (T χ), mul_apply_eq_comp, mul_apply_eq_comp,
      map_sub, map_sub]
    abel
  have h4 : ‖cut Bᶜ χ‖ ≤ ‖cut Aᶜ χ‖ := norm_le_of_apply_le fun x ↦ by
    by_cases hx : x ∈ B
    · rw [cut_apply_of_notMem (by simpa using hx), norm_zero]
      exact norm_nonneg _
    · rw [cut_apply_of_mem (by simpa using hx),
        cut_apply_of_mem (by simpa using fun h ↦ hx (hAB h))]
  rw [h1, norm_neg]
  calc ‖cut B (T (cut Bᶜ χ)) + cut Bᶜ (T (cut Aᶜ χ))‖
      ≤ ‖T‖ * ‖cut Aᶜ χ‖ + ‖T‖ * ‖cut Aᶜ χ‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_cut_apply_le _ _).trans ((T.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
        · exact (norm_cut_apply_le _ _).trans (T.le_opNorm _)
    _ = _ := by ring

theorem expI_apply (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    expI B t ψ = NormedSpace.exp ((-t : ℂ) • (Complex.I • B)) ψ :=
  rfl

/-- `e^{-i t B} ψ` solves `u' = -i B u`. -/
theorem hasDerivAt_expI_apply (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) (t : ℝ) :
    HasDerivAt (fun t ↦ expI B t ψ) (-Complex.I • B (expI B t ψ)) t := by
  have h := hasDerivAt_exp_apply (-(Complex.I • B)) (hasDerivAt_const t ψ)
  have hc : ∀ s : ℝ, NormedSpace.exp ((s : ℂ) • -(Complex.I • B)) = expI B s := fun s ↦ by
    rw [expI, smul_neg, neg_smul]
  simp only [hc, add_zero] at h
  refine h.congr_deriv ?_
  have hcomm : Commute (expI B t) (-(Complex.I • B)) :=
    (((Commute.refl (Complex.I • B)).smul_left (-t : ℂ)).neg_right).exp_left
  have h2 := congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) hcomm.eq
  simp only [mul_apply_eq_comp] at h2
  rw [h2, neg_apply, smul_apply, neg_smul]

/-- The exponentials of commuting operators multiply. -/
theorem expI_add {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : Commute A B) (t : ℝ) :
    expI (A + B) t = expI A t * expI B t := by
  let : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
  rw [expI, smul_add, smul_add]
  exact NormedSpace.exp_add_of_commute
    ((((h.smul_left _).smul_right _).smul_left _).smul_right _)

theorem expI_smul (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (a t : ℝ) :
    expI ((a : ℂ) • B) t = expI B (a * t) := by
  rw [expI, expI, smul_comm Complex.I (a : ℂ), smul_smul]
  congr 2
  push_cast
  ring

/-- **Duhamel's bound for two unitary groups**: if `A` and `B` differ by at most `c` along
`e^{-i s B} ψ`, `s` between `0` and `t`, then `‖e^{-i t A} ψ - e^{-i t B} ψ‖ ≤ c |t|`. -/
theorem norm_expI_sub_expI_le {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : IsSelfAdjoint A)
    {ψ : ℓ²(X, ℂ)} {c t : ℝ}
    (hc : ∀ s ∈ Set.uIcc 0 t, ‖A (expI B s ψ) - B (expI B s ψ)‖ ≤ c) :
    ‖expI A t ψ - expI B t ψ‖ ≤ c * |t| := by
  have h : ‖expI B t ψ - expI A t (expI B 0 ψ)‖ ≤ c * |t| :=
    norm_sub_exp_le_of_uIcc hA (hasDerivAt_expI_apply B ψ) hc
  rwa [expI_zero, one_apply_eq_self, norm_sub_rev] at h

/-- **The errors of the steps add up**: if a contraction `U` maps `y_k` to within `δ` of `y_{k+1}`,
then `U^r y_0` is within `r δ` of `y_r`. -/
theorem norm_pow_sub_le_of_step {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : ∀ ψ, ‖U ψ‖ ≤ ‖ψ‖)
    {y : ℕ → ℓ²(X, ℂ)} {δ : ℝ} (h : ∀ k, ‖U (y k) - y (k + 1)‖ ≤ δ) (r : ℕ) :
    ‖(U ^ r) (y 0) - y r‖ ≤ r * δ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (U ^ (r + 1)) (y 0) - y (r + 1) =
        U ((U ^ r) (y 0) - y r) + (U (y r) - y (r + 1)) := by
      rw [pow_succ', mul_apply_eq_comp, map_sub]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [Nat.cast_succ]
    linarith [hU ((U ^ r) (y 0) - y r), h r]

end General

/-! ### The gate of a plaquette -/

variable {E P : Type*} [Fintype P] {w : P → E → ℤ} {g : ℝ} {n q : ℕ}

/-- The magnetic energy of one plaquette, `h = -(1/(2g²)) (T_v + T_v†)`, `T_v` the translation of
the fluxes by `v`. -/
def cellEnergy (g : ℝ) (v : E → ℤ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (shift v + star (shift v))

/-- The gate of one plaquette, `e^{-i s h}`. -/
def cellGate (g : ℝ) (v : E → ℤ) (s : ℝ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  expI (cellEnergy g v) s

theorem cellEnergy_apply (g : ℝ) (v : E → ℤ) (ψ : ℓ²(E → ℤ, ℂ)) (x : E → ℤ) :
    cellEnergy g v ψ x = ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * (ψ (x + v) + ψ (x + -v)) := by
  rw [cellEnergy, star_shift, smul_apply, add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
    Pi.add_apply, shift_apply, shift_apply, smul_eq_mul]

theorem isSelfAdjoint_cellEnergy (g : ℝ) (v : E → ℤ) : IsSelfAdjoint (cellEnergy g v) := by
  rw [cellEnergy, isSelfAdjoint_iff, star_smul, star_add, star_star, Complex.star_def,
    Complex.conj_ofReal, add_comm (star _)]

theorem commute_cellEnergy (g : ℝ) (v v' : E → ℤ) :
    Commute (cellEnergy g v) (cellEnergy g v') := by
  have h : ∀ a b : E → ℤ, Commute (shift a) (shift b) := fun a b ↦ by
    rw [Commute, SemiconjBy, shift_mul_shift, shift_mul_shift, add_comm]
  rw [cellEnergy, cellEnergy, star_shift, star_shift]
  exact ((((h _ _).add_right (h _ _)).add_left ((h _ _).add_right (h _ _))).smul_left _).smul_right
    _

theorem norm_shift_apply (v : E → ℤ) (ψ : ℓ²(E → ℤ, ℂ)) : ‖shift v ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← tsum_norm_sq, ← tsum_norm_sq, ← (Equiv.addRight v).tsum_eq (fun x ↦ ‖ψ x‖ ^ 2)]
  exact tsum_congr fun x ↦ by rw [shift_apply, Equiv.coe_addRight]

/-- The energy of one plaquette has norm at most `1/g²`. -/
theorem norm_cellEnergy_le (g : ℝ) (v : E → ℤ) : ‖cellEnergy g v‖ ≤ (g ^ 2)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [cellEnergy, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity), star_shift, add_apply]
  have h := norm_add_le (shift v ψ) (shift (-v) ψ)
  rw [norm_shift_apply, norm_shift_apply] at h
  calc (g ^ 2)⁻¹ / 2 * ‖shift v ψ + shift (-v) ψ‖ ≤ (g ^ 2)⁻¹ / 2 * (‖ψ‖ + ‖ψ‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-! ### The fluxes created by the gates -/

/-- The gates of all plaquettes at the times `c_p`, `Π_p e^{-i c_p h_p} = e^{-i Σ_p c_p h_p}`. -/
def cellGates (g : ℝ) (w : P → E → ℤ) (c : P → ℝ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  expI (∑ p, (c p : ℂ) • cellEnergy g (w p)) 1

theorem cellGates_add (c c' : P → ℝ) :
    cellGates g w (c + c') = cellGates g w c * cellGates g w c' := by
  rw [cellGates, cellGates, cellGates, ← expI_add]
  · simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  · exact Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun p' _ ↦
      ((commute_cellEnergy g _ _).smul_left _).smul_right _

theorem cellGates_zero : cellGates g w 0 = 1 := by
  simp [cellGates, expI]

theorem cellGates_single [DecidableEq P] (p : P) (s : ℝ) :
    cellGates g w (Pi.single p s) = cellGate g (w p) s := by
  rw [cellGates, cellGate, Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, expI_smul, mul_one]
  · intro p' _ hp'
    rw [Pi.single_eq_of_ne hp', Complex.ofReal_zero, zero_smul]
  · simp

/-- The gates at the times `c_p`, as the dynamics of a hopping Hamiltonian with no diagonal
term. -/
def gateData (g : ℝ) (w : P → E → ℤ) (c : P → ℝ) : HopData (E → ℤ) P where
  diag _ := 0
  perm p := Equiv.addRight (w p)
  coeff p _ := ((-(c p * (g ^ 2)⁻¹ / 2) : ℝ) : ℂ)
  bound p := |c p| * (g ^ 2)⁻¹ / 2
  norm_coeff_le p _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
      abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ by positivity), abs_of_pos (zero_lt_two' ℝ)]

theorem act_gateData (c : P → ℝ) (ψ : ℓ²(E → ℤ, ℂ)) (x : E → ℤ) :
    (gateData g w c).act ψ x = (∑ p, (c p : ℂ) • cellEnergy g (w p)) ψ x := by
  rw [HopData.act, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [gateData, Complex.ofReal_zero, zero_mul, zero_add, Equiv.coe_addRight,
    Equiv.addRight_symm, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, cellEnergy_apply, smul_eq_mul]
  push_cast
  ring

variable [Fintype E]

/-- **The fluxes created by the gates.** If every link lies in at most `n` plaquettes and the gates
act for times at most `τ`, the flux of a link is raised by `D` or more with amplitude at most
`exp(sinh(1) n τ / g² - D)`. -/
theorem norm_cut_cellGates_le (hw : IsSparse w n q) {c : P → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ p, |c p| ≤ τ) (e : E) (a : ℤ) (D : ℕ) (φ : ℓ²(E → ℤ, ℂ)) :
    ‖cut {x | a + D ≤ |x e|} (cellGates g w c φ)‖ ≤
      Real.exp (Real.sinh 1 * (n * τ / g ^ 2) - D) * ‖φ‖ + ‖cut {x | a ≤ |x e|} φ‖ := by
  classical
  set T := ∑ p, (c p : ℂ) • cellEnergy g (w p) with hT
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_sum _ fun p _ ↦ by
    rw [isSelfAdjoint_iff, star_smul, (isSelfAdjoint_cellEnergy g (w p)).star_eq,
      Complex.star_def, Complex.conj_ofReal]
  set m : (E → ℤ) → ℤ := fun x ↦ |x e| with hm
  set φ₀ := cut {x | a ≤ |x e|}ᶜ φ with hφ₀
  have hmove : ∀ p x, |m ((gateData g w c).perm p x) - m x| ≤ 1 := fun p x ↦ by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    simp only [gateData, Equiv.coe_addRight, Pi.add_apply, add_sub_cancel_left]
    exact hw.abs_le_one p e
  have hv : ∑ p ∈ Finset.univ.filter (fun p ↦ w p e ≠ 0), |(gateData g w c).bound p| ≤
      n * τ / g ^ 2 / 2 := by
    have h1 : ∀ p ∈ Finset.univ.filter (fun p ↦ w p e ≠ 0), |(gateData g w c).bound p| ≤
        τ / g ^ 2 / 2 * |(w p e : ℝ)| := fun p hp ↦ by
      have h2 : (1 : ℝ) ≤ |(w p e : ℝ)| := by
        exact_mod_cast Int.one_le_abs (Finset.mem_filter.1 hp).2
      have h3 : 0 ≤ (g ^ 2)⁻¹ := by positivity
      rw [gateData, abs_of_nonneg (by positivity)]
      calc |c p| * (g ^ 2)⁻¹ / 2 ≤ τ / g ^ 2 / 2 := by
            rw [div_eq_mul_inv τ]
            gcongr
            exact hc p
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc τ / g ^ 2 / 2 * ∑ p ∈ Finset.univ.filter (fun p ↦ w p e ≠ 0), |(w p e : ℝ)|
        ≤ τ / g ^ 2 / 2 * n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ abs_nonneg _).trans ?_
          exact_mod_cast hw.sum_left_le e
      _ = _ := by ring
  have h1 := norm_cut_le_of_support (gateData g w c) (m := m) hmove
    (S := Finset.univ.filter fun p ↦ w p e ≠ 0) (fun p hp x ↦ by
      have h0 : w p e = 0 := by simpa using hp
      simp [hm, gateData, h0]) hv (u := fun t ↦ expI T t φ₀)
    (h := fun t ↦ T (expI T t φ₀)) (fun t ↦ hasDerivAt_expI_apply T φ₀ t)
    (fun t x ↦ (act_gateData c _ x).symm) (a := a) (fun x hx ↦ by
      rw [expI_zero, one_apply_eq_self]
      exact cut_apply_of_notMem (by simpa using hx) _) D 1
  rw [expI_zero, one_apply_eq_self, abs_one, mul_one] at h1
  have h2 : cellGates g w c φ = expI T 1 φ₀ + expI T 1 (cut {x | a ≤ |x e|} φ) := by
    rw [← map_add, hφ₀, ← sub_cut_apply, sub_add_cancel, cellGates]
  rw [h2, map_add]
  refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
  · refine (mul_le_mul_of_nonneg_left (norm_cut_apply_le _ _) (Real.exp_pos _).le).trans_eq ?_
    congr 2
    ring
  · exact (norm_cut_apply_le _ _).trans_eq (norm_expI_apply hTsa _ _)

/-! ### Truncated gates -/

omit [Fintype E]

/-- The configurations with flux `|x_e| < M` on every link of a plaquette. -/
def cell (v : E → ℤ) (M : ℕ) : Set (E → ℤ) :=
  {x | ∀ e, v e ≠ 0 → |x e| < M}

/-- **The magnetic energy of a plaquette with truncated links**: `h` between the configurations
with `|x_e| < M` on the links of the plaquette. Each translation is the product of the truncated
raising and lowering operators of its links, `|j⟩ ↦ |j ± 1⟩` for `|j|, |j ± 1| < M` and zero
otherwise. -/
def truncCell (g : ℝ) (v : E → ℤ) (M : ℕ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  cut (cell v M) * cellEnergy g v * cut (cell v M)

/-- **The gate of a plaquette with truncated links.** -/
def truncGate (g : ℝ) (v : E → ℤ) (M : ℕ) (s : ℝ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  expI (truncCell g v M) s

theorem isSelfAdjoint_cut {X : Type*} (B : Set X) : IsSelfAdjoint (cut B) :=
  isSelfAdjoint_mulOp _ _ _

theorem isSelfAdjoint_truncCell (g : ℝ) (v : E → ℤ) (M : ℕ) :
    IsSelfAdjoint (truncCell g v M) := by
  have h := (isSelfAdjoint_cellEnergy g v).conjugate (cut (cell v M))
  rwa [(isSelfAdjoint_cut _).star_eq] at h

theorem norm_truncGate_apply (g : ℝ) (v : E → ℤ) (M : ℕ) (s : ℝ) (ψ : ℓ²(E → ℤ, ℂ)) :
    ‖truncGate g v M s ψ‖ = ‖ψ‖ :=
  norm_expI_apply (isSelfAdjoint_truncCell g v M) s ψ

/-- **The error of one truncated gate.** If during the gate the state has amplitude at most `δ` on
the configurations with `|x_e| ≥ M` for some link of the plaquette, then the gate of the links
truncated at `|x_e| < M + 1` differs from the exact one by at most `(2/g²) δ τ`. -/
theorem norm_truncGate_sub_le {v : E → ℤ} (hv : ∀ e, |v e| ≤ 1) {M : ℕ} {φ : ℓ²(E → ℤ, ℂ)}
    {δ τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ s ∈ Set.Icc 0 τ, ‖cut (cell v M)ᶜ (cellGate g v s φ)‖ ≤ δ) :
    ‖truncGate g v (M + 1) τ φ - cellGate g v τ φ‖ ≤ 2 * (g ^ 2)⁻¹ * δ * τ := by
  have hsupp : ∀ χ : ℓ²(E → ℤ, ℂ), (∀ x ∉ cell v M, χ x = 0) →
      ∀ x ∉ cell v (M + 1), cellEnergy g v χ x = 0 := fun χ hχ x hx ↦ by
    obtain ⟨e, he, hxe⟩ : ∃ e, v e ≠ 0 ∧ ((M + 1 : ℕ) : ℤ) ≤ |x e| := by
      simpa [cell, not_forall] using hx
    have h1 : ∀ j : ℤ, |j| ≤ 1 → (M : ℤ) ≤ |x e + j| := fun j hj ↦ by
      have h2 := abs_sub_abs_le_abs_sub (x e) (-j)
      rw [sub_neg_eq_add, abs_neg] at h2
      push_cast at hxe
      linarith
    have h2 : ∀ y : E → ℤ, (M : ℤ) ≤ |y e| → χ y = 0 := fun y hy ↦
      hχ y fun hy' ↦ absurd (hy' e he) (not_lt.2 hy)
    rw [cellEnergy_apply, h2 _ (h1 _ (hv e)),
      h2 _ (h1 _ (by rw [Pi.neg_apply, abs_neg]; exact hv e)), add_zero, mul_zero]
  have hsub : cell v M ⊆ cell v (M + 1) := fun x hx e he ↦
    (hx e he).trans (by push_cast; linarith)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0 ⟨le_rfl, hτ⟩)
  have h3 := norm_expI_sub_expI_le (isSelfAdjoint_truncCell g v (M + 1)) (B := cellEnergy g v)
    (ψ := φ) (c := 2 * (g ^ 2)⁻¹ * δ) (t := τ) fun s hs ↦ by
      rw [Set.uIcc_of_le hτ] at hs
      refine (norm_cut_mul_cut_sub_le hsub hsupp _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_cellEnergy_le g v) zero_le_two) (h s hs)
        (norm_nonneg _) (by positivity)
  rwa [abs_of_nonneg hτ] at h3

/-- The weight outside a cell is at most the sum of the weights of its links. -/
theorem norm_cut_compl_cell_le [Fintype E] (hw : IsSparse w n q) (p : P) (M : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) {φ : ℓ²(E → ℤ, ℂ)} (hδ : ∀ e, ‖cut {x | (M : ℤ) ≤ |x e|} φ‖ ≤ δ) :
    ‖cut (cell (w p) M)ᶜ φ‖ ≤ √q * δ := by
  classical
  have h1 := norm_sq_cut_le_sum (B := (cell (w p) M)ᶜ) (L := {e // w p e ≠ 0})
    (S := fun e ↦ {x | (M : ℤ) ≤ |x e.1|}) (fun x hx ↦ by
      obtain ⟨e, he, hxe⟩ : ∃ e, w p e ≠ 0 ∧ (M : ℤ) ≤ |x e| := by
        simpa [cell, not_forall] using hx
      exact ⟨⟨e, he⟩, hxe⟩) φ
  have hcard : (Fintype.card {e // w p e ≠ 0} : ℝ) ≤ q := by
    have h2 : (Fintype.card {e // w p e ≠ 0} : ℤ) ≤ ∑ e, |w p e| := by
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      refine Finset.sum_le_sum fun e _ ↦ ?_
      split_ifs with he
      · exact Int.one_le_abs he
      · exact abs_nonneg _
    exact_mod_cast h2.trans (hw.sum_right_le p)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans ?_)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  calc ∑ e : {e // w p e ≠ 0}, ‖cut {x | (M : ℤ) ≤ |x e.1|} φ‖ ^ 2
      ≤ ∑ _e : {e // w p e ≠ 0}, δ ^ 2 :=
        Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hδ e.1) 2
    _ = Fintype.card {e // w p e ≠ 0} * δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ q * δ ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The gates of a list of different plaquettes, in any order, are the gates of all plaquettes at
the time `τ` for the plaquettes of the list and `0` for the others. -/
theorem prod_cellGate_eq [DecidableEq P] (τ : ℝ) {l : List P} (hl : l.Nodup) :
    (l.map fun p ↦ cellGate g (w p) τ).prod = cellGates g w fun p ↦ if p ∈ l then τ else 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ite_false]
    exact cellGates_zero.symm
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, ih hl, ← cellGates_single, ← cellGates_add]
    congr 1
    funext p'
    by_cases h : p' = p
    · subst h
      simp [hp]
    · simp [h]

/-- **The error of a circuit of truncated gates.** Let the flux of every link be at least `a` with
amplitude at most `η` in the state `φ`. Then the truncated gates of different plaquettes, in any
order, with links truncated at `|x_e| < a + D + 1` and for the time `τ`, differ from the exact ones
on `φ` by at most `N (2/g²) √q (exp(sinh(1) n τ / g² - D) ‖φ‖ + η) τ`, `N` the number of the
gates. -/
theorem norm_prod_truncGate_sub_le [Fintype E] (hw : IsSparse w n q) {τ : ℝ} (hτ : 0 ≤ τ) {η : ℝ}
    (hη0 : 0 ≤ η) {a D : ℕ} {φ : ℓ²(E → ℤ, ℂ)}
    (hη : ∀ e, ‖cut {x | (a : ℤ) ≤ |x e|} φ‖ ≤ η) {l : List P}
    (hl : l.Nodup) :
    ‖(l.map fun p ↦ truncGate g (w p) (a + D + 1) τ).prod φ -
        (l.map fun p ↦ cellGate g (w p) τ).prod φ‖ ≤
      l.length * (2 * (g ^ 2)⁻¹ *
        (√q * (Real.exp (Real.sinh 1 * (n * τ / g ^ 2) - D) * ‖φ‖ + η)) * τ) := by
  classical
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
    have h1 := ih hl'
    set A := (l.map fun p ↦ truncGate g (w p) (a + D + 1) τ).prod with hA
    set B := (l.map fun p ↦ cellGate g (w p) τ).prod with hB
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, List.length_cons]
    have hsplit : truncGate g (w p) (a + D + 1) τ (A φ) - cellGate g (w p) τ (B φ) =
        truncGate g (w p) (a + D + 1) τ (A φ - B φ) +
          (truncGate g (w p) (a + D + 1) τ (B φ) - cellGate g (w p) τ (B φ)) := by
      rw [map_sub]
      abel
    have h2 := norm_truncGate_sub_le (g := g) (v := w p) (hw.abs_le_one p) (M := a + D) (φ := B φ)
      (δ := √q * (Real.exp (Real.sinh 1 * (n * τ / g ^ 2) - D) * ‖φ‖ + η)) hτ fun s hs ↦ by
        have h3 : cellGate g (w p) s (B φ) =
            cellGates g w (Pi.single p s + fun p ↦ if p ∈ l then τ else 0) φ := by
          rw [hB, prod_cellGate_eq τ hl', cellGates_add, cellGates_single, mul_apply_eq_comp]
        rw [h3]
        refine norm_cut_compl_cell_le hw p _ (by positivity) fun e ↦ ?_
        have h4 := norm_cut_cellGates_le (g := g) hw (c := Pi.single p s + fun p ↦
          if p ∈ l then τ else 0) hτ (fun p' ↦ by
            rw [Pi.add_apply]
            by_cases h : p' = p
            · subst h
              rw [Pi.single_eq_same, ite_eq_right hp, add_zero, abs_of_nonneg hs.1]
              exact hs.2
            · rw [Pi.single_eq_of_ne h, zero_add]
              split_ifs
              · exact (abs_of_nonneg hτ).le
              · rw [abs_zero]
                exact hτ) e a D φ
        have h5 : ((a + D : ℕ) : ℤ) = a + D := by push_cast; ring
        rw [h5]
        exact h4.trans (add_le_add le_rfl (hη e))
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_truncGate_apply, Nat.cast_succ]
    linarith

/-! ### The register -/

variable (E) in
/-- **The register**: the configurations with flux `|x_e| < M` on every link. -/
def register (M : ℕ) : Set (E → ℤ) :=
  {x | ∀ e, |x e| < M}

/-- The register of `M ≥ 1` has `(2M - 1)^{|E|}` configurations: a link takes the `2M - 1` values
`-(M-1), …, M-1`. -/
theorem ncard_register [Fintype E] (M : ℕ) :
    (register E M).ncard = (2 * M - 1) ^ Fintype.card E := by
  classical
  have h : register E M = ↑(Fintype.piFinset fun _ : E ↦ Finset.Ioo (-(M : ℤ)) M) := by
    ext x
    simp [register, abs_lt]
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Int.card_Ioo]
  congr 1
  omega

/-- **The truncated gates keep the register.** -/
theorem commute_cut_truncGate (g : ℝ) (v : E → ℤ) (M : ℕ) (s : ℝ) :
    Commute (cut (register E M)) (truncGate g v M s) := by
  classical
  have h : Commute (cut (register E M)) (truncCell g v M) := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    have hmem : ∀ x y : E → ℤ, x ∈ cell v M → y ∈ cell v M → (∀ e, v e = 0 → x e = y e) →
        x ∈ register E M → y ∈ register E M := fun x y _ hy he hx e ↦ by
      by_cases h0 : v e = 0
      · rw [← he e h0]
        exact hx e
      · exact hy e h0
    have hT : ∀ χ : ℓ²(E → ℤ, ℂ), truncCell g v M χ x =
        cut (cell v M) (cellEnergy g v (cut (cell v M) χ)) x := fun χ ↦ rfl
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hT]
    by_cases hx : x ∈ cell v M
    · have hy : ∀ y : E → ℤ, (∀ e, v e = 0 → x e = y e) →
          cut (cell v M) (cut (register E M) ψ) y =
            if x ∈ register E M then cut (cell v M) ψ y else 0 := fun y he ↦ by
        by_cases hyc : y ∈ cell v M
        · rw [cut_apply_of_mem hyc, cut_apply_of_mem hyc]
          split_ifs with hxr
          · exact cut_apply_of_mem (hmem x y hx hyc he hxr) _
          · exact cut_apply_of_notMem (fun hyr ↦ hxr (hmem y x hyc hx (fun e h0 ↦ (he e h0).symm)
              hyr)) _
        · rw [cut_apply_of_notMem hyc, cut_apply_of_notMem hyc, ite_self]
      rw [cut_apply_of_mem hx, cellEnergy_apply, hy _ fun e h0 ↦ by simp [h0],
        hy _ fun e h0 ↦ by simp [h0]]
      by_cases hxr : x ∈ register E M
      · rw [cut_apply_of_mem hxr, hT, cut_apply_of_mem hx, cellEnergy_apply, ite_eq_left hxr,
          ite_eq_left hxr]
      · rw [cut_apply_of_notMem hxr, ite_eq_right hxr, ite_eq_right hxr, add_zero, mul_zero]
    · rw [cut_apply_of_notMem hx]
      by_cases hxr : x ∈ register E M
      · rw [cut_apply_of_mem hxr, hT, cut_apply_of_notMem hx]
      · rw [cut_apply_of_notMem hxr]
  let : NormedAlgebra ℚ (ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) := .restrictScalars ℚ ℂ _
  exact ((h.smul_right _).smul_right _).exp_right

/-! ### One step of the product formula with truncated links -/

/-- **One step of the product formula on the register**: the phases of the links, the gates of the
plaquettes with truncated links in the order of the list `l`, and the phases of the links. -/
def truncStep (f : (E → ℤ) → ℝ) (g : ℝ) (w : P → E → ℤ) (l : List P) (M : ℕ) (τ : ℝ) :
    ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  phase f (τ / 2) * (l.map fun p ↦ truncGate g (w p) M τ).prod * phase f (τ / 2)

omit [Fintype P] in
theorem norm_prod_truncGate_apply (l : List P) (M : ℕ) (τ : ℝ) (ψ : ℓ²(E → ℤ, ℂ)) :
    ‖(l.map fun p ↦ truncGate g (w p) M τ).prod ψ‖ = ‖ψ‖ := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, norm_truncGate_apply, ih]

omit [Fintype P] in
theorem norm_truncStep_apply (f : (E → ℤ) → ℝ) (l : List P) (M : ℕ) (τ : ℝ)
    (ψ : ℓ²(E → ℤ, ℂ)) : ‖truncStep f g w l M τ ψ‖ = ‖ψ‖ := by
  rw [truncStep, mul_apply_eq_comp, mul_apply_eq_comp, norm_phase_apply,
    norm_prod_truncGate_apply, norm_phase_apply]

theorem cut_phase {X : Type*} (B : Set X) (f : X → ℝ) (s : ℝ) (ψ : ℓ²(X, ℂ)) :
    cut B (phase f s ψ) = phase f s (cut B ψ) := lp.ext <| funext fun x ↦ by
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx, phase_apply, phase_apply, cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, phase_apply, cut_apply_of_notMem hx, mul_zero]

omit [Fintype P] in
/-- **The circuit acts on the register**: a state of the register stays in it. -/
theorem commute_cut_truncStep (f : (E → ℤ) → ℝ) (l : List P) (M : ℕ) (τ : ℝ) :
    Commute (cut (register E M)) (truncStep f g w l M τ) := by
  have h1 : Commute (cut (register E M)) (phase f (τ / 2)) :=
    ContinuousLinearMap.ext fun ψ ↦ cut_phase _ _ _ ψ
  have h2 : Commute (cut (register E M)) (l.map fun p ↦ truncGate g (w p) M τ).prod :=
    Commute.list_prod_right _ _ fun A hA ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hA
      exact commute_cut_truncGate g (w p) M τ
  exact (h1.mul_right h2).mul_right h1

/-- **The error of one step with truncated links.** Let the list `l` contain every plaquette once,
in any order, and let the flux of every link be at least `a` with amplitude at most `η` in the
state `φ`. Then the step with links truncated at `|x_e| < a + D + 1` differs from the exact step
`e^{-i τ A / 2} e^{-i τ Σ_p h_p} e^{-i τ A / 2}` on `φ` by at most
`(2 |P| √q τ / g²) (exp(sinh(1) n τ / g² - D) ‖φ‖ + η)`. -/
theorem norm_truncStep_sub_le [Fintype E] (f : (E → ℤ) → ℝ) (hw : IsSparse w n q) {τ : ℝ}
    (hτ : 0 ≤ τ) {η : ℝ} (hη0 : 0 ≤ η) {a D : ℕ} {φ : ℓ²(E → ℤ, ℂ)}
    (hη : ∀ e, ‖cut {x | (a : ℤ) ≤ |x e|} φ‖ ≤ η) {l : List P} (hl : l.Nodup)
    (hl' : ∀ p, p ∈ l) :
    ‖truncStep f g w l (a + D + 1) τ φ - strangStep f (∑ p, cellEnergy g (w p)) τ φ‖ ≤
      Fintype.card P * (2 * (g ^ 2)⁻¹ *
        (√q * (Real.exp (Real.sinh 1 * (n * τ / g ^ 2) - D) * ‖φ‖ + η)) * τ) := by
  classical
  have hprod : (l.map fun p ↦ cellGate g (w p) τ).prod = expI (∑ p, cellEnergy g (w p)) τ := by
    rw [prod_cellGate_eq τ hl, cellGates]
    simp only [hl', ite_true]
    rw [← Finset.smul_sum, expI_smul, mul_one]
  have hcard : l.length = Fintype.card P := by
    rw [← List.toFinset_card_of_nodup hl, ← Finset.card_univ]
    congr 1
    ext p
    simp [hl']
  have h := norm_prod_truncGate_sub_le (g := g) hw hτ hη0 (a := a) (D := D)
    (φ := phase f (τ / 2) φ) (fun e ↦ by
      rw [cut_phase, norm_phase_apply]
      exact hη e) hl
  rw [norm_phase_apply, hprod, hcard] at h
  rw [truncStep, strangStep_apply, mul_apply_eq_comp, mul_apply_eq_comp, ← map_sub,
    norm_phase_apply]
  exact h

end UniformTrotter

end LGT
