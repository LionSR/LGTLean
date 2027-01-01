/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusHeight
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The Poisson equation on the torus and the energy of a flux

On the `L × L` torus the lattice Laplacian is `Δ f(x) = Σ_i (f(x + e_i) + f(x - e_i) - 2 f(x))`.

*The solution.* With `D(k) = 4 - 2 cos(2π k₁ / L) - 2 cos(2π k₂ / L)`, the function
`S(x) = Σ_y Q(y) Σ_{k ≠ 0} e^{2πi k·(x - y) / L} / D(k)` satisfies `-Δ S = L² Q - Σ_y Q(y)`
(`LGT.SquareTorus.neg_laplacian_fourierSum`). For total charge zero the multiple `c S` therefore
solves `-Δ φ = Q` exactly for `c = 1 / L²` (`LGT.SquareTorus.neg_laplacian_smul_fourierSum_iff`).

**Local fix (Poisson prefactor):** the source prints the prefactor `1 / L`, for `φ` and for `ε`.
See `docs/paper-gaps/bezc20_coulomb_energy.tex`.

*The decomposition.* A real flux `T` is the sum of minus the gradient of the solution of
`-Δ φ = div T`, the curl of a solution of `-Δ ε = rot T` and its mean in either direction
(`LGT.SquareTorus.eq_coulombField_add_curl_add_meanField`). The three parts are orthogonal, so that
`Σ_e (T + curl n)_e² = L² (m₁² + m₂²) + Σ_e (∇φ)_e² +
  Σ_p Σ_i (n_p + ε_p - n_{p - e_i} - ε_{p - e_i})²`
(`LGT.SquareTorus.sum_sq_add_curl`).

**Local fix (square of the Coulomb field):** the source prints the second term without the square.
The sum `Σ_e (∇φ)_e` is zero for every `φ` (`LGT.SquareTorus.sum_coulombField`), while the sum of
the squares is positive unless there are no charges (`LGT.SquareTorus.sum_sq_coulombField_pos`). See
`docs/paper-gaps/bezc20_coulomb_energy.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, appendix `appformulation`, lines
617–699. The source treats two charges on one row; here the flux is arbitrary.

## Main definitions

* `LGT.SquareTorus.laplacian`, `LGT.SquareTorus.symbol`, `LGT.SquareTorus.fourierSum`.
* `LGT.SquareTorus.poissonSolution` — the solution `L⁻² S` of the Poisson equation.
* `LGT.SquareTorus.coulombField`, `LGT.SquareTorus.meanField`, `LGT.SquareTorus.mean`.

## Main results

* `LGT.SquareTorus.neg_laplacian_fourierSum`, `LGT.SquareTorus.neg_laplacian_smul_fourierSum_iff`,
  `LGT.SquareTorus.neg_laplacian_poissonSolution`.
* `LGT.SquareTorus.eq_coulombField_add_curl_add_meanField` — the decomposition.
* `LGT.SquareTorus.sum_sq_add_curl` — the energy.
-/

open Finset

noncomputable section

namespace LGT

namespace SquareTorus

variable {L : ℕ}

/-! ### The Laplacian -/

/-- The lattice Laplacian on the torus. Source: arXiv:2006.10038v2, lines 627–630. -/
def laplacian {X : Type*} [AddCommGroup X] (f : ZMod L × ZMod L → X) (v : ZMod L × ZMod L) : X :=
  (f (v.1 + 1, v.2) - f v - (f v - f (v.1 - 1, v.2))) +
    (f (v.1, v.2 + 1) - f v - (f v - f (v.1, v.2 - 1)))

/-- The flux around the plaquettes of a curl: `rot curl n = -Δ n`. Source: arXiv:2006.10038v2,
lines 646–651. -/
theorem rot_curl {X : Type*} [AddCommGroup X] (n : ZMod L × ZMod L → X) (v : ZMod L × ZMod L) :
    rot (curl n) v = -laplacian n v := by
  simp only [rot, curl_horizontal, curl_vertical, laplacian, add_sub_cancel_right]
  abel

/-- **The Coulomb field** `-∇⁺ φ` of a potential on the vertices. Source: arXiv:2006.10038v2,
`gradient_nabla`, lines 618–621. -/
def coulombField (φ : ZMod L × ZMod L → ℝ) : (ZMod L × ZMod L) × Bool → ℝ
  | (v, false) => -(φ (v.1 + 1, v.2) - φ v)
  | (v, true) => -(φ (v.1, v.2 + 1) - φ v)

/-- The constant flux `m.1` on the horizontal and `m.2` on the vertical links. -/
def meanField (m : ℝ × ℝ) : (ZMod L × ZMod L) × Bool → ℝ
  | (_, false) => m.1
  | (_, true) => m.2

theorem rot_coulombField (φ : ZMod L × ZMod L → ℝ) (v : ZMod L × ZMod L) :
    rot (coulombField φ) v = 0 := by
  simp only [rot, coulombField]
  ring

variable [NeZero L]

/-- The Coulomb field has the divergence `-Δ φ`. Source: arXiv:2006.10038v2, lines 622–630. -/
theorem divergence_coulombField (φ : ZMod L × ZMod L → ℝ) (v : ZMod L × ZMod L) :
    (squareTorus L).divergence (coulombField φ) v = -laplacian φ v := by
  simp only [divergence_apply, coulombField, laplacian, sub_add_cancel]
  ring

/-! ### The Fourier sum -/

/-- The symbol `D(k) = 4 - 2 cos(2π k₁ / L) - 2 cos(2π k₂ / L)` of minus the Laplacian. -/
def symbol (k : ZMod L × ZMod L) : ℝ :=
  4 - 2 * Real.cos (2 * Real.pi * k.1.val / L) - 2 * Real.cos (2 * Real.pi * k.2.val / L)

theorem cos_eq_one_iff (j : ZMod L) :
    Real.cos (2 * Real.pi * j.val / L) = 1 ↔ j = 0 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  constructor
  · intro h
    have h1 : 2 * Real.pi * j.val / L < 2 * Real.pi := by
      rw [div_lt_iff₀ hL]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt j)) Real.two_pi_pos
    have h0 : 0 ≤ 2 * Real.pi * j.val / L := by positivity
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) h1).mp h
    rw [div_eq_zero_iff, mul_eq_zero, or_iff_left hL.ne', or_iff_right Real.two_pi_pos.ne',
      Nat.cast_eq_zero, ZMod.val_eq_zero] at this
    exact this
  · rintro rfl
    simp

/-- The symbol vanishes at `k = 0` only. -/
theorem symbol_ne_zero {k : ZMod L × ZMod L} (hk : k ≠ 0) : symbol k ≠ 0 := fun h ↦ by
  have h1 := Real.cos_le_one (2 * Real.pi * k.1.val / L)
  have h2 := Real.cos_le_one (2 * Real.pi * k.2.val / L)
  rw [symbol] at h
  exact hk (Prod.ext ((cos_eq_one_iff _).mp (by linarith)) ((cos_eq_one_iff _).mp (by linarith)))

theorem stdAddChar_add_neg (j : ZMod L) :
    ZMod.stdAddChar j + ZMod.stdAddChar (-j) =
      ((2 * Real.cos (2 * Real.pi * j.val / L) : ℝ) : ℂ) := by
  have h : ZMod.stdAddChar j = Complex.exp ((2 * Real.pi * j.val / L : ℝ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [AddChar.map_neg_eq_inv, h, ← Complex.exp_neg, ← neg_mul]
  push_cast
  rw [Complex.two_cos]

/-- The character `e^{2πi k·x / L}` of the torus. -/
def wave (k x : ZMod L × ZMod L) : ℂ :=
  ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

/-- A character is an eigenfunction of the Laplacian. -/
theorem neg_laplacian_wave (k x : ZMod L × ZMod L) :
    -laplacian (wave k) x = symbol k * wave k x := by
  have h1 : wave k (x.1 + 1, x.2) = ZMod.stdAddChar k.1 * wave k x := by
    rw [wave, wave, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : wave k (x.1 - 1, x.2) = ZMod.stdAddChar (-k.1) * wave k x := by
    rw [wave, wave, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h3 : wave k (x.1, x.2 + 1) = ZMod.stdAddChar k.2 * wave k x := by
    rw [wave, wave, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h4 : wave k (x.1, x.2 - 1) = ZMod.stdAddChar (-k.2) * wave k x := by
    rw [wave, wave, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hs : (symbol k : ℂ) = 4 - (ZMod.stdAddChar k.1 + ZMod.stdAddChar (-k.1)) -
      (ZMod.stdAddChar k.2 + ZMod.stdAddChar (-k.2)) := by
    rw [stdAddChar_add_neg, stdAddChar_add_neg, symbol]
    push_cast
    ring
  rw [laplacian, h1, h2, h3, h4, hs]
  ring

/-- **Orthogonality of the characters**: `Σ_k e^{2πi k·x / L} = L² δ_{x,0}`. -/
theorem sum_wave (x : ZMod L × ZMod L) :
    ∑ k, wave k x = if x = 0 then (L : ℂ) ^ 2 else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod L) (ψ := ZMod.stdAddChar (N := L))
  simp only [wave, AddChar.map_add_eq_mul, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
    h _ (ZMod.isPrimitive_stdAddChar L), ZMod.card]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;> simp [h1, h2, Prod.ext_iff, sq]

theorem wave_comm (k x : ZMod L × ZMod L) : wave k x = wave x k := by
  rw [wave, wave, mul_comm k.1, mul_comm k.2]

theorem wave_add_right (k x y : ZMod L × ZMod L) : wave k (x + y) = wave k x * wave k y := by
  simp only [wave, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem sum_wave_right (k : ZMod L × ZMod L) :
    ∑ x, wave k x = if k = 0 then (L : ℂ) ^ 2 else 0 := by
  simp only [wave_comm k, sum_wave]

/-- **The Fourier sum of the Poisson equation**,
`S(x) = Σ_y Q(y) Σ_{k ≠ 0} e^{2πi k·(x - y) / L} / D(k)`. Source: arXiv:2006.10038v2, lines
632–634, without the prefactor. -/
def fourierSum (Q : ZMod L × ZMod L → ℝ) (x : ZMod L × ZMod L) : ℂ :=
  ∑ y, (Q y : ℂ) * ∑ k ∈ univ.erase 0, wave k (x - y) / symbol k

/-- **The Laplacian of the Fourier sum**: `-Δ S = L² Q - Σ_y Q(y)`. -/
theorem neg_laplacian_fourierSum (Q : ZMod L × ZMod L → ℝ) (x : ZMod L × ZMod L) :
    -laplacian (fourierSum Q) x = L ^ 2 * Q x - ∑ y, (Q y : ℂ) := by
  have h1 : -laplacian (fourierSum Q) x =
      ∑ y, (Q y : ℂ) * ∑ k ∈ univ.erase 0, -laplacian (wave k) (x - y) / symbol k := by
    simp only [laplacian, fourierSum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib,
      ← mul_sub, ← mul_add, ← mul_neg, Prod.fst_sub, Prod.snd_sub]
    refine sum_congr rfl fun y _ ↦ congrArg _ (sum_congr rfl fun k _ ↦ ?_)
    simp only [show ∀ a b : ZMod L × ZMod L, a - b = (a.1 - b.1, a.2 - b.2) from
      fun _ _ ↦ rfl, add_sub_right_comm, sub_right_comm _ (1 : ZMod L)]
    ring
  have h2 : ∀ y, ∑ k ∈ univ.erase 0, -laplacian (wave k) (x - y) / symbol k =
      (if x = y then (L : ℂ) ^ 2 else 0) - 1 := fun y ↦ by
    have h : ∀ k ∈ univ.erase (0 : ZMod L × ZMod L), -laplacian (wave k) (x - y) / symbol k =
        wave k (x - y) := fun k hk ↦ by
      rw [neg_laplacian_wave, mul_div_cancel_left₀]
      exact Complex.ofReal_ne_zero.mpr (symbol_ne_zero (ne_of_mem_erase hk))
    rw [sum_congr rfl h, sum_erase_eq_sub (mem_univ _), sum_wave]
    simp [wave, sub_eq_zero]
  rw [h1]
  simp only [h2, mul_sub, mul_one, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true]
  ring

/-- **The prefactor of the solution**: for charges `Q ≠ 0` of total zero, the multiple `c S` of the
Fourier sum solves the Poisson equation `-Δ φ = Q` exactly when `c = 1 / L²`. The source prints
`c = 1 / L`, which solves it for `L = 1` only. Source: arXiv:2006.10038v2, lines 627–634 and
649–657. -/
theorem neg_laplacian_smul_fourierSum_iff {Q : ZMod L × ZMod L → ℝ} (h0 : ∑ y, Q y = 0)
    (hQ : Q ≠ 0) (c : ℂ) :
    (∀ x, -laplacian (c • fourierSum Q) x = Q x) ↔ c = 1 / (L : ℂ) ^ 2 := by
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have h : ∀ x, -laplacian (c • fourierSum Q) x = c * (L ^ 2 * Q x) := fun x ↦ by
    have h1 := neg_laplacian_fourierSum Q x
    rw [← Complex.ofReal_sum, h0, Complex.ofReal_zero, sub_zero] at h1
    rw [← h1]
    simp only [laplacian, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h]
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hQ
    have hx' : (Q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [eq_div_iff hL]
    exact mul_right_cancel₀ hx' (by rw [mul_assoc, hc x, one_mul])
  · rintro rfl x
    rw [← mul_assoc, one_div_mul_cancel hL, one_mul]

/-- **The printed prefactor `1 / L` fails** for every nonzero charge distribution of total zero as
soon as `L ≠ 1`. -/
theorem not_forall_neg_laplacian_printed (hL : L ≠ 1) {Q : ZMod L × ZMod L → ℝ}
    (h0 : ∑ y, Q y = 0) (hQ : Q ≠ 0) :
    ¬ ∀ x, -laplacian ((1 / (L : ℂ)) • fourierSum Q) x = Q x := by
  rw [neg_laplacian_smul_fourierSum_iff h0 hQ, one_div, one_div, inv_inj, eq_comm, sq,
    mul_eq_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne L)), Nat.cast_eq_one]
  exact hL

/-- **The solution of the Poisson equation**,
`φ(x) = L⁻² Σ_y Q(y) Σ_{k ≠ 0} e^{2πi k·(x - y) / L} / D(k)`. Source: arXiv:2006.10038v2, lines
632–634 and 653–657, with the prefactor corrected. -/
def poissonSolution (Q : ZMod L × ZMod L → ℝ) (x : ZMod L × ZMod L) : ℝ :=
  (1 / (L : ℂ) ^ 2 * fourierSum Q x).re

theorem neg_laplacian_poissonSolution {Q : ZMod L × ZMod L → ℝ} (h0 : ∑ y, Q y = 0)
    (x : ZMod L × ZMod L) : -laplacian (poissonSolution Q) x = Q x := by
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have h : -laplacian (fun x ↦ (1 / (L : ℂ) ^ 2 * fourierSum Q x : ℂ)) x = (Q x : ℂ) := by
    have h1 := neg_laplacian_fourierSum Q x
    rw [← Complex.ofReal_sum, h0, Complex.ofReal_zero, sub_zero] at h1
    have h2 : -laplacian (fun x ↦ (1 / (L : ℂ) ^ 2 * fourierSum Q x : ℂ)) x =
        1 / (L : ℂ) ^ 2 * -laplacian (fourierSum Q) x := by
      simp only [laplacian]
      ring
    rw [h2, h1, ← mul_assoc, one_div_mul_cancel hL, one_mul]
  have h2 := congrArg Complex.re h
  simpa only [poissonSolution, laplacian, Complex.neg_re, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re] using h2

/-! ### Sums over the torus -/

section Shift

variable {X : Type*} [AddCommGroup X] (f : ZMod L × ZMod L → X)

theorem sum_right : ∑ v : ZMod L × ZMod L, f (v.1 + 1, v.2) = ∑ v, f v :=
  Fintype.sum_equiv ((Equiv.addRight 1).prodCongr (Equiv.refl _)) _ _ fun _ ↦ rfl

theorem sum_up : ∑ v : ZMod L × ZMod L, f (v.1, v.2 + 1) = ∑ v, f v :=
  Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.addRight 1)) _ _ fun _ ↦ rfl

theorem sum_left : ∑ v : ZMod L × ZMod L, f (v.1 - 1, v.2) = ∑ v, f v :=
  Fintype.sum_equiv ((Equiv.subRight 1).prodCongr (Equiv.refl _)) _ _ fun _ ↦ rfl

theorem sum_down : ∑ v : ZMod L × ZMod L, f (v.1, v.2 - 1) = ∑ v, f v :=
  Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight 1)) _ _ fun _ ↦ rfl

end Shift

/-- A sum over the links is a sum over the vertices of the two links that start there. -/
theorem sum_links (f : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ e, f e = ∑ v, f (v, false) + ∑ v, f (v, true) := by
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ by rw [Fintype.sum_bool, add_comm]

theorem sum_rot (F : (ZMod L × ZMod L) × Bool → ℝ) : ∑ v, rot F v = 0 := by
  simp only [rot, sum_sub_distrib]
  rw [sum_right fun v ↦ F (v, true), sum_up fun v ↦ F (v, false)]
  ring

/-- Summation by parts: a flux against a Coulomb field is the potential against its divergence. -/
theorem sum_coulombField_mul (φ : ZMod L × ZMod L → ℝ) (F : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ e, coulombField φ e * F e = ∑ v, φ v * (squareTorus L).divergence F v := by
  have h1 := sum_right fun v ↦ φ v * F ((v.1 - 1, v.2), false)
  have h2 := sum_up fun v ↦ φ v * F ((v.1, v.2 - 1), true)
  simp only [add_sub_cancel_right, Prod.mk.eta] at h1 h2
  simp only [sum_links, coulombField, divergence_apply, neg_mul, sub_mul, mul_add, mul_sub,
    sum_neg_distrib, sum_sub_distrib, sum_add_distrib, h1, h2]
  ring

/-- Summation by parts: a flux against a curl is the height against its flux around plaquettes. -/
theorem sum_curl_mul (c : ZMod L × ZMod L → ℝ) (F : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ e, curl c e * F e = ∑ v, c v * rot F v := by
  have h1 := sum_down fun v ↦ c v * F ((v.1, v.2 + 1), false)
  have h2 := sum_left fun v ↦ c v * F ((v.1 + 1, v.2), true)
  simp only [sub_add_cancel, Prod.mk.eta] at h1 h2
  simp only [sum_links, curl_horizontal, curl_vertical, rot, sub_mul, mul_sub, sum_sub_distrib,
    h1, h2]
  ring

/-- **The Coulomb field sums to zero**, for every potential. The Coulomb energy printed at line 697
of arXiv:2006.10038v2, with this sum in place of the sum of the squares, would not depend on the
charges. -/
theorem sum_coulombField (φ : ZMod L × ZMod L → ℝ) : ∑ e, coulombField φ e = 0 := by
  simp only [sum_links, coulombField, sum_neg_distrib, sum_sub_distrib, sum_right φ, sum_up φ,
    sub_self, neg_zero, add_zero]

/-- **The Coulomb energy is positive** in the presence of charges `Q = -Δ φ ≠ 0`. -/
theorem sum_sq_coulombField_pos {φ : ZMod L × ZMod L → ℝ} (h : laplacian φ ≠ 0) :
    0 < ∑ e, coulombField φ e ^ 2 := by
  refine (sum_nonneg fun e _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ h (funext fun v ↦ ?_)
  have hz : coulombField φ = 0 := funext fun e ↦
    pow_eq_zero_iff two_ne_zero |>.mp
      ((sum_eq_zero_iff_of_nonneg fun e _ ↦ sq_nonneg _).mp h0 e (mem_univ e))
  rw [Pi.zero_apply, ← neg_eq_zero, ← divergence_coulombField, hz, Lattice.divergence_zero]

/-- The energy of a curl in the plaquette variables. Source: arXiv:2006.10038v2, the last term of
`Hamiltonianref`, lines 163–172. -/
theorem sum_sq_curl (c : ZMod L × ZMod L → ℝ) :
    ∑ e, curl c e ^ 2 = ∑ p, ((c p - c (p.1 - 1, p.2)) ^ 2 + (c p - c (p.1, p.2 - 1)) ^ 2) := by
  rw [sum_links, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by
    simp only [curl_horizontal, curl_vertical]
    ring

/-! ### The decomposition of a flux -/

/-- The mean of a flux over the links of either direction. -/
def mean (T : (ZMod L × ZMod L) × Bool → ℝ) : ℝ × ℝ :=
  ((∑ v, T (v, false)) / (L : ℝ) ^ 2, (∑ v, T (v, true)) / (L : ℝ) ^ 2)

theorem divergence_meanField (m : ℝ × ℝ) (v : ZMod L × ZMod L) :
    (squareTorus L).divergence (meanField m) v = 0 := by
  simp [divergence_apply, meanField]

/-- **A flux on the torus without charges, without flux around the plaquettes and of mean zero
vanishes.** -/
theorem eq_zero_of_divergence_of_rot {F : (ZMod L × ZMod L) × Bool → ℝ}
    (hd : (squareTorus L).IsDivergenceFree F) (hr : ∀ v, rot F v = 0)
    (h1 : ∑ v, F (v, false) = 0) (h2 : ∑ v, F (v, true) = 0) : F = 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [Fintype.sum_prod_type] at h1
  rw [Fintype.sum_prod_type_right] at h2
  simp only [sum_horizontal_eq hd, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_eq_zero,
    hL, false_or] at h1
  simp only [sum_vertical_eq hd, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_eq_zero,
    hL, false_or] at h2
  obtain ⟨n, rfl⟩ := exists_eq_curl hd (Prod.ext h1 h2)
  have h := sum_curl_mul n (curl n)
  simp only [hr, mul_zero, sum_const_zero] at h
  exact funext fun e ↦ mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_self_nonneg _).mp h e (mem_univ e))

/-- **The decomposition of a flux**: with `-Δ φ = div T` and `-Δ ε = rot T`, a real flux `T` is
the Coulomb field `-∇φ` plus the curl of `ε` plus the mean of `T`. Source: arXiv:2006.10038v2,
lines 680–685. -/
theorem eq_coulombField_add_curl_add_meanField {T : (ZMod L × ZMod L) × Bool → ℝ}
    {φ ε : ZMod L × ZMod L → ℝ} (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) :
    T = coulombField φ + curl ε + meanField (mean T) := by
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hc := sum_right φ
  have hc' := sum_up φ
  have he := sum_down ε
  have he' := sum_left ε
  rw [← sub_eq_zero]
  refine eq_zero_of_divergence_of_rot (fun v ↦ ?_) (fun v ↦ ?_) ?_ ?_
  · rw [Lattice.divergence_sub, Lattice.divergence_add, Lattice.divergence_add,
      divergence_coulombField, hφ, isDivergenceFree_curl ε v, divergence_meanField]
    ring
  · have h1 := rot_curl ε v
    have h2 := rot_coulombField φ v
    rw [hε] at h1
    simp only [rot, Pi.sub_apply, Pi.add_apply, meanField] at h1 h2 ⊢
    linear_combination -h1 - h2
  · simp only [Pi.sub_apply, Pi.add_apply, coulombField, curl_horizontal, meanField, mean,
      sum_sub_distrib, sum_add_distrib, sum_neg_distrib, hc, he, sum_const, card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, ← sq, Nat.cast_pow]
    rw [mul_div_cancel₀ _ hL]
    ring
  · simp only [Pi.sub_apply, Pi.add_apply, coulombField, curl_vertical, meanField, mean,
      sum_sub_distrib, sum_add_distrib, sum_neg_distrib, hc', he', sum_const, card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, ← sq, Nat.cast_pow]
    rw [mul_div_cancel₀ _ hL]
    ring

/-- **The energy of a flux in the plaquette variables**: with `-Δ φ = div T` and `-Δ ε = rot T`,
`Σ_e (T + curl n)_e² = L² (m₁² + m₂²) + Σ_e (∇φ)_e² +
  Σ_p Σ_i (n_p - n_{p - e_i} + ε_p - ε_{p - e_i})²`, `m` the mean of `T`. Source:
arXiv:2006.10038v2, lines 690–699, with the square of the Coulomb field, and for an arbitrary flux
`T` in place of the string between two charges. -/
theorem sum_sq_add_curl {T : (ZMod L × ZMod L) × Bool → ℝ} {φ ε : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) (n : ZMod L × ZMod L → ℝ) :
    ∑ e, (T + curl n) e ^ 2 =
      (L : ℝ) ^ 2 * ((mean T).1 ^ 2 + (mean T).2 ^ 2) + ∑ e, coulombField φ e ^ 2 +
        ∑ p, ((n p - n (p.1 - 1, p.2) + ε p - ε (p.1 - 1, p.2)) ^ 2 +
          (n p - n (p.1, p.2 - 1) + ε p - ε (p.1, p.2 - 1)) ^ 2) := by
  set m := mean T
  set G : (ZMod L × ZMod L) × Bool → ℝ := curl (n + ε) + meanField m with hG
  have hT : T + curl n = coulombField φ + G := by
    rw [hG, map_add]
    conv_lhs => rw [eq_coulombField_add_curl_add_meanField hφ hε]
    abel
  have h1 : ∑ e, coulombField φ e * G e = 0 := by
    rw [sum_coulombField_mul]
    refine sum_eq_zero fun v _ ↦ ?_
    rw [hG, Lattice.divergence_add, isDivergenceFree_curl _ v, divergence_meanField, add_zero,
      mul_zero]
  have h2 : ∑ e, curl (n + ε) e * meanField m e = 0 := by
    rw [sum_curl_mul]
    exact sum_eq_zero fun v _ ↦ by simp [rot, meanField]
  have h3 : ∑ e : (ZMod L × ZMod L) × Bool, meanField m e ^ 2 =
      (L : ℝ) ^ 2 * (m.1 ^ 2 + m.2 ^ 2) := by
    simp only [sum_links, meanField, sum_const, card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have h4 := sum_sq_curl (n + ε)
  calc ∑ e, (T + curl n) e ^ 2
      = ∑ e, coulombField φ e ^ 2 +
          2 * ∑ e, coulombField φ e * G e +
          (∑ e, curl (n + ε) e ^ 2 + 2 * ∑ e, curl (n + ε) e * meanField m e +
            ∑ e : (ZMod L × ZMod L) × Bool, meanField m e ^ 2) := by
        rw [hT]
        simp only [hG, mul_sum, ← sum_add_distrib, Pi.add_apply]
        exact sum_congr rfl fun e _ ↦ by ring
    _ = _ := by
        rw [h1, h2, h3, h4]
        simp only [Pi.add_apply]
        have : ∀ a b c d : ℝ, a + b - (c + d) = a - c + b - d := fun a b c d ↦ by ring
        simp only [this]
        ring

/-- **The Coulomb lower bound**: every flux with the divergence `-Δ φ` has at least the energy of
the Coulomb field. -/
theorem sum_sq_coulombField_le {T : (ZMod L × ZMod L) × Bool → ℝ} {φ : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v) :
    ∑ e, coulombField φ e ^ 2 ≤ ∑ e, T e ^ 2 := by
  have h := sum_sq_add_curl hφ (neg_laplacian_poissonSolution (sum_rot T)) 0
  rw [map_zero, add_zero] at h
  rw [h, add_right_comm]
  exact le_add_of_nonneg_left (by positivity)

/-- The Fourier components `x_k = L⁻¹ Σ_p e^{ip·k} x_p` of a vector on the plaquettes. Source:
arXiv:2006.10038v2, line 194. -/
def fourier (x : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L) : ℂ :=
  (L : ℂ)⁻¹ * ∑ p, wave k p * x p

end SquareTorus

end LGT

end
