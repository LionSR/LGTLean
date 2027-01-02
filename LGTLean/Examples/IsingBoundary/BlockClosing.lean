/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockMesh
import LGTLean.Examples.IsingBoundary.BlockSpin
import LGTLean.Examples.IsingCriticalFlux

/-!
# A gap of the even states forces long-range order when the criterion fails

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. For a normalized ground state `v` with energy `E₀`,
`groundPair L a b i x y = ⟨v, Z_x Z_y v⟩` and
`groundTwo L a b i J Φ Ψ = ⟨Φ v, e^{−J (H − E₀)} Ψ v⟩`, where `i` is an index of the largest
eigenvalue of `M` and `oneSign p = Z_p`. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²`
for every real function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins,
and orthogonal to an eigenvector for the largest eigenvalue `Λ` of `M`.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

Suppose that the criterion fails, and let `J, R ≥ 1` be integers with `4R ≤ L`, `12aJ ≤ R` and
`1728abJ² ≤ R`. Then some pair `p, q` has a two-time correlation larger than `1/(1024 R²)` at
separation `J`. By Griffiths' inequality its square is at most the two-time correlation of two even
observables, and if the even gap is at least `g`, this is at most `⟨v, Z_x Z_y v⟩² + e^{−gJ}` for
every pair `x, y`. For `J` large enough, depending on `g`, all pair correlations are therefore
larger than `1/(2048 R²)`. All estimates refer to one torus, so `R` and `J` can be fixed while `L`
grows.

## Main results

* `LGT.Ising.Boundary.exists_large_groundTwo`: a large two-time correlation.
* `LGT.Ising.Boundary.groundTwo_sq_le_pair`: the consequence of the even gap.
* `LGT.Ising.Boundary.order_of_even_gap`: the bound on all pairs for given `J` and `R`.
* `LGT.Ising.Boundary.uniform_order_of_even_gap`: a lower bound independent of `L`.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2

variable {L : ℕ} [NeZero L] {a b β g : ℝ} {R J : ℕ}

local notation "D" => boxSites L 0 (3 * R)
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem capacity {x y a b r j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hj : 1 ≤ j) (h₁ : 12 * a * j ≤ r) (h₂ : 1728 * a * b * j ^ 2 ≤ r)
    (he : r ^ 3 / 2 ≤ 4 * (2 * j + 1) * a * x + 2 * r * y)
    (hx : x ≤ y + 2 * b * j * (3 * r) ^ 2) :
    81 / 1024 * r ^ 2 < y := by
  by_contra! h
  have hj' : 0 ≤ j := by linarith
  have hy : 0 ≤ 81 / 1024 * r ^ 2 + 2 * b * j * (3 * r) ^ 2 := by positivity
  have h₃ : 4 * (2 * j + 1) * a ≤ 12 * a * j := by
    linarith only [mul_le_mul_of_nonneg_left hj ha]
  have h₄ := mul_le_mul_of_nonneg_left (hx.trans (add_le_add_left h _))
    (show 0 ≤ 4 * (2 * j + 1) * a by positivity)
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right h₃ hy)
  linarith only [he, h₅, mul_le_mul_of_nonneg_left h hr.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg r), mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),
    pow_pos hr 3]

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that `HasFiniteCriterion a β` fails. For integers
`J, R ≥ 1` with `4R ≤ L`, `12aJ ≤ R` and `1728abJ² ≤ R` there are sites `p, q` whose correlation in
the ground state at time separation `J` is larger than `1/(1024 R²)`. -/
theorem exists_large_groundTwo (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (hr : 0 < R) (hl : 4 * R ≤ L)
    (h₁ : 12 * a * J ≤ R) (h₂ : 1728 * a * b * J ^ 2 ≤ R) :
    ∃ p q : 𝕍, 1 / (1024 * (R : ℝ) ^ 2) < groundTwo L a b i J (oneSign p) (oneSign q) := by
  have hb' : 0 < b := by linarith
  have he := block_ground ha hβ hl hJ hno hb hi
  have hx := sum_groundPair_le (a := a) hb'.le D i (Nat.cast_nonneg J)
  have hd : ((D).card : ℝ) = (3 * (R : ℝ)) ^ 2 := by
    rw [card_boxSites 0 (by omega : 3 * R ≤ L), Nat.sub_zero]
    push_cast
    rfl
  rw [hd] at hx
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hy := capacity ha hb'.le (Nat.cast_pos.mpr hr) hj h₁ h₂ he hx
  by_contra! h
  have hu := sum_le_sum (s := D) fun p _ ↦ sum_le_sum (s := D) fun q _ ↦ h p q
  simp only [sum_const, nsmul_eq_mul, hd] at hu
  exact hy.not_ge (hu.trans (le_of_eq (by field_simp; ring)))

/-- If the gap of the even states is at least `g`, then the square of the correlation of `Z_p` and
`Z_q` at time separation `J ≥ 1` is at most `⟨v, Z_x Z_y v⟩² + e^{−gJ}`, for all sites `p, q, x, y`.
-/
theorem groundTwo_sq_le_pair (ha : 0 ≤ a) (hb : 0 < b) (hgap : HasEvenGap L a b g)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (p q x y : 𝕍) :
    groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 ≤
      groundPair L a b i x y ^ 2 + Real.exp (-(g * J)) := by
  rw [groundTwo_shift hb hi hJ]
  let d := q - p
  refine (sq_groundTwo_le ha hb hi hJ d x y).trans ?_
  have h := hgap.groundTwo_le hb hi (Nat.cast_nonneg J) (Φ := pairSign x y)
    (Ψ := pairSign (d + x) (d + y)) (pairSign_flipAll x y)
    (fun U ↦ (sq_pairSign _ _ U).le) fun U ↦ (sq_pairSign _ _ U).le
  have he : groundPair L a b i (d + x) (d + y) = groundPair L a b i x y := by
    rw [add_comm d x, add_comm d y]
    exact groundPair_symm hb hi (Equiv.addRight d) (isingPotential_add a d) x y
  rw [sq]
  refine le_trans ?_ (le_of_eq (congrArg (fun z ↦ groundPair L a b i x y * z +
    Real.exp (-(g * J))) he))
  exact h

/-- **Order from an even gap.** Suppose that the criterion fails at `a ≥ 0`, `b = −2β > 0`, that
`J, R ≥ 1` satisfy `4R ≤ L`, `12aJ ≤ R` and `1728abJ² ≤ R`, and that the even gap is at least `g`
with `e^{−gJ} ≤ (1/(2048 R²))²`. Then `⟨v, Z_x Z_y v⟩ > 1/(2048 R²)` for all sites `x, y`. -/
theorem order_of_even_gap (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (hr : 0 < R) (hl : 4 * R ≤ L)
    (h₁ : 12 * a * J ≤ R) (h₂ : 1728 * a * b * J ^ 2 ≤ R)
    (hg : HasEvenGap L a b g) (ht : Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2)
    (x y : 𝕍) : 1 / (2048 * (R : ℝ) ^ 2) < groundPair L a b i x y := by
  obtain ⟨p, q, hpq⟩ := exists_large_groundTwo ha hβ hno hb hi hJ hr hl h₁ h₂
  have hb' : 0 < b := by linarith
  have h := (pow_lt_pow_left₀ hpq (by positivity) (by decide : (2 : ℕ) ≠ 0)).trans_le
    (groundTwo_sq_le_pair ha hb' hg hi hJ p q x y)
  have he : 1 / (1024 * (R : ℝ) ^ 2) = 2 * (1 / (2048 * (R : ℝ) ^ 2)) := by
    field_simp
    ring
  rw [he] at h
  by_contra! hcon
  have hu := pow_le_pow_left₀ (groundPair_nonneg ha hb' hi x y) hcon 2
  linarith only [hu, h, ht, sq_nonneg (1 / (2048 * (R : ℝ) ^ 2))]

/-- For `g > 0` there are integers `J, R ≥ 1` with `12aJ ≤ R`, `1728abJ² ≤ R` and
`e^{−gJ} ≤ (1/(2048 R²))²`. They depend on `a`, `b` and `g` only. -/
theorem exists_block_scale (a b : ℝ) (hg : 0 < g) :
    ∃ J R : ℕ, 0 < J ∧ 0 < R ∧ 12 * a * J ≤ R ∧ 1728 * a * b * J ^ 2 ≤ R ∧
      Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 := by
  obtain ⟨J, ht, h₁, h₂, hj⟩ :=
    ((eventually_pow_mul_exp_lt 12 hg (by norm_num : (0 : ℝ) < 1 / 4194304)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12 * a))).and
        ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1728 * a * b))).and
          (eventually_ge_atTop 1)))).exists
  have hj' : (1 : ℝ) ≤ J := by exact_mod_cast hj
  let R := J ^ 3
  have hr : 0 < R := by unfold R; positivity
  have h₁' : 12 * a * J ≤ R := by
    rw [show (R : ℝ) = J ^ 3 by unfold R; push_cast; rfl]
    have h₃ : (J : ℝ) ^ 2 ≤ J ^ 3 := pow_le_pow_right₀ hj' (by norm_num)
    exact le_trans (by rw [sq]; gcongr) h₃
  have h₂' : 1728 * a * b * J ^ 2 ≤ R := by
    rw [show (R : ℝ) = J ^ 3 by unfold R; push_cast; rfl]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (J : ℝ))]
  have ht' : Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    unfold R
    push_cast
    linarith only [ht]
  exact ⟨J, R, hj, hr, h₁', h₂', ht'⟩

/-- If the criterion fails at `a ≥ 0`, `b = −2β > 0`, then for every `g > 0` there is `ε > 0` such
that, for all sufficiently large `L`, an even gap of at least `g` on the torus of width `L` implies
`⟨v, Z_x Z_y v⟩ > ε` for all sites `x, y`, in every ground state `v`. -/
theorem uniform_order_of_even_gap (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], HasEvenGap L a b g →
      ∀ i, (∀ j, (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues j ≤
        (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues i) →
        ∀ x y, ε < groundPair L a b i x y := by
  obtain ⟨J, R, hj, hr, h₁', h₂', ht'⟩ := exists_block_scale a b hg
  refine ⟨1 / (2048 * (R : ℝ) ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * R)] with L hl _ hgap i hi x y
  exact order_of_even_gap ha hβ hno hb hi hj hr hl h₁' h₂' hgap ht' x y

end LGT.Ising.Boundary
