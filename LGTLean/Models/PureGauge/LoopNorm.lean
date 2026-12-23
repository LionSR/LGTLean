/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MagneticGroundSpace
import LGTLean.Reduction.GroupFourierNorm

/-!
# The Fourier algebra norm of a function of the holonomy

The plaquette term of a pure gauge theory with a finite gauge group `G` is a function of the
configuration of group elements on the links, `v(hol_ℓ g)` for a class function `v` and the closed
path `ℓ` around the plaquette. This file bounds its Fourier algebra norm
(`ManyBody.fourierNorm`), the norm in which the plaquette term is a small perturbation of the
electric one in `LGTLean/Models/PureGauge/StrongCouplingGap.lean`.

For a unitary representation `D` of dimension `d` a matrix element of `D(g)` has norm at most one,
so that the character of the holonomy around a loop of `ℓ` links has norm at most `d^ℓ`. For the
four links `g₁ g₂ g₃⁻¹ g₄⁻¹` of a square, as in arXiv:1409.3085v2, `mag` (lines 387–390), the
bound improves to `d³`, which is the value on four distinct links for `D` irreducible: at the two
corners where the orientation of the links changes, the sum over the index of the corner is a
matrix element of `D ⊗ D*` with a vector of norm `√d`. Every function `v` on the group is covered
through the regular representation: the norm of `v(hol_ℓ)` is at most `|G|^{ℓ-1} Σ_h |v(h)|`.

The source has no such estimates; they are the elementary ones of the Fourier algebra of a group.

## Main results

* `LGT.GroupElement.fourierNorm_apply_holonomy_le` — a matrix element of the holonomy of a path.
* `LGT.GroupElement.fourierNorm_trace_holonomy_le` — the character of the holonomy of a loop.
* `LGT.GroupElement.fourierNorm_trace_square_le` — the character of the holonomy of a square.
* `LGT.GroupElement.fourierNorm_comp_holonomy_le` — an arbitrary function of the holonomy.
-/

open ManyBody Finset

noncomputable section

namespace LGT

namespace GroupElement

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] {G : Type*} [Group G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- The rows of a unitary matrix have norm one. -/
theorem sum_norm_sq_row {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (a : n) :
    ∑ b, ‖U a b‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h1 : ((∑ b, ‖U a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h1

/-- The columns of a unitary matrix have norm one. -/
theorem sum_norm_sq_col {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (b : n) :
    ∑ a, ‖U a b‖ ^ 2 = 1 := by
  have h := sum_norm_sq_row (Unitary.star_mem hU) b
  simpa [Matrix.star_apply] using h

/-- A matrix element of a unitary representation has norm at most one. -/
theorem fourierNorm_apply_le_one (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (p : Γ →* G) (a b : n) :
    fourierNorm (fun x ↦ D (p x) a b) ≤ 1 := by
  have h := fourierNorm_le_of_eq_sum (F := fun x ↦ D (p x) a b)
    (a := fun g i ↦ D (p g⁻¹) i b) (b := fun x i ↦ D (p x) a i) (α := 1) (β := 1)
    (fun g x ↦ by
      rw [map_mul, map_mul, Matrix.mul_apply]
      exact sum_congr rfl fun i _ ↦ mul_comm _ _)
    zero_le_one zero_le_one (fun g ↦ by rw [sum_norm_sq_col (hD _), one_pow])
    (fun x ↦ by rw [sum_norm_sq_row (hD _), one_pow])
  rwa [mul_one] at h

/-- A matrix element of the inverse has norm at most one. -/
theorem fourierNorm_apply_inv_le_one (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (p : Γ →* G)
    (a b : n) : fourierNorm (fun x ↦ D (p x)⁻¹ a b) ≤ 1 := by
  have h := fourierNorm_le_of_eq_sum (F := fun x ↦ D (p x)⁻¹ a b)
    (a := fun g i ↦ D (p g) a i) (b := fun x i ↦ D (p x)⁻¹ i b) (α := 1) (β := 1)
    (fun g x ↦ by
      rw [map_mul, mul_inv_rev, map_inv, inv_inv, map_mul, Matrix.mul_apply])
    zero_le_one zero_le_one (fun g ↦ by rw [sum_norm_sq_row (hD _), one_pow])
    (fun x ↦ by rw [sum_norm_sq_col (hD _), one_pow])
  rwa [mul_one] at h

/-- Two links of opposite orientation meeting at a corner: a matrix element of `D(g g'⁻¹)` has norm
at most `√d`. -/
theorem fourierNorm_apply_mul_inv_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (p q : Γ →* G)
    (a b : n) : fourierNorm (fun x ↦ D (p x * (q x)⁻¹) a b) ≤ √(Fintype.card n) := by
  have h := fourierNorm_le_of_eq_sum (F := fun x ↦ D (p x * (q x)⁻¹) a b)
    (a := fun g (i : n × n) ↦ D ((p g)⁻¹ * q g) i.1 i.2)
    (b := fun x i ↦ D (p x) a i.1 * D (q x)⁻¹ i.2 b) (α := √(Fintype.card n)) (β := 1)
    (fun g x ↦ by
      have h1 : p (x * g⁻¹) * (q (x * g⁻¹))⁻¹ = p x * ((p g)⁻¹ * q g) * (q x)⁻¹ := by
        simp only [map_mul, map_inv]
        group
      rw [h1, map_mul, map_mul D (p x), Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring)
    (Real.sqrt_nonneg _) zero_le_one
    (fun g ↦ by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Fintype.sum_prod_type]
      simp only [sum_norm_sq_row (hD _), sum_const, card_univ, nsmul_eq_mul, mul_one, le_refl])
    (fun x ↦ by
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow]
      simp [← mul_sum, sum_norm_sq_row (hD _), sum_norm_sq_col (hD _)])
  rwa [mul_one] at h

/-- Two links of opposite orientation meeting at a corner, in the other order. -/
theorem fourierNorm_apply_inv_mul_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (p q : Γ →* G)
    (a b : n) : fourierNorm (fun x ↦ D ((q x)⁻¹ * p x) a b) ≤ √(Fintype.card n) := by
  have h := fourierNorm_le_of_eq_sum (F := fun x ↦ D ((q x)⁻¹ * p x) a b)
    (a := fun g (i : n × n) ↦ D (q g) a i.1 * D (p g)⁻¹ i.2 b)
    (b := fun x i ↦ D ((q x)⁻¹ * p x) i.1 i.2) (α := 1) (β := √(Fintype.card n))
    (fun g x ↦ by
      have h1 : (q (x * g⁻¹))⁻¹ * p (x * g⁻¹) = q g * ((q x)⁻¹ * p x) * (p g)⁻¹ := by
        simp only [map_mul, map_inv]
        group
      rw [h1, map_mul, map_mul D (q g), Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring)
    zero_le_one (Real.sqrt_nonneg _)
    (fun x ↦ by
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow]
      simp [← mul_sum, sum_norm_sq_row (hD _), sum_norm_sq_col (hD _)])
    (fun g ↦ by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Fintype.sum_prod_type]
      simp only [sum_norm_sq_row (hD _), sum_const, card_univ, nsmul_eq_mul, mul_one, le_refl])
  rwa [one_mul] at h

variable {V E : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] {Λ : Lattice V E}

/-- **The character of the holonomy of a square** `g₁ g₂ g₃⁻¹ g₄⁻¹`, the plaquette of
arXiv:1409.3085v2, `mag` (lines 387–390), has norm at most `d³` for a unitary representation of
dimension `d`. -/
theorem fourierNorm_trace_square_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (e₁ e₂ e₃ e₄ : E) :
    fourierNorm (fun g : E → G ↦ (D (g e₁ * g e₂ * (g e₃)⁻¹ * (g e₄)⁻¹)).trace) ≤
      (Fintype.card n : ℝ) ^ 3 := by
  let ev : E → (E → G) →* G := Pi.evalMonoidHom fun _ ↦ G
  have h1 : (fun g : E → G ↦ (D (g e₁ * g e₂ * (g e₃)⁻¹ * (g e₄)⁻¹)).trace) =
      ∑ a, ∑ b, (fun g ↦ D (ev e₂ g * (ev e₃ g)⁻¹) a b) *
        fun g ↦ D ((ev e₄ g)⁻¹ * ev e₁ g) b a := by
    funext g
    rw [show g e₁ * g e₂ * (g e₃)⁻¹ * (g e₄)⁻¹ = g e₁ * ((g e₂ * (g e₃)⁻¹) * (g e₄)⁻¹) by group,
      map_mul, Matrix.trace_mul_comm, ← map_mul,
      show g e₂ * (g e₃)⁻¹ * (g e₄)⁻¹ * g e₁ = (g e₂ * (g e₃)⁻¹) * ((g e₄)⁻¹ * g e₁) by group,
      map_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
    rfl
  rw [h1]
  calc _ ≤ ∑ _a : n, ∑ _b : n, √(Fintype.card n : ℝ) * √(Fintype.card n) := by
        refine (fourierNorm_sum_le _ _).trans (sum_le_sum fun a _ ↦
          (fourierNorm_sum_le _ _).trans (sum_le_sum fun b _ ↦ (fourierNorm_mul_le _ _).trans ?_))
        exact mul_le_mul (fourierNorm_apply_mul_inv_le hD _ _ a b)
          (fourierNorm_apply_inv_mul_le hD _ _ b a) (fourierNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **A matrix element of the holonomy of a path** of `ℓ` links has norm at most `d^{ℓ-1}`, for a
unitary representation of dimension `d`. -/
theorem fourierNorm_apply_holonomy_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    ∀ {x y : V} (q : Λ.Path x y) (a b : n),
      fourierNorm (fun g : E → G ↦ D (q.holonomy g) a b) ≤
        (Fintype.card n : ℝ) ^ (q.length - 1) := by
  have hstep : ∀ {x y : V} (q : Λ.Path x y) (u : (E → G) → G)
      (_ : ∀ a b, fourierNorm (fun g ↦ D (u g) a b) ≤ 1)
      (_ : ∀ a b, fourierNorm (fun g : E → G ↦ D (q.holonomy g) a b) ≤
        (Fintype.card n : ℝ) ^ (q.length - 1)) (a b : n),
      fourierNorm (fun g ↦ D (u g * q.holonomy g) a b) ≤ (Fintype.card n : ℝ) ^ q.length := by
    intro x y q u hu hq a b
    have h0 : q.length = 0 → ∀ g : E → G, q.holonomy g = 1 := by
      cases q <;> simp [Lattice.Path.length, Lattice.Path.holonomy]
    by_cases hl : q.length = 0
    · simp only [h0 hl, mul_one, hl, pow_zero]
      exact hu a b
    · have h1 : (fun g ↦ D (u g * q.holonomy g) a b) =
          ∑ k, (fun g ↦ D (u g) a k) * fun g ↦ D (q.holonomy g) k b := by
        funext g
        simp [map_mul, Matrix.mul_apply]
      rw [h1]
      calc _ ≤ ∑ _k : n, 1 * (Fintype.card n : ℝ) ^ (q.length - 1) :=
            (fourierNorm_sum_le _ _).trans (sum_le_sum fun k _ ↦ (fourierNorm_mul_le _ _).trans
              (mul_le_mul (hu a k) (hq k b) (fourierNorm_nonneg _) zero_le_one))
        _ = _ := by
            rw [sum_const, card_univ, nsmul_eq_mul, one_mul, ← pow_succ',
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hl)]
  intro x y q
  induction q with
  | nil v =>
    intro a b
    simpa [Lattice.Path.holonomy, Lattice.Path.length] using
      fourierNorm_apply_le_one hD (1 : (E → G) →* G) a b
  | forward e q ih =>
    exact hstep q (fun g ↦ g e)
      (fourierNorm_apply_le_one hD (Pi.evalMonoidHom (fun _ : E ↦ G) e)) ih
  | backward e q ih =>
    exact hstep q (fun g ↦ (g e)⁻¹)
      (fourierNorm_apply_inv_le_one hD (Pi.evalMonoidHom (fun _ : E ↦ G) e)) ih

/-- **The character of the holonomy of a loop** of `ℓ ≥ 1` links has norm at most `d^ℓ`, for a
unitary representation of dimension `d`. -/
theorem fourierNorm_trace_holonomy_le (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {x : V}
    (q : Λ.Path x x) (hq : q.length ≠ 0) :
    fourierNorm (fun g : E → G ↦ (D (q.holonomy g)).trace) ≤ (Fintype.card n : ℝ) ^ q.length := by
  have h1 : (fun g : E → G ↦ (D (q.holonomy g)).trace) =
      ∑ a, fun g ↦ D (q.holonomy g) a a := by
    funext g
    simp [Matrix.trace]
  rw [h1]
  calc _ ≤ ∑ _a : n, (Fintype.card n : ℝ) ^ (q.length - 1) :=
        (fourierNorm_sum_le _ _).trans (sum_le_sum fun a _ ↦ fourierNorm_apply_holonomy_le hD q a a)
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← pow_succ',
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]

/-- **An arbitrary function of the holonomy** of a path of `ℓ` links has norm at most
`|G|^{ℓ-1} Σ_h |v(h)|`: the indicator of `hol = h` is a matrix element of the regular
representation. -/
theorem fourierNorm_comp_holonomy_le (v : G → ℂ) {x y : V} (q : Λ.Path x y) :
    fourierNorm (fun g : E → G ↦ v (q.holonomy g)) ≤
      (Fintype.card G : ℝ) ^ (q.length - 1) * ∑ h, ‖v h‖ := by
  have h1 : (fun g : E → G ↦ v (q.holonomy g)) =
      ∑ h, v h • fun g ↦ regularRep ℂ G (q.holonomy g) h 1 := by
    funext g
    simp [regularRep]
  rw [h1, mul_sum]
  refine (fourierNorm_sum_le _ _).trans (sum_le_sum fun h _ ↦ ?_)
  rw [fourierNorm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (fourierNorm_apply_holonomy_le (regularRep_mem_unitaryGroup G) q h 1) (norm_nonneg _)

end GroupElement

end LGT

end
