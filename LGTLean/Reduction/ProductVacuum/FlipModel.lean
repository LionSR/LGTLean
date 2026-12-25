/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.PerimeterLaw
import LGTLean.Reduction.ProductVacuum.SelectionRule

/-!
# Signs with flips on sets of sites

On every site `a` of a finite set there is a sign `x_a = ±1`. For sets `S_i` of sites consider

`(H φ)(x) = h Σ_a (1 - x_a) φ(x) - J Σ_i φ(x with the signs in S_i flipped)`

(`LGT.ProductVacuum.flipHam`). Both the electric and the magnetic picture of a `ℤ₂` lattice gauge
theory are of this form. For small `J/h` the model is a weak perturbation of the state with all
signs one. If a set `S_i` has at most `k` sites, a site is in at most `d` sets, and
`e |J| d (k + 1) ≤ ρ h` with `ρ < 1`, then:

* the ground state `ψ` is unique, with a gap at least `h` (`LGT.ProductVacuum.isFlipGround`);
* **an area law for flips** (`LGT.ProductVacuum.IsWeakFlip.norm_sum_flip_le`): let `D` be a set of
  sites and let `𝒥` be a finite set of indices such that for every `j ∈ 𝒥` there is a set of sites
  that meets `D` and `S_j` in an odd number of sites and the other sets `S_i` in an even number. The
  expectation value of the flip of `D` is at most `2 e^{|D|/k} ρ^{|𝒥|}`;
* **a perimeter law for products of signs** (`LGT.ProductVacuum.IsWeakFlip.exp_le_norm_sum_signs`),
  under the stronger condition `e · e^{2k} |J| d (k + 1) ≤ ρ h`: the expectation value of
  `∏_{a ∈ A} x_a` is at least `exp(-(K/k) n)`, with `n` the number of the sets `S_i` that meet `A`
  in an odd number of sites, and `K` a bound of the sums `Σ_a ρ^{dist(a, b)}`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped ComplexOrder Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {S : ι → Finset α}

/-- The configuration of signs that is `-1` on `D`. -/
def flipSign (D : Finset α) : α → ℤˣ := fun a ↦ if a ∈ D then -1 else 1

/-- The product of the signs in `A`. -/
def signs (A : Finset α) (x : α → ℤˣ) : ℤˣ := ∏ a ∈ A, x a

omit [Fintype α] [DecidableEq α] in
theorem signs_mul (A : Finset α) (x y : α → ℤˣ) : signs A (x * y) = signs A x * signs A y :=
  Finset.prod_mul_distrib

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem signs_one (A : Finset α) : signs A (1 : α → ℤˣ) = 1 := Finset.prod_const_one

omit [Fintype α] in
theorem signs_flipSign (A D : Finset α) : signs A (flipSign D) = (-1) ^ (A ∩ D).card := by
  rw [signs, ← Finset.prod_const, ← Finset.filter_mem_eq_inter, Finset.prod_filter]
  rfl

omit [Fintype α] in
theorem flipSign_mul_self (D : Finset α) : flipSign D * flipSign D = 1 :=
  funext fun _ ↦ Int.units_mul_self _

variable (S) in
/-- **The Hamiltonian with flips**:
`(H φ)(x) = h Σ_a (1 - x_a) φ(x) - J Σ_i φ(x with the signs in S_i flipped)`. -/
def flipHam (h J : ℝ) (φ : (α → ℤˣ) → ℂ) (x : α → ℤˣ) : ℂ :=
  (h * ∑ a, (1 - ((x a : ℤ) : ℂ))) * φ x - J * ∑ i, φ (x * flipSign (S i))

variable (S) in
/-- **A weak perturbation by flips**: `h > 0`, `0 < ρ < 1`, a set has at most `k ≥ 1` sites, a site
is in at most `d` sets, and `e · e^{t k} |J| d (k + 1) ≤ ρ h`, with `t ≥ 0`. -/
structure IsWeakFlip (h J ρ t : ℝ) (k d : ℕ) : Prop where
  pos : 0 < ρ
  lt_one : ρ < 1
  field_pos : 0 < h
  tilt_nonneg : 0 ≤ t
  one_le : 1 ≤ k
  card_le : ∀ i, (S i).card ≤ k
  degree_le : ∀ a, (Finset.univ.filter fun i ↦ a ∈ S i).card ≤ d
  weak : Real.exp 1 * (Real.exp (t * k) * |J|) * d * (k + 1) ≤ ρ * h

omit [Fintype α] in
/-- The condition without the factor `e^{t k}`. -/
theorem IsWeakFlip.zero {h J ρ t : ℝ} {k d : ℕ} (hw : IsWeakFlip S h J ρ t k d) :
    IsWeakFlip S h J ρ 0 k d where
  __ := hw
  tilt_nonneg := le_rfl
  weak := by
    refine le_trans ?_ hw.weak
    have h1 : Real.exp (0 * k) ≤ Real.exp (t * k) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hw.tilt_nonneg (Nat.cast_nonneg k))
    gcongr

/-! ### The model as an interaction -/

/-- The matrix of the flip of the signs in `D`. -/
def flipMat (D : Finset α) : Matrix (Config fun _ : α ↦ ℤˣ) (Config fun _ : α ↦ ℤˣ) ℂ :=
  .of fun x y ↦ if x = y * flipSign D then 1 else 0

theorem flipMat_mulVec (D : Finset α) (φ : (α → ℤˣ) → ℂ) (x : α → ℤˣ) :
    (flipMat D *ᵥ φ) x = φ (x * flipSign D) := by
  have h1 : ∀ y : α → ℤˣ, x = y * flipSign D ↔ y = x * flipSign D := fun y ↦ by
    constructor <;> rintro rfl <;> rw [mul_assoc, flipSign_mul_self, mul_one]
  change ∑ y, (if x = y * flipSign D then (1 : ℂ) else 0) * φ y = _
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype α] in
private theorem mul_flipSign_apply (D : Finset α) (y : α → ℤˣ) (a : α) :
    (y * flipSign D) a = if a ∈ D then -y a else y a := by
  rw [Pi.mul_apply, flipSign]
  split_ifs <;> simp

theorem flipMat_mem (D : Finset α) : flipMat D ∈ supportedOperators (fun _ : α ↦ ℤˣ) D := by
  refine mem_supportedOperators_iff.2 ⟨fun x y ⟨a, ha, hne⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · refine ite_eq_right fun h ↦ hne ?_
    rw [h, mul_flipSign_apply, ite_eq_right ha]
  · have h1 : ∀ x y : α → ℤˣ, (∀ a ∉ D, x a = y a) →
        (x = y * flipSign D ↔ ∀ a ∈ D, x a = -y a) := fun x y h ↦ by
      rw [funext_iff]
      refine ⟨fun h2 a ha ↦ by rw [h2, mul_flipSign_apply, ite_eq_left ha], fun h2 a ↦ ?_⟩
      rw [mul_flipSign_apply]
      split_ifs with ha
      exacts [h2 a ha, h a ha]
    refine if_congr ?_ rfl rfl
    rw [h1 x y hxy, h1 x' y' hxy']
    exact forall₂_congr fun a ha ↦ by rw [hx a ha, hy a ha]

variable (S) in
/-- The flips with the coefficient `-u`. -/
def flipInteraction (u : ℝ) : Interaction (fun _ : α ↦ ℤˣ) S where
  term i := (-(u : ℂ)) • flipMat (S i)
  mem i := Subalgebra.smul_mem _ (flipMat_mem (S i)) _

/-- The energy of a sign. -/
def signEnergy (h : ℝ) (_ : α) (u : ℤˣ) : ℝ := h * (1 - ((u : ℤ) : ℝ))

variable {h J ρ t : ℝ} {k d : ℕ}

theorem flipHam_eq (hρ : ρ ≠ 0) (φ : (α → ℤˣ) → ℂ) :
    flipHam S h J φ = (Matrix.diagonal (fun x ↦ (energy (signEnergy h) x : ℂ)) +
      (coupled (flipInteraction S (J / ρ)) fun _ ↦ (ρ : ℂ)).hamiltonian) *ᵥ φ := by
  funext x
  have h1 : (coupled (flipInteraction S (J / ρ)) fun _ ↦ (ρ : ℂ)).hamiltonian *ᵥ φ =
      ∑ i, (ρ : ℂ) • (-((J / ρ : ℝ) : ℂ)) • (flipMat (S i) *ᵥ φ) := by
    rw [Interaction.hamiltonian, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coupled_term, Matrix.smul_mulVec]
    congr 1
    exact Matrix.smul_mulVec _ _ _
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, h1, Finset.sum_apply, flipHam,
    sub_eq_add_neg, energy]
  congr 1
  · simp only [signEnergy, ← Finset.mul_sum]
    push_cast
    rfl
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, flipMat_mulVec, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp

private theorem isHermitian (S : ι → Finset α) (h J ρ : ℝ) :
    (Matrix.diagonal (fun x ↦ (energy (signEnergy (α := α) h) x : ℂ)) +
      (coupled (flipInteraction S (J / ρ)) fun _ ↦ (ρ : ℂ)).hamiltonian).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ ?_
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ ?_)
    exact Complex.conj_ofReal _
  · rw [Matrix.IsHermitian, Interaction.hamiltonian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Matrix.ext fun x y ↦ ?_
    have h1 : y = x * flipSign (S i) ↔ x = y * flipSign (S i) := by
      constructor <;> rintro rfl <;> rw [mul_assoc, flipSign_mul_self, mul_one]
    change star ((ρ : ℂ) * (-((J / ρ : ℝ) : ℂ) * if y = x * flipSign (S i) then 1 else 0)) =
      (ρ : ℂ) * (-((J / ρ : ℝ) : ℂ) * if x = y * flipSign (S i) then 1 else 0)
    simp only [h1, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    split_ifs <;> simp

omit [Fintype ι] in
private theorem column_sum (u : ℝ) (i : ι) (y : α → ℤˣ) :
    ∑ x, ‖(flipInteraction S u).term i x y‖ ≤ |u| := by
  have h1 : ∀ x, ‖(flipInteraction S u).term i x y‖ =
      if x = y * flipSign (S i) then |u| else 0 := fun x ↦ by
    change ‖-(u : ℂ) * if x = y * flipSign (S i) then 1 else 0‖ = _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

namespace IsWeakFlip

omit [Fintype α] in
private theorem isWeakCoupling (hw : IsWeakFlip S h J ρ t k d) :
    IsWeakCoupling (X := fun _ : α ↦ ℤˣ) 1 (signEnergy h) S (2 * h)
      (Real.exp (t * k) * |J / ρ|) k d where
  energy_vacuum a := by simp [signEnergy]
  le_energy a u hu := by
    have h1 : u = -1 := (Int.units_eq_one_or u).resolve_left hu
    rw [h1, signEnergy]
    push_cast
    linarith
  gap_pos := by linarith [hw.field_pos]
  card_support_le := hw.card_le
  one_le := hw.one_le
  card_terms_le a := by
    convert hw.degree_le a
  nonneg := by positivity
  weak := by
    have h1 := hw.weak
    rw [abs_div, abs_of_pos hw.pos]
    have h2 : 2 * Real.exp 1 * (Real.exp (t * k) * (|J| / ρ)) * d * (k + 1) =
        2 * (Real.exp 1 * (Real.exp (t * k) * |J|) * d * (k + 1) / ρ) := by ring
    rw [h2]
    have h3 := (div_le_iff₀' hw.pos).2 h1
    linarith

private theorem isWeakPerturbation (hw : IsWeakFlip S h J ρ 0 k d) :
    IsWeakPerturbation (X := fun _ : α ↦ ℤˣ) 1 (signEnergy h) (flipInteraction S (J / ρ)) (2 * h)
      |J / ρ| k d where
  toIsWeakCoupling := by
    have h1 := hw.isWeakCoupling
    rwa [zero_mul, Real.exp_zero, one_mul] at h1
  column_sum_le := column_sum _

omit [Fintype α] in
private theorem norm_coupling (hw : IsWeakFlip S h J ρ t k d) :
    ‖fun _ : ι ↦ (ρ : ℂ)‖ ≤ ρ :=
  (pi_norm_le_iff_of_nonneg hw.pos.le).2 fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hw.pos.le]

end IsWeakFlip

/-! ### The ground state -/

variable (S) in
/-- **The ground state** `ψ` of the model, with `ψ(1) = 1`: the vacuum dressed by the solution of
the cluster equation. -/
def flipGround (h J ρ : ℝ) : (α → ℤˣ) → ℂ :=
  WithLp.ofLp (NormedSpace.exp (creation (.trivial 1) (dressing (X := fun _ : α ↦ ℤˣ) 1
    (signEnergy h) (flipInteraction S (J / ρ)) fun _ ↦ (ρ : ℂ))) (ket 1))

variable (S) in
/-- **`ψ` is the unique ground state** of the model, with the energy `E₀` and a gap at least `δ`. -/
structure IsFlipGround (h J E₀ δ : ℝ) (ψ : (α → ℤˣ) → ℂ) : Prop where
  apply_one : ψ 1 = 1
  eq : flipHam S h J ψ = (E₀ : ℂ) • ψ
  eq_smul : ∀ φ, flipHam S h J φ = (E₀ : ℂ) • φ → φ = φ 1 • ψ
  gap : ∀ (lam : ℂ) φ, φ ≠ 0 → flipHam S h J φ = lam • φ → lam ≠ E₀ →
    ∃ r : ℝ, lam = r ∧ E₀ + δ ≤ r

/-- **The ground state is unique, with a gap at least `h`.** -/
theorem isFlipGround (hw : IsWeakFlip S h J ρ 0 k d) :
    ∃ E₀ : ℝ, IsFlipGround S h J E₀ h (flipGround S h J ρ) := by
  have h0 := hw.isWeakPerturbation
  have hin := h0.isWeakPerturbationIn
  have hc1 : ‖fun _ : ι ↦ (ρ : ℂ)‖ < 1 := hw.norm_coupling.trans_lt hw.lt_one
  have hD := ((hin.isClusterSolution_dressing hc1).isDressing
    (hin.withCouplings hc1.le)).isDressedVacuum
  have hH := isHermitian S h J ρ
  have hE := hD.ofReal_re hH
  obtain ⟨E, hD, hE⟩ : ∃ E : ℂ, IsDressedVacuum (X := fun _ : α ↦ ℤˣ) 1 _ _ _ E _ ∧
    ((E.re : ℝ) : ℂ) = E := ⟨_, hD, hE⟩
  refine ⟨E.re, hD.apply_vacuum, ?_, fun φ hφ ↦ hD.eq_smul φ ?_, fun lam φ hφ0 hφ hne ↦ ?_⟩
  · rw [flipHam_eq hw.pos.ne', hE]
    exact hD.mulVec_eq
  · rw [← flipHam_eq hw.pos.ne', hφ, hE]
  · rw [flipHam_eq hw.pos.ne'] at hφ
    have h1 := hD.gap lam φ hφ0 hφ fun h ↦ hne (h.trans hE.symm)
    have h2 : ((lam.re : ℝ) : ℂ) = lam := by
      have h3 : star φ ⬝ᵥ φ ≠ 0 := fun h ↦ hφ0 (dotProduct_star_self_eq_zero.1 h)
      have h4 : star lam = lam := by
        have h5 := congrArg (star φ ⬝ᵥ ·) hφ
        simp only [dotProduct_smul, smul_eq_mul] at h5
        have h6 := congrArg star h5
        rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec, h5,
          star_mul', ← Matrix.star_dotProduct] at h6
        exact (mul_right_cancel₀ h3 h6).symm
      exact Complex.conj_eq_iff_re.1 h4
    refine ⟨lam.re, h2.symm, le_trans ?_ h1⟩
    have h7 := h0.weak
    have h8 : (1 : ℝ) ≤ k := by exact_mod_cast hw.one_le
    have h9 : 0 ≤ 2 * Real.exp 1 * |J / ρ| * d := by positivity
    have h10 : 2 * Real.exp 1 * |J / ρ| * d * 2 ≤ 2 * h :=
      (mul_le_mul_of_nonneg_left (by linarith) h9).trans h7
    linarith

omit [Fintype α] [Fintype ι] in
theorem signs_mul_flipSign_of_even {A D : Finset α} (h : Even (A ∩ D).card) (x : α → ℤˣ) :
    signs A (x * flipSign D) = signs A x := by
  rw [signs_mul, signs_flipSign, h.neg_one_pow, mul_one]

/-- **Symmetries**: a product of signs that all flips preserve is one on the ground state. -/
theorem IsFlipGround.eq_zero_of_signs_ne {E₀ δ : ℝ} {ψ : (α → ℤˣ) → ℂ}
    (hψ : IsFlipGround S h J E₀ δ ψ) {A : Finset α} (hA : ∀ i, Even (A ∩ S i).card) {x : α → ℤˣ}
    (hx : signs A x ≠ 1) : ψ x = 0 := by
  set φ : (α → ℤˣ) → ℂ := fun x ↦ (((signs A x : ℤˣ) : ℤ) : ℂ) * ψ x
  have h1 : flipHam S h J φ = (E₀ : ℂ) • φ := by
    funext y
    have h2 := congrFun hψ.eq y
    have h3 : flipHam S h J φ y = (((signs A y : ℤˣ) : ℤ) : ℂ) * flipHam S h J ψ y := by
      simp only [flipHam, φ, signs_mul_flipSign_of_even (hA _), ← Finset.mul_sum]
      ring
    rw [h3, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have h4 := congrFun (hψ.eq_smul φ h1) x
  have h5 : signs A x = -1 := (Int.units_eq_one_or _).resolve_left hx
  simp only [φ, h5, signs_one, hψ.apply_one, Pi.smul_apply, smul_eq_mul] at h4
  push_cast at h4
  have h6 : (2 : ℂ) * ψ x = 0 := by linear_combination -h4
  exact (mul_eq_zero.1 h6).resolve_left two_ne_zero

/-! ### The two laws -/

/-- The expectation value of a matrix in the ground state. -/
private theorem dotProduct_flipGround (hw : IsWeakFlip S h J ρ 0 k d)
    (O : Matrix (Config fun _ : α ↦ ℤˣ) (Config fun _ : α ↦ ℤˣ) ℂ) :
    ‖star (flipGround S h J ρ) ⬝ᵥ (O *ᵥ flipGround S h J ρ)‖ =
      (∑ x, ‖flipGround S h J ρ x‖ ^ 2) * ‖vacuumExpectation (X := fun _ : α ↦ ℤˣ) 1 (signEnergy h)
        (flipInteraction S (J / ρ)) (fun _ ↦ (ρ : ℂ)) O‖ := by
  have hin := hw.isWeakPerturbation.isWeakPerturbationIn
  have hc1 : ‖fun _ : ι ↦ (ρ : ℂ)‖ < 1 := hw.norm_coupling.trans_lt hw.lt_one
  have h1 := (hin.isClusterSolution_dressing hc1).expectation_eq_of_isHermitian
    (hin.withCouplings hc1.le) (isHermitian S h J ρ) O
  have h2 : star (flipGround S h J ρ) ⬝ᵥ flipGround S h J ρ =
      ((∑ x, ‖flipGround S h J ρ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  change ‖star (flipGround S h J ρ) ⬝ᵥ (O *ᵥ flipGround S h J ρ)‖ = _
  rw [flipGround] at h2 ⊢
  rw [h1, h2, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rfl

/-- **The perimeter law for products of signs.** Let `lev a b` be a distance of the sites that
varies in `b` by at most one on every set `S_i`, with `Σ_a ρ^{lev a b} ≤ K`. If
`e · e^{2k} |J| d (k + 1) ≤ ρ h`, the expectation value of `∏_{a ∈ A} x_a` in the ground state is
at least `exp(-(K/k) n)`, with `n` the number of the sets `S_i` that meet `A` in an odd number of
sites. -/
theorem IsWeakFlip.exp_le_norm_sum_signs (hw : IsWeakFlip S h J ρ 2 k d) {lev : α → α → ℕ} {K : ℝ}
    (hlev0 : ∀ a, lev a a = 0) (hlev : ∀ a, IsLevel S (lev a)) (hK0 : 0 ≤ K)
    (hK : ∀ b, ∑ a, ρ ^ lev a b ≤ K) (A : Finset α) :
    Real.exp (-(K / k * (Finset.univ.filter fun i ↦ Odd (A ∩ S i).card).card)) *
        ∑ x, ‖flipGround S h J ρ x‖ ^ 2 ≤
      ‖∑ x, star (flipGround S h J ρ x) *
        ((((signs A x : ℤˣ) : ℤ) : ℂ) * flipGround S h J ρ x)‖ := by
  classical
  let μ : ∀ _ : α, ℤˣ → ℂ := fun a u ↦ if a ∈ A then ((u : ℤ) : ℂ) else 1
  have hμ : IsSiteFactor (X := fun _ : α ↦ ℤˣ) 1 μ := by
    refine ⟨fun a ↦ by simp [μ], fun a u ↦ ?_⟩
    simp only [μ]
    split_ifs
    · exact_mod_cast u.ne_zero
    · exact one_ne_zero
  have hμ1 : ∀ a u, ‖μ a u‖ = 1 := fun a u ↦ by
    simp only [μ]
    split_ifs
    · rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    · exact norm_one
  have hprod : ∀ x : α → ℤˣ, siteProd μ x = (((signs A x : ℤˣ) : ℤ) : ℂ) := fun x ↦ by
    simp only [siteProd, μ, signs, Finset.prod_ite_mem, Finset.univ_inter]
    push_cast
    rfl
  have h1 := exp_neg_card_le_norm_vacuumExpectation (o := (1 : α → ℤˣ)) (column_sum (J / ρ))
    hw.isWeakCoupling hw.pos hw.lt_one hw.norm_coupling (isHermitian S h J ρ) hμ hμ1 hlev0 hlev hK
  have h2 : (Finset.univ.filter fun i ↦ (conjDiag hμ (flipInteraction S (J / ρ))).term i ≠
      (flipInteraction S (J / ρ)).term i).card ≤
      (Finset.univ.filter fun i ↦ Odd (A ∩ S i).card).card := by
    refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
    by_contra h3
    rw [Nat.not_odd_iff_even] at h3
    refine (Finset.mem_filter.1 hi).2 (Matrix.ext fun x y ↦ ?_)
    rw [conjDiag_term]
    change _ * (-((J / ρ : ℝ) : ℂ) * if x = y * flipSign (S i) then 1 else 0) =
      -((J / ρ : ℝ) : ℂ) * if x = y * flipSign (S i) then 1 else 0
    split_ifs with h4
    · rw [hprod, hprod, h4, signs_mul_flipSign_of_even h3, div_self, one_mul]
      exact_mod_cast (signs A y).ne_zero
    · rw [mul_zero, mul_zero]
  have h3 := dotProduct_flipGround hw.zero (Matrix.diagonal (siteProd μ))
  have h4 : star (flipGround S h J ρ) ⬝ᵥ (Matrix.diagonal (siteProd μ) *ᵥ flipGround S h J ρ) =
      ∑ x, star (flipGround S h J ρ x) *
        ((((signs A x : ℤˣ) : ℤ) : ℂ) * flipGround S h J ρ x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.mulVec_diagonal, Pi.star_apply, hprod]
  rw [← h4, h3, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h1)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h5 : ((Finset.univ.filter fun i ↦ (conjDiag hμ (flipInteraction S (J / ρ))).term i ≠
      (flipInteraction S (J / ρ)).term i).card : ℝ) ≤
      (Finset.univ.filter fun i ↦ Odd (A ∩ S i).card).card := by exact_mod_cast h2
  gcongr

/-- **The area law for flips.** Let `𝒥` be a set of indices such that for every `j ∈ 𝒥` there is a
set `R` of sites that meets `D` and `S_j` in an odd number of sites, and the other sets `S_i` in an
even number. If `e |J| d (k + 1) ≤ ρ h`, the expectation value of the flip of `D` in the ground
state is at most `2 e^{|D|/k} ρ^{|𝒥|}`. -/
theorem IsWeakFlip.norm_sum_flip_le (hw : IsWeakFlip S h J ρ 0 k d) {D : Finset α} {𝒥 : Finset ι}
    (h𝒥 : ∀ j ∈ 𝒥, ∃ R : Finset α, Odd (R ∩ D).card ∧ ∀ i, i ≠ j → Even (R ∩ S i).card) :
    ‖∑ x, star (flipGround S h J ρ x) * flipGround S h J ρ (x * flipSign D)‖ ≤
      2 * Real.exp (D.card / k) * ρ ^ 𝒥.card * ∑ x, ‖flipGround S h J ρ x‖ ^ 2 := by
  classical
  have hin := hw.isWeakPerturbation.isWeakPerturbationIn
  have h1 := dotProduct_flipGround hw (flipMat D)
  have h2 : star (flipGround S h J ρ) ⬝ᵥ (flipMat D *ᵥ flipGround S h J ρ) =
      ∑ x, star (flipGround S h J ρ x) * flipGround S h J ρ (x * flipSign D) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [flipMat_mulVec, Pi.star_apply]
  rw [← h2, h1, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnorm : blockOpNorm 1 (1 : α → ℤˣ) (ofMatrix (flipMat D)) ≤ 1 := by
    refine blockOpNorm_le 1 _ zero_le_one fun f ↦ ?_
    rw [one_mul, blockNorm_one_eq, blockNorm_one_eq]
    have h3 : ∀ x, ofMatrix (flipMat D) f x = f (x * flipSign D) := fun x ↦
      (ofMatrix_apply _ f x).trans (flipMat_mulVec D _ x)
    simp only [h3]
    exact (Equiv.sum_comp (Equiv.mulRight (flipSign D)) fun x ↦ ‖f x‖).le
  have h3 := hin.norm_vacuumExpectation_le_pow_of_cells (J := 𝒥)
    (fun i ↦ if hi : i ∈ 𝒥 then some ⟨i, hi⟩ else none) hw.pos hw.lt_one hw.norm_coupling
    (flipMat_mem D) hnorm fun j c' hc' hj ↦ ?_
  · rwa [one_mul, Fintype.card_coe] at h3
  obtain ⟨R, hRD, hR⟩ := h𝒥 j j.property
  have hcj : c' j = 0 := hj j (by simp)
  have hflip : ∀ (D' : Finset α) (x y : α → ℤˣ), x = y * flipSign D' →
      (((signs R x : ℤˣ) : ℤ) : ℂ) = (-1) ^ (R ∩ D').card * (((signs R y : ℤˣ) : ℤ) : ℂ) := by
    rintro D' x y rfl
    rw [signs_mul, signs_flipSign, mul_comm]
    push_cast
    rfl
  refine hin.vacuumExpectation_eq_zero_of_symmetry hc'
    (W := Matrix.diagonal fun x : α → ℤˣ ↦ (((signs R x : ℤˣ) : ℤ) : ℂ)) (ζ := -1) ?_ (fun y ↦ ?_)
    (by norm_num) (Matrix.ext fun x y ↦ ?_)
  · refine Commute.add_right (Matrix.commute_diagonal _ _) (Commute.sum_right _ _ _ fun i _ ↦ ?_)
    rw [coupled_term]
    by_cases hi : i = j
    · rw [hi, hcj, zero_smul]
      exact Commute.zero_right _
    · refine Commute.smul_right (Commute.smul_right (Matrix.ext fun x y ↦ ?_) _) _
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      change _ * (if x = y * flipSign (S i) then (1 : ℂ) else 0) =
        (if x = y * flipSign (S i) then (1 : ℂ) else 0) * _
      split_ifs with h4
      · rw [hflip _ x y h4, (hR i hi).neg_one_pow, one_mul, mul_one]
      · rw [mul_zero, zero_mul]
  · rw [Matrix.diagonal_apply]
    by_cases hy : y = 1
    · rw [hy, ite_eq_left rfl, ite_eq_left rfl]
      simp
    · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]
  · rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    change (if x = y * flipSign D then (1 : ℂ) else 0) * _ =
      -1 * (_ * if x = y * flipSign D then (1 : ℂ) else 0)
    split_ifs with h4
    · rw [hflip _ x y h4, hRD.neg_one_pow]
      ring
    · ring

end ProductVacuum

end LGT

end
