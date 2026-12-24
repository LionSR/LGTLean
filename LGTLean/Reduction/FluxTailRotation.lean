/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTailBasis

/-!
# From the tail of one component to the tail of the length

Let `N` be an operator that is diagonal in an orthonormal basis, with eigenvalues `n(x)`, and let
`Θ_a`, `a = 0, 1, 2`, be unitary operators such that

`Σ_a (Θ_a† N Θ_a)² = C`

is diagonal with eigenvalues `c(x) ≥ n(x)²` and commutes with the `Θ_a`. For the angular momentum
`N = 2 L_z`, the `Θ_a` rotate the three axes to the third and `C = 4 L²`. Then for every
square-summable `ψ` and every `R > 0`

`Σ_{c ≥ R} |ψ|² ≤ 4 Σ_a Σ_{4 n² ≥ R} |Θ_a ψ|²`

(`LGT.FluxTail.norm_sq_cut_le_rotation`): a vector operator that is long has a long component. If
the `Θ_a` are symmetries of a Hamiltonian `H`, they map a low-energy window of `H` to a low-energy
window (`LGT.FluxTail.IsWindow.map`). A tail bound for the single coordinate `n` in every window is
therefore a tail bound for the length `c` (`LGT.FluxTail.norm_sq_cut_le_of_symmetry`), and no
bound for the other components is needed.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.diagOp` — the diagonal operator of a real function.
* `LGT.FluxTail.weightSum` — `Σ_x w(x) |y(x)|²` for a state of finite support.

## Main results

* `LGT.FluxTail.IsWindow.map` — symmetries preserve low-energy windows.
* `LGT.FluxTail.norm_sq_cut_le_rotation` — the length is bounded by the three rotated components.
* `LGT.FluxTail.norm_sq_cut_le_of_symmetry` — the tail of the length.
-/

open scoped ENNReal ComplexConjugate lp
open ManyBody

noncomputable section

namespace LGT

namespace FluxTail

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-! ### Diagonal operators -/

/-- **The diagonal operator** of a real function on the basis. -/
def diagOp (w : X → ℝ) : Module.End ℂ M :=
  b.constr ℂ fun x ↦ (w x : ℂ) • b x

@[simp]
theorem diagOp_basis (w : X → ℝ) (x : X) : diagOp b w (b x) = (w x : ℂ) • b x :=
  b.constr_basis ℂ _ x

theorem repr_diagOp (w : X → ℝ) (y : M) (x : X) :
    b.repr (diagOp b w y) x = w x * b.repr y x :=
  repr_of_diagonal (a := fun x ↦ (w x : ℂ)) (diagOp_basis b w) y x

variable {b}

/-- An operator that commutes with a diagonal operator commutes with its functions. -/
theorem commute_diagOp_comp {Θ : Module.End ℂ M} {c : X → ℝ} (h : Commute (diagOp b c) Θ)
    (f : ℝ → ℝ) : Commute (diagOp b fun x ↦ f (c x)) Θ := by
  refine b.ext fun x ↦ b.repr.injective (Finsupp.ext fun x' ↦ ?_)
  have h1 := congrArg (fun T : Module.End ℂ M ↦ b.repr (T (b x)) x') h.eq
  simp only [Module.End.mul_apply, repr_diagOp, diagOp_basis, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at h1 ⊢
  by_cases h0 : b.repr (Θ (b x)) x' = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [show c x' = c x by exact_mod_cast mul_right_cancel₀ h0 h1]

variable (b) in
/-- `Σ_x w(x) |y(x)|²` for a state `y` of finite support. -/
def weightSum (w : X → ℝ) (y : M) : ℝ :=
  ∑ x ∈ (b.repr y).support, w x * ‖b.repr y x‖ ^ 2

theorem weightSum_eq (w : X → ℝ) {y : M} {S : Finset X} (hS : (b.repr y).support ⊆ S) :
    weightSum b w y = ∑ x ∈ S, w x * ‖b.repr y x‖ ^ 2 :=
  Finset.sum_subset hS fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.1 hx]

theorem weightSum_mono {w w' : X → ℝ} (h : ∀ x, w x ≤ w' x) (y : M) :
    weightSum b w y ≤ weightSum b w' y :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (h x) (by positivity)

theorem weightSum_add (w w' : X → ℝ) (y : M) :
    weightSum b (fun x ↦ w x + w' x) y = weightSum b w y + weightSum b w' y := by
  simp only [weightSum, add_mul, Finset.sum_add_distrib]

theorem weightSum_smul (r : ℝ) (w : X → ℝ) (y : M) :
    weightSum b (fun x ↦ r * w x) y = r * weightSum b w y := by
  simp only [weightSum, Finset.mul_sum, mul_assoc]

theorem weightSum_diagOp (w f : X → ℝ) (y : M) :
    weightSum b w (diagOp b f y) = weightSum b (fun x ↦ f x ^ 2 * w x) y := by
  have hS : (b.repr (diagOp b f y)).support ⊆ (b.repr y).support := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, repr_diagOp] at hx
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hx)
  rw [weightSum_eq w hS, weightSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [repr_diagOp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem re_basisInner_diagOp (w : X → ℝ) (y : M) :
    (basisInner b y (diagOp b w y)).re = weightSum b w y := by
  rw [basisInner_eq_sum b subset_rfl, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [repr_diagOp, Complex.star_def, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Unitary operators -/

section Isometry

variable {Θ Θ' : Module.End ℂ M}

theorem norm_toL2_of_isAdjoint (h : IsAdjoint b Θ Θ') (h1 : Θ' * Θ = 1) (y : M) :
    ‖toL2 b (Θ y)‖ = ‖toL2 b y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2, h,
    ← Module.End.mul_apply, h1, Module.End.one_apply]

theorem isBoundedBy_of_isAdjoint (h : IsAdjoint b Θ Θ') (h1 : Θ' * Θ = 1) :
    IsBoundedBy b Θ 1 := fun y ↦ by
  rw [norm_toL2_of_isAdjoint h h1, one_mul]

theorem norm_extend_of_isAdjoint (h : IsAdjoint b Θ Θ') (h1 : Θ' * Θ = 1) (ψ : ℓ²(X, ℂ)) :
    ‖extend b Θ ψ‖ = ‖ψ‖ := by
  refine (denseRange_toL2 b).induction_on (p := fun ψ ↦ ‖extend b Θ ψ‖ = ‖ψ‖) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
  rw [extend_toL2 (isBoundedBy_of_isAdjoint h h1), norm_toL2_of_isAdjoint h h1]

/-- **Symmetries preserve low-energy windows**: if `Θ` is unitary and commutes with `H`, the image
under `Θ` of a low-energy window of `H` is a low-energy window. -/
theorem IsWindow.map {H : Module.End ℂ M} {W : Submodule ℂ ℓ²(X, ℂ)} {E₀ ω : ℝ}
    (hW : IsWindow (actL2 b H) W E₀ ω) (h : IsAdjoint b Θ Θ') (h1 : Θ' * Θ = 1)
    (h1' : Θ * Θ' = 1) (hH : Commute Θ H) :
    IsWindow (actL2 b H) (W.map (extend b Θ).toLinearMap) E₀ ω := by
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨φ, hφ, hle, heq⟩ := hW ψ hψ
  refine ⟨extend b Θ φ, ⟨φ, hφ, rfl⟩, ?_, fun x ↦ ?_⟩
  · simpa only [ContinuousLinearMap.coe_coe, norm_extend_of_isAdjoint h h1] using hle
  have hb := isBoundedBy_of_isAdjoint h h1
  have hb' := isBoundedBy_of_isAdjoint h.symm h1'
  -- the equation for `H ψ` in the weak form, on all states of finite support
  have hweak : ∀ y : M, inner ℂ (toL2 b (H y)) ψ =
      inner ℂ (toL2 b y) (φ + (E₀ : ℂ) • ψ) := fun y ↦ by
    have hx : ∀ x, inner ℂ (toL2 b (H (b x))) ψ = inner ℂ (toL2 b (b x)) (φ + (E₀ : ℂ) • ψ) :=
      fun x ↦ by
        rw [inner_toL2_basis, lp.coeFn_add, Pi.add_apply, heq, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, sub_add_cancel]
        rfl
    refine Submodule.span_induction (p := fun y _ ↦ inner ℂ (toL2 b (H y)) ψ =
      inner ℂ (toL2 b y) (φ + (E₀ : ℂ) • ψ)) ?_ ?_ (fun y z _ _ hy hz ↦ ?_)
      (fun c y _ hy ↦ ?_) (b.mem_span y)
    · rintro _ ⟨x, rfl⟩
      exact hx x
    · simp
    · rw [map_add, map_add, map_add, inner_add_left, inner_add_left, hy, hz]
    · rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_left, hy]
  have hmove : ∀ (y : M) (χ : ℓ²(X, ℂ)), inner ℂ (toL2 b y) (extend b Θ χ) =
      inner ℂ (toL2 b (Θ' y)) χ := fun y χ ↦ by
    rw [← extend_toL2 hb', ← adjoint_extend zero_le_one hb h,
      ContinuousLinearMap.adjoint_inner_left]
  have hH' : Θ' * H = H * Θ' := by
    calc Θ' * H = Θ' * H * (Θ * Θ') := by rw [h1', mul_one]
      _ = Θ' * (H * Θ) * Θ' := by simp only [mul_assoc]
      _ = Θ' * Θ * H * Θ' := by rw [← hH.eq]; simp only [mul_assoc]
      _ = H * Θ' := by rw [h1, one_mul]
  have key : actL2 b H (extend b Θ ψ) x =
      extend b Θ φ x + E₀ * extend b Θ ψ x := by
    rw [actL2, hmove, ← Module.End.mul_apply, hH', Module.End.mul_apply, hweak, ← hmove, map_add,
      map_smul, inner_toL2_basis, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
  change _ = actL2 b H (extend b Θ ψ) x - E₀ * extend b Θ ψ x
  rw [key, add_sub_cancel_right]

end Isometry

/-! ### The length of a vector operator -/

variable {Θ Θ' : Fin 3 → Module.End ℂ M} {n c : X → ℝ}

/-- **A long vector operator has a long component**, for states of finite support. -/
theorem weightSum_le_rotation (hadj : ∀ a, IsAdjoint b (Θ a) (Θ' a)) (h1 : ∀ a, Θ' a * Θ a = 1)
    (hsum : ∑ a, Θ' a * (diagOp b n * diagOp b n) * Θ a = diagOp b c)
    (hcomm : ∀ a, Commute (diagOp b c) (Θ a)) (hc : ∀ x, n x ^ 2 ≤ c x) {R : ℝ} (hR : 0 < R)
    (y : M) :
    weightSum b ({x | R ≤ c x}.indicator 1) y ≤
      4 * ∑ a, weightSum b ({x | R ≤ 4 * n x ^ 2}.indicator 1) (Θ a y) := by
  classical
  -- the function `1 / √c` on `c ≥ R` and the indicator of `c ≥ R`
  set f : ℝ → ℝ := fun s ↦ if R ≤ s then (√s)⁻¹ else 0 with hf
  set q : ℝ → ℝ := fun s ↦ if R ≤ s then 1 else 0 with hq
  have hq' : ({x | R ≤ c x}.indicator 1 : X → ℝ) = fun x ↦ q (c x) := by
    funext x
    simp [hq, Set.indicator_apply]
  have hf2 : ∀ x, R ≤ c x → f (c x) ^ 2 = (c x)⁻¹ := fun x hx ↦ by
    rw [hf]
    simp only [ite_eq_left hx]
    rw [inv_pow, Real.sq_sqrt (hR.le.trans hx)]
  have hf0 : ∀ x, ¬ R ≤ c x → f (c x) = 0 := fun x hx ↦ ite_eq_right hx
  -- the norm of the components of `f y`
  have hE : weightSum b (fun x ↦ q (c x)) y =
      ∑ a, weightSum b (fun x ↦ f (c x) ^ 2 * n x ^ 2) (Θ a y) := by
    have e1 : weightSum b (fun x ↦ q (c x)) y =
        weightSum b c (diagOp b (fun x ↦ f (c x)) y) := by
      rw [weightSum_diagOp]
      congr 1
      funext x
      by_cases hx : R ≤ c x
      · rw [hf2 x hx, inv_mul_cancel₀ (hR.trans_le hx).ne', hq]
        simp only [ite_eq_left hx]
      · rw [hf0 x hx, hq]
        simp only [ite_eq_right hx]
        ring
    rw [e1, ← re_basisInner_diagOp, ← hsum, LinearMap.sum_apply, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hnn : diagOp b n * diagOp b n = diagOp b fun x ↦ n x ^ 2 := by
      refine b.ext fun x ↦ ?_
      rw [Module.End.mul_apply, diagOp_basis, map_smul, diagOp_basis, diagOp_basis, smul_smul]
      push_cast
      rw [sq]
    rw [hnn, Module.End.mul_apply, Module.End.mul_apply, ← hadj a, re_basisInner_diagOp,
      ← Module.End.mul_apply, ← (commute_diagOp_comp (hcomm a) f).eq, Module.End.mul_apply,
      weightSum_diagOp]
  -- the rotations preserve the weight of `c ≥ R`
  have hinv : ∀ a, weightSum b (fun x ↦ q (c x)) (Θ a y) = weightSum b (fun x ↦ q (c x)) y := by
    have hqq : ∀ z : M, weightSum b (fun x ↦ q (c x)) z =
        ‖toL2 b (diagOp b (fun x ↦ q (c x)) z)‖ ^ 2 := fun z ↦ by
      have hone : diagOp b (fun _ : X ↦ (1 : ℝ)) = 1 := b.ext fun x ↦ by simp
      have h := re_basisInner_diagOp (b := b) (fun _ ↦ 1) (diagOp b (fun x ↦ q (c x)) z)
      rw [hone, Module.End.one_apply, weightSum_diagOp] at h
      rw [norm_sq_toL2, h]
      congr 1
      funext x
      rw [hq]
      by_cases hx : R ≤ c x <;> simp [hx]
    intro a
    rw [hqq, hqq, ← Module.End.mul_apply, (commute_diagOp_comp (hcomm a) q).eq,
      Module.End.mul_apply, norm_toL2_of_isAdjoint (hadj a) (h1 a)]
  rw [hq']
  have hpt : ∀ x, f (c x) ^ 2 * n x ^ 2 ≤
      1 / 4 * q (c x) + ({x | R ≤ 4 * n x ^ 2}.indicator 1 : X → ℝ) x := fun x ↦ by
    have hi : 0 ≤ ({x | R ≤ 4 * n x ^ 2}.indicator 1 : X → ℝ) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    by_cases hx : R ≤ c x
    · have hc0 : 0 < c x := hR.trans_le hx
      rw [hf2 x hx, hq]
      simp only [ite_eq_left hx]
      by_cases hn : R ≤ 4 * n x ^ 2
      · rw [Set.indicator_of_mem (by exact hn), Pi.one_apply, inv_mul_eq_div]
        have := (div_le_one hc0).2 (hc x)
        linarith
      · rw [inv_mul_eq_div]
        have : n x ^ 2 / c x ≤ 1 / 4 := by
          rw [div_le_iff₀ hc0]
          linarith
        linarith
    · rw [hf0 x hx, hq]
      simp only [ite_eq_right hx]
      linarith
  have hsum' : weightSum b (fun x ↦ q (c x)) y ≤ ∑ a, (1 / 4 * weightSum b (fun x ↦ q (c x)) y +
      weightSum b ({x | R ≤ 4 * n x ^ 2}.indicator 1) (Θ a y)) := by
    conv_lhs => rw [hE]
    refine Finset.sum_le_sum fun a _ ↦ (weightSum_mono hpt _).trans (le_of_eq ?_)
    rw [weightSum_add (fun x ↦ 1 / 4 * q (c x)), weightSum_smul, hinv]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum'
  linarith

theorem norm_cut_toL2_sq (B : Set X) (y : M) :
    ‖cut B (toL2 b y)‖ ^ 2 = weightSum b (B.indicator 1) y := by
  rw [norm_cut_sq, weightSum, tsum_eq_sum (s := (b.repr y).support)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ B <;> simp [hx]
  · intro x hx
    by_cases hB : x ∈ B <;> simp [hB, Finsupp.notMem_support_iff.1 hx]

/-- **A long vector operator has a long component**: if the squares of the three operators
`Θ_a† N Θ_a` add up to a diagonal operator with eigenvalues `c`, then
`Σ_{c ≥ R} |ψ|² ≤ 4 Σ_a Σ_{4 n² ≥ R} |Θ_a ψ|²`. -/
theorem norm_sq_cut_le_rotation (hadj : ∀ a, IsAdjoint b (Θ a) (Θ' a)) (h1 : ∀ a, Θ' a * Θ a = 1)
    (hsum : ∑ a, Θ' a * (diagOp b n * diagOp b n) * Θ a = diagOp b c)
    (hcomm : ∀ a, Commute (diagOp b c) (Θ a)) (hc : ∀ x, n x ^ 2 ≤ c x) {R : ℝ} (hR : 0 < R)
    (ψ : ℓ²(X, ℂ)) :
    ‖cut {x | R ≤ c x} ψ‖ ^ 2 ≤
      4 * ∑ a, ‖cut {x | R ≤ 4 * n x ^ 2} (extend b (Θ a) ψ)‖ ^ 2 := by
  refine (denseRange_toL2 b).induction_on
    (p := fun ψ ↦ ‖cut {x | R ≤ c x} ψ‖ ^ 2 ≤
      4 * ∑ a, ‖cut {x | R ≤ 4 * n x ^ 2} (extend b (Θ a) ψ)‖ ^ 2) ψ
    (isClosed_le (by fun_prop) (by fun_prop)) fun y ↦ ?_
  simp only [extend_toL2 (isBoundedBy_of_isAdjoint (hadj _) (h1 _)), norm_cut_toL2_sq]
  exact weightSum_le_rotation hadj h1 hsum hcomm hc hR y

/-- **The tail of the length from the tail of one component.** Let the `Θ_a` be symmetries of `H`.
If in every low-energy window of width `ω` the weight of `4 n² ≥ R` is at most `τ ‖ψ‖²`, then the
weight of `c ≥ R` is at most `12 τ ‖ψ‖²`. -/
theorem norm_sq_cut_le_of_symmetry (hadj : ∀ a, IsAdjoint b (Θ a) (Θ' a))
    (h1 : ∀ a, Θ' a * Θ a = 1) (h1' : ∀ a, Θ a * Θ' a = 1)
    (hsum : ∑ a, Θ' a * (diagOp b n * diagOp b n) * Θ a = diagOp b c)
    (hcomm : ∀ a, Commute (diagOp b c) (Θ a)) (hc : ∀ x, n x ^ 2 ≤ c x) {R : ℝ} (hR : 0 < R)
    {H : Module.End ℂ M} (hH : ∀ a, Commute (Θ a) H) {E₀ ω τ : ℝ}
    (htail : ∀ W : Submodule ℂ ℓ²(X, ℂ), IsWindow (actL2 b H) W E₀ ω → ∀ ψ ∈ W,
      ‖cut {x | R ≤ 4 * n x ^ 2} ψ‖ ^ 2 ≤ τ * ‖ψ‖ ^ 2)
    {W : Submodule ℂ ℓ²(X, ℂ)} (hW : IsWindow (actL2 b H) W E₀ ω) {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ‖cut {x | R ≤ c x} ψ‖ ^ 2 ≤ 12 * τ * ‖ψ‖ ^ 2 := by
  refine (norm_sq_cut_le_rotation hadj h1 hsum hcomm hc hR ψ).trans ?_
  have h : ∀ a ∈ Finset.univ, ‖cut {x | R ≤ 4 * n x ^ 2} (extend b (Θ a) ψ)‖ ^ 2 ≤
      τ * ‖ψ‖ ^ 2 := fun a _ ↦ by
    have := htail _ (hW.map (hadj a) (h1 a) (h1' a) (hH a)) _ ⟨ψ, hψ, rfl⟩
    rwa [ContinuousLinearMap.coe_coe, norm_extend_of_isAdjoint (hadj a) (h1 a)] at this
  have h' := Finset.sum_le_card_nsmul _ _ _ h
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  push_cast at h'
  linarith

end FluxTail

end LGT
