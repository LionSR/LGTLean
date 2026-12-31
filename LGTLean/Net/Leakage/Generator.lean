/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Existence
import LGTLean.Net.SquareSummable

/-!
# The evolution of a Hamiltonian given on finitely supported wave functions

Let `b` be a basis, indexed by a set `κ` of configurations of any size, of a complex vector space
`M`, for instance the space of finitely supported wave functions of a lattice model with infinite
sites, and let `H` be a linear operator on `M`. The Hilbert space is `ℓ²(κ, ℂ)`, in which `M` is
dense by the coefficients (`LGT.toL2`). A strongly continuous unitary group `U` on it is *generated
by* `H` (`ManyBody.IsGeneratedBy`) if `d/dt U(t) x = -i H x` at `t = 0` for every `x` in `M`.

If `H = D + A` with `D` diagonal in `b` with real, possibly unbounded, eigenvalues and `A` symmetric
and bounded in the norm of `ℓ²`, there is exactly one such group
(`ManyBody.existsUnique_isGeneratedBy`): `H` is essentially self-adjoint on `M`, and `U(t)` is
`e^{-itH}`. The existence is the perturbation theory of `LGTLean/Net/Leakage/Existence.lean`,
applied to the group `e^{-itD}` of phases (`ManyBody.diagonalFlow`); the uniqueness is proved in the
interaction picture. No domain of an unbounded operator occurs besides `M`.

Bounds in the `ℓ²` norm of operators on `M` (`ManyBody.IsL2Bounded`) add, and an operator that
sends basis vectors to multiples of basis vectors, distinct ones to distinct ones, is bounded by
its largest coefficient (`ManyBody.isL2Bounded_of_basis`).

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.IsL2Bounded`, `ManyBody.extendL2` — boundedness and the extension to `ℓ²(κ, ℂ)`.
* `ManyBody.diagonalFlow` — the group of phases `e^{-itω(k)}`.
* `ManyBody.IsGeneratedBy` — the unitary group of an operator on `M`.

## Main results

* `ManyBody.hasDerivAt_of_isGeneratedBy` — the Schrödinger equation at all times.
* `ManyBody.isGeneratedBy_perturb`, `ManyBody.IsGeneratedBy.eq_perturb`,
  `ManyBody.existsUnique_isGeneratedBy` — existence and uniqueness.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- The coordinate of a square-summable function is its inner product with the basis vector. -/
theorem inner_toL2_basis (k : κ) (ψ : ℓ²(κ, ℂ)) : ⟪toL2 b (b k), ψ⟫_ℂ = ψ k := by
  classical
  rw [lp.inner_eq_tsum, tsum_eq_single k fun j hj ↦ ?_]
  · simp
  · simp [Finsupp.single_eq_of_ne hj]

/-! ### Bounded operators -/

/-- The operator `A` on the space with basis `b` has norm at most `C` in the `ℓ²` norm of the
coefficients. -/
def IsL2Bounded (A : Module.End ℂ M) (C : ℝ) : Prop :=
  ∀ x, ‖toL2 b (A x)‖ ≤ C * ‖toL2 b x‖

variable {b}

theorem IsL2Bounded.mono {A : Module.End ℂ M} {C C' : ℝ} (h : IsL2Bounded b A C) (hC : C ≤ C') :
    IsL2Bounded b A C' := fun x ↦ (h x).trans (by gcongr)

theorem isL2Bounded_zero : IsL2Bounded b 0 0 := fun x ↦ by simp

theorem IsL2Bounded.add {A B : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded b A C)
    (hB : IsL2Bounded b B C') : IsL2Bounded b (A + B) (C + C') := fun x ↦ by
  rw [LinearMap.add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA x) (hB x))

theorem IsL2Bounded.sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {C : ι → ℝ}
    (h : ∀ i ∈ s, IsL2Bounded b (A i) (C i)) :
    IsL2Bounded b (∑ i ∈ s, A i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isL2Bounded_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem IsL2Bounded.smul {A : Module.End ℂ M} {C : ℝ} (h : IsL2Bounded b A C) (a : ℂ) :
    IsL2Bounded b (a • A) (‖a‖ * C) := fun x ↦ by
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc]
  gcongr
  exact h x

theorem norm_toL2_sq (x : M) (s : Finset κ) (hs : (b.repr x).support ⊆ s) :
    ‖toL2 b x‖ ^ 2 = ∑ k ∈ s, ‖b.repr x k‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toL2 b x)
  rw [inner_toL2, basisInner_eq_sum b hs] at h
  have h2 : ∑ k ∈ s, star (b.repr x k) * b.repr x k = ((∑ k ∈ s, ‖b.repr x k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [h2] at h
  exact (Complex.ofReal_injective (by rw [h]; push_cast; rfl)).symm

/-- The basis is orthonormal in the `ℓ²` norm. -/
theorem norm_toL2_basis (k : κ) : ‖toL2 b (b k)‖ = 1 := by
  classical
  have h := norm_toL2_sq (b := b) (b k) {k} (by
    rw [b.repr_self]
    exact Finsupp.support_single_subset)
  rw [Finset.sum_singleton, b.repr_self, Finsupp.single_eq_same, norm_one, one_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **The norm of a monomial operator.** If `A b_k = a_k b_{σ k}` with `|a_k| ≤ C`, and `σ` is
injective where `a_k ≠ 0`, then `A` has norm at most `C`. -/
theorem isL2Bounded_of_basis {A : Module.End ℂ M} {a : κ → ℂ} {σ : κ → κ}
    (hA : ∀ k, A (b k) = a k • b (σ k)) (hσ : Set.InjOn σ {k | a k ≠ 0}) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) : IsL2Bounded b A C := fun x ↦ by
  classical
  set s := (b.repr x).support with hs
  set s' := s.filter fun k ↦ a k ≠ 0 with hs'
  have hAx : A x = ∑ k ∈ s', (b.repr x k * a k) • b (σ k) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    rw [hs', Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hA, smul_smul]
    split_ifs with h
    · rfl
    · rw [not_not.1 h, mul_zero, zero_smul]
  have hinj : Set.InjOn σ s' := hσ.mono fun k hk ↦ (Finset.mem_filter.1 hk).2
  have hrepr : ∀ k ∈ s', b.repr (A x) (σ k) = b.repr x k * a k := fun k hk ↦ by
    rw [hAx, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      rw [map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne' fun h ↦ hjk (hinj hj hk h), smul_zero]
    · exact fun h ↦ (h hk).elim
  have hsupp : (b.repr (A x)).support ⊆ s'.image σ := by
    intro j hj
    rw [Finsupp.mem_support_iff, hAx, map_sum, Finsupp.finsetSum_apply] at hj
    obtain ⟨k, hk, hkj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    refine Finset.mem_image.2 ⟨k, hk, ?_⟩
    by_contra h
    simp [h] at hkj
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_toL2_sq _ _ hsupp, norm_toL2_sq x s subset_rfl, Finset.sum_image hinj,
    Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
  rw [hrepr k hk, norm_mul, mul_pow, mul_comm]
  gcongr
  exact ha k

variable (b)

/-- The extension to `ℓ²(κ, ℂ)` of an operator bounded in the `ℓ²` norm. -/
def extendL2 (A : Module.End ℂ M) : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  (toL2 b ∘ₗ A).extendOfNorm (toL2 b)

variable {b}

theorem extendL2_toL2 {A : Module.End ℂ M} {C : ℝ} (h : IsL2Bounded b A C) (x : M) :
    extendL2 b A (toL2 b x) = toL2 b (A x) :=
  LinearMap.extendOfNorm_eq (f := toL2 b ∘ₗ A) (denseRange_toL2 b) ⟨C, h⟩ x

theorem norm_extendL2_le {A : Module.End ℂ M} {C : ℝ} (hC : 0 ≤ C) (h : IsL2Bounded b A C) :
    ‖extendL2 b A‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_toL2 b) hC h

theorem extendL2_eq_of_toL2 {A : Module.End ℂ M} {C : ℝ} (h : IsL2Bounded b A C)
    {T : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hT : ∀ x, T (toL2 b x) = toL2 b (A x)) :
    extendL2 b A = T :=
  LinearMap.extendOfNorm_unique (f := toL2 b ∘ₗ A) (denseRange_toL2 b) C h T (LinearMap.ext hT)

/-- The extension of a product. -/
theorem extendL2_mul {A B : Module.End ℂ M} {C C' : ℝ} (hC : 0 ≤ C) (hA : IsL2Bounded b A C)
    (hB : IsL2Bounded b B C') : extendL2 b (A * B) = extendL2 b A * extendL2 b B :=
  extendL2_eq_of_toL2 (A := A * B) (C := C * C') (fun x ↦ (hA (B x)).trans
      ((mul_le_mul_of_nonneg_left (hB x) hC).trans_eq (mul_assoc _ _ _).symm)) fun x ↦ by
    change extendL2 b A (extendL2 b B (toL2 b x)) = _
    rw [extendL2_toL2 hB, extendL2_toL2 hA]
    rfl

theorem isSymmetric_extendL2 {A : Module.End ℂ M} {C : ℝ} (h : IsL2Bounded b A C)
    (hA : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) :
    (extendL2 b A : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)).IsSymmetric := fun x y ↦ by
  change ⟪extendL2 b A x, y⟫_ℂ = ⟪x, extendL2 b A y⟫_ℂ
  refine (denseRange_toL2 b).induction_on₂ (p := fun x y ↦
    ⟪extendL2 b A x, y⟫_ℂ = ⟪x, extendL2 b A y⟫_ℂ) ?_ (fun u v ↦ ?_) x y
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [extendL2_toL2 h, extendL2_toL2 h, inner_toL2, inner_toL2, hA]

/-! ### The group of phases -/

theorem memℓp_phase_mul {c : κ → ℂ} (hc : ∀ k, ‖c k‖ = 1) (x : ℓ²(κ, ℂ)) :
    Memℓp (fun k ↦ c k * x k) 2 := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by simp)] at h ⊢
  simpa only [norm_mul, hc, one_mul] using h

/-- Multiplication by a phase function, as a linear map of `ℓ²(κ, ℂ)`. -/
def phaseMap (c : κ → ℂ) (hc : ∀ k, ‖c k‖ = 1) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ) where
  toFun x := ⟨fun k ↦ c k * x k, memℓp_phase_mul hc x⟩
  map_add' x y := lp.ext (funext fun k ↦ mul_add (c k) (x k) (y k))
  map_smul' a x := lp.ext (funext fun k ↦ mul_left_comm (c k) a (x k))

theorem norm_phaseMap (c : κ → ℂ) (hc : ∀ k, ‖c k‖ = 1) (x : ℓ²(κ, ℂ)) :
    ‖phaseMap c hc x‖ = ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by simp
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  refine tsum_congr fun k ↦ ?_
  change ‖c k * x k‖ ^ _ = _
  rw [norm_mul, hc, one_mul]

/-- A phase function acts isometrically on `ℓ²(κ, ℂ)`. -/
def phaseIsometry (c : κ → ℂ) (hc : ∀ k, ‖c k‖ = 1) : ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) :=
  ⟨phaseMap c hc, norm_phaseMap c hc⟩

theorem phaseIsometry_apply (c : κ → ℂ) (hc : ∀ k, ‖c k‖ = 1) (x : ℓ²(κ, ℂ)) (k : κ) :
    phaseIsometry c hc x k = c k * x k := rfl

theorem phaseIsometry_toL2_basis (c : κ → ℂ) (hc : ∀ k, ‖c k‖ = 1) (k : κ) :
    phaseIsometry c hc (toL2 b (b k)) = c k • toL2 b (b k) := by
  classical
  refine lp.ext (funext fun j ↦ ?_)
  rw [phaseIsometry_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toL2_apply, b.repr_self,
    Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

variable (κ) in
theorem span_range_dense :
    Dense (Submodule.span ℂ (Set.range fun k : κ ↦
      toL2 (Finsupp.basisSingleOne (R := ℂ)) (Finsupp.basisSingleOne k)) : Set ℓ²(κ, ℂ)) := by
  have h := denseRange_toL2 (Finsupp.basisSingleOne (R := ℂ) (ι := κ))
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  have := Submodule.mem_map_of_mem (f := toL2 (Finsupp.basisSingleOne (R := ℂ) (ι := κ)))
    ((Finsupp.basisSingleOne (R := ℂ) (ι := κ)).mem_span x)
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact this

/-- **The unitary group `e^{-itω}`** of the real, possibly unbounded, function `ω` of the
configuration. -/
def diagonalFlow (ω : κ → ℝ) : UnitaryFlow ℓ²(κ, ℂ) where
  toFun t := phaseIsometry (fun k ↦ Complex.exp ((-(t * ω k) : ℝ) * Complex.I))
    fun k ↦ Complex.norm_exp_ofReal_mul_I _
  map_zero' x := lp.ext (funext fun k ↦ by simp [phaseIsometry_apply])
  map_add' s t x := lp.ext (funext fun k ↦ by
    simp only [phaseIsometry_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring)
  continuous' x := by
    refine UnitaryFlow.continuous_of_mem_closure (S := Submodule.span ℂ (Set.range fun k : κ ↦
      toL2 (Finsupp.basisSingleOne (R := ℂ)) (Finsupp.basisSingleOne k)))
      (fun y hy ↦ ?_) (span_range_dense κ x)
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      simp only [phaseIsometry_toL2_basis]
      exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((-(t * ω k) : ℝ) * Complex.I)).smul continuous_const
    | zero => simpa using continuous_const
    | add y z _ _ hy hz =>
      simp only [map_add]
      exact Continuous.add hy hz
    | smul a y _ hy =>
      simp only [map_smul]
      exact Continuous.const_smul hy a

theorem diagonalFlow_apply (ω : κ → ℝ) (t : ℝ) (x : ℓ²(κ, ℂ)) (k : κ) :
    diagonalFlow ω t x k = Complex.exp ((-(t * ω k) : ℝ) * Complex.I) * x k := rfl

theorem diagonalFlow_toL2_basis (ω : κ → ℝ) (t : ℝ) (k : κ) :
    diagonalFlow ω t (toL2 b (b k)) =
      Complex.exp ((-(t * ω k) : ℝ) * Complex.I) • toL2 b (b k) :=
  phaseIsometry_toL2_basis _ _ k

/-! ### Generators -/

variable (b) in
/-- The strongly continuous unitary group `U` on `ℓ²(κ, ℂ)` is **generated by** the operator `H` on
the space with basis `b`: `d/dt U(t) x = -i H x` at `t = 0` for every `x` in that space. -/
def IsGeneratedBy (U : UnitaryFlow ℓ²(κ, ℂ)) (H : Module.End ℂ M) : Prop :=
  ∀ x : M, HasDerivAt (fun t ↦ U t (toL2 b x)) (-Complex.I • toL2 b (H x)) 0

/-- It suffices to test the generator on the basis. -/
theorem isGeneratedBy_of_basis {U : UnitaryFlow ℓ²(κ, ℂ)} {H : Module.End ℂ M}
    (h : ∀ k, HasDerivAt (fun t ↦ U t (toL2 b (b k))) (-Complex.I • toL2 b (H (b k))) 0) :
    IsGeneratedBy b U H := fun x ↦ by
  induction b.mem_span x using Submodule.span_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact h k
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ℓ²(κ, ℂ))
  | add y z _ _ hy hz =>
    simp only [map_add, smul_add]
    exact hy.add hz
  | smul a y _ hy =>
    simp only [map_smul]
    rw [smul_comm]
    exact hy.const_smul a

/-- **The Schrödinger equation** `d/dt U(t) x = U(t) (-i H x)` at all times. -/
theorem hasDerivAt_of_isGeneratedBy {U : UnitaryFlow ℓ²(κ, ℂ)} {H : Module.End ℂ M}
    (h : IsGeneratedBy b U H) (x : M) (t : ℝ) :
    HasDerivAt (fun t ↦ U t (toL2 b x)) (U t (-Complex.I • toL2 b (H x))) t := by
  have h1 : HasDerivAt (fun s ↦ U (s - t) (toL2 b x)) (-Complex.I • toL2 b (H x)) t := by
    have h2 := h x
    rw [← sub_self t] at h2
    exact h2.comp_sub_const t t
  have h3 := (((U t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    (x := U (t - t) (toL2 b x))).comp_hasDerivAt t h1
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change U s (toL2 b x) = U t (U (s - t) (toL2 b x))
  rw [← U.map_add, add_sub_cancel]

variable {ω : κ → ℝ} {A H : Module.End ℂ M} {C : ℝ}

theorem isGeneratedBy_diagonalFlow {D : Module.End ℂ M} (hD : ∀ k, D (b k) = (ω k : ℂ) • b k) :
    IsGeneratedBy b (diagonalFlow ω) D := isGeneratedBy_of_basis fun k ↦ by
  simp only [diagonalFlow_toL2_basis, hD, map_smul, smul_smul]
  refine HasDerivAt.smul_const ?_ _
  have h1 : HasDerivAt (fun t : ℝ ↦ ((-(t * ω k) : ℝ) : ℂ) * Complex.I)
      (-Complex.I * ω k) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ -(t * ω k)) (-(1 * ω k)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (ω k)).neg
    convert h2.ofReal_comp.mul_const Complex.I using 1
    push_cast; ring
  convert h1.cexp using 1
  simp

/-- **Existence**: the evolution constructed from the group of phases `e^{-itω}` and the bounded
operator `A` is generated by `D + A`. -/
theorem isGeneratedBy_perturb (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k))
    (hA : IsL2Bounded b A C) (hAs : (extendL2 b A : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)).IsSymmetric) :
    IsGeneratedBy b ((diagonalFlow ω).perturb (extendL2 b A) hAs) H :=
  isGeneratedBy_of_basis fun k ↦ by
    have hD := isGeneratedBy_diagonalFlow (b := b) (ω := ω)
      (D := b.constr ℂ fun k ↦ (ω k : ℂ) • b k) (fun k ↦ b.constr_basis ℂ _ k) (b k)
    have h := (diagonalFlow ω).hasDerivAt_perturb_apply hAs hD 0
    rw [UnitaryFlow.map_zero, b.constr_basis, extendL2_toL2 hA] at h
    have e : -Complex.I • toL2 b (H (b k)) =
        -Complex.I • toL2 b ((ω k : ℂ) • b k) - Complex.I • toL2 b (A (b k)) := by
      rw [hH, map_add, smul_add, neg_smul, neg_smul, ← sub_eq_add_neg]
    rw [e]
    exact h

/-- **Uniqueness**: a unitary group generated by `D + A`, with `D` diagonal and `A` bounded and
symmetric, is the one constructed. -/
theorem IsGeneratedBy.eq_perturb {U : UnitaryFlow ℓ²(κ, ℂ)} (h : IsGeneratedBy b U H)
    (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k)) (hA : IsL2Bounded b A C)
    (hAs : (extendL2 b A : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)).IsSymmetric) :
    U = (diagonalFlow ω).perturb (extendL2 b A) hAs := by
  set V := diagonalFlow ω with hV
  set W := extendL2 b A with hW
  refine V.eq_perturb hAs fun x ↦ ?_
  set B : ℝ → ℓ²(κ, ℂ) → ℓ²(κ, ℂ) := fun t y ↦
    -V.interaction (W : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) t y with hB
  have hstep : Leakage.IsStep (fun _ : ℕ ↦ (⊤ : Submodule ℂ ℓ²(κ, ℂ))) (fun _ ↦ ‖W‖)
      (V.interaction (W : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ))) :=
    (Leakage.isSymmetricStep_of_norm_le hAs le_rfl fun _ _ _ ↦ trivial).isStep_interaction
      fun _ _ _ _ ↦ trivial
  have hψ : Continuous fun t ↦ V (-t) (U t x) :=
    V.continuous_comp continuous_neg (U.continuous x)
  have hcont : ∀ y, Continuous fun s ↦ ⟪B s y, V (-s) (U s x)⟫_ℂ := fun y ↦
    ((hstep.continuous 0 y trivial).neg).inner hψ
  have hBb : ∀ s y, ‖B s y‖ ≤ ‖W‖ * ‖y‖ := fun s y ↦ by
    rw [hB, norm_neg]; exact hstep.norm_le s 0 y trivial
  refine ⟨fun _ y _ t ↦ (hcont y).intervalIntegrable _ _, fun _ y _ t ↦ ?_⟩
  -- the functional defined by the integral is continuous in `y`
  let Φ : ℓ²(κ, ℂ) →+ ℂ :=
    { toFun := fun y ↦ ∫ s in 0..t, ⟪B s y, V (-s) (U s x)⟫_ℂ
      map_zero' := by simp [hB]
      map_add' := fun y z ↦ by
        rw [← intervalIntegral.integral_add ((hcont y).intervalIntegrable _ _)
          ((hcont z).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [hB, map_add, neg_add, inner_add_left] }
  have hΦ : Continuous Φ := by
    refine AddMonoidHomClass.continuous_of_bound Φ (‖W‖ * ‖x‖ * |t|) fun y ↦ ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖W‖ * ‖y‖ * ‖x‖)
      fun s _ ↦ ?_).trans (le_of_eq (by rw [sub_zero]; ring))
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(V _).norm_map, (U _).norm_map]
    gcongr
    exact hBb s y
  -- the identity for the basis vectors
  have key : ∀ k, ⟪toL2 b (b k), V (-t) (U t x)⟫_ℂ = ⟪toL2 b (b k), x⟫_ℂ + Φ (toL2 b (b k)) := by
    intro k
    have hd : ∀ s, HasDerivAt (fun s ↦ ⟪toL2 b (b k), V (-s) (U s x)⟫_ℂ)
        ⟪B s (toL2 b (b k)), V (-s) (U s x)⟫_ℂ s := by
      intro s
      have e1 : (fun s ↦ ⟪toL2 b (b k), V (-s) (U s x)⟫_ℂ) =
          fun s ↦ ⟪V s (toL2 b (b k)), U s x⟫_ℂ := funext fun s ↦ by
        rw [V.inner_apply_left]
      have e2 : ∀ s (y z : ℓ²(κ, ℂ)), ⟪y, U s z⟫_ℂ = ⟪U (-s) y, z⟫_ℂ := fun s y z ↦ by
        rw [U.inner_apply_left, neg_neg]
      have hU : HasDerivAt (fun s ↦ U (-s) (toL2 b (b k)))
          (-U (-s) (-Complex.I • toL2 b (H (b k)))) s := by
        have h1 := (hasDerivAt_of_isGeneratedBy h (b k) (-s)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at h1
        exact h1
      set c : ℝ → ℂ := fun s ↦ Complex.exp ((-(s * ω k) : ℝ) * Complex.I) with hc
      have hcd : HasDerivAt c (c s * (-Complex.I * ω k)) s := by
        have h2 : HasDerivAt (fun t : ℝ ↦ -(t * ω k)) (-(1 * ω k)) s :=
          ((hasDerivAt_id s).mul_const (ω k)).neg
        convert (h2.ofReal_comp.mul_const Complex.I).cexp using 1
        rw [hc]; push_cast; ring
      have hcomb : HasDerivAt (fun s ↦ ⟪c s • U (-s) (toL2 b (b k)), x⟫_ℂ)
          ⟪c s • -U (-s) (-Complex.I • toL2 b (H (b k))) +
            (c s * (-Complex.I * ω k)) • U (-s) (toL2 b (b k)), x⟫_ℂ s := by
        have := (hcd.smul hU).inner (𝕜 := ℂ) (hasDerivAt_const s x)
        simpa using this
      rw [e1]
      have e3 : (fun s ↦ ⟪V s (toL2 b (b k)), U s x⟫_ℂ) =
          fun s ↦ ⟪c s • U (-s) (toL2 b (b k)), x⟫_ℂ := funext fun s ↦ by
        rw [e2, hV, diagonalFlow_toL2_basis, map_smul]
      rw [e3]
      convert hcomb using 1
      rw [hB]
      simp only
      rw [UnitaryFlow.interaction_apply, ← neg_smul, neg_neg, ← map_smul, (V _).inner_map_map,
        e2, ContinuousLinearMap.coe_coe, hV, diagonalFlow_toL2_basis, map_smul,
        map_smul, hW, extendL2_toL2 hA, hH]
      congr 1
      simp only [hc, map_add, map_smul]
      module
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hcont _).intervalIntegrable 0 t)
    change _ = _ + ∫ s in 0..t, _
    rw [hint]
    simp
  have hall : ∀ y : M, ⟪toL2 b y, V (-t) (U t x)⟫_ℂ = ⟪toL2 b y, x⟫_ℂ + Φ (toL2 b y) := by
    intro y
    induction b.mem_span y using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact key k
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, map_add, inner_add_left, inner_add_left, hy, hz]; ring
    | smul a y _ hy =>
      have hs : Φ (a • toL2 b y) = starRingEnd ℂ a * Φ (toL2 b y) := by
        change ∫ s in 0..t, _ = _ * ∫ s in 0..t, _
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [hB, map_smul, ← smul_neg, inner_smul_left]
      rw [map_smul, hs, inner_smul_left, inner_smul_left, hy]; ring
  exact (denseRange_toL2 b).induction_on (p := fun y ↦
    ⟪y, V (-t) (U t x)⟫_ℂ = ⟪y, x⟫_ℂ + Φ y) y
    (isClosed_eq (by fun_prop) (by fun_prop)) hall

/-- **A Hamiltonian that is diagonal up to a bounded symmetric operator generates exactly one
unitary group.** -/
theorem existsUnique_isGeneratedBy (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k))
    (hA : IsL2Bounded b A C) (hAs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) :
    ∃! U, IsGeneratedBy b U H :=
  ⟨_, isGeneratedBy_perturb hH hA (isSymmetric_extendL2 hA hAs),
    fun _ h ↦ h.eq_perturb hH hA (isSymmetric_extendL2 hA hAs)⟩

section ExtendL2Sum

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

theorem extendL2_sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {C : ι → ℝ}
    (h : ∀ i ∈ s, IsL2Bounded b (A i) (C i)) :
    extendL2 b (∑ i ∈ s, A i) = ∑ i ∈ s, extendL2 b (A i) :=
  extendL2_eq_of_toL2 (IsL2Bounded.sum s h) fun x ↦ by
    rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ extendL2_toL2 (h i hi) x

end ExtendL2Sum

end ManyBody

end
