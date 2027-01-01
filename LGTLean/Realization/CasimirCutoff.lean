/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SumOfSquares
import LGTLean.Realization.CasimirProper

/-!
# The cutoff of a link by the electric energy, for a compact group

The representative functions of a compact gauge group with electric energy `E² ≤ r` form the space
`LGT.RepFunctions.casimirCutoff T r`, the span of the eigenfunctions of `E² = Σ_a (E_a)²` with
eigenvalue at most `r`. It is a gauge-invariant cutoff of finite dimension
(`LGT.RepFunctions.isCutoff_casimirCutoff`).

**The square root of the electric energy is subadditive**
(`LGT.RepFunctions.mul_mem_casimirCutoff`): if `E² ≤ s` on `u` and `E² ≤ t` on `f`, then
`E² ≤ (√s + √t)²` on the product `u f`. For `SU(2)` this is a form of `|j - j'| ≤ J ≤ j + j'`. The
proof does not use weights: on the tensor product the fields are `E_a ⊗ 1 + 1 ⊗ E_a`, and
`Σ_a ‖(E_a ⊗ 1 + 1 ⊗ E_a) Ψ‖²` is at most `(√s + √t)² ‖Ψ‖²` by the triangle inequality in `ℓ²`. The
product intertwines the two electric energies.

If `E² ≤ C` on the matrix entries of the defining representation, a link variable therefore raises
`⌈√(E²/C)⌉` by at most one (`LGT.RepFunctions.raisesBy_mul`):
the hopping range of the magnetic term in the variable `√(E²)` is finite for every compact group.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {r s t : ℝ}

variable (T) in
/-- **The functions of a link with electric energy at most `r`**: the span of the eigenfunctions of
`E²` with eigenvalue at most `r`. -/
def casimirCutoff (r : ℝ) : Submodule ℂ (Space D) :=
  Submodule.span ℂ {f | ∃ t : ℝ, t ≤ r ∧ casimir T f = (t : ℂ) • f}

theorem mem_casimirCutoff_of_eq {f : Space D} (ht : t ≤ r) (h : casimir T f = (t : ℂ) • f) :
    f ∈ casimirCutoff T r :=
  Submodule.subset_span ⟨t, ht, h⟩

variable (T) in
theorem casimirCutoff_mono (h : r ≤ s) : casimirCutoff T r ≤ casimirCutoff T s :=
  Submodule.span_mono fun _ ⟨t, ht, hf⟩ ↦ ⟨t, ht.trans h, hf⟩

variable (T) in
theorem one_mem_casimirCutoff (h : 0 ≤ r) : (1 : Space D) ∈ casimirCutoff T r :=
  mem_casimirCutoff_of_eq h (by
    have := casimir_algebraMap T (1 : ℂ)
    rw [map_one] at this
    rw [this, Complex.ofReal_zero, zero_smul])

/-- An operator that commutes with the electric energy preserves the cutoffs. -/
theorem mem_casimirCutoff_of_commute {A : Module.End ℂ (Space D)} (hA : Commute (casimir T) A)
    {f : Space D} (hf : f ∈ casimirCutoff T r) : A f ∈ casimirCutoff T r := by
  refine (Submodule.span_le.2 ?_ : casimirCutoff T r ≤ (casimirCutoff T r).comap A) hf
  rintro f ⟨t, ht, hf⟩
  refine mem_casimirCutoff_of_eq ht ?_
  have h := LinearMap.congr_fun hA.eq f
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hf, map_smul] at h

private theorem repr_apply_of_eq_smul {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Module.End ℂ M} {ω : κ → ℝ}
    (h : ∀ k, A (b k) = (ω k : ℂ) • b k) (x : M) (k : κ) :
    b.repr (A x) k = (ω k : ℂ) * b.repr x k := by
  classical
  have h1 : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ A =
      (ω k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, h, map_smul,
      Finsupp.lapply_apply, b.repr_self, smul_eq_mul]
    by_cases hj : j = k
    · rw [hj]
    · simp [hj]
  exact LinearMap.congr_fun h1 x

/-- In an eigenbasis of the electric energy the cutoff is the span of the basis functions with
eigenvalue at most `r`. -/
theorem casimirCutoff_eq_cutoffSpan {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (r : ℝ) :
    casimirCutoff T r = cutoffSpan b fun k ↦ ev k ≤ r := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun f hf ↦ ?_
  · rintro f ⟨t, ht, hf⟩
    refine mem_cutoffSpan.2 fun k hk ↦ ?_
    have h1 : b.repr (casimir T f) k = (ev k : ℂ) * b.repr f k :=
      repr_apply_of_eq_smul hev f k
    rw [hf, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rwa [← Complex.ofReal_injective (mul_right_cancel₀ hk h1)]
  · rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (mem_casimirCutoff_of_eq
      (mem_cutoffSpan.1 hf k (Finsupp.mem_support_iff.1 hk)) (hev k))

section Compact

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- **The electric energy defines a gauge-invariant cutoff of finite dimension.** -/
theorem isCutoff_casimirCutoff (hT : IsColourBasis T) (r : ℝ) : IsCutoff (casimirCutoff T r) where
  finite := by
    obtain ⟨W, hW, h⟩ := exists_finiteDimensional_casimir_le hD hU hT r
    exact Submodule.finiteDimensional_of_le
      (Submodule.span_le.2 fun f ⟨t, ht, hf⟩ ↦ h t f ht hf : casimirCutoff T r ≤ W)
  leftHom_mem g _ := mem_casimirCutoff_of_commute (commute_casimir_leftHom hT g)
  rightHom_mem g _ := mem_casimirCutoff_of_commute (commute_casimir_rightHom T g)
  leftGen_mem X _ := mem_casimirCutoff_of_commute (commute_casimir_leftGen hT X)

end Compact

/-! ### The product of two functions of bounded electric energy -/

section Product

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- An operator of the first factor of a tensor product, symmetric in an orthonormal basis, is
symmetric in the product basis. -/
private theorem isAdjoint_rTensor {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Module.End ℂ M} (hA : IsAdjoint b A A) :
    IsAdjoint (b.tensorProduct b) (A.rTensor M) (A.rTensor M) := by
  refine isAdjoint_iff.2 fun ⟨k, k'⟩ ⟨l, l'⟩ ↦ ?_
  classical
  simp only [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, smul_eq_mul, star_mul',
    isAdjoint_iff.1 hA, Finsupp.single_apply]
  by_cases h : k' = l'
  · simp [h]
  · simp [h, Ne.symm h]

private theorem isAdjoint_lTensor {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Module.End ℂ M} (hA : IsAdjoint b A A) :
    IsAdjoint (b.tensorProduct b) (A.lTensor M) (A.lTensor M) := by
  refine isAdjoint_iff.2 fun ⟨k, k'⟩ ⟨l, l'⟩ ↦ ?_
  classical
  simp only [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, smul_eq_mul, star_mul',
    isAdjoint_iff.1 hA, Finsupp.single_apply]
  by_cases h : k = l
  · simp [h]
  · simp [h, Ne.symm h]

/-- The quadratic form of a diagonal operator on the span of the basis vectors with entries at most
`s`. -/
private theorem re_basisInner_le {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Module.End ℂ M} {ω : κ → ℝ}
    (h : ∀ k, A (b k) = (ω k : ℂ) • b k) {s : ℝ} {x : M} (hx : ∀ k, b.repr x k ≠ 0 → ω k ≤ s) :
    (basisInner b x (A x)).re ≤ s * ‖toL2 b x‖ ^ 2 := by
  rw [norm_toL2_sq x _ subset_rfl, basisInner_eq_sum b subset_rfl, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h2 : star (b.repr x k) * ((ω k : ℂ) * b.repr x k) =
      ((ω k * ‖b.repr x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
    push_cast; ring
  rw [repr_apply_of_eq_smul h, h2, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hx k (Finsupp.mem_support_iff.1 hk)) (by positivity)

include hD hU in
/-- **The square root of the electric energy is subadditive**: if `E² ≤ s` on `u` and `E² ≤ t` on
`f`, then `E² ≤ (√s + √t)²` on `u f`. -/
theorem mul_mem_casimirCutoff (hT : IsColourBasis T) (hs : 0 ≤ s) (ht : 0 ≤ t) {u f : Space D}
    (hu : u ∈ casimirCutoff T s) (hf : f ∈ casimirCutoff T t) :
    u * f ∈ casimirCutoff T ((√s + √t) ^ 2) := by
  classical
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := casimir_eq_casimir hT' hT
  have hcut : ∀ r, casimirCutoff T r = casimirCutoff T' r := fun r ↦ by
    rw [casimirCutoff, casimirCutoff, hcas]
  rw [hcut] at hu hf ⊢
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hE : ∀ a, IsAdjoint b (leftGen D (T' a)) (leftGen D (T' a)) := fun a x y ↦ by
    rw [← hb, ← hb]
    exact haarInner_leftGen μ hD hU (hTh a) x y
  -- the fields on the two factors
  let A : Fin m → Module.End ℂ (Space D ⊗[ℂ] Space D) := fun a ↦ (leftGen D (T' a)).rTensor _
  let B : Fin m → Module.End ℂ (Space D ⊗[ℂ] Space D) := fun a ↦ (leftGen D (T' a)).lTensor _
  let F := casimirCutoff T' s
  let F' := casimirCutoff T' t
  have hF := isCutoff_casimirCutoff hD hU hT' s
  have hF' := isCutoff_casimirCutoff hD hU hT' t
  have := hF.finite
  have := hF'.finite
  let N : Submodule ℂ (Space D ⊗[ℂ] Space D) :=
    LinearMap.range (TensorProduct.map F.subtype F'.subtype)
  have hNmem : ∀ x ∈ F, ∀ y ∈ F', x ⊗ₜ[ℂ] y ∈ N := fun x hx y hy ↦ ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩
  have hNind : ∀ {p : Space D ⊗[ℂ] Space D → Prop}, (∀ x y, p x → p y → p (x + y)) →
      (∀ x ∈ F, ∀ y ∈ F', p (x ⊗ₜ y)) → ∀ z ∈ N, p z := by
    rintro p hadd hmul _ ⟨z, rfl⟩
    induction z with
    | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
    | tmul x y => exact hmul _ x.property _ y.property
  -- the labels in the space of the products
  have hNrepr : ∀ z ∈ N, ∀ k, (b.tensorProduct b).repr z k ≠ 0 → ev k.1 ≤ s ∧ ev k.2 ≤ t := by
    refine hNind (fun x y hx hy k hk ↦ ?_) fun x hx y hy k hk ↦ ?_
    · by_cases h : (b.tensorProduct b).repr x k = 0
      · refine hy k fun h' ↦ hk ?_
        rw [map_add, Finsupp.add_apply, h, h', add_zero]
      · exact hx k h
    · rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at hk
      have h1 := right_ne_zero_of_mul hk
      have h2 := left_ne_zero_of_mul hk
      have hx' : x ∈ cutoffSpan b fun k ↦ ev k ≤ s := by rwa [← casimirCutoff_eq_cutoffSpan hev]
      have hy' : y ∈ cutoffSpan b fun k ↦ ev k ≤ t := by rwa [← casimirCutoff_eq_cutoffSpan hev]
      exact ⟨mem_cutoffSpan.1 hx' _ h1, mem_cutoffSpan.1 hy' _ h2⟩
  have hsum : ∀ (C : Fin m → Module.End ℂ (Space D ⊗[ℂ] Space D)),
      (∀ a, IsAdjoint (b.tensorProduct b) (C a) (C a)) → ∀ x,
      ∑ a, ‖toL2 (b.tensorProduct b) (C a x)‖ ^ 2 =
        (basisInner (b.tensorProduct b) x ((∑ a, C a * C a) x)).re := fun C hC x ↦ by
    rw [LinearMap.sum_apply, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_apply_eq_comp, ← hC a, re_basisInner_self]
  have hA2 : ∀ k, (∑ a, A a * A a) (b.tensorProduct b k) =
      (ev k.1 : ℂ) • b.tensorProduct b k := fun k ↦ by
    simp only [A, LinearMap.sum_apply, mul_apply_eq_comp, Module.Basis.tensorProduct_apply',
      LinearMap.rTensor_tmul]
    rw [← TensorProduct.sum_tmul, ← casimir_apply, hev, TensorProduct.smul_tmul']
  have hB2 : ∀ k, (∑ a, B a * B a) (b.tensorProduct b k) =
      (ev k.2 : ℂ) • b.tensorProduct b k := fun k ↦ by
    simp only [B, LinearMap.sum_apply, mul_apply_eq_comp, Module.Basis.tensorProduct_apply',
      LinearMap.lTensor_tmul]
    rw [← TensorProduct.tmul_sum, ← casimir_apply, hev, TensorProduct.tmul_smul]
  have key := le_span_eigenvectors_sum_sq (b := b.tensorProduct b) (N := N) (A := A) (B := B)
    (fun a x y ↦ by
      simp only [LinearMap.add_apply, map_add]
      rw [isAdjoint_rTensor (hE a) x y, isAdjoint_lTensor (hE a) x y])
    (fun a ↦ hNind (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      fun x hx y hy ↦ add_mem
        (hNmem _ (hF.leftGen_mem _ x hx) _ hy) (hNmem _ hx _ (hF'.leftGen_mem _ y hy)))
    hs ht
    (fun x hx ↦ by
      rw [hsum A fun a ↦ isAdjoint_rTensor (hE a)]
      exact re_basisInner_le hA2 fun k hk ↦ (hNrepr x hx k hk).1)
    fun x hx ↦ by
      rw [hsum B fun a ↦ isAdjoint_lTensor (hE a)]
      exact re_basisInner_le hB2 fun k hk ↦ (hNrepr x hx k hk).2
  -- the product intertwines the electric energies
  let p := LinearMap.mul' ℂ (Space D)
  have hp : ∀ a z, p ((A a + B a) z) = leftGen D (T' a) (p z) := fun a z ↦ by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul x y =>
      simp only [p, A, B, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply]
      rw [leftGen_mul]
      ring
  have hle : N ≤ (casimirCutoff T' ((√s + √t) ^ 2)).comap p := by
    refine key.trans (Submodule.span_le.2 ?_)
    rintro z ⟨r, hr, hz⟩
    refine mem_casimirCutoff_of_eq hr ?_
    rw [← map_smul, ← hz, casimir_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_apply_eq_comp, hp, hp]
  exact hle (hNmem u hu f hf)

/-- **The height of an eigenfunction**: `⌈√(E²/C)⌉`. -/
def casimirHeight (C x : ℝ) : ℕ :=
  ⌈√(x / C)⌉₊

theorem casimirHeight_le_iff {C : ℝ} (hC : 0 < C) {x : ℝ} {N : ℕ} :
    casimirHeight C x ≤ N ↔ x ≤ C * N ^ 2 := by
  rw [casimirHeight, Nat.ceil_le, Real.sqrt_le_left N.cast_nonneg, div_le_iff₀ hC, mul_comm C]

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {C : ℝ}

include hD hU in
/-- **Multiplication by a function with `E² ≤ C` raises the height by at most one.** -/
theorem raisesBy_mul (hT : IsColourBasis T) (hC : 0 < C)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {u : Space D} (hu : u ∈ casimirCutoff T C) :
    RaisesBy b (fun k ↦ casimirHeight C (ev k)) 1 (Algebra.lmul ℂ (Space D) u) := fun k j hj ↦ by
  set N := casimirHeight C (ev k)
  have h1 : b k ∈ casimirCutoff T (C * N ^ 2) :=
    mem_casimirCutoff_of_eq ((casimirHeight_le_iff hC).1 le_rfl) (hev k)
  have h2 := mul_mem_casimirCutoff hD hU hT hC.le (by positivity) hu h1
  rw [casimirCutoff_eq_cutoffSpan hev] at h2
  refine (casimirHeight_le_iff hC).2 ((mem_cutoffSpan.1 h2 j hj).trans (le_of_eq ?_))
  rw [Real.sqrt_mul hC.le, Real.sqrt_sq N.cast_nonneg]
  push_cast
  nlinarith [Real.sq_sqrt hC.le]

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι] in
/-- The matrix entries of `D(g)` have electric energy `C`, the Casimir number of `D`. -/
theorem coeff_mem_casimirCutoff (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (i j : n) :
    coeff D i j ∈ casimirCutoff T C :=
  mem_casimirCutoff_of_eq le_rfl (casimir_coeff_of_eq_smul hC i j)

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι] in
theorem coeffInv_mem_casimirCutoff (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (i j : n) :
    coeffInv D i j ∈ casimirCutoff T C :=
  mem_casimirCutoff_of_eq le_rfl (casimir_coeffInv_of_eq_smul hC i j)

end Product

end RepFunctions

end LGT

end
