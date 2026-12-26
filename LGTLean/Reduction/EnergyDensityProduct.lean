/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensityShift
import LGTLean.Reduction.FluxTailRotation

/-!
# The energy density of a truncated theory: a product basis with arbitrary labels

Let the configurations be the pairs `(y, z)` of a configuration `y` of the untruncated degrees of
freedom, such as the matter, and of a label `z e` in an arbitrary set `Z` for every index `e`, such
as the state `|j, m, m'⟩` of a link in the representation basis of a nonabelian group. The operators
`|0⟩⟨z|` of the index `e` replace the label `z` of `e` by a reference label
(`LGT.FluxTail.Resets.ofProd`). No group structure of the labels is used, in contrast to
`LGT.FluxTail.Resets.ofShift`.

A bounded operator does not act on the index `e` if its matrix elements vanish unless the labels of
`e` agree and do not depend on their common value. A sum of such terms, each acting on the indices
`S k` only and changing the levels by at most one, is local in the sense of
`LGT.FluxTail.Resets.IsLocal` (`LGT.FluxTail.isLocal_ofProd`). For the extension to `ℓ²` of an
operator on the states of finite support the two conditions follow if the operator commutes with
the matrix units `|z⟩⟨z'|` of the index `e` (`LGT.FluxTail.isLocal_extend`), and the change of the
levels is controlled by a calculus for sums and products (`LGT.FluxTail.IsBanded`).

The ground state energy of `d + A` on `ℓ²` is the infimum of `Re ⟨y, (d + A) y⟩` over the
normalized states `y` of finite support (`LGT.FluxTail.groundEnergyOn_eq`), and so determined by the
Hamiltonian on these states, where it is defined with no analysis.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.groundEnergyOn` — the ground state energy of a Hamiltonian on the states of finite
  support.
* `LGT.FluxTail.Resets.ofProd` — the operators `|0⟩⟨z|` in a product basis.
* `LGT.FluxTail.indexUnit` — the matrix units `|z⟩⟨z'|` of an index.
* `LGT.FluxTail.IsBanded` — an operator changes a level by at most a given number.

## Main results

* `LGT.FluxTail.isLocal_ofProd`, `LGT.FluxTail.isLocal_extend` — the terms are local.
* `LGT.FluxTail.groundEnergyOn_eq` — the ground state energy of the extension to `ℓ²`.
-/

open scoped ComplexConjugate lp
open ManyBody

noncomputable section

namespace LGT

namespace FluxTail

open Finset

/-! ### Extensions of operators on the states of finite support -/

section Extend

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

/-- The matrix elements of the extension of a bounded operator. -/
theorem kernel_extend [DecidableEq X] {A : Module.End ℂ M} {c : ℝ} (hA : IsBoundedBy b A c)
    (x x' : X) : kernel (extend b A) x x' = b.repr (A (b x')) x := by
  rw [kernel, ← toL2_basis b, extend_toL2 hA, toL2_apply]

/-- The extension is additive on bounded operators. -/
theorem extend_sum {K : Type*} (s : Finset K) {A : K → Module.End ℂ M} {c : K → ℝ}
    (hA : ∀ k ∈ s, IsBoundedBy b (A k) (c k)) :
    extend b (∑ k ∈ s, A k) = ∑ k ∈ s, extend b (A k) := by
  refine ContinuousLinearMap.coeFn_injective ((denseRange_toL2 b).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun y ↦ ?_))
  simp only [Function.comp_apply]
  rw [extend_toL2 (IsBoundedBy.sum s hA), LinearMap.sum_apply, map_sum, _root_.sum_apply]
  exact sum_congr rfl fun k hk ↦ (extend_toL2 (hA k hk) y).symm

/-- The extension to `ℓ²` is multiplicative on bounded operators. -/
theorem extend_mul {A A' : Module.End ℂ M} {c c' : ℝ} (hc : 0 ≤ c) (hA : IsBoundedBy b A c)
    (hA' : IsBoundedBy b A' c') : extend b (A * A') = extend b A * extend b A' := by
  have h : IsBoundedBy b (A * A') (c * c') := fun y ↦ by
    rw [Module.End.mul_apply, mul_assoc]
    exact (hA _).trans (mul_le_mul_of_nonneg_left (hA' y) hc)
  refine ContinuousLinearMap.coeFn_injective ((denseRange_toL2 b).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun y ↦ ?_))
  change extend b (A * A') (toL2 b y) = extend b A (extend b A' (toL2 b y))
  rw [extend_toL2 h, extend_toL2 hA', extend_toL2 hA]
  rfl

/-- **The energy is the expectation value of the Hamiltonian** on the states of finite support. -/
theorem energy_toL2 {A : Module.End ℂ M} {c : ℝ} (hA : IsBoundedBy b A c) (d : X → ℝ) (y : M) :
    energy d (extend b A) (toL2 b y) = (basisInner b y ((diagOp b d + A) y)).re := by
  rw [energy, extend_toL2 hA, inner_toL2, LinearMap.add_apply, map_add, Complex.add_re,
    re_basisInner_diagOp, weightSum, tsum_eq_sum (s := (b.repr y).support)]
  · rfl
  · intro x hx
    rw [toL2_apply, Finsupp.notMem_support_iff.1 hx]
    simp

/-- The states of finite support in `T` are the images of the vectors with coordinates in `T`. -/
theorem mem_trialStates_iff {T : Set X} {ψ : ℓ²(X, ℂ)} :
    ψ ∈ trialStates T ↔ ∃ y : M, (∀ x ∉ T, b.repr y x = 0) ∧ toL2 b y = ψ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨b.repr.symm (Finsupp.ofSupportFinite (⇑ψ) h1), fun x hx ↦ ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      by_contra h
      exact hx (h2 h)
    · refine lp.ext <| funext fun x ↦ ?_
      rw [toL2_apply, LinearEquiv.apply_symm_apply]
      rfl
  · rintro ⟨y, h1, rfl⟩
    refine ⟨(b.repr y).support.finite_toSet.subset fun x hx ↦ Finsupp.mem_support_iff.2 hx,
      fun x hx ↦ ?_⟩
    by_contra h
    exact hx (h1 x h)

variable (b) in
/-- **The ground state energy of a Hamiltonian on the states of finite support**: the infimum of
`Re ⟨y, H y⟩` over the normalized `y` with coordinates in a set `T` of basis vectors. For a
symmetric `H` and a finite nonempty `T` this is the least eigenvalue of the compression of `H` to
the span of `T`; for `T` the whole basis it is the energy without truncation. -/
def groundEnergyOn (H : Module.End ℂ M) (T : Set X) : ℝ :=
  sInf ((fun y ↦ (basisInner b y (H y)).re) ''
    {y | (∀ x ∉ T, b.repr y x = 0) ∧ basisInner b y y = 1})

/-- The ground state energy of `d + A`, `d` diagonal and `A` bounded, on the states of finite
support is that of the extension to `ℓ²`. -/
theorem groundEnergyOn_eq {A : Module.End ℂ M} {c : ℝ} (hA : IsBoundedBy b A c) (d : X → ℝ)
    (T : Set X) : groundEnergyOn b (diagOp b d + A) T = groundEnergy d (extend b A) T := by
  have hn : ∀ y, ‖toL2 b y‖ = 1 ↔ basisInner b y y = 1 := fun y ↦ by
    rw [← ofReal_re_basisInner_self, ← norm_sq_toL2]
    norm_cast
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm
  rw [groundEnergyOn, groundEnergy]
  congr 1
  ext r
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨toL2 b y, ⟨mem_trialStates_iff.2 ⟨y, h1, rfl⟩, (hn y).2 h2⟩, energy_toL2 hA d y⟩
  · rintro ⟨ψ, ⟨h1, h2⟩, rfl⟩
    obtain ⟨y, h3, rfl⟩ := (mem_trialStates_iff (b := b)).1 h1
    exact ⟨y, ⟨h3, (hn y).1 h2⟩, (energy_toL2 hA d y).symm⟩

end Extend

/-! ### Operators that change a level by at most a given number -/

section Banded

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M} {n : X → ℕ}
  {A B : Module.End ℂ M} {c c' : ℕ}

/-- **The operator changes the level `n` by at most `c`**: its matrix elements vanish between basis
vectors whose levels differ by more. -/
def IsBanded (b : Module.Basis X ℂ M) (n : X → ℕ) (c : ℕ) (A : Module.End ℂ M) : Prop :=
  ∀ x x', b.repr (A (b x')) x ≠ 0 → n x ≤ n x' + c ∧ n x' ≤ n x + c

namespace IsBanded

theorem mono (h : IsBanded b n c A) (hc : c ≤ c') : IsBanded b n c' A := fun x x' hx ↦ by
  have := h x x' hx
  omega

theorem zero : IsBanded b n c (0 : Module.End ℂ M) := fun x x' hx ↦ by simp at hx

theorem add (hA : IsBanded b n c A) (hB : IsBanded b n c B) : IsBanded b n c (A + B) :=
  fun x x' hx ↦ by
    by_cases h : b.repr (A (b x')) x = 0
    · refine hB x x' fun h' ↦ hx ?_
      rw [LinearMap.add_apply, map_add, Finsupp.add_apply, h, h', add_zero]
    · exact hA x x' h

theorem smul (z : ℂ) (hA : IsBanded b n c A) : IsBanded b n c (z • A) := fun x x' hx ↦ by
  refine hA x x' fun h ↦ hx ?_
  rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, h, smul_zero]

theorem sum {K : Type*} (s : Finset K) {A : K → Module.End ℂ M}
    (hA : ∀ k ∈ s, IsBanded b n c (A k)) : IsBanded b n c (∑ k ∈ s, A k) :=
  Finset.sum_induction _ (IsBanded b n c) (fun _ _ ↦ add) zero hA

/-- The changes of the level add up in a product. -/
theorem mul (hA : IsBanded b n c A) (hB : IsBanded b n c' B) : IsBanded b n (c + c') (A * B) :=
  fun x x' hx ↦ by
    rw [Module.End.mul_apply, ← b.linearCombination_repr (B (b x')),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply] at hx
    obtain ⟨x₁, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [map_smul, map_smul, Finsupp.smul_apply] at h2
    have h3 := hA x x₁ (right_ne_zero_of_smul h2)
    have h4 := hB x₁ x' (Finsupp.mem_support_iff.1 h1)
    omega

/-- The adjoint changes the level by as much. -/
theorem of_isAdjoint (hA : IsBanded b n c A) (h : IsAdjoint b A B) : IsBanded b n c B :=
  fun x x' hx ↦ (hA x' x fun h' ↦ hx (by rw [← isAdjoint_iff_repr.1 h, h', star_zero])).symm

end IsBanded

end Banded

/-! ### The product basis -/

variable {Y E Z K : Type*} [DecidableEq E]

section Units

variable [DecidableEq Z] {M : Type*} [AddCommGroup M] [Module ℂ M]
  (b : Module.Basis (Y × (E → Z)) ℂ M)

/-- **The matrix unit** `|z⟩⟨z'|` of the index `e`. -/
def indexUnit (e : E) (z z' : Z) : Module.End ℂ M :=
  b.constr ℂ fun x ↦ if x.2 e = z' then b (x.1, Function.update x.2 e z) else 0

@[simp]
theorem indexUnit_basis (e : E) (z z' : Z) (x : Y × (E → Z)) :
    indexUnit b e z z' (b x) = if x.2 e = z' then b (x.1, Function.update x.2 e z) else 0 :=
  b.constr_basis ℂ _ x

theorem repr_indexUnit (e : E) (z z' : Z) (y : M) (x : Y × (E → Z)) :
    b.repr (indexUnit b e z z' y) x =
      if x.2 e = z then b.repr y (x.1, Function.update x.2 e z') else 0 := by
  classical
  have h1 : ∀ x', b.repr (indexUnit b e z z' (b x')) x =
      if x.2 e = z then b.repr (b x') (x.1, Function.update x.2 e z') else 0 := fun x' ↦ by
    rw [indexUnit_basis, apply_ite b.repr, b.repr_self, b.repr_self, map_zero]
    by_cases h2 : x'.2 e = z' ∧ x = (x'.1, Function.update x'.2 e z)
    · obtain ⟨h3, rfl⟩ := h2
      rw [ite_eq_left h3]
      subst h3
      simp
    · by_cases h3 : x.2 e = z
      · rw [ite_eq_left h3, Finsupp.single_eq_of_ne (a := x')]
        · split_ifs with h4
          · rw [Finsupp.single_eq_of_ne fun h ↦ h2 ⟨h4, h⟩]
          · rfl
        · rintro rfl
          refine h2 ⟨by simp, ?_⟩
          subst h3
          simp
      · rw [ite_eq_right h3]
        split_ifs with h4
        · rw [Finsupp.single_eq_of_ne fun h ↦ h2 ⟨h4, h⟩]
        · rfl
  have h2 : Finsupp.lapply x ∘ₗ b.repr.toLinearMap ∘ₗ indexUnit b e z z' =
      if x.2 e = z then Finsupp.lapply (x.1, Function.update x.2 e z') ∘ₗ b.repr.toLinearMap
        else 0 :=
    b.ext fun x' ↦ by
      refine (h1 x').trans ?_
      split_ifs <;> rfl
  refine (LinearMap.congr_fun h2 y).trans ?_
  split_ifs <;> rfl

variable {b} {A : Module.End ℂ M} {e : E}

/-- An operator that commutes with the matrix units of an index preserves its label. -/
theorem eq_of_commute_indexUnit (h : ∀ z z', Commute A (indexUnit b e z z')) {x x' : Y × (E → Z)}
    (hx : b.repr (A (b x')) x ≠ 0) : x.2 e = x'.2 e := by
  by_contra h1
  refine hx ?_
  have h2 := congrArg (fun T : Module.End ℂ M ↦ b.repr (T (b x')) x) (h (x'.2 e) (x'.2 e)).eq
  simp only [Module.End.mul_apply, indexUnit_basis, repr_indexUnit, ite_eq_right h1, ite_true,
    Function.update_eq_self] at h2
  exact h2

/-- The matrix elements of an operator that commutes with the matrix units of an index do not depend
on its label. -/
theorem repr_update_of_commute_indexUnit (h : ∀ z z', Commute A (indexUnit b e z z'))
    {x x' : Y × (E → Z)} (hx : x.2 e = x'.2 e) (z : Z) :
    b.repr (A (b (x'.1, Function.update x'.2 e z))) (x.1, Function.update x.2 e z) =
      b.repr (A (b x')) x := by
  have h2 := congrArg (fun T : Module.End ℂ M ↦ b.repr (T (b x')) (x.1, Function.update x.2 e z))
    (h z (x'.2 e)).eq
  simp only [Module.End.mul_apply, indexUnit_basis, repr_indexUnit, ite_true,
    Function.update_self, Function.update_idem] at h2
  rwa [← hx, Function.update_eq_self] at h2

/-- An operator that commutes with the matrix units of an index does not change its level. -/
theorem IsBanded.of_commute_indexUnit (h : ∀ z z', Commute A (indexUnit b e z z')) (n : Z → ℕ) :
    IsBanded b (fun x ↦ n (x.2 e)) 0 A := fun x x' hx ↦ by
  simp [eq_of_commute_indexUnit h hx]

/-- The adjoint of `|z⟩⟨z'|` is `|z'⟩⟨z|`. -/
theorem isAdjoint_indexUnit (z z' : Z) : IsAdjoint b (indexUnit b e z z') (indexUnit b e z' z) := by
  refine isAdjoint_iff_repr.2 fun x x' ↦ ?_
  rw [repr_indexUnit, indexUnit_basis]
  classical
  split_ifs
  · simp [Finsupp.single_apply, eq_comm]
  · simp

/-- The adjoint of an operator that commutes with the matrix units of an index commutes with them.
-/
theorem commute_indexUnit_of_isAdjoint {B : Module.End ℂ M} (hB : IsAdjoint b A B)
    (h : ∀ z z', Commute A (indexUnit b e z z')) (z z' : Z) : Commute B (indexUnit b e z z') := by
  have h1 := hB.mul (isAdjoint_indexUnit (b := b) (e := e) z' z)
  rw [(h z' z).eq] at h1
  exact (((isAdjoint_indexUnit z' z).mul hB).unique h1)

end Units

omit [DecidableEq E] in
/-- The operator `|0⟩⟨z|` of an index on a basis state. -/
theorem Resets.unit_single {X : Type*} [DecidableEq X] [DecidableEq Z] (𝓡 : Resets E Z X) (e : E)
    (z : Z) (x : X) : 𝓡.unit e z (lp.single 2 x 1) =
      if 𝓡.label e x = z then (lp.single 2 (𝓡.reset e x) (1 : ℂ) : ℓ²(X, ℂ)) else 0 := by
  refine lp.ext <| funext fun x₀ ↦ ?_
  change kernel (𝓡.unit e z) x₀ x = _
  by_cases h : 𝓡.label e x = z ∧ 𝓡.reset e x = x₀
  · obtain ⟨rfl, rfl⟩ := h
    rw [𝓡.kernel_unit_eq_one, ite_eq_left rfl, lp.single_apply_self]
  · rw [𝓡.kernel_unit_eq_zero e z x₀ x fun h1 h2 ↦ h ⟨h1, h2⟩]
    split_ifs with h1
    · rw [lp.single_apply_ne _ _ _ fun h2 ↦ h ⟨h1, h2.symm⟩]
    · rfl

variable [DecidableEq (Y × (E → Z))]

/-- The exchange of two labels of an index. -/
def swapLabel [DecidableEq Z] (e : E) (z z' : Z) : Equiv.Perm (Y × (E → Z)) :=
  (Equiv.refl Y).prodCongr
    { toFun := fun u ↦ Function.update u e (Equiv.swap z z' (u e))
      invFun := fun u ↦ Function.update u e (Equiv.swap z z' (u e))
      left_inv := fun u ↦ by simp
      right_inv := fun u ↦ by simp }

section Prod

variable [DecidableEq Z] (z₀ : Z)

/-- **The operators that reset an index of a product basis**: `|z₀⟩⟨z|` on the index `e`. -/
def Resets.ofProd : Resets E Z (Y × (E → Z)) where
  reset e x := (x.1, Function.update x.2 e z₀)
  label e x := x.2 e
  unit e z := cut {x | x.2 e = z₀} *
    hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) (swapLabel e z₀ z)
  eq_of_reset_eq e x x' h1 h2 := by
    refine Prod.ext (congrArg (fun x ↦ x.1) h1) (funext fun e' ↦ ?_)
    by_cases he : e' = e
    · rw [he, h2]
    · simpa [Function.update_of_ne he] using congrFun (congrArg (fun x ↦ x.2) h1) e'
  kernel_unit_eq_one e x := by
    rw [kernel_cut_mul_hopOp, Set.indicator_of_mem (by simp)]
    have h : swapLabel e z₀ (x.2 e) (x.1, Function.update x.2 e z₀) = x := by simp [swapLabel]
    rw [h, lp.single_apply_self]
    simp
  kernel_unit_eq_zero e z x₀ x h1 := by
    rw [kernel_cut_mul_hopOp]
    by_cases h2 : x₀.2 e = z₀
    · rw [lp.single_apply_ne, mul_zero]
      rintro rfl
      exact h1 (by simp [swapLabel, h2]) (Prod.ext rfl (by simp [swapLabel, ← h2]))
    · rw [Set.indicator_of_notMem h2, zero_mul]

theorem Resets.unit_ofProd_apply (e : E) (z : Z) (ψ : ℓ²(Y × (E → Z), ℂ)) (x : Y × (E → Z)) :
    (Resets.ofProd z₀).unit e z ψ x =
      if x.2 e = z₀ then ψ (x.1, Function.update x.2 e z) else 0 := by
  change cut {x | x.2 e = z₀} (hopOp _ _ (swapLabel e z₀ z) ψ) x = _
  split_ifs with hx
  · rw [cut_apply_of_mem (B := {x : Y × (E → Z) | x.2 e = z₀}) hx]
    have h : swapLabel e z₀ z x = (x.1, Function.update x.2 e z) :=
      Prod.ext rfl (by simp [swapLabel, show x.2 e = z₀ from hx])
    rw [← h]
    exact one_mul _
  · rw [cut_apply_of_notMem (B := {x : Y × (E → Z) | x.2 e = z₀}) hx]

variable {z₀} {S : K → Finset E} {n : Z → ℕ}

/-- **Terms given by their matrix elements in a product basis are local** if the matrix elements of
the `k`-th term vanish unless the labels of the indices outside `S k` agree, do not depend on the
common value of such a label, and vanish between levels that differ by more than one. -/
theorem isLocal_ofProd {h : K → ℓ²(Y × (E → Z), ℂ) →L[ℂ] ℓ²(Y × (E → Z), ℂ)} (hn : n z₀ = 0)
    (hstep : ∀ k e x x', kernel (h k) x x' ≠ 0 →
      n (x.2 e) ≤ n (x'.2 e) + 1 ∧ n (x'.2 e) ≤ n (x.2 e) + 1)
    (heq : ∀ k e, e ∉ S k → ∀ x x', kernel (h k) x x' ≠ 0 → x.2 e = x'.2 e)
    (hconst : ∀ k e, e ∉ S k → ∀ x x' : Y × (E → Z), x.2 e = x'.2 e → ∀ z,
      kernel (h k) (x.1, Function.update x.2 e z) (x'.1, Function.update x'.2 e z) =
        kernel (h k) x x') :
    (Resets.ofProd z₀).IsLocal h S fun e x ↦ n (x.2 e) where
  level_eq e x x' h1 := congrArg n h1
  level_reset e x := by simp [Resets.ofProd, hn]
  level_reset_of_ne e e' x he := by simp [Resets.ofProd, Function.update_of_ne he]
  level_le := hstep
  commute_mulOp k e he G C hG h1 :=
    commute_mulOp_of_kernel hG fun x x' hx ↦ h1 x x' (heq k e he x x' hx)
  commute_unit k e he z := by
    refine ext_kernel fun x x' ↦ ?_
    change h k ((Resets.ofProd z₀).unit e z (lp.single 2 x' 1)) x =
      (Resets.ofProd z₀).unit e z (h k (lp.single 2 x' 1)) x
    rw [Resets.unit_single, Resets.unit_ofProd_apply]
    change h k (if x'.2 e = z then _ else 0) x =
      if x.2 e = z₀ then kernel (h k) (x.1, Function.update x.2 e z) x' else 0
    by_cases h3 : x'.2 e = z
    · rw [ite_eq_left h3]
      change kernel (h k) x (x'.1, Function.update x'.2 e z₀) = _
      split_ifs with h4
      · rw [← hconst k e he x (x'.1, Function.update x'.2 e z₀) (by simpa using h4) z]
        subst h3
        simp
      · by_contra h5
        exact h4 (by simpa using heq k e he _ _ h5)
    · rw [ite_eq_right h3, map_zero]
      split_ifs with h4
      · by_contra h5
        exact h3 (by simpa using (heq k e he _ _ (Ne.symm h5)).symm)
      · rfl

/-- **Terms on the states of finite support are local** if the `k`-th term commutes with the matrix
units of the indices outside `S k` and changes the level of every index by at most one. -/
theorem isLocal_extend {M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis (Y × (E → Z)) ℂ M} {A : K → Module.End ℂ M} {c : K → ℝ}
    (hA : ∀ k, IsBoundedBy b (A k) (c k)) (hn : n z₀ = 0)
    (hstep : ∀ k e, IsBanded b (fun x ↦ n (x.2 e)) 1 (A k))
    (hcomm : ∀ k e, e ∉ S k → ∀ z z', Commute (A k) (indexUnit b e z z')) :
    (Resets.ofProd z₀).IsLocal (fun k ↦ extend b (A k)) S fun e x ↦ n (x.2 e) :=
  isLocal_ofProd hn (fun k e x x' hx ↦ hstep k e x x' (by rwa [kernel_extend (hA k)] at hx))
    (fun k e he x x' hx ↦ eq_of_commute_indexUnit (hcomm k e he)
      (by rwa [kernel_extend (hA k)] at hx))
    fun k e he x x' hx z ↦ by
      rw [kernel_extend (hA k), kernel_extend (hA k)]
      exact repr_update_of_commute_indexUnit (hcomm k e he) hx z

end Prod

end FluxTail

end LGT
