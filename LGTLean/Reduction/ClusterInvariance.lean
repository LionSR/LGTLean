/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterGap
import LGTLean.Reduction.UniformSystem

/-!
# Symmetries of the ground state of a weakly coupled system

Let `H = d + Σ_i A_i` be weakly coupled in the sense of `LGT.IsWeaklyCoupled`. On the states with
one value `y₀` of the further label and the labels of the sites in a finite set `F`, the compression
of `H` has an eigenvector `Ω` with the least energy and the vacuum component one, and it is the only
eigenvector with these two properties. An operator that commutes with `H`, that does not mix these
states with others, and that preserves the vacuum component, therefore fixes `Ω`
(`LGT.IsWeaklyCoupled.exists_invariant_groundState`). In a lattice gauge theory these are the gauge
transformations, if `F` is a union of irreducible representations: the ground state of the
truncated theory is gauge invariant. No unitarity is needed. The ground state among the
square-summable functions is not orthogonal to `Ω` for large `F`, and is fixed by the same
symmetries if they are unitary (`LGT.extend_eq_of_commute`).

If the terms `A_i` do not see the further label `y`, the least energy over all states is that of the
states with a label `y₀` for which the energy `w(y₀)` of the label is least
(`LGT.IsWeaklyCoupled.groundEnergyOn_fiber_eq`).

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterEquation.lean`.

## Main definitions

* `LGT.setLabel` — the operator that sets the further label to a given value.

## Main results

* `LGT.extend_eq_of_commute` — symmetries of a unique eigenvector.
* `LGT.IsWeaklyCoupled.exists_invariant_groundState` — **the ground state is fixed by the
  symmetries that preserve the vacuum component**.
* `LGT.IsWeaklyCoupled.groundEnergyOn_fiber_eq` — the least energy over all values of the further
  label.
-/

noncomputable section

namespace LGT

open Finset ManyBody FluxTail

variable {Y E Z M 𝒬 ι X : Type*} [AddCommGroup M] [Module ℂ M]

/-! ### Coordinates of the images of vectors -/

/-- The coordinates of the image of a vector. -/
theorem repr_apply_eq_sum (b : Module.Basis X ℂ M) (U : Module.End ℂ M) (y : M) (x : X) :
    b.repr (U y) x = ∑ x' ∈ (b.repr y).support, b.repr y x' * b.repr (U (b x')) x := by
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun x' _ ↦ by rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- An operator that does not map basis vectors outside `T` into `T` preserves the vectors without
components in `T`. -/
theorem repr_apply_eq_zero {b : Module.Basis X ℂ M} {U : Module.End ℂ M} {T : Set X}
    (hU : ∀ x x', b.repr (U (b x')) x ≠ 0 → x ∈ T → x' ∈ T) {y : M} (hy : ∀ x ∈ T, b.repr y x = 0)
    {x : X} (hx : x ∈ T) : b.repr (U y) x = 0 := by
  rw [repr_apply_eq_sum]
  refine sum_eq_zero fun x' _ ↦ ?_
  by_cases h : b.repr (U (b x')) x = 0
  · rw [h, mul_zero]
  · rw [hy x' (hU x x' h hx), zero_mul]

/-! ### Symmetries of square-summable eigenvectors -/

section Extend

open scoped lp InnerProductSpace

/-- **A unique eigenvector is fixed by a symmetry that fixes a vector not orthogonal to it.** Let
`U` be a unitary operator on the vectors of finite support, with the inverse `U'`, that commutes
with `H` and does not mix the basis vectors of `S` with others. Let `ψ`, supported in `S`, be a
square-summable solution of `H ψ = E₀ ψ`, of which every solution supported in `S` is a multiple.
If `U Ω = Ω` for a vector `Ω` of finite support with `⟨ψ, Ω⟩ ≠ 0`, the extension of `U` fixes
`ψ`. -/
theorem extend_eq_of_commute {b : Module.Basis X ℂ M} {U U' H : Module.End ℂ M}
    (hU : IsAdjoint b U U') (h1 : U' * U = 1) (hcomm : Commute U' H) {S : Set X}
    (hS : ∀ x x', b.repr (U' (b x)) x' ≠ 0 → x' ∈ S → x ∈ S) {E₀ : ℝ} {ψ : ℓ²(X, ℂ)}
    (hψS : ∀ x ∉ S, ψ x = 0) (hψ : ∀ x, actL2 b H ψ x = E₀ * ψ x)
    (huniq : ∀ u : ℓ²(X, ℂ), (∀ x ∉ S, u x = 0) → (∀ x, actL2 b H u x = E₀ * u x) →
      u = ⟪ψ, u⟫_ℂ • ψ) {Ω : M} (hΩ : U Ω = Ω) (h0 : ⟪ψ, toL2 b Ω⟫_ℂ ≠ 0) :
    extend b U ψ = ψ := by
  have hB : IsBoundedBy b U 1 := isBoundedBy_one_of_sum (ι := Unit) (A := fun _ ↦ U)
    (A' := fun _ ↦ U') (fun _ ↦ hU) (by simpa using h1) ()
  have hB' := hB.adjoint zero_le_one hU
  have key : ∀ y, ⟪toL2 b y, extend b U ψ⟫_ℂ = ⟪toL2 b (U' y), ψ⟫_ℂ := fun y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_extend zero_le_one hB hU,
      extend_toL2 hB']
  have hH : ∀ y, ⟪toL2 b (H y), ψ⟫_ℂ = E₀ * ⟪toL2 b y, ψ⟫_ℂ := fun y ↦ by
    have h2 : (innerSL ℂ ψ).toLinearMap ∘ₗ toL2 b ∘ₗ H =
        (E₀ : ℂ) • ((innerSL ℂ ψ).toLinearMap ∘ₗ toL2 b) := b.ext fun x ↦ by
      change ⟪ψ, toL2 b (H (b x))⟫_ℂ = E₀ * ⟪ψ, toL2 b (b x)⟫_ℂ
      rw [← inner_conj_symm, show ⟪toL2 b (H (b x)), ψ⟫_ℂ = E₀ * ψ x from hψ x,
        ← inner_conj_symm ψ, inner_toL2_basis, map_mul, Complex.conj_ofReal]
    have h3 : ⟪ψ, toL2 b (H y)⟫_ℂ = E₀ * ⟪ψ, toL2 b y⟫_ℂ := LinearMap.congr_fun h2 y
    rw [← inner_conj_symm, h3, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have h2 := huniq (extend b U ψ) (fun x hx ↦ ?_) fun x ↦ ?_
  · set c := ⟪ψ, extend b U ψ⟫_ℂ with hc
    have h3 : c * ⟪toL2 b Ω, ψ⟫_ℂ = ⟪toL2 b Ω, ψ⟫_ℂ := by
      rw [← inner_smul_right, ← h2, key]
      congr 2
      conv_lhs => rw [← hΩ, ← Module.End.mul_apply, h1, Module.End.one_apply]
    have h4 : ⟪toL2 b Ω, ψ⟫_ℂ ≠ 0 := fun h4 ↦ h0 (by rw [← inner_conj_symm, h4, map_zero])
    rw [h2, mul_eq_right₀ h4 |>.1 h3, one_smul]
  · rw [← inner_toL2_basis b x, key, lp.inner_eq_tsum]
    refine (tsum_congr fun x' ↦ ?_).trans tsum_zero
    by_cases h3 : b.repr (U' (b x)) x' = 0
    · rw [toL2_apply, h3, inner_zero_left]
    · rw [hψS x' fun h4 ↦ hx (hS x x' h3 h4), inner_zero_right]
  · rw [actL2, key, ← inner_toL2_basis b x, key,
      show U' (H (b x)) = H (U' (b x)) from LinearMap.congr_fun hcomm.eq (b x), hH]

end Extend

/-! ### The spectator label -/

/-- **The operator that sets the further label to `y₁`**: `|y, l⟩ ↦ |y₁, l⟩`. -/
def setLabel (b : Module.Basis (Y × (E → Z)) ℂ M) (y₁ : Y) : Module.End ℂ M :=
  b.constr ℂ fun x ↦ b (y₁, x.2)

theorem setLabel_basis (b : Module.Basis (Y × (E → Z)) ℂ M) (y₁ : Y) (x : Y × (E → Z)) :
    setLabel b y₁ (b x) = b (y₁, x.2) := b.constr_basis ℂ _ x

/-- The coordinates of a vector with the label `y₀` after setting the label. -/
theorem repr_setLabel {b : Module.Basis (Y × (E → Z)) ℂ M} {y₀ y₁ : Y} {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → x.1 = y₀) (l : E → Z) :
    b.repr (setLabel b y₁ y) (y₁, l) = b.repr y (y₀, l) := by
  classical
  rw [repr_apply_eq_sum, sum_eq_single (y₀, l)]
  · rw [setLabel_basis, b.repr_self, Finsupp.single_eq_same, mul_one]
  · intro x hx hne
    rw [setLabel_basis, b.repr_self, Finsupp.single_eq_of_ne, mul_zero]
    intro h
    refine hne (Prod.ext (hy x (Finsupp.mem_support_iff.1 hx)) ?_)
    exact (congrArg Prod.snd h).symm
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_mul]

theorem repr_setLabel_ne_zero {b : Module.Basis (Y × (E → Z)) ℂ M} {y₀ y₁ : Y} {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → x.1 = y₀) {x : Y × (E → Z)}
    (hx : b.repr (setLabel b y₁ y) x ≠ 0) : x.1 = y₁ ∧ b.repr y (y₀, x.2) ≠ 0 := by
  classical
  have h1 : x.1 = y₁ := by
    rw [repr_apply_eq_sum] at hx
    obtain ⟨x', _, h⟩ := exists_ne_zero_of_sum_ne_zero hx
    rw [setLabel_basis] at h
    by_contra h1
    refine right_ne_zero_of_mul h ?_
    rw [b.repr_self, Finsupp.single_eq_of_ne]
    exact fun h2 ↦ h1 (congrArg Prod.fst h2)
  refine ⟨h1, ?_⟩
  rw [← repr_setLabel (y₁ := y₁) hy]
  rwa [show (y₁, x.2) = x from Prod.ext h1.symm rfl]

/-- Setting the label preserves the inner product of vectors with one label. -/
theorem basisInner_setLabel {b : Module.Basis (Y × (E → Z)) ℂ M} {y₀ y₁ : Y} {y y' : M}
    (hy : ∀ x, b.repr y x ≠ 0 → x.1 = y₀) (hy' : ∀ x, b.repr y' x ≠ 0 → x.1 = y₀) :
    basisInner b (setLabel b y₁ y) (setLabel b y₁ y') = basisInner b y y' := by
  classical
  have h : ∀ x ∈ (b.repr y).support, (y₀, x.2) = x := fun x hx ↦
    Prod.ext (hy x (Finsupp.mem_support_iff.1 hx)).symm rfl
  rw [basisInner_eq_sum b (s := (b.repr y).support.image fun x ↦ (y₁, x.2)), sum_image,
    basisInner_eq_sum b subset_rfl]
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [repr_setLabel hy, repr_setLabel hy', h x hx]
  · intro x hx x' hx' hxx'
    rw [← h x hx, ← h x' hx', (Prod.ext_iff.1 hxx').2]
  · intro x hx
    obtain ⟨h1, h2⟩ := repr_setLabel_ne_zero hy (Finsupp.mem_support_iff.1 hx)
    exact mem_image.2 ⟨(y₀, x.2), Finsupp.mem_support_iff.2 h2, Prod.ext h1.symm rfl⟩

namespace IsWeaklyCoupled

variable [Fintype E] [DecidableEq E] [DecidableEq Z] [AddCommGroup 𝒬] [Fintype ι]
  {b : Module.Basis (Y × (E → Z)) ℂ M} {A : ι → Module.End ℂ M} {S : ι → Finset E} {φ : Z → ℝ}
  {σ : (E → Z) → 𝒬} {z₀ : Z} {v Δ : ℝ} {n k : ℕ}

/-- **The least energy over all values of the further label** is that of the states with a label
`y₀` of least energy `w(y₀)`, if the terms `A_i` do not see the label. -/
theorem groundEnergyOn_fiber_eq (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k)
    {d : Y × (E → Z) → ℝ} {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e))
    (hA : ∀ i y₁, Commute (A i) (setLabel b y₁)) {e₀ : ℝ}
    (hb : ∀ y, e₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re)
    {y₀ : Y} (hy₀ : ∀ y, w y₀ ≤ w y) {R : Set Z} (hR : z₀ ∈ R) :
    groundEnergyOn b (diagOp b d + ∑ i, A i) {x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ R} =
      groundEnergyOn b (diagOp b d + ∑ i, A i) {x | ∀ e, x.2 e ∈ R} := by
  refine le_antisymm (le_groundEnergyOn ⟨(y₀, fun _ ↦ z₀), fun _ ↦ hR⟩ fun y hy ↦ ?_)
    (le_groundEnergyOn ⟨(y₀, fun _ ↦ z₀), rfl, fun _ ↦ hR⟩ fun y hy ↦
      groundEnergyOn_mul_le hb fun x hx ↦ by_contra fun h1 ↦ hx (hy x h1).2)
  refine mul_le_of_fiber Prod.fst (fun x x' hx ↦ (h.eq_of_ne_zero d x x' hx).1)
    (fun y₁ y hy ↦ ?_) hy
  have hy1 : ∀ x, b.repr y x ≠ 0 → x.1 = y₁ := fun x hx ↦ (hy x hx).2
  have h1 := groundEnergyOn_mul_le (T := {x : Y × (E → Z) | x.1 = y₀ ∧ ∀ e, x.2 e ∈ R}) hb
    (Ψ := setLabel b y₀ y) fun x hx ↦ by_contra fun h2 ↦ by
      obtain ⟨h3, h4⟩ := repr_setLabel_ne_zero hy1 h2
      exact hx ⟨h3, (hy _ h4).1⟩
  rw [basisInner_setLabel hy1 hy1] at h1
  refine h1.trans ?_
  -- the interaction
  have h2 : basisInner b (setLabel b y₀ y) ((∑ i, A i) (setLabel b y₀ y)) =
      basisInner b y ((∑ i, A i) y) := by
    have h3 : (∑ i, A i) (setLabel b y₀ y) = setLabel b y₀ ((∑ i, A i) y) :=
      LinearMap.congr_fun (Commute.sum_left _ _ _ fun i _ ↦ hA i y₀).eq y
    rw [h3, basisInner_setLabel hy1 fun x hx ↦ ?_]
    rw [repr_apply_eq_sum] at hx
    obtain ⟨x', hx', h4⟩ := exists_ne_zero_of_sum_ne_zero hx
    have h5 := right_ne_zero_of_mul h4
    rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at h5
    obtain ⟨i, _, h6⟩ := exists_ne_zero_of_sum_ne_zero h5
    exact (h.fst_eq i x x' h6).trans (hy1 x' (Finsupp.mem_support_iff.1 hx'))
  -- the diagonal energy
  have h3 : (basisInner b (setLabel b y₀ y) (diagOp b d (setLabel b y₀ y))).re ≤
      (basisInner b y (diagOp b d y)).re := by
    classical
    have h4 : ∀ x ∈ (b.repr y).support, (y₁, x.2) = x := fun x hx ↦
      Prod.ext (hy1 x (Finsupp.mem_support_iff.1 hx)).symm rfl
    rw [basisInner_eq_sum b (s := (b.repr y).support.image fun x ↦ (y₀, x.2)), sum_image,
      basisInner_eq_sum b subset_rfl, Complex.re_sum, Complex.re_sum]
    · refine sum_le_sum fun x hx ↦ ?_
      rw [repr_diagOp, repr_diagOp, repr_setLabel hy1, h4 x hx, mul_left_comm,
        mul_left_comm (star _), Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hd, hd]
      exact add_le_add_left (hy₀ _) _
    · intro x hx x' hx' hxx'
      rw [← h4 x hx, ← h4 x' hx', (Prod.ext_iff.1 hxx').2]
    · intro x hx
      obtain ⟨h1, h2⟩ := repr_setLabel_ne_zero hy1 (Finsupp.mem_support_iff.1 hx)
      exact mem_image.2 ⟨(y₁, x.2), Finsupp.mem_support_iff.2 h2, Prod.ext h1.symm rfl⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, Complex.add_re, Complex.add_re,
    h2]
  linarith

/-- **The ground state is fixed by the symmetries that preserve the vacuum component.** On the
states with the label `y₀` and the labels of the sites in a finite set `F` containing the vacuum
there is a state `Ω` with the vacuum component one whose energy is the least energy of these states,
and `U Ω = Ω` for every operator `U` that commutes with `H = d + Σ_i A_i`, does not mix these states
with others, and preserves the vacuum component of every vector. -/
theorem exists_invariant_groundState (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k)
    {d : Y × (E → Z) → ℝ} {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) {e₀ : ℝ}
    (hb : ∀ y, e₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re)
    (y₀ : Y) {F : Finset Z} (hF : z₀ ∈ F) :
    ∃ Ω : M, b.repr Ω (y₀, fun _ ↦ z₀) = 1 ∧
      (∀ x, b.repr Ω x ≠ 0 → x.1 = y₀ ∧ ∀ e, x.2 e ∈ F) ∧
      (basisInner b Ω ((diagOp b d + ∑ i, A i) Ω)).re =
        groundEnergyOn b (diagOp b d + ∑ i, A i) {x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ F} *
          (basisInner b Ω Ω).re ∧
      ∀ U : Module.End ℂ M, Commute U (diagOp b d + ∑ i, A i) →
        (∀ x x', b.repr (U (b x')) x ≠ 0 →
          (x.1 = y₀ ∧ (∀ e, x.2 e ∈ F) ↔ x'.1 = y₀ ∧ ∀ e, x'.2 e ∈ F)) →
        (∀ y, b.repr (U y) (y₀, fun _ ↦ z₀) = b.repr y (y₀, fun _ ↦ z₀)) → U Ω = Ω := by
  classical
  obtain ⟨Ω, E₁, hΩ0, hΩ, hΩe, hgap⟩ := h.forget.exists_groundState hd y₀ hF
  set H := diagOp b d + ∑ i, A i with hH
  set T : Set (Y × (E → Z)) := {x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ F} with hT
  have hΩT : ∀ x, b.repr Ω x ≠ 0 → x ∈ T := fun x hx ↦ ⟨(hΩ x hx).1, (hΩ x hx).2.1⟩
  have hsym : IsAdjoint b H H :=
    (isAdjoint_diagOp d).add (IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i)
  have hN0 : basisInner b Ω Ω ≠ 0 := fun h2 ↦ by
    rw [basisInner_self_eq_zero_iff] at h2
    rw [h2] at hΩ0
    simp at hΩ0
  have hN : 0 < (basisInner b Ω Ω).re := by
    refine lt_of_le_of_ne (re_basisInner_self_nonneg b Ω) fun h1 ↦ hN0 ?_
    rw [← ofReal_re_basisInner_self, ← h1, Complex.ofReal_zero]
  -- the part of a vector orthogonal to `Ω`
  set c : M → ℂ := fun y ↦ basisInner b Ω y / basisInner b Ω Ω with hc
  have hsub : ∀ {y : M}, (∀ x, b.repr y x ≠ 0 → x ∈ T) → ∀ a : ℂ, ∀ x,
      b.repr (y - a • Ω) x ≠ 0 → x ∈ T := fun {y} hy a x hx ↦ by
    by_contra h1
    refine hx ?_
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, not_not.1 fun h2 ↦ h1 (hy x h2),
      not_not.1 fun h2 ↦ h1 (hΩT x h2), smul_zero, sub_zero]
  have horth : ∀ y, basisInner b Ω (y - c y • Ω) = 0 := fun y ↦ by
    rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hN0, sub_self]
  have horth' : ∀ y, basisInner b (y - c y • Ω) Ω = 0 := fun y ↦ by
    rw [← star_basisInner, horth, star_zero]
  have hadd : ∀ u u' w, basisInner b (u + u') w = basisInner b u w + basisInner b u' w :=
    fun u u' w ↦ by rw [map_add, LinearMap.add_apply]
  have hsmul : ∀ (a : ℂ) u w, basisInner b (a • u) w = star a * basisInner b u w :=
    fun a u w ↦ by rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; rfl
  have hpos := h.sub_pos
  have hgap' : ∀ {y : M}, (∀ x, b.repr y x ≠ 0 → x ∈ T) →
      (E₁ + (Δ - 2 * Real.exp 1 * n * v)) * (basisInner b (y - c y • Ω) (y - c y • Ω)).re ≤
        (basisInner b (y - c y • Ω) (H (y - c y • Ω))).re := fun {y} hy ↦
    hgap 0 _ (fun l _ hl _ ↦ h.sub_le_sum hl) _
      (fun x hx ↦ ⟨(hsub hy _ x hx).1, (hsub hy _ x hx).2, rfl⟩) (horth y)
  -- `E₁` is the least energy
  have hE₁ : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ T) →
      E₁ * (basisInner b y y).re ≤ (basisInner b y (H y)).re := fun y hy ↦ by
    set y' := y - c y • Ω with hy'
    have h1 : y = y' + c y • Ω := by rw [hy']; abel
    have h2 := hgap' hy
    rw [← hy'] at h2
    have h3 : basisInner b y' (H Ω) = 0 := by
      rw [hΩe y' (hsub hy _), horth', mul_zero]
    have h4 : basisInner b Ω (H y') = 0 := by
      rw [← hsym, ← star_basisInner, h3, star_zero]
    have h5 : basisInner b y y = basisInner b y' y' +
        ((‖c y‖ ^ 2 : ℝ) : ℂ) * basisInner b Ω Ω := by
      conv_lhs => rw [h1]
      rw [hadd, map_add, map_add, hsmul, hsmul,
        map_smul, map_smul, horth, horth', Complex.ofReal_pow, ← Complex.conj_mul',
        ← Complex.star_def, smul_eq_mul, smul_eq_mul]
      ring
    have h6 : basisInner b y (H y) = basisInner b y' (H y') +
        ((‖c y‖ ^ 2 * E₁ : ℝ) : ℂ) * basisInner b Ω Ω := by
      conv_lhs => rw [h1]
      rw [map_add H, map_smul H, hadd, map_add, map_add, hsmul,
        hsmul, map_smul, map_smul, h3, h4, hΩe Ω hΩT, Complex.ofReal_mul,
        Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, smul_eq_mul, smul_eq_mul]
      ring
    rw [h5, h6, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith [mul_nonneg hpos.le (re_basisInner_self_nonneg b y')]
  have hE : groundEnergyOn b H T = E₁ := by
    refine le_antisymm ?_ (le_groundEnergyOn ⟨(y₀, fun _ ↦ z₀), rfl, fun _ ↦ hF⟩ hE₁)
    have h1 := groundEnergyOn_mul_le hb (T := T) (Ψ := Ω) fun x hx ↦
      by_contra fun h2 ↦ hx (hΩT x h2)
    rw [hΩe Ω hΩT, Complex.re_ofReal_mul] at h1
    exact le_of_mul_le_mul_right h1 hN
  refine ⟨Ω, hΩ0, hΩT, ?_, fun U hU hUT hU0 ↦ ?_⟩
  · rw [hE, hΩe Ω hΩT, Complex.re_ofReal_mul]
  -- the image of `Ω` has the same energy
  have hUΩ : ∀ x, b.repr (U Ω) x ≠ 0 → x ∈ T := fun x hx ↦ by
    rw [repr_apply_eq_sum] at hx
    obtain ⟨x', hx', h1⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact (hUT x x' (right_ne_zero_of_mul h1)).2 (hΩT x' (Finsupp.mem_support_iff.1 hx'))
  have hΩx : ∀ x ∈ T, b.repr (H Ω) x = E₁ * b.repr Ω x := fun x hx ↦ by
    have h2 := hΩe (b x) fun x' hx' ↦ by
      have h3 : x' = x := by
        by_contra h3
        rw [b.repr_self, Finsupp.single_eq_of_ne h3] at hx'
        exact hx' rfl
      exact h3 ▸ hx
    rwa [basisInner_basis_left, basisInner_basis_left] at h2
  have hUe : ∀ x ∈ T, b.repr (H (U Ω)) x = E₁ * b.repr (U Ω) x := fun x hx ↦ by
    have h1 : ∀ x ∈ T, b.repr (H Ω - (E₁ : ℂ) • Ω) x = 0 := fun x hx ↦ by
      rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hΩx x hx, smul_eq_mul, sub_self]
    have h2 := repr_apply_eq_zero (fun x x' h3 h4 ↦ (hUT x x' h3).1 h4) h1 hx
    have h3 : H (U Ω) = U (H Ω) := (LinearMap.congr_fun hU.eq Ω).symm
    rw [map_sub, map_smul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, ← h3,
      smul_eq_mul, sub_eq_zero] at h2
    exact h2
  -- the difference is an eigenvector without vacuum component
  set δ := U Ω - Ω with hδ
  have hδT : ∀ x, b.repr δ x ≠ 0 → x ∈ T := by
    have h1 := hsub hUΩ 1
    rwa [one_smul] at h1
  set δ' := δ - c δ • Ω with hδ'
  have hδe : ∀ x ∈ T, b.repr (H δ') x = E₁ * b.repr δ' x := fun x hx ↦ by
    simp only [hδ', hδ, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      hUe x hx, hΩx x hx]
    ring
  have hδ0 : δ' = 0 := by
    have h1 : basisInner b δ' (H δ') = E₁ * basisInner b δ' δ' := by
      rw [basisInner_eq_sum b subset_rfl, basisInner_eq_sum b subset_rfl, mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [hδe x (hsub hδT _ x (Finsupp.mem_support_iff.1 hx))]
      ring
    have h2 := hgap' hδT
    rw [← hδ', h1, Complex.re_ofReal_mul] at h2
    have h3 : (basisInner b δ' δ').re = 0 := by
      nlinarith [re_basisInner_self_nonneg b δ']
    rw [← basisInner_self_eq_zero_iff b, ← ofReal_re_basisInner_self, h3, Complex.ofReal_zero]
  have h1 : b.repr δ (y₀, fun _ ↦ z₀) = 0 := by
    rw [hδ, map_sub, Finsupp.sub_apply, hU0, sub_self]
  have h2 : δ = c δ • Ω := sub_eq_zero.1 hδ0
  have h3 : c δ = 0 := by
    have h4 := congrArg (fun y ↦ b.repr y (y₀, fun _ ↦ z₀)) h2
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hΩ0, h1, mul_one] at h4
    exact h4.symm
  rw [h3, zero_smul] at h2
  exact sub_eq_zero.1 h2

end IsWeaklyCoupled

end LGT
