/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterGap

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
symmetries if they are unitary (`LGT.extend_eq_of_commute` in
`LGTLean/Reduction/GappedVacuum.lean`).

If the terms `A_i` do not see the further label `y`, the least energy over all states is that of the
states with a label `y₀` for which the energy `w(y₀)` of the label is least
(`LGT.IsWeaklyCoupled.groundEnergyOn_fiber_eq`).

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterEquation.lean`.

## Main definitions

* `LGT.setLabel` — the operator that sets the further label to a given value.

## Main results

* `LGT.IsWeaklyCoupled.exists_invariant_groundState` — **the ground state is fixed by the
  symmetries that preserve the vacuum component**.
* `LGT.IsWeaklyCoupled.groundEnergyOn_fiber_eq` — the least energy over all values of the further
  label.
-/

noncomputable section

namespace LGT

open Finset ManyBody FluxTail

variable {Y E Z M 𝒬 ι X : Type*} [AddCommGroup M] [Module ℂ M]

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
  rw [repr_apply_eq_sum, Finsupp.sum, sum_eq_single (y₀, l)]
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
    rw [repr_apply_eq_sum, Finsupp.sum] at hx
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
    rw [repr_apply_eq_sum, Finsupp.sum] at hx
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
  obtain ⟨Ω, E₁, hΩ⟩ := h.exists_isGappedVacuum hd y₀ hF
  have hsym : IsAdjoint b (diagOp b d + ∑ i, A i) (diagOp b d + ∑ i, A i) :=
    (isAdjoint_diagOp d).add (IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i)
  refine ⟨Ω, hΩ.vacuum, hΩ.mem, ?_, fun U hU hUT hU0 ↦ hΩ.apply_eq h.sub_pos hU hUT hU0⟩
  rw [hΩ.groundEnergyOn_eq hsym h.sub_pos.le hb, hΩ.energy_eq]

end IsWeaklyCoupled

end LGT
