/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeightRecursion
import LGTLean.Net.Leakage.DiagonalEnd

/-!
# The energy of an excited site, with constants that do not depend on the size of the system

Let `H = K + u + W` be an operator on a system of many sites, where one site is singled out: `u` is
a function of the label of the site, `K` acts trivially on the site, and `W` consists of the terms
that touch the site, with `‖W‖ ≤ w` (`ManyBody.IsSiteSplit`). In this file the site is described by
the label `y k` of a basis vector `k` and by a map `σ` that resets the label to a fixed value `y₀`;
that `K` acts trivially on the site means that it commutes with the operators
`b_k ↦ δ_{y k, l} b_{σ k}` (`ManyBody.resetEnd`).

Let `E₀` be a lower bound of `H` and let `⟨x, W x⟩ ≤ v₀ ‖x‖²` for the vectors with label `y₀`; one
may take `v₀ = w`, and `v₀ = 0` if `W` always changes the label. Then

* `⟨x, K x⟩ ≥ (E₀ - u(y₀) - v₀) ‖x‖²` for every `x` (`ManyBody.IsSiteSplit.le_form_rest`): resetting
  the site gives a trial state for `H`;
* `⟨x, H x⟩ ≥ (E₀ + t - u(y₀) - v₀ - w) ‖x‖²` if `u ≥ t` on the labels in `x`
  (`ManyBody.IsSiteSplit.le_form`).

So a state in which one site has a large energy has a large energy, compared with the ground energy
of the *whole* system, and the total norm of the other terms does not enter. With a height of the
label that `W` raises by at most one, `LGTLean/Net/HeightRecursion.lean` gives tails of the low
eigenvectors in the label of the site whose constants depend only on `u`, `w` and the excitation
energy (`ManyBody.IsSiteSplit.hasTailEnergy`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M Y : Type*} [AddCommGroup M] [Module ℂ M] [DecidableEq Y]

/-- The operator that resets the site from the label `l`: `b_k ↦ b_{σ k}` if `y k = l`, and
`b_k ↦ 0` otherwise. -/
def resetEnd (b : Module.Basis κ ℂ M) (y : κ → Y) (σ : κ → κ) (l : Y) : Module.End ℂ M :=
  b.constr ℂ fun k ↦ if y k = l then b (σ k) else 0

/-- **The decomposition of an operator with respect to one site**: `H = K + u + W`, where `u` is a
function of the label `y` of the site, `K` acts trivially on the site, and `W` is bounded by `w` and
has energy at most `v₀` in the states with label `y₀`. -/
structure IsSiteSplit (b : Module.Basis κ ℂ M) (H K W : Module.End ℂ M) (y : κ → Y) (σ : κ → κ)
    (y₀ : Y) (u : Y → ℝ) (w v₀ : ℝ) : Prop where
  /-- The decomposition. -/
  eq_add : H = K + diagonalEnd b (fun k ↦ (u (y k) : ℂ)) + W
  /-- The rest acts trivially on the site. -/
  commute : ∀ l, Commute K (resetEnd b y σ l)
  /-- The other labels are not changed by `σ`. -/
  inj : ∀ k k', y k = y k' → σ k = σ k' → k = k'
  /-- The label of the site after the reset. -/
  label : ∀ k, y (σ k) = y₀
  /-- The rest is symmetric. -/
  symm_rest : IsAdjoint b K K
  /-- The terms that touch the site are symmetric. -/
  symm : IsAdjoint b W W
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ w
  /-- The terms that touch the site are bounded. -/
  bounded : IsL2Bounded b W w
  /-- Their energy after the reset. -/
  form_le : ∀ x, (∀ k, b.repr x k ≠ 0 → y k = y₀) →
    (basisInner b x (W x)).re ≤ v₀ * ‖toL2 b x‖ ^ 2

variable {b : Module.Basis κ ℂ M} {H K W : Module.End ℂ M} {y : κ → Y} {σ : κ → κ} {y₀ : Y}
  {u : Y → ℝ} {w v₀ : ℝ}

theorem resetEnd_basis (l : Y) (k : κ) :
    resetEnd b y σ l (b k) = if y k = l then b (σ k) else 0 :=
  b.constr_basis ℂ _ k

/-- Two sesquilinear expressions that agree on the basis agree. -/
theorem basisInner_ext {A B C D : Module.End ℂ M}
    (h : ∀ j k, basisInner b (A (b j)) (B (b k)) = basisInner b (C (b j)) (D (b k))) (x z : M) :
    basisInner b (A x) (B z) = basisInner b (C x) (D z) := by
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact LinearMap.congr_fun (b.ext (f₁ := basisInner b (A (b j)) ∘ₗ B)
      (f₂ := basisInner b (C (b j)) ∘ₗ D) (h j)) z
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | smul a x _ hx => simp only [map_smulₛₗ, LinearMap.smul_apply, hx]

/-- The reset is an isometry of the states with label `l`. -/
theorem basisInner_resetEnd (hinj : ∀ k k', y k = y k' → σ k = σ k' → k = k') (l : Y) (x z : M) :
    basisInner b (resetEnd b y σ l x) (resetEnd b y σ l z) =
      basisInner b x (cutoffEnd b (fun k ↦ y k = l) z) := by
  classical
  refine basisInner_ext (C := 1) (fun j k ↦ ?_) x z
  rw [resetEnd_basis, resetEnd_basis, cutoffEnd_basis, one_apply_eq_self]
  by_cases hj : y j = l <;> by_cases hk : y k = l
  · simp only [hj, hk, ite_true, basisInner_basis]
    refine if_congr ⟨fun h ↦ hinj _ _ (hj.trans hk.symm) h, fun h ↦ h ▸ rfl⟩ rfl rfl
  · simp [hj, hk]
  · simp only [hj, hk, ite_true, ite_false, map_zero, LinearMap.zero_apply, basisInner_basis]
    rw [ite_eq_right fun h : j = k ↦ hj (h ▸ hk)]
  · simp [hj, hk]

/-- A vector is the sum of its parts with the different labels. -/
theorem sum_cutoffEnd_label (x : M) :
    ∑ l ∈ (b.repr x).support.image y, cutoffEnd b (fun k ↦ y k = l) x = x := by
  classical
  refine b.ext_elem fun k ↦ ?_
  simp only [map_sum, Finsupp.finsetSum_apply, repr_cutoffEnd, Finset.sum_ite_eq]
  refine ite_eq_left_iff.2 fun h ↦ ?_
  by_contra h1
  exact h (Finset.mem_image_of_mem y (Finsupp.mem_support_iff.2 (Ne.symm h1)))

theorem sum_basisInner_resetEnd (hinj : ∀ k k', y k = y k' → σ k = σ k' → k = k') (x : M)
    {A : Module.End ℂ M} (hA : ∀ l, Commute A (resetEnd b y σ l)) {t : Finset Y}
    (ht : t = (b.repr x).support.image y) (hAt : IsAdjoint b A A) :
    ∑ l ∈ t, basisInner b (resetEnd b y σ l x) (A (resetEnd b y σ l x)) =
      basisInner b x (A x) := by
  have h1 : ∀ l, basisInner b (resetEnd b y σ l x) (A (resetEnd b y σ l x)) =
      basisInner b (A x) (cutoffEnd b (fun k ↦ y k = l) x) := fun l ↦ by
    rw [← hAt, ← mul_apply_eq_comp, (hA l).eq, mul_apply_eq_comp, basisInner_resetEnd hinj]
  rw [Finset.sum_congr rfl fun l _ ↦ h1 l, ← map_sum, ht, sum_cutoffEnd_label, hAt]

theorem repr_resetEnd_ne_zero (hlabel : ∀ k, y (σ k) = y₀) {l : Y} {x : M} {k : κ}
    (hk : b.repr (resetEnd b y σ l x) k ≠ 0) : y k = y₀ := by
  have h : ∀ x, resetEnd b y σ l x ∈ cutoffSpan b fun k ↦ y k = y₀ := fun x ↦ by
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, resetEnd_basis]
    refine Submodule.smul_mem _ _ ?_
    split_ifs
    · refine mem_cutoffSpan.2 fun j hj ↦ ?_
      rw [b.repr_self, Finsupp.single_apply_ne_zero] at hj
      rw [hj.1, hlabel]
    · exact Submodule.zero_mem _
  exact mem_cutoffSpan.1 (h x) k hk

namespace IsSiteSplit

variable (h : IsSiteSplit b H K W y σ y₀ u w v₀)

include h

theorem isAdjoint : IsAdjoint b H H := by
  rw [h.eq_add]
  refine (h.symm_rest.add (isAdjoint_iff.2 fun k l ↦ ?_)).add h.symm
  classical
  rw [repr_diagonalEnd, repr_diagonalEnd, b.repr_self, b.repr_self]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl, Ne.symm hkl]

/-- The quadratic form on the states whose labels have energy at least `t`. -/
theorem add_mul_le (x : M) {t : ℝ} (ht : ∀ k, b.repr x k ≠ 0 → t ≤ u (y k)) :
    (basisInner b x (K x)).re + t * ‖toL2 b x‖ ^ 2 + (basisInner b x (W x)).re ≤
      (basisInner b x (H x)).re := by
  set U := diagonalEnd b fun k ↦ (u (y k) : ℂ) with hU
  have h3 : t * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (U x)).re := by
    rw [norm_toL2_sq x _ subset_rfl, basisInner_eq_sum b subset_rfl, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h4 : star (b.repr x k) * ((u (y k) : ℂ) * b.repr x k) =
        ((u (y k) * ‖b.repr x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast; ring
    rw [hU, repr_diagonalEnd, h4, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (ht k (Finsupp.mem_support_iff.1 hk)) (sq_nonneg _)
  rw [h.eq_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, Complex.add_re,
    Complex.add_re]
  linarith

theorem re_basisInner_of_label {x : M} (hx : ∀ k, b.repr x k ≠ 0 → y k = y₀) :
    (basisInner b x (H x)).re =
      (basisInner b x (K x)).re + u y₀ * ‖toL2 b x‖ ^ 2 + (basisInner b x (W x)).re := by
  have h1 : diagonalEnd b (fun k ↦ (u (y k) : ℂ)) x = (u y₀ : ℂ) • x := b.ext_elem fun k ↦ by
    rw [repr_diagonalEnd, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hk : b.repr x k = 0
    · rw [hk, mul_zero, mul_zero]
    · rw [hx k hk]
  rw [h.eq_add, LinearMap.add_apply, LinearMap.add_apply, h1, map_add, map_add, map_smul,
    Complex.add_re, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul, re_basisInner_self]

/-- **The energy of the rest is at least the ground energy of the whole system**, up to the energy
of the site after the reset. -/
theorem le_form_rest {E₀ : ℝ} (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re)
    (x : M) : (E₀ - u y₀ - v₀) * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (K x)).re := by
  have h1 := sum_basisInner_resetEnd h.inj x h.commute rfl h.symm_rest
  have h2 := sum_basisInner_resetEnd (b := b) h.inj x (A := 1) (fun l ↦ Commute.one_left _) rfl
    fun _ _ ↦ rfl
  simp only [one_apply_eq_self] at h2
  rw [← h1, ← re_basisInner_self, ← h2, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  set z := resetEnd b y σ l x
  have hz : ∀ k, b.repr z k ≠ 0 → y k = y₀ := fun k ↦ repr_resetEnd_ne_zero h.label
  have h3 := hE₀ z
  have h4 := h.form_le z hz
  rw [h.re_basisInner_of_label hz] at h3
  rw [re_basisInner_self]
  linarith

/-- **A state in which the site has energy at least `t` has energy at least
`E₀ + t - u(y₀) - v₀ - w`**, where `E₀` is the ground energy of the whole system. -/
theorem le_form {E₀ : ℝ} (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re)
    {t : ℝ} {x : M} (ht : ∀ k, b.repr x k ≠ 0 → t ≤ u (y k)) :
    (E₀ + t - u y₀ - v₀ - w) * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re := by
  have h1 := h.add_mul_le x ht
  have h2 := h.le_form_rest hE₀ x
  have h3 := (abs_le.1 (abs_re_basisInner_le (b := b) x (W x))).1
  have h4 := mul_le_mul_of_nonneg_left (h.bounded x) (norm_nonneg (toL2 b x))
  nlinarith

/-- The rest does not change the label of the site. -/
theorem label_eq_of_repr_ne_zero {j k : κ} (hj : b.repr (K (b k)) j ≠ 0) : y j = y k := by
  classical
  by_contra hne
  have h1 : resetEnd b y σ (y j) (K (b k)) = 0 := by
    rw [← mul_apply_eq_comp, ← (h.commute _).eq, mul_apply_eq_comp, resetEnd_basis,
      ite_eq_right fun h ↦ hne h.symm, map_zero]
  have h2 := basisInner_resetEnd (b := b) h.inj (y j) (b j) (K (b k))
  rw [h1, map_zero, basisInner_basis_left, repr_cutoffEnd, ite_eq_left rfl] at h2
  exact hj h2.symm

/-- **The tails in the label of a site have local constants.** Let `E₀` be a lower bound of `H`, let
`η` be a height of the labels that the terms at the site raise by at most one, and let the energy
of the site be at least `Λ n` at heights above `n`. Then the energy of the tails is at least
`E₀ + Λ n - u(y₀) - v₀ - w`, and their coupling is at most `w`. -/
theorem hasTailEnergy {E₀ : ℝ}
    (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) {η : Y → ℕ}
    (hη : RaisesBy b (fun k ↦ η (y k)) 1 W) {Λ : ℕ → ℝ} (hΛ : ∀ n l, n < η l → Λ n ≤ u l) :
    HasTailEnergy b H (fun k ↦ η (y k)) w fun n ↦ E₀ + Λ n - u y₀ - v₀ - w where
  symm := h.isAdjoint
  nonneg := h.nonneg
  le_form n x hx := h.le_form hE₀ fun k hk ↦ hΛ n _ (hx k hk)
  coupling n x := by
    classical
    set f := fun k ↦ η (y k) with hf
    set p := cutoffEnd b (fun k ↦ f k ≤ n) x with hp
    have h1 : H p - W (cutoffEnd b (fun k ↦ f k = n) x) ∈ cutoffSpan b fun k ↦ f k ≤ n := by
      have h3 : p - cutoffEnd b (fun k ↦ f k = n) x ∈ cutoffSpan b fun k ↦ f k < n :=
        mem_cutoffSpan.2 fun k hk ↦ by
          by_contra h2
          apply hk
          simp only [hp, repr_cutoffEnd, map_sub, Finsupp.sub_apply]
          split_ifs <;> first | omega | simp
      have h4 : H p - W (cutoffEnd b (fun k ↦ f k = n) x) =
          (K + diagonalEnd b fun k ↦ (u (y k) : ℂ)) p +
            W (p - cutoffEnd b (fun k ↦ f k = n) x) := by
        rw [h.eq_add, LinearMap.add_apply, map_sub]
        abel
      rw [h4]
      refine Submodule.add_mem _ (map_mem_cutoffSpan (fun k hk j hj ↦ ?_) (cutoffEnd_mem x))
        (map_mem_cutoffSpan (fun k hk j hj ↦ (hη k j hj).trans hk) h3)
      have h5 : y j = y k := by
        by_contra hne
        refine hj ?_
        rw [LinearMap.add_apply, map_add, Finsupp.add_apply, repr_diagonalEnd, b.repr_self,
          Finsupp.single_eq_of_ne fun h : j = k ↦ hne (congrArg y h), mul_zero, add_zero]
        by_contra h6
        exact hne (h.label_eq_of_repr_ne_zero h6)
      simpa only [hf, h5] using hk
    have h2 : basisInner b (x - p) (H p) =
        basisInner b (x - p) (W (cutoffEnd b (fun k ↦ f k = n) x)) := by
      have := basisInner_sub_cutoffEnd x h1
      rwa [map_sub, sub_eq_zero] at this
    rw [h2, mul_comm w, mul_assoc]
    exact (abs_re_basisInner_le _ _).trans
      (mul_le_mul_of_nonneg_left (h.bounded _) (norm_nonneg _))

end IsSiteSplit

/-! ### Diagonal operators with bounded terms -/

/-- **One site of a diagonal operator with bounded terms.** Let the terms outside `s` act trivially
on the site, and let the energy `ω` of a basis vector be `u` of the label of the site plus a
function that does not change when the label is reset. -/
theorem IsDiagonalAddTerms.isSiteSplit {τ : Type*} [Fintype τ] [DecidableEq τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c)
    (hinj : ∀ k k', y k = y k' → σ k = σ k' → k = k') (hlabel : ∀ k, y (σ k) = y₀)
    (hω : ∀ k, ω (σ k) + u (y k) = ω k + u y₀) (s : Finset τ)
    (hT : ∀ a ∉ s, ∀ l, Commute (T a) (resetEnd b y σ l)) (hw : ∑ a ∈ s, c a ≤ w) :
    IsSiteSplit b H (diagonalEnd b (fun k ↦ ((ω k - u (y k) : ℝ) : ℂ)) + ∑ a with a ∉ s, T a)
      (∑ a ∈ s, T a) y σ y₀ u w w := by
  have hb : IsL2Bounded b (∑ a ∈ s, T a) w := fun x ↦
    (h.isL2Bounded_sum s x).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hsum : ∀ s : Finset τ, IsAdjoint b (∑ a ∈ s, T a) (∑ a ∈ s, T a) := fun s x z ↦ by
    simp only [LinearMap.sum_apply, map_sum, h.symm]
  refine ⟨b.ext fun k ↦ ?_, fun l ↦ ?_, hinj, hlabel, ?_, hsum s,
    (h.sum_nonneg s).trans hw, hb, fun x _ ↦ ?_⟩
  · have h1 : ∑ a, T a (b k) = ∑ a with a ∉ s, T a (b k) + ∑ a ∈ s, T a (b k) := by
      rw [add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
      congr 2
      ext a
      simp
    simp only [h.apply_basis, LinearMap.add_apply, LinearMap.sum_apply, diagonalEnd_basis, h1]
    push_cast
    module
  · refine Commute.add_left (b.ext fun k ↦ ?_)
      (Commute.sum_left _ _ _ fun a ha ↦ hT a (Finset.mem_filter.1 ha).2 l)
    simp only [mul_apply_eq_comp, resetEnd_basis, diagonalEnd_basis, map_smul]
    split_ifs with hk
    · rw [diagonalEnd_basis, hlabel]
      congr 2
      linarith [hω k]
    · simp
  · refine IsAdjoint.add (isAdjoint_iff.2 fun k l ↦ ?_) (hsum _)
    rw [repr_diagonalEnd, repr_diagonalEnd, b.repr_self, b.repr_self]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  · exact ((le_abs_self _).trans (abs_re_basisInner_le _ _)).trans
      ((mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans (le_of_eq (by ring)))

/-- **The tails in the label of one site of a diagonal operator with bounded terms.** Only the terms
in `s`, of total norm at most `w`, touch the site. The energy of the tails is at least
`E₀ + Λ n - u(y₀) - 2 w` and the coupling is at most `w`: neither the number of the other terms nor
their norm enters. -/
theorem IsDiagonalAddTerms.hasTailEnergy_site {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c)
    (hinj : ∀ k k', y k = y k' → σ k = σ k' → k = k') (hlabel : ∀ k, y (σ k) = y₀)
    (hω : ∀ k, ω (σ k) + u (y k) = ω k + u y₀) (s : Finset τ)
    (hT : ∀ a ∉ s, ∀ l, Commute (T a) (resetEnd b y σ l)) (hw : ∑ a ∈ s, c a ≤ w) {E₀ : ℝ}
    (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) {η : Y → ℕ}
    (hη : ∀ a ∈ s, RaisesBy b (fun k ↦ η (y k)) 1 (T a)) {Λ : ℕ → ℝ}
    (hΛ : ∀ n l, n < η l → Λ n ≤ u l) :
    HasTailEnergy b H (fun k ↦ η (y k)) w fun n ↦ E₀ + Λ n - u y₀ - 2 * w := by
  classical
  have h1 := (h.isSiteSplit hinj hlabel hω s hT hw).hasTailEnergy hE₀
    (RaisesBy.sum _ fun a ha ↦ hη a ha) hΛ
  refine h1.mono le_rfl fun n ↦ le_of_eq (by ring)

end ManyBody

end
