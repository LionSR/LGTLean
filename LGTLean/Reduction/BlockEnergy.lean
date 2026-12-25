/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensityShift
import LGTLean.Reduction.GroundStateBox
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The ground state energy of a system made of blocks

Let `B` be a commutative group, such as the fluxes `ℤ` or `ℤ_N` of a link, `E` and `K` finite sets,
such as the links and the plaquettes of a lattice, and let on the functions of `l ∈ B^E`

`(H ψ)(l) = Σ_e φ(l_e) ψ(l) - c Σ_k (ψ(l + w_k) + ψ(l - w_k))`, `φ ≥ 0`, `φ(0) = 0`, `c ≥ 0`

(`LGT.FluxTail.IsFluxSystem`). Suppose that `E` contains disjoint copies of a set `E₁`, labelled by
a finite set `ι`, and `K` the corresponding copies of a set `K₁`, whose shifts act within the copy
of `E₁` as shifts `w¹_k` that do not depend on the copy (`LGT.FluxTail.IsBlockSystem`). Then

`|ι| E₀(E₁, K₁) - 2c (|K| - |ι| |K₁|) ≤ E₀(E, K) ≤ |ι| E₀(E₁, K₁)`

(`LGT.FluxTail.IsFluxSystem.le_groundEnergy_of_blocks`,
`LGT.FluxTail.IsFluxSystem.groundEnergy_le_card_mul`).

*The argument.* For the lower bound the energy is at least that of the blocks minus `2c` for every
other shift. For the upper bound the trial state is the product of a state in every block and of
`l_e = 0` for the other `e`. The state of the block may be chosen nonnegative, because this does not
raise its energy; the shifts that belong to no block then lower the energy, as `-c ≤ 0`.

These are the subadditivity and superadditivity from which the energy density in infinite volume is
obtained; for a sequence of real numbers with these properties the limit is
`LGT.FluxTail.exists_tendsto_div_pow`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.IsFluxSystem` — the Hamiltonians considered.
* `LGT.FluxTail.meanDiag`, `LGT.FluxTail.meanShift` — the mean values of the two terms.
* `LGT.FluxTail.IsBlockSystem` — the blocks.

## Main results

* `LGT.FluxTail.IsFluxSystem.groundEnergy_le_card_mul`,
  `LGT.FluxTail.IsFluxSystem.le_groundEnergy_of_blocks` — the energy of a system made of blocks;
  `LGT.FluxTail.IsFluxSystem.groundEnergy_le_card_mul_of_mem` — the upper bound under constraints.
* `LGT.FluxTail.exists_tendsto_div_pow` — the density of a subadditive sequence on cubes.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

variable {B : Type*} [AddCommGroup B] {E K : Type*} [Fintype E] [Fintype K]

/-- **The Hamiltonian `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})`** on the functions of `l ∈ B^E`. -/
structure IsFluxSystem (𝓗 : HopData (E → B) K) (φ : B → ℝ) (c : ℝ) (w : K → E → B) : Prop where
  diag : ∀ l, 𝓗.diag l = ∑ e, φ (l e)
  perm : ∀ k l, 𝓗.perm k l = l + w k
  coeff : ∀ k l, 𝓗.coeff k l = ((-c : ℝ) : ℂ)

omit [AddCommGroup B] in
/-- **The mean value of `Σ_e φ(l_e)`** in a state. -/
def meanDiag (φ : B → ℝ) (y : ℓ²(E → B, ℂ)) : ℝ :=
  ∑' l, (∑ e, φ (l e)) * ‖y l‖ ^ 2

omit [Fintype E] in
/-- **The mean value of `Σ_k (T_{w_k} + T_{-w_k})/2`** in a state. -/
def meanShift (w : K → E → B) (y : ℓ²(E → B, ℂ)) : ℝ :=
  ∑ k, (∑' l, conj (y l) * y (l + w k)).re

namespace IsFluxSystem

variable {𝓗 : HopData (E → B) K} {φ : B → ℝ} {c : ℝ} {w : K → E → B}

theorem energy_eq (h : IsFluxSystem 𝓗 φ c w) (y : ℓ²(E → B, ℂ)) :
    energy 𝓗.diag (hoppingPart 𝓗) y = ∑' l, (∑ e, φ (l e)) * ‖y l‖ ^ 2 -
      2 * c * ∑ k, (∑' l, conj (y l) * y (l + w k)).re := by
  have h1 : energy 𝓗.diag (hoppingPart 𝓗) y = 𝓗.form y := (form_eq 𝓗 y).symm
  rw [h1, HopData.form, sub_eq_add_neg]
  congr 1
  · exact tsum_congr fun l ↦ by rw [h.diag]
  · rw [mul_assoc, ← mul_neg, ← neg_mul]
    refine congrArg (2 * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.re_ofReal_mul, ← tsum_mul_left]
    refine congrArg _ (tsum_congr fun l ↦ ?_)
    rw [h.coeff, h.perm]
    ring

theorem energy_eq_mean (h : IsFluxSystem 𝓗 φ c w) (y : ℓ²(E → B, ℂ)) :
    energy 𝓗.diag (hoppingPart 𝓗) y = meanDiag φ y - 2 * c * meanShift w y :=
  h.energy_eq y

omit [Fintype K] in
theorem zero_le_diag (h : IsFluxSystem 𝓗 φ c w) (hφ : ∀ b, 0 ≤ φ b) (l : E → B) :
    0 ≤ 𝓗.diag l := by
  rw [h.diag]
  exact sum_nonneg fun e _ ↦ hφ _

/-- The least energy in a set `S` of configurations is a lower bound of the energy, for functions of
finite support in `S`. -/
theorem groundEnergy_mul_tsum_le (h : IsFluxSystem 𝓗 φ c w) (hφ : ∀ b, 0 ≤ φ b) {S : Set (E → B)}
    {y : (E → B) → ℂ} (hy : (Function.support y).Finite) (hyS : Function.support y ⊆ S) :
    𝓗.groundEnergy S * ∑' l, ‖y l‖ ^ 2 ≤ ∑' l, (∑ e, φ (l e)) * ‖y l‖ ^ 2 -
      2 * c * ∑ k, (∑' l, conj (y l) * y (l + w k)).re := by
  set Y : ℓ²(E → B, ℂ) := ⟨y, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    (hy.subset fun l hl h ↦ hl (by simp [h])))⟩
  have h1 := groundEnergy_mul_le (d := 𝓗.diag) (d₀ := 0) (h.zero_le_diag hφ) (hoppingPart 𝓗)
    (S := S) (y := Y) ⟨hy, hyS⟩
  rw [← tsum_norm_sq, h.energy_eq] at h1
  exact h1

/-- The least energy in a set of configurations is a lower bound of the energy, for real
functions. -/
theorem groundEnergy_mul_tsum_le_real (h : IsFluxSystem 𝓗 φ c w) (hφ : ∀ b, 0 ≤ φ b)
    {S : Set (E → B)} {y : (E → B) → ℝ} (hy : (Function.support y).Finite)
    (hyS : Function.support y ⊆ S) :
    𝓗.groundEnergy S * ∑' l, y l ^ 2 ≤ ∑' l, (∑ e, φ (l e)) * y l ^ 2 -
      2 * c * ∑ k, ∑' l, y l * y (l + w k) := by
  have hsub : Function.support (fun l ↦ (y l : ℂ)) ⊆ Function.support y := fun l hl h' ↦
    hl (by simp [h'])
  have h1 := h.groundEnergy_mul_tsum_le hφ (hy.subset hsub) (hsub.trans hyS)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re] at h1
  exact h1

/-- The correlation of a function with its translate is at most its norm squared. -/
theorem re_tsum_conj_mul_le {A : Type*} [AddCommGroup A] {y : A → ℂ}
    (hy : (Function.support y).Finite) (a : A) :
    (∑' l, conj (y l) * y (l + a)).re ≤ ∑' l, ‖y l‖ ^ 2 := by
  have h0 : Summable fun l ↦ ‖y l‖ ^ 2 :=
    summable_of_hasFiniteSupport (hy.subset fun l hl h ↦ hl (by simp [h]))
  have h1 : Summable fun l ↦ ‖y (l + a)‖ ^ 2 := (Equiv.addRight a).summable_iff.2 h0
  have h2 : ∑' l, ‖y (l + a)‖ ^ 2 = ∑' l, ‖y l‖ ^ 2 :=
    (Equiv.addRight a).tsum_eq fun l ↦ ‖y l‖ ^ 2
  have h3 : Summable fun l ↦ conj (y l) * y (l + a) :=
    summable_of_hasFiniteSupport (hy.subset fun l hl h ↦ hl (by simp [h]))
  rw [Complex.re_tsum h3]
  have h4 : ∑' l, (‖y l‖ ^ 2 + ‖y (l + a)‖ ^ 2) / 2 = ∑' l, ‖y l‖ ^ 2 := by
    rw [tsum_div_const, h0.tsum_add h1, h2]
    ring
  rw [← h4]
  refine Summable.tsum_le_tsum (fun l ↦ ?_) (Complex.hasSum_re h3.hasSum).summable
    ((h0.add h1).div_const 2)
  have h5 := (Complex.re_le_norm (conj (y l) * y (l + a)))
  rw [norm_mul, RCLike.norm_conj] at h5
  nlinarith [sq_nonneg (‖y l‖ - ‖y (l + a)‖)]

end IsFluxSystem

/-- **The ground state energy is a lower bound of the energy** in the whole domain of the
Hamiltonian, the states `y` with `d y ∈ ℓ²`, whose support may be infinite. -/
theorem HopData.groundEnergy_mul_norm_sq_le {X : Type*} (𝓗 : HopData X K) {d₀ : ℝ}
    (hd : ∀ x, d₀ ≤ 𝓗.diag x) {y : ℓ²(X, ℂ)} (hy : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * y x) 2) :
    𝓗.groundEnergy Set.univ * ‖y‖ ^ 2 ≤ energy 𝓗.diag (hoppingPart 𝓗) y := by
  classical
  have h1 : energy 𝓗.diag (hoppingPart 𝓗) y = 𝓗.form y := (form_eq 𝓗 y).symm
  have h2 : Filter.Tendsto (fun S : Finset X ↦ ∑ x ∈ S, ‖y x‖ ^ 2) Filter.atTop
      (nhds (‖y‖ ^ 2)) := hasSum_norm_sq y
  rw [h1]
  refine le_of_tendsto_of_tendsto' (h2.const_mul _) (tendsto_form_indicator 𝓗 (lp.memℓp y) hy)
    fun S ↦ ?_
  have h3 : (Function.support ((S : Set X).indicator y)).Finite :=
    S.finite_toSet.subset Set.support_indicator_subset
  set Y : ℓ²(X, ℂ) := ⟨(S : Set X).indicator y, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    (h3.subset fun l hl h ↦ hl (by simp [h])))⟩
  have h4 := groundEnergy_mul_le hd (hoppingPart 𝓗) (S := Set.univ) (y := Y)
    ⟨h3, Set.subset_univ _⟩
  have h5 : energy 𝓗.diag (hoppingPart 𝓗) Y = 𝓗.form Y := (form_eq 𝓗 Y).symm
  have h6 : ‖Y‖ ^ 2 = ∑ x ∈ S, ‖y x‖ ^ 2 := by
    rw [← tsum_norm_sq, tsum_eq_sum (s := S) fun x hx ↦ by
      change ‖(S : Set X).indicator y x‖ ^ 2 = 0
      rw [Set.indicator_of_notMem (by simpa using hx), norm_zero, zero_pow two_ne_zero]]
    refine sum_congr rfl fun x hx ↦ ?_
    change ‖(S : Set X).indicator y x‖ ^ 2 = _
    rw [Set.indicator_of_mem (by simpa using hx)]
  rw [h5, h6] at h4
  exact h4

/-! ### Product states -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}

theorem mul_prod_eq_prod_ite (F G : ι → ℝ) (i : ι) :
    G i * ∏ j, F j = ∏ j, if j = i then G j * F j else F j := by
  rw [← mul_prod_erase univ F (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl,
    mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj ↦ (ite_eq_right (ne_of_mem_erase hj)).symm

/-- The sum of a product in which all factors but one are normalized. -/
theorem sum_piFinset_prod_ite (s : Finset X) {F : X → ℝ} (G : X → ℝ) (hF : ∑ a ∈ s, F a = 1)
    (i : ι) : ∑ x ∈ Fintype.piFinset fun _ : ι ↦ s, ∏ j, (if j = i then G (x j) else F (x j)) =
      ∑ a ∈ s, G a := by
  rw [← prod_univ_sum (fun _ : ι ↦ s) fun j a ↦ if j = i then G a else F a,
    prod_eq_single i (fun j _ hj ↦ by simpa [hj] using hF) (by simp)]
  simp

theorem sum_piFinset_prod (s : Finset X) {F : X → ℝ} (hF : ∑ a ∈ s, F a = 1) :
    ∑ x ∈ Fintype.piFinset fun _ : ι ↦ s, ∏ j, F (x j) = 1 := by
  rw [← prod_univ_sum (fun _ : ι ↦ s) fun _ a ↦ F a]
  simp [hF]

end Product

/-! ### Blocks -/

/-- **Blocks**: `f` embeds the copies `{i} × E₁` in `E` and `κ` the copies `{i} × K₁` in `K`; the
shift `w_{κ(i, k)}` acts on the copy `i` as `w¹_k` and is zero outside this copy. -/
structure IsBlockSystem {ι E₁ K₁ : Type*} [DecidableEq ι] (w : K → E → B) (w₁ : K₁ → E₁ → B)
    (f : ι × E₁ → E) (κ : ι × K₁ → K) : Prop where
  injective_index : Function.Injective f
  injective_term : Function.Injective κ
  shift : ∀ i k i' e, w (κ (i, k)) (f (i', e)) = if i' = i then w₁ k e else 0
  shift_eq_zero : ∀ i k e, e ∉ Set.range f → w (κ (i, k)) e = 0

variable {ι E₁ K₁ : Type*} [Fintype ι] [DecidableEq ι] [Fintype E₁] [Fintype K₁]
  {𝓗 : HopData (E → B) K} {𝓗₁ : HopData (E₁ → B) K₁} {φ : B → ℝ} {c : ℝ} {w : K → E → B}
  {w₁ : K₁ → E₁ → B} {f : ι × E₁ → E} {κ : ι × K₁ → K}

/-- **The energy is at most the sum of the energies of the blocks**, also under constraints: `S₁` is
a set of configurations of a block, and `S` contains every configuration that lies in `S₁` in every
block and vanishes outside the blocks. -/
theorem IsFluxSystem.groundEnergy_le_card_mul_of_mem (h : IsFluxSystem 𝓗 φ c w)
    (h₁ : IsFluxSystem 𝓗₁ φ c w₁) (hf : IsBlockSystem w w₁ f κ) (hc : 0 ≤ c) (hφ : ∀ b, 0 ≤ φ b)
    (hφ0 : φ 0 = 0) {S : Set (E → B)} {S₁ : Set (E₁ → B)} (hS₁ : S₁.Nonempty)
    (hS : ∀ l : E → B, (∀ i, (fun e ↦ l (f (i, e))) ∈ S₁) → (∀ e ∉ Set.range f, l e = 0) → l ∈ S) :
    𝓗.groundEnergy S ≤ Fintype.card ι * 𝓗₁.groundEnergy S₁ := by
  classical
  have key : ∀ y₁ ∈ trialStates S₁, ‖y₁‖ = 1 →
      𝓗.groundEnergy S ≤ Fintype.card ι * energy 𝓗₁.diag (hoppingPart 𝓗₁) y₁ := by
    intro y₁ hy₁ hn₁
    set u : (E₁ → B) → ℝ := fun a ↦ ‖y₁ a‖ with hu
    set s := hy₁.1.toFinset with hs
    have hus : ∀ a, a ∉ s → u a = 0 := fun a ha ↦ by
      by_contra h
      exact ha (by simpa [hs, hu] using h)
    have hu1 : ∑ a ∈ s, u a ^ 2 = 1 := by
      have h2 : ∑' a, u a ^ 2 = 1 := by rw [hu, tsum_norm_sq, hn₁, one_pow]
      rw [← h2]
      exact (tsum_eq_sum fun a ha ↦ by rw [hus a ha, zero_pow two_ne_zero]).symm
    set J : (ι → E₁ → B) → E → B := fun x ↦ Function.extend f (fun p ↦ x p.1 p.2) 0 with hJ
    have hJf : ∀ x i e, J x (f (i, e)) = x i e := fun x i e ↦
      hf.injective_index.extend_apply _ _ (i, e)
    have hJ0 : ∀ x e, e ∉ Set.range f → J x e = 0 := fun x e he ↦
      Function.extend_apply' _ _ _ he
    have hJinj : Function.Injective J := fun x x' h ↦ by
      funext i e
      rw [← hJf x, h, hJf]
    have hJw : ∀ x i k, J x + w (κ (i, k)) = J (x + Pi.single i (w₁ k)) := fun x i k ↦ by
      funext e
      by_cases he : e ∈ Set.range f
      · obtain ⟨⟨i', e⟩, rfl⟩ := he
        rw [Pi.add_apply, hJf, hJf, hf.shift, Pi.add_apply, Pi.add_apply]
        by_cases hi : i' = i
        · subst hi
          simp
        · simp [hi]
      · rw [Pi.add_apply, hJ0 _ _ he, hJ0 _ _ he, hf.shift_eq_zero _ _ _ he, add_zero]
    set Ψ : (E → B) → ℝ := fun l ↦ if l ∈ Set.range J then ∏ i, u fun e ↦ l (f (i, e)) else 0
      with hΨ
    have hΨJ : ∀ x, Ψ (J x) = ∏ i, u (x i) := fun x ↦ by
      rw [hΨ]
      dsimp only
      rw [ite_eq_left ⟨x, rfl⟩]
      exact prod_congr rfl fun i _ ↦ congrArg u (funext fun e ↦ hJf x i e)
    have hΨ0 : ∀ l, 0 ≤ Ψ l := fun l ↦ by
      rw [hΨ]
      dsimp only
      split_ifs
      · exact prod_nonneg fun i _ ↦ norm_nonneg _
      · exact le_rfl
    have hΨs : ∀ x, x ∉ Fintype.piFinset (fun _ : ι ↦ s) → Ψ (J x) = 0 := fun x hx ↦ by
      rw [Fintype.mem_piFinset] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [hΨJ]
      exact prod_eq_zero (mem_univ i) (hus _ hi)
    have hsum : ∀ g : (E → B) → ℝ, (∀ l, Ψ l = 0 → g l = 0) →
        ∑' l, g l = ∑ x ∈ Fintype.piFinset fun _ : ι ↦ s, g (J x) := fun g hg ↦ by
      rw [← hJinj.tsum_eq (f := g) fun l hl ↦ by
        by_contra h
        exact hl (hg l (by rw [hΨ]; exact ite_eq_right h))]
      exact tsum_eq_sum fun x hx ↦ hg _ (hΨs x hx)
    have hfin : (Function.support Ψ).Finite :=
      ((Fintype.piFinset fun _ : ι ↦ s).finite_toSet.image J).subset fun l hl ↦ by
        by_cases hr : l ∈ Set.range J
        · obtain ⟨x, rfl⟩ := hr
          by_contra h
          exact hl (hΨs x fun h1 ↦ h ⟨x, h1, rfl⟩)
        · exact absurd (by rw [hΨ]; exact ite_eq_right hr) hl
    have hΨS : Function.support Ψ ⊆ S := fun l hl ↦ by
      by_cases hr : l ∈ Set.range J
      · obtain ⟨x, rfl⟩ := hr
        refine hS _ (fun i ↦ ?_) fun e he ↦ hJ0 x e he
        have h1 : u (x i) ≠ 0 := by
          rw [Function.mem_support, hΨJ] at hl
          exact fun h1 ↦ hl (prod_eq_zero (mem_univ i) h1)
        rw [show (fun e ↦ J x (f (i, e))) = x i from funext fun e ↦ hJf x i e]
        exact hy₁.2 (norm_ne_zero_iff.1 h1)
      · exact absurd (by rw [hΨ]; exact ite_eq_right hr) hl
    have hN : ∑' l, Ψ l ^ 2 = 1 := by
      rw [hsum _ fun l hl ↦ by rw [hl, zero_pow two_ne_zero], ← sum_piFinset_prod (ι := ι) s hu1]
      exact sum_congr rfl fun x _ ↦ by rw [hΨJ, prod_pow]
    set D := ∑ a ∈ s, (∑ e, φ (a e)) * u a ^ 2 with hD
    have hD' : ∑' l, (∑ e, φ (l e)) * Ψ l ^ 2 = Fintype.card ι * D := by
      rw [hsum _ fun l hl ↦ by rw [hl, zero_pow two_ne_zero, mul_zero]]
      have h2 : ∀ x : ι → E₁ → B, (∑ e, φ (J x e)) * Ψ (J x) ^ 2 =
          ∑ i, ∏ j, (if j = i then (∑ e, φ (x j e)) * u (x j) ^ 2 else u (x j) ^ 2) := fun x ↦ by
        have h3 : ∑ e, φ (J x e) = ∑ i, ∑ e, φ (x i e) := by
          rw [← Fintype.sum_prod_type' (f := fun i e ↦ φ (x i e))]
          exact (Fintype.sum_of_injective f hf.injective_index _ _
            (fun e he ↦ by rw [hJ0 x e he, hφ0]) fun p ↦ by rw [← hJf x]).symm
        rw [h3, hΨJ, ← prod_pow, sum_mul]
        exact sum_congr rfl fun i _ ↦
          mul_prod_eq_prod_ite (fun j ↦ u (x j) ^ 2) (fun j ↦ ∑ e, φ (x j e)) i
      rw [sum_congr rfl fun x _ ↦ h2 x, sum_comm, sum_congr rfl fun i _ ↦
        sum_piFinset_prod_ite s (fun a ↦ (∑ e, φ (a e)) * u a ^ 2) hu1 i, sum_const, card_univ,
        nsmul_eq_mul]
    set T : K₁ → ℝ := fun k ↦ ∑ a ∈ s, u a * u (a + w₁ k) with hT
    have hT' : ∀ p : ι × K₁, ∑' l, Ψ l * Ψ (l + w (κ p)) = T p.2 := fun p ↦ by
      obtain ⟨i, k⟩ := p
      rw [hsum _ fun l hl ↦ by rw [hl, zero_mul]]
      refine Eq.trans ?_ (sum_piFinset_prod_ite s (fun a ↦ u a * u (a + w₁ k)) hu1 i)
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hJw, hΨJ, hΨJ, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj, sq]
    have h2 : ∑ p : ι × K₁, ∑' l, Ψ l * Ψ (l + w (κ p)) ≤ ∑ k, ∑' l, Ψ l * Ψ (l + w k) := by
      rw [← sum_image (f := fun k ↦ ∑' l, Ψ l * Ψ (l + w k)) (s := univ) (g := κ)
        hf.injective_term.injOn]
      exact sum_le_univ_sum_of_nonneg fun k ↦ tsum_nonneg fun l ↦ mul_nonneg (hΨ0 _) (hΨ0 _)
    have h3 : ∑ p : ι × K₁, ∑' l, Ψ l * Ψ (l + w (κ p)) = Fintype.card ι * ∑ k, T k := by
      rw [sum_congr rfl fun p _ ↦ hT' p, Fintype.sum_prod_type]
      simp
    have h4 := h.groundEnergy_mul_tsum_le_real hφ hfin hΨS
    rw [hN, mul_one, hD'] at h4
    have h5 : energy 𝓗₁.diag (hoppingPart 𝓗₁) y₁ ≥ D - 2 * c * ∑ k, T k := by
      rw [h₁.energy_eq, tsum_eq_sum (s := s) fun a ha ↦ by
        rw [show ‖y₁ a‖ = 0 from hus a ha, zero_pow two_ne_zero, mul_zero]]
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ ?_) (by positivity)) _
      rw [tsum_eq_sum (s := s) fun a ha ↦ by
        rw [norm_eq_zero.1 (hus a ha), map_zero, zero_mul]]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
      exact sum_congr rfl fun a _ ↦ by rw [norm_mul, RCLike.norm_conj]
    calc _ ≤ _ := h4
      _ ≤ Fintype.card ι * D - 2 * c * (Fintype.card ι * ∑ k, T k) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left (h3 ▸ h2) (by positivity)) _
      _ = Fintype.card ι * (D - 2 * c * ∑ k, T k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  obtain ⟨_, y₀, hy₀, -⟩ := nonempty_energy 𝓗₁.diag (hoppingPart 𝓗₁) hS₁
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := key y₀ hy₀.1 hy₀.2
    rw [h0, Nat.cast_zero, zero_mul] at this ⊢
    exact this
  · have h0' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 h0
    rw [← div_le_iff₀' h0']
    refine le_csInf (nonempty_energy _ _ hS₁) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_iff₀' h0']
    exact key y hy.1 hy.2

/-- **The energy is at most the sum of the energies of the blocks.** -/
theorem IsFluxSystem.groundEnergy_le_card_mul (h : IsFluxSystem 𝓗 φ c w)
    (h₁ : IsFluxSystem 𝓗₁ φ c w₁) (hf : IsBlockSystem w w₁ f κ) (hc : 0 ≤ c) (hφ : ∀ b, 0 ≤ φ b)
    (hφ0 : φ 0 = 0) :
    𝓗.groundEnergy Set.univ ≤ Fintype.card ι * 𝓗₁.groundEnergy Set.univ :=
  h.groundEnergy_le_card_mul_of_mem h₁ hf hc hφ hφ0 Set.univ_nonempty fun _ _ _ ↦ Set.mem_univ _

omit [Fintype E] in
/-- **The energy of one block**, as a part of the energy of the whole. -/
theorem IsFluxSystem.groundEnergy_mul_le_block (h₁ : IsFluxSystem 𝓗₁ φ c w₁) (hφ : ∀ b, 0 ≤ φ b)
    {g : E₁ → E} (hg : Function.Injective g) {w' : K₁ → E → B} (hw : ∀ k e, w' k (g e) = w₁ k e)
    (hw0 : ∀ k e, e ∉ Set.range g → w' k e = 0) {y : (E → B) → ℂ}
    (hy : (Function.support y).Finite) :
    𝓗₁.groundEnergy Set.univ * ∑' l, ‖y l‖ ^ 2 ≤ ∑' l, (∑ e, φ (l (g e))) * ‖y l‖ ^ 2 -
      2 * c * ∑ k, (∑' l, conj (y l) * y (l + w' k)).re := by
  classical
  let θ : ({e // e ∉ Set.range g} → B) × (E₁ → B) ≃ (E → B) :=
    { toFun := fun p e ↦ if h : e ∈ Set.range g then p.2 h.choose else p.1 ⟨e, h⟩
      invFun := fun l ↦ (fun e ↦ l e, fun e ↦ l (g e))
      left_inv := fun p ↦ by
        refine Prod.ext (funext fun e ↦ dite_eq_right e.2) (funext fun e ↦ ?_)
        have h : g e ∈ Set.range g := ⟨e, rfl⟩
        exact (dite_eq_left h).trans (congrArg p.2 (hg h.choose_spec))
      right_inv := fun l ↦ funext fun e ↦ by
        by_cases h : e ∈ Set.range g
        · exact (dite_eq_left h).trans (congrArg l h.choose_spec)
        · exact dite_eq_right h }
  have hθg : ∀ p e, θ p (g e) = p.2 e := fun p e ↦ congrFun (congrArg Prod.snd (θ.left_inv p)) e
  have hθ0 : ∀ p e (h : e ∉ Set.range g), θ p e = p.1 ⟨e, h⟩ := fun p e h ↦ dite_eq_right h
  have hθw : ∀ r x k, θ (r, x) + w' k = θ (r, x + w₁ k) := fun r x k ↦ by
    funext e
    by_cases h : e ∈ Set.range g
    · obtain ⟨e, rfl⟩ := h
      rw [Pi.add_apply, hθg, hθg, hw]
      rfl
    · rw [Pi.add_apply, hθ0 _ _ h, hθ0 _ _ h, hw0 _ _ h, add_zero]
  have hsum : ∀ {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
      (F : (E → B) → M), (∀ l, y l = 0 → F l = 0) →
      HasSum (fun r ↦ ∑' x, F (θ (r, x))) (∑' l, F l) := fun F hF ↦ by
    have h1 : Summable fun p ↦ F (θ p) := summable_of_hasFiniteSupport
      ((hy.preimage θ.injective.injOn).subset fun p hp h ↦ hp (hF _ h))
    rw [← θ.tsum_eq F]
    exact h1.hasSum.prod_fiberwise fun r ↦ (h1.prod_factor r).hasSum
  have hN := (hsum (fun l ↦ ‖y l‖ ^ 2) fun l hl ↦ by simp [hl]).mul_left
    (𝓗₁.groundEnergy Set.univ)
  have hD := hsum (fun l ↦ (∑ e, φ (l (g e))) * ‖y l‖ ^ 2) fun l hl ↦ by simp [hl]
  have hS := (hasSum_sum (s := univ) fun k (_ : k ∈ univ) ↦ Complex.hasSum_re
    (hsum (fun l ↦ conj (y l) * y (l + w' k)) fun l hl ↦ by simp [hl])).mul_left (2 * c)
  refine hasSum_le (fun r ↦ ?_) hN (hD.sub hS)
  have h2 := h₁.groundEnergy_mul_tsum_le hφ (y := fun x ↦ y (θ (r, x)))
    (hy.preimage (f := fun x ↦ θ (r, x)) fun x _ x' _ h ↦ (Prod.ext_iff.1 (θ.injective h)).2)
    (Set.subset_univ _)
  simp only [hθg, hθw]
  exact h2

/-- **The energy is at least the sum of the energies of the blocks** minus `2c` for every shift that
belongs to no block. -/
theorem IsFluxSystem.le_groundEnergy_of_blocks (h : IsFluxSystem 𝓗 φ c w)
    (h₁ : IsFluxSystem 𝓗₁ φ c w₁) (hf : IsBlockSystem w w₁ f κ) (hc : 0 ≤ c)
    (hφ : ∀ b, 0 ≤ φ b) :
    Fintype.card ι * 𝓗₁.groundEnergy Set.univ -
      2 * c * (Fintype.card K - Fintype.card ι * Fintype.card K₁) ≤
        𝓗.groundEnergy Set.univ := by
  classical
  refine le_groundEnergy Set.univ_nonempty fun y hy ↦ ?_
  have hfin : (Function.support y).Finite := hy.1
  rw [← tsum_norm_sq, h.energy_eq]
  set N := ∑' l, ‖y l‖ ^ 2 with hN
  set T : K → ℝ := fun k ↦ (∑' l, conj (y l) * y (l + w k)).re with hT
  have h1 : ∀ i, 𝓗₁.groundEnergy Set.univ * N ≤
      ∑' l, (∑ e, φ (l (f (i, e)))) * ‖y l‖ ^ 2 - 2 * c * ∑ k, T (κ (i, k)) := fun i ↦ by
    refine h₁.groundEnergy_mul_le_block hφ (g := fun e ↦ f (i, e))
      (fun e e' h ↦ (Prod.ext_iff.1 (hf.injective_index h)).2) (w' := fun k ↦ w (κ (i, k)))
      (fun k e ↦ by simp [hf.shift]) (fun k e he ↦ ?_) hfin
    by_cases h2 : e ∈ Set.range f
    · obtain ⟨⟨i', e⟩, rfl⟩ := h2
      rw [hf.shift, ite_eq_right]
      rintro rfl
      exact he ⟨e, rfl⟩
    · exact hf.shift_eq_zero _ _ _ h2
  have h2 : ∑ i, ∑' l, (∑ e, φ (l (f (i, e)))) * ‖y l‖ ^ 2 ≤
      ∑' l, (∑ e, φ (l e)) * ‖y l‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun i _ ↦
      summable_of_mem_trialStates hy fun l hl ↦ by simp [hl]]
    refine Summable.tsum_le_tsum (fun l ↦ ?_)
      (summable_of_mem_trialStates hy fun l hl ↦ by simp [hl])
      (summable_of_mem_trialStates hy fun l hl ↦ by simp [hl])
    rw [← sum_mul, ← Fintype.sum_prod_type' (f := fun i e ↦ φ (l (f (i, e))))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← sum_image (f := fun e ↦ φ (l e)) (s := univ) (g := f) hf.injective_index.injOn]
    exact sum_le_univ_sum_of_nonneg fun e ↦ hφ _
  have h3 : ∑ k, T k ≤ ∑ i, ∑ k, T (κ (i, k)) +
      (Fintype.card K - Fintype.card ι * Fintype.card K₁) * N := by
    rw [← Fintype.sum_prod_type' (f := fun i k ↦ T (κ (i, k))),
      ← sum_image (f := T) (s := univ) (g := κ) hf.injective_term.injOn,
      ← sum_add_sum_compl (univ.image κ) T]
    refine add_le_add_right ((sum_le_sum fun k _ ↦ re_tsum_conj_mul_le hfin (w k)).trans
      (le_of_eq ?_)) _
    rw [sum_const, card_compl, card_image_of_injective _ hf.injective_term, card_univ,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_sub, Nat.cast_mul]
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective κ hf.injective_term
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) ↦ h1 i
  rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, ← mul_sum] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * c by positivity)
  linarith

/-- The energy is not positive, as the energy of the configuration `l = 0`. -/
theorem IsFluxSystem.groundEnergy_nonpos (h : IsFluxSystem 𝓗 φ c w) (hc : 0 ≤ c)
    (hφ : ∀ b, 0 ≤ φ b) (hφ0 : φ 0 = 0) : 𝓗.groundEnergy Set.univ ≤ 0 := by
  have h1 := h.groundEnergy_le_card_mul (ι := Empty) h (w₁ := w) (f := fun p ↦ p.1.elim)
    (κ := fun p ↦ p.1.elim) ⟨fun p ↦ p.1.elim, fun p ↦ p.1.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
    hc hφ hφ0
  simpa using h1

/-- The energy is at least `-2c` for every shift. -/
theorem IsFluxSystem.neg_le_groundEnergy (h : IsFluxSystem 𝓗 φ c w) (hc : 0 ≤ c)
    (hφ : ∀ b, 0 ≤ φ b) : -(2 * c * Fintype.card K) ≤ 𝓗.groundEnergy Set.univ := by
  have h1 := h.le_groundEnergy_of_blocks (ι := Empty) h (w₁ := w) (f := fun p ↦ p.1.elim)
    (κ := fun p ↦ p.1.elim) ⟨fun p ↦ p.1.elim, fun p ↦ p.1.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
    hc hφ
  simpa using h1

/-! ### The density of a subadditive sequence on cubes -/

/-- **The density in infinite volume.** Let `a_L` be bounded below by `-C L^d` and
`a_M ≤ k^d a_L` whenever `k L ≤ M`. Then `a_L / L^d` converges to its infimum. -/
theorem exists_tendsto_div_pow {a : ℕ → ℝ} {d : ℕ} {C : ℝ}
    (hC : ∀ L : ℕ, -(C * (L : ℝ) ^ d) ≤ a L)
    (hsub : ∀ k L M : ℕ, k * L ≤ M → a M ≤ (k : ℝ) ^ d * a L) :
    ∃ e, Filter.Tendsto (fun L : ℕ ↦ a L / (L : ℝ) ^ d) Filter.atTop (nhds e) ∧
      ∀ L : ℕ, 0 < L → e ≤ a L / (L : ℝ) ^ d := by
  set S : Set ℝ := (fun L : ℕ ↦ a L / (L : ℝ) ^ d) '' {L | 0 < L} with hS
  have hbdd : BddBelow S := ⟨-C, by
    rintro _ ⟨L, hL, rfl⟩
    have h1 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
    rw [le_div_iff₀ h1, neg_mul]
    exact hC L⟩
  have hle : ∀ L : ℕ, 0 < L → sInf S ≤ a L / (L : ℝ) ^ d := fun L hL ↦ csInf_le hbdd ⟨L, hL, rfl⟩
  refine ⟨sInf S, tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hle⟩
  · filter_upwards [Filter.eventually_gt_atTop 0] with L hL using hx.trans_le (hle L hL)
  · obtain ⟨_, ⟨L, hL, rfl⟩, h1⟩ := exists_lt_of_csInf_lt
      (show S.Nonempty from ⟨_, 1, Nat.one_pos, rfl⟩) hx
    have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have h2 : Filter.Tendsto (fun M : ℕ ↦ (((M / L : ℕ) : ℝ) / M) ^ d * a L) Filter.atTop
        (nhds ((1 / (L : ℝ)) ^ d * a L)) := by
      refine Filter.Tendsto.mul_const _ (Filter.Tendsto.pow ?_ d)
      have h3 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (L : ℝ))
        (by positivity)).comp tendsto_natCast_atTop_atTop
      refine h3.congr fun M ↦ ?_
      rw [Function.comp_apply, one_div_mul_eq_div, Nat.floor_div_eq_div]
    rw [one_div, inv_pow, inv_mul_eq_div] at h2
    filter_upwards [(tendsto_order.1 h2).2 x h1, Filter.eventually_gt_atTop 0] with M hM hM0
    refine lt_of_le_of_lt ?_ hM
    have hM' : (0 : ℝ) < (M : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hM0) d
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hsub _ L M (Nat.div_mul_le_self M L)) hM'.le

end FluxTail

end LGT
