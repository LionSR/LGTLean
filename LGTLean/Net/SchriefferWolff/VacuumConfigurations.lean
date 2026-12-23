/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import LGTLean.Net.SchriefferWolff.DiagonalOperator
import LGTLean.Net.SchriefferWolff.LocalBlocks

/-!
# The strong-coupling expansion with an error proportional to the volume

The Hamiltonians of lattice models in a basis `b` of configurations `k`: an unbounded diagonal
energy `ω_k` plus bounded local terms `V_a`. There is a finite set of sites, and a predicate
`exc l k` says that the configuration `k` is excited at the site `l`. The vacuum `k₀` is the only
configuration without an excited site, and every excited site costs the energy `Δ`
(`ManyBody.IsVacuumConfig`). For terms `V_a` that act in regions of at most `k` sites with strength
at most `J` at every site, and that create from the vacuum of their region configurations of the
energy `e_a ≥ ε`, the lowest energy of `ω + Σ_a V_a` is
```
ω_{k₀} - Σ_a ‖V_a k₀‖² / e_a        up to  8 (k J / ε)² Σ_a C_a,        ‖V_a‖ ≤ C_a,
```
if `8 J ≤ Δ` and `4 k J ≤ ε`, when the vectors `V_a k₀` are orthogonal to each other and to the
vacuum (`ManyBody.IsDiagonalAddTerms.abs_lowestEnergy_sub_le`; without this condition
`ManyBody.IsDiagonalAddTerms.abs_lowestEnergy_sub_le_inner`). The conditions and the constant do not
contain the number of sites.

**Locality.** That a term acts in a region is expressed by operators that act outside
(`ManyBody.IsOutside`): a set of operators for every region that commute with the terms in the
region and create from the vacuum all configurations that are not excited in the region. For
configurations of link and site variables these are the operators that change one of the other
variables, with the signs of a Majorana operator for fermions.

This file mentions no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `thm:local`, line 1938.

**Scope restriction (nondegenerate local vacuum, second order):** see
`docs/paper-gaps/bdl11_local_vacuum.tex`.

## Main definitions

* `ManyBody.IsVacuumConfig` — the gap of the diagonal energy for every excited site.
* `ManyBody.vacuumProj` — the projection onto the vacuum of a region.
* `ManyBody.IsOutside` — operators outside every region.

## Main results

* `ManyBody.IsVacuumConfig.isLocalVacuumNet` — the vacuum configuration is a local vacuum.
* `ManyBody.IsDiagonalAddTerms.abs_lowestEnergy_sub_le` — the ground state energy.
-/

open Finset Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-! ### Bounded operators on the Hilbert space of a basis -/

theorem IsL2Bounded.mul {A B : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded b A C) (hC : 0 ≤ C)
    (hB : IsL2Bounded b B C') : IsL2Bounded b (A * B) (C * C') := fun x ↦ by
  rw [mul_apply_eq_comp, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB x) hC)

/-- Bounded operators are equal if they agree on the finite combinations of the basis. -/
theorem ext_toL2 {X Y : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (h : ∀ x, X (toL2 b x) = Y (toL2 b x)) :
    X = Y :=
  ContinuousLinearMap.ext fun x ↦ (denseRange_toL2 b).induction_on x
    (isClosed_eq X.continuous Y.continuous) h

theorem extendL2_mul {A B : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded b A C) (hC : 0 ≤ C)
    (hB : IsL2Bounded b B C') : extendL2 b (A * B) = extendL2 b A * extendL2 b B :=
  extendL2_eq_of_toL2 (hA.mul hC hB) fun x ↦ by
    rw [mul_apply_eq_comp, extendL2_toL2 hB, extendL2_toL2 hA, mul_apply_eq_comp]

theorem commute_extendL2 {A B : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded b A C)
    (hB : IsL2Bounded b B C') (h : Commute A B) : Commute (extendL2 b A) (extendL2 b B) :=
  ext_toL2 (b := b) fun x ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, extendL2_toL2 hB, extendL2_toL2 hA,
      extendL2_toL2 hA, extendL2_toL2 hB, ← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

private theorem hasSum_congr' {f g : κ → ℂ} {a : ℂ} (h : ∀ k, f k = g k) :
    HasSum f a ↔ HasSum g a := by rw [funext h]

/-- The coefficients of the image of a vector under a bounded operator. -/
theorem hasSum_apply (b : Module.Basis κ ℂ M) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (x : ℓ²(κ, ℂ)) (j : κ) :
    HasSum (fun k ↦ x k * X (toL2 b (b k)) j) (X x j) := by
  have h := ((hasSum_smul_toL2_basis (b := b) x).mapL X).mapL (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 j)
  refine (hasSum_congr' fun k ↦ ?_).mp h
  rw [map_smul, map_smul]
  rfl

/-- An operator that raises the diagonal energy by `e` is an eigenvector of the commutator. -/
theorem mem_graph_operatorDerivation_diagonalOperator (b : Module.Basis κ ℂ M) {ω : κ → ℝ} {e : ℝ}
    {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (h : ∀ k j, X (toL2 b (b k)) j ≠ 0 → ω j = ω k + e) :
    (X, (e : ℂ) • X) ∈ (operatorDerivation (diagonalOperator ω)).graph := by
  rw [mem_graph_operatorDerivation dense_domain_diagonalOperator]
  intro x y hxy
  rw [mem_graph_diagonalOperator] at hxy ⊢
  intro j
  have h1 := (hasSum_apply b X y j).add ((hasSum_apply b X x j).mul_left (e : ℂ))
  refine h1.unique ((hasSum_congr' fun k ↦ ?_).mp ((hasSum_apply b X x j).mul_left (ω j : ℂ)))
  rw [hxy]
  by_cases h2 : X (toL2 b (b k)) j = 0
  · simp only [h2, mul_zero, add_zero]
  · rw [h k j h2]
    push_cast
    ring

theorem hasSum_norm_sq (x : ℓ²(κ, ℂ)) : HasSum (fun k ↦ ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) x x)
  simpa only [re_inner_self] using h

/-! ### The vacuum of a region -/

variable {Λ : Type*}

/-- **The projection onto the configurations without excitations in `Z`.** -/
def vacuumProj (exc : Λ → κ → Prop) (Z : Finset Λ) : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  (cutoffSpace fun k ↦ ∀ l ∈ Z, ¬exc l k).starProjection

section Proj

variable {exc : Λ → κ → Prop}

open scoped Classical in
theorem vacuumProj_apply (Z : Finset Λ) (x : ℓ²(κ, ℂ)) (k : κ) :
    vacuumProj exc Z x k = if ∀ l ∈ Z, ¬exc l k then x k else 0 :=
  starProjection_cutoffSpace_apply _ x k

open scoped Classical in
theorem sub_vacuumProj_apply (Z : Finset Λ) (x : ℓ²(κ, ℂ)) (k : κ) :
    (x - vacuumProj exc Z x) k = if ∀ l ∈ Z, ¬exc l k then 0 else x k := by
  rw [lp.coeFn_sub, Pi.sub_apply, vacuumProj_apply]
  split_ifs <;> simp

theorem vacuumProj_toL2_of_vacuum {Z : Finset Λ} {k : κ} (hk : ∀ l ∈ Z, ¬exc l k) :
    vacuumProj exc Z (toL2 b (b k)) = toL2 b (b k) :=
  Submodule.starProjection_eq_self_iff.mpr (toL2_basis_mem_cutoffSpace hk)

theorem vacuumProj_toL2_of_not_vacuum {Z : Finset Λ} {k : κ} (hk : ¬∀ l ∈ Z, ¬exc l k) :
    vacuumProj exc Z (toL2 b (b k)) = 0 := by
  classical
  refine lp.ext (funext fun j ↦ ?_)
  rw [vacuumProj_apply, toL2_apply, b.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2
  · exact absurd (h2 ▸ h1) hk
  · rfl
  · rfl

theorem commute_vacuumProj (Z W : Finset Λ) :
    Commute (vacuumProj exc Z) (vacuumProj exc W) :=
  ContinuousLinearMap.ext fun x ↦ starProjection_cutoffSpace_comm _ _ x

/-- An operator that does not change the excitations in `Z` commutes with the projection onto the
vacuum of `Z`. -/
theorem commute_extendL2_vacuumProj {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded b A C)
    {Z : Finset Λ} (h : ∀ l ∈ Z, ∀ k j, b.repr (A (b k)) j ≠ 0 → (exc l j ↔ exc l k)) :
    Commute (extendL2 b A) (vacuumProj exc Z) := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, vacuumProj_apply]
  refine (hasSum_apply b _ _ j).unique ?_
  have h1 : HasSum (fun k ↦ if ∀ l ∈ Z, ¬exc l j then x k * extendL2 b A (toL2 b (b k)) j else 0)
      (if ∀ l ∈ Z, ¬exc l j then extendL2 b A x j else 0) := by
    split_ifs
    · exact hasSum_apply b _ x j
    · exact hasSum_zero
  refine (hasSum_congr' fun k ↦ ?_).mp h1
  rw [vacuumProj_apply, extendL2_toL2 hA, toL2_apply]
  by_cases h2 : b.repr (A (b k)) j = 0
  · simp [h2]
  · have h3 : (∀ l ∈ Z, ¬exc l j) ↔ ∀ l ∈ Z, ¬exc l k :=
      forall₂_congr fun l hl ↦ not_congr (h l hl k j h2)
    simp only [h3]
    split_ifs <;> simp

end Proj

/-! ### The local vacuum of a diagonal energy -/

/-- **A vacuum configuration**: `k₀` is the only configuration without an excited site, and the
diagonal energy of a configuration is at least `ω_{k₀}` plus `Δ` times the number of its excited
sites. -/
structure IsVacuumConfig (ω : κ → ℝ) (exc : Λ → κ → Prop) (k₀ : κ) (Δ : ℝ) : Prop where
  /-- Every excited site costs the energy `Δ`. -/
  add_le k (s : Finset Λ) : (∀ l ∈ s, exc l k) → ω k₀ + Δ * #s ≤ ω k
  /-- The vacuum has no excited site. -/
  vacuum l : ¬exc l k₀
  /-- There is one vacuum. -/
  unique k : (∀ l, ¬exc l k) → k = k₀

/-- **Operators outside every region**, given on the finite combinations of a basis of
configurations: they are bounded, those outside a region are outside every smaller one, they do not
change the excitations in the region, and they create from the vacuum `k₀` every configuration
without excitations in the region. -/
structure IsOutside (b : Module.Basis κ ℂ M) (exc : Λ → κ → Prop) (k₀ : κ)
    (𝒜 : Finset Λ → Set (Module.End ℂ M)) : Prop where
  /-- The operators are bounded. -/
  bounded {Z A} : A ∈ 𝒜 Z → ∃ C, 0 ≤ C ∧ IsL2Bounded b A C
  /-- The operators outside a region are outside every smaller one. -/
  anti {Z Z'} : Z ⊆ Z' → 𝒜 Z' ⊆ 𝒜 Z
  /-- The excitations in the region are not changed. -/
  exc_iff {Z A} : A ∈ 𝒜 Z → ∀ l ∈ Z, ∀ k j, b.repr (A (b k)) j ≠ 0 → (exc l j ↔ exc l k)
  /-- All configurations without excitations in the region are created from the vacuum. -/
  mem_span Z k : (∀ l ∈ Z, ¬exc l k) →
    b k ∈ Submodule.span ℂ {y | ∃ A ∈ Submonoid.closure (𝒜 Z), A (b k₀) = y}

variable {ω : κ → ℝ} {exc : Λ → κ → Prop} {k₀ : κ} {Δ : ℝ} {𝒜 : Finset Λ → Set (Module.End ℂ M)}

/-- **The operators outside a region on the Hilbert space**: the extensions of the given operators
and the projections onto the vacuum of the regions disjoint from it. -/
def outsideOperators (b : Module.Basis κ ℂ M) (exc : Λ → κ → Prop)
    (𝒜 : Finset Λ → Set (Module.End ℂ M)) (Z : Finset Λ) : Set (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :=
  extendL2 b '' 𝒜 Z ∪ vacuumProj exc '' {W | Disjoint Z W}

theorem IsOutside.exists_mem_closure (hA : IsOutside b exc k₀ 𝒜) {Z : Finset Λ}
    {A : Module.End ℂ M} (h : A ∈ Submonoid.closure (𝒜 Z)) :
    (∃ C, 0 ≤ C ∧ IsL2Bounded b A C) ∧
      extendL2 b A ∈ Submonoid.closure (outsideOperators b exc 𝒜 Z) := by
  induction h using Submonoid.closure_induction with
  | mem A h => exact ⟨hA.bounded h, Submonoid.subset_closure (.inl ⟨A, h, rfl⟩)⟩
  | one =>
    have h1 : IsL2Bounded b (1 : Module.End ℂ M) 1 := fun x ↦ by simp
    refine ⟨⟨1, zero_le_one, h1⟩, ?_⟩
    rw [extendL2_eq_of_toL2 (T := 1) h1 fun x ↦ rfl]
    exact one_mem _
  | mul A B _ _ h1 h2 =>
    obtain ⟨⟨C, hC, hC'⟩, h3⟩ := h1
    obtain ⟨⟨D, hD, hD'⟩, h4⟩ := h2
    refine ⟨⟨C * D, mul_nonneg hC hD, hC'.mul hC hD'⟩, ?_⟩
    rw [extendL2_mul hC' hC hD']
    exact mul_mem h3 h4

/-- **The vacuum configuration is a local vacuum** of the diagonal energy, with the given operators
outside every region. -/
theorem IsVacuumConfig.isLocalVacuumNet [Fintype Λ] (h : IsVacuumConfig ω exc k₀ Δ)
    (hA : IsOutside b exc k₀ 𝒜) :
    IsLocalVacuumNet (diagonalOperator ω) (vacuumProj exc) (toL2 b (b k₀)) (ω k₀) Δ
      (outsideOperators b exc 𝒜) where
  isStarProjection Z := isStarProjection_starProjection
  norm_sub_sq_le Z x := by
    classical
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) (hasSum_sum fun l _ ↦ hasSum_norm_sq _)
    rw [sub_vacuumProj_apply]
    split_ifs with h1
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
    · push Not at h1
      obtain ⟨l, hl, hlk⟩ := h1
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ by positivity) hl)
      rw [sub_vacuumProj_apply, ite_eq_right]
      simpa using hlk
  le_inner_graph {x y} hxy := by
    classical
    rw [mem_graph_diagonalOperator] at hxy
    refine hasSum_le (fun k ↦ ?_) (((hasSum_norm_sq x).mul_left (ω k₀)).add
      ((hasSum_sum fun l (_ : l ∈ univ) ↦ hasSum_norm_sq (x - vacuumProj exc {l} x)).mul_left Δ))
      (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) x y))
    have h1 : ∑ l, ‖(x - vacuumProj exc {l} x) k‖ ^ 2 = #{l | exc l k} * ‖x k‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [sub_vacuumProj_apply]
      by_cases h2 : exc l k <;> simp [h2]
    have h2 := h.add_le k (univ.filter fun l ↦ exc l k) fun l hl ↦ (mem_filter.mp hl).2
    have h3 : (⟪x k, y k⟫_ℂ).re = ω k * ‖x k‖ ^ 2 := by
      rw [hxy, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul, re_inner_self]
    rw [h1, h3]
    nlinarith [sq_nonneg ‖x k‖]
  norm_vacuum := by
    have h1 := norm_toL2_sq (b := b) (b k₀) {k₀} (by
      rw [b.repr_self]
      exact Finsupp.support_single_subset)
    rw [sum_singleton, b.repr_self, Finsupp.single_eq_same, norm_one, one_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  vacuum_mem := by
    classical
    rw [mem_graph_diagonalOperator]
    intro k
    rw [lp.coeFn_smul, Pi.smul_apply, toL2_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h1
    · rw [h1]
    · simp
  anti {Z Z'} hZ := by
    rintro _ (⟨A, hA', rfl⟩ | ⟨W, hW, rfl⟩)
    · exact .inl ⟨A, hA.anti hZ hA', rfl⟩
    · exact .inr ⟨W, Disjoint.mono_left hZ hW, rfl⟩
  commute_proj Z := by
    rintro _ (⟨A, hA', rfl⟩ | ⟨W, -, rfl⟩)
    · obtain ⟨C, -, hC⟩ := hA.bounded hA'
      exact commute_extendL2_vacuumProj hC (hA.exc_iff hA')
    · exact commute_vacuumProj _ _
  proj_mem {Z W} hW := .inr ⟨W, hW, rfl⟩
  proj_mul {Z l} hl := by
    classical
    refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ ?_)
    rw [mul_apply_eq_comp, vacuumProj_apply, vacuumProj_apply]
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · exact absurd (fun l' hl' ↦ by rw [mem_singleton.mp hl']; exact h2 l hl) h1
    · rfl
  mem_span x hx := by
    classical
    refine Submodule.mem_span_singleton.mpr ⟨x k₀, lp.ext (funext fun k ↦ ?_)⟩
    rw [lp.coeFn_smul, Pi.smul_apply, toL2_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h1
    · rw [h1, mul_one]
    · rw [mul_zero]
      have h2 : ¬∀ l, ¬exc l k := fun h2 ↦ h1 (h.unique k h2).symm
      push Not at h2
      obtain ⟨l, hl⟩ := h2
      rw [← hx l, vacuumProj_apply, ite_eq_right]
      simpa using hl
  dense Z x hx := by
    classical
    refine isClosed_closure.mem_of_tendsto (hasSum_smul_toL2_basis (b := b) x)
      (Eventually.of_forall fun s ↦ subset_closure (Submodule.sum_mem _ fun k _ ↦ ?_))
    by_cases hk : ∀ l ∈ Z, ¬exc l k
    · refine Submodule.smul_mem _ _ ?_
      have h1 := Submodule.mem_map_of_mem (f := toL2 b) (hA.mem_span Z k hk)
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨A, hA', rfl⟩, rfl⟩
      obtain ⟨⟨C, -, hC⟩, h2⟩ := hA.exists_mem_closure hA'
      exact ⟨_, h2, extendL2_toL2 hC _⟩
    · rw [← hx, vacuumProj_apply, ite_eq_right hk, zero_smul]
      exact Submodule.zero_mem _

/-! ### The ground state energy -/

namespace IsDiagonalAddTerms

variable [Finite Λ] [DecidableEq Λ] {τ : Type*} [Fintype τ] {H : Module.End ℂ M}
  {V : τ → Module.End ℂ M} {C : τ → ℝ} (hH : IsDiagonalAddTerms b H ω V C) {supp : τ → Finset Λ}
  {e : τ → ℝ} {ε J : ℝ} {k : ℕ}
  (hv : IsVacuumConfig ω exc k₀ Δ) (hA : IsOutside b exc k₀ 𝒜) (hΔ : 0 < Δ)
  (hloc : ∀ a, ∀ A ∈ 𝒜 (supp a), Commute A (V a))
  (hexc : ∀ a, ∀ l ∉ supp a, ∀ k j, b.repr (V a (b k)) j ≠ 0 → (exc l j ↔ exc l k))
  (hVV : ∀ a a', Disjoint (supp a) (supp a') → Commute (V a) (V a')) (hε : 0 < ε)
  (he : ∀ a, ε ≤ e a)
  (hE : ∀ a k j, (∀ l ∈ supp a, ¬exc l k) → b.repr (V a (b k)) j ≠ 0 →
    (∃ l ∈ supp a, exc l j) → ω j = ω k + e a)
  (hk : ∀ a, #(supp a) ≤ k) (hJ0 : 0 ≤ J) (hJ : ∀ l, ∑ a with l ∈ supp a, C a ≤ J)
  (hJΔ : 8 * J ≤ Δ) (hεJ : 4 * (k * J) ≤ ε)
include hH hv hA hΔ hloc hexc hVV hε he hE hk hJ0 hJ hJΔ hεJ

/-- **The ground state energy at strong coupling with an error proportional to the volume**, for
terms with any vacuum expectation values: with `u_a = V_a k₀` and `⟨V_a⟩ = ⟨k₀, u_a⟩` it is
`ω_{k₀} + Σ_a ⟨V_a⟩ - Σ_{a, a'} e_a⁻¹ Re ⟨u_a - ⟨V_a⟩ k₀, u_{a'}⟩` up to `8 (k J / ε)² Σ_a C_a`. -/
theorem abs_lowestEnergy_sub_le_inner :
    |lowestEnergy ((extendL2 b (∑ a, V a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω) -
        (ω k₀ + ∑ a, (⟪toL2 b (b k₀), toL2 b (V a (b k₀))⟫_ℂ).re -
          ∑ a, ∑ a', (e a)⁻¹ * (⟪toL2 b (V a (b k₀)) -
            ⟪toL2 b (b k₀), toL2 b (V a (b k₀))⟫_ℂ • toL2 b (b k₀),
              toL2 b (V a' (b k₀))⟫_ℂ).re)| ≤
      8 * (k * J / ε) ^ 2 * ∑ a, C a := by
  have := Fintype.ofFinite Λ
  have hsum : extendL2 b (∑ a, V a) = ∑ a, extendL2 b (V a) :=
    extendL2_eq_of_toL2 (hH.isL2Bounded_sum univ) fun x ↦ by
      rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
      exact sum_congr rfl fun a _ ↦ extendL2_toL2 (hH.bounded a) x
  have hcomm : ∀ a, ∀ W, Disjoint (supp a) W →
      Commute (extendL2 b (V a)) (vacuumProj exc W) := fun a W hW ↦
    commute_extendL2_vacuumProj (hH.bounded a) fun l hl ↦
      hexc a l (disjoint_right.mp hW hl)
  have key := (hv.isLocalVacuumNet hA).abs_lowestEnergy_sub_le_of_energy
    (V := fun a ↦ extendL2 b (V a)) (v := C) (e := e) (c := ε⁻¹)
    (isSelfAdjoint_diagonalOperator ω) hΔ
    (fun a ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_extendL2 (hH.bounded a) (hH.symm a)))
    (fun a ↦ norm_extendL2_le (hH.nonneg a) (hH.bounded a))
    (fun a ↦ by
      rintro _ (⟨A, hA', rfl⟩ | ⟨W, hW, rfl⟩)
      · obtain ⟨C', -, hC⟩ := hA.bounded hA'
        exact commute_extendL2 hC (hH.bounded a) (hloc a A hA')
      · exact (hcomm a W hW).symm)
    (fun a a' h ↦ commute_extendL2 (hH.bounded a) (hH.bounded a') (hVV a a' h))
    (inv_pos.mpr hε) (fun a ↦ by rw [inv_inv]; exact he a)
    (fun a ↦ mem_graph_operatorDerivation_diagonalOperator b fun i j hj ↦ by
      classical
      by_cases hi : ∀ l ∈ supp a, ¬exc l i
      · have h1 : ((1 - vacuumProj exc (supp a)) * extendL2 b (V a) * vacuumProj exc (supp a))
            (toL2 b (b i)) = toL2 b (V a (b i)) - vacuumProj exc (supp a) (toL2 b (V a (b i))) := by
          rw [← extendL2_toL2 (hH.bounded a), mul_apply_eq_comp, vacuumProj_toL2_of_vacuum hi]
          rfl
        rw [h1, sub_vacuumProj_apply, toL2_apply] at hj
        split_ifs at hj with h2
        · exact absurd rfl hj
        · push Not at h2
          exact hE a i j hi hj h2
      · have h1 : ((1 - vacuumProj exc (supp a)) * extendL2 b (V a) * vacuumProj exc (supp a))
            (toL2 b (b i)) = 0 := by
          rw [mul_apply_eq_comp, vacuumProj_toL2_of_not_vacuum hi, map_zero]
        exact absurd (by rw [h1]; rfl) hj)
    hk hJ0 hJ hJΔ (by
      rw [← mul_assoc, mul_comm 4, mul_assoc, inv_mul_le_iff₀ hε, mul_one]
      exact hεJ)
  rw [hsum]
  simp only [fun a ↦ extendL2_toL2 (hH.bounded a) (b k₀)] at key
  rwa [show ε⁻¹ * (k * J) = k * J / ε by ring] at key

/-- **The ground state energy at strong coupling with an error proportional to the volume**: if the
vectors `V_a k₀` are orthogonal to each other and to the vacuum, it is
`ω_{k₀} - Σ_a ‖V_a k₀‖² / e_a` up to `8 (k J / ε)² Σ_a C_a`. Source: arXiv:1105.0675, `thm:local`,
line 1938, for a nondegenerate vacuum and at second order. -/
theorem abs_lowestEnergy_sub_le (hzero : ∀ a, b.repr (V a (b k₀)) k₀ = 0)
    (horth : ∀ a a', a ≠ a' → basisInner b (V a (b k₀)) (V a' (b k₀)) = 0) :
    |lowestEnergy ((extendL2 b (∑ a, V a) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) +ᵥ diagonalOperator ω) -
        (ω k₀ - ∑ a, ‖toL2 b (V a (b k₀))‖ ^ 2 / e a)| ≤ 8 * (k * J / ε) ^ 2 * ∑ a, C a := by
  classical
  have key := hH.abs_lowestEnergy_sub_le_inner hv hA hΔ hloc hexc hVV hε he hE hk hJ0 hJ hJΔ hεJ
  have h1 : ∀ a, ⟪toL2 b (b k₀), toL2 b (V a (b k₀))⟫_ℂ = 0 := fun a ↦ by
    rw [inner_toL2, basisInner_basis_left, hzero]
  simp only [h1, Complex.zero_re, sum_const_zero, add_zero, zero_smul, sub_zero] at key
  convert key using 4
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_eq_single a (fun a' _ h2 ↦ by
      rw [inner_toL2, horth a a' h2.symm, Complex.zero_re, mul_zero])
    fun h2 ↦ absurd (mem_univ a) h2, re_inner_self]
  ring

end IsDiagonalAddTerms

end ManyBody
