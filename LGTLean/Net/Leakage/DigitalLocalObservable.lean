/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.UnboundedObservable
import LGTLean.Net.ProductFormula.OnSiteObservable

/-!
# The total error of a digital simulation for local observables

Let `H = ∑_i D_i + ∑_a T_a` on the square-summable functions of a set of configurations, with real
functions `D_i` of the configuration, in general unbounded, and bounded symmetric operators `T_a`
(`ManyBody.ChargeTerms`). In a digital simulation the heights `f_j` of the configurations, such as
electric fluxes, are cut off at `Λ = k + m`, and the evolution of the truncated Hamiltonian is
replaced by `N` steps of a product formula `𝒮` of order `p` over parts of it. The error of the state
is bounded in `LGTLean.Net.Leakage.DigitalSimulation`; it grows with the number of terms. This file
bounds the error of the expectation value of a local observable `O`, independently of the number of
terms and of heights: for a state `x` of heights at most `k` and `N ≥ 8 g γ |t|`

`|⟨U(t)x, O U(t)x⟩ - ⟨𝒮(t/N)^N x, O 𝒮(t/N)^N x⟩| ≤ ‖O‖ (
  4 (√n C_R |t| (χ|t|)^m/(m+1)! + C₀ |t| e^{2(1+μ)g|t|}/μ^R) +
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} C₀) ‖x‖²`

(`ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le`). The constants are those of
`LGTLean.Net.Leakage.LocalObservable` and of `LGTLean.Net.ProductFormula.OnSiteObservable`: `C₀` is
the total norm of the terms at `O` and `C_R` that of the terms at distance less than `R` from `O`,
`χ` that of the terms raising a given height, `g` that of the terms related to a given one, `n` the
number of heights that one term changes, `γ` bounds the sums of `|a_j|` over each part of `𝒮`, and
`δ` bounds, for every term, the sum of the largest changes `d_i` of the `D_i` under this term within
the cutoff. The norms of the `D_i` do not enter. The parameters for an error `ε ‖O‖ ‖x‖²` are given
in `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_of_le`; the number of steps does not
depend on the volume, and depends on the cutoff only through `δ`.

For a function `w` of the configuration that is unbounded but at most `G(l)` on heights at most `l`,
such as the energy of a link, the bound is
`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_formula_pow_le`; the simulation does not leave the cutoff,
so that `‖O‖` is replaced by `G(Λ)`.

*Proof.* The truncation error is known. For the product formula, the evolution of the truncated
Hamiltonian and its product formulas act on the states within the cutoff as those of bounded
operators, the terms between configurations within the cutoff, to which the theorem for C*-algebras
applies, with `P O P` in place of `O`, `P` the projection onto the states within the cutoff. The
operator `P O P` commutes with the terms with which `O` commutes. Diagonal terms that are unbounded
within the cutoff are clipped, and the clipping is removed in the strong limit.

These statements mention no gauge theory and belong in QICLean.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
raise the question of bounds for local observables that respect locality, and combine truncation and
product formulas for the state in lines 1187–1380. The theorems of this file are not in the source.
-/

open LGT ProductFormula
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M τ I ι K : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ} {rel : τ → τ → Prop}

namespace ChargeTerms

variable (h : ChargeTerms b D T c ω r f s rel) (L : ℕ)
include h

/-- **An observable within the cutoff is as local as the observable**: if the term `a` is away from
`O`, the term within the cutoff commutes with `P O P`, where `P` is the projection onto the states
of heights at most `L`. -/
theorem commute_windowTerm_compress [DecidablePred fun j ↦ ∀ i, f i j ≤ L]
    {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {a : τ} (hO : IsAwayFrom b T ω r f s O a) :
    Commute (windowTerm b D T f L (.inl a))
      (Leakage.compress (cutoffSpace fun j ↦ ∀ i, f i j ≤ L) O) := by
  classical
  let w : κ → Prop := fun j ↦ ∀ i, f i j ≤ L
  let : DecidablePred w := ‹DecidablePred fun j ↦ ∀ i, f i j ≤ L›
  set P := (cutoffSpace w).starProjection with hP
  have hPm : IsMultiplication P fun j ↦ if w j then 1 else 0 := fun x j ↦ by
    rw [hP, starProjection_cutoffSpace_apply]
    by_cases hj : w j <;> simp [hj]
  have hPP : P * P = P := ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ by
    change P (P x) j = P x j
    rw [hPm, hPm]
    by_cases hj : w j <;> simp [hj])
  set Tr := extendL2 b (truncatedTerm b T f s L a) with hTr
  have h1 : windowTerm b D T f L (.inl a) = P * Tr * P := by
    have h2 : cutoffEnd b w * truncatedTerm b T f s L a * cutoffEnd b w =
        cutoffEnd b w * T a * cutoffEnd b w := b.ext fun k ↦ b.ext_elem fun j ↦ by
      rw [repr_cutoffEnd_mul_mul w (truncatedTerm b T f s L a), repr_cutoffEnd_mul_mul w (T a)]
      split_ifs with hj hk
      · rw [truncatedTerm, repr_cutoffEnd_mul_mul,
          ite_eq_left (show ∀ i, a ∈ s i → f i j ≤ L from fun i _ ↦ hj i),
          ite_eq_left (show ∀ i, a ∈ s i → f i k ≤ L from fun i _ ↦ hk i)]
      · rfl
      · rfl
    change extendL2 b (cutoffEnd b w * T a * cutoffEnd b w) = _
    rw [← h2, extendL2_cutoff (h.nonneg a) (h.isL2Bounded_truncatedTerm L a)]
    rfl
  -- the truncated term preserves the window
  have h3 : Commute P Tr := hPm.commute_of_apply_ne_zero (b := b) fun k j hj ↦ by
    rw [hTr, extendL2_toL2 (h.isL2Bounded_truncatedTerm L a), toL2_apply] at hj
    have h4 : ∀ i, f i j ≤ L ↔ f i k ≤ L := fun i ↦ by
      by_cases hi : a ∈ s i
      · rw [truncatedTerm, repr_cutoffEnd_mul_mul] at hj
        split_ifs at hj with h5 h6
        · exact iff_of_true (h5 i hi) (h6 i hi)
        · exact absurd rfl hj
        · exact absurd rfl hj
      · rw [h.height_eq hi (repr_truncatedTerm_ne_zero L hj)]
    have h5 : w j ↔ w k := forall_congr' h4
    simp only [h5]
  have h5 : Commute Tr O := h.commute_extendL2_truncatedTerm L hO.commute hO.height_eq
  have h6 : Commute P (P * O * P) := by
    change P * (P * O * P) = P * O * P * P
    rw [← mul_assoc, ← mul_assoc, hPP, mul_assoc (P * O), hPP]
  rw [h1]
  change Commute _ (P * O * P)
  exact (h6.mul_left ((h3.symm.mul_right h5).mul_right h3.symm)).mul_left h6

/-- The diagonal terms within the cutoff that a term away from `O` changes commute with `P O P`. -/
theorem commute_windowTerm_inr_compress [DecidablePred fun j ↦ ∀ i, f i j ≤ L]
    {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {a : τ} (hO : IsAwayFrom b T ω r f s O a) {i : I} (hi : a ∈ r i)
    (hB : ∃ B, ∀ k, (∀ l, f l k ≤ L) → |ω i k| ≤ B) :
    Commute (windowTerm b D T f L (.inr i))
      (Leakage.compress (cutoffSpace fun j ↦ ∀ i, f i j ≤ L) O) := by
  classical
  obtain ⟨B, hB⟩ := hB
  refine (h.isMultiplication_windowTerm L i (abs_nonneg B) fun k hk ↦
    (hB k hk).trans (le_abs_self B)).commute_of_apply_ne_zero (b := b) fun k j hj ↦ ?_
  change (cutoffSpace fun j ↦ ∀ i, f i j ≤ L).starProjection
    (O ((cutoffSpace fun j ↦ ∀ i, f i j ≤ L).starProjection (toL2 b (b k)))) j ≠ 0 at hj
  rw [starProjection_cutoffSpace_apply, ← toL2_cutoffEnd, cutoffEnd_basis] at hj
  split_ifs at hj with h1 h2
  · rw [ite_eq_left h1, ite_eq_left h2, hO.charge_eq i hi k j hj]
  · simp at hj
  · exact absurd rfl hj

/-! ### The error of a product formula -/

/-- The constant of the error bound of a product formula is nonnegative. -/
theorem formula_constant_nonneg [Fintype τ] [Fintype I] [DecidableEq τ] [DecidableRel rel]
    {d : I → ℝ} (hd0 : ∀ i, 0 ≤ d i) {g δ : ℝ} (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g)
    (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ) {γ : ℝ} (hγ : 0 ≤ γ) (p : ℕ) (t : ℝ) (N : ℕ) (t₀ : Set τ)
    [DecidablePred (· ∈ t₀)] : 0 ≤ 2 * γ * p ! * (2 * (g + δ) * γ) ^ p *
      (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * γ * |t|) * ∑ a with a ∈ t₀, c a := by
  have h4 : 0 ≤ ∑ a with a ∈ t₀, c a := Finset.sum_nonneg fun a _ ↦ h.nonneg a
  rcases isEmpty_or_nonempty τ with hτ | ⟨⟨a⟩⟩
  · simp
  · have hg0 : 0 ≤ g := (Finset.sum_nonneg fun a _ ↦ h.nonneg a).trans (hg a)
    have hδ0 : 0 ≤ δ := (Finset.sum_nonneg fun i _ ↦ hd0 i).trans (hδ a)
    positivity

/-- **The number of steps for a given precision.** -/
theorem steps_constant_le [Fintype τ] [Fintype I] [DecidableEq τ] [DecidableRel rel]
    {d : I → ℝ} (hd0 : ∀ i, 0 ≤ d i) {g δ : ℝ} (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g)
    (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ) {γ : ℝ} (hγ : 0 ≤ γ) {p : ℕ} (hp : 1 ≤ p) {t₀ : Set τ}
    [DecidablePred (· ∈ t₀)] {t ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (hNε : (2 * (2 * γ * p ! * (2 * (g + δ) * γ) ^ p * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a) * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a ≤ ε / 2 := by
  have h1 : 0 ≤ 2 * γ * p ! * (2 * (g + δ) * γ) ^ p * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a := by
    have h4 : 0 ≤ ∑ a with a ∈ t₀, c a := Finset.sum_nonneg fun a _ ↦ h.nonneg a
    rcases isEmpty_or_nonempty τ with hτ | ⟨⟨a⟩⟩
    · simp
    · have hg0 : 0 ≤ g := (Finset.sum_nonneg fun a _ ↦ h.nonneg a).trans (hg a)
      have hδ0 : 0 ≤ δ := (Finset.sum_nonneg fun i _ ↦ hd0 i).trans (hδ a)
      positivity
  refine (le_of_eq ?_).trans (steps_bound_le hp h1 (by positivity) hε hN hNε)
  ring

variable {L} [Fintype τ] [Fintype I] [DecidableEq τ] [DecidableRel rel] {d : I → ℝ}
  (hd0 : ∀ i, 0 ≤ d i)
  (hd : ∀ i, ∀ a ∈ r i, ∀ j k, (∀ l, f l j ≤ L) → (∀ l, f l k ≤ L) → b.repr (T a (b k)) j ≠ 0 →
    |ω i j - ω i k| ≤ d i)
  (hB : ∀ i, ∃ B, ∀ k, (∀ l, f l k ≤ L) → |ω i k| ≤ B) {g δ : ℝ}
  (hrel : ∀ a a', rel a a' → rel a' a)
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ)
  [Fintype K] [DecidableEq K] (grpD : I → K) (grp : τ → K)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
  {W : K → UnitaryFlow ℓ²(κ, ℂ)} {U' : UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ k, IsGeneratedBy b (W k) (∑ i with grpD i = k, D i +
    ∑ a with grp a = k, truncatedTerm b T f s L a))
  (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, truncatedTerm b T f s L a))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {t₀ : Set τ} [DecidablePred (· ∈ t₀)] {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a)
include hd0 hd hrel hg hδ hW hU' hγ hl hp hS hO

include hB in
/-- The bound of `ManyBody.ChargeTerms.norm_inner_sub_inner_formula_pow_le` for diagonal terms that
are bounded within the cutoff; the bounds do not enter. -/
theorem norm_inner_sub_inner_formula_pow_le_of_bounded {t : ℝ} {N : ℕ} (hN : 0 < N)
    (hN' : 8 * g * γ * |t| ≤ N) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) :
    ‖⟪U' t x, O (U' t x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤
      2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * g * γ * |t|) * (∑ a with a ∈ t₀, c a) * ‖O‖ * ‖x‖ ^ 2 := by
  classical
  let i₀ : DecidablePred fun j ↦ ∀ i, f i j ≤ L := fun _ ↦ Classical.propDecidable _
  have hxw : x ∈ cutoffSpace fun j ↦ ∀ i, f i j ≤ L := by
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ L]
    exact (Submodule.mem_iInf _).2 hx
  have key := h.apply_eq_exp_windowTerm hB
  set hA := fun a ↦ windowTerm b D T f L (.inl a) with hhA
  set hD := fun i ↦ windowTerm b D T f L (.inr i) with hhD
  set A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun k ↦
    ∑ i with grpD i = k, hD i + ∑ a with grp a = k, hA a with hAdef
  have hAsum : ∑ k, A k = ∑ i, hD i + ∑ a, hA a := by
    simp only [hAdef, Finset.sum_add_distrib]
    rw [Finset.sum_fiberwise, Finset.sum_fiberwise]
  have hDm : ∀ i, IsMultiplication (hD i) fun k ↦ if ∀ i, f i k ≤ L then ω i k else 0 :=
    fun i ↦ by
      obtain ⟨B, hB⟩ := hB i
      exact h.isMultiplication_windowTerm L i (abs_nonneg B) fun k hk ↦
        (hB k hk).trans (le_abs_self B)
  have hdn : ∀ (a : τ) (i : I), 0 ≤ if a ∈ r i then d i else 0 := fun a i ↦ by
    split_ifs
    exacts [hd0 i, le_rfl]
  have hDT : ∀ a i, a ∉ r i → Commute (hA a) (hD i) := fun a i hi ↦
    ((hDm i).commute_of_apply_ne_zero (b := b) fun k j hj ↦ by
      rw [hhA, h.windowTerm_inl_apply L] at hj
      split_ifs at hj with h1 h2
      · rw [ite_eq_left h1, ite_eq_left h2, h.energy_eq i a hi k j hj]
      · exact absurd rfl hj
      · exact absurd rfl hj).symm
  set Q := (cutoffSpace fun j ↦ ∀ i, f i j ≤ L).starProjection with hQ
  set O' := Leakage.compress (cutoffSpace fun j ↦ ∀ i, f i j ≤ L) O with hO'
  have hS' : IsOrder (productFormula (fun k ↦ (-Complex.I) • A k) l)
      ((-Complex.I) • (∑ i, hD i + ∑ a, hA a)) p := by
    rw [← hAsum, Finset.smul_sum]; exact hS _
  have hmain := norm_heisenberg_onSite_productFormula_pow_sub_le (h := hA) (D := hD) (grp := grp)
    (grpD := grpD) (r := rel) (m := fun a i ↦ a ∈ r i) (c := c)
    (d := fun a i ↦ if a ∈ r i then d i else 0) (g := g) (δ := δ) (O := O')
    (s := Finset.univ.filter (· ∈ t₀)) (t := t)
    (fun k ↦ by simpa using (key ∅ {a | grp a = k}).1)
    (fun k ↦ by simpa using (key {i | grpD i = k} ∅).1)
    (fun i j ↦ (hDm i).commute (hDm j)) (fun a a' haa ↦ h.commute_windowTerm L haa) hrel
    (fun a i hi ↦ hDT a i hi) (fun a a' haa i hi ↦ (hDT a' i (h.notMem_energy a a' haa i hi)).symm)
    hdn (fun a w ↦ (h.norm_adWord_windowTerm_le hd0 hd hB a w).trans
      (mul_le_mul_of_nonneg_right (h.norm_windowTerm_inl_le L a) (List.prod_nonneg fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hdn a i)))
    hg (fun a ↦ by rw [← Finset.sum_filter]; exact hδ a) hγ hl hp hS' hN hN'
    (fun a ha ↦ h.commute_windowTerm_compress L (hO a (by simpa using ha)))
    (fun a ha i hi ↦ h.commute_windowTerm_inr_compress L (hO a (by simpa using ha)) hi (hB i))
  -- the evolutions are those of the bounded operators
  obtain ⟨h1, h1'⟩ := UnitaryFlow.formula_pow_apply_eq (W := W)
    (S := cutoffSpace fun j ↦ ∀ i, f i j ≤ L)
    (A := A) (fun k t y hy ↦ ((key _ _).2 (hW k) t y hy).2)
    (fun k t y hy ↦ ((key _ _).2 (hW k) t y hy).1) l (t / N) N hxw
  obtain ⟨h2, h2'⟩ := (key Finset.univ Finset.univ).2 hU' t x hxw
  -- expectation values within the cutoff
  have hexp : ∀ y ∈ cutoffSpace fun j ↦ ∀ i, f i j ≤ L, ⟪y, O y⟫_ℂ = ⟪y, O' y⟫_ℂ := fun y hy ↦ by
    have h3 : Q y = y := Submodule.starProjection_eq_self_iff.2 hy
    change _ = ⟪y, Q (O (Q y))⟫_ℂ
    rw [h3, ← Submodule.inner_starProjection_left_eq_right, ← hQ, h3]
  have hconj : ∀ (S : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)), ⟪S x, O' (S x)⟫_ℂ = ⟪x, (star S * O' * S) x⟫_ℂ :=
    fun S ↦ (ContinuousLinearMap.adjoint_inner_right S x _).symm
  have hOn : ‖O'‖ ≤ ‖O‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖Q (O (Q y))‖ ≤ _
    calc _ ≤ ‖O (Q y)‖ := Submodule.norm_starProjection_apply_le _ _
      _ ≤ ‖O‖ * ‖Q y‖ := O.le_opNorm _
      _ ≤ ‖O‖ * ‖y‖ := by gcongr; exact Submodule.norm_starProjection_apply_le _ _
  have hE : NormedSpace.exp ((Complex.I * t) • (∑ i, hD i + ∑ a, hA a)) =
      star (NormedSpace.exp ((-Complex.I * t) • (∑ i, hD i + ∑ a, hA a))) := by
    rw [NormedSpace.star_exp, star_smul, (key Finset.univ Finset.univ).1.star_eq]
    simp
  rw [hexp _ h1', hexp _ h2', h1, h2, hconj, hconj, ← hE, ← inner_sub_right, ← sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_sub_rev] at hmain
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hmain x)
    (norm_nonneg x)).trans ?_
  have h5 := h.formula_constant_nonneg (d := d) hd0 hg hδ hγ p t N t₀
  calc _ = 2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * g * γ * |t|) * (∑ a with a ∈ t₀, c a) * ‖O'‖ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- **The error of a product formula for a local observable, within the cutoff, independent of the
volume.** Let `U'` be generated by the Hamiltonian `H̃ = ∑_i D_i + ∑_a P_a T_a P_a` with terms
truncated at the heights `L`, and let `𝒮` be a product formula of order `p ≥ 1` over the unitary
groups of any parts of `H̃`, with `∑_{j : κ_j = κ} |a_j| ≤ γ` for every part. Let the terms related
to a given one have total norm at most `g`, let `d_i` be the largest change of `D_i` under one term
within the cutoff and `δ` a bound of the sum of the `d_i` over the `D_i` that a term changes. Let
every term outside `t₀` be away from the bounded observable `O`. For states `x` of heights at most
`L` and `N ≥ 8 g γ |t|`
`|⟨U'(t)x, O U'(t)x⟩ - ⟨𝒮(t/N)^N x, O 𝒮(t/N)^N x⟩| ≤
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a ‖O‖ ‖x‖²`.
The diagonal terms may be unbounded within the cutoff. -/
theorem norm_inner_sub_inner_formula_pow_le {t : ℝ} {N : ℕ} (hN : 0 < N)
    (hN' : 8 * g * γ * |t| ≤ N) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) :
    ‖⟪U' t x, O (U' t x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤
      2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * g * γ * |t|) * (∑ a with a ∈ t₀, c a) * ‖O‖ * ‖x‖ ^ 2 := by
  let DR : ℕ → I → Module.End ℂ M := fun R i ↦
    b.constr ℂ fun k ↦ (ManyBody.clip R (ω i k) : ℂ) • b k
  have hDR : ∀ R i k, DR R i (b k) = (ManyBody.clip R (ω i k) : ℂ) • b k := fun R i k ↦
    b.constr_basis ℂ _ k
  have hTb : ∀ sT : Finset τ, IsL2Bounded b (∑ a ∈ sT, truncatedTerm b T f s L a)
      (∑ a ∈ sT, c a) := fun sT ↦ IsL2Bounded.sum sT fun a _ ↦ h.isL2Bounded_truncatedTerm L a
  have hTs : ∀ (sT : Finset τ) x y,
      basisInner b ((∑ a ∈ sT, truncatedTerm b T f s L a) x) y =
        basisInner b x ((∑ a ∈ sT, truncatedTerm b T f s L a) y) := fun sT x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, truncatedTerm, basisInner_cutoff _ (h.symm _)]
  have hex : ∀ (R : ℕ) (sD : Finset I) (sT : Finset τ), ∃ V : UnitaryFlow ℓ²(κ, ℂ),
      IsGeneratedBy b V (∑ i ∈ sD, DR R i + ∑ a ∈ sT, truncatedTerm b T f s L a) := fun R sD sT ↦
    (ManyBody.existsUnique_isGeneratedBy (ω := fun k ↦ ∑ i ∈ sD, ManyBody.clip R (ω i k))
      (fun k ↦ by simp only [LinearMap.add_apply, LinearMap.sum_apply, hDR, Finset.sum_smul,
        Complex.ofReal_sum]) (hTb sT) (hTs sT)).exists
  choose V hV using hex
  have h1 := IsGeneratedBy.tendsto_clip Finset.univ h.diag hDR (hTb _) (hTs _) hU'
    (fun R ↦ hV R Finset.univ Finset.univ) t x
  have h2 := UnitaryFlow.tendsto_formula_pow (fun k ↦ IsGeneratedBy.tendsto_clip _ h.diag hDR
    (hTb _) (hTs _) (hW k) fun R ↦ hV R _ _) l (t / N) N x
  refine le_of_tendsto ((h1.inner ((O.continuous.tendsto _).comp h1)).sub
    (h2.inner ((O.continuous.tendsto _).comp h2))).norm (Filter.Eventually.of_forall fun R ↦ ?_)
  exact (h.clip R).norm_inner_sub_inner_formula_pow_le_of_bounded hd0
    (fun i a ha j k hj hk hjk ↦ (abs_clip_sub_le R _ _).trans (hd i a ha j k hj hk hjk))
    (fun i ↦ ⟨R, fun k _ ↦ abs_clip_le R _⟩) hrel hg hδ grpD grp (fun k ↦ hV R _ _) (hV R _ _) hγ
    hl hp hS (fun a ha ↦ (hO a ha).of_eq fun i j k hij ↦ by rw [hij]) hN hN' hx

omit hO in
/-- **The error of a product formula for a function of the configuration that is unbounded outside
the cutoff.** In the situation of `ManyBody.ChargeTerms.norm_inner_sub_inner_formula_pow_le`, let
`w` be a real function of the configuration, at most `C` when the heights in the finite set `X` are
at most `L`, and let the terms outside `t₀` change neither `w` nor the heights in `X`. The
expectation values of `w` in the states `U'(t) x` and `𝒮(t/N)^N x` differ by at most
`2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a C ‖x‖²`. -/
theorem abs_tsum_sub_tsum_formula_pow_le {w : κ → ℝ} {X : Finset ι} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ j, (X.sup fun i ↦ f i j) ≤ L → |w j| ≤ C) (hX : ∀ i ∈ X, ↑(s i) ⊆ t₀)
    (hwT : ∀ a ∉ t₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l) {t : ℝ} {N : ℕ} (hN : 0 < N)
    (hN' : 8 * g * γ * |t| ≤ N) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) :
    |∑' j, w j * ‖U' t x j‖ ^ 2 -
        ∑' j, w j * ‖(UnitaryFlow.formula W l (t / N) ^ N) x j‖ ^ 2| ≤
      2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        Real.exp (8 * g * γ * |t|) * (∑ a with a ∈ t₀, c a) * C * ‖x‖ ^ 2 := by
  classical
  set v : κ → ℕ := fun j ↦ X.sup fun i ↦ f i j with hv
  -- the observable cut off
  set w' : κ → ℝ := fun j ↦ if v j ≤ L then w j else 0 with hw'
  set A : Module.End ℂ M := b.constr ℂ fun k ↦ (w' k : ℂ) • b k with hA
  have hAd : ∀ k, A (b k) = (w' k : ℂ) • b k := fun k ↦ b.constr_basis ℂ _ k
  have hAb : IsL2Bounded b A C := isL2Bounded_of_diagonal hAd hC fun j ↦ by
    simp only [hw']
    split_ifs with hj
    · exact hw j hj
    · simpa using hC
  have hAm := isMultiplication_extendL2 hAd hAb
  have hAn : ‖extendL2 b A‖ ≤ C := norm_extendL2_le hC hAb
  have h1 := h.norm_inner_sub_inner_formula_pow_le (O := extendL2 b A) (t₀ := t₀) hd0 hd hrel hg hδ
    grpD grp hW hU' hγ hl hp hS (fun a ha ↦ h.isAwayFrom_of_diagonal hAd hAb fun l j hj ↦ by
      have h2 : v j = v l := Finset.sup_congr rfl fun i hi ↦
        h.height_eq (fun hai ↦ ha (hX i hi hai)) hj
      simp only [hw', h2, hwT a ha l j hj]) hN hN' hx
  rw [hAm.inner_eq_tsum, hAm.inner_eq_tsum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h1
  -- the simulation does not leave the cutoff
  have hxw : x ∈ cutoffSpace fun j ↦ ∀ i, f i j ≤ L := by
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ L]
    exact (Submodule.mem_iInf _).2 hx
  have hsub : ∀ y ∈ cutoffSpace fun j ↦ ∀ i, f i j ≤ L, y ∈ cutoffSpace fun j ↦ v j ≤ L :=
    fun y hy j hj ↦ hy j fun hj' ↦ hj (Finset.sup_le fun i _ ↦ hj' i)
  have h2 := hsub _ (h.truncated_mem_cutoffSpace hU' hxw t)
  have h3 := hsub _ (UnitaryFlow.formula_pow_mem (fun k ↦ h.preserves_truncated _ _ (hW k)) l
    (t / N) N hxw)
  have h4 : ∑' j, w' j * ‖U' t x j‖ ^ 2 = ∑' j, w j * ‖U' t x j‖ ^ 2 :=
    tsum_mul_norm_sq_eq_of_mem h2 w
  have h5 : ∑' j, w' j * ‖(UnitaryFlow.formula W l (t / N) ^ N) x j‖ ^ 2 =
      ∑' j, w j * ‖(UnitaryFlow.formula W l (t / N) ^ N) x j‖ ^ 2 :=
    tsum_mul_norm_sq_eq_of_mem h3 w
  rw [h4, h5] at h1
  refine h1.trans ?_
  have h6 := h.formula_constant_nonneg (d := d) hd0 hg hδ hγ p t N t₀
  gcongr

end ChargeTerms

/-! ### The total error -/

private theorem log_arg_half (y z ε : ℝ) : 8 * y * z / (ε / 2) = 16 * y * z / ε := by ring

private theorem log_arg_half' (y y' z ε : ℝ) :
    8 * y * y' * z / (ε / 2) = 16 * y * y' * z / ε := by ring

section Total

variable [Fintype τ] [Fintype I] [Finite ι] [DecidableEq τ] [DecidableRel rel] [Fintype K]
  [DecidableEq K] {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
  (h : ChargeTerms b D T c ω r f s rel) {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
  {n : ℕ} (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) {g : ℝ}
  (hg0 : 0 ≤ g) (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) {ℓ : τ → ℕ}
  (hℓ : ∀ a a', rel a a' → ℓ a' ≤ ℓ a + 1) {t₀ : Set τ} [DecidablePred (· ∈ t₀)]
  (hℓ₀ : ∀ a ∈ t₀, ℓ a = 0) {k m : ℕ} {d : I → ℝ} (hd0 : ∀ i, 0 ≤ d i)
  (hd : ∀ i, ∀ a ∈ r i, ∀ j j', (∀ l, f l j ≤ k + m) → (∀ l, f l j' ≤ k + m) →
    b.repr (T a (b j')) j ≠ 0 → |ω i j - ω i j'| ≤ d i) {δ : ℝ}
  (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ) (grpD : I → K) (grp : τ → K)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m] {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D i +
    ∑ a with grp a = κ, ChargeTerms.truncatedTerm b T f s (k + m) a))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) {R : ℕ} {t : ℝ} {N : ℕ}
  (hN : 0 < N) (hN' : 8 * g * γ * |t| ≤ N)
include hU h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hd0 hd hδ hW hγ hl hp hS hx hN hN'

section Bounded

variable {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a)
include hO

/-- **The total error of a digital simulation for a local observable, independent of the volume.**
Let `U` be the unitary group of `H = ∑_i D_i + ∑_a T_a`, with real functions `D_i` of the
configuration, in general unbounded, and bounded `T_a` (`ManyBody.ChargeTerms`). Cut the heights off
at `k + m` in every `T_a`, group the terms of the resulting Hamiltonian into any parts, and let `𝒮`
be a product formula of order `p ≥ 1` over the unitary groups of the parts, with
`∑_{j : κ_j = κ} |a_j| ≤ γ`. Suppose that

* the terms that raise a given height have total norm at most `χ`, those related to a given term at
  most `g`, and a term changes at most `n` heights;
* `d_i` is the largest change of `D_i` under one term within the cutoff, and the `d_i` of the `D_i`
  changed by a given term have sum at most `δ`;
* every term outside the set `t₀` is away from the bounded observable `O`, and `ℓ_a` is a distance
  of the term `a` from `t₀`.

For a state `x` of heights at most `k`, `N ≥ 8 g γ |t|`, `μ ≥ 1` and any radius `R`,
`|⟨U(t)x, O U(t)x⟩ - ⟨𝒮(t/N)^N x, O 𝒮(t/N)^N x⟩| ≤ (
  4 (√n ∑_{ℓ_a < R} c_a |t| (χ|t|)^m/(m+1)! + ∑_{a ∈ t₀} c_a |t| e^{2(1+μ)g|t|}/μ^R) +
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a) ‖O‖ ‖x‖²`. -/
theorem IsGeneratedBy.norm_inner_sub_inner_formula_pow_le {μ : ℝ} (hμ : 1 ≤ μ) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤
      (4 * (√n * (∑ a with ℓ a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
          (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * ((1 + μ) * g) * |t|) / μ ^ R))) +
        2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
          Real.exp (8 * g * γ * |t|) * ∑ a with a ∈ t₀, c a) * ‖O‖ * ‖x‖ ^ 2 := by
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  obtain ⟨U', hU', -⟩ := (h.isDiagonalAddTerms.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + m).existsUnique_isGeneratedBy
  have h1 := hU.norm_inner_sub_inner_truncation_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hO
    hμ hx t
  have h2 := h.norm_inner_sub_inner_formula_pow_le hd0 hd hrel hg hδ grpD grp hW hU' hγ hl hp hS hO
    hN hN' fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **The cost of a digital simulation of a local observable, independent of the volume.** In the
situation of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le` the error is at most
`ε ‖O‖ ‖x‖²` if

* `R ≥ 2(1 + e) g|t| + log(16 ∑_{a ∈ t₀} c_a |t| / ε)`;
* `m ≥ e² χ|t|` and `m ≥ log(16 √n ∑_{ℓ_a < R} c_a |t| / ε)`;
* `N ≥ 8 g γ |t|` and `N ≥ (2 C |t|^{p+1} / ε)^{1/p}` with
  `C = 2 γ p! (2(g + δ)γ)^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a`. -/
theorem IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_of_le {ε : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * g * |t| +
      Real.log (16 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * (∑ a with ℓ a < R, c a) * |t| / ε) ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (g + δ) * γ) ^ p * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a) * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪(UnitaryFlow.formula W l (t / N) ^ N) x,
        O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  refine (hU.norm_inner_sub_inner_formula_pow_le (R := R) h hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hd0 hd hδ
    grpD grp hW hγ hl hp hS hx hN hN' hO (Real.one_le_exp zero_le_one)).trans ?_
  have h1 := local_truncation_bound_le (n := n) (g := g)
    (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter fun a ↦ ℓ a < R) ↦ h.nonneg a)
    (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter (· ∈ t₀)) ↦ h.nonneg a) hχ0 (half_pos hε)
    (by rwa [log_arg_half]) hm (by rwa [log_arg_half'])
  have h2 := h.steps_constant_le hd0 hg hδ hγ hp hε hN hNε
  have h3 : _ ≤ ε := (add_le_add h1 h2).trans_eq (add_halves ε)
  gcongr

end Bounded

/-- **The total error of a digital simulation for an unbounded local observable, independent of the
volume.** In the situation of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le`, let `w`
be a real function of the configuration with `|w| ≤ G(max_{i ∈ X} f_i)` for a finite set `X` of
heights and an increasing `G ≥ 0`, and let the terms outside `t₀` change neither `w` nor the heights
in `X`. With `Λ = k + m`, the expectation values of `w` in the states `U(t) x` and `𝒮(t/N)^N x`
differ by at most
`(4 G(Λ) (√n ∑_{ℓ_a < R} c_a |t| (χ|t|)^m/(m+1)! + ∑_{a ∈ t₀} c_a |t| e^{2(1+μ)g|t|}/μ^R) +
  |X| ∑_{l > m} G(k + l) ((χ|t|)^l/l!)² +
  2 γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p e^{8gγ|t|} ∑_{a ∈ t₀} c_a G(Λ)) ‖x‖²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_formula_pow_le {w : κ → ℝ} {X : Finset ι} {G : ℕ → ℝ}
    (hG0 : 0 ≤ G 0) (hG : Monotone G) (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j))
    (hX : ∀ i ∈ X, ↑(s i) ⊆ t₀)
    (hwT : ∀ a ∉ t₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l) {μ : ℝ} (hμ : 1 ≤ μ)
    (hs : Summable fun l ↦ G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) :
    |∑' j, w j * ‖U t x j‖ ^ 2 -
        ∑' j, w j * ‖(UnitaryFlow.formula W l (t / N) ^ N) x j‖ ^ 2| ≤
      (4 * G (k + m) * (√n * (∑ a with ℓ a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
          (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * ((1 + μ) * g) * |t|) / μ ^ R))) +
        X.card * ∑' l, G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 +
        2 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
          Real.exp (8 * g * γ * |t|) * (∑ a with a ∈ t₀, c a) * G (k + m)) * ‖x‖ ^ 2 := by
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  obtain ⟨U', hU', -⟩ := (h.isDiagonalAddTerms.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + m).existsUnique_isGeneratedBy
  have h1 := (hU.abs_tsum_sub_tsum_truncation_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hℓ hℓ₀ hG0 hG
    hw hX hwT hμ hx t hs).2
  have h2 := h.abs_tsum_sub_tsum_formula_pow_le hd0 hd hrel hg hδ grpD grp hW hU' hγ hl hp hS
    (t₀ := t₀) (hG0.trans (hG (Nat.zero_le (k + m)))) (fun j hj ↦ (hw j).trans (hG hj)) hX hwT hN
    hN' fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i)
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **The cost of a digital simulation for an unbounded local observable, independent of the
volume.**
In the situation of `ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_formula_pow_le`, let `G` grow by at
most the factor `K'` in one step beyond the cutoff `Λ = k + m`, such as `K' = 2^q` for `G(l) = l^q`.
The error is at most `(ε G(Λ) + 2 |X| e^{-2(m+1)} G(Λ + 1)) ‖x‖²` for the radius, the cutoff and the
number of steps of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_formula_pow_le_of_le`, if also
`(m + 2)² ≥ 2 K' (χ|t|)²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_formula_pow_le_of_le {w : κ → ℝ} {X : Finset ι}
    {G : ℕ → ℝ} (hG0 : 0 ≤ G 0) (hG : Monotone G) (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j))
    (hX : ∀ i ∈ X, ↑(s i) ⊆ t₀)
    (hwT : ∀ a ∉ t₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l) {ε K' : ℝ} (hε : 0 < ε)
    (hR : 2 * (1 + Real.exp 1) * g * |t| +
      Real.log (16 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * (∑ a with ℓ a < R, c a) * |t| / ε) ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (g + δ) * γ) ^ p * Real.exp (8 * g * γ * |t|) *
      ∑ a with a ∈ t₀, c a) * |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N)
    (hK : ∀ l, k + m < l → G (l + 1) ≤ K' * G l)
    (hKm : 2 * K' * (χ * |t|) ^ 2 ≤ (m + 2) ^ 2) :
    |∑' j, w j * ‖U t x j‖ ^ 2 -
        ∑' j, w j * ‖(UnitaryFlow.formula W l (t / N) ^ N) x j‖ ^ 2| ≤
      (ε * G (k + m) + 2 * X.card * Real.exp (-(2 * (m + 1))) * G (k + (m + 1))) * ‖x‖ ^ 2 := by
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  have hGn : 0 ≤ G (k + m) := hG0.trans (hG (Nat.zero_le _))
  obtain ⟨U', hU', -⟩ := (h.isDiagonalAddTerms.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + m).existsUnique_isGeneratedBy
  have h1 := hU.abs_tsum_sub_tsum_truncation_le_of_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hℓ hℓ₀
    hG0 hG hw hX hwT hx (half_pos hε)
    (by rwa [log_arg_half]) hm (by rwa [log_arg_half']) hK hKm
  have h2 := h.abs_tsum_sub_tsum_formula_pow_le hd0 hd hrel hg hδ grpD grp hW hU' hγ hl hp hS
    (t₀ := t₀) hGn (fun j hj ↦ (hw j).trans (hG hj)) hX hwT hN hN'
    fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i)
  have h3 := h.steps_constant_le hd0 hg hδ hγ hp hε hN hNε
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 hGn) (sq_nonneg _)))).trans_eq ?_)
  ring

end Total

end ManyBody

end
