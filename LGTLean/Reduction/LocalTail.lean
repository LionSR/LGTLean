/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateSector
import LGTLean.Reduction.LocalCutoff

/-!
# The height of a site in the ground state of a local Hamiltonian

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)`, where the energy `u_e` of a site grows without
bound with the height `f` of its state and

* `T_p` is a bounded self-adjoint operator on the sites in `S_p`, with `‖T_p‖ ≤ τ`;
* at most `n` terms act on a site;
* a term raises the height of a site by at most one

(`LGT.LocalCutoff.IsLocalInteraction`). Let `H Ω = E₀ Ω`, where `E₀` is a lower bound of `H` on all
finitely supported states. **The weight of `Ω` on heights above `M` at a site decays faster than
every exponential in `M`, with constants that depend on the growth of the `u_e`, on `τ` and on `n`
only** (`LGT.LocalCutoff.exists_norm_cut_height_le`). The number of the sites does not enter.
For a ground state with a gap `E₀` is such a bound
(`LGT.LocalCutoff.exists_norm_cut_height_le_of_gap`).

*Proof.* Let `K` be the sum of the terms that do not act on the site `e` and `A` that of the others,
`‖A‖ ≤ χ = n τ`. The terms in `K` commute with the exchange of two states at the site `e`, so that a
state can be compared with one in which the site `e` has a fixed state `o`: the energy without the
site is at least `E₀ - u_e(o) - χ` (`LGT.LocalCutoff.le_form_rest`). A state with
`u_e(k_e) ≥ t` therefore has energy at least `E₀ + t - u_e(o) - 2 χ`. For the part `Q_N Ω` of `Ω` on
heights above `N` this and the eigenvalue equation give
`(t - u_e(o) - 2 χ) ‖Q_N Ω‖ ≤ χ ‖Q_{N-1} Ω‖`, since only `A` couples it to the rest and only through
the height `N`.

The argument is that of `LGTLean/Net/SiteTail.lean` and `LGTLean/Net/HeightRecursion.lean`, which
treat operators on a core that they preserve; here the terms are arbitrary bounded operators of the
local algebras, and need not preserve the finitely supported states.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open scoped ENNReal ComplexConjugate lp InnerProductSpace
open Matrix ManyBody LGT.FluxTail Filter Topology

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### Cutoffs and forms -/

section Forms

variable {X : Type*}

/-- The cutoff is symmetric. -/
theorem inner_cut_left (B : Set X) (u v : ℓ²(X, ℂ)) : ⟪cut B u, v⟫_ℂ = ⟪u, cut B v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ B
  · rw [cut_apply_of_mem hx, cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
    simp

/-- The energy of a finitely supported state under `d + T`. -/
def energyForm (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (y : ℓ²(X, ℂ)) : ℝ :=
  ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re

theorem summable_diag {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite) (d : X → ℝ) :
    Summable fun x ↦ d x * ‖y x‖ ^ 2 :=
  summable_of_hasFiniteSupport (hy.subset fun x hx ↦ fun h ↦ hx (by simp [h]))

theorem finite_support_cut_of_finite {y : ℓ²(X, ℂ)} (hy : (Function.support y).Finite)
    (B : Set X) : (Function.support (cut B y)).Finite :=
  hy.subset fun x hx h ↦ hx (by
    by_cases hB : x ∈ B
    · rw [cut_apply_of_mem hB, h]
    · exact cut_apply_of_notMem hB y)

end Forms

/-! ### The energy without a site -/

variable {𝔼 κ P : Type*} [DecidableEq 𝔼]

/-- The exchange of the states `l` and `o` at the site `e`, as a unitary operator. -/
def siteSwap [DecidableEq κ] (e : 𝔼) (l o : κ) : ConfigL2 𝔼 κ →ₗᵢ[ℂ] ConfigL2 𝔼 κ :=
  embedL2 (configPerm (Function.update 1 e (Equiv.swap l o)))

theorem configPerm_swap_apply [DecidableEq κ] (e : 𝔼) (l o : κ) (k : 𝔼 → κ) :
    configPerm (Function.update 1 e (Equiv.swap l o)) k =
      Function.update k e (Equiv.swap l o (k e)) := by
  funext e'
  change (Function.update (1 : 𝔼 → Equiv.Perm κ) e (Equiv.swap l o) e') (k e') = _
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

theorem siteSwap_apply [DecidableEq κ] (e : 𝔼) (l o : κ) (y : ConfigL2 𝔼 κ) (k : 𝔼 → κ) :
    siteSwap e l o y (Function.update k e (Equiv.swap l o (k e))) = y k := by
  have h := embedL2_apply_map (configPerm (Function.update 1 e (Equiv.swap l o))) y k
  rw [configPerm_swap_apply] at h
  exact h

theorem siteSwap_apply' [DecidableEq κ] (e : 𝔼) (l o : κ) (y : ConfigL2 𝔼 κ) (k : 𝔼 → κ) :
    siteSwap e l o y k = y (Function.update k e (Equiv.swap l o (k e))) := by
  have h := siteSwap_apply e l o y (Function.update k e (Equiv.swap l o (k e)))
  simpa using h

/-- An operator that does not act on the site `e` commutes with the exchange of states there. -/
theorem apply_siteSwap [DecidableEq κ] {e : 𝔼} {K : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {S : Finset 𝔼} (he : e ∉ S)
    (hK : K ∈ (configNet 𝔼 κ).region S) (l o : κ) (y : ConfigL2 𝔼 κ) :
    K (siteSwap e l o y) = siteSwap e l o (K y) := by
  have h := Subalgebra.mem_centralizer_iff ℂ |>.1 hK
    (siteSwap e l o).toContinuousLinearMap (Or.inl ⟨Function.update 1 e (Equiv.swap l o),
      fun e' he' ↦ Function.update_of_ne (fun h : e' = e ↦ he (h ▸ he')) _ _,
        by rw [siteSwap]⟩)
  exact (congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A y) h).symm

section Site

variable {e : 𝔼} {S : Finset 𝔼} {K A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {u : κ → ℝ}
  {v : (𝔼 → κ) → ℝ} {χ E₀ : ℝ} {o : κ}

/-- **The energy without the site `e`** is at least the least energy of the whole system up to a
local constant. Here `v` is the energy of the other sites, `K` the sum of the terms that do not act
on the site and `A` that of the others, with `‖A‖ ≤ χ`. -/
theorem le_form_rest (he : e ∉ S) (hK : K ∈ (configNet 𝔼 κ).region S) (hA : ‖A‖ ≤ χ)
    (hv : ∀ k l, v (Function.update k e l) = v k)
    (hE : ∀ y : ConfigL2 𝔼 κ, (Function.support y).Finite →
      E₀ * ‖y‖ ^ 2 ≤ energyForm (fun k ↦ u (k e) + v k) (K + A) y)
    {y : ConfigL2 𝔼 κ} (hy : (Function.support y).Finite) :
    (E₀ - u o - χ) * ‖y‖ ^ 2 ≤ energyForm v K y := by
  classical
  -- one state of the site
  have hone (l : κ) (z : ConfigL2 𝔼 κ) (hz : (Function.support z).Finite)
      (hzl : ∀ k, z k ≠ 0 → k e = l) : (E₀ - u o - χ) * ‖z‖ ^ 2 ≤ energyForm v K z := by
    set w := siteSwap e l o z with hw
    let σ : (𝔼 → κ) ≃ (𝔼 → κ) := Function.Involutive.toPerm
      (fun k ↦ Function.update k e (Equiv.swap l o (k e))) fun k ↦ by simp
    have hσe (k) : σ k e = Equiv.swap l o (k e) := Function.update_self e _ k
    have hwσ (k) : w k = z (σ k) := siteSwap_apply' e l o z k
    have hwf : (Function.support w).Finite := by
      refine (hz.preimage (f := σ) σ.injective.injOn).subset fun k hk ↦ ?_
      rw [Set.mem_preimage, Function.mem_support, ← hwσ]
      exact hk
    have hwo (k) (hk : w k ≠ 0) : k e = o := by
      rw [hwσ] at hk
      have h1 := hzl _ hk
      have h2 : Equiv.swap l o (k e) = l :=
        (hσe k).symm.trans h1
      rw [← Equiv.swap_apply_left l o, Equiv.swap_apply_eq_iff.1 h2]
    have hnorm : ‖w‖ = ‖z‖ := (siteSwap e l o).norm_map z
    have h1 : ∑' k, v k * ‖w k‖ ^ 2 = ∑' k, v k * ‖z k‖ ^ 2 := by
      rw [← σ.tsum_eq fun k ↦ v k * ‖z k‖ ^ 2]
      exact tsum_congr fun k ↦ by rw [hwσ, show v (σ k) = v k from hv k _]
    have h2 : ⟪w, K w⟫_ℂ = ⟪z, K z⟫_ℂ := by
      rw [hw, apply_siteSwap he hK, LinearIsometry.inner_map_map]
    have h3 : ∑' k, (u (k e) + v k) * ‖w k‖ ^ 2 = u o * ‖w‖ ^ 2 + ∑' k, v k * ‖w k‖ ^ 2 := by
      rw [← tsum_norm_sq, ← tsum_mul_left, ← ((summable_norm_sq w).mul_left _).tsum_add
        (summable_diag hwf v)]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : w k = 0
      · simp [hk]
      · rw [hwo k hk, add_mul]
    have h4 : (⟪w, A w⟫_ℂ).re ≤ χ * ‖w‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have := (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      nlinarith [norm_nonneg w]
    have h5 := hE w hwf
    rw [energyForm, h3, _root_.add_apply, inner_add_right, Complex.add_re, h2, h1] at h5
    rw [energyForm, ← hnorm]
    linarith
  -- the sum over the states of the site
  set F : Finset κ := hy.toFinset.image fun k ↦ k e with hF
  set D : κ → Set (𝔼 → κ) := fun l ↦ {k | k e = l} with hD
  have hyF (k) (hk : k e ∉ F) : y k = 0 := by
    by_contra h
    exact hk (Finset.mem_image_of_mem _ (hy.mem_toFinset.2 h))
  have hpt (c : ℝ) (k) : ∑ l ∈ F, c * ‖cut (D l) y k‖ ^ 2 = c * ‖y k‖ ^ 2 := by
    have h1 (l) : c * ‖cut (D l) y k‖ ^ 2 = if k e = l then c * ‖y k‖ ^ 2 else 0 := by
      split_ifs with h
      · rw [cut_apply_of_mem (show k ∈ D l from h)]
      · rw [cut_apply_of_notMem (show k ∉ D l from h)]; simp
    simp only [h1, Finset.sum_ite_eq]
    refine ite_eq_left_iff.2 fun h ↦ ?_
    rw [hyF k h]; simp
  have hsum : ∑ l ∈ F, cut (D l) y = y := lp.ext (funext fun k ↦ by
    rw [lp.coeFn_sum, Finset.sum_apply]
    have h1 (l) : cut (D l) y k = if k e = l then y k else 0 := by
      split_ifs with h
      · rw [cut_apply_of_mem (show k ∈ D l from h)]
      · rw [cut_apply_of_notMem (show k ∉ D l from h)]
    simp only [h1, Finset.sum_ite_eq]
    exact ite_eq_left_iff.2 fun h ↦ (hyF k h).symm)
  have hs (l) := finite_support_cut_of_finite hy (D l)
  have h1 : ∑ l ∈ F, ‖cut (D l) y‖ ^ 2 = ‖y‖ ^ 2 := by
    simp only [← tsum_norm_sq]
    rw [← Summable.tsum_finsetSum fun l _ ↦ summable_norm_sq _]
    exact tsum_congr fun k ↦ by simpa using hpt 1 k
  have h2 : ∑ l ∈ F, energyForm v K (cut (D l) y) = energyForm v K y := by
    simp only [energyForm, Finset.sum_add_distrib]
    congr 1
    · rw [← Summable.tsum_finsetSum fun l _ ↦ summable_diag (hs l) v]
      exact tsum_congr fun k ↦ hpt (v k) k
    · rw [← Complex.re_sum]
      congr 1
      have h3 (l) : ⟪cut (D l) y, K (cut (D l) y)⟫_ℂ = ⟪cut (D l) y, K y⟫_ℂ := by
        rw [← cut_apply_comm hK (U := D l) (fun x z h ↦ by
          rw [hD, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h e he]), ← inner_cut_left, cut_cut,
          Set.inter_self]
      simp only [h3]
      rw [← sum_inner, hsum]
  rw [← h1, ← h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ hone l _ (hs l) fun k hk ↦ ?_
  by_contra h
  exact hk (cut_apply_of_notMem (show k ∉ D l from h) y)

/-- **A state whose site `e` has energy at least `t`** has energy at least
`E₀ + t - u(o) - 2 χ`. -/
theorem le_form_of_le (he : e ∉ S) (hK : K ∈ (configNet 𝔼 κ).region S) (hA : ‖A‖ ≤ χ)
    (hv : ∀ k l, v (Function.update k e l) = v k)
    (hE : ∀ y : ConfigL2 𝔼 κ, (Function.support y).Finite →
      E₀ * ‖y‖ ^ 2 ≤ energyForm (fun k ↦ u (k e) + v k) (K + A) y)
    {y : ConfigL2 𝔼 κ} (hy : (Function.support y).Finite) {t : ℝ}
    (ht : ∀ k, y k ≠ 0 → t ≤ u (k e)) :
    (E₀ + t - u o - 2 * χ) * ‖y‖ ^ 2 ≤ energyForm (fun k ↦ u (k e) + v k) (K + A) y := by
  have h1 := le_form_rest (o := o) he hK hA hv hE hy
  have h2 : t * ‖y‖ ^ 2 + ∑' k, v k * ‖y k‖ ^ 2 ≤ ∑' k, (u (k e) + v k) * ‖y k‖ ^ 2 := by
    rw [← tsum_norm_sq, ← tsum_mul_left, ← ((summable_norm_sq y).mul_left _).tsum_add
      (summable_diag hy v)]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (((summable_norm_sq y).mul_left _).add
      (summable_diag hy v)) (summable_diag hy _)
    by_cases hk : y k = 0
    · simp [hk]
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [ht k hk]) (by positivity)
  have h4 : -(χ * ‖y‖ ^ 2) ≤ (⟪y, A y⟫_ℂ).re := by
    refine (neg_le_neg ?_).trans (abs_le.1 (Complex.abs_re_le_norm _)).1
    refine (norm_inner_le_norm _ _).trans ?_
    have := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    nlinarith [norm_nonneg y]
  rw [energyForm] at h1 ⊢
  rw [_root_.add_apply, inner_add_right, Complex.add_re]
  linarith

/-- **One step of the recursion.** Let `Ω` be an eigenvector for the lower bound `E₀`, let the
energy of the site be at least `t` on heights above `N`, and let `A` raise the height of the site by
at most one. Then `(t - u(o) - 2 χ) ‖Q_N Ω‖ ≤ χ ‖1_{f(k_e) = N} Ω‖`. -/
theorem mul_norm_cut_height_le (he : e ∉ S) (hK : K ∈ (configNet 𝔼 κ).region S) (hA : ‖A‖ ≤ χ)
    (hv : ∀ k l, v (Function.update k e l) = v k)
    (hE : ∀ y : ConfigL2 𝔼 κ, (Function.support y).Finite →
      E₀ * ‖y‖ ^ 2 ≤ energyForm (fun k ↦ u (k e) + v k) (K + A) y) {Ω : ConfigL2 𝔼 κ}
    (hΩ : ∀ k, (u (k e) + v k) * Ω k + (K + A) Ω k = E₀ * Ω k) {f : κ → ℕ} {N : ℕ} {t : ℝ}
    (ht : ∀ l, N < f l → t ≤ u l)
    (hf : ∀ ψ, cut {k : 𝔼 → κ | N < f (k e)} (A (cut {k | f (k e) < N} ψ)) = 0) :
    (t - u o - 2 * χ) * ‖cut {k : 𝔼 → κ | N < f (k e)} Ω‖ ≤
      χ * ‖cut {k : 𝔼 → κ | f (k e) = N} Ω‖ := by
  classical
  set B : Set (𝔼 → κ) := {k | N < f (k e)} with hB
  set d : (𝔼 → κ) → ℝ := fun k ↦ u (k e) + v k with hd
  set T := K + A with hT
  set z := cut B Ω with hz
  -- the diagonal energy of `z`
  have hterm (k) : d k * ‖z k‖ ^ 2 = (⟪z k, ((E₀ : ℂ) • Ω - T Ω) k⟫_ℂ).re := by
    have h1 : ((E₀ : ℂ) • Ω - T Ω) k = E₀ * Ω k - T Ω k := rfl
    have h2 : (E₀ * Ω k - T Ω k : ℂ) = d k * Ω k := by
      have := hΩ k
      rw [hd]; push_cast; linear_combination -this
    rw [h1, h2]
    by_cases hk : k ∈ B
    · rw [hz, cut_apply_of_mem hk, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · rw [hz, cut_apply_of_notMem hk]; simp
  have hdiag : HasSum (fun k ↦ d k * ‖z k‖ ^ 2) (⟪z, (E₀ : ℂ) • Ω - T Ω⟫_ℂ).re := by
    refine (Complex.hasSum_re (lp.hasSum_inner z ((E₀ : ℂ) • Ω - T Ω))).congr_fun fun k ↦ ?_
    exact hterm k
  -- the lower bound passes to `z`
  have hlow : (E₀ + t - u o - 2 * χ) * ‖z‖ ^ 2 ≤
      (⟪z, (E₀ : ℂ) • Ω - T Ω⟫_ℂ).re + (⟪z, T z⟫_ℂ).re := by
    have hc : Tendsto (fun F : Finset (𝔼 → κ) ↦ cut (F : Set (𝔼 → κ)) z) atTop (𝓝 z) :=
      tendsto_cut z
    have h1 : Tendsto (fun F : Finset (𝔼 → κ) ↦
        (E₀ + t - u o - 2 * χ) * ‖cut (F : Set (𝔼 → κ)) z‖ ^ 2) atTop
        (𝓝 ((E₀ + t - u o - 2 * χ) * ‖z‖ ^ 2)) := (hc.norm.pow 2).const_mul _
    have h2 : Tendsto (fun F : Finset (𝔼 → κ) ↦
        (⟪cut (F : Set (𝔼 → κ)) z, T (cut (F : Set (𝔼 → κ)) z)⟫_ℂ).re) atTop
        (𝓝 (⟪z, T z⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (hc.inner ((T.continuous.tendsto _).comp hc))
    refine le_of_tendsto_of_tendsto' h1 (Filter.Tendsto.add hdiag h2) fun F ↦ ?_
    have hfin : (Function.support (cut (F : Set (𝔼 → κ)) z)).Finite :=
      F.finite_toSet.subset fun k hk ↦ by_contra fun h ↦ hk (cut_apply_of_notMem h z)
    have h3 := le_form_of_le (o := o) he hK hA hv hE hfin (t := t) fun k hk ↦ by
      refine ht _ ?_
      by_contra h
      refine hk ?_
      by_cases hF : k ∈ (F : Set (𝔼 → κ))
      · rw [cut_apply_of_mem hF]; exact cut_apply_of_notMem (B := B) h Ω
      · exact cut_apply_of_notMem hF z
    refine h3.trans (le_of_eq ?_)
    rw [energyForm]
    congr 1
    rw [tsum_eq_sum (s := F) fun k hk ↦ by
      rw [cut_apply_of_notMem (fun h ↦ hk (Finset.mem_coe.1 h))]; simp]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [cut_apply_of_mem (Finset.mem_coe.2 hk)]
  -- the coupling to the smaller heights
  have hzz : ⟪z, Ω⟫_ℂ = (‖z‖ ^ 2 : ℝ) := by
    have h1 : ⟪z, Ω⟫_ℂ = ⟪z, z⟫_ℂ := by
      rw [hz, ← inner_cut_left B (cut B Ω) Ω, cut_cut, Set.inter_self]
    rw [h1, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hsplit : Ω - z = cut {k | f (k e) < N} Ω + cut {k | f (k e) = N} Ω := by
    refine lp.ext (funext fun k ↦ ?_)
    change Ω k - z k = cut {k | f (k e) < N} Ω k + cut {k | f (k e) = N} Ω k
    rcases lt_trichotomy (f (k e)) N with h | h | h
    · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | f (k e) < N} from h),
        cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | f (k e) = N} from h.ne), hz,
        cut_apply_of_notMem (show k ∉ B from h.not_gt)]
      simp
    · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | f (k e) < N} from h.not_lt),
        cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | f (k e) = N} from h), hz,
        cut_apply_of_notMem (show k ∉ B from h.not_gt)]
      simp
    · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | f (k e) < N} from h.not_gt),
        cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | f (k e) = N} from h.ne'), hz,
        cut_apply_of_mem (show k ∈ B from h)]
      simp
  have hKz : ⟪z, K (Ω - z)⟫_ℂ = 0 := by
    have h1 : Ω - z = cut Bᶜ Ω := sub_cut_apply B Ω
    rw [h1, hz, inner_cut_left, cut_apply_comm hK (U := B) (fun x y h ↦ by
      rw [hB, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h e he]), cut_cut, Set.inter_compl_self]
    have h0 : cut (∅ : Set (𝔼 → κ)) Ω = 0 :=
      lp.ext (funext fun x ↦ cut_apply_of_notMem (Set.notMem_empty x) Ω)
    rw [h0, map_zero, inner_zero_right]
  have hAz : ⟪z, A (Ω - z)⟫_ℂ = ⟪z, A (cut {k | f (k e) = N} Ω)⟫_ℂ := by
    have h1 : ⟪z, A (cut {k | f (k e) < N} Ω)⟫_ℂ = 0 := by
      have h2 : z = cut B z := by rw [hz, cut_cut, Set.inter_self]
      rw [h2, inner_cut_left, hf, inner_zero_right]
    rw [hsplit, map_add, inner_add_right, h1, zero_add]
  have hfinal : (⟪z, (E₀ : ℂ) • Ω - T Ω⟫_ℂ).re + (⟪z, T z⟫_ℂ).re =
      E₀ * ‖z‖ ^ 2 - (⟪z, A (cut {k | f (k e) = N} Ω)⟫_ℂ).re := by
    have h1 : ⟪z, T Ω⟫_ℂ = ⟪z, T z⟫_ℂ + ⟪z, A (cut {k | f (k e) = N} Ω)⟫_ℂ := by
      rw [← hAz, ← sub_eq_iff_eq_add', ← inner_sub_right, ← map_sub, hT, _root_.add_apply,
        inner_add_right, hKz, zero_add]
    rw [inner_sub_right, inner_smul_right, hzz, h1, ← Complex.ofReal_mul, Complex.sub_re,
      Complex.add_re, Complex.ofReal_re]
    ring
  have hbd : -(⟪z, A (cut {k | f (k e) = N} Ω)⟫_ℂ).re ≤
      ‖z‖ * (χ * ‖cut {k : 𝔼 → κ | f (k e) = N} Ω‖) := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [hfinal] at hlow
  have hχ : 0 ≤ χ := (norm_nonneg _).trans hA
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

end Site

/-! ### Local interactions -/

variable [Fintype P]

/-- **A local interaction with terms that raise the heights by at most one**: `T_p` is a
self-adjoint operator on the sites in `S_p` with norm at most `τ`, at most `n` terms act on a site,
and `T_p` maps a state of height below `N` at a site to one of height at most `N`. -/
structure IsLocalInteraction (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (S : P → Finset 𝔼)
    (f : κ → ℕ) (τ : ℝ) (n : ℕ) : Prop where
  /-- The term acts on the sites in `S_p`. -/
  mem : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ p, IsSelfAdjoint (T p)
  /-- The norm of a term. -/
  norm_le : ∀ p, ‖T p‖ ≤ τ
  /-- The number of the terms at a site. -/
  card_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ n
  /-- The heights are raised by at most one. -/
  raises : ∀ p e N ψ, cut {k : 𝔼 → κ | N < f (k e)} (T p (cut {k | f (k e) < N} ψ)) = 0

/-- **The height of a site in the ground state decays faster than every exponential, uniformly in
the volume.** Let `Λ` tend to infinity. For every rate `A` there is `M₀`, which depends on `Λ`, on
the bounds `u₀`, `τ` and `n`, and on `A` only, with the following property. Let
`H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)` with a local interaction
(`LGT.LocalCutoff.IsLocalInteraction`), `u_e(l) ≥ Λ (f l)` and `u_e(o) ≤ u₀` for a state `o`. If
`H Ω = E₀ Ω`, where `E₀` is a lower bound of `H`, then the part of `Ω` on heights above `M ≥ M₀` at
a site has norm at most `e^{-A M} ‖Ω‖`. -/
theorem exists_norm_cut_height_le {Λ : ℕ → ℝ} (hΛ : Tendsto Λ atTop atTop) (u₀ : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (n : ℕ) (A : ℝ) :
    ∃ M₀ : ℕ, ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
      {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, IsLocalInteraction T S f τ n →
      (∀ e l, Λ (f l) ≤ u e l) → (∀ e, u e o ≤ u₀) →
      (∀ y : ConfigL2 𝔼 κ, (Function.support y).Finite →
        E₀ * ‖y‖ ^ 2 ≤ energyForm (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) y) →
      (∀ k, ((∑ e, u e (k e) : ℝ) : ℂ) * Ω k + (∑ p, T p) Ω k = E₀ * Ω k) →
      ∀ (e : 𝔼) (M : ℕ), M₀ ≤ M →
        ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ≤ Real.exp (-(A * M)) * ‖Ω‖ := by
  set χ : ℝ := n * τ with hχ
  have hχ0 : 0 ≤ χ := by positivity
  set q : ℝ := Real.exp (2 * |A|) with hq
  have hq0 : 0 < q := Real.exp_pos _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hΛ.eventually_ge_atTop (u₀ + 2 * χ + χ * q + 1))
  refine ⟨2 * N₀, fun {𝔼 κ P _ _ _ T S f u o Ω E₀} hT hu ho hE hΩ e M hM ↦ ?_⟩
  classical
  -- the split at the site
  set K := ∑ p with e ∉ S p, T p with hK
  set B := ∑ p with e ∈ S p, T p with hB
  have hKB : ∑ p, T p = K + B := by
    rw [hK, hB, add_comm, Finset.sum_filter_add_sum_filter_not]
  have hKm : K ∈ (configNet 𝔼 κ).region (Finset.univ.erase e) :=
    Subalgebra.sum_mem _ fun p hp ↦ (configNet 𝔼 κ).mono (fun x hx ↦
      Finset.mem_erase.2 ⟨fun h : x = e ↦ (Finset.mem_filter.1 hp).2 (h ▸ hx),
        Finset.mem_univ x⟩) (hT.mem p)
  have hBn : ‖B‖ ≤ χ := by
    refine (norm_sum_le_of_le _ fun p _ ↦ hT.norm_le p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT.card_le e) hτ
  set v : (𝔼 → κ) → ℝ := fun k ↦ ∑ e' ∈ Finset.univ.erase e, u e' (k e') with hv
  have hd : (fun k : 𝔼 → κ ↦ ∑ e, u e (k e)) = fun k ↦ u e (k e) + v k :=
    funext fun k ↦ (Finset.add_sum_erase _ (fun e' ↦ u e' (k e')) (Finset.mem_univ e)).symm
  have hv' (k l) : v (Function.update k e l) = v k :=
    Finset.sum_congr rfl fun e' he' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [hd, hKB] at hE
  have hΩ' (k) : (u e (k e) + v k) * Ω k + (K + B) Ω k = E₀ * Ω k := by
    have h1 := hΩ k
    rw [hKB, congrFun hd k] at h1
    exact_mod_cast h1
  have hraise (N) (ψ) : cut {k : 𝔼 → κ | N < f (k e)} (B (cut {k | f (k e) < N} ψ)) = 0 := by
    rw [hB, _root_.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ hT.raises p e N ψ
  -- one step
  have hstep (N : ℕ) (hN : N₀ ≤ N) : q * ‖cut {k : 𝔼 → κ | N < f (k e)} Ω‖ ≤
      ‖cut {k : 𝔼 → κ | f (k e) = N} Ω‖ := by
    have h1 := mul_norm_cut_height_le (o := o) (Finset.notMem_erase e _) hKm hBn hv' hE hΩ'
      (N := N) (t := u₀ + 2 * χ + χ * q + 1)
      (fun l hl ↦ (hN₀ _ (hN.trans hl.le)).trans (hu e l)) (hraise N)
    have h2 := ho e
    have h3 := norm_nonneg (cut {k : 𝔼 → κ | N < f (k e)} Ω)
    have h4 : (χ * q + 1) * ‖cut {k : 𝔼 → κ | N < f (k e)} Ω‖ ≤
        χ * ‖cut {k : 𝔼 → κ | f (k e) = N} Ω‖ :=
      (mul_le_mul_of_nonneg_right (by linarith) h3).trans h1
    rcases hχ0.eq_or_lt with h0 | h0
    · rw [← h0] at h4
      have h5 : ‖cut {k : 𝔼 → κ | N < f (k e)} Ω‖ = 0 := by linarith
      rw [h5, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h0
      linarith
  have hdec (j : ℕ) : q ^ j * ‖cut {k : 𝔼 → κ | N₀ + j < f (k e)} Ω‖ ≤ ‖Ω‖ := by
    induction j with
    | zero => simpa using norm_cut_apply_le _ Ω
    | succ j ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hstep _ (by omega)).trans
        (norm_cut_le_of_subset (fun k hk ↦ ?_) Ω)) (by positivity)
      have hk' : f (k e) = N₀ + (j + 1) := hk
      change N₀ + j < f (k e)
      omega
  have h1 := hdec (M - N₀)
  rw [Nat.add_sub_cancel' (by omega)] at h1
  have h2 : Real.exp (A * M) ≤ q ^ (M - N₀) := by
    rw [hq, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h3 : (M : ℝ) ≤ 2 * ((M - N₀ : ℕ) : ℝ) := by
      have : M ≤ 2 * (M - N₀) := by omega
      exact_mod_cast this
    have h4 := le_abs_self A
    have h5 := abs_nonneg A
    have h6 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    nlinarith
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1

/-- **The height of a site in a gapped ground state decays faster than every exponential, uniformly
in the volume.** This is `LGT.LocalCutoff.exists_norm_cut_height_le` for a normalized ground state
with a gap `Δ ≥ 0`, whose energy is a lower bound of the energy of all states. The constant `M₀`
does not depend on `Δ`. -/
theorem exists_norm_cut_height_le_of_gap {Λ : ℕ → ℝ} (hΛ : Tendsto Λ atTop atTop) (u₀ : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (n : ℕ) (A : ℝ) :
    ∃ M₀ : ℕ, ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
      {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ Δ : ℝ}, IsLocalInteraction T S f τ n →
      (∀ e l, Λ (f l) ≤ u e l) → (∀ e, u e o ≤ u₀) → 0 ≤ Δ →
      IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ (e : 𝔼) (M : ℕ), M₀ ≤ M →
        ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ≤ Real.exp (-(A * M)) := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_height_le hΛ u₀ hτ n A
  refine ⟨M₀, fun {𝔼 κ P _ _ _ T S f u o Ω E₀ Δ} hT hu ho hΔ hΩ e M hM ↦ ?_⟩
  have h1 := hM₀ hT hu ho (fun y hy ↦ hΩ.mul_norm_sq_le_energy
    (isSelfAdjoint_sum _ fun p _ ↦ hT.isSelfAdjoint p) hΔ hy) hΩ.eigen e M hM
  rwa [hΩ.norm_eq_one, mul_one] at h1

end LocalCutoff

end LGT

end
