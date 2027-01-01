/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.HeightGrowth

/-!
# The growth of the heights with a penalty term

Let `H = d + ∑_p T_p` be as in `LGTLean/Reduction/HeightGrowth.lean`, and let `h` be a bounded
self-adjoint operator that acts on the sites `Z` and is constant on the configurations with a large
height in `Z`: it commutes with the projection `Q` onto the configurations with heights at most `M₀`
at all sites of `Z`, and `h (1 - Q) = c (1 - Q)` with a real `c`. An example is the penalty of
`LGTLean/Net/CutPenalty.lean`. Although `h` may change the heights by up to `M₀`,

`‖e^{s f_e} e^{-it(H + h)} ψ‖ ≤ e^{(2 n τ sinh(s) + e^{s M₀} ‖h‖) |t|} ‖e^{s f_e} ψ‖`

(`LGT.LocalCutoff.norm_exp_height_propagator_add_le`, with `min(f_e, K)` in place of `f_e`).

*Proof.* On the range of `1 - Q` the term `h` is a number and does not contribute. On the range of
`Q` the weight is between `1` and `e^{s M₀}`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.UniformTrotter LGT.Propagator
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {τ : ℝ} {n : ℕ}
  {h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Z : Finset 𝔼} {M₀ : ℕ} {c : ℝ}

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- The commutator of the penalty with the weight. -/
theorem abs_im_inner_heightWeight_penalty_le (hs' : IsSelfAdjoint h)
    (h0 : ∀ {x y : 𝔼 → κ}, (∃ e ∉ Z, x e ≠ y e) → h (ketL2 y) x = 0)
    (hQ : ∀ ψ, cut {k : 𝔼 → κ | ∀ e ∈ Z, f (k e) ≤ M₀} (h ψ) =
      h (cut {k | ∀ e ∈ Z, f (k e) ≤ M₀} ψ))
    (hc : ∀ ψ, h (cut {k : 𝔼 → κ | ∀ e ∈ Z, f (k e) ≤ M₀}ᶜ ψ) =
      (c : ℂ) • cut {k | ∀ e ∈ Z, f (k e) ≤ M₀}ᶜ ψ) (e : 𝔼) {s : ℝ} (hs : 0 < s) (K : ℕ)
    (u : ConfigL2 𝔼 κ) :
    |(⟪mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) u,
      mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) (h u)⟫_ℂ).im| ≤
      Real.exp (s * M₀) * ‖h‖ *
        ‖mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) u‖ ^ 2 := by
  classical
  set A := mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) with hA
  set B : Set (𝔼 → κ) := {k | ∀ e ∈ Z, f (k e) ≤ M₀} with hB
  have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_mulOp _ _ _)) x y
  have hAx : ∀ (x : ConfigL2 𝔼 κ) k, A x k = (heightWeight f e s K k : ℂ) * x k := fun _ _ ↦ rfl
  have hw1 : ∀ k, 1 ≤ heightWeight f e s K k := fun k ↦
    Real.one_le_exp (mul_nonneg hs.le (Nat.cast_nonneg _))
  have hAcut : ∀ (D : Set (𝔼 → κ)) x, A (cut D x) = cut D (A x) := fun D x ↦
    lp.ext (funext fun k ↦ by
      by_cases hk : k ∈ D
      · rw [hAx, cut_apply_of_mem hk, cut_apply_of_mem hk, hAx]
      · rw [hAx, cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero])
  by_cases he : e ∈ Z
  · -- the two parts of `u`
    set v := cut B u with hv
    set w := cut Bᶜ u with hw
    have hu : u = v + w := by rw [hv, hw, ← sub_cut_apply, add_sub_cancel]
    have hvw : ∀ x y, ⟪cut B x, cut Bᶜ y⟫_ℂ = 0 := fun x y ↦ by
      rw [inner_cut_left, cut_cut, Set.inter_compl_self,
        show cut (∅ : Set (𝔼 → κ)) y = 0 from
          lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) y), inner_zero_right]
    have hwv : ∀ x y, ⟪cut Bᶜ x, cut B y⟫_ℂ = 0 := fun x y ↦ by
      rw [← inner_conj_symm, hvw, map_zero]
    have h1 : ⟪A u, A (h u)⟫_ℂ = ⟪A v, A (h v)⟫_ℂ + (c : ℂ) * ((‖A w‖ ^ 2 : ℝ) : ℂ) := by
      have e1 : A (h v) = cut B (A (h u)) := by rw [hv, ← hQ, hAcut]
      have e2 : h w = (c : ℂ) • w := hc u
      have e3 : A (h u) = A (h v) + (c : ℂ) • A w := by
        rw [hu, map_add, e2, map_add, map_smul]
      rw [e3]
      nth_rw 1 [hu]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K]
      have e4 : ⟪A v, A w⟫_ℂ = 0 := by rw [hv, hw, hAcut, hAcut, hvw]
      have e5 : ⟪A w, A (h v)⟫_ℂ = 0 := by rw [e1, hw, hAcut, hwv]
      rw [e4, e5]
      push_cast
      simp
    have h2 : (⟪A u, A (h u)⟫_ℂ).im = (⟪A v, A (h v)⟫_ℂ).im := by
      rw [h1, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero]
    -- the weight on the range of `Q`
    have h3 : ‖A (A v)‖ ≤ Real.exp (s * M₀) * ‖A v‖ :=
      norm_le_mul_of_forall_norm_le (Real.exp_pos _).le fun k ↦ by
        by_cases hk : k ∈ B
        · rw [hAx, norm_mul, Complex.norm_real, heightWeight, Real.norm_eq_abs, Real.abs_exp]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hs.le
          exact_mod_cast (min_le_left _ _).trans (hk e he)
        · rw [hv, hAcut, hAcut, cut_apply_of_notMem hk, norm_zero]
          positivity
    have h4 : ‖v‖ ≤ 1 * ‖A v‖ := norm_le_mul_of_forall_norm_le zero_le_one fun k ↦ by
      rw [one_mul, hAx, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (zero_le_one.trans (hw1 k))]
      exact le_mul_of_one_le_left (norm_nonneg _) (hw1 k)
    have h5 : ‖A v‖ ≤ ‖A u‖ := by
      rw [hv, hAcut]
      exact norm_cut_apply_le _ _
    rw [h2, ← hAs]
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖A (A v)‖ * ‖h v‖ ≤ (Real.exp (s * M₀) * ‖A v‖) * (‖h‖ * (1 * ‖A v‖)) :=
          mul_le_mul h3 ((h.le_opNorm v).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = Real.exp (s * M₀) * ‖h‖ * ‖A v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · -- the penalty commutes with the weight
    have h1 : A (h u) = h (A u) := by
      have h2 : ∀ x y, h (ketL2 y) x ≠ 0 → heightWeight f e s K x = heightWeight f e s K y :=
        fun x y hxy ↦ by
          rw [heightWeight, heightWeight, by_contra fun hne ↦ hxy (h0 ⟨e, he, hne⟩)]
      have key : A ∘L h = h ∘L A := ext_ketL2 fun y ↦ by
        have h3 : A (ketL2 y) = (heightWeight f e s K y : ℂ) • ketL2 y :=
          lp.ext (funext fun z ↦ by
            rw [hAx, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
            by_cases hz : z = y
            · rw [hz]
            · rw [ite_eq_right hz, mul_zero, mul_zero])
        change A (h (ketL2 y)) = h (A (ketL2 y))
        rw [h3, map_smul]
        refine lp.ext (funext fun x ↦ ?_)
        rw [hAx, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hxy : h (ketL2 y) x = 0
        · rw [hxy, mul_zero, mul_zero]
        · rw [h2 x y hxy]
      exact DFunLike.congr_fun key u
    have h2 : (⟪A u, h (A u)⟫_ℂ).im = 0 :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hs').im_inner_self_apply _
    rw [h1, h2, abs_zero]
    positivity

/-- **The evolution with a penalty raises the heights slowly.** Let `H = d + ∑_p T_p` be as in
`LGT.LocalCutoff.norm_exp_height_propagator_le`, and let `h` be bounded and self-adjoint, leave the
sites outside of `Z` unchanged, commute with the projection `Q` onto the configurations with heights
at most `M₀` in `Z`, and equal the number `c` on the range of `1 - Q`. Then for `s > 0`, every site
`e` and every `K`, with the weight `G = e^{s min(f_e, K)}`,

`‖G e^{-it(H + h)} ψ‖ ≤ e^{(2 n τ sinh(s) + e^{s M₀} ‖h‖) |t|} ‖G ψ‖`. -/
theorem norm_exp_height_propagator_add_le {d : (𝔼 → κ) → ℝ} (hT : IsHeightInteraction T S f τ n)
    (hτ : 0 ≤ τ) (hs' : IsSelfAdjoint h)
    (h0 : ∀ {x y : 𝔼 → κ}, (∃ e ∉ Z, x e ≠ y e) → h (ketL2 y) x = 0)
    (hQ : ∀ ψ, cut {k : 𝔼 → κ | ∀ e ∈ Z, f (k e) ≤ M₀} (h ψ) =
      h (cut {k | ∀ e ∈ Z, f (k e) ≤ M₀} ψ))
    (hc : ∀ ψ, h (cut {k : 𝔼 → κ | ∀ e ∈ Z, f (k e) ≤ M₀}ᶜ ψ) =
      (c : ℂ) • cut {k | ∀ e ∈ Z, f (k e) ≤ M₀}ᶜ ψ)
    (hTs : IsSelfAdjoint (∑ p, T p + h)) (e : 𝔼) {s : ℝ} (hs : 0 < s) (K : ℕ)
    (ψ : ConfigL2 𝔼 κ) (t : ℝ) :
    ‖mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) (propagator d hTs t ψ)‖ ≤
      Real.exp ((2 * n * τ * Real.sinh s + Real.exp (s * M₀) * ‖h‖) * |t|) *
        ‖mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) ψ‖ := by
  refine norm_mulOp_propagator_le hTs _ (fun u ↦ ?_) ψ t
  rw [add_apply, map_add, inner_add_right, Complex.add_im, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_im_inner_heightWeight_le hT hτ e hs K u)
    (abs_im_inner_heightWeight_penalty_le hs' h0 hQ hc e hs K u))

end LocalCutoff

end LGT

end
