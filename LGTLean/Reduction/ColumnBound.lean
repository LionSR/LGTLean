/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalTruncation

/-!
# Weighted column bounds of operators

Let the configurations have labels, for example the values of some energies, and let `p_l` be the
restriction to the label `l`. An operator `V` has the column bound `w` with the weight `g`
(`LGT.HasColumn`) if `∑_{l'} g(l') ‖p_{l'} V p_l‖ ≤ w(l)` for every `l`. The bounds compose
(`LGT.HasColumn.mul`): the bound of the first operator is the weight for the second. There may be
infinitely many labels.

* `LGT.HasColumn.norm_inner_le`: the test of Schur for the blocks of the labels, a bound of the
  matrix elements `⟨φ, V ψ⟩` of a self-adjoint `V` by its columns.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT.FluxTail Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

variable {X L : Type*} {ℓ : X → L} {g w w' : L → ℝ} {V W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The restriction to the configurations with the label `l`. -/
def labelCut (ℓ : X → L) (l : L) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := cut {x | ℓ x = l}

theorem labelCut_apply [DecidableEq L] (l : L) (ψ : ℓ²(X, ℂ)) (x : X) :
    labelCut ℓ l ψ x = if ℓ x = l then ψ x else 0 := by
  by_cases h : ℓ x = l
  · rw [ite_eq_left h]
    exact cut_apply_of_mem (B := {x | ℓ x = l}) h ψ
  · rw [ite_eq_right h]
    exact cut_apply_of_notMem (B := {x | ℓ x = l}) h ψ

theorem norm_labelCut_le (l : L) : ‖labelCut ℓ l‖ ≤ 1 := norm_cut_le_one _

theorem labelCut_mul_self (l : L) : labelCut ℓ l * labelCut ℓ l = labelCut ℓ l := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut ℓ l (labelCut ℓ l ψ) x = _
  simp only [labelCut_apply]
  split_ifs <;> rfl

/-- **A weighted column bound**: `∑_{l'} g(l') ‖p_{l'} V p_l‖ ≤ w(l)`. -/
def HasColumn (ℓ : X → L) (g : L → ℝ) (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (w : L → ℝ) : Prop :=
  ∀ (l : L) (F : Finset L), ∑ l' ∈ F, g l' * ‖labelCut ℓ l' * V * labelCut ℓ l‖ ≤ w l

namespace HasColumn

theorem mono (h : HasColumn ℓ g V w) (hw : ∀ l, w l ≤ w' l) : HasColumn ℓ g V w' :=
  fun l F ↦ (h l F).trans (hw l)

theorem nonneg (h : HasColumn ℓ g V w) (l : L) : 0 ≤ w l := by simpa using h l ∅

theorem add (h : HasColumn ℓ g V w) (h' : HasColumn ℓ g W w') (hg : ∀ l, 0 ≤ g l) :
    HasColumn ℓ g (V + W) fun l ↦ w l + w' l := fun l F ↦ by
  refine le_trans ?_ (add_le_add (h l F) (h' l F))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l' _ ↦ ?_
  rw [mul_add, add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hg l')

theorem smul (h : HasColumn ℓ g V w) (c : ℂ) : HasColumn ℓ g (c • V) fun l ↦ ‖c‖ * w l :=
  fun l F ↦ by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h l F) (norm_nonneg c))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, norm_smul]
  ring

/-- **The column bounds compose.** The bound of `V` is the weight of the final labels of `W`. -/
theorem mul (hV : HasColumn ℓ g V w) (hW : HasColumn ℓ w W w') (hg : ∀ l, 0 ≤ g l) {c : ℝ}
    (hc : 0 < c) (hcw : ∀ l, c ≤ w l) : HasColumn ℓ g (V * W) w' := by
  classical
  intro l F
  -- the parts of `W p_l` are summable in norm
  have hsum : Summable fun l' ↦ labelCut ℓ l' * W * labelCut ℓ l := by
    refine Summable.of_norm (summable_of_sum_le (c := w' l / c) (fun _ ↦ norm_nonneg _) fun G ↦ ?_)
    rw [le_div_iff₀ hc, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun l' _ ↦ ?_) (hW l G)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcw l') (norm_nonneg _)
  have htsum : ∑' l', labelCut ℓ l' * W * labelCut ℓ l = W * labelCut ℓ l := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    have h1 : HasSum (fun l' ↦ (labelCut ℓ l' * W * labelCut ℓ l) ψ x)
        ((∑' l', labelCut ℓ l' * W * labelCut ℓ l) ψ x) :=
      (hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ ℓ²(X, ℂ) ψ)).mapL
        (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
    refine h1.unique ?_
    have h2 : ∀ l', (labelCut ℓ l' * W * labelCut ℓ l) ψ x =
        if l' = ℓ x then (W * labelCut ℓ l) ψ x else 0 := fun l' ↦ by
      change labelCut ℓ l' (W (labelCut ℓ l ψ)) x = _
      rw [labelCut_apply]
      by_cases h : ℓ x = l'
      · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp only [h2]
    exact hasSum_ite_eq (ℓ x) _
  -- the finite sums
  have key : ∀ G : Finset L, ∑ l' ∈ F, g l' *
      ‖labelCut ℓ l' * V * ∑ k ∈ G, labelCut ℓ k * W * labelCut ℓ l‖ ≤ w' l := fun G ↦ by
    have h1 : ∀ l' ∈ F, g l' * ‖labelCut ℓ l' * V * ∑ k ∈ G, labelCut ℓ k * W * labelCut ℓ l‖ ≤
        ∑ k ∈ G, g l' * ‖labelCut ℓ l' * V * labelCut ℓ k‖ * ‖labelCut ℓ k * W * labelCut ℓ l‖ := by
      intro l' _
      simp only [mul_assoc (g l')]
      rw [← Finset.mul_sum, Finset.mul_sum (a := labelCut ℓ l' * V)]
      refine mul_le_mul_of_nonneg_left ?_ (hg l')
      refine (norm_sum_le G _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have h2 : labelCut ℓ l' * V * (labelCut ℓ k * W * labelCut ℓ l) =
          labelCut ℓ l' * V * labelCut ℓ k * (labelCut ℓ k * W * labelCut ℓ l) := by
        conv_lhs => rw [← labelCut_mul_self k]
        simp only [mul_assoc]
      rw [h2]
      exact norm_mul_le _ _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hW l G)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hV k F) (norm_nonneg _)
  have hlim : Tendsto (fun G : Finset L ↦ ∑ l' ∈ F, g l' *
      ‖labelCut ℓ l' * V * ∑ k ∈ G, labelCut ℓ k * W * labelCut ℓ l‖) atTop
      (𝓝 (∑ l' ∈ F, g l' * ‖labelCut ℓ l' * V * (W * labelCut ℓ l)‖)) := by
    rw [← htsum]
    exact tendsto_finsetSum _ fun l' _ ↦
      ((Tendsto.const_mul (labelCut ℓ l' * V) hsum.hasSum).norm.const_mul (g l'))
  refine le_trans (le_of_eq ?_) (le_of_tendsto' hlim key)
  simp only [mul_assoc]

/-- **A finer labelling**: `V` changes the labels `ℓ₁ = f ∘ ℓ₂` only, that is, the final fine label
is determined by the final coarse label and the initial fine one. -/
theorem refine {L₂ : Type*} {ℓ₂ : X → L₂} {f : L₂ → L} (h : HasColumn (f ∘ ℓ₂) g V w)
    (hg : ∀ l, 0 ≤ g l)
    (hV : ∀ l k k', f k = f k' → labelCut ℓ₂ k * V * labelCut ℓ₂ l ≠ 0 →
      labelCut ℓ₂ k' * V * labelCut ℓ₂ l ≠ 0 → k = k') :
    HasColumn ℓ₂ (g ∘ f) V (w ∘ f) := by
  classical
  intro l F
  have hle : ∀ k, ‖labelCut ℓ₂ k * V * labelCut ℓ₂ l‖ ≤
      ‖labelCut (f ∘ ℓ₂) (f k) * V * labelCut (f ∘ ℓ₂) (f l)‖ := fun k ↦ by
    have h1 : ∀ k, labelCut ℓ₂ k * labelCut (f ∘ ℓ₂) (f k) = labelCut ℓ₂ k ∧
        labelCut (f ∘ ℓ₂) (f k) * labelCut ℓ₂ k = labelCut ℓ₂ k := fun k ↦ by
      constructor <;> refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
      · change labelCut ℓ₂ k (labelCut (f ∘ ℓ₂) (f k) ψ) x = _
        simp only [labelCut_apply, Function.comp]
        by_cases hx : ℓ₂ x = k <;> simp [hx]
      · change labelCut (f ∘ ℓ₂) (f k) (labelCut ℓ₂ k ψ) x = _
        simp only [labelCut_apply, Function.comp]
        by_cases hx : ℓ₂ x = k <;> simp [hx]
    have h2 : labelCut ℓ₂ k * V * labelCut ℓ₂ l = labelCut ℓ₂ k *
        (labelCut (f ∘ ℓ₂) (f k) * V * labelCut (f ∘ ℓ₂) (f l)) * labelCut ℓ₂ l := by
      conv_lhs => rw [← (h1 k).1, ← (h1 l).2]
      simp only [mul_assoc]
    rw [h2]
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_labelCut_le _)
      (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_labelCut_le _)
  let F' : Finset L₂ := F.filter fun k : L₂ ↦ labelCut ℓ₂ k * V * labelCut ℓ₂ l ≠ 0
  have hinj : Set.InjOn f F' := fun k hk k' hk' hf ↦
    hV l k k' hf (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hk').2
  calc ∑ k ∈ F, (g ∘ f) k * ‖labelCut ℓ₂ k * V * labelCut ℓ₂ l‖
      = ∑ k ∈ F', (g ∘ f) k * ‖labelCut ℓ₂ k * V * labelCut ℓ₂ l‖ := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' ↦ ?_).symm
        have h0 : labelCut ℓ₂ k * V * labelCut ℓ₂ l = 0 :=
          by_contra fun h0 ↦ hk' (Finset.mem_filter.2 ⟨hk, h0⟩)
        rw [h0, norm_zero, mul_zero]
    _ ≤ ∑ k ∈ F', g (f k) * ‖labelCut (f ∘ ℓ₂) (f k) * V * labelCut (f ∘ ℓ₂) (f l)‖ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hg _)
    _ = ∑ j ∈ F'.image f, g j * ‖labelCut (f ∘ ℓ₂) j * V * labelCut (f ∘ ℓ₂) (f l)‖ :=
        (Finset.sum_image (f := fun j ↦
          g j * ‖labelCut (f ∘ ℓ₂) j * V * labelCut (f ∘ ℓ₂) (f l)‖) hinj).symm
    _ ≤ w (f l) := h (f l) _

end HasColumn

/-! ### Matrix elements -/

section Bilinear

variable {X L : Type*} {ℓ : X → L} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {g : L → ℝ}

/-- A finitely supported vector is the sum of its parts with the labels that occur. -/
theorem sum_labelCut_cut [DecidableEq L] (ψ : ℓ²(X, ℂ)) (S : Finset X) {F : Finset L}
    (hF : S.image ℓ ⊆ F) :
    ∑ k ∈ F, labelCut ℓ k (cut (S : Set X) ψ) = cut (S : Set X) ψ := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [labelCut_apply]
  rw [Finset.sum_ite_eq]
  by_cases hx : x ∈ (S : Set X)
  · rw [ite_eq_left (hF (Finset.mem_image_of_mem _ hx))]
  · rw [cut_apply_of_notMem hx, ite_self]

/-- The weighted sum of the squares of the parts. -/
theorem sum_mul_norm_sq_labelCut_cut [DecidableEq L] (ψ : ℓ²(X, ℂ)) (S : Finset X) (g : L → ℝ) :
    ∑ l ∈ S.image ℓ, g l * ‖labelCut ℓ l (cut (S : Set X) ψ)‖ ^ 2 =
      ∑ x ∈ S, g (ℓ x) * ‖ψ x‖ ^ 2 := by
  classical
  have h5 : ∀ l, ‖labelCut ℓ l (cut (S : Set X) ψ)‖ ^ 2 =
      ∑ x ∈ S with ℓ x = l, ‖ψ x‖ ^ 2 := fun l ↦ by
    rw [← tsum_norm_sq, tsum_eq_sum (s := S.filter fun x ↦ ℓ x = l)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      rw [labelCut_apply, ite_eq_left hx2, cut_apply_of_mem (Finset.mem_coe.2 hx1)]
    · intro x hx
      rw [labelCut_apply]
      split_ifs with hx2
      · rw [cut_apply_of_notMem fun hx1 ↦ hx (Finset.mem_filter.2
          ⟨Finset.mem_coe.1 hx1, hx2⟩), norm_zero, zero_pow two_ne_zero]
      · rw [norm_zero, zero_pow two_ne_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image ℓ)
    (fun x hx ↦ Finset.mem_image_of_mem ℓ hx)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [h5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.1 hx).2]

/-- **The matrix elements of a self-adjoint operator with bounded columns**, the test of Schur for
the blocks of the labels. If `∑_{l'} ‖p_{l'} V p_l‖ ≤ g(l)` for all labels `l`, then
`|⟨φ, V ψ⟩| ≤ (∑_x g(ℓ x) |φ(x)|² + ∑_x g(ℓ x) |ψ(x)|²) / 2`. -/
theorem HasColumn.norm_inner_le (hV : IsSelfAdjoint V) (hv : HasColumn ℓ 1 V g)
    {φ ψ : ℓ²(X, ℂ)} (hφ : Summable fun x ↦ g (ℓ x) * ‖φ x‖ ^ 2)
    (hψ : Summable fun x ↦ g (ℓ x) * ‖ψ x‖ ^ 2) :
    ‖⟪φ, V ψ⟫_ℂ‖ ≤ (∑' x, g (ℓ x) * ‖φ x‖ ^ 2 + ∑' x, g (ℓ x) * ‖ψ x‖ ^ 2) / 2 := by
  classical
  have hstar : ∀ k, star (labelCut ℓ k) = labelCut ℓ k := fun k ↦ (isSelfAdjoint_cut _).star_eq
  have hself : ∀ k (a b : ℓ²(X, ℂ)), ⟪labelCut ℓ k a, b⟫_ℂ = ⟪a, labelCut ℓ k b⟫_ℂ :=
    fun k a b ↦ (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (hstar k : IsSelfAdjoint (labelCut ℓ k))) a b
  have hidem : ∀ k (a : ℓ²(X, ℂ)), labelCut ℓ k (labelCut ℓ k a) = labelCut ℓ k a :=
    fun k a ↦ DFunLike.congr_fun (labelCut_mul_self k) a
  let m : L → L → ℝ := fun k l ↦ ‖labelCut ℓ k * V * labelCut ℓ l‖
  have hmsymm : ∀ k l, m k l = m l k := fun k l ↦ by
    have h1 : star (labelCut ℓ k * V * labelCut ℓ l) = labelCut ℓ l * V * labelCut ℓ k := by
      rw [star_mul, star_mul, hstar, hstar, hV.star_eq, mul_assoc]
    change ‖_‖ = ‖_‖
    rw [← h1, norm_star]
  have hcol : ∀ l (F : Finset L), ∑ k ∈ F, m k l ≤ g l := fun l F ↦ by simpa using hv l F
  have hg : ∀ l, 0 ≤ g l := hv.nonneg
  -- finite sets of configurations
  have key : ∀ S : Finset X, ‖⟪cut (S : Set X) φ, V (cut (S : Set X) ψ)⟫_ℂ‖ ≤
      (∑' x, g (ℓ x) * ‖φ x‖ ^ 2 + ∑' x, g (ℓ x) * ‖ψ x‖ ^ 2) / 2 := fun S ↦ by
    set F := S.image ℓ with hF
    let n : ℓ²(X, ℂ) → L → ℝ := fun χ k ↦ ‖labelCut ℓ k (cut (S : Set X) χ)‖
    have h1 : ⟪cut (S : Set X) φ, V (cut (S : Set X) ψ)⟫_ℂ = ∑ k ∈ F, ∑ l ∈ F,
        ⟪labelCut ℓ k (cut (S : Set X) φ),
          (labelCut ℓ k * V * labelCut ℓ l) (labelCut ℓ l (cut (S : Set X) ψ))⟫_ℂ := by
      conv_lhs => rw [← sum_labelCut_cut (ℓ := ℓ) φ S subset_rfl,
        ← sum_labelCut_cut (ℓ := ℓ) ψ S subset_rfl, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change _ = ⟪labelCut ℓ k _, labelCut ℓ k (V (labelCut ℓ l (labelCut ℓ l _)))⟫_ℂ
      rw [hidem, ← hself, hidem]
    have h2 : ‖⟪cut (S : Set X) φ, V (cut (S : Set X) ψ)⟫_ℂ‖ ≤
        ∑ k ∈ F, ∑ l ∈ F, (m k l * n ψ l ^ 2 / 2 + m l k * n φ k ^ 2 / 2) := by
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ ↦ (norm_inner_le_norm _ _).trans ?_))
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _)).trans ?_
      change n φ k * (m k l * n ψ l) ≤ _
      rw [hmsymm l k]
      have h5 : 0 ≤ m k l := norm_nonneg _
      nlinarith [mul_nonneg h5 (sq_nonneg (n φ k - n ψ l))]
    have h3 : ∀ χ, ∑ l ∈ F, ∑ k ∈ F, m k l * n χ l ^ 2 / 2 ≤
        (∑ x ∈ S, g (ℓ x) * ‖χ x‖ ^ 2) / 2 := fun χ ↦ by
      rw [← sum_mul_norm_sq_labelCut_cut χ S g, Finset.sum_div]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [← Finset.sum_div, ← Finset.sum_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hcol l F) (sq_nonneg _))
        zero_le_two
    simp only [Finset.sum_add_distrib] at h2
    rw [Finset.sum_comm (f := fun k l ↦ m k l * n ψ l ^ 2 / 2)] at h2
    have h4 := hφ.sum_le_tsum S fun x _ ↦ mul_nonneg (hg _) (sq_nonneg _)
    have h5 := hψ.sum_le_tsum S fun x _ ↦ mul_nonneg (hg _) (sq_nonneg _)
    linarith [h3 φ, h3 ψ]
  exact le_of_tendsto' ((tendsto_cut φ).inner
    ((V.continuous.tendsto _).comp (tendsto_cut ψ))).norm key

end Bilinear

end LGT

end
