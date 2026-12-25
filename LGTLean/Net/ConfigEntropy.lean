/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchmidtEntropy
import LGTLean.Net.SiteProducts
import QICLean.ManyBody.Sites.RegionState

/-!
# The entropy of a set of sites with infinitely many states

Let `Ω` be a square-summable function of the configurations `𝔼 → κ` of a finite set `𝔼` of sites,
each with the set `κ` of states, finite or not. `ManyBody.configEntropy Ω A` is the entropy of the
sites in `A`, a number in `[0, ∞]`: the entropy `LGT.SiteEntropy.entanglementEntropy` of the
coefficients of `Ω`, with the configurations of `A` as rows and those of the other sites as columns.

It is compared with the entropies for finitely many states at every site, in the sets `s e`:

* the entropy of the normalized restriction of `Ω` is at most four times that of `Ω`, if the norm
  of the restriction is at least `1/2` (`ManyBody.regionEntropy_le_four_mul`);
* a bound for unit vectors on larger and larger boxes that converge to `Ω` holds for `Ω`
  (`ManyBody.configEntropy_le_of_approx`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix LGT.SiteEntropy
open scoped lp ENNReal

noncomputable section

namespace ManyBody

/-! ### Finitely many states -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The coefficients of a vector, with the configurations of `B` as rows and those of the other
sites as columns. -/
def cutCoeffs (B : Finset V) (χ : EuclideanSpace ℂ (Config X)) :
    Matrix (RegionConfig X B) (ComplConfig X B) ℂ :=
  .of fun a c ↦ χ ((cutEquiv X B).symm (a, c))

omit [∀ v, DecidableEq (X v)] in
theorem regionState_eq_cutCoeffs (B : Finset V) (χ : EuclideanSpace ℂ (Config X)) :
    regionState χ B = cutCoeffs B χ * (cutCoeffs B χ)ᴴ := by
  ext a a'
  rw [regionState, regionMatrix_apply, Matrix.mul_apply]
  rfl

/-- The weighted entropy of a vector is its weight times the entropy of the normalized vector. -/
theorem sq_mul_regionEntropy_normalize (B : Finset V) {χ : EuclideanSpace ℂ (Config X)}
    (hχ : χ ≠ 0) :
    ‖χ‖ ^ 2 * regionEntropy ((‖χ‖ : ℂ)⁻¹ • χ) B = weightedEntropy (cutCoeffs B χ) := by
  set χ' := (‖χ‖ : ℂ)⁻¹ • χ with hχ'
  have h1 : ‖χ'‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hχ
  have h2 : cutCoeffs B χ = (‖χ‖ : ℂ) • cutCoeffs B χ' := by
    ext a c
    change χ _ = (‖χ‖ : ℂ) * ((‖χ‖ : ℂ)⁻¹ * χ _)
    rw [mul_inv_cancel_left₀ (by exact_mod_cast norm_ne_zero_iff.2 hχ)]
  have h3 := regionState_eq_cutCoeffs B χ'
  rw [h2, weightedEntropy_smul (by rw [← h3, trace_regionState_eq_one h1])]
  rw [regionEntropy, vonNeumannEntropy_congr h3 _ (isHermitian_mul_conjTranspose_self _)]

/-- The weighted entropy of a unit vector is its entropy. -/
theorem weightedEntropy_cutCoeffs (B : Finset V) {χ : EuclideanSpace ℂ (Config X)}
    (hχ : ‖χ‖ = 1) : weightedEntropy (cutCoeffs B χ) = regionEntropy χ B := by
  rw [← sq_mul_regionEntropy_normalize B (norm_ne_zero_iff.1 (hχ ▸ one_ne_zero)), hχ]
  simp

end Finite

/-! ### Infinitely many states -/

variable {𝔼 κ : Type*} [DecidableEq 𝔼]

/-- The coefficients of a function of the configurations, with the configurations of the sites of
`A` as rows and those of the other sites as columns. -/
def configCoeffs (Ω : (𝔼 → κ) → ℂ) (A : Finset 𝔼) (a : {e // e ∈ A} → κ) (b : {e // e ∉ A} → κ) :
    ℂ :=
  Ω fun e ↦ if h : e ∈ A then a ⟨e, h⟩ else b ⟨e, h⟩

/-- **The entropy of the sites in `A`** for a function of the configurations, in `[0, ∞]`. -/
def configEntropy (Ω : (𝔼 → κ) → ℂ) (A : Finset 𝔼) : ℝ≥0∞ :=
  entanglementEntropy (configCoeffs Ω A)

/-- The coefficients on a box are a section of the coefficients. -/
theorem configCoeffs_box {s : 𝔼 → Finset κ} {Ω : (𝔼 → κ) → ℂ} {v : EuclideanSpace ℂ (∀ e, s e)}
    (hv : ∀ x, v x = Ω (boxConfig s x)) (A : Finset 𝔼) (a : RegionConfig (fun e ↦ s e) A)
    (b : ComplConfig (fun e ↦ s e) A) :
    cutCoeffs A v a b = configCoeffs Ω A (fun e ↦ (a e : κ)) fun e ↦ (b e : κ) := by
  rw [cutCoeffs, of_apply, hv, configCoeffs]
  refine congrArg Ω (funext fun e ↦ ?_)
  change ((cutEquiv _ A).symm (a, b) e : κ) = _
  by_cases he : e ∈ A
  · rw [cutEquiv_symm_apply_mem _ _ he, dite_eq_left he]
  · rw [cutEquiv_symm_apply_not_mem _ _ he, dite_eq_right he]

variable [Fintype 𝔼] [DecidableEq κ]

/-- The weighted entropy of the restriction to a box is at most the entropy. -/
theorem ofReal_weightedEntropy_box_le {s : 𝔼 → Finset κ} {Ω : (𝔼 → κ) → ℂ}
    {v : EuclideanSpace ℂ (∀ e, s e)} (hv : ∀ x, v x = Ω (boxConfig s x)) (A : Finset 𝔼) :
    ENNReal.ofReal (weightedEntropy (cutCoeffs A v)) ≤ configEntropy Ω A := by
  have h1 : cutCoeffs A v = Matrix.of fun (a : RegionConfig (fun e ↦ s e) A)
      (b : ComplConfig (fun e ↦ s e) A) ↦
        configCoeffs Ω A (fun e ↦ (a e : κ)) fun e ↦ (b e : κ) := by
    ext a b
    rw [of_apply, configCoeffs_box hv]
  rw [h1]
  exact ofReal_weightedEntropy_le (configCoeffs Ω A)
    (fun a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    fun b b' h ↦ funext fun e ↦ Subtype.ext (congrFun h e)

/-- **The entropy of the normalized restriction to a box** is at most four times the entropy, if
the norm of the restriction is at least `1/2`. -/
theorem regionEntropy_le_four_mul {s : 𝔼 → Finset κ} {Ω : (𝔼 → κ) → ℂ}
    {v : EuclideanSpace ℂ (∀ e, s e)} (hv : ∀ x, v x = Ω (boxConfig s x)) (hv2 : 1 / 2 ≤ ‖v‖)
    {A : Finset 𝔼} {c : ℝ} (hc : 0 ≤ c) (hΩ : configEntropy Ω A ≤ ENNReal.ofReal c) :
    regionEntropy ((‖v‖ : ℂ)⁻¹ • v) A ≤ 4 * c := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := (ENNReal.ofReal_le_ofReal_iff hc).1 ((ofReal_weightedEntropy_box_le hv A).trans hΩ)
  rw [← sq_mul_regionEntropy_normalize A hv0] at h1
  have h2 : 0 ≤ regionEntropy ((‖v‖ : ℂ)⁻¹ • v) A :=
    regionEntropy_nonneg (norm_smul_inv_norm (𝕜 := ℂ) hv0) _
  have h3 : 1 / 4 ≤ ‖v‖ ^ 2 := by nlinarith
  nlinarith

/-- **A bound of the entropy passes to a limit.** If for every `δ > 0` and every finite set `K` of
states there is a unit vector on a box that contains `K` at every site, with an entropy at most `c`
and, extended by some function outside the box, within `δ` of `Ω`, then the entropy of `Ω` is at
most `c`. -/
theorem configEntropy_le_of_approx {Ω : ConfigL2 𝔼 κ} {A : Finset 𝔼} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ K : Finset κ, ∃ (s : 𝔼 → Finset κ) (Φ : EuclideanSpace ℂ (∀ e, s e))
      (Ω' : ConfigL2 𝔼 κ), (∀ e, K ⊆ s e) ∧ ‖Φ‖ = 1 ∧ (∀ x, Φ x = Ω' (boxConfig s x)) ∧
        ‖Ω - Ω'‖ < δ ∧ regionEntropy Φ A ≤ c) :
    configEntropy Ω A ≤ ENNReal.ofReal c := by
  refine entanglementEntropy_le fun k l f g ↦ ENNReal.ofReal_le_ofReal ?_
  have hcont : Continuous fun v : ConfigL2 𝔼 κ ↦
      weightedEntropy (Matrix.of fun i j ↦ configCoeffs v A (f i) (g j)) :=
    continuous_weightedEntropy.comp (continuous_matrix fun i j ↦
      (lp.evalCLM ℂ (fun _ : 𝔼 → κ ↦ ℂ) 2 _).continuous)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont Ω ε hε
  -- the states that occur in the section
  let K : Finset κ := (Finset.univ.image fun p : Fin k × {e // e ∈ A} ↦ f p.1 p.2) ∪
    Finset.univ.image fun p : Fin l × {e // e ∉ A} ↦ g p.1 p.2
  obtain ⟨s, Φ, Ω', hK, hΦ, hΦΩ, hd, hS⟩ := h δ hδ K
  have hf : ∀ i (e : {e // e ∈ A}), f i e ∈ s e := fun i e ↦ hK _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(i, e), Finset.mem_univ _, rfl⟩))
  have hg : ∀ j (e : {e // e ∉ A}), g j e ∈ s e := fun j e ↦ hK _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(j, e), Finset.mem_univ _, rfl⟩))
  have h1 := hball Ω' (by rw [dist_comm, dist_eq_norm]; exact hd)
  rw [Real.dist_eq, abs_sub_comm] at h1
  have h2 : (Matrix.of fun i j ↦ configCoeffs Ω' A (f i) (g j)) =
      (cutCoeffs A Φ).submatrix (fun i e ↦ ⟨f i e, hf i e⟩) fun j e ↦ ⟨g j e, hg j e⟩ := by
    ext i j
    rw [submatrix_apply, configCoeffs_box hΦΩ, of_apply]
  have h3 : weightedEntropy (Matrix.of fun i j ↦ configCoeffs Ω' A (f i) (g j)) ≤ c := by
    rw [h2]
    refine (entropy_submatrix_le _ (fun i i' hi ↦ f.injective (funext fun e ↦ ?_))
      fun j j' hj ↦ g.injective (funext fun e ↦ ?_)).trans
        ((weightedEntropy_cutCoeffs A hΦ).trans_le hS)
    · exact congrArg Subtype.val (congrFun hi e)
    · exact congrArg Subtype.val (congrFun hj e)
  have h4 := (abs_lt.1 h1).2
  linarith

end ManyBody

end
