/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Theorem
import LGTLean.Reduction.PatternGap

/-!
# The local Schrieffer–Wolff transformation with an unbounded leading term

`LGTLean.Net.LocalSchriefferWolff.Iteration` transforms `N + H` with an element `N` of a Banach
algebra. The recursion of the bounded terms does not refer to `N`. Here `N` is replaced by the
multiplication with a real function `d` on `ℓ²(X)`, which need not be bounded.

* `LGT.isEquivalent_exp`: the conjugation of `d + A` by `e^S` for a skew-adjoint `S` with a bounded
  commutator with `d`;
* `LGT.isEquivalent_rotation`: **if `[𝒮_Z(T), d] = -T` for the `T` with `𝒟_Z(T) = 0`, then
  `Y_n (d + H) Y_n* = d + D_n + V_n`**, with the potentials `D_n`, `V_n` of
  `ManyBody.LocalSplitting` and all their bounds;
* `LGT.rotation_apply_mem`: `Y_n` and `Y_n*` preserve the closed subspaces that the local algebras
  preserve.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody ManyBody.Potential NormedSpace Filter
open scoped lp

noncomputable section

namespace LGT

variable {X : Type*} {d : X → ℝ} {S G F : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem HasEnergyCommutator.neg (h : HasEnergyCommutator d S G) :
    HasEnergyCommutator d (-S) (-G) := fun ψ φ hφ x ↦ by
  have h1 := h ψ φ hφ x
  change S φ x - G ψ x = _ * S ψ x at h1
  change -(S φ x) - -(G ψ x) = _ * -(S ψ x)
  linear_combination -h1

/-- **Matrix elements.** The commutator with `d` can be read off from the matrix elements. -/
theorem hasEnergyCommutator_of_matrix
    (h : ∀ x y, S (ketL2 y) x * d y - G (ketL2 y) x = d x * S (ketL2 y) x) :
    HasEnergyCommutator d S G := fun ψ φ hφ x ↦ by
  have key : ∀ (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (χ : ℓ²(X, ℂ)),
      HasSum (fun y ↦ χ y * T (ketL2 y) x) (T χ x) := fun T χ ↦ by
    have h1 := ((hasSum_smul_ketL2 χ).mapL T).mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
    refine h1.congr_fun fun y ↦ ?_
    rw [map_smul, map_smul]
    rfl
  have h1 := (key S φ).sub (key G ψ)
  have h2 := (key S ψ).mul_left (d x : ℂ)
  refine h1.unique (h2.congr_fun fun y ↦ ?_)
  rw [hφ y]
  linear_combination ψ y * h x y

/-- The commutator of the adjoint with `d`. -/
theorem HasEnergyCommutator.adjoint (h : HasEnergyCommutator d S G) :
    HasEnergyCommutator d (star S) (-star G) := by
  have hm : ∀ (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) x y,
      star A (ketL2 y) x = starRingEnd ℂ (A (ketL2 x) y) := fun A x y ↦ by
    rw [← inner_ketL2 x, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2]
  refine hasEnergyCommutator_of_matrix fun x y ↦ ?_
  have h1 := h (ketL2 x) ((d x : ℂ) • ketL2 x) (fun z ↦ by
    change (d x : ℂ) * ketL2 x z = _
    rw [ketL2_apply]
    split_ifs with hz
    · rw [hz]
    · ring) y
  rw [map_smul] at h1
  change (d x : ℂ) * S (ketL2 x) y - G (ketL2 x) y = d y * S (ketL2 x) y at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at h2
  change star S (ketL2 y) x * d y - -(star G (ketL2 y) x) = d x * star S (ketL2 y) x
  rw [hm, hm]
  linear_combination -h2

/-- **The conjugation of `d + A` by an exponential.** `F` is the sum of `ad_S^n(G) / (n + 1)!`. -/
theorem isEquivalent_exp (hS : star S = -S) (hG : HasEnergyCommutator d S G)
    (hF : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ n) G) F)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    IsEquivalent d (exp S) A (F + exp S * A * exp (-S)) := by
  let _ : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
  have hinv1 : exp (-S) * exp S = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, exp_zero]
  have hinv2 : exp S * exp (-S) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, exp_zero]
  refine ⟨?_, fun ψ φ hφ x ↦ ?_, fun ψ φ hφ ↦ ?_⟩
  · rw [Unitary.mem_iff, star_exp, hS]
    exact ⟨hinv1, hinv2⟩
  · have h5 : (exp S * A * exp (-S)) (exp S ψ) = exp S (A ψ) := by
      have h6 : exp S * A * exp (-S) * exp S = exp S * A := by rw [mul_assoc, hinv1, mul_one]
      exact DFunLike.congr_fun h6 ψ
    change exp S φ x + exp S (A ψ) x = _ * _ +
      (F (exp S ψ) x + (exp S * A * exp (-S)) (exp S ψ) x)
    rw [h5, hG.exp_apply hF hφ x]
    ring
  · have h2 := hG.neg.exp_apply (PatternGap.summable_adMap (-S) (-G)).hasSum hφ
    rw [star_exp, hS]
    refine ⟨exp (-S) φ - (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ •
      ((adMap (-S)) ^ n) (-G)) (exp (-S) ψ), fun x ↦ ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, h2 x]
    ring

/-- The exponential preserves the closed subspaces that `S` preserves. -/
theorem exp_apply_mem {W : Submodule ℂ ℓ²(X, ℂ)} (hW : IsClosed (W : Set ℓ²(X, ℂ)))
    (h : ∀ ψ ∈ W, S ψ ∈ W) {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) : exp S ψ ∈ W := by
  have h2 : ∀ n : ℕ, (S ^ n) ψ ∈ W := fun n ↦ by
    induction n with
    | zero => exact hψ
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h _ ih
  have h3 := (exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL (ContinuousLinearMap.apply ℂ ℓ²(X, ℂ) ψ)
  exact hW.mem_of_tendsto h3 (Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (h2 n))

section Rotation

variable {V : Type*} [DecidableEq V] [Fintype V] {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
  {c M : ℝ} {C : LocalSplitting 𝔄 c M} {H : Finset V → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The transformation at every order for an unbounded leading term.** -/
theorem isEquivalent_rotation (hC : C.IsStar)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))))
    (hd : ∀ Z, ∀ T ∈ 𝔄.region Z, C.diag Z T = 0 → HasEnergyCommutator d (C.prim Z T) (-T))
    (hH : IsLocal 𝔄 H) (hHs : star H = H) (n : ℕ) :
    IsEquivalent d (C.rotation 1 H n) (total H)
      (total (C.diagPot 1 H n) + total (C.offDiagPot 1 H n)) := by
  induction n with
  | zero =>
    have h : total H = total (C.diagPot 1 H 0) + total (C.offDiagPot 1 H 0) := by
      rw [← total_add, C.diagPot_zero_add]
    rw [← h]
    exact IsEquivalent.refl
  | succ n ih =>
    set Q := total (C.genPot 1 H n) with hQ
    set Ψ := C.offDiagPot 1 H n with hΨ
    have hΨl := C.isLocal_offDiagPot (lam := 1) hcl hH n
    have hQl := C.isLocal_genPot (lam := 1) hcl hH n
    have hG : HasEnergyCommutator d Q (-total Ψ) := by
      rw [hQ, total, total, ← Finset.sum_neg_distrib]
      refine HasEnergyCommutator.sum _ fun Z _ ↦ ?_
      have h1 := hd Z _ (hΨl Z) (C.diag_offDiagPot n Z)
      rwa [show C.genPot 1 H n Z = C.prim Z (Ψ Z) from by
        rw [LocalSplitting.genPot, LocalSplitting.gen, inv_one]; exact one_smul ℝ _]
    have hF : HasSum (fun m : ℕ ↦ ((m + 1).factorial : ℂ)⁻¹ • ((adMap Q) ^ m) (-total Ψ))
        (-total (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) (C.genPot 1 H n) Ψ)) := by
      have h1 := (hasSum_totalOn_adSeries abs_inv_factorial_succ_le hQl hΨl Finset.univ).neg
      rw [totalOn_univ, totalOn_univ, totalOn_univ] at h1
      refine h1.congr_fun fun m ↦ ?_
      have h2 : ∀ m : ℕ, ((adMap Q) ^ m) (total Ψ) = (fun Y ↦ ⁅Q, Y⁆)^[m] (total Ψ) := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply',
            adMap_apply]
      rw [map_neg, h2, smul_neg, ← Complex.coe_smul]
      push_cast
      rfl
    have h1 := isEquivalent_exp (hC.star_total_genPot (lam := 1) hHs n) hG hF
      (total (C.diagPot 1 H n) + total Ψ)
    have h2 := C.totalOn_diagPot_add_offDiagPot_succ (lam := 1) hcl hH Finset.univ n
    simp only [totalOn_univ] at h2
    have h3 := ih.trans h1
    rw [neg_add_eq_sub, ← h2] at h3
    have h4 : C.rotation 1 H (n + 1) = exp Q * C.rotation 1 H n := by
      rw [LocalSplitting.rotation, LocalSplitting.rotationOn, totalOn_univ]
    rwa [h4]

/-- The transformation preserves the closed subspaces that the local algebras preserve. -/
theorem rotation_apply_mem (hC : C.IsStar)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))))
    (hH : IsLocal 𝔄 H) (hHs : star H = H) {W : Submodule ℂ ℓ²(X, ℂ)}
    (hW : IsClosed (W : Set ℓ²(X, ℂ))) (h : ∀ Z, ∀ T ∈ 𝔄.region Z, ∀ ψ ∈ W, T ψ ∈ W) (n : ℕ) :
    (∀ ψ ∈ W, C.rotation 1 H n ψ ∈ W) ∧ ∀ ψ ∈ W, star (C.rotation 1 H n) ψ ∈ W := by
  induction n with
  | zero =>
    have h1 : C.rotation 1 H 0 = 1 := rfl
    rw [h1, star_one]
    exact ⟨fun ψ hψ ↦ hψ, fun ψ hψ ↦ hψ⟩
  | succ n ih =>
    set Q := total (C.genPot 1 H n) with hQ
    have h4 : C.rotation 1 H (n + 1) = exp Q * C.rotation 1 H n := by
      rw [LocalSplitting.rotation, LocalSplitting.rotationOn, totalOn_univ]
    have hQW : ∀ ψ ∈ W, Q ψ ∈ W := fun ψ hψ ↦ by
      rw [hQ, total, _root_.sum_apply]
      exact Submodule.sum_mem _ fun Z _ ↦ h Z _ (C.isLocal_genPot (lam := 1) hcl hH n Z) ψ hψ
    have h5 : star (exp Q) = exp (-Q) := by
      let _ : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
      rw [star_exp, hC.star_total_genPot (lam := 1) hHs n]
    rw [h4, star_mul, h5]
    exact ⟨fun ψ hψ ↦ exp_apply_mem hW hQW (ih.1 ψ hψ), fun ψ hψ ↦
      ih.2 _ (exp_apply_mem hW (fun χ hχ ↦ W.neg_mem (hQW χ hχ)) hψ)⟩

end Rotation

end LGT

end
