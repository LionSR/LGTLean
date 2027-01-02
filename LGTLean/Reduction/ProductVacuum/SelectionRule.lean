/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.GroundVector
import LGTLean.Reduction.ProductVacuum.Locality

/-!
# Selection rules in a dressed product vacuum, and the smallness that follows from many of them

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` be a weak perturbation of a product vacuum with complex couplings
`|c_i| < 1`.

* **Selection rule** (`vacuumExpectation_eq_zero_of_symmetry`). Let `W` commute with `H(c)` and fix
  the vacuum, and let `O W = ζ W O` with `ζ ≠ 1`. Then `⟨O⟩ = 0`. The matrix `H(c)` need not be
  Hermitian.
* **Many selection rules** (`norm_vacuumExpectation_le_pow_of_cells`). Let the terms of the
  perturbation be distributed over disjoint cells `j ∈ J`, with some terms in no cell. Suppose that
  `⟨O⟩ = 0` whenever the terms of one of the cells are switched off. Then `|⟨O⟩|` is at most
  `ρ^|J|` times the bound of `⟨O⟩` that is uniform in the volume, for couplings `|c_i| ≤ ρ < 1`.

For a lattice gauge theory the cells are the plaquettes enclosed by a Wilson loop `O`, and `W` is a
product of central elements of the gauge group on a string of links from the cell to infinity.

*Proof.* The expectation value is `ℓ(e^{-T} O e^T |o⟩)`, with the left eigenvector `ℓ` of
`e^{-T} H e^T`. As the eigenvalue is simple, `W` fixes `e^T |o⟩` and `ℓ ∘ e^{-T}`. The second
statement is the Schwarz lemma in one variable for every cell, by which its couplings are
multiplied.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace IsWeakPerturbationIn

/-- **The selection rule.** Let `W` commute with the matrix `H(c)`, Hermitian or not, and let
`⟨o| W = ⟨o|`. If `O W = ζ W O` with `ζ ≠ 1`, then the expectation value of `O` vanishes. -/
theorem vacuumExpectation_eq_zero_of_symmetry
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ} (hc : ‖c‖ < 1)
    {W O : Matrix (Config X) (Config X) ℂ}
    (hW : Commute W (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian))
    (hWo : ∀ y, W o y = if y = o then 1 else 0) {ζ : ℂ} (hζ : ζ ≠ 1) (hO : O * W = ζ • (W * O)) :
    vacuumExpectation o ε Φ c O = 0 := by
  have hT := h.isClusterSolution_dressing hc
  have hw := h.withCouplings hc.le
  have hD := (hT.isDressing hw).isDressedVacuum
  set H := Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian with hH
  set T := dressing o ε Φ c with hTdef
  set C := NormedSpace.exp (creation (.trivial o) T) with hC
  set C' := NormedSpace.exp (-creation (.trivial o) T) with hC'
  set K := undressed o ε (coupled Φ c) T with hK
  set ℓ := vacuumFunctional o ε (coupled Φ c) T with hℓ
  have hCC' : C * C' = 1 := ProductFormula.exp_mul_exp_neg _
  have hC'C : C' * C = 1 := by
    have h1 := ProductFormula.exp_mul_exp_neg (-creation (.trivial o) T)
    rwa [neg_neg] at h1
  -- the symmetry fixes the dressed vacuum
  have hψ : ofMatrix W (C (ket o)) = C (ket o) := by
    have h1 := hD.eq_smul (W *ᵥ WithLp.ofLp (C (ket o))) (by
      rw [Matrix.mulVec_mulVec, ← hW.eq, ← Matrix.mulVec_mulVec, hD.mulVec_eq,
        Matrix.mulVec_smul])
    have h2 : (W *ᵥ WithLp.ofLp (C (ket o))) o = 1 := by
      simp [Matrix.mulVec, dotProduct, hWo, hD.apply_vacuum]
    rw [h2, one_smul] at h1
    ext x
    rw [ofMatrix_apply]
    exact congrFun h1 x
  -- the symmetry fixes the vacuum functional
  have hHC : ofMatrix H * C = C * K := IsClusterSolution.ofMatrix_mul_exp
  have hKC : C' * ofMatrix H = K * C' := by
    calc _ = C' * (ofMatrix H * C) * C' := by rw [mul_assoc, mul_assoc, hCC', mul_one]
      _ = _ := by rw [hHC, ← mul_assoc, hC'C, one_mul]
  have hWH : ofMatrix W * ofMatrix H = ofMatrix H * ofMatrix W := by
    rw [← ofMatrix_mul, ← ofMatrix_mul, hW.eq]
  let l : L1 (Config X) →L[ℂ] ℂ := ℓ.comp (C' * ofMatrix W * C)
  have hlK (f : L1 (Config X)) : l (K f) = dressedEnergy o (coupled Φ c) T * l f := by
    have h1 : C' * ofMatrix W * C * K = K * (C' * ofMatrix W * C) := by
      calc _ = C' * (ofMatrix W * ofMatrix H) * C := by
            rw [mul_assoc _ C K, ← hHC]
            noncomm_ring
        _ = C' * ofMatrix H * (ofMatrix W * C) := by
            rw [hWH]
            noncomm_ring
        _ = _ := by
            rw [hKC]
            noncomm_ring
    have h2 := hT.vacuumFunctional_undressed hw ((C' * ofMatrix W * C) f)
    rw [← hK, ← mul_apply_eq_comp, ← h1] at h2
    exact h2
  have hlo : l (ket o) = 1 := by
    have h1 : (C' * ofMatrix W * C) (ket o) = ket o := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ, ← mul_apply_eq_comp, hC'C, one_apply_eq_self]
    change ℓ ((C' * ofMatrix W * C) (ket o)) = 1
    rw [h1]
    exact hT.vacuumFunctional_vacuum hw
  have hl (f : L1 (Config X)) : l f = ℓ f := by
    have h1 := hT.eq_smul_vacuumFunctional hw (L := ⊤) (fun _ _ ↦ Submodule.mem_top)
      (l := l.toLinearMap) (a := 1) (fun f _ ↦ ?_) (f := f) Submodule.mem_top
    · rw [one_mul] at h1
      exact h1
    · change l (excitationOp o ε (coupled Φ c) T f) = 1 * f o
      rw [excitationOp_apply, map_add, map_sub, map_smul, map_smul, ← hK, hlK, hlo, smul_eq_mul,
        smul_eq_mul, sub_self, zero_add, mul_one, one_mul]
  -- the phase of the operator
  have h1 : vacuumExpectation o ε Φ c O = ℓ ((C' * ofMatrix O * C) (ket o)) := rfl
  have h2 : ℓ ((C' * ofMatrix O * C) (ket o)) = ζ * ℓ ((C' * ofMatrix O * C) (ket o)) := by
    calc _ = ℓ (C' (ofMatrix (O * W) (C (ket o)))) := by
          rw [ofMatrix_mul, mul_apply_eq_comp (ofMatrix O), hψ]
          rfl
      _ = ζ * ℓ (C' (ofMatrix W (ofMatrix O (C (ket o))))) := by
          rw [hO, ofMatrix_smul, ofMatrix_mul, smul_apply, map_smul, map_smul, smul_eq_mul]
          rfl
      _ = ζ * l ((C' * ofMatrix O * C) (ket o)) := by
          congr 1
          change _ = ℓ ((C' * ofMatrix W * C) ((C' * ofMatrix O * C) (ket o)))
          have h2 : C' * ofMatrix W * C * (C' * ofMatrix O * C) =
              C' * ofMatrix W * ofMatrix O * C := by
            calc _ = C' * ofMatrix W * (C * C') * ofMatrix O * C := by noncomm_ring
              _ = _ := by rw [hCC', mul_one]
          rw [← mul_apply_eq_comp (C' * ofMatrix W * C), h2]
          rfl
      _ = _ := by rw [hl]
  rw [h1]
  have h3 : (1 - ζ) * ℓ ((C' * ofMatrix O * C) (ket o)) = 0 := by
    rw [sub_mul, one_mul, ← h2, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hζ.symm)

/-- **Many selection rules make an expectation value small.** Let every term belong to at most one
cell `j ∈ J`, and let the expectation value of `O` vanish for all couplings that vanish on the terms
of some cell. Then for couplings of absolute value at most `ρ < 1` it is at most
`2 w e^{|s|/k} ρ^|J|`, for `O` supported on `s`, with `w` a bound of its norm for the block norm.
The constant does not depend on the number of sites. -/
theorem norm_vacuumExpectation_le_pow_of_cells
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {J : Type*} [Fintype J]
    (cell : ι → Option J) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ)
    {O : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hO : O ∈ supportedOperators X s) {w : ℝ}
    (hw : blockOpNorm p o (ofMatrix O) ≤ w)
    (hsel : ∀ (j : J) (c' : ι → ℂ), ‖c'‖ < 1 → (∀ i, cell i = some j → c' i = 0) →
      vacuumExpectation o ε Φ c' O = 0) :
    ‖vacuumExpectation o ε Φ c O‖ ≤ 2 * (w * Real.exp (s.card / k)) * ρ ^ Fintype.card J := by
  classical
  let γ (z : J → ℂ) (i : ι) : ℂ := (cell i).elim 1 z * c i
  have hr : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ
  have hγ (z : J → ℂ) (hz : ∀ j, ‖z j‖ < ρ⁻¹) : ‖γ z‖ < 1 := by
    rw [pi_norm_lt_iff one_pos]
    intro i
    have hci : ‖c i‖ ≤ ρ := (norm_le_pi_norm c i).trans hc
    have h1 : ‖(cell i).elim 1 z‖ < ρ⁻¹ := by
      cases cell i with
      | none => simpa using hr
      | some j => exact hz j
    rw [norm_mul]
    calc _ ≤ ‖(cell i).elim 1 z‖ * ρ := by gcongr
      _ < ρ⁻¹ * ρ := by gcongr
      _ = 1 := inv_mul_cancel₀ hρ0.ne'
  have key := norm_le_mul_prod_of_shells (κ := J) (r := ρ⁻¹)
    (M := 2 * (w * Real.exp (s.card / k)))
    (G := fun z ↦ vacuumExpectation o ε Φ (γ z) O) (inv_pos.2 hρ0)
    (fun z hz ↦ h.norm_vacuumExpectation_le (hγ z hz) hO hw) (fun z j hz ↦ ?_)
    (fun z j hz hj ↦ hsel j _ (hγ z hz) fun i hi ↦ ?_) (z := fun _ ↦ 1)
    (fun j ↦ by simpa using hr)
  · have h1 : γ (fun _ ↦ 1) = c := by
      funext i
      change (cell i).elim 1 (fun _ ↦ (1 : ℂ)) * c i = c i
      cases cell i <;> exact one_mul _
    simpa [h1] using key
  · refine h.differentiableOn_expectation isOpen_ball
      (γ := fun w ↦ γ (Function.update z j w)) ?_ (fun w hw ↦ hγ _ fun j' ↦ ?_) O
    · refine (differentiable_pi.2 fun i ↦ Differentiable.mul_const ?_ _).differentiableOn
      cases cell i with
      | none => exact differentiable_const _
      | some j' =>
        change Differentiable ℂ fun w ↦ Function.update z j w j'
        rcases eq_or_ne j' j with rfl | hj
        · simp only [Function.update_self]
          exact differentiable_id
        · simp only [Function.update_of_ne hj]
          exact differentiable_const _
    · rcases eq_or_ne j' j with rfl | hj
      · simpa using hw
      · simpa [hj] using hz j'
  · change (cell i).elim 1 z * c i = 0
    rw [hi]
    change z j * c i = 0
    rw [hj, zero_mul]

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end
