/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Locality

/-!
# The unit ground vector of a weakly perturbed product vacuum

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` be a weak perturbation of a product vacuum with couplings
`|c_i| < 1`, and Hermitian. The dressed vacuum `ψ = e^{T(c)} |o⟩` is its ground vector. With
`χ = ψ / ‖ψ‖`, the energy `E` and `δ = Δ - 2 e v d > 0` we prove
(`LGT.ProductVacuum.IsWeakPerturbationIn.exists_unit_groundVector`)

* `⟨χ, O χ⟩ = ⟨O⟩`, the expectation value defined by the dressing `T(c)`, for every matrix `O`;
* `Re ⟨φ, H φ⟩ ≥ E ‖φ‖² + δ (‖φ‖² - |⟨χ, φ⟩|²)` for every `φ`.
-/

open ManyBody
open scoped ENNReal Matrix ComplexOrder InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A solution of the cluster equation dresses the vacuum. -/
theorem IsClusterSolution.isDressing {Ψ : Interaction X S} {T : Config X → ℂ}
    (hT : IsClusterSolution o ε Ψ p T k)
    (h : IsWeakPerturbationIn (.trivial o) p ε S Ψ.term Δ v k d) :
    IsDressing (.trivial o) (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian)
      (Δ - 2 * Real.exp 1 * v * d) T (dressedEnergy o Ψ T) :=
  h.isDressing_of_cluster (ExchangeFactor.isCentralFun_trivial T) hT.apply_vacuum hT.siteNorm_le
    hT.eq

/-- The dressed vacuum of a dressing, without charges. -/
theorem IsDressing.isDressedVacuum {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ}
    {T : Config X → ℂ} {E₀ : ℂ} (hT : IsDressing (.trivial o) H δ T E₀) :
    IsDressedVacuum o H δ (fun _ ↦ (0 : ℤ)) E₀
      (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o))) where
  mulVec_eq := hT.mulVec_eq
  apply_vacuum := by rw [hT.apply_vacuum, ket_apply, ite_eq_left rfl]
  neutral _ hx := absurd rfl hx
  eq_smul := hT.eq_smul
  gap lam φ hφ hH hne := by
    simpa using hT.gap 1 lam φ hφ hH hne fun x _ hx ↦ one_le_card_excited o hx
  charge_gap c n hn lam φ hφ hH hc hne := by
    refine hT.gap n lam φ hφ hH hne fun x _ hx ↦ hn x ?_ hx
    by_contra hc'
    exact hφ (funext fun y ↦ hc y hc')

/-- **The unit ground vector** of a Hermitian Hamiltonian with a dressed vacuum `ψ`: a multiple of
`ψ`, and the Hamiltonian is at least `E₀ + δ` on its orthogonal complement. -/
theorem IsDressedVacuum.exists_unit_groundVector {Q : Type*} [AddCommGroup Q]
    {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ} {q : Config X → Q} {E₀ : ℂ} {ψ : Config X → ℂ}
    (hD : IsDressedVacuum o H δ q E₀ ψ) (hH : H.IsHermitian) :
    ∃ r : ℂ, ‖WithLp.toLp 2 (r • ψ)‖ = 1 ∧ H *ᵥ (r • ψ) = (E₀.re : ℂ) • r • ψ ∧
      ∀ φ : Config X → ℂ, E₀.re * ‖WithLp.toLp 2 φ‖ ^ 2 +
          δ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (r • ψ) ⬝ᵥ φ‖ ^ 2) ≤ (star φ ⬝ᵥ (H *ᵥ φ)).re := by
  have hE := hD.ofReal_re hH
  have hψ0 : ‖WithLp.toLp 2 ψ‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    hD.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖WithLp.toLp 2 ψ‖⁻¹ := ⟨_, rfl⟩
  have hn : ‖WithLp.toLp 2 ((r : ℂ) • ψ)‖ = 1 := by
    rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, hr, norm_inv, norm_norm,
      inv_mul_cancel₀ hψ0]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr ▸ inv_ne_zero hψ0)
  have hinner : ∀ f g : Config X → ℂ,
      ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫_ℂ = star f ⬝ᵥ g := fun f g ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  refine ⟨r, hn, ?_, fun φ ↦ ?_⟩
  · rw [Matrix.mulVec_smul, hD.mulVec_eq, hE, smul_comm]
  · obtain ⟨hgap, hspan⟩ := hD.isGapped hH
    have hspan' : groundSpace H E₀.re = ℂ ∙ WithLp.toLp 2 ((r : ℂ) • ψ) := by
      rw [hspan, WithLp.toLp_smul, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr0)]
    have key := (hgap.posSemidef_sub_smul_one hH hn hspan').re_dotProduct_nonneg φ
    have h2 : star φ ⬝ᵥ φ = ((‖WithLp.toLp 2 φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hinner, inner_self_eq_norm_sq_to_K]
      simp
    have h3 : star φ ⬝ᵥ (Matrix.vecMulVec (fun x ↦ (WithLp.toLp 2 ((r : ℂ) • ψ)) x)
        (star fun x ↦ (WithLp.toLp 2 ((r : ℂ) • ψ)) x) *ᵥ φ) =
        ((‖star ((r : ℂ) • ψ) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
      change star φ ⬝ᵥ (Matrix.vecMulVec ((r : ℂ) • ψ) (star ((r : ℂ) • ψ)) *ᵥ φ) = _
      rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
      have h4 : star φ ⬝ᵥ ((r : ℂ) • ψ) = star (star ((r : ℂ) • ψ) ⬝ᵥ φ) := by
        rw [← Matrix.star_dotProduct_star, star_star, dotProduct_comm]
      rw [h4, op_smul_eq_smul, smul_eq_mul, mul_comm]
      change (starRingEnd ℂ) _ * _ = _
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, dotProduct_sub, h2, h3, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul] at key
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re] at key
    linarith

/-- **The unit ground vector** `χ` of a weakly perturbed product vacuum with a Hermitian
Hamiltonian: its expectation values are those of the dressing, and the Hamiltonian is at least
`E + δ` on its orthogonal complement. -/
theorem IsWeakPerturbationIn.exists_unit_groundVector
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ} (hc : ‖c‖ < 1)
    (hH : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian).IsHermitian) :
    ∃ (E₀ : ℝ) (χ : Config X → ℂ), ‖WithLp.toLp 2 χ‖ = 1 ∧
      (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian) *ᵥ χ =
        (E₀ : ℂ) • χ ∧
      (∀ O, star χ ⬝ᵥ (O *ᵥ χ) = vacuumExpectation o ε Φ c O) ∧
      ∀ φ : Config X → ℂ, E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 + (Δ - 2 * Real.exp 1 * v * d) *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ ((Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) +
          (coupled Φ c).hamiltonian) *ᵥ φ)).re := by
  have hT := h.isClusterSolution_dressing hc
  have hw := h.withCouplings hc.le
  have hD := (hT.isDressing hw).isDressedVacuum
  have hO := hT.expectation_eq_of_isHermitian hw hH
  set H := Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian with hHdef
  set ψ := WithLp.ofLp (NormedSpace.exp (creation (.trivial o) (dressing o ε Φ c)) (ket o)) with hψ
  obtain ⟨r, hn, heq, hgap⟩ := hD.exists_unit_groundVector hH
  refine ⟨_, r • ψ, hn, heq, fun O ↦ ?_, hgap⟩
  have hinner : ∀ f g : Config X → ℂ,
      ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫_ℂ = star f ⬝ᵥ g := fun f g ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hself : star (r • ψ) ⬝ᵥ (r • ψ) = 1 := by
    rw [← hinner, inner_self_eq_norm_sq_to_K, hn]
    simp
  have h1 := hO O
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, h1]
  rw [star_smul, smul_dotProduct, dotProduct_smul] at hself
  simp only [smul_eq_mul, ← mul_assoc] at hself ⊢
  rw [hself, one_mul]
  rfl

/-- **A symmetry that fixes the vacuum has expectation value one**: a matrix `W` that commutes with
the Hamiltonian and has the matrix elements `⟨o|W|y⟩ = δ_{o y}`. -/
theorem IsWeakPerturbationIn.vacuumExpectation_eq_one
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ} (hc : ‖c‖ < 1)
    (hH : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian).IsHermitian)
    {W : Matrix (Config X) (Config X) ℂ}
    (hW : Commute W (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (coupled Φ c).hamiltonian))
    (hWo : ∀ y, W o y = if y = o then 1 else 0) : vacuumExpectation o ε Φ c W = 1 := by
  have hT := h.isClusterSolution_dressing hc
  have hw := h.withCouplings hc.le
  have hD := (hT.isDressing hw).isDressedVacuum
  have hO := hT.expectation_eq_of_isHermitian hw hH W
  set ψ := WithLp.ofLp (NormedSpace.exp (creation (.trivial o) (dressing o ε Φ c)) (ket o)) with hψ
  have h1 := hD.eq_smul (W *ᵥ ψ) (by
    rw [Matrix.mulVec_mulVec, ← hW.eq, ← Matrix.mulVec_mulVec, hD.mulVec_eq, Matrix.mulVec_smul])
  have h2 : (W *ᵥ ψ) o = 1 := by
    simp [Matrix.mulVec, dotProduct, hWo, hD.apply_vacuum]
  rw [h2, one_smul] at h1
  rw [h1] at hO
  have h3 : star ψ ⬝ᵥ ψ ≠ 0 := fun h0 ↦ hD.ne_zero (dotProduct_star_self_eq_zero.mp h0)
  exact (mul_left_cancel₀ h3 ((mul_one _).trans hO)).symm

omit [Fintype E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The constant `δ` of the ground vector is positive. -/
theorem IsWeakCoupling.gapConstant_pos (h : IsWeakCoupling o ε S Δ v k d) :
    0 < Δ - 2 * Real.exp 1 * v * d := by
  refine lt_of_lt_of_le ?_ h.gap_sub_pos
  have := h.gap_pos
  have := h.one_le
  positivity

end ProductVacuum

end LGT

end
