/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import LGTLean.Net.ProductFormula.Basic

/-!
# Expectation values in the dressed vacuum

Let `H = Σ_e ε_e + Σ_i V_i` be a weak perturbation of a product vacuum, not necessarily Hermitian,
let `T` be a solution of its cluster equation, `ψ = e^T |o⟩`, and `K = e^{-T} H e^T`, so that
`K |o⟩ = E₀ |o⟩`. Up to a factor there is one linear functional `ℓ` with `ℓ ∘ (K - E₀) = 0`, the
left eigenvector; normalized by `ℓ(|o⟩) = 1` it gives the expectation value

`⟨O⟩ = ℓ(e^{-T} O e^T |o⟩)`,

which for a Hermitian `H` is `⟨ψ, O ψ⟩ / ⟨ψ, ψ⟩` (`expectation_eq_of_isHermitian`). Since `K`
differs from `E₀ + ε` by at most `|supp x| Δ / (k + 1)` in a block norm, the operator

`M f = (K - E₀) ε⁻¹ f + f(o) |o⟩`

differs from one by at most `1/(k + 1)`, and `ℓ(f) = (M⁻¹ f)(o)`. This gives

* `|ℓ(f)| ≤ 2 ‖f‖`, and `|⟨O⟩| ≤ 2 ‖O‖ e^{|s|/k}` for an operator supported on `s`, with the norm of
  the operators for the block norm, uniformly in the number of sites;
* the analyticity of `⟨O⟩` in the couplings of the terms.

Both hold for complex couplings, for which `ψ` is not the ground state of a Hermitian matrix.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.undressed`, `LGT.ProductVacuum.dressedEnergy` — `K` and `E₀`.
* `LGT.ProductVacuum.vacuumFunctional`, `LGT.ProductVacuum.expectation` — `ℓ` and `⟨O⟩`.
* `LGT.ProductVacuum.IsClusterSolution` — a solution of the cluster equation in its ball.

## Main results

* `LGT.ProductVacuum.IsClusterSolution.eq_smul_vacuumFunctional` — uniqueness of `ℓ`, on every
  subspace that `M` preserves.
* `LGT.ProductVacuum.IsClusterSolution.norm_expectation_le` — the bound uniform in the volume.
* `LGT.ProductVacuum.IsClusterSolution.expectation_eq_of_isHermitian`.
* `LGT.ProductVacuum.IsWeakPerturbationIn.differentiableOn_expectation` — analyticity.
-/

open ManyBody
open scoped ENNReal Matrix ComplexOrder

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ Ψ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : Config X → ℂ}

variable (o ε Ψ T) in
/-- The Hamiltonian conjugated by the dressing, `K = e^{-T} (Σ_e ε_e + Σ_i V_i) e^T`. -/
def undressed : L1 (Config X) →L[ℂ] L1 (Config X) :=
  conjExp (creation (.trivial o) T) (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix Ψ.hamiltonian)

variable (o Ψ T) in
/-- The energy of the dressed vacuum, `E₀ = ⟨o| e^{-T} (Σ_i V_i) e^T |o⟩`. -/
def dressedEnergy : ℂ :=
  conjExp (creation (.trivial o) T) (ofMatrix Ψ.hamiltonian) (ket o) o

variable (o ε Ψ T) in
/-- The operator `M f = (K - E₀) ε⁻¹ f + f(o) |o⟩`, close to one at weak coupling. -/
def excitationOp : L1 (Config X) →L[ℂ] L1 (Config X) :=
  (undressed o ε Ψ T - dressedEnergy o Ψ T • 1) * diag (fun x ↦ (energy ε x : ℂ)⁻¹) +
    diag fun x ↦ if x = o then 1 else 0

variable (o ε Ψ T) in
/-- **The vacuum functional** `ℓ(f) = (M⁻¹ f)(o)`: the left eigenvector of `K` with `ℓ(|o⟩) = 1`. -/
def vacuumFunctional : L1 (Config X) →L[ℂ] ℂ :=
  (PiLp.proj 1 (fun _ : Config X ↦ ℂ) o).comp (Ring.inverse (excitationOp o ε Ψ T))

variable (o ε Ψ T) in
/-- **The expectation value** `⟨O⟩ = ℓ(e^{-T} O e^T |o⟩)` in the dressed vacuum. For a Hermitian
Hamiltonian it is `⟨ψ, O ψ⟩ / ⟨ψ, ψ⟩`,
`LGT.ProductVacuum.IsClusterSolution.expectation_eq_of_isHermitian`. -/
def expectation (O : Matrix (Config X) (Config X) ℂ) : ℂ :=
  vacuumFunctional o ε Ψ T (conjExp (creation (.trivial o) T) (ofMatrix O) (ket o))

theorem excitationOp_apply (f : L1 (Config X)) : excitationOp o ε Ψ T f =
    undressed o ε Ψ T (diag (fun x ↦ (energy ε x : ℂ)⁻¹) f) -
      dressedEnergy o Ψ T • diag (fun x ↦ (energy ε x : ℂ)⁻¹) f + f o • ket o := by
  have h1 : diag (fun x : Config X ↦ if x = o then (1 : ℂ) else 0) f = f o • ket o := by
    ext x
    rw [diag_apply, PiLp.smul_apply, ket_apply]
    by_cases hx : x = o <;> simp [hx]
  rw [excitationOp, add_apply, h1, mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self]

variable (o ε Ψ p T) in
/-- A solution of the cluster equation without vacuum component in the ball of radius `1/(2k)`. -/
structure IsClusterSolution (k : ℕ) : Prop where
  /-- There is no vacuum component. -/
  apply_vacuum : T o = 0
  /-- The solution is small at every site. -/
  siteNorm_le : ∀ e, siteNorm o p T e ≤ 1 / (2 * k)
  /-- The cluster equation. -/
  eq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
    -(conjExp (creation (.trivial o) T) (ofMatrix Ψ.hamiltonian) (ket o) x)

/-- The dressing `T(c)` is a solution for the couplings `c`. -/
theorem IsWeakPerturbationIn.isClusterSolution_dressing
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ} (hc : ‖c‖ < 1) :
    IsClusterSolution o ε (coupled Φ c) p (dressing o ε Φ c) k where
  apply_vacuum := (h.dressing_mem hc).1
  siteNorm_le := (h.dressing_mem hc).2
  eq _ hx := h.energy_mul_dressing hc hx

namespace IsClusterSolution

variable (hT : IsClusterSolution o ε Ψ p T k)
    (h : IsWeakPerturbationIn (.trivial o) p ε S Ψ.term Δ v k d)
include hT h

/-- `M` is close to one. -/
theorem blockNorm_excitationOp_sub_le (f : L1 (Config X)) :
    blockNorm p o (WithLp.ofLp (excitationOp o ε Ψ T f - f)) ≤
      1 / (k + 1) * blockNorm p o (WithLp.ofLp f) := by
  have hΔ := h.gap_pos
  have hv := h.nonneg
  set g : Config X → ℂ := fun x ↦ (energy ε x : ℂ)⁻¹ * f x with hg
  have h0 : diag (fun x ↦ (energy ε x : ℂ)⁻¹) f = WithLp.toLp 1 g := by
    ext x
    rw [diag_apply]
  have h1 := h.blockNorm_conjExp_sub_le (isCentralFun_trivial T) hT.siteNorm_le hT.eq g
  have h2 : WithLp.ofLp (excitationOp o ε Ψ T f - f) =
      WithLp.ofLp (conjExp (creation (.trivial o) T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix Ψ.hamiltonian) (WithLp.toLp 1 g)) -
        fun x ↦ (conjExp (creation (.trivial o) T) (ofMatrix Ψ.hamiltonian) (ket o) o +
          energy ε x) * g x := by
    funext x
    rw [excitationOp_apply, h0]
    simp only [undressed, dressedEnergy, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      Pi.sub_apply, smul_eq_mul, ket_apply]
    by_cases hx : x = o
    · simp [hx, hg, h.energy_eq_zero]
    · have h3 : (energy ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.energy_pos hx).ne'
      have h4 : (energy ε x : ℂ) * g x = f x := by
        rw [hg]
        field_simp
      rw [ite_eq_right hx, add_mul, h4]
      ring
  rw [h2]
  refine h1.trans ?_
  have h3 : blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) g) ≤
      Δ⁻¹ * blockNorm p o (WithLp.ofLp f) := by
    have h4 : Δ⁻¹ * blockNorm p o (WithLp.ofLp f) =
        blockNorm p o (((Δ⁻¹ : ℝ) : ℂ) • WithLp.ofLp f) := by
      rw [blockNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hΔ.le)]
    rw [h4]
    refine blockNorm_mono p o fun x ↦ ?_
    rw [weigh, hg, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hΔ.le), Real.norm_natCast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : x = o
    · rw [hx, (excited_eq_empty_iff o).mpr rfl]
      simp [hΔ.le]
    · have h5 := h.energy_pos hx
      rw [Real.norm_of_nonneg h5.le, ← div_eq_mul_inv, div_le_iff₀ h5, inv_mul_eq_div,
        le_div_iff₀ hΔ, mul_comm]
      exact h.mul_card_le_energy x
  have hw : 2 * Real.exp 1 * v * d ≤ Δ / (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact h.weak
  have hn := blockNorm_nonneg p o (WithLp.ofLp f)
  calc _ ≤ Δ / (k + 1) * (Δ⁻¹ * blockNorm p o (WithLp.ofLp f)) := by
        exact mul_le_mul hw h3 (blockNorm_nonneg p o _) (by positivity)
    _ = _ := by field_simp

/-- `‖f‖ ≤ 2 ‖M f‖`. -/
theorem blockNorm_le_excitationOp (f : L1 (Config X)) :
    blockNorm p o (WithLp.ofLp f) ≤ 2 * blockNorm p o (WithLp.ofLp (excitationOp o ε Ψ T f)) := by
  have h1 := hT.blockNorm_excitationOp_sub_le h f
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.one_le
  have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hn := blockNorm_nonneg p o (WithLp.ofLp f)
  have h3 : blockNorm p o (WithLp.ofLp f) ≤ blockNorm p o (WithLp.ofLp (excitationOp o ε Ψ T f)) +
      blockNorm p o (WithLp.ofLp (excitationOp o ε Ψ T f - f)) := by
    have h4 : WithLp.ofLp f = WithLp.ofLp (excitationOp o ε Ψ T f) +
        (-1 : ℂ) • WithLp.ofLp (excitationOp o ε Ψ T f - f) := by
      funext x
      simp
    conv_lhs => rw [h4]
    refine (blockNorm_add_le p o _ _).trans (le_of_eq ?_)
    rw [blockNorm_smul, norm_neg, norm_one, one_mul]
  have h5 := h1.trans (mul_le_mul_of_nonneg_right h2 hn)
  linarith

theorem excitationOp_injective : Function.Injective (excitationOp o ε Ψ T) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 := hT.blockNorm_le_excitationOp h f
  rw [hf, WithLp.ofLp_zero, blockNorm_zero, mul_zero] at h1
  ext x
  exact norm_le_zero_iff.1 ((norm_apply_le_blockNorm p o _ x).trans h1)

theorem isUnit_excitationOp : IsUnit (excitationOp o ε Ψ T) := by
  have h1 := hT.excitationOp_injective h
  have h2 : Function.Surjective (excitationOp o ε Ψ T) :=
    LinearMap.injective_iff_surjective.1 h1
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨h1, h2⟩

/-- The defining property of the vacuum functional, `ℓ(M f) = f(o)`. -/
theorem vacuumFunctional_excitationOp (f : L1 (Config X)) :
    vacuumFunctional o ε Ψ T (excitationOp o ε Ψ T f) = f o := by
  rw [vacuumFunctional, ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp,
    Ring.inverse_mul_cancel _ (hT.isUnit_excitationOp h), one_apply_eq_self]
  rfl

/-- **The vacuum functional is bounded** in the block norm, uniformly in the size of the system. -/
theorem norm_vacuumFunctional_le (f : L1 (Config X)) :
    ‖vacuumFunctional o ε Ψ T f‖ ≤ 2 * blockNorm p o (WithLp.ofLp f) := by
  obtain ⟨g, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 (hT.isUnit_excitationOp h)).2 f
  rw [hT.vacuumFunctional_excitationOp h]
  exact (norm_apply_le_blockNorm p o _ o).trans (hT.blockNorm_le_excitationOp h g)

/-- **The vacuum functional is unique**, on every subspace `L` that `M` preserves: a linear
functional with `ℓ'(M f) = a f(o)` on `L` is `a ℓ` there. -/
theorem eq_smul_vacuumFunctional {L : Submodule ℂ (L1 (Config X))}
    (hL : ∀ f ∈ L, excitationOp o ε Ψ T f ∈ L) {l : L1 (Config X) →ₗ[ℂ] ℂ} {a : ℂ}
    (hl : ∀ f ∈ L, l (excitationOp o ε Ψ T f) = a * f o) {f : L1 (Config X)} (hf : f ∈ L) :
    l f = a * vacuumFunctional o ε Ψ T f := by
  have h1 : Function.Injective
      ((excitationOp o ε Ψ T : L1 (Config X) →ₗ[ℂ] L1 (Config X)).restrict hL) := by
    intro x y hxy
    exact Subtype.ext (hT.excitationOp_injective h (congrArg Subtype.val hxy))
  obtain ⟨⟨g, hg⟩, hgf⟩ := LinearMap.injective_iff_surjective.1 h1 ⟨f, hf⟩
  have h2 : excitationOp o ε Ψ T g = f := congrArg Subtype.val hgf
  rw [← h2, hl g hg, hT.vacuumFunctional_excitationOp h]

/-- The vacuum is an eigenvector of the conjugated Hamiltonian. -/
theorem undressed_vacuum : undressed o ε Ψ T (ket o) = dressedEnergy o Ψ T • ket o := by
  have hK := h.blockNorm_conjExp_sub_le (isCentralFun_trivial T) hT.siteNorm_le hT.eq
    (WithLp.ofLp (ket o))
  have h0 : weigh o (fun I ↦ (I.card : ℝ)) (WithLp.ofLp (ket o)) = 0 := by
    funext x
    by_cases hx : x = o
    · rw [weigh, hx, (excited_eq_empty_iff o).mpr rfl, Finset.card_empty, Nat.cast_zero,
        Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    · rw [weigh, ket_apply, ite_eq_right hx, mul_zero, Pi.zero_apply]
  rw [h0, blockNorm_zero, mul_zero] at hK
  ext x
  have h2 := norm_le_zero_iff.mp ((norm_apply_le_blockNorm p o _ x).trans hK)
  rw [Pi.sub_apply, sub_eq_zero] at h2
  refine h2.trans ?_
  rw [PiLp.smul_apply, ket_apply]
  by_cases hx : x = o
  · rw [hx, h.energy_eq_zero, Complex.ofReal_zero, add_zero, smul_eq_mul]
    rfl
  · simp [hx]

omit hT in
theorem excitationOp_vacuum : excitationOp o ε Ψ T (ket o) = ket o := by
  have h1 : diag (fun x ↦ (energy ε x : ℂ)⁻¹) (ket o) = 0 := by
    rw [diag_ket, h.energy_eq_zero, Complex.ofReal_zero, inv_zero, zero_smul]
  rw [excitationOp_apply, h1, map_zero, smul_zero, sub_zero, zero_add, ket_apply, ite_eq_left rfl,
    one_smul]

/-- The vacuum functional is normalized. -/
theorem vacuumFunctional_vacuum : vacuumFunctional o ε Ψ T (ket o) = 1 := by
  conv_lhs => rw [← excitationOp_vacuum (Ψ := Ψ) (T := T) h]
  rw [hT.vacuumFunctional_excitationOp h, ket_apply, ite_eq_left rfl]

/-- The vacuum functional is a left eigenvector: `ℓ(K f) = E₀ ℓ(f)`. -/
theorem vacuumFunctional_undressed (f : L1 (Config X)) :
    vacuumFunctional o ε Ψ T (undressed o ε Ψ T f) =
      dressedEnergy o Ψ T * vacuumFunctional o ε Ψ T f := by
  set g : L1 (Config X) := diag (fun x ↦ (energy ε x : ℂ)) f with hg
  have h1 : diag (fun x ↦ (energy ε x : ℂ)⁻¹) g = f - f o • ket o := by
    ext x
    rw [diag_apply, hg, diag_apply, PiLp.sub_apply, PiLp.smul_apply, ket_apply]
    by_cases hx : x = o
    · simp [hx, h.energy_eq_zero]
    · have h3 : (energy ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.energy_pos hx).ne'
      rw [ite_eq_right hx]
      field_simp
      simp
  have h2 : g o = 0 := by
    rw [hg, diag_apply, h.energy_eq_zero, Complex.ofReal_zero, zero_mul]
  have h3 := hT.vacuumFunctional_excitationOp h g
  rw [excitationOp_apply, h1, h2, zero_smul, add_zero,
    map_sub (undressed o ε Ψ T), map_smul (undressed o ε Ψ T), hT.undressed_vacuum h] at h3
  have h4 : undressed o ε Ψ T f - f o • dressedEnergy o Ψ T • ket o -
      dressedEnergy o Ψ T • (f - f o • ket o) =
      undressed o ε Ψ T f - dressedEnergy o Ψ T • f := by module
  rw [h4, map_sub, map_smul, sub_eq_zero] at h3
  exact h3

/-- **Expectation values are bounded uniformly in the volume**: for an operator `O` supported on `s`
with norm at most `w` for the block norm, `|⟨O⟩| ≤ 2 w e^{|s|/k}`. -/
theorem norm_expectation_le {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators X s) {w : ℝ} (hw : blockOpNorm p o (ofMatrix O) ≤ w) :
    ‖expectation o ε Ψ T O‖ ≤ 2 * (w * Real.exp (s.card / k)) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have h1 : blockNorm p o (near o s T) ≤ s.card * (1 / (2 * k)) := by
    refine (blockNorm_near_le o p s T).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hT.siteNorm_le e
  have hw0 : 0 ≤ w := (blockOpNorm_nonneg p o _).trans hw
  refine (hT.norm_vacuumFunctional_le h _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (blockNorm_apply_vacuum_le p o _).trans ?_
  rw [conjExp_creation_trivial_eq hO _]
  refine (blockOpNorm_conjExp_le p o _ _).trans ?_
  have h2 := (blockOpNorm_creation_le p (.trivial o) (near o s T)).trans h1
  have h3 : 2 * blockOpNorm p o (creation (.trivial o) (near o s T)) ≤ s.card / k :=
    (mul_le_mul_of_nonneg_left h2 zero_le_two).trans (le_of_eq (by field_simp))
  gcongr

omit h hT in
/-- The Hamiltonian acts on the dressed functions as `K` on the undressed ones. -/
theorem ofMatrix_mul_exp : ofMatrix (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian) *
      NormedSpace.exp (creation (.trivial o) T) =
    NormedSpace.exp (creation (.trivial o) T) * undressed o ε Ψ T := by
  rw [ofMatrix_add, ofMatrix_diagonal, undressed, conjExp, ← mul_assoc, ← mul_assoc,
    ProductFormula.exp_mul_exp_neg, one_mul]

/-- The dressed vacuum `ψ = e^T |o⟩` is an eigenvector. -/
theorem mulVec_dressedVacuum :
    (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian) *ᵥ
        WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o)) =
      dressedEnergy o Ψ T • WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o)) := by
  funext x
  rw [← ofMatrix_apply, ← mul_apply_eq_comp, ofMatrix_mul_exp, mul_apply_eq_comp,
    hT.undressed_vacuum h, map_smul]
  rfl

/-- **The expectation value of a Hermitian Hamiltonian** is the one of its dressed vacuum
`ψ = e^T |o⟩`: `⟨ψ, ψ⟩ ⟨O⟩ = ⟨ψ, O ψ⟩`. -/
theorem expectation_eq_of_isHermitian
    (hH : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian).IsHermitian)
    (O : Matrix (Config X) (Config X) ℂ) :
    star (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o))) ⬝ᵥ
        (O *ᵥ WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o))) =
      (star (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o))) ⬝ᵥ
        WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o))) *
          expectation o ε Ψ T O := by
  set H := Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian with hHdef
  set C := NormedSpace.exp (creation (.trivial o) T) with hC
  set ψ : Config X → ℂ := WithLp.ofLp (C (ket o)) with hψ
  have hE : star (dressedEnergy o Ψ T) = dressedEnergy o Ψ T := by
    have h1 := hT.mulVec_dressedVacuum h
    rw [← hC, ← hψ, ← hHdef] at h1
    have h0 : ψ ≠ 0 := fun h0 ↦ by
      have h2 : C (ket o) = 0 := WithLp.ofLp_injective 1 h0
      have h3 : NormedSpace.exp (-creation (.trivial o) T) (C (ket o)) = ket o := by
        rw [← mul_apply_eq_comp, hC, ProductFormula.exp_neg_mul_exp, one_apply_eq_self]
      rw [h2, map_zero] at h3
      have h4 := congrArg (fun f : L1 (Config X) ↦ f o) h3
      simp [ket_apply] at h4
    have h2 : star ψ ⬝ᵥ (H *ᵥ ψ) = dressedEnergy o Ψ T * (star ψ ⬝ᵥ ψ) := by
      rw [h1, dotProduct_smul, smul_eq_mul]
    have h3 : star (star ψ ⬝ᵥ (H *ᵥ ψ)) = star ψ ⬝ᵥ (H *ᵥ ψ) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]
    have h4 : star (star ψ ⬝ᵥ ψ) = star ψ ⬝ᵥ ψ := (Matrix.star_dotProduct ψ ψ).symm
    have h5 : star ψ ⬝ᵥ ψ ≠ 0 := fun h' ↦ h0 (dotProduct_star_self_eq_zero.mp h')
    rw [h2, star_mul, h4, mul_comm] at h3
    exact mul_right_cancel₀ h5 h3
  -- The left eigenvector `f ↦ ⟨ψ, e^T f⟩` of `K`.
  set l : L1 (Config X) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ star ψ ⬝ᵥ WithLp.ofLp (C f)
      map_add' := fun f g ↦ by simp [dotProduct_add]
      map_smul' := fun a f ↦ by simp [dotProduct_smul] } with hl
  have hlK : ∀ f, l (undressed o ε Ψ T f) = dressedEnergy o Ψ T * l f := fun f ↦ by
    change star ψ ⬝ᵥ WithLp.ofLp (C (undressed o ε Ψ T f)) =
      dressedEnergy o Ψ T * star ψ ⬝ᵥ WithLp.ofLp (C f)
    have h1 : WithLp.ofLp (C (undressed o ε Ψ T f)) = H *ᵥ WithLp.ofLp (C f) := by
      funext x
      rw [← mul_apply_eq_comp, hC, ← ofMatrix_mul_exp, mul_apply_eq_comp, ofMatrix_apply]
    have h2 : star ψ ᵥ* H = dressedEnergy o Ψ T • star ψ := by
      have h3 := congrArg star (hT.mulVec_dressedVacuum h)
      rw [← hC, ← hψ, ← hHdef, Matrix.star_mulVec, hH.eq, star_smul, hE] at h3
      exact h3
    rw [h1, Matrix.dotProduct_mulVec, h2, smul_dotProduct, smul_eq_mul]
  have key := hT.eq_smul_vacuumFunctional h (L := ⊤) (l := l) (a := star ψ ⬝ᵥ ψ)
    (fun _ _ ↦ Submodule.mem_top) (fun f _ ↦ ?_)
    (f := conjExp (creation (.trivial o) T) (ofMatrix O) (ket o)) Submodule.mem_top
  · rw [expectation, ← key]
    change _ = star ψ ⬝ᵥ WithLp.ofLp (C (conjExp (creation (.trivial o) T) (ofMatrix O) (ket o)))
    congr 1
    funext x
    rw [conjExp, ← hC, ← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc, hC,
      ProductFormula.exp_mul_exp_neg, one_mul,
      mul_apply_eq_comp, ofMatrix_apply]
  · rw [excitationOp_apply, map_add, map_sub, hlK, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      sub_self, zero_add, mul_comm]
    rfl

end IsClusterSolution

/-! ### Analyticity -/

/-- The operators that are analytic along a family of couplings. -/
theorem differentiableOn_conjExp {U : Set ℂ} {T : ℂ → Config X → ℂ} (hT : DifferentiableOn ℂ T U)
    {A : ℂ → L1 (Config X) →L[ℂ] L1 (Config X)} (hA : DifferentiableOn ℂ A U) :
    DifferentiableOn ℂ (fun z ↦ conjExp (creation (.trivial o) (T z)) (A z)) U := by
  have h1 : DifferentiableOn ℂ (fun z ↦ creation (.trivial o) (T z)) U :=
    (differentiable_creation o).comp_differentiableOn hT
  have hexp : ∀ {B : ℂ → L1 (Config X) →L[ℂ] L1 (Config X)}, DifferentiableOn ℂ B U →
      DifferentiableOn ℂ (fun z ↦ NormedSpace.exp (B z)) U := fun {B} hB z hz ↦
    DifferentiableAt.comp_differentiableWithinAt (g := NormedSpace.exp) (f := B) z
      (NormedSpace.exp_analytic (𝕂 := ℂ) (B z)).differentiableAt (hB z hz)
  exact ((hexp h1.fun_neg).mul hA).mul (hexp h1)

/-- **Expectation values are analytic in the couplings**: along every analytic family of couplings
of absolute value less than one, `⟨O⟩` is analytic. -/
theorem IsWeakPerturbationIn.differentiableOn_expectation
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {U : Set ℂ} (hU : IsOpen U)
    {γ : ℂ → ι → ℂ}
    (hγ : DifferentiableOn ℂ γ U) (hγ1 : ∀ z ∈ U, ‖γ z‖ < 1)
    (O : Matrix (Config X) (Config X) ℂ) :
    DifferentiableOn ℂ
      (fun z ↦ expectation o ε (coupled Φ (γ z)) (dressing o ε Φ (γ z)) O) U := by
  have hT := h.differentiableOn_dressing hU hγ hγ1
  have hH : DifferentiableOn ℂ (fun z ↦ ofMatrix (coupled Φ (γ z)).hamiltonian) U := by
    have h1 : ∀ z, ofMatrix (coupled Φ (γ z)).hamiltonian = ∑ i, γ z i • ofMatrix (Φ.term i) :=
      fun z ↦ by simp only [LocalInteraction.hamiltonian, ofMatrix_sum, coupled_term, ofMatrix_smul]
    simp only [h1]
    exact DifferentiableOn.fun_sum fun i _ ↦
      ((differentiableOn_pi.1 hγ) i).smul (differentiableOn_const _)
  have hE : DifferentiableOn ℂ
      (fun z ↦ dressedEnergy o (coupled Φ (γ z)) (dressing o ε Φ (γ z))) U :=
    (differentiable_apply_apply (ket o) o).comp_differentiableOn (differentiableOn_conjExp hT hH)
  have hK : DifferentiableOn ℂ
      (fun z ↦ undressed o ε (coupled Φ (γ z)) (dressing o ε Φ (γ z))) U :=
    differentiableOn_conjExp hT ((differentiableOn_const _).add hH)
  have hM : DifferentiableOn ℂ
      (fun z ↦ excitationOp o ε (coupled Φ (γ z)) (dressing o ε Φ (γ z))) U :=
    ((hK.sub (hE.smul (differentiableOn_const _))).mul (differentiableOn_const _)).add
      (differentiableOn_const _)
  have hI : DifferentiableOn ℂ
      (fun z ↦ Ring.inverse (excitationOp o ε (coupled Φ (γ z)) (dressing o ε Φ (γ z)))) U :=
    hM.inverse fun z hz ↦ (h.isClusterSolution_dressing (hγ1 z hz)).isUnit_excitationOp
      (h.withCouplings (hγ1 z hz).le)
  have hO := differentiableOn_conjExp (o := o) hT (differentiableOn_const (c := ofMatrix O))
  exact (differentiable_apply_apply (ket o) o).comp_differentiableOn (hI.mul hO)

end ProductVacuum

end LGT

end
