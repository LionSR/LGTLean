/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.OperatorNorm
import Mathlib.Analysis.Matrix.PosDef
import QICLean.ManyBody.Sites.PairSwap

/-!
# Perturbations of a product of gapped one-site ground states

`LGTLean/Reduction/ProductVacuum/OperatorNorm.lean` for one-site Hamiltonians that are not given
in an eigenbasis. Every site `e` has a unit vector `Ω_e` and a matrix `h_e` with `h_e Ω_e = 0` and
`h_e ≥ Δ (1 - |Ω_e⟩⟨Ω_e|)`. A product unitary diagonalizes all `h_e` and maps a configuration to
`⊗_e Ω_e`; it changes neither the supports nor the operator norms of the terms, which is why the
bound has to be one of operator norms and not of column sums.

## Main definitions

* `LGT.ProductVacuum.IsSiteBasis` — eigenbases of the one-site Hamiltonians.
* `LGT.ProductVacuum.siteConj` — the terms in the product of these bases.

## Main results

* `LGT.ProductVacuum.exists_unitary_diagonal` — the eigenbasis of a gapped one-site Hamiltonian.
* `LGT.ProductVacuum.exists_dressed_product` — the perturbed ground state and its gap.
-/

open ManyBody
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

/-- **The eigenbasis of a gapped one-site Hamiltonian.** If `h Ω = 0` for a unit vector `Ω` and
`h ≥ Δ (1 - |Ω⟩⟨Ω|)` with `Δ > 0`, there is a unitary `U` with `U |a⟩ = Ω` for a basis state `a`
that diagonalizes `h`, with the eigenvalue zero at `a` and eigenvalues at least `Δ` elsewhere. -/
theorem exists_unitary_diagonal {n : Type*} [Fintype n] [DecidableEq n] {h : Matrix n n ℂ}
    {Ω : n → ℂ} (hΩ : star Ω ⬝ᵥ Ω = 1) (h0 : h *ᵥ Ω = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hpos : (h - (Δ : ℂ) • (1 - Matrix.vecMulVec Ω (star Ω))).PosSemidef) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, ∃ (a : n) (ε : n → ℝ),
      Uᴴ * h * U = Matrix.diagonal (fun b ↦ (ε b : ℂ)) ∧ ε a = 0 ∧ (∀ b ≠ a, Δ ≤ ε b) ∧
      U *ᵥ Pi.single a 1 = Ω := by
  have hherm : h.IsHermitian := by
    have h1 : ((Δ : ℂ) • (1 - Matrix.vecMulVec Ω (star Ω))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.conjTranspose_vecMulVec, star_star, Complex.star_def,
        Complex.conj_ofReal]
    simpa using hpos.isHermitian.add h1
  set U : Matrix n n ℂ := hherm.eigenvectorUnitary.val with hU
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hherm.eigenvectorUnitary.property
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hherm.eigenvectorUnitary.property
  set ε := hherm.eigenvalues with hε
  have hdiag : Uᴴ * h * U = Matrix.diagonal (fun b ↦ (ε b : ℂ)) := by
    have h1 := hherm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h1
    rw [Unitary.coe_star, star_star] at h1
    exact h1
  -- The components of `Ω` in the eigenbasis.
  set z := Uᴴ *ᵥ Ω with hz
  have hUz : U *ᵥ z = Ω := by rw [hz, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  have hεz : ∀ b, (ε b : ℂ) * z b = 0 := fun b ↦ by
    rw [← Matrix.mulVec_diagonal (fun b ↦ (ε b : ℂ)) z b, ← hdiag, ← Matrix.mulVec_mulVec, hUz,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, Pi.zero_apply]
  have hz1 : ∑ b, ‖z b‖ ^ 2 = 1 := by
    have h1 : star z ⬝ᵥ z = 1 := by
      rw [hz, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec, hΩ]
    have h2 : star z ⬝ᵥ z = ((∑ b, ‖z b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    exact_mod_cast h2.symm.trans h1
  have hle : ∀ b, Δ * (1 - ‖z b‖ ^ 2) ≤ ε b := fun b ↦ by
    have h1 := (hpos.conjTranspose_mul_mul_same U).diag_nonneg (i := b)
    have h2 : Uᴴ * (h - (Δ : ℂ) • (1 - Matrix.vecMulVec Ω (star Ω))) * U =
        Matrix.diagonal (fun b ↦ (ε b : ℂ)) - (Δ : ℂ) • (1 - Matrix.vecMulVec z (star z)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hz,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h2, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj', smul_eq_mul] at h1
    have h3 : (0 : ℂ) ≤ ((ε b - Δ * (1 - ‖z b‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      exact h1
    linarith [Complex.zero_le_real.mp h3]
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra! hall
    simp [hall] at hz1
  have hεa : ε a = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (hεz a)).resolve_right ha)
  have hza : ‖z a‖ ^ 2 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hz1]
      exact Finset.single_le_sum (f := fun b ↦ ‖z b‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a)
    · have h1 := hle a
      rw [hεa] at h1
      linarith [nonpos_of_mul_nonpos_right h1 hΔ]
  have hzb : ∀ b ≠ a, z b = 0 := fun b hb ↦ by
    have h1 : ‖z a‖ ^ 2 + ‖z b‖ ^ 2 ≤ ∑ c, ‖z c‖ ^ 2 := by
      rw [← Finset.sum_pair (f := fun c ↦ ‖z c‖ ^ 2) hb.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have h2 : ‖z b‖ ^ 2 ≤ 0 := by linarith
    simpa using h2
  have hzz : star (z a) * z a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hza, Complex.ofReal_one]
  refine ⟨z a • U, ?_, a, ε, ?_, hεa, fun b hb ↦ ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul, hUU]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hzz, one_smul, hdiag]
  · simpa [hzb b hb] using hle b
  · have h1 : z = z a • Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · simp [hb]
      · simp [hb, hzb b hb]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← h1, hUz]

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {ι : Type*} [Fintype ι] {S : ι → Finset E}

/-- Conjugation by a product unitary does not change the supports. -/
theorem conjTranspose_piKronecker_mul_mul_mem {U : ∀ e, Matrix (X e) (X e) ℂ}
    (hU : ∀ e, U e ∈ Matrix.unitaryGroup (X e) ℂ) {D : Finset E}
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X D) :
    (Matrix.piKronecker U)ᴴ * A * Matrix.piKronecker U ∈ supportedOperators X D := by
  have h1 := piKronecker_mul_mul_conjTranspose_mem_supportedOperators (S := D)
    (m := fun e ↦ (U e)ᴴ) (fun e _ ↦ by
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hU e)) hA
  rwa [← Matrix.conjTranspose_piKronecker, Matrix.conjTranspose_conjTranspose] at h1

/-- Conjugation by a product unitary does not change the operator norm. -/
theorem norm_conjTranspose_piKronecker_mul_mul {U : ∀ e, Matrix (X e) (X e) ℂ}
    (hU : ∀ e, U e ∈ Matrix.unitaryGroup (X e) ℂ) (A : Matrix (Config X) (Config X) ℂ) :
    ‖(Matrix.piKronecker U)ᴴ * A * Matrix.piKronecker U‖ = ‖A‖ := by
  have hW : Matrix.piKronecker U ∈ Matrix.unitaryGroup (Config X) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup hU
  rw [CStarRing.norm_mul_mem_unitary _ hW, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hW)]

/-- **An eigenbasis of every site**: unitary matrices `U_e` that diagonalize the one-site
Hamiltonians `h_e`, with the eigenvalue zero at the basis state `o_e` and eigenvalues at least `Δ`
at the others. -/
structure IsSiteBasis (h U : ∀ e, Matrix (X e) (X e) ℂ) (Δ : ℝ) (o : Config X)
    (ε : ∀ e, X e → ℝ) : Prop where
  /-- The matrices are unitary. -/
  unitary : ∀ e, U e ∈ Matrix.unitaryGroup (X e) ℂ
  /-- They diagonalize the one-site Hamiltonians. -/
  diag : ∀ e, (U e)ᴴ * h e * U e = Matrix.diagonal fun b ↦ (ε e b : ℂ)
  /-- The lowest eigenvalue is zero. -/
  vacuum : ∀ e, ε e (o e) = 0
  /-- The other eigenvalues. -/
  le : ∀ e, ∀ b ≠ o e, Δ ≤ ε e b

/-- **The terms in a product of bases**, `W† Φ_i W` with `W = ⊗_e U_e`. -/
def siteConj {U : ∀ e, Matrix (X e) (X e) ℂ} (hU : ∀ e, U e ∈ Matrix.unitaryGroup (X e) ℂ)
    (Φ : Interaction X S) : Interaction X S where
  term p := (Matrix.piKronecker U)ᴴ * Φ.term p * Matrix.piKronecker U
  mem p := conjTranspose_piKronecker_mul_mul_mem hU (Φ.mem p)

namespace IsSiteBasis

variable {h U : ∀ e, Matrix (X e) (X e) ℂ} {Δ : ℝ} {o : Config X} {ε : ∀ e, X e → ℝ}
  (hb : IsSiteBasis h U Δ o ε)
include hb

/-- **The Hamiltonian in the product of the eigenbases.** -/
theorem conj_hamiltonian (Φ : Interaction X S) :
    (Matrix.piKronecker U)ᴴ * (∑ e, Matrix.piKronecker (Pi.mulSingle e (h e)) + Φ.hamiltonian) *
        Matrix.piKronecker U =
      Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + (siteConj hb.unitary Φ).hamiltonian := by
  have hUU : ∀ e, (U e)ᴴ * U e = 1 := fun e ↦ Matrix.mem_unitaryGroup_iff'.mp (hb.unitary e)
  set W : Matrix (Config X) (Config X) ℂ := Matrix.piKronecker U with hW
  have hsite : ∀ e, Wᴴ * Matrix.piKronecker (Pi.mulSingle e (h e)) * W =
      Matrix.diagonal fun x : Config X ↦ (ε e (x e) : ℂ) := by
    intro e
    have h1 : ∀ e', (U e')ᴴ * (Pi.mulSingle e (h e) : ∀ e, Matrix (X e) (X e) ℂ) e' * U e' =
        Matrix.diagonal fun b ↦ if e' = e then (ε e' b : ℂ) else 1 := by
      intro e'
      by_cases he : e' = e
      · subst he
        simp [hb.diag]
      · simp [he, hUU]
    rw [hW, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    simp only [h1]
    rw [Matrix.piKronecker_diagonal fun e' (b : X e') ↦ if e' = e then (ε e' b : ℂ) else 1]
    congr 1
    funext x
    rw [Finset.prod_ite_eq' Finset.univ e fun e' ↦ (ε e' (x e') : ℂ), ite_eq_left]
    exact Finset.mem_univ e
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [hsite]
  congr 1
  · ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · simp [hxy, energy]
    · simp [hxy]
  · rw [Interaction.hamiltonian, Interaction.hamiltonian, Matrix.mul_sum, Matrix.sum_mul]
    rfl

/-- Terms of bounded operator norm are a weak perturbation in the product of the eigenbases. -/
theorem isWeakPerturbationL2 (hΔ : 0 < Δ) (Φ : Interaction X S) {k d : ℕ} {v : ℝ} (hk : 1 ≤ k)
    (hS : ∀ p, (S p).card ≤ k) (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d)
    (hv0 : 0 ≤ v) (hv : ∀ p, ‖Φ.term p‖ ≤ v)
    (hweak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ) :
    IsWeakPerturbationL2 o ε (siteConj hb.unitary Φ) Δ v k d where
  energy_vacuum := hb.vacuum
  le_energy := hb.le
  gap_pos := hΔ
  card_support_le := hS
  one_le := hk
  card_terms_le := hd
  nonneg := by positivity
  weak := hweak
  norm_le p := (norm_conjTranspose_piKronecker_mul_mul hb.unitary _).trans_le (hv p)

end IsSiteBasis

/-- **The ground state of a perturbed product of one-site Hamiltonians.** Let every site `e` have a
unit vector `Ω_e` and a matrix `h_e` with `h_e Ω_e = 0` and `h_e ≥ Δ (1 - |Ω_e⟩⟨Ω_e|)`, `Δ > 0`, and
let the terms `V_p` have operator norm at most `v`, supports of at most `k` sites, and at most `d`
of them at a site, with `2 e (2^{k/2} v) d (k + 1) ≤ Δ`. Then `H = Σ_e h_e + Σ_p V_p` has a simple
eigenvalue `E₀`, with an eigenvector `ψ` such that `⟨⊗_e Ω_e, ψ⟩ = 1`, and every other eigenvalue
has real part at least `Re E₀ + Δ - 2 e (2^{k/2} v) d`. The `V_p` need not be Hermitian.

The condition and the gap depend on `Δ`, `v`, `k` and `d` only: they are uniform in the number of
sites, in the number of terms, and in the dimensions of the sites. -/
theorem exists_dressed_product {Ω : ∀ e, X e → ℂ} (hΩ : ∀ e, star (Ω e) ⬝ᵥ Ω e = 1)
    {h : ∀ e, Matrix (X e) (X e) ℂ} (h0 : ∀ e, h e *ᵥ Ω e = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hpos : ∀ e, (h e - (Δ : ℂ) • (1 - Matrix.vecMulVec (Ω e) (star (Ω e)))).PosSemidef)
    (Φ : Interaction X S) {k d : ℕ} (hk : 1 ≤ k) (hS : ∀ p, (S p).card ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d) (hv0 : 0 ≤ v)
    (hv : ∀ p, ‖Φ.term p‖ ≤ v) (hweak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ)
    {H : Matrix (Config X) (Config X) ℂ}
    (hH : H = ∑ e, Matrix.piKronecker (Pi.mulSingle e (h e)) + Φ.hamiltonian) :
    ∃ (E₀ : ℂ) (ψ : Config X → ℂ), H *ᵥ ψ = E₀ • ψ ∧
      star (fun x : Config X ↦ ∏ e, Ω e (x e)) ⬝ᵥ ψ = 1 ∧
      (∀ φ, H *ᵥ φ = E₀ • φ → φ = (star (fun x : Config X ↦ ∏ e, Ω e (x e)) ⬝ᵥ φ) • ψ) ∧
      ∀ (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
        E₀.re + (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ≤ lam.re := by
  choose U hU o ε hdiag hεo hε hUo using fun e ↦ exists_unitary_diagonal (hΩ e) (h0 e) hΔ (hpos e)
  have hb : IsSiteBasis h U Δ o ε := ⟨hU, hdiag, hεo, hε⟩
  set W : Matrix (Config X) (Config X) ℂ := Matrix.piKronecker U with hW
  have hWmem : W ∈ Matrix.unitaryGroup (Config X) ℂ := Matrix.piKronecker_mem_unitaryGroup hU
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWmem
  have hWW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWmem
  have hWo : W *ᵥ Pi.single o 1 = fun x ↦ ∏ e, Ω e (x e) := by
    have h1 : (Pi.single o 1 : Config X → ℂ) =
        fun y ↦ ∏ e, (Pi.single (o e) 1 : X e → ℂ) (y e) := by
      funext y
      simp only [Pi.single_apply, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]
    rw [h1, hW, Matrix.piKronecker_mulVec_prod]
    simp only [hUo]
  -- The component on the vacuum is the overlap with the product state.
  have hcomp : ∀ φ : Config X → ℂ,
      (Wᴴ *ᵥ φ) o = star (fun x : Config X ↦ ∏ e, Ω e (x e)) ⬝ᵥ φ := fun φ ↦ by
    rw [← hWo, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Pi.single_star, star_one,
      single_one_dotProduct]
  have hconj : Wᴴ * H * W = Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) +
      (siteConj hU Φ).hamiltonian := by rw [hH, hW, hb.conj_hamiltonian]
  have hL2 := hb.isWeakPerturbationL2 hΔ Φ hk hS hd hv0 hv hweak
  obtain ⟨E₀, ψ, hψ⟩ := hL2.exists_isDressedVacuum (Q := ℤ) (q := fun _ ↦ 0)
    (fun _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  rw [← hconj] at hψ
  -- Eigenvectors in the two bases.
  have hto : ∀ (lam : ℂ) (φ : Config X → ℂ), H *ᵥ φ = lam • φ →
      (Wᴴ * H * W) *ᵥ (Wᴴ *ᵥ φ) = lam • Wᴴ *ᵥ φ := fun lam φ hφ ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hWW', Matrix.mul_one, ← Matrix.mulVec_mulVec, hφ,
      Matrix.mulVec_smul]
  have hback : ∀ φ : Config X → ℂ, W *ᵥ (Wᴴ *ᵥ φ) = φ := fun φ ↦ by
    rw [Matrix.mulVec_mulVec, hWW', Matrix.one_mulVec]
  refine ⟨E₀, W *ᵥ ψ, ?_, ?_, fun φ hφ ↦ ?_, fun lam φ hφ hHφ hne ↦ ?_⟩
  · have h1 := congrArg (W *ᵥ ·) hψ.mulVec_eq
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW', Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
  · rw [← hcomp, Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec, hψ.apply_vacuum]
  · have h1 := congrArg (W *ᵥ ·) (hψ.eq_smul _ (hto E₀ φ hφ))
    simp only [hback, Matrix.mulVec_smul, hcomp] at h1
    exact h1
  · refine hψ.gap lam (Wᴴ *ᵥ φ) (fun h1 ↦ hφ ?_) (hto lam φ hHφ) hne
    rw [← hback φ, h1, Matrix.mulVec_zero]

end ProductVacuum

end LGT

end
