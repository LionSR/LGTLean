/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SignedIsingLocality

/-!
# Quantum Ising models on a part of a graph

`H_x = b Σ_p (1 - F_p) - Σ_e x_e σ_{src e} σ_{dst e}`. Let the couplings `x_e` vanish outside of a
subgraph with the vertices `W`. Then the ground state is the product of that of the model on the
subgraph and of the states `Σ_σ |σ⟩` at the other vertices. So the mean of an operator `A` on `W` is
the same in both models (`LGT.Ising.groundMean_extendMatrix`).

With `LGT.Ising.exists_change_le` the means of local operators in two different large graphs, that
agree in a large region, can be compared: switch off the couplings outside of the region in both.

This file mentions no gauge theory; it belongs in QICLean.
-/

open LGT.GroupElement (sgn)
open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}

/-! ### The ground state is positive -/

/-- The top eigenvector has one sign, if the matrix is nonnegative outside the diagonal and
connects all indices. -/
theorem exists_sign_eigenfunction {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hM : M.IsHermitian) {i₀ : X} (hpos : ∀ x y, x ≠ y → 0 ≤ M x y)
    (hlt : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)
    (hne : ∀ x, hM.eigenfunction i₀ x ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ x, 0 < r * hM.eigenfunction i₀ x := by
  set v := hM.eigenfunction i₀ with hv
  have h1 := hM.eq_of_le_energy hlt (f := fun x ↦ |v x|) (by
    refine (le_of_eq ?_).trans (Matrix.IsHermitian.energy_le_abs hpos v)
    rw [hv, hM.energy_eigenfunction]
    simp only [sq_abs])
  set r := hM.realCoefficient (fun x ↦ |v x|) i₀
  have h2 : ∀ x, 0 < r * v x := fun x ↦ by
    rw [← h1 x]
    exact abs_pos.2 (hne x)
  exact ⟨r, fun h ↦ by have := h2 i₀; rw [h, zero_mul] at this; exact lt_irrefl _ this, h2⟩

/-- **The ground state is positive** up to a factor. -/
theorem exists_groundVector_eq (x : E → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (w : (V → ℤ₂) → ℝ) (r : ℝ), r ≠ 0 ∧ (∀ U, 0 < r * w U) ∧
      WithLp.ofLp (groundVector src dst x b) = fun U ↦ (w U : ℂ) := by
  have hM := isHermitian_graphMatrix (src := src) (dst := dst) (couplingSign x) (fun e ↦ |x e|) b
  obtain ⟨h1, h2, -⟩ := graphMatrix_top (src := src) (dst := dst) (couplingSign x)
    (fun e ↦ |x e|) hb (Finite.exists_max hM.eigenvalues).choose_spec
  obtain ⟨r, hr, h3⟩ := exists_sign_eigenfunction hM (graphMatrix_nonneg _ _ hb.le) h1 h2
  exact ⟨_, r, hr, h3, rfl⟩

/-- The ground state is an eigenvector. No gap is needed here. -/
theorem isingEnergy_mulVec_groundVector (x : E → ℝ) (b : ℝ) :
    isingEnergy src dst x b *ᵥ WithLp.ofLp (groundVector src dst x b) =
      (groundLevel src dst x b : ℂ) • WithLp.ofLp (groundVector src dst x b) := by
  have hM := isHermitian_graphMatrix (src := src) (dst := dst) (couplingSign x) (fun e ↦ |x e|) b
  set i₀ := (Finite.exists_max hM.eigenvalues).choose with hi₀
  have h1 : WithLp.ofLp (groundVector src dst x b) = fun U ↦ (hM.eigenfunction i₀ U : ℂ) := rfl
  have h2 : groundLevel src dst x b = -hM.eigenvalues i₀ - ∑ e, |x e| := rfl
  have h3 : (graphMatrix src dst (couplingSign x) (fun e ↦ |x e|) b).map ((↑) : ℝ → ℂ) *ᵥ
      (fun U ↦ (hM.eigenfunction i₀ U : ℂ)) =
        (hM.eigenvalues i₀ : ℂ) • fun U ↦ (hM.eigenfunction i₀ U : ℂ) := funext fun U ↦ by
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (hM.mulVec_eigenfunction i₀) U)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h2 ⊢
    push_cast at h2
    exact h2
  rw [h1, h2, isingEnergy_eq, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, h3]
  push_cast
  module

theorem isingEnergy_mulVec (x : E → ℝ) (b : ℝ) (f : (V → ℤ₂) → ℂ) (U : V → ℤ₂) :
    (isingEnergy src dst x b *ᵥ f) U = ∑ p, (b : ℂ) * (f U - f (flipVertex p U)) +
      ∑ e, ((-x e : ℝ) : ℂ) * ((sgn (U (src e)) * sgn (U (dst e)) : ℝ) : ℂ) * f U := by
  have h1 : ∀ p, (flipVertexMatrix p *ᵥ f) U = f (flipVertex p U) := fun p ↦ by
    simp [mulVec, dotProduct, flipVertexMatrix]
  rw [isingEnergy, add_mulVec, sum_mulVec, sum_mulVec, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  congr 1
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply, h1, smul_eq_mul]
  · refine sum_congr rfl fun e _ ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, pairMatrix, mulVec_diagonal, smul_eq_mul, mul_assoc]

/-! ### Subgraphs -/

section Subgraph

variable {W E' : Type*} [Fintype W] [DecidableEq W] [Fintype E'] {src' dst' : E' → W}

/-- An operator on the vertices of a subgraph as an operator on all vertices. -/
def extendMatrix (ι : W → V) (A : Matrix (Config fun _ : W ↦ ℤ₂) (Config fun _ : W ↦ ℤ₂) ℂ) :
    Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ :=
  open scoped Classical in
  .of fun U U' ↦ if ∀ v, v ∉ Set.range ι → U v = U' v then A (U ∘ ι) (U' ∘ ι) else 0

theorem extendMatrix_mulVec {ι : W → V} (hι : Function.Injective ι)
    (A : Matrix (Config fun _ : W ↦ ℤ₂) (Config fun _ : W ↦ ℤ₂) ℂ) (h : (W → ℤ₂) → ℂ)
    (U : V → ℤ₂) : (extendMatrix ι A *ᵥ fun U ↦ h (U ∘ ι)) U = (A *ᵥ h) (U ∘ ι) := by
  classical
  simp only [mulVec, dotProduct, extendMatrix, of_apply, ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij' (fun u _ ↦ Function.extend ι u U) (fun U' _ ↦ U' ∘ ι) (fun u _ ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun u _ ↦ Function.extend_comp hι u U) (fun U' hU' ↦ ?_) fun u _ ↦ ?_
  · refine mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩
    rw [Function.extend_apply' _ _ _ hv]
  · funext v
    by_cases hv : v ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hv
      rw [hι.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hv]
      exact (mem_filter.1 hU').2 v hv
  · rw [Function.extend_comp hι]

/-- Sums over the configurations of functions of the restriction. -/
theorem exists_sum_comp_eq {ι : W → V} (hι : Function.Injective ι) :
    ∃ N : ℕ, 0 < N ∧ ∀ G : (W → ℤ₂) → ℂ, ∑ U : V → ℤ₂, G (U ∘ ι) = N * ∑ u, G u := by
  classical
  refine ⟨#{U : V → ℤ₂ | U ∘ ι = 1}, card_pos.2 ⟨1, by simp⟩, fun G ↦ ?_⟩
  have h1 : ∀ u : W → ℤ₂, #{U : V → ℤ₂ | U ∘ ι = u} = #{U : V → ℤ₂ | U ∘ ι = 1} := fun u ↦ by
    set T : V → ℤ₂ := Function.extend ι u 1 with hT
    have h2 : T ∘ ι = u := Function.extend_comp hι u 1
    refine card_bij' (fun U _ ↦ T⁻¹ * U) (fun U _ ↦ T * U) (fun U hU ↦ ?_) (fun U hU ↦ ?_)
      (fun U _ ↦ by simp) (fun U _ ↦ by simp)
    · have h3 := (mem_filter.1 hU).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change (T ∘ ι)⁻¹ * U ∘ ι = 1
      rw [h2, h3, inv_mul_cancel]
    · have h3 := (mem_filter.1 hU).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      change T ∘ ι * U ∘ ι = u
      rw [h2, h3, mul_one]
  rw [← sum_fiberwise univ (fun U : V → ℤ₂ ↦ U ∘ ι), mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_congr rfl fun U hU ↦ by rw [(mem_filter.1 hU).2], sum_const, h1, nsmul_eq_mul]

/-- **The mean of an operator on a subgraph**, if the couplings outside of it vanish. -/
theorem groundMean_extendMatrix {K x : E → ℝ} {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    (h : HasFerroGap src dst K b g) (hx : ∀ e, |x e| ≤ K e) {ι : W → V}
    (hι : Function.Injective ι) {φ : E' → E} (hφ : Function.Injective φ)
    (hs : ∀ e, src (φ e) = ι (src' e)) (hd : ∀ e, dst (φ e) = ι (dst' e))
    (h0 : ∀ e, e ∉ Set.range φ → x e = 0)
    (A : Matrix (Config fun _ : W ↦ ℤ₂) (Config fun _ : W ↦ ℤ₂) ℂ) :
    groundMean src dst x b (extendMatrix ι A) = groundMean src' dst' (x ∘ φ) b A := by
  classical
  obtain ⟨hgap, hline, hnorm⟩ := isGapped_isingEnergy hb hg h hx
  obtain ⟨w, r, hr, hw, hwv⟩ := exists_groundVector_eq (src := src) (dst := dst) x hb
  obtain ⟨w', r', hr', hw', hwv'⟩ := exists_groundVector_eq (src := src') (dst := dst') (x ∘ φ) hb
  set u : (W → ℤ₂) → ℂ := WithLp.ofLp (groundVector src' dst' (x ∘ φ) b) with hu
  set f : (V → ℤ₂) → ℂ := fun U ↦ u (U ∘ ι) with hf
  set E₀' := groundLevel src' dst' (x ∘ φ) b
  -- the product state is an eigenvector
  have hfE : isingEnergy src dst x b *ᵥ f = (E₀' : ℂ) • f := funext fun U ↦ by
    have h1 := congrFun (isingEnergy_mulVec_groundVector (src := src') (dst := dst') (x ∘ φ) b)
      (U ∘ ι)
    rw [isingEnergy_mulVec] at h1
    rw [isingEnergy_mulVec, Pi.smul_apply]
    refine Eq.trans ?_ h1
    congr 1
    · rw [← sum_subset (subset_univ (univ.image ι)) fun p _ hp ↦ ?_, sum_image hι.injOn]
      · refine sum_congr rfl fun q _ ↦ ?_
        have h2 : flipVertex (ι q) U ∘ ι = flipVertex q (U ∘ ι) := funext fun a ↦ by
          by_cases ha : a = q
          · subst ha
            simp [flipVertex]
          · simp [flipVertex, ha, hι.ne ha]
        rw [hf]
        dsimp only
        rw [h2]
      · have h2 : flipVertex p U ∘ ι = U ∘ ι := funext fun a ↦
          Function.update_of_ne (fun h ↦ hp (mem_image.2 ⟨a, mem_univ _, h⟩)) _ _
        rw [hf]
        dsimp only
        rw [h2, sub_self, mul_zero]
    · rw [← sum_subset (subset_univ (univ.image φ)) fun e _ he ↦ ?_, sum_image hφ.injOn]
      · refine sum_congr rfl fun e _ ↦ ?_
        rw [hs, hd]
        rfl
      · rw [h0 e fun ⟨e', he'⟩ ↦ he (mem_image.2 ⟨e', mem_univ _, he'⟩)]
        simp
  set F : EuclideanSpace ℂ (Config fun _ : V ↦ ℤ₂) := WithLp.toLp 2 f with hF
  set Ω := groundVector src dst x b with hΩ
  -- it is not orthogonal to the ground state
  have hinner : ⟪Ω, F⟫_ℂ ≠ 0 := by
    have h1 : ⟪Ω, F⟫_ℂ = ((∑ U, w U * w' (U ∘ ι) : ℝ) : ℂ) := by
      rw [PiLp.inner_apply]
      push_cast
      refine sum_congr rfl fun U _ ↦ ?_
      have h2 : Ω U = (w U : ℂ) := congrFun hwv U
      have h3 : F U = (w' (U ∘ ι) : ℂ) := congrFun hwv' (U ∘ ι)
      rw [h2, h3, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [h1, Complex.ofReal_ne_zero]
    have h2 : 0 < ∑ U, (r * w U) * (r' * w' (U ∘ ι)) :=
      sum_pos (fun U _ ↦ mul_pos (hw U) (hw' _)) univ_nonempty
    have h3 : ∑ U, (r * w U) * (r' * w' (U ∘ ι)) = r * r' * ∑ U, w U * w' (U ∘ ι) := by
      rw [mul_sum]
      exact sum_congr rfl fun U _ ↦ by ring
    rw [h3] at h2
    exact right_ne_zero_of_mul h2.ne'
  have hH : (isingEnergy src dst x b).IsHermitian := by
    rw [isingEnergy]
    exact IsHermitian.add (isSelfAdjoint_sum _ fun p _ ↦ isHermitian_real_smul
      (isHermitian_one.sub (isHermitian_flipVertexMatrix p)) b)
      (isSelfAdjoint_sum _ fun e _ ↦ isHermitian_real_smul (isHermitian_pairMatrix _ _) _)
  have hFmem : F ∈ groundSpace (isingEnergy src dst x b) (groundLevel src dst x b) := by
    have hΩmem : Ω ∈ groundSpace (isingEnergy src dst x b) (groundLevel src dst x b) := by
      rw [hline]; exact Submodule.mem_span_singleton_self _
    have h1 : toEuclideanLin (isingEnergy src dst x b) F = (E₀' : ℂ) • F :=
      WithLp.ofLp_injective 2 hfE
    have h2 := (isSymmetric_toEuclideanLin_iff.2 hH) Ω F
    rw [mem_groundSpace_iff.1 hΩmem, h1, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h2
    have h3 := mul_right_cancel₀ hinner h2
    rw [mem_groundSpace_iff, h1, h3]
  rw [hline] at hFmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hFmem
  -- the means
  obtain ⟨N, hN, hsum⟩ := exists_sum_comp_eq (V := V) hι
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have e1 : ⟪F, toEuclideanLin (extendMatrix ι A) F⟫_ℂ =
      N * groundMean src' dst' (x ∘ φ) b A := by
    rw [groundMean, PiLp.inner_apply, PiLp.inner_apply, ← hsum]
    refine sum_congr rfl fun U _ ↦ ?_
    have h1 : (toEuclideanLin (extendMatrix ι A) F) U = (A *ᵥ u) (U ∘ ι) :=
      extendMatrix_mulVec hι A u U
    rw [h1]
    rfl
  have e2 : ⟪F, F⟫_ℂ = N := by
    obtain hu1 : ‖groundVector src' dst' (x ∘ φ) b‖ = 1 := by
      have hM := isHermitian_graphMatrix (src := src') (dst := dst') (couplingSign (x ∘ φ))
        (fun e ↦ |(x ∘ φ) e|) b
      have h1 := hM.sum_eigenfunction_mul (Finite.exists_max hM.eigenvalues).choose
        (Finite.exists_max hM.eigenvalues).choose
      rw [ite_eq_left rfl] at h1
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← h1]
      refine sum_congr rfl fun U _ ↦ ?_
      rw [groundVector, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    have h1 : ⟪groundVector src' dst' (x ∘ φ) b, groundVector src' dst' (x ∘ φ) b⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu1]; simp
    rw [PiLp.inner_apply] at h1 ⊢
    refine Eq.trans ?_ ((hsum _).trans ((congrArg _ h1).trans (mul_one _)))
    rfl
  rw [← hc] at e1 e2
  rw [inner_smul_left, map_smul, inner_smul_right] at e1
  rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at e2
  have e3 : (starRingEnd ℂ) c * c = N := by simpa using e2
  refine mul_left_cancel₀ hN' (Eq.trans ?_ e1)
  rw [← mul_assoc, e3]
  rfl

end Subgraph

end LGT.Ising
