/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SignedIsingBox

/-!
# Quantum Ising models with real couplings: changes of the signs of the spins

`H_x = b Σ_p (1 - F_p) - Σ_e x_e σ_{src e} σ_{dst e}` on a finite graph. For signs `k_v = ±1` at the
vertices the couplings `x_e` and `k_{src e} k_{dst e} x_e` describe the same model, up to a change
of the signs of the spins. Let `F_S` be the flip of the spins in `S`, and `B_Q` the product of the
`σ_{src e} σ_{dst e}` over `e ∈ Q` (`LGT.Ising.loopMatrix` is `F_S B_Q`). Then

`Π_{e ∈ Q} sign_e · ⟨F_S B_Q⟩`

is the same for both (`LGT.Ising.signedLoopMean_gauge`), with the signs of the couplings of the
respective model. Only the products of the signs along closed paths matter.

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

/-! ### The ground state is the positive eigenvector -/

/-- On a finite graph there is always some gap. -/
theorem exists_isGapped_isingEnergy (x : E → ℝ) {b : ℝ} (hb : 0 < b) : ∃ g : ℝ, 0 < g ∧
    IsGapped (isingEnergy src dst x b) (groundLevel src dst x b) g ∧
      groundSpace (isingEnergy src dst x b) (groundLevel src dst x b) =
        Submodule.span ℂ {groundVector src dst x b} ∧ ‖groundVector src dst x b‖ = 1 := by
  classical
  have hM := isHermitian_graphMatrix (src := src) (dst := dst) (couplingSign x) (fun e ↦ |x e|) b
  set i₀ := (Finite.exists_max hM.eigenvalues).choose with hi₀
  have h1 := (graphMatrix_top (src := src) (dst := dst) (couplingSign x) (fun e ↦ |x e|) hb
    (Finite.exists_max hM.eigenvalues).choose_spec).1
  obtain ⟨g, hg, h2⟩ : ∃ g : ℝ, 0 < g ∧ ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ hM.eigenvalues i₀ - g := by
    by_cases hne : ({i | i ≠ i₀} : Finset (V → ℤ₂)).Nonempty
    · obtain ⟨j, hj, h2⟩ := exists_max_image _ hM.eigenvalues hne
      refine ⟨hM.eigenvalues i₀ - hM.eigenvalues j, sub_pos.2 (h1 j (mem_filter.1 hj).2),
        fun i hi ↦ ?_⟩
      have := h2 i (mem_filter.2 ⟨mem_univ _, hi⟩)
      linarith
    · exact ⟨1, one_pos, fun i hi ↦ (hne ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩).elim⟩
  refine ⟨g, hg, ?_⟩
  rw [isingEnergy_eq]
  exact isGapped_neg_map _ hg h2 _

theorem isHermitian_isingEnergy (x : E → ℝ) (b : ℝ) : (isingEnergy src dst x b).IsHermitian :=
  IsHermitian.add (isSelfAdjoint_sum _ fun p _ ↦ isHermitian_real_smul
    (isHermitian_one.sub (isHermitian_flipVertexMatrix p)) b)
    (isSelfAdjoint_sum _ fun _ _ ↦ isHermitian_real_smul (isHermitian_pairMatrix _ _) _)

/-- **An eigenvector that is positive up to a factor is the ground state.** -/
theorem exists_eq_smul_groundVector {x : E → ℝ} {b E₁ : ℝ} (hb : 0 < b) {w : (V → ℤ₂) → ℝ} {r : ℝ}
    (hw : ∀ U, 0 < r * w U) (hE : isingEnergy src dst x b *ᵥ (fun U ↦ (w U : ℂ)) =
      (E₁ : ℂ) • fun U ↦ (w U : ℂ)) :
    ∃ c : ℂ, (fun U ↦ (w U : ℂ)) = c • WithLp.ofLp (groundVector src dst x b) := by
  obtain ⟨g, -, -, hline, -⟩ := exists_isGapped_isingEnergy (src := src) (dst := dst) x hb
  obtain ⟨w₀, r₀, hr₀, hw₀, hwv⟩ := exists_groundVector_eq (src := src) (dst := dst) x hb
  set F : EuclideanSpace ℂ (Config fun _ : V ↦ ℤ₂) := WithLp.toLp 2 fun U ↦ (w U : ℂ) with hF
  set Ω := groundVector src dst x b with hΩ
  have hinner : ⟪Ω, F⟫_ℂ ≠ 0 := by
    have h1 : ⟪Ω, F⟫_ℂ = ((∑ U, w₀ U * w U : ℝ) : ℂ) := by
      rw [PiLp.inner_apply]
      push_cast
      refine sum_congr rfl fun U _ ↦ ?_
      have h2 : Ω U = (w₀ U : ℂ) := congrFun hwv U
      have h3 : F U = (w U : ℂ) := rfl
      rw [h2, h3, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [h1, Complex.ofReal_ne_zero]
    have h2 : 0 < ∑ U, (r₀ * w₀ U) * (r * w U) :=
      sum_pos (fun U _ ↦ mul_pos (hw₀ U) (hw _)) univ_nonempty
    have h3 : ∑ U, (r₀ * w₀ U) * (r * w U) = r₀ * r * ∑ U, w₀ U * w U := by
      rw [mul_sum]
      exact sum_congr rfl fun U _ ↦ by ring
    rw [h3] at h2
    exact right_ne_zero_of_mul h2.ne'
  have hFmem : F ∈ groundSpace (isingEnergy src dst x b) (groundLevel src dst x b) := by
    have hΩmem : Ω ∈ groundSpace (isingEnergy src dst x b) (groundLevel src dst x b) := by
      rw [hline]; exact Submodule.mem_span_singleton_self _
    have h1 : toEuclideanLin (isingEnergy src dst x b) F = (E₁ : ℂ) • F :=
      WithLp.ofLp_injective 2 hE
    have h2 := (isSymmetric_toEuclideanLin_iff.2
      (isHermitian_isingEnergy (src := src) (dst := dst) x b)) Ω F
    rw [mem_groundSpace_iff.1 hΩmem, h1, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h2
    have h3 := mul_right_cancel₀ hinner h2
    rw [mem_groundSpace_iff, h1, h3]
  rw [hline] at hFmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hFmem
  exact ⟨c, congrArg WithLp.ofLp hc.symm⟩

/-- The mean in terms of any multiple of the ground state. -/
theorem groundMean_mul_sum {x : E → ℝ} {b : ℝ} {f : (V → ℤ₂) → ℂ} {c : ℂ}
    (hf : f = c • WithLp.ofLp (groundVector src dst x b)) (hb : 0 < b)
    (A : Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ) :
    ∑ U, (starRingEnd ℂ) (f U) * (A *ᵥ f) U =
      groundMean src dst x b A * ∑ U, (starRingEnd ℂ) (f U) * f U := by
  obtain ⟨g, -, -, -, hnorm⟩ := exists_isGapped_isingEnergy (src := src) (dst := dst) x hb
  set Ω := groundVector src dst x b with hΩ
  have h1 : ∑ U, (starRingEnd ℂ) (Ω U) * Ω U = 1 := by
    have h2 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
    rw [← h2, PiLp.inner_apply]
    exact sum_congr rfl fun U _ ↦ by rw [RCLike.inner_apply, mul_comm]
  have h2 : groundMean src dst x b A =
      ∑ U, (starRingEnd ℂ) (Ω U) * (A *ᵥ WithLp.ofLp Ω) U := by
    rw [groundMean, PiLp.inner_apply]
    exact sum_congr rfl fun U _ ↦ by rw [RCLike.inner_apply, mul_comm]; rfl
  have h3 : ∀ U, (starRingEnd ℂ) (f U) * (A *ᵥ f) U =
      (starRingEnd ℂ) c * c * ((starRingEnd ℂ) (Ω U) * (A *ᵥ WithLp.ofLp Ω) U) := fun U ↦ by
    rw [hf, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    ring
  have h4 : ∀ U, (starRingEnd ℂ) (f U) * f U =
      (starRingEnd ℂ) c * c * ((starRingEnd ℂ) (Ω U) * Ω U) := fun U ↦ by
    rw [hf, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  simp only [h3, h4]
  rw [← mul_sum, ← mul_sum, h1, ← h2]
  ring

/-! ### Loops -/

/-- The configuration with the spins in `S` flipped. -/
def flipSet (S : Finset V) (U : V → ℤ₂) : V → ℤ₂ :=
  fun v ↦ if v ∈ S then Multiplicative.ofAdd 1 * U v else U v

theorem flipSet_flipSet (S : Finset V) (U : V → ℤ₂) : flipSet S (flipSet S U) = U := by
  have h0 : ∀ g : ℤ₂, Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * g) = g := by decide
  funext v
  by_cases h : v ∈ S <;> simp [flipSet, h, h0]

/-- The product of the spins at the ends of the links in `Q`. -/
def pairProduct (src dst : E → V) (Q : Finset E) (U : V → ℤ₂) : ℝ :=
  ∏ e ∈ Q, (sgn (U (src e)) * sgn (U (dst e)))

theorem pairProduct_eq (Q : Finset E) (U : V → ℤ₂) :
    pairProduct src dst Q U = 1 ∨ pairProduct src dst Q U = -1 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [pairProduct]
  | insert e Q he ih =>
    rw [pairProduct, prod_insert he]
    rcases ih with h | h <;> rw [pairProduct] at h <;> rw [h] <;>
      rcases GroupElement.sgn_eq (U (src e)) with h1 | h1 <;> rcases GroupElement.sgn_eq (U (dst e))
          with h2 | h2 <;>
        rw [h1, h2] <;> norm_num

/-- **The operator `F_S B_Q`**: first the product of the pairs of spins, then the flips. -/
def loopMatrix (src dst : E → V) (S : Finset V) (Q : Finset E) :
    Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ :=
  .of fun U U' ↦ if U' = flipSet S U then (pairProduct src dst Q U' : ℂ) else 0

theorem loopMatrix_mulVec (S : Finset V) (Q : Finset E) (f : (V → ℤ₂) → ℂ) (U : V → ℤ₂) :
    (loopMatrix src dst S Q *ᵥ f) U = pairProduct src dst Q (flipSet S U) * f (flipSet S U) := by
  simp [mulVec, dotProduct, loopMatrix]

theorem norm_loopMatrix_le (S : Finset V) (Q : Finset E) : ‖loopMatrix src dst S Q‖ ≤ 1 := by
  have h1 : star (loopMatrix src dst S Q) * loopMatrix src dst S Q = 1 := by
    ext U U'
    rw [Matrix.mul_apply, sum_eq_single (flipSet S U)]
    · rw [Matrix.star_apply, loopMatrix, of_apply, of_apply, flipSet_flipSet, ite_eq_left rfl,
        Matrix.one_apply]
      by_cases h : U = U'
      · rw [ite_eq_left h.symm, ite_eq_left h, ← h]
        rcases pairProduct_eq (src := src) (dst := dst) Q U with h2 | h2 <;> rw [h2] <;> simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    · intro W _ hW
      rw [Matrix.star_apply, loopMatrix, of_apply, ite_eq_right, star_zero, zero_mul]
      intro h
      exact hW (by rw [h, flipSet_flipSet])
    · exact fun h ↦ (h (mem_univ _)).elim
  have h2 : ‖loopMatrix src dst S Q‖ * ‖loopMatrix src dst S Q‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1]
    exact norm_one.le
  nlinarith [norm_nonneg (loopMatrix src dst S Q)]

theorem loopMatrix_mem (S : Finset V) (Q : Finset E) {Z : Finset V} (hS : S ⊆ Z)
    (hQ : ∀ e ∈ Q, src e ∈ Z ∧ dst e ∈ Z) :
    loopMatrix src dst S Q ∈ supportedOperators (fun _ : V ↦ ℤ₂) Z := by
  have h1 : ∀ x y : V → ℤ₂, (∀ a ∉ Z, x a = y a) →
      (y = flipSet S x ↔ ∀ a ∈ Z, y a = flipSet S x a) := fun x y h ↦ by
    refine ⟨fun h2 a _ ↦ by rw [← h2], fun h2 ↦ funext fun a ↦ ?_⟩
    by_cases ha : a ∈ Z
    · exact h2 a ha
    · rw [flipSet, ite_eq_right fun h' ↦ ha (hS h'), h a ha]
  refine mem_supportedOperators_iff.2 ⟨fun x y ⟨a, ha, hne⟩ ↦ ite_eq_right fun h ↦ hne ?_,
    fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [h, flipSet, ite_eq_right fun h' ↦ ha (hS h')]
  · refine if_congr ?_ ?_ rfl
    · rw [h1 x y hxy, h1 x' y' hxy']
      refine forall₂_congr fun a ha ↦ ?_
      rw [hy a ha, flipSet, flipSet, hx a ha]
    · congr 1
      exact prod_congr rfl fun e he ↦ by rw [hy _ (hQ e he).1, hy _ (hQ e he).2]

/-- The operators `F_S B_Q` on a subgraph. -/
theorem extendMatrix_loopMatrix {W E' : Type*} [Fintype W] [DecidableEq W] [Fintype E']
    {src' dst' : E' → W} {ι : W → V} (hι : Function.Injective ι) {φ : E' → E}
    (hφ : Function.Injective φ) (hs : ∀ e, src (φ e) = ι (src' e))
    (hd : ∀ e, dst (φ e) = ι (dst' e)) (S : Finset W) (Q : Finset E') :
    extendMatrix ι (loopMatrix src' dst' S Q) =
      loopMatrix src dst (S.map ⟨ι, hι⟩) (Q.map ⟨φ, hφ⟩) := by
  classical
  ext U U'
  have h2 : flipSet (S.map ⟨ι, hι⟩) U ∘ ι = flipSet S (U ∘ ι) := funext fun a ↦ by
    simp [flipSet]
  have h1 : U' = flipSet (S.map ⟨ι, hι⟩) U ↔ (∀ v, v ∉ Set.range ι → U v = U' v) ∧
      U' ∘ ι = flipSet S (U ∘ ι) := by
    constructor
    · rintro rfl
      refine ⟨fun v hv ↦ ?_, h2⟩
      rw [flipSet, ite_eq_right]
      rintro h
      obtain ⟨a, -, rfl⟩ := mem_map.1 h
      exact hv ⟨a, rfl⟩
    · rintro ⟨h3, h4⟩
      funext v
      by_cases hv : v ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hv
        exact (congrFun h4 a).trans (congrFun h2 a).symm
      · rw [← h3 v hv, flipSet, ite_eq_right]
        rintro h
        obtain ⟨a, -, rfl⟩ := mem_map.1 h
        exact hv ⟨a, rfl⟩
  have h3 : pairProduct src dst (Q.map ⟨φ, hφ⟩) U' = pairProduct src' dst' Q (U' ∘ ι) := by
    rw [pairProduct, prod_map]
    refine prod_congr rfl fun e _ ↦ ?_
    change sgn (U' (src (φ e))) * sgn (U' (dst (φ e))) = _
    rw [hs, hd]
    rfl
  rw [extendMatrix, loopMatrix, loopMatrix, of_apply, of_apply, of_apply, h3]
  by_cases h4 : ∀ v, v ∉ Set.range ι → U v = U' v
  · rw [ite_eq_left h4]
    refine if_congr ?_ rfl rfl
    rw [h1, and_iff_right h4]
  · rw [ite_eq_right h4, ite_eq_right fun h ↦ h4 (h1.1 h).1]

/-! ### Changes of the signs of the spins -/

variable (src dst) in
/-- **The mean of `F_S B_Q` with the signs of the couplings in `Q`**, for the couplings `a J_e`. -/
def signedLoopMean (J : E → ℤˣ) (a b : ℝ) (S : Finset V) (Q : Finset E) : ℂ :=
  ((∏ e ∈ Q, sgnR (J e) : ℝ) : ℂ) *
    groundMean src dst (fun e ↦ a * sgnR (J e)) b (loopMatrix src dst S Q)

/-- The change of the signs of the spins. -/
def signShift (k : V → ℤˣ) (U : V → ℤ₂) : V → ℤ₂ := fun v ↦ signEquiv.symm (k v) * U v

theorem signR_signShift (k : V → ℤˣ) (U : V → ℤ₂) (v : V) :
    sgn (signShift k U v) = sgnR (k v) * sgn (U v) := by
  rw [signShift, sgn, signEquiv_mul, Equiv.apply_symm_apply, sgn, sgnR]
  push_cast
  rfl

theorem signShift_signShift (k : V → ℤˣ) (U : V → ℤ₂) : signShift k (signShift k U) = U := by
  have h0 : ∀ (u : ℤˣ) (g : ℤ₂), signEquiv.symm u * (signEquiv.symm u * g) = g := by decide
  exact funext fun v ↦ h0 _ _

/-- **Only the products of the signs along closed paths matter.** -/
theorem signedLoopMean_gauge {J J' : E → ℤˣ} (k : V → ℤˣ)
    (h : ∀ e, J' e = k (src e) * J e * k (dst e)) (a : ℝ) {b : ℝ} (hb : 0 < b) (S : Finset V)
    (Q : Finset E) : signedLoopMean src dst J' a b S Q = signedLoopMean src dst J a b S Q := by
  obtain ⟨w, r, -, hw, hwv⟩ := exists_groundVector_eq (src := src) (dst := dst)
    (fun e ↦ a * sgnR (J e)) hb
  have hcomm : ∀ (S : Finset V) (U : V → ℤ₂),
      signShift k (flipSet S U) = flipSet S (signShift k U) := fun S U ↦ funext fun v ↦ by
      by_cases h : v ∈ S <;> simp [signShift, flipSet, h, mul_left_comm]
  have hflip : ∀ p (U : V → ℤ₂), flipVertex p U = flipSet {p} U := fun p U ↦ funext fun v ↦ by
    by_cases h : v = p
    · subst h; simp [flipVertex, flipSet]
    · simp [flipVertex, flipSet, h]
  have hJ : ∀ e, sgnR (J' e) = sgnR (k (src e)) * sgnR (J e) * sgnR (k (dst e)) := fun e ↦ by
    rw [h]
    simp only [sgnR]
    push_cast
    rfl
  have hkk : ∀ u : ℤˣ, sgnR u * sgnR u = 1 := fun u ↦ by
    rcases sgnR_eq u with h | h <;> rw [h] <;> norm_num
  -- the changed state is the ground state of the changed model
  have hE : isingEnergy src dst (fun e ↦ a * sgnR (J' e)) b *ᵥ
      (fun U ↦ ((w (signShift k U) : ℝ) : ℂ)) =
        (groundLevel src dst (fun e ↦ a * sgnR (J e)) b : ℂ) •
          fun U ↦ ((w (signShift k U) : ℝ) : ℂ) := funext fun U ↦ by
    have h1 := congrFun (isingEnergy_mulVec_groundVector (src := src) (dst := dst)
      (fun e ↦ a * sgnR (J e)) b) (signShift k U)
    rw [hwv, isingEnergy_mulVec] at h1
    rw [isingEnergy_mulVec, Pi.smul_apply]
    refine Eq.trans ?_ h1
    congr 1
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [hflip, hcomm, ← hflip]
    · refine sum_congr rfl fun e _ ↦ ?_
      rw [signR_signShift, signR_signShift, hJ]
      push_cast
      ring
  obtain ⟨c, hc⟩ := exists_eq_smul_groundVector hb (fun U ↦ hw (signShift k U)) hE
  have h1 := groundMean_mul_sum hc hb (loopMatrix src dst S Q)
  have h2 := groundMean_mul_sum (f := fun U ↦ (w U : ℂ)) (c := 1) (by rw [one_smul, hwv]) hb
    (loopMatrix src dst S Q)
  have hshift : ∀ G : (V → ℤ₂) → ℂ, ∑ U, G (signShift k U) = ∑ U, G U := fun G ↦
    Equiv.sum_comp (Function.Involutive.toPerm _ (signShift_signShift k)) G
  set N : ℂ := ∑ U, (starRingEnd ℂ) (w U : ℂ) * (w U : ℂ) with hN
  have hN0 : N ≠ 0 := by
    have h3 : N = ((∑ U, w U * w U : ℝ) : ℂ) := by
      rw [hN]
      push_cast
      exact sum_congr rfl fun U _ ↦ by rw [Complex.conj_ofReal]
    rw [h3, Complex.ofReal_ne_zero]
    exact (sum_pos (fun U _ ↦ mul_self_pos.2 (right_ne_zero_of_mul (hw U).ne'))
      univ_nonempty).ne'
  have h3 : ∑ U, (starRingEnd ℂ) ((w (signShift k U) : ℝ) : ℂ) *
      ((w (signShift k U) : ℝ) : ℂ) = N :=
    hshift fun U ↦ (starRingEnd ℂ) (w U : ℂ) * (w U : ℂ)
  have hpair : ∀ U, pairProduct src dst Q (signShift k U) =
      (∏ e ∈ Q, sgnR (k (src e)) * sgnR (k (dst e))) * pairProduct src dst Q U := fun U ↦ by
    rw [pairProduct, pairProduct, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [signR_signShift, signR_signShift]
    ring
  set κ : ℝ := ∏ e ∈ Q, sgnR (k (src e)) * sgnR (k (dst e)) with hκ
  have hκ1 : κ * κ = 1 := by
    rw [hκ, ← prod_mul_distrib]
    refine prod_eq_one fun e _ ↦ ?_
    linear_combination hkk (k (src e)) * (sgnR (k (dst e)) * sgnR (k (dst e))) + hkk (k (dst e))
  have hκc : (κ : ℂ) * κ = 1 := by exact_mod_cast hκ1
  have h4 : ∑ U, (starRingEnd ℂ) ((w (signShift k U) : ℝ) : ℂ) *
      (loopMatrix src dst S Q *ᵥ fun U ↦ ((w (signShift k U) : ℝ) : ℂ)) U =
        κ * ∑ U, (starRingEnd ℂ) (w U : ℂ) * (loopMatrix src dst S Q *ᵥ fun U ↦ (w U : ℂ)) U := by
    rw [mul_sum, ← hshift]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [loopMatrix_mulVec, loopMatrix_mulVec, ← hcomm, hpair, signShift_signShift,
      signShift_signShift]
    push_cast
    ring
  rw [h4, h2, h3, ← mul_assoc] at h1
  have h5 := mul_right_cancel₀ hN0 h1
  have h6 : (∏ e ∈ Q, sgnR (J' e) : ℝ) = κ * ∏ e ∈ Q, sgnR (J e) := by
    rw [hκ, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [hJ]
    ring
  rw [signedLoopMean, signedLoopMean, ← h5, h6]
  push_cast
  linear_combination ((∏ e ∈ Q, (sgnR (J e) : ℂ)) *
    groundMean src dst (fun e ↦ a * sgnR (J e)) b (loopMatrix src dst S Q)) *
      hκc

/-! ### Automorphisms of the graph -/

/-- On a finite graph the ferromagnet has some gap. -/
theorem exists_hasFerroGap (K : E → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ g : ℝ, 0 < g ∧ HasFerroGap src dst K b g := by
  classical
  have hM := isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K b
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hM.eigenvalues
  have h1 := (graphMatrix_top (src := src) (dst := dst) (fun _ ↦ 1) K hb hi₀).1
  by_cases hne : ({i | i ≠ i₀} : Finset (V → ℤ₂)).Nonempty
  · obtain ⟨j, hj, h2⟩ := exists_max_image _ hM.eigenvalues hne
    refine ⟨hM.eigenvalues i₀ - hM.eigenvalues j, sub_pos.2 (h1 j (mem_filter.1 hj).2), i₀,
      fun i hi ↦ ?_⟩
    have := h2 i (mem_filter.2 ⟨mem_univ _, hi⟩)
    linarith
  · exact ⟨1, one_pos, i₀, fun i hi ↦ (hne ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩).elim⟩

/-- **The means under an automorphism of the graph.** -/
theorem signedLoopMean_comp (ι : Equiv.Perm V) (φ : Equiv.Perm E)
    (hs : ∀ e, src (φ e) = ι (src e)) (hd : ∀ e, dst (φ e) = ι (dst e)) (J : E → ℤˣ) (a : ℝ)
    {b : ℝ} (hb : 0 < b) (S : Finset V) (Q : Finset E) :
    signedLoopMean src dst (J ∘ φ) a b S Q =
      signedLoopMean src dst J a b (S.map ι.toEmbedding) (Q.map φ.toEmbedding) := by
  obtain ⟨g, hg, h⟩ := exists_hasFerroGap (src := src) (dst := dst) (fun _ : E ↦ |a|) hb
  have h1 := groundMean_extendMatrix hb hg h (x := fun e ↦ a * sgnR (J e)) (fun e ↦ by
      rcases sgnR_eq (J e) with h2 | h2 <;> rw [h2] <;> simp) ι.injective φ.injective hs hd
    (fun e he ↦ (he (φ.surjective e)).elim) (loopMatrix src dst S Q)
  rw [extendMatrix_loopMatrix (src := src) (dst := dst) ι.injective φ.injective hs hd] at h1
  rw [signedLoopMean, signedLoopMean, prod_map]
  exact congrArg _ h1.symm

end LGT.Ising
