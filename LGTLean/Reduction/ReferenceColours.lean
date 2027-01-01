/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactPeterWeyl
import LGTLean.Reduction.TwoPatterns
import LGTLean.Reduction.VacuumExchangeSpace

/-!
# A local operator is a constant on a reference with colours at two ends

Let the configurations with the reference energies inside a set `X` be `w(a, c, k)`, with two colour
indices `a` and `c` at the ends of a string and an index `k` of the colours in its interior. Let two
families of unitary operators rotate `a` and `c` by an irreducible representation and its complex
conjugate, and let the local operator `A` commute with them. The states in a sector do not depend on
`k`, for example because the colours in the interior form singlets.

`LGT.PatternGap.exists_vacCut_mul_apply`: **on such states `P A P` is a constant**, where `P`
projects on the reference energies inside `X`. The states can be arbitrary outside `X`: the matrix
elements of `A` do not depend on the configuration there, so they are computed for one of them.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix ManyBody LGT.CompactGroup LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {G 𝔼 κ B N K : Type*} [Group G] [Fintype 𝔼] [DecidableEq 𝔼] [Fintype N] [DecidableEq N]
  [Fintype K] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop}
  [DecidableRel r] {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {U V : G → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {R : G →* Matrix N N ℂ} {w : N → N → K → 𝔼 → κ}

/-- The matrix elements between configurations with the same parities depend only on `X`. -/
theorem apply_congr_of_parity (hA : A ∈ fermionRegion p r X) {x y x' y' : 𝔼 → κ}
    (hx : ∀ e ∈ X, x e = x' e) (hy : ∀ e ∈ X, y e = y' e) (hxy : ∀ e ∉ X, x e = y e)
    (hxy' : ∀ e ∉ X, x' e = y' e) (hp : ∀ e ∈ X, p e (x e) = p e (y e)) :
    A (ketL2 y) x = A (ketL2 y') x' := by
  have h0 : ∀ x y : 𝔼 → κ, (∀ e, p e (x e) = p e (y e)) →
      cutExponent p r X x = cutExponent p r X y := fun x y h ↦ by
    rw [cutExponent, pairExponent, pairExponent]
    simp only [h]
  have h1 := (mem_fermionRegion_iff.1 hA).1.2 x y x' y' hx hy hxy hxy'
  have h2 (a : ZMod 2) : paritySign (a + a) = 1 := by rw [CharTwo.add_self_eq_zero, paritySign_zero]
  rwa [h0 x y fun e ↦ ?_, h0 x' y' fun e ↦ ?_, h2, h2, one_mul, one_mul] at h1
  · by_cases he : e ∈ X
    exacts [by rw [← hx e he, ← hy e he, hp e he], congrArg _ (hxy' e he)]
  · by_cases he : e ∈ X
    exacts [hp e he, congrArg _ (hxy e he)]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- **Schur's lemma for the two ends.** -/
theorem exists_matrix_ends [(mulVecRepresentation R).IsIrreducible]
    (hR : ∀ g, R g ∈ unitaryGroup N ℂ)
    (hU : ∀ g a c k, U g (ketL2 (w a c k)) = ∑ a', R g a' a • ketL2 (w a' c k))
    (hV : ∀ g a c k, V g (ketL2 (w a c k)) = ∑ c', star (R g c' c) • ketL2 (w a c' k))
    (hU' : ∀ g, star (U g) = U g⁻¹) (hV' : ∀ g, star (V g) = V g⁻¹)
    (hAU : ∀ g, Commute (U g) A) (hAV : ∀ g, Commute (V g) A) (k₀ : K) :
    ∃ m : ℂ, ∀ a c a' c', A (∑ k, ketL2 (w a' c' k)) (w a c k₀) =
      if a = a' ∧ c = c' then m else 0 := by
  have hinv : ∀ g a b, star (R g⁻¹ a b) = R g b a := fun g a b ↦ by
    rw [map_inv_apply_eq_star _ (hR g), star_star]
  have hadj : ∀ (T T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), star T = T' → ∀ φ x,
      T φ x = ⟪T' (ketL2 x), φ⟫_ℂ := fun T T' h φ x ↦ by
    rw [← h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_ketL2]
  let M : N → N → N → N → ℂ := fun a c a' c' ↦ A (∑ k, ketL2 (w a' c' k)) (w a c k₀)
  have h1 : ∀ c c', ∃ z : ℂ, ∀ a a', M a c a' c' = if a = a' then z else 0 := fun c c' ↦ by
    obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible R
      (X := Matrix.of fun a a' ↦ M a c a' c') fun g ↦ by
        ext a a'
        have h2 := congrArg (fun φ : ConfigL2 𝔼 κ ↦ φ (w a c k₀))
          (DFunLike.congr_fun (hAU g).eq (∑ k, ketL2 (w a' c' k)))
        change U g (A _) _ = A (U g _) _ at h2
        rw [hadj _ _ (hU' g), hU, sum_inner] at h2
        simp only [inner_smul_left, inner_ketL2] at h2
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Eq.trans (Finset.sum_congr rfl fun a'' _ ↦ ?_) (h2.trans ?_)
        · rw [← hinv g a'' a]; rfl
        · simp only [map_sum, hU]
          rw [Finset.sum_comm]
          simp only [map_smul, ← Finset.smul_sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a'' _ ↦ ?_
          simp only [M, Matrix.of_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
          ring
    exact ⟨z, fun a a' ↦ by
      have := congrFun (congrFun hz a) a'
      rwa [scalar_apply, diagonal_apply, Matrix.of_apply, eq_comm] at this⟩
  have h3 : ∀ a a', ∃ z : ℂ, ∀ c c', M a c a' c' = if c = c' then z else 0 := fun a a' ↦ by
    obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible R
      (X := Matrix.of fun c c' ↦ star (M a c a' c')) fun g ↦ by
        ext c c'
        have h2 := congrArg (fun φ : ConfigL2 𝔼 κ ↦ star (φ (w a c k₀)))
          (DFunLike.congr_fun (hAV g).eq (∑ k, ketL2 (w a' c' k)))
        change star (V g (A _) _) = star (A (V g _) _) at h2
        rw [hadj _ _ (hV' g), hV, sum_inner] at h2
        simp only [inner_smul_left, inner_ketL2, star_sum, star_mul'] at h2
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Eq.trans (Finset.sum_congr rfl fun c'' _ ↦ ?_) (h2.trans ?_)
        · rw [← hinv g c'' c]
          simp [M]
        · simp only [map_sum, hV]
          rw [Finset.sum_comm]
          simp only [map_smul, ← Finset.smul_sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun c'' _ ↦ ?_
          simp only [M, Matrix.of_apply, map_sum, lp.coeFn_sum, Finset.sum_apply, star_sum]
          ring
    refine ⟨star z, fun c c' ↦ ?_⟩
    have := congrArg star (congrFun (congrFun hz c) c')
    rw [scalar_apply, diagonal_apply, Matrix.of_apply, star_star] at this
    rw [← this]
    split_ifs <;> simp
  choose z hz using h1
  choose z' hz' using h3
  by_cases hN : Nonempty N
  swap
  · exact ⟨0, fun a ↦ (hN ⟨a⟩).elim⟩
  obtain ⟨n₀⟩ := hN
  refine ⟨M n₀ n₀ n₀ n₀, fun a c a' c' ↦ ?_⟩
  change M a c a' c' = _
  by_cases ha : a = a'
  · subst ha
    by_cases hc : c = c'
    · subst hc
      rw [ite_eq_left ⟨rfl, rfl⟩, hz' a a, ite_eq_left rfl, hz n₀ n₀ n₀ n₀, ite_eq_left rfl,
        ← hz' a a n₀ n₀ |>.trans (ite_eq_left rfl), hz n₀ n₀ a a, ite_eq_left rfl]
    · rw [hz', ite_eq_right hc, ite_eq_right fun h ↦ hc h.2]
  · rw [hz, ite_eq_right ha, ite_eq_right fun h ↦ ha h.1]

/-- **The states with the colours of the string**: a configuration with the reference energies in
`X` on which `ψ` is not zero is one of the `w(a, c, k)` in `X`, and the value does not depend on the
colours `k` in the interior. -/
structure IsColourState (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (q : 𝔼 → κ) (X : Finset 𝔼)
    (w : N → N → K → 𝔼 → κ) (ψ : ConfigL2 𝔼 κ) : Prop where
  matched : ∀ x, energyLabel h I X x = energyLabel h I X q → ψ x ≠ 0 →
    ∃ a c k, ∀ e ∈ X, x e = w a c k e
  interior : ∀ a c k k' y, ψ (X.piecewise (w a c k) y) = ψ (X.piecewise (w a c k') y)

/-- **A local operator is a constant on the reference.** -/
theorem exists_vacCut_mul_apply [(mulVecRepresentation R).IsIrreducible] {q : 𝔼 → κ}
    (hA : A ∈ fermionRegion p r X) (hR : ∀ g, R g ∈ unitaryGroup N ℂ)
    (hU : ∀ g a c k, U g (ketL2 (w a c k)) = ∑ a', R g a' a • ketL2 (w a' c k))
    (hV : ∀ g a c k, V g (ketL2 (w a c k)) = ∑ c', star (R g c' c) • ketL2 (w a c' k))
    (hU' : ∀ g, star (U g) = U g⁻¹) (hV' : ∀ g, star (V g) = V g⁻¹)
    (hAU : ∀ g, Commute (U g) A) (hAV : ∀ g, Commute (V g) A) (k₀ : K)
    (hinj : ∀ a c k a' c' k', (∀ e ∈ X, w a c k e = w a' c' k' e) → a = a' ∧ c = c' ∧ k = k')
    (hout : ∀ a c k a' c' k', ∀ e ∉ X, w a c k e = w a' c' k' e)
    (hpar : ∀ a c k a' c' k', ∀ e ∈ X, p e (w a c k e) = p e (w a' c' k' e))
    (hlab : ∀ x y : 𝔼 → κ, (∀ e ∈ X, x e = y e) → energyLabel h I X x = energyLabel h I X y)
    (hw : ∀ a c k, energyLabel h I X (w a c k) = energyLabel h I X q) :
    ∃ m : ℂ, ∀ ψ, IsColourState h I q X w ψ → IsColourState h I q X w (A (vacCut h I q X ψ)) →
      vacCut h I q X (A (vacCut h I q X ψ)) = m • vacCut h I q X ψ := by
  classical
  obtain ⟨m, hm⟩ := exists_matrix_ends (w := w) hR hU hV hU' hV' hAU hAV k₀
  refine ⟨m, fun ψ hψ hAψ ↦ lp.ext (funext fun x ↦ ?_)⟩
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, vacCut, labelCut_apply, labelCut_apply, ← vacCut]
  split_ifs with hx
  swap
  · rw [mul_zero]
  by_cases hmat : ∃ a c k, ∀ e ∈ X, x e = w a c k e
  swap
  · have h1 : A (vacCut h I q X ψ) x = 0 := by
      by_contra h0; exact hmat (hAψ.matched x hx h0)
    have h2 : ψ x = 0 := by
      by_contra h0; exact hmat (hψ.matched x hx h0)
    rw [h1, h2, mul_zero]
  obtain ⟨a, c, k, hxw⟩ := hmat
  have hxp : ∀ (ψ : ConfigL2 𝔼 κ), ψ x = ψ (X.piecewise (w a c k) x) := fun ψ ↦ by
    refine congrArg (fun y ↦ ψ y) (funext fun e ↦ ?_)
    by_cases he : e ∈ X
    · rw [Finset.piecewise_eq_of_mem _ _ _ he, hxw e he]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ he]
  let z : N × N × K → 𝔼 → κ := fun t ↦ X.piecewise (w t.1 t.2.1 t.2.2) x
  have hz : Function.Injective z := fun t t' ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hinj t.1 t.2.1 t.2.2 t'.1 t'.2.1 t'.2.2 fun e he ↦ by
      have := congrFun ht e
      simpa only [z, Finset.piecewise_eq_of_mem _ _ _ he] using this
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hzl : ∀ t, energyLabel h I X (z t) = energyLabel h I X q := fun t ↦
    (hlab _ _ fun e he ↦ Finset.piecewise_eq_of_mem _ _ _ he).trans (hw _ _ _)
  set φ := vacCut h I q X ψ with hφ
  have hφz : ∀ t, φ (z t) = ψ (z t) := fun t ↦ by
    rw [hφ, vacCut, labelCut_apply, ite_eq_left (hzl t)]
  -- only the finitely many configurations `z t` contribute
  have hsum : A φ (z (a, c, k₀)) = ∑ t, φ (z t) * A (ketL2 (z t)) (z (a, c, k₀)) := by
    have h1 : A (φ - ∑ t, φ (z t) • ketL2 (z t)) (z (a, c, k₀)) = 0 := by
      rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, lp.inner_eq_tsum]
      refine (tsum_congr fun y ↦ ?_).trans tsum_zero
      by_cases hy : ∃ t, y = z t
      · obtain ⟨t, rfl⟩ := hy
        have h2 : (φ - ∑ t, φ (z t) • ketL2 (z t)) (z t) = 0 := by
          rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
            Finset.sum_eq_single t (fun t' _ ht' ↦ ?_) fun h ↦ (h (Finset.mem_univ t)).elim]
          · rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_left rfl, smul_eq_mul, mul_one,
              sub_self]
          · rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply,
              ite_eq_right fun h ↦ ht' (hz h.symm), smul_zero]
        rw [h2, inner_zero_right]
      · by_cases hyx : ∃ e ∉ X, y e ≠ z (a, c, k₀) e
        · rw [apply_eq_zero_of_mem_fermionRegion (star_mem_fermionRegion hA) hyx, inner_zero_left]
        · push Not at hyx hy
          have h2 : φ y = 0 := by
            by_contra h0
            have hyl : energyLabel h I X y = energyLabel h I X q := by
              by_contra h3
              exact h0 (by rw [hφ, vacCut, labelCut_apply, ite_eq_right h3])
            rw [hφ, vacCut, labelCut_apply, ite_eq_left hyl] at h0
            obtain ⟨a', c', k', h4⟩ := hψ.matched y hyl h0
            refine hy (a', c', k') (funext fun e ↦ ?_)
            by_cases he : e ∈ X
            · rw [h4 e he]; exact (Finset.piecewise_eq_of_mem _ _ _ he).symm
            · rw [hyx e he]
              exact (Finset.piecewise_eq_of_notMem _ _ _ he).trans
                (Finset.piecewise_eq_of_notMem _ _ _ he).symm
          have h3 : (φ - ∑ t, φ (z t) • ketL2 (z t)) y = 0 := by
            rw [lp.coeFn_sub, Pi.sub_apply, h2, zero_sub, neg_eq_zero, lp.coeFn_sum,
              Finset.sum_apply]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right (hy t), smul_zero]
          rw [h3, inner_zero_right]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_eq_zero] at h1
    rw [h1, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hel : ∀ a' c' k', A (ketL2 (z (a', c', k'))) (z (a, c, k₀)) =
      A (ketL2 (w a' c' k')) (w a c k₀) := fun a' c' k' ↦
    apply_congr_of_parity hA (fun e he ↦ Finset.piecewise_eq_of_mem _ _ _ he)
      (fun e he ↦ Finset.piecewise_eq_of_mem _ _ _ he)
      (fun e he ↦ (Finset.piecewise_eq_of_notMem _ _ _ he).trans
        (Finset.piecewise_eq_of_notMem _ _ _ he).symm) (hout _ _ _ _ _ _) fun e he ↦ by
        simp only [z, Finset.piecewise_eq_of_mem _ _ _ he]
        exact hpar _ _ _ _ _ _ e he
  have hint : ∀ a' c' k', φ (z (a', c', k')) = ψ (z (a', c', k₀)) := fun a' c' k' ↦
    (hφz _).trans (hψ.interior a' c' k' k₀ x)
  rw [hxp (A φ), hAψ.interior a c k k₀ x, hxp ψ, hψ.interior a c k k₀ x]
  change A φ (z (a, c, k₀)) = m * ψ (z (a, c, k₀))
  rw [hsum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hint, hel, ← Finset.mul_sum]
  have hm' : ∀ a' c', ∑ k', A (ketL2 (w a' c' k')) (w a c k₀) =
      if a = a' ∧ c = c' then m else 0 := fun a' c' ↦ by
    rw [← hm a c a' c', map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [hm']
  rw [Finset.sum_eq_single a (fun a' _ ha ↦ Finset.sum_eq_zero fun c' _ ↦ by
      rw [ite_eq_right fun h ↦ ha h.1.symm, mul_zero]) fun h ↦ (h (Finset.mem_univ a)).elim,
    Finset.sum_eq_single c (fun c' _ hc ↦ by
      rw [ite_eq_right fun h ↦ hc h.2.symm, mul_zero]) fun h ↦ (h (Finset.mem_univ c)).elim,
    ite_eq_left ⟨rfl, rfl⟩, mul_comm]

omit [Fintype N] [DecidableEq N] [Fintype K] [Group G] in
/-- **A local operator is a constant on the reference**, if the reference energies in `X` fix the
configuration in `X`. The operator need not be self-adjoint. -/
theorem vacCut_mul_apply_of_unique {q : 𝔼 → κ} (hA : A ∈ fermionRegion p r X)
    (hq : ∀ x, energyLabel h I X x = energyLabel h I X q → ∀ e ∈ X, x e = q e)
    (ψ : ConfigL2 𝔼 κ) : vacCut h I q X (A (vacCut h I q X ψ)) =
      A (ketL2 q) q • vacCut h I q X ψ := by
  classical
  have h1 : vacCut h I q X * A * vacCut h I q X = A (ketL2 q) q • vacCut h I q X := by
    refine ext_ketL2_apply fun x y ↦ ?_
    change labelCut _ _ (A (labelCut _ _ (ketL2 y))) x = A (ketL2 q) q * labelCut _ _ (ketL2 y) x
    rw [labelCut_ketL2]
    by_cases hy : energyLabel h I X y = energyLabel h I X q
    swap
    · rw [ite_eq_right hy, map_zero, map_zero]
      simp
    rw [ite_eq_left hy, labelCut_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left hy, ketL2_apply, ite_eq_left rfl, mul_one]
      exact apply_self_congr hA (hq x hy)
    · rw [ketL2_apply, ite_eq_right hxy, mul_zero]
      split_ifs with hx
      swap
      · rfl
      refine apply_eq_zero_of_mem_fermionRegion hA ?_
      by_contra! hout
      exact hxy (funext fun e ↦ by
        by_cases he : e ∈ X
        exacts [(hq x hx e he).trans (hq y hy e he).symm, hout e he])
  exact DFunLike.congr_fun h1 ψ

end PatternGap

end LGT

end
