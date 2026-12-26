/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactPeterWeyl
import LGTLean.Rep.PiKroneckerRepresentation
import LGTLean.Net.MatrixContraction

/-!
# The number of irreducible representations in a tensor product

Let `A` be a continuous unitary representation of a compact group `G` on `ℂ^m` and `J` an
irreducible one. At most `m²` inequivalent irreducible representations `K` have a matrix coefficient
with `∫ D^K_{xy} A_{ab} conj D^J_{ce} dμ ≠ 0`, whatever the dimension of `J`
(`LGT.CompactGroup.IrrepFamily.card_le_sq`).

The number `n_K = ∫ χ_K χ_A conj χ_J dμ` is the trace of the projection `∫ K ⊗ A ⊗ J^∨ dμ`, and so a
natural number, which vanishes only if the projection does. By Bessel's inequality for the
orthonormal characters `Σ_K n_K² ≤ ∫ |χ_A|² |χ_J|² dμ ≤ m²`.

The statement mentions no gauge theory and belongs in QICLean.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- **The integral of a representation is a projection.** -/
theorem isIdempotentElem_entrywiseIntegral {X : Type*} [Fintype X] [DecidableEq X]
    (E : G →* Matrix X X ℂ) (hE : Continuous E) : IsIdempotentElem (entrywiseIntegral μ E) := by
  have h : ∀ g, E g * entrywiseIntegral μ E = entrywiseIntegral μ E := fun g ↦ by
    rw [mul_entrywiseIntegral hE, ← entrywiseIntegral_comp_mul_left E g]
    simp only [map_mul]
  rw [IsIdempotentElem, entrywiseIntegral_mul hE]
  simp only [h]
  ext i j
  simp [entrywiseIntegral_apply]

/-- If the integral of a representation does not vanish, its trace, the integral of the character,
is at least one. -/
theorem one_le_norm_integral_trace {X : Type*} [Fintype X] [DecidableEq X]
    (E : G →* Matrix X X ℂ) (hE : Continuous E) (h : entrywiseIntegral μ E ≠ 0) :
    1 ≤ ‖∫ g, (E g).trace ∂μ‖ := by
  set P := entrywiseIntegral μ E with hP
  have hid : IsIdempotentElem (Matrix.toLin' P) := by
    have h1 := congrArg Matrix.toLinAlgEquiv' (isIdempotentElem_entrywiseIntegral μ E hE).eq
    rwa [map_mul] at h1
  have htr : ∫ g, (E g).trace ∂μ = P.trace :=
    (linearMap_entrywiseIntegral hE (Matrix.traceLinearMap X ℂ ℂ)).symm
  have h1 := (LinearMap.IsIdempotentElem.isProj_range _ hid).trace
  have h1' : LinearMap.trace ℂ (X → ℂ) P.mulVecLin = _ := h1
  rw [htr, ← Matrix.trace_mulVecLin_eq, h1', Complex.norm_natCast]
  have h2 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) ≠ 0 := fun h0 ↦ h (by
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact (LinearEquiv.map_eq_zero_iff _).1 h0)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h2

namespace IrrepFamily

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)

/-- The character of `D^J`. -/
def character (J : ι) : C(G, ℂ) :=
  ∑ a, R.coeff ⟨J, a, a⟩

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem character_apply (J : ι) (g : G) : R.character J g = (R.rep J g).trace := by
  simp [character, Matrix.trace]

/-- **The characters are orthonormal.** -/
theorem integral_character_mul_star [DecidableEq ι] (J K : ι) :
    ∫ g, R.character J g * star (R.character K g) ∂μ = if J = K then 1 else 0 := by
  have := R.irreducible J
  have := R.irreducible K
  have hi : ∀ a b, Integrable (fun g ↦ R.rep J g a a * star (R.rep K g b b)) μ := fun a b ↦
    (((R.continuous_rep J).matrix_elem a a).mul
      ((R.continuous_rep K).matrix_elem b b).star).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h : ∫ g, R.character J g * star (R.character K g) ∂μ =
      ∑ a, ∑ b, ∫ g, R.rep J g a a * star (R.rep K g b b) ∂μ := by
    calc _ = ∫ g, ∑ a, ∑ b, R.rep J g a a * star (R.rep K g b b) ∂μ := by
          refine integral_congr_ae (.of_forall fun g ↦ ?_)
          simp only [character_apply, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul_sum]
      _ = _ := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
          exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hi a b
  rw [h]
  by_cases hJK : J = K
  · subst hJK
    obtain ⟨a₀⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    have : Nonempty (d J) := ⟨a₀⟩
    have h0 : (Fintype.card (d J) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp_rw [integral_mul_star_self (R.continuous_rep J) (R.unitary J)]
    simp [h0]
  · have := R.inequivalent (Ne.symm hJK)
    simp_rw [integral_mul_star_of_isEmpty_equiv (R.continuous_rep K) (R.continuous_rep J)
      (R.unitary K)]
    simp [hJK]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **At most `m²` irreducible representations occur in `A ⊗ J`**, for a unitary representation `A`
on `ℂ^m` and an irreducible one `J` of any dimension: this bounds the number of `K` with a matrix
coefficient `∫ D^K_{xy} A_{ab} conj D^J_{ce} dμ` different from zero. -/
theorem card_le_sq (A : G →* Matrix m m ℂ) (hA : Continuous A) (hAU : ∀ g, A g ∈ unitaryGroup m ℂ)
    (J : ι) (S : Finset ι)
    (hS : ∀ K ∈ S, ∃ x y a b c e,
      ∫ g, R.rep K g x y * A g a b * star (R.rep J g c e) ∂μ ≠ 0) :
    S.card ≤ Fintype.card m ^ 2 := by
  classical
  let L : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let χA : C(G, ℂ) := ⟨fun g ↦ (A g).trace, hA.matrix_trace⟩
  let v : ι → Lp ℂ 2 μ := fun K ↦ L (star (R.character K))
  let w : Lp ℂ 2 μ := L (χA * star (R.character J))
  have hv : Orthonormal ℂ v := orthonormal_iff_ite.2 fun K K' ↦ by
    rw [ContinuousMap.inner_toLp, ← R.integral_character_mul_star μ K K']
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp [mul_comm]
  -- the number `n_K` is at least one
  have h1 : ∀ K ∈ S, 1 ≤ ‖inner ℂ (v K) w‖ := fun K hK ↦ by
    obtain ⟨x, y, a, b, c, e, h⟩ := hS K hK
    let E := kroneckerHom (R.rep K) (kroneckerHom A (dualHom (R.rep J)))
    have hd : ∀ g i j, dualHom (R.rep J) g i j = star (R.rep J g i j) := fun g i j ↦
      map_inv_apply_eq_star _ (R.unitary J g) i j
    have hE : Continuous E := continuous_matrix fun i j ↦ by
      refine ((R.continuous_rep K).matrix_elem i.1 j.1).mul
        ((hA.matrix_elem i.2.1 j.2.1).mul ?_)
      simp only [hd]
      exact ((R.continuous_rep J).matrix_elem _ _).star
    refine (one_le_norm_integral_trace μ E hE fun h0 ↦ h ?_).trans_eq ?_
    · have := congrFun₂ h0 (x, a, c) (y, b, e)
      rw [entrywiseIntegral_apply] at this
      refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) this
      change _ = R.rep K g x y * (A g a b * dualHom (R.rep J) g c e)
      rw [hd]
      exact mul_assoc _ _ _
    · rw [ContinuousMap.inner_toLp]
      congr 1
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      change (R.rep K g ⊗ₖ (A g ⊗ₖ dualHom (R.rep J) g)).trace = _
      have ht : (dualHom (R.rep J) g).trace = star (R.character J g) := by
        rw [character_apply, Matrix.trace, Matrix.trace, star_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hd g i i
      rw [trace_kronecker, trace_kronecker, ht, ← character_apply]
      simp [χA, mul_comm]
  have h2 : ‖w‖ ^ 2 ≤ (Fintype.card m : ℝ) ^ 2 := by
    have hJ : ∫ g, ‖R.character J g‖ ^ 2 ∂μ = 1 := by
      have h := R.integral_character_mul_star μ J J
      rw [ite_eq_left rfl] at h
      have h' : ∀ g, R.character J g * star (R.character J g) =
          ((‖R.character J g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h'] at h
      rw [integral_complex_ofReal] at h
      exact_mod_cast h
    have hw : ‖w‖ ^ 2 = ∫ g, ‖(A g).trace‖ ^ 2 * ‖R.character J g‖ ^ 2 ∂μ := by
      have h : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [ContinuousMap.inner_toLp] at h
      have h' : ∀ g, (χA * star (R.character J)) g * star ((χA * star (R.character J)) g) =
          ((‖(A g).trace‖ ^ 2 * ‖R.character J g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_apply,
          norm_mul, mul_pow]
        simp [χA]
      have h3 := (integral_congr_ae (.of_forall h') (μ := μ)).symm.trans h
      rw [integral_complex_ofReal] at h3
      exact_mod_cast h3.symm
    rw [hw, ← mul_one ((Fintype.card m : ℝ) ^ 2), ← hJ, ← integral_const_mul]
    have hc : Continuous fun g ↦ ‖R.character J g‖ ^ 2 := by fun_prop
    have hcA : Continuous fun g ↦ ‖(A g).trace‖ ^ 2 := hA.matrix_trace.norm.pow 2
    refine integral_mono
      ((hcA.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)) fun g ↦ ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
    calc ‖(A g).trace‖ ≤ ∑ i, ‖A g i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : m, 1 := Finset.sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary (hAU g) i i
      _ = _ := by simp
  have h3 : (S.card : ℝ) ≤ (Fintype.card m : ℝ) ^ 2 :=
    calc (S.card : ℝ) = ∑ _K ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ K ∈ S, ‖inner ℂ (v K) w‖ ^ 2 := Finset.sum_le_sum fun K hK ↦ one_le_pow₀ (h1 K hK)
      _ ≤ _ := (hv.sum_inner_products_le w).trans h2
  exact_mod_cast h3

end IrrepFamily

end CompactGroup

end LGT

end
