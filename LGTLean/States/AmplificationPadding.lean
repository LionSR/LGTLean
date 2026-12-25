/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PaddedSites
import LGTLean.States.AmplificationStatement

/-!
# The amplification for sites of different dimensions

`LGT.AreaLawInterface.isNearProduct_of_amplification` is the amplification step of the area law for
a state and a family of local constraints if all sites have the same number `q` of states, with a
conclusion and with constants in which `q` does not occur. Here the numbers `q_v` depend on the site
(`LGT.AreaLawInterface.amplification_of_siteDimensions`).

**The proof is by padding.** Let `N = ∏_v q_v`. Every site gets an additional factor of dimension
`N / q_v` in a fixed state, so that all sites have `N` states (`LGTLean.Net.PaddedSites`). The
constraints become `k_i ⊗ 1`, and the additional factors are fixed by one more constraint
`p_v = 1 - |y₀(v)⟩⟨y₀(v)|` at every site. The entropies, the mutual information and the tails of the
constraints do not change, and the gap stays `g`. The number `N` is as large as the number of
configurations of the lattice, but it does not occur in the conclusion, that the state of `X ∪ J` is
close to a product state. The partial trace over the additional factors gives the same for `Ω`, and
only then the dimension of `X` is used.

**The hypotheses `g ≤ 1`, `1 ≤ μ`, `1 ≤ ν`** are not in `LGT.AreaLawInterface.AmplificationAt`. They
are used for the constraints `p_v`: a violation of `p_v` costs the energy one, which is at least `g`
for `g ≤ 1`, and the numbers of constraints at a site increase by one, which is at most a factor
two for `1 ≤ μ` and `1 ≤ ν`. This doubles the constants `A` and `v₁`; the constant `24 (1 + C₂)` is
unchanged. A family with a gap `g > 1` has the gap `1` as well
(`LGT.AreaLawInterface.ConstraintFamily.ofGapLE`). The statement without the three
hypotheses, for sites of different dimensions, is not proved here.

The remaining hypotheses are those of `LGT.AreaLawInterface.AmplificationAt`; in particular the
three conditions on the time and the radius are assumed.
-/

open Matrix MeasureTheory QuantumCircuit ManyBody TNLean.PEPS.AreaLaw
open scoped Kronecker NNReal ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} {κ : Type} [Fintype κ] {g C c α : ℝ}
  {Ω : EuclideanSpace ℂ (∀ v, Fin (q v))} {N : ℕ} {m : ↥Λ → ℕ}

/-- A family with the gap `g` has every smaller gap `g'`, for example `g' = min g 1`. -/
def ConstraintFamily.ofGapLE (F : ConstraintFamily Ω κ g C c α) (hΩ : ‖Ω‖ = 1) {g' : ℝ}
    (hg : g' ≤ g) : ConstraintFamily Ω κ g' C c α where
  anchor := F.anchor
  term := F.term
  nonneg := F.nonneg
  le_one := F.le_one
  mulVec_eq_zero := F.mulVec_eq_zero
  tail := F.tail
  gap := by
    have h1 : IsStarProjection (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) :=
      Entropy.blankOuterProduct_isStarProjection _ (by simpa using hΩ)
    have h2 : (0 : ℂ) ≤ ((g - g' : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.2 hg
    have h3 := (nonneg_iff_posSemidef.1 h1.one_sub.nonneg).smul h2
    refine le_trans ?_ F.gap
    rw [← sub_nonneg, ← sub_smul, ← Complex.ofReal_sub]
    exact nonneg_iff_posSemidef.2 h3

/-- **The constraints of the padded vector**: `k_i ⊗ 1`, and the constraints that fix the additional
factors. -/
def ConstraintFamily.padded (F : ConstraintFamily Ω κ g C c α) (hC : 0 ≤ C) (hg : g ≤ 1)
    (ε : ∀ v, Fin N ≃ Fin (q v) × Fin (m v)) (y₀ : ∀ v, Fin (m v)) :
    ConstraintFamily (q := fun _ ↦ N) (paddedVector (Z := fun _ ↦ Fin N) ε y₀ Ω) (κ ⊕ ↥Λ) g C c α
    where
  anchor := Sum.elim F.anchor id
  term := Sum.elim (fun i ↦ paddedOperator (Z := fun _ ↦ Fin N) ε (F.term i))
    fun v ↦ padConstraint (Z := fun _ ↦ Fin N) ε y₀ v
  nonneg := by
    rintro (i | v)
    · exact paddedOperator_nonneg (F.nonneg i)
    · exact padConstraint_nonneg v
  le_one := by
    rintro (i | v)
    · exact paddedOperator_le_one (F.le_one i)
    · exact padConstraint_le_one v
  mulVec_eq_zero := by
    rintro (i | v)
    · exact paddedOperator_mulVec_paddedVector (F.mulVec_eq_zero i)
    · exact padConstraint_mulVec v
  gap := by
    have h1 := padded_gap (Z := fun _ ↦ Fin N) (ε := ε) (y₀ := y₀)
      (Finset.sum_nonneg fun i _ ↦ F.nonneg i) hg F.gap
    refine h1.trans (le_of_eq ?_)
    rw [Fintype.sum_sum_type]
    congr 1
    ext a b
    simp only [paddedOperator, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Sum.elim_inl,
      Finset.sum_mul]
  tail := by
    have hY : ∀ v, Nonempty (Fin (m v)) := fun v ↦ ⟨y₀ v⟩
    rintro (i | v) l
    · have h1 := regionExpectation_paddedOperator (Z := fun _ ↦ Fin N) (ε := ε)
        (graphBall (planeDomainGraph Λ) (F.anchor i) l) (F.term i)
      simp only [Sum.elim_inl]
      rw [h1, ← paddedOperator_sub]
      exact (norm_paddedOperator_le _).trans (F.tail i l)
    · have hmem : v ∈ graphBall (planeDomainGraph Λ) v l := by
        simp [graphBall]
      simp only [Sum.elim_inr, id]
      by_cases hZ : Nonempty (Fin N)
      · have : ∀ _ : ↥Λ, Nonempty (Fin N) := fun _ ↦ hZ
        rw [regionExpectation_padConstraint (Z := fun _ ↦ Fin N) hmem, sub_self, norm_zero]
        positivity
      · have : IsEmpty (↥Λ → Fin N) := ⟨fun c ↦ hZ ⟨c v⟩⟩
        rw [Subsingleton.elim (_ - _ : Matrix (↥Λ → Fin N) (↥Λ → Fin N) ℂ) 0, norm_zero]
        positivity

theorem ConstraintFamily.count_padded (F : ConstraintFamily Ω κ g C c α) (hC : 0 ≤ C) (hg : g ≤ 1)
    (ε : ∀ v, Fin N ≃ Fin (q v) × Fin (m v)) (y₀ : ∀ v, Fin (m v)) (x : ↥Λ) :
    (F.padded hC hg ε y₀).count x = F.count x + 1 := by
  classical
  have h1 : ∀ (p : κ ⊕ ↥Λ → Prop) [DecidablePred p], (Finset.univ.filter p).card =
      (Finset.univ.filter fun i ↦ p (.inl i)).card +
        (Finset.univ.filter fun v ↦ p (.inr v)).card := fun p _ ↦ by
    simp only [Finset.card_filter]
    exact Fintype.sum_sum_type _
  rw [count, count, h1]
  congr 1
  refine Finset.card_eq_one.2 ⟨x, Finset.ext fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact Finset.mem_singleton.2 (Finset.mem_filter.1 h).2
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ v, Finset.mem_singleton.1 h⟩

/-- **The amplification for sites of different dimensions.** The site `v` has `q v` states. Let `Ω`
be a unit vector with a family of constraints of gap `g ≤ 1` and tails `C e^{-c l^α}`, and
`X ⊆ S₀` sets of sites with `∑_{v ∈ X} log q_v ≤ C₂ n²`. At most `μ` constraints are anchored at a
site within distance `r` of `S₀`, and at most `ν e^{θ d(x, s)^α}` at every site `x`, for `s ∈ S₀`,
with `θ = min (c / 2) (c / (4 · 2^α)) / 2` and `1 ≤ μ`, `1 ≤ ν`. Let the spectra on `X`, `S₀ ∖ X`
and `S₀` have the tails of `LGT.AreaLawInterface.AmplificationAt`, and let the three conditions on
the time `t` and the radius `r` hold, with the constants `2 A` and `2 v₁` in place of `A` and `v₁` of
`LGT.AreaLawInterface.amplificationAt_const`. Then every part of `X` has mutual information at most
`24 (1 + C₂) n^{-M}` with every set outside the `2 r`-neighborhood of `S₀`.

The constants depend on `C`, `c` and `α` only: not on the region, on the numbers `q v`, `μ` or
`ν`. -/
theorem amplification_of_siteDimensions (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) {C c α : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) (κ : Type) [Fintype κ] (g : ℝ) (hg : g ≤ 1)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))) (hΩ : ‖Ω‖ = 1) (F : ConstraintFamily Ω κ g C c α)
    (X S₀ : Finset ↥Λ) (hXS : X ⊆ S₀) (M n r : ℕ) (t w μ ν C₂ : ℝ) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hdim : ∑ v ∈ X, Real.log (q v) ≤ C₂ * (n : ℝ) ^ 2)
    (hnear : ∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S₀ r, (F.count x : ℝ) ≤ μ)
    (hgrow : ∀ x, ∀ s ∈ S₀, (planeDomainGraph Λ).Reachable x s → (F.count x : ℝ) ≤
      ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
        ((planeDomainGraph Λ).dist x s : ℝ) ^ α))
    (htyp : ∀ B ∈ ({X, S₀ \ X, S₀} : Finset (Finset ↥Λ)),
      Entropy.surprisalTail (regionState_isHermitian (X := fun v ↦ Fin (q v)) B Ω).eigenvalues
        (regionEntropy (X := fun v ↦ Fin (q v)) Ω B) w ≤ ((n : ℝ) ^ (2 * (4 * (M + 2))))⁻¹) :
    let M₀ := Real.exp ((regionMutualInformation (β := fun v ↦ Fin (q v)) Ω X S₀ᶜ + 3 * w) / 2)
    M₀ ^ 2 * Real.exp (-(g * t)) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    2 * amplificationPrefactorAt C c α * ν * t * S₀.card * M₀ *
        Real.exp ((2 * channelEventRowConstant C 2 1 c α * μ + 1) * t -
          growthOmissionExponent c α * (r : ℝ) ^ α) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    2 * amplificationPrefactorAt C c α * μ * t * S₀.card * (1 + (r : ℝ)) ^ 2 * M₀ *
      Real.exp (-(c / 2 * (r : ℝ) ^ α)) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    ∀ X' ⊆ X, ∀ J : Finset ↥Λ,
      Disjoint J (graphNeighborhood (planeDomainGraph Λ) S₀ (2 * r)) →
        regionMutualInformation (β := fun v ↦ Fin (q v)) Ω X' J ≤
          24 * (1 + C₂) * ((n : ℝ) ^ M)⁻¹ := by
  intro M₀ h1 h2 h3 X' hX' J hJ
  -- the additional factors
  have hq : ∀ v, 0 < q v := fun v ↦ by
    rcases Nat.eq_zero_or_pos (q v) with h0 | h0
    · have : IsEmpty (∀ v, Fin (q v)) := ⟨fun c ↦ (Fin.cast h0 (c v)).elim0⟩
      rw [Subsingleton.elim Ω 0, norm_zero] at hΩ
      exact absurd hΩ zero_ne_one
    · exact h0
  set N := ∏ v, q v with hN
  have hN0 : 0 < N := Finset.prod_pos fun v _ ↦ hq v
  have hdvd : ∀ v, q v ∣ N := fun v ↦ Finset.dvd_prod_of_mem q (Finset.mem_univ v)
  let m : ↥Λ → ℕ := fun v ↦ N / q v
  let ε : ∀ v, Fin N ≃ Fin (q v) × Fin (m v) := fun v ↦
    (finCongr (Nat.mul_div_cancel' (hdvd v)).symm).trans finProdFinEquiv.symm
  let y₀ : ∀ v, Fin (m v) := fun v ↦ ⟨0, Nat.div_pos (Nat.le_of_dvd hN0 (hdvd v)) (hq v)⟩
  set Ω' : EuclideanSpace ℂ (↥Λ → Fin N) := paddedVector (Z := fun _ ↦ Fin N) ε y₀ Ω with hΩ'
  have hΩ1 : ‖Ω'‖ = 1 := (norm_paddedVector (Z := fun _ ↦ Fin N)).trans hΩ
  have hI : regionMutualInformation (β := fun _ ↦ Fin N) Ω' X S₀ᶜ =
      regionMutualInformation (β := fun v ↦ Fin (q v)) Ω X S₀ᶜ :=
    regionMutualInformation_paddedVector (Z := fun _ ↦ Fin N) X S₀ᶜ
  have hnp : IsNearProduct (β := fun _ ↦ Fin N) Ω' (X ∪ J) X J
      (9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2)) := by
    refine isNearProduct_of_amplification Λ N hC hc hα hα₁ (κ ⊕ ↥Λ) g Ω' hΩ1
      (F.padded hC hg ε y₀) X S₀ hXS M n r t w (2 * μ) (2 * ν) hn ht hw (by linarith) (by linarith)
      (fun x hx ↦ ?_) (fun x s hs hxs ↦ ?_) (fun B hB ↦ ?_) ?_ ?_ ?_ J hJ
    · rw [F.count_padded]
      push_cast
      linarith [hnear x hx]
    · rw [F.count_padded]
      push_cast
      have h4 := hgrow x s hs hxs
      have h5 : 1 ≤ Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
          ((planeDomainGraph Λ).dist x s : ℝ) ^ α) := Real.one_le_exp (by positivity)
      have h6 := one_le_mul_of_one_le_of_one_le hν h5
      linarith
    · have h4 := surprisalTail_paddedVector (Z := fun _ ↦ Fin N) (ε := ε) (y₀ := y₀) (Ω := Ω) B
        (regionEntropy (X := fun v ↦ Fin (q v)) Ω B) w
      have h5 : regionEntropy (X := fun _ ↦ Fin N) Ω' B =
          regionEntropy (X := fun v ↦ Fin (q v)) Ω B :=
        regionEntropy_paddedVector (Z := fun _ ↦ Fin N) B
      rw [h5]
      exact h4.trans_le (htyp B hB)
    · rw [hI]
      exact h1
    · rw [hI]
      refine le_trans (le_of_eq ?_) h2
      rw [show channelEventRowConstant C 2 1 c α * (2 * μ) =
        2 * channelEventRowConstant C 2 1 c α * μ by ring]
      ring
    · rw [hI]
      refine le_trans (le_of_eq ?_) h3
      ring
  have hXJ : Disjoint X J := (hJ.mono_right (hXS.trans subset_graphNeighborhood)).symm
  have hnp' : IsNearProduct (β := fun v ↦ Fin (q v)) Ω (X ∪ J) X J
      (9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2)) :=
    IsNearProduct.of_paddedVector (Z := fun _ ↦ Fin N) hXJ hΩ hnp
  exact hnp'.regionMutualInformation_le_inv_pow hΩ hXJ (by omega) hdim X' hX'

end AreaLawInterface

end LGT

end
