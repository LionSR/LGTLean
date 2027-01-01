/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import LGTLean.Net.CrossingTermTails
import LGTLean.Net.InvariantConstraints
import QICLean.ManyBody.Entropy.Filter.Prefix

/-!
# The surprisal at a cut from a gap on functions of the marginal

Let `H = ∑ᵢ hᵢ` act on `ℂ^α ⊗ ℂ^β`, let `Ψ` be a unit vector with `H Ψ = E₀ Ψ`, and let `ρ` be its
marginal on the first factor. QICLean's `Entropy.log_surprisalMoment_eigenvalues_le` and
`Entropy.surprisalTail_eigenvalues_le` (Lemma 3.1 of the area-law manuscript) bound the moments and
the tail of the surprisal of `ρ`, given a gap of `H` on all states. **Here the gap is assumed for
the vectors `(g(ρ) ⊗ 1) Ψ` only**, `g` a real function (`Entropy.HasMarginalGap`); the bounds and
the constants are the same.

This matters for a gauge theory. If a gauge transformation is a product `U_A ⊗ U_B` that leaves `Ψ`
invariant, then `ρ` commutes with `U_A`, so that `(g(ρ) ⊗ 1) Ψ` is invariant as well
(`Entropy.kronecker_mulVec_cfc_eq`). So a gap on the gauge-invariant states is enough, whatever the
energy of the other states is.

*Proof.* That of QICLean. The gap is used there once, for the tilted vector
`ρ^{-u/2} Ψ / ‖ρ^{-u/2} Ψ‖`.

The statements mention no gauge theory and belong in QICLean, where they contain those with a gap
on all states. For a cut of a system of sites, with no bound of the terms that do not cross the
cut, see `LGT.CrossingTerms.surprisalTail_cut_le_of_marginalGap`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.1, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean.
-/

open Complex Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator

open private tailRadius_facts from QICLean.Entropy.Surprisal.GapSurprisal
open private cut_transport from QICLean.ManyBody.Entropy.SupportedMarginalTails

noncomputable section

namespace Entropy

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **A gap for the functions of the marginal**: `H` satisfies
`⟨y, H y⟩ ≥ E₀ ‖y‖² + g₀ (‖y‖² - |⟨Ψ, y⟩|²)` for the vectors `y = (g(ρ) ⊗ 1) Ψ`, `g` a
real function. -/
def HasMarginalGap (H : Matrix (α × β) (α × β) ℂ) (Ψ : EuclideanSpace ℂ (α × β)) (ρ : Matrix α α ℂ)
    (E₀ g₀ : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, let y := toEuclideanLin (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) Ψ
    g₀ * (‖y‖ ^ 2 - ‖⟪Ψ, y⟫_ℂ‖ ^ 2) ≤ (⟪y, toEuclideanLin H y⟫_ℂ).re - E₀ * ‖y‖ ^ 2

section Diagonal

variable {ι : Type*} [Fintype ι] {h : ι → Matrix (α × β) (α × β) ℂ} {c₀ : ℝ}
  {Cr : Finset ι} {dim : ι → ℕ} {Ψ : EuclideanSpace ℂ (α × β)} {p : α → ℝ} {E₀ : ℝ}

/-- **The moment bound in Schmidt coordinates**, with the gap for the tilted vectors only. -/
theorem log_surprisalMoment_le_of_tilt_gap (hherm : ∀ i, (h i).IsHermitian) (hc₀ : 0 ≤ c₀)
    (hnorm : ∀ i, ‖h i‖ ≤ c₀) (hone : ∀ i ∉ Cr, Matrix.IsOneSided (h i))
    (hdim : ∀ i ∈ Cr, 1 ≤ dim i)
    (hcross : ∀ i ∈ Cr, Matrix.HasProductDecomposition (h i) c₀ (dim i ^ 2))
    (hΨ : ‖Ψ‖ = 1) (hp : ∀ j, 0 ≤ p j)
    (hrow : ∀ j k, ⟪schmidtRow Ψ j, schmidtRow Ψ k⟫_ℂ = if j = k then (p j : ℂ) else 0)
    {g₀ : ℝ} (hg₀ : 0 < g₀) (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : ∀ t : ℝ, g₀ * (1 - ‖⟪Ψ, tilt Ψ p t⟫_ℂ‖ ^ 2) ≤
      (⟪tilt Ψ p t, toEuclideanLin (∑ i, h i) (tilt Ψ p t)⟫_ℂ).re - E₀)
    {u : ℝ} (hu : |u| ≤ tailRadius (c₀ / g₀) (cutLogBudget Cr dim)) :
    Real.log (surprisalMoment p u) ≤
      u * ∑ j, Real.negMulLog (p j) +
        512 * Real.exp 1 * (c₀ / g₀) * cutLogBudget Cr dim * u ^ 2 := by
  have hs := sum_eq_one_of_schmidtRow hΨ hrow
  have hϑ : 0 ≤ c₀ / g₀ := div_nonneg hc₀ hg₀.le
  have key (t : ℝ) (ht : |t| ≤ 1 / 2)
      (ht' : ∀ i ∈ Cr, |t| ≤ 1 / (8 * Real.log (Real.exp 1 * dim i))) :
      (1 - 128 * Real.exp 1 * (c₀ / g₀) * cutLogBudget Cr dim * t ^ 2) * surprisalMoment p t ≤
        surprisalMoment p (t / 2) ^ 2 := by
    have hM := surprisalMoment_pos hp hs t
    have hexc := re_inner_tilt_sub_le hherm hnorm hone hdim hcross hp hs hrow heig ht ht'
    have hg := hgap t
    rw [inner_tilt hrow t, norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hM.le] at hg
    have hB : ∑ i ∈ Cr, Real.log (Real.exp 1 * dim i) ^ 2 ≤ cutLogBudget Cr dim := by
      unfold cutLogBudget; linarith
    set B := cutLogBudget Cr dim
    set M2 := surprisalMoment p (t / 2)
    have h1 : g₀ * (1 - M2 ^ 2 / surprisalMoment p t) ≤
        g₀ * (128 * Real.exp 1 * (c₀ / g₀) * B * t ^ 2) := by
      have h2 : g₀ * (128 * Real.exp 1 * (c₀ / g₀) * B * t ^ 2) =
          128 * Real.exp 1 * c₀ * B * t ^ 2 := by field_simp
      rw [h2]
      refine (hg.trans hexc).trans ?_
      have := Real.exp_pos 1
      gcongr
    have h4 := le_of_mul_le_mul_left h1 hg₀
    exact (le_div_iff₀ hM).mp (by linarith)
  have h1 := log_surprisalMoment_le_of_gap hp hs
    (K := 128 * Real.exp 1 * (c₀ / g₀) * cutLogBudget Cr dim)
    (by have := one_le_cutLogBudget Cr dim; positivity)
    (fun t ht ↦ (tailRadius_facts hϑ hdim ht).2.2)
    (fun t ht ↦ key t (tailRadius_facts hϑ hdim ht).1 (tailRadius_facts hϑ hdim ht).2.1) hu
  linarith

end Diagonal

omit [DecidableEq α] in
/-- **The tail from the moments**, for any probabilities. -/
theorem surprisalTail_le_of_forall_moment {p : α → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    {ϑ B : ℝ} (hϑ : 0 ≤ ϑ) (hB : 1 ≤ B)
    (h : ∀ u : ℝ, |u| ≤ tailRadius ϑ B → Real.log (surprisalMoment p u) ≤
      u * ∑ j, Real.negMulLog (p j) + 512 * Real.exp 1 * ϑ * B * u ^ 2) (w : ℝ) :
    surprisalTail p (∑ j, Real.negMulLog (p j)) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) *
        Real.exp (-(w / (32 * Real.sqrt ((1 + ϑ) * B))))) := by
  set R := Real.sqrt ((1 + ϑ) * B)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = (1 + ϑ) * B := Real.sq_sqrt (by positivity)
  set r := tailRadius ϑ B
  have hr : r = 1 / (32 * R) := rfl
  have hr0 : 0 < r := by rw [hr]; positivity
  have hplus := h r (by rw [abs_of_pos hr0])
  have hminus := h (-r) (by rw [abs_neg, abs_of_pos hr0])
  rw [neg_sq] at hminus
  refine le_min (surprisalTail_le_one hp hs _ _)
    ((surprisalTail_le hp hs (w := w) hr0 hplus hminus).trans ?_)
  have hCr : 512 * Real.exp 1 * ϑ * B * r ^ 2 ≤ Real.exp 1 / 2 := by
    rw [hr, div_pow, mul_pow, hRsq]
    have h1 : 512 * Real.exp 1 * ϑ * B * (1 ^ 2 / (32 ^ 2 * ((1 + ϑ) * B))) =
        Real.exp 1 / 2 * (ϑ / (1 + ϑ)) := by
      have hB0 : B ≠ 0 := by linarith
      field_simp; ring
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hrw : r * w = w / (32 * R) := by rw [hr]; ring
  rw [hrw]
  gcongr

section Main

variable {ι : Type*} [Fintype ι] {h : ι → Matrix (α × β) (α × β) ℂ} {c₀ : ℝ}
  {Cr : Finset ι} {dim : ι → ℕ} {Ψ : EuclideanSpace ℂ (α × β)} {E₀ g₀ : ℝ} {ρ : Matrix α α ℂ}

/-- **The moments of the surprisal from a gap for functions of the marginal.** This is QICLean's
`Entropy.log_surprisalMoment_eigenvalues_le` with `Entropy.HasMarginalGap` in place of a gap on all
states. -/
theorem log_surprisalMoment_eigenvalues_le_of_marginalGap (hherm : ∀ i, (h i).IsHermitian)
    (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀) (hone : ∀ i ∉ Cr, Matrix.IsOneSided (h i))
    (hdim : ∀ i ∈ Cr, 1 ≤ dim i)
    (hcross : ∀ i ∈ Cr, Matrix.HasProductDecomposition (h i) c₀ (dim i ^ 2)) (hΨ : ‖Ψ‖ = 1)
    (hg₀ : 0 < g₀) (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : HasMarginalGap (∑ i, h i) Ψ ρ E₀ g₀)
    (hρdef : partialTraceRight (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) = ρ)
    (hρ : ρ.IsHermitian) {u : ℝ} (hu : |u| ≤ tailRadius (c₀ / g₀) (cutLogBudget Cr dim)) :
    Real.log (surprisalMoment hρ.eigenvalues u) ≤
      u * vonNeumannEntropy ρ hρ + 512 * Real.exp 1 * (c₀ / g₀) * cutLogBudget Cr dim * u ^ 2 := by
  have hpsd : ρ.PosSemidef := hρdef ▸ (posSemidef_vecMulVec_self_star _).partialTraceRight
  set U : Matrix α α ℂ := (hρ.eigenvectorUnitary : Matrix α α ℂ) with hUdef
  have hU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU' : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  set V := cutBasisChange (β := β) U
  obtain ⟨hV, hV'⟩ := cutBasisChange_conjTranspose_mul_self (β := β) hU hU'
  have hsumconj : ∑ i, V * h i * Vᴴ = V * (∑ i, h i) * Vᴴ := by
    rw [Finset.mul_sum, Finset.sum_mul]
  have hnormV (x : EuclideanSpace ℂ (α × β)) : ‖toEuclideanLin V x‖ = ‖x‖ :=
    norm_toEuclideanLin_of_conjTranspose_mul_self hV x
  have hinnerV (x y : EuclideanSpace ℂ (α × β)) :
      ⟪toEuclideanLin V x, toEuclideanLin V y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hV, toLpLin_one, LinearMap.id_apply]
  have hconjV (x : EuclideanSpace ℂ (α × β)) : toEuclideanLin (V * (∑ i, h i) * Vᴴ)
      (toEuclideanLin V x) = toEuclideanLin V (toEuclideanLin (∑ i, h i) x) := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply Vᴴ, hV,
      toLpLin_one, LinearMap.id_apply]
  have hrow (j k) : ⟪schmidtRow (toEuclideanLin V Ψ) j, schmidtRow (toEuclideanLin V Ψ) k⟫_ℂ =
      if j = k then (hρ.eigenvalues j : ℂ) else 0 := by
    rw [schmidtRow_cutBasisChange_inner hρdef]
    have hd := hρ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hd
    change (Uᴴ * ρ * U) k j = _
    rw [hd, diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  have hΨ' : ‖toEuclideanLin V Ψ‖ = 1 := (hnormV Ψ).trans hΨ
  have hs := sum_eq_one_of_schmidtRow hΨ' hrow
  refine log_surprisalMoment_le_of_tilt_gap (h := fun i ↦ V * h i * Vᴴ)
    (fun i ↦ isHermitian_mul_mul_conjTranspose V (hherm i)) hc₀
    (fun i ↦ (norm_mul_mul_conjTranspose_le hV _).trans (hnorm i))
    (fun i hi ↦ isOneSided_conj hU (hone i hi)) hdim
    (fun i hi ↦ hasProductDecomposition_conj hU' (hcross i hi)) hΨ' hpsd.eigenvalues_nonneg hrow
    hg₀ (by rw [hsumconj, hconjV, heig, map_smul]) (fun t ↦ ?_) hu
  -- the tilted vector is a function of the marginal applied to `Ψ`
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(t / 2) * Real.log x) / √(surprisalMoment hρ.eigenvalues t)
  have htilt : tilt (toEuclideanLin V Ψ) hρ.eigenvalues t =
      toEuclideanLin V (toEuclideanLin (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) Ψ) := by
    have hA : cfc g ρ = U * diagonal (fun i ↦ ((g (hρ.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      rw [hρ.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
    have h3 : V * (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) =
        (diagonal (fun i ↦ ((g (hρ.eigenvalues i) : ℝ) : ℂ)) ⊗ₖ (1 : Matrix β β ℂ)) * V := by
      change (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * _ = _ * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
        Matrix.one_mul]
    rw [← toEuclideanLin_mul_apply, h3, toEuclideanLin_mul_apply]
    have h4 : (1 : Matrix β β ℂ) = diagonal fun _ ↦ 1 := rfl
    ext ⟨i, b⟩
    rw [h4, diagonal_kronecker_diagonal]
    refine Eq.trans ?_ (mulVec_diagonal _ _ _).symm
    rw [mul_one]
    rfl
  have h1 := hgap g
  have h2 := norm_tilt hpsd.eigenvalues_nonneg hs hrow t
  rw [htilt, hnormV] at h2
  simp only [h2, one_pow, mul_one] at h1
  rwa [htilt, hinnerV, hsumconj, hconjV, hinnerV]

/-- **The tail of the surprisal from a gap for functions of the marginal.** This is QICLean's
`Entropy.surprisalTail_eigenvalues_le` with `Entropy.HasMarginalGap` in place of a gap on all
states. -/
theorem surprisalTail_eigenvalues_le_of_marginalGap (hherm : ∀ i, (h i).IsHermitian)
    (hc₀ : 0 ≤ c₀) (hnorm : ∀ i, ‖h i‖ ≤ c₀) (hone : ∀ i ∉ Cr, Matrix.IsOneSided (h i))
    (hdim : ∀ i ∈ Cr, 1 ≤ dim i)
    (hcross : ∀ i ∈ Cr, Matrix.HasProductDecomposition (h i) c₀ (dim i ^ 2)) (hΨ : ‖Ψ‖ = 1)
    (hg₀ : 0 < g₀) (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : HasMarginalGap (∑ i, h i) Ψ ρ E₀ g₀)
    (hρdef : partialTraceRight (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) = ρ)
    (hρ : ρ.IsHermitian) (w : ℝ) :
    surprisalTail hρ.eigenvalues (vonNeumannEntropy ρ hρ) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) *
        Real.exp (-(w / (32 * Real.sqrt ((1 + c₀ / g₀) * cutLogBudget Cr dim))))) := by
  have hpsd : ρ.PosSemidef := hρdef ▸ (posSemidef_vecMulVec_self_star _).partialTraceRight
  exact surprisalTail_le_of_forall_moment hpsd.eigenvalues_nonneg
    (sum_eigenvalues_partialTraceRight_eq_one hΨ hρdef hρ) (div_nonneg hc₀ hg₀.le)
    (one_le_cutLogBudget Cr dim) (fun u hu ↦ log_surprisalMoment_eigenvalues_le_of_marginalGap hherm
      hc₀ hnorm hone hdim hcross hΨ hg₀ heig hgap hρdef hρ hu) w

end Main

/-! ### Invariant vectors -/

/-- **Functions of the marginal preserve the invariance under products.** If `A` is an operator on
the first factor that commutes with `ρ`, `B` one on the second factor, and `(A ⊗ B) Ψ = Ψ`, then
`(A ⊗ B) (g(ρ) ⊗ 1) Ψ = (g(ρ) ⊗ 1) Ψ`. -/
theorem kronecker_mulVec_cfc_eq {A ρ : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : Commute A ρ)
    {Ψ : EuclideanSpace ℂ (α × β)} (hΨ : toEuclideanLin (A ⊗ₖ B) Ψ = Ψ) (g : ℝ → ℝ) :
    toEuclideanLin (A ⊗ₖ B) (toEuclideanLin (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) Ψ) =
      toEuclideanLin (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) Ψ := by
  have h1 : (A ⊗ₖ B) * (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) =
      (cfc g ρ ⊗ₖ (1 : Matrix β β ℂ)) * (A ⊗ₖ B) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ((hA.symm.cfc_real g).symm).eq]
  rw [← toEuclideanLin_mul_apply, h1, toEuclideanLin_mul_apply, hΨ]

/-- If a product of unitary operators leaves `Ψ` invariant, the first commutes with the marginal. -/
theorem commute_partialTraceRight_of_kronecker {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {Ψ : EuclideanSpace ℂ (α × β)}
    (hΨ : toEuclideanLin (A ⊗ₖ B) Ψ = Ψ) :
    Commute A (partialTraceRight (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))) := by
  set ρ := partialTraceRight (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) with hρ
  have h1 : (A ⊗ₖ B) * vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)) * (A ⊗ₖ B)ᴴ =
      vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)) := by
    have h2 : (A ⊗ₖ B) *ᵥ WithLp.ofLp Ψ = WithLp.ofLp Ψ := congrArg WithLp.ofLp hΨ
    rw [mul_vecMulVec, vecMulVec_mul, h2, ← star_mulVec, h2]
  have h3 : ρ = A * ρ * Aᴴ := by
    conv_lhs => rw [hρ, ← h1]
    exact partialTraceRight_kronecker_conj_of_right_isometry A B hB _
  change A * ρ = ρ * A
  conv_rhs => rw [h3]
  rw [Matrix.mul_assoc, hA, Matrix.mul_one]

end Entropy

/-! ### A cut of a system of sites -/

namespace LGT

namespace CrossingTerms

open ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {ι : Type*} [Fintype ι]
  {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {D : ι → Finset V} {c₀ E₀ g₀ : ℝ}
  {Ψ : EuclideanSpace ℂ (∀ v, Fin (n v))} {B : Finset V}

/-- **The tail of the surprisal at a cut `B`, from a gap for the vectors `g(ρ_B) Ψ` only.** This is
`LGT.CrossingTerms.surprisalTail_cut_le` with a weaker hypothesis on the gap: it is not assumed that
`E₀` is the least energy. The norms of the terms that do not cross the cut are arbitrary. -/
theorem surprisalTail_cut_le_of_marginalGap (hsupp : ∀ i, IsSupportedOn (h i) (D i))
    (hherm : ∀ i, (h i).IsHermitian) (hc₀ : 0 < c₀)
    (hnorm : ∀ i ∈ crossingTerms D B, ‖h i‖ ≤ c₀) (hΨ : ‖Ψ‖ = 1) (hg₀ : 0 < g₀)
    (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : ∀ g : ℝ → ℝ, let y := toEuclideanLin (place B (cfc g (regionState Ψ B))) Ψ
      g₀ * (‖y‖ ^ 2 - ‖⟪Ψ, y⟫_ℂ‖ ^ 2) ≤
        (⟪y, toEuclideanLin (∑ i, h i) y⟫_ℂ).re - E₀ * ‖y‖ ^ 2) (w : ℝ) :
    Entropy.surprisalTail (regionState_isHermitian B Ψ).eigenvalues (regionEntropy Ψ B) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) * Real.exp (-(w / (32 * Real.sqrt
        ((1 + c₀ / g₀) * cutLogBudget D n B))))) := by
  obtain ⟨m, h', h1, h2, h3, h4, h5⟩ := exists_divided hsupp hherm hc₀ hnorm
  rw [← h4] at heig
  simp only [← h4] at hgap
  rw [← h5]
  set H := ∑ j, h' j with hH
  have hHh : H.IsHermitian := by
    rw [hH, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  -- some lower bound of the energy, to use the coordinates of the cut
  set W := vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)) with hW
  have hWh : W.IsHermitian := (posSemidef_vecMulVec_self_star _).isHermitian
  have hΨ1 : star (WithLp.ofLp Ψ) ⬝ᵥ WithLp.ofLp Ψ = 1 :=
    EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hΨ
  have hWΨ : W *ᵥ WithLp.ofLp Ψ = WithLp.ofLp Ψ := by
    rw [hW, vecMulVec_mulVec, hΨ1]
    simp
  have hWW : W * W = W := by rw [hW, vecMulVec_mul_vecMulVec, hΨ1, one_smul]
  have hHΨ : H *ᵥ WithLp.ofLp Ψ = (E₀ : ℂ) • WithLp.ofLp Ψ := congrArg WithLp.ofLp heig
  have hHW : H * W = (E₀ : ℂ) • W := by rw [hW, mul_vecMulVec, hHΨ, smul_vecMulVec]
  have hWH : W * H = (E₀ : ℂ) • W := by
    have := congrArg conjTranspose hHW
    rwa [conjTranspose_mul, hHh.eq, hWh.eq, conjTranspose_smul, hWh.eq, Complex.star_def,
      Complex.conj_ofReal] at this
  obtain ⟨l, hl⟩ := SpectralFilter.exists_posSemidef_gap (H := H) (P := W) (Ω := Ψ) (E₀ := E₀)
    (Δ := 0) hWh hWW hHh (by rw [Commute, SemiconjBy, hHW, hWH]) hWΨ (by
      rw [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.mul_sub, hWH, Matrix.mul_smul,
        Matrix.mul_one, sub_self, Matrix.zero_mul]
      exact PosSemidef.zero)
  have hl' : (H - (E₀ : ℂ) • 1 - ((-l : ℝ) : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef := by
    convert hl using 1
    rw [← hW]
    push_cast
    simp only [zero_smul, sub_zero, neg_smul, sub_neg_eq_add]
    abel
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, -⟩ := cut_transport (B := B) h1 h2 h3 hΨ heig hl'
  refine Entropy.surprisalTail_eigenvalues_le_of_marginalGap k1 hc₀.le k2 k3 k4 k5 k6 hg₀ k7
    (fun g ↦ ?_) (regionState_eq_partialTraceRight_cutVector B Ψ).symm
    (regionState_isHermitian B Ψ) w
  -- the gap in the coordinates of the cut
  have hsum : ∑ j, cutOperator B (h' j) = cutOperator B H := by
    ext a b
    simp [cutOperator, hH, Matrix.sum_apply]
  set y := toEuclideanLin (place B (cfc g (regionState Ψ B))) Ψ with hy
  have h6 : toEuclideanLin (cfc g (regionState Ψ B) ⊗ₖ
      (1 : Matrix ((v : {v // v ∉ B}) → Fin (n v)) ((v : {v // v ∉ B}) → Fin (n v)) ℂ))
        (cutVector B Ψ) = cutVector B y := by
    rw [hy, Entropy.cutVector_toEuclideanLin, cutOperator_place]
  intro y'
  have h7 : y' = cutVector B y := h6
  rw [h7, hsum, ← Entropy.cutVector_toEuclideanLin, Entropy.norm_cutVector]
  have hinner (a b : EuclideanSpace ℂ (∀ v, Fin (n v))) :
      ⟪cutVector B a, cutVector B b⟫_ℂ = ⟪a, b⟫_ℂ :=
    LinearIsometryEquiv.inner_map_map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (cutEquiv (fun v ↦ Fin (n v)) B)) a b
  rw [hinner, hinner]
  exact hgap g

end CrossingTerms

end LGT

end
