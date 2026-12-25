/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Hermitian.HermitianPartSum
import QICLean.ManyBody.Entropy.Typical.PlaneMarginalTails

/-!
# The spectrum of a marginal, with the norms of the terms that cross the cut only

Let `H = ∑_i h_i` on a finite tensor product with sites of dimensions `n_v` have an eigenvector `Ψ`
with a gap `g₀` above it. Lemma 3.1 of the area-law manuscript bounds the fluctuations of the
surprisal `-log p_i` of the eigenvalues `p_i` of the marginal of `Ψ` on a set `B` of sites. The
statement in QICLean (`Entropy.surprisalTail_cut_le`) assumes `‖h_i‖ ≤ c₀` for all terms. For a
lattice gauge theory with a cutoff that grows with the distance this is not enough, since the
electric energy of a link is not bounded by a constant.

**The bound on the norm is needed for the terms that cross the cut only**, that is for the terms
whose support meets both `B` and its complement. On-site terms do not cross a cut, and can have any
norm. The constants are those of QICLean.

*Proof.* The theorem in QICLean is applied to another decomposition of `H`. A term `h_i` that does
not cross the cut is replaced by `m` copies of `h_i / m`, with `m > ‖h_i‖ / c₀`. The number of terms
that do not cross the cut does not enter the bound. This needs `c₀ > 0`.

The statements mention no gauge theory. They generalize statements of QICLean and are to be moved
there.

## Main results

* `LGT.CrossingTerms.log_surprisalMoment_cut_le`, `LGT.CrossingTerms.surprisalTail_cut_le`,
  `LGT.CrossingTerms.one_sub_rpow_le_typicalMass_cut` — the three bounds for one cut.
* `LGT.CrossingTerms.surprisalTail_regionState_le` — the tail for the unique ground state of an
  interaction whose sites have different dimensions, in the form of
  `ManyBody.PlaneInteraction.surprisalTail_regionState_le`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.1, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean. The restriction to the crossing terms is the library's own.
-/

open Matrix ManyBody
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace CrossingTerms

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {ι : Type*} [Fintype ι]
  {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {D : ι → Finset V} {c₀ E₀ g₀ : ℝ}
  {Ψ : EuclideanSpace ℂ (∀ v, Fin (n v))} {B : Finset V}

/-- **Terms that do not cross the cut can be divided** into terms of norm at most `c₀`, without a
change of the sum, of the budget of the cut or of the supports. -/
theorem exists_divided (hsupp : ∀ i, IsSupportedOn (h i) (D i)) (hherm : ∀ i, (h i).IsHermitian)
    (hc₀ : 0 < c₀) (hnorm : ∀ i ∈ crossingTerms D B, ‖h i‖ ≤ c₀) :
    ∃ (m : ι → ℕ) (h' : (Σ i, Fin (m i)) → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ),
      (∀ j, IsSupportedOn (h' j) (D j.1)) ∧ (∀ j, (h' j).IsHermitian) ∧ (∀ j, ‖h' j‖ ≤ c₀) ∧
      ∑ j, h' j = ∑ i, h i ∧
      cutLogBudget (fun j : Σ i, Fin (m i) ↦ D j.1) n B = cutLogBudget D n B := by
  classical
  let m : ι → ℕ := fun i ↦ if i ∈ crossingTerms D B then 1 else ⌈‖h i‖ / c₀⌉₊ + 1
  have hm : ∀ i, 0 < m i := fun i ↦ by simp only [m]; split_ifs <;> omega
  have hm' : ∀ i, (0 : ℝ) < m i := fun i ↦ by exact_mod_cast hm i
  refine ⟨m, fun j ↦ ((m j.1 : ℝ)⁻¹ : ℂ) • h j.1, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · exact (supportedOperators _ (D j.1)).smul_mem (hsupp j.1) _
  · have h1 := (hherm j.1).smul (k := ((m j.1 : ℝ)⁻¹ : ℝ)) (IsSelfAdjoint.all _)
    convert h1 using 1
    ext a b
    simp
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hm' _).le,
      inv_mul_le_iff₀ (hm' _)]
    by_cases hj : j.1 ∈ crossingTerms D B
    · have : m j.1 = 1 := by simp only [m, hj, ite_true]
      rw [this, Nat.cast_one, one_mul]
      exact hnorm _ hj
    · have : (m j.1 : ℝ) = ⌈‖h j.1‖ / c₀⌉₊ + 1 := by simp only [m, hj, ite_false]; push_cast; rfl
      rw [this, ← div_le_iff₀ hc₀]
      linarith [Nat.le_ceil (‖h j.1‖ / c₀)]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (m i : ℂ) ≠ 0 := by exact_mod_cast (hm i).ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    push_cast
    rw [mul_inv_cancel₀ h2, one_smul]
  · change 1 + ∑ j ∈ crossingTerms (fun j : Σ i, Fin (m i) ↦ D j.1) B, _ = 1 + ∑ i ∈ _, _
    congr 1
    have h3 : crossingTerms (fun j : Σ i, Fin (m i) ↦ D j.1) B =
        (crossingTerms D B).sigma fun _ ↦ Finset.univ := by
      ext j; simp [mem_crossingTerms]
    rw [h3, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : m i = 1 := by simp only [m, hi, ite_true]
    simp [this]

variable {ρ : Matrix ((v : {v // v ∈ B}) → Fin (n v)) ((v : {v // v ∈ B}) → Fin (n v)) ℂ}

/-- **The moments of the surprisal**, `Entropy.log_surprisalMoment_cut_le` with a bound on the norms
of the crossing terms only. -/
theorem log_surprisalMoment_cut_le (hsupp : ∀ i, IsSupportedOn (h i) (D i))
    (hherm : ∀ i, (h i).IsHermitian) (hc₀ : 0 < c₀)
    (hnorm : ∀ i ∈ crossingTerms D B, ‖h i‖ ≤ c₀) (hΨ : ‖Ψ‖ = 1) (hg₀ : 0 < g₀)
    (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (g₀ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef)
    (hρdef : partialTraceRight (vecMulVec (WithLp.ofLp (cutVector B Ψ))
      (star (WithLp.ofLp (cutVector B Ψ)))) = ρ) (hρ : ρ.IsHermitian) {u : ℝ}
    (hu : |u| ≤ Entropy.tailRadius (c₀ / g₀) (cutLogBudget D n B)) :
    Real.log (Entropy.surprisalMoment hρ.eigenvalues u) ≤
      u * vonNeumannEntropy ρ hρ +
        512 * Real.exp 1 * (c₀ / g₀) * cutLogBudget D n B * u ^ 2 := by
  obtain ⟨m, h', h1, h2, h3, h4, h5⟩ := exists_divided hsupp hherm hc₀ hnorm
  rw [← h4] at heig hgap
  rw [← h5] at hu ⊢
  exact Entropy.log_surprisalMoment_cut_le h1 h2 hc₀.le h3 hΨ hg₀ heig hgap hρdef hρ hu

/-- **The tail of the surprisal**, `Entropy.surprisalTail_cut_le` with a bound on the norms of the
crossing terms only. -/
theorem surprisalTail_cut_le (hsupp : ∀ i, IsSupportedOn (h i) (D i))
    (hherm : ∀ i, (h i).IsHermitian) (hc₀ : 0 < c₀)
    (hnorm : ∀ i ∈ crossingTerms D B, ‖h i‖ ≤ c₀) (hΨ : ‖Ψ‖ = 1) (hg₀ : 0 < g₀)
    (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (g₀ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef)
    (hρdef : partialTraceRight (vecMulVec (WithLp.ofLp (cutVector B Ψ))
      (star (WithLp.ofLp (cutVector B Ψ)))) = ρ) (hρ : ρ.IsHermitian) (w : ℝ) :
    Entropy.surprisalTail hρ.eigenvalues (vonNeumannEntropy ρ hρ) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) * Real.exp (-(w / (32 * Real.sqrt
        ((1 + c₀ / g₀) * cutLogBudget D n B))))) := by
  obtain ⟨m, h', h1, h2, h3, h4, h5⟩ := exists_divided hsupp hherm hc₀ hnorm
  rw [← h4] at heig hgap
  rw [← h5]
  exact Entropy.surprisalTail_cut_le h1 h2 hc₀.le h3 hΨ hg₀ heig hgap hρdef hρ w

/-- **The typical spectrum**, `Entropy.one_sub_rpow_le_typicalMass_cut` with a bound on the norms of
the crossing terms only. -/
theorem one_sub_rpow_le_typicalMass_cut (hsupp : ∀ i, IsSupportedOn (h i) (D i))
    (hherm : ∀ i, (h i).IsHermitian) (hc₀ : 0 < c₀)
    (hnorm : ∀ i ∈ crossingTerms D B, ‖h i‖ ≤ c₀) (hΨ : ‖Ψ‖ = 1) (hg₀ : 0 < g₀)
    (heig : toEuclideanLin (∑ i, h i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : ((∑ i, h i) - (E₀ : ℂ) • 1 -
      (g₀ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef)
    (hρdef : partialTraceRight (vecMulVec (WithLp.ofLp (cutVector B Ψ))
      (star (WithLp.ofLp (cutVector B Ψ)))) = ρ) (hρ : ρ.IsHermitian) (N : ℕ) (M : ℝ) :
    1 - ((N : ℝ) + 2) ^ (-M) ≤
      Entropy.typicalMass hρ.eigenvalues (vonNeumannEntropy ρ hρ)
        (Entropy.concentrationWidth (c₀ / g₀) (cutLogBudget D n B) N M) := by
  obtain ⟨m, h', h1, h2, h3, h4, h5⟩ := exists_divided hsupp hherm hc₀ hnorm
  rw [← h4] at heig hgap
  rw [← h5]
  exact Entropy.one_sub_rpow_le_typicalMass_cut h1 h2 hc₀.le h3 hΨ hg₀ heig hgap hρdef hρ N M

/-- **The tail for the ground state of an interaction.** Let the sites have dimensions `n_v`, let
the terms `h_i` be Hermitian and supported on `D_i`, and let `‖h_i‖ ≤ J` for the terms that cross
the cut `A`, `J > 0`. If the sum has the unique ground state `Ω` with a gap `Δ > 0`, the surprisal
of the state on `A` has the tail of Lemma 3.1 around the entropy. The other terms, for example the
terms on one site, can have any norm. -/
theorem surprisalTail_regionState_le (hsupp : ∀ i, IsSupportedOn (h i) (D i))
    (hherm : ∀ i, (h i).IsHermitian) {J Δ : ℝ} (hJ : 0 < J) (A : Finset V)
    (hnorm : ∀ i ∈ crossingTerms D A, ‖h i‖ ≤ J) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΔ : 0 < Δ) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped (∑ i, h i) E₀ Δ)
    (hspan : groundSpace (∑ i, h i) E₀ = Submodule.span ℂ {Ω}) (w : ℝ) :
    Entropy.surprisalTail (regionState_isHermitian A Ω).eigenvalues (regionEntropy Ω A) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) *
        Real.exp (-(w / (32 * Real.sqrt ((1 + J / Δ) * cutLogBudget D n A))))) :=
  surprisalTail_cut_le hsupp hherm hJ hnorm hΩ hΔ
    (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω))
    (hgap.posSemidef_sub_smul_one (isHermitian_sum _ fun i _ ↦ hherm i) hΩ hspan)
    (regionState_eq_partialTraceRight_cutVector A Ω).symm (regionState_isHermitian A Ω) w

end CrossingTerms

end LGT

end
