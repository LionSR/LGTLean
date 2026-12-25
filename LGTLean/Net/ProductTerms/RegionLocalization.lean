/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.DressedLocalization
import LGTLean.Net.ProductTerms.PositiveConstraints
import QICLean.ManyBody.Hamiltonian.PlaneLocalization

/-!
# Localization on a region in the presence of large on-site terms

Let `H` be a Hamiltonian of range `R` on a finite set `Λ` of sites of the plane, whose terms on two
or more sites have norm at most `J`. The terms on one site are arbitrary Hermitian matrices. An
operator on a region `S`, evolved for a time `t`, is close to an operator on the neighbourhood of
radius `l` of `S`, up to `2 C |Λ| e^{v |t| - l/2}`, and **`C` and `v` depend on `R` and `J` only**
(`LGT.ProductTerms.region_localization_onsite`). In QICLean's
`ManyBody.quasilocal_region_localization` the bound `J` is one of all terms, the on-site terms
included.

From this we obtain the Gaussian integral of `ManyBody.supported_gaussian_integral`, an operator on
a neighbourhood which intertwines two Hamiltonians that differ on a region, with the same
improvement of the constants (`LGT.ProductTerms.supported_gaussian_integral_onsite`). The two
Hamiltonians may have parts `N'` and `N` that commute with the rest: if `e^{itN'} W e^{-itN}` acts
on a fixed region, **the norms of these parts do not enter** either.

The statements mention no gauge theory and belong in QICLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  proof of Lemma 3.3, as formalized in QICLean. The manuscript was not consulted for this file; the
  number is that recorded in TNLean.
-/

open Matrix ManyBody MeasureTheory ProbabilityTheory QuantumCircuit
  SpectralFilter
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace ProductTerms

variable {Λ : Finset (ℤ × ℤ)} {q R : ℕ} {J : ℝ}

/-- The part of the interaction on two or more sites. -/
def offsite (h : PlaneInteraction Λ q R) : PlaneInteraction Λ q R where
  term X := if 2 ≤ X.val.card then h.term X else 0
  mem X := by
    split_ifs
    · exact h.mem X
    · exact zero_mem _

/-- The term on one site. -/
def onsite (h : PlaneInteraction Λ q R) (x : ↥Λ) : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ :=
  h.term ⟨{x}, isAdmissibleSupport_singleton Λ R x⟩

theorem offsite_term_of_two_le (h : PlaneInteraction Λ q R) {X : AdmissibleSupport Λ R}
    (hX : 2 ≤ X.val.card) : (offsite h).term X = h.term X := ite_eq_left hX

theorem norm_offsite_term_le (h : PlaneInteraction Λ q R) (hJ : 0 ≤ J)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J)
    (X : AdmissibleSupport Λ R) :
    ‖(offsite h).term X‖ ≤ J := by
  simp only [offsite]
  split_ifs with hX
  · exact hhJ X hX
  · simpa using hJ

theorem isHermitian_offsite_term (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (X : AdmissibleSupport Λ R) : ((offsite h).term X).IsHermitian := by
  simp only [offsite]
  split_ifs
  · exact hh X
  · exact isHermitian_zero

/-- The Hamiltonian is the sum of the terms on one site and of the others. -/
theorem hamiltonian_eq_onsite_add_offsite (h : PlaneInteraction Λ q R) :
    h.hamiltonian = ∑ x, onsite h x + ∑ X, (offsite h).term X := by
  classical
  change ∑ X, h.term X = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun X : AdmissibleSupport Λ R ↦ ¬ 2 ≤ X.val.card) h.term]
  congr 1
  · refine (Finset.sum_bij (fun x _ ↦ ⟨{x}, isAdmissibleSupport_singleton Λ R x⟩) (fun x _ ↦ ?_)
      (fun x _ y _ hxy ↦ ?_) (fun X hX ↦ ?_) fun x _ ↦ rfl).symm
    · simp
    · simpa using hxy
    · have h1 := X.property.1.card_pos
      have h2 := (Finset.mem_filter.1 hX).2
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by omega : X.val.card = 1)
      exact ⟨x, Finset.mem_univ x, Subtype.ext hx.symm⟩
  · simp only [not_not]
    rw [Finset.sum_filter]
    rfl

/-- The prefactor `C` of the localization, a function of the range. -/
def onsitePrefactor (R : ℕ) : ℝ := localizationPrefactor R 2 2

/-- The velocity `v` of the localization, a function of the range and of the bound `J` for the terms
on two or more sites. -/
def onsiteVelocity (R : ℕ) (J : ℝ) : ℝ :=
  localizationVelocity R (1 + 2 * R * (R + 1)) ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) * J)

theorem onsitePrefactor_nonneg (R : ℕ) : 0 ≤ onsitePrefactor R :=
  localizationPrefactor_nonneg R 2 2

theorem onsiteVelocity_pos (R : ℕ) (J : ℝ) : 0 < onsiteVelocity R J :=
  localizationVelocity_pos _ _ _

/-- **Localization on a region, with constants that do not see the on-site terms.** Let the terms of
`h` on two or more sites have norm at most `J`. For `A` on `S`, the evolved operator `τ_t(A)`
differs from its expectation onto the neighbourhood of radius `l` of `S` by at most
`‖A‖ min {2, 2 C |Λ| e^{v |t| - l/2}}`. The terms on one site are arbitrary Hermitian matrices. -/
theorem region_localization_onsite (hq : 1 ≤ q) (hJ : 0 ≤ J) (h : PlaneInteraction Λ q R)
    (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J) (S : Finset ↥Λ)
    {A : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} (hA : A ∈ supportedOperators (fun _ ↦ Fin q) S)
    (l : ℕ) (t : ℝ) :
    ‖heisenbergEvolution h.hamiltonian t A -
        regionExpectation (graphNeighborhood (planeDomainGraph Λ) S l)
          (heisenbergEvolution h.hamiltonian t A)‖ ≤
      ‖A‖ * min 2 (2 * onsitePrefactor R * (Λ.card : ℝ) *
        Real.exp (onsiteVelocity R J * |t| - 1 / 2 * l)) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set C := onsitePrefactor R
  set v := onsiteVelocity R J
  have hC : 0 ≤ C := onsitePrefactor_nonneg R
  have hHh : h.hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hh
  have hτ (s : ℝ) (B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) :
      ‖heisenbergEvolution h.hamiltonian s B‖ = ‖B‖ :=
    norm_hermitianUnitaryPath_conj hHh B s
  have hdisj (y : ↥Λ) (hy : y ∉ graphNeighborhood (planeDomainGraph Λ) S l) :
      Disjoint S (graphBall (planeDomainGraph Λ) y l) :=
    Finset.disjoint_left.mpr fun x hxS hxball ↦
      (lt_edist_of_notMem_graphNeighborhood hy hxS).not_ge
        (by simpa only [SimpleGraph.edist_comm] using (mem_graphBall.mp hxball))
  have hskew : Complex.I • h.hamiltonian ∈ skewAdjoint (Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) :=
    hHh.isSelfAdjoint.I_smul_mem_skewAdjoint (K := ℂ)
  have hreverse (U : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) :
      ‖heisenbergEvolution h.hamiltonian t A * U - U * heisenbergEvolution h.hamiltonian t A‖ =
      ‖A * heisenbergEvolution h.hamiltonian (-t) U -
        heisenbergEvolution h.hamiltonian (-t) U * A‖ := by
    simpa only [heisenbergEvolution_def, neg_neg] using
      norm_exp_commutator_eq (Complex.I • h.hamiltonian) hskew A U t
  have hnear (y : ↥Λ) (U : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ)
      (hU : U ∈ supportedOperators (fun _ ↦ Fin q) ({y} : Finset ↥Λ))
      (hUu : U ∈ unitary (Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ)) :
      ‖heisenbergEvolution h.hamiltonian (-t) U -
        regionExpectation (graphBall (planeDomainGraph Λ) y l)
          (heisenbergEvolution h.hamiltonian (-t) U)‖ ≤ C * Real.exp (v * |t| - 1 / 2 * l) := by
    have h1 := norm_heisenberg_sub_regionExpectation_le_onsite (G := planeDomainGraph Λ) (R := R)
      (a := y) (offsite h) (isHermitian_offsite_term h hh) (fun Y ↦ Y.property.edist_le)
      (fun Y ↦ Y.property.card_le)
      (PlaneInteraction.sum_norm_term_containing_le (offsite h) (norm_offsite_term_le h hJ hhJ) hJ)
      (fun x d ↦ card_planeDomainGraph_sphere_le Λ x d) (K := onsite h) (fun x ↦ h.mem _)
      (fun x ↦ hh _) (S := {y}) (fun x hx ↦ by simp [Finset.mem_singleton.1 hx]) hU l (-t)
    rw [← hamiltonian_eq_onsite_add_offsite, CStarRing.norm_of_mem_unitary hUu, one_mul,
      abs_neg] at h1
    exact h1.trans (min_le_right _ _)
  have hcommute (y : ↥Λ) (hy : y ∉ graphNeighborhood (planeDomainGraph Λ) S l)
      (U : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) :
      Commute A (regionExpectation (graphBall (planeDomainGraph Λ) y l)
        (heisenbergEvolution h.hamiltonian (-t) U)) :=
    commute_of_mem_supportedOperators_of_disjoint hA (regionExpectation_mem_supportedOperators _ _)
      (hdisj y hy)
  have hε (y : ↥Λ) (hy : y ∉ graphNeighborhood (planeDomainGraph Λ) S l)
      (U : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ)
      (hU : U ∈ supportedOperators (fun _ ↦ Fin q) ({y} : Finset ↥Λ))
      (hUu : U ∈ unitary (Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ)) :
      ‖heisenbergEvolution h.hamiltonian t A * U - U * heisenbergEvolution h.hamiltonian t A‖ ≤
        2 * (C * Real.exp (v * |t| - 1 / 2 * l)) * ‖A‖ := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, (hcommute y hy U).eq,
      sub_sub_sub_cancel_right, hreverse U] using
      (norm_commutator_le A (heisenbergEvolution h.hamiltonian (-t) U -
        regionExpectation (graphBall (planeDomainGraph Λ) y l)
          (heisenbergEvolution h.hamiltonian (-t) U))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hnear y U hU hUu) zero_le_two) (norm_nonneg A))
  have hExp : ‖heisenbergEvolution h.hamiltonian t A -
      regionExpectation (graphNeighborhood (planeDomainGraph Λ) S l)
        (heisenbergEvolution h.hamiltonian t A)‖ ≤
      ‖A‖ * (2 * C * (Λ.card : ℝ) * Real.exp (v * |t| - 1 / 2 * l)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_assoc, mul_comm, mul_left_comm] using
      (norm_sub_regionExpectation_le (graphNeighborhood (planeDomainGraph Λ) S l)
        (heisenbergEvolution h.hamiltonian t A)
        (fun _ ↦ 2 * (C * Real.exp (v * |t| - 1 / 2 * l)) * ‖A‖) fun y hy U hU hUu ↦
          hε y hy U (by simpa using hU) hUu).trans
        (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity))
  have hTwo : ‖heisenbergEvolution h.hamiltonian t A -
      regionExpectation (graphNeighborhood (planeDomainGraph Λ) S l)
        (heisenbergEvolution h.hamiltonian t A)‖ ≤ ‖A‖ * 2 := by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_regionExpectation_le _)).trans ?_)
    rw [hτ, mul_two]
  rw [mul_min_of_nonneg _ _ (norm_nonneg A)]
  exact le_min hTwo hExp

/-- **An intertwiner of two Hamiltonians on a neighbourhood of their difference, with constants that
do not see the on-site terms.** This is `ManyBody.supported_gaussian_integral` with a bound `J` for
the terms of `g` on two or more sites only, and with commuting parts. Here `H` is a second
Hamiltonian, `g.hamiltonian - H` acts on `Z`, `N'` commutes with `g.hamiltonian` and `N` with `H`,
and `e^{itN'} W e^{-itN}` acts on `Q` for all `t`. The operator `M` acts on the neighbourhood of
radius `l` of `Q ∪ Z`, and it differs from the truncated Gaussian average of
`e^{it(g + N')} W e^{-it(H + N)}` by at most `2 C ‖W‖ |Λ| (1 + ‖g - H‖ T) e^{v T - l/2}`. -/
theorem supported_gaussian_integral_onsite (hq : 1 ≤ q) (hJ : 0 ≤ J) (g : PlaneInteraction Λ q R)
    (hg : ∀ X, (g.term X).IsHermitian)
    (hgJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖g.term X‖ ≤ J)
    {H W N' N : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} (hH : H.IsHermitian) (hN' : N'.IsHermitian)
    (hN : N.IsHermitian) (hc' : Commute g.hamiltonian N') (hc : Commute H N) {Q Z : Finset ↥Λ}
    (hW : ∀ t, hermitianUnitaryPath N' t * W * hermitianUnitaryPath N (-t) ∈
      supportedOperators (fun _ ↦ Fin q) Q)
    (hD : g.hamiltonian - H ∈ supportedOperators (fun _ ↦ Fin q) Z) (l : ℕ) (η : ℝ≥0) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ M ∈ supportedOperators (fun _ ↦ Fin q) (graphNeighborhood (planeDomainGraph Λ) (Q ∪ Z) l),
      ‖M‖ ≤ ‖W‖ ∧
      ‖M - GaussianFilter.gaussianIntertwinerTruncated η T (g.hamiltonian + N') (H + N) W‖ ≤
        ‖W‖ * (2 * onsitePrefactor R) * (Λ.card : ℝ) * (1 + ‖g.hamiltonian - H‖ * T) *
          Real.exp (onsiteVelocity R J * T - 1 / 2 * l) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set v := onsiteVelocity R J
  have hC := onsitePrefactor_nonneg R
  have hv : 0 ≤ v := (onsiteVelocity_pos R J).le
  have hnear (A : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ)
      (hA : A ∈ supportedOperators (fun _ ↦ Fin q) (Q ∪ Z : Finset ↥Λ)) (t : ℝ) (ht : |t| ≤ T) :
      ‖heisenbergEvolution g.hamiltonian t A -
        regionExpectation (graphNeighborhood (planeDomainGraph Λ) (Q ∪ Z) l)
          (heisenbergEvolution g.hamiltonian t A)‖ ≤
        ‖A‖ * (2 * onsitePrefactor R * (Λ.card : ℝ) * Real.exp (v * T - 1 / 2 * l)) := by
    refine (region_localization_onsite hq hJ g hg hgJ (Q ∪ Z) hA l t).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (norm_nonneg A))
    gcongr
  obtain ⟨M, hMs, hMn, hMe⟩ := exists_supported_gaussian_integral_dressed
    (Interaction.isHermitian_hamiltonian hg) hH hN' hN hc' hc
    (Bobs := graphNeighborhood (planeDomainGraph Λ) (Q ∪ Z) l)
    (Bgen := graphNeighborhood (planeDomainGraph Λ) (Q ∪ Z) l) (fun _ hx ↦ hx) (fun _ hx ↦ hx) W η
    hT (εobs := 2 * onsitePrefactor R * (Λ.card : ℝ) * Real.exp (v * T - 1 / 2 * l))
    (εgen := ‖g.hamiltonian - H‖ *
      (2 * onsitePrefactor R * (Λ.card : ℝ) * Real.exp (v * T - 1 / 2 * l)))
    (by positivity) (by positivity)
    (fun t ht ↦ (hnear _ (supportedOperators_mono (fun _ hx ↦ Finset.mem_union_left Z hx) (hW t)) t
      ht).trans_eq (by rw [GaussianFilter.norm_intertwinerIntegrand hN' hN W t]))
    (hnear (g.hamiltonian - H)
      (supportedOperators_mono (fun _ hx ↦ Finset.mem_union_right Q hx) hD))
  exact ⟨M, hMs, hMn, hMe.trans_eq (by ring)⟩

end ProductTerms

end LGT
