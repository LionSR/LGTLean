/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Penalty
import LGTLean.Net.ProductTerms.BufferDiscount
import LGTLean.Net.ProductTerms.RegionLocalization
import TNLean.PEPS.Approximation.Information.RangeAngularInformation

/-!
# The information reset in the presence of large on-site terms

Let `Ω` be the ground state, with a gap `Δ`, of a Hamiltonian of range `R` on the `L × L` square,
with `q` states at a site. TNLean's information reset says that a bound `b` for the mutual
information of two regions `A`, `C` improves to `L^(-p)` for the parts of `A` and `C` that are
farther than `w = C_p (1 + b + log L)` from their complements, if `L` is larger than a threshold.
There `C_p` depends on a bound of the norms of all terms of the Hamiltonian.

Here `J` bounds the terms on two or more sites only, and the terms on one site are arbitrary
Hermitian matrices (`LGT.ProductTerms.information_reset_onsite`). **The width `C_p` and the
prefactor in the threshold depend on `R`, `J`, `Δ` and `p` only.** The dimension `q` enters the
threshold through `1 + log q`. This is what a lattice gauge theory with a cutoff that grows with `L`
needs: its on-site terms, the electric energies, grow with the cutoff, and `log q` is a power of
`log L`.

**The proof** is that of TNLean, with the following observations.

* On two copies of the system the Hamiltonian is `K = H ⊗ 1 + 1 ⊗ H`. The exchange `F_A` of the
  copies on `A` commutes with `h ⊗ 1 + 1 ⊗ h` for every term `h` whose support does not cross `A`.
  A term on one site crosses nothing. So `F_A K F_A - K` is a sum of terms on two or more sites
  (`LGT.ProductTerms.swapped_doubled_boundary_bound_onsite`).
* The terms of `F_A K F_A` on one site are again arbitrary, and the localization of an evolved
  operator does not see them (`LGT.ProductTerms.region_localization_onsite`).

**Additional commuting terms.** The Hamiltonian may have additional local terms `𝒩_X` of any norm
that commute with each other and with it. In the evolution of an operator on the buffer they cancel
except near the buffer and the boundary of `A`
(`LGT.ProductTerms.supported_buffer_gaussian_integral_onsite`). They are used for a symmetry: with
such terms, a gap on the invariant vectors is a gap on all vectors
(`ManyBody.IsInvariantGroundState.exists_penalty`). So the reset holds for an invariant ground state
**with a gap on the invariant vectors** (`LGT.ProductTerms.IsProductTermGroundState`).

**Hypotheses.** The gap is a hypothesis. No approximation of `Ω` by a tensor network is proved here;
see `docs/conjectures/peps_without_cutoff.md`.

The statements mention no gauge theory and belong in TNLean.

## Main results

* `LGT.ProductTerms.reset_unitary_onsite` — the unitary near the buffer that exchanges the two
  copies on `A`, up to an error `C L^(-r)`.
* `LGT.ProductTerms.information_reset_onsite` — the information reset on a set of at most `L²` sites
  of the plane.
* `LGT.ProductTerms.IsProductTermGroundState.squareResetBound` — the reset in the form in which
  TNLean's bound of the angular information uses it.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Lemma 3.3, as formalized in TNLean. The manuscript was not consulted for this file; the number is
  that recorded in TNLean.
-/

open Matrix ManyBody QuantumCircuit TNLean.PEPS.Approximation TNLean.PEPS.AreaLaw
open GaussianFilter (resetCutoff resetCutoff_pos)
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

namespace LGT

namespace ProductTerms

variable {Λ : Finset (ℤ × ℤ)} {q R N : ℕ} {J Δ : ℝ}

/-! ### The constants -/

/-- The radius of the reset, in units of `1 + b + log L`. -/
def onsiteResetRadius (R : ℕ) (J Δ r : ℝ) : ℝ :=
  (onsiteVelocity R (2 * J) * resetCutoff Δ r + 15 + r) / (1 / 2)

/-- The prefactor of the error of the localized filter. -/
def onsiteFilterPrefactor (R : ℕ) (J Δ r : ℝ) : ℝ :=
  2 * onsitePrefactor R * (1 + swapBoundaryCoefficient R * J) * (1 + resetCutoff Δ r) + 3

/-- The width `C_p` of the information reset, in units of `1 + b + log L`. It depends on the range
`R`, the bound `J` for the terms on two or more sites, the gap `Δ` and the accuracy `p`. -/
def onsiteResetWidth (R : ℕ) (J Δ p : ℝ) : ℝ := onsiteResetRadius R J Δ (2 * p + 10) + 1 + 2 * R

/-- The threshold of the information reset. The dimension `q` of a site enters through
`1 + log q`. -/
def onsiteResetThreshold (q R : ℕ) (J Δ p : ℝ) : ℝ :=
  max 1 (8 * √(2 * onsiteFilterPrefactor R J Δ (2 * p + 10)) * (1 + Real.log q))

theorem onsiteResetRadius_pos (R : ℕ) (J : ℝ) {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r) :
    0 < onsiteResetRadius R J Δ r := by
  have := onsiteVelocity_pos R (2 * J)
  have := resetCutoff_pos hΔ hr
  unfold onsiteResetRadius
  positivity

theorem onsiteResetWidth_pos (R : ℕ) (J : ℝ) {Δ p : ℝ} (hΔ : 0 < Δ) (hp : 0 < p) :
    0 < onsiteResetWidth R J Δ p := by
  have := onsiteResetRadius_pos R J hΔ (by linarith : 0 ≤ 2 * p + 10)
  unfold onsiteResetWidth
  positivity

/-! ### The exchange of two copies on a region -/

/-- **The exchange of two copies on `A` does not see the on-site terms.** The difference
`F_A K F_A - K` acts on the sites of the terms that cross `A`, and its norm is at most
`4 μ_R J |Λ|`, where `J` bounds the terms on two or more sites. -/
theorem swapped_doubled_boundary_bound_onsite (h : PlaneInteraction Λ q R) (hJ : 0 ≤ J)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J) (A : Finset ↥Λ) :
    let pr := Equiv.arrowProdEquivProdArrow ↥Λ (fun _ ↦ Fin q) fun _ ↦ Fin q
    let p := pr.symm.trans (Equiv.arrowCongr (Equiv.refl ↥Λ) finProdFinEquiv)
    let K := reindex p p (doubledHamiltonian h.hamiltonian)
    let F := reindex p p (reindex pr pr (pairSwapOp A))
    F * K * Fᴴ - K ∈ supportedOperators (fun _ ↦ Fin (q * q)) (crossingSites Λ R A : Finset ↥Λ) ∧
      ‖F * K * Fᴴ - K‖ ≤ swapBoundaryCoefficient R * J * (Λ.card : ℝ) := by
  classical
  intro pr p K F
  have h1 := h.pairSwapOp_conj_doubled_hamiltonian_sub_eq_sum_crossing A
  have h2 := (offsite h).pairSwapOp_conj_doubled_hamiltonian_sub_eq_sum_crossing A
  have h3 : F * K * Fᴴ - K = F * reindex p p (doubledHamiltonian (offsite h).hamiltonian) * Fᴴ -
      reindex p p (doubledHamiltonian (offsite h).hamiltonian) := by
    have h4 := h1.trans ((Finset.sum_congr rfl fun X hX ↦ ?_).trans h2.symm)
    · have h5 := congrArg (reindex p p) h4
      simp only [← Matrix.coe_reindexRingEquiv, map_sub, map_mul] at h5
      exact h5
    · obtain ⟨⟨x, hx, hxA⟩, y, hy, hyA⟩ := mem_crossingTerms.1 hX
      rw [offsite_term_of_two_le h
        (Finset.one_lt_card.2 ⟨x, hx, y, hy, fun hxy ↦ hyA (hxy ▸ hxA)⟩)]
  rw [h3]
  exact (offsite h).swapped_doubled_boundary_bound (norm_offsite_term_le h hJ hhJ) hJ A

/-- The exchange of two copies on `A` does not change the doubled term on a support that does not
cross `A`. -/
theorem swap_conj_doubled_term_eq (h : PlaneInteraction Λ q R) (A : Finset ↥Λ)
    {X : AdmissibleSupport Λ R}
    (hX : X ∉ crossingTerms (fun X : AdmissibleSupport Λ R ↦ X.val) A) :
    let pr := Equiv.arrowProdEquivProdArrow ↥Λ (fun _ ↦ Fin q) fun _ ↦ Fin q
    let F := reindex pr pr (pairSwapOp A)
    F * doubledHamiltonian (h.term X) * Fᴴ = doubledHamiltonian (h.term X) := by
  classical
  intro pr F
  let g : PlaneInteraction Λ q R :=
    { term := fun Y ↦ if Y = X then h.term Y else 0
      mem := fun Y ↦ by
        split_ifs
        · exact h.mem Y
        · exact zero_mem _ }
  have h1 : g.hamiltonian = h.term X := by
    change ∑ Y, (if Y = X then h.term Y else 0) = _
    rw [Finset.sum_ite_eq' Finset.univ X, ite_eq_left (Finset.mem_univ X)]
  have h2 := g.pairSwapOp_conj_doubled_hamiltonian_sub_eq_sum_crossing A
  rw [h1] at h2
  refine sub_eq_zero.1 (h2.trans (Finset.sum_eq_zero fun Y hY ↦ ?_))
  have h3 : g.term Y = 0 := ite_eq_right (by rintro rfl; exact hX hY)
  rw [h3]
  simp [doubledHamiltonian]

/-- **The localized intertwiner of the two Hamiltonians `F_A K F_A` and `K`**, for
`K = H_𝒩 ⊗ 1 + 1 ⊗ H_𝒩`, where `H_𝒩 = H + Σ_X 𝒩_X` has additional commuting local terms `𝒩_X` that
commute with `H`. For an operator `W` on the two copies of the buffer `(A ∪ C)ᶜ` there is an
operator `M` on the neighbourhood of radius `R + l` of the buffer and of the sites of the terms
crossing `A`, with constants that do not see the on-site terms **or the norms of the terms
`𝒩_X`**. -/
theorem supported_buffer_gaussian_integral_onsite (hq : 1 ≤ q) (hJ : 0 ≤ J)
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J)
    (𝒩 : PlaneInteraction Λ q R) (h𝒩 : ∀ X, (𝒩.term X).IsHermitian)
    (h𝒩c : ∀ X Y, Commute (𝒩.term X) (𝒩.term Y)) (hh𝒩 : Commute h.hamiltonian 𝒩.hamiltonian)
    (A C : Finset ↥Λ) (hAC : Disjoint A C) (l : ℕ) (η : NNReal) {T : ℝ} (hT : 0 ≤ T)
    (W : Matrix (({v // v ∉ A ∪ C} → Fin q) × ({v // v ∉ A ∪ C} → Fin q))
        (({v // v ∉ A ∪ C} → Fin q) × ({v // v ∉ A ∪ C} → Fin q)) ℂ) :
    let P := Fin (Fintype.card (A → Fin q)) × Fin (Fintype.card (C → Fin q))
    let s := splitTwoRegionsEquiv (fun _ : ↥Λ ↦ Fin q) A C hAC
    let g := (s.prodCongr s).trans (Equiv.doubledRegroup P ({v // v ∉ A ∪ C} → Fin q))
    let pr := Equiv.arrowProdEquivProdArrow ↥Λ (fun _ ↦ Fin q) fun _ ↦ Fin q
    let p := pr.symm.trans (Equiv.arrowCongr (Equiv.refl ↥Λ) finProdFinEquiv)
    let K := reindex p p (doubledHamiltonian (h.hamiltonian + 𝒩.hamiltonian))
    let F := reindex p p (reindex pr pr (pairSwapOp A))
    let V := reindex (g.symm.trans p) (g.symm.trans p) ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W)
    ∃ M ∈ supportedOperators (fun _ ↦ Fin (q * q))
        (graphNeighborhood (planeDomainGraph Λ) ((A ∪ C)ᶜ ∪ crossingSites Λ R A) (R + l)),
      ‖M‖ ≤ ‖W‖ ∧
      ‖M - GaussianFilter.gaussianIntertwinerTruncated η T (F * K * Fᴴ) K V‖ ≤
        ‖W‖ * (2 * onsitePrefactor R) * (Λ.card : ℝ) *
          (1 + swapBoundaryCoefficient R * J * (Λ.card : ℝ) * T) *
          Real.exp (onsiteVelocity R (2 * J) * T - 1 / 2 * l) := by
  classical
  intro P s g pr p K F V
  let gH : PlaneInteraction Λ (q * q) R :=
    (h.doubled.conj (pairSwapOp (X := fun _ ↦ Fin q) A) fun X ↦
        pairSwapOp_mul_mul_conjTranspose_mem_supportedOperators A
          (h.doubled.mem X)).relabel (X' := fun _ ↦ Fin (q * q)) (Equiv.refl _)
      (fun _ ↦ finProdFinEquiv) (fun X : AdmissibleSupport Λ R ↦ X.val) fun _ _ ↦ Iff.rfl
  let gN : PlaneInteraction Λ (q * q) R :=
    (𝒩.doubled.conj (pairSwapOp (X := fun _ ↦ Fin q) A) fun X ↦
        pairSwapOp_mul_mul_conjTranspose_mem_supportedOperators A
          (𝒩.doubled.mem X)).relabel (X' := fun _ ↦ Fin (q * q)) (Equiv.refl _)
      (fun _ ↦ finProdFinEquiv) (fun X : AdmissibleSupport Λ R ↦ X.val) fun _ _ ↦ Iff.rfl
  set KH := reindex p p (doubledHamiltonian h.hamiltonian) with hKHdef
  set KN := reindex p p (doubledHamiltonian 𝒩.hamiltonian) with hKNdef
  have hFu : Fᴴ * F = 1 := by
    have h1 : F ∈ unitaryGroup _ ℂ := reindex_mem_unitaryGroup p _
      (reindex_mem_unitaryGroup _ _ (pairSwapOp_mem_unitaryGroup A))
    exact mem_unitaryGroup_iff'.1 h1
  have hK' : gH.hamiltonian = F * KH * Fᴴ :=
    Interaction.hamiltonian_relabel_conj_pairSwapOp_doubled (X' := fun _ ↦ Fin (q * q))
      h A _ (Equiv.refl _) (fun _ ↦ finProdFinEquiv) _ fun _ _ ↦ Iff.rfl
  have hN' : gN.hamiltonian = F * KN * Fᴴ :=
    Interaction.hamiltonian_relabel_conj_pairSwapOp_doubled (X' := fun _ ↦ Fin (q * q))
      𝒩 A _ (Equiv.refl _) (fun _ ↦ finProdFinEquiv) _ fun _ _ ↦ Iff.rfl
  have hKadd : K = KH + KN := by
    simp only [K, KH, KN, doubledHamiltonian, Matrix.add_kronecker, Matrix.kronecker_add]
    ext x y
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    ring
  have hFK : F * K * Fᴴ = gH.hamiltonian + gN.hamiltonian := by
    rw [hKadd, hK', hN', Matrix.mul_add, Matrix.add_mul]
  have hdcomm {a b : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} (hab : Commute a b) :
      Commute (reindex p p (doubledHamiltonian a)) (reindex p p (doubledHamiltonian b)) := by
    have h1 : Commute (doubledHamiltonian a) (doubledHamiltonian b) := by
      change _ * _ = _ * _
      simp only [doubledHamiltonian, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, hab.eq]
      abel
    exact h1.map (reindexRingEquiv ℂ p)
  have hcomm : Commute KH KN := hdcomm hh𝒩
  have hconj {a b : Matrix (↥Λ → Fin (q * q)) (↥Λ → Fin (q * q)) ℂ} (hab : Commute a b) :
      Commute (F * a * Fᴴ) (F * b * Fᴴ) := by
    have h1 (a b : Matrix (↥Λ → Fin (q * q)) (↥Λ → Fin (q * q)) ℂ) :
        F * a * Fᴴ * (F * b * Fᴴ) = F * (a * b) * Fᴴ := by
      calc _ = F * a * (Fᴴ * F) * b * Fᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hFu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    change _ * _ = _ * _
    rw [h1, h1, hab.eq]
  have hgHh : ∀ X, (gH.term X).IsHermitian := fun X ↦
    Interaction.isHermitian_relabel_term _ _ _ _
      (Interaction.isHermitian_conj_term _ _ (Interaction.isHermitian_doubled_term (hh X)))
  have hgNh : ∀ X, (gN.term X).IsHermitian := fun X ↦
    Interaction.isHermitian_relabel_term _ _ _ _
      (Interaction.isHermitian_conj_term _ _ (Interaction.isHermitian_doubled_term (h𝒩 X)))
  have hgHn : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖gH.term X‖ ≤ 2 * J := fun X hX ↦
    ((Interaction.norm_relabel_term _ _ _ _ _ X).trans
      (Interaction.norm_conj_term _ (pairSwapOp_mem_unitaryGroup A) _ X)).trans_le
        ((Interaction.norm_doubled_term_le h X).trans (by linarith [hhJ X hX]))
  have hV : V ∈ supportedOperators (fun _ ↦ Fin (q * q)) ((A ∪ C)ᶜ : Finset ↥Λ) := by
    dsimp only [V]
    rw [reindex_physicalBuffer_eq_place q A C hAC W]
    exact place_mem_supportedOperators _
  obtain ⟨hDs, hDn⟩ := swapped_doubled_boundary_bound_onsite h hJ hhJ A
  have hVn : ‖V‖ ≤ ‖W‖ :=
    (Matrix.l2_opNorm_reindex (g.symm.trans p) (g.symm.trans p) _).trans_le
      (Matrix.l2_opNorm_one_kronecker_le W)
  -- the commuting terms
  set Q₀ : Finset ↥Λ := (A ∪ C)ᶜ ∪ crossingSites Λ R A with hQ₀
  have hterm (X : AdmissibleSupport Λ R) : gN.term X = F * 𝒩.doubledFin.term X * Fᴴ := by
    set e := siteConfigurationEquiv (X := fun _ : ↥Λ ↦ Fin q × Fin q)
      (X' := fun _ : ↥Λ ↦ Fin (q * q)) (Equiv.refl _) fun _ ↦ finProdFinEquiv
    have h1 : F = reindex e e (pairSwapOp (X := fun _ : ↥Λ ↦ Fin q) A) := rfl
    have h2 : 𝒩.doubledFin.term X = reindex e e (𝒩.doubled.term X) := rfl
    have h3 : gN.term X = reindex e e (pairSwapOp (X := fun _ : ↥Λ ↦ Fin q) A *
      𝒩.doubled.term X * (pairSwapOp (X := fun _ : ↥Λ ↦ Fin q) A)ᴴ) := rfl
    rw [h1, h2, h3]
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have hsumN : KN = ∑ X, 𝒩.doubledFin.term X := 𝒩.hamiltonian_doubledFin.symm
  have hW (t : ℝ) : hermitianUnitaryPath gN.hamiltonian t * V * hermitianUnitaryPath KN (-t) ∈
      supportedOperators (fun _ ↦ Fin (q * q)) (graphNeighborhood (planeDomainGraph Λ) Q₀ R) := by
    rw [hsumN]
    refine dressed_mem_supportedOperators (D' := gN.term) (D := 𝒩.doubledFin.term)
      (Y := fun X : AdmissibleSupport Λ R ↦ X.val) 𝒩.doubledFin.mem gN.mem
      (fun X Y ↦ hdcomm (h𝒩c X Y))
      (fun X Y ↦ by rw [hterm, hterm]; exact hconj (hdcomm (h𝒩c X Y)))
      (s := Finset.univ.filter fun X ↦ ¬Disjoint X.val Q₀) (Q := (A ∪ C)ᶜ) (fun X hX ↦ ?_)
      (Finset.subset_union_left.trans subset_graphNeighborhood) (fun X hX ↦ ?_) hV t
    · have hX' : Disjoint X.val Q₀ := by simpa using hX
      refine ⟨?_, hX'.mono_right Finset.subset_union_left⟩
      have hXc : X ∉ crossingTerms (fun X : AdmissibleSupport Λ R ↦ X.val) A := fun h0 ↦ by
        obtain ⟨x, hx⟩ := X.property.1
        exact Finset.disjoint_left.1 hX' hx (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨X, h0, hx⟩))
      rw [hterm]
      have h1 := congrArg (reindex p p) (swap_conj_doubled_term_eq 𝒩 A hXc)
      simp only [← Matrix.coe_reindexRingEquiv, map_mul] at h1
      exact h1
    · exact subset_graphNeighborhood_of_isAdmissibleSupport X.property (Finset.mem_filter.1 hX).2
  have hherm {a : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} (ha : a.IsHermitian) :
      (reindex p p (doubledHamiltonian a)).IsHermitian :=
    (PlaneInteraction.doubledHamiltonian_isHermitian ha).reindex p
  obtain ⟨M, hMs, hMn, hMe⟩ := supported_gaussian_integral_onsite (Nat.mul_le_mul hq hq)
    (by linarith : (0 : ℝ) ≤ 2 * J) gH hgHh hgHn (H := KH) (W := V) (N' := gN.hamiltonian) (N := KN)
    (hherm (Interaction.isHermitian_hamiltonian hh)) (Interaction.isHermitian_hamiltonian hgNh)
    (hherm (Interaction.isHermitian_hamiltonian h𝒩)) (by rw [hK', hN']; exact hconj hcomm) hcomm hW
    (hK'.symm ▸ hDs) l η hT
  rw [← hFK, ← hKadd, hK'] at hMe
  have hC := onsitePrefactor_nonneg R
  refine ⟨M, supportedOperators_mono ?_ hMs, hMn.trans hVn, hMe.trans ?_⟩
  · rw [Finset.union_eq_left.2 (Finset.subset_union_right.trans subset_graphNeighborhood)]
    exact graphNeighborhood_graphNeighborhood_subset
  · gcongr

/-! ### The unitary of the reset -/

/-- **The unitary of the information reset, with constants that do not see the on-site terms.** Let
`Ω` be the ground state of `h` plus commuting local terms `𝒩_X` that commute with `h`, with a gap
`Δ`, on at most `L²` sites, and let the mutual information of `A` and `C` in `Ω` be at most `b`.
Then a unitary on the neighbourhood of radius `⌈K (1 + b + log L)⌉` of the buffer `(A ∪ C)ᶜ` and of
the sites of the terms crossing `A` maps `Ω ⊗ Ω` to `F_A (Ω ⊗ Ω)` up to `C L^(-r)`. Here `K` and `C`
depend on `R`, `J`, `Δ` and `r` only. -/
theorem reset_unitary_onsite (hq : 1 ≤ q) (hJ : 0 ≤ J) {r : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r) {L : ℕ}
    (hL : 1 ≤ L) (hΛ : Λ.card ≤ L ^ 2) (h : PlaneInteraction Λ q R)
    (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J)
    (𝒩 : PlaneInteraction Λ q R) (h𝒩 : ∀ X, (𝒩.term X).IsHermitian)
    (h𝒩c : ∀ X Y, Commute (𝒩.term X) (𝒩.term Y)) (hh𝒩 : Commute h.hamiltonian 𝒩.hamiltonian)
    {E₀ : ℝ} {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped (h.hamiltonian + 𝒩.hamiltonian) E₀ Δ)
    (hspan : groundSpace (h.hamiltonian + 𝒩.hamiltonian) E₀ = Submodule.span ℂ {Ω})
    {A C : Finset ↥Λ} (hAC : Disjoint A C) {b : ℝ} (hb : 0 ≤ b)
    (hI : regionMutualInformation Ω A C ≤ b) :
    let pr := Equiv.arrowProdEquivProdArrow ↥Λ (fun _ ↦ Fin q) fun _ ↦ Fin q
    let p := pr.symm.trans (Equiv.arrowCongr (Equiv.refl ↥Λ) finProdFinEquiv)
    let F := reindex p p (reindex pr pr (pairSwapOp A))
    let ψ : (↥Λ → Fin (q * q)) → ℂ := fun c ↦ Ω (p.symm c).1 * Ω (p.symm c).2
    ∃ U ∈ unitaryGroup (↥Λ → Fin (q * q)) ℂ,
      U ∈ supportedOperators (fun _ ↦ Fin (q * q)) (graphNeighborhood (planeDomainGraph Λ)
        ((A ∪ C)ᶜ ∪ crossingSites Λ R A)
          (R + ⌈onsiteResetRadius R J Δ r * (1 + b + Real.log L)⌉₊)) ∧
      ‖WithLp.toLp 2 (U *ᵥ ψ) - WithLp.toLp 2 (F *ᵥ ψ)‖ ≤
        2 * onsiteFilterPrefactor R J Δ r * (L : ℝ) ^ (-r) := by
  intro pr p F ψ
  set B := graphNeighborhood (planeDomainGraph Λ)
    ((A ∪ C)ᶜ ∪ crossingSites Λ R A) (R + ⌈onsiteResetRadius R J Δ r * (1 + b + Real.log L)⌉₊)
  obtain ⟨-, -, z, M, hz, hMs, -, hfwd, hrev⟩ :=
    reset_localized_filter_of_supported_gaussian.{0, 0}
      (v := onsiteVelocity R (2 * J)) (K := onsiteResetRadius R J Δ r)
      (Cg := 2 * onsitePrefactor R) (cJ := swapBoundaryCoefficient R * J) (n := (Λ.card : ℝ))
      hΔ hr (mul_nonneg two_pos.le (onsitePrefactor_nonneg R))
      (mul_nonneg (swapBoundaryCoefficient_nonneg R) hJ) (Nat.cast_nonneg _)
      (by exact_mod_cast hΛ) hL (by rw [onsiteResetRadius]; apply le_of_eq; ring)
      A C hAC p (h.hamiltonian + 𝒩.hamiltonian) E₀ Ω
      ((Interaction.isHermitian_hamiltonian hh).add (Interaction.isHermitian_hamiltonian h𝒩))
      hΩ hgap hspan b hb hI (· ∈ supportedOperators (fun _ ↦ Fin (q * q)) B)
      fun W hT ↦ by
        obtain ⟨M, hMs, hMn, hMe⟩ := supported_buffer_gaussian_integral_onsite hq hJ h hh hhJ 𝒩
          h𝒩 h𝒩c hh𝒩 A C hAC ⌈onsiteResetRadius R J Δ r * (1 + b + Real.log L)⌉₊ _ hT W
        exact ⟨M, hMs, hMn, hMe⟩
  obtain ⟨U, hU, hUs, hUe⟩ := exists_supported_unitary_of_two_sided (ψ := WithLp.toLp 2 ψ)
    (φ := WithLp.toLp 2 (F *ᵥ ψ)) hMs hb hz hfwd hrev
  exact ⟨U, hU, hUs, hUe.trans_eq (by rw [onsiteFilterPrefactor])⟩

/-! ### The information reset -/

/-- **The information reset, with a width that does not see the on-site terms.** Let `Ω` be the
ground state, with a gap `Δ`, of a Hamiltonian of range `R` on at most `L²` sites of the plane whose
terms on two or more sites have norm at most `J`; the terms on one site are arbitrary Hermitian
matrices. **The Hamiltonian may have additional commuting local terms `𝒩_X` of any norm** that
commute with it. Let the mutual information of `A` and `C` be at most `b`, and let `A₀ ⊆ A`, `C₀ ⊆
C` be farther than `C_p (1 + b + log L)` from the complements of `A` and `C`. Then the mutual
information of `A₀` and `C₀` is at most `L^(-p)`, for `L` at least the threshold. The width `C_p =
onsiteResetWidth R J Δ p` does not depend on the dimension `q` of a site, and the threshold depends
on it through `1 + log q`. -/
theorem information_reset_onsite (hq : 1 ≤ q) (hJ : 0 ≤ J) {p : ℝ} (hΔ : 0 < Δ) (hp : 0 < p)
    {L : ℕ} (hL : onsiteResetThreshold q R J Δ p ≤ L) (hΛ : Λ.card ≤ L ^ 2)
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X : AdmissibleSupport Λ R, 2 ≤ X.val.card → ‖h.term X‖ ≤ J)
    (𝒩 : PlaneInteraction Λ q R) (h𝒩 : ∀ X, (𝒩.term X).IsHermitian)
    (h𝒩c : ∀ X Y, Commute (𝒩.term X) (𝒩.term Y)) (hh𝒩 : Commute h.hamiltonian 𝒩.hamiltonian)
    {E₀ : ℝ} {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped (h.hamiltonian + 𝒩.hamiltonian) E₀ Δ)
    (hspan : groundSpace (h.hamiltonian + 𝒩.hamiltonian) E₀ = Submodule.span ℂ {Ω})
    {A C A₀ C₀ : Finset ↥Λ} (hAC : Disjoint A C) (hA₀ : A₀ ⊆ A) (hC₀ : C₀ ⊆ C)
    {b : ℝ} (hb : 0 ≤ b) (hI : regionMutualInformation Ω A C ≤ b)
    (hAw : ∀ x ∈ A₀, ∀ y, y ∉ A →
      onsiteResetWidth R J Δ p * (1 + b + Real.log L) < (supDist x.val y.val : ℝ))
    (hCw : ∀ x ∈ C₀, ∀ y, y ∉ C →
      onsiteResetWidth R J Δ p * (1 + b + Real.log L) < (supDist x.val y.val : ℝ)) :
    regionMutualInformation Ω A₀ C₀ ≤ (L : ℝ) ^ (-p) := by
  have hK : 0 < onsiteResetRadius R J Δ (2 * p + 10) :=
    onsiteResetRadius_pos R J hΔ (by linarith)
  rw [onsiteResetThreshold] at hL
  have hL1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
  obtain ⟨U, hUu, hUs, hUe⟩ := reset_unitary_onsite hq hJ hΔ (r := 2 * p + 10) (by linarith)
    (by exact_mod_cast hL1) hΛ h hh hhJ 𝒩 h𝒩 h𝒩c hh𝒩 hΩ hgap hspan hAC hb hI
  have hB1 : 1 ≤ 1 + b + Real.log L := by linarith [Real.log_nonneg hL1]
  have hℓ : ((R + ⌈onsiteResetRadius R J Δ (2 * p + 10) * (1 + b + Real.log L)⌉₊ : ℕ) : ℝ) + R ≤
      onsiteResetWidth R J Δ p * (1 + b + Real.log L) := by
    have := Nat.ceil_lt_add_one
      (mul_nonneg hK.le (by linarith : (0 : ℝ) ≤ 1 + b + Real.log L))
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    rw [onsiteResetWidth]
    push_cast
    nlinarith
  refine (mutualInformation_cores_le_of_sites_reset_unitary hΩ hAC hA₀ hC₀ _
    (notMem_rangeResetSupport hAC hA₀ hC₀ hℓ hAw hCw) hUu hUs hUe).trans ?_
  have hA₀card : (A₀.card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h₁ : A₀.card ≤ Λ.card := by simpa only [Fintype.card_coe] using Finset.card_le_univ A₀
    exact_mod_cast h₁.trans hΛ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.eight_mul_sqrt_mul_le_rpow_neg (l := Real.log q) hL1 ((le_max_right _ _).trans hL)
    le_rfl ?_
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right hA₀card (Real.log_nonneg hq1)]

/-- The vector `Ω` is an eigenvector of a Hamiltonian of range `R` on the `L × L` square whose terms
across a cut have norm at most `J` and are sums of at most `N²` products
(`LGT.ProductTerms.HasProductTerms`); the terms on one site are arbitrary Hermitian matrices. It is
invariant under a local symmetry of range `R` that commutes with the Hamiltonian, and has a gap `Δ`
**on the invariant vectors**. A unique ground state with a gap on all vectors is the case of the
symmetry without members. -/
def IsProductTermGroundState (q R N : ℕ) (J Δ : ℝ) (L : ℕ)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) : Prop :=
  ∃ (H : PlaneInteraction (rectangularDomain L L) q R) (W : Type) (_ : Finite W)
    (𝔏 : LocalSymmetry (fun _ : ↥(rectangularDomain L L) ↦ Fin q) W),
    HasProductTerms (n := fun _ : ↥(rectangularDomain L L) ↦ q) H.term (fun X ↦ X.val) J N ∧
    (∀ w, IsAdmissibleSupport (rectangularDomain L L) R (𝔏.region w)) ∧
    (∀ w, ∀ u ∈ 𝔏.carrier w, Commute H.hamiltonian u) ∧
    ∃ E₀ : ℝ, IsInvariantGroundState 𝔏 H.hamiltonian (rectangleAreaLawState Ω) E₀ Δ

/-- A term on two or more sites crosses a cut, so it has norm at most `J`. -/
theorem HasProductTerms.norm_le_of_two_le {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
    {ι : Type*} [Fintype ι] {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {S : ι → Finset V}
    (hh : HasProductTerms h S J N) {i : ι} (hi : 2 ≤ (S i).card) : ‖h i‖ ≤ J := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hi
  exact hh.norm_le {x} i (mem_crossingTerms.2 ⟨⟨x, hx, by simp⟩, y, hy, by simpa using hxy.symm⟩)

/-- **The information reset for the ground states on squares**, in the form in which TNLean's bound
of the angular information, `TNLean.PEPS.Approximation.isAngularScale_of_bounds`, uses it. The width
does not depend on the dimension `q` of a site, the threshold depends on it through `1 + log q`, and
neither depends on the terms on one site. -/
theorem IsProductTermGroundState.squareResetBound (hq : 1 ≤ q) (hJ : 0 ≤ J) {p : ℝ} (hΔ : 0 < Δ)
    (hp : 0 < p) :
    SquareResetBound q (IsProductTermGroundState q R N J Δ) p (onsiteResetWidth R J Δ p)
      (onsiteResetThreshold q R J Δ p) := by
  intro L hL Ω hΩ Rg C R₀ C₀ hRC hR₀ hC₀ b hb hI hRw hCw
  obtain ⟨H, W, _, 𝔏, hH, hadm, hcomm, E₀, hgs⟩ := hΩ
  obtain ⟨𝒩, h𝒩, h𝒩c, hH𝒩, -, hgap, hspan⟩ := hgs.exists_penalty
    (Interaction.isHermitian_hamiltonian hH.isHermitian) hΔ hcomm hadm
  set σ := rectangleSiteEquiv L L
  have hval (v : SquareLatticeVertex L L) : (σ v).val = rectangleEmbedding v :=
    rectangleSiteEquiv_val L L v
  have hfar {T T₀ : Finset (SquareLatticeVertex L L)}
      (hT : ∀ x ∈ T₀, ∀ y, y ∉ T → onsiteResetWidth R J Δ p * (1 + b + Real.log L) <
        (supDist (rectangleEmbedding x) (rectangleEmbedding y) : ℝ)) :
      ∀ x ∈ T₀.map σ.toEmbedding, ∀ y, y ∉ T.map σ.toEmbedding →
        onsiteResetWidth R J Δ p * (1 + b + Real.log L) < (supDist x.val y.val : ℝ) := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, rfl⟩ := σ.surjective y
    have hv : v ∉ T := fun h ↦ hy (Finset.mem_map_of_mem _ h)
    simpa only [Equiv.toEmbedding_apply, hval] using hT u hu v hv
  have h := information_reset_onsite hq hJ hΔ hp hL (card_rectangularDomain L).le H hH.isHermitian
    (fun X hX ↦ hH.norm_le_of_two_le hX) 𝒩 h𝒩 h𝒩c hH𝒩 hgs.norm_eq_one hgap hspan
    ((Finset.disjoint_map σ.toEmbedding).mpr hRC) (Finset.map_subset_map.mpr hR₀)
    (Finset.map_subset_map.mpr hC₀) hb
    ((mutualInformation_rectangleAreaLawState Ω Rg C).trans_le hI) (hfar hRw) (hfar hCw)
  rwa [mutualInformation_rectangleAreaLawState] at h

end ProductTerms

end LGT
