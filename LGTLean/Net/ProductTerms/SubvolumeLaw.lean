/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.BufferDiscount
import LGTLean.Net.ProductTerms.RotationEntropy
import QICLean.ManyBody.Entropy.Filter.BufferedRectangleEntropy
import QICLean.ManyBody.Sites.Lattice.RectangleChildren
import QICLean.ManyBody.Entropy.Template.TwoFamilies
import QICLean.Analysis.Real.ScaleRecurrence

/-!
# A sub-volume law in the plane, without the local dimension

Let `H` be a Hamiltonian of finite range on a finite set `Λ` of sites of the square lattice, with a
unique ground state `Ω` and a gap `Δ`. The first step of the two-dimensional area law, Proposition
3.3 of the area-law manuscript (`TNLean.PEPS.AreaLaw.exists_boxEntropy_le_rpow`), bounds the entropy
of `Ω` on a rectangle of side `r` by `C r^(1 + e₀)` with `e₀ < 1`. There `C` and `e₀` depend on the
number `q` of states of a site and on the norm of all terms.

This file proves the same power law with constants that depend neither on `q` nor on the on-site
terms (`LGT.SubvolumeLaw.exists_regionEntropy_le_rpow`). The hypotheses are
`LGT.ProductTerms.HasProductTerms`: a term that crosses a cut has norm at most `J` and is a sum of
at most `N²` products of norm at most `J`. The exponent depends on the range `R`, on `N` and on
`J / Δ`; the constant is proportional to `1 + s`, with `s` a bound of the entropy of every single
site.

**What is not proved.** This is not an area law: `1 + e₀ > 1`, and `1 - e₀` is exponentially small
in `N² J / Δ`. The later steps of the proof of the area law are not reproved here; see
`docs/conjectures/area_law_2d.md`.

The proofs are those of QICLean (`QICLean/ManyBody/Entropy/Filter/BufferedRectangleEntropy.lean`)
and TNLean (`TNLean/PEPS/AreaLaw/Polygons/SafeRectangles/InitialBoxEstimate.lean`), adapted: the
entropies are those of one fixed state, not suprema over all Hamiltonians, the constants are
those of
`HasProductTerms`, and the entropy of a site takes the place of `log q`.

**A gap on the invariant vectors is enough.** Let `Ω` be invariant under an on-site symmetry, such
as the gauge transformations. The same law holds if the gap is assumed on the invariant vectors
only, with a constant that also depends on a bound `L r` of the cost of the symmetry on a rectangle
of side `r` (`LGT.SubvolumeLaw.regionEntropy_le_constant_mul_rpow_of_invariantGap`). The statements
for a gap on all vectors are the case of the trivial symmetry.

## Main definitions

* `LGT.SubvolumeLaw.paddingConst`, `LGT.SubvolumeLaw.bufferConst` — the constants of the buffer.
* `LGT.SubvolumeLaw.boxSup` — the largest entropy on the safe rectangles of a given size.
* `LGT.SubvolumeLaw.exponent` — the exponent `e₀`.

## Main results

* `LGT.SubvolumeLaw.condEntropy_le` — the conditional entropy of a rectangle in a buffer.
* `LGT.SubvolumeLaw.regionEntropy_le_constant_mul_rpow_of_invariantGap` — **the sub-volume law from
  a gap on the invariant vectors**.
* `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow` — the sub-volume law from a gap on all vectors.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.2 and
  Proposition 3.3, as formalized in QICLean and TNLean. The manuscript was not consulted for this
  file; the numbers are those recorded in these libraries.
-/

open Matrix ManyBody LGT.ProductTerms
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SubvolumeLaw

/-- The finite-range interactions on a finite set `Λ` of the plane, with `q x` states at the site
`x`: one term for each support of range `R`. For a constant `q` this is QICLean's
`ManyBody.PlaneInteraction`. -/
abbrev SiteInteraction (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (R : ℕ) :=
  Interaction (fun x : ↥Λ ↦ Fin (q x)) (fun X : AdmissibleSupport Λ R ↦ X.val)

/-! ### The constants of the buffer -/

/-- The constant `1 + K log² (e N)`, with `K = 8 (R + 1) 2^(2R(R+1))`, of the bound
`K' (r + d)` for the budget of the boundary of a rectangle of side `r` dilated by `d`. -/
def budgetConst (R N : ℕ) : ℝ := 1 + bufferCrossConst R * Real.log (Real.exp 1 * N) ^ 2

theorem one_le_budgetConst (R N : ℕ) : 1 ≤ budgetConst R N := by
  unfold budgetConst
  have := mul_nonneg (bufferCrossConst_nonneg R) (sq_nonneg (Real.log (Real.exp 1 * N)))
  linarith

/-- The padding scale `max {4, 8 K N² J/Δ, 128 √((1 + J/Δ) K')}`. -/
def paddingScale (R N : ℕ) (J Δ : ℝ) : ℝ :=
  max 4 (max (8 * bufferCrossConst R * (N : ℝ) ^ 2 * J / Δ)
    (128 * Real.sqrt ((1 + J / Δ) * budgetConst R N)))

/-- **The padding constant**: the buffer of a rectangle of side `r` has width `paddingConst r`. It
is exponential in `N² J / Δ`. -/
def paddingConst (R N : ℕ) (J Δ : ℝ) : ℕ :=
  ⌈(2 + ((R + 1 : ℕ) : ℝ)) * Real.exp ((R + 1 : ℕ) * paddingScale R N J Δ)⌉₊ + R + 3

/-- **The buffer constant**, the coefficient of the error linear in the side of the rectangle. -/
def bufferConst (R N : ℕ) (J Δ : ℝ) : ℝ :=
  (1024 * Real.exp 1 * (J / Δ) * budgetConst R N + paddingConst R N J Δ) / 2

theorem one_le_paddingConst (R N : ℕ) (J Δ : ℝ) : 1 ≤ paddingConst R N J Δ := by
  unfold paddingConst
  omega

theorem bufferConst_nonneg (R N : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    0 ≤ bufferConst R N J Δ := by
  have h1 := zero_le_one.trans (one_le_budgetConst R N)
  have h2 : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  unfold bufferConst
  positivity

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} {R N : ℕ} {J Δ E₀ : ℝ}
  {Ω : EuclideanSpace ℂ (∀ x, Fin (q x))} {G : OnsiteSymmetry fun x ↦ Fin (q x)} {L : ℝ}
  {A : Finset ↥Λ} {D₀ : ℕ}

/-! ### The discount for a rectangle -/

private theorem condEntropy_le_of_constants (hΔ : 0 < Δ) {Zmin : ℝ} (hZ4 : 4 ≤ Zmin)
    (hZE : 8 * bufferCrossConst R * (N : ℝ) ^ 2 * J / Δ ≤ Zmin)
    (hZT : 128 * Real.sqrt ((1 + J / Δ) * budgetConst R N) ≤ Zmin) {Cpad : ℕ}
    (hCR : R + 2 < Cpad)
    (hCZ : (2 + ((R + 1 : ℕ) : ℝ)) * Real.exp ((R + 1 : ℕ) * Zmin) ≤ Cpad + 1)
    (hRD₀ : R < D₀) (h : SiteInteraction Λ q R)
    (hh : HasProductTerms (n := q) h.term (fun X ↦ X.1) J N)
    (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω)
    (heig : toEuclideanLin h.hamiltonian Ω = (E₀ : ℂ) • Ω)
    (hgap : Entropy.HasInvariantGap G h.hamiltonian Ω E₀ Δ)
    {Q : IntRect} (hsafe : IsSafe Λ A D₀ Q) {r : ℕ} (hr : 1 ≤ r)
    {Q₀ : IntRect} (hQ₀ : Q₀.size ≤ r) {δ : ℝ}
    (hpin : Entropy.HasInvariantPins G Ω (rectRegion A Q₀) δ)
    (hpad : (Q₀.dilate (Cpad * r)).toFinset ⊆ Q.toFinset) :
    ManyBody.regionEntropy Ω (rectRegion A Q₀ ∪
        (rectRegion A (Q₀.dilate (Cpad * r)) \ rectRegion A Q₀)) -
      ManyBody.regionEntropy Ω (rectRegion A (Q₀.dilate (Cpad * r)) \ rectRegion A Q₀) ≤
    ManyBody.regionEntropy Ω (rectRegion A Q₀) / 2 +
      (1024 * Real.exp 1 * (J / Δ) * budgetConst R N + Cpad) / 2 * r + δ / 2 := by
  classical
  set K := bufferCrossConst R
  set K' := budgetConst R N
  have hK : 0 ≤ K := bufferCrossConst_nonneg R
  have hK' : 1 ≤ K' := one_le_budgetConst R N
  have hϑ : 0 ≤ J / Δ := div_nonneg hh.pos.le hΔ.le
  -- the contours
  set D : ℕ := R + 1 with hDdef
  set m : ℕ := (Cpad - 1) * r / D
  set d : ℕ → ℕ := fun j ↦ r + (j + 1) * D
  set c : ℕ → ℝ := fun j ↦ 2 * r + (j + 1) * D
  set X : Finset (↥Λ) := rectRegion A Q₀
  set T : ℕ → Finset (↥Λ) := fun j ↦
    if j < m then rectRegion A (Q₀.dilate (d j)) \ X else Finset.univ \ X
  set Tbuf : Finset (↥Λ) := rectRegion A (Q₀.dilate (Cpad * r)) \ X
  have hD : 0 < D := Nat.succ_pos R
  have hm1 : 1 ≤ m := by
    refine (Nat.le_div_iff_mul_le hD).mpr ?_
    have : D ≤ Cpad - 1 := by omega
    nlinarith
  have hmD : m * D ≤ (Cpad - 1) * r := Nat.div_mul_le_self _ _
  have hdle : ∀ j < m, d j ≤ Cpad * r := by
    intro j hj
    have : (j + 1) * D ≤ m * D := Nat.mul_le_mul_right _ hj
    have : (Cpad - 1) * r + r = Cpad * r := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    simp only [d]; omega
  have hc : ∀ j, (d j : ℝ) + r = c j := fun j ↦ by simp only [d, c]; push_cast; ring
  have hc1 : ∀ j, (1 : ℝ) ≤ c j := fun j ↦ by
    simp only [c]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have : (0 : ℝ) ≤ (j + 1) * D := by positivity
    linarith
  have hcpos : ∀ j, 0 < c j := fun j ↦ lt_of_lt_of_le one_pos (hc1 j)
  have hXd : ∀ j, X ⊆ rectRegion A (Q₀.dilate (d j)) := fun j ↦ by
    have := rectRegion_dilate_mono A Q₀ (Nat.zero_le (d j))
    rwa [IntRect.dilate_zero] at this
  have hXT : ∀ j < m, X ∪ T j = rectRegion A (Q₀.dilate (d j)) := fun j hj ↦ by
    simp only [T, hj, ↓reduceIte]
    exact Finset.union_sdiff_of_subset (hXd j)
  have hXT' : ∀ j, m ≤ j → X ∪ T j = Finset.univ := fun j hj ↦ by
    simp only [T, not_lt.mpr hj, ↓reduceIte]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ X)
  -- the harmonic weights
  set Z : ℝ := ∑ i ∈ Finset.range m, 1 / c i
  set a : ℕ → ℝ := Entropy.harmonicWeight (Finset.range m) c
  have hrange : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hZ : Zmin ≤ Z := by
    have hlow := Entropy.log_div_le_sum_inv_contour_of_le (r := r) (D := D) (P := Cpad)
      (by exact_mod_cast hr) (by exact_mod_cast hD) (by exact_mod_cast (by omega : 1 ≤ Cpad))
      (m := m) (by
        have h1 := Nat.lt_mul_div_succ ((Cpad - 1) * r) hD
        have h3 : (((Cpad - 1) * r : ℕ) : ℝ) ≤ D * (m + 1) := by
          exact_mod_cast h1.le
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h3
        linarith)
    have hsum : ∑ j ∈ Finset.Icc 1 m, 1 / (2 * (r : ℝ) + j * D) = Z := by
      rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext; simp [Nat.lt_succ_iff],
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [Z, c, add_comm 1]; push_cast; rfl
    rw [hsum] at hlow
    refine le_trans ?_ hlow
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    rw [le_div_iff₀ hDpos]
    have := Real.log_le_log (by positivity) hCZ
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    rw [Real.log_div (by positivity) (by positivity)]
    linarith
  have hZpos : 0 < Z := by linarith
  have ha_eq : ∀ j, a j = 2 / (Z * c j) := fun j ↦ rfl
  have hZ4' : 4 ≤ Z := hZ4.trans hZ
  have ha0 : ∀ j, 0 < a j := fun j ↦ by
    rw [ha_eq]; exact div_pos two_pos (mul_pos hZpos (hcpos j))
  have ha2 : ∀ j, a j ≤ 1 / 2 := fun j ↦ by
    rw [ha_eq]; exact Entropy.harmonic_weight_le_half hZ4' (hc1 j)
  have hmass : ∑ j ∈ Finset.range m, a j = 2 :=
    Entropy.sum_harmonicWeight hrange fun j _ ↦ hcpos j
  have hcost : ∑ j ∈ Finset.range m, c j * a j ^ 2 = 4 / Z :=
    Entropy.sum_mul_harmonicWeight_sq hrange fun j _ ↦ hcpos j
  have hcost1 : 4 / Z ≤ 1 := by rw [div_le_one hZpos]; linarith
  -- crossing budgets
  set S : AdmissibleSupport Λ R → Finset (↥Λ) := fun X ↦ X.1
  have hcross : ∀ j < m,
      ((ManyBody.crossingTerms S (X ∪ T j)).card : ℝ) ≤ K * c j := fun j hj ↦ by
    rw [hXT j hj]
    have hdR : R + 1 ≤ d j := by
      have : D ≤ (j + 1) * D := Nat.le_mul_of_pos_left D (by omega)
      simp only [d]; omega
    have hQ : (Q₀.dilate (d j)).toFinset ⊆ Q.toFinset :=
      (Q₀.toFinset_dilate_mono (hdle j hj)).trans hpad
    have := card_crossingTerms_rectRegion_le hsafe hRD₀ hdR hQ
    have h' : ((ManyBody.crossingTerms S (rectRegion A (Q₀.dilate (d j)))).card : ℝ) ≤
        K * ((Q₀.size : ℝ) + d j) := by
      simp only [K, bufferCrossConst]; exact_mod_cast this
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have : (Q₀.size : ℝ) ≤ r := by exact_mod_cast hQ₀
    linarith [hc j]
  have hB : ∀ j < m, budget (ManyBody.crossingTerms S (X ∪ T j)).card N ≤ K' * c j :=
    fun j hj ↦ by
      have := mul_le_mul_of_nonneg_right (hcross j hj)
        (sq_nonneg (Real.log (Real.exp 1 * N)))
      have hKL := mul_nonneg hK (sq_nonneg (Real.log (Real.exp 1 * N)))
      simp only [budget, K', budgetConst]
      nlinarith [hc1 j]
  -- the hypotheses of the finite-dimensional discount
  have hT : ∀ i j, i ≤ j → T i ⊆ T j := by
    intro i j hij
    by_cases hj : j < m
    · have hi : i < m := lt_of_le_of_lt hij hj
      simp only [T, hi, hj, ↓reduceIte]
      exact Finset.sdiff_subset_sdiff
        (rectRegion_dilate_mono A Q₀ (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (Nat.succ_le_succ hij)) r)) le_rfl
    · simp only [T, hj, ↓reduceIte]
      split_ifs
      · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      · exact le_rfl
  have hdisj : ∀ j, Disjoint X (T j) := fun j ↦ by
    simp only [T]; split_ifs <;> exact Finset.disjoint_sdiff
  have hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ X ∪ T j) ∧ ∃ v ∈ S i, v ∉ X ∪ T j) →
      ((∃ v ∈ S i, v ∈ X ∪ T j') ∧ ∃ v ∈ S i, v ∉ X ∪ T j') → j = j' := by
    intro i j j' h1 h2
    have hlt : ∀ k, ((∃ v ∈ S i, v ∈ X ∪ T k) ∧ ∃ v ∈ S i, v ∉ X ∪ T k) → k < m := by
      intro k hk
      by_contra hkm
      obtain ⟨-, w, -, hw⟩ := hk
      exact hw (by rw [hXT' k (not_lt.mp hkm)]; exact Finset.mem_univ w)
    have hj := hlt j h1
    have hj' := hlt j' h2
    rw [hXT j hj] at h1
    rw [hXT j' hj'] at h2
    have key : ∀ k k', k < k' → k' < m →
        Splits (rectRegion A (Q₀.dilate (d k))) (S i) →
        Splits (rectRegion A (Q₀.dilate (d k'))) (S i) → False := by
      intro k k' hkk hk' s1 s2
      refine not_splits_two_contours hsafe hRD₀ (d := d k) (d' := d k') ?_
        ((Q₀.toFinset_dilate_mono (hdle k' hk')).trans hpad) i.2 s1 s2
      have : (k + 1) * D + D ≤ (k' + 1) * D := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      simp only [d]; omega
    rcases lt_trichotomy j j' with hjj | hjj | hjj
    · exact (key j j' hjj hj' h1 h2).elim
    · exact hjj
    · exact (key j' j hjj hj h2 h1).elim
  have hE : ∑ j ∈ Finset.range m, a j ^ 2 *
      ((ManyBody.crossingTerms S (X ∪ T j)).card * (N ^ 2 * J)) ≤ Δ / 2 := by
    have hJ := hh.pos.le
    have hNJ : 0 ≤ (N : ℝ) ^ 2 * J := by positivity
    have hterm : ∀ j ∈ Finset.range m, a j ^ 2 *
        ((ManyBody.crossingTerms S (X ∪ T j)).card * (N ^ 2 * J)) ≤
        K * ((N : ℝ) ^ 2 * J) * (c j * a j ^ 2) := by
      intro j hj
      calc a j ^ 2 * ((ManyBody.crossingTerms S (X ∪ T j)).card * (N ^ 2 * J))
          ≤ a j ^ 2 * (K * c j * (N ^ 2 * J)) := by
            gcongr
            exact hcross j (Finset.mem_range.mp hj)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, hcost]
    have h1 : 8 * K * (N : ℝ) ^ 2 * J ≤ Zmin * Δ := (div_le_iff₀ hΔ).mp hZE
    rw [mul_div_assoc', div_le_div_iff₀ hZpos two_pos]
    nlinarith
  have hu : ∀ j < m, a j / (1 - a j) ≤ Entropy.tailRadius (J / Δ)
      (budget (ManyBody.crossingTerms S (X ∪ T j)).card N) := fun j hj ↦ by
    rw [ha_eq]
    exact (Entropy.harmonic_weight_ratio_le hZ4' (hc1 j)).trans
      (Entropy.le_tailRadius_of_le (hZT.trans hZ) hZpos (hc1 j) hϑ
        (one_le_budget _ _) (hB j hj))
  have hTbuf : ∀ j < m, T j ⊆ Tbuf := fun j hj ↦ by
    simp only [T, hj, ↓reduceIte, Tbuf]
    exact Finset.sdiff_subset_sdiff (rectRegion_dilate_mono A Q₀ (hdle j hj)) le_rfl
  -- the finite-dimensional discount
  have key := two_mul_condEntropy_le hh X T hT hdisj a ha0 ha2 hΩ hΩG hpin hsingle hΔ heig hgap
    (by linarith) hE hu hmass Finset.disjoint_sdiff hTbuf
  -- the error terms
  have herr : ∑ j ∈ Finset.range m, 1024 * Real.exp 1 * (J / Δ) *
      budget (ManyBody.crossingTerms S (X ∪ T j)).card N * a j ^ 2 ≤
      1024 * Real.exp 1 * (J / Δ) * K' := by
    have h0 : 0 ≤ 1024 * Real.exp 1 * (J / Δ) := by positivity
    have hterm : ∀ j ∈ Finset.range m, 1024 * Real.exp 1 * (J / Δ) *
        budget (ManyBody.crossingTerms S (X ∪ T j)).card N * a j ^ 2 ≤
        1024 * Real.exp 1 * (J / Δ) * K' * (c j * a j ^ 2) := by
      intro j hj
      have := hB j (Finset.mem_range.mp hj)
      calc _ = 1024 * Real.exp 1 * (J / Δ) *
              (budget (ManyBody.crossingTerms S (X ∪ T j)).card N * a j ^ 2) := by ring
        _ ≤ 1024 * Real.exp 1 * (J / Δ) * (K' * c j * a j ^ 2) := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, hcost]
    have h0' : 0 ≤ 1024 * Real.exp 1 * (J / Δ) * K' := by positivity
    calc 1024 * Real.exp 1 * (J / Δ) * K' * (4 / Z) ≤ 1024 * Real.exp 1 * (J / Δ) * K' * 1 :=
          mul_le_mul_of_nonneg_left hcost1 h0'
      _ = _ := mul_one _
  have hmr : (m : ℝ) ≤ Cpad * r := by
    have : m * D ≤ Cpad * r := hmD.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have : m ≤ Cpad * r := le_trans (Nat.le_mul_of_pos_right m hD) this
    exact_mod_cast this
  have hlog : -((m : ℝ) * Real.log (1 - Δ / 2 / Δ)) ≤ Cpad * r := by
    have h12 : 1 - Δ / 2 / Δ = (2 : ℝ)⁻¹ := by field_simp; norm_num
    rw [h12, Real.log_inv, mul_neg, neg_neg]
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  -- conclusion
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hE1 : 0 ≤ 1024 * Real.exp 1 * (J / Δ) * K' := by positivity
  have hE1r : 1024 * Real.exp 1 * (J / Δ) * K' ≤ 1024 * Real.exp 1 * (J / Δ) * K' * r :=
    le_mul_of_one_le_right hE1 hr1
  change 2 * (ManyBody.regionEntropy Ω (X ∪ Tbuf) - ManyBody.regionEntropy Ω Tbuf) ≤
    ManyBody.regionEntropy Ω X + _ - _ + δ at key
  rw [sub_eq_add_neg] at key
  have := add_le_add herr hlog
  linarith

/-- **The conditional entropy of a rectangle in a buffer.** Let the invariant unit vector `Ω` be an
eigenvector, with a gap `Δ` on the invariant vectors, of an interaction of range `R` with product
terms, `Q` a rectangle at a distance more than `D₀ size(Q)`
from the boundary of `A`, `D₀ > 2R + 10`, and `Q₀` a rectangle of side at most `r` such that its
dilation by `paddingConst r` lies in `Q`. Then `S(X | T) ≤ S(X)/2 + (bufferConst + L/2) r` for
`X = A ∩ Q₀` and `T` the part of `A` in the dilation outside `Q₀`, where `L r` bounds the cost of
the symmetry on `X`. The constants depend on `R`, `N`
and `J / Δ` only. -/
theorem condEntropy_le (hΔ : 0 < Δ) (hD₀ : 2 * R + 10 < D₀) (h : SiteInteraction Λ q R)
    (hh : HasProductTerms (n := q) h.term (fun X ↦ X.1) J N)
    (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω)
    (heig : toEuclideanLin h.hamiltonian Ω = (E₀ : ℂ) • Ω)
    (hgap : Entropy.HasInvariantGap G h.hamiltonian Ω E₀ Δ)
    {Q : IntRect} (hsafe : IsSafe Λ A D₀ Q) {r : ℕ} (hr : 1 ≤ r) {Q₀ : IntRect}
    (hQ₀ : Q₀.size ≤ r) (hpin : Entropy.HasInvariantPins G Ω (rectRegion A Q₀) (L * r))
    (hpad : (Q₀.dilate (paddingConst R N J Δ * r)).toFinset ⊆ Q.toFinset) :
    ManyBody.regionEntropy Ω (rectRegion A Q₀ ∪
        (rectRegion A (Q₀.dilate (paddingConst R N J Δ * r)) \ rectRegion A Q₀)) -
      ManyBody.regionEntropy Ω
        (rectRegion A (Q₀.dilate (paddingConst R N J Δ * r)) \ rectRegion A Q₀) ≤
    ManyBody.regionEntropy Ω (rectRegion A Q₀) / 2 + (bufferConst R N J Δ + L / 2) * r := by
  have hCZ : (2 + ((R + 1 : ℕ) : ℝ)) * Real.exp ((R + 1 : ℕ) * paddingScale R N J Δ) ≤
      paddingConst R N J Δ + 1 := by
    have := Nat.le_ceil ((2 + ((R + 1 : ℕ) : ℝ)) * Real.exp ((R + 1 : ℕ) * paddingScale R N J Δ))
    have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    simp only [paddingConst]
    push_cast at this ⊢
    linarith
  have hCR : R + 2 < paddingConst R N J Δ := by
    unfold paddingConst
    have : 0 < ⌈(2 + ((R + 1 : ℕ) : ℝ)) *
        Real.exp ((R + 1 : ℕ) * paddingScale R N J Δ)⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  refine (condEntropy_le_of_constants hΔ (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hCR hCZ (by omega) h hh hΩ hΩG heig hgap hsafe hr hQ₀ hpin hpad).trans_eq ?_
  rw [bufferConst]
  ring

/-! ### The largest entropy of a rectangle -/

/-- The number of sites of `A ∩ Q` is at most `size(Q)²`. -/
theorem card_rectRegion_le {Λ : Finset (ℤ × ℤ)} (A : Finset ↥Λ) (Q : IntRect) :
    (rectRegion A Q).card ≤ Q.size ^ 2 := by
  have h1 : (rectRegion A Q).card ≤ Q.toFinset.card :=
    Finset.card_le_card_of_injOn Subtype.val (fun x hx ↦ (mem_rectRegion.mp hx).2)
      Subtype.val_injective.injOn
  have h2 : Q.toFinset.card = Q.width * Q.height := by
    rw [IntRect.toFinset, Finset.card_product, Int.card_Icc, Int.card_Icc]; rfl
  rw [h2] at h1
  have := Nat.mul_le_mul Q.width_le_size' Q.height_le_size'
  rw [sq]; omega

/-- The largest entropy of `Ω` on the regions `A ∩ Q`, for the rectangles `Q` of side at most `r` at
a distance more than `D₀ size(Q)` from the boundary of `A`. -/
def boxSup (Ω : EuclideanSpace ℂ (∀ x, Fin (q x))) (A : Finset ↥Λ) (D₀ r : ℕ) : ℝ :=
  sSup {s | ∃ Q : IntRect, IsSafe Λ A D₀ Q ∧ Q.size ≤ r ∧
    s = ManyBody.regionEntropy Ω (rectRegion A Q)}

theorem bddAbove_boxSup (r : ℕ) : BddAbove {s | ∃ Q : IntRect, IsSafe Λ A D₀ Q ∧ Q.size ≤ r ∧
    s = ManyBody.regionEntropy Ω (rectRegion A Q)} :=
  ((Set.finite_range fun B : Finset ↥Λ ↦ ManyBody.regionEntropy Ω B).subset (by
    rintro s ⟨Q, -, -, rfl⟩
    exact ⟨_, rfl⟩)).bddAbove

theorem boxSup_nonneg (hΩ : ‖Ω‖ = 1) (r : ℕ) : 0 ≤ boxSup Ω A D₀ r :=
  Real.sSup_nonneg fun s hs ↦ by
    obtain ⟨Q, -, -, rfl⟩ := hs
    exact regionEntropy_nonneg hΩ _

theorem regionEntropy_le_boxSup {Q : IntRect} (hsafe : IsSafe Λ A D₀ Q) {r : ℕ} (hQ : Q.size ≤ r) :
    ManyBody.regionEntropy Ω (rectRegion A Q) ≤ boxSup Ω A D₀ r :=
  le_csSup (bddAbove_boxSup r) ⟨Q, hsafe, hQ, rfl⟩

theorem boxSup_mono (hΩ : ‖Ω‖ = 1) : Monotone (boxSup Ω A D₀) := fun r r' hrr ↦
  Real.sSup_le (fun s hs ↦ by
    obtain ⟨Q, hsafe, hQ, rfl⟩ := hs
    exact regionEntropy_le_boxSup hsafe (hQ.trans hrr)) (boxSup_nonneg hΩ r')

/-- A rectangle of side one has at most one site. -/
theorem boxSup_one_le (hΩ : ‖Ω‖ = 1) {s : ℝ} (hs : 0 ≤ s)
    (hsite : ∀ x, ManyBody.regionEntropy Ω {x} ≤ s) : boxSup Ω A D₀ 1 ≤ s := by
  refine Real.sSup_le (fun t ht ↦ ?_) hs
  obtain ⟨Q, -, hQ, rfl⟩ := ht
  have hcard : (rectRegion A Q).card ≤ 1 :=
    (card_rectRegion_le A Q).trans (Nat.pow_le_pow_left hQ 2)
  rcases (rectRegion A Q).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, regionEntropy_empty _ Ω hΩ]
    exact hs
  · rw [Finset.eq_singleton_iff_unique_mem.2
      ⟨hx, fun y hy ↦ Finset.card_le_one.1 hcard y hy x hx⟩]
    exact hsite x

/-! ### The recurrence -/

/-- Equal colors `(a mod P) P + (b mod P)` at chunk distance at most `C < P` along both axes
force equal positions. -/
theorem eq_of_color_eq {P a b a' b' C : ℕ} (hCP : C < P)
    (hcol : (a % P) * P + b % P = (a' % P) * P + b' % P)
    (h1 : a' ≤ a + C) (h2 : a ≤ a' + C) (h3 : b' ≤ b + C) (h4 : b ≤ b' + C) :
    a = a' ∧ b = b' := by
  have hP : 0 < P := by omega
  have hb : b % P < P := Nat.mod_lt _ hP
  have hb' : b' % P < P := Nat.mod_lt _ hP
  have hmb : b % P = b' % P := by
    have := congrArg (· % P) hcol
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_mod_of_dvd, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hb'] using this
  have hma : a % P = a' % P := by
    rw [hmb] at hcol
    exact Nat.eq_of_mul_eq_mul_right hP (Nat.add_right_cancel hcol)
  -- equal residues at distance less than `P`
  have key : ∀ {x y : ℕ}, x % P = y % P → x ≤ y + C → y ≤ x + C → x = y :=
    fun hxy hx hy ↦ Nat.ModEq.eq_of_abs_lt hxy (abs_lt.mpr ⟨by omega, by omega⟩)
  exact ⟨key hma h2 h1, key hmb h4 h3⟩

/-- At most `2 C + 1` chunk positions in `[0, n)` violate `C ≤ a ∧ a + C + 2 ≤ n`. -/
theorem card_filter_not_interior_le (n C : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun a : Fin n ↦ ¬ (C ≤ a.val ∧ a.val + C + 2 ≤ n)).card
      ≤ 2 * C + 1 := by
  have hsub : ((Finset.univ : Finset (Fin n)).filter
      fun a : Fin n ↦ ¬ (C ≤ a.val ∧ a.val + C + 2 ≤ n)).map Fin.valEmbedding ⊆
      Finset.range C ∪ Finset.Ico (n - (C + 1)) n := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have := a.isLt
    omega
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_map, Finset.card_range, Nat.card_Ico] at this
  omega

/-- **One parent.** A rectangle of side at most `M r` is divided into at most `M²` rectangles of
side at most `r`, and the buffer discount holds for a fixed fraction of them. -/
theorem regionEntropy_le_of_children {Cpad : ℕ} {Cbuf : ℝ} (hCbuf : 0 ≤ Cbuf)
    (hbuf : ∀ Q : IntRect, IsSafe Λ A D₀ Q → ∀ r : ℕ, 1 ≤ r → ∀ Q₀ : IntRect, Q₀.size ≤ r →
      (Q₀.dilate (Cpad * r)).toFinset ⊆ Q.toFinset →
      ManyBody.regionEntropy Ω (rectRegion A Q₀ ∪
          (rectRegion A (Q₀.dilate (Cpad * r)) \ rectRegion A Q₀)) -
        ManyBody.regionEntropy Ω (rectRegion A (Q₀.dilate (Cpad * r)) \ rectRegion A Q₀) ≤
      ManyBody.regionEntropy Ω (rectRegion A Q₀) / 2 + Cbuf * r)
    (hΩ : ‖Ω‖ = 1) {Q : IntRect} (hsafe : IsSafe Λ A D₀ Q) {M r : ℕ} (hr : 1 ≤ r)
    (hQ : Q.size ≤ M * r) :
    ManyBody.regionEntropy Ω (rectRegion A Q) ≤
      ((1 - 1 / (2 * ((2 * Cpad + 1) ^ 2 : ℕ))) * M ^ 2 +
        1 / (2 * ((2 * Cpad + 1) ^ 2 : ℕ)) * (2 * (2 * Cpad + 1) * M)) *
          boxSup Ω A D₀ r + Cbuf * M ^ 2 * r := by
  classical
  set P : ℕ := 2 * Cpad + 1
  set N : ℕ := P ^ 2
  set nx := Q.numChunksX r
  set ny := Q.numChunksY r
  set F := boxSup Ω A D₀ r
  have hF : 0 ≤ F := boxSup_nonneg hΩ r
  have hnx : nx ≤ M := Q.numChunksX_le r hr hQ
  have hny : ny ≤ M := Q.numChunksY_le r hr hQ
  set ι := Fin nx × Fin ny
  set ch : ι → IntRect := fun i ↦ Q.child r i.1 i.2
  set Xs : ι → Finset ↥Λ := fun i ↦ rectRegion A (ch i)
  set col : ι → ℕ := fun i ↦ ((i.1 : ℕ) % P) * P + (i.2 : ℕ) % P
  set good : Finset ι := Finset.univ.filter fun i ↦
    (Cpad ≤ (i.1 : ℕ) ∧ (i.1 : ℕ) + Cpad + 2 ≤ nx) ∧ (Cpad ≤ (i.2 : ℕ) ∧ (i.2 : ℕ) + Cpad + 2 ≤ ny)
  set T : ι → Finset ↥Λ := fun i ↦
    rectRegion A ((ch i).dilate (Cpad * r)) \ Xs i
  have hP : 0 < P := by omega
  have hcol : ∀ i, col i < N := fun i ↦ by
    have h1 := Nat.mod_lt (i.1 : ℕ) hP
    have h2 := Nat.mod_lt (i.2 : ℕ) hP
    simp only [col, N, sq]
    nlinarith
  have hsub : ∀ i : ι, (ch i).toFinset ⊆ Q.toFinset := fun i ↦
    IntRect.child_subset hr i.1.isLt i.2.isLt
  have hchsafe : ∀ i : ι, IsSafe Λ A D₀ (ch i) := fun i ↦
    hsafe.mono (hsub i) (IntRect.size_le_of_subset (hsub i))
  -- the children partition `A ∩ Q`
  have hunion : Finset.univ.biUnion Xs = rectRegion A Q := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Xs, mem_rectRegion]
    constructor
    · rintro ⟨i, hxA, hx⟩; exact ⟨hxA, hsub i hx⟩
    · rintro ⟨hxA, hx⟩
      obtain ⟨a, ha, b, hb, hab⟩ := IntRect.exists_mem_child hr hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hxA, hab⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (Xs i) (Xs j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    rw [mem_rectRegion] at hxi hxj
    obtain ⟨h1, h2⟩ := IntRect.eq_of_mem_child hr i.1.isLt i.2.isLt j.1.isLt j.2.isLt hxi.2 hxj.2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  -- buffers of interior children lie in children of other colors
  have hT : ∀ i ∈ good, T i ⊆ (Finset.univ.filter fun j ↦ col j ≠ col i).biUnion Xs := by
    intro i hi x hx
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [T, Finset.mem_sdiff, mem_rectRegion] at hx
    obtain ⟨⟨hxA, hxd⟩, hxi⟩ := hx
    have hxQ := IntRect.child_dilate_subset hr hi.1.2 hi.2.2 hi.1.1 hi.2.1 hxd
    obtain ⟨a, ha, b, hb, hab⟩ := IntRect.exists_mem_child hr hxQ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, mem_rectRegion.mpr ⟨hxA, hab⟩⟩
    intro hc
    obtain ⟨d1, d2, d3, d4⟩ := IntRect.dist_le_of_mem_child_dilate hr ha hb hab hxd
    obtain ⟨e1, e2⟩ := eq_of_color_eq (by omega) hc.symm d1 d2 d3 d4
    apply hxi
    simp only [Xs, ch, mem_rectRegion]
    exact ⟨hxA, by rw [e1, e2]; exact hab⟩
  have hbuf' : ∀ i ∈ good, ManyBody.regionEntropy Ω (Xs i ∪ T i) - ManyBody.regionEntropy Ω (T i) ≤
      ManyBody.regionEntropy Ω (Xs i) / 2 + Cbuf * r := by
    intro i hi
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hbuf Q hsafe r hr (ch i) (IntRect.size_child_le _ _ hr)
      (IntRect.child_dilate_subset hr hi.1.2 hi.2.2 hi.1.1 hi.2.1)
  have key := SubvolumeLaw.regionEntropy_biUnion_le_rotations Ω hΩ Xs hdisj col hcol good T
    (Cbuf * r) hT hbuf'
  rw [hunion] at key
  -- bounds on the children
  have hXF : ∀ i, ManyBody.regionEntropy Ω (Xs i) ≤ F := fun i ↦
    regionEntropy_le_boxSup (hchsafe i) (IntRect.size_child_le _ _ hr)
  have hX0 : ∀ i, 0 ≤ ManyBody.regionEntropy Ω (Xs i) := fun i ↦
    regionEntropy_nonneg hΩ _
  have hcard : (Finset.univ : Finset ι).card ≤ M ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hnx hny
  have hbad : (Finset.univ \ good).card ≤ 2 * (2 * Cpad + 1) * M := by
    have hsub' : Finset.univ \ good ⊆
        ((Finset.univ : Finset (Fin nx)).filter
            fun a : Fin nx ↦ ¬ (Cpad ≤ a.val ∧ a.val + Cpad + 2 ≤ nx)) ×ˢ Finset.univ ∪
          Finset.univ ×ˢ ((Finset.univ : Finset (Fin ny)).filter
            fun b : Fin ny ↦ ¬ (Cpad ≤ b.val ∧ b.val + Cpad + 2 ≤ ny)) := by
      intro i hi
      simp only [good, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_and_or] at hi
      rcases hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
    have h1 := card_filter_not_interior_le nx Cpad
    have h2 := card_filter_not_interior_le ny Cpad
    refine (Finset.card_le_card hsub').trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul h1 hny
    have := Nat.mul_le_mul hnx h2
    nlinarith
  -- assemble
  set p : ℝ := 1 / (2 * (N : ℝ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_pow _ _ hP
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    simp only [p]; rw [div_le_one (by positivity)]; linarith
  have hsplit : ∑ i, ManyBody.regionEntropy Ω (Xs i) -
      (∑ i ∈ good, ManyBody.regionEntropy Ω (Xs i)) / (2 * N) =
      (1 - p) * ∑ i ∈ good, ManyBody.regionEntropy Ω (Xs i) +
        ∑ i ∈ Finset.univ \ good, ManyBody.regionEntropy Ω (Xs i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ good)]
    simp only [p]
    field_simp
    ring
  have hg : ∑ i ∈ good, ManyBody.regionEntropy Ω (Xs i) ≤ good.card * F := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hXF i
  have hb : ∑ i ∈ Finset.univ \ good, ManyBody.regionEntropy Ω (Xs i) ≤
      (Finset.univ \ good).card * F := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hXF i
  have hgb : (good.card : ℝ) + (Finset.univ \ good).card ≤ M ^ 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    have : (((Finset.univ \ good).card + good.card : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
      rw [h1]; exact_mod_cast hcard
    push_cast at this
    linarith
  have hbad' : ((Finset.univ \ good).card : ℝ) ≤ 2 * (2 * Cpad + 1) * M := by
    exact_mod_cast hbad
  have hgood' : (good.card : ℝ) * (Cbuf * r) / N ≤ Cbuf * M ^ 2 * r := by
    rw [div_le_iff₀ (by linarith)]
    have hgM : (good.card : ℝ) ≤ M ^ 2 := by
      have : (0 : ℝ) ≤ (Finset.univ \ good).card := Nat.cast_nonneg _
      linarith
    have h0 : 0 ≤ Cbuf * r := by positivity
    calc (good.card : ℝ) * (Cbuf * r) ≤ M ^ 2 * (Cbuf * r) :=
          mul_le_mul_of_nonneg_right hgM h0
      _ ≤ M ^ 2 * (Cbuf * r) * N := le_mul_of_one_le_right (by positivity) hN1
      _ = Cbuf * M ^ 2 * r * N := by ring
  have hfinal : (1 - p) * (good.card * F) + (Finset.univ \ good).card * F ≤
      ((1 - p) * M ^ 2 + p * (2 * (2 * Cpad + 1) * M)) * F := by
    have : (1 - p) * (good.card * F) + (Finset.univ \ good).card * F =
        ((1 - p) * (good.card + (Finset.univ \ good).card) +
          p * (Finset.univ \ good).card) * F := by ring
    rw [this]
    gcongr
  rw [hsplit] at key
  have := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1 - p)
  linarith

/-! ### The power law -/

/-- The fraction `1 / (2 (2 C + 1)²)` of the entropy gained by the buffers, `C = paddingConst`. -/
def gain (R N : ℕ) (J Δ : ℝ) : ℝ := 1 / (2 * (((2 * paddingConst R N J Δ + 1) ^ 2 : ℕ) : ℝ))

/-- The scale factor `8 (paddingConst + 1)` of the recurrence. -/
def scale (R N : ℕ) (J Δ : ℝ) : ℕ := 8 * (paddingConst R N J Δ + 1)

/-- The growth ratio `(1 - gain/2) scale²` of the recurrence. -/
def ratio (R N : ℕ) (J Δ : ℝ) : ℝ := (1 - gain R N J Δ / 2) * (scale R N J Δ : ℝ) ^ 2

/-- **The exponent** `e₀` of the sub-volume law `r^(1 + e₀)`. It lies strictly between `0` and `1`
and depends on `R`, `N` and `J / Δ` only. -/
def exponent (R N : ℕ) (J Δ : ℝ) : ℝ := Real.log (ratio R N J Δ) / Real.log (scale R N J Δ) - 1

/-- **The constant of the sub-volume law** for a bound `s` of the entropy of a single site and a
bound `L r` of the cost of the symmetry on a rectangle of side `r`. -/
def constant (R N : ℕ) (J Δ s L : ℝ) : ℝ :=
  Entropy.scaleRecurrenceConst s ((bufferConst R N J Δ + L / 2) * (scale R N J Δ : ℝ) ^ 2)
    (ratio R N J Δ) (scale R N J Δ)

theorem gain_pos_and_le_half (R N : ℕ) (J Δ : ℝ) : 0 < gain R N J Δ ∧ gain R N J Δ ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ ((2 * paddingConst R N J Δ + 1) ^ 2 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  unfold gain
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith⟩

theorem sixteen_le_scale (R N : ℕ) (J Δ : ℝ) : 16 ≤ scale R N J Δ := by
  have := one_le_paddingConst R N J Δ
  unfold scale
  omega

theorem scale_lt_ratio_and_lt_sq (R N : ℕ) (J Δ : ℝ) :
    (scale R N J Δ : ℝ) < ratio R N J Δ ∧ ratio R N J Δ < (scale R N J Δ : ℝ) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := gain_pos_and_le_half R N J Δ
  have hM : (16 : ℝ) ≤ scale R N J Δ := by exact_mod_cast sixteen_le_scale R N J Δ
  have hM2 : (0 : ℝ) < (scale R N J Δ : ℝ) ^ 2 := by positivity
  unfold ratio
  constructor
  · nlinarith
  · nlinarith [mul_pos hp0 hM2]

theorem exponent_pos_and_lt_one (R N : ℕ) (J Δ : ℝ) :
    0 < exponent R N J Δ ∧ exponent R N J Δ < 1 := by
  obtain ⟨h1, h2⟩ := scale_lt_ratio_and_lt_sq R N J Δ
  have hM : (1 : ℝ) < scale R N J Δ := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (sixteen_le_scale R N J Δ)
  have hexp := Entropy.one_lt_log_div_log_lt_two hM h1 h2
  unfold exponent
  constructor <;> linarith [hexp.1, hexp.2]

/-- **The sub-volume law from a gap on the invariant vectors, at named constants.** Let `Ω` be a
unit vector that is invariant under an on-site symmetry `G`, and an eigenvector of an interaction of
range `R` with product terms with constants `J` and `N` on a finite set of sites of the square
lattice, with a gap `Δ` **on the invariant vectors**. Nothing is assumed about the energy of the
other vectors. Let the entropy of every site be at most `s`, and let the cost of the symmetry
(`Entropy.HasInvariantPins`) on `A ∩ Q'` be at most `L size(Q')` for the rectangles `Q'` at a
distance more than `D₀ size(Q')` from the boundary of `A`. Then the entropy of `Ω` on `A ∩ Q` is at
most `constant R N J Δ s L * size(Q)^(1 + exponent R N J Δ)` for all these rectangles `Q`. -/
theorem regionEntropy_le_constant_mul_rpow_of_invariantGap (hΔ : 0 < Δ) (hD₀ : 2 * R + 10 < D₀)
    (h : SiteInteraction Λ q R)
    (hh : HasProductTerms (n := q) h.term (fun X ↦ X.1) J N)
    (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω)
    (heig : toEuclideanLin h.hamiltonian Ω = (E₀ : ℂ) • Ω)
    (hgap : Entropy.HasInvariantGap G h.hamiltonian Ω E₀ Δ) (hL : 0 ≤ L)
    (hpin : ∀ Q' : IntRect, IsSafe Λ A D₀ Q' →
      Entropy.HasInvariantPins G Ω (rectRegion A Q') (L * Q'.size)) {s : ℝ} (hs : 0 ≤ s)
    (hsite : ∀ x, ManyBody.regionEntropy Ω {x} ≤ s) {Q : IntRect} (hsafe : IsSafe Λ A D₀ Q) :
    ManyBody.regionEntropy Ω (rectRegion A Q) ≤
      constant R N J Δ s L * (Q.size : ℝ) ^ (1 + exponent R N J Δ) := by
  obtain ⟨hp0, hp1⟩ := gain_pos_and_le_half R N J Δ
  have hbuf0 : 0 ≤ bufferConst R N J Δ + L / 2 := by
    have := bufferConst_nonneg R N hh.pos.le hΔ
    positivity
  have hrec : ∀ r, 1 ≤ r → boxSup Ω A D₀ (scale R N J Δ * r) ≤
      ratio R N J Δ * boxSup Ω A D₀ r +
        (bufferConst R N J Δ + L / 2) * (scale R N J Δ : ℝ) ^ 2 * r := fun r hr ↦ by
    have hF0 := boxSup_nonneg (A := A) (D₀ := D₀) hΩ r
    have hcoef : (1 - gain R N J Δ) * (scale R N J Δ : ℝ) ^ 2 +
        gain R N J Δ * (2 * (2 * paddingConst R N J Δ + 1) * scale R N J Δ) ≤ ratio R N J Δ := by
      have hB : 2 * (2 * (paddingConst R N J Δ : ℝ) + 1) * scale R N J Δ ≤
          (scale R N J Δ : ℝ) ^ 2 / 2 := by
        have : 2 * (2 * (paddingConst R N J Δ : ℝ) + 1) ≤ scale R N J Δ / 2 := by
          simp only [scale]
          push_cast
          linarith
        nlinarith [(Nat.cast_nonneg (scale R N J Δ) : (0 : ℝ) ≤ _)]
      unfold ratio
      nlinarith
    refine Real.sSup_le (fun t ht ↦ ?_) (by
      have := (scale_lt_ratio_and_lt_sq R N J Δ).1
      have h1 : (0 : ℝ) ≤ scale R N J Δ := Nat.cast_nonneg _
      have h2 : 0 ≤ ratio R N J Δ := by linarith
      positivity)
    obtain ⟨Q', hsafe', hQ', rfl⟩ := ht
    refine (regionEntropy_le_of_children (Cpad := paddingConst R N J Δ) hbuf0
      (fun Q hsafe r hr Q₀ hQ₀ hpad ↦ ?_) hΩ hsafe' hr hQ').trans ?_
    · have hsub : Q₀.toFinset ⊆ Q.toFinset := by
        have := Q₀.toFinset_dilate_mono (Nat.zero_le (paddingConst R N J Δ * r))
        rw [IntRect.dilate_zero] at this
        exact this.trans hpad
      refine condEntropy_le hΔ hD₀ h hh hΩ hΩG heig hgap hsafe hr hQ₀ ((hpin Q₀ (hsafe.mono hsub
        (IntRect.size_le_of_subset hsub))).mono ?_) hpad
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQ₀) hL
    · exact add_le_add (mul_le_mul_of_nonneg_right hcoef hF0) le_rfl
  have hF1 : |boxSup Ω A D₀ 1| ≤ s := by
    rw [abs_of_nonneg (boxSup_nonneg hΩ 1)]
    exact boxSup_one_le hΩ hs hsite
  have key := Entropy.le_scaleRecurrenceConst_mul_rpow (boxSup_mono hΩ)
    (le_trans (by norm_num) (sixteen_le_scale R N J Δ)) (scale_lt_ratio_and_lt_sq R N J Δ).1
    (mul_nonneg hbuf0 (sq_nonneg _)) hrec hF1 Q.size Q.one_le_size
  refine (regionEntropy_le_boxSup hsafe le_rfl).trans (key.trans_eq ?_)
  rw [constant, exponent, Entropy.scaleRecurrenceExponent, add_sub_cancel]

/-- **The sub-volume law at named constants.** Let `Ω` be the unique ground state, with gap `Δ`, of
an interaction of range `R` with product terms with constants `J` and `N` on a finite set of sites
of the square lattice, and let the entropy of every site be at most `s`. Then the entropy of `Ω` on
`A ∩ Q` is at most `constant R N J Δ s 0 * size(Q)^(1 + exponent R N J Δ)`, for every region `A` and
every rectangle `Q` at a distance more than `D₀ size(Q)`, `D₀ > 2R + 10`, from the boundary of `A`.
Neither the numbers `q x` of states of the sites nor the on-site terms enter the constants. This is
the case of the trivial symmetry. -/
theorem regionEntropy_le_constant_mul_rpow (hΔ : 0 < Δ) (hD₀ : 2 * R + 10 < D₀)
    (h : SiteInteraction Λ q R)
    (hh : HasProductTerms (n := q) h.term (fun X ↦ X.1) J N)
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) {s : ℝ} (hs : 0 ≤ s)
    (hsite : ∀ x, ManyBody.regionEntropy Ω {x} ≤ s) {Q : IntRect} (hsafe : IsSafe Λ A D₀ Q) :
    ManyBody.regionEntropy Ω (rectRegion A Q) ≤
      constant R N J Δ s 0 * (Q.size : ℝ) ^ (1 + exponent R N J Δ) :=
  regionEntropy_le_constant_mul_rpow_of_invariantGap (G := .trivial _) hΔ hD₀ h hh hΩ
    OnsiteSymmetry.isInvariantVector_trivial
    (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω))
    (.of_posSemidef (hgap.posSemidef_sub_smul_one
      (Interaction.isHermitian_hamiltonian hh.isHermitian) hΩ hspan)) le_rfl
    (fun Q' _ ↦ (Entropy.hasInvariantPins_trivial Ω _).mono (by simp)) hs hsite hsafe

/-- The constant is nonnegative and grows at most linearly with the entropy of a site and with the
cost of the symmetry. -/
theorem constant_le (R N : ℕ) {J Δ s L : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    0 ≤ constant R N J Δ 1 0 ∧ constant R N J Δ s L ≤ constant R N J Δ 1 0 * (1 + s + L) := by
  have h1 := sub_pos.2 (scale_lt_ratio_and_lt_sq R N J Δ).1
  have h2 : 0 ≤ bufferConst R N J Δ * (scale R N J Δ : ℝ) ^ 2 / (ratio R N J Δ - scale R N J Δ) :=
    div_nonneg (mul_nonneg (bufferConst_nonneg R N hJ hΔ) (sq_nonneg _)) h1.le
  have h3 : 0 ≤ (scale R N J Δ : ℝ) ^
      Entropy.scaleRecurrenceExponent (scale R N J Δ) (ratio R N J Δ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- the padding makes the buffer constant at least one half
  have h4 : 1 / 2 ≤ bufferConst R N J Δ := by
    have h5 : (1 : ℝ) ≤ paddingConst R N J Δ := by exact_mod_cast one_le_paddingConst R N J Δ
    have h6 : 0 ≤ 1024 * Real.exp 1 * (J / Δ) * budgetConst R N := by
      have h7 := zero_le_one.trans (one_le_budgetConst R N)
      have h8 : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
      positivity
    unfold bufferConst
    linarith
  unfold constant Entropy.scaleRecurrenceConst
  rw [zero_div, add_zero]
  refine ⟨by positivity, ?_⟩
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ h3
  set x := bufferConst R N J Δ * (scale R N J Δ : ℝ) ^ 2 / (ratio R N J Δ - scale R N J Δ) with hx
  have h5 : (bufferConst R N J Δ + L / 2) * (scale R N J Δ : ℝ) ^ 2 /
      (ratio R N J Δ - scale R N J Δ) ≤ x * (1 + L) := by
    rw [hx, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h1.le
    have h6 : bufferConst R N J Δ + L / 2 ≤ bufferConst R N J Δ * (1 + L) := by nlinarith
    calc _ ≤ bufferConst R N J Δ * (1 + L) * (scale R N J Δ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      _ = _ := by ring
  nlinarith [mul_nonneg h2 hs]

/-- **A sub-volume law in the plane, without the local dimension.** For every range `R`, number `N`,
bound `J > 0` and gap `Δ > 0` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let
`H` be a Hamiltonian of range `R` on a finite set `Λ` of sites of the square lattice, with any
numbers `q x` of states of the sites, whose terms across a cut have norm at most `J` and are sums of
at most `N²` products of norm at most `J`, **the on-site terms being arbitrary**. Let `Ω` be its
unique ground state, with gap `Δ`, and let the entropy of every single site be at most `s`. Then
for every rectangle `Q` of side `r`

`S(Λ ∩ Q) ≤ C (1 + s) r^(1 + e₀)`.

The trivial bound is `s r²`. Only a global gap is assumed. The number of states of a site, the
on-site terms and the size of `Λ` do not enter `C` and `e₀`. -/
theorem exists_regionEntropy_le_rpow (R N : ℕ) {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (h : SiteInteraction Λ q R),
        HasProductTerms (n := q) h.term (fun X ↦ X.1) J N →
        ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (∀ x, Fin (q x))), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          ∀ s : ℝ, 0 ≤ s → (∀ x, ManyBody.regionEntropy Ω {x} ≤ s) → ∀ Q : IntRect,
            ManyBody.regionEntropy Ω (rectRegion Finset.univ Q) ≤
              C * (1 + s) * (Q.size : ℝ) ^ (1 + e₀) := by
  obtain ⟨he0, he1⟩ := exponent_pos_and_lt_one R N J Δ
  refine ⟨constant R N J Δ 1 0, exponent R N J Δ, (constant_le R N hJ.le hΔ le_rfl le_rfl).1, he0,
    he1, fun Λ q h hh E₀ Ω hΩ hgap hspan s hs hsite Q ↦ ?_⟩
  have hsafe : IsSafe Λ Finset.univ (2 * R + 11) Q := fun e he ↦ by
    simp [edgeBoundary] at he
  refine (regionEntropy_le_constant_mul_rpow hΔ (by omega) h hh hΩ hgap hspan hs hsite
    hsafe).trans ?_
  have h1 := (constant_le R N hJ.le hΔ hs le_rfl).2
  rw [add_zero] at h1
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end SubvolumeLaw

end LGT

end
