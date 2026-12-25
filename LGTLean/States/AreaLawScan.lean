/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.AreaLawInterface
import LGTLean.States.BootstrapScales
import QICLean.ManyBody.Entropy.Template.BoxEntropy
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.SourceBootstrapEntropy
import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.TemplateFinalInformation
import TNLean.PEPS.AreaLaw.Polygons.SafeRectangles.SafeRectangleDilation

/-!
# The collar bound of a state from the two uses of the scan

The proof of the area law for spins in two space dimensions uses the Hamiltonian between the initial
bound of the entropy of squares and the collar bound in one construction, the scan of the collar of
a region. It is used twice, with the same input and with different scales: in the rounds of the
bootstrap, where it improves the bound of the entropy of the region, and at the end, where it bounds
the mutual information of the region and of the complement of its collar.

Here the two uses are **hypotheses on a unit vector** `Ω`, without a Hamiltonian, and the rest is
proved, for arbitrary finite-dimensional spaces at the sites.

* The input of the scan (`LGT.AreaLawInterface.ScanInput`) is a set `T` of points of the plane with
  at most `9 n²` points and diameter at most `n`, with at most `n` points in every layer of the
  collar of width `L`, with distance more than `4 L` from the boundary of `A`, and with two bounds
  of entropies: of the target by `c n^(1+η)` and of the shells in the collar by `c (n L^η + n)`.
* The first use (`LGT.AreaLawInterface.RoughScanBound`) returns `S(target) ≤ a (1 + c) n^(1 + θ η)`
  with a fixed `θ < 1`.
* The second use (`LGT.AreaLawInterface.SharpScanBound`), at `η = 2 · 10⁻⁶`, returns
  `I(target : complement of the collar) ≤ K(c) n^(1-ε)`.

The initial bound and the first use give the bound `S ≤ C r^(1 + 2 · 10⁻⁶)` for the rectangles of
size `r` far from the boundary (`LGT.AreaLawInterface.exists_safeBoxBound`); this bound and the
second use give the collar bound (`LGT.AreaLawInterface.collarBound_of_sharpScanBound`). With the
amplification the area law follows (`LGT.AreaLawInterface.exists_regionEntropy_le_of_scan`).

**This is an implication and not an area law**: the initial bound, the two uses of the scan and the
amplification are hypotheses. For compact QED without a cutoff they are proved, given the gap, in
`LGTLean.Examples.CompactQEDScan`.

The number of states of a site does not occur. TNLean has the entropy bounds of the input for sites
with `q` states each (`TNLean.PEPS.AreaLaw.Scan.template_source_entropy_bounds`,
`TNLean.PEPS.AreaLaw.Scan.weakRectangle_source_entropy_bounds`); only the first has a constant that
contains `log q`, and only because of a statement about parts of a row, which the scan does not
use. The coverings by dyadic squares are those of QICLean and TNLean; the subadditivity over such a
covering (`LGT.AreaLawInterface.regionEntropy_target_le_sum`) is stated here for sites of different
dimensions and belongs in QICLean.

## Main definitions

* `LGT.AreaLawInterface.SafeBoxBound` — the bound `C r^(1+e)` for rectangles far from the boundary.
* `LGT.AreaLawInterface.ScanInput`, `LGT.AreaLawInterface.RoughScanBound`,
  `LGT.AreaLawInterface.SharpScanBound` — the input and the two uses of the scan.

## Main results

* `LGT.AreaLawInterface.scanInput_of_template`, `LGT.AreaLawInterface.scanInput_of_isSafe` — the
  input holds for templates and for rectangles.
* `LGT.AreaLawInterface.exists_safeBoxBound` — the bootstrap.
* `LGT.AreaLawInterface.collarBound_of_sharpScanBound` — **the collar bound**.
* `LGT.AreaLawInterface.exists_regionEntropy_le_of_scan` — **the area law from the initial bound,
  the two uses of the scan and the amplification**.
* `LGT.AreaLawInterface.exists_roughScanBound`, `LGT.AreaLawInterface.exists_sharpScanBound` — the
  ground states of gapped spin systems satisfy the two bounds of the scan.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Propositions 9.5 and 9.6 and Lemma 9.4, as formalized in TNLean. The manuscript was not consulted
  for this file; the numbers are those recorded in TNLean.
-/

open ManyBody TNLean.PEPS.AreaLaw

noncomputable section

namespace LGT

namespace AreaLawInterface

variable {Λ : Finset (ℤ × ℤ)} {X : ↥Λ → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The rectangles `Q` whose distance from the boundary of `A` is more than `D₀` times their size
satisfy `S(A ∩ Q) ≤ C (size Q)^(1+e)`. -/
def SafeBoxBound (Ω : EuclideanSpace ℂ (Config X)) (A : Finset ↥Λ) (D₀ : ℕ) (e C : ℝ) : Prop :=
  ∀ Q : IntRect, IsSafe Λ A D₀ Q → regionEntropy Ω (rectRegion A Q) ≤ C * (Q.size : ℝ) ^ (1 + e)

/-- **The input of the scan** of the collar of width `L` of a set `T` at the scale `n`, with the
exponent `η` and the constant `c` of the entropy bounds. -/
structure ScanInput (Ω : EuclideanSpace ℂ (Config X)) (A : Finset ↥Λ) (T : Finset (ℤ × ℤ))
    (n L : ℕ) (η c : ℝ) : Prop where
  /-- `T` contains a site of `A`. -/
  nonempty : (target A T).Nonempty
  /-- The number of points of `T`. -/
  card_le : T.card ≤ 9 * n ^ 2
  /-- The diameter of `T`. The local data of a state near `T`, the numbers of levels and of
  constraints, are bounded in terms of `n` for such `T` only. -/
  diameter_le : ∀ x ∈ T, ∀ y ∈ T, supDist x y ≤ n
  /-- The number of points of a layer. -/
  layer_card_le : ∀ r, 1 ≤ r → r ≤ L →
    (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ n
  /-- The distance from the boundary of `A`. -/
  clear : ∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ A, 4 * L < supDist t z
  /-- The entropy of the target. -/
  entropy_target_le : regionEntropy Ω (target A T) ≤ c * (n : ℝ) ^ (1 + η)
  /-- The entropy of the shells in the collar. -/
  entropy_shell_le : ∀ j ≤ L, regionEntropy Ω (target A (ambientDilation T j \ T)) ≤
    c * ((n : ℝ) * (L : ℝ) ^ η + n)

/-- **The first use of the scan**: for collars of width `⌊n^(1-ℓ)⌋` and every exponent `η` with
`2 · 10⁻⁶ < η ≤ e₀`, the entropy of the target is at most `a (1 + c) n^(1 + θ η)`, for all
`n ≥ N(c)`. -/
def RoughScanBound (Ω : EuclideanSpace ℂ (Config X)) (A : Finset ↥Λ) (e₀ ℓ θ a : ℝ) (N : ℝ → ℕ) :
    Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ η : ℝ, (Exponents.boxError : ℝ) < η → η ≤ e₀ → ∀ n : ℕ, N c ≤ n →
    ∀ T : Finset (ℤ × ℤ), ScanInput Ω A T n ⌊(n : ℝ) ^ (1 - ℓ)⌋₊ η c →
      regionEntropy Ω (target A T) ≤ a * (1 + c) * (n : ℝ) ^ (1 + θ * η)

/-- **The second use of the scan**: for collars of width `⌊n^(1-ε)⌋` and the exponent `2 · 10⁻⁶` the
mutual information of the target and of the complement of the collar is at most `K(c) n^(1-ε)`, for
all `n ≥ N(c)`. -/
def SharpScanBound (Ω : EuclideanSpace ℂ (Config X)) (A : Finset ↥Λ) (K : ℝ → ℝ) (N : ℝ → ℕ) :
    Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ n : ℕ, N c ≤ n → ∀ T : Finset (ℤ × ℤ),
    ScanInput Ω A T n (width n) (Exponents.boxError : ℝ) c →
      regionMutualInformation Ω (target A T) (collar A T n)ᶜ ≤
        K c * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))

/-! ### The entropy bounds of the input -/

/-- The entropy of a region is at most the sum of the entropies of the dyadic squares of a covering
of it. -/
theorem regionEntropy_target_le_sum {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (A : Finset ↥Λ) (S : Finset (ℤ × ℤ)) (K : ℕ) :
    regionEntropy Ω (target A S) ≤
      ∑ c ∈ cappedDyadicPartition S K,
        regionEntropy Ω (rectRegion A (latticeDyadicRect c.1 c.2)) := by
  classical
  rw [target]
  have h := Entropy.OrderedSetFunction.union_biUnion_le_sum (regionEntropy Ω)
    (regionEntropy_union_le _ Ω hΩ) ∅
    (fun c : ℕ × (ℤ × ℤ) ↦ rectRegion A (latticeDyadicRect c.1 c.2))
    (cappedDyadicPartition S K) (by intros; simp)
    (pairwiseDisjoint_rectRegion_cappedDyadicPartition A S K)
  simpa only [Finset.empty_union, regionEntropy_empty _ Ω hΩ, zero_add,
    biUnion_rectRegion_cappedDyadicPartition] using h

theorem regionEntropy_target_le_weights {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    {A : Finset ↥Λ} {D₀ : ℕ} {e C : ℝ} (h : SafeBoxBound Ω A D₀ e C) (S : Finset (ℤ × ℤ)) (K : ℕ)
    (hsafe : ∀ c ∈ cappedDyadicPartition S K, IsSafe Λ A D₀ (latticeDyadicRect c.1 c.2)) :
    regionEntropy Ω (target A S) ≤
      C * ∑ c ∈ cappedDyadicPartition S K, ((2 : ℝ) ^ c.1) ^ (1 + e) := by
  refine (regionEntropy_target_le_sum hΩ A S K).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  simpa only [size_latticeDyadicRect, Nat.cast_pow, Nat.cast_ofNat] using h _ (hsafe c hc)

/-- The constant of the coverings by dyadic squares, for exponents at least `2 · 10⁻⁶`. -/
def coverConstant : ℝ := 24 + 64 / ((2 : ℝ) ^ (Exponents.boxError : ℝ) - 1)

theorem boxError_pos : (0 : ℝ) < Exponents.boxError := by norm_num [Exponents.boxError]

theorem coverConstant_ge : 24 ≤ coverConstant := by
  have := sub_pos.2 (Real.one_lt_rpow one_lt_two boxError_pos)
  unfold coverConstant
  linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 64) this.le]

theorem le_coverConstant {e x y : ℝ} (he : (Exponents.boxError : ℝ) ≤ e) (hx : x ≤ 24)
    (hy : y ≤ 64) : x + y / ((2 : ℝ) ^ e - 1) ≤ coverConstant := by
  have h1 := sub_pos.2 (Real.one_lt_rpow one_lt_two boxError_pos)
  have h2 : (2 : ℝ) ^ (Exponents.boxError : ℝ) ≤ (2 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le one_le_two he
  exact add_le_add hx (div_le_div₀ (by norm_num) hy h1 (by linarith))

private theorem scale_le {Ctpl : ℝ} {n s₀ : ℕ} (T : Template Ctpl n s₀) (hC : 1 ≤ Ctpl) :
    s₀ + 1 ≤ n := by
  have hp : (1 : ℝ) ≤ T.pieceCount := by exact_mod_cast T.pieceCount_pos
  have h := (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s₀ + 1)
    (one_le_mul_of_one_le_of_one_le hC hp)).trans T.scale
  exact_mod_cast h

/-- **A template satisfies the input of the scan**, for a state with the bound `C r^(1+e)` for the
rectangles far from the boundary. -/
theorem scanInput_of_template {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {A : Finset ↥Λ}
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {e C : ℝ} (he : (Exponents.boxError : ℝ) ≤ e) (hC : 0 ≤ C)
    (h : SafeBoxBound Ω A D₀ e C) {Ctpl : ℝ} (hCtpl : 24 ≤ Ctpl) {n s₀ L : ℕ}
    (T : Template Ctpl n s₀) (hsep : T.IsSeparated D₀ (boundaryEndpoints Λ A)) (hL1 : 1 ≤ L)
    (hL : L ≤ s₀) (hne : (target A T.points).Nonempty) :
    ScanInput Ω A T.points n L e (C * coverConstant) := by
  have he0 : 0 < e := boxError_pos.trans_le he
  have hsn := scale_le T (by linarith)
  have hs0 : 0 < s₀ := T.s₀_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsnR : (s₀ : ℝ) ≤ n := by exact_mod_cast (by omega : s₀ ≤ n)
  have hc0 : 0 ≤ C * coverConstant := mul_nonneg hC (by linarith [coverConstant_ge])
  refine ⟨hne, ?_, fun x hx y hy ↦ ?_,
    fun r hr hrL ↦ template_layer_card_le T hCtpl r hr (hrL.trans hL), ?_, ?_, ?_⟩
  · refine (template_card_le T (by linarith)).trans ?_
    nlinarith
  · have h1 := T.diameter x hx y hy
    have h2 : ((supDist x y : ℕ) : ℤ) ≤ n := by
      rw [natCast_supDist]
      exact_mod_cast h1
    exact_mod_cast h2
  · intro t ht z hz
    have h1 := hsep t ht z hz
    have h2 : (4 * L : ℝ) ≤ 4 * D₀ * s₀ := by
      exact_mod_cast (by nlinarith : 4 * L ≤ 4 * D₀ * s₀)
    have h3 : ((4 * L : ℕ) : ℤ) < (supDist t z : ℤ) := by
      rw [natCast_supDist]
      exact_mod_cast h2.trans_lt h1
    exact_mod_cast h3
  · have hlo := Nat.pow_log_le_self 2 hs0.ne'
    refine (regionEntropy_target_le_weights hΩ h T.points (Nat.log 2 s₀) fun c hc ↦
      hsep.isSafe_cappedDyadicPartition_core hD₀ _ c.1 c.2 hlo hc).trans ?_
    have h1 := T.sum_rpow_cappedDyadicPartition_core_le hCtpl _ hlo
      (Nat.lt_pow_succ_log_self one_lt_two s₀) e he0
    have h2 := le_coverConstant he (by norm_num : (18 : ℝ) ≤ 24) (by norm_num : (4 : ℝ) ≤ 64)
    calc _ ≤ C * (coverConstant * n * (n : ℝ) ^ e) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC
          have := coverConstant_ge
          gcongr
      _ = _ := by rw [Real.rpow_add hn0, Real.rpow_one]; ring
  · intro j hj
    have hlo := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
    refine (regionEntropy_target_le_weights hΩ h _ (Nat.log 2 L) fun c hc ↦
      hsep.isSafe_cappedDyadicPartition_shell hD₀ j _ c.1 c.2 (hj.trans hL) (hlo.trans hL)
        hc).trans ?_
    have h1 := T.sum_rpow_cappedDyadicPartition_shell_le hCtpl j L _ hj hL hlo
      (Nat.lt_pow_succ_log_self one_lt_two L) e he0
    have h2 := le_coverConstant he (by norm_num : (2 : ℝ) ≤ 24) (by norm_num : (14 : ℝ) ≤ 64)
    calc _ ≤ C * (coverConstant * n * (L : ℝ) ^ e) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC
          gcongr
      _ = C * coverConstant * ((n : ℝ) * (L : ℝ) ^ e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc0

/-- **A rectangle far from the boundary satisfies the input of the scan** at the scale
`n = 24 size Q`, for collars of width at most a quarter of its size. -/
theorem scanInput_of_isSafe {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {A : Finset ↥Λ}
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {e C : ℝ} (he : (Exponents.boxError : ℝ) ≤ e) (hC : 0 ≤ C)
    (h : SafeBoxBound Ω A D₀ e C) {Q : IntRect} (hQ : IsSafe Λ A D₀ Q) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : 4 * L ≤ Q.size) (hne : (rectRegion A Q).Nonempty) :
    ScanInput Ω A Q.toFinset (24 * Q.size) L e (C * coverConstant) := by
  have he0 : 0 < e := boxError_pos.trans_le he
  have hs := Q.one_le_size
  have hs1 : (1 : ℝ) ≤ Q.size := by exact_mod_cast hs
  have hcov := coverConstant_ge
  have hc0 : 0 ≤ C * coverConstant := mul_nonneg hC (by linarith)
  refine ⟨hne, ?_, fun x hx y hy ↦ ?_, fun r hr hrL ↦ ?_, ?_, ?_, ?_⟩
  · have h1 : Q.toFinset.card ≤ Q.size * Q.size := by
      rw [IntRect.toFinset, Finset.card_product, Int.card_Icc, Int.card_Icc]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    nlinarith
  · have hx := IntRect.mem_toFinset.1 hx
    have hy := IntRect.mem_toFinset.1 hy
    simp only [supDist, IntRect.size]
    omega
  · rw [← Q.toFinset_dilate r, ← Q.toFinset_dilate (r - 1)]
    have := card_dilate_sdiff_le Q (d := r) (k := 1) hr
    omega
  · intro t ht z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.1 hv
    have := hQ b hb v (by simpa using hvb) t ht
    nlinarith
  · refine (h Q hQ).trans ?_
    push_cast
    have h1 : (Q.size : ℝ) ^ (1 + e) ≤ (24 * (Q.size : ℝ)) ^ (1 + e) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    exact mul_le_mul (le_mul_of_one_le_right hC (by linarith)) h1 (by positivity) hc0
  · intro j hj
    have hlo := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
    rw [← Q.toFinset_dilate j]
    refine (regionEntropy_target_le_weights hΩ h _ (Nat.log 2 L) fun c hc ↦
      hQ.isSafe_cappedDyadicPartition_shell j L _ c.1 c.2 hj hlo (by nlinarith) hc).trans ?_
    have h1 := Q.sum_rpow_cappedDyadicPartition_shell_le j L _ hj (by omega) hlo
      (Nat.lt_pow_succ_log_self one_lt_two L) e he0
    have h2 := le_coverConstant he le_rfl (le_refl (64 : ℝ))
    push_cast
    calc _ ≤ C * (coverConstant * Q.size * (L : ℝ) ^ e) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC
          gcongr
      _ = C * coverConstant * ((Q.size : ℝ) * (L : ℝ) ^ e) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          have : 0 ≤ (Q.size : ℝ) * (L : ℝ) ^ e := by positivity
          nlinarith

/-! ### The bootstrap -/

/-- The scale above which a collar of width `(24 r)^(1-ℓ)` is thinner than `r / 4`. -/
def thinScale (ℓ : ℝ) : ℕ := ⌈(96 : ℝ) ^ (1 / ℓ)⌉₊

theorem four_mul_floor_le {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : thinScale ℓ ≤ r) : 4 * ⌊((24 * r : ℕ) : ℝ) ^ (1 - ℓ)⌋₊ ≤ r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have h1 : (96 : ℝ) ≤ (r : ℝ) ^ ℓ := by
    calc (96 : ℝ) = ((96 : ℝ) ^ (1 / ℓ)) ^ ℓ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hℓ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.ceil_le.1 hr) hℓ.le
  have h2 : ((24 * r : ℕ) : ℝ) ^ (1 - ℓ) ≤ 24 * (r : ℝ) ^ (1 - ℓ) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) hr0.le]
    gcongr
    calc (24 : ℝ) ^ (1 - ℓ) ≤ 24 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 24 := Real.rpow_one _
  have h3 : (r : ℝ) ^ (1 - ℓ) * (r : ℝ) ^ ℓ = r := by
    rw [← Real.rpow_add hr0, sub_add_cancel, Real.rpow_one]
  have h4 : 0 < (r : ℝ) ^ (1 - ℓ) := by positivity
  have h5 := Nat.floor_le (by positivity : 0 ≤ ((24 * r : ℕ) : ℝ) ^ (1 - ℓ))
  have h6 : (4 : ℝ) * ⌊((24 * r : ℕ) : ℝ) ^ (1 - ℓ)⌋₊ ≤ r := by nlinarith
  exact_mod_cast h6

/-- **The bootstrap.** For all constants there is `C` such that a unit vector with site entropies at
most `s`, with the bound `C₀ r^(1+e₀)` for the rectangles far from the boundary of `A` and with the
first use of the scan satisfies the bound `C r^(1 + 2 · 10⁻⁶)` for these rectangles. The constant
does not depend on `Λ`, on `A`, on `Ω` or on the dimensions. -/
theorem exists_safeBoxBound {s C₀ e₀ ℓ θ a : ℝ} (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (he₀ : 0 < e₀)
    (he₀1 : e₀ < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 0 ≤ a)
    (N : ℝ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (ℤ × ℤ)) (X : ↥Λ → Type*) [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] (Ω : EuclideanSpace ℂ (Config X)), ‖Ω‖ = 1 →
      (∀ x, regionEntropy Ω {x} ≤ s) → ∀ (A : Finset ↥Λ) (D₀ : ℕ), 1 ≤ D₀ →
        SafeBoxBound Ω A D₀ e₀ C₀ → RoughScanBound Ω A e₀ ℓ θ a N →
          SafeBoxBound Ω A D₀ (Exponents.boxError : ℝ) C := by
  have hcov := coverConstant_ge
  obtain ⟨C, hC, key⟩ := BootstrapScales.exists_le_rpow_of_round boxError_pos he₀ hθ hθ1 hs
    (by positivity : 0 ≤ a * coverConstant * 24 ^ 2) hC₀
    (fun c ↦ max (N (c * coverConstant)) (thinScale ℓ))
  refine ⟨C, hC, fun Λ X _ _ Ω hΩ hsite A D₀ hD₀ hinit hscan ↦ ?_⟩
  -- the largest entropy of a rectangle of size `r`
  let P (r : ℕ) := {Q : IntRect // IsSafe Λ A D₀ Q ∧ Q.size = r}
  let E (r : ℕ) : ℝ := ⨆ Q : P r, regionEntropy Ω (rectRegion A Q.val)
  have hvol (Q : IntRect) : regionEntropy Ω (rectRegion A Q) ≤ s * (Q.size : ℝ) ^ 2 := by
    have h1 : (rectRegion A Q).card ≤ Q.size * Q.size := by
      refine le_trans (Finset.card_le_card_of_injOn Subtype.val (t := Q.toFinset)
        (fun x hx ↦ (mem_rectRegion.1 hx).2) Subtype.val_injective.injOn) ?_
      rw [IntRect.toFinset, Finset.card_product, Int.card_Icc, Int.card_Icc]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have h2 : ((rectRegion A Q).card : ℝ) ≤ (Q.size : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast h1
    refine (regionEntropy_le_card_mul hΩ hsite _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h2 hs
  have hbdd (r : ℕ) : BddAbove (Set.range fun Q : P r ↦ regionEntropy Ω (rectRegion A Q.val)) :=
    ⟨s * (r : ℝ) ^ 2, by rintro _ ⟨⟨Q, -, hr⟩, rfl⟩; simpa only [hr] using hvol Q⟩
  have hle (Q : IntRect) (hQ : IsSafe Λ A D₀ Q) : regionEntropy Ω (rectRegion A Q) ≤ E Q.size :=
    le_ciSup (hbdd Q.size) ⟨Q, hQ, rfl⟩
  have hE (r : ℕ) {b : ℝ} (hb : 0 ≤ b)
      (h : ∀ Q, IsSafe Λ A D₀ Q → Q.size = r → regionEntropy Ω (rectRegion A Q) ≤ b) : E r ≤ b :=
    Real.iSup_le (fun ⟨Q, hQ, hr⟩ ↦ h Q hQ hr) hb
  have hfin := key E (fun r _ ↦ hE r (by positivity) fun Q _ hr ↦ by simpa only [hr] using hvol Q)
    (fun r _ ↦ hE r (by positivity) fun Q hQ hr ↦ by simpa only [hr] using hinit Q hQ) ?_
  · exact fun Q hQ ↦ (hle Q hQ).trans (hfin _ Q.one_le_size)
  intro c hc η hη hηe hround r hr hN
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hbox : SafeBoxBound Ω A D₀ η c := fun Q hQ ↦ (hle Q hQ).trans (hround _ Q.one_le_size)
  refine hE r (by positivity) fun Q hQ hQr ↦ ?_
  rcases (rectRegion A Q).eq_empty_or_nonempty with h0 | hne
  · rw [h0, regionEntropy_empty _ Ω hΩ]
    positivity
  have h24 : (1 : ℝ) ≤ ((24 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 24 * r)
  have hL1 : 1 ≤ ⌊((24 * r : ℕ) : ℝ) ^ (1 - ℓ)⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow h24 (by linarith))
  have hin := scanInput_of_isSafe hΩ hD₀ hη.le hc hbox hQ hL1
    (by rw [hQr]; exact four_mul_floor_le hℓ hℓ1 hr ((le_max_right _ _).trans hN)) hne
  rw [hQr] at hin
  have h1 := hscan (c * coverConstant) (by positivity) η hη hηe (24 * r)
    (((le_max_left _ _).trans hN).trans (by omega)) Q.toFinset hin
  have hη0 : 0 < η := boxError_pos.trans hη
  have h2 : ((24 * r : ℕ) : ℝ) ^ (1 + θ * η) ≤ 24 ^ 2 * (r : ℝ) ^ (1 + θ * η) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    calc (24 : ℝ) ^ (1 + θ * η) ≤ 24 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = 24 ^ 2 := by norm_num
  calc _ ≤ a * (1 + c * coverConstant) * ((24 * r : ℕ) : ℝ) ^ (1 + θ * η) := h1
    _ ≤ a * (coverConstant * (1 + c)) * (24 ^ 2 * (r : ℝ) ^ (1 + θ * η)) := by
        gcongr
        nlinarith
    _ = _ := by ring

/-! ### The collar bound and the area law -/

/-- **The collar bound from a bound of the entropy of rectangles and the second use of the scan**,
for a unit vector, without a Hamiltonian. -/
theorem collarBound_of_sharpScanBound {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    {A : Finset ↥Λ} {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {Ctpl C : ℝ} (hCtpl : 24 ≤ Ctpl) (hC : 0 ≤ C)
    (hbox : SafeBoxBound Ω A D₀ (Exponents.boxError : ℝ) C) {K : ℝ → ℝ} {N : ℝ → ℕ}
    (hscan : SharpScanBound Ω A K N) :
    CollarBound Ω A D₀ Ctpl (K (C * coverConstant)) (N (C * coverConstant)) := by
  intro n s₀ hn T hsep hL hne _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := scale_le T (by linarith); omega : 1 ≤ n)
  have hL1 : 1 ≤ width n := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hn1
      (by norm_num [Exponents.amplificationEpsilon] :
        0 ≤ 1 - (Exponents.amplificationEpsilon : ℝ)))
  exact hscan _ (mul_nonneg hC (by linarith [coverConstant_ge])) n hn T.points
    (scanInput_of_template hΩ hD₀ le_rfl hC hbox hCtpl T hsep hL1 hL hne)

/-- **The area law from the initial bound, the two uses of the scan and the amplification.** For all
constants there is `C ≥ 0` with the following property. Let `Λ` be a finite region of the plane with
a connected graph, with arbitrary finite-dimensional spaces at its sites, and `Ω` a unit vector with
site entropies at most `s`. Let `A` be a set of sites such that `Ω` satisfies the bound
`C₀ r^(1+e₀)` for the rectangles far from the boundary of `A`, the two bounds of the scan, and the
amplification bound for every input constant. Then `S(A) ≤ C |∂A|`. The constant does not depend on
`Λ`, on `A`, on `Ω` or on the dimensions. The four bounds are hypotheses. -/
theorem exists_regionEntropy_le_of_scan {s C₀ e₀ ℓ θ a : ℝ} (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (he₀ : 0 < e₀) (he₀1 : e₀ < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) (hθ : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 ≤ a) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (N : ℝ → ℕ) (K : ℝ → ℝ) (N' : ℝ → ℕ) (C₂ : ℝ → ℝ)
    (N₂ : ℝ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (ℤ × ℤ)), (planeDomainGraph Λ).Preconnected →
      ∀ (X : ↥Λ → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        (Ω : EuclideanSpace ℂ (Config X)), ‖Ω‖ = 1 → (∀ x, regionEntropy Ω {x} ≤ s) →
      ∀ A : Finset ↥Λ, SafeBoxBound Ω A D₀ e₀ C₀ → RoughScanBound Ω A e₀ ℓ θ a N →
        SharpScanBound Ω A K N' → (∀ C₁, Amplification Ω A C₁ (C₂ C₁) (N₂ C₁)) →
        regionEntropy Ω A ≤ C * (edgeBoundary (planeDomainGraph Λ) A).card := by
  obtain ⟨Cb, hCb, hboot⟩ := exists_safeBoxBound hs hC₀ he₀ he₀1 hℓ hℓ1 hθ hθ1 ha N
  set c := Cb * coverConstant
  obtain ⟨C, hC, harea⟩ := exists_regionEntropy_le hs (D₀ := D₀) (Ctpl := 24)
    (by exact_mod_cast hD₀) le_rfl (K c) (C₂ (K c)) (N' c) (N₂ (K c))
  exact ⟨C, hC, fun Λ hΛ X _ _ Ω hΩ hsite A h0 h1 h2 h3 ↦ harea Λ hΛ X Ω hΩ hsite A
    (collarBound_of_sharpScanBound hΩ hD₀ le_rfl hCb (hboot Λ X Ω hΩ hsite A D₀ hD₀ h0 h1) h2)
    (h3 _)⟩

/-! ### Gapped spin systems -/

open Scan Scan.CollarScan in
/-- The sites of `A` of depth between `1` and `j` are those of the shell `T_j ∖ T`. -/
theorem positiveDepthPrefix_ambientDepth {T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (A : Finset ↥Λ) (j : ℕ) :
    positiveDepthPrefix A (fun x ↦ ambientDepth T hT x.val) (j : ℤ) =
      target A (ambientDilation T j \ T) := by
  rw [positiveDepthPrefix_eq_filter_ambientDilation, Int.toNat_natCast, target]

section Spins

open Scan Scan.CollarScan SpectralFilter
open scoped Matrix.Norms.L2Operator

/-- The scanner of the collar of an arbitrary set of points, with the scales of `F`. -/
private def scanner {T : Finset (ℤ × ℤ)} (hT : T.Nonempty) (A : Finset ↥Λ) (R n : ℕ)
    (F : ScannerExponents) (Cr C₁ : ℝ) : CollarScan ↥Λ (AdmissibleSupport Λ R) where
  graph := planeDomainGraph Λ
  A := A
  depth := fun x ↦ ambientDepth T hT x.val
  anchor := fun i ↦ i.property.1.choose
  n := n
  m := F.m n
  K := F.K n
  D := F.D n
  r₀ := roundedLogRadius Cr n
  C₁ := C₁

private theorem nonempty_of_target {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)}
    (h : (target A T).Nonempty) : T.Nonempty :=
  let ⟨x, hx⟩ := h
  ⟨x.val, (Finset.mem_filter.1 hx).2⟩

private theorem clear_of_scales {L r₀ D m K : ℕ} (h1 : 2 * r₀ ≤ D) (h2 : 4 * D ≤ m) (h3 : 1 ≤ K)
    (h4 : 8 * K * m ≤ L) : 2 * L + 10 * r₀ ≤ 4 * L := by
  have : 8 * m ≤ 8 * K * m := Nat.mul_le_mul_right m (by omega)
  omega

/-- The hypotheses are satisfied by the ground states of gapped spin systems: the round of the
bootstrap in TNLean gives `LGT.AreaLawInterface.RoughScanBound`, with constants that depend on `q`,
`R`, `J`, `Δ` and `e₀`. -/
theorem exists_roughScanBound {q : ℕ} (hq : 1 ≤ q) (R : ℕ) {J Δ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀1 : e₀ < 1) :
    ∃ (a : ℝ) (N : ℝ → ℕ), 0 ≤ a ∧ ∀ (Λ : Finset (ℤ × ℤ)) (H : PlaneInteraction Λ q R),
      (∀ Y, (H.term Y).IsHermitian) → (∀ Y, ‖H.term Y‖ ≤ J) → ∀ (E₀ : ℝ)
      (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped H.hamiltonian E₀ Δ →
      groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ A : Finset ↥Λ,
        RoughScanBound (X := fun _ ↦ Fin q) Ω A e₀ (BootstrapParameters.ell e₀)
          (1 - BootstrapParameters.ell e₀) a N := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ct, Cent, eent, Cen, een, hct, htr⟩ := exists_finiteFamilyTransportBound
  have he₀0 : 0 < e₀ := boxError_pos.trans he₀
  set F := BootstrapParameters.scannerExponents e₀ he₀0 he₀1
  set μ := collarMultiplicity R
  have hμ : 0 < μ := by simp only [μ, collarMultiplicity]; positivity
  set Ctr := ManyBody.latticeTruncationRadiusConstant R J Δ (9 + 1) with hCtr
  have hCtr0 : 0 < Ctr := ManyBody.latticeTruncationRadiusConstant_pos R hΔ (by norm_num)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hl2 := Real.log_nonneg one_le_two
  refine ⟨(30 + 12 * Real.log q) * (5 + Real.log 2 / 4), fun c ↦
    max (F.roundedAdmissibilityThreshold Ctr) (sourceBootstrapEntropyThreshold q R he₀0 he₀1 Ctr ct
      Cent eent Cen een (Δ / positiveNormalization 1 (Δ / 2) J) (3 * μ) 9 c μ), by positivity, ?_⟩
  intro Λ H hH hHJ E₀ Ω hΩ hgap hspan A c hc η hη hηe n hn T hin
  let : LinearOrder (AdmissibleSupport Λ R) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨h1, -, h2, h3, h4⟩ :=
    F.rounded_admissibility_of_threshold_le hCtr0.le ((le_max_left _ _).trans hn)
  have hT := nonempty_of_target hin.nonempty
  have hanchor : ∀ i : AdmissibleSupport Λ R, i.property.1.choose ∈ i.val :=
    fun i ↦ i.property.1.choose_spec
  have key := sourceBootstrap_entropy_improvement_explicit hq R hJ hΔ (C_T := 9) (by norm_num)
    (C₁ := 3 * μ) (by positivity) μ le_rfl he₀ he₀1 hct htr hCtr c hc η hη hηe Λ T hT H hH hHJ
    (scanner hT A R n F Ctr (3 * μ)) E₀ Ω hΩ hgap hspan rfl hanchor ((le_max_right _ _).trans hn)
    rfl rfl rfl rfl rfl (by exact_mod_cast hin.card_le) rfl hin.layer_card_le
    (fun x ↦ card_anchor_fiber_le _ hanchor x)
    (fun t ht z hz ↦ by
      have h5 := hin.clear t ht z hz
      have h6 := clear_of_scales h1 h2 (by omega) h4
      exact_mod_cast h6.trans_lt h5)
    hin.entropy_target_le (fun j hj ↦ by
      have h5 := hin.entropy_shell_le j hj
      rw [← positiveDepthPrefix_ambientDepth hT] at h5
      exact h5)
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold bootstrapRestoredBudgetCoefficient bootstrapRestoredBudgetBaseCoefficient
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg hc hlq]

/-- The hypotheses are satisfied by the ground states of gapped spin systems: the final information
bound of TNLean gives `LGT.AreaLawInterface.SharpScanBound`, with constants that depend on `q`, `R`,
`J` and `Δ`. -/
theorem exists_sharpScanBound {q : ℕ} (hq : 1 ≤ q) (R : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ (K : ℝ → ℝ) (N : ℝ → ℕ), ∀ (Λ : Finset (ℤ × ℤ)) (H : PlaneInteraction Λ q R),
      (∀ Y, (H.term Y).IsHermitian) → (∀ Y, ‖H.term Y‖ ≤ J) → ∀ (E₀ : ℝ)
      (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped H.hamiltonian E₀ Δ →
      groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ A : Finset ↥Λ,
        SharpScanBound (X := fun _ ↦ Fin q) Ω A K N := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ct, Cent, eent, Cen, een, hct, htr⟩ := exists_finiteFamilyTransportBound
  set μ := collarMultiplicity R
  have hμ : 0 < μ := by simp only [μ, collarMultiplicity]; positivity
  set Ctr := ManyBody.latticeTruncationRadiusConstant R J Δ (9 + 1) with hCtr
  have hCtr0 : 0 < Ctr := ManyBody.latticeTruncationRadiusConstant_pos R hΔ (by norm_num)
  refine ⟨fun c ↦ sourceFinalInformationConstant q (Δ / positiveNormalization 1 (Δ / 2) J) 9 c / 2,
    fun c ↦ max (finalScannerAdmissibilityThreshold Ctr) (sourceRoundedInformationThreshold q R
      (Δ / positiveNormalization 1 (Δ / 2) J) 9 (3 * μ) μ 1 c Ctr ct Cent eent Cen een), ?_⟩
  intro Λ H hH hHJ E₀ Ω hΩ hgap hspan A c hc n hn T hin
  let : LinearOrder (AdmissibleSupport Λ R) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨h1, -, h2, h3, h4⟩ :=
    finalScanner_admissibility_of_threshold_le hCtr0.le ((le_max_left _ _).trans hn)
  have hT := nonempty_of_target hin.nonempty
  have hanchor : ∀ i : AdmissibleSupport Λ R, i.property.1.choose ∈ i.val :=
    fun i ↦ i.property.1.choose_spec
  have hell : (Exponents.scannerEll : ℝ) = Exponents.amplificationEpsilon := by
    norm_num [Exponents.scannerEll, Exponents.amplificationEpsilon]
  have hw : ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ = width n := by rw [hell, width]
  have key := (sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit hq R hJ hΔ
    (C_T := 9) (by norm_num) (C₁ := 3 * μ) (by positivity) μ le_rfl 1
    (by norm_num [Exponents.scannerNu]) hct htr hCtr c hc Λ T hT H hH hHJ
    (finalTemplateScanner hT A R n Ctr (3 * μ)) E₀ Ω hΩ hgap hspan rfl hanchor
    ((le_max_right _ _).trans hn) rfl rfl rfl rfl rfl (by exact_mod_cast hin.card_le) rfl
    (fun r hr hrL ↦ hin.layer_card_le r hr (hrL.trans hw.le))
    (fun x ↦ card_anchor_fiber_le _ hanchor x)
    (fun t ht z hz ↦ by
      have h5 := hin.clear t ht z hz
      rw [← hw] at h5
      have h6 := clear_of_scales h1 h2 h3 h4
      exact_mod_cast h6.trans_lt h5)
    hin.entropy_target_le (fun j hj ↦ by
      have h5 := hin.entropy_shell_le j (hj.trans hw.le)
      rw [← positiveDepthPrefix_ambientDepth hT, ← hw] at h5
      exact h5)).2
  rw [finalTemplateScanner_truncationSet] at key
  change 2 * regionMutualInformation Ω (target A T)
    (target A (ambientDilation T ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊))ᶜ ≤
      _ * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) at key
  rw [hw] at key
  change regionMutualInformation Ω (target A T) (target A (ambientDilation T (width n)))ᶜ ≤ _
  linarith

end Spins

end AreaLawInterface

end LGT
