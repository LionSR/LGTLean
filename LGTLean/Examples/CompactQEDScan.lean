/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDAmplification
import LGTLean.Examples.CompactQEDStrongCouplingGap
import LGTLean.States.ScanTail

/-!
# The strict area law for compact QED without a cutoff, given the gap

**For every coupling `g ≠ 0` and every `Δ > 0` there is `C` such that `S(A) ≤ C |∂A|`** for every
`L`, every ground state `Ω` of compact QED on the `L × L` square lattice, on all integer fluxes,
with a gap `Δ` among the states without static charges, and every set `A` of vertices with their
outgoing links (`LGT.CompactQED.exists_fluxEntropy_le_edgeBoundary`). `C` depends on `g` and `Δ`
only.

**The gap is a hypothesis.** It is proved at strong coupling, for `40 e ≤ g⁴` with `e = exp 1`
(`LGT.CompactQED.exists_isGappedGroundStateOn_square`), and there the area law holds without a
hypothesis (`LGT.CompactQED.exists_fluxEntropy_le_edgeBoundary_of_strong`). For the other couplings
nothing is proved about the gap here. The theorem is about two space dimensions and the gauge group
`U(1)`, and not about a continuum limit.

*Proof.* The reduction `LGT.CompactQED.exists_fluxEntropy_le_of_scanBounds` leaves the two bounds of
the scan. Let `T` be a region at the scale `n` and `c` a vertex in `T`.

* For `n < (L + 1)²` the ground state of the Hamiltonian with the fluxes cut off at
  `⌈log (2 n + d(e, c))⌉` has the same entropies as `Ω` near `T`, up to `1/n`. It has positive
  constraints with a gap that does not depend on `n`. Truncated near the collar they have a ground
  state `Ψ₀`, with energy at most `n^(-2000)`. All its data near the collar (the radius of the
  terms, their number at a vertex, the logarithm of the number of states of a vertex) are at most
  powers of `log n` (`LGT.CompactQED.exists_scan_vector`). The two uses of the scan apply to `Ψ₀`
  (`LGTLean.States.ScanBounds`), and their conclusions are transferred to `Ω`.
* For `n ≥ (L + 1)²` the collar is as wide as the lattice. Then `A` is the whole lattice, the
  complement of the target is a shell, and the mutual information with the complement of the collar
  is zero.

## Main results

* `LGT.CompactQED.exists_roughScanBound`, `LGT.CompactQED.exists_sharpScanBound` — the two bounds of
  the scan.
* `LGT.CompactQED.exists_fluxEntropy_le_edgeBoundary` — **the area law, given the gap**.
* `LGT.CompactQED.exists_fluxEntropy_le_edgeBoundary_of_strong` — **the area law at strong
  coupling**, without a hypothesis.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, as formalized
  in TNLean. The manuscript was not consulted for this file. Its theorem is for spins with a fixed
  number of states and terms of bounded norm; the present Hamiltonian has neither.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.PlanarLinks LGT.AreaLawInterface LGT.StrongCoupling
open LGT.BootstrapScales LGT.ProductTerms
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp Topology ComplexOrder MatrixOrder

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ}

/-! ### Heights and distances at the scale `2 n` -/

/-- For the scales `n < (L + 1)²` and a vertex `u`, the heights at the scale `2 n` about `u` are at
most `sufficientHeight L`. -/
theorem logHeight_two_mul_le_sufficientHeight {n : ℕ} (hn1 : 1 ≤ n) (hn : n < (L + 1) ^ 2)
    (u : ↥(rectangularDomain L L)) (e : Link L) :
    logHeight (2 * n) u.val e ≤ sufficientHeight L := by
  obtain ⟨v, b⟩ := e
  obtain ⟨x, rfl⟩ := (rectangleSiteEquiv L L).symm.surjective v
  rw [logHeight_symm, sufficientHeight]
  refine Nat.ceil_mono (Real.log_le_log ?_ ?_)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast
    positivity
  · have h1 : supDist x.val u.val ≤ L := supDist_le_of_mem
    have h2 : 2 * n + supDist x.val u.val ≤ 2 * (L + 1) ^ 2 + L := by omega
    exact_mod_cast h2

/-- A site of the collar of `T` of width `L' ≤ n` is within distance `2 n` of every point of `T`. -/
theorem supDist_le_of_mem_dilation {T : Finset (ℤ × ℤ)} {n L' : ℕ}
    (hdiam : ∀ x ∈ T, ∀ y ∈ T, supDist x y ≤ n) (hL' : L' ≤ n) {c : ℤ × ℤ} (hc : c ∈ T)
    {x : ℤ × ℤ} (hx : x ∈ ambientDilation T L') : supDist x c ≤ 2 * n := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := mem_ambientDilation_iff.1 hx
  have h5 := supDist_triangle x t c
  have h6 := hdiam t ht c hc
  have h7 : supDist x t ≤ L' := by
    simp only [supDist]
    omega
  omega

/-- The number of vertices within distance `m` of a point. -/
theorem card_le_of_supDist_le {S : Finset ↥(rectangularDomain L L)} {c : ℤ × ℤ} {m : ℕ}
    (hS : ∀ x ∈ S, supDist x.val c ≤ m) : S.card ≤ (2 * m + 1) ^ 2 := by
  have h1 : S.card ≤ (Finset.Icc (c.1 - m) (c.1 + m) ×ˢ Finset.Icc (c.2 - m) (c.2 + m)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx ↦ ?_) Subtype.val_injective.injOn
    have := hS x hx
    simp only [supDist] at this
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

/-! ### The data at the scale `n` -/

/-- Three functions bounded by powers of `log n` have a common bound. -/
theorem exists_common_polyLog {f₁ f₂ f₃ : ℕ → ℝ} (h₁ : PolyLog atTop (fun n : ℕ ↦ n) f₁)
    (h₂ : PolyLog atTop (fun n : ℕ ↦ n) f₂) (h₃ : PolyLog atTop (fun n : ℕ ↦ n) f₃) :
    ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, f₁ n ≤ B * Real.log n ^ b ∧
      f₂ n ≤ B * Real.log n ^ b ∧ f₃ n ≤ B * Real.log n ^ b := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  obtain ⟨B, b, hB, h⟩ := (h₁.abs.add hN h₂.abs).add hN h₃.abs
  refine ⟨B, b, hB, h.mono fun n hn ↦ ?_⟩
  have h4 := (le_abs_self _).trans hn
  have := abs_nonneg (f₁ n)
  have := abs_nonneg (f₂ n)
  have := abs_nonneg (f₃ n)
  have := le_abs_self (f₁ n)
  have := le_abs_self (f₂ n)
  have := le_abs_self (f₃ n)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem polyLog_log_two_mul : PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ Real.log ((2 * n : ℕ) : ℝ) := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  have hlog : PolyLog atTop (fun n : ℕ ↦ n) fun n : ℕ ↦ Real.log n :=
    ⟨1, 1, zero_le_one, Eventually.of_forall fun n ↦ by
      rw [abs_of_nonneg (Real.log_natCast_nonneg n)]; simp⟩
  refine ((PolyLog.const hN (Real.log 2)).add hN hlog).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul two_ne_zero hn0]

theorem polyLog_ceil {f : ℕ → ℝ} (hf : PolyLog atTop (fun n : ℕ ↦ n) f) (hf0 : ∀ n, 0 ≤ f n) :
    PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ ((⌈f n⌉₊ : ℕ) : ℝ) := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  refine (hf.add hN (.const hN 1)).mono (Eventually.of_forall fun n ↦ ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith [hf0 n])]
  exact (Nat.ceil_lt_add_one (hf0 n)).le

/-- **Two close vectors**: the entropies of a region, and the mutual informations of the region and
of any other one, differ by at most `8 y^(1/4) (1 + D)` if the trace distance is at most `√y` and
the logarithm of the dimension of the region is at most `D`. -/
theorem abs_sub_le_of_traceDistance {V : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
    {Ψ Ψ₀ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΨ : ‖Ψ‖ = 1) (hΨ₀ : ‖Ψ₀‖ = 1) {y D : ℝ}
    (hy : 0 ≤ y) (htr : traceDistance (vecMulVec (WithLp.ofLp Ψ₀) (star (WithLp.ofLp Ψ₀)))
      (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤ √y) (Z : Finset V)
    (hD : ∑ v ∈ Z, Real.log (q v) ≤ D) :
    |regionEntropy (X := fun v ↦ Fin (q v)) Ψ₀ Z - regionEntropy (X := fun v ↦ Fin (q v)) Ψ Z| ≤
        8 * y ^ (1 / 4 : ℝ) * (1 + D) ∧
      ∀ J, Disjoint Z J → |regionMutualInformation (β := fun v ↦ Fin (q v)) Ψ₀ Z J -
        regionMutualInformation (β := fun v ↦ Fin (q v)) Ψ Z J| ≤
          8 * y ^ (1 / 4 : ℝ) * (1 + D) := by
  have hq : ∀ v, NeZero (q v) := neZero_of_norm_eq_one hΨ
  have hcard : Real.log (Real.exp 1 * Fintype.card (RegionConfig (fun v ↦ Fin (q v)) Z)) ≤
      1 + D := by
    have h1 : (Fintype.card (RegionConfig (fun v ↦ Fin (q v)) Z) : ℝ) = ∏ v ∈ Z, (q v : ℝ) := by
      simp only [RegionConfig, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
      exact Finset.prod_coe_sort Z fun v ↦ (q v : ℝ)
    have h2 : ∀ v ∈ Z, (q v : ℝ) ≠ 0 := fun v _ ↦ Nat.cast_ne_zero.2 (NeZero.ne (q v))
    rw [h1, Real.log_mul (Real.exp_pos 1).ne' (Finset.prod_ne_zero_iff.2 h2), Real.log_exp,
      Real.log_prod h2]
    linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * Fintype.card (RegionConfig (fun v ↦ Fin (q v)) Z)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
      (Nat.one_le_cast.2 Fintype.card_pos))
  have hroot : √(traceDistance (vecMulVec (WithLp.ofLp Ψ₀) (star (WithLp.ofLp Ψ₀)))
      (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))) ≤ y ^ (1 / 4 : ℝ) := by
    refine (Real.sqrt_le_sqrt htr).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy]
    norm_num
  have hy4 : 0 ≤ y ^ (1 / 4 : ℝ) := by positivity
  have hfin := mul_le_mul hroot hcard hlog hy4
  refine ⟨?_, fun J hJ ↦ ?_⟩
  · refine (abs_regionEntropy_sub_le_sqrt_traceDistance (fun v ↦ Fin (q v)) Ψ₀ Ψ hΨ₀ hΨ Z).trans ?_
    have h3 := mul_nonneg (Real.sqrt_nonneg (traceDistance
      (vecMulVec (WithLp.ofLp Ψ₀) (star (WithLp.ofLp Ψ₀)))
        (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))))) hlog
    rw [mul_assoc, mul_assoc]
    linarith
  · refine (abs_regionMutualInformation_sub_le_of_traceDistance (fun v ↦ Fin (q v)) hΨ₀ hΨ
      hJ).trans ?_
    rw [mul_assoc, mul_assoc]
    linarith

/-- **The vector of the scan at the scale `n`.** For every coupling `g ≠ 0` and every `Δ > 0` there
are `γ > 0`, `B₀`, `b` and `N` with the following property. Let `Ω` be a normalized ground state of
the untruncated Hamiltonian on the `L × L` square lattice, for any `L`, among the states without
static charges, with a gap `Δ` among these states, and let `N ≤ n < (L + 1)²`. Let `A` be a set of
vertices and `T` a set of points of diameter at most `n` that contains a vertex of `A`, with a
collar of width `L' ≤ n` as in the input of the scan. Then there is a unit vector `Ψ₀`, on vertices
with finitely many states, such that

* `Ψ₀` has terms as in the scan (`LGT.AreaLawInterface.ScanTerms`), with a gap `γ` and with data
  that are at most `B₀ (log n)^b`;
* the entropies of the regions in the collar for `Ψ₀` and for the normalized restriction of `Ω` to
  `|l_e| ≤ M_e` differ by at most one, and so do the mutual informations of the target and of any
  other region, for all heights `M` of at least `sufficientHeight L` with a weight of at most `1/4`
  outside.

`Ψ₀` is the ground state of the truncated constraints of the Hamiltonian with the fluxes cut off at
`⌈log (2 n + d(e, c))⌉`, `c` a vertex in `T`. **The gap `Δ` is a hypothesis.** -/
theorem exists_scan_vector {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (γ B₀ : ℝ) (b N : ℕ), 0 < γ ∧ 0 ≤ B₀ ∧
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ n : ℕ, N ≤ n → n < (L + 1) ^ 2 →
      ∀ (A : Finset ↥(rectangularDomain L L)) (T : Finset (ℤ × ℤ)) (L' : ℕ),
        (target A T).Nonempty → (∀ x ∈ T, ∀ y ∈ T, supDist x y ≤ n) → 1 ≤ L' → L' ≤ n →
        (∀ r, 1 ≤ r → r ≤ L' → (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ n) →
        (∀ t ∈ T, ∀ z ∈ boundaryEndpoints (rectangularDomain L L) A, 4 * L' < supDist t z) →
      ∃ (q : ↥(rectangularDomain L L) → ℕ) (Ψ₀ : EuclideanSpace ℂ (∀ v, Fin (q v))),
        ‖Ψ₀‖ = 1 ∧ Nonempty (ScanTerms Ψ₀ A T n L' γ B₀ b) ∧
        ∀ M : Link L → ℕ, (∀ e, sufficientHeight L ≤ M e) →
          (∀ Z ⊆ target A (ambientDilation T L'),
            |regionEntropy (vertexVector M (heightState Ω M)) Z -
              regionEntropy (X := fun v ↦ Fin (q v)) Ψ₀ Z| ≤ 1) ∧
          ∀ J, Disjoint (target A T) J →
            |regionMutualInformation (vertexVector M (heightState Ω M)) (target A T) J -
              regionMutualInformation (β := fun v ↦ Fin (q v)) Ψ₀ (target A T) J| ≤ 1 := by
  classical
  obtain ⟨lam, k, hlam, HT⟩ := exists_abs_regionEntropy_logHeight_sub_le hg hΔ
  obtain ⟨n₀, HT⟩ := HT 1
  have hg2 : 0 < (g ^ 2)⁻¹ := by positivity
  set J₀ := (g ^ 2)⁻¹ + 2 * lam with hJ
  have hJ0 : 0 < J₀ := by positivity
  have hΔ2 : 0 < Δ / 2 := half_pos hΔ
  -- the constants of the constraints
  set G := Δ / 2 / SpectralFilter.positiveNormalization 1 (Δ / 2 / 2) J₀
  have hG : 0 < G := div_pos hΔ2 (SpectralFilter.positiveNormalization_pos _ _ _)
  set C := SpectralFilter.positiveConstraintLocalityConst 1 (Δ / 2) J₀
    (localizationPrefactor 2 2 2) (1 / 2)
  have hC : 0 ≤ C := SpectralFilter.positiveConstraintLocalityConst_nonneg _ _ _ _ _
  set c₁ := SpectralFilter.positiveConstraintLocalityRate 1 (Δ / 2)
    (localizationVelocity 2 4 (6 * J₀)) (1 / 2)
  have hc₁ : 0 < c₁ := SpectralFilter.positiveConstraintLocalityRate_pos le_rfl hΔ2
    (localizationVelocity_pos _ _ _) one_half_pos
  set B := g ^ 2 * (1 + 1) ^ 2 / J₀ + 2 + 6 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ g ^ 2 * (1 + 1) ^ 2 / J₀ := by positivity
    linarith
  obtain ⟨C₁, hC₁, HTr⟩ := exists_truncation.{0, 0, 0} hC hc₁ hG (Kb := 2) zero_le_two
    (by positivity : 0 ≤ 9 * B)
  -- the data at the scale `n`
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  let r : ℕ → ℕ := fun n ↦ ⌈C₁ * Real.log (((2 * n : ℕ) : ℝ) ^ 2) ^ 2⌉₊
  let μ : ℕ → ℝ := fun n ↦ B * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 2 * ((r n : ℝ) + 1) ^ 2
  let d : ℕ → ℝ := fun n ↦ 4 * (3 + Real.log ((2 * n : ℕ) : ℝ))
  have hr : PolyLog atTop (fun n : ℕ ↦ n) fun n ↦ (r n : ℝ) := by
    refine polyLog_ceil ((PolyLog.const hN (C₁ * 4)).mul (polyLog_log_two_mul.pow hN 2) |>.mono
      (Eventually.of_forall fun n ↦ le_of_eq ?_)) fun n ↦ by positivity
    rw [Real.log_pow]
    congr 1
    push_cast
    ring
  have hμ : PolyLog atTop (fun n : ℕ ↦ n) μ :=
    ((PolyLog.const hN B).mul (((PolyLog.const hN 1).add hN polyLog_log_two_mul).pow hN 2)).mul
      ((hr.add hN (.const hN 1)).pow hN 2)
  have hd : PolyLog atTop (fun n : ℕ ↦ n) d :=
    (PolyLog.const hN 4).mul ((PolyLog.const hN 3).add hN polyLog_log_two_mul)
  have hμ1 (n) : 1 ≤ μ n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hB1
      (one_le_pow₀ (by linarith [Real.log_natCast_nonneg (2 * n)])))
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg (r n) : (0 : ℝ) ≤ r n)]))
  have hd0 (n) : 0 ≤ d n := by
    have := Real.log_natCast_nonneg (2 * n)
    simp only [d]
    linarith
  obtain ⟨B₀, b, hB₀, hcommon⟩ := exists_common_polyLog hr
    (polyLog_ceil hμ fun n ↦ zero_le_one.trans (hμ1 n)) hd
  -- the distance of the two vectors
  have hdist : PowLog (-400) fun n : ℕ ↦ 8 * (2 / G * (n : ℝ) ^ (-2000 : ℝ)) ^ (1 / 4 : ℝ) *
      (1 + 36 * (n : ℝ) ^ 2 * d n) := by
    have a1 := (((PowLog.self (-2000)).const_mul (2 / G)).rpow
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).const_mul 8
    have a2 := ((PowLog.const 1).of_le (by norm_num : (0 : ℝ) ≤ 1 * (2 : ℕ) + 0)).add
      (((PowLog.natCast.pow 2).const_mul 36).mul (PowLog.of_polyLog hd))
    exact (a1.mul a2).of_le (by norm_num)
  obtain ⟨N, hNall⟩ := eventually_atTop.1 ((eventually_nonempty_scanTerms b (half_pos hG) hB₀).and
    (hcommon.and ((hr.eventually_le_rpow hN one_pos).and
      ((hdist.eventually_le (by norm_num : (-400 : ℝ) < -1)).and
        (eventually_ge_atTop (max n₀ 3))))))
  refine ⟨G / 2, B₀, b, N, half_pos hG, hB₀, fun L Ω E₀ hsec n hn hsmall A T L' hT hdiam hL1 hLn
    hrow hclear ↦ ?_⟩
  obtain ⟨hterms, ⟨hr', hμ', hd'⟩, hrn, hdn, hn01⟩ := hNall n hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn01
  have hn1 : 1 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  -- a vertex in `T` and the ground state with the cut fluxes
  obtain ⟨x₀, hx₀⟩ := hT
  obtain ⟨hx₀A, hx₀T⟩ := Finset.mem_filter.1 hx₀
  set c := x₀.val with hc
  obtain ⟨E, Φ, hΦ, hgap, hspan, -, Htr⟩ :=
    HT (2 * n) (by have := (le_max_left n₀ 3).trans hn01; omega) L Ω E₀ hsec c
  obtain ⟨ι, _, an, K, hK, hKgap, hKtail, hKcount⟩ := exists_constraints_of_isGapped
    (logHeight (L := L) (2 * n) c) g hlam k hΔ2 hJ0 le_rfl le_rfl zero_le_one
    (by omega : 1 ≤ 2 * n) c (logHeight_symm (2 * n) c) hΦ hgap hspan
  set Ψ := vertexVector (logHeight (L := L) (2 * n) c) Φ with hΨ
  have hΨ1 : ‖Ψ‖ = 1 := (norm_vertexVector _).trans hΦ
  set S₀ := target A (ambientDilation T L') with hS₀
  have hS₀c : ∀ u ∈ S₀, supDist u.val c ≤ 2 * n := fun u hu ↦
    supDist_le_of_mem_dilation hdiam hLn hx₀T (Finset.mem_filter.1 hu).2
  have hTS : T ⊆ ambientDilation T L' := fun x hx ↦
    mem_ambientDilation_iff.2 ⟨x, hx, by omega, by omega, by omega, by omega⟩
  have hXS : target A T ⊆ S₀ := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h1, hTS h2⟩
  have hS₀ne : S₀.Nonempty := ⟨x₀, hXS hx₀⟩
  have hcard : (S₀.card : ℝ) ≤ 9 * ((2 * n : ℕ) : ℝ) ^ 2 := by
    have h1 := card_le_of_supDist_le hS₀c
    have h2 : (2 * (2 * n) + 1) ^ 2 ≤ 9 * (2 * n) ^ 2 := by nlinarith
    exact_mod_cast h1.trans h2
  have hpre := preconnected_rectangularDomain L
  -- the number of constraints
  have hlog0 := Real.log_natCast_nonneg (2 * n)
  have hlog1 : 1 + Real.log ((2 * n : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((2 * n : ℕ) : ℝ))]
  have hcount (x) (D : ℝ) (hD : 0 ≤ D) (hx : (supDist x.val c : ℝ) ≤ ((2 * n : ℕ) : ℝ) + D) :
      ((Finset.univ.filter fun i ↦ an i = x).card : ℝ) ≤
        B * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 2 * (D + 1) ^ 2 :=
    hKcount x D hD (by rwa [one_mul])
  -- the truncated constraints
  have hNpos : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  obtain ⟨h01, -, e, Ψ₀, hΨ₀, heig, he0, he, hpsd, -, htr⟩ := HTr
    (X := fun v ↦ Fin (vertexDim (logHeight (L := L) (2 * n) c) v))
    (planeDomainGraph (rectangularDomain L L)) an K Ψ hΨ1 hK hKgap
    (fun i l ↦ by simpa only [kernelExponent_one] using hKtail i l)
    (fun x d ↦ card_graphBall_planeDomainGraph_le x d) S₀
    (B * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 2) (by positivity)
    (fun x hx ↦ by
      refine hcount x _ (Nat.cast_nonneg _) ?_
      obtain ⟨y, hy, hxy⟩ := exists_mem_edist_eq_setEdist hx
      have h1 := supDist_le_dist (hpre x y)
      have h2 : (planeDomainGraph (rectangularDomain L L)).dist x y =
          (setEdist (planeDomainGraph (rectangularDomain L L)) S₀ x).toNat := by
        rw [← hxy]; rfl
      have h3 := supDist_triangle x.val y.val c
      have h4 := hS₀c y hy
      rw [← h2]
      exact_mod_cast (by omega : supDist x.val c ≤
        2 * n + (planeDomainGraph (rectangularDomain L L)).dist x y))
    (((2 * n : ℕ) : ℝ) ^ 2) hNpos (by
      calc B * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 2 * S₀.card
          ≤ B * ((2 * n : ℕ) : ℝ) ^ 2 * (9 * ((2 * n : ℕ) : ℝ) ^ 2) := by gcongr
        _ = _ := by ring)
  -- the energy
  have hsmallpow : (((2 * n : ℕ) : ℝ) ^ 2) ^ (-1000 : ℝ) ≤ (n : ℝ) ^ (-2000 : ℝ) := by
    rw [show (-2000 : ℝ) = ((2 : ℕ) : ℝ) * (-1000) by norm_num, Real.rpow_mul hn0.le,
      Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    push_cast
    nlinarith
  have hele : e ≤ (n : ℝ) ^ (-1 : ℝ) :=
    (he.trans (min_le_left _ _)).trans (hsmallpow.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
  have hrn' : r n ≤ n := by
    have h1 := (le_abs_self _).trans hrn
    rw [Real.rpow_one] at h1
    exact_mod_cast h1
  have hr1 : 1 ≤ r n := Nat.ceil_pos.2 (by
    have : 0 < Real.log (((2 * n : ℕ) : ℝ) ^ 2) := Real.log_pos (by linarith)
    positivity)
  -- the local terms
  let t : LocalTerms (q := vertexDim (logHeight (L := L) (2 * n) c)) Ψ₀ S₀ (r n) _ _ e (G / 2) :=
    truncatedLocalTerms hpre hS₀ne an K h01 he0 heig hpsd
  have hdim (v) (hv : supDist v.val c ≤ 4 * (2 * n)) :
      Real.log (vertexDim (logHeight (L := L) (2 * n) c) v) ≤ d n :=
    log_vertexDim_logHeight_le (by omega) hv
  have hnonempty : Nonempty (ScanTerms (q := vertexDim (logHeight (L := L) (2 * n) c)) Ψ₀ A T n L'
      (G / 2) B₀ b) := by
    refine hterms _ _ Ψ₀ A T L' (r n) ⌈μ n⌉₊ _ _ e (d n) t hΨ₀ ⟨c, hx₀T⟩ hL1 hrow hclear hr1
      (Nat.ceil_pos.2 (zero_lt_one.trans_le (hμ1 n))) hr' hμ' (hd0 n) hd' (fun x ↦ ?_)
      (fun v ⟨y, hy, hvy⟩ ↦ hdim v ?_) hele
    · rcases (Finset.univ.filter fun i ↦ t.anchor i = x).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
      · simp [h0]
      · obtain ⟨y, hy, hxy⟩ := t.exists_edist_le i
        rw [(Finset.mem_filter.1 hi).2] at hxy
        have h1 : supDist x.val c ≤ 2 * n + r n := by
          have h2 := supDist_le_dist (hpre x y)
          have h3 : (planeDomainGraph (rectangularDomain L L)).dist x y ≤ r n :=
            ENat.toNat_le_of_le_natCast hxy
          have h4 := supDist_triangle x.val y.val c
          have h5 := hS₀c y hy
          omega
        have h2 := hcount x (r n) (Nat.cast_nonneg _) (by exact_mod_cast h1)
        have h3 : (Finset.univ.filter fun i ↦ t.anchor i = x).card ≤
            (Finset.univ.filter fun i ↦ an i = x).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩)
            fun _ _ _ _ h ↦ Subtype.ext h
        have h4 : ((Finset.univ.filter fun i ↦ t.anchor i = x).card : ℝ) ≤ μ n :=
          le_trans (by exact_mod_cast h3) h2
        exact_mod_cast h4.trans (Nat.le_ceil _)
    · have h2 := supDist_le_dist (hpre v y)
      have h3 : (planeDomainGraph (rectangularDomain L L)).dist v y ≤ 2 * r n :=
        ENat.toNat_le_of_le_natCast hvy
      have h4 := supDist_triangle v.val y.val c
      have h5 := hS₀c y hy
      omega
  refine ⟨_, Ψ₀, hΨ₀, hnonempty, fun M hM ↦ ?_⟩
  have hMh : ∀ e, logHeight (2 * n) c e ≤ M e := fun e ↦
    (logHeight_two_mul_le_sufficientHeight hn1 hsmall x₀ e).trans (hM e)
  -- the two transfers
  have hclose (Z : Finset ↥(rectangularDomain L L)) (hZ : Z ⊆ S₀) :
      8 * (2 / G * (n : ℝ) ^ (-2000 : ℝ)) ^ (1 / 4 : ℝ) * (1 + 36 * (n : ℝ) ^ 2 * d n) ≤ 1 / 2 ∧
      ∑ v ∈ Z, Real.log (vertexDim (logHeight (L := L) (2 * n) c) v) ≤
        36 * (n : ℝ) ^ 2 * d n := by
    constructor
    · refine ((le_abs_self _).trans hdn).trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (by linarith)
    · calc _ ≤ Z.card • d n := Finset.sum_le_card_nsmul _ _ _ fun v hv ↦
            hdim v ((hS₀c v (hZ hv)).trans (by omega))
        _ ≤ _ := by
          have h1 : (Z.card : ℝ) ≤ 36 * (n : ℝ) ^ 2 := by
            have h2 : (Z.card : ℝ) ≤ S₀.card := by exact_mod_cast Finset.card_le_card hZ
            push_cast at hcard
            linarith
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h1 (hd0 n)
  have htr' : traceDistance (vecMulVec (WithLp.ofLp Ψ₀) (star (WithLp.ofLp Ψ₀)))
      (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤
        √(2 / G * (n : ℝ) ^ (-2000 : ℝ)) := by
    refine htr.trans (Real.sqrt_le_sqrt ?_)
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hsmallpow) (by positivity)
  have hhalf : ((((2 * n : ℕ) : ℝ)) ^ 1)⁻¹ ≤ 1 / 2 := by
    rw [pow_one, one_div]
    refine inv_anti₀ two_pos ?_
    push_cast
    linarith
  refine ⟨fun Z hZ ↦ ?_, fun J hJ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hclose Z hZ
    have h3 := (abs_sub_le_of_traceDistance hΨ1 hΨ₀ (by positivity) htr' Z h2).1
    have h4 := (Htr (linksOf Z) (fun e he ↦ abs_le_of_mem_linksOf (fun u hu ↦ hS₀c u (hZ hu)) he)
      M hMh).1
    rw [← regionEntropy_vertexVector, ← regionEntropy_vertexVector] at h4
    rw [abs_sub_comm] at h3
    refine (abs_sub_le _ (regionEntropy Ψ Z) _).trans ?_
    linarith
  · obtain ⟨h1, h2⟩ := hclose _ hXS
    have h3 := (abs_sub_le_of_traceDistance hΨ1 hΨ₀ (by positivity) htr' _ h2).2 J hJ
    have h4 := (Htr (linksOf (target A T)) (fun e he ↦
      abs_le_of_mem_linksOf (fun u hu ↦ hS₀c u (hXS hu)) he) M hMh).2 _ (linksOf_disjoint hJ)
    rw [← regionMutualInformation_vertexVector, ← regionMutualInformation_vertexVector] at h4
    rw [abs_sub_comm] at h3
    refine (abs_sub_le _ (regionMutualInformation Ψ (target A T) J) _).trans ?_
    linarith

/-! ### The scales of the size of the lattice -/

/-- If the collar of a target is as wide as the lattice and `A` has no boundary near the target,
then `A` is the whole lattice, and so is the collar. -/
theorem dilation_eq_univ_of_le {A : Finset ↥(rectangularDomain L L)} {T : Finset (ℤ × ℤ)} {L' : ℕ}
    (hT : (target A T).Nonempty) (hL : L ≤ L')
    (hclear : ∀ t ∈ T, ∀ z ∈ boundaryEndpoints (rectangularDomain L L) A, 4 * L' < supDist t z) :
    target A (ambientDilation T L') = Finset.univ := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨hxA, hxT⟩ := Finset.mem_filter.1 hx
  have hA : A = Finset.univ := by
    rcases (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).eq_empty_or_nonempty
      with h0 | ⟨s, hs⟩
    · exact (eq_empty_or_eq_univ_of_edgeBoundary (preconnected_rectangularDomain L) h0).resolve_left
        fun h ↦ by simp [h] at hxA
    · obtain ⟨u, hu⟩ : ∃ u, u ∈ s := by
        obtain ⟨a, b⟩ := s
        exact ⟨a, Sym2.mem_mk_left a b⟩
      have h1 : u.val ∈ boundaryEndpoints (rectangularDomain L L) A :=
        Finset.mem_image.2 ⟨u, Finset.mem_biUnion.2 ⟨s, hs, by simpa using hu⟩, rfl⟩
      have h2 := hclear x.val hxT u.val h1
      have h3 := supDist_le_of_mem (u := x) (v := u)
      omega
  refine Finset.eq_univ_of_forall fun y ↦ Finset.mem_filter.2 ⟨by simp [hA], ?_⟩
  have h1 := (supDist_le_of_mem (u := x) (v := y)).trans hL
  rw [mem_ambientDilation_iff]
  refine ⟨x.val, hxT, ?_⟩
  simp only [supDist] at h1
  omega

/-- At the scales `n ≥ (L + 1)²` a collar of width `⌊n^s⌋`, `s ≥ 1/2`, is as wide as the lattice. -/
theorem le_floor_rpow {n : ℕ} (hn : (L + 1) ^ 2 ≤ n) {s : ℝ} (hs : 1 / 2 ≤ s) :
    L ≤ ⌊(n : ℝ) ^ s⌋₊ := by
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans hn
  refine Nat.le_floor ?_
  calc (L : ℝ) ≤ L + 1 := by linarith
    _ = (((L : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr; exact_mod_cast hn
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hs

/-! ### The two bounds of the scan -/

/-- The input of the scan for a vector whose entropies in the collar are close to those of a vector
with the input, with the constant `c + 1`. -/
theorem scanInput_of_close {Λ : Finset (ℤ × ℤ)} {X X' : ↥Λ → Type} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Fintype (X' v)] [∀ v, DecidableEq (X' v)]
    {Ω : EuclideanSpace ℂ (Config X)} {Ω' : EuclideanSpace ℂ (Config X')} {A : Finset ↥Λ}
    {T : Finset (ℤ × ℤ)} {n L' : ℕ} {η c : ℝ} (hη : 0 ≤ 1 + η) (hn : 1 ≤ n)
    (h : ScanInput Ω A T n L' η c)
    (hclose : ∀ Z ⊆ target A (ambientDilation T L'),
      |regionEntropy Ω Z - regionEntropy Ω' Z| ≤ 1) : ScanInput Ω' A T n L' η (c + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTS : ∀ j ≤ L', ambientDilation T j ⊆ ambientDilation T L' := fun j hj x hx ↦ by
    obtain ⟨p, hp, h1, h2, h3, h4⟩ := mem_ambientDilation_iff.1 hx
    exact mem_ambientDilation_iff.2 ⟨p, hp, by omega, by omega, by omega, by omega⟩
  have hsub (U : Finset (ℤ × ℤ)) (hU : U ⊆ ambientDilation T L') :
      target A U ⊆ target A (ambientDilation T L') := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h1, hU h2⟩
  refine ⟨h.nonempty, h.card_le, h.diameter_le, h.layer_card_le, h.clear, ?_, fun j hj ↦ ?_⟩
  · have h1 := (abs_le.1 (hclose _ (hsub T (by simpa using hTS 0 (Nat.zero_le _))))).1
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + η) := Real.one_le_rpow hnR hη
    have h3 := h.entropy_target_le
    linarith
  · have h1 := (abs_le.1 (hclose _ (hsub (ambientDilation T j \ T)
      (Finset.sdiff_subset.trans (hTS j hj))))).1
    have h2 : (0 : ℝ) ≤ (n : ℝ) * (L' : ℝ) ^ η := by positivity
    have h3 := h.entropy_shell_le j hj
    linarith

/-- **The first bound of the scan for compact QED without a cutoff.** For every coupling `g ≠ 0`,
every `Δ > 0` and every `e₀ < 1` there are thresholds `N(c)` such that the normalized restriction of
a ground state `Ω` of the `L × L` lattice, for any `L`, to `|l_e| ≤ M_e` satisfies the bound of the
scan for every set `A` of vertices, for heights `M` of at least `sufficientHeight L` with a weight
of at most `1/4` outside. The thresholds do not depend on `L`, `Ω`, `M` or `A`. **The gap `Δ` among
the states without static charges is a hypothesis.** -/
theorem exists_roughScanBound {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) {e₀ : ℝ} (he₀ : 0 < e₀)
    (he₀1 : e₀ < 1) :
    ∃ N : ℝ → ℕ, ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ M : Link L → ℕ, (∀ e, sufficientHeight L ≤ M e) →
        ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 →
      ∀ A : Finset ↥(rectangularDomain L L),
        RoughScanBound (vertexVector M (heightState Ω M)) A e₀ (Scan.BootstrapParameters.ell e₀)
          (1 - Scan.BootstrapParameters.ell e₀) 77 N := by
  classical
  rcases le_or_gt e₀ (Exponents.boxError : ℝ) with hbox | hbox
  · exact ⟨fun _ ↦ 0, fun L Ω E₀ _ M _ _ A c _ η hη hη' ↦ absurd (hη.trans_le hη') hbox.not_gt⟩
  obtain ⟨γ, B₀, b, N₁, hγ, hB₀, H⟩ := exists_scan_vector hg hΔ
  obtain ⟨N₂, H₂⟩ := exists_regionEntropy_target_le b hbox he₀1 hγ hB₀
  obtain ⟨-, -, hℓ, -, -⟩ := Scan.BootstrapParameters.parameter_bounds he₀ he₀1
  have hℓ2 : Scan.BootstrapParameters.ell e₀ ≤ 1 / 2 := by
    unfold Scan.BootstrapParameters.ell Scan.BootstrapParameters.nu Scan.BootstrapParameters.g0
    linarith
  refine ⟨fun c ↦ max (max N₁ (N₂ (c + 1))) 1, fun L Ω E₀ hsec M hM hMcut A c hc η hη hη' n hn T
    hin ↦ ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnN₁, hnN₂⟩, hn1⟩ := hn
  have hη0 : 0 < η := boxError_pos.trans hη
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hΩ : ‖vertexVector M (heightState Ω M)‖ = 1 :=
    (norm_vertexVector _).trans (norm_heightState hsec.norm_eq_one hMcut)
  set ℓ := Scan.BootstrapParameters.ell e₀
  set L' := ⌊(n : ℝ) ^ (1 - ℓ)⌋₊ with hL'
  have hL1 : 1 ≤ L' := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hnR (by linarith))
  have hLR : (L' : ℝ) ≤ (n : ℝ) ^ (1 - ℓ) := Nat.floor_le (by positivity)
  have hLn : L' ≤ n := by
    have : (L' : ℝ) ≤ n := hLR.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hnR (by linarith : 1 - ℓ ≤ 1))
    exact_mod_cast this
  set Y := (n : ℝ) ^ (1 + (1 - ℓ) * η) with hY
  have hθ : 0 ≤ (1 - ℓ) * η := mul_nonneg (by linarith) hη0.le
  have hY1 : 1 ≤ Y := Real.one_le_rpow hnR (by linarith)
  rcases le_or_gt ((L + 1) ^ 2) n with hbig | hsmall
  · -- the large scales: the complement of the target is a shell
    have huniv := dilation_eq_univ_of_le hin.nonempty
      (le_floor_rpow hbig (by linarith : 1 / 2 ≤ 1 - ℓ)) hin.clear
    have hcompl : (target A T)ᶜ = target A (ambientDilation T L' \ T) := by
      ext x
      have hx := Finset.mem_univ x
      rw [← huniv] at hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      simp only [target, Finset.mem_compl, Finset.mem_filter, Finset.mem_sdiff, h1, true_and]
      exact ⟨fun h ↦ ⟨h2, h⟩, fun h ↦ h.2⟩
    have h1 := hin.entropy_shell_le L' le_rfl
    rw [← hcompl, regionEntropy_compl] at h1
    refine h1.trans ?_
    have h2 : (L' : ℝ) ^ η ≤ (n : ℝ) ^ ((1 - ℓ) * η) := by
      rw [Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hLR hη0.le
    have h3 : (n : ℝ) * (n : ℝ) ^ ((1 - ℓ) * η) = Y := by
      rw [hY, Real.rpow_add hn0, Real.rpow_one]
    have h4 : (n : ℝ) ≤ Y := by
      rw [← h3]; exact le_mul_of_one_le_right hn0.le (Real.one_le_rpow hnR hθ)
    have h5 : (n : ℝ) * (L' : ℝ) ^ η + n ≤ 2 * Y := by
      have := mul_le_mul_of_nonneg_left h2 hn0.le
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hc
    have h7 : 0 ≤ c * Y := by positivity
    linarith
  · obtain ⟨q, Ψ₀, hΨ₀, ⟨d⟩, hclose⟩ := H L Ω E₀ hsec n hnN₁ hsmall A T L' hin.nonempty
      hin.diameter_le hL1 hLn hin.layer_card_le hin.clear
    have hin' : ScanInput (X := fun v ↦ Fin (q v)) Ψ₀ A T n L' η (c + 1) :=
      scanInput_of_close (by linarith) hn1 hin (hclose M hM).1
    have h1 := H₂ (c + 1) (by linarith) n hnN₂ _ q Ψ₀ A T η hη hη' hΨ₀ hin' d
    have h2 := (abs_le.1 ((hclose M hM).1 (target A T) (fun x hx ↦ by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨h3, mem_ambientDilation_iff.2
        ⟨x.val, h4, by omega, by omega, by omega, by omega⟩⟩))).2
    have h7 : 0 ≤ c * Y := by positivity
    change _ ≤ 38 * (1 + (c + 1)) * Y at h1
    linarith

/-- **The second bound of the scan for compact QED without a cutoff.** For every coupling `g ≠ 0`
and every `Δ > 0` there are thresholds `N(c)` such that the normalized restriction of a ground state
`Ω` of the `L × L` lattice, for any `L`, to `|l_e| ≤ M_e` satisfies the bound of the scan with the
constant `2` for every set `A` of vertices, for heights `M` as in
`LGT.CompactQED.exists_roughScanBound`. **The gap `Δ` is a hypothesis.** -/
theorem exists_sharpScanBound {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ N : ℝ → ℕ, ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ M : Link L → ℕ, (∀ e, sufficientHeight L ≤ M e) →
        ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 →
      ∀ A : Finset ↥(rectangularDomain L L),
        SharpScanBound (vertexVector M (heightState Ω M)) A (fun _ ↦ 2) N := by
  classical
  obtain ⟨γ, B₀, b, N₁, hγ, hB₀, H⟩ := exists_scan_vector hg hΔ
  obtain ⟨N₂, H₂⟩ := exists_regionMutualInformation_collar_le b hγ hB₀
  have hε : 1 / 2 ≤ 1 - (Exponents.amplificationEpsilon : ℝ) := by
    norm_num [Exponents.amplificationEpsilon]
  refine ⟨fun c ↦ max (max N₁ (N₂ (c + 1))) 1, fun L Ω E₀ hsec M hM hMcut A c hc n hn T hin ↦ ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnN₁, hnN₂⟩, hn1⟩ := hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hΩ : ‖vertexVector M (heightState Ω M)‖ = 1 :=
    (norm_vertexVector _).trans (norm_heightState hsec.norm_eq_one hMcut)
  have hY1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) :=
    Real.one_le_rpow hnR (by linarith)
  have hL1 : 1 ≤ width n := Nat.le_floor (by rw [Nat.cast_one]; exact hY1)
  rcases le_or_gt ((L + 1) ^ 2) n with hbig | hsmall
  · have huniv : collar A T n = Finset.univ :=
      dilation_eq_univ_of_le hin.nonempty (le_floor_rpow hbig hε) hin.clear
    rw [huniv, Finset.compl_univ, regionMutualInformation, Finset.union_empty,
      regionEntropy_empty _ _ hΩ]
    linarith
  · obtain ⟨q, Ψ₀, hΨ₀, ⟨d⟩, hclose⟩ := H L Ω E₀ hsec n hnN₁ hsmall A T (width n) hin.nonempty
      hin.diameter_le hL1 (width_le hn1) hin.layer_card_le hin.clear
    have hin' : ScanInput (X := fun v ↦ Fin (q v)) Ψ₀ A T n (width n) (Exponents.boxError : ℝ)
        (c + 1) :=
      scanInput_of_close (by linarith [boxError_pos]) hn1 hin (hclose M hM).1
    have h1 := H₂ (c + 1) (by linarith) n hnN₂ _ q Ψ₀ A T hΨ₀ hin' d
    have hdisj : Disjoint (target A T) (collar A T n)ᶜ := Finset.disjoint_left.2 fun x hx hx' ↦ by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_compl.1 hx' (Finset.mem_filter.2 ⟨h3, mem_ambientDilation_iff.2
        ⟨x.val, h4, by omega, by omega, by omega, by omega⟩⟩)
    have h2 := (abs_le.1 ((hclose M hM).2 _ hdisj)).2
    linarith

/-! ### The area law -/

/-- **The strict area law for compact QED without a cutoff, given the gap.** For every coupling
`g ≠ 0` and every `Δ > 0` there is `C` with the following property. Let `Ω` be a normalized ground
state of the untruncated Kogut–Susskind Hamiltonian of compact QED on the `L × L` square lattice,
for any `L`, among the states without static charges, with a gap `Δ` among these states. Then for
every set `A` of vertices the entropy of `Ω` on the outgoing links of `A` is at most `C |∂A|`, with
`|∂A|` the number of edges between `A` and its complement.

`C` depends on `g` and `Δ` only: not on `L`, on `Ω` or on `A`. The electric fluxes are not cut off.
**The gap `Δ` is a hypothesis**, which is not proved here for a given coupling. -/
theorem exists_fluxEntropy_le_edgeBoundary {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ A : Finset ↥(rectangularDomain L L), fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
        (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨e₀, h0, h1, H⟩ := exists_fluxEntropy_le_of_scanBounds hg hΔ
  obtain ⟨-, -, hℓ, hℓ1, -⟩ := Scan.BootstrapParameters.parameter_bounds h0 h1
  obtain ⟨N₁, H₁⟩ := exists_roughScanBound hg hΔ h0 h1
  obtain ⟨N₂, H₂⟩ := exists_sharpScanBound hg hΔ
  obtain ⟨n₀, hn₀⟩ := exists_norm_cut_compl_heightEmb_le hg hΔ
  obtain ⟨C, hC, H⟩ := H hℓ hℓ1 (sub_pos.2 hℓ1) (sub_lt_self 1 hℓ) (by norm_num : (0 : ℝ) ≤ 77) N₁
    (fun _ ↦ 2) N₂
  refine ⟨C, hC, fun L Ω E₀ hsec A ↦ H L Ω E₀ hsec A ?_⟩
  filter_upwards [eventually_ge_atTop (logHeight n₀ (0, 0)),
    eventually_ge_atTop fun _ ↦ sufficientHeight L] with M hM hM'
  have hcut := hn₀ n₀ le_rfl L Ω E₀ hsec (0, 0) M hM
  exact ⟨H₁ L Ω E₀ hsec M hM' hcut A, H₂ L Ω E₀ hsec M hM' hcut A⟩

/-- **The strict area law of compact QED without a cutoff at strong coupling, without a
hypothesis.** For `40 e ≤ g⁴` there is `C` such that for every `L` compact QED on the `L × L` square
lattice, on all integer fluxes, has a ground state `Ω` with a gap of at least `g²/2 - 4 e / g² > 0`
among the states without static charges, and the entropy of the outgoing links of every set `A` of
vertices is at most `C |∂A|`. `C` does not depend on `L` or `A`. -/
theorem exists_fluxEntropy_le_edgeBoundary_of_strong {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * Real.exp 1 ≤ g ^ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) ∧
      ∀ A : Finset ↥(rectangularDomain L L), fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
        (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨hΔ, H⟩ := exists_isGappedGroundStateOn_square hg hstrong
  obtain ⟨C, hC, HA⟩ := exists_fluxEntropy_le_edgeBoundary hg hΔ
  refine ⟨C, hC, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, hsec⟩ := H L
  exact ⟨Ω, E₀, hsec, HA L Ω E₀ hsec⟩

end CompactQED

end LGT
