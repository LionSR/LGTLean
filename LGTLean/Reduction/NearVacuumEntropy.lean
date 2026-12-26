/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalRelativeEvolution
import LGTLean.Reduction.ProductVacuum.FermionNetDynamics
import LGTLean.Reduction.ProductVacuum.FermionOperatorEntropy

/-!
# The entropy of a low state near the ground state of a Hamiltonian with a local term

Let `H = d + ∑_k h_k` with on-site energies `d` that may be unbounded and even bounded local terms
of bosons and fermions, let `h` be a bounded term on few sites, and let `χ` be an eigenvector of
`H + h` with the energy `E₁`, in which the heights of all sites have a bounded exponential moment.
The vector

`u = ∫ f(t) e^{it(H - E₀)} χ dt`

is a low state of `H`, if `H` has a gap (`ManyBody.UnitaryFlow.filterVec_mem_of_gap`).

* `LGT.LocalCutoff.exists_signedEntropy_filterVec_le`: **`S(B; u) ≤ C (S(B; χ) + 1)` for every set
  `B` of sites**, with a constant that depends on the bounds only: not on the number of the sites,
  the set `B`, or the on-site energies.

*Proof.* `u = K χ` with `K = ∑_r D_r`, where `D_r` is an even operator on the ball of radius `r`
about the sites of `h`, and `‖D_r‖ ≤ d_r = A e^{-c r^α}`
(`LGTLean/Reduction/LocalRelativeEvolution.lean`). The mean energy of a site in `D_r χ` is at most
`b₁ d_r`. So `LGT.ProductVacuum.signedEntropy_sum_apply_le` applies.

The balls must grow at most like a power of the radius. The file mentions no gauge theory and
belongs in QICLean.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology
open scoped lp ENNReal

noncomputable section

namespace LGT

open FluxTail UniformTrotter ProductVacuum

namespace LocalCutoff

/-! ### The constants -/

/-- The bounds of the norms of the summands. -/
def shellNorm (A c α : ℝ) (r : ℕ) : ℝ := A * Real.exp (-(c * ((r - 1 : ℕ) : ℝ) ^ α))

theorem shellNorm_pos {A : ℝ} (hA : 0 < A) (c α : ℝ) (r : ℕ) : 0 < shellNorm A c α r :=
  mul_pos hA (Real.exp_pos _)

theorem shellNorm_le {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (α : ℝ) (r : ℕ) :
    shellNorm A c α r ≤ A :=
  mul_le_of_le_one_right hA (Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))))

theorem summable_shellNorm {A c α g : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hα : 0 < α) (hg : 0 ≤ g)
    (ν : ℕ) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 2) ^ 2 * ((g * ((r : ℝ) + 1) ^ ν + 1) * shellNorm A c α r) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
    ((Real.summable_nat_pow_mul_exp_neg_mul_rpow (ν + 2) hc hα).mul_left
      (9 * (g * 2 ^ ν + 1) * A))
  · unfold shellNorm
    positivity
  · have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : ((r + 1 : ℕ) : ℝ) + 2 ≤ 3 * (1 + r) := by push_cast; linarith
    have h2 : ((r + 1 : ℕ) : ℝ) + 1 ≤ 2 * (1 + r) := by push_cast; linarith
    have h3 : (1 : ℝ) ≤ (1 + r) ^ ν := one_le_pow₀ (by linarith)
    rw [shellNorm, Nat.add_sub_cancel, neg_mul]
    calc _ ≤ (3 * (1 + (r : ℝ))) ^ 2 * ((g * (2 * (1 + r)) ^ ν + (1 + r) ^ ν) *
          (A * Real.exp (-(c * (r : ℝ) ^ α)))) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

/-! ### The theorem -/

/-- **The entropy of a low state near the ground state of a Hamiltonian with a local term.** For all
bounds there is a constant `C₁ ≥ 0` with the following property. Let

* `H = d + ∑_k h_k`, with an on-site function `d` and even self-adjoint terms of norm at most `J`,
  with at most `q` sites in every term and at most `n` terms at every site, that raise the heights
  `f` of the sites by at most one;
* `h`, `‖h‖ ≤ b`, be an even self-adjoint operator on at most `N₀` sites `Y`, which preserves the
  configurations with heights of at most `M₀` in `Y`, and is a constant on the others;
* `|Y ∪ ⋃_k S_k| ≤ g (R + 1)^ν` for the terms that are reached from `Y` in fewer than `R` steps;
* `χ` be a unit vector with `(H + h) χ = E₁ χ` and `‖e^{s f_e} χ‖ ≤ C` for all sites `e`;
* `0 ≤ u ≤ c₀ (1 + f)^a` be an energy of the states of a site, with `∑_l e^{-u(l)} ≤ z`.

Then for every `E₀` and every set `B` of sites
`S(B; ∫ f(t) e^{it(H - E₀)} χ dt) ≤ C₁ (S(B; χ) + 1)`, with the entropies of
`LGT.ProductVacuum.signedEntropy`. -/
theorem exists_signedEntropy_filterVec_le (n q N₀ M₀ ν a : ℕ) {J b s C w c₀ z g : ℝ} (hJ : 0 ≤ J)
    (hb : 0 ≤ b) (hs : 0 < s) (hC : 0 ≤ C) (hw : 0 < w) (hc₀ : 0 ≤ c₀) (hz : 1 ≤ z) (hg : 0 ≤ g) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K] [DecidableEq K]
      {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]
      (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) {S : K → Finset 𝔼}
      {Φ : (fermionNet hr).Interaction S} {d : (𝔼 → κ) → ℝ} {f : κ → ℕ}
      {h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Y : Finset 𝔼} {c : ℝ} {χ : ConfigL2 𝔼 κ} {E₁ : ℝ}
      {u : κ → ℝ} (hU : Φ.IsUniform n q J), IsOnSite (fermionNet hr) d →
      IsHeightInteraction Φ.term S f J n → h ∈ (fermionNet hr).region Y → Y.card ≤ N₀ →
      IsHeightPenalty h f Y M₀ c → ‖h‖ ≤ b →
      (∀ R, ((Y ∪ (ball S Y R).biUnion S).card : ℝ) ≤ g * ((R : ℝ) + 1) ^ ν) → ‖χ‖ = 1 →
      (∀ k, (E₁ : ℂ) * χ k = d k * χ k + (Φ.hamiltonianOn Finset.univ + h) χ k) →
      (∀ e N, ‖mulOp (heightWeight f e s N) _ (abs_heightWeight_le f e hs.le N) χ‖ ≤ C) →
      (∀ l, 0 ≤ u l) → (∀ l, u l ≤ c₀ * (1 + f l) ^ a) → (Summable fun l ↦ Real.exp (-u l)) →
      ∑' l, Real.exp (-u l) ≤ z → ∀ (E₀ : ℝ) (B : Finset 𝔼),
        signedEntropy p r ((flowOn d hU.isSelfAdjoint_term Finset.univ).filterVec
            (spectralKernel 1 w) E₀ χ : ConfigL2 𝔼 κ) B ≤
          ENNReal.ofReal C₁ * (signedEntropy p r χ B + 1) := by
  set α := kernelExponent 1 with hα
  have hα0 : 0 < α := kernelExponent_pos le_rfl
  set c := filterLocalityRate 1 w (relativeSpeed n q J b) 1 with hc
  have hc0 : 0 < c := filterLocalityRate_pos le_rfl hw (relativeSpeed_pos hJ hb n q) one_pos
  set I₁ := ∫ t, |spectralKernel 1 w t| with hI₁
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set P := filterLocalityConst 1 w (b * (2 * (N₀ * n))) 1 with hP
  have hP0 : 0 ≤ P := filterLocalityConst_nonneg 1 hw (by positivity) 1
  set A := I₁ + P + 1 with hA
  have hA0 : 0 < A := by positivity
  set v := relativeHeightSpeed n J s b M₀ with hv
  have hv0 : 0 < v := relativeHeightSpeed_pos hJ hs hb n M₀
  set b₁ := intertwinerEnergyConst 1 a w s c₀ C v A with hb₁
  have hb₁0 : 0 ≤ b₁ := by
    have := filterLocalityConst_nonneg 1 hw (by positivity : 0 ≤ 2 * C) s
    exact mul_nonneg hc₀ (add_nonneg hA0.le (tsum_nonneg fun M ↦ by positivity))
  let τ : ℕ → ℝ := fun M ↦ (Real.exp (-(s * (M + 1 : ℕ))) * C) ^ 2
  have hτsum : Summable fun M : ℕ ↦ (2 + (M : ℝ)) ^ a * τ M := by
    have h1 := ((Real.summable_nat_pow_mul_exp_neg_mul_rpow a (by positivity : 0 < 2 * s)
      one_pos).comp_injective (add_left_injective 1)).mul_left (C ^ 2)
    refine h1.congr fun M ↦ ?_
    simp only [Function.comp_apply, τ, Real.rpow_one]
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  set b₀ := c₀ * (1 + ∑' M : ℕ, (2 + (M : ℝ)) ^ a * τ M) with hb₀
  have hb₀0 : 0 ≤ b₀ := mul_nonneg hc₀ (add_nonneg zero_le_one (tsum_nonneg fun M ↦ by positivity))
  let δ := shellNorm A c α
  have hδ0 : ∀ r, 0 < δ r := shellNorm_pos hA0 c α
  have hsum := summable_shellNorm (α := α) hA0.le hc0 hα0 hg ν
  set T₁ := ∑' r : ℕ, ((r : ℝ) + 2) ^ 2 * ((g * ((r : ℝ) + 1) ^ ν + 1) * δ r) with hT₁
  have hterm : ∀ r : ℕ, 0 ≤ ((r : ℝ) + 2) ^ 2 * ((g * ((r : ℝ) + 1) ^ ν + 1) * δ r) := fun r ↦ by
    have := hδ0 r
    positivity
  have hT₁0 : 0 ≤ T₁ := tsum_nonneg hterm
  set T := T₁ + 1 with hT
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  set C₂ := A * T * (b₀ + 2 * Real.log z) + T * b₁ + 2 * T + (A * T) ^ 2 with hC₂
  refine ⟨A * T + C₂, by positivity, ?_⟩
  intro 𝔼 κ K _ _ _ _ p r _ hr S Φ d f h Y c' χ E₁ u hU hd hTh hhY hYN hh hhb hball
    hχ hχE hχe hu0 hu
    hus huz E₀ B
  have hαne : α ≠ 0 := hα0.ne'
  -- the radius after which all terms are taken
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((N : ℝ) + 2) ^ 2 * (((Fintype.card 𝔼 : ℝ) + 1) * δ N) ≤ 1 := by
    have h1 := hsum.tendsto_atTop_zero
    have h2 : (0 : ℝ) < 1 / ((Fintype.card 𝔼 : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := (h1.eventually (ge_mem_nhds h2)).exists
    refine ⟨N, ?_⟩
    have h3 : ((N : ℝ) + 2) ^ 2 * δ N ≤ 1 / ((Fintype.card 𝔼 : ℝ) + 1) := by
      refine le_trans ?_ hN
      have h4 := hδ0 N
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h4.le ?_) (sq_nonneg _)
      have : 0 ≤ g * ((N : ℝ) + 1) ^ ν := by positivity
      linarith
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hcomm := isCommutantNet_fermionNet hr
  have hballmono : ∀ R, ball S Y R ⊆ ball S Y (R + 1) := fun R ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ R))
  let KI (F : Finset K) := localIntertwiner d hU.isSelfAdjoint_term hh.isSelfAdjoint
    (integrable_spectralKernel le_rfl hw) (E₁ - E₀) F
  let F' (R : ℕ) : Finset K := if R < N then ball S Y R else Finset.univ
  let S' (R : ℕ) : Finset 𝔼 := if R < N then Y ∪ (ball S Y R).biUnion S else Finset.univ
  have hF'mono : ∀ R, F' R ⊆ F' (R + 1) := fun R ↦ by
    simp only [F']
    split_ifs with h1 h2 h2
    · exact hballmono R
    · exact Finset.subset_univ _
    · omega
    · exact subset_rfl
  have hS'mono : ∀ R, S' R ⊆ S' (R + 1) := fun R ↦ by
    simp only [S']
    split_ifs with h1 h2 h2
    · exact Finset.union_subset_union subset_rfl
        (Finset.biUnion_subset_biUnion_of_subset_left _ (hballmono R))
    · exact Finset.subset_univ _
    · omega
    · exact subset_rfl
  have hKmem : ∀ R, KI (F' R) ∈ (fermionNet hr).region (S' R) := fun R ↦ by
    refine localIntertwiner_mem_region _ _ _ _ hcomm hd (Y := Y) (fun k hk ↦ ?_) ?_ hhY
    · simp only [F', S'] at hk ⊢
      split_ifs at hk ⊢
      · exact (Finset.subset_biUnion_of_mem S hk).trans Finset.subset_union_right
      · exact Finset.subset_univ _
    · simp only [S']
      split_ifs
      · exact Finset.subset_union_left
      · exact Finset.subset_univ _
  -- the summands
  let θ : ℕ → ℂ := fun R ↦ if R = 0 then 0 else 1
  let D (R : ℕ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := KI (F' R) - θ R • KI (F' (R - 1))
  have hθ : ∀ R, ‖θ R‖ ≤ 1 := fun R ↦ by
    simp only [θ]
    split_ifs <;> simp
  have hDmem : ∀ R, D R ∈ fermionRegion p r (S' R) := fun R ↦ by
    have h1 : S' (R - 1) ⊆ S' R := by
      rcases R with _ | R
      · exact subset_rfl
      · exact hS'mono R
    exact sub_mem (hKmem R) (Subalgebra.smul_mem _ (fermionRegion_mono h1 (hKmem (R - 1))) _)
  have hDnorm : ∀ R, ‖D R‖ ≤ δ R := fun R ↦ by
    rcases R with _ | R
    · have h1 : D 0 = KI (F' 0) := by simp [D, θ]
      have h2 : δ 0 = A := by simp [δ, shellNorm, Real.zero_rpow hαne]
      rw [h1, h2]
      refine (norm_localIntertwiner_le _ _ _ _ _).trans ?_
      rw [hA]
      linarith
    · have h1 : D (R + 1) = KI (F' (R + 1)) - KI (F' R) := by simp [D, θ]
      rw [h1]
      by_cases hR : R < N
      · have h2 : F' R = ball S Y R := ite_eq_left hR
        have h3 := norm_localIntertwiner_sub_le hh.isSelfAdjoint hU hd hhY hhb
          (F := F' (R + 1)) (R := R) (h2 ▸ hF'mono R) (p := 1) le_rfl hw (E₁ - E₀)
        rw [← h2] at h3
        refine h3.trans ?_
        have h4 : filterLocalityConst 1 w (b * (2 * (Y.card * n))) 1 ≤ A := by
          have h5 : filterLocalityConst 1 w (b * (2 * (Y.card * n))) 1 ≤ P := by
            have h6 := filterL1_nonneg 1 w
            have h7 : (Y.card : ℝ) ≤ N₀ := by exact_mod_cast hYN
            rw [hP, filterLocalityConst, filterLocalityConst]
            gcongr
          rw [hA]
          linarith
        change _ ≤ A * Real.exp (-(c * ((R + 1 - 1 : ℕ) : ℝ) ^ α))
        rw [Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      · have h2 : F' (R + 1) = F' R := by
          simp only [F', ite_eq_right hR, ite_eq_right (show ¬R + 1 < N by omega)]
        rw [h2, sub_self, norm_zero]
        exact (hδ0 _).le
  have hsumD : ∀ M, ∑ R ∈ Finset.range (M + 1), D R = KI (F' M) := fun M ↦ by
    induction M with
    | zero => simp [D, θ]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      simp [D, θ]
  -- the mean energies
  have hDe : ∀ R, ∀ i, potentialEnergy (fun x : 𝔼 → κ ↦ u (x i)) (D R χ) ≤
      ENNReal.ofReal (b₁ * δ R) := fun R i ↦
    potentialEnergy_localIntertwiner_sub_le hTh hJ hh hhb (F' R) (F' (R - 1)) i hs hχ (hχe i) hc₀ hu
      le_rfl hw (E₁ - E₀) (hθ R) (shellNorm_le hA0.le hc0.le α R) rfl (hDnorm R)
  have hχ₀ : ∀ i, potentialEnergy (fun x : 𝔼 → κ ↦ u (x i)) χ ≤ ENNReal.ofReal b₀ := fun i ↦ by
    refine (potentialEnergy_le_of_tails hc₀ hu (T := τ) fun M ↦ ?_).trans ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_cut_height_le_heightWeight hs.le M χ).trans
        (mul_le_mul_of_nonneg_left (hχe i _) (Real.exp_pos _).le)) 2
    · rw [hχ, one_pow, ← ENNReal.ofReal_tsum_of_nonneg (fun M ↦ by positivity) hτsum,
        ← ENNReal.ofReal_add zero_le_one (tsum_nonneg fun M ↦ by positivity),
        ← ENNReal.ofReal_mul hc₀]
  -- the sum of the weights
  have hTsum : ∑ R ∈ Finset.range (N + 1), ((R : ℝ) + 2) ^ 2 * (((S' R).card + 1) * δ R) ≤ T := by
    rw [Finset.sum_range_succ]
    refine add_le_add ((Finset.sum_le_sum fun R hR ↦ ?_).trans
      (hsum.sum_le_tsum _ fun R _ ↦ hterm R)) ?_
    · have h1 : S' R = Y ∪ (ball S Y R).biUnion S := ite_eq_left (Finset.mem_range.1 hR)
      have h2 := hδ0 R
      rw [h1]
      gcongr
      exact hball R
    · have h1 : S' N = Finset.univ := ite_eq_right (lt_irrefl N)
      rw [h1, Finset.card_univ]
      exact hN
  have key := signedEntropy_sum_apply_le (w := fun _ ↦ u) (fun _ ↦ hu0) hz (fun _ ↦ hus)
    (fun _ ↦ huz) hr B (N := N + 1) hDmem hδ0 hDnorm (fun R ↦ shellNorm_le hA0.le hc0.le α R) hb₀0
    hb₁0 hTsum hχ hχ₀ fun R _ i _ ↦ hDe R i
  -- the sum is the filtered vector
  have hKχ : ∑ R ∈ Finset.range (N + 1), D R χ =
      (flowOn d hU.isSelfAdjoint_term Finset.univ).filterVec (spectralKernel 1 w) E₀ χ := by
    have h1 : F' N = Finset.univ := ite_eq_right (lt_irrefl N)
    rw [← sum_apply, hsumD, h1]
    refine UnitaryFlow.relativeFilter_apply_of_mem_graph _ _ _ ?_ E₀
    have hT := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hU.isSelfAdjoint_term Finset.univ
    have h2 := UnitaryFlow.perturb_add (diagonalFlow d) (isSymmetric_of_isSelfAdjoint hT)
      (isSymmetric_of_isSelfAdjoint hh.isSelfAdjoint)
      (isSymmetric_of_isSelfAdjoint (hT.add hh.isSelfAdjoint))
    rw [flowOnAdd, flowOn, ← h2]
    exact (mem_graph_diagonalAddFlow (hT.add hh.isSelfAdjoint)).2 hχE
  rw [hKχ] at key
  refine key.trans ?_
  have hAT : 0 ≤ A * T := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  calc _ ≤ ENNReal.ofReal (A * T + C₂) * signedEntropy p r χ B + ENNReal.ofReal (A * T + C₂) :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hC₂0)) _)
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hAT))
    _ = _ := (mul_add_one _ _).symm

end LocalCutoff

end LGT

end
