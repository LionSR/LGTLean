/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumIndex

/-!
# Convergence of lists of energies to a discrete limit

For each `i` let `T i` be a finite list of real numbers, and let `Q : ℤ^D → ℝ`.
`IsLatticeEnergyLimit T Q` says that `∑_j f (T i j) → ∑_{z ∈ ℤ^D} f (Q z)` for every `f` with
`|f x| ≤ C e^{-t x}` for some `t > 0` that is continuous at all numbers `Q z`. In the application
`T i` lists the energies on the torus of period `L = P i`, above the lowest and in units of
`(2π/L)²`, and `Q z` is the limit at the momentum `2π z / L`. The exponential functions are allowed
as `f`, and so are the indicator functions of `(-∞, b]` for `b` different from all `Q z`.

The limit is proved from the convergence at each fixed `z` and a lower bound `a |z|²` of all
energies at the momentum `2π z / L`, which allows the limit under the sum.

## Main definitions

* `LGT.IsLatticeEnergyLimit`.

## Main results

* `LGT.isLatticeEnergyLimit_of_grid`: the criterion.
* `LGT.IsLatticeEnergyLimit.heat`: convergence of `∑_j e^{-t T i j}`.
* `LGT.IsLatticeEnergyLimit.count`: the number of entries `≤ b` is eventually constant.
-/

open Filter Topology Set Real

noncomputable section

namespace LGT

variable {D n : ℕ} {d : ℕ → ℕ} {T : ∀ i, Fin (d i) → ℝ}
    {Q : (Fin D → ℤ) → ℝ}

/-- For every `f` with `|f x| ≤ C e^{-t x}`, `C, t > 0`, that is continuous at all numbers `Q z`,
the sum `∑_z f (Q z)` converges absolutely and is the limit of `∑_j f (T i j)`. -/
def IsLatticeEnergyLimit (T : ∀ i, Fin (d i) → ℝ) (Q : (Fin D → ℤ) → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) {C t : ℝ}, 0 < C → 0 < t →
    (∀ x, ‖f x‖ ≤ C * Real.exp (-(t * x))) →
    (∀ z, ContinuousAt f (Q z)) →
    Summable (fun z ↦ f (Q z)) ∧
    Tendsto (fun i ↦ ∑ j, f (T i j)) atTop (𝓝 (∑' z, f (Q z)))

/-- For every `t > 0`, `∑_j e^{-t T i j}` converges to `∑_z e^{-t Q z}`. -/
theorem IsLatticeEnergyLimit.heat (h : IsLatticeEnergyLimit T Q) {t : ℝ} (ht : 0 < t) :
    Summable (fun z ↦ Real.exp (-(t * Q z))) ∧
    Tendsto (fun i ↦ ∑ j, Real.exp (-(t * T i j))) atTop
      (𝓝 (∑' z, Real.exp (-(t * Q z)))) := by
  refine h (fun x ↦ Real.exp (-(t * x))) zero_lt_one ht (fun x ↦ ?_) (fun z ↦ by fun_prop)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]

private theorem tendsto_test_of_exp_bound {f : ℝ → ℝ} {C t : ℝ} (ht : 0 < t)
    (hf : ∀ x, ‖f x‖ ≤ C * Real.exp (-(t * x))) : Tendsto f atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ ↦ -(t * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ht)
  apply squeeze_zero_norm' (Eventually.of_forall hf)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp he).const_mul C

/-- Let `G i k → a k` for finitely many `k`, with `a j` strictly the least, and let `m i → a j` and
`r i → 0⁺`. If `(G i j - m i) / r i² → y`, then `∑_k f ((G i k - m i) / r i²) → f y` for every `f`
that tends to zero at infinity and is continuous at `y`, because the terms with `k ≠ j` escape to
infinity. -/
theorem tendsto_sum_at_index {a : Fin n → ℝ} {j : Fin n} {G : ℕ → Fin n → ℝ} {r m : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] 0)) (hm : Tendsto m atTop (𝓝 (a j)))
    (hj : ∀ k, k ≠ j → a j < a k) (hG : ∀ k, Tendsto (fun i ↦ G i k) atTop (𝓝 (a k)))
    {y : ℝ} (hy : Tendsto (fun i ↦ (G i j - m i) / r i ^ 2) atTop (𝓝 y))
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hc : ContinuousAt f y) :
    Tendsto (fun i ↦ ∑ k, f ((G i k - m i) / r i ^ 2)) atTop (𝓝 (f y)) := by
  have h : f y = ∑ k : Fin n, if k = j then f y else 0 := by simp
  rw [h]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  split_ifs with hk
  · subst k
    exact hc.tendsto.comp hy
  have hi := hr.inv_tendsto_nhdsGT_zero
  have hsq : Tendsto (fun i ↦ (r i ^ 2)⁻¹) atTop atTop := by
    simp_rw [← inv_pow]
    simpa only [sq, Pi.inv_apply] using hi.atTop_mul_atTop₀ hi
  simp_rw [div_eq_mul_inv]
  exact hf.comp (((hG k).sub hm).pos_mul_atTop (sub_pos.mpr (hj k hk)) hsq)

/-- **A criterion for the discrete limit.** Let the list `T i` consist of the levels `G i` at all
momenta of the torus of period `P i → ∞`. If these levels are at least `a |z|²` at the momentum
`2π z / P i`, `a > 0`, and for each fixed `z` and each `f` that tends to zero at infinity and is
continuous at `Q z` the sum of `f` over the levels at this momentum converges to `f (Q z)`, then
`IsLatticeEnergyLimit T Q`. Without the lower bound, low levels could occur at momenta whose index
`z` tends to infinity. -/
theorem isLatticeEnergyLimit_of_grid {P : ℕ → ℕ} (hP : Tendsto P atTop atTop)
    {G : ℕ → (Fin D → ℝ) → Fin n → ℝ} {a : ℝ} (ha : 0 < a)
    (hs : ∀ i (f : ℝ → ℝ), ∑ j, f (T i j) =
      ∑ p : Fin D → Fin (P i), ∑ k, f (G i (centeredMomentum p) k))
    (hl : ∀ i (p : Fin D → Fin (P i)) k,
      a * intNorm (momentumIndex p) ^ 2 ≤ G i (centeredMomentum p) k)
    (he : ∀ z : Fin D → ℤ, ∀ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) →
      ContinuousAt f (Q z) →
      Tendsto (fun i ↦ ∑ k, f (G i ((2 * π / P i) • fun j ↦ (z j : ℝ)) k))
        atTop (𝓝 (f (Q z)))) :
    IsLatticeEnergyLimit T Q := by
  intro f C t hC ht hf hc
  let A (i : ℕ) (z : Fin D → ℤ) := ∑ k, f (G i ((2 * π / P i) • fun j ↦ (z j : ℝ)) k)
  let U (i : ℕ) := (Set.range (momentumIndex (D := D) (L := P i))).indicator (A i)
  let b := t * a
  have hb : 0 < b := mul_pos ht ha
  have htend (z) : Tendsto (fun i ↦ U i z) atTop (𝓝 (f (Q z))) :=
    (he z f (tendsto_test_of_exp_bound ht hf) (hc z)).congr'
      ((eventually_mem_range_momentumIndex hP z).mono fun _ hz ↦
        (Set.indicator_of_mem hz _).symm)
  let M := (n : ℝ) * (C * Real.exp b)
  have hM : 0 ≤ M := by unfold M; positivity
  have hbound (i z) : ‖U i z‖ ≤ M * Real.exp (-(b * intNorm z)) := by
    by_cases hz : z ∈ Set.range (momentumIndex (L := P i))
    · obtain ⟨p, rfl⟩ := hz
      unfold U
      rw [Set.indicator_of_mem (Set.mem_range_self p)]
      unfold A
      rw [← centeredMomentum_eq_smul]
      refine (norm_sum_le _ _).trans ?_
      unfold M
      conv_rhs =>
        rw [mul_assoc, ← nsmul_eq_mul, ← Fintype.card_fin n, ← Finset.card_univ,
          ← Finset.sum_const]
      refine Finset.sum_le_sum fun k _ ↦ (hf _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have h := mul_le_mul_of_nonneg_left (hl i p k) ht.le
      have h' := mul_nonneg hb.le (sq_nonneg (intNorm (momentumIndex p) - 1))
      have h'' := mul_nonneg hb.le (intNorm_nonneg (momentumIndex p))
      unfold b at *
      linarith only [h, h', h'']
    · unfold U
      rw [Set.indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hsum := (summable_exp_neg_intNorm (D := D) hb).mul_left M
  refine ⟨Summable.of_norm_bounded hsum (fun z ↦ le_of_tendsto (htend z).norm
    (Eventually.of_forall fun i ↦ hbound i z)), ?_⟩
  refine (tendsto_tsum_of_dominated_convergence hsum htend
    (Eventually.of_forall hbound)).congr' (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [hs i f]
  exact (sum_centeredMomentum_eq_tsum (L := P i)
    (fun p ↦ ∑ k, f (G i p k))).symm

/-- Only finitely many `z` satisfy `Q z ≤ b`. -/
theorem IsLatticeEnergyLimit.finite (h : IsLatticeEnergyLimit T Q) (b : ℝ) :
    {z | Q z ≤ b}.Finite := by
  have ht := (h.heat zero_lt_one).1.tendsto_cofinite_zero
  have hl := eventually_cofinite.mp (ht.eventually_lt_const (Real.exp_pos (-b)))
  refine hl.subset fun z hz ↦ ?_
  change ¬ Real.exp (-(1 * Q z)) < Real.exp (-b)
  change Q z ≤ b at hz
  simpa only [one_mul, Real.exp_lt_exp, neg_lt_neg_iff, not_lt] using hz

/-- If no `Q z` is equal to `b`, then for all large `i` the number of entries `T i j ≤ b` is the
number of the `z` with `Q z ≤ b`. -/
theorem IsLatticeEnergyLimit.count (h : IsLatticeEnergyLimit T Q)
    {b : ℝ} (hb : ∀ z, Q z ≠ b) :
    ∀ᶠ i in atTop, {j | T i j ≤ b}.ncard = {z | Q z ≤ b}.ncard := by
  classical
  let f := (Iic b).indicator (1 : ℝ → ℝ)
  have hc (z) : ContinuousAt f (Q z) := by
    rcases lt_or_gt_of_ne (hb z) with hz | hz
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) _).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hz] with y hy
      exact indicator_of_mem (show y ∈ Iic b from le_of_lt hy) _
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) _).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hz] with y hy
      exact indicator_of_notMem (show y ∉ Iic b from not_le_of_gt hy) _
  have hf (x : ℝ) : ‖f x‖ ≤ Real.exp b * Real.exp (-(1 * x)) := by
    by_cases hx : x ≤ b
    · simp only [f, indicator_of_mem (show x ∈ Iic b from hx), Pi.one_apply, norm_one,
        one_mul, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    · rw [show f x = 0 from indicator_of_notMem hx _, norm_zero]
      positivity
  have ht := (h f (Real.exp_pos _) zero_lt_one hf hc).2
  have hs : ∑' z, f (Q z) = ({z | Q z ≤ b}.ncard : ℝ) := by
    have hu := h.finite b
    rw [tsum_eq_sum (s := hu.toFinset), Set.ncard_eq_toFinset_card _ hu]
    · refine (Finset.sum_congr rfl fun z hz ↦
        show f (Q z) = (1 : ℝ) from
          indicator_of_mem (show Q z ∈ Iic b from hu.mem_toFinset.mp hz) _).trans ?_
      simp
    · intro z hz
      exact indicator_of_notMem (show Q z ∉ Iic b from fun hy ↦ hz (hu.mem_toFinset.mpr hy)) _
  rw [hs] at ht
  have hn : Tendsto (fun i ↦ {j | T i j ≤ b}.ncard) atTop (𝓝 {z | Q z ≤ b}.ncard) := by
    refine Nat.isClosedEmbedding_coe_real.tendsto_nhds_iff.mpr (ht.congr fun i ↦ ?_)
    rw [Function.comp_apply, ← Set.fintypeCard_eq_ncard]
    simp [f, Set.indicator, Finset.sum_boole, Fintype.card_subtype]
  exact hn.eventually (show ∀ᶠ n in 𝓝 {z | Q z ≤ b}.ncard, n = {z | Q z ≤ b}.ncard by
    simp [nhds_discrete])

/-- If `r i → b` and no `Q z` is equal to `b`, then for all large `i` the number of entries
`T i j ≤ r i` is the number of the `z` with `Q z ≤ b`. -/
theorem IsLatticeEnergyLimit.count_of_tendsto (h : IsLatticeEnergyLimit T Q)
    {r : ℕ → ℝ} {b : ℝ} (hr : Tendsto r atTop (𝓝 b)) (hb : ∀ z, Q z ≠ b) :
    ∀ᶠ i in atTop, {j | T i j ≤ r i}.ncard = {z | Q z ≤ b}.ncard := by
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, Q z < b - ε ∨ b + ε < Q z := by
    have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ {z | Q z ≤ b + 1}, ε < |Q z - b| := by
      rw [(h.finite _).eventually_all]
      exact fun z _ ↦ mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hb z))))
    filter_upwards [hu, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hε hε'
    intro z
    by_cases hz : Q z ≤ b + 1
    · rcases lt_abs.mp (hε z hz) with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨ε, hq, hε⟩ := (he.and (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from
    self_mem_nhdsWithin)).exists
  change 0 < ε at hε
  have hm : {z | Q z ≤ b - ε} = {z | Q z ≤ b} := by
    ext z
    change Q z ≤ b - ε ↔ Q z ≤ b
    rcases hq z with hz | hz <;> constructor <;> intro <;> linarith
  have hp : {z | Q z ≤ b + ε} = {z | Q z ≤ b} := by
    ext z
    change Q z ≤ b + ε ↔ Q z ≤ b
    rcases hq z with hz | hz <;> constructor <;> intro <;> linarith
  have hl := h.count (b := b - ε) (fun z ↦ by rcases hq z with hz | hz <;> linarith)
  have hh := h.count (b := b + ε) (fun z ↦ by rcases hq z with hz | hz <;> linarith)
  filter_upwards [hl, hh, hr.eventually_const_lt (show b - ε < b by linarith),
    hr.eventually_lt_const (show b < b + ε by linarith)] with i hi hi' h₁ h₂
  rw [hm] at hi
  rw [hp] at hi'
  exact le_antisymm ((ncard_le_ncard (fun j hj ↦ le_trans hj h₂.le)).trans_eq hi')
    (hi.ge.trans (ncard_le_ncard fun j hj ↦ le_trans hj h₁.le))

/-- Let the energies `Y i j`, measured from `m i` in units of `(2π / P i)²`, converge to `Q`. If
`P i · r i → R` and no `Q z` is equal to `(R / 2π)²`, then for all large `i` the number of energies
up to `m i + r i²` is the number of the `z` with `Q z ≤ (R / 2π)²`. -/
theorem IsLatticeEnergyLimit.count_of_radius {P : ℕ → ℕ} [∀ i, NeZero (P i)]
    {Y : ∀ i, Fin (d i) → ℝ} {m r : ℕ → ℝ} {R : ℝ}
    (h : IsLatticeEnergyLimit (fun i j ↦ (Y i j - m i) / (2 * π / P i) ^ 2) Q)
    (hr : Tendsto (fun i ↦ P i * r i) atTop (𝓝 R))
    (hR : ∀ z, Q z ≠ (R / (2 * π)) ^ 2) :
    ∀ᶠ i in atTop, {j | Y i j ≤ m i + r i ^ 2}.ncard =
      {z | Q z ≤ (R / (2 * π)) ^ 2}.ncard := by
  filter_upwards [h.count_of_tendsto ((hr.div_const (2 * π)).pow 2) hR] with i hi
  refine Eq.trans (congrArg Set.ncard ?_) hi
  ext j
  have hp : (0 : ℝ) < P i := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (P i * r i / (2 * π)) ^ 2 * (2 * π / P i) ^ 2 = r i ^ 2 := by
    rw [← mul_pow]
    field_simp
  change Y i j ≤ m i + r i ^ 2 ↔
    (Y i j - m i) / (2 * π / P i) ^ 2 ≤ (P i * r i / (2 * π)) ^ 2
  rw [div_le_iff₀ (by positivity), he, sub_le_iff_le_add']

end LGT
