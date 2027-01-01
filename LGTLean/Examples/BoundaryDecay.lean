/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpaceTimeOrder
import LGTLean.Net.JoinedExcess

/-!
# The decay of the effect of a time slice

The Ising model on the torus `Π_i ℤ/L_i` with couplings `t_i` that depend on the direction
(`LGTLean/Examples/AnisotropicIsing.lean`), with the finite criterion `φ(S, x₀) ≤ 1/2` for one set
`S` in a torus with the sides `M_i ≤ L_i`. Let the spins be `+1` on the hyperplane `v_i = 0`.

* The mean of `σ_x` is at most `2^{-n}` if `n (M_i + 1) ≤ |x_i|` (`LGT.Ising.plusMean_slice_le`).
* The fixed spins change the correlation of `σ_x` with any other spin by at most `2^{-n}`
  (`LGT.Ising.excess_slice_le`).

* **Circles of different lengths** (`LGT.Ising.mean_circle_le`). On `(ℤ/l)² × ℤ/N` the correlation
  of two points far from the time zero is at most `2^{-n}` plus that of the same points on a longer
  circle in time.

The last statement is the step of section 4 of `docs/conjectures/toric_code_critical_point.md`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M L : ι → ℕ} [∀ i, NeZero (M i)]
  [∀ i, NeZero (L i)]

/-- The hyperplane `v_i = 0`. -/
def slice (L : ι → ℕ) [∀ i, NeZero (L i)] (i : ι) : Finset (Box L) := univ.filter fun v ↦ v i = 0

/-- **The effect of fixed spins on a hyperplane decays exponentially**, with constants that depend
on the sides of the box of the criterion only. -/
theorem plusMean_slice_le {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (hML : ∀ i, M i ≤ L i) {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M}
    (hx₀ : x₀ ∈ S) (h : exitWeight M t S x₀ ≤ 1 / 2) (i : ι) (n : ℕ) (x : Box L)
    (hx : n * (M i + 1) ≤ torusDist (x i) 0) :
    plusMean (bsrc L) (bdst L) (dirCoupling L t) (slice L i) x ≤ (1 / 2) ^ n := by
  have ht' : ∀ e, 0 ≤ dirCoupling L t e := fun e ↦ ht e.2
  have ht1' : ∀ e, dirCoupling L t e ≤ 1 := fun e ↦ ht1 e.2
  have hb₀ : (0 : Box L) ∈ slice L i := mem_filter.2 ⟨mem_univ _, rfl⟩
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    exact (plusMean_mem_Icc ht' ht1' hb₀ x).2
  | succ n ih =>
    set w : Box L := fun i ↦ x i - ((x₀ i).val : ZMod (L i)) with hw
    have hwx : boxTo M L w x₀ = x := funext fun i ↦ by rw [boxTo, hw]; ring
    set S' := S.image (boxTo M L w) with hS'
    have hxS : x ∈ S' := by rw [← hwx]; exact mem_image_of_mem _ hx₀
    have hdiam : ∀ v ∈ S', torusDist (x i) (v i) ≤ M i := fun v hv ↦ by
      obtain ⟨u, -, rfl⟩ := mem_image.1 hv
      rw [← hwx]
      exact torusDist_boxTo_le w x₀ u i
    have h7 : (n + 1) * (M i + 1) = n * (M i + 1) + (M i + 1) := by ring
    have hdis : Disjoint S' (slice L i) := disjoint_left.2 fun v hv hv0 ↦ by
      have h1 := hdiam v hv
      rw [(mem_filter.1 hv0).2] at h1
      omega
    refine (plusMean_le_sum_leaving ht' hdis hb₀ hxS).trans ?_
    have hin : ∀ e, 0 ≤ Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t) e ∧
        Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t) e ≤ 1 := fun e ↦ by
      unfold Ising.inner
      split_ifs
      · exact ⟨ht' e, ht1' e⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have h3 : ∀ e ∈ leaving (bsrc L) (bdst L) S', dirCoupling L t e *
        (mean (bsrc L) (bdst L) (Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t))
            (fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S' e} σ) *
          plusMean (bsrc L) (bdst L) (dirCoupling L t) (slice L i)
            (outEnd (bsrc L) (bdst L) S' e)) ≤
        t e.2 * mean (bsrc L) (bdst L) (Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t))
            (fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S' e} σ) * (1 / 2) ^ n := by
      intro e he
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ht' e)
        (mean_nonneg (fun e ↦ (hin e).1) (fun e ↦ (hin e).2)
          ((isPositive_spin _).mul (isPositive_spin _))))
      refine ih _ ?_
      have h4 := hdiam _ (mem_of_mem_leaving he)
      have h5 := torusDist_outEnd_le S' x i e
      have h6 := torusDist_triangle (x i) (outEnd (bsrc L) (bdst L) S' e i) 0
      omega
    refine (sum_le_sum h3).trans ?_
    rw [← sum_mul, pow_succ, mul_comm ((1 / 2 : ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h8 := exitWeight_copy hML w hS t hx₀
    rw [hwx] at h8
    change exitWeight L t S' x ≤ 1 / 2
    rw [h8]
    exact h

/-- The mean with fixed spins in random clusters. -/
theorem plusMean_eq_clusterMean {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {src dst : E → V} {t a : E → ℝ} (ht : ∀ e, t e < 1)
    (ha : ∀ e, a e * (1 - t e) = 2 * t e) (B : Finset V) (x : V) :
    plusMean src dst t B x = clusterMean src dst a (plus B) (at' x) := by
  classical
  have hP : (∏ e, (1 - t e)) ≠ 0 := (prod_pos fun e _ ↦ sub_pos.2 (ht e)).ne'
  have key : ∀ f : (V → ℤˣ) → ℝ, ∑ σ with σ ∈ plus B, f σ * Ising.weight src dst t σ =
      (∏ e, (1 - t e)) * spinSum src dst a (plus B) f := fun f ↦ by
    have h1 := spinSum_top_eq (src := src) (dst := dst) ha fun σ ↦ if σ ∈ plus B then f σ else 0
    have h2 : spinSum src dst a ⊤ (fun σ ↦ if σ ∈ plus B then f σ else 0) =
        spinSum src dst a (plus B) f := by
      rw [spinSum, spinSum, sum_filter, sum_filter]
      refine sum_congr rfl fun σ _ ↦ ?_
      by_cases h : σ ∈ plus B <;> simp [h]
    rw [← h2, h1, sum_filter]
    exact sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
  have h1 := key fun σ ↦ ((σ x : ℤ) : ℝ)
  have h2 := key fun _ ↦ 1
  simp only [one_mul] at h2
  rw [plusMean, clusterMean_eq_spinSum, h1, h2, mul_div_mul_left _ _ hP]
  rfl

/-- The probability to be joined to a hyperplane. -/
theorem joined_slice_le {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hML : ∀ i, M i ≤ L i)
    {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S)
    (h : exitWeight M (fun i ↦ GroupElement.closedWeight (α i)) S x₀ ≤ 1 / 2) (i : ι) (n : ℕ)
    (x : Box L) (hx : n * (M i + 1) ≤ torusDist (x i) 0) :
    clusterMean (bsrc L) (bdst L) (dirCoupling L α) (plus (slice L i)) (at' x) ≤ (1 / 2) ^ n := by
  have h1 := plusMean_eq_clusterMean (src := bsrc L) (dst := bdst L)
    (t := dirCoupling L fun i ↦ GroupElement.closedWeight (α i)) (a := dirCoupling L α)
    (fun e ↦ GroupElement.closedWeight_lt_one (hα e.2))
    (fun e ↦ GroupElement.mul_one_sub_closedWeight (hα e.2)) (slice L i) x
  rw [← h1]
  exact plusMean_slice_le (fun i ↦ GroupElement.closedWeight_nonneg (hα i))
    (fun i ↦ (GroupElement.closedWeight_lt_one (hα i)).le) hML hS hx₀ h i n x hx

/-- **The fixed spins on a hyperplane change the correlations far away by an exponentially small
amount.** -/
theorem excess_slice_le {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hML : ∀ i, M i ≤ L i)
    {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S)
    (h : exitWeight M (fun i ↦ GroupElement.closedWeight (α i)) S x₀ ≤ 1 / 2) (i : ι) (n : ℕ)
    (x y : Box L) (hx : n * (M i + 1) ≤ torusDist (x i) 0) :
    excess (bsrc L) (bdst L) (dirCoupling L α) (plus (slice L i)) ⊤ (at' x * at' y) ≤
      (1 / 2) ^ n := by
  have h1 := excess_pair_le (src := bsrc L) (dst := bdst L) (a := dirCoupling L α)
    (fun e ↦ hα e.2) (slice L i) x y
  refine h1.trans ?_
  exact joined_slice_le hα hML hS hx₀ h i n x hx
/-! ### Circles in time of different lengths -/

section Circles

open GroupElement

variable {l N N' : ℕ} [NeZero l] [NeZero N] [NeZero N']

/-- The map of the times `0, …, N - 1` to a longer circle. -/
def longer (l N N' : ℕ) [NeZero N] (v : Box (sides l N)) : Box (sides l N')
  | none => ((ZMod.val (n := N) (v none) : ℕ) : ZMod N')
  | some μ => v (some μ)

/-- The slice at the time zero cuts the circle, and what is left is a part of a longer one. -/
theorem isCopy_longer (hN : N ≤ N') :
    IsCopy (bsrc (sides l N)) (bdst (sides l N)) (bsrc (sides l N')) (bdst (sides l N'))
      (slice (sides l N) none)ᶜ (longer l N N') fun e ↦ (longer l N N' e.1, e.2) := by
  have hinj : Function.Injective (longer l N N') := fun u v h ↦ by
    funext i
    rcases i with - | μ
    · have h1 : ((ZMod.val (n := N) (u none) : ℕ) : ZMod N') =
          (ZMod.val (n := N) (v none) : ℕ) := congrFun h none
      exact ZMod.val_injective N (natCast_inj_of_lt hN (ZMod.val_lt _) (ZMod.val_lt _) h1)
    · exact congrFun h (some μ)
  have hstep : ∀ (u v : Box (sides l N)) (i : Option (Fin 2)), u ∉ slice (sides l N) none →
      (longer l N N' u = longer l N N' v + Pi.single i 1 ↔ u = v + Pi.single i 1) :=
    fun u v i hu ↦ by
      have hu0 : 1 ≤ ZMod.val (n := N) (u none) := Nat.one_le_iff_ne_zero.2 fun h ↦
        hu (mem_filter.2 ⟨mem_univ _, (ZMod.val_eq_zero (n := N) _).1 h⟩)
      have ht0 : ∀ z' z : ZMod N, 1 ≤ z'.val →
          ((z'.val : ZMod N') = (z.val : ZMod N') + 1 ↔ z' = z + 1) := fun z' z hz ↦ by
        rw [natCast_eq_add_one_iff hN hz (ZMod.val_lt _) (ZMod.val_lt _),
          ← natCast_eq_add_one_iff le_rfl hz (ZMod.val_lt _) (ZMod.val_lt _),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have ht : ∀ z : ZMod N, ((ZMod.val (n := N) (u none) : ℕ) : ZMod N') =
          (ZMod.val z : ℕ) + 1 ↔ @Eq (ZMod N) (u none) (z + 1) := fun z ↦ ht0 _ z hu0
      have ht' : ∀ z : ZMod N, ((ZMod.val (n := N) (u none) : ℕ) : ZMod N') =
          (ZMod.val z : ℕ) ↔ @Eq (ZMod N) (u none) z := fun z ↦
        ⟨fun h ↦ ZMod.val_injective N (natCast_inj_of_lt hN (ZMod.val_lt _) (ZMod.val_lt _) h),
          fun h ↦ by rw [h]⟩
      constructor
      · intro h
        funext j
        have h1 := congrFun h j
        rcases j with - | μ
        · rw [Pi.add_apply] at h1 ⊢
          by_cases hi : i = none
          · subst hi
            rw [Pi.single_eq_same] at h1 ⊢
            exact (ht (v none)).1 h1
          · rw [Pi.single_eq_of_ne (Ne.symm hi), add_zero] at h1 ⊢
            exact (ht' (v none)).1 h1
        · rw [Pi.add_apply] at h1 ⊢
          by_cases hi : i = some μ
          · subst hi
            rw [Pi.single_eq_same] at h1 ⊢
            exact h1
          · rw [Pi.single_eq_of_ne (Ne.symm hi), add_zero] at h1 ⊢
            exact h1
      · intro h
        funext j
        have h1 := congrFun h j
        rcases j with - | μ
        · rw [Pi.add_apply] at h1 ⊢
          by_cases hi : i = none
          · subst hi
            rw [Pi.single_eq_same] at h1 ⊢
            exact (ht (v none)).2 h1
          · rw [Pi.single_eq_of_ne (Ne.symm hi), add_zero] at h1 ⊢
            exact (ht' (v none)).2 h1
        · rw [Pi.add_apply] at h1 ⊢
          by_cases hi : i = some μ
          · subst hi
            rw [Pi.single_eq_same] at h1 ⊢
            exact h1
          · rw [Pi.single_eq_of_ne (Ne.symm hi), add_zero] at h1 ⊢
            exact h1
  refine ⟨hinj.injOn, fun ⟨u, i⟩ ⟨v, j⟩ _ _ h ↦ ?_, fun ⟨v, i⟩ he ↦ ⟨rfl, ?_⟩,
    fun ⟨v', i⟩ ⟨h1, h2⟩ ↦ ?_⟩
  · rw [Prod.mk.injEq] at h
    exact Prod.ext (hinj h.1) h.2
  · exact ((hstep (v + Pi.single i 1) v i (mem_compl.1 he.2)).2 rfl).symm
  · obtain ⟨v, hv, h0⟩ := mem_image.1 h1
    change _ = v' at h0
    subst h0
    obtain ⟨u, hu, h3⟩ := mem_image.1 h2
    have h4 := (hstep u v i (mem_compl.1 hu)).1 h3
    exact ⟨(v, i), ⟨hv, by change v + Pi.single i 1 ∈ _; rw [← h4]; exact hu⟩, rfl⟩

/-- **The correlations on circles in time of different lengths** `N ≤ N'` differ by an exponentially
small amount: for two points far from the slice at the time zero. -/
theorem mean_circle_le {t : Option (Fin 2) → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (hN : N ≤ N') {M : Option (Fin 2) → ℕ} [∀ i, NeZero (M i)] (hML : ∀ i, M i ≤ sides l N i)
    {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M} (hx₀ : x₀ ∈ S)
    (h : exitWeight M t S x₀ ≤ 1 / 2) (n : ℕ) {x y : Box (sides l N)}
    (hx : n * (M none + 1) ≤ torusDist (x none) 0) (hx1 : x ∉ slice (sides l N) none)
    (hy1 : y ∉ slice (sides l N) none) :
    mean (bsrc _) (bdst _) (dirCoupling (sides l N) t) (fun σ ↦ spin {x} σ * spin {y} σ) ≤
      (1 / 2) ^ n + mean (bsrc _) (bdst _) (dirCoupling (sides l N') t) fun σ ↦
        spin {longer l N N' x} σ * spin {longer l N N' y} σ := by
  classical
  set α : Option (Fin 2) → ℝ := fun i ↦ openWeight (t i) with hα
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ openWeight_nonneg (ht i) (ht1 i)
  have hαt : ∀ e : Box (sides l N) × Option (Fin 2), dirCoupling (sides l N) α e *
      (1 - dirCoupling (sides l N) t e) = 2 * dirCoupling (sides l N) t e := fun e ↦
    div_mul_cancel₀ _ (sub_pos.2 (ht1 e.2)).ne'
  have hclosed : (fun i ↦ closedWeight (α i)) = t := funext fun i ↦ closedWeight_openWeight (ht1 i)
  set B := slice (sides l N) none with hB
  have h1 := mean_pair_eq_clusterMean (src := bsrc (sides l N)) (dst := bdst (sides l N))
    (t := dirCoupling (sides l N) t) (a := dirCoupling (sides l N) α) (fun e ↦ ht1 e.2) hαt x y
  have h2 := excess_nonneg (src := bsrc (sides l N)) (dst := bdst (sides l N))
    (a := dirCoupling (sides l N) α) (D := ⊤) (D' := plus B) (fun e ↦ hα0 e.2) le_top
    (at' x * at' y)
  have h3 := clusterMean_pair_le (src := bsrc (sides l N)) (dst := bdst (sides l N))
    (a := dirCoupling (sides l N) α) (fun e ↦ hα0 e.2) B x y
  have h4 := joined_slice_le (L := sides l N) hα0 hML hS hx₀ (by rw [hclosed]; exact h) none n x hx
  have h5 := mean_pair_eq_clusterMean (src := bsrc (sides l N)) (dst := bdst (sides l N))
    (t := Ising.inner (bsrc _) (bdst _) Bᶜ (dirCoupling (sides l N) t))
    (a := Ising.inner (bsrc _) (bdst _) Bᶜ (dirCoupling (sides l N) α)) (fun e ↦ by
      unfold Ising.inner
      split_ifs
      exacts [ht1 e.2, zero_lt_one]) (fun e ↦ by
      unfold Ising.inner
      split_ifs
      · exact hαt e
      · ring) x y
  have h6 := mean_copy (isCopy_longer (l := l) hN) (t := dirCoupling (sides l N) t)
    (t' := dirCoupling (sides l N') t) (fun _ _ ↦ rfl) (mem_compl.2 hx1) (mem_compl.2 hy1)
  have h7 : mean (bsrc _) (bdst _) (Ising.inner (bsrc _) (bdst _)
      (Bᶜ.image (longer l N N')) (dirCoupling (sides l N') t)) (fun σ ↦
        spin {longer l N N' x} σ * spin {longer l N N' y} σ) ≤
      mean (bsrc _) (bdst _) (dirCoupling (sides l N') t) fun σ ↦
        spin {longer l N N' x} σ * spin {longer l N N' y} σ := by
    refine mean_mono (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ht1 e.2)
      ((isPositive_spin _).mul (isPositive_spin _)) <;> unfold Ising.inner <;> split_ifs
    exacts [ht e.2, le_rfl, le_rfl, ht e.2]
  rw [excess] at h2
  rw [← h5, h6] at h3
  rw [h1]
  linarith

end Circles

end LGT.Ising

end
