/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainHeatBath
import LGTLean.Net.HeatBathEntropy

/-!
# Approximate tensorization of entropy on a chain

A bounded cut smooths arbitrary density ratios in one step. For short windows a scalar
truncation controls the entropy of each martingale increment by the entropy at one site
and a logarithmic multiple of the variance of the square root. On long chains, use an
overlap of order `d r (1 + log r)`. Smoothing at one end and maximal correlation decay
through the overlap make the entropy error summable, independently of chain length.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath

namespace divergence

variable {x y z r : ℝ}

/-- At a bounded likelihood ratio the quadratic error is controlled by entropy. -/
theorem standardized_sq_le (hy : 0 < y) (hz : 0 < z) (hr : 1 ≤ r)
    (h : y ≤ r ^ 2 * z) :
    ((y - z) / Real.sqrt z) ^ 2 ≤ 4 * r ^ 2 * divergence y z := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs : Real.sqrt y ≤ r * Real.sqrt z :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hz.le]; exact h⟩)
  have hu : ((Real.sqrt y + Real.sqrt z) / Real.sqrt z) ^ 2 ≤ (2 * r) ^ 2 := by
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg z]
  have he : y - z = (Real.sqrt y + Real.sqrt z) * (Real.sqrt y - Real.sqrt z) := by
    rw [← sq_sub_sq, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
  rw [he, mul_div_right_comm, mul_pow, show 4 * r ^ 2 = (2 * r) ^ 2 by ring]
  exact mul_le_mul hu (sqrt_le hy hz) (_root_.sq_nonneg _) (_root_.sq_nonneg _)

/-- A logarithmic cost for the initial variance bound. When `x / z` is too large for
this estimate, its entropy is already visible in the comparison with `y`. -/
theorem truncated_triangle (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 1 ≤ r)
    (h : y ≤ r ^ 2 * z) :
    divergence x z ≤ 2 * divergence x y +
      8 * (1 + 2 * Real.log r) * (Real.sqrt x - Real.sqrt z) ^ 2 := by
  have hr0 := zero_lt_one.trans_le hr
  have hl := Real.log_nonneg hr
  by_cases hh : 2 * (1 + 2 * Real.log r) ≤ Real.log x - Real.log z
  · have h₁ := Real.log_le_log hy h
    rw [Real.log_mul (by positivity) hz.ne', Real.log_pow] at h₁
    push_cast at h₁
    have he : z ≤ x := (Real.log_le_log_iff hz hx).mp (by linarith)
    apply le_add_of_le_of_nonneg _ (by positivity)
    unfold divergence
    nlinarith only [he, hy, mul_le_mul_of_nonneg_left hh hx.le,
      mul_le_mul_of_nonneg_left h₁ hx.le]
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (nonneg hx hy)) ?_
  let a := Real.sqrt x
  let b := Real.sqrt z
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx.le
  have hb2 : b ^ 2 = z := Real.sq_sqrt hz.le
  change divergence x z ≤ _ * (a - b) ^ 2
  by_cases hm : 2 * b ≤ a
  · have h' : x ≤ 4 * (a - b) ^ 2 := by nlinarith
    unfold divergence
    have hzx : z ≤ x := by nlinarith
    nlinarith only [hzx, mul_le_mul_of_nonneg_left (le_of_not_ge hh) hx.le,
      mul_le_mul_of_nonneg_left h' (show 0 ≤ 1 + 2 * Real.log r by positivity)]
  · have hlog : Real.log x - Real.log z ≤ 2 * (a / b - 1) := by
      have hu := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hu
      unfold a b at hu
      rw [Real.log_sqrt hx.le, Real.log_sqrt hz.le] at hu
      unfold a b
      linarith
    calc
      divergence x z ≤ x * (2 * (a / b - 1)) - x + z := by
        unfold divergence
        gcongr
      _ = (2 * a / b + 1) * (a - b) ^ 2 := by
        rw [← ha2, ← hb2]
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (_root_.sq_nonneg _)
        have : 2 * a / b ≤ 4 := (div_le_iff₀ hb).mpr (by linarith)
        linarith

end divergence

namespace Weight

variable {E G : Type*} [TopologicalSpace G] [DecidableEq E] [Fintype E]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] {W : Weight E G}
  {A B : Finset E} {r b : ℝ} {T : ℕ → Finset E} {d : ℕ}

omit [DecidableEq E] [T2Space G] in
/-- Local entropy truncation against an intermediate law with a bounded ratio. -/
theorem rel_truncated_triangle (W X Y Z : Weight E G) (hr : 1 ≤ r)
    (hy : Y.val ≤ r ^ 2 • Z.val) :
    W.rel μ X Z ≤ 2 * W.rel μ X Y +
      8 * (1 + 2 * Real.log r) * W.sq μ (X.root - Z.root) := by
  unfold rel
  change _ ≤ (2 : ℝ) • W.mass μ _ + (8 * (1 + 2 * Real.log r) : ℝ) •
    W.mass μ ((X.root - Z.root) ^ 2)
  rw [← map_smul, ← map_smul, ← map_add]
  exact W.mass_mono μ fun x ↦ divergence.truncated_triangle (X.pos x) (Y.pos x) (Z.pos x)
    hr (hy x)

/-- Only the Hellinger cost of the conditional averages enters the error. -/
theorem Cut.entropy_split_of_hellinger (h : W.Cut B A r) (hr : 1 ≤ r) (F : Weight E G) :
    W.entropy μ (B ∪ A) F ≤ W.entropy μ B F + 2 * W.entropy μ A F +
      8 * (1 + 2 * Real.log r) *
        W.sq μ ((W.cond μ B F).root - (W.cond μ (B ∪ A) F).root) := by
  let X := W.cond μ B F
  let Y := W.cond μ B (W.cond μ A F)
  let Z := W.cond μ (B ∪ A) F
  have hz : W.cond μ (B ∪ A) (W.cond μ A F) = Z := W.cond_cond μ subset_union_right F
  have hy : Y.val ≤ r ^ 2 • Z.val := by
    unfold Y
    rw [← hz]
    exact h.cond_le μ _ (zero_le_one.trans hr) (W.cond_off μ A F)
  have hxy : W.rel μ X Y ≤ W.entropy μ A F := W.rel_cond_le μ F (W.cond μ A F) B
  have ht := W.rel_truncated_triangle μ X Y Z hr hy
  have he : W.entropy μ B F + W.rel μ X Z = W.entropy μ (B ∪ A) F :=
    W.entropy_add_rel μ F _ ((W.cond_off μ _ _).subset subset_union_left)
  linarith only [he, ht, hxy]

/-- One asymmetric bisection. The coefficient two multiplies only one subinterval,
so it is advantageous to make that subinterval shorter. -/
private theorem Cut.entropy_split (h : W.Cut B A r) (hr : 1 ≤ r) (F : Weight E G) :
    W.entropy μ (B ∪ A) F ≤ W.entropy μ B F + 2 * W.entropy μ A F +
      16 * (1 + 2 * Real.log r) * W.energy μ (B ∪ A) F.root := by
  have hl := Real.log_nonneg hr
  refine (h.entropy_split_of_hellinger μ hr F).trans (add_le_add le_rfl ?_)
  rw [show 16 * (1 + 2 * Real.log r) = 8 * (1 + 2 * Real.log r) * 2 by ring,
    mul_assoc (8 * _) 2]
  exact mul_le_mul_of_nonneg_left (W.sq_root_cond_le μ F subset_union_left) (by positivity)

/-- A Poincaré inequality yields approximate tensorization at a cost
linear in the number of active sites and logarithmic in the local
oscillation. This is useful for low-temperature estimates at fixed volume. -/
theorem Poincare.tensorizes_of_cuts {K : ℝ} (h : W.Poincare μ A K) (hK : 0 ≤ K)
    (hr : 1 ≤ r) (hc : ∀ e ∈ A, W.Cut A {e} r) :
    W.Tensorizes μ A (2 + 16 * #A * (1 + 2 * Real.log r) * K) := by
  intro F
  have hl := Real.log_nonneg hr
  let X := W.energy μ A F.root
  have h₀ (B : Finset E) (hb : B ⊆ A) : W.entropy μ B F ≤
      2 * ∑ e ∈ B, W.entropy μ {e} F + 16 * #B * (1 + 2 * Real.log r) * X := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert e B he ih =>
      obtain ⟨he', hb'⟩ := insert_subset_iff.mp hb
      have hs := ((hc e he').subset hb' subset_rfl).entropy_split μ hr F
      rw [union_singleton] at hs
      have hm := mul_le_mul_of_nonneg_left (W.energy_mono μ hb F.root)
        (by positivity : 0 ≤ 16 * (1 + 2 * Real.log r))
      rw [sum_insert he, card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      specialize ih hb'
      unfold X at *
      linarith only [ih, hs, hm]
  have h₁ : X ≤ K * ∑ e ∈ A, W.entropy μ {e} F :=
    (h _).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ _ ↦ W.energy_root_le_entropy μ F _) hK)
  refine (h₀ A subset_rfl).trans ?_
  rw [add_mul, mul_assoc (16 * _ * _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))

/-- A length-`n` window costs `320 n b (1 + 2 log r)`. The variance estimate is paid
once per scale, and the shorter part gets the larger coefficient in the recursion. -/
theorem ScanBound.entropy_interval_le (hscan : W.ScanBound μ T b) (hr : 1 ≤ r)
    (hb : r ≤ b) (ht : Antitone T) (hc : ∀ k, W.Cut (T k) (T 0 \ T k) r)
    (F : Weight E G) {y : ℕ → ℝ}
    (hy : ∀ i, W.entropy μ (T i \ T (i + 1)) F ≤ y i - y (i + 1)) (i n : ℕ) :
    W.entropy μ (T i \ T (i + n)) F ≤
      320 * n * b * (1 + 2 * Real.log r) * (y i - y (i + n)) := by
  have hyt : Antitone y := antitone_nat_of_succ_le fun i ↦
    sub_nonneg.mp ((W.entropy_nonneg μ F _).trans (hy i))
  have cut {i j k : ℕ} : W.Cut (T j \ T k) (T i \ T j) r :=
    (hc j).subset sdiff_subset (sdiff_subset_sdiff (ht (Nat.zero_le _)) subset_rfl)
  have hb0 := zero_lt_one.trans_le (hr.trans hb)
  have hl := Real.log_nonneg hr
  have hL : 1 ≤ 1 + 2 * Real.log r := by linarith
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have hdiff := sub_nonneg.mpr (hyt (Nat.le_add_right i n))
    have split (m : ℕ) (hm : m ≤ n) :
        T i \ T (i + n) = (T (i + m) \ T (i + n)) ∪ (T i \ T (i + m)) := by
      rw [union_comm, sdiff_union_sdiff_cancel (ht (by omega)) (ht (by omega))]
    match n with
    | 0 => simp
    | 1 =>
      refine (hy i).trans (le_mul_of_one_le_left hdiff ?_)
      simpa using one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 320 by norm_num) (hr.trans hb)) hL
    | 2 =>
      rw [split 1 (by decide)]
      refine (cut.entropy_union_le μ F (zero_le_one.trans hr)).trans ?_
      have hfirst := hy i
      have hlast := hy (i + 1)
      have he : W.entropy μ (T (i + 1) \ T (i + 2)) F +
          W.entropy μ (T i \ T (i + 1)) F ≤ y i - y (i + 2) := by
        linarith only [hfirst, hlast]
      refine mul_le_mul_of_nonneg_left he (zero_le_one.trans hr) |>.trans
        (mul_le_mul_of_nonneg_right ?_ hdiff)
      exact hb.trans ((le_mul_of_one_le_left hb0.le (by norm_num : (1 : ℝ) ≤ 320 * (2 : ℕ))).trans
        (le_mul_of_one_le_right (by positivity) hL))
    | n + 3 =>
      let m := (n + 3) / 3
      let k := n + 3 - m
      have hm : m < n + 3 := by unfold m; omega
      have hk : k < n + 3 := by unfold k m; omega
      have heq : i + m + k = i + (n + 3) := by unfold k; omega
      have hu := split m hm.le
      have hleft := ih m hm i
      have hright := ih k hk (i + m)
      rw [heq] at hright
      have hvar := hscan.energy_interval_le μ hb0.le F.root
        (fun i ↦ (W.energy_root_le_entropy μ F _).trans (hy i)) i (n + 3)
      have hsplit := (cut (i := i) (j := i + m) (k := i + (n + 3))).entropy_split μ hr F
      rw [← hu] at hsplit
      refine hsplit.trans ?_
      have cl : 2 * (m : ℝ) ≤ 4 / 5 * ((n + 3 : ℕ) : ℝ) := by
        have : 10 * m ≤ 4 * (n + 3) := by unfold m; omega
        linarith only [show (10 : ℝ) * m ≤ 4 * ((n + 3 : ℕ) : ℝ) by exact_mod_cast this]
      have cr : (k : ℝ) ≤ 4 / 5 * ((n + 3 : ℕ) : ℝ) := by
        have : 5 * k ≤ 4 * (n + 3) := by unfold k m; omega
        linarith only [show (5 : ℝ) * k ≤ 4 * ((n + 3 : ℕ) : ℝ) by exact_mod_cast this]
      have hl' := mul_le_mul_of_nonneg_right cl
        (mul_nonneg (by positivity : 0 ≤ b * (1 + 2 * Real.log r))
          (sub_nonneg.mpr (hyt (Nat.le_add_right i m))))
      have hr' := mul_le_mul_of_nonneg_right cr
        (mul_nonneg (by positivity : 0 ≤ b * (1 + 2 * Real.log r))
          (sub_nonneg.mpr (hyt (show i + m ≤ i + (n + 3) by omega))))
      linarith only [hleft, hright, hl', hr', mul_le_mul_of_nonneg_left hvar
        (by positivity : 0 ≤ 16 * (1 + 2 * Real.log r))]

/-- The short-window estimate applied to an entire ordered region. -/
theorem ScanBound.tensorizes_of_order {p : E → ℕ}
    (h : W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) b)
    (hr : 1 ≤ r) (hb : r ≤ b) (hp : Set.InjOn p A)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r)
    {n : ℕ} (hn : ∀ e ∈ A, p e < n) :
    W.Tensorizes μ A (320 * n * b * (1 + 2 * Real.log r)) := by
  intro F
  obtain ⟨ht, _, _, hs⟩ := ordered_tails A p
  have he : (A.filter fun e ↦ n ≤ p e) = ∅ :=
    eq_empty_of_forall_notMem fun e he ↦
      (hn e (mem_filter.mp he).1).not_ge (mem_filter.mp he).2
  have h' := h.entropy_interval_le μ hr hb ht (fun k ↦ by rw [hs]; exact hc k) F
    (y := fun k ↦ ∑ e ∈ A.filter (fun e ↦ k ≤ p e), W.entropy μ {e} F)
    (order_budget A p hp (fun S ↦ W.entropy μ S F) (by simp)) 0 n
  simpa [he] using h'

/-! ### Entropy contraction through an overlap -/

omit [DecidableEq E] [T2Space G] in
private theorem sq_standardized_le_rel (W : Weight E G) (F Z : Weight E G)
    (hr : 1 ≤ r) (h : F.val ≤ r ^ 2 • Z.val) :
    W.sq μ (F.standardized Z) ≤ 4 * r ^ 2 * W.rel μ F Z := by
  unfold rel
  change W.mass μ (F.standardized Z ^ 2) ≤ (4 * r ^ 2 : ℝ) • W.mass μ _
  rw [← map_smul]
  exact W.mass_mono μ fun x ↦ divergence.standardized_sq_le (F.pos x) (Z.pos x) hr (h x)

/-- Smooth a density across any cut in an intervening window. An input
depending only on the far tail is unchanged by integrating the hidden
coordinates of the cut. -/
theorem MarginalCut.cond_le {I D : Finset E}
    (h : W.MarginalCut μ A B D r) (hr : 0 ≤ r) (ha : I ⊆ A) (hb : B ⊆ I)
    {F : Weight E G} (hf : Off (I \ D) F.val) :
    (W.cond μ B F).val ≤ r ^ 2 • (W.cond μ I F).val := by
  obtain ⟨S, J, hd, hs, hj, hc⟩ := h
  have hsi := hs.trans hb
  have hjs := hj.trans sdiff_subset
  have hfj := hf.subset (hj.trans (sdiff_subset_sdiff hsi subset_rfl))
  have hh := (hc.subset subset_rfl (sdiff_subset_sdiff ha subset_rfl)).cond_le
    μ F hr (hf.subset (sdiff_subset_sdiff subset_rfl hd))
  rw [union_sdiff_of_subset hsi, cond_val, cond_val, W.proj_marginal μ hjs hfj,
    W.proj_marginal μ (hjs.trans hsi) hfj] at hh
  have h' := W.proj_mono μ B hh
  rwa [W.proj_proj μ hs, map_smul, W.proj_fixed μ ((W.proj_off μ I F.val).subset hb)] at h'

variable {c : ℕ} {q : ℝ}

/-- Smooth at the right cut, then contract a centered `L²` observable through the
remaining cuts. This works for arbitrary density ratios at the input. -/
private theorem entropy_overlap (hr : 1 ≤ r) (ht : Antitone T)
    (hc : ∀ k, W.MarginalCut μ (T 0) (T k) (T (k + c)) r)
    (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    {i j m : ℕ} (hij : i ≤ j) (hm : r * (1 + Real.log r) < (m : ℝ) + 1)
    {F : Weight E G} (hf : Off (T i \ T (j + m * (c + d) + c + d + c)) F.val) :
    W.sq μ ((W.cond μ (T j) F).standardized (W.cond μ (T i) F)) ≤
      1 / 12 * W.entropy μ (T i) F := by
  let k := j + m * (c + d) + c
  let J := T (k + d)
  let X := W.cond μ J F
  let Z := W.cond μ (T i) F
  have hz : Off (T i) Z.val := W.cond_off μ _ _
  have hj : J ⊆ T j := ht (by unfold k; omega)
  have hi := hj.trans (ht hij)
  have hbound : X.val ≤ r ^ 2 • Z.val := (hc (k + d)).cond_le μ (zero_le_one.trans hr)
    (ht (Nat.zero_le i)) hi hf
  have hrel : W.rel μ X Z ≤ W.entropy μ (T i) F :=
    (le_add_of_nonneg_left (W.entropy_nonneg μ F J)).trans_eq
      (W.entropy_add_rel μ F Z (hz.subset hi))
  have hsq := (W.sq_standardized_le_rel μ X Z hr hbound).trans
    (mul_le_mul_of_nonneg_left hrel (by positivity))
  have hoff : Off (T i \ T k) X.val := by
    apply ((hs k).subset subset_rfl
      (sdiff_subset_sdiff (ht (Nat.zero_le i)) subset_rfl)).proj_off μ
    exact hf.subset (sdiff_subset_sdiff subset_rfl (ht (by omega : k ≤ k + d + c)))
  have hctr := tail_contraction_of_marginal μ hr ht hc hs hij m
    (off_standardized hoff (hz.subset sdiff_subset))
  have hzero : W.proj μ (T i) (X.standardized Z) = 0 := by
    rw [W.proj_standardized μ X hz, show W.cond μ (T i) X = Z from W.cond_cond μ hi _]
    ext x
    simp [standardized]
  rw [energy, energy, W.proj_proj μ (ht hij), hzero, sub_zero, sub_zero,
    W.proj_standardized μ X (hz.subset (ht hij)),
    show W.cond μ (T j) X = W.cond μ (T j) F from W.cond_cond μ hj _] at hctr
  refine hctr.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (W.entropy_nonneg μ _ _)
  linarith only [pow_contraction_mul_le hr hr hm]

/-- An entropy martingale increment needs the entropy of two blocks plus at most a
twelfth of the entropy in three consecutive increments. -/
private theorem entropy_difference_le (hr : 1 ≤ r) (ht : Antitone T)
    (hc : ∀ k, W.MarginalCut μ (T 0) (T k) (T (k + c)) r)
    (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    {l m : ℕ} (hl : l = m * (c + d) + c + d + c) (hm : r * (1 + Real.log r) < (m : ℝ) + 1)
    (i : ℕ) (F : Weight E G) :
    W.entropy μ (T i) F - W.entropy μ (T (i + l)) F ≤
      2 * W.entropy μ (T i \ T (i + l + l)) F +
        1 / 12 * (W.entropy μ (T i) F - W.entropy μ (T (i + l + l + l)) F) := by
  let A := T i \ T (i + l + l)
  let B := T (i + l)
  let D := T (i + l + l + l)
  have hd : d ≤ l := by omega
  have hs' : W.Cut D A 1 := (hs (i + l + l)).subset (ht (by omega))
    (sdiff_subset_sdiff (ht (Nat.zero_le _)) subset_rfl)
  have hb : B ⊆ T i := ht (by omega)
  have hdb : D ⊆ B := ht (by omega)
  have ha : A ⊆ T i := sdiff_subset
  let P := W.cond μ D F
  let V := W.cond μ A P
  let Z := W.cond μ (T i) F
  have he : W.cond μ (T i) V = Z := (W.cond_cond μ ha P).trans (W.cond_cond μ (hdb.trans hb) F)
  have h₁ : W.rel μ (W.cond μ B P) (W.cond μ B V) ≤ W.entropy μ A F :=
    (W.rel_cond_le μ P V B).trans (hs'.entropy_cond_le μ F)
  have h₂ : W.entropy μ (T i) V ≤ W.entropy μ (T i) P :=
    (le_add_of_nonneg_left (W.entropy_nonneg μ P A)).trans_eq
      (W.entropy_add_entropy_cond μ P ha)
  have hoff : Off (T i \ T (i + l + m * (c + d) + c + d + c)) V.val := by
    rw [show i + l + m * (c + d) + c + d + c = i + l + l by omega]
    exact W.cond_off μ A P
  have h₃ := entropy_overlap μ hr ht hc hs (Nat.le_add_right i l) hm hoff
  rw [he] at h₃
  have h₄ := (W.rel_triangle μ (W.cond μ B P) (W.cond μ B V) Z).trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (h₃.trans
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))))
  have hbg : W.cond μ B P = W.cond μ B F := W.cond_cond μ hdb _
  rw [hbg] at h₄
  have h₅ : W.entropy μ B F + W.rel μ (W.cond μ B F) Z = W.entropy μ (T i) F :=
    W.entropy_add_rel μ F Z ((W.cond_off μ _ _).subset hb)
  have h₆ : W.entropy μ D F + W.entropy μ (T i) P = W.entropy μ (T i) F :=
    W.entropy_add_entropy_cond μ F (hdb.trans hb)
  change _ - W.entropy μ B F ≤ 2 * W.entropy μ A F + 1 / 12 * (_ - W.entropy μ D F)
  linarith only [h₄, h₅, h₆]

/-! ### Length-independent entropy tensorization -/

/-- Relative entropy is controlled by the local entropies on successive differences
of the tails. The function `y` can be any nonnegative budget for the latter. -/
theorem entropy_le_of_tails_of_marginal (hr : 1 ≤ r) (ht : Antitone T) (he : ∃ n, T n = ∅)
    (hc : ∀ k, W.Cut (T k) (T 0 \ T k) r) (hd : 0 < d)
    (hq : 1 ≤ q) (hmarg : ∀ k, W.MarginalCut μ (T 0) (T k) (T (k + c)) q)
    (hs : ∀ k, W.Cut (T (k + d)) (T 0 \ T k) 1)
    (hb : r ≤ b) (hscan : W.ScanBound μ T b) (F : Weight E G) {y : ℕ → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hy : ∀ i, W.entropy μ (T i \ T (i + 1)) F ≤ y i - y (i + 1)) :
    W.entropy μ (T 0) F ≤ 15360 * (2 * (c : ℝ) + d) * q * b *
      (1 + Real.log q) * (1 + Real.log r) * y 0 := by
  let m := ⌊q * (1 + Real.log q)⌋₊
  let l := m * (c + d) + c + d + c
  have hl : 0 < l := by unfold l; omega
  have hm : q * (1 + Real.log q) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog := Real.log_nonneg hr
  have hlogq := Real.log_nonneg hq
  have hyt : Antitone y := antitone_nat_of_succ_le fun i ↦
    sub_nonneg.mp ((W.entropy_nonneg μ F _).trans (hy i))
  have hx : Antitone fun k ↦ W.entropy μ (T k) F := fun _ _ h ↦ W.entropy_mono μ F (ht h)
  have hen : ∃ n, W.entropy μ (T n) F = 0 := he.imp fun _ h ↦ by simp [h]
  have hr0 := zero_lt_one.trans_le hr
  have hb0 := hr0.trans_le hb
  refine (le_of_window (c := 1280 * l * b * (1 + 2 * Real.log r)) hl (by positivity)
    hen (fun _ ↦ W.entropy_nonneg μ F _) hy0 hx hyt ?_).trans ?_
  · intro i
    have h₁ := entropy_difference_le μ hq ht hmarg hs (l := l) rfl hm i F
    have h₂ := hscan.entropy_interval_le μ hr hb ht hc F hy i (l + l)
    rw [← Nat.add_assoc i l l, Nat.cast_add] at h₂
    linarith only [h₁, h₂]
  · have hlr : (l : ℝ) ≤ 2 * q * (1 + Real.log q) * (2 * c + d) := by
      have h₁ : (m : ℝ) ≤ q * (1 + Real.log q) := Nat.floor_le (by positivity)
      have h₂ : 1 ≤ q * (1 + Real.log q) :=
        one_le_mul_of_one_le_of_one_le hq (by linarith)
      have hu : (m : ℝ) + 1 ≤ 2 * q * (1 + Real.log q) := by linarith
      refine le_trans (b := ((m : ℝ) + 1) * (2 * c + d)) ?_
        (mul_le_mul_of_nonneg_right hu (by positivity))
      unfold l
      push_cast
      nlinarith
    apply mul_le_mul_of_nonneg_right _ (hy0 _)
    calc
      _ ≤ 3 * (1280 * (2 * q * (1 + Real.log q) * (2 * c + d)) * b * (2 * (1 + Real.log r))) := by
        gcongr
        linarith
      _ = _ := by ring

/-- Large one-step ratios enter once through the scan and logarithmically
through the truncation. The mixing length is controlled by the smaller
marginal ratio. -/
theorem tensorizes_of_order_of_marginal (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r)
    (hq : 1 ≤ q) (hmarg : ∀ k, W.MarginalCut μ A (A.filter fun e ↦ k ≤ p e)
      (A.filter fun e ↦ k + c ≤ p e) q)
    (hd : 0 < d)
    (hs : ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1)
    (hb : r ≤ b) (hscan : W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) b) :
    W.Tensorizes μ A (15360 * (2 * (c : ℝ) + d) * q * b *
      (1 + Real.log q) * (1 + Real.log r)) := by
  intro F
  let T := fun k ↦ A.filter fun e ↦ k ≤ p e
  obtain ⟨ht, _, he, ht'⟩ := ordered_tails A p
  let y := fun k ↦ ∑ e ∈ T k, W.entropy μ {e} F
  have hy0 (k : ℕ) : 0 ≤ y k := sum_nonneg fun e _ ↦ W.entropy_nonneg μ F _
  have h := entropy_le_of_tails_of_marginal μ hr ht he (fun k ↦ by rw [ht']; exact hc k)
    hd hq (c := c) (fun k ↦ by simpa using hmarg k)
    (fun k ↦ by rw [ht']; exact hs k) hb hscan F hy0
    (order_budget A p hp (fun S ↦ W.entropy μ S F) (by simp))
  simpa [y, T] using h

/-- The entropy estimate on a chain presented by an injective order. -/
theorem tensorizes_of_order_of_scan (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r)
    (hd : 0 < d)
    (hs : ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1)
    (hb : r ≤ b) (hscan : W.ScanBound μ (fun k ↦ A.filter fun e ↦ k ≤ p e) b) :
    W.Tensorizes μ A (15360 * d * r * b * (1 + Real.log r) ^ 2) := by
  obtain ⟨_, ht, _, ht'⟩ := ordered_tails A p
  rw [ht] at ht'
  rw [pow_two, ← mul_assoc]
  simpa only [Nat.cast_zero, mul_zero, zero_add] using
    W.tensorizes_of_order_of_marginal μ A p hp hr hc hr (c := 0)
      (fun k ↦ by
        rw [Nat.add_zero]
        exact (show W.Cut (A.filter fun e ↦ k ≤ p e) (A \ (A.filter fun e ↦ k ≤ p e)) r
          from by rw [ht']; exact hc k).marginalCut μ)
      hd hs hb hscan

/-- **Approximate tensorization on a chain with arbitrary reference laws and fields.**
One positive factor of ratio at most `r` may cross each cut. The range is at most `d`.
Neither the alphabet nor the length enters the constant. -/
theorem tensorizes_of_order (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r)
    (hc : ∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r)
    (hd : 0 < d)
    (hs : ∀ k, W.Cut (A.filter fun e ↦ k + d ≤ p e) (A.filter fun e ↦ p e < k) 1) :
    W.Tensorizes μ A (15360 * d * r ^ 3 * (1 + Real.log r) ^ 2) := by
  have hscan := W.scanBound_of_ordered_cuts μ A p hr hc
  rw [show 15360 * (d : ℝ) * r ^ 3 = 15360 * d * r * r ^ 2 by ring]
  exact W.tensorizes_of_order_of_scan μ A p hp hr hc hd hs (by nlinarith) hscan

/-- Constant right endpoint integrals save a factor of `r` in entropy as in variance. -/
theorem tensorizes_of_balanced_intervals (W : Weight E G) (A : Finset E) (p : E → ℕ)
    (hp : Set.InjOn p A) (hr : 1 ≤ r) (hd : 0 < d) {ι : Type*}
    (I : Finset ι) (j : ι → ℕ) (hj : Set.InjOn j I)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hu' : Off A u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (hs : ∀ i ∈ I, Off (A.filter fun e ↦ p e < d * j i ∨ d * j i + d < p e) (φ i))
    (hbal : ∀ i ∈ I, d * j i + d ≤ A.sup p →
      ∃ e ∈ A, p e = d * j i + d ∧ Off A (resample μ {e} (φ i))) :
    W.Tensorizes μ A (15360 * d * r ^ 2 * (1 + Real.log r) ^ 2) := by
  obtain ⟨hc, hs'⟩ := W.interval_cuts A p hr I j hj hu hu' hw ha hb hs
  have hscan := W.scanBound_of_balanced_intervals μ A p hp hr hd I j hj hu hu' hw ha hb hs hbal
  rw [pow_two r, ← mul_assoc (15360 * d : ℝ)]
  refine W.tensorizes_of_order_of_scan μ A p hp hr ?_ hd hs' le_rfl hscan
  intro k
  obtain ⟨L, R, _, hl, hr, he⟩ := hc k
  exact Cut.symm ⟨L, R, hl, hr, he⟩

end Weight
end LGT.HeatBath
