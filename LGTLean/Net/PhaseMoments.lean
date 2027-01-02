/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseBoxes
import LGTLean.Net.CutBoxes

/-!
# Second moments of the number of open bonds, and local counts in the two phases

In a random cluster model with odds `a_e` the number `N_F` of open bonds in a finite set `F`
satisfies, for every boundary condition,

`E[N_F²] ≤ s (1 + s)` with `s = ∑_{e ∈ F} a_e`,

the second moment of a Poisson variable with parameter `s`. The corresponding bound for the number
of closed bonds has `Q / a_e` in place of `a_e`, if the spin subgroups of the bonds have index at
most `Q`. These bounds follow by deleting, respectively inserting, one bond at a time.

The second moment is used to extend the comparison of local means with boxes
(`LGT.SpaceTime.PhaseBounds`, for functions `0 ≤ f ≤ 1` with the error `ε`) to the unbounded
function `N_I`: applied to `min(1, N_I / T)` it gives the error `T ε + s (1 + s) / T`. This depends
on the number of bonds only through the sum `s` of their odds. Hence it is uniform in the number `r`
of time steps per unit of time, although the number of bonds in `I` grows with `r`.

## Main definitions

* `LGT.RandomCluster.openCount`: the number of open bonds in a finite set.

## Main results

* `LGT.RandomCluster.mean_openCount_sq_le`, `LGT.RandomCluster.mean_closedCount_sq_le`: the second
  moments.
* `LGT.SpaceTime.PhaseBounds.count`: the comparison with boxes for the number of open bonds.
-/

open Filter Finset LGT.DecisionTree

noncomputable section

namespace LGT.RandomCluster

variable {E : Type*} [Fintype E] [DecidableEq E] {G : Type*} [CommGroup G] [Finite G]
  {K : E → Subgroup G} {D : Subgroup G} {a : E → ℝ}

/-- The number of bonds of `F` that belong to the set `O` of open bonds, as a real number. -/
def openCount (F O : Finset E) : ℝ := #(O ∩ F)

omit [Fintype E] in
theorem openCount_mono (F : Finset E) : Monotone (openCount F) :=
  fun _ _ h ↦ Nat.cast_le.mpr (card_le_card (inter_subset_inter_right h))

omit [Fintype E] in
/-- The number of open bonds of `F` is the sum over `e ∈ F` of the indicator of `e ∈ O`. -/
theorem openCount_eq_sum (F O : Finset E) :
    openCount F O = ∑ e ∈ F, if e ∈ O then 1 else 0 := by
  rw [openCount, sum_boole, inter_comm, filter_mem_eq_inter]

private theorem mean_openCount_sq_le_of_erase {μ : Finset E → ℝ} (hp : ∀ O, 0 < μ O)
    (ha : ∀ e, 0 ≤ a e) (F : Finset E) (hfirst : mean μ (openCount F) ≤ ∑ e ∈ F, a e)
    (h2 : ∀ e O, e ∈ O → μ O ≤ a e * μ (O.erase e)) :
    mean μ (fun O ↦ openCount F O ^ 2) ≤ (∑ e ∈ F, a e) * (1 + ∑ e ∈ F, a e) := by
  let X := openCount F
  have hZ := sum_pos (s := univ) (fun O _ ↦ hp O) univ_nonempty
  have h1 (e : E) :
      mean μ (fun O ↦ if e ∈ O then X O else 0) ≤ a e * mean μ (fun O ↦ 1 + X O) := by
    rw [mean, mean, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    have h3 (O : Finset E) : X O ≤ 1 + X (O.erase e) := by
      have h : O ∩ F ⊆ insert e (O.erase e ∩ F) := by
        intro i hi
        by_cases he : i = e
        · exact mem_insert.mpr (.inl he)
        · exact mem_insert_of_mem (mem_inter.mpr
            ⟨mem_erase.mpr ⟨he, (mem_inter.mp hi).1⟩, (mem_inter.mp hi).2⟩)
      unfold X openCount
      rw [add_comm]
      exact_mod_cast (card_le_card h).trans (card_insert_le _ _)
    let g (O) := (1 + X O) * μ O
    refine le_trans (b := ∑ O ∈ univ.filter (fun O : Finset E ↦ e ∈ O),
      a e * g (O.erase e)) (sum_le_sum fun O hO ↦ ?_) ?_
    · rw [show a e * g (O.erase e) = (1 + X (O.erase e)) * (a e * μ (O.erase e)) by
        unfold g; ring]
      exact mul_le_mul (h3 O) (h2 e O (mem_filter.mp hO).2) (hp _).le
        (by unfold X openCount; positivity)
    · rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ha e)
      rw [← sum_image (g := fun O : Finset E ↦ O.erase e) (f := g) fun O hO O' hO' h ↦ by
        have h4 : O.erase e = O'.erase e := h
        rw [← insert_erase (mem_filter.mp hO).2, ← insert_erase (mem_filter.mp hO').2, h4]]
      exact sum_le_univ_sum_of_nonneg fun O ↦
        mul_nonneg (by unfold X openCount; positivity) (hp _).le
  have h2 : (fun O ↦ openCount F O ^ 2) =
      fun O ↦ ∑ e ∈ F, if e ∈ O then X O else 0 := by
    funext O
    rw [sq, openCount_eq_sum F O, sum_mul]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [ite_mul, one_mul, zero_mul, X, ← openCount_eq_sum]
  have h3 : mean μ (fun O ↦ 1 + X O) = 1 + mean μ X := by
    simp only [mean, add_mul, one_mul, sum_add_distrib, add_div, div_self hZ.ne']
  rw [h2, mean_sum, sum_mul]
  exact sum_le_sum fun e _ ↦ (h1 e).trans (mul_le_mul_of_nonneg_left
    (h3.trans_le (add_le_add_right hfirst _)) (ha e))


/-- For positive odds `a` and every boundary condition `D`, the number of open bonds in `F` has the
second moment at most `s (1 + s)`, where `s = ∑ e ∈ F, a e`. -/
theorem mean_openCount_sq_le (ha : ∀ e, 0 < a e) (F : Finset E) :
    mean (weight K a D) (fun O ↦ openCount F O ^ 2) ≤ (∑ e ∈ F, a e) * (1 + ∑ e ∈ F, a e) := by
  refine mean_openCount_sq_le_of_erase (weight_pos ha) (fun e ↦ (ha e).le) F
    (mean_card_le ha F) (fun e O he ↦ ?_)
  rw [weight, weight, ← mul_prod_erase O a he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Subgroup.card_le_of_le (comp_mono le_rfl (erase_subset e O))))
    (prod_nonneg fun i _ ↦ (ha i).le)) (ha e).le

/-- For positive odds `a` and subgroups `K e` of index at most `Q`, the number of closed bonds in
`F` has the second moment at most `s (1 + s)`, where `s = ∑ e ∈ F, Q / a e`. -/
theorem mean_closedCount_sq_le (ha : ∀ e, 0 < a e) {Q : ℕ} (hidx : ∀ e, (K e).index ≤ Q)
    (F : Finset E) :
    mean (weight K a D) (fun O ↦ openCount F Oᶜ ^ 2) ≤
      (∑ e ∈ F, (Q : ℝ) / a e) * (1 + ∑ e ∈ F, (Q : ℝ) / a e) := by
  let μ := fun O : Finset E ↦ weight K a D Oᶜ
  have hc (f : Finset E → ℝ) :
      mean (weight K a D) (fun O ↦ f Oᶜ) = mean μ f := by
    have hc' (g : Finset E → ℝ) : ∑ O, g Oᶜ = ∑ O, g O :=
      Equiv.sum_comp (compl_involutive (α := Finset E)).toPerm g
    simp only [mean, μ]
    rw [hc' (weight K a D), ← hc' (fun O ↦ f Oᶜ * weight K a D O)]
    simp
  rw [hc (fun O ↦ openCount F O ^ 2)]
  refine mean_openCount_sq_le_of_erase (a := fun e ↦ Q / a e)
    (fun O ↦ weight_pos ha _) (fun e ↦ div_nonneg (Nat.cast_nonneg _) (ha e).le) F ?_ ?_
  · rw [← hc]
    simp only [openCount_eq_sum, mem_compl, mean_sum]
    exact sum_le_sum fun e _ ↦ mean_notMem_le ha hidx e
  intro e O he
  have he' : e ∉ Oᶜ := by simpa
  have heq : (O.erase e)ᶜ = insert e Oᶜ := by
    ext x
    simp only [mem_compl, mem_insert, mem_erase]
    tauto
  rw [heq, div_mul_eq_mul_div, le_div_iff₀ (ha e), mul_comm _ (a e)]
  exact weight_le_insert ha hidx he'

omit [DecidableEq E] in
private theorem mean_truncated_aux {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O)
    {X Y : Finset E → ℝ} {S T : ℝ} (hT : 0 < T) (hX : ∀ O, 0 ≤ X O)
    (hY : ∀ O, Y O = min 1 (X O / T)) (hs : mean μ (fun O ↦ X O ^ 2) ≤ S) :
    T * mean μ Y ≤ mean μ X ∧ mean μ X ≤ T * mean μ Y + S / T := by
  classical
  have h1 (O) : T * Y O ≤ X O ∧ X O ≤ T * Y O + X O ^ 2 / T := by
    rw [hY]
    rcases le_total (X O) T with h | h
    · rw [min_eq_right ((div_le_iff₀ hT).mpr (by simpa)), mul_div_cancel₀ _ hT.ne']
      exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
    · rw [min_eq_left ((le_div_iff₀ hT).mpr (by simpa)), mul_one]
      refine ⟨h, le_add_of_nonneg_of_le hT.le ((le_div_iff₀ hT).mpr ?_)⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left h (hX _)
  have he : T * mean μ Y = mean μ (fun O ↦ T * Y O) := by
    simp only [mean, ← mul_div_assoc, mul_sum, mul_assoc]
  rw [he]
  refine ⟨mean_mono hμ (fun O ↦ (h1 O).1), (mean_mono hμ (fun O ↦ (h1 O).2)).trans ?_⟩
  have h2 := div_le_div_of_nonneg_right hs hT.le
  refine le_trans (le_of_eq ?_) (add_le_add_right h2 _)
  simp only [mean, add_mul, sum_add_distrib, add_div, div_mul_eq_mul_div, ← sum_div]
  rw [div_right_comm]

omit [DecidableEq E] in
private theorem mean_truncated_weighted {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O)
    {X : Finset E → ℝ} {S T : ℝ} (hT : 0 < T) (hX : ∀ O, 0 ≤ X O)
    (hs : mean μ (fun O ↦ X O ^ 2) ≤ S) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let Y := fun O ↦ min 1 (X O / T)
    T * (mean μ Y * p) ≤ mean μ X * p ∧ mean μ X * p ≤ T * (mean μ Y * p) + S / T := by
  classical
  have H := mean_truncated_aux hμ hT hX (fun _ ↦ rfl) hs
  have hS : 0 ≤ S := le_trans (div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg
    (sq_nonneg _) (hμ _).le) (sum_nonneg fun _ _ ↦ (hμ _).le)) hs
  intro Y
  rw [← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right H.1 hp.1, (mul_le_mul_of_nonneg_right H.2 hp.1).trans ?_⟩
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) hp.2) _

omit [DecidableEq E] in
private theorem restrictedMean_truncated {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O)
    {X : Finset E → ℝ} {S T : ℝ} (hT : 0 < T) (hX : ∀ O, 0 ≤ X O)
    (hs : mean μ (fun O ↦ X O ^ 2) ≤ S) (P : Finset E → Prop) :
    let Y := fun O ↦ min 1 (X O / T)
    T * restrictedMean μ P Y ≤ restrictedMean μ P X ∧
      restrictedMean μ P X ≤ T * restrictedMean μ P Y + S / T := by
  classical
  refine mean_truncated_aux hμ hT (fun O ↦ ?_) (fun O ↦ ?_) ((mean_mono hμ ?_).trans hs)
  · split <;> first | exact hX _ | exact le_rfl
  · by_cases h : P O <;> simp [h]
  · intro O
    split <;> simp [sq_nonneg]

private theorem truncate_le {x x' y y' T S ε : ℝ} (hT : 0 < T)
    (hx : x ≤ T * x' + S / T) (hy : T * y' ≤ y) (h : x' ≤ y' + ε) :
    x ≤ y + (T * ε + S / T) := by
  linarith only [hx, hy, mul_le_mul_of_nonneg_left h hT.le]

end LGT.RandomCluster

namespace LGT.SpaceTime

open HomogeneousClusters BadChains RandomCluster

variable {M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]

local notation "E" => Bond 2 M (M * r)
local notation "Y" => Vertex 2 M M

/-- Let `q, a, b > 0`, suppose `PhaseBounds K M r q a b R n ε`, and let `I` be a set of bonds of the
cells within distance `ℓ` of `x`, `ℓ + 3 < R`, with the sum of odds at most `s`. For a nontrivial
twist `(γ, k)`, the joint mean of the number of open bonds in `I` and the event that the twist is
admitted differs from the free box mean times the probability of this event by at most
`T ε + s (1 + s) / T`, for every `T > 0`. The same holds for the complementary event and wired
boundary conditions. -/
theorem PhaseBounds.count {q a b ε T s : ℝ} {R n : ℕ} (H : PhaseBounds K M r q a b R n ε)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {γ : Fin 2 → K} {k : K} (h : γ ≠ 1 ∨ k ≠ 1)
    {x : Y} {ℓ : ℕ} (hℓ : ℓ + 3 < R) {I : Finset E} (hI : I ⊆ cellBox r x ℓ)
    (hs : ∑ i ∈ I, odds q a b r i ≤ s) :
    let P := fun O : Finset E ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty
    let A := fun O ↦ ¬ P O
    let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
    let F := fun R ↦ boxMean (fun e ↦ constOn K (ends e)) (constOn K ∅)
      (odds q a b r) (radialBox r x R) (openCount I)
    let W := fun R ↦ boxMean (fun e ↦ constOn K (ends e)) (constOn K (outerEnds (radialBox r x R)))
      (odds q a b r) (radialBox r x R) (openCount I)
    let err := T * ε + s * (1 + s) / T
    (F (R + n) * prob K q a b r P ≤ restrictedMean μ P (openCount I) + err ∧
      restrictedMean μ P (openCount I) ≤ F (R + n) * prob K q a b r P + err) ∧
    (W (R + n) * prob K q a b r A ≤ restrictedMean μ A (openCount I) + err ∧
      restrictedMean μ A (openCount I) ≤ W (R + n) * prob K q a b r A + err) := by
  classical
  intro P A μ F W err
  let X := openCount I
  let f := fun O ↦ min 1 (X O / T)
  let w := fun i : E ↦ odds q a b r i
  have hw : ∀ i, 0 < w i := odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))
  have hμ : ∀ O, 0 < μ O := clusterWeight_pos hw ∅
  have hX (O) : 0 ≤ X O := by unfold X openCount; positivity
  have hf : Monotone f := fun _ _ h ↦ min_le_min le_rfl
    (div_le_div_of_nonneg_right (openCount_mono I h) hT.le)
  have he (J : Finset E) (hj : I ⊆ J) (O : Finset E) : X O = X (O ∩ J) := by
    unfold X openCount
    rw [inter_assoc, inter_eq_right.mpr hj]
  have hfe (J : Finset E) (hj : I ⊆ J) (O : Finset E) : f O = f (O ∩ J) := by
    unfold f
    rw [he J hj O]
  have hbds := H γ k h x ℓ hℓ f hf (hfe _ hI)
    (fun O ↦ le_min zero_le_one (div_nonneg (hX O) hT.le)) (fun _ ↦ min_le_left _ _)
  have hS (K' : E → Subgroup (Vertex 2 M (M * r) → K)) (D : Subgroup (Vertex 2 M (M * r) → K)) :
      mean (weight K' w D) (fun O ↦ X O ^ 2) ≤ s * (1 + s) := by
    have hc : 0 ≤ ∑ e ∈ I, w e := sum_nonneg fun _ _ ↦ (hw _).le
    exact (mean_openCount_sq_le hw I).trans
      (mul_le_mul hs (add_le_add_right hs _) (by linarith) (hc.trans hs))
  have hP := restrictedMean_truncated hμ hT hX (hS _ _) P
  have hA := restrictedMean_truncated hμ hT hX (hS _ _) A
  have hbox (t : ℕ) (ht : R ≤ t) (B : Finset (Vertex 2 M (M * r))) (Q : Finset E → Prop) :
      let m := boxMean (fun e ↦ constOn K (ends e)) (constOn K B) w (radialBox r x t)
      let p := prob K q a b r Q
      T * (m f * p) ≤ m X * p ∧ m X * p ≤ T * (m f * p) + s * (1 + s) / T := by
    let J := radialBox r x t
    have hJ : I ⊆ J := fun e he ↦ by
      have hv : e.1 ∈ ends e := mem_ends.mpr (.inl rfl)
      exact mem_radialBox.mpr ⟨_, hv, (dist_of_mem_cellBox (hI he) hv).trans_lt
        (by exact_mod_cast hℓ.trans_le ht)⟩
    let K' := boxSub (fun e ↦ constOn K (ends e)) J
    have hp : prob K q a b r Q ∈ Set.Icc (0 : ℝ) 1 :=
      mean_mem_Icc hμ (fun _ ↦ by split <;> norm_num)
        (fun _ ↦ by split <;> norm_num)
    have h1 := mean_truncated_weighted (weight_pos (K := K') hw) hT hX (hS _ (constOn K B)) hp
    dsimp only
    rw [← freeBox_eq hw hf (hfe J hJ), ← freeBox_eq hw (openCount_mono I) (he J hJ)]
    exact h1
  have ho := hbox (R + n) (Nat.le_add_right R n)
  exact ⟨⟨truncate_le hT (ho ∅ P).2 hP.1 hbds.1.1, truncate_le hT hP.2 (ho ∅ P).1 hbds.1.2⟩,
    truncate_le hT (ho _ A).2 hA.1 hbds.2.1, truncate_le hT hA.2 (ho _ A).1 hbds.2.2⟩

end LGT.SpaceTime

end
