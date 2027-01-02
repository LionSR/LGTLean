/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseMoments
import LGTLean.Net.BoxTransport

/-!
# Derivatives of the two phase partition sums

The parameter `t` multiplies all spatial bond odds by `exp t` and leaves time
odds unchanged. The derivative of either restricted partition sum, divided
by the *unrestricted* partition sum, is a sum of local joint means. The error
in the free and wired bounds is uniform in the time discretization.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open RandomCluster

variable {M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]

local notation "E" => Bond 2 M (M * r)
local notation "Y" => Vertex 2 M M

/-- All outgoing spatial bonds at a given site in one slab. -/
def spatialColumn (r : ℕ) [NeZero r] (x : Y) : Finset (Bond 2 M (M * r)) :=
  univ.filter fun e ↦ toCell r e.1 = x ∧ e.2 ≠ none

theorem spatialColumn_subset (x : Y) :
    spatialColumn r x ⊆ cellBox r x 0 := by
  intro e he
  have hx : toCell r e.1 = x := (mem_filter.mp he).2.1
  subst x
  refine block_subset_ball (Bl := cellBlock r) (ρ := cellDist)
    (le_of_eq ((isSystem_cells 2 M M r).dist_self _))
    (mem_cellBlock.mpr ⟨e.1.2.val % r, Nat.mod_lt _ (NeZero.pos _), ?_, .inl rfl⟩)
  exact congrArg Prod.snd (toVertex_toCell (r := r) e.1).symm

theorem sum_spatialColumn_le {a : ℝ} (ha : 0 < a) (q b : ℝ) (x : Y) :
    ∑ e ∈ spatialColumn r x, odds q a b r e ≤ 6 * a := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : #(spatialColumn r x) ≤ 6 * r := by
    refine (card_le_card (spatialColumn_subset _)).trans ?_
    simpa [boxConst] using card_cellBox_le (r := r) x 0
  have h : (#(spatialColumn r x) : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hc
  rw [sum_congr rfl fun e he ↦ (show odds q a b r e = a / r from
    ite_eq_right (mem_filter.mp he).2.2), sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ a / r)).trans_eq (by field_simp)

theorem sum_openCount_spatialColumn (O : Finset E) :
    ∑ x : Y, openCount (spatialColumn r x) O = ∑ e ∈ O, if e.2 = none then 0 else (1 : ℝ) := by
  have h (x : Y) : openCount (spatialColumn r x) O =
      ∑ e ∈ O, if toCell r e.1 = x then (if e.2 = none then (0 : ℝ) else 1) else 0 := by
    have h' (e : E) : (if toCell r e.1 = x then (if e.2 = none then (0 : ℝ) else 1) else 0) =
        if e ∈ spatialColumn r x then 1 else 0 := by
      simp only [spatialColumn, mem_filter, mem_univ, true_and]
      split_ifs <;> first | rfl | tauto
    simp only [h', sum_boole, openCount, filter_mem_eq_inter]
  simp only [h]
  rw [sum_comm]
  simp

open scoped Classical in
/-- The restricted FK partition sum with an exponential change of the spatial odds. -/
def phaseSum (K : Type*) [CommGroup K] [Fintype K] (q a b : ℝ) (P : Finset E → Prop)
    (t : ℝ) : ℝ :=
  ∑ O : Finset E, if P O then clusterWeight K ends (odds q (a * Real.exp t) b r) ∅ O else 0

theorem clusterWeight_exp_spatial (K : Type*) [CommGroup K] [Finite K]
    (q a b t : ℝ) (O : Finset E) :
    clusterWeight K ends (odds q (a * Real.exp t) b r) ∅ O =
      Real.exp (t * ∑ x : Y, openCount (spatialColumn r x) O) *
        clusterWeight K ends (odds q a b r) ∅ O := by
  rw [sum_openCount_spatialColumn, mul_sum, Real.exp_sum, clusterWeight, clusterWeight,
    weight, weight, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  unfold odds
  split_ifs <;> simp
  ring

/-- The exact derivative before any estimates. -/
theorem hasDerivAt_phaseSum (K : Type*) [CommGroup K] [Fintype K]
    {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (P : Finset E → Prop) :
    let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
    HasDerivAt (phaseSum K q a b P) ((∑ x : Y, restrictedMean μ P (openCount (spatialColumn r x)))
      * ∑ O, μ O) 0 := by
  classical
  intro μ
  let S := fun O : Finset E ↦ ∑ x : Y, openCount (spatialColumn r x) O
  have h (t : ℝ) (O : Finset E) :
      clusterWeight K ends (odds q (a * Real.exp t) b r) ∅ O = Real.exp (t * S O) * μ O :=
    clusterWeight_exp_spatial K q a b t O
  have h1 (O : Finset E) : HasDerivAt (fun t ↦ if P O then
      clusterWeight K ends (odds q (a * Real.exp t) b r) ∅ O else 0)
      ((if P O then S O else 0) * μ O) 0 := by
    simp only [h]
    by_cases hp : P O
    · simpa [hp] using ((hasDerivAt_mul_const (S O) (x := (0 : ℝ))).exp.mul_const (μ O))
    · simp [hp, hasDerivAt_const]
  refine (HasDerivAt.fun_sum fun O (_ : O ∈ univ) ↦ h1 O).congr_deriv ?_
  have hpos : ∀ O, 0 < μ O :=
    clusterWeight_pos (odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))) _
  have hZ := sum_pos (s := univ) (fun O _ ↦ hpos O) univ_nonempty
  simp only [restrictedMean, mean, ← sum_div, div_mul_cancel₀ _ hZ.ne']
  rw [sum_comm (s := (univ : Finset Y))]
  exact sum_congr rfl fun O _ ↦ by by_cases h : P O <;> simp [h, S, sum_mul]


/-- The sum of the free-box means of the local outgoing counts. -/
def freeRate (K : Type*) [CommGroup K] [Fintype K] (M r : ℕ) [NeZero M] [NeZero r]
    (q a b : ℝ) (R : ℕ) : ℝ :=
  ∑ x : Vertex 2 M M, boxMean (fun e ↦ constOn K (ends e)) (constOn K ∅)
    (odds q a b r) (radialBox r x R) (openCount (spatialColumn r x))

/-- The same sum with a wired boundary. -/
def wiredRate (K : Type*) [CommGroup K] [Fintype K] (M r : ℕ) [NeZero M] [NeZero r]
    (q a b : ℝ) (R : ℕ) : ℝ :=
  ∑ x : Vertex 2 M M, boxMean (fun e ↦ constOn K (ends e)) (constOn K (outerEnds (radialBox r x R)))
    (odds q a b r) (radialBox r x R) (openCount (spatialColumn r x))

/-- The two differential inequalities with unconditional error. -/
def PhaseRates (K : Type*) [CommGroup K] [Fintype K] (M r : ℕ) [NeZero M] [NeZero r]
    (q a b : ℝ) (R : ℕ) (η : ℝ) : Prop :=
  ∀ (γ : Fin 2 → K) (k : K), (γ ≠ 1 ∨ k ≠ 1) →
    let P := fun O : Finset (Bond 2 M (M * r)) ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty
    let A := fun O ↦ ¬ P O
    let Z := ∑ O : Finset (Bond 2 M (M * r)), clusterWeight K ends (odds q a b r) ∅ O
    let D := phaseSum K q a b P
    let W := phaseSum K q a b A
    (freeRate K M r q a b R * D 0 ≤ deriv D 0 + η * Z ∧
      deriv D 0 ≤ freeRate K M r q a b R * D 0 + η * Z) ∧
    (wiredRate K M r q a b R * W 0 ≤ deriv W 0 + η * Z ∧
      deriv W 0 ≤ wiredRate K M r q a b R * W 0 + η * Z)

private theorem sum_bound {f g : Y → ℝ} {ε u v c Z : ℝ} (hZ : 0 < Z)
    (hu : u = (∑ x, f x) * Z) (hv : v = (∑ x, g x) * Z)
    (h : ∀ x, f x ≤ g x + ε) (hc : c = M ^ 3 * ε) :
    u ≤ v + c * Z := by
  have he := sum_le_sum (s := univ) (fun x _ ↦ h x)
  have hy : Fintype.card Y = M ^ 3 := by
    simp [Vertex, ZMod.card, pow_succ]
  rw [sum_add_distrib, sum_const, card_univ, hy, nsmul_eq_mul, Nat.cast_pow] at he
  rw [hu, hv, hc, ← add_mul]
  exact mul_le_mul_of_nonneg_right he hZ.le

/-- **Local comparisons bound the phase derivatives at every mesh**. Spatial
bond odds on a column sum to at most `6 a` for every `r`. -/
theorem PhaseBounds.rates {q a b ε T : ℝ} {R n : ℕ} (H : PhaseBounds K M r q a b R n ε)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hR : 3 < R) :
    PhaseRates K M r q a b (R + n) (M ^ 3 * (T * ε + (6 * a) * (1 + 6 * a) / T)) := by
  classical
  intro γ k h P A Z D W
  let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
  have hμ : ∀ O, 0 < μ O :=
    clusterWeight_pos (odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))) _
  have hZ : 0 < Z := sum_pos (fun O _ ↦ hμ O) univ_nonempty
  have hs (Q : Finset E → Prop) : phaseSum K q a b Q 0 = prob K q a b r Q * Z := by
    unfold phaseSum prob mean
    rw [div_mul_cancel₀ _ hZ.ne']
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases h : Q O <;> simp [h]
  have hD := (hasDerivAt_phaseSum K hq ha hb P).deriv
  have hW := (hasDerivAt_phaseSum K hq ha hb A).deriv
  have h1 (x : Y) := H.count hq ha hb hT h (ℓ := 0) hR (spatialColumn_subset x)
    (sum_spatialColumn_le ha q b x)
  have hm (Q : Finset E → Prop) (f : Y → ℝ) :
      (∑ x, f x) * phaseSum K q a b Q 0 = (∑ x, f x * prob K q a b r Q) * Z := by
    rw [hs, ← sum_mul, mul_assoc]
  exact ⟨⟨sum_bound hZ (hm P _) hD (fun x ↦ (h1 x).1.1) rfl,
    sum_bound hZ hD (hm P _) (fun x ↦ (h1 x).1.2) rfl⟩,
    sum_bound hZ (hm A _) hW (fun x ↦ (h1 x).2.1) rfl,
    sum_bound hZ hW (hm A _) (fun x ↦ (h1 x).2.2) rfl⟩

end LGT.SpaceTime

end
