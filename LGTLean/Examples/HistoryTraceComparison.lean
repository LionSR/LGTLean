/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryGauss
import LGTLean.Examples.AbelianSectorTraces

/-!
# Comparing link histories and the dual spin trace at the same coupling

The sum over *all* link histories is at most `4 q²` times the untwisted spin partition
function on large tori with sufficiently many steps per slab. The proof first imposes
the Gauss law using `trace_le_gauge_twist`. After the short-time limit, duality and the
probability interpretation of the twisted spin sums give the remaining factor `q²`.
-/

open Filter Finset Matrix
open scoped Matrix.Norms.Operator Topology

noncomputable section

namespace LGT.HistoryCells

open GroupElement AbelianDuality AbelianPotts AbelianFields SpaceTime

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

local notation "E" => TorusLink (2 * ℓ) (2 * ℓ)

variable (G ℓ) in
/-- The continuous-time limit of the link transfer matrix. -/
theorem tendsto_stepMatrix (a b : ℝ) (w : ℕ → ℝ)
    (hw : ∀ m : ℕ, w m ^ 4 = 1 + b / ((m : ℝ) + 1)) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ stepMatrix G ℓ (a / Fintype.card G / ((m : ℝ) + 1)) (w m) ^
      (k * (m + 1))) atTop (𝓝 (NormedSpace.exp ((k : ℝ) • groupMatrix G (2 * ℓ) a b))) := by
  classical
  let D := fun t : ℝ ↦ diagonal fun h : Conf G ℓ ↦ (1 + t * b) ^ flatCount h
  let K := fun t : ℝ ↦ linkMatrix G ℓ (t * a / Fintype.card G)
  have heq : ∀ t, K t = PottsTrace.stepMatrix (Empty.elim : Empty → E) Empty.elim
      (fun _ ↦ (1 : G)) (t * 0) (t * a) := by
    intro t
    ext x y
    simp [K, linkMatrix, PottsTrace.stepMatrix, add_comm, eq_comm]
  have hK0 : K 0 = 1 := by rw [heq]; simp [PottsTrace.stepMatrix_zero]
  have hD0 : D 0 = 1 := by simp [D]
  have hK : HasDerivAt K (a • PottsTrace.siteSum E G) 0 := by
    rw [funext heq]
    simpa only [zero_smul, zero_add] using PottsTrace.hasDerivAt_stepMatrix
      (Empty.elim : Empty → E) Empty.elim (fun _ ↦ (1 : G)) 0 a
  have hD : HasDerivAt D (b • diagonal (fun h : Conf G ℓ ↦
      TorusDensity.flatNumber (2 * ℓ) h)) 0 := by
    refine PottsTrace.hasDerivAt_matrix fun x y ↦ ?_
    by_cases h : x = y
    · subst y
      simpa [D, flatNumber_eq, mul_comm] using
        ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 1).fun_pow (flatCount x))
    · simp [D, diagonal_apply_ne _ h, hasDerivAt_const]
  have h : HasDerivAt (fun t ↦ D t * K t) (groupMatrix G (2 * ℓ) a b) 0 := by
    refine (hD.mul hK).congr_deriv ?_
    rw [hD0, hK0, mul_one, one_mul, add_comm]
    unfold groupMatrix
    congr 3
    funext x
    apply sum_congr rfl
    intro p _
    by_cases h : Flat p x
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  refine (PottsTrace.tendsto_pow_exp (by rw [hD0, hK0, one_mul]) h k).congr fun m ↦ ?_
  simp only [D, K, stepMatrix, pow_mul, hw, div_eq_inv_mul]
  rw [mul_left_comm (Fintype.card G : ℝ)⁻¹ _ a]

variable {a b : ℝ}

omit [NeZero ℓ] in
/-- A twist in space and time can only decrease the spin partition function. -/
theorem globalSum_trace_le {d M : ℕ} [NeZero M] (γ : Fin d → G) (ha : 0 < a) (hb : 0 < b)
    (k : ℕ) [NeZero k] :
    (globalSum d M G * NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ a b)).trace ≤
      Fintype.card G *
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → G) a b)).trace := by
  classical
  have hpos := trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → G) a b k
  rw [globalSum, Matrix.sum_mul, trace_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun l _ ↦ ?_
  refine (div_le_one hpos).mp (le_of_tendsto
    ((tendsto_slitSum (M := M) γ a b (fun _ ↦ l) k).div
      (tendsto_trace_one (M := M) (1 : Fin d → G) a b k) hpos.ne') ?_)
  filter_upwards with m
  simp only [Pi.div_apply]
  rw [slitSum_one_div γ l hb (by positivity)]
  exact (prob_mem_Icc (by positivity) ha hb (by positivity) _).2


/-- The gauge average of the continuous-time traces costs at most one untwisted spin
trace for each of the `q²` winding sectors. -/
theorem gauge_trace_le (ha : 0 < a) (hb : 0 < b) (k : ℕ) [NeZero k] :
    ((∑ u, gaugeMatrix (G := G) (L := 2 * ℓ) u) *
      NormedSpace.exp ((k : ℝ) • groupMatrix G (2 * ℓ) a b)).trace ≤
      (Fintype.card G : ℝ) ^ ((2 * ℓ) ^ 2) * (Fintype.card G : ℝ) ^ 2 *
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := 2 * ℓ)
          (1 : Fin 2 → Dual G) a b)).trace := by
  apply le_of_mul_le_mul_left _ (by positivity :
    (0 : ℝ) < (Fintype.card G : ℝ) ^ ((2 * ℓ) ^ 2 + 1))
  rw [trace_gaugeSum_mul_exp]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun (γ : Dual G × Dual G) _ ↦ globalSum_trace_le (M := 2 * ℓ)
      (TwistedPotts.spaceTwists γ) ha hb k)) (by positivity)) ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, card_dual, pow_add,
    two_mul ((2 * ℓ) ^ 2), pow_add, Nat.cast_mul]
  exact le_of_eq (by ring)


/-- Projected and unprojected heat traces at inverse temperature `k`. -/
theorem trace_le_gaugeSum (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) :
    (Fintype.card G : ℝ) ^ ((2 * ℓ) ^ 2) *
      ((1 - ((2 * ℓ : ℕ) : ℝ) ^ 2 * Fintype.card G *
        (1 - refresh (Fintype.card G) a b ^ 4) ^ k) *
        (NormedSpace.exp ((k : ℝ) • groupMatrix G (2 * ℓ) a b)).trace) ≤
      ((∑ u, gaugeMatrix (G := G) (L := 2 * ℓ) u) *
        NormedSpace.exp ((k : ℝ) • groupMatrix G (2 * ℓ) a b)).trace := by
  let w := fun m : ℕ ↦ √(√(1 + b / ((m : ℝ) + 1)))
  have hw : ∀ m : ℕ, w m ^ 4 = 1 + b / ((m : ℝ) + 1) := fun m ↦ by
    unfold w
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hK := tendsto_stepMatrix G ℓ a b w hw k
  let P := ∑ u, gaugeMatrix (G := G) (L := 2 * ℓ) u
  have hc : Continuous fun A : Matrix (Conf G ℓ) (Conf G ℓ) ℝ ↦ (P * A).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  have htr : Continuous fun A : Matrix (Conf G ℓ) (Conf G ℓ) ℝ ↦ A.trace :=
    continuous_id.matrix_trace
  refine le_of_tendsto_of_tendsto' ((((htr.tendsto _).comp hK).const_mul _).const_mul _)
    ((hc.tendsto _).comp hK) fun m ↦ ?_
  have hcard : (Fintype.card G : ℝ) ^ ((2 * ℓ) ^ 2) =
      Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ) → G) := by
    rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, sq, Nat.cast_pow]
  simp only [Function.comp_apply, P, Matrix.sum_mul, trace_sum]
  rw [hcard, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun u _ ↦ ?_
  have ht := trace_le_gauge_twist (G := G) (ℓ := ℓ) (r := m + 1) ha hb rfl
    (by simpa using hw m : w m ^ 4 = 1 + b / ((m + 1 : ℕ) : ℝ)) u k
  simp only [Nat.cast_add, Nat.cast_one] at ht
  refine ht.trans_eq ?_
  simp only [trace, diag_apply, Matrix.mul_apply, gaugeMatrix_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]

variable (G) in
/-- The spatial threshold is uniform on a bounded interval of positive magnetic
couplings. The time mesh can depend on both size and coupling. -/
theorem eventually_trace_le_on {u v B : ℝ} (hu : 0 < u) (huv : u ≤ v) (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ a ∈ Set.Icc u v, ∀ b : ℝ, 0 < b → b ≤ B →
      ∀ᶠ m : ℕ in atTop,
      ∀ w : ℝ, w ^ 4 = 1 + b / ((m : ℝ) + 1) →
      (stepMatrix G ℓ (a / Fintype.card G / ((m : ℝ) + 1)) w ^
        (2 * ℓ * (m + 1))).trace ≤
        4 * (Fintype.card G : ℝ) ^ 2 *
        PottsTrace.pathSum (fun e : (Fin 2 → ZMod (2 * ℓ)) × Fin 2 ↦ e.1) spaceDst
          (spaceTwist (1 : Fin 2 → Dual G)) (2 * ℓ * (m + 1)) (fun _ ↦ 1)
          (a / ((m : ℝ) + 1)) (b / ((m : ℝ) + 1)) := by
  let ρ := u / Fintype.card G / Real.exp (v / Fintype.card G + 2 * B)
  have ht : 0 < ρ := by unfold ρ; positivity
  have ht' : ρ ≤ 1 := by
    refine le_trans ?_ (refresh_mem (q := Fintype.card G) Fintype.card_pos hu hB.le).2.le
    unfold ρ refresh
    gcongr
  let t := 1 - ρ ^ 4
  have h0 : 0 ≤ t := sub_nonneg.mpr (pow_le_one₀ ht.le ht')
  have h1 : t < 1 := sub_lt_self _ (by positivity)
  have hl := (tendsto_pow_const_mul_const_pow_of_lt_one 2 h0 h1).mul_const
    (Fintype.card G : ℝ)
  rw [zero_mul] at hl
  have h2 := hl.comp (show Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop from
    tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n; omega) tendsto_id)
  filter_upwards [h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ℓ hℓ
  intro inst a ha0 b hb hbB
  have ha := hu.trans_le ha0.1
  have htB : ρ ≤ refresh (Fintype.card G) a b := by
    unfold ρ refresh
    obtain ⟨h1, h2⟩ := ha0
    gcongr
  have ht0 := (refresh_mem (q := Fintype.card G) Fintype.card_pos ha hb.le).2.le
  let t' := 1 - refresh (Fintype.card G) a b ^ 4
  have h0' : 0 ≤ t' := sub_nonneg.mpr (pow_le_one₀ (ht.le.trans htB) ht0)
  have ht'B : t' ≤ t := sub_le_sub_left (pow_le_pow_left₀ ht.le htB 4) _
  let A := NormedSpace.exp (((2 * ℓ : ℕ) : ℝ) • groupMatrix G (2 * ℓ) a b)
  let Z := (NormedSpace.exp (((2 * ℓ : ℕ) : ℝ) • pottsMatrix (M := 2 * ℓ)
    (1 : Fin 2 → Dual G) a b)).trace
  have hA : 0 < A.trace := Matrix.IsHermitian.trace_exp_pos
    ((isHermitian_groupMatrix a b).smul (IsSelfAdjoint.all _))
  have hZ : 0 < Z := trace_exp_pottsMatrix_pos _ _ _ _
  have hga := (trace_le_gaugeSum (G := G) (ℓ := ℓ) ha hb.le (2 * ℓ)).trans
    (gauge_trace_le ha hb (2 * ℓ))
  rw [mul_assoc ((Fintype.card G : ℝ) ^ ((2 * ℓ) ^ 2))] at hga
  have hle := le_of_mul_le_mul_left hga (by positivity)
  have hlt : A.trace < 4 * (Fintype.card G : ℝ) ^ 2 * Z := by
    change ((2 * ℓ : ℕ) : ℝ) ^ 2 * t ^ (2 * ℓ) * Fintype.card G < 1 / 2 at hℓ
    have hℓ' : ((2 * ℓ : ℕ) : ℝ) ^ 2 * t' ^ (2 * ℓ) * Fintype.card G < 1 / 2 :=
      lt_of_le_of_lt (by gcongr) hℓ
    change (1 - ((2 * ℓ : ℕ) : ℝ) ^ 2 * Fintype.card G * t' ^ (2 * ℓ)) * A.trace ≤
      (Fintype.card G : ℝ) ^ 2 * Z at hle
    linarith only [hle, (mul_lt_mul_of_pos_right hℓ' hA), hA]
  let w := fun m : ℕ ↦ √(√(1 + b / ((m : ℝ) + 1)))
  have hw : ∀ m : ℕ, w m ^ 4 = 1 + b / ((m : ℝ) + 1) := fun m ↦ by
    unfold w
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have htr : Continuous fun A : Matrix (Conf G ℓ) (Conf G ℓ) ℝ ↦ A.trace :=
    continuous_id.matrix_trace
  filter_upwards [Tendsto.eventually_lt
    ((htr.tendsto _).comp (tendsto_stepMatrix G ℓ a b w hw (2 * ℓ)))
    ((tendsto_trace_one (M := 2 * ℓ) (1 : Fin 2 → Dual G) a b (2 * ℓ)).const_mul _) hlt] with m hm
  intro w' hw'
  simpa only [Function.comp_apply, stepMatrix, pow_mul, hw, hw'] using hm.le

variable (G) in
theorem eventually_trace_le_of_le (ha : 0 < a) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ b : ℝ, 0 < b → b ≤ B →
      ∀ᶠ m : ℕ in atTop,
      ∀ w : ℝ, w ^ 4 = 1 + b / ((m : ℝ) + 1) →
      (stepMatrix G ℓ (a / Fintype.card G / ((m : ℝ) + 1)) w ^
        (2 * ℓ * (m + 1))).trace ≤
        4 * (Fintype.card G : ℝ) ^ 2 *
        PottsTrace.pathSum (fun e : (Fin 2 → ZMod (2 * ℓ)) × Fin 2 ↦ e.1) spaceDst
          (spaceTwist (1 : Fin 2 → Dual G)) (2 * ℓ * (m + 1)) (fun _ ↦ 1)
          (a / ((m : ℝ) + 1)) (b / ((m : ℝ) + 1)) := by
  filter_upwards [eventually_trace_le_on G ha le_rfl hB] with ℓ h inst
  exact h a ⟨le_rfl, le_rfl⟩

variable (G) in
/-- **Uniform comparison in the time discretization**, at any fixed pair of positive
couplings, including a transition point. Only the threshold for the time discretization
can depend on the side length. -/
theorem eventually_trace_le (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ m : ℕ in atTop,
      ∀ w : ℝ, w ^ 4 = 1 + b / ((m : ℝ) + 1) →
      (stepMatrix G ℓ (a / Fintype.card G / ((m : ℝ) + 1)) w ^
        (2 * ℓ * (m + 1))).trace ≤
        4 * (Fintype.card G : ℝ) ^ 2 *
        PottsTrace.pathSum (fun e : (Fin 2 → ZMod (2 * ℓ)) × Fin 2 ↦ e.1) spaceDst
          (spaceTwist (1 : Fin 2 → Dual G)) (2 * ℓ * (m + 1)) (fun _ ↦ 1)
          (a / ((m : ℝ) + 1)) (b / ((m : ℝ) + 1)) := by
  filter_upwards [eventually_trace_le_of_le G ha hb] with ℓ hℓ inst
  exact hℓ b hb le_rfl

end LGT.HistoryCells

end
