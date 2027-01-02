/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RunReasons

/-!
# The sum over histories with many bad cells

The paths `g 0, …, g R` of configurations `E → X` have the weight

`∏_t ∏_e (1{g (t + 1) e = g t e} + x e K e (g t e) (g (t + 1) e)) · ∏_t W (g (t + 1))`,

with a rate `x e` and a kernel `K e` for every variable, whose rows have the mean one and whose
entries are at most `k` (`LGT.RunConstraints.IsStepKernel`); for a uniform choice of the new values
`K = 1` and `k = 1`. Let `D e = 1 + q x e`, `q` the number of the values.

`LGT.RunConstraints.sum_bad_le`: **for every finite set `C` of cells, each in a slab of `r` steps,
the paths for which all cells of `C` are bad have a total weight of at most**

`∏_e (2 q (1 + 2 (D e - 1) z) ^ R) · Λ ^ R · (η + w ^ (- r) + v θ) ^ #C`.

Cells may have variables in common. The parameters are

* `M e`, a bound for the number of the cells with the variable `e`; `v` a bound for the number of
  the variables in a cell; `m` one for the number of the constraints at a variable;
* `η`, the cost of a cell in which a run begins or ends that is bound by a constraint, and `z`, the
  factor for the place of each end of such a run. They are paid for by the constraints: there are
  numbers `ξ e` with `2 ^ (m + 1) k ξ e ≤ (z η ^ M e)²` and `κ/q ≤ ∏_{e ∈ bd p} ξ e` for every `p`,
  where a constraint allows at most `κ` values of each of its variables;
* `w ^ r`, the cost of a wrong type of a cell during a slab, by the energy inequality for `W`;
* `θ`, the cost of a variable without an update during a slab: `D e ^ (- r) ≤ θ ^ M e`.

So `η` can be of the order `q ^ (-1/Ω)`, where `Ω` is the largest number of pairs of an end of a run
in a constraint and a cell with its variable, up to the factors `z`. The length of the slab need not
grow with `q`. This improves `LGT.LinkHistory.sum_badCells_le`, which follows the updates in time.
-/

open Finset Function

noncomputable section

namespace LGT.RunConstraints

open LinkHistory

variable {E X P Y : Type*} [Fintype E] [DecidableEq E] {R r : ℕ}

/-! ### The sum over the cuts and the types -/

/-- The factor of a slot with a cut, by the types before and after; `true` for bound. -/
def jump (d z : ℝ) (a b : Bool) : ℝ := (if a || b then z else 1) * if b then 1 else d⁻¹

/-- The factor of a slot without a cut. -/
def stay (d : ℝ) (a b : Bool) : ℝ := if a = b then (if b then 1 else d⁻¹) else 0

/-- The factor of a slot, with the sum over the cuts. In the slots in `U` only the type that is not
bound is allowed, and no cut. -/
def slotFactor (D : E → ℝ) (z : ℝ) (U : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) : ℝ :=
  if y ∈ U then (if a || b then 0 else (D y.1)⁻¹)
  else (D y.1 - 1) * jump (D y.1) z a b + stay (D y.1) a b

variable {D : E → ℝ} {z : ℝ}

theorem jump_nonneg {d : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z) (a b : Bool) : 0 ≤ jump d z a b := by
  have := one_pos.trans_le hd
  unfold jump
  split_ifs <;> positivity

theorem stay_nonneg {d : ℝ} (hd : 1 ≤ d) (a b : Bool) : 0 ≤ stay d a b := by
  have := one_pos.trans_le hd
  unfold stay
  split_ifs <;> positivity

theorem slotFactor_nonneg (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) (U : Finset (E × ℕ)) (y : E × ℕ)
    (a b : Bool) : 0 ≤ slotFactor D z U y a b := by
  have h1 := jump_nonneg (hD y.1) hz a b
  have h2 := stay_nonneg (hD y.1) a b
  have h3 := one_pos.trans_le (hD y.1)
  have h4 := sub_nonneg.2 (hD y.1)
  unfold slotFactor
  split_ifs <;> positivity

/-- **The sum over the types of one variable.** -/
theorem sum_types_le (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) (U : Finset (E × ℕ)) (e : E) (R : ℕ) :
    ∑ σ : Fin (R + 1) → Bool, ∏ t ∈ range R,
      slotFactor D z U (e, t) (stopped σ t) (stopped σ (t + 1)) ≤
        2 * ∏ t ∈ range R, if (e, t) ∈ U then (D e)⁻¹ else 1 + 2 * (D e - 1) * z := by
  have hDe : 0 < D e := one_pos.trans_le (hD e)
  have hx : 0 ≤ D e - 1 := sub_nonneg.2 (hD e)
  have hDi : (D e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hD e)
  have hxz : 0 ≤ (D e - 1) * z := mul_nonneg hx hz
  refine (sum_paths_le (K := fun t σ ↦ slotFactor D z U (e, t) (σ t) (σ (t + 1)))
    (B := fun t ↦ if (e, t) ∈ U then (D e)⁻¹ else 1 + 2 * (D e - 1) * z)
      (fun t σ ↦ slotFactor_nonneg hD hz _ _ _ _) (fun t σ σ' h ↦ ?_) (fun t ↦ ?_)
        (fun t σ ↦ ?_) R).trans_eq ?_
  · simp only [h t t.le_succ, h (t + 1) le_rfl]
  · split_ifs
    exacts [inv_nonneg.2 hDe.le, by linarith]
  · simp only [update_self, update_of_ne (Nat.lt_succ_self t).ne, Fintype.sum_bool]
    by_cases hU : (e, t) ∈ U
    · cases σ t <;> simp [slotFactor, hU, hDe.le]
    · have h1 : (D e - 1) * (D e)⁻¹ + (D e)⁻¹ = 1 := by
        rw [← add_one_mul, sub_add_cancel, mul_inv_cancel₀ hDe.ne']
      have h2 : (D e - 1) * (z * (D e)⁻¹) ≤ (D e - 1) * z := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right hxz hDi
      cases σ t <;> simp [slotFactor, jump, stay, hU] <;> linarith
  · simp

/-- **The sum over the types of all variables.** -/
theorem sum_all_types_le (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) (U : Finset (E × ℕ))
    (hU : U ⊆ slots E R) :
    ∑ σ : E → Fin (R + 1) → Bool, ∏ y ∈ slots E R,
      slotFactor D z U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)) ≤
        (∏ e, (2 * (1 + 2 * (D e - 1) * z) ^ R)) * ∏ y ∈ U, (D y.1)⁻¹ := by
  have hD0 : ∀ e, 0 < D e := fun e ↦ one_pos.trans_le (hD e)
  have h0 : ∀ e, 1 ≤ 1 + 2 * (D e - 1) * z := fun e ↦ by
    have := mul_nonneg (sub_nonneg.2 (hD e)) hz
    linarith
  have h1 : ∀ σ : E → Fin (R + 1) → Bool, ∏ y ∈ slots E R,
      slotFactor D z U y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1)) =
        ∏ e, ∏ t ∈ range R, slotFactor D z U (e, t) (stopped (σ e) t) (stopped (σ e) (t + 1)) :=
    fun σ ↦ (prod_range_prod_eq fun y ↦ slotFactor D z U y (stopped (σ y.1) y.2)
      (stopped (σ y.1) (y.2 + 1))).symm
  have h2 := (prod_univ_sum (fun _ : E ↦ (univ : Finset (Fin (R + 1) → Bool)))
    fun e σ ↦ ∏ t ∈ range R, slotFactor D z U (e, t) (stopped σ t) (stopped σ (t + 1))).symm
  rw [Fintype.piFinset_univ] at h2
  simp only [h1]
  rw [h2]
  refine (prod_le_prod₀ (fun e _ ↦ sum_nonneg fun σ _ ↦ prod_nonneg fun t _ ↦
    slotFactor_nonneg hD hz _ _ _ _) fun e _ ↦ sum_types_le hD hz U e R).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [prod_range_prod_eq fun y ↦ if y ∈ U then (D y.1)⁻¹ else 1 + 2 * (D y.1 - 1) * z]
  have h3 : ∏ e, (1 + 2 * (D e - 1) * z) ^ R =
      ∏ y ∈ slots E R, (1 + 2 * (D y.1 - 1) * z) := by
    rw [← prod_range_prod_eq fun y : E × ℕ ↦ 1 + 2 * (D y.1 - 1) * z]
    simp
  have h4 : ∏ y ∈ U, (D y.1)⁻¹ = ∏ y ∈ slots E R, if y ∈ U then (D y.1)⁻¹ else 1 := by
    rw [prod_ite_mem, inter_eq_right.2 hU]
  rw [h3, h4, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun y _ ↦ ?_) fun y _ ↦ ?_
  · have := h0 y.1
    have := hD0 y.1
    split_ifs <;> positivity
  · split_ifs
    · exact le_mul_of_one_le_left (inv_nonneg.2 (hD0 _).le) (h0 _)
    · rw [mul_one]

/-! ### One set of bound runs -/

/-- The factor of a slot for given cuts. -/
def cutFactor (D : E → ℝ) (z : ℝ) (U c : Finset (E × ℕ)) (y : E × ℕ) (a b : Bool) : ℝ :=
  if y ∈ U then (if y ∈ c then 0 else if a || b then 0 else (D y.1)⁻¹)
  else if y ∈ c then jump (D y.1) z a b else stay (D y.1) a b

theorem cutFactor_nonneg (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) (U c : Finset (E × ℕ)) (y : E × ℕ)
    (a b : Bool) : 0 ≤ cutFactor D z U c y a b := by
  have h1 := jump_nonneg (hD y.1) hz a b
  have h2 := stay_nonneg (hD y.1) a b
  have h3 := one_pos.trans_le (hD y.1)
  unfold cutFactor
  split_ifs <;> positivity

/-- The sum over the cuts of the product over the slots. -/
theorem sum_cutFactor (U : Finset (E × ℕ)) (σ : E × ℕ → Bool) :
    ∑ c ∈ (slots E R).powerset, (∏ y ∈ c, (D y.1 - 1)) *
      ∏ y ∈ slots E R, cutFactor D z U c y (σ y) (σ (y.1, y.2 + 1)) =
        ∏ y ∈ slots E R, slotFactor D z U y (σ y) (σ (y.1, y.2 + 1)) := by
  classical
  have h1 : ∀ y, slotFactor D z U y (σ y) (σ (y.1, y.2 + 1)) =
      (if y ∈ U then 0 else (D y.1 - 1) * jump (D y.1) z (σ y) (σ (y.1, y.2 + 1))) +
        if y ∈ U then (if σ y || σ (y.1, y.2 + 1) then 0 else (D y.1)⁻¹)
          else stay (D y.1) (σ y) (σ (y.1, y.2 + 1)) := fun y ↦ by
    unfold slotFactor
    split_ifs <;> simp
  simp only [h1]
  rw [prod_add_eq_sum_powerset]
  refine sum_congr rfl fun c hc ↦ ?_
  have h2 : ∏ y ∈ c, (D y.1 - 1) = ∏ y ∈ slots E R, if y ∈ c then D y.1 - 1 else 1 := by
    rw [prod_ite_mem, inter_eq_right.2 (mem_powerset.1 hc)]
  rw [h2, ← prod_mul_distrib]
  refine prod_congr rfl fun y _ ↦ ?_
  unfold cutFactor
  by_cases h3 : y ∈ c <;> by_cases h4 : y ∈ U <;> simp [h3, h4]

/-- The product over the slots for given cuts and types. -/
def pathProd (D : E → ℝ) (z : ℝ) (R : ℕ) (U c : Finset (E × ℕ)) (σ : E → Fin (R + 1) → Bool) : ℝ :=
  ∏ y ∈ slots E R, cutFactor D z U c y (stopped (σ y.1) y.2) (stopped (σ y.1) (y.2 + 1))

theorem pathProd_nonneg (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) (U c : Finset (E × ℕ))
    (σ : E → Fin (R + 1) → Bool) : 0 ≤ pathProd D z R U c σ :=
  prod_nonneg fun _ _ ↦ cutFactor_nonneg hD hz _ _ _ _ _

/-- The sum over the types for given cuts. -/
def pathSum (D : E → ℝ) (z : ℝ) (R : ℕ) (U c : Finset (E × ℕ)) : ℝ :=
  ∑ σ : E → Fin (R + 1) → Bool, pathProd D z R U c σ

/-- The bound for the sum over the cuts and the types of all variables. -/
def growth (D : E → ℝ) (z : ℝ) (R : ℕ) : ℝ := ∏ e, (2 * (1 + 2 * (D e - 1) * z) ^ R)

theorem growth_nonneg (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) : 0 ≤ growth D z R :=
  prod_nonneg fun e _ ↦ by
    have := mul_nonneg (sub_nonneg.2 (hD e)) hz
    have : 0 ≤ 1 + 2 * (D e - 1) * z := by linarith
    positivity

theorem sum_pathSum_le (hD : ∀ e, 1 ≤ D e) (hz : 0 ≤ z) {U : Finset (E × ℕ)} (hU : U ⊆ slots E R) :
    ∑ c ∈ (slots E R).powerset, (∏ y ∈ c, (D y.1 - 1)) * pathSum D z R U c ≤
      growth D z R * ∏ y ∈ U, (D y.1)⁻¹ := by
  refine le_trans (le_of_eq ?_) (sum_all_types_le (R := R) hD hz U hU)
  simp only [pathSum, pathProd, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ ↦ sum_cutFactor U fun y ↦ stopped (σ y.1) y.2

section Bound

variable [Fintype Y] {c : Finset (E × ℕ)} {var : Y → Finset E} {C : Finset (Y × ℕ)} {M : E → ℕ}
  {η : ℝ} {ξ : E → ℝ} {κ m : ℕ}

/-- The reasons `χ` fit to the cuts and the bound runs. -/
def Fits (var : Y → Finset E) (r : ℕ) (S : Finset (Run c)) (χ : C → Why E) : Prop :=
  (∀ x, χ x = .inl () → ∃ e ∈ var x.val.1, ∃ t, t / r = x.val.2 ∧ (e, t) ∈ c ∧
      (e ∈ boundVars S t ∨ e ∈ boundVars S (t + 1))) ∧
    ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1 ∧ ∀ t, t / r = x.val.2 →
      (e, t) ∉ c ∧ e ∉ boundVars S t ∧ e ∉ boundVars S (t + 1)

/-- The factor `1/D` for each variable that is not bound, at each time. -/
def typeWeight (D : E → ℝ) (R : ℕ) (S : Finset (Run c)) : ℝ :=
  ∏ t ∈ range R, ∏ e, if e ∈ boundVars S (t + 1) then 1 else (D e)⁻¹

theorem typeWeight_nonneg (hD : ∀ e, 1 ≤ D e) (S : Finset (Run c)) : 0 ≤ typeWeight D R S :=
  prod_nonneg fun t _ ↦ prod_nonneg fun e _ ↦ by
    have := one_pos.trans_le (hD e)
    split_ifs <;> positivity

/-- The type of a variable at a time. -/
def typeAt (S : Finset (Run c)) (y : E × ℕ) : Bool := decide (y.1 ∈ boundVars S y.2)

open scoped Classical in
theorem typeWeight_mul_eq (hcs : c ⊆ slots E R) (S : Finset (Run c)) {χ : C → Why E}
    (hχ : Fits var r S χ) : typeWeight D R S * z ^ #(marked S) =
      ∏ y ∈ slots E R, cutFactor D z (openSlots χ R r) c y (typeAt S y)
        (typeAt S (y.1, y.2 + 1)) := by
  have h1 : marked S ⊆ slots E R := (filter_subset _ _).trans hcs
  rw [typeWeight, prod_range_prod_eq' fun y ↦
    if y.1 ∈ boundVars S (y.2 + 1) then 1 else (D y.1)⁻¹, ← prod_mem_eq_pow h1, ← prod_mul_distrib]
  refine prod_congr rfl fun y _ ↦ ?_
  have h2 : y ∈ marked S ↔ y ∈ c ∧ (y.1 ∈ boundVars S y.2 ∨ y.1 ∈ boundVars S (y.2 + 1)) :=
    mem_filter
  by_cases hU : y ∈ openSlots χ R r
  · obtain ⟨-, x, hx, hyx⟩ := mem_filter.1 hU
    obtain ⟨h3, h4, h5⟩ := (hχ.2 x y.1 hx).2 y.2 hyx
    have h3 : y ∉ c := h3
    simp [cutFactor, hU, typeAt, h2, h3, h4, h5]
  by_cases hc : y ∈ c
  · by_cases h3 : y.1 ∈ boundVars S y.2 <;> by_cases h4 : y.1 ∈ boundVars S (y.2 + 1) <;>
      simp [cutFactor, hU, typeAt, h2, hc, h3, h4, jump, mul_comm]
  · have h3 : y.1 ∈ boundVars S y.2 ↔ y.1 ∈ boundVars S (y.2 + 1) := by
      rw [mem_boundVars, mem_boundVars, run_succ_of_notMem (show (y.1, y.2) ∉ c from hc)]
    by_cases h4 : y.1 ∈ boundVars S (y.2 + 1) <;>
      simp [cutFactor, hU, typeAt, h2, hc, h3, h4, stay]

open scoped Classical in
/-- **The factors of a set of bound runs** pay for the cells next to their ends. -/
theorem prod_bound_le (h0 : 0 ≤ η) (h1 : η ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hM : ∀ e, #(univ.filter fun y ↦ e ∈ var y) ≤ M e) (hξ0 : ∀ e, 0 ≤ ξ e)
    (hξ : ∀ e, 2 ^ (m + 1) * ξ e ≤ (z * η ^ M e) ^ 2) (S : Finset (Run c)) {χ : C → Why E}
    (hχ : Fits var r S χ) : ∏ x ∈ S, (2 ^ (m + 1) * ξ x.val.1) ≤
      z ^ #(marked S) * η ^ #(univ.filter fun x ↦ χ x = .inl ()) := by
  have h2 : ∀ e, 0 ≤ z * η ^ M e := fun e ↦ mul_nonneg hz (pow_nonneg h0 _)
  have h3 : ∀ e, z * η ^ M e ≤ 1 := fun e ↦ mul_le_one₀ hz1 (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  calc _ ≤ ∏ x ∈ S, (z * η ^ M x.val.1) ^ 2 :=
        prod_le_prod₀ (fun x _ ↦ mul_nonneg (by positivity) (hξ0 _)) fun x _ ↦ hξ _
    _ ≤ ∏ j ∈ marked S, (z * η ^ M j.1) := prod_bound_sq_le h2 h3 S
    _ = z ^ #(marked S) * ∏ j ∈ marked S, η ^ M j.1 := by rw [prod_mul_distrib, prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (prod_marked_le h0 h1 hM hχ.1) (pow_nonneg hz _)

/-- The types determine the set of bound runs. -/
theorem sum_runs_le_sum_types (hcs : c ⊆ slots E R) {F : (E → Fin (R + 1) → Bool) → ℝ}
    (hF : ∀ σ, 0 ≤ F σ) : ∑ S : Finset (Run c), F (fun e i ↦ typeAt S (e, i)) ≤ ∑ σ, F σ := by
  classical
  have h1 : Injective fun (S : Finset (Run c)) (e : E) (i : Fin (R + 1)) ↦ typeAt S (e, i) :=
    fun S S' h ↦ by
      ext x
      have h2 : x.val.2 < R + 1 := by
        rcases mem_starts.1 x.property with h3 | ⟨t, h3, h4⟩
        · omega
        · have := mem_slots.1 (hcs h4)
          simp only at this
          omega
      have h3 := congrFun (congrFun h x.val.1) ⟨x.val.2, h2⟩
      simp only [typeAt, decide_eq_decide, mem_boundVars, run_self] at h3
      exact h3
  rw [← sum_image (f := F) (g := fun (S : Finset (Run c)) (e : E) (i : Fin (R + 1)) ↦
    typeAt S (e, i)) fun S _ S' _ h ↦ h1 h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ ↦ hF σ

/-- The number of the variables that are not bound and the constraints: the weight of one history is
at most the sum over the reasons. -/
def reasonSum (D : E → ℝ) (Λ w : ℝ) (R r : ℕ) (var : Y → Finset E) (C : Finset (Y × ℕ))
    (S : Finset (Run c)) : ℝ :=
  open scoped Classical in
  Λ ^ R * ∑ χ : C → Why E, if Fits var r S χ then
    (w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ())) * typeWeight D R S else 0

theorem reasonSum_nonneg (hD : ∀ e, 1 ≤ D e) {Λ w : ℝ} (hΛ : 0 ≤ Λ) (hw : 1 ≤ w)
    (S : Finset (Run c)) : 0 ≤ reasonSum D Λ w R r var C S := by
  have h1 := typeWeight_nonneg (R := R) hD S
  have h2 := one_pos.trans_le hw
  refine mul_nonneg (pow_nonneg hΛ _) (sum_nonneg fun χ _ ↦ ?_)
  split_ifs <;> positivity

variable {X P : Type*} [Fintype P] {bd : P → Finset E} {flat : P → (E → X) → Prop}
  {con : Y → Finset P} {kinds : Y → Finset E → Prop} {W : (E → X) → ℝ} {Λ w k : ℝ}

open scoped Classical in
/-- **The hypotheses of the sum over the histories.** The parameters are explained in the module
docstring. -/
structure IsControlled [Fintype X] (bd : P → Finset E) (flat : P → (E → X) → Prop)
    (var : Y → Finset E) (con : Y → Finset P) (kinds : Y → Finset E → Prop) (W : (E → X) → ℝ)
    (D ξ : E → ℝ) (M : E → ℕ) (κ m r : ℕ) (Λ w η z k : ℝ) : Prop where
  steps_pos : 0 < r
  one_le_D : ∀ e, 1 ≤ D e
  Λ_nonneg : 0 ≤ Λ
  one_le_w : 1 ≤ w
  η_nonneg : 0 ≤ η
  η_le : η ≤ 1
  z_nonneg : 0 ≤ z
  z_le : z ≤ 1
  one_le_k : 1 ≤ k
  card_cells : ∀ e, #(univ.filter fun y ↦ e ∈ var y) ≤ M e
  card_constraints : ∀ e, #(univ.filter fun p ↦ e ∈ bd p) ≤ m
  ξ_nonneg : ∀ e, 0 ≤ ξ e
  ξ_le : ∀ e, ξ e ≤ 1
  /-- A constraint pays for its runs. -/
  pays : ∀ p, κ / (Fintype.card X : ℝ) ≤ ∏ e ∈ bd p, ξ e
  pays_return : ∀ e, κ / (Fintype.card X : ℝ) ≤ ξ e ^ 2
  /-- What the runs pay for. -/
  cost : ∀ e, 2 ^ (m + 1) * (k * ξ e) ≤ (z * η ^ M e) ^ 2
  /-- A constraint depends on its variables only. -/
  congr : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g'
  one_le_card : 1 ≤ κ
  /-- A constraint allows few values of each of its variables. -/
  card_values : ∀ p, ∀ e ∈ bd p, ∀ g, #(univ.filter fun x ↦ flat p (update g e x)) ≤ κ
  con_subset : ∀ y, ∀ p ∈ con y, bd p ⊆ var y
  weight_nonneg : ∀ g, 0 ≤ W g
  /-- **The energy inequality**, for one configuration and every set of variables that contains
  those of the satisfied constraints. -/
  energy : ∀ (S : Finset E) (g : E → X), (∀ p, flat p g → bd p ⊆ S) →
    W g * ∏ e, (if e ∈ S then 1 else D e) ≤ Λ * w⁻¹ ^ #(costlyCells bd flat var con kinds S g)

variable [Fintype X]

open scoped Classical in
/-- **The weight of one history with bad cells.** -/
theorem weight_le_reasonSum (H : IsControlled bd flat var con kinds W D ξ M κ m r Λ w η z k)
    (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) (u : Run c → X) :
    (if ∀ x ∈ C, IsBadCellAt bd flat var con kinds r (hist u) x then
      ∏ t ∈ range R, W (hist u (t + 1)) else 0) ≤
        reasonSum D Λ w R r var C (bound bd flat r u) := by
  have hr := H.steps_pos
  have hD := H.one_le_D
  have hΛ := H.Λ_nonneg
  have hw := H.one_le_w
  split_ifs with hbad
  swap
  · exact reasonSum_nonneg hD hΛ hw _
  set S := bound bd flat r u with hS
  have hw0 : 0 < w := one_pos.trans_le hw
  have hsat : ∀ t p, flat p (hist u t) → bd p ⊆ boundVars S t := fun t p h e he ↦
    mem_boundVars.2 (mem_bound_of_flat H.congr u h he)
  choose χ hχ using fun x : C ↦ exists_reason bd flat var con kinds r c (boundVars S) (hist u) hr
    H.congr H.con_subset (fun e t h ↦ by rw [mem_boundVars, mem_boundVars, run_succ_of_notMem h])
      (fun e t h ↦ congrArg u (run_succ_of_notMem h)) hsat
        (fun e t h1 h2 ↦ mem_boundVars.2 (mem_bound_of_return u h1 h2)) (hbad x.val x.property)
  have hfits : Fits var r S χ := ⟨fun x hx ↦ by
    have := hχ x
    rw [hx] at this
    exact this, fun x e hx ↦ by
      have := hχ x
      rw [hx] at this
      exact this⟩
  have hT := typeWeight_nonneg (R := R) hD S
  -- the energy
  have h1 : ∀ t ∈ range R, W (hist u (t + 1)) ≤ Λ * w⁻¹ ^ #(costlyCells bd flat var con kinds
      (boundVars S (t + 1)) (hist u (t + 1))) *
        ∏ e, (if e ∈ boundVars S (t + 1) then 1 else (D e)⁻¹) := fun t _ ↦ by
    have h2 := H.energy (boundVars S (t + 1)) (hist u (t + 1)) fun p hp ↦ hsat _ p hp
    have h3 : ∏ e, (if e ∈ boundVars S (t + 1) then 1 else (D e)⁻¹) =
        (∏ e, (if e ∈ boundVars S (t + 1) then 1 else D e))⁻¹ := by
      rw [← prod_inv_distrib]
      exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
    have h4 : 0 < ∏ e, (if e ∈ boundVars S (t + 1) then 1 else D e) := prod_pos fun e _ ↦ by
      split_ifs
      exacts [one_pos, one_pos.trans_le (hD e)]
    rw [h3, ← div_eq_mul_inv, le_div_iff₀ h4]
    exact h2
  have h2 := card_costly_le (h := hist u) hr hCR hχ
  have h3 : w⁻¹ ^ (∑ t ∈ range R, #(costlyCells bd flat var con kinds (boundVars S (t + 1))
      (hist u (t + 1)))) ≤ (w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ())) := by
    rw [← inv_pow, ← pow_mul]
    exact pow_le_pow_of_le_one (inv_nonneg.2 hw0.le) (inv_le_one_of_one_le₀ hw) h2
  calc _ ≤ _ := prod_le_prod₀ (fun t _ ↦ H.weight_nonneg _) h1
    _ = Λ ^ R * (w⁻¹ ^ (∑ t ∈ range R, #(costlyCells bd flat var con kinds (boundVars S (t + 1))
        (hist u (t + 1)))) * typeWeight D R S) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum,
        typeWeight, mul_assoc]
    _ ≤ Λ ^ R * ((w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ())) * typeWeight D R S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hT) (pow_nonneg hΛ _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΛ _)
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun χ ↦ if Fits var r S χ then
        (w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ())) * typeWeight D R S else 0)
          (fun χ _ ↦ by split_ifs <;> positivity) (mem_univ χ))
      simp only [hfits, ite_true]

/-- The costs of the reasons `χ` except that of a missing cut. -/
def reasonCost (η w : ℝ) (r : ℕ) (χ : C → Why E) : ℝ :=
  open scoped Classical in
  η ^ #(univ.filter fun x ↦ χ x = .inl ()) *
    (w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ()))

theorem reasonCost_nonneg (hη : 0 ≤ η) (hw : 1 ≤ w) (χ : C → Why E) :
    0 ≤ reasonCost η w r χ := by
  have := one_pos.trans_le hw
  unfold reasonCost
  positivity

open scoped Classical in
/-- **The sum over the sets of bound runs** for given cuts and reasons. -/
theorem sum_bound_runs_le (H : IsControlled bd flat var con kinds W D ξ M κ m r Λ w η z k)
    (hcs : c ⊆ slots E R) (χ : C → Why E) :
    ∑ S : Finset (Run c), (if Fits var r S χ then
      (w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ())) * typeWeight D R S else 0) *
        ∏ x ∈ S, (2 ^ (m + 1) * (k * ξ x.val.1)) ≤
      if ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1 then
        reasonCost η w r χ * pathSum D z R (openSlots χ R r) c else 0 := by
  have hw0 : 0 < w := one_pos.trans_le H.one_le_w
  have hcost := reasonCost_nonneg (r := r) H.η_nonneg H.one_le_w χ
  by_cases hχ : ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1
  swap
  · rw [if_neg hχ]
    refine (sum_eq_zero fun S _ ↦ ?_).le
    rw [if_neg fun h ↦ hχ fun x e hx ↦ (h.2 x e hx).1, zero_mul]
  rw [if_pos hχ]
  have h0 := pathProd_nonneg (R := R) H.one_le_D H.z_nonneg (openSlots χ R r) c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_runs_le_sum_types hcs h0) hcost)
  rw [mul_sum]
  refine sum_le_sum fun S _ ↦ ?_
  by_cases hS : Fits var r S χ
  swap
  · rw [if_neg hS, zero_mul]
    exact mul_nonneg hcost (h0 _)
  have h1 := prod_bound_le H.η_nonneg H.η_le H.z_nonneg H.z_le H.card_cells
    (ξ := fun e ↦ k * ξ e) (fun e ↦ mul_nonneg (zero_le_one.trans H.one_le_k) (H.ξ_nonneg e))
    H.cost S hS
  have h2 : pathProd D z R (openSlots χ R r) c (fun e i ↦ typeAt S (e, i)) =
      typeWeight D R S * z ^ #(marked S) := by
    rw [typeWeight_mul_eq hcs S hS]
    refine prod_congr rfl fun y hy ↦ ?_
    have h3 := mem_slots.1 hy
    rw [stopped_of_le _ h3.le, stopped_of_le _ (Nat.succ_le_of_lt h3)]
  have h3 : 0 ≤ (w ^ r)⁻¹ ^ #(univ.filter fun x ↦ χ x = .inr (.inl ())) := by positivity
  rw [if_pos hS, h2, reasonCost]
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 (typeWeight_nonneg H.one_le_D S))).trans_eq ?_
  ring

open scoped Classical in
/-- **The sum over the values of all runs** for given cuts. -/
theorem sum_values_le [DecidableEq X] [Nonempty X] {K : E → X → X → ℝ} (hK : IsStepKernel K k)
    (H : IsControlled bd flat var con kinds W D ξ M κ m r Λ w η z k)
    (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) (hcs : c ⊆ slots E R) :
    ∑ u : Run c → X, runWeight K c u *
      (if ∀ x ∈ C, IsBadCellAt bd flat var con kinds r (hist u) x then
        ∏ t ∈ range R, W (hist u (t + 1)) else 0) ≤
      (Fintype.card X : ℝ) ^ (Fintype.card E + #c) * (Λ ^ R * ∑ χ : C → Why E,
        if ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1 then
          reasonCost η w r χ * pathSum D z R (openSlots χ R r) c else 0) := by
  have hD := H.one_le_D
  refine (sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (weight_le_reasonSum H hCR u)
    (runWeight_nonneg hK.nonneg u)).trans ?_
  refine (sum_bound_le (r := r) hK H.congr H.one_le_card H.card_values H.card_constraints
    H.ξ_nonneg H.ξ_le H.pays H.pays_return
    fun S ↦ reasonSum_nonneg hD H.Λ_nonneg H.one_le_w S).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [reasonSum, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ ?_) (pow_nonneg H.Λ_nonneg _)
  exact sum_bound_runs_le H hcs χ

/-! ### The sum over the paths -/

/-- The cost of a reason at one cell. -/
def cellCost (var : Y → Finset E) (η k θ : ℝ) (x : Y × ℕ) : Why E → ℝ :=
  Sum.elim (fun _ ↦ η) (Sum.elim (fun _ ↦ k) fun e ↦ if e ∈ var x.1 then θ else 0)

/-- The sum over the reasons of one cell. -/
theorem sum_reasons_le {v : ℕ} (hv : ∀ y, #(var y) ≤ v) {θ : ℝ} (hθ : 0 ≤ θ) (k : ℝ) (x : Y × ℕ) :
    ∑ ρ : Why E, cellCost var η k θ x ρ ≤ η + k + v * θ := by
  have h1 : ∑ e : E, (if e ∈ var x.1 then θ else 0) ≤ v * θ := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hv x.1)) hθ
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, cellCost, Sum.elim_inl,
    Sum.elim_inr]
  linarith

open scoped Classical in
/-- The sum over the cuts and the types for given reasons. -/
theorem sum_cuts_le (H : IsControlled bd flat var con kinds W D ξ M κ m r Λ w η z k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : ∀ e, (D e ^ r)⁻¹ ≤ θ ^ M e)
    (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) (χ : C → Why E) :
    ∑ c ∈ (slots E R).powerset, (∏ y ∈ c, (D y.1 - 1)) *
      (if ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1 then
        reasonCost η w r χ * pathSum D z R (openSlots χ R r) c else 0) ≤
      growth D z R * ∏ x : C, cellCost var η (w ^ r)⁻¹ θ x.val (χ x) := by
  have hD := H.one_le_D
  have hw0 : 0 < w := one_pos.trans_le H.one_le_w
  have hη := H.η_nonneg
  have hA0 := growth_nonneg (R := R) hD H.z_nonneg
  by_cases hχ : ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1
  swap
  · simp only [if_neg hχ, mul_zero, sum_const_zero]
    refine mul_nonneg hA0 (prod_nonneg fun x _ ↦ ?_)
    rcases χ x with u | u | e <;> simp only [cellCost, Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs) <;> positivity
  simp only [if_pos hχ, mul_left_comm _ (reasonCost η w r χ)]
  rw [← mul_sum]
  have h4 := sum_pathSum_le (R := R) hD H.z_nonneg (U := openSlots χ R r) (filter_subset _ _)
  have h5 := prod_uncut_le H.steps_pos hCR hD hθ0 hθ1 hθ H.card_cells hχ
  have h6 : ∏ x : C, cellCost var η (w ^ r)⁻¹ θ x.val (χ x) = reasonCost η w r χ *
      θ ^ #(univ.filter fun x ↦ ∃ e, χ x = .inr (.inr e)) := by
    rw [reasonCost, ← prod_mem_eq_pow (subset_univ _), ← prod_mem_eq_pow (subset_univ _),
      ← prod_mem_eq_pow (subset_univ _), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ ↦ ?_
    rcases hx : χ x with u | u | e
    · simp [cellCost, hx]
    · simp [cellCost, hx]
    · simp [cellCost, hx, hχ x e hx]
  rw [h6, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hA0))
    (reasonCost_nonneg hη H.one_le_w χ)

open scoped Classical in
/-- **The sum over the cuts, the types and the reasons.** -/
theorem sum_reasons_cuts_le (H : IsControlled bd flat var con kinds W D ξ M κ m r Λ w η z k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : ∀ e, (D e ^ r)⁻¹ ≤ θ ^ M e) {v : ℕ}
    (hv : ∀ y, #(var y) ≤ v) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) :
    ∑ c ∈ (slots E R).powerset, (∏ y ∈ c, (D y.1 - 1)) * ∑ χ : C → Why E,
        (if ∀ x e, χ x = .inr (.inr e) → e ∈ var x.val.1 then
          reasonCost η w r χ * pathSum D z R (openSlots χ R r) c else 0) ≤
      growth D z R * (η + (w ^ r)⁻¹ + v * θ) ^ #C := by
  have hw0 : 0 < w := one_pos.trans_le H.one_le_w
  have hη := H.η_nonneg
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun χ _ ↦ sum_cuts_le H hθ0 hθ1 hθ hCR χ).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (growth_nonneg H.one_le_D H.z_nonneg)
  have h7 := (prod_univ_sum (fun _ : C ↦ (univ : Finset (Why E)))
    fun x ↦ cellCost var η (w ^ r)⁻¹ θ x.val).symm
  rw [Fintype.piFinset_univ] at h7
  rw [h7, show #C = Fintype.card C from (Fintype.card_coe C).symm, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun x _ ↦ sum_nonneg fun ρ _ ↦ ?_) fun x _ ↦
    sum_reasons_le hv hθ0 _ x.val
  rcases ρ with u | u | e <;> simp only [cellCost, Sum.elim_inl, Sum.elim_inr] <;>
    (try split_ifs) <;> positivity

open scoped Classical in
/-- **The sum over the paths as a sum over the cuts and the values of the runs.** -/
theorem sum_paths_le_sum_cuts [DecidableEq X] {K : E → X → X → ℝ} (hK : ∀ e a b, 0 ≤ K e a b)
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hW : ∀ g, 0 ≤ W g) (B : (ℕ → E → X) → Prop) [DecidablePred B] :
    ∑ g : Fin (R + 1) → E → X, (if B (stopped g) then
      ∏ t ∈ range R, ((∏ e, (x e * K e (stopped g t e) (stopped g (t + 1) e) +
        if stopped g (t + 1) e = stopped g t e then 1 else 0)) * W (stopped g (t + 1))) else 0) ≤
      ∑ c ∈ (slots E R).powerset, (∏ y ∈ c, x y.1) * ∑ u : Run c → X, runWeight K c u *
        if B (hist u) then ∏ t ∈ range R, W (hist u (t + 1)) else 0 := by
  set T : (ℕ → E → X) → ℝ := fun h ↦ if B h then ∏ t ∈ range R, W (h (t + 1)) else 0 with hT
  have hT0 : ∀ h, 0 ≤ T h := fun h ↦ by
    simp only [hT]
    split_ifs
    exacts [prod_nonneg fun t _ ↦ hW _, le_rfl]
  set k : (ℕ → E → X) → E × ℕ → ℝ := fun h y ↦ K y.1 (h y.2 y.1) (h (y.2 + 1) y.1) with hk
  have hk0 : ∀ h (c : Finset (E × ℕ)), 0 ≤ ∏ y ∈ c, k h y := fun h c ↦
    prod_nonneg fun y _ ↦ hK _ _ _
  -- the paths that change only at the cuts
  set A : Finset (E × ℕ) → Finset (Fin (R + 1) → E → X) := fun c ↦
    univ.filter fun g ↦ ∀ e t, (e, t) ∉ c → stopped g (t + 1) e = stopped g t e with hA
  have h1 : ∀ g : Fin (R + 1) → E → X, (if B (stopped g) then
      ∏ t ∈ range R, ((∏ e, (x e * K e (stopped g t e) (stopped g (t + 1) e) +
        if stopped g (t + 1) e = stopped g t e then 1 else 0)) * W (stopped g (t + 1))) else 0) ≤
      ∑ c ∈ (slots E R).powerset, if g ∈ A c then
        (∏ y ∈ c, x y.1) * ((∏ y ∈ c, k (stopped g) y) * T (stopped g)) else 0 :=
    fun g ↦ by
      have h2 : (if B (stopped g) then ∏ t ∈ range R,
          ((∏ e, (x e * K e (stopped g t e) (stopped g (t + 1) e) +
            if stopped g (t + 1) e = stopped g t e then 1 else 0)) * W (stopped g (t + 1)))
            else 0) = (∏ y ∈ slots E R, (x y.1 * k (stopped g) y +
                if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then 1 else 0)) * T (stopped g) := by
        rw [← prod_range_prod_eq' fun y ↦ x y.1 * k (stopped g) y +
          if stopped g (y.2 + 1) y.1 = stopped g y.2 y.1 then (1 : ℝ) else 0]
        simp only [hT]
        split_ifs
        · rw [prod_mul_distrib]
        · rw [mul_zero]
      rw [h2, prod_add_eq_sum_powerset, sum_mul]
      refine sum_le_sum fun c hc ↦ ?_
      have hcs := mem_powerset.1 hc
      split_ifs with hg
      · have hg := (mem_filter.1 hg).2
        have h7 : ∏ y ∈ c, (x y.1 * k (stopped g) y) =
            ∏ y ∈ slots E R, if y ∈ c then x y.1 * k (stopped g) y else 1 := by
          rw [prod_ite_mem, inter_eq_right.2 hcs]
        rw [← mul_assoc, ← prod_mul_distrib, h7]
        refine (congrArg (· * T (stopped g)) (prod_congr rfl fun y _ ↦ ?_)).le
        by_cases hy : y ∈ c
        · simp [hy]
        · simp [hy, hg y.1 y.2 hy]
      · have h3 : ∃ e t, (e, t) ∉ c ∧ stopped g (t + 1) e ≠ stopped g t e := by
          by_contra! h
          exact hg (mem_filter.2 ⟨mem_univ _, h⟩)
        obtain ⟨e, t, h3, h4⟩ := h3
        have h5 : (e, t) ∈ slots E R := mem_slots.2 (by
          by_contra h
          refine h4 ?_
          have : min (t + 1) R = min t R := by simp only at h; omega
          simp only [stopped, this])
        rw [prod_eq_zero h5 (by simp [h3, h4]), zero_mul]
  refine (sum_le_sum fun g _ ↦ h1 g).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun c hc ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun y _ ↦ hx _)
  -- a path is given by the values of its runs
  set φ : (Fin (R + 1) → E → X) → Run c → X := fun g y ↦ stopped g y.val.2 y.val.1 with hφ
  have h2 : ∀ g ∈ A c, hist (φ g) = stopped g := fun g hg ↦ hist_eq (mem_filter.1 hg).2
  have h3 : Set.InjOn φ (A c) := fun g hg g' hg' h ↦ by
    have h4 : stopped g = stopped g' := by rw [← h2 g hg, h, h2 g' hg']
    funext i
    have h5 := congrFun h4 i
    rwa [stopped_of_le _ (Nat.lt_succ_iff.1 i.isLt), stopped_of_le _ (Nat.lt_succ_iff.1 i.isLt)]
      at h5
  have h4 : ∀ u : Run c → X, runWeight K c u = ∏ y ∈ c, k (hist u) y := fun _ ↦ rfl
  simp only [h4]
  calc ∑ g ∈ A c, (∏ y ∈ c, k (stopped g) y) * T (stopped g) =
        ∑ g ∈ A c, (∏ y ∈ c, k (hist (φ g)) y) * T (hist (φ g)) :=
        sum_congr rfl fun g hg ↦ by rw [h2 g hg]
    _ = ∑ u ∈ (A c).image φ, (∏ y ∈ c, k (hist u) y) * T (hist u) :=
        (sum_image (f := fun u : Run c → X ↦ (∏ y ∈ c, k (hist u) y) * T (hist u)) h3).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦
        mul_nonneg (hk0 _ _) (hT0 _)

theorem sum_cuts_mul {q : ℝ} {x : E → ℝ} (hDx : ∀ e, D e = 1 + x e * q)
    (A : Finset (Finset (E × ℕ))) (a : Finset (E × ℕ) → ℝ) :
    ∑ c ∈ A, (∏ y ∈ c, x y.1) * (q ^ (Fintype.card E + #c) * (Λ ^ R * a c)) =
      q ^ Fintype.card E * Λ ^ R * ∑ c ∈ A, (∏ y ∈ c, (D y.1 - 1)) * a c := by
  rw [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have h3 : ∏ y ∈ c, (D y.1 - 1) = (∏ y ∈ c, x y.1) * q ^ #c := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun y _ ↦ by rw [hDx, add_sub_cancel_left]
  rw [h3, pow_add]
  ring

theorem growth_mul (q : ℝ) : ∏ e, (2 * q * (1 + 2 * (D e - 1) * z) ^ R) =
    q ^ Fintype.card E * growth D z R := by
  rw [growth, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ by ring

open scoped Classical in
/-- **The sum over the paths with many bad cells.** See the module docstring. -/
theorem sum_bad_le [DecidableEq X] [Nonempty X] {K : E → X → X → ℝ} (hK : IsStepKernel K k)
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hDx : ∀ e, D e = 1 + x e * Fintype.card X)
    (H : IsControlled bd flat var con kinds W D ξ M κ m r Λ w η z k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : ∀ e, (D e ^ r)⁻¹ ≤ θ ^ M e) {v : ℕ}
    (hv : ∀ y, #(var y) ≤ v) (hCR : ∀ x ∈ C, r * (x.2 + 1) ≤ R) :
    ∑ g : Fin (R + 1) → E → X, (if ∀ y ∈ C, IsBadCellAt bd flat var con kinds r (stopped g) y then
      ∏ t ∈ range R, ((∏ e, (x e * K e (stopped g t e) (stopped g (t + 1) e) +
        if stopped g (t + 1) e = stopped g t e then 1 else 0)) * W (stopped g (t + 1))) else 0) ≤
      (∏ e, (2 * Fintype.card X * (1 + 2 * (D e - 1) * z) ^ R)) * Λ ^ R *
        (η + (w ^ r)⁻¹ + v * θ) ^ #C := by
  have hxc : ∀ c : Finset (E × ℕ), 0 ≤ ∏ y ∈ c, x y.1 := fun c ↦ prod_nonneg fun y _ ↦ hx _
  have h1 := sum_le_sum fun c (hc : c ∈ (slots E R).powerset) ↦ mul_le_mul_of_nonneg_left
    (sum_values_le hK H hCR (mem_powerset.1 hc)) (hxc c)
  have h0 := sum_paths_le_sum_cuts (R := R) hK.nonneg hx H.weight_nonneg
    fun h ↦ ∀ y ∈ C, IsBadCellAt bd flat var con kinds r h y
  refine h0.trans (h1.trans ?_)
  rw [sum_cuts_mul hDx]
  have h4 := sum_reasons_cuts_le H hθ0 hθ1 hθ hv hCR
  refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (pow_nonneg H.Λ_nonneg _))).trans_eq ?_
  rw [growth_mul]
  ring

end Bound

end LGT.RunConstraints

end
