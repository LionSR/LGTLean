/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianSectorTraces

/-!
# Traces of the gauge theory of a finite abelian group with charges

`G` is a finite abelian group with `q` elements, and `R_v` the projection to charge zero at the
vertex `v`, the mean of the gauge transformations at `v`.

* `LGT.AbelianFields.chargeKernel x = Π_v (1 + x R_v)`, as a sum over the gauge transformations with
  nonnegative coefficients; `LGT.AbelianFields.exp_chargeSum`: `e^{w Σ_v R_v}` is this kernel at
  `x = e^w - 1`.
* `LGT.AbelianFields.chargedMatrix a b J`: the matrix of
  `a Σ_e P_e + b Σ_p Q_p + J Σ_v R_v` on all functions of the configurations.
* `LGT.AbelianFields.trace_charged_mem_Icc`: its partition function is that of the gauge-invariant
  states times `e^{u J |V|}`, up to a factor between `(1 - e^{-u J})^{|V|}` and
  `(1 + (q - 1) e^{-u J})^{|V|}`.
* `LGT.AbelianFields.exists_chargedTrace`: **for decaying dual clusters and `J > 0` it is
  `q² e^{u Λ}` at the times `u = L, 2 L, 3 L`, up to an exponentially small relative error**, with
  the same constants for all smaller `a`.

*Proof of the bounds.* The traces of `U_k e^{u M}`, `U_k` a gauge transformation, are nonnegative,
since the matrices have nonnegative entries. So bounds for the coefficients of `U_k` are enough; no
characters are used.
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement PottsTrace

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The projections to charge zero -/

variable (G L) in
/-- The sum of the projections to charge zero, in the form of a sum over the gauge
transformations. -/
def chargeSum : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  ∑ k, siteSum (ZMod L × ZMod L) G 1 k • gaugeMatrix k

/-- It is the sum over the vertices of the means over the gauge transformations at a vertex. -/
theorem chargeSum_eq : chargeSum G L =
    ∑ v, (Fintype.card G : ℝ)⁻¹ • ∑ c, gaugeMatrix (Pi.mulSingle v c) := by
  have h1 : ∀ v : ZMod L × ZMod L, ∑ c, gaugeMatrix (L := L) (Pi.mulSingle v c) =
      ∑ k : ZMod L × ZMod L → G, (∏ u ∈ univ.erase v,
        if (1 : ZMod L × ZMod L → G) u = k u then (1 : ℝ) else 0) • gaugeMatrix k := fun v ↦ by
    symm
    have hinj : Function.Injective fun c : G ↦ (Pi.mulSingle v c : ZMod L × ZMod L → G) :=
      fun c c' h ↦ by simpa using congrFun h v
    rw [← sum_image (s := univ) (g := fun c : G ↦ (Pi.mulSingle v c : ZMod L × ZMod L → G))
      (f := fun k ↦ gaugeMatrix k) fun c _ c' _ h ↦ hinj h]
    symm
    refine (sum_congr rfl fun k hk ↦ ?_).trans (sum_subset (subset_univ _) fun k _ hk ↦ ?_)
    · obtain ⟨c, -, rfl⟩ := mem_image.1 hk
      rw [prod_eq_one fun u hu ↦ ?_, one_smul]
      rw [Pi.mulSingle_eq_of_ne (ne_of_mem_erase hu), Pi.one_apply, ite_eq_left rfl]
    · obtain ⟨u, hu, h⟩ : ∃ u, u ≠ v ∧ k u ≠ 1 := by
        by_contra! h
        refine hk (mem_image.2 ⟨k v, mem_univ _, funext fun u ↦ ?_⟩)
        by_cases huv : u = v
        · subst huv; rw [Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne huv, h u huv]
      rw [prod_eq_zero (mem_erase.2 ⟨hu, mem_univ u⟩) (ite_eq_right fun h' ↦ h h'.symm), zero_smul]
  simp only [h1, smul_sum, smul_smul]
  rw [sum_comm, chargeSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_smul]
  rfl

variable (G L) in
/-- **The kernel** `Π_v (1 + x R_v)`. -/
def chargeKernel (x : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  ∑ k, siteKernel (ZMod L × ZMod L) G x 1 k • gaugeMatrix k

theorem chargeKernel_zero : chargeKernel G L 0 = 1 := by
  simp only [chargeKernel, siteKernel_zero, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true, map_one]

theorem chargeKernel_mul (x y : ℝ) :
    chargeKernel G L x * chargeKernel G L y = chargeKernel G L (x + y + x * y) := by
  have h1 : ∀ k j : ZMod L × ZMod L → G, siteKernel (ZMod L × ZMod L) G y 1 (k⁻¹ * j) =
      siteKernel (ZMod L × ZMod L) G y k j := fun k j ↦ by
    simp only [siteKernel, of_apply]
    refine prod_congr rfl fun v _ ↦ ?_
    congr 1
    refine if_congr ?_ rfl rfl
    rw [Pi.one_apply, Pi.mul_apply, Pi.inv_apply, eq_comm, inv_mul_eq_one]
  simp only [chargeKernel]
  rw [← siteKernel_mul, Matrix.sum_mul]
  have h2 : ∀ k : ZMod L × ZMod L → G, (siteKernel (ZMod L × ZMod L) G x 1 k • gaugeMatrix k) *
      ∑ j, siteKernel (ZMod L × ZMod L) G y 1 j • gaugeMatrix j =
        ∑ j, (siteKernel (ZMod L × ZMod L) G x 1 k * siteKernel (ZMod L × ZMod L) G y k j) •
          gaugeMatrix (L := L) j := fun k ↦ by
    rw [Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft k⁻¹)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.coe_mulLeft, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul,
      mul_inv_cancel_left]
  rw [sum_congr rfl fun k _ ↦ h2 k, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_smul, Matrix.mul_apply]

theorem chargeKernel_pow (x : ℝ) (n : ℕ) :
    chargeKernel G L x ^ n = chargeKernel G L ((1 + x) ^ n - 1) := by
  induction n with
  | zero => simp [chargeKernel_zero]
  | succ n ih =>
    rw [pow_succ, ih, chargeKernel_mul]
    congr 1
    ring

theorem hasDerivAt_siteKernel (X K : Type*) [Fintype X] [DecidableEq X] [CommGroup K] [Fintype K]
    [DecidableEq K] (β : ℝ) :
    HasDerivAt (fun t ↦ siteKernel X K (t * β)) (β • siteSum X K) 0 := by
  have h := hasDerivAt_stepMatrix (X := X) (K := K) (F := Empty) Empty.elim Empty.elim Empty.elim
    0 β
  have h2 : (fun t : ℝ ↦ stepMatrix (X := X) (K := K) (F := Empty) Empty.elim Empty.elim
      Empty.elim (t * 0) (t * β)) = fun t ↦ siteKernel X K (t * β) := by
    funext t
    ext s s'
    simp [stepMatrix, siteKernel]
  rw [h2, zero_smul, zero_add] at h
  exact h

theorem hasDerivAt_chargeKernel (J : ℝ) :
    HasDerivAt (fun t ↦ chargeKernel G L (t * J)) (J • chargeSum G L) 0 := by
  have h1 : ∀ k : ZMod L × ZMod L → G, HasDerivAt
      (fun t ↦ siteKernel (ZMod L × ZMod L) G (t * J) 1 k)
        (J * siteSum (ZMod L × ZMod L) G 1 k) 0 := fun k ↦ by
    have h2 : Continuous fun M : Matrix (ZMod L × ZMod L → G) (ZMod L × ZMod L → G) ℝ ↦ M 1 k :=
      continuous_id.matrix_elem 1 k
    let ℓ : Matrix (ZMod L × ZMod L → G) (ZMod L × ZMod L → G) ℝ →L[ℝ] ℝ :=
      ⟨{ toFun := fun M ↦ M 1 k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, h2⟩
    exact ℓ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_siteKernel (ZMod L × ZMod L) G J)
  have h3 : J • chargeSum G L =
      ∑ k, (J * siteSum (ZMod L × ZMod L) G 1 k) • gaugeMatrix (L := L) k := by
    rw [chargeSum, smul_sum]
    exact sum_congr rfl fun k _ ↦ smul_smul _ _ _
  rw [h3]
  exact HasDerivAt.fun_sum fun k _ ↦ (h1 k).smul_const _

theorem continuous_chargeKernel : Continuous (chargeKernel G L) := by
  refine continuous_finsetSum _ fun k _ ↦ Continuous.fun_smul ?_ continuous_const
  simp only [siteKernel, of_apply]
  fun_prop

/-- **The exponential of the sum of the projections.** -/
theorem exp_chargeSum (w : ℝ) :
    NormedSpace.exp (w • chargeSum G L) = chargeKernel G L (Real.exp w - 1) := by
  have h1 := tendsto_pow_exp (by simp [chargeKernel_zero]) (hasDerivAt_chargeKernel (G := G)
    (L := L) w) 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add 1
  have h3 := tendsto_pow_exp (𝔸 := ℝ) (F := fun t ↦ 1 + t * w) (by simp) h2 1
  rw [Nat.cast_one, one_smul] at h1 h3
  refine tendsto_nhds_unique h1 ?_
  have h4 := ((continuous_chargeKernel (G := G) (L := L)).tendsto _).comp (h3.sub_const 1)
  rw [← Real.exp_eq_exp_ℝ] at h4
  refine h4.congr fun m ↦ ?_
  simp only [Function.comp_apply, chargeKernel_pow]

/-! ### The partition function -/

variable (G L) in
/-- **The matrix of `a Σ_e P_e + b Σ_p Q_p + J Σ_v R_v`.** -/
def chargedMatrix (a b J : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  groupMatrix G L a b + J • chargeSum G L

theorem isHermitian_chargeSum : (chargeSum G L).IsHermitian := by
  ext g g'
  rw [conjTranspose_apply, star_trivial, chargeSum, Matrix.sum_apply, Matrix.sum_apply,
    ← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Equiv.inv_apply, gaugeMatrix_apply, gaugeMatrix_apply]
  congr 1
  · simp only [siteSum, of_apply, Pi.one_apply, Pi.inv_apply, eq_comm (a := (1 : G)), inv_eq_one]
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
    · rintro rfl
      rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]

theorem isHermitian_chargedMatrix (a b J : ℝ) : (chargedMatrix G L a b J).IsHermitian :=
  (isHermitian_groupMatrix a b).add (isHermitian_chargeSum.smul (IsSelfAdjoint.all J))

theorem groupMatrix_gauge (a b : ℝ) (k : ZMod L × ZMod L → G) (g g' : TorusLink L L → G) :
    groupMatrix G L a b (gaugeAct (Λ := rectangularTorus L L) k g)
      (gaugeAct (Λ := rectangularTorus L L) k g') = groupMatrix G L a b g g' := by
  have h1 : ∀ u : TorusLink L L, gaugeAct (Λ := rectangularTorus L L) k g u =
      gaugeAct (Λ := rectangularTorus L L) k g' u ↔ g u = g' u := fun u ↦ by
    simp only [gaugeAct, mul_left_inj, mul_right_inj]
  have h2 : gaugeAct (Λ := rectangularTorus L L) k g = gaugeAct (Λ := rectangularTorus L L) k g' ↔
      g = g' := by
    simp only [funext_iff, h1]
  have h3 : flux (torusPlaquettes L L) (gaugeAct (Λ := rectangularTorus L L) k g) =
      flux (torusPlaquettes L L) g := by
    rw [AbelianPotts.gaugeAct_eq_mul, map_mul, AbelianPotts.flux_gaugeAct_one, one_mul]
  simp only [groupMatrix, Matrix.add_apply, Matrix.smul_apply, siteSum, of_apply, diagonal_apply,
    h1, h2, h3]

theorem commute_gaugeMatrix (a b : ℝ) (k : ZMod L × ZMod L → G) :
    Commute (gaugeMatrix k) (groupMatrix G L a b) := by
  ext g g'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [gaugeMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have h1 : ∀ x : TorusLink L L → G, g' = gaugeAct (Λ := rectangularTorus L L) k x ↔
      x = gaugeAct (Λ := rectangularTorus L L) k⁻¹ g' := fun x ↦ by
    constructor
    · rintro rfl
      rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
    · rintro rfl
      rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
  simp only [h1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [← groupMatrix_gauge a b k g, gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]

/-- **The partition function with charges**, in terms of that of the gauge-invariant states. -/
theorem trace_charged_mem_Icc {a b J u : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J) (hu : 0 ≤ u) :
    (NormedSpace.exp (u • chargedMatrix G L a b J)).trace ∈ Set.Icc
      ((Real.exp (u * J) - 1) ^ L ^ 2 * (((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ *
        ((∑ k, gaugeMatrix k) * NormedSpace.exp (u • groupMatrix G L a b)).trace))
      ((Real.exp (u * J) - 1 + Fintype.card G) ^ L ^ 2 * (((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ *
        ((∑ k, gaugeMatrix k) * NormedSpace.exp (u • groupMatrix G L a b)).trace)) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set x := Real.exp (u * J) - 1 with hx
  have hx0 : 0 ≤ x := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hu hJ))
  have hcomm : Commute (chargeSum G L) (groupMatrix G L a b) :=
    Commute.sum_left _ _ _ fun k _ ↦ (commute_gaugeMatrix a b k).smul_left _
  have h1 : NormedSpace.exp (u • chargedMatrix G L a b J) =
      chargeKernel G L x * NormedSpace.exp (u • groupMatrix G L a b) := by
    rw [chargedMatrix, smul_add, add_comm, smul_smul, Matrix.exp_add_of_commute _ _
      ((hcomm.smul_left _).smul_right _), exp_chargeSum]
  set t : (ZMod L × ZMod L → G) → ℝ := fun k ↦
    (gaugeMatrix k * NormedSpace.exp (u • groupMatrix G L a b)).trace with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ by
    refine sum_nonneg fun g _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    refine sum_nonneg fun g' _ ↦ mul_nonneg (gaugeMatrix_nonneg _ _ _) ?_
    exact LGT.ClassHeat.exp_apply_nonneg _
      (fun g g' h ↦ mul_nonneg hu (groupMatrix_nonneg ha h)) _ _
  have h2 : (NormedSpace.exp (u • chargedMatrix G L a b J)).trace =
      ∑ k, siteKernel (ZMod L × ZMod L) G x 1 k * t k := by
    rw [h1, chargeKernel, Matrix.sum_mul, trace_sum]
    exact sum_congr rfl fun k _ ↦ by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  have h3 : ((∑ k, gaugeMatrix k) * NormedSpace.exp (u • groupMatrix G L a b)).trace =
      ∑ k, t k := by
    rw [Matrix.sum_mul, trace_sum]
  have hV : #(univ : Finset (ZMod L × ZMod L)) = L ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card, sq]
  have h4 : ∀ k, (x / q) ^ L ^ 2 ≤ siteKernel (ZMod L × ZMod L) G x 1 k ∧
      siteKernel (ZMod L × ZMod L) G x 1 k ≤ (1 + x / q) ^ L ^ 2 := fun k ↦ by
    have h5 : 0 ≤ x / q := by positivity
    rw [← hV, ← prod_const, ← prod_const]
    simp only [siteKernel, of_apply]
    refine ⟨Finset.prod_le_prod₀ (fun _ _ ↦ h5) fun v _ ↦ ?_,
      Finset.prod_le_prod₀ (fun v _ ↦ ?_) fun v _ ↦ ?_⟩ <;>
      split_ifs <;> linarith
  rw [h2, h3, inv_mul_eq_div, mul_div_assoc', mul_div_assoc', mul_div_right_comm,
    mul_div_right_comm, ← div_pow, ← div_pow, mul_sum, mul_sum]
  refine ⟨sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h4 k).1 (ht0 k),
    sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ((h4 k).2.trans (le_of_eq ?_)) (ht0 k)⟩
  congr 1
  field_simp
  ring

/-- **The partition function with charges from that without**: if the trace over the
gauge-invariant functions is `N e^{k L E}` up to a factor `exp(± y)`, then that over all functions
is `N e^{k L Λ}`, `Λ = E + J L²`, up to a small relative error. -/
theorem abs_chargedTrace_sub_le {a b J N E y : ℝ} (ha : 0 ≤ a) (hJ : 0 < J) (hN : 0 < N)
    (hsmall : Real.exp (-(J * L)) ≤ 1 / 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hE : ((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ * ((∑ g, gaugeMatrix (G := G) (L := L) g) *
      NormedSpace.exp ((k * L : ℝ) • groupMatrix G L a b)).trace ∈
        Set.Icc (N * Real.exp (k * L * E - y)) (N * Real.exp (k * L * E + y))) :
    |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (G := G) (L := L) a b J).eigenvalues i -
      (E + J * L ^ 2))) - N| ≤
        N * (Real.exp (y + 2 * Fintype.card G * L ^ 2 * Real.exp (-(J * L))) - 1) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have hq0 : 0 < q := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set u : ℝ := k * L with hu
  have huL : (L : ℝ) ≤ u := le_mul_of_one_le_left (by linarith) hk1r
  have hu0 : 0 ≤ u := by linarith
  set T := (q ^ L ^ 2)⁻¹ * ((∑ g, gaugeMatrix (G := G) (L := L) g) *
    NormedSpace.exp (u • groupMatrix G L a b)).trace with hT
  obtain ⟨h1, h2⟩ := hE
  change _ ≤ T at h1
  change T ≤ _ at h2
  obtain ⟨h3, h4⟩ := trace_charged_mem_Icc (G := G) (L := L) (b := b) ha hJ.le hu0
  change _ * T ≤ _ at h3
  change _ ≤ _ * T at h4
  set ε := Real.exp (-(u * J)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hεL : ε ≤ Real.exp (-(J * L)) := Real.exp_le_exp.2 (by nlinarith)
  have hε2 : ε ≤ 1 / 2 := hεL.trans hsmall
  have hεe : Real.exp (u * J) * ε = 1 := by
    rw [hε, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- the factors of the charges
  have h5 : Real.exp (u * J * L ^ 2 - 2 * q * L ^ 2 * ε) ≤ (Real.exp (u * J) - 1) ^ L ^ 2 := by
    have h6 : Real.exp (u * J - 2 * q * ε) ≤ Real.exp (u * J) - 1 := by
      have h7 : Real.exp (-(2 * q * ε)) ≤ 1 - ε := by
        have h8 := Real.add_one_le_exp (2 * q * ε)
        have h9 : 2 * ε ≤ 2 * q * ε := by nlinarith
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ h8
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      rw [sub_eq_add_neg, Real.exp_add]
      refine (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_sub, mul_one, hεe]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le h6 (L ^ 2))
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h6 : (Real.exp (u * J) - 1 + q) ^ L ^ 2 ≤ Real.exp (u * J * L ^ 2 + 2 * q * L ^ 2 * ε) := by
    have h7 : Real.exp (u * J) - 1 + q ≤ Real.exp (u * J + 2 * q * ε) := by
      rw [Real.exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * q * ε))
        (Real.exp_pos _).le)
      have h8 : Real.exp (u * J) * (2 * q * ε + 1) = 2 * q + Real.exp (u * J) := by
        linear_combination 2 * q * hεe
      rw [h8]
      linarith
    have h8 : 0 ≤ Real.exp (u * J) - 1 + q := by linarith [Real.exp_pos (u * J)]
    refine (pow_le_pow_left₀ h8 h7 (L ^ 2)).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  set η := y + 2 * q * L ^ 2 * ε with hη
  have hη' : η ≤ y + 2 * q * L ^ 2 * Real.exp (-(J * L)) :=
    add_le_add_right (mul_le_mul_of_nonneg_left hεL (by positivity)) _
  -- the sum over the eigenvalues
  set S := ∑ i, Real.exp (u * ((isHermitian_chargedMatrix (G := G) (L := L) a b J).eigenvalues i -
    (E + J * L ^ 2))) with hS
  have hStr : S = Real.exp (-(u * (E + J * L ^ 2))) *
      (NormedSpace.exp (u • chargedMatrix G L a b J)).trace := by
    rw [(isHermitian_chargedMatrix (G := G) (L := L) a b J).trace_exp_smul, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hT0 : 0 ≤ T := le_trans (by positivity) h1
  have hlow : N * Real.exp (-η) ≤ S := by
    rw [hStr]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((mul_le_mul h5 h1 (by positivity)
      (le_trans (Real.exp_pos _).le h5)).trans h3) (Real.exp_pos _).le)
    rw [mul_left_comm (Real.exp (u * J * _ - _)), mul_left_comm (Real.exp (-_)), ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    rw [hη]
    ring
  have hupp : S ≤ N * Real.exp η := by
    rw [hStr]
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul h6 h2 hT0 (Real.exp_pos _).le))
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm (Real.exp (u * J * _ + _)), mul_left_comm (Real.exp (-_)), ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    rw [hη]
    ring
  have hfin : |S - N| ≤ N * (Real.exp η - 1) := by
    have h7 : 2 ≤ Real.exp η + Real.exp (-η) := by
      have h8 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp η - Real.exp (-η)), Real.exp_pos η, Real.exp_pos (-η),
        sq_nonneg (Real.exp η + Real.exp (-η) - 2)]
    rw [abs_le]
    constructor <;> nlinarith
  exact hfin.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 hη') _) hN.le)

/-- The two errors together. -/
theorem charged_error_le {A q c₁ J : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    A * L * Real.exp (-(c₁ * L)) + 2 * q * L ^ 2 * Real.exp (-(J * L)) ≤
      (A + 2 * q) * L ^ 3 * Real.exp (-(min c₁ J * L)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  set y := Real.exp (-(min c₁ J * L)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have h7 : Real.exp (-(c₁ * L)) ≤ y := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))
  have h8 : Real.exp (-(J * L)) ≤ y := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)))
  have h9 : (L : ℝ) ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have h10 : (L : ℝ) ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have h11 := mul_le_mul h9 h7 (Real.exp_pos _).le (by positivity)
  have h12 := mul_le_mul h10 h8 (Real.exp_pos _).le (by positivity)
  have h13 := mul_le_mul_of_nonneg_left h11 hA
  have h14 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * q)
  linarith

/-- **The partition function with charges for decaying dual clusters**: `q² e^{k L Λ}` at the times
`k L`, `k = 1, 2, 3`, up to an exponentially small relative error. The constants are the same for
all smaller couplings `a`. -/
theorem exists_chargedTrace {a' b c J : ℝ} (H : SpaceTime.HasDecay (AbelianPotts.Dual G) 2 a' b c)
    (hc : 0 < c) (hb : 0 < b) (hJ : 0 < J) : ∃ A c' : ℝ, 0 ≤ A ∧ 0 < c' ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a ∈ Set.Ioc 0 a', ∃ Λ : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (G := G) (L := L) a b J).eigenvalues i
          - Λ)) - ((Fintype.card G ^ 2 : ℕ) : ℝ)| ≤
            ((Fintype.card G ^ 2 : ℕ) : ℝ) * (Real.exp (A * L ^ 3 * Real.exp (-(c' * L))) - 1) := by
  obtain ⟨c₁, hc₁, L₁, h⟩ := exists_sectorTrace (G := G) H hc hb
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1 (SpaceTime.eventually_mul_pow_le hJ 2 0)
  refine ⟨4 + 2 * q, min c₁ J, by positivity, lt_min hc₁ hJ, max L₁ L₂, fun L _ hL a ha ↦ ?_⟩
  obtain ⟨E, hE⟩ := h L ((le_max_left _ _).trans hL) a ha
  have hsmall := hL₂ L ((le_max_right _ _).trans hL)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at hsmall
  refine ⟨E + J * L ^ 2, fun k hk1 hk3 ↦ ?_⟩
  have h1 := abs_chargedTrace_sub_le (G := G) (L := L) (b := b) ha.1.le hJ (N := q ^ 2)
    (by positivity) (by linarith) hk1 (hE k hk1 hk3)
  have hcast : ((Fintype.card G ^ 2 : ℕ) : ℝ) = q ^ 2 := by push_cast; rfl
  rw [hcast]
  refine h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 ?_) _)
    (by positivity))
  exact charged_error_le (by norm_num) hq0.le

end LGT.AbelianFields

end
