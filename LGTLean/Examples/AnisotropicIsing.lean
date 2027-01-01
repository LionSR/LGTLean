/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingSharpness

/-!
# The Ising model on a torus with different sides and couplings

Spins at the vertices of the torus `Π_i ℤ/L_i`, `i` in a finite set of directions, with the weight
`Π_{v, i} (1 + t_i σ_v σ_{v + e_i})`, `0 ≤ t_i ≤ 1`. For a set `S` of vertices and `x ∈ S` let

`φ(S, x) = Σ_e t_e ⟨σ_x σ_{u_e}⟩_S`

be the sum over the links `e` that leave `S`, `u_e` the end of `e` in `S`, with the correlations of
the model inside `S` (`LGT.Ising.exitWeight`).

* `φ` is the same for a set in a box of a small torus and its image in a larger one
  (`LGT.Ising.exitWeight_copy`).
* **The criterion for decay** (`LGT.Ising.pair_le_half_pow`). If `φ(S, x₀) ≤ 1/2` for one set `S` in
  the torus with the sides `M_i` that does not meet the hyperplanes `v_i = 0`, then on every torus
  with sides `L_i ≥ M_i`, with the same couplings,
  `⟨σ_x σ_z⟩ ≤ 2^{-n}` if `n (M_i + 1) ≤ |x_i - z_i|` for one direction `i`.
* As a function of all coordinates: `⟨σ_x σ_z⟩ ≤ 2 Π_i θ_i^{|x_i - z_i|}`,
  `θ_i = 2^{-1/(D (M_i + 1))}`, `D` the number of directions (`LGT.Ising.pair_le_prod`).

The constants depend on the sides `M_i` only. So the criterion can be used with one direction as a
discretized time, in which the coupling tends to one and the sides tend to infinity: the decay is
uniform in the time step if `M_i` is a fixed time. The proof is that of
`LGT.Ising.decays_of_exitSum_lt`, with the inequality of Simon and Lieb.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertices of the torus with the sides `L_i`. -/
abbrev Box (L : ι → ℕ) : Type _ := ∀ i, ZMod (L i)

/-- The first end of a link of the torus. -/
def bsrc (L : ι → ℕ) (e : Box L × ι) : Box L := e.1

/-- The second end of a link of the torus. -/
def bdst (L : ι → ℕ) (e : Box L × ι) : Box L := e.1 + Pi.single e.2 1

/-- The couplings that depend on the direction only. -/
def dirCoupling (L : ι → ℕ) (t : ι → ℝ) (e : Box L × ι) : ℝ := t e.2

/-- The hyperplanes through the origin. -/
def walls (M : ι → ℕ) [∀ i, NeZero (M i)] : Finset (Box M) := univ.filter fun v ↦ ∃ i, v i = 0

/-- The map of a box to another torus. -/
def boxTo (M L : ι → ℕ) (w : Box L) (v : Box M) : Box L := fun i ↦ ((v i).val : ZMod (L i)) + w i

variable {M L : ι → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (L i)]

/-- Neighbours in a box remain neighbours, and no new ones appear. -/
theorem boxTo_eq_add_single (hML : ∀ i, M i ≤ L i) (w : Box L) {u v : Box M}
    (hu : u ∉ walls M) (i : ι) :
    boxTo M L w u = boxTo M L w v + Pi.single i 1 ↔ u = v + Pi.single i 1 := by
  have hu0 : ∀ j, 1 ≤ (u j).val := fun j ↦ Nat.one_le_iff_ne_zero.2 fun h ↦
    hu (mem_filter.2 ⟨mem_univ _, j, (ZMod.val_eq_zero _).1 h⟩)
  have key : ∀ j, boxTo M L w u j = (boxTo M L w v + Pi.single i 1 : Box L) j ↔
      u j = (v + Pi.single i 1 : Box M) j := fun j ↦ by
    rw [Pi.add_apply, Pi.add_apply]
    unfold boxTo
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, add_right_comm, add_left_inj,
        natCast_eq_add_one_iff (hML j) (hu0 j) (ZMod.val_lt _) (ZMod.val_lt _),
        ← natCast_eq_add_one_iff le_rfl (hu0 j) (ZMod.val_lt _) (ZMod.val_lt _),
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, add_zero, add_zero, add_left_inj]
      exact ⟨fun h ↦ ZMod.val_injective (M j)
        (natCast_inj_of_lt (hML j) (ZMod.val_lt _) (ZMod.val_lt _) h), fun h ↦ by rw [h]⟩
  exact ⟨fun h ↦ funext fun j ↦ (key j).1 (congrFun h j),
    fun h ↦ funext fun j ↦ (key j).2 (congrFun h j)⟩

theorem boxTo_injective (hML : ∀ i, M i ≤ L i) (w : Box L) :
    Function.Injective (boxTo M L w) := fun u v h ↦ funext fun j ↦ by
  have h1 := congrFun h j
  unfold boxTo at h1
  exact ZMod.val_injective (M j) (natCast_inj_of_lt (hML j) (ZMod.val_lt _) (ZMod.val_lt _)
    (add_right_cancel h1))

theorem isCopy_boxTo (hML : ∀ i, M i ≤ L i) (w : Box L) {S : Finset (Box M)}
    (hS : Disjoint S (walls M)) :
    IsCopy (bsrc M) (bdst M) (bsrc L) (bdst L) S (boxTo M L w)
      fun e ↦ (boxTo M L w e.1, e.2) where
  inj := (boxTo_injective hML w).injOn
  inj_link := fun ⟨u, i⟩ ⟨v, j⟩ _ _ h ↦ by
    rw [Prod.mk.injEq] at h
    exact Prod.ext (boxTo_injective hML w h.1) h.2
  ends := fun ⟨v, i⟩ he ↦ ⟨rfl, ((boxTo_eq_add_single hML w
    (disjoint_left.1 hS he.2) i).2 rfl).symm⟩
  surj := fun ⟨v', i⟩ ⟨h1, h2⟩ ↦ by
    obtain ⟨v, hv, h0⟩ := mem_image.1 h1
    change _ = v' at h0
    subst h0
    obtain ⟨u, hu, h3⟩ := mem_image.1 h2
    have h4 := (boxTo_eq_add_single hML w (disjoint_left.1 hS hu) i).1 h3
    exact ⟨(v, i), ⟨hv, by change v + Pi.single i 1 ∈ S; rw [← h4]; exact hu⟩, rfl⟩

/-- The sum over the links that leave a set, as a sum over its vertices. -/
theorem sum_leaving_box (S : Finset (Box L)) (g : Box L → ι → ℝ) :
    ∑ e ∈ leaving (bsrc L) (bdst L) S, g (inEnd (bsrc L) (bdst L) S e) e.2 =
      ∑ v ∈ S, ∑ i, ((if v + Pi.single i 1 ∈ S then 0 else g v i) +
        if v - Pi.single i 1 ∈ S then 0 else g v i) := by
  classical
  have h1 : ∑ e ∈ leaving (bsrc L) (bdst L) S, g (inEnd (bsrc L) (bdst L) S e) e.2 =
      ∑ i, ∑ v, ((if v ∈ S ∧ v + Pi.single i 1 ∉ S then g v i else 0) +
        if v ∉ S ∧ v + Pi.single i 1 ∈ S then g (v + Pi.single i 1) i else 0) := by
    rw [sum_comm, ← sum_product', leaving, sum_filter]
    refine sum_congr rfl fun ⟨v, i⟩ _ ↦ ?_
    change (if ¬(v ∈ S ↔ v + Pi.single i 1 ∈ S) then g (if v ∈ S then v else v + Pi.single i 1) i
      else 0) = _
    by_cases h1 : v ∈ S <;> by_cases h2 : v + Pi.single i 1 ∈ S <;> simp [h1, h2]
  rw [h1, sum_comm (s := S)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    have h2 : ∑ v with v ∉ S, (if v ∈ S ∧ v + Pi.single i 1 ∉ S then g v i else 0) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ (mem_filter.1 hv).2 h.1
    rw [h2, add_zero]
    refine sum_congr rfl fun v hv ↦ ?_
    by_cases h3 : v + Pi.single i 1 ∈ S <;> simp [hv, h3]
  · rw [← Equiv.sum_comp (Equiv.subRight (Pi.single i 1 : Box L))]
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    have h2 : ∑ v with v ∉ S, (if v - Pi.single i 1 ∉ S ∧ v ∈ S then g v i else 0) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ (mem_filter.1 hv).2 h.2
    rw [h2, add_zero]
    refine sum_congr rfl fun v hv ↦ ?_
    by_cases h3 : v - Pi.single i 1 ∈ S <;> simp [hv, h3]

/-- The sum of the correlations inside `S` from `x` to the links that leave `S`, with the couplings
of these links. -/
def exitWeight (L : ι → ℕ) [∀ i, NeZero (L i)] (t : ι → ℝ) (S : Finset (Box L)) (x : Box L) : ℝ :=
  ∑ e ∈ leaving (bsrc L) (bdst L) S, t e.2 *
    mean (bsrc L) (bdst L) (inner (bsrc L) (bdst L) S (dirCoupling L t))
      fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S e} σ

theorem exitWeight_copy (hML : ∀ i, M i ≤ L i) (w : Box L) {S : Finset (Box M)}
    (hS : Disjoint S (walls M)) (t : ι → ℝ) {x : Box M} (hx : x ∈ S) :
    exitWeight L t (S.image (boxTo M L w)) (boxTo M L w x) = exitWeight M t S x := by
  classical
  have H := isCopy_boxTo hML w hS
  have hmem : ∀ u : Box L, ∀ v : Box M, (∀ z ∈ S, u = boxTo M L w z ↔ v = z) →
      (u ∈ S.image (boxTo M L w) ↔ v ∈ S) := fun u v h ↦ by
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, h1⟩
      rwa [(h z hz).1 h1.symm]
    · exact fun hv ↦ ⟨v, hv, ((h v hv).2 rfl).symm⟩
  rw [exitWeight, exitWeight, sum_leaving_box _ fun v i ↦ t i * mean (bsrc L) (bdst L)
      (inner (bsrc L) (bdst L) (S.image (boxTo M L w)) (dirCoupling L t))
        fun σ ↦ spin {boxTo M L w x} σ * spin {v} σ,
    sum_leaving_box _ fun v i ↦ t i * mean (bsrc M) (bdst M)
      (inner (bsrc M) (bdst M) S (dirCoupling M t)) fun σ ↦ spin {x} σ * spin {v} σ,
    sum_image fun u _ v _ h ↦ boxTo_injective hML w h]
  refine sum_congr rfl fun v hv ↦ sum_congr rfl fun i _ ↦ ?_
  have h1 : boxTo M L w v + Pi.single i 1 ∈ S.image (boxTo M L w) ↔ v + Pi.single i 1 ∈ S :=
    hmem _ _ fun z hz ↦ by
      rw [eq_comm, boxTo_eq_add_single hML w (disjoint_left.1 hS hz), eq_comm]
  have h2 : boxTo M L w v - Pi.single i 1 ∈ S.image (boxTo M L w) ↔ v - Pi.single i 1 ∈ S :=
    hmem _ _ fun z hz ↦ by
      rw [sub_eq_iff_eq_add, boxTo_eq_add_single hML w (disjoint_left.1 hS hv), sub_eq_iff_eq_add]
  rw [mean_copy H (t := dirCoupling M t) (t' := dirCoupling L t) (fun _ _ ↦ rfl) hx hv]
  simp only [h1, h2]

theorem mem_of_mem_leaving {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}
    {S : Finset V} {e : E} (he : e ∈ leaving src dst S) : inEnd src dst S e ∈ S := by
  have h4 := (mem_filter.1 he).2
  unfold inEnd
  split_ifs with h5
  · exact h5
  · by_contra h6
    exact h4 ⟨fun h7 ↦ (h5 h7).elim, fun h7 ↦ (h6 h7).elim⟩

/-- The coordinates change by at most one along a link. -/
theorem torusDist_outEnd_le (S : Finset (Box L)) (x : Box L) (i : ι) (e : Box L × ι) :
    torusDist (x i) (outEnd (bsrc L) (bdst L) S e i) ≤
      torusDist (x i) (inEnd (bsrc L) (bdst L) S e i) + 1 := by
  obtain ⟨v, j⟩ := e
  have h1 : torusDist (x i) (v i) ≤ torusDist (x i) ((v + Pi.single j 1 : Box L) i) + 1 ∧
      torusDist (x i) ((v + Pi.single j 1 : Box L) i) ≤ torusDist (x i) (v i) + 1 := by
    by_cases hj : i = j
    · subst hj
      rw [Pi.add_apply, Pi.single_eq_same]
      exact ⟨torusDist_le_add_one _ _, torusDist_add_one_le _ _⟩
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
      omega
  unfold outEnd inEnd
  split_ifs
  · exact h1.2
  · exact h1.1

theorem torusDist_boxTo_le (w : Box L) (u v : Box M) (i : ι) :
    torusDist (boxTo M L w u i) (boxTo M L w v i) ≤ M i := by
  have h1 := natAbs_valMinAbs_intCast_le (L := L i) (((v i).val : ℤ) - (u i).val)
  have h2 : (((((v i).val : ℤ) - (u i).val : ℤ)) : ZMod (L i)) =
      boxTo M L w v i - boxTo M L w u i := by
    simp only [boxTo]
    push_cast
    ring
  rw [h2] at h1
  have h3 := ZMod.val_lt (v i)
  have h4 := ZMod.val_lt (u i)
  unfold torusDist
  omega

/-- **The finite criterion for decay**, with constants that depend on the sides of the box only. -/
theorem pair_le_half_pow {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (hML : ∀ i, M i ≤ L i) {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M}
    (hx₀ : x₀ ∈ S) (h : exitWeight M t S x₀ ≤ 1 / 2) (i : ι) (n : ℕ) (x z : Box L)
    (hxz : n * (M i + 1) ≤ torusDist (x i) (z i)) :
    mean (bsrc L) (bdst L) (dirCoupling L t) (fun σ ↦ spin {x} σ * spin {z} σ) ≤ (1 / 2) ^ n := by
  have ht' : ∀ e, 0 ≤ dirCoupling L t e := fun e ↦ ht e.2
  have ht1' : ∀ e, dirCoupling L t e ≤ 1 := fun e ↦ ht1 e.2
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    exact mean_pair_le_one ht' ht1' x z
  | succ n ih =>
    set w : Box L := fun i ↦ x i - ((x₀ i).val : ZMod (L i)) with hw
    have hwx : boxTo M L w x₀ = x := funext fun i ↦ by rw [boxTo, hw]; ring
    set S' := S.image (boxTo M L w) with hS'
    have hx : x ∈ S' := by rw [← hwx]; exact mem_image_of_mem _ hx₀
    have hdiam : ∀ v ∈ S', torusDist (x i) (v i) ≤ M i := fun v hv ↦ by
      obtain ⟨u, -, rfl⟩ := mem_image.1 hv
      rw [← hwx]
      exact torusDist_boxTo_le w x₀ u i
    have h7 : (n + 1) * (M i + 1) = n * (M i + 1) + (M i + 1) := by ring
    have hz : z ∉ S' := fun hz ↦ by
      have h1 := hdiam z hz
      omega
    refine (simon_lieb ht' hx hz).trans ?_
    have hin : ∀ e, 0 ≤ inner (bsrc L) (bdst L) S' (dirCoupling L t) e ∧
        inner (bsrc L) (bdst L) S' (dirCoupling L t) e ≤ 1 := fun e ↦ by
      unfold inner
      split_ifs
      · exact ⟨ht' e, ht1' e⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have h3 : ∀ e ∈ leaving (bsrc L) (bdst L) S', dirCoupling L t e *
        (mean (bsrc L) (bdst L) (inner (bsrc L) (bdst L) S' (dirCoupling L t))
            (fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S' e} σ) *
          mean (bsrc L) (bdst L) (dirCoupling L t)
            fun σ ↦ spin {outEnd (bsrc L) (bdst L) S' e} σ * spin {z} σ) ≤
        t e.2 * mean (bsrc L) (bdst L) (inner (bsrc L) (bdst L) S' (dirCoupling L t))
            (fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S' e} σ) * (1 / 2) ^ n := by
      intro e he
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ht' e)
        (mean_nonneg (fun e ↦ (hin e).1) (fun e ↦ (hin e).2)
          ((isPositive_spin _).mul (isPositive_spin _))))
      refine ih _ ?_
      have h4 := hdiam _ (mem_of_mem_leaving he)
      have h5 := torusDist_outEnd_le S' x i e
      have h6 := torusDist_triangle (x i) (outEnd (bsrc L) (bdst L) S' e i) (z i)
      omega
    refine (sum_le_sum h3).trans ?_
    rw [← sum_mul, pow_succ, mul_comm ((1 / 2 : ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h8 := exitWeight_copy hML w hS t hx₀
    rw [hwx] at h8
    change exitWeight L t S' x ≤ 1 / 2
    rw [h8]
    exact h

/-- The rate of the decay in one direction. -/
def decayRate (ι : Type*) [Fintype ι] (m : ℕ) : ℝ :=
  Real.exp (-(Real.log 2 / (Fintype.card ι * (m + 1))))

/-- **The decay in all coordinates.** -/
theorem pair_le_prod [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (hML : ∀ i, M i ≤ L i) {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M}
    (hx₀ : x₀ ∈ S) (h : exitWeight M t S x₀ ≤ 1 / 2) (x z : Box L) :
    mean (bsrc L) (bdst L) (dirCoupling L t) (fun σ ↦ spin {x} σ * spin {z} σ) ≤
      2 * ∏ i, decayRate ι (M i) ^ torusDist (x i) (z i) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D : ℝ := (Fintype.card ι : ℝ) with hD
  have hD0 : 0 < D := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨j, -, hj⟩ := exists_max_image univ
    (fun i ↦ (torusDist (x i) (z i) : ℝ) / (M i + 1)) univ_nonempty
  have h1 := pair_le_half_pow ht ht1 hML hS hx₀ h j (torusDist (x j) (z j) / (M j + 1)) x z
    (Nat.div_mul_le_self _ _)
  refine h1.trans ?_
  have h2 : (torusDist (x j) (z j) : ℝ) / (M j + 1) - 1 ≤
      (torusDist (x j) (z j) / (M j + 1) : ℕ) := by
    have h4 := Nat.lt_div_mul_add (a := torusDist (x j) (z j)) (Nat.succ_pos (M j))
    have h5 : (torusDist (x j) (z j) : ℝ) <
        (torusDist (x j) (z j) / (M j + 1) : ℕ) * (M j + 1) + (M j + 1) := by exact_mod_cast h4
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have h3 : (1 / 2 : ℝ) ^ (torusDist (x j) (z j) / (M j + 1)) =
      Real.exp (-((torusDist (x j) (z j) / (M j + 1) : ℕ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
  have h4 : 2 * ∏ i, decayRate ι (M i) ^ torusDist (x i) (z i) =
      Real.exp (Real.log 2 - ∑ i, Real.log 2 / D * (torusDist (x i) (z i) / (M i + 1))) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos, ← sum_neg_distrib, Real.exp_sum]
    refine congrArg _ (prod_congr rfl fun i _ ↦ ?_)
    rw [decayRate, ← hD, ← Real.exp_natCast_mul]
    congr 1
    have : (M i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h3, h4]
  refine Real.exp_le_exp.2 ?_
  have h5 : ∑ i, Real.log 2 / D * ((torusDist (x i) (z i) : ℝ) / (M i + 1)) ≤
      Real.log 2 * (torusDist (x j) (z j) / (M j + 1)) := by
    refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hj i (mem_univ i))
      (by positivity)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← hD, ← mul_assoc, mul_div_cancel₀ _ hD0.ne']
  nlinarith

end LGT.Ising

end
