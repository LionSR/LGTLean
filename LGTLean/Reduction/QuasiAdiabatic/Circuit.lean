/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalProductFormula
import LGTLean.Reduction.QuasiAdiabatic.BallRegion
import LGTLean.Reduction.QuasiAdiabatic.Propagator

/-!
# A local evolution of finite time as a circuit of local gates

Let `L_k(s)`, `0 ≤ s ≤ 1`, be continuous families of self-adjoint elements of the regions `T(k)`
with norms at most `w` (`ManyBody.LocalNet.IsLocalFamily`), and let every region meet at most `b`
regions. The evolution `U(1)` under `Σ_k L_k(s)` is compared with a product of one gate for every
`k`, the evolution that adds the term `k` to the terms that were applied before it and are reached
from `T(k)` in fewer than `r` steps (`ManyBody.LocalNet.localCircuit`).

* `ManyBody.LocalNet.IsLocalFamily.addGate_mem_ballRegion` — the gates are local.
* `ManyBody.LocalNet.IsLocalFamily.commute_addGate` — they commute with everything that commutes
  with the generators.
* `ManyBody.LocalNet.IsLocalFamily.norm_partialFlow_sub_localCircuit_le` — for `ℓ` terms, in any
  order, the error is at most `ℓ · 2 w b (2 b² w)^r / (r + 1)!`. The time is not divided into steps.

The bounds are the library's own.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Finset

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

theorem norm_le_one_of_mem_unitary {W : 𝒜} (h : W ∈ unitary 𝒜) : ‖W‖ ≤ 1 := by
  rw [← mul_one W, CStarRing.norm_mem_unitary_mul _ h]
  exact IsStarProjection.norm_le _ (.one 𝒜)

namespace LocalNet

/-! ### The evolution under a part of the terms -/

section Evolution

variable {V K : Type*} [DecidableEq K] {𝔄 : LocalNet ℂ V 𝒜} {T : K → Finset V} {L : K → ℝ → 𝒜}
  {w : ℝ} {F F' : Finset K} {k : K} {s : ℝ}

variable (𝔄 T L w) in
/-- **A family of local generators**: continuous families `L_k(s)`, `0 ≤ s ≤ 1`, of self-adjoint
elements of the regions `T(k)` with norms at most `w`. -/
structure IsLocalFamily : Prop where
  /-- `L_k(s)` is localized in `T(k)` -/
  mem : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, L k s ∈ 𝔄.region (T k)
  /-- the generators are self-adjoint -/
  isSelfAdjoint : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (L k s)
  /-- the generators are continuous -/
  continuousOn : ∀ k, ContinuousOn (L k) (Set.Icc 0 1)
  /-- the bound `w` is not negative -/
  bound_nonneg : 0 ≤ w
  /-- the norms of the generators -/
  norm_le : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖L k s‖ ≤ w

variable (L) in
/-- **The evolution `U_F(s)` under the terms of a finite set `F`**, the propagator of
`Σ_{k ∈ F} L_k(s)`. -/
def partialFlow (F : Finset K) : ℝ → 𝒜 :=
  timeOrderedExp fun s ↦ ∑ k ∈ F, L k s

variable (L) in
/-- **The gate that adds the term `k` to the terms of `F`**: `U_{F ∪ {k}}(s) U_F(s)*`. -/
def addGate (F : Finset K) (k : K) (s : ℝ) : 𝒜 :=
  partialFlow L (insert k F) s * star (partialFlow L F s)

namespace IsLocalFamily

variable (h : IsLocalFamily 𝔄 T L w)

include h

omit [DecidableEq K] in
theorem continuousOn_sum (F : Finset K) :
    ContinuousOn (fun s ↦ ∑ k ∈ F, L k s) (Set.Icc 0 1) :=
  continuousOn_finsetSum _ fun k _ ↦ h.continuousOn k

omit [DecidableEq K] in
theorem isSelfAdjoint_sum (F : Finset K) : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    IsSelfAdjoint (∑ k ∈ F, L k s) := fun s hs ↦
  _root_.isSelfAdjoint_sum _ fun k _ ↦ h.isSelfAdjoint k s hs

omit [DecidableEq K] in
theorem isPropagator (F : Finset K) :
    IsPropagator (fun s ↦ ∑ k ∈ F, L k s) (partialFlow L F) :=
  isPropagator_timeOrderedExp (h.continuousOn_sum F)

omit [DecidableEq K] in
theorem partialFlow_mem_unitary (F : Finset K) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    partialFlow L F s ∈ unitary 𝒜 :=
  (h.isPropagator F).mem_unitary (h.continuousOn_sum F) (h.isSelfAdjoint_sum F) hs

theorem addGate_mem_unitary (F : Finset K) (k : K) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    addGate L F k s ∈ unitary 𝒜 :=
  mul_mem (h.partialFlow_mem_unitary _ hs) (Unitary.star_mem (h.partialFlow_mem_unitary _ hs))

omit [DecidableEq K] in
/-- An element that commutes with the generators of the terms of `F` commutes with their
evolution. -/
theorem commute_partialFlow {B : 𝒜}
    (hB : ∀ j ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute B (L j s)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Commute B (partialFlow L F s) :=
  (h.isPropagator F).commute (h.continuousOn_sum F)
    (fun t ht ↦ Commute.sum_right _ _ _ fun j hj ↦ hB j hj t ht) hs

omit [DecidableEq K] in
theorem commute_star_partialFlow {B : 𝒜}
    (hB : ∀ j ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute B (L j s)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Commute B (star (partialFlow L F s)) := by
  have h1 := Unitary.mem_iff.1 (h.partialFlow_mem_unitary F hs)
  have h2 := h.commute_partialFlow hB hs
  calc B * star (partialFlow L F s)
      = star (partialFlow L F s) * (partialFlow L F s * B) * star (partialFlow L F s) := by
        rw [← mul_assoc, h1.1, one_mul]
    _ = star (partialFlow L F s) * B * (partialFlow L F s * star (partialFlow L F s)) := by
        rw [← h2.eq]
        simp only [mul_assoc]
    _ = _ := by rw [h1.2, mul_one]

/-- **The symmetries of the gates**: an element that commutes with the generators of the terms of
`F` and of `k` commutes with the gate. -/
theorem commute_addGate {B : 𝒜} (hB : ∀ j ∈ insert k F, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    Commute B (L j s)) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Commute B (addGate L F k s) :=
  (h.commute_partialFlow hB hs).mul_right
    (h.commute_star_partialFlow (fun j hj ↦ hB j (mem_insert_of_mem hj)) hs)

omit [DecidableEq K] in
theorem partialFlow_mem {Y : Finset V} (hcl : IsClosed (𝔄.region Y : Set 𝒜))
    (hF : ∀ j ∈ F, T j ⊆ Y) (hs : s ∈ Set.Icc (0 : ℝ) 1) : partialFlow L F s ∈ 𝔄.region Y :=
  (h.isPropagator F).mem_of_isClosed hcl (h.continuousOn_sum F)
    (fun t ht ↦ sum_mem fun j hj ↦ 𝔄.mem_region_of_subset (hF j hj) (h.mem j t ht)) hs

/-- **The gate is localized** in every region that contains the supports of `F` and of `k`. -/
theorem addGate_mem {Y : Finset V} (hcl : IsClosed (𝔄.region Y : Set 𝒜))
    (hst : ∀ A ∈ 𝔄.region Y, star A ∈ 𝔄.region Y) (hF : ∀ j ∈ insert k F, T j ⊆ Y)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : addGate L F k s ∈ 𝔄.region Y :=
  mul_mem (h.partialFlow_mem hcl hF hs)
    (hst _ (h.partialFlow_mem hcl (fun j hj ↦ hF j (mem_insert_of_mem hj)) hs))

/-- **The gates of two sets of terms**: with the generators `L_F`, `L_{F'}` of the terms of `F` and
`F'`, `‖M_F(s) - M_{F'}(s)‖ ≤ ∫_0^s ‖[L_F(u) - L_{F'}(u), M_F(u)]‖ du` for the gates `M_F`, `M_{F'}`
that add the term `k`. -/
theorem norm_addGate_sub_le (hk : k ∉ F) (hk' : k ∉ F') {c : ℝ} {n : ℕ}
    (hc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖⁅∑ j ∈ F, L j u - ∑ j ∈ F', L j u, addGate L F k u⁆‖ ≤ c * u ^ n)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖addGate L F k s - addGate L F' k s‖ ≤ c * (s ^ (n + 1) / (n + 1)) := by
  set A := partialFlow L F with hA
  set A' := partialFlow L F' with hA'
  set B := partialFlow L (insert k F) with hB
  set B' := partialFlow L (insert k F') with hB'
  have hAs := fun u hu ↦
    (h.isPropagator F).hasDerivWithinAt_star (h.isSelfAdjoint_sum F) (s := u) hu
  have hBs := fun u hu ↦ (h.isPropagator (insert k F')).hasDerivWithinAt_star
    (h.isSelfAdjoint_sum _) (s := u) hu
  have hBd := fun u hu ↦ (h.isPropagator (insert k F)).hasDerivWithinAt u hu
  have hAd := fun u hu ↦ (h.isPropagator F').hasDerivWithinAt u hu
  have hu : ∀ G : Finset K, ∀ u ∈ Set.Icc (0 : ℝ) 1, partialFlow L G u ∈ unitary 𝒜 :=
    fun G u hu ↦ h.partialFlow_mem_unitary G hu
  have h1 := norm_sub_zero_le_of_norm_derivWithin_le_pow
    (f := fun u ↦ star (B' u) * (B u * star (A u)) * A' u)
    (f' := fun u ↦ Complex.I • (star (B' u) *
      ⁅∑ j ∈ F, L j u - ∑ j ∈ F', L j u, addGate L F k u⁆ * A' u)) (c := c) (n := n)
    (fun u hu ↦ by
      refine (((hBs u hu).mul ((hBd u hu).mul (hAs u hu))).mul (hAd u hu)).congr_deriv ?_
      simp only [sum_insert hk, sum_insert hk', addGate, Ring.lie_def, Pi.mul_apply, hA', hB']
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, ← smul_neg, ← smul_add]
      congr 1
      noncomm_ring) (fun u hu' ↦ by
      rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hu F' u hu'),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu _ u hu'))]
      exact hc u hu') hs
  have h2 : star (B' s) * (B s * star (A s)) * A' s - star (B' 0) * (B 0 * star (A 0)) * A' 0 =
      star (B' s) * (addGate L F k s - addGate L F' k s) * A' s := by
    have h3 : star (B' s) * addGate L F' k s * A' s = 1 := by
      rw [addGate, ← mul_assoc, Unitary.star_mul_self_of_mem (hu _ s hs), one_mul,
        Unitary.star_mul_self_of_mem (hu _ s hs)]
    rw [mul_sub, sub_mul, h3, hA, hA', hB, hB', (h.isPropagator _).zero, (h.isPropagator _).zero,
      (h.isPropagator _).zero, (h.isPropagator _).zero]
    simp [addGate]
  rw [h2, CStarRing.norm_mul_mem_unitary _ (hu F' s hs),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu _ s hs))] at h1
  exact h1

/-! ### The locality of the gates -/

variable [IsLocallyFinite T]

/-- **The spreading of a gate**: if every support meets at most `b` supports, the commutator of the
gate that adds the term `k` with an element localized in the support `T(j)`, `r` steps away from
`T(k)`, is at most `2 ‖A‖ (2 b w s)^r / r!`. -/
theorem norm_lie_addGate_le {b : ℕ} (hb : ∀ j, (near T j).card ≤ b) (hk : k ∉ F) {R : ℕ} (n : ℕ) :
    ∀ j, n ≤ depth T (T k) R j → ∀ A ∈ 𝔄.region (T j), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖⁅A, addGate L F k s⁆‖ ≤ 2 * ‖A‖ * ((2 * (b * w) * s) ^ n / n.factorial) := by
  classical
  have hw := h.bound_nonneg
  induction n with
  | zero =>
    intro j _ A _ s hs
    refine (norm_lie_le A _).trans ?_
    simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitary
      (h.addGate_mem_unitary F k hs)) (by positivity : 0 ≤ 2 * ‖A‖)
  | succ n ih =>
    intro j hj A hA s hs
    set F' := F.filter fun l ↦ Disjoint (T l) (T j) with hF'
    have hkj : Disjoint (T j) (T k) := disjoint_of_one_le_depth (by omega : 1 ≤ depth T (T k) R j)
    have h1 : Commute A (addGate L F' k s) := h.commute_addGate (fun l hl u hu ↦ by
      rcases mem_insert.1 hl with rfl | hl
      · exact 𝔄.commute_of_disjoint hkj hA (h.mem _ u hu)
      · exact 𝔄.commute_of_disjoint (mem_filter.1 hl).2.symm hA (h.mem _ u hu)) hs
    have h2 := h.norm_addGate_sub_le hk (fun h' ↦ hk (mem_filter.1 h').1)
      (c := 2 * (b * w) * ((2 * (b * w)) ^ n / n.factorial)) (n := n) (fun u hu ↦ by
        have h3 : ∑ l ∈ F, L l u - ∑ l ∈ F', L l u =
            ∑ l ∈ F with ¬Disjoint (T l) (T j), L l u := by
          rw [sub_eq_iff_eq_add, add_comm]
          exact (sum_filter_add_sum_filter_not F _ _).symm
        have h4 : ((F.filter fun l ↦ ¬Disjoint (T l) (T j)).card : ℝ) ≤ b := by
          exact_mod_cast (card_le_card fun l hl ↦
            mem_near_comm.1 (mem_near.2 (mem_filter.1 hl).2)).trans (hb j)
        rw [h3, sum_lie]
        calc _ ≤ ∑ l ∈ F with ¬Disjoint (T l) (T j),
              2 * w * ((2 * (b * w) * u) ^ n / n.factorial) := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun l hl ↦ (ih l ?_ _ (h.mem l u hu) u
                hu).trans ?_)
              · have := depth_le_succ (S := T) (Y := T k) (R := R)
                  (mem_near_comm.1 (mem_near.2 (mem_filter.1 hl).2))
                omega
              · have h5 := h.norm_le l u hu
                have h6 := hu.1
                gcongr
          _ = (F.filter fun l ↦ ¬Disjoint (T l) (T j)).card *
                (2 * w * ((2 * (b * w) * u) ^ n / n.factorial)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ b * (2 * w * ((2 * (b * w) * u) ^ n / n.factorial)) := by
              have h6 := hu.1
              gcongr
          _ = _ := by
              rw [mul_pow (2 * (b * w)) u]
              ring) hs
    have h3 : ⁅A, addGate L F k s⁆ = ⁅A, addGate L F k s - addGate L F' k s⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul, h1.eq]
      abel
    rw [h3]
    refine (norm_lie_le _ _).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (le_of_eq ?_))
    rw [Nat.factorial_succ, mul_pow (2 * (b * w)) s, pow_succ (2 * (b * w))]
    have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h5 : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **The gate depends on the terms far away only weakly.** The gate that adds the term `k` to the
terms of `F` differs from the gate that adds it to those terms of `F` that are reached from `T(k)`
in fewer than `r` steps by at most `2 w N (2 b w)^r / (r+1)!`, `N` the number of terms reached in
`r` steps. -/
theorem norm_addGate_sub_ball_le {b : ℕ} (hb : ∀ j, (near T j).card ≤ b) (hk : k ∉ F) (r : ℕ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖addGate L F k s - addGate L (F ∩ ball T (T k) r) k s‖ ≤
      2 * w * (reach T (T k) r).card * ((2 * (b * w)) ^ r / (r + 1).factorial) := by
  classical
  have hw := h.bound_nonneg
  set F' := F.filter fun l ↦ depth T (T k) (r + 1) l ≠ r with hF'
  have hkF' : k ∉ F' := fun h' ↦ hk (mem_filter.1 h').1
  have hball : ∀ {l}, l ∈ ball T (T k) r → depth T (T k) (r + 1) l < r := fun hl ↦
    (mem_ball.1 hl).elim fun a h ↦ (depth_le_of_mem h.2).trans_lt h.1
  -- the terms at the distance `r` are removed first
  have h1 := h.norm_addGate_sub_le hk hkF'
    (c := (reach T (T k) r).card * (2 * w * ((2 * (b * w)) ^ r / r.factorial))) (n := r)
    (fun u hu ↦ by
      have h3 : ∑ l ∈ F, L l u - ∑ l ∈ F', L l u =
          ∑ l ∈ F with depth T (T k) (r + 1) l = r, L l u := by
        rw [sub_eq_iff_eq_add]
        exact (sum_filter_add_sum_filter_not F _ _).symm
      have h4 : ((F.filter fun l ↦ depth T (T k) (r + 1) l = r).card : ℝ) ≤
          (reach T (T k) r).card := by
        refine Nat.cast_le.2 (card_le_card fun l hl ↦ ?_)
        have h5 := (mem_filter.1 hl).2
        have h6 := mem_reach_depth (S := T) (Y := T k) (R := r + 1) (k := l) (by omega)
        rwa [h5] at h6
      rw [h3, sum_lie]
      calc _ ≤ ∑ l ∈ F with depth T (T k) (r + 1) l = r,
            2 * w * ((2 * (b * w) * u) ^ r / r.factorial) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun l hl ↦ (h.norm_lie_addGate_le hb hk
              (R := r + 1) r l (mem_filter.1 hl).2.ge _ (h.mem l u hu) u hu).trans ?_)
            have h5 := h.norm_le l u hu
            have h6 := hu.1
            gcongr
        _ = (F.filter fun l ↦ depth T (T k) (r + 1) l = r).card *
              (2 * w * ((2 * (b * w) * u) ^ r / r.factorial)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (reach T (T k) r).card * (2 * w * ((2 * (b * w) * u) ^ r / r.factorial)) := by
            have h6 := hu.1
            gcongr
        _ = _ := by
            rw [mul_pow (2 * (b * w)) u]
            ring) hs
  -- the terms further away do not act
  have h2 : addGate L F' k s = addGate L (F ∩ ball T (T k) r) k s := by
    have hsub : F ∩ ball T (T k) r ⊆ F' := fun l hl ↦
      mem_filter.2 ⟨(mem_inter.1 hl).1, (hball (mem_inter.1 hl).2).ne⟩
    have h3 := h.norm_addGate_sub_le (F := F ∩ ball T (T k) r) (F' := F')
      (fun h' ↦ hk (mem_inter.1 h').1) hkF' (c := 0) (n := 0) (fun u hu ↦ by
        have h4 : ∑ l ∈ F ∩ ball T (T k) r, L l u - ∑ l ∈ F', L l u =
            -∑ l ∈ F' \ (F ∩ ball T (T k) r), L l u := by
          rw [← sum_sdiff hsub]
          abel
        have h5 : Commute (∑ l ∈ F' \ (F ∩ ball T (T k) r), L l u)
            (addGate L (F ∩ ball T (T k) r) k u) := by
          refine Commute.sum_left _ _ _ fun l hl ↦ ?_
          obtain ⟨hl1, hl2⟩ := mem_sdiff.1 hl
          have hd : Disjoint (T l) (ballRegion T (T k) r) := by
            refine disjoint_ballRegion ?_
            have h5 := (mem_filter.1 hl1).2
            by_contra h6
            have h7 := mem_reach_depth (S := T) (Y := T k) (R := r + 1) (k := l) (by omega)
            exact hl2 (mem_inter.2 ⟨(mem_filter.1 hl1).1, mem_ball.2 ⟨_, by omega, h7⟩⟩)
          refine h.commute_addGate (fun j hj t ht ↦ 𝔄.commute_of_disjoint (hd.mono_right ?_)
            (h.mem l u hu) (h.mem j t ht)) hu
          rcases mem_insert.1 hj with rfl | hj
          · exact subset_ballRegion _ r
          · exact support_subset_ballRegion (mem_inter.1 hj).2
        rw [h4, Ring.lie_def, neg_mul, mul_neg, h5.eq, sub_self, norm_zero, zero_mul]) hs
    rw [zero_mul] at h3
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm
  rw [← h2]
  have h3 : s ^ (r + 1) ≤ 1 := pow_le_one₀ hs.1 hs.2
  calc _ ≤ (reach T (T k) r).card * (2 * w * ((2 * (b * w)) ^ r / r.factorial)) *
        (1 / (r + 1)) := h1.trans (by gcongr)
    _ = _ := by
        rw [Nat.factorial_succ]
        have h4 : ((r : ℝ) + 1) ≠ 0 := by positivity
        have h5 : (r.factorial : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp

end IsLocalFamily

/-! ### The circuit -/

variable [IsLocallyFinite T]

variable (T L) in
/-- **The circuit of the evolution**: one gate for every term of the list, the last one first. The
gate of the term `k` adds `k` to the terms applied before it that are reached from `T(k)` in fewer
than `r` steps. -/
def localCircuit (r : ℕ) : List K → 𝒜
  | [] => 1
  | k :: l => addGate L (l.toFinset ∩ ball T (T k) r) k 1 * localCircuit r l

namespace IsLocalFamily

variable (h : IsLocalFamily 𝔄 T L w)

include h

theorem localCircuit_mem_unitary (r : ℕ) (l : List K) : localCircuit T L r l ∈ unitary 𝒜 := by
  induction l with
  | nil => exact one_mem _
  | cons k l ih => exact mul_mem (h.addGate_mem_unitary _ k ⟨zero_le_one, le_rfl⟩) ih

theorem commute_localCircuit {B : 𝒜} (hB : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute B (L k s)) (r : ℕ)
    (l : List K) : Commute B (localCircuit T L r l) := by
  induction l with
  | nil => exact Commute.one_right B
  | cons k l ih =>
    exact (h.commute_addGate (fun j _ ↦ hB j) ⟨zero_le_one, le_rfl⟩).mul_right ih

/-- **The gates of the circuit are local**: the gate of the term `k` is localized in the region
reached from `T(k)` in fewer than `r` steps. -/
theorem addGate_mem_ballRegion [DecidableEq V] (hcl : ∀ Y, IsClosed (𝔄.region Y : Set 𝒜))
    (hst : ∀ Y, ∀ A ∈ 𝔄.region Y, star A ∈ 𝔄.region Y) (F : Finset K) (k : K) (r : ℕ) :
    addGate L (F ∩ ball T (T k) r) k 1 ∈ 𝔄.region (ballRegion T (T k) r) := by
  refine h.addGate_mem (hcl _) (hst _) (fun j hj ↦ ?_) ⟨zero_le_one, le_rfl⟩
  rcases mem_insert.1 hj with rfl | hj
  · exact subset_ballRegion _ r
  · exact support_subset_ballRegion (mem_inter.1 hj).2

/-- **The error of the circuit.** If every support meets at most `b` supports, the evolution `U(1)`
under the terms of a list without repetitions, in any order, differs from the circuit with one gate
for every term by at most `ℓ · 2 w b (2 b² w)^r / (r+1)!`, `ℓ` the length of the list. There is no
error from a discretization of the time. -/
theorem norm_partialFlow_sub_localCircuit_le {b : ℕ} (hb : ∀ j, (near T j).card ≤ b) (r : ℕ)
    {l : List K} (hl : l.Nodup) : ‖partialFlow L l.toFinset 1 - localCircuit T L r l‖ ≤
      l.length * (2 * w * b * ((2 * (b ^ 2 * w)) ^ r / (r + 1).factorial)) := by
  classical
  have hw := h.bound_nonneg
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  induction l with
  | nil =>
    have h1 : (1 : 𝒜) = partialFlow L ∅ 1 := (h.isPropagator ∅).eqOn (U' := fun _ ↦ 1)
      ⟨rfl, fun s _ ↦ by simpa using hasDerivWithinAt_const s _ (1 : 𝒜)⟩ (h.continuousOn_sum ∅)
        h1I |>.symm
    simp [localCircuit, ← h1]
  | cons k l ih =>
    have hk : k ∉ l.toFinset := fun h' ↦ (List.nodup_cons.1 hl).1 (List.mem_toFinset.1 h')
    have h1 := h.norm_addGate_sub_ball_le hb hk r h1I
    have h2 : ((reach T (T k) r).card : ℝ) ≤ b * b ^ r := by
      rw [← pow_succ']
      exact_mod_cast card_reach_support_le hb k r
    have h3 : partialFlow L (k :: l).toFinset 1 - localCircuit T L r (k :: l) =
        (addGate L l.toFinset k 1 - addGate L (l.toFinset ∩ ball T (T k) r) k 1) *
          partialFlow L l.toFinset 1 + addGate L (l.toFinset ∩ ball T (T k) r) k 1 *
            (partialFlow L l.toFinset 1 - localCircuit T L r l) := by
      have h4 : partialFlow L (k :: l).toFinset 1 =
          addGate L l.toFinset k 1 * partialFlow L l.toFinset 1 := by
        rw [addGate, mul_assoc, Unitary.star_mul_self_of_mem (h.partialFlow_mem_unitary _ h1I),
          mul_one, List.toFinset_cons]
      rw [h4, localCircuit]
      noncomm_ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (h.partialFlow_mem_unitary _ h1I),
      CStarRing.norm_mem_unitary_mul _ (h.addGate_mem_unitary _ k h1I)]
    have h4 : 2 * w * (reach T (T k) r).card * ((2 * (b * w)) ^ r / (r + 1).factorial) ≤
        2 * w * b * ((2 * (b ^ 2 * w)) ^ r / (r + 1).factorial) := by
      calc _ ≤ 2 * w * (b * b ^ r) * ((2 * (b * w)) ^ r / (r + 1).factorial) := by gcongr
        _ = _ := by
            rw [show 2 * ((b : ℝ) ^ 2 * w) = b * (2 * (b * w)) by ring, mul_pow (b : ℝ) (2 * _)]
            ring
    have h5 := ih (List.nodup_cons.1 hl).2
    rw [List.length_cons]
    push_cast
    linarith

end IsLocalFamily

end Evolution

end LocalNet

end ManyBody
