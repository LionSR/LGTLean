/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeSharpness
import LGTLean.Net.WiredShell

/-!
# Decay without a wired boundary is sufficient

The random clusters on tori in space and time of `LGTLean/Net/SpaceTimeTorus.lean`, with the odds
proportional to `e^t`, `m + 1` time steps in a unit of time, and spins in a group of order `Q`.

* `LGT.SpaceTime.curveProb_le_freeProb`: **the probability of a connection with a wired boundary
  at `t₁` is at most the one on a torus, without a wired boundary, at `t₂ > t₁`, up to an error
  `C / N`**, `N` the distance of the wired boundary. The constant does not depend on `N`, on the
  size of the torus, or on the number of the time steps.
* `LGT.SpaceTime.decays_of_freeProb`: **if at `t₂`, for every `ε > 0`, the connections to some
  distance have a probability of at most `ε` on arbitrarily large tori, for infinitely many `m`,
  then the connections decay exponentially, with a wired boundary, at every `t < t₂`.**

*Proof.* The derivative of the free energy of a wired shell is the difference of the mean numbers of
the open bonds with and without it (`LGT.HomogeneousClusters.exists_mean_card_sub_le`). The free
energy is at most of the order of the area of the shell, so somewhere between `t₁` and `t₂` the
difference is of this order as well. The number of the open bonds near a vertex minus the indicator
of a connection is an increasing function, so the difference of the probabilities, summed over the
vertices in the shell, is bounded by the same number (`LGT.HomogeneousClusters.card_mul_le`), and
there are more vertices by a factor `N`. No limit of the pressure is needed.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter LGT.HomogeneousClusters LGT.Clusters LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

/-! ### Counting vertices -/

section Count

variable {d M T : ℕ} [NeZero M] [NeZero T] {τ : ℕ}

theorem dist_le_iff (hτ : 0 < τ) {x y : Vertex d M T} {X : ℕ} : dist τ x y ≤ X ↔
    (∀ i, ((x - y).1 i).valMinAbs.natAbs ≤ X) ∧ (x - y).2.valMinAbs.natAbs ≤ X * τ := by
  have h0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  rw [dist, len, max_le_iff, div_le_iff₀ h0, Nat.cast_le, Finset.sup_le_iff]
  exact and_congr (by simp) (by exact_mod_cast Iff.rfl)

open scoped Classical in
/-- The vertices in a ball. -/
theorem card_ball_le (hτ : 0 < τ) (x : Vertex d M T) (X : ℕ) :
    #(univ.filter fun y ↦ dist τ x y ≤ X) ≤ (2 * X + 1) ^ d * (2 * (X * τ) + 1) := by
  set A : Finset ((Fin d → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ ↦ Icc (-(X : ℤ)) X) ×ˢ Icc (-((X * τ : ℕ) : ℤ)) (X * τ : ℕ) with hA
  have h1 : #A = (2 * X + 1) ^ d * (2 * (X * τ) + 1) := by
    rw [hA, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Int.card_Icc, Int.card_Icc]
    congr 1
    · congr 1; omega
    · omega
  rw [← h1]
  refine card_le_card_of_injOn (fun y ↦ (fun i ↦ ((x - y).1 i).valMinAbs, (x - y).2.valMinAbs))
    (fun y hy ↦ ?_) fun y _ y' _ h ↦ ?_
  · obtain ⟨h2, h3⟩ := (dist_le_iff hτ).1 (mem_filter.1 hy).2
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 ?_, mem_Icc.2 ?_⟩
    · have := h2 i
      constructor <;> simp only <;> omega
    · constructor <;> simp only <;> omega
  · simp only [Prod.mk.injEq] at h
    have h2 : x - y = x - y' := Prod.ext
      (funext fun i ↦ ZMod.injective_valMinAbs (congrFun h.1 i)) (ZMod.injective_valMinAbs h.2)
    exact sub_right_injective h2

open scoped Classical in
/-- The vertices in a ball at the full units of time. -/
theorem card_units_le (hτ : 0 < τ) (X : ℕ) :
    #(univ.filter fun y : Vertex d M T ↦ dist τ 0 y ≤ X ∧ (τ : ℤ) ∣ y.2.valMinAbs) ≤
      (2 * X + 1) ^ (d + 1) := by
  set A : Finset ((Fin d → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ ↦ Icc (-(X : ℤ)) X) ×ˢ Icc (-(X : ℤ)) X with hA
  have h1 : #A = (2 * X + 1) ^ (d + 1) := by
    rw [hA, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Int.card_Icc, pow_succ]
    congr 1
    · congr 1; omega
    · omega
  have hτ' : (0 : ℤ) < τ := by exact_mod_cast hτ
  rw [← h1]
  refine card_le_card_of_injOn (fun y ↦ (fun i ↦ (y.1 i).valMinAbs, y.2.valMinAbs / τ))
    (fun y hy ↦ ?_) fun y hy y' hy' h ↦ ?_
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 hy
    rw [dist_comm] at h2
    obtain ⟨h2, h4⟩ := (dist_le_iff hτ).1 h2
    simp only [sub_zero] at h2 h4
    obtain ⟨j, hj⟩ := h3
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 ?_, mem_Icc.2 ?_⟩
    · have := h2 i
      constructor <;> simp only <;> omega
    · simp only
      rw [hj, Int.mul_ediv_cancel_left _ hτ'.ne']
      rw [hj, Int.natAbs_mul, Int.natAbs_natCast, mul_comm τ] at h4
      have := Nat.le_of_mul_le_mul_right h4 hτ
      omega
  · obtain ⟨-, -, h3⟩ := mem_filter.1 hy
    obtain ⟨-, -, h3'⟩ := mem_filter.1 hy'
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (funext fun i ↦ ZMod.injective_valMinAbs (congrFun h.1 i))
      (ZMod.injective_valMinAbs ?_)
    rw [← Int.ediv_mul_cancel h3, h.2, Int.ediv_mul_cancel h3']

open scoped Classical in
/-- A ball has many vertices. -/
theorem le_card_ball (hτ : 0 < τ) {r : ℕ} (hM : 2 * r < M) (hT : 2 * (r * τ) < T) :
    r ^ (d + 1) * τ ≤ #(univ.filter fun y : Vertex d M T ↦ dist τ 0 y ≤ r) := by
  have h1 : r ^ (d + 1) * τ = Fintype.card ((Fin d → Fin r) × Fin (r * τ)) := by
    simp [pow_succ, mul_assoc]
  rw [h1, ← card_univ]
  refine card_le_card_of_injOn (fun z ↦ (fun i ↦ ((z.1 i : ℕ) : ZMod M), ((z.2 : ℕ) : ZMod T)))
    (fun z _ ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) fun z _ z' _ h ↦ ?_
  · rw [dist_comm, dist_le_iff hτ]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := (z.1 i).isLt
      simp only [sub_zero]
      rw [natAbs_valMinAbs_natCast_le _ (by omega)]
      exact this.le
    · have := z.2.isLt
      simp only [sub_zero]
      rw [natAbs_valMinAbs_natCast_le _ (by omega)]
      exact this.le
  · simp only [Prod.mk.injEq] at h
    have hcast : ∀ {n a b : ℕ}, a < n → b < n → (a : ZMod n) = b → a = b := fun ha hb hab ↦ by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    refine Prod.ext (funext fun i ↦ Fin.ext (hcast ?_ ?_ (congrFun h.1 i))) (Fin.ext
      (hcast ?_ ?_ h.2))
    · have := (z.1 i).isLt; omega
    · have := (z'.1 i).isLt; omega
    · have := z.2.isLt; omega
    · have := z'.2.isLt; omega

/-! ### The shell -/

/-- The bonds in time inside the shell. -/
def shellBonds (d M T τ R : ℕ) [NeZero M] [NeZero T] : Finset (Bond d M T) :=
  open scoped Classical in
  univ.filter fun e ↦ e.2 = none ∧ ends e ⊆ shell (dist τ) (0 : Vertex d M T) R

/-- The vertices of the shell at the full units of time. -/
def shellUnits (d M T τ R : ℕ) [NeZero M] [NeZero T] : Finset (Vertex d M T) :=
  open scoped Classical in
  (shell (dist τ) (0 : Vertex d M T) R).filter fun y ↦ (τ : ℤ) ∣ y.2.valMinAbs

theorem dist_zero (x : Vertex d M T) : dist τ 0 x = len τ x := by
  rw [dist_comm, dist, sub_zero]

/-- One step towards the time zero. -/
theorem valMinAbs_sub {z : ZMod T} {j : ℤ} (h : j.natAbs ≤ z.valMinAbs.natAbs)
    (hs : 0 < z.valMinAbs ∧ 0 ≤ j ∨ z.valMinAbs < 0 ∧ j ≤ 0) :
    ((j : ZMod T)).valMinAbs = j := by
  rw [ZMod.valMinAbs_spec]
  have h1 := ZMod.valMinAbs_mem_Ioc z
  rw [Set.mem_Ioc] at h1 ⊢
  refine ⟨rfl, ?_, ?_⟩ <;> omega

theorem reach_shellUnits (hτ : 0 < τ) (R : ℕ) (v : Vertex d M T)
    (hv : v ∈ shell (dist τ) (0 : Vertex d M T) R) :
    Reach ends (shellBonds d M T τ R) (shellUnits d M T τ R) v := by
  classical
  have h0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  obtain ⟨k, hk⟩ : ∃ k, v.2.valMinAbs.natAbs % τ = k := ⟨_, rfl⟩
  induction k generalizing v with
  | zero =>
    refine .start (mem_filter.2 ⟨hv, ?_⟩)
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_of_mod_eq_zero hk
  | succ k ih =>
    set z := v.2.valMinAbs with hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hk; simp at hk
    -- the vertex one step before
    obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j : ℤ, j.natAbs + 1 = z.natAbs ∧ (0 < z ∧ 0 ≤ j ∨ z < 0 ∧ j ≤ 0) ∧
        (z = j + 1 ∨ j = z + 1) := by
      rcases lt_or_gt_of_ne hz0 with h | h
      · exact ⟨z + 1, by omega, by omega, .inr rfl⟩
      · exact ⟨z - 1, by omega, by omega, .inl (by ring)⟩
    have hjv : ((j : ZMod T)).valMinAbs = j := valMinAbs_sub (z := v.2) (by omega) hj2
    set w : Vertex d M T := (v.1, (j : ZMod T)) with hw
    have hmod : j.natAbs % τ = k := by
      have h1 := Nat.div_add_mod z.natAbs τ
      have h2 := Nat.mod_lt z.natAbs hτ
      have h3 : j.natAbs = k + τ * (z.natAbs / τ) := by omega
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hwS : w ∈ shell (dist τ) (0 : Vertex d M T) R := by
      obtain ⟨h1, h2⟩ := mem_shell.1 hv
      rw [dist_zero, len] at h1 h2
      refine mem_shell.2 ?_
      rw [dist_zero, len]
      simp only [hw, hjv]
      rw [← hz] at h1 h2
      have h3 : ((j.natAbs : ℕ) : ℝ) / τ ≤ (z.natAbs : ℝ) / τ :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j.natAbs ≤ z.natAbs)) h0.le
      refine ⟨?_, lt_of_le_of_lt (max_le_max_left _ h3) h2⟩
      rcases le_max_iff.1 h1 with h4 | h4
      · exact h4.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ h0] at h4 ⊢
        have h5 : R * τ ≤ z.natAbs := by exact_mod_cast h4
        have h6 : R * τ ≠ z.natAbs := fun h ↦ by
          rw [← h, Nat.mul_mod_left] at hk
          omega
        exact_mod_cast (by omega : R * τ ≤ j.natAbs)
    have hr := ih w hwS (by rw [hw]; simp only [hjv]; exact hmod)
    have hvz : v = (v.1, (z : ZMod T)) := by rw [hz, ZMod.coe_valMinAbs]
    rcases hj3 with h | h
    · have h1 : w + step none = v := by
        rw [hvz, hw, h]
        simp [step]
      refine hr.step (e := (w, none)) (mem_filter.2 ⟨mem_univ _, rfl, ?_⟩) (mem_ends.2 (.inl rfl))
        (mem_ends.2 (.inr h1.symm))
      intro u hu
      rcases mem_ends.1 hu with rfl | rfl
      exacts [hwS, h1 ▸ hv]
    · have h1 : v + step none = w := by
        rw [hvz, hw, h]
        simp [step]
      refine hr.step (e := (v, none)) (mem_filter.2 ⟨mem_univ _, rfl, ?_⟩)
        (mem_ends.2 (.inr h1.symm)) (mem_ends.2 (.inl rfl))
      intro u hu
      rcases mem_ends.1 hu with rfl | rfl
      exacts [hv, h1 ▸ hwS]

/-- **There is a thin shell.** -/
theorem exists_shell (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    ∃ R, N ≤ R ∧ R < 2 * N ∧ (#(shellUnits d M T τ R) : ℝ) + #(shellBonds d M T τ R) * (b / τ) ≤
      (1 + b) * (4 * N + 1) ^ (d + 1) / N := by
  classical
  have h0 : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set f : ℕ → ℝ := fun R ↦ (#(shellUnits d M T τ R) : ℝ) + #(shellBonds d M T τ R) * (b / τ) with hf
  have hdisj : ∀ R R' : ℕ, R ≠ R' → ∀ y, y ∈ shell (dist τ) (0 : Vertex d M T) R →
      y ∉ shell (dist τ) (0 : Vertex d M T) R' := fun R R' hne y h h' ↦ by
    rw [mem_shell] at h h'
    have h1 : (R : ℝ) < R' + 1 := by linarith [h.1, h'.2]
    have h2 : (R' : ℝ) < R + 1 := by linarith [h.2, h'.1]
    have h3 : R < R' + 1 := by exact_mod_cast h1
    have h4 : R' < R + 1 := by exact_mod_cast h2
    omega
  have hball : ∀ R ∈ Ico N (2 * N), ∀ y ∈ shell (dist τ) (0 : Vertex d M T) R,
      dist τ 0 y ≤ (2 * N : ℕ) := fun R hR y hy ↦ by
    have h1 := (mem_shell.1 hy).2
    have h2 : ((R + 1 : ℕ) : ℝ) ≤ (2 * N : ℕ) := Nat.cast_le.2 (by have := mem_Ico.1 hR; omega)
    rw [Nat.cast_add, Nat.cast_one] at h2
    linarith
  -- the vertices
  have h1 : ∑ R ∈ Ico N (2 * N), #(shellUnits d M T τ R) ≤ (4 * N + 1) ^ (d + 1) := by
    have hd : ∀ R ∈ Ico N (2 * N), ∀ R' ∈ Ico N (2 * N), R ≠ R' →
        Disjoint (shellUnits d M T τ R) (shellUnits d M T τ R') := fun R _ R' _ h ↦
      disjoint_left.2 fun y hy hy' ↦ hdisj R R' h y (mem_filter.1 hy).1 (mem_filter.1 hy').1
    rw [← card_biUnion hd]
    refine (card_le_card fun y hy ↦ ?_).trans ((card_units_le (d := d) (M := M) (T := T) hτ
      (2 * N)).trans (le_of_eq (by ring)))
    obtain ⟨R, hR, hy⟩ := mem_biUnion.1 hy
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨mem_univ _, hball R hR y h2, h3⟩
  -- the bonds
  have h2 : ∑ R ∈ Ico N (2 * N), #(shellBonds d M T τ R) ≤
      (4 * N + 1) ^ d * (4 * N * τ + 1) := by
    have hbase : ∀ R, ∀ e ∈ shellBonds d M T τ R, e.1 ∈ shell (dist τ) (0 : Vertex d M T) R :=
      fun R e he ↦ (mem_filter.1 he).2.2 (mem_ends.2 (.inl rfl))
    rw [← card_biUnion fun R _ R' _ h ↦ disjoint_left.2 fun e he he' ↦
      hdisj R R' h e.1 (hbase R e he) (hbase R' e he')]
    refine (card_le_card_of_injOn (t := univ.filter fun y : Vertex d M T ↦
      dist τ 0 y ≤ (2 * N : ℕ)) Prod.fst (fun e he ↦ ?_) fun e he e' he' h ↦ ?_).trans
        ((card_ball_le hτ 0 (2 * N)).trans (le_of_eq (by ring)))
    · obtain ⟨R, hR, he⟩ := mem_biUnion.1 he
      exact mem_filter.2 ⟨mem_univ _, hball R hR _ (hbase R e he)⟩
    · obtain ⟨R, hR, he⟩ := mem_biUnion.1 he
      obtain ⟨R', hR', he'⟩ := mem_biUnion.1 he'
      exact Prod.ext h ((mem_filter.1 he).2.1.trans (mem_filter.1 he').2.1.symm)
  have h3 : ∑ R ∈ Ico N (2 * N), f R ≤ (1 + b) * (4 * N + 1) ^ (d + 1) := by
    simp only [hf]
    rw [sum_add_distrib, ← sum_mul]
    have h4 : (∑ R ∈ Ico N (2 * N), (#(shellUnits d M T τ R) : ℝ)) ≤ (4 * N + 1) ^ (d + 1) := by
      exact_mod_cast h1
    have h5 : (∑ R ∈ Ico N (2 * N), (#(shellBonds d M T τ R) : ℝ)) ≤
        (4 * N + 1) ^ d * (4 * N * τ + 1) := by exact_mod_cast h2
    have h6 : (4 * N + 1 : ℝ) ^ d * (4 * N * τ + 1) ≤ (4 * N + 1) ^ (d + 1) * τ := by
      have h8 : (0 : ℝ) ≤ (4 * N + 1 : ℝ) ^ d := by positivity
      have h9 : (4 * N * τ + 1 : ℝ) ≤ (4 * N + 1) * τ := by linarith
      exact (mul_le_mul_of_nonneg_left h9 h8).trans (le_of_eq (by ring))
    have h7 : 0 ≤ b / (τ : ℝ) := div_nonneg hb (by linarith)
    calc _ ≤ (4 * N + 1 : ℝ) ^ (d + 1) + (4 * N + 1) ^ (d + 1) * τ * (b / τ) :=
          add_le_add h4 (mul_le_mul_of_nonneg_right (h5.trans h6) h7)
      _ = _ := by
          have : (τ : ℝ) ≠ 0 := by positivity
          field_simp
  obtain ⟨R, hR, h4⟩ : ∃ R ∈ Ico N (2 * N), f R ≤ (1 + b) * (4 * N + 1) ^ (d + 1) / N := by
    by_contra! h4
    have h5 := sum_lt_sum_of_nonempty (s := Ico N (2 * N)) ⟨N, mem_Ico.2 ⟨le_rfl, by omega⟩⟩ h4
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * N - N = N by omega,
      mul_div_cancel₀ _ hN0.ne'] at h5
    linarith
  exact ⟨R, (mem_Ico.1 hR).1, (mem_Ico.1 hR).2, h4⟩

end Count

/-! ### Connections without a wired boundary -/

section Free

variable {d M T : ℕ} [NeZero M] [NeZero T] {G : Type*} [CommGroup G] [Finite G] {q α β : ℝ}

open scoped Classical in
/-- **The probability of a connection from `0` to the distance `n`, without a wired boundary**, at
the couplings `α e^t` in space and `β e^{-t}` in time. -/
def freeProb (G : Type*) [CommGroup G] [Finite G] (d M T : ℕ) [NeZero M] [NeZero T]
    (q α β τ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  mean (clusterWeight G ends (odds q (α * Real.exp t) (β * Real.exp (-t)) τ) ∅) fun O ↦
    if Reach ends O (far (dist τ) (0 : Vertex d M T) n) 0 then 1 else 0

theorem odds_eq_expOdds (q α β τ t : ℝ) :
    odds (d := d) (M := M) (T := T) q (α * Real.exp t) (β * Real.exp (-t)) τ =
      expOdds (odds q α β τ) t := by
  funext e
  have := (Real.exp_pos t).ne'
  rw [expOdds, odds, odds, Real.exp_neg]
  split_ifs
  · rw [← div_eq_mul_inv, div_div_eq_mul_div]
    ring
  · ring

open scoped Classical in
/-- All vertices are equivalent. -/
theorem freeProb_eq (q α β τ : ℝ) (n : ℕ) (t : ℝ) (x : Vertex d M T) :
    mean (clusterWeight G ends (odds q (α * Real.exp t) (β * Real.exp (-t)) τ) ∅) (fun O ↦
      if Reach ends O (far (dist τ) x n) x then 1 else 0) = freeProb G d M T q α β τ n t := by
  set φ : Vertex d M T ≃ Vertex d M T := Equiv.addRight x with hφ
  set ψ : Bond d M T ≃ Bond d M T := φ.prodCongr (Equiv.refl (Option (Fin d))) with hψ
  set a := odds (d := d) (M := M) (T := T) q (α * Real.exp t) (β * Real.exp (-t)) τ with ha
  have hS : ∀ e, ends (ψ e) = (ends e).map φ.toEmbedding := fun e ↦ by
    simp only [ends, map_insert, map_singleton]
    change ({e.1 + x, e.1 + x + step e.2} : Finset (Vertex d M T)) =
      {e.1 + x, e.1 + step e.2 + x}
    rw [add_right_comm]
  have hφ0 : φ 0 = x := zero_add x
  have h1 : far (dist τ) x n = (far (dist τ) (0 : Vertex d M T) n).map φ.toEmbedding := by
    ext y
    rw [mem_far, mem_map_equiv, mem_far]
    simp only [dist, hφ, Equiv.addRight_symm, Equiv.coe_addRight]
    rw [show (0 : Vertex d M T) - (y + -x) = x - y by abel]
  have h2 : ∀ F : Finset (Bond d M T) → ℝ, ∑ O, F O =
      ∑ O : Finset (Bond d M T), F (O.map ψ.toEmbedding) := fun F ↦
    (Equiv.sum_comp (Equiv.finsetCongr ψ) F).symm
  have h3 : ∀ O, clusterWeight G ends a ∅ (O.map ψ.toEmbedding) = clusterWeight G ends a ∅ O :=
    fun O ↦ by
      have := clusterWeight_map (G := G) (a := a) φ ψ hS (fun _ ↦ rfl) ∅ O
      rwa [map_empty] at this
  have h4 : ∀ O, Reach ends (O.map ψ.toEmbedding) (far (dist τ) x n) x ↔
      Reach ends O (far (dist τ) (0 : Vertex d M T) n) 0 := fun O ↦ by
    rw [h1, ← hφ0]
    exact reach_map φ ψ hS
  rw [freeProb, mean, mean, h2, h2 (clusterWeight G ends a ∅)]
  simp only [h3, h4]
  rfl

/-- The probability increases with `t`. -/
theorem monotone_freeProb (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Monotone (freeProb G d M T q α β τ n) := by
  classical
  intro s t hst
  have hw := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ
  simp only [freeProb, odds_eq_expOdds]
  set f : Finset (Bond d M T) → ℝ := fun O ↦
    if Reach ends O (far (dist τ) (0 : Vertex d M T) n) 0 then 1 else 0 with hf
  set W := clusterWeight G ends (expOdds (odds (d := d) (M := M) (T := T) q α β τ) s) ∅ with hW
  set g : Finset (Bond d M T) → ℝ := fun O ↦ Real.exp ((t - s) * #O) with hg
  have hpos : ∀ O, 0 < W O := clusterWeight_pos (expOdds_pos hw s) ∅
  have h1 : ∀ O, clusterWeight G ends (expOdds (odds q α β τ) t) ∅ O = g O * W O := fun O ↦ by
    rw [hW, clusterWeight_expOdds, clusterWeight_expOdds _ s, ← mul_assoc, hg, ← Real.exp_add]
    ring_nf
  have h2 := cov_nonneg (isMonotoneWeight_weight (K := fun e ↦ constOn G (ends e))
    (D := constOn G ∅) (expOdds_pos hw s)) (monotone_reach (S := ends)
      (far (dist τ) (0 : Vertex d M T) n) 0) (f' := g) fun O O' hO ↦
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card hO))
          (sub_nonneg.2 hst))
  change 0 ≤ mean W (fun O ↦ f O * g O) - mean W f * mean W g at h2
  have hZ : 0 < ∑ O, W O := sum_pos (fun O _ ↦ hpos O) univ_nonempty
  have hZ' : 0 < ∑ O, g O * W O :=
    sum_pos (fun O _ ↦ mul_pos (Real.exp_pos _) (hpos O)) univ_nonempty
  have h3 : mean (clusterWeight G ends (expOdds (odds q α β τ) t) ∅) f =
      mean W (fun O ↦ f O * g O) / mean W g := by
    simp only [mean, h1]
    rw [div_div_div_cancel_right₀ hZ.ne']
    simp only [mul_assoc]
  have h5 : 0 < mean W g := div_pos hZ' hZ
  rw [h3, le_div_iff₀ h5]
  linarith

/-- The constant in `LGT.SpaceTime.curveProb_le_freeProb`. -/
def freeConst (d Q n : ℕ) (b : ℝ) : ℝ :=
  2 * (2 * n + 3) ^ (d + 1) * (1 + b) * 10 ^ (d + 1) * Real.log Q

/-- **A connection with a wired boundary, and one on a torus without it.** `Q = |G|`. -/
theorem curveProb_le_freeProb (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {m n N : ℕ} (hn : 1 ≤ n)
    (hnN : 2 * n ≤ N) (hL : IsLarge M T ((m : ℝ) + 1) (2 * (2 * N) : ℕ)) {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) : curveProb G d M T q α β (m + 1) (2 * N) t₁ ≤
      freeProb G d M T q α β (m + 1) n t₂ +
        freeConst d (Nat.card G) n (Nat.card G * (β * Real.exp (-t₁)) / q) / (N * (t₂ - t₁)) := by
  classical
  set Q := Nat.card G with hQ
  have hQ1 : 1 ≤ Q := Nat.card_pos
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ1
  set τ := m + 1 with hτ
  have hτc : (m : ℝ) + 1 = (τ : ℝ) := by rw [hτ]; push_cast; ring
  rw [hτc] at hL ⊢
  have hτ0 : 0 < τ := Nat.succ_pos m
  have hτr : (0 : ℝ) < τ := Nat.cast_pos.2 hτ0
  have hτ1 : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ0
  have hN : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set b := Q * (β * Real.exp (-t₁)) / q with hb
  have hb0 : 0 ≤ b := by positivity
  set w := odds (d := d) (M := M) (T := T) q α β τ with hw'
  have hw : ∀ e, 0 < w e := odds_pos hq hα hβ hτr
  -- the size of the torus
  have hM' : 2 * (4 * N + 1) < M := by
    have := hL.space
    push_cast at this
    exact_mod_cast (by linarith : (2 * (4 * N + 1) : ℝ) < M)
  have hT' : 2 * (4 * N * τ + 1) < T := by
    have := hL.time
    push_cast at this
    exact_mod_cast (by linarith : (2 * (4 * N * τ + 1) : ℝ) < T)
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_shell (d := d) (M := M) (T := T) hτ0 hN hb0
  set B := shell (dist τ) (0 : Vertex d M T) R with hB
  have hidx : ∀ e : Bond d M T, (constOn G (ends e)).index ≤ Q := fun e ↦
    index_constOn_le (u := e.1) (v := e.1 + step e.2) fun x hx ↦ mem_ends.1 hx
  -- the mean number of the closed bonds in the shell
  set F := shellBonds d M T τ R with hF
  have hclosed : mean (clusterWeight G ends (expOdds w t₁) ∅) (fun O ↦ (#(F \ O) : ℝ)) ≤
      #F * (b / τ) := by
    have h1 : ∀ O : Finset (Bond d M T), (#(F \ O) : ℝ) = ∑ e ∈ F, if e ∉ O then 1 else 0 :=
      fun O ↦ by
        rw [sum_boole]
        congr 2
        ext e
        simp
    simp only [h1]
    rw [mean_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e he ↦ ?_
    have hZ : 0 < ∑ O, clusterWeight G ends (expOdds w t₁) ∅ O :=
      sum_pos (fun O _ ↦ clusterWeight_pos (expOdds_pos hw t₁) ∅ O) univ_nonempty
    have h2 := eventWeight_notMem_le_mul (K := fun e : Bond d M T ↦ constOn G (ends e))
      (D := constOn G ∅) (expOdds_pos hw t₁) hidx (P := fun _ ↦ True) (e := e) fun _ ↦ Iff.rfl
    simp only [eventWeight, true_and, filter_true] at h2
    rw [mean, div_le_iff₀ hZ]
    have h3 : ∑ O, (if e ∉ O then (1 : ℝ) else 0) * clusterWeight G ends (expOdds w t₁) ∅ O =
        ∑ O with e ∉ O, weight (fun e ↦ constOn G (ends e)) (expOdds w t₁) (constOn G ∅) O := by
      rw [sum_filter]
      exact sum_congr rfl fun O _ ↦ by split_ifs <;> simp [clusterWeight]
    rw [h3]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    have h4 : expOdds w t₁ e = q * τ / (β * Real.exp (-t₁)) := by
      rw [← odds_eq_expOdds, odds, ite_eq_left (mem_filter.1 he).2.1]
    have h5 := expOdds_pos hw t₁ e
    refine (div_le_div_of_nonneg_left hQ0.le h5 (by linarith)).trans (le_of_eq ?_)
    rw [h4, hb]
    have := Real.exp_pos (-t₁)
    field_simp
  -- somewhere the shell changes the number of the open bonds little
  obtain ⟨t, ⟨ht1, ht2⟩, hdiff⟩ := exists_mean_card_sub_le (G := G) (S := ends) hw (B := B) (F := F)
    (C := #(shellUnits d M T τ R)) hQ1 (card_comp_wired_le (G := G) le_rfl
      (reach_shellUnits hτ0 R) hidx) ht hclosed
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg (Nat.one_le_cast.2 hQ1)
  have hdt : 0 < t₂ - t₁ := sub_pos.2 ht
  have hdiff' := hdiff.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hR3 hlog) hdt.le)
  -- the vertices near `0`
  set r := N - n with hr
  set Y := univ.filter fun y : Vertex d M T ↦ dist τ 0 y ≤ r with hY
  have hYc : r ^ (d + 1) * τ ≤ #Y := le_card_ball hτ0 (by omega) (by
    have : r * τ ≤ 4 * N * τ := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hne : B.Nonempty := by
    refine ⟨(0, ((R * τ : ℕ) : ZMod T)), mem_shell.2 ?_⟩
    have h1 : R * τ ≤ 2 * N * τ := Nat.mul_le_mul_right _ (by omega)
    have h2 : len τ ((0, ((R * τ : ℕ) : ZMod T)) : Vertex d M T) = R := by
      have h3 : 2 * N * τ ≤ 4 * N * τ := Nat.mul_le_mul_right _ (by omega)
      have h4 : (univ.sup fun _ : Fin d ↦ (0 : ℕ)) = 0 := by simp
      rw [len]
      simp only [Pi.zero_apply, ZMod.valMinAbs_zero, Int.natAbs_zero, h4]
      rw [natAbs_valMinAbs_natCast_le _ (by omega)]
      push_cast
      rw [mul_div_cancel_right₀ _ hτr.ne']
      exact max_eq_right (Nat.cast_nonneg R)
    rw [dist_zero, h2]
    exact ⟨le_rfl, by linarith⟩
  set k := (2 * n + 3) ^ (d + 1) * τ with hk
  have hkY : ∀ e, #(Y.filter fun y ↦ ∃ v ∈ ends e, dist τ y v < n) ≤ k := fun e ↦ by
    refine (card_le_card (t := univ.filter fun y ↦ dist τ e.1 y ≤ (n + 1 : ℕ)) fun y hy ↦ ?_).trans
      ((card_ball_le hτ0 e.1 (n + 1)).trans ?_)
    · obtain ⟨-, v, hv, h1⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 := dist_ends_le hτ1 e e.1 (mem_ends.2 (.inl rfl)) v hv
      have h3 := dist_triangle hτr e.1 v y
      rw [dist_comm τ v y] at h3
      push_cast
      linarith
    · rw [hk, pow_succ, mul_assoc]
      refine Nat.mul_le_mul (le_of_eq (by ring)) ?_
      nlinarith
  have hmain := card_mul_le (G := G) (expOdds_pos hw t) (dist_comm (τ : ℝ)) (dist_triangle hτr)
    (dist_ends_le hτ1) (x₀ := (0 : Vertex d M T)) (R := R) (r := r) (n := n) (N := 2 * (2 * N))
    (by omega) (by omega) hne (Y := Y) (fun y hy ↦ (mem_filter.1 hy).2) hkY
    (θ := curveProb G d M T q α β τ (2 * N) t) (p := freeProb G d M T q α β τ n t)
    (fun y _ ↦ by
      have h1 : curveProb G d M T q α β τ (2 * N) t = radiusProb G ends (dist τ)
          (odds q (α * Real.exp t) (β * Real.exp (-t)) τ) (2 * N) y :=
        radiusProb_eq (fun _ _ _ ↦ rfl) _ _ _ _
      rw [h1, radiusProb, ← odds_eq_expOdds]
      have h2 := odds_pos (d := d) (M := M) (T := T) hq (mul_pos hα (Real.exp_pos t))
        (mul_pos hβ (Real.exp_pos (-t))) hτr
      refine mean_mono (clusterWeight_pos h2 _) fun O ↦ ?_
      split_ifs with h3 h4
      exacts [le_rfl, (h4 (Reach.mono_start (far_anti y (by omega)) h3)).elim, zero_le_one, le_rfl])
    (fun y _ ↦ by rw [← odds_eq_expOdds, freeProb_eq])
  -- monotonicity
  have hmon1 : curveProb G d M T q α β τ (2 * N) t₁ ≤ curveProb G d M T q α β τ (2 * N) t := by
    have h1 := monotone_curveProb (G := G) (d := d) (M := M) (T := T) (m := m) hq hα hβ (2 * N)
      (by rw [hτc]; exact hL) ht1.le
    rwa [hτc] at h1
  have hmon2 := monotone_freeProb (G := G) (d := d) (M := M) (T := T) hq hα hβ hτr n ht2.le
  -- the numbers
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hYr : (r : ℝ) ^ (d + 1) * τ ≤ #Y := by exact_mod_cast hYc
  have hY0 : (0 : ℝ) < #Y := lt_of_lt_of_le (by positivity) hYr
  set Δ := mean (clusterWeight G ends (expOdds w t) B) (fun O ↦ (#O : ℝ)) -
    mean (clusterWeight G ends (expOdds w t) ∅) fun O ↦ (#O : ℝ) with hΔ
  set A := (1 + b) * (4 * N + 1) ^ (d + 1) / N * Real.log Q / (t₂ - t₁) with hA
  have hA0 : 0 ≤ A := by positivity
  have hrN : (N : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : N ≤ 2 * r)
  have h5 : (4 * N + 1 : ℝ) ^ (d + 1) ≤ 10 ^ (d + 1) * (r : ℝ) ^ (d + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    linarith
  have h6 : (k : ℝ) * A ≤
      #Y * (freeConst d Q n b / (N * (t₂ - t₁))) := by
    have h7 : (k : ℝ) * A ≤ ((r : ℝ) ^ (d + 1) * τ) *
        ((2 * n + 3) ^ (d + 1) * (1 + b) * 10 ^ (d + 1) * Real.log Q / (N * (t₂ - t₁))) := by
      rw [hk, hA]
      push_cast
      calc _ = (4 * N + 1 : ℝ) ^ (d + 1) * ((2 * n + 3) ^ (d + 1) * τ * (1 + b) * Real.log Q /
            (N * (t₂ - t₁))) := by field_simp
        _ ≤ 10 ^ (d + 1) * (r : ℝ) ^ (d + 1) * ((2 * n + 3) ^ (d + 1) * τ * (1 + b) * Real.log Q /
            (N * (t₂ - t₁))) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by ring
    refine h7.trans (mul_le_mul hYr ?_ (by positivity) hY0.le)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [freeConst]
    have : 0 ≤ (2 * n + 3 : ℝ) ^ (d + 1) * (1 + b) * 10 ^ (d + 1) * Real.log Q := by positivity
    linarith
  have h8 : (#Y : ℝ) * curveProb G d M T q α β τ (2 * N) t ≤
      #Y * (freeProb G d M T q α β τ n t + freeConst d Q n b / (N * (t₂ - t₁))) := by
    rw [mul_add]
    exact hmain.trans (add_le_add_right ((mul_le_mul_of_nonneg_left hdiff'
      (Nat.cast_nonneg k)).trans h6) _)
  have h9 := le_of_mul_le_mul_left h8 hY0
  linarith

/-- **Decay without a wired boundary is sufficient.** At `t₂`, for every `ε > 0` let there be a
distance `n` such that for infinitely many `m` there are arbitrarily large tori on which `0` is
joined to the distance `n` with a probability of at most `ε`. Then the connections decay
exponentially at every `t < t₂`, uniformly in infinitely many `m`, with a wired boundary. -/
theorem decays_of_freeProb (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {t t₂ : ℝ} (ht : t < t₂)
    (H : ∀ ε > 0, ∃ n, 1 ≤ n ∧ ∀ R : ℕ, ∃ᶠ m : ℕ in atTop, ∃ (M T : ℕ) (_ : NeZero M)
      (_ : NeZero T), IsLarge M T ((m : ℝ) + 1) R ∧ freeProb G d M T q α β (m + 1) n t₂ ≤ ε) :
    Decays G d q α β t := by
  by_contra hnot
  set t₁ := (t + t₂) / 2 with ht₁
  have h1 : t < t₁ := by rw [ht₁]; linarith
  have h2 : t₁ < t₂ := by rw [ht₁]; linarith
  set κ := curveConst d q α β t₁ / 3 * (t₁ - t) with hκ
  have hκ0 : 0 < κ := mul_pos (div_pos (curveConst_pos hq hβ t₁) three_pos) (sub_pos.2 h1)
  obtain ⟨n, hn, H⟩ := H (κ / 3) (by positivity)
  set C := freeConst d (Nat.card G) n (Nat.card G * (β * Real.exp (-t₁)) / q) / (t₂ - t₁) with hC
  -- a distance of the wired boundary with a small error
  have hlim : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨N, hN1, hN2⟩ := ((hlim.eventually (gt_mem_nhds (show 0 < κ / 3 by positivity))).and
    (eventually_ge_atTop (2 * n))).exists
  obtain ⟨m, ⟨M, T, _, _, hL, hfree⟩, hlong⟩ := ((H (2 * (2 * N))).and_eventually
    (exists_longRange_of_not_decays hq hα hβ h1 hnot (2 * N))).exists
  have h3 := hlong M T hL
  have h4 := curveProb_le_freeProb (d := d) (M := M) (T := T) (m := m) (G := G) hq hα hβ hn hN2
    hL h2
  have h5 : freeConst d (Nat.card G) n (Nat.card G * (β * Real.exp (-t₁)) / q) /
      (N * (t₂ - t₁)) = C / N := by rw [hC, div_div, mul_comm (t₂ - t₁)]
  rw [h5] at h4
  linarith

end Free

end LGT.SpaceTime

end
