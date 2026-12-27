/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SlitLocal
import LGTLean.Net.TimeTwist
import LGTLean.Net.WindingClusters
import LGTLean.Net.FreeBadChains

/-!
# Comparing simultaneous twists in space and time

On a torus of slabs, short open clusters allow every twist, whereas short chains
of bad cells exclude every nontrivial twist. Thus any two nontrivial twists have
the same compatibility indicator except where *both* kinds of chains are long.
-/

open Filter Finset LGT.HomogeneousClusters LGT.Clusters LGT.BadChains LGT.DecisionTree
open scoped Matrix.Norms.Operator Topology

noncomputable section

namespace LGT.SpaceTime

variable {d M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]

/-- Short clusters lift in time as well as in space. -/
theorem slitSpins_nonempty_of_short (γ : Fin d → K) (k : K)
    {O : Finset (Bond d M (M * r))} {n : ℕ} (hM : 2 * n < M)
    (hx : ∀ x, ¬ Reach ends O (far (dist r) x n) x) :
    (slitSpins γ (fun _ ↦ k) O).Nonempty := by
  classical
  obtain ⟨g, hg, -⟩ := exists_isTwisted γ hM hx
  obtain ⟨c, hc, hc'⟩ := exists_cluster_base O
  let a := fun v : Vertex d M (M * r) ↦ ((c v).2.val : ℤ) + (v - c v).2.valMinAbs
  have ha : ∀ v, ((a v : ℤ) : ZMod (M * r)) = v.2 := fun v ↦ by
    simp only [a]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact add_sub_cancel ((c v).2) v.2
  have ht : 2 * (n * r) < M * r := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hM (NeZero.pos _)
  have hlen : ∀ v, (v - c v).2.valMinAbs.natAbs < n * r := fun v ↦ by
    have h1 : v ∉ far (dist r) (c v) n := fun h1 ↦
      hx (c v) (reach_symm (hc v) (.start h1))
    rw [mem_far, dist_comm, dist, len, not_le] at h1
    have h2 := (le_max_right _ _).trans_lt h1
    exact_mod_cast (div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos r) : (0 : ℝ) < r)).mp h2
  refine ⟨fun v ↦ g v * (k ^ (a v / (M * r : ℕ)))⁻¹,
    mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rintro ⟨v, o⟩ he
  have h1 : c (v + step o) = c v := (hc' _ _ (.step (.start (mem_singleton_self v)) he
    (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr rfl)))).symm
  have h2 := hg _ he
  cases o with
  | none =>
    have h3 : a (v + step none) = a v + 1 := by
      have h4 : (v + step none - c v).2 = (v - c v).2 + 1 := by
        simp only [Prod.snd_sub, Prod.snd_add, step]
        ring
      simp only [a, h1, h4, valMinAbs_add_one ht (hlen v), add_assoc]
    simp only [twist, mul_one] at h2
    simp only [IsSlit, true_and, twist, mul_one, h3, ediv_add_one, ha, h2]
    split <;> simp [zpow_add, mul_comm, mul_left_comm]
  | some i =>
    have h3 : a (v + step (some i)) = a v := by
      simp only [a, h1]
      simp [step]
    simp only [IsSlit, Option.some_ne_none, false_and, ite_false, h3]
    rw [mul_right_comm, h2]

/-- A spatial twist forces a bad chain in a slab even in the presence of a time twist. -/
theorem exists_bad_chain_of_spatial {γ : Fin d → K} {i j : Fin d} (hij : i ≠ j) (hγ : γ i ≠ 1)
    {O : Finset (Bond d M (M * r))} {t : (Fin d → ZMod M) → K}
    (hO : (slitSpins γ t O).Nonempty) :
    ∃ x y : Vertex d M M, M / 2 ≤ cellDist x y ∧ BadReach (IsBadCell r) CellAdj O {x} y := by
  classical
  obtain ⟨g, hg⟩ := hO
  let f := fun p ↦ g (p, slabTime r 0 0)
  have hf : ∀ p k, ¬IsBadCell r (p, 0) O → ¬IsBadCell r (p + Pi.single k 1, 0) O →
      f p * spaceTwist γ (p, k) = f (p + Pi.single k 1) := by
    intro p k h1 h2
    have h1' : IsOpenCell r (p, 0) O := not_not.1 h1
    have h2' : IsOpenCell r (p + Pi.single k 1, 0) O := not_not.1 h2
    obtain ⟨l, hl, h3⟩ := (h1'.2 k).1
    have h4 := (mem_filter.1 hg).2 _ h3
    have h5 := slit_column_eq hg _ h1' l hl
    have h6 := slit_column_eq hg _ h2' l hl
    dsimp only [f] at h5 h6 ⊢
    rw [← h5, ← h6]
    simpa [IsSlit, twist, step] using h4
  obtain ⟨x, y, hdist, h⟩ := exists_layer_chain_of_spins hij hγ hf
  exact ⟨x, y, hdist, h.mono (fun _ hz ↦ hz.2)⟩


/-- Every compatible nontrivial spacetime twist forces a long bad chain. -/
theorem exists_farBad_of_slitSpins {γ : Fin 2 → K} {k : K} (h : γ ≠ 1 ∨ k ≠ 1)
    {O : Finset (Bond 2 M (M * r))} {m : ℕ} (hm : m ≤ M / 2)
    (hs : (slitSpins γ (fun _ ↦ k) O).Nonempty) :
    ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O := by
  classical
  have hh : ∃ x y : Vertex 2 M M, M / 2 ≤ cellDist x y ∧
      BadReach (IsBadCell r) CellAdj O {x} y := by
    by_cases hγ : γ = 1
    · subst γ
      exact exists_time_chain (by decide : 1 ≤ 2) (h.resolve_left (not_not.mpr rfl)) hs
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hγ
      obtain ⟨j, hj⟩ := exists_ne i
      exact exists_bad_chain_of_spatial hj.symm hi hs
  obtain ⟨x, y, hd, hc⟩ := hh
  have H := isSystem_cells 2 M M r
  exact ⟨x, farBad_of_chain H.dist_self H.dist_triangle H.dist_adj hc (hm.trans hd)⟩

/-- Nontrivial twists are compatible precisely in the short-open-cluster phase,
outside the mixed event. -/
theorem slitSpins_iff_of_not_mixed {γ : Fin 2 → K} {k : K} (h : γ ≠ 1 ∨ k ≠ 1)
    {O : Finset (Bond 2 M (M * r))} {n m : ℕ} (hn : 2 * n < M) (hm : m ≤ M / 2)
    (hO : ¬((∃ y, Reach ends O (far (dist r) y n) y) ∧
      ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O)) :
    (slitSpins γ (fun _ ↦ k) O).Nonempty ↔ ∀ y, ¬ Reach ends O (far (dist r) y n) y := by
  classical
  refine ⟨fun hs y hy ↦ hO ⟨⟨y, hy⟩, ?_⟩, slitSpins_nonempty_of_short _ _ hn⟩
  exact exists_farBad_of_slitSpins h hm hs

open PottsTrace

variable [DecidableEq K] {a b : ℝ}

/-- The trace with a spatial twist `γ` and a temporal twist `k` at inverse temperature `M`. -/
def twistedTrace (M : ℕ) [NeZero M] (γ : Fin d → K) (k : K) (a b : ℝ) : ℝ :=
  (shiftOperator (fun _ ↦ 1) (fun _ ↦ k) * NormedSpace.exp
    ((M : ℝ) • pottsMatrix (M := M) γ a b)).trace

/-- The probability of compatibility tends to the twisted-to-untwisted trace ratio. -/
theorem tendsto_prob_twist (γ : Fin d → K) (k : K) (hb : 0 < b) (a : ℝ) :
    Tendsto (fun m : ℕ ↦ prob (M := M) (T := M * (m + 1)) K (Fintype.card K) a b
      ((m : ℝ) + 1) (fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty)) atTop
      (𝓝 (twistedTrace M γ k a b /
        (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) a b)).trace)) := by
  refine ((tendsto_slitSum (M := M) γ a b (fun _ ↦ k) M).div
    (tendsto_trace_one (M := M) (1 : Fin d → K) a b M)
    (trace_exp_pottsMatrix_pos _ _ _ _).ne').congr fun m ↦ ?_
  exact slitSum_one_div _ _ hb (by positivity)

omit [DecidableEq K] in
/-- The probability discrepancy at a fixed mesh. -/
theorem abs_prob_twist_sub_le {γ γ' : Fin 2 → K} {k k' : K} (h : γ ≠ 1 ∨ k ≠ 1)
    (h' : γ' ≠ 1 ∨ k' ≠ 1) (ha : 0 < a) (hb : 0 < b)
    {n m : ℕ} (hn : 2 * n < M) (hm : m ≤ M / 2) (r : ℕ) [NeZero r] :
    |prob (M := M) (T := M * r) K (Fintype.card K) a b r
      (fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty) -
     prob (M := M) (T := M * r) K (Fintype.card K) a b r
      (fun O ↦ (slitSpins γ' (fun _ ↦ k') O).Nonempty)| ≤
     prob (d := 2) (M := M) (T := M * r) K (Fintype.card K) a b r (fun O ↦
       (∃ y, Reach ends O (far (dist r) y n) y) ∧
       ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O) := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [prob]
  refine abs_mean_sub_mean_le (clusterWeight_pos
    (odds_pos (by positivity) ha hb (by positivity)) ∅)
    (fun O ↦ by split <;> simp) (fun O ↦ by split <;> simp) _ fun O hO ↦ ?_
  have hi := (slitSpins_iff_of_not_mixed h hn hm hO).trans
    (slitSpins_iff_of_not_mixed h' hn hm hO).symm
  split_ifs with h1 h2 h2
  exacts [rfl, (h2 (hi.mp h1)).elim, (h1 (hi.mpr h2)).elim, rfl]

/-- **Every two nontrivial twists agree up to the mixed-event probability times
the untwisted trace.** The event need only be controlled at the coupling in question. -/
theorem abs_twistedTrace_sub_le {γ γ' : Fin 2 → K} {k k' : K} (h : γ ≠ 1 ∨ k ≠ 1)
    (h' : γ' ≠ 1 ∨ k' ≠ 1) (ha : 0 < a) (hb : 0 < b)
    {n m : ℕ} (hn : 2 * n < M) (hm : m ≤ M / 2) {ε : ℝ}
    (hε : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], prob (d := 2) (M := M) (T := M * r)
      K (Fintype.card K) a b r (fun O ↦
        (∃ y, Reach ends O (far (dist r) y n) y) ∧
        ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O) ≤ ε) :
    |twistedTrace M γ k a b - twistedTrace M γ' k' a b| ≤ ε *
      (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin 2 → K) a b)).trace := by
  classical
  have hpos := trace_exp_pottsMatrix_pos (M := M) (1 : Fin 2 → K) a b M
  rw [← div_le_iff₀ hpos, ← abs_of_pos hpos, ← abs_div, sub_div]
  refine le_of_tendsto ((tendsto_prob_twist γ k hb a).sub
    (tendsto_prob_twist γ' k' hb a)).abs ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hε] with l hl
  have hl' := @hl (inferInstance : NeZero (l + 1))
  have hcmp := (abs_prob_twist_sub_le h h' ha hb hn hm (l + 1)).trans hl'
  simpa only [Nat.cast_add, Nat.cast_one] using hcmp

end LGT.SpaceTime

end
