/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SeparatedBadCells
import LGTLean.Net.WiredCells

/-!
# Which points are joined hardly depends on the torus

The random clusters on tori in space and time, with slabs of `r` time steps. The event is that some
pairs of points near a vertex `x` are joined by the open bonds that are not in a set `A` of bonds in
time near `x`, and that some bonds of `A` are open (`LGT.SpaceTime.Pattern`). For a bond `e` in time
let `offProb` be the probability that the ends of `e` are joined by the open bonds without `e`
(`LGT.SpaceTime.offProb`).

* `LGT.SpaceTime.isFree_of_near`: if no cell with a distance of at most `ℓ + 1` from `x₀` is joined
  to the outside of a large box by bad cells, all cells with a distance of at most `ℓ` are free.
* `LGT.SpaceTime.mean_not_allFree_le`: the probability that one of these cells is not free is at
  most `(2 ℓ + 3)^{d+1} v`, if `v` is a bound for the probability of a bad chain to the distance
  `n - ℓ - 1` in a free box.
* `LGT.SpaceTime.mean_pattern_le`: **on two tori that are large compared with `n`, the probabilities
  of the event differ by at most `(2 ℓ + 3)^{d+1} v`**, for all numbers of time steps.
* `LGT.SpaceTime.offProb_le`: the case of `offProb`.

*Proof.* On both tori the probability is at most the one with a wired boundary, which is the same
for the two tori, since it belongs to a finite box; and it is at least this one minus the
probability of a bad chain (`LGT.SpaceTime.mean_pattern_wired_le`).

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains Relation

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HomogeneousClusters

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {S : E → Finset V} {B : Finset V}
  {U E₀ : Type*} [Fintype U] [Fintype E₀] [DecidableEq E₀] {S₀ : E₀ → Finset U} {φ : V → U}
  {ι : E₀ ↪ E} {G : Type*} [CommGroup G]

/-- Two vertices are joined with a wired set if and only if their images are joined. -/
theorem IsCollapse.forall_comp_iff (H : IsCollapse S B S₀ φ ι) (O : Finset E) (u w : V) :
    (∀ g ∈ comp (fun e ↦ constOn G (S e)) (constOn G B) O, g u = g w) ↔
      ∀ g ∈ comp (fun e ↦ constOn G (S₀ e)) (constOn G ∅) (restrictBonds ι O),
        g (φ u) = g (φ w) := by
  constructor
  · intro h g hg
    refine h (fun v ↦ g (φ v)) (mem_comp.2 ⟨fun u hu v hv ↦
      congrArg g ((H.eq_iff u v).2 (.inr ⟨hu, hv⟩)), fun e he u hu v hv ↦ ?_⟩)
    by_cases h : ∃ e₀, ι e₀ = e
    · obtain ⟨e₀, rfl⟩ := h
      exact (mem_comp.1 hg).2 e₀ (mem_restrictBonds.2 he) _ ((H.mem_iff _ _).2 ⟨u, hu, rfl⟩)
        _ ((H.mem_iff _ _).2 ⟨v, hv, rfl⟩)
    · push Not at h
      exact congrArg g ((H.eq_iff u v).2 (.inr ⟨H.inside e h hu, H.inside e h hv⟩))
  · intro h g hg
    obtain ⟨h1, h2⟩ := mem_comp.1 hg
    have h3 : ∀ v w, φ v = φ w → g v = g w := fun v w h ↦ by
      rcases (H.eq_iff v w).1 h with rfl | ⟨hv, hw⟩
      exacts [rfl, h1 v hv w hw]
    have h4 : ∀ v, g (Function.surjInv H.surj (φ v)) = g v := fun v ↦
      h3 _ _ (Function.surjInv_eq H.surj (φ v))
    have h5 := h (fun u ↦ g (Function.surjInv H.surj u)) (mem_comp.2
      ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he u hu v hv ↦ by
        obtain ⟨u', hu', rfl⟩ := (H.mem_iff e u).1 hu
        obtain ⟨v', hv', rfl⟩ := (H.mem_iff e v).1 hv
        beta_reduce
        rw [h4, h4]
        exact h2 _ (mem_restrictBonds.1 he) _ hu' _ hv'⟩)
    beta_reduce at h5
    rwa [h4, h4] at h5

end LGT.HomogeneousClusters

namespace LGT.SpaceTime

variable {d M N r : ℕ} [NeZero M] [NeZero N] [NeZero r] {n ℓ : ℕ} {x₀ : Vertex d M N}
  {G : Type*} [CommGroup G] [Finite G]

/-! ### Cells near `x₀` -/

/-- The cells at integer coordinates of at most `ℓ` are joined to `x₀` if there is no cell of `S`
near `x₀`. -/
theorem inner_toTorus {S : Set (Vertex d M N)} (hS : ∀ z, cellDist x₀ z ≤ ℓ → z ∉ S) :
    ∀ (m : ℕ) (z : Point d), (∑ i, (z.1 i).natAbs) + z.2.natAbs = m →
      (∀ i, (z.1 i).natAbs ≤ ℓ) → z.2.natAbs ≤ ℓ → Inner S x₀ (toTorus z + x₀) := by
  have hdist : ∀ z : Point d, (∀ i, (z.1 i).natAbs ≤ ℓ) → z.2.natAbs ≤ ℓ →
      toTorus z + x₀ ∉ S := fun z h1 h2 ↦ hS _ (by
    have h3 : ∀ (N : ℕ) [NeZero N] (a : ℤ) (b : ZMod N),
        (b - ((a : ZMod N) + b)).valMinAbs.natAbs ≤ a.natAbs := fun N _ a b ↦ by
      rw [sub_add_cancel_right, ZMod.natAbs_valMinAbs_neg]
      exact ZMod.natAbs_min_of_le_div_two N _ a (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
    exact cellDist_le_iff.2 ⟨fun i ↦ (h3 M _ _).trans (h1 i), (h3 N _ _).trans h2⟩)
  intro m
  induction m with
  | zero =>
    intro z hz _ _
    have h1 : z = 0 := by
      have h2 : ∑ i, (z.1 i).natAbs = 0 := by omega
      refine Prod.ext (funext fun i ↦ ?_) (by simpa using (by omega : z.2.natAbs = 0))
      simpa using (Finset.sum_eq_zero_iff.1 h2) i (mem_univ i)
    subst h1
    have h2 : (toTorus (0 : Point d) : Vertex d M N) = 0 :=
      Prod.ext (funext fun _ ↦ Int.cast_zero) Int.cast_zero
    rw [h2, zero_add]
    exact .refl
  | succ m ih =>
    intro z hz h1 h2
    -- a step towards zero
    obtain ⟨z', k, h3, h4, h5, h6⟩ : ∃ (z' : Point d) (k : Option (Fin d)),
        (z = z' + pointStep k ∨ z' = z + pointStep k) ∧
          (∑ i, (z'.1 i).natAbs) + z'.2.natAbs = m ∧ (∀ i, (z'.1 i).natAbs ≤ ℓ) ∧
            z'.2.natAbs ≤ ℓ := by
      by_cases ht : z.2 = 0
      · obtain ⟨i, hi⟩ : ∃ i, z.1 i ≠ 0 := by
          by_contra! h
          simp [h, ht] at hz
        have hsum : ∀ w : Fin d → ℤ, (∀ j ≠ i, w j = z.1 j) → (w i).natAbs + 1 = (z.1 i).natAbs →
            (∑ j, (w j).natAbs) + 1 = ∑ j, (z.1 j).natAbs := fun w hw hwi ↦ by
          rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
            sum_congr rfl fun j hj ↦ by rw [hw j (ne_of_mem_erase hj)]]
          omega
        have hne : ∀ (c : ℤ) j, j ≠ i → (Pi.single i c : Fin d → ℤ) j = 0 := fun c j hj ↦ by
          simp [hj]
        rcases lt_or_gt_of_ne hi with h | h
        · have hv : (z.1 i + 1).natAbs + 1 = (z.1 i).natAbs := by omega
          have h7 := hsum (z.1 + Pi.single i 1)
            (fun j hj ↦ by rw [Pi.add_apply, hne _ j hj, add_zero])
            (by rw [Pi.add_apply, Pi.single_eq_same]; exact hv)
          refine ⟨z + pointStep (some i), some i, .inr rfl, ?_, fun j ↦ ?_, ?_⟩
          · simp only [pointStep, Prod.fst_add, Prod.snd_add, add_zero]
            omega
          · simp only [pointStep, Prod.fst_add, Pi.add_apply]
            by_cases hj : j = i
            · subst hj
              have := h1 j
              rw [Pi.single_eq_same]
              omega
            · rw [hne _ j hj, add_zero]
              exact h1 j
          · simpa [pointStep] using h2
        · have hv : (z.1 i - 1).natAbs + 1 = (z.1 i).natAbs := by omega
          have h7 := hsum (z.1 - Pi.single i 1)
            (fun j hj ↦ by rw [Pi.sub_apply, hne _ j hj, sub_zero])
            (by rw [Pi.sub_apply, Pi.single_eq_same]; exact hv)
          refine ⟨z - pointStep (some i), some i, .inl (sub_add_cancel _ _).symm, ?_,
            fun j ↦ ?_, ?_⟩
          · simp only [pointStep, Prod.fst_sub, Prod.snd_sub, sub_zero]
            omega
          · simp only [pointStep, Prod.fst_sub, Pi.sub_apply]
            by_cases hj : j = i
            · subst hj
              have := h1 j
              rw [Pi.single_eq_same]
              omega
            · rw [hne _ j hj, sub_zero]
              exact h1 j
          · simpa [pointStep] using h2
      · rcases lt_or_gt_of_ne ht with h | h
        · refine ⟨z + pointStep none, none, .inr rfl, ?_, fun j ↦ ?_, ?_⟩
          · simp only [pointStep, Prod.fst_add, Prod.snd_add, add_zero]
            omega
          · simpa [pointStep] using h1 j
          · simp only [pointStep, Prod.snd_add]
            omega
        · refine ⟨z - pointStep none, none, .inl (sub_add_cancel _ _).symm, ?_, fun j ↦ ?_, ?_⟩
          · simp only [pointStep, Prod.fst_sub, Prod.snd_sub, sub_zero]
            omega
          · simpa [pointStep] using h1 j
          · simp only [pointStep, Prod.snd_sub]
            omega
    refine (ih z' h4 h5 h6).tail ⟨hdist z h1 h2, k, ?_⟩
    refine h3.imp (fun h ↦ ?_) fun h ↦ ?_ <;>
      rw [h, toTorus_add, toTorus_pointStep, add_right_comm]

/-- **Without bad cells near `x₀` that are joined to the outside, all cells near `x₀` are free.** -/
theorem isFree_of_near {S : Set (Vertex d M N)} (hS : ∀ z, cellDist x₀ z ≤ ℓ + 1 → z ∉ S)
    {z : Vertex d M N} (hz : cellDist x₀ z ≤ ℓ) : IsFree S x₀ z := by
  have H := isSystem_cells d M N 1
  constructor
  · obtain ⟨h1, h2⟩ := cellDist_le_iff.1 ((H.dist_symm z x₀).trans_le hz)
    have h3 := inner_toTorus (x₀ := x₀) (ℓ := ℓ) (fun w hw ↦ hS w (hw.trans (Nat.le_succ ℓ))) _
      (ofTorus (z - x₀)) rfl h1 h2
    rwa [toTorus_ofTorus, sub_add_cancel] at h3
  · rintro ⟨s, hs, hsz⟩
    refine hS s ?_ hs
    have h1 := H.dist_adj s z hsz
    have h2 := H.dist_triangle x₀ z s
    rw [H.dist_symm z s] at h2
    omega

/-! ### Cells that are not free -/

/-- **A cell that is joined to the outside begins a long bad chain.** -/
theorem exists_farBad_of_not_allFree (hn : ℓ + 1 ≤ n) {O : Finset (Bond d M (N * r))}
    (h : ¬AllFree n ℓ x₀ O) : ∃ s, cellDist s x₀ ≤ ℓ + 1 ∧
      FarBad (IsBadCell r) CellAdj cellDist s (n - (ℓ + 1)) O := by
  have H := isSystem_cells d M N r
  obtain ⟨s, hs1, hs⟩ : ∃ s, cellDist x₀ s ≤ ℓ + 1 ∧ s ∈ outCells n x₀ O := by
    by_contra! h'
    exact h fun z hz ↦ isFree_of_near h' hz
  refine ⟨s, (H.dist_symm s x₀).trans_le hs1, ?_⟩
  have key : ∀ x, x ∈ outCells n x₀ O → cellDist x₀ x ≤ n →
      ∃ y, n ≤ cellDist x₀ y ∧ BadReach (IsBadCell r) CellAdj O {y} x := fun x hx ↦ by
    change BadReach _ _ _ _ _ at hx
    induction hx with
    | start h _ => exact fun h' ↦ absurd h' (not_le.2 h)
    | @step x y _ ha hB ih =>
      intro hy
      by_cases hx : cellDist x₀ x ≤ n
      · obtain ⟨z, h1, h2⟩ := ih hx
        exact ⟨z, h1, .step h2 ha (hB hy)⟩
      · have h1 := H.dist_triangle x₀ y x
        have h2 := H.dist_adj x y ha
        rw [H.dist_symm x y] at h2
        exact ⟨y, by omega, .start rfl (hB hy)⟩
  have hs2 : cellDist x₀ s ≤ n := hs1.trans hn
  obtain ⟨y, h1, h2⟩ := key s hs hs2
  refine farBad_of_chain H.dist_self H.dist_triangle H.dist_adj (h2.symm H.adj_symm) ?_
  have h3 := H.dist_triangle x₀ s y
  omega

variable {a : Bond d M (N * r) → ℝ}

open scoped Classical in
/-- A local probability in the ordinary periodic law. A comparison in the
free box is sufficient, but the periodic estimate itself also works. -/
def TorusBadBound (G : Type*) [CommGroup G] [Finite G] (a : Bond d M (N * r) → ℝ)
    (n : ℕ) (v : ℝ) : Prop :=
  ∀ y : Vertex d M N, mean (clusterWeight G ends a ∅) (fun O ↦
    if FarBad (IsBadCell r) CellAdj cellDist y n O then 1 else 0) ≤ v

theorem torusBadBound_of_box (ha : ∀ e, 0 < a e) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Vertex d M N, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn G (ends e)) (constOn G ∅) a n y ≤ v) : TorusBadBound G a n v := by
  classical
  intro s
  have H := isSystem_cells d M N r
  have h3 := mean_all_farBad_le (K := fun e ↦ constOn G (ends e)) (D := constOn G ∅)
    H.bad_iff H.bad_anti ha (N := n) hv0 (Y := {s}) (fun y _ ↦ hv y)
    fun y hy z hz hyz ↦ (hyz ((mem_singleton.1 hy).trans (mem_singleton.1 hz).symm)).elim
  rw [card_singleton, pow_one] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1
  funext O
  simp only [mem_singleton, forall_eq]

open scoped Classical in
/-- **It is improbable that a cell near `x₀` is not free.** -/
theorem mean_not_allFree_le_of_torus (ha : ∀ e, 0 < a e) (hn : ℓ + 1 ≤ n)
    (x₀ : Vertex d M N) {v : ℝ}
    (hv0 : 0 ≤ v) (hv : TorusBadBound G a (n - (ℓ + 1)) v) :
    mean (clusterWeight G ends a ∅) (fun O ↦ if AllFree n ℓ x₀ O then 0 else 1) ≤
      (2 * ℓ + 3) ^ (d + 1) * v := by
  have h1 := mean_exists_le (clusterWeight_pos (G := G) (S := ends) ha ∅)
    (univ.filter fun s ↦ cellDist s x₀ ≤ ℓ + 1)
    (fun s O ↦ FarBad (IsBadCell r) CellAdj cellDist s (n - (ℓ + 1)) O)
    (Q := fun O ↦ ¬AllFree n ℓ x₀ O) fun O hO ↦ by
      obtain ⟨s, h1, h2⟩ := exists_farBad_of_not_allFree hn hO
      exact ⟨s, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
  have h2 : ∀ s ∈ univ.filter fun s : Vertex d M N ↦ cellDist s x₀ ≤ ℓ + 1,
      mean (clusterWeight G ends a ∅) (fun O ↦
        if FarBad (IsBadCell r) CellAdj cellDist s (n - (ℓ + 1)) O then 1 else 0) ≤ v :=
    fun s _ ↦ hv s
  refine le_trans (le_of_eq ?_) (h1.trans ((sum_le_card_nsmul _ _ v h2).trans ?_))
  · congr 1
    funext O
    split_ifs <;> simp_all
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    have h4 : 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 := by omega
    exact_mod_cast h4 ▸ card_cells_near_le x₀ (ℓ + 1)

open scoped Classical in
/-- **It is improbable that a cell near `x₀` is not free.** -/
theorem mean_not_allFree_le (ha : ∀ e, 0 < a e) (hn : ℓ + 1 ≤ n) (x₀ : Vertex d M N) {v : ℝ}
    (hv0 : 0 ≤ v) (hv : ∀ y : Vertex d M N, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn G (ends e)) (constOn G ∅) a (n - (ℓ + 1)) y ≤ v) :
    mean (clusterWeight G ends a ∅) (fun O ↦ if AllFree n ℓ x₀ O then 0 else 1) ≤
      (2 * ℓ + 3) ^ (d + 1) * v :=
  mean_not_allFree_le_of_torus ha hn x₀ hv0 (torusBadBound_of_box ha hv0 hv)

/-! ### The wired set -/

/-- The distance of vertices in cells. -/
theorem dist_lt_of_mem_column {x₀ z : Vertex d M N} (hz : cellDist x₀ z ≤ n) {i : ℕ} (hi : i < r)
    {b : Vertex d M (N * r)} (hb : b ∈ cellColumn r z) :
    dist (r : ℝ) (x₀.1, slabTime r x₀.2 i) b < n + 2 := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := cellDist_le_iff.1 hz
  refine max_lt ?_ ?_
  · have h3 : (univ.sup fun k ↦ (x₀.1 k - z.1 k).valMinAbs.natAbs) ≤ n :=
      Finset.sup_le fun k _ ↦ h1 k
    have h4 : ((univ.sup fun k ↦ (x₀.1 k - z.1 k).valMinAbs.natAbs : ℕ) : ℝ) ≤ n :=
      Nat.cast_le.2 h3
    exact lt_of_le_of_lt h4 (by linarith)
  · rw [div_lt_iff₀ hr]
    set c := (x₀.2 - z.2).valMinAbs with hc
    -- the difference as an integer
    have h3 : ((x₀.1, slabTime r x₀.2 i) - (z.1, slabTime r z.2 j) : Vertex d M (N * r)).2 =
        ((c * r + i - j : ℤ) : ZMod (N * r)) := by
      have h4 : ((x₀.2.val - z.2.val - c : ℤ) : ZMod N) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc, ZMod.coe_valMinAbs, sub_self]
      obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
      change slabTime r x₀.2 i - slabTime r z.2 j = _
      rw [slabTime, slabTime, ← sub_eq_zero]
      have h5 : (((x₀.2.val * r + i : ℕ) : ZMod (N * r)) - ((z.2.val * r + j : ℕ) : ZMod (N * r)) -
          ((c * r + i - j : ℤ) : ZMod (N * r))) =
            (((x₀.2.val - z.2.val - c) * r : ℤ) : ZMod (N * r)) := by
        push_cast
        ring
      rw [h5, hl, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨l, by push_cast; ring⟩
    rw [h3]
    have h4 := ZMod.natAbs_min_of_le_div_two (N * r) _ (c * r + i - j)
      (ZMod.coe_valMinAbs ((c * r + i - j : ℤ) : ZMod (N * r))) (ZMod.natAbs_valMinAbs_le _)
    have h5 : (c * r + i - j : ℤ).natAbs ≤ n * r + r := by
      have h6 : (c * r : ℤ).natAbs ≤ n * r := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right _ h2
      omega
    have h6 : ((((c * r + i - j : ℤ) : ZMod (N * r)).valMinAbs.natAbs : ℕ) : ℝ) ≤ n * r + r := by
      exact_mod_cast h4.trans h5
    linarith

/-! ### Two tori -/

open scoped Classical in
/-- The bonds in time at some points near `x`. -/
def placeBonds {T : ℕ} (x : Vertex d M T) (A : Finset (Point d)) : Finset (Bond d M T) :=
  A.image fun z ↦ (toTorus z + x, none)

open scoped Classical in
/-- Pairs of vertices near `x`. -/
def placePairs {T : ℕ} (x : Vertex d M T) (P : Finset (Point d × Point d)) :
    Finset (Vertex d M T × Vertex d M T) :=
  P.image fun p ↦ (toTorus p.1 + x, toTorus p.2 + x)

open scoped Classical in
/-- The number with a wired boundary is that of a finite box. -/
theorem mean_wired_eq_box {T : ℕ} [NeZero T] {q α β τ : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) {k : ℕ} [Fintype (BoxVertex d τ k)] [Fintype (BoxBond d τ k)]
    (hL : IsLarge M T τ k) (x : Vertex d M T) {A Q : Finset (Point d)}
    {P : Finset (Point d × Point d)} (hA : ∀ z ∈ A, IsNear τ k z) (hQ : ∀ z ∈ Q, pointLen τ z < k)
    (hP : ∀ p ∈ P, IsNear τ k p.1 ∧ IsNear τ k p.2) :
    mean (clusterWeight G ends (odds q α β τ) (far (dist τ) x k)) (fun O ↦
      if Pattern G (far (dist τ) x k) (placeBonds x A) (placeBonds x Q) (placePairs x P) O
        then 1 else 0) =
      mean (clusterWeight G (boxEnds τ k)
        (fun e : BoxBond d τ k ↦ if e.val.2 = none then q * τ / β else α / τ) ∅) fun O ↦
          if (∀ p ∈ P, ∀ g ∈ comp (fun e ↦ constOn G (boxEnds τ k e)) (constOn G ∅)
            (O \ univ.filter fun e ↦ e.val.2 = none ∧ e.val.1 ∈ A),
              g (collapse τ k p.1) = g (collapse τ k p.2)) ∧
            ∀ e : BoxBond d τ k, e.val.2 = none → e.val.1 ∈ Q → e ∈ O then 1 else 0 := by
  have H := isCollapse_box hτ hL x
  have hinj : ∀ z z' : Point d, IsNear τ k z → IsNear τ k z' →
      (toTorus z + x : Vertex d M T) = toTorus z' + x → z = z' := fun z z' h h' he ↦ by
    have h1 := congrArg ofTorus (add_right_cancel he)
    rwa [ofTorus_toTorus hL h, ofTorus_toTorus hL h'] at h1
  refine Eq.trans ?_ (H.mean_eq (G := G) (a := odds q α β τ) (odds_pos hq hα hβ hτ) _)
  congr 1
  funext O
  refine if_congr ?_ rfl rfl
  have h4 : restrictBonds (boxEmb hτ hL x) (O \ placeBonds x A) =
      restrictBonds (boxEmb hτ hL x) O \ univ.filter fun e ↦ e.val.2 = none ∧ e.val.1 ∈ A := by
    ext e
    simp only [mem_restrictBonds, mem_sdiff, mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ ↦ not_congr ?_
    rw [placeBonds, mem_image]
    constructor
    · rintro ⟨z, hz, h⟩
      have h1 : z = e.val.1 := hinj _ _ (hA z hz) (isNear_boxBond hτ e) (congrArg Prod.fst h)
      exact ⟨(congrArg (fun e : Bond d M T ↦ e.2) h).symm, h1 ▸ hz⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, Prod.ext rfl h1.symm⟩
  refine and_congr ?_ ?_
  · simp only [placePairs, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun p hp ↦ ?_
    rw [JoinedOff, H.forall_comp_iff, boxMap_add hL x (hP p hp).1, boxMap_add hL x (hP p hp).2, h4]
  · constructor
    · intro h e h1 h2
      exact mem_restrictBonds.2 (h (mem_image.2 ⟨_, h2, Prod.ext rfl h1.symm⟩))
    · intro h e he
      obtain ⟨z, hz, rfl⟩ := mem_image.1 he
      exact mem_restrictBonds.1 (h ⟨(z, none), .inl (hQ z hz)⟩ rfl hz)

/-- A torus with many cells is large. -/
theorem isLarge_cells {M N : ℕ} (hM : 2 * n + 7 ≤ M) (hN : 2 * n + 7 ≤ N) :
    IsLarge M (N * r) r (n + 2 : ℕ) := by
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (NeZero.pos r)
  have h3 : (2 * n + 7 : ℝ) ≤ M := by exact_mod_cast hM
  have h4 : (2 * n + 7 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨by push_cast; linarith, ?_⟩
  push_cast
  nlinarith

open scoped Classical in
/-- **Which points are joined hardly depends on the torus.** See the module docstring. -/
theorem mean_pattern_le_of_torus {M' N' : ℕ} [NeZero M'] [NeZero N'] {q α β : ℝ}
    (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hd : 1 ≤ d) (hn : ℓ + 1 ≤ n) (hM : 2 * n + 7 ≤ M) (hN : 2 * n + 7 ≤ N)
    (hM' : 2 * n + 7 ≤ M') (hN' : 2 * n + 7 ≤ N') {v : ℝ} (hv0 : 0 ≤ v)
    (hv : TorusBadBound G (odds q α β r : Bond d M (N * r) → ℝ) (n - (ℓ + 1)) v)
    {A Q : Finset (Point d)} {P : Finset (Point d × Point d)} (hQ : Q ⊆ A)
    (hA : ∀ z ∈ A, pointLen (r : ℝ) z < (n + 2 : ℕ))
    (hP : ∀ p ∈ P, IsNear (r : ℝ) (n + 2 : ℕ) p.1 ∧ IsNear (r : ℝ) (n + 2 : ℕ) p.2)
    {x : Vertex d M (N * r)} {i : ℕ} (hi : i < r) (hx : x = (x₀.1, slabTime r x₀.2 i))
    (hAc : ∀ z ∈ A, ∃ c, cellDist x₀ c ≤ ℓ ∧ ((toTorus z + x, none) : Bond d M (N * r)) ∈
      cellBlock r c)
    (hPc : ∀ p ∈ P, (∃ c, cellDist x₀ c ≤ ℓ ∧ toTorus p.1 + x ∈ cellColumn r c) ∧
      ∃ c, cellDist x₀ c ≤ ℓ ∧ toTorus p.2 + x ∈ cellColumn r c) (x' : Vertex d M' (N' * r)) :
    mean (clusterWeight G ends (odds q α β r) ∅) (fun O ↦
      if Pattern G ∅ (placeBonds x' A) (placeBonds x' Q) (placePairs x' P) O then 1 else 0) ≤
      mean (clusterWeight G ends (odds q α β r) ∅) (fun O ↦
        if Pattern G ∅ (placeBonds x A) (placeBonds x Q) (placePairs x P) O then 1 else 0) +
          (2 * ℓ + 3) ^ (d + 1) * v := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hL := isLarge_cells (r := r) hM hN
  have hL' := isLarge_cells (r := r) hM' hN'
  have := finite_boxPoint (d := d) hr (n + 2 : ℕ)
  have := finite_boxBond (d := d) hr (n + 2 : ℕ)
  let _ : Fintype (BoxVertex d (r : ℝ) (n + 2 : ℕ)) := Fintype.ofFinite _
  let _ : Fintype (BoxBond d (r : ℝ) (n + 2 : ℕ)) := Fintype.ofFinite _
  have hA' : ∀ z ∈ A, IsNear (r : ℝ) (n + 2 : ℕ) z := fun z hz ↦ isNear_of_lt hr (hA z hz)
  have hQ' : ∀ z ∈ Q, pointLen (r : ℝ) z < (n + 2 : ℕ) := fun z hz ↦ hA z (hQ hz)
  -- the second torus
  refine ((mean_le_mean (odds_pos hq hα hβ hr) (empty_subset (far (dist (r : ℝ)) x' (n + 2)))
    (fun O ↦ by split_ifs <;> norm_num) (monotone_pattern _ _ _ _)).trans (mean_mono
      (clusterWeight_pos (odds_pos hq hα hβ hr) _) (f' := fun O ↦ if Pattern G
        (far (dist (r : ℝ)) x' (n + 2)) (placeBonds x' A) (placeBonds x' Q) (placePairs x' P) O
          then 1 else 0) fun O ↦ ?_)).trans ?_
  · split_ifs with h2 h3
    exacts [le_rfl, (h3 (h2.mono (empty_subset _) subset_rfl)).elim, zero_le_one, le_rfl]
  rw [mean_wired_eq_box hq hα hβ hr hL' x' hA' hQ' hP,
    ← mean_wired_eq_box hq hα hβ hr hL x hA' hQ' hP]
  -- the first torus
  refine (mean_pattern_wired_le (G := G) (a := odds q α β r) (x₀ := x₀) (ℓ := ℓ)
    (odds_pos hq hα hβ hr) hd (by omega) (by omega) (n := n)
    (B := far (dist (r : ℝ)) x (n + 2)) (fun b hb z hz hbz ↦ ?_) (fun e he ↦ ?_)
      (image_subset_image hQ) fun p hp ↦ ?_).trans
        (add_le_add_right (mean_not_allFree_le_of_torus (odds_pos hq hα hβ hr) hn _ hv0 hv) _)
  · have h3 := dist_lt_of_mem_column hz hi hbz
    have h4 := mem_far.1 hb
    rw [hx] at h4
    push_cast at h4
    exact absurd h4 (not_le.2 h3)
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 he
    exact hAc z hz
  · obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    exact hPc p hp'

open scoped Classical in
theorem mean_pattern_le {M' N' : ℕ} [NeZero M'] [NeZero N'] {q α β : ℝ} (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hd : 1 ≤ d) (hn : ℓ + 1 ≤ n) (hM : 2 * n + 7 ≤ M) (hN : 2 * n + 7 ≤ N)
    (hM' : 2 * n + 7 ≤ M') (hN' : 2 * n + 7 ≤ N') {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Vertex d M N, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds q α β r) (n - (ℓ + 1)) y ≤ v)
    {A Q : Finset (Point d)} {P : Finset (Point d × Point d)} (hQ : Q ⊆ A)
    (hA : ∀ z ∈ A, pointLen (r : ℝ) z < (n + 2 : ℕ))
    (hP : ∀ p ∈ P, IsNear (r : ℝ) (n + 2 : ℕ) p.1 ∧ IsNear (r : ℝ) (n + 2 : ℕ) p.2)
    {x : Vertex d M (N * r)} {i : ℕ} (hi : i < r) (hx : x = (x₀.1, slabTime r x₀.2 i))
    (hAc : ∀ z ∈ A, ∃ c, cellDist x₀ c ≤ ℓ ∧ ((toTorus z + x, none) : Bond d M (N * r)) ∈
      cellBlock r c)
    (hPc : ∀ p ∈ P, (∃ c, cellDist x₀ c ≤ ℓ ∧ toTorus p.1 + x ∈ cellColumn r c) ∧
      ∃ c, cellDist x₀ c ≤ ℓ ∧ toTorus p.2 + x ∈ cellColumn r c) (x' : Vertex d M' (N' * r)) :
    mean (clusterWeight G ends (odds q α β r) ∅) (fun O ↦
      if Pattern G ∅ (placeBonds x' A) (placeBonds x' Q) (placePairs x' P) O then 1 else 0) ≤
      mean (clusterWeight G ends (odds q α β r) ∅) (fun O ↦
        if Pattern G ∅ (placeBonds x A) (placeBonds x Q) (placePairs x P) O then 1 else 0) +
          (2 * ℓ + 3) ^ (d + 1) * v :=
  mean_pattern_le_of_torus hq hα hβ hd hn hM hN hM' hN' hv0
    (torusBadBound_of_box (odds_pos hq hα hβ (Nat.cast_pos.mpr (NeZero.pos _))) hv0 hv)
    hQ hA hP hi hx hAc hPc x'

open scoped Classical in
/-- **The ends of the bond in time at `x` are joined by the open bonds without it.** -/
def offProb (G : Type*) [CommGroup G] [Finite G] (d M T : ℕ) [NeZero M] [NeZero T] (q α β τ : ℝ)
    (x : Vertex d M T) : ℝ :=
  mean (clusterWeight G ends (odds q α β τ) ∅) fun O ↦
    if JoinedOff G ∅ {(x, none)} x (x + step none) O then 1 else 0

open scoped Classical in
theorem offProb_eq_pattern {T : ℕ} [NeZero T] (q α β τ : ℝ) (x : Vertex d M T) :
    offProb G d M T q α β τ x = mean (clusterWeight G ends (odds q α β τ) ∅) fun O ↦
      if Pattern G ∅ (placeBonds x {0}) (placeBonds x ∅) (placePairs x {(0, pointStep none)}) O
        then 1 else 0 := by
  have h1 : (toTorus (0 : Point d) : Vertex d M T) = 0 :=
    Prod.ext (funext fun _ ↦ Int.cast_zero) Int.cast_zero
  rw [offProb]
  congr 1
  funext O
  refine if_congr ?_ rfl rfl
  simp only [Pattern, placeBonds, placePairs, image_singleton, image_empty, mem_singleton,
    forall_eq, h1, zero_add, toTorus_pointStep, empty_subset, and_true]
  rw [add_comm x]

/-- **The joining of neighbours in time hardly depends on the torus.** See the module docstring. -/
theorem offProb_le_of_torus {M' N' : ℕ} [NeZero M'] [NeZero N'] {q α β : ℝ}
    (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hd : 1 ≤ d) (hn : 1 ≤ n) (hM : 2 * n + 7 ≤ M) (hN : 2 * n + 7 ≤ N)
    (hM' : 2 * n + 7 ≤ M') (hN' : 2 * n + 7 ≤ N') {v : ℝ} (hv0 : 0 ≤ v)
    (hv : TorusBadBound G (odds q α β r : Bond d M (N * r) → ℝ) (n - 1) v)
    (x : Vertex d M (N * r)) (x' : Vertex d M' (N' * r)) :
    offProb G d M' (N' * r) q α β r x' ≤ offProb G d M (N * r) q α β r x + 3 ^ (d + 1) * v := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  obtain ⟨m, i, hi, hx⟩ := exists_slabTime x.2
  have h0 : pointLen (r : ℝ) (0 : Point d) < (n + 2 : ℕ) := by
    have h1 : pointLen (r : ℝ) (0 : Point d) ≤ 0 := max_le (by simp) (by simp)
    exact h1.trans_lt (Nat.cast_pos.2 (by omega))
  have h1 : (toTorus (0 : Point d) : Vertex d M (N * r)) = 0 :=
    Prod.ext (funext fun _ ↦ Int.cast_zero) Int.cast_zero
  have hself : cellDist ((x.1, m) : Vertex d M N) (x.1, m) ≤ 0 :=
    ((isSystem_cells d M N r).dist_self _).le
  have hx' : x = (x.1, slabTime r m i) := Prod.ext rfl hx
  rw [offProb_eq_pattern, offProb_eq_pattern]
  have h2 := mean_pattern_le_of_torus (G := G) (ℓ := 0) (x₀ := ((x.1, m) : Vertex d M N))
    (A := {0}) (Q := ∅)
    (P := {(0, pointStep none)}) hq hα hβ hd (by omega) hM hN hM' hN' hv0 (by simpa using hv)
    (empty_subset _) (fun z hz ↦ by rwa [mem_singleton.1 hz])
    (fun p hp ↦ by
      rw [mem_singleton.1 hp]
      refine ⟨isNear_of_lt hr h0, ?_⟩
      have h3 := isNear_add_step (o := none) hr h0
      rwa [zero_add] at h3) hi hx'
    (fun z hz ↦ ⟨_, hself, by
      rw [mem_singleton.1 hz, h1, zero_add, hx']
      exact (time_mem_cellBlock_iff (z := ((x.1, m) : Vertex d M N)) hi).2 rfl⟩)
    (fun p hp ↦ by
      rw [mem_singleton.1 hp]
      refine ⟨⟨_, hself, ?_⟩, _, hself, ?_⟩
      · rw [h1, zero_add, hx']
        exact ⟨i, hi.le, rfl⟩
      · rw [toTorus_pointStep, add_comm, hx']
        exact (ends_mem_column (z := ((x.1, m) : Vertex d M N)) hi none).resolve_right (by simp)) x'
  simpa using h2

theorem offProb_le {M' N' : ℕ} [NeZero M'] [NeZero N'] {q α β : ℝ} (hq : 0 < q) (hα : 0 < α)
    (hβ : 0 < β) (hd : 1 ≤ d) (hn : 1 ≤ n) (hM : 2 * n + 7 ≤ M) (hN : 2 * n + 7 ≤ N)
    (hM' : 2 * n + 7 ≤ M') (hN' : 2 * n + 7 ≤ N') {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ y : Vertex d M N, farProb (cellBlock r) (IsBadCell r) CellAdj cellDist
      (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds q α β r) (n - 1) y ≤ v)
    (x : Vertex d M (N * r)) (x' : Vertex d M' (N' * r)) :
    offProb G d M' (N' * r) q α β r x' ≤ offProb G d M (N * r) q α β r x + 3 ^ (d + 1) * v :=
  offProb_le_of_torus hq hα hβ hd hn hM hN hM' hN' hv0
    (torusBadBound_of_box (odds_pos hq hα hβ (Nat.cast_pos.mpr (NeZero.pos _))) hv0 hv)
    x x'

end LGT.SpaceTime

end
