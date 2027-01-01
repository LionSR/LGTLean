/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SubBoxDual

/-!
# The steps of a chain by clusters of closed plaquettes

The closed plaquettes of a sub-box with the corners `lo`, `hi` are the bonds of a graph on its cubes
and one vertex `none` for everything outside (`LGTLean/Net/SubBoxDual.lean`). They have the weight
`LGT.SpinClusters.clusterWeight` with `a = 2 (1 - q)/q`, `q p` the probability parameter of the open
plaquette, so the dual Ising model has the couplings `1 - q p`.

* `LGT.CubicCells.subEnds`, `LGT.CubicCells.innerPlaqs` — the graph, and its bonds that do not touch
  `none`.
* `LGT.CubicCells.reach_column` — the cubes of a block are joined by at most `m` plaquettes.
* `LGT.CubicCells.sum_plaq_step_le` — **let the correlations of two cubes in the dual Ising model on
  the sub-box, with free boundary, be at most `C₀ e^{-κ d}`, `d` the distance of their blocks, and
  let the couplings in time be at least `e^{-β/m}`. Then two blocks are joined by closed plaquettes
  with a probability of at most `(1 + C₀ e^{2β}) e^{-κ d}`**, for every set of allowed bonds.
* `LGT.CubicCells.sum_outside_le` — the same for the outside and the blocks of a set `Y`.
* `LGT.CubicCells.sum_plaq_step_of_joinBound`, `LGT.CubicCells.sum_outside_of_joinBound` — both for
  any weight with a bound `LGT.CubicCells.HasJoinBound` for two joined sets of cubes; they are used
  for `q` colours in `LGTLean/Net/GroupBadShell.lean`.

These are the hypotheses `hg₁` and `hδ₂` of `LGT.Clusters.sum_isBad_le`. The decay of the
correlations is a hypothesis here.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Clusters LGT.SpinClusters

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ} {τ : Fin 3} {m : ℕ} {lo hi : Fin 3 → ℕ}

/-- The two ends of a plaquette in the graph of a sub-box. -/
def subEnds (lo hi : Fin 3 → ℕ) (p : BoxPlaq n) : Finset (Option (BoxCube n)) :=
  bondEnds (fun p ↦ collapse lo hi (plaqSrc p)) (fun p ↦ collapse lo hi (plaqDst p)) p

theorem image_plaqEnds (lo hi : Fin 3 → ℕ) (p : BoxPlaq n) :
    (plaqEnds p).image (collapse lo hi) = subEnds lo hi p := by
  ext v
  simp only [plaqEnds, subEnds, bondEnds, mem_image, mem_insert, mem_singleton, exists_eq_or_imp,
    exists_eq_left, eq_comm]

open scoped Classical in
/-- The plaquettes of a sub-box between two of its cubes. -/
def innerPlaqs (n lo hi : Fin 3 → ℕ) : Finset (BoxPlaq n) :=
  (plaqSet n lo hi).filter fun p ↦ none ∉ subEnds lo hi p

/-- After the removal of the cluster of the outside only bonds between cubes are left: the
hypothesis `hr` of `LGT.Clusters.sum_isBad_le`. -/
theorem away_subset_innerPlaqs {D C : Finset (BoxPlaq n)} (hD : D ⊆ plaqSet n lo hi) :
    away (subEnds lo hi) D C {none} ⊆ innerPlaqs n lo hi := fun p hp ↦ by
  obtain ⟨h1, h2⟩ := mem_away.1 hp
  exact mem_filter.2 ⟨hD h1, fun h ↦ h2 none h (.start (mem_singleton_self _))⟩

variable (τ m) in
/-- The images of the cubes of a block. -/
def subBlock (lo hi : Fin 3 → ℕ) (b : BoxVertex n) : Finset (Option (BoxCube n)) :=
  (blockCubes τ m b).image (collapse lo hi)

theorem mem_subBlock {b : BoxVertex n} {q : Option (BoxCube n)} (h : q ∈ subBlock τ m lo hi b) :
    q = none ∨ ∃ c, q = some c ∧ InBox lo hi c ∧ cubeBlock τ m c = b := by
  obtain ⟨q', h1, rfl⟩ := mem_image.1 h
  obtain ⟨-, c, rfl, hc⟩ := mem_filter.1 h1
  by_cases h2 : InBox lo hi c
  · exact .inr ⟨c, collapse_some h2, h2, hc⟩
  · exact .inl (collapse_none fun ⟨c', h3, h4⟩ ↦ h2 (Option.some.inj h3 ▸ h4))

/-! ### The columns -/

open scoped Classical in
variable (τ m) in
/-- The plaquettes with the normal direction `τ` between two cubes of a block. -/
def columnPlaqs (lo hi : Fin 3 → ℕ) (b : BoxVertex n) : Finset (BoxPlaq n) :=
  (innerPlaqs n lo hi).filter fun p ↦ p.val.2 = τ ∧
    ∃ c, plaqDst p = some c ∧ cubeBlock τ m c = b

theorem card_columnPlaqs_le (hm : 0 < m) (b : BoxVertex n) :
    (columnPlaqs τ m lo hi b).card ≤ m := by
  have h1 := card_le_card_of_injOn (s := columnPlaqs τ m lo hi b) (t := range m)
    (fun p ↦ (p.val.1 τ : ℕ) % m) (fun p _ ↦ mem_coe.2 (mem_range.2 (Nat.mod_lt _ hm)))
    fun p hp p' hp' h ↦ by
      obtain ⟨-, h2, c, h3, h4⟩ := mem_filter.1 hp
      obtain ⟨-, h2', c', h3', h4'⟩ := mem_filter.1 hp'
      have h5 := side_eq_some.2.1 h3
      have h5' := side_eq_some.2.1 h3'
      refine Subtype.ext (Prod.ext (funext fun i ↦ Fin.ext ?_) (h2.trans h2'.symm))
      have h6 : (c i : ℕ) / blockSide τ m i = (c' i : ℕ) / blockSide τ m i :=
        congrArg (fun b : BoxVertex n ↦ (b i : ℕ)) (h4.trans h4'.symm)
      rw [← h5 i, ← h5' i] at h6
      by_cases hi : i = τ
      · subst hi
        rw [blockSide, ite_eq_left rfl] at h6
        rw [← Nat.div_add_mod (p.val.1 i : ℕ) m, ← Nat.div_add_mod (p'.val.1 i : ℕ) m, h6]
        exact congrArg _ h
      · rwa [blockSide, ite_eq_right hi, Nat.div_one, Nat.div_one] at h6
  rwa [card_range] at h1

/-- One cube above the other. -/
private theorem reach_column_up {c c' : BoxCube n} (hc : InBox lo hi c) (hc' : InBox lo hi c')
    (hbl : cubeBlock τ m c = cubeBlock τ m c') (hside : ∀ i, i ≠ τ → (c i : ℕ) = c' i) {k : ℕ}
    (hk : (c' τ : ℕ) = c τ + k) :
    Reach (subEnds lo hi) (columnPlaqs τ m lo hi (cubeBlock τ m c)) {some c} (some c') := by
  induction k generalizing c' with
  | zero =>
    have h1 : c = c' := funext fun i ↦ Fin.ext (by
      by_cases hi : i = τ
      · rw [hi, hk, add_zero]
      · exact hside i hi)
    rw [h1]
    exact .start (mem_singleton_self _)
  | succ k ih =>
    obtain ⟨p, hp, hp1, hp2, hp3⟩ := exists_plaq_below c' τ
    obtain ⟨c'', h1, h2⟩ := hp3.resolve_left (by omega)
    have h3 := side_eq_some.1.1 h1
    have h4 := side_eq_some.2.1 hp2
    have h5 : ∀ i, i ≠ τ → (c'' i : ℕ) = c' i := fun i hi ↦ by
      have := h3 i
      rw [ite_eq_right (hp ▸ hi), h4 i, add_zero] at this
      exact this.symm
    have hin : InBox lo hi c'' := fun i ↦ by
      by_cases hi : i = τ
      · subst hi
        have := hc i; have := hc' i
        omega
      · rw [h5 i hi]; exact hc' i
    have hbl' : cubeBlock τ m c = cubeBlock τ m c'' := funext fun i ↦ Fin.ext (by
      by_cases hi : i = τ
      · subst hi
        have h6 : (c i : ℕ) / blockSide i m i = (c' i : ℕ) / blockSide i m i :=
          congrArg (fun b : BoxVertex n ↦ (b i : ℕ)) hbl
        change (c i : ℕ) / blockSide i m i = (c'' i : ℕ) / blockSide i m i
        refine le_antisymm (Nat.div_le_div_right (by omega)) ?_
        rw [h6]
        exact Nat.div_le_div_right (by omega)
      · change (c i : ℕ) / blockSide τ m i = (c'' i : ℕ) / blockSide τ m i
        rw [h5 i hi, hside i hi])
    refine .step (ih hin hbl' (fun i hi ↦ (hside i hi).trans (h5 i hi).symm) (by omega))
      (e := p) (mem_filter.2 ⟨mem_filter.2 ⟨mem_plaqSet.2 (mem_plaqsIn_of_side (.inr hp2) hc'), ?_⟩,
        hp, c', hp2, hbl.symm⟩) ?_ ?_
    · rw [subEnds, bondEnds, h1, hp2, collapse_some hin, collapse_some hc']
      simp
    · rw [subEnds, bondEnds, h1, collapse_some hin]
      exact mem_insert_self _ _
    · rw [subEnds, bondEnds, hp2, collapse_some hc']
      exact mem_insert_of_mem (mem_singleton_self _)

/-- **The cubes of a block are joined.** -/
theorem reach_column {c c' : BoxCube n} (hc : InBox lo hi c) (hc' : InBox lo hi c')
    (hbl : cubeBlock τ m c = cubeBlock τ m c') :
    Reach (subEnds lo hi) (columnPlaqs τ m lo hi (cubeBlock τ m c)) {some c} (some c') := by
  have hside : ∀ i, i ≠ τ → (c i : ℕ) = c' i := fun i hi ↦ by
    have h6 : (c i : ℕ) / blockSide τ m i = (c' i : ℕ) / blockSide τ m i :=
      congrArg (fun b : BoxVertex n ↦ (b i : ℕ)) hbl
    rwa [blockSide, ite_eq_right hi, Nat.div_one, Nat.div_one] at h6
  rcases le_total (c τ : ℕ) (c' τ) with h | h
  · exact reach_column_up hc hc' hbl hside (k := c' τ - c τ) (by omega)
  · have h1 := reach_column_up hc' hc hbl.symm (fun i hi ↦ (hside i hi).symm)
      (k := c τ - c' τ) (by omega)
    rw [← hbl] at h1
    exact h1.symm

/-! ### The steps -/

/-- The weight of a closed plaquette. -/
def closedOdds (q : BoxPlaq n → ℝ) (p : BoxPlaq n) : ℝ := 2 * (1 - q p) / q p

open scoped Classical in
/-- The couplings of the dual Ising model, for a set of allowed bonds. -/
def dualCoupling (q : BoxPlaq n → ℝ) (D : Finset (BoxPlaq n)) (p : BoxPlaq n) : ℝ :=
  if p ∈ D then 1 - q p else 0

theorem closedOdds_nonneg {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1)
    (p : BoxPlaq n) : 0 ≤ closedOdds q p :=
  div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (hq1 p))) (hq0 p).le

open scoped Classical in
/-- Two sets of cubes that are joined by plaquettes `F` and `F'`, for a set `D₀` of allowed bonds
without a bond from a vertex to itself. -/
private theorem sum_sets_le (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j) {q : BoxPlaq n → ℝ}
    (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1) {D₀ : Finset (BoxPlaq n)}
    (hD₀ : D₀ ⊆ plaqSet n lo hi) {b b' : Finset (Option (BoxCube n))} {u v : Option (BoxCube n)}
    (huv : u ≠ v) {F F' : Finset (BoxPlaq n)} (hFD : F ⊆ D₀) (hFD' : F' ⊆ D₀)
    (hF : ∀ x ∈ b, Reach (subEnds lo hi) F {u} x) (hF' : ∀ y ∈ b', Reach (subEnds lo hi) F' {v} y)
    {D : Finset (BoxPlaq n)} (hD : D ⊆ D₀) :
    (∏ p ∈ F, (1 - q p)) * (∏ p ∈ F', (1 - q p)) *
        ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach (subEnds lo hi) O {x} y,
          clusterWeight (subEnds lo hi) (closedOdds q) O ≤
      coupledMean (subEnds lo hi) (dualCoupling q D₀) (spin {u, v}) *
        ∑ O ∈ D.powerset, clusterWeight (subEnds lo hi) (closedOdds q) O := by
  -- bonds outside of `D₀` are replaced by bonds that join two fixed vertices with weight zero
  set S' : BoxPlaq n → Finset (Option (BoxCube n)) := fun p ↦
    if p ∈ D₀ then subEnds lo hi p else {u, v} with hS'
  set a : BoxPlaq n → ℝ := fun p ↦ if p ∈ D₀ then closedOdds q p else 0 with ha
  have hS : ∀ p, ∃ x y, x ≠ y ∧ S' p = {x, y} := fun p ↦ by
    by_cases hp : p ∈ D₀
    · refine ⟨_, _, collapse_ne hlo hn (mem_plaqSet.1 (hD₀ hp)), ?_⟩
      simp only [hS', hp, ite_true]
      rfl
    · exact ⟨u, v, huv, by simp only [hS', hp, ite_false]⟩
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ by
    simp only [ha]
    split_ifs
    exacts [closedOdds_nonneg hq0 hq1 p, le_rfl]
  have hSO : ∀ {O : Finset (BoxPlaq n)}, O ⊆ D₀ → ∀ {x y},
      Reach (subEnds lo hi) O {x} y ↔ Reach S' O {x} y := fun {O} hO {x y} ↦ by
    have h1 : ∀ p ∈ O, S' p = subEnds lo hi p := fun p hp ↦ by
      simp only [hS', hO hp, ite_true]
    constructor <;> intro h
    · induction h with
      | start hv => exact .start hv
      | step _ he hu hv ih => exact .step ih he (h1 _ he ▸ hu) (h1 _ he ▸ hv)
    · induction h with
      | start hv => exact .start hv
      | step _ he hu hv ih => exact .step ih he (h1 _ he ▸ hu) (h1 _ he ▸ hv)
  have hw : ∀ O ⊆ D₀, clusterWeight S' a O =
      clusterWeight (subEnds lo hi) (closedOdds q) O := fun O hO ↦ by
    have h1 : (fun p ↦ indicatorTwo (S' p)) '' (O : Set (BoxPlaq n)) =
        (fun p ↦ indicatorTwo (subEnds lo hi p)) '' (O : Set (BoxPlaq n)) :=
      Set.image_congr fun p hp ↦ by simp only [hS', hO hp, ite_true]
    rw [clusterWeight, clusterWeight, rank, rank, openSpan, openSpan, h1, oddsWeight, oddsWeight]
    congr 1
    exact prod_congr rfl fun p hp ↦ by simp only [ha, hO hp, ite_true]
  have hcoup : ∀ p, a p / (2 + a p) = dualCoupling q D₀ p := fun p ↦ by
    by_cases hp : p ∈ D₀
    · have h1 := (hq0 p).ne'
      simp only [ha, hp, ite_true, dualCoupling, closedOdds]
      have h2 : 2 + 2 * (1 - q p) / q p = 2 / q p := by field_simp; ring
      rw [h2]
      field_simp
    · simp only [ha, hp, ite_false, dualCoupling, zero_div]
  have hmean : coupledMean S' (fun p ↦ a p / (2 + a p)) (spin {u, v}) =
      coupledMean (subEnds lo hi) (dualCoupling q D₀) (spin {u, v}) := by
    have h1 : ∀ σ : Option (BoxCube n) → ℤˣ, coupledWeight S' (fun p ↦ a p / (2 + a p)) σ =
        coupledWeight (subEnds lo hi) (dualCoupling q D₀) σ := fun σ ↦ by
      rw [coupledWeight, coupledWeight]
      refine prod_congr rfl fun p _ ↦ ?_
      rw [hcoup]
      by_cases hp : p ∈ D₀
      · simp only [hS', hp, ite_true]
      · simp only [dualCoupling, hp, ite_false, zero_mul]
    rw [coupledMean, coupledMean]
    simp only [h1]
  have hprod : ∀ F ⊆ D₀, ∏ p ∈ F, a p / (2 + a p) = ∏ p ∈ F, (1 - q p) := fun F hF ↦
    prod_congr rfl fun p hp ↦ by rw [hcoup, dualCoupling, ite_eq_left (hF hp)]
  have key := sum_blocks_le hS ha0 huv (F := F) (F' := F') (b := b) (b' := b')
    (fun x hx ↦ (hSO hFD).1 (hF x hx)) (fun y hy ↦ (hSO hFD').1 (hF' y hy)) D
  rw [hprod F hFD, hprod F' hFD', hmean] at key
  have h1 : ∑ O ∈ D.powerset, clusterWeight S' a O =
      ∑ O ∈ D.powerset, clusterWeight (subEnds lo hi) (closedOdds q) O :=
    sum_congr rfl fun O hO ↦ hw O ((mem_powerset.1 hO).trans hD)
  have h2 : ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach S' O {x} y, clusterWeight S' a O =
      ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach (subEnds lo hi) O {x} y,
        clusterWeight (subEnds lo hi) (closedOdds q) O := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun O hO ↦ ?_
    have hOD := (mem_powerset.1 hO).trans hD
    simp only [← hSO hOD, hw O hOD]
  rwa [h1, h2] at key

/-- The product of the couplings along a column. -/
theorem le_prod_column (hm : 0 < m) {q : BoxPlaq n → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ 1 - q p) (b : BoxVertex n) :
    Real.exp (-β) ≤ ∏ p ∈ columnPlaqs τ m lo hi b, (1 - q p) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 := (Real.exp_pos (-(β / m))).le
  have h1 : Real.exp (-(β / m)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  calc Real.exp (-β) = Real.exp (-(β / m)) ^ m := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp
    _ ≤ Real.exp (-(β / m)) ^ (columnPlaqs τ m lo hi b).card :=
        pow_le_pow_of_le_one h0 h1 (card_columnPlaqs_le hm b)
    _ = ∏ _p ∈ columnPlaqs τ m lo hi b, Real.exp (-(β / m)) := (prod_const _).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ h0) fun p hp ↦ hqt p (mem_filter.1 hp).2.1

open scoped Classical in
/-- A bound for the weights of the sets that join two sets of cubes, each of them joined by given
bonds: `t p` belongs to a given bond, and `T D₀ u v` to the connection of two cubes by bonds in
`D₀`. -/
def HasJoinBound (lo hi : Fin 3 → ℕ) (w : Finset (BoxPlaq n) → ℝ) (t : BoxPlaq n → ℝ)
    (T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ) : Prop :=
  ∀ D₀ ⊆ plaqSet n lo hi, ∀ (b b' : Finset (Option (BoxCube n))) (u v : Option (BoxCube n)), u ≠ v →
    ∀ F ⊆ D₀, ∀ F' ⊆ D₀, (∀ x ∈ b, Reach (subEnds lo hi) F {u} x) →
      (∀ y ∈ b', Reach (subEnds lo hi) F' {v} y) → ∀ D ⊆ D₀,
        (∏ p ∈ F, t p) * (∏ p ∈ F', t p) *
          ∑ O ∈ D.powerset with ∃ x ∈ b, ∃ y ∈ b', Reach (subEnds lo hi) O {x} y, w O ≤
            T D₀ u v * ∑ O ∈ D.powerset, w O

/-- The product of the couplings along a column, for any numbers `t`. -/
theorem le_prod_column' (hm : 0 < m) {t : BoxPlaq n → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ t p) (b : BoxVertex n) :
    Real.exp (-β) ≤ ∏ p ∈ columnPlaqs τ m lo hi b, t p := by
  have h := le_prod_column (lo := lo) (hi := hi) hm (q := fun p ↦ 1 - t p) hβ
    (fun p hp ↦ by rw [sub_sub_cancel]; exact hqt p hp) b
  simpa only [sub_sub_cancel] using h

open scoped Classical in
/-- **A step by a cluster of closed plaquettes**, for any weight with a bound for joined sets: the
hypothesis `hg₁` of `LGT.Clusters.sum_isBad_le`. -/
theorem sum_plaq_step_of_joinBound (hm : 0 < m) {w : Finset (BoxPlaq n) → ℝ} (hw : ∀ O, 0 ≤ w O)
    {t : BoxPlaq n → ℝ} {T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ}
    (hsets : HasJoinBound lo hi w t T) {β : ℝ} (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ t p) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdec : ∀ c c' : BoxCube n, InBox lo hi c → InBox lo hi c' → c ≠ c' →
      T (innerPlaqs n lo hi) (some c) (some c') ≤
        C₀ * Real.exp (-(κ * blockDist (cubeBlock τ m c) (cubeBlock τ m c'))))
    (x y : BoxVertex n) {D : Finset (BoxPlaq n)} (hD : D ⊆ innerPlaqs n lo hi) :
    ∑ O ∈ D.powerset with Meets (subEnds lo hi) (subBlock τ m lo hi x)
        (fun K ↦ y ∈ plaqBlocks τ m K) (cluster (subEnds lo hi) O (subBlock τ m lo hi x)),
      w O ≤
      (1 + C₀ * Real.exp (2 * β)) * Real.exp (-(κ * blockDist x y)) *
        ∑ O ∈ D.powerset, w O := by
  set Z := ∑ O ∈ D.powerset, w O with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun O _ ↦ hw O
  have hC : 0 ≤ C₀ * Real.exp (2 * β) := by positivity
  by_cases hxy : x = y
  · subst hxy
    rw [blockDist_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun O _ _ ↦ hw O) ?_
    exact le_mul_of_one_le_left hZ0 (by linarith)
  -- the event joins two cubes of the two blocks
  have hev : ∀ O ∈ D.powerset, Meets (subEnds lo hi) (subBlock τ m lo hi x)
      (fun K ↦ y ∈ plaqBlocks τ m K) (cluster (subEnds lo hi) O (subBlock τ m lo hi x)) →
      ∃ c c' : BoxCube n, InBox lo hi c ∧ cubeBlock τ m c = x ∧ InBox lo hi c' ∧
        cubeBlock τ m c' = y ∧ Reach (subEnds lo hi) O {some c} (some c') := by
    rintro O hO ⟨v, hv, hy⟩
    have hOD := (mem_powerset.1 hO).trans hD
    rw [cluster_cluster_of_mem hv] at hy
    obtain ⟨p, hp, c', hc', hcy⟩ := hy
    obtain ⟨hpO, w, hw1, hw2⟩ := mem_cluster.1 hp
    have hpin : none ∉ subEnds lo hi p := (mem_filter.1 (hOD hpO)).2
    -- the cube of the plaquette is in the sub-box
    have h1 : collapse lo hi (some c') ∈ subEnds lo hi p := by
      rw [← image_plaqEnds]
      exact mem_image_of_mem _ hc'
    have hin : InBox lo hi c' := by
      by_contra h2
      rw [collapse_none fun ⟨c, h3, h4⟩ ↦ h2 (Option.some.inj h3 ▸ h4)] at h1
      exact hpin h1
    rw [collapse_some hin] at h1
    have h2 : Reach (subEnds lo hi) O {v} (some c') := .step hw2 hpO hw1 h1
    rcases mem_subBlock hv with rfl | ⟨c, rfl, hc, hcx⟩
    · -- the exterior has no bond
      obtain ⟨e, he, h3, -⟩ := h2.exists_first (Option.some_ne_none _)
      exact absurd h3 (mem_filter.1 (hOD he)).2
    · exact ⟨c, c', hc, hcx, hin, hcy, h2⟩
  by_cases hex : ∃ c c' : BoxCube n, InBox lo hi c ∧ cubeBlock τ m c = x ∧ InBox lo hi c' ∧
      cubeBlock τ m c' = y
  · obtain ⟨c, c', hc, hcx, hc', hcy⟩ := hex
    have hne : c ≠ c' := fun h ↦ hxy (hcx.symm.trans ((congrArg _ h).trans hcy))
    have hcol : ∀ b : BoxVertex n, columnPlaqs τ m lo hi b ⊆ innerPlaqs n lo hi := fun b ↦
      filter_subset _ _
    set b₁ : Finset (Option (BoxCube n)) :=
      univ.filter fun v ↦ ∃ c, v = some c ∧ InBox lo hi c ∧ cubeBlock τ m c = x with hb₁
    set b₂ : Finset (Option (BoxCube n)) :=
      univ.filter fun v ↦ ∃ c, v = some c ∧ InBox lo hi c ∧ cubeBlock τ m c = y with hb₂
    have key := hsets (innerPlaqs n lo hi) (filter_subset _ _) b₁ b₂ (some c) (some c')
      (fun h ↦ hne (Option.some.inj h)) _ (hcol x) _ (hcol y) (fun v hv ↦ by
        obtain ⟨-, c₁, rfl, h1, h2⟩ := mem_filter.1 hv
        have h3 := reach_column (τ := τ) (m := m) hc h1 (hcx.trans h2.symm)
        rwa [hcx] at h3) (fun v hv ↦ by
        obtain ⟨-, c₁, rfl, h1, h2⟩ := mem_filter.1 hv
        have h3 := reach_column (τ := τ) (m := m) hc' h1 (hcy.trans h2.symm)
        rwa [hcy] at h3) D hD
    set P := ∑ O ∈ D.powerset with ∃ x ∈ b₁, ∃ y ∈ b₂, Reach (subEnds lo hi) O {x} y,
      w O with hP
    have hP0 : 0 ≤ P := sum_nonneg fun O _ ↦ hw O
    have h1 : Real.exp (-(2 * β)) * P ≤
        C₀ * Real.exp (-(κ * blockDist x y)) * Z := by
      have h2 := mul_le_mul (le_prod_column' (lo := lo) (hi := hi) hm hβ hqt x)
        (le_prod_column' (lo := lo) (hi := hi) hm hβ hqt y) (Real.exp_pos _).le
        ((Real.exp_pos _).le.trans (le_prod_column' hm hβ hqt x))
      rw [← Real.exp_add, (by ring : -β + -β = -(2 * β))] at h2
      have h3 := hdec c c' hc hc' hne
      rw [hcx, hcy] at h3
      exact (mul_le_mul_of_nonneg_right h2 hP0).trans
        (key.trans (mul_le_mul_of_nonneg_right h3 hZ0))
    have h2 : P ≤ C₀ * Real.exp (2 * β) * Real.exp (-(κ * blockDist x y)) * Z := by
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * β)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
      exact h3.trans (le_of_eq (by ring))
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun O hO ↦ ?_) fun O _ _ ↦ hw O)
      (h2.trans ?_)
    · obtain ⟨h3, h4⟩ := mem_filter.1 hO
      obtain ⟨c₁, c₂, h5, h6, h7, h8, h9⟩ := hev O h3 h4
      exact mem_filter.2 ⟨h3, some c₁, mem_filter.2 ⟨mem_univ _, c₁, rfl, h5, h6⟩, some c₂,
        mem_filter.2 ⟨mem_univ _, c₂, rfl, h7, h8⟩, h9⟩
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hZ0
      linarith
  · rw [sum_eq_zero fun O hO ↦ ?_]
    · positivity
    · obtain ⟨h3, h4⟩ := mem_filter.1 hO
      obtain ⟨c₁, c₂, h5, h6, h7, h8, -⟩ := hev O h3 h4
      exact absurd ⟨c₁, c₂, h5, h6, h7, h8⟩ hex

open scoped Classical in
/-- **The outside does not come close**, for any weight with a bound for joined sets: the hypothesis
`hδ₂` of `LGT.Clusters.sum_isBad_le`. All cubes of the blocks of `Y` are in the sub-box, and their
connection with the outside has a probability of at most `ε`. -/
theorem sum_outside_of_joinBound (hm : 0 < m) {w : Finset (BoxPlaq n) → ℝ} (hw : ∀ O, 0 ≤ w O)
    {t : BoxPlaq n → ℝ} {T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ}
    (hsets : HasJoinBound lo hi w t T) {β : ℝ} (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ t p) {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Finset (BoxVertex n)} (hY : ∀ c : BoxCube n, cubeBlock τ m c ∈ Y → InBox lo hi c)
    (hdec : ∀ c : BoxCube n, cubeBlock τ m c ∈ Y → T (plaqSet n lo hi) none (some c) ≤ ε) :
    ∑ O ∈ (plaqSet n lo hi).powerset with
        ∃ y ∈ Y, ∃ v ∈ subBlock τ m lo hi y, Reach (subEnds lo hi) O {none} v,
      w O ≤
      Y.card * (ε * Real.exp β) *
        ∑ O ∈ (plaqSet n lo hi).powerset, w O := by
  set D := plaqSet n lo hi with hD
  set Z := ∑ O ∈ D.powerset, w O with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun O _ ↦ hw O
  -- the cubes of a block of `Y`
  have hmem : ∀ y ∈ Y, ∀ v ∈ subBlock τ m lo hi y, ∃ c, v = some c ∧ InBox lo hi c ∧
      cubeBlock τ m c = y := fun y hy v hv ↦ by
    obtain ⟨q', h1, rfl⟩ := mem_image.1 hv
    obtain ⟨-, c, rfl, hc⟩ := mem_filter.1 h1
    have h2 := hY c (hc ▸ hy)
    exact ⟨c, collapse_some h2, h2, hc⟩
  have hone : ∀ y ∈ Y, ∑ O ∈ D.powerset with
      ∃ v ∈ subBlock τ m lo hi y, Reach (subEnds lo hi) O {none} v,
        w O ≤ ε * Real.exp β * Z := fun y hy ↦ by
    rcases (subBlock τ m lo hi y).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
    · rw [h0]
      simp only [notMem_empty, false_and, exists_false, filter_false, sum_empty]
      positivity
    obtain ⟨c, rfl, hc, hcy⟩ := hmem y hy v₀ hv₀
    have key := hsets D subset_rfl {none} (subBlock τ m lo hi y) none (some c)
      (Option.some_ne_none c).symm ∅ (empty_subset _) (columnPlaqs τ m lo hi y)
      ((filter_subset _ _).trans (filter_subset _ _)) (fun x hx ↦ .start hx) (fun v hv ↦ by
        obtain ⟨c₁, rfl, h1, h2⟩ := hmem y hy v hv
        have h3 := reach_column (τ := τ) (m := m) hc h1 (hcy.trans h2.symm)
        rwa [hcy] at h3) D subset_rfl
    rw [prod_empty, one_mul] at key
    simp only [mem_singleton, exists_eq_left] at key
    set P := ∑ O ∈ D.powerset with ∃ v ∈ subBlock τ m lo hi y, Reach (subEnds lo hi) O {none} v,
      w O with hP
    have hP0 : 0 ≤ P := sum_nonneg fun O _ ↦ hw O
    have h1 : Real.exp (-β) * P ≤ ε * Z :=
      (mul_le_mul_of_nonneg_right (le_prod_column' hm hβ hqt y) hP0).trans
        (key.trans (mul_le_mul_of_nonneg_right (hdec c (hcy ▸ hy)) hZ0))
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos β).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
    exact h3.trans (le_of_eq (by ring))
  calc _ ≤ ∑ y ∈ Y, ∑ O ∈ D.powerset with
        ∃ v ∈ subBlock τ m lo hi y, Reach (subEnds lo hi) O {none} v,
          w O := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun O _ ↦ ?_
        have h1 : ∀ y, 0 ≤ if ∃ v ∈ subBlock τ m lo hi y, Reach (subEnds lo hi) O {none} v then
            w O else 0 := fun y ↦ by
          split_ifs; exacts [hw O, le_rfl]
        split_ifs with h
        · obtain ⟨y, hy, h2⟩ := h
          refine le_trans ?_ (single_le_sum (fun y _ ↦ h1 y) hy)
          rw [ite_eq_left h2]
        · exact sum_nonneg fun y _ ↦ h1 y
    _ ≤ ∑ _y ∈ Y, ε * Real.exp β * Z := sum_le_sum hone
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem hasJoinBound_ising (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j) {q : BoxPlaq n → ℝ}
    (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1) :
    HasJoinBound lo hi (clusterWeight (subEnds lo hi) (closedOdds q)) (fun p ↦ 1 - q p)
      fun D₀ u v ↦ coupledMean (subEnds lo hi) (dualCoupling q D₀) (spin {u, v}) :=
  fun _ hD₀ _ _ _ _ huv _ hF _ hF' h h' _ hD ↦ sum_sets_le hlo hn hq0 hq1 hD₀ huv hF hF' h h' hD

open scoped Classical in
/-- **A step by a cluster of closed plaquettes**: the hypothesis `hg₁` of
`LGT.Clusters.sum_isBad_le`. See the module docstring. -/
theorem sum_plaq_step_le (hm : 0 < m) (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j)
    {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ 1 - q p) {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdec : ∀ c c' : BoxCube n, InBox lo hi c → InBox lo hi c' → c ≠ c' →
      coupledMean (subEnds lo hi) (dualCoupling q (innerPlaqs n lo hi)) (spin {some c, some c'}) ≤
        C₀ * Real.exp (-(κ * blockDist (cubeBlock τ m c) (cubeBlock τ m c'))))
    (x y : BoxVertex n) {D : Finset (BoxPlaq n)} (hD : D ⊆ innerPlaqs n lo hi) :
    ∑ O ∈ D.powerset with Meets (subEnds lo hi) (subBlock τ m lo hi x)
        (fun K ↦ y ∈ plaqBlocks τ m K) (cluster (subEnds lo hi) O (subBlock τ m lo hi x)),
      clusterWeight (subEnds lo hi) (closedOdds q) O ≤
      (1 + C₀ * Real.exp (2 * β)) * Real.exp (-(κ * blockDist x y)) *
        ∑ O ∈ D.powerset, clusterWeight (subEnds lo hi) (closedOdds q) O :=
  sum_plaq_step_of_joinBound hm (clusterWeight_nonneg (closedOdds_nonneg hq0 hq1))
    (hasJoinBound_ising hlo hn hq0 hq1) hβ hqt hC₀ hdec x y hD

open scoped Classical in
/-- **The outside does not come close**: the hypothesis `hδ₂` of `LGT.Clusters.sum_isBad_le`. All
cubes of the blocks of `Y` are in the sub-box, and their correlation with the outside, in the dual
Ising model with all plaquettes of the sub-box, is at most `ε`. -/
theorem sum_outside_le (hm : 0 < m) (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j)
    {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ 1 - q p) {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Finset (BoxVertex n)} (hY : ∀ c : BoxCube n, cubeBlock τ m c ∈ Y → InBox lo hi c)
    (hdec : ∀ c : BoxCube n, cubeBlock τ m c ∈ Y → coupledMean (subEnds lo hi)
      (dualCoupling q (plaqSet n lo hi)) (spin {none, some c}) ≤ ε) :
    ∑ O ∈ (plaqSet n lo hi).powerset with
        ∃ y ∈ Y, ∃ v ∈ subBlock τ m lo hi y, Reach (subEnds lo hi) O {none} v,
      clusterWeight (subEnds lo hi) (closedOdds q) O ≤
      Y.card * (ε * Real.exp β) *
        ∑ O ∈ (plaqSet n lo hi).powerset, clusterWeight (subEnds lo hi) (closedOdds q) O :=
  sum_outside_of_joinBound hm (clusterWeight_nonneg (closedOdds_nonneg hq0 hq1))
    (hasJoinBound_ising hlo hn hq0 hq1) hβ hqt hε hY hdec

end LGT.CubicCells

end
