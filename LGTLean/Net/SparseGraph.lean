/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellLadder
import Mathlib.Analysis.Complex.Basic

/-!
# Cell scars on the edges of a sparse graph

Let the spins sit on the edges of a finite graph without loops, and let the stars of the vertices be
cells; there can be further cells. Suppose that every set `W` of vertices with `2 ≤ |W| ≤ |V| - 2`
contains fewer than `2 (|W| - 1)` edges. Then every configuration on which a cell scar does not
vanish has at least `|V| - 1` spins up (`ManyBody.SpinGraph.le_card_of_mem_cellScars`), and the
eigenvalue of a cell scar is at most `|E| - 2 (|V| - 1)` (`ManyBody.SpinGraph.cellScars_eq_bot`).
For `|W| = 2` the condition excludes double edges. It cannot be left out: the union of two complete
graphs on four vertices, connected by one edge, has a cell scar with `|V| - 2` spins up, the product
of the determinant states of the two parts.

The proof considers the part of a cell scar with the smallest number `d` of spins up. A
configuration with `d` spins up is a set of `d` edges. If `W` is a proper set of vertices, not
empty, that no edge of the configuration leaves and that contains fewer than `|W|` of them, then the
amplitude is zero (`ManyBody.SpinGraph.eq_zero_of_isClosed`). For a single vertex this is the
condition on its star. For larger `W` with exactly `|W| - 1` edges the amplitude, as a function of
these edges, is annihilated by the operator that lowers one spin, by induction, and such a function
is zero if `2 (|W| - 1)` is larger than the number of edges in `W`
(`ManyBody.eq_zero_of_lowerSum`). If `d < |V| - 1`, every configuration has such a set `W`.

The file mentions no gauge theory and is to be moved to QICLean.

## Main definitions

* `ManyBody.SpinGraph`, `ManyBody.SpinGraph.star`, `ManyBody.SpinGraph.IsSparse`.

## Main results

* `ManyBody.SpinGraph.le_card_of_mem_cellScars`, `ManyBody.SpinGraph.cellScars_eq_bot`.
-/

open Finset

noncomputable section

namespace ManyBody

/-! ### Functions annihilated by the lowering operator -/

/-- The lowering operator is adjoint to the raising operator. -/
theorem sum_conj_mul_lowerSum {A : Type*} [DecidableEq A] [Fintype A] (φ ψ : Finset A → ℂ) :
    ∑ σ, starRingEnd ℂ (φ σ) * lowerSum ψ σ = ∑ σ, starRingEnd ℂ (raiseSum φ σ) * ψ σ := by
  simp only [lowerSum_apply, raiseSum_apply, map_sum, mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨insert x.2 x.1, x.2⟩) (fun x ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨σ, a⟩ h
    simp
  · rintro ⟨σ, a⟩ h
    simp
  · rintro ⟨σ, a⟩ h
    simp only [mem_sigma, mem_univ, mem_compl, true_and] at h
    simp [erase_insert h]
  · rintro ⟨σ, a⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]
  · rintro ⟨σ, a⟩ h
    simp only [mem_sigma, mem_univ, mem_compl, true_and] at h
    simp [erase_insert h]

/-- **A function on the sets with `r` elements that the lowering operator annihilates is zero** if
`2 r` is larger than the number of points: more than half of the spins cannot point up in a state of
lowest weight. -/
theorem eq_zero_of_lowerSum {A : Type*} [DecidableEq A] [Fintype A] {r : ℕ}
    (hr : Fintype.card A < 2 * r) {ψ : Finset A → ℂ} (hs : ∀ σ, ψ σ ≠ 0 → #σ = r)
    (h : lowerSum ψ = 0) : ψ = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * r = Fintype.card A + k := ⟨2 * r - Fintype.card A, by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : ∑ σ, starRingEnd ℂ (raiseSum ψ σ) * raiseSum ψ σ +
      (k : ℂ) * ∑ σ, starRingEnd ℂ (ψ σ) * ψ σ = 0 := by
    rw [← sum_conj_mul_lowerSum, mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun σ _ ↦ ?_
    have h2 := congrFun (raiseSum_lowerSum_sub ψ) σ
    rw [h, map_zero, zero_sub, Pi.neg_apply, spinSum_apply] at h2
    by_cases h3 : ψ σ = 0
    · simp [h3]
    · have h4 := card_compl_add_card σ
      rw [hs σ h3] at h2 h4
      have h5 : ((#σᶜ : ℕ) : ℂ) + k = r := by exact_mod_cast (by omega : #σᶜ + k = r)
      rw [neg_eq_iff_eq_neg.mp h2, ← h5]
      ring
  have h2 (z : ℂ) : starRingEnd ℂ z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  simp only [h2] at h1
  norm_cast at h1
  have h3 : 0 ≤ ∑ σ, Complex.normSq (raiseSum ψ σ) := sum_nonneg fun σ _ ↦ Complex.normSq_nonneg _
  have h4 : 0 ≤ ∑ σ, Complex.normSq (ψ σ) := sum_nonneg fun σ _ ↦ Complex.normSq_nonneg _
  have h6 : ∑ σ, Complex.normSq (ψ σ) = 0 := by nlinarith
  funext σ
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun σ _ ↦ Complex.normSq_nonneg _).mp h6 σ (mem_univ σ))

/-! ### Graphs -/

/-- **A graph without loops with spins on the edges** `A`; double edges are allowed. -/
structure SpinGraph (V A : Type*) where
  /-- One end of an edge. -/
  src : A → V
  /-- The other end of an edge. -/
  dst : A → V
  /-- There are no loops. -/
  ne : ∀ a, src a ≠ dst a

namespace SpinGraph

variable {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype A] (G : SpinGraph V A)

/-- **The star of a vertex**: the edges at `v`. -/
def star (v : V) : Finset A :=
  univ.filter fun a ↦ G.src a = v ∨ G.dst a = v

/-- The edges with both ends in `W`. -/
def inside (W : Finset V) : Finset A :=
  univ.filter fun a ↦ G.src a ∈ W ∧ G.dst a ∈ W

/-- No edge of `σ` has one end in `W` and one outside of it. -/
def IsClosed (σ : Finset A) (W : Finset V) : Prop :=
  ∀ a ∈ σ, G.src a ∈ W ↔ G.dst a ∈ W

/-- **Sparse graphs**: a set `W` of vertices with `2 ≤ |W| ≤ |V| - 2` contains fewer than
`2 (|W| - 1)` edges. -/
def IsSparse [Fintype V] : Prop :=
  ∀ W : Finset V, 2 ≤ #W → #W + 2 ≤ Fintype.card V → #(G.inside W) < 2 * (#W - 1)

variable {G}

omit [DecidableEq A] in
theorem mem_star {v : V} {a : A} : a ∈ G.star v ↔ G.src a = v ∨ G.dst a = v := by
  simp [star]

omit [DecidableEq A] in
theorem mem_inside {W : Finset V} {a : A} : a ∈ G.inside W ↔ G.src a ∈ W ∧ G.dst a ∈ W := by
  simp [inside]

omit [DecidableEq A] in
theorem inside_mono {W W' : Finset V} (h : W ⊆ W') : G.inside W ⊆ G.inside W' := fun a ha ↦ by
  rw [mem_inside] at ha ⊢
  exact ⟨h ha.1, h ha.2⟩

omit [DecidableEq A] in
theorem disjoint_inside {W W' : Finset V} (h : Disjoint W W') :
    Disjoint (G.inside W) (G.inside W') := by
  rw [disjoint_left]
  intro a ha ha'
  exact disjoint_left.mp h (mem_inside.mp ha).1 (mem_inside.mp ha').1

/-- **A set of vertices that is connected by the edges of `τ` in it contains many of them**: if no
proper part is closed, there are at least `|W| - 1`. -/
theorem card_le_card_inter_inside {τ : Finset A} {W : Finset V} (hW : W.Nonempty)
    (h : ∀ X ⊆ W, X.Nonempty → X ≠ W → ∃ a ∈ τ, a ∈ G.inside W ∧ ¬(G.src a ∈ X ↔ G.dst a ∈ X)) :
    #W ≤ #(τ ∩ G.inside W) + 1 := by
  have key (k : ℕ) (hk : k + 1 ≤ #W) : ∃ X ⊆ W, #X = k + 1 ∧ k ≤ #(τ ∩ G.inside X) := by
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := hW
      exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨X, hX, h1, h2⟩ := ih (by omega)
      obtain ⟨a, haτ, haW, ha⟩ := h X hX (card_pos.mp (by omega)) (by rintro rfl; omega)
      -- the end of `a` outside of `X`
      obtain ⟨y, hyW, hyX, hay⟩ : ∃ y ∈ W, y ∉ X ∧ a ∈ G.inside (insert y X) := by
        rw [mem_inside] at haW
        by_cases h3 : G.src a ∈ X
        · exact ⟨G.dst a, haW.2, by tauto, mem_inside.mpr ⟨mem_insert_of_mem h3,
            mem_insert_self _ _⟩⟩
        · exact ⟨G.src a, haW.1, h3, mem_inside.mpr ⟨mem_insert_self _ _,
            mem_insert_of_mem (by tauto)⟩⟩
      refine ⟨insert y X, insert_subset hyW hX, by rw [card_insert_of_notMem hyX, h1], ?_⟩
      have h3 : a ∉ τ ∩ G.inside X := fun h ↦ ha (by
        have := mem_inside.mp (mem_inter.mp h).2
        tauto)
      have h4 : insert a (τ ∩ G.inside X) ⊆ τ ∩ G.inside (insert y X) :=
        insert_subset (mem_inter.mpr ⟨haτ, hay⟩)
          (inter_subset_inter_left (inside_mono (subset_insert _ _)))
      have h5 := card_le_card h4
      rw [card_insert_of_notMem h3] at h5
      omega
  have h1 := card_pos.mpr hW
  obtain ⟨X, hX, h2, h3⟩ := key (#W - 1) (by omega)
  obtain rfl := eq_of_subset_of_card_le hX (by omega)
  omega

omit [DecidableEq A] [Fintype A] in
theorem IsClosed.sdiff {τ : Finset A} {W X : Finset V} (hW : G.IsClosed τ W)
    (hX : G.IsClosed τ X) : G.IsClosed τ (W \ X) := fun a ha ↦ by
  rw [mem_sdiff, mem_sdiff, hW a ha, hX a ha]

/-- The edges in a closed set and in a closed part of it. -/
theorem card_inter_inside_sdiff {τ : Finset A} {W X : Finset V} (hX : G.IsClosed τ X)
    (hXW : X ⊆ W) :
    #(τ ∩ G.inside W) = #(τ ∩ G.inside X) + #(τ ∩ G.inside (W \ X)) := by
  rw [← card_union_of_disjoint ((disjoint_inside disjoint_sdiff).mono inter_subset_right
    inter_subset_right)]
  congr 1
  ext a
  simp only [mem_union, mem_inter, mem_inside, mem_sdiff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := hX a h1
    tauto
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, hXW h2, hXW h3⟩
    · exact ⟨h1, h2.1, h3.1⟩

/-- **Few edges leave two parts without a connection**: if a closed set `W` contains at most
`|W| - 2` edges of `τ`, it has two disjoint nonempty closed subsets each of which contains fewer
edges than vertices. -/
theorem IsClosed.exists_two_parts {τ : Finset A} {W : Finset V} (hW : G.IsClosed τ W)
    (h : #(τ ∩ G.inside W) + 2 ≤ #W) :
    ∃ X ⊆ W, ∃ Y ⊆ W, Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧ G.IsClosed τ X ∧ G.IsClosed τ Y ∧
      #(τ ∩ G.inside X) < #X ∧ #(τ ∩ G.inside Y) < #Y := by
  classical
  -- a smallest closed set with fewer edges than vertices
  obtain ⟨X, hX, hmin⟩ := exists_min_image
    (W.powerset.filter fun X ↦ G.IsClosed τ X ∧ #(τ ∩ G.inside X) < #X) card
    ⟨W, by simp only [mem_filter, mem_powerset_self, true_and]; exact ⟨hW, by omega⟩⟩
  obtain ⟨hXW, hXc, hX1⟩ : X ⊆ W ∧ G.IsClosed τ X ∧ #(τ ∩ G.inside X) < #X := by
    simpa using hX
  have hX0 : X.Nonempty := card_pos.mp (by omega)
  -- it is connected
  have h1 : #X ≤ #(τ ∩ G.inside X) + 1 := by
    refine card_le_card_inter_inside hX0 fun X' hX' hne hX'X ↦ ?_
    by_contra hc
    have hc' : G.IsClosed τ X' := fun a ha ↦ by
      by_contra h2
      refine hc ⟨a, ha, ?_, h2⟩
      rw [mem_inside]
      have := hXc a ha
      have := @hX' (G.src a)
      have := @hX' (G.dst a)
      tauto
    have h2 := card_inter_inside_sdiff hc' hX'
    have h3 := card_sdiff_add_card_eq_card hX'
    have h4 := card_pos.mpr hne
    have h5 : #X' < #X := card_lt_card (hX'.ssubset_of_ne hX'X)
    rcases lt_or_ge #(τ ∩ G.inside X') #X' with h6 | h6
    · have := hmin X' (by
        simp only [mem_filter, mem_powerset]
        exact ⟨hX'.trans hXW, hc', h6⟩)
      omega
    · have := hmin (X \ X') (by
        simp only [mem_filter, mem_powerset]
        exact ⟨sdiff_subset.trans hXW, hXc.sdiff hc', by omega⟩)
      omega
  have h2 := card_inter_inside_sdiff hXc hXW
  have h3 := card_sdiff_add_card_eq_card hXW
  exact ⟨X, hXW, W \ X, sdiff_subset, disjoint_sdiff, hX0, card_pos.mp (by omega), hXc,
    hW.sdiff hXc, hX1, by omega⟩

/-- **The amplitude on a configuration that does not leave a proper set of vertices** with fewer
edges than vertices is zero, for the part of a cell scar with the smallest number of spins up. -/
theorem eq_zero_of_isClosed [Fintype V] (hG : G.IsSparse) {φ : Finset A → ℂ} {d : ℕ}
    (hstar : ∀ v σ, Disjoint (G.star v) σ → φ σ = 0)
    (hlow : ∀ τ, #τ + 1 = d → lowerSum φ τ = 0) (n : ℕ) :
    ∀ (W : Finset V) (σ : Finset A), #W = n → W.Nonempty → W ≠ univ → #σ = d → G.IsClosed σ W →
      #(σ ∩ G.inside W) < #W → φ σ = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro W σ rfl hW hWu hσ hc hlt
    -- a single vertex
    rcases Nat.lt_or_ge #W 2 with hW1 | hW2
    · obtain ⟨v, rfl⟩ := card_eq_one.mp (by have := card_pos.mpr hW; omega : #W = 1)
      refine hstar v σ (disjoint_left.mpr fun a ha haσ ↦ ?_)
      have h1 := hc a haσ
      have h2 := G.ne a
      rw [mem_star] at ha
      simp only [mem_singleton] at h1
      rcases ha with ha | ha
      · exact h2 (ha.trans (h1.mp ha).symm)
      · exact h2 ((h1.mpr ha).trans ha.symm)
    -- a single vertex outside of `W`
    rcases Nat.lt_or_ge (Fintype.card V) (#W + 2) with hW3 | hW3
    · have h1 := card_compl_add_card W
      have h2 : Wᶜ.Nonempty := by rwa [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff]
      have h3 := card_pos.mpr h2
      obtain ⟨v, hv⟩ := card_eq_one.mp (by omega : #Wᶜ = 1)
      have hv' (x : V) : x ∉ W ↔ x = v := by rw [← mem_compl, hv, mem_singleton]
      refine hstar v σ (disjoint_left.mpr fun a ha haσ ↦ ?_)
      have h1 := hc a haσ
      have h2 := G.ne a
      rw [mem_star, ← hv', ← hv'] at ha
      have h4 := hv' (G.src a)
      have h5 := hv' (G.dst a)
      have h6 : G.src a = v ∧ G.dst a = v := by tauto
      exact h2 (h6.1.trans h6.2.symm)
    -- fewer edges than in a tree
    rcases Nat.lt_or_ge (#(σ ∩ G.inside W) + 1) #W with h1 | h1
    · obtain ⟨X, hX, Y, hY, hXY, hX0, hY0, hXc, -, hX1, -⟩ := hc.exists_two_parts (by omega)
      have hne : X ≠ W := by
        rintro rfl
        exact hY0.ne_empty (disjoint_self.mp (hXY.symm.mono_right hY))
      exact ih #X (card_lt_card (hX.ssubset_of_ne hne)) X σ rfl hX0
        (fun h ↦ hne (hX.antisymm (h ▸ subset_univ _))) hσ hXc hX1
    -- the edges in `W` as variables
    set ρ := σ \ G.inside W with hρ
    let E := {a // a ∈ G.inside W}
    let em : E ↪ A := Function.Embedding.subtype _
    let q : Finset E → ℂ := fun T ↦ if #T = #W - 1 then φ (T.map em ∪ ρ) else 0
    have hdisj (T : Finset E) : Disjoint (T.map em) ρ := by
      rw [disjoint_left]
      intro a ha haρ
      obtain ⟨x, -, rfl⟩ := mem_map.mp ha
      exact (mem_sdiff.mp haρ).2 x.property
    have hcard : #ρ + (#W - 1) = d := by
      have h2 := card_sdiff_add_card_inter σ (G.inside W)
      rw [← hρ] at h2
      omega
    have hq : q = 0 := by
      refine eq_zero_of_lowerSum (r := #W - 1) ?_ (fun T hT ↦ ?_) (funext fun T ↦ ?_)
      · have h2 := hG W hW2 hW3
        rwa [← Fintype.card_coe] at h2
      · by_contra h2
        exact hT (ite_eq_right h2)
      · rw [lowerSum_apply, Pi.zero_apply]
        by_cases hT : #T + 1 = #W - 1
        swap
        · refine sum_eq_zero fun a ha ↦ ite_eq_right ?_
          rwa [card_insert_of_notMem (mem_compl.mp ha)]
        set τ := T.map em ∪ ρ with hτ
        have hτd : #τ + 1 = d := by
          rw [hτ, card_union_of_disjoint (hdisj T), card_map]
          omega
        have hτW : τ ∩ G.inside W = T.map em := by
          ext a
          simp only [hτ, mem_inter, mem_union]
          constructor
          · rintro ⟨h2 | h2, h3⟩
            · exact h2
            · exact absurd h3 (mem_sdiff.mp h2).2
          · intro h2
            obtain ⟨x, -, rfl⟩ := mem_map.mp h2
            exact ⟨.inl h2, x.property⟩
        have hτc : G.IsClosed τ W := fun a ha ↦ by
          rcases mem_union.mp ha with h2 | h2
          · obtain ⟨x, -, rfl⟩ := mem_map.mp h2
            have := mem_inside.mp x.property
            exact ⟨fun _ ↦ this.2, fun _ ↦ this.1⟩
          · exact hc a (mem_sdiff.mp h2).1
        obtain ⟨X, hX, Y, hY, hXY, hX0, hY0, hXc, hYc, hX1, hY1⟩ :=
          hτc.exists_two_parts (by rw [hτW, card_map]; omega)
        -- an edge that is not in `W` leaves one of the two parts as it is
        have hout (b : A) (hb : b ∈ τᶜ) (hbW : b ∉ G.inside W) : φ (insert b τ) = 0 := by
          have key (Z Z' : Finset V) (hZ : Z ⊆ W) (hZ' : Z' ⊆ W) (hZZ' : Disjoint Z Z')
              (hZ0 : Z.Nonempty) (hZ0' : Z'.Nonempty) (hZc : G.IsClosed τ Z)
              (hZ1 : #(τ ∩ G.inside Z) < #Z) (h2 : G.src b ∉ Z ∧ G.dst b ∉ Z) :
              φ (insert b τ) = 0 := by
            have hne : Z ≠ W := by
              rintro rfl
              exact hZ0'.ne_empty (disjoint_self.mp (hZZ'.symm.mono_right hZ'))
            refine ih #Z (card_lt_card (hZ.ssubset_of_ne hne)) Z _ rfl hZ0
              (fun h ↦ hne (hZ.antisymm (h ▸ subset_univ _)))
              (by rw [card_insert_of_notMem (mem_compl.mp hb), hτd]) (fun a ha ↦ ?_) ?_
            · rcases mem_insert.mp ha with rfl | ha
              · tauto
              · exact hZc a ha
            · rwa [insert_inter_of_notMem fun h ↦ h2.1 (mem_inside.mp h).1]
          rw [mem_inside] at hbW
          by_cases h2 : G.src b ∉ X ∧ G.dst b ∉ X
          · exact key X Y hX hY hXY hX0 hY0 hXc hX1 h2
          · refine key Y X hY hX hXY.symm hY0 hX0 hYc hY1 ?_
            have e1 := @hX (G.src b)
            have e2 := @hX (G.dst b)
            have e3 := @hY (G.src b)
            have e4 := @hY (G.dst b)
            have e5 : G.src b ∈ X → G.src b ∉ Y := fun h ↦ disjoint_left.mp hXY h
            have e6 : G.dst b ∈ X → G.dst b ∉ Y := fun h ↦ disjoint_left.mp hXY h
            tauto
        have h2 := hlow τ hτd
        rw [lowerSum_apply, ← sum_filter_add_sum_filter_not _ (fun b ↦ b ∈ G.inside W),
          sum_eq_zero (s := τᶜ.filter fun b ↦ b ∉ G.inside W) (fun b hb ↦
            hout b (mem_filter.mp hb).1 (mem_filter.mp hb).2), add_zero] at h2
        rw [← h2]
        refine sum_bij (fun a _ ↦ em a) (fun a ha ↦ ?_) (fun a _ b _ h ↦ em.injective h)
          (fun b hb ↦ ?_) fun a ha ↦ ?_
        · refine mem_filter.mpr ⟨mem_compl.mpr fun h ↦ mem_compl.mp ha ?_, a.property⟩
          have h3 : em a ∈ τ ∩ G.inside W := mem_inter.mpr ⟨h, a.property⟩
          rw [hτW] at h3
          exact (mem_map' em).mp h3
        · obtain ⟨hb, hbW⟩ := mem_filter.mp hb
          refine ⟨⟨b, hbW⟩, mem_compl.mpr fun h ↦ mem_compl.mp hb ?_, rfl⟩
          exact mem_union_left _ ((mem_map' em).mpr h)
        · simp only [q]
          rw [ite_eq_left (by rw [card_insert_of_notMem (mem_compl.mp ha), hT]), map_insert,
            insert_union]
    -- the configuration `σ`
    have h2 := congrFun hq ((σ ∩ G.inside W).subtype fun a ↦ a ∈ G.inside W)
    have h3 : ((σ ∩ G.inside W).subtype fun a ↦ a ∈ G.inside W).map em = σ ∩ G.inside W :=
      subtype_map_of_mem fun a ha ↦ (mem_inter.mp ha).2
    have h4 : #((σ ∩ G.inside W).subtype fun a ↦ a ∈ G.inside W) = #W - 1 := by
      rw [← card_map em, h3]
      omega
    simp only [q, h4, ite_true, h3, Pi.zero_apply] at h2
    rwa [hρ, union_comm, sdiff_union_inter] at h2

/-- **The number of spins up in a cell scar on a sparse graph**: if the star of every vertex is a
cell, every configuration on which a cell scar does not vanish has at least `|V| - 1` spins up. -/
theorem le_card_of_mem_cellScars [Fintype V] (hG : G.IsSparse) {ι : Type*} {cell : ι → Finset A}
    (hcell : ∀ v, ∃ b, cell b = G.star v) {z : ℂ} {φ : Finset A → ℂ} (h : φ ∈ cellScars cell z)
    {σ : Finset A} (hσ : φ σ ≠ 0) : Fintype.card V ≤ #σ + 1 := by
  obtain ⟨σ₀, hσ₀, hmin⟩ := exists_min_image (univ.filter fun σ ↦ φ σ ≠ 0) card
    ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
  have hσ₀ := (mem_filter.mp hσ₀).2
  have hmin (τ : Finset A) (hτ : #τ < #σ₀) : φ τ = 0 := by
    by_contra hc
    exact absurd (hmin τ (mem_filter.mpr ⟨mem_univ _, hc⟩)) (not_le.mpr hτ)
  refine le_trans ?_ (Nat.add_le_add_right (not_lt.mp fun h ↦ hσ (hmin σ h)) 1)
  by_contra hlt
  have huniv : G.IsClosed σ₀ univ := fun a _ ↦ by simp
  have h1 : G.inside (univ : Finset V) = univ := by
    ext a
    simp [mem_inside]
  obtain ⟨X, hX, Y, hY, hXY, hX0, hY0, hXc, -, hX1, -⟩ := huniv.exists_two_parts (by
    rw [h1, inter_univ, card_univ]
    omega)
  refine hσ₀ (eq_zero_of_isClosed hG (d := #σ₀) (fun v τ hτ ↦ ?_) (fun τ hτ ↦ ?_) #X X σ₀ rfl hX0
    ?_ rfl hXc hX1)
  · obtain ⟨b, hb⟩ := hcell v
    exact h.2 b τ (.inl (hb ▸ hτ))
  · have h2 := congrFun h.1 τ
    rw [flipSum_eq_add, Pi.add_apply, Pi.smul_apply, hmin τ (by omega), smul_zero] at h2
    have h3 : raiseSum φ τ = 0 := sum_eq_zero fun a _ ↦
      hmin _ (lt_of_le_of_lt (card_erase_le) (by omega))
    rwa [h3, zero_add] at h2
  · rintro rfl
    exact hY0.ne_empty (disjoint_self.mp (hXY.symm.mono_right hY))

/-- **The largest eigenvalue on a sparse graph**: there is no cell scar with an eigenvalue larger
than `|E| - 2 (|V| - 1)`. -/
theorem cellScars_eq_bot [Fintype V] (hG : G.IsSparse) {ι : Type*} {cell : ι → Finset A}
    (hcell : ∀ v, ∃ b, cell b = G.star v) {m : ℕ}
    (hm : Fintype.card A + 2 < m + 2 * Fintype.card V) : cellScars cell (m : ℂ) = ⊥ := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · exact ManyBody.cellScars_eq_bot (n := 0) (fun _ _ _ _ _ ↦ Nat.zero_le _) (by omega)
  · refine ManyBody.cellScars_eq_bot (n := Fintype.card V - 1) (fun k ψ hψ σ hσ ↦ ?_) (by omega)
    have := le_card_of_mem_cellScars hG hcell hψ hσ
    omega

end SpinGraph

end ManyBody

end
