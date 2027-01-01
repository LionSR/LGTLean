/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EulerianExact

/-!
# The number of independent valence bond states of a 4-edge-connected graph

Let the spins sit on the edges of a 4-regular multigraph, and let every vertex carry the singlet of
its two incoming edges in an Eulerian orientation. If the graph is 4-edge-connected, the relations
of `LGTLean/Net/EulerianRelations.lean` are all relations between these states
(`ManyBody.EulerianState.isExact`). So the dimension of their span is the number of the Eulerian
orientations minus `|V| + 2` (`ManyBody.EulerianState.finrank_span_ket_add_eq`).

For the checkerboard lattice on an `a × b` torus with `a, b ≥ 2` this is the number of the
six-vertex configurations minus `a b + 2` (`ManyBody.EulerianState.finrank_span_ket_torus_add_eq`),
for example `18 - 6 = 12` on the `2 × 2` torus. This answers the question left open in
arXiv:2607.15813v1 (`combined_RVB.tex`, line 284) whether the number of independent states is
"outright equal" to the number of these configurations, and it explains the rank "slightly smaller"
than expected that was found there for small lattices (line 417).

The condition on the connectivity cannot be left out: two copies of `K₅` without an edge, joined by
two edges, have 46 relations by computer, and `|V| + 2 = 12`.

## Proof

Write a relation as `Σ_S ε S f(S) |S⟩ = 0`. It has to be shown that `f` is affine. This is an
induction on the number of vertices. By `exists_admissible` every vertex can be split in two ways
such that the split graph is 4-edge-connected, so `f` is affine on the orientations that pass
through the vertex in one of these two ways (`affine_on_passes`). Every orientation does. The two
affine functions have to be compared.

* *At least four vertices* (`linear_const_of_four_le`). The affine functions for two different
  vertices agree on the orientations that pass through both, and these exist and span the flows that
  do. So the difference `γ` of the linear parts at a vertex `v` vanishes on a flow that passes
  through `v` in both ways and through another vertex in one of its two ways. By a count of
  dimensions there is a flow `z ≠ 0` that passes through `v` in both ways, with `γ(z) = 0` and
  `z = 0` at one edge. If `γ` is not zero on the flows that pass through `v` in both ways, a
  multiple of `z` corrects any of them, unless `z` itself passes through every other vertex in both
  ways. But then the absolute value of `z` is the same on all edges, and `z = 0`.
* *Three vertices* (`linear_const_of_three`). There are at most two orientations for which two given
  edges point to the vertex. If the functions do not fit, there is a relation between the states of
  one orientation and its reversal, and these are independent.
* *Two vertices.* There is only one such orientation. *One vertex*: this is a computation.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.EulerianState.isExact`: all relations are affine.
* `ManyBody.EulerianState.finrank_span_ket_add_eq`: the count for 4-edge-connected graphs.
* `ManyBody.EulerianState.finrank_span_ket_torus_add_eq`: the count for the checkerboard lattice.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

open LGT (flipDir complexSign)

open PolygonCell

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {ends : E → Bool → V} {v : V} {x : Fin 4 → E × Bool}

/-! ### One vertex -/

theorem exists_ket_ne_zero [LinearOrder E] {S : E → Bool} (hS : IsBalanced ends S) :
    ∃ σ, ket ends S σ ≠ 0 := by
  obtain ⟨φ, h1, h2⟩ := hS.exists_equiv
  refine ⟨fun e ↦ (φ.symm e).2, ?_⟩
  rw [ket_eq_prod φ h1 h2]
  exact prod_ne_zero_iff.mpr fun v _ ↦ by simp [singlet]

/-- **For one vertex all relations are affine.** -/
theorem isExact_of_subsingleton [LinearOrder E] [Subsingleton V] [Nonempty V]
    (hE : Fintype.card E = 2) : IsExact ends := by
  classical
  intro ε hε c hc
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a, b, hab, huniv⟩ := card_eq_two.mp (show #(univ : Finset E) = 2 by rwa [card_univ])
  have hex (e : E) : e = a ∨ e = b := by
    have := huniv ▸ mem_univ e
    simpa using this
  have hbal (S : E → Bool) : IsBalanced ends S := fun w ↦ by
    rw [filter_true_of_mem fun e _ ↦ Subsingleton.elim _ _, card_univ, hE]
  have hket (S S' : E → Bool) : ket ends S = ket ends S' := by
    funext σ
    refine prod_congr rfl fun w _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp [Subsingleton.elim (ends p.1 (S p.1)) w, Subsingleton.elim (ends p.2 (S p.2)) w,
      Subsingleton.elim (ends p.1 (S' p.1)) w, Subsingleton.elim (ends p.2 (S' p.2)) w]
  set g : Bool → Bool → E → Bool := fun s t e ↦ if e = a then s else t with hg
  have hgS (S : E → Bool) : g (S a) (S b) = S := by
    funext e
    rcases hex e with rfl | rfl
    · simp [hg]
    · simp [hg, hab.symm]
  -- a relation says that the sum of the coefficients is zero
  have hsum (c : (E → Bool) → ℂ) (hc : IsRelation ends c) :
      c (g true true) + c (g true false) + (c (g false true) + c (g false false)) = 0 := by
    obtain ⟨σ, hσ⟩ := exists_ket_ne_zero (hbal fun _ ↦ true)
    have h1 := congrFun hc σ
    rw [filter_true_of_mem fun S _ ↦ hbal S] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hket _ fun _ ↦ true, ← sum_mul] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right hσ
    have h3 : ∑ S, c S = ∑ p : Bool × Bool, c (g p.1 p.2) := by
      refine sum_nbij' (fun S ↦ (S a, S b)) (fun p ↦ g p.1 p.2) (by simp) (by simp)
        (fun S _ ↦ hgS S) (fun p _ ↦ ?_) fun S _ ↦ by rw [hgS]
      simp [hg, hab.symm]
    rw [h3, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h2
    exact h2
  have haff (α : ℂ) (β : E → ℂ) (S : E → Bool) :
      affine α β S = α + β a * complexSign (S a) + β b * complexSign (S b) := by
    rw [affine, huniv, sum_pair hab]
    ring
  have ga (s t : Bool) : g s t a = s := by simp [hg]
  have gb (s t : Bool) : g s t b = t := by simp [hg, hab.symm]
  have e0 := hsum _ (hε.2 1 0)
  have e1 := hsum _ (hε.2 0 (Pi.single a 1))
  have e2 := hsum _ (hε.2 0 (Pi.single b 1))
  have e3 := hsum c hc
  simp only [haff, ga, gb, Pi.zero_apply, zero_mul, add_zero, mul_one, zero_add,
    Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm, one_mul, complexSign,
    ite_true, Bool.false_eq_true, ite_false] at e0 e1 e2
  set u := ε (g true true) with hu
  have k1 : ε (g true false) = -u := by linear_combination (e0 + e1) / 2
  have k2 : ε (g false true) = -u := by linear_combination (e0 + e2) / 2
  have k3 : ε (g false false) = u := by linear_combination -(e1 + e2) / 2
  have k4 : u * u = 1 := hε.mul_self _
  refine ⟨u * (c (g true true) - c (g true false) - c (g false true) + c (g false false)) / 4,
    fun e ↦ if e = a then
      u * (c (g true true) - c (g true false) + c (g false true) - c (g false false)) / 4
      else u * (c (g true true) + c (g true false) - c (g false true) - c (g false false)) / 4,
    fun S _ ↦ ?_⟩
  rw [← hgS S, haff, ga, gb]
  simp only [ite_true, hab.symm, ite_false]
  cases S a <;> cases S b <;>
    simp only [k1, k2, k3, ← hu, complexSign, ite_true, Bool.false_eq_true, ite_false]
  · linear_combination (c (g true true) + c (g true false) + c (g false true) -
      3 * c (g false false)) / 4 * k4 + e3 / 4
  · linear_combination (c (g true true) + c (g true false) - 3 * c (g false true) +
      c (g false false)) / 4 * k4 + e3 / 4
  · linear_combination (c (g true true) - 3 * c (g true false) + c (g false true) +
      c (g false false)) / 4 * k4 + e3 / 4
  · linear_combination -(3 * c (g true true) - c (g true false) - c (g false true) -
      c (g false false)) / 4 * k4 + e3 / 4

/-! ### The two splittings at a vertex -/

omit [Fintype V] in
theorem card_star_eq_two [DecidableEq E] (h : Star ends v x) {S : E → Bool}
    (hS : IsBalanced ends S) : #{k | S (x k).1 = (x k).2} = 2 := by
  rw [← hS v]
  refine card_bij (fun k _ ↦ (x k).1) (fun k hk ↦ ?_) (fun j _ k _ hjk ↦ h.edge_injective hjk)
    fun e he ↦ ?_
  · have hk := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [hk]; exact h.at_eq k⟩
  · have he := (mem_filter.mp he).2
    obtain ⟨k, hk⟩ := (h.at_iff (e, S e)).mp he
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, by rw [← hk]⟩, by rw [← hk]⟩

/-- The edge ends `0`, `2` point to the vertex, and `1`, `3` do not. -/
def IsCross (x : Fin 4 → E × Bool) (S : E → Bool) : Prop :=
  (S (x 0).1 = (x 0).2 ∧ S (x 2).1 = (x 2).2) ∧ ¬ S (x 1).1 = (x 1).2 ∧ ¬ S (x 3).1 = (x 3).2

omit [Fintype V] in
theorem passes_or [DecidableEq E] (h : Star ends v x) {S : E → Bool} (hS : IsBalanced ends S) :
    Passes (x ∘ permB) S ∨
      Passes (x ∘ permC) S ∧ (IsCross x S ∨ IsCross x fun e ↦ !S e) := by
  have h1 := card_star_eq_two h hS
  have key : ∀ p : Fin 4 → Bool, #{k | p k = true} = 2 →
      (∀ i, p (permB (slot i true)) = true ↔ ¬ p (permB (slot i false)) = true) ∨
      (∀ i, p (permC (slot i true)) = true ↔ ¬ p (permC (slot i false)) = true) ∧
        (((p 0 = true ∧ p 2 = true) ∧ ¬ p 1 = true ∧ ¬ p 3 = true) ∨
          ((¬ p 0 = true ∧ ¬ p 2 = true) ∧ p 1 = true ∧ p 3 = true)) := by decide
  have h2 := key (fun k ↦ decide (S (x k).1 = (x k).2)) (by simpa using h1)
  simp only [decide_eq_true_eq] at h2
  refine h2.imp id fun h3 ↦ ⟨h3.1, h3.2.imp id fun h5 ↦ ?_⟩
  have h6 (k : Fin 4) : (!S (x k).1) = (x k).2 ↔ ¬ S (x k).1 = (x k).2 := by
    cases S (x k).1 <;> cases (x k).2 <;> simp
  simp only [IsCross, h6, not_not]
  exact h5

/-- The sum of a flow at the edge ends `0` and `2`. -/
def crossLinear (x : Fin 4 → E × Bool) [DecidableEq E] : E → ℂ :=
  Pi.single (x 0).1 (complexSign (x 0).2) + Pi.single (x 2).1 (complexSign (x 2).2)

omit [Fintype V] [DecidableEq V] in
theorem sum_crossLinear [DecidableEq E] (z : E → ℂ) :
    ∑ e, crossLinear x e * z e = onEnds z (x 0) + onEnds z (x 2) := by
  simp only [crossLinear, Pi.add_apply, add_mul, sum_add_distrib]
  rw [sum_eq_single (x 0).1 (fun e _ he ↦ by rw [Pi.single_eq_of_ne he, zero_mul]) (by simp),
    sum_eq_single (x 2).1 (fun e _ he ↦ by rw [Pi.single_eq_of_ne he, zero_mul]) (by simp),
    Pi.single_eq_same, Pi.single_eq_same, onEnds, onEnds]
  ring

omit [Fintype V] [DecidableEq V] in
theorem affine_add (α : ℂ) (β β' : E → ℂ) (κ : ℂ) (S : E → Bool) :
    affine α (fun e ↦ β e + κ * β' e) S = affine α β S + κ * ∑ e, β' e * complexSign (S e) := by
  rw [affine, affine, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun e _ ↦ by ring

omit [Fintype V] in
/-- The difference between a relation and an affine function made of two affine functions for the
two splittings at a vertex. -/
theorem residual [LinearOrder E] (h : Star ends v x)
    {ε c : (E → Bool) → ℂ} {α : ℂ} {β γ : E → ℂ}
    (hB : ∀ S, IsBalanced ends S → Passes (x ∘ permB) S → c S = ε S * affine α β S)
    (hC : ∀ S, IsBalanced ends S → Passes (x ∘ permC) S → c S = ε S * affine α γ S)
    (κ : ℂ) {S : E → Bool} (hS : IsBalanced ends S) :
    (Passes (x ∘ permB) S ∧ c S = ε S * affine α (fun e ↦ β e + κ / 2 * crossLinear x e) S) ∨
      (IsCross x S ∧ c S = ε S * (affine α (fun e ↦ β e + κ / 2 * crossLinear x e) S +
        (∑ e, (γ e - β e) * complexSign (S e) - κ))) ∨
      (IsCross x (fun e ↦ !S e) ∧ c S = ε S *
        (affine α (fun e ↦ β e + κ / 2 * crossLinear x e) S -
          (∑ e, (γ e - β e) * complexSign (!S e) - κ))) := by
  have hd (S : E → Bool) : affine α γ S = affine α β S + ∑ e, (γ e - β e) * complexSign (S e) := by
    rw [affine, affine, add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun e _ ↦ by ring
  rw [affine_add, sum_crossLinear, onEnds_dir, onEnds_dir]
  rcases passes_or h hS with h1 | ⟨h1, h2 | h2⟩
  · refine Or.inl ⟨h1, ?_⟩
    rw [hB S hS h1]
    have h3 := h1 false
    have h5 : permB (slot false true) = 0 := by decide
    have h6 : permB (slot false false) = 2 := by decide
    simp only [Function.comp_apply, h5, h6] at h3
    by_cases h7 : S (x 2).1 = (x 2).2 <;> simp [h3, h7]
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    rw [hC S hS h1, hd, ite_eq_left h2.1.1, ite_eq_left h2.1.2]
    ring
  · refine Or.inr (Or.inr ⟨h2, ?_⟩)
    have h5 : ∑ e, (γ e - β e) * complexSign (S e) = -∑ e, (γ e - β e) * complexSign (!S e) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e _ ↦ by cases S e <;> simp [complexSign]
    have h6 (k : Fin 4) (hk : (!S (x k).1) = (x k).2) : ¬ S (x k).1 = (x k).2 := by
      revert hk
      cases S (x k).1 <;> cases (x k).2 <;> simp
    rw [hC S hS h1, hd, h5, ite_eq_right (h6 0 h2.1.1), ite_eq_right (h6 2 h2.1.2)]
    ring

omit [Fintype V] in
/-- **The gluing.** Two affine functions, for the two splittings at a vertex, with the same constant
are parts of one affine function, if the difference of the linear parts is constant on the
orientations for which the edge ends `0`, `2` point to the vertex. -/
theorem exists_affine_of_const [LinearOrder E] (h : Star ends v x) (h4 : IsFourRegular ends)
    {ε c : (E → Bool) → ℂ} {α : ℂ} {β γ : E → ℂ}
    (hB : ∀ S, IsBalanced ends S → Passes (x ∘ permB) S → c S = ε S * affine α β S)
    (hC : ∀ S, IsBalanced ends S → Passes (x ∘ permC) S → c S = ε S * affine α γ S)
    (hκ : ∀ S S', IsBalanced ends S → IsBalanced ends S' → IsCross x S → IsCross x S' →
      ∑ e, (γ e - β e) * complexSign (S e) = ∑ e, (γ e - β e) * complexSign (S' e)) :
    ∃ α β, ∀ S, IsBalanced ends S → c S = ε S * affine α β S := by
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ S, IsBalanced ends S → IsCross x S →
      ∑ e, (γ e - β e) * complexSign (S e) = κ := by
    by_cases hex : ∃ S, IsBalanced ends S ∧ IsCross x S
    · obtain ⟨S₀, h1, h2⟩ := hex
      exact ⟨_, fun S hS hx ↦ hκ S S₀ hS h1 hx h2⟩
    · exact ⟨0, fun S hS hx ↦ absurd ⟨S, hS, hx⟩ hex⟩
  refine ⟨α, fun e ↦ β e + κ / 2 * crossLinear x e, fun S hS ↦ ?_⟩
  rcases residual h hB hC κ hS with ⟨-, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩
  · exact h1
  · rw [h1, hκ S hS h2, sub_self, add_zero]
  · rw [h1, hκ _ (hS.not h4) h2, sub_self, sub_zero]

/-! ### Two vertices at once -/

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The edge ends at another vertex, in the split graph. -/
theorem exists_star_split [Fintype (Away x ⊕ Bool)] (h : Star ends v x)
    (hl : ∀ d, at' (splitEnds h) (flipDir d) ≠ at' (splitEnds h) d) {w : V} (hw : w ≠ v)
    {y : Fin 4 → E × Bool} (hy : Star ends w y) :
    ∃ y', Star (splitEnds h) ⟨w, hw⟩ y' ∧ ∀ k, oldEnd x (y' k) = y k := by
  classical
  have h1 (k : Fin 4) : ∃ d, oldEnd x d = y k := exists_oldEnd h (by rw [hy.at_eq]; exact hw)
  choose y' h2 using h1
  have h3 (k : Fin 4) : at' (splitEnds h) (y' k) = ⟨w, hw⟩ :=
    Subtype.ext (by rw [← at'_oldEnd, h2, hy.at_eq])
  refine ⟨y', ⟨fun j k hjk ↦ ?_, fun d ↦ ⟨fun hd ↦ ?_, ?_⟩⟩, h2⟩
  · by_cases h5 : y' j = y' k
    · exact hy.edge_injective (congrArg Prod.fst ((h2 j).symm.trans ((congrArg _ h5).trans (h2 k))))
    · exfalso
      have h6 : y' k = flipDir (y' j) := by
        have hjk : (y' j).1 = (y' k).1 := hjk
        rcases h7 : y' j with ⟨a, b⟩
        rcases h8 : y' k with ⟨a', b'⟩
        rw [h7, h8] at hjk h5
        obtain rfl : a = a' := hjk
        have : b' = !b := by
          revert h5
          cases b <;> cases b' <;> simp
        rw [this]
        rfl
      exact hl (y' j) (by rw [← h6, h3, h3])
  · obtain ⟨k, hk⟩ := (hy.at_iff (oldEnd x d)).mp (by rw [at'_oldEnd h, hd])
    exact ⟨k, oldEnd_injective h (by rw [hk, h2])⟩
  · rintro ⟨k, rfl⟩
    exact h3 k

/-- **An affine function that vanishes on the orientations that pass through two vertices.** -/
theorem eq_zero_of_affine_two [Fintype (Away x ⊕ Bool)] (h : Star ends v x)
    (h4 : IsFourRegular ends) (hc : IsFourEdgeConnected (splitEnds h))
    [Nontrivial {w // w ≠ v}] {w : V} (hw : w ≠ v) {y : Fin 4 → E × Bool} (hy : Star ends w y)
    {α : ℂ} {β : E → ℂ}
    (h0 : ∀ S, IsBalanced ends S → Passes x S → Passes y S → affine α β S = 0) :
    α = 0 ∧ ∀ z, IsFlow ends z → IsPaired x z → IsPaired y z → ∑ e, β e * z e = 0 := by
  classical
  have h4' := isFourRegular_split h h4
  obtain ⟨y', hy', hold⟩ := exists_star_split h (hc.far_ne h4') hw hy
  have : Fintype (Away y' ⊕ Bool) := Fintype.ofFinite _
  have key {z : E → ℂ} (hz : IsPaired x z) : IsPaired y' (restrictFlow x z) ↔ IsPaired y z := by
    refine forall_congr' fun i ↦ ?_
    rw [onEnds_restrictFlow hz, onEnds_restrictFlow hz, hold, hold]
  obtain ⟨h1, h2⟩ := eq_zero_of_affine_passes hy' h4' (isConnected_split hy' hc) (α := α)
    (β := restrictLinear x β) fun S hS hp ↦ by
      rw [affine_restrictLinear h]
      refine h0 _ (hS.extend h) (passes_extend h S) ?_
      rw [← isPaired_dir_iff, ← key (isPaired_dir_iff.mpr (passes_extend h S)),
        restrictFlow_extend, isPaired_dir_iff]
      exact hp
  refine ⟨h1, fun z hz hx hy ↦ ?_⟩
  rw [← sum_restrictLinear h β hx]
  exact h2 _ (isFlow_restrictFlow h hx hz) ((key hx).mpr hy)

/-! ### At least four vertices -/

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A flow that is paired in two ways at a vertex and vanishes at one edge end vanishes at all. -/
theorem onEnds_eq_zero {y : Fin 4 → E × Bool} {z : E → ℂ} (hB : IsPaired (y ∘ permB) z)
    (hC : IsPaired (y ∘ permC) z) {k : Fin 4} (hk : onEnds z (y k) = 0) (j : Fin 4) :
    onEnds z (y j) = 0 := by
  have b0 := hB false
  have b1 := hB true
  have c0 := hC false
  have c1 := hC true
  have e : permB (slot false true) = 0 ∧ permB (slot false false) = 2 ∧
      permB (slot true true) = 1 ∧ permB (slot true false) = 3 ∧ permC (slot false true) = 0 ∧
      permC (slot false false) = 3 ∧ permC (slot true true) = 1 ∧ permC (slot true false) = 2 := by
    decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  simp only [Function.comp_apply, e1, e2, e3, e4, e5, e6, e7, e8] at b0 b1 c0 c1
  have h0 : onEnds z (y 0) = 0 := by
    fin_cases k
    · exact hk
    · have hk : onEnds z (y 1) = 0 := hk
      linear_combination c0 - b1 + hk
    · have hk : onEnds z (y 2) = 0 := hk
      linear_combination b0 - hk
    · have hk : onEnds z (y 3) = 0 := hk
      linear_combination c0 - hk
  have h2 : onEnds z (y 2) = 0 := by linear_combination b0 - h0
  have h3 : onEnds z (y 3) = 0 := by linear_combination c0 - h0
  have h1 : onEnds z (y 1) = 0 := by linear_combination b1 - h3
  fin_cases j
  exacts [h0, h1, h2, h3]

omit [Fintype V] in
theorem card_edges [Fintype V] (h4 : IsFourRegular ends) :
    Fintype.card E = 2 * Fintype.card V := by
  classical
  have h5 := card_eq_sum_card_fiberwise (s := (univ : Finset (E × Bool))) (t := univ)
    (f := at' ends) fun _ _ ↦ mem_univ _
  rw [sum_congr rfl fun v _ ↦ h4 v, sum_const, card_univ, card_univ, Fintype.card_prod,
    Fintype.card_bool, smul_eq_mul] at h5
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A flow that vanishes at one edge and is paired in two ways at every vertex is zero. -/
theorem flow_eq_zero (hc : IsConnected ends) {z : E → ℂ}
    (hz : ∀ w, ∃ y, Star ends w y ∧ IsPaired (y ∘ permB) z ∧ IsPaired (y ∘ permC) z) {e₀ : E}
    (h0 : z e₀ = 0) : z = 0 := by
  have key (w : V) (d : E × Bool) (hd : at' ends d = w) (hd0 : onEnds z d = 0) (d' : E × Bool)
      (hd' : at' ends d' = w) : onEnds z d' = 0 := by
    obtain ⟨y, hy, hB, hC⟩ := hz w
    obtain ⟨k, rfl⟩ := (hy.at_iff d).mp hd
    obtain ⟨j, rfl⟩ := (hy.at_iff d').mp hd'
    exact onEnds_eq_zero hB hC hd0 j
  have hall (w : V) : ∀ d, at' ends d = w → onEnds z d = 0 := by
    induction hc (ends e₀ true) w with
    | refl => exact key _ (e₀, true) rfl (by simp [onEnds, h0])
    | tail _ h ih =>
      obtain ⟨d, h1, h2⟩ := h
      exact key _ (flipDir d) h2 (by rw [onEnds_flip, ih d h1, neg_zero])
  funext e
  have := hall _ (e, true) rfl
  simpa [onEnds, complexSign] using this

/-- **For at least four vertices the linear parts for the two splittings differ by a constant** on
the orientations for which the edge ends `0`, `2` point to the vertex. -/
theorem linear_const_of_four_le (h4 : IsFourRegular ends) (hc : IsConnected ends)
    (hV : 4 ≤ Fintype.card V) (h : Star ends v x) {γ : E → ℂ}
    (hγ : ∀ w, w ≠ v → ∃ y, Star ends w y ∧
      (∀ z, IsFlow ends z → IsPaired (x ∘ permB) z → IsPaired (x ∘ permC) z →
        IsPaired (y ∘ permB) z → ∑ e, γ e * z e = 0) ∧
      ∀ z, IsFlow ends z → IsPaired (x ∘ permB) z → IsPaired (x ∘ permC) z →
        IsPaired (y ∘ permC) z → ∑ e, γ e * z e = 0)
    {S S' : E → Bool} (hS : IsBalanced ends S) (hS' : IsBalanced ends S') (hx : IsCross x S)
    (hx' : IsCross x S') : ∑ e, γ e * complexSign (S e) = ∑ e, γ e * complexSign (S' e) := by
  classical
  by_contra hne
  have e : permB (slot false true) = 0 ∧ permB (slot false false) = 2 ∧
      permB (slot true true) = 1 ∧ permB (slot true false) = 3 ∧ permC (slot false true) = 0 ∧
      permC (slot false false) = 3 ∧ permC (slot true true) = 1 ∧ permC (slot true false) = 2 := by
    decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  -- a pairing follows from the first pair and the flow equation
  have pairB {w : V} {y : Fin 4 → E × Bool} (hy : Star ends w y) {z : E → ℂ}
      (hf : ∑ d : E × Bool with at' ends d = w, onEnds z d = 0)
      (h1 : onEnds z (y 0) + onEnds z (y 2) = 0) : IsPaired (y ∘ permB) z := by
    rw [sum_at_star hy, Fin.sum_univ_four] at hf
    intro i
    cases i
    · simpa only [Function.comp_apply, e1, e2] using h1
    · simp only [Function.comp_apply, e3, e4]
      linear_combination hf - h1
  have pairC {w : V} {y : Fin 4 → E × Bool} (hy : Star ends w y) {z : E → ℂ}
      (hf : ∑ d : E × Bool with at' ends d = w, onEnds z d = 0)
      (h1 : onEnds z (y 0) + onEnds z (y 3) = 0) : IsPaired (y ∘ permC) z := by
    rw [sum_at_star hy, Fin.sum_univ_four] at hf
    intro i
    cases i
    · simpa only [Function.comp_apply, e5, e6] using h1
    · simp only [Function.comp_apply, e7, e8]
      linear_combination hf - h1
  -- the difference of the two orientations
  set z₀ : E → ℂ := fun e ↦ complexSign (S e) - complexSign (S' e) with hz₀
  have on_sub (a b : ℂ) (z z' : E → ℂ) (d : E × Bool) :
      onEnds (fun e ↦ a * z e - b * z' e) d = a * onEnds z d - b * onEnds z' d := by
    simp only [onEnds]
    ring
  have hz₀' : z₀ = fun e ↦ 1 * complexSign (S e) - 1 * complexSign (S' e) := by simp [hz₀]
  have flow_sub (a b : ℂ) {z z' : E → ℂ} (hz : IsFlow ends z) (hz' : IsFlow ends z') :
      IsFlow ends fun e ↦ a * z e - b * z' e := fun w ↦ by
    simp only [on_sub, sum_sub_distrib, ← mul_sum, hz w, hz' w]
    ring
  have pair_sub (a b : ℂ) {y : Fin 4 → E × Bool} {z z' : E → ℂ} (hz : IsPaired y z)
      (hz' : IsPaired y z') : IsPaired y fun e ↦ a * z e - b * z' e := fun i ↦ by
    rw [on_sub, on_sub]
    linear_combination a * hz i - b * hz' i
  have f₀ : IsFlow ends z₀ := hz₀' ▸ flow_sub 1 1 (isFlow_dir h4 hS) (isFlow_dir h4 hS')
  have s₀ (k : Fin 4) : onEnds z₀ (x k) = 0 := by
    rw [hz₀', on_sub, onEnds_dir, onEnds_dir]
    obtain ⟨⟨a0, a2⟩, a1, a3⟩ := hx
    obtain ⟨⟨b0, b2⟩, b1, b3⟩ := hx'
    fin_cases k <;> simp [a0, a1, a2, a3, b0, b1, b2, b3]
  have hB₀ : IsPaired (x ∘ permB) z₀ := fun i ↦ by simp [s₀]
  have hC₀ : IsPaired (x ∘ permC) z₀ := fun i ↦ by simp [s₀]
  have g₀ : ∑ e, γ e * z₀ e ≠ 0 := by
    simpa [hz₀, mul_sub, sum_sub_distrib, sub_eq_zero] using hne
  -- a nonzero flow on which everything vanishes
  obtain ⟨z, hz0, hzf, hz1, hz2, hz3, hz4⟩ : ∃ z : E → ℂ, z ≠ 0 ∧ IsFlow ends z ∧
      onEnds z (x 0) + onEnds z (x 2) = 0 ∧ onEnds z (x 0) + onEnds z (x 3) = 0 ∧
      ∑ e, γ e * z e = 0 ∧ z (x 0).1 = 0 := by
    set Φ : (E → ℂ) →ₗ[ℂ] ({w // w ≠ v} → ℂ) × (Fin 4 → ℂ) :=
      { toFun := fun z ↦ (fun w ↦ ∑ d : E × Bool with at' ends d = w.1, onEnds z d,
          ![onEnds z (x 0) + onEnds z (x 2), onEnds z (x 0) + onEnds z (x 3),
            ∑ e, γ e * z e, z (x 0).1])
        map_add' := fun z z' ↦ by
          ext k
          · simp [onEnds, add_mul, sum_add_distrib]
          · fin_cases k <;> simp [onEnds, add_mul, mul_add, sum_add_distrib] <;> ring
        map_smul' := fun a z ↦ by
          ext k
          · simp [onEnds, mul_assoc, mul_sum]
          · fin_cases k
            · simp [onEnds]
              ring
            · simp [onEnds]
              ring
            · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_snd, RingHom.id_apply]
              simp [mul_sum]
              exact sum_congr rfl fun e _ ↦ by ring
            · simp } with hΦ
    have hlt : Module.finrank ℂ (({w // w ≠ v} → ℂ) × (Fin 4 → ℂ)) < Module.finrank ℂ (E → ℂ) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        card_edges h4]
      have h5 : Fintype.card {w // w ≠ v} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hlt
      (f := Φ))
    have hz := LinearMap.mem_ker.mp hz
    have h5 (w : V) (hw : w ≠ v) : ∑ d : E × Bool with at' ends d = w, onEnds z d = 0 :=
      congrFun (congrArg Prod.fst hz) ⟨w, hw⟩
    have h6 (k : Fin 4) := congrFun (congrArg Prod.snd hz) k
    refine ⟨z, hz0, fun w ↦ ?_, h6 0, h6 1, h6 2, h6 3⟩
    by_cases hw : w = v
    · subst hw
      have h7 : ∑ d, onEnds z d = 0 := by
        rw [Fintype.sum_prod_type]
        exact sum_eq_zero fun e _ ↦ by simp [onEnds, complexSign]
      rw [← sum_fiberwise univ (at' ends)] at h7
      rwa [sum_eq_single w (fun w' _ hw' ↦ h5 w' hw') (by simp)] at h7
    · exact h5 w hw
  have hBz := pairB h (hzf v) hz1
  have hCz := pairC h (hzf v) hz2
  refine hz0 (flow_eq_zero hc (fun w ↦ ?_) hz4)
  by_cases hw : w = v
  · subst hw
    exact ⟨x, h, hBz, hCz⟩
  obtain ⟨y, hy, g1, g2⟩ := hγ w hw
  -- if the sum over the first pair is not zero, `z₀` can be corrected by a multiple of `z`
  refine ⟨y, hy, pairB hy (hzf w) ?_, pairC hy (hzf w) ?_⟩
  · by_contra hm
    set m := onEnds z (y 0) + onEnds z (y 2)
    set t := (onEnds z₀ (y 0) + onEnds z₀ (y 2)) / m with ht
    have h5 := g1 _ (flow_sub 1 t f₀ hzf) (pair_sub 1 t hB₀ hBz) (pair_sub 1 t hC₀ hCz)
      (pairB hy (flow_sub 1 t f₀ hzf w) (by
        rw [on_sub, on_sub]
        have : t * m = onEnds z₀ (y 0) + onEnds z₀ (y 2) := div_mul_cancel₀ _ hm
        linear_combination -this))
    apply g₀
    rw [← h5]
    simp only [mul_sub, sum_sub_distrib, one_mul]
    have h6 : ∑ e, γ e * (t * z e) = t * ∑ e, γ e * z e := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h6, hz3]
    ring
  · by_contra hm
    set m := onEnds z (y 0) + onEnds z (y 3)
    set t := (onEnds z₀ (y 0) + onEnds z₀ (y 3)) / m with ht
    have h5 := g2 _ (flow_sub 1 t f₀ hzf) (pair_sub 1 t hB₀ hBz) (pair_sub 1 t hC₀ hCz)
      (pairC hy (flow_sub 1 t f₀ hzf w) (by
        rw [on_sub, on_sub]
        have : t * m = onEnds z₀ (y 0) + onEnds z₀ (y 3) := div_mul_cancel₀ _ hm
        linear_combination -this))
    apply g₀
    rw [← h5]
    simp only [mul_sub, sum_sub_distrib, one_mul]
    have h6 : ∑ e, γ e * (t * z e) = t * ∑ e, γ e * z e := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h6, hz3]
    ring

/-! ### Two and three vertices -/

omit [Fintype V] in
/-- Two balanced orientations cannot differ at one edge only. -/
theorem eq_of_agree {S T : E → Bool} (hS : IsBalanced ends S) (hT : IsBalanced ends T) {e₀ : E}
    (hl : ends e₀ true ≠ ends e₀ false) (h : ∀ e, e ≠ e₀ → S e = T e) : S e₀ = T e₀ := by
  classical
  by_contra hne
  have h1 : ({e | ends e (T e) = ends e₀ (S e₀)} : Finset E) ⊆
      ({e | ends e (S e) = ends e₀ (S e₀)} : Finset E).erase e₀ := by
    intro e he
    have he := (mem_filter.mp he).2
    refine mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      revert he hne hl
      cases S e <;> cases T e <;> simp_all [eq_comm]
    · by_cases h2 : e = e₀
      · subst h2
        exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, by rw [h e h2]; exact he⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem (by simp)] at h2
  have h3 := hT (ends e₀ (S e₀))
  have h5 := hS (ends e₀ (S e₀))
  rw [h3, h5] at h2
  omega

/-- For an orientation and two edges that point to different vertices there are spins for which its
state is not zero, while the spins on the two edges are equal. -/
theorem exists_spins [LinearOrder E] {S : E → Bool} (hS : IsBalanced ends S) {e e' : E}
    (he : ends e (S e) ≠ ends e' (S e')) : ∃ σ, ket ends S σ ≠ 0 ∧ σ e = σ e' := by
  obtain ⟨φ, h1, h2⟩ := hS.exists_equiv
  have h3 (e : E) : (φ.symm e).1 = ends e (S e) := by
    have := h1 (φ.symm e).1 (φ.symm e).2
    simpa using this.symm
  refine ⟨fun a ↦ xor (φ.symm a).2
    (if (φ.symm a).1 = ends e (S e) then (φ.symm e).2 else (φ.symm e').2), ?_, ?_⟩
  · rw [ket_eq_prod φ h1 h2]
    refine prod_ne_zero_iff.mpr fun v _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    generalize (if v = ends e (S e) then (φ.symm e).2 else (φ.symm e').2) = b
    cases b <;> simp [singlet]
  · simp only [h3, ite_true, he.symm, ite_false]
    simp

omit [Fintype E] in
theorem subsingleton_ne (hV : Fintype.card V = 2) {w w' : V} (hw : w ≠ v) (hw' : w' ≠ v) :
    w = w' := by
  by_contra h
  have := card_le_univ ({v, w, w'} : Finset V)
  rw [card_insert_of_notMem (by simp [hw.symm, hw'.symm]), card_pair h, hV] at this
  omega

omit [Fintype E] in
/-- For two vertices all edges end at both. -/
theorem exists_star_edge (hV : Fintype.card V = 2) (h : Star ends v x)
    (hl : ∀ d, at' ends (flipDir d) ≠ at' ends d) (e : E) : ∃ k, e = (x k).1 := by
  rcases cases_edge h e with ⟨e', rfl⟩ | hk
  · exfalso
    have h1 (b : Bool) : ends e'.1 b ≠ v := (splitEnds h (Sum.inl e') b).2
    exact hl (e'.1, true) (subsingleton_ne hV (h1 false) (h1 true))
  · exact hk

/-- For two vertices there is an orientation that passes in both ways. -/
theorem exists_passes_both [DecidableEq E] (hV : Fintype.card V = 2) (h : Star ends v x)
    (hl : ∀ d, at' ends (flipDir d) ≠ at' ends d) :
    ∃ S, IsBalanced ends S ∧ Passes (x ∘ permB) S ∧ Passes (x ∘ permC) S := by
  set S : E → Bool := glueStar h (fun _ ↦ true)
    fun k ↦ if k = 0 ∨ k = 1 then (x k).2 else !(x k).2 with hS
  have h1 (k : Fin 4) : S (x k).1 = if k = 0 ∨ k = 1 then (x k).2 else !(x k).2 :=
    glueStar_star _ _ _ _
  have h2 (k : Fin 4) : S (x k).1 = (x k).2 ↔ k = 0 ∨ k = 1 := by
    rw [h1]
    split_ifs with h3 <;> simp [h3]
  have h3 (k : Fin 4) : ends (x k).1 (S (x k).1) = v ↔ k = 0 ∨ k = 1 := by
    rw [h1]
    split_ifs with h3
    · simp only [h3, iff_true]
      exact h.at_eq k
    · simp only [h3, iff_false]
      exact h.far_ne k
  refine ⟨S, fun w ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h5 : ({e | ends e (S e) = w} : Finset E) =
        (if w = v then ({0, 1} : Finset (Fin 4)) else {2, 3}).image fun k ↦ (x k).1 := by
      ext e
      obtain ⟨k, rfl⟩ := exists_star_edge hV h hl e
      simp only [mem_filter, mem_univ, true_and, mem_image, h.edge_injective.eq_iff,
        exists_eq_right]
      by_cases hw : w = v
      · subst hw
        simp [h3]
      · rw [ite_eq_right hw]
        have h6 : ends (x k).1 (S (x k).1) = w ↔ ¬ (k = 0 ∨ k = 1) := by
          rw [← h3]
          exact ⟨fun h7 h8 ↦ hw (h7.symm.trans h8), fun h7 ↦ subsingleton_ne hV h7 hw⟩
        rw [h6]
        clear * -
        revert k
        decide
    rw [h5, card_image_of_injective _ h.edge_injective]
    split_ifs <;> decide
  · simp only [Function.comp_apply, h2]
    clear * -
    revert i
    decide
  · simp only [Function.comp_apply, h2]
    clear * -
    revert i
    decide

omit [Fintype V] [Fintype E] in
/-- Two orientations for which `0`, `2` point to the vertex agree at its edges. -/
theorem IsCross.agree {S T : E → Bool} (hS : IsCross x S) (hT : IsCross x T) (k : Fin 4) :
    S (x k).1 = T (x k).1 := by
  obtain ⟨⟨a0, a2⟩, a1, a3⟩ := hS
  obtain ⟨⟨b0, b2⟩, b1, b3⟩ := hT
  have key {s t u : Bool} (h1 : ¬ s = u) (h2 : ¬ t = u) : s = t := by
    revert h1 h2
    cases s <;> cases t <;> cases u <;> simp
  fin_cases k
  exacts [a0.trans b0.symm, key a1 b1, a2.trans b2.symm, key a3 b3]

/-- For three vertices there are at most two orientations for which `0`, `2` point to the vertex. -/
theorem eq_or_eq_of_isCross (hV : Fintype.card V = 3) (h : Star ends v x)
    (h4 : IsFourRegular ends) (hl : ∀ d, at' ends (flipDir d) ≠ at' ends d) {S S' T : E → Bool}
    (bS : IsBalanced ends S) (bS' : IsBalanced ends S') (bT : IsBalanced ends T) (hS : IsCross x S)
    (hS' : IsCross x S') (hT : IsCross x T) (hne : S ≠ S') : T = S ∨ T = S' := by
  classical
  have h1 : Fintype.card (Away x) = 2 := by
    have h2 := Fintype.card_congr (starEquiv h)
    rw [Fintype.card_sum, Fintype.card_fin, card_edges h4, hV] at h2
    omega
  obtain ⟨a, b, hab, huniv⟩ := card_eq_two.mp (show #(univ : Finset (Away x)) = 2 by
    rwa [card_univ])
  have h2 (e : Away x) : e = a ∨ e = b := by
    have := huniv ▸ mem_univ e
    simpa using this
  have hne' (e : E) : ends e true ≠ ends e false := fun h3 ↦ hl (e, false) h3
  -- two orientations that agree at one of the two edges are equal
  have key {P Q : E → Bool} (bP : IsBalanced ends P) (bQ : IsBalanced ends Q) (hP : IsCross x P)
      (hQ : IsCross x Q) (h3 : P a.1 = Q a.1 ∨ P b.1 = Q b.1) : P = Q := by
    have h5 (e e' : Away x) (h6 : ∀ c, c = e ∨ c = e') (h7 : P e.1 = Q e.1) : P = Q := by
      have h8 : ∀ c, c ≠ e'.1 → P c = Q c := by
        intro c hc
        rcases cases_edge h c with ⟨c', rfl⟩ | ⟨k, rfl⟩
        · rcases h6 c' with rfl | rfl
          exacts [h7, absurd rfl hc]
        · exact hP.agree hQ k
      funext c
      by_cases hc : c = e'.1
      · rw [hc]
        exact eq_of_agree bP bQ (hne' _) h8
      · exact h8 c hc
    rcases h3 with h3 | h3
    exacts [h5 a b h2 h3, h5 b a (fun c ↦ (h2 c).symm) h3]
  by_contra h3
  rw [not_or] at h3
  have n1 : ¬ S a.1 = S' a.1 := fun h5 ↦ hne (key bS bS' hS hS' (Or.inl h5))
  have n2 : ¬ T a.1 = S a.1 := fun h5 ↦ h3.1 (key bT bS hT hS (Or.inl h5))
  have n3 : ¬ T a.1 = S' a.1 := fun h5 ↦ h3.2 (key bT bS' hT hS' (Or.inl h5))
  revert n1 n2 n3
  cases S a.1 <;> cases S' a.1 <;> cases T a.1 <;> simp

/-- **For three vertices the linear parts for the two splittings differ by a constant.** Otherwise
there is a relation between the states of one orientation and of its reversal only. -/
theorem linear_const_of_three [LinearOrder E] (hV : Fintype.card V = 3) (h : Star ends v x)
    (h4 : IsFourRegular ends) (hl : ∀ d, at' ends (flipDir d) ≠ at' ends d)
    (hfar : at' ends (flipDir (x 1)) ≠ at' ends (flipDir (x 3)))
    {ε c : (E → Bool) → ℂ} (hε : IsGauge ends ε) (hc : IsRelation ends c) {α : ℂ} {β γ : E → ℂ}
    (hB : ∀ S, IsBalanced ends S → Passes (x ∘ permB) S → c S = ε S * affine α β S)
    (hC : ∀ S, IsBalanced ends S → Passes (x ∘ permC) S → c S = ε S * affine α γ S)
    {S S' : E → Bool} (bS : IsBalanced ends S) (bS' : IsBalanced ends S') (hS : IsCross x S)
    (hS' : IsCross x S') :
    ∑ e, (γ e - β e) * complexSign (S e) = ∑ e, (γ e - β e) * complexSign (S' e) := by
  classical
  by_contra hne
  have hSS' : S ≠ S' := fun h1 ↦ hne (by rw [h1])
  set κ := ∑ e, (γ e - β e) * complexSign (S' e) with hκ
  have hrel := hc.sub (hε.2 α fun e ↦ β e + κ / 2 * crossLinear x e)
  -- the edges `x 1` and `x 3` point away from the vertex
  have hout (k : Fin 4) (hk : ¬ S (x k).1 = (x k).2) : S (x k).1 = !(x k).2 := by
    revert hk
    cases S (x k).1 <;> cases (x k).2 <;> simp
  have o1 := hout 1 hS.2.1
  have o3 := hout 3 hS.2.2
  obtain ⟨σ, hσ, hσ'⟩ := exists_spins bS (e := (x 1).1) (e' := (x 3).1) (by
    rw [o1, o3]
    exact hfar)
  have hzero : ket ends (fun e ↦ !S e) σ = 0 := by
    have b1 := bS.not h4
    obtain ⟨a, h1, h2⟩ := b1.exists_pairs
    obtain ⟨-, η, -, h3⟩ := exists_sign_ket_eq a h1 h2
    rw [h3]
    have h5 (k : Fin 4) (hk : S (x k).1 = !(x k).2) : ∃ b, (x k).1 = a v b :=
      (h2 v _).mp (by rw [hk, Bool.not_not]; exact h.at_eq k)
    obtain ⟨b, hb⟩ := h5 1 o1
    obtain ⟨b', hb'⟩ := h5 3 o3
    have h6 : b ≠ b' := by
      rintro rfl
      exact absurd (h.edge_injective (hb.trans hb'.symm)) (by decide)
    have h7 : σ (a v false) = σ (a v true) := by
      rw [hb, hb'] at hσ'
      cases b <;> cases b'
      exacts [absurd rfl h6, hσ', hσ'.symm, absurd rfl h6]
    rw [prod_eq_zero (mem_univ v) (by simp [h7, singlet]), mul_zero]
  have h1 := congrFun hrel σ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [sum_eq_single_of_mem S (mem_filter.mpr ⟨mem_univ _, bS⟩) fun T hT hTS ↦ ?_] at h1
  · have h2 := (mul_eq_zero.mp h1).resolve_right hσ
    rcases residual h hB hC κ bS with ⟨h3, -⟩ | ⟨-, h3⟩ | ⟨h5, -⟩
    · have h7 := h3 false
      have h8 : permB (slot false true) = 0 := by decide
      have h9 : permB (slot false false) = 2 := by decide
      simp only [Function.comp_apply, h8, h9] at h7
      exact h7.mp hS.1.1 hS.1.2
    · rw [h3] at h2
      have h8 := hε.mul_self S
      apply hne
      linear_combination ε S * h2 - (∑ e, (γ e - β e) * complexSign (S e) - κ) * h8
    · have h7 : (!S (x 0).1) = (x 0).2 := h5.1.1
      rw [hS.1.1] at h7
      simp at h7
  · -- the other orientations do not contribute
    have bT := (mem_filter.mp hT).2
    rcases residual h hB hC κ bT with ⟨-, h3⟩ | ⟨h5, h3⟩ | ⟨h5, h3⟩
    · rw [h3, sub_self, zero_mul]
    · rcases eq_or_eq_of_isCross hV h h4 hl bS bS' bT hS hS' h5 hSS' with h6 | h6
      · exact absurd h6 hTS
      · rw [h3, h6]
        simp [hκ]
    · rcases eq_or_eq_of_isCross hV h h4 hl bS bS' (bT.not h4) hS hS' h5 hSS' with h6 | h6
      · have h7 : T = fun e ↦ !S e := by
          rw [← h6]
          simp
        rw [h7, hzero, mul_zero]
      · have h7 : ∑ e, (γ e - β e) * complexSign (!T e) = κ := by
          rw [hκ, ← h6]
        rw [h3, h7]
        ring

/-! ### The induction -/

omit [Fintype V] [DecidableEq V] in
theorem affine_sub (α α' : ℂ) (β β' : E → ℂ) (S : E → Bool) :
    affine (α - α') (fun e ↦ β e - β' e) S = affine α β S - affine α' β' S := by
  simp only [affine, sub_mul, sum_sub_distrib]
  ring

/-- The relations of a graph with at least two vertices are affine, if this holds for all graphs
that arise by splitting a vertex. -/
theorem isExact_of_split [LinearOrder E] [Nontrivial V] (h4 : IsFourRegular ends)
    (hc : IsFourEdgeConnected ends)
    (ih : ∀ (v : V) (x : Fin 4 → E × Bool) (h : Star ends v x) [Fintype (Away x ⊕ Bool)]
      [LinearOrder (Away x ⊕ Bool)], IsFourEdgeConnected (splitEnds h) → IsExact (splitEnds h)) :
    IsExact ends := by
  classical
  intro ε hε c hcrel
  have hl := hc.far_ne h4
  have single {w : V} {y : Fin 4 → E × Bool} (h : Star ends w y) {_ : Fintype (Away y ⊕ Bool)}
      (hs : IsFourEdgeConnected (splitEnds h)) :
      ∃ α β, ∀ S, IsBalanced ends S → Passes y S → c S = ε S * affine α β S := by
    obtain ⟨inst⟩ : Nonempty (LinearOrder (Away y ⊕ Bool)) := ⟨linearOrderOfSTO WellOrderingRel⟩
    exact affine_on_passes h h4 (ih w y h hs) hε hcrel
  -- a relation is affine on the orientations that pass through a vertex in an admissible way
  have step (w : V) : ∃ y, ∃ h : Star ends w y,
      (∃ _ : Fintype (Away (y ∘ permB) ⊕ Bool), IsFourEdgeConnected (splitEnds (h.comp permB))) ∧
      (∃ _ : Fintype (Away (y ∘ permC) ⊕ Bool), IsFourEdgeConnected (splitEnds (h.comp permC))) ∧
      (∃ α β, ∀ S, IsBalanced ends S → Passes (y ∘ permB) S → c S = ε S * affine α β S) ∧
      ∃ α β, ∀ S, IsBalanced ends S → Passes (y ∘ permC) S → c S = ε S * affine α β S := by
    obtain ⟨y, h, hB, hC⟩ := exists_admissible h4 hc w
    have s1 := single (h.comp permB) hB
    have s2 := single (h.comp permC) hC
    exact ⟨y, h, Exists.intro _ hB, Exists.intro _ hC, s1, s2⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨x, h, ⟨_, cB⟩, ⟨_, cC⟩, ⟨α, β, hB⟩, α', γ, hC⟩ := step v
  have hεε := hε.mul_self
  -- two affine functions that describe the relation agree
  have sub_eq {α α' : ℂ} {β β' : E → ℂ} {S : E → Bool} (h1 : c S = ε S * affine α β S)
      (h2 : c S = ε S * affine α' β' S) :
      affine (α - α') (fun e ↦ β e - β' e) S = 0 := by
    rw [affine_sub]
    linear_combination ε S * (h2 - h1) - (affine α β S - affine α' β' S) * hεε S
  have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rcases hV2.eq_or_lt with hV | hV
  · -- two vertices
    obtain ⟨S₀, b0, pB, pC⟩ := exists_passes_both hV.symm h hl
    have e1 := sub_eq (hB _ b0 pB) (hC _ b0 pC)
    have hnot {y : Fin 4 → E × Bool} {S : E → Bool} (hp : Passes y S) :
        Passes y fun e ↦ !S e := fun i ↦ by
      have h1 := hp i
      have h6 (d : E × Bool) : (!S d.1) = d.2 ↔ ¬ S d.1 = d.2 := by
        cases S d.1 <;> cases d.2 <;> simp
      rw [h6, h6]
      tauto
    have e2 := sub_eq (hB _ (b0.not h4) (hnot pB)) (hC _ (b0.not h4) (hnot pC))
    rw [affine_not] at e2
    rw [affine] at e1
    obtain rfl : α = α' := by linear_combination (e1 + e2) / 2
    refine exists_affine_of_const h h4 hB hC fun S S' _ _ hS hS' ↦ ?_
    rw [show S = S' from funext fun e ↦ by
      obtain ⟨k, rfl⟩ := exists_star_edge hV.symm h hl e
      exact hS.agree hS' k]
  -- at least three vertices: comparison with the splittings at another vertex
  have hcard : Fintype.card {w // w ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : Nontrivial {w // w ≠ v} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have two {w : V} (hw : w ≠ v) {y : Fin 4 → E × Bool} (hy : Star ends w y) {a : ℂ} {b : E → ℂ}
      (hb : ∀ S, IsBalanced ends S → Passes y S → c S = ε S * affine a b S) :
      α = α' ∧ ∀ z, IsFlow ends z → IsPaired (x ∘ permB) z → IsPaired (x ∘ permC) z →
        IsPaired y z → ∑ e, (γ e - β e) * z e = 0 := by
    obtain ⟨p1, p2⟩ := eq_zero_of_affine_two (h.comp permB) h4 cB hw hy (α := α - a)
      (β := fun e ↦ β e - b e) fun S hS h1 h2 ↦ sub_eq (hB S hS h1) (hb S hS h2)
    obtain ⟨q1, q2⟩ := eq_zero_of_affine_two (h.comp permC) h4 cC hw hy (α := α' - a)
      (β := fun e ↦ γ e - b e) fun S hS h1 h2 ↦ sub_eq (hC S hS h1) (hb S hS h2)
    refine ⟨by linear_combination p1 - q1, fun z hz z1 z2 z3 ↦ ?_⟩
    have := congrArg₂ (· - ·) (q2 z hz z2 z3) (p2 z hz z1 z3)
    simp only [← sum_sub_distrib, sub_self] at this
    rw [← this]
    exact sum_congr rfl fun e _ ↦ by ring
  have hγ (w : V) (hw : w ≠ v) : ∃ y, Star ends w y ∧
      (∀ z, IsFlow ends z → IsPaired (x ∘ permB) z → IsPaired (x ∘ permC) z →
        IsPaired (y ∘ permB) z → ∑ e, (γ e - β e) * z e = 0) ∧
      ∀ z, IsFlow ends z → IsPaired (x ∘ permB) z → IsPaired (x ∘ permC) z →
        IsPaired (y ∘ permC) z → ∑ e, (γ e - β e) * z e = 0 := by
    obtain ⟨y, hy, -, -, ⟨a, b, h1⟩, a', b', h2⟩ := step w
    exact ⟨y, hy, (two hw (hy.comp permB) h1).2, (two hw (hy.comp permC) h2).2⟩
  obtain rfl : α = α' := by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨y, hy, -, -, ⟨a, b, h1⟩, -⟩ := step w
    exact (two hw (hy.comp permB) h1).1
  refine exists_affine_of_const h h4 hB hC fun S S' bS bS' hS hS' ↦ ?_
  rcases (Nat.succ_le_of_lt hV).eq_or_lt with hV3 | hV3
  · refine linear_const_of_three hV3.symm h h4 hl (fun h1 ↦ ?_) hε hcrel hB hC bS bS' hS hS'
    refine cB.far_ne (isFourRegular_split (h.comp permB) h4) (Sum.inr true, false) (Subtype.ext ?_)
    have e3 : permB (slot true true) = 1 := by decide
    have e4 : permB (slot true false) = 3 := by decide
    change at' ends (flipDir (x (permB (slot true true)))) =
      at' ends (flipDir (x (permB (slot true false))))
    rw [e3, e4, h1]
  · exact linear_const_of_four_le h4 hc.isConnected hV3 h hγ bS bS' hS hS'

/-- **All relations between the states of the balanced orientations of a 4-edge-connected 4-regular
multigraph are affine functions of the directions of the edges**, up to the signs. -/
theorem isExact.{u, w} (n : ℕ) : ∀ (V : Type u) (E : Type w) [Fintype V] [DecidableEq V] [Fintype E]
    [LinearOrder E] [Nonempty V] (ends : E → Bool → V), Fintype.card V = n → IsFourRegular ends →
    IsFourEdgeConnected ends → IsExact ends := by
  induction n with
  | zero =>
    intro V E _ _ _ _ _ ends hV
    exact absurd hV Fintype.card_ne_zero
  | succ n ih =>
    intro V E _ _ _ _ _ ends hV h4 hc
    rcases subsingleton_or_nontrivial V with hs | hn
    · refine isExact_of_subsingleton ?_
      rw [card_edges h4, le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hs)
        (Nat.succ_le_of_lt Fintype.card_pos)]
    · refine isExact_of_split h4 hc fun v x h _ _ hs ↦ ?_
      classical
      have : Nonempty {w // w ≠ v} := by
        obtain ⟨w, hw⟩ := exists_ne v
        exact ⟨w, hw⟩
      refine ih {w // w ≠ v} (Away x ⊕ Bool) (splitEnds h) ?_ (isFourRegular_split h h4) hs
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]
      rfl

/-! ### The count -/

open Classical in
/-- **The number of independent states.** The states of the Eulerian orientations of a
4-edge-connected 4-regular multigraph span a space whose dimension is the number of these
orientations minus `|V| + 2`. -/
theorem finrank_span_ket_add_eq [LinearOrder E] [Nonempty V] (h4 : IsFourRegular ends)
    (hc : IsFourEdgeConnected ends) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced ends S} ↦ ket ends S.val)) + (Fintype.card V + 2) =
      Fintype.card {S // IsBalanced ends S} := by
  refine le_antisymm (finrank_span_ket_add_le h4 hc.isConnected) ?_
  obtain ⟨ε, hε⟩ := exists_isGauge ends
  have hex := isExact _ V E ends rfl h4 hc ε hε
  set K : ({S // IsBalanced ends S} → ℂ) →ₗ[ℂ] ((E → Bool) → ℂ) :=
    Fintype.linearCombination ℂ fun S : {S // IsBalanced ends S} ↦ ket ends S.val with hK
  set L : (ℂ × (E → ℂ)) →ₗ[ℂ] ({S // IsBalanced ends S} → ℂ) :=
    { toFun := fun x S ↦ ε S.val * affine x.1 x.2 S.val
      map_add' := fun x y ↦ by
        funext S
        simp only [affine, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
        ring
      map_smul' := fun a x ↦ by
        funext S
        simp only [affine, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← mul_sum]
        ring } with hL
  set δ : (V → ℂ) →ₗ[ℂ] (ℂ × (E → ℂ)) :=
    { toFun := fun φ ↦ (0, fun e ↦ φ (ends e true) - φ (ends e false))
      map_add' := fun φ ψ ↦ by
        ext e
        · simp
        · simp only [Pi.add_apply, Prod.snd_add]
          ring
      map_smul' := fun a φ ↦ by
        ext e
        · simp
        · simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring } with hδ
  -- every relation is affine
  have h1 : LinearMap.ker K ≤ LinearMap.range L := by
    intro c hcK
    have h2 : IsRelation ends fun S ↦ if hS : IsBalanced ends S then c ⟨S, hS⟩ else 0 := by
      unfold IsRelation
      rw [sum_subtype (p := IsBalanced ends) _ (by simp)]
      rw [LinearMap.mem_ker, hK, Fintype.linearCombination_apply] at hcK
      rw [← hcK]
      exact sum_congr rfl fun S _ ↦ by simp [S.2]
    obtain ⟨α, β, h3⟩ := hex _ h2
    refine ⟨(α, β), funext fun S ↦ ?_⟩
    have h5 := h3 S.1 S.2
    rw [dite_eq_left S.2] at h5
    exact h5.symm
  -- the differences of functions on the vertices vanish on the orientations
  have h2 : LinearMap.range δ ≤ LinearMap.ker L := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    funext S
    have h5 := isFlow_dir h4 S.2
    have h6 : ∑ e, (φ (ends e true) - φ (ends e false)) * complexSign (S.1 e) =
        ∑ d : E × Bool, φ (at' ends d) * onEnds (fun e ↦ complexSign (S.1 e)) d := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Fintype.sum_bool]
      cases hS : S.1 e
      · simp [at', onEnds, complexSign, hS]
        ring
      · simp [at', onEnds, complexSign, hS]
        ring
    have h7 : ∑ d : E × Bool, φ (at' ends d) * onEnds (fun e ↦ complexSign (S.1 e)) d = 0 := by
      rw [← sum_fiberwise univ (at' ends)]
      refine sum_eq_zero fun v _ ↦ ?_
      rw [← mul_zero (φ v), ← h5 v, mul_sum]
      exact sum_congr rfl fun d hd ↦ by rw [(mem_filter.mp hd).2]
    simp only [hL, hδ, LinearMap.coe_mk, AddHom.coe_mk, affine, h6, h7, Pi.zero_apply]
    ring
  have h3 : Module.finrank ℂ (LinearMap.ker δ) ≤ 1 := by
    have h5 : LinearMap.ker δ ≤ Submodule.span ℂ {fun _ ↦ (1 : ℂ)} := by
      intro φ hφ
      have h6 (e : E) : φ (ends e true) = φ (ends e false) :=
        sub_eq_zero.mp (congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hφ)) e)
      obtain ⟨r⟩ := ‹Nonempty V›
      refine Submodule.mem_span_singleton.mpr ⟨φ r, funext fun w ↦ ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, mul_one]
      induction hc.isConnected r w with
      | refl => rfl
      | tail _ h ih =>
        obtain ⟨⟨e, b⟩, rfl, rfl⟩ := h
        rw [ih]
        cases b
        exacts [(h6 e).symm, h6 e]
    refine (Submodule.finrank_mono h5).trans ((finrank_span_le_card _).trans ?_)
    simp
  have r1 := LinearMap.finrank_range_add_finrank_ker δ
  have r2 := LinearMap.finrank_range_add_finrank_ker L
  have r3 := LinearMap.finrank_range_add_finrank_ker K
  have r4 := Submodule.finrank_mono h1
  have r5 := Submodule.finrank_mono h2
  rw [Module.finrank_fintype_fun_eq_card] at r1 r3
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    card_edges h4] at r2
  have r6 : LinearMap.range K = Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced ends S} ↦ ket ends S.val) := Fintype.range_linearCombination ℂ _
  rw [r6] at r3
  omega

/-! ### The checkerboard lattice on a torus -/

/-- **The square lattice on a torus is 4-edge-connected** if both sides have at least two sites. A
line in one of the two directions that is neither contained in a set nor disjoint from it
contributes at least two edges to its cut. If there are not two such lines, all lines in the other
direction are of this kind. -/
theorem isFourEdgeConnected_torus (a b : ℕ) [NeZero a] [NeZero b] (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsFourEdgeConnected (torusEnds a b) := by
  classical
  intro X hX hX'
  -- on a mixed line there is a step out of the set in either direction
  have line {n : ℕ} [NeZero n] (P : ZMod n → Prop) (t : ZMod n) (ht : t = 1 ∨ t = -1)
      (h1 : ∃ i, P i) (h2 : ∃ i, ¬ P i) : ∃ i, P i ∧ ¬ P (i + t) := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    have h3 (m : ℕ) : P (i + m * t) := by
      induction m with
      | zero => simpa using hi
      | succ m ih =>
        have := h _ ih
        rwa [show i + (m + 1 : ℕ) * t = i + m * t + t by push_cast; ring]
    apply hj
    rcases ht with rfl | rfl
    · simpa using h3 (j - i).val
    · simpa using h3 (i - j).val
  -- the lines in the direction `i`, numbered by the other coordinate
  set pt : Bool → ZMod a → ZMod b → ZMod a × ZMod b := fun _ p q ↦ (p, q)
  have row (q : ZMod b) (h1 : ∃ p, (p, q) ∈ X) (h2 : ∃ p, (p, q) ∉ X) (t : Bool) :
      ∃ d ∈ cut (torusEnds a b) X, d.1.2 = true ∧ d.2 = t ∧ (at' (torusEnds a b) d).2 = q := by
    cases t
    · obtain ⟨p, h3, h4⟩ := line (fun p ↦ (p, q) ∈ X) 1 (Or.inl rfl) h1 h2
      exact ⟨(((p, q), true), false), mem_cut.mpr ⟨h3, by
           simpa [at', torusEnds, flipDir, unit] using h4⟩,
        rfl, rfl, rfl⟩
    · obtain ⟨p, h3, h4⟩ := line (fun p ↦ (p, q) ∈ X) (-1) (Or.inr rfl) h1 h2
      exact ⟨(((p + -1, q), true), true), mem_cut.mpr ⟨by simpa [at', torusEnds, unit] using h3,
        by simpa [at', torusEnds, flipDir, unit] using h4⟩, rfl, rfl, by
             simp [at', torusEnds, unit]⟩
  have column (p : ZMod a) (h1 : ∃ q, (p, q) ∈ X) (h2 : ∃ q, (p, q) ∉ X) (t : Bool) :
      ∃ d ∈ cut (torusEnds a b) X, d.1.2 = false ∧ d.2 = t ∧ (at' (torusEnds a b) d).1 = p := by
    cases t
    · obtain ⟨q, h3, h4⟩ := line (fun q ↦ (p, q) ∈ X) 1 (Or.inl rfl) h1 h2
      exact ⟨(((p, q), false), false), mem_cut.mpr ⟨h3, by
           simpa [at', torusEnds, flipDir, unit] using h4⟩,
        rfl, rfl, rfl⟩
    · obtain ⟨q, h3, h4⟩ := line (fun q ↦ (p, q) ∈ X) (-1) (Or.inr rfl) h1 h2
      exact ⟨(((p, q + -1), false), true), mem_cut.mpr ⟨by simpa [at', torusEnds, unit] using h3,
        by simpa [at', torusEnds, flipDir, unit] using h4⟩, rfl, rfl, by
             simp [at', torusEnds, unit]⟩
  -- two different mixed lines give four edges
  have four (f : Bool → Bool → ((ZMod a × ZMod b) × Bool) × Bool)
      (h1 : ∀ i t, f i t ∈ cut (torusEnds a b) X) (h2 : ∀ i t, (f i t).2 = t)
      (h3 : ∀ t, f false t ≠ f true t) : 4 ≤ #(cut (torusEnds a b) X) := by
    have h5 : Function.Injective fun p : Bool × Bool ↦ f p.1 p.2 := by
      rintro ⟨i, t⟩ ⟨j, u⟩ hij
      have hij : f i t = f j u := hij
      obtain rfl : t = u := by rw [← h2 i t, hij, h2]
      cases i <;> cases j
      exacts [rfl, absurd hij (h3 t), absurd hij.symm (h3 t), rfl]
    calc 4 = #(univ.image fun p : Bool × Bool ↦ f p.1 p.2) := by
          rw [card_image_of_injective _ h5]
          rfl
      _ ≤ _ := card_le_card fun d hd ↦ by
          obtain ⟨p, -, rfl⟩ := mem_image.mp hd
          exact h1 _ _
  obtain ⟨⟨p₀, q₀⟩, hin⟩ := hX
  obtain ⟨⟨p₁, q₁⟩, hout⟩ : ∃ y, y ∉ X := by
    by_contra h
    push Not at h
    exact hX' (eq_univ_of_forall h)
  have two {n : ℕ} (hn : 2 ≤ n) : (0 : ZMod n) ≠ 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact zero_ne_one
  by_cases hr : ∃ q, (∃ p, (p, q) ∈ X) ∧ ∃ p, (p, q) ∉ X
  · obtain ⟨q, r1, r2⟩ := hr
    by_cases hk : ∃ p, (∃ q, (p, q) ∈ X) ∧ ∃ q, (p, q) ∉ X
    · -- a row and a column
      obtain ⟨p, k1, k2⟩ := hk
      choose f f1 f2 f3 f4 using row q r1 r2
      choose g g1 g2 g3 g4 using column p k1 k2
      refine four (fun i t ↦ if i then f t else g t) (fun i t ↦ ?_) (fun i t ↦ ?_) fun t h ↦ ?_
      · cases i
        exacts [g1 t, f1 t]
      · cases i
        exacts [g3 t, f3 t]
      · have h5 : g t = f t := h
        have := (g2 t).symm.trans ((congrArg (fun d ↦ d.1.2) h5).trans (f2 t))
        simp at this
    · -- every column is contained in the set or disjoint from it, so all rows are mixed
      push Not at hk
      obtain ⟨p, hp⟩ := r1
      obtain ⟨p', hp'⟩ := r2
      have k1 (q' : ZMod b) : (p, q') ∈ X := hk p ⟨q, hp⟩ q'
      have k2 (q' : ZMod b) : (p', q') ∉ X := fun h ↦ hp' (hk p' ⟨q', h⟩ q)
      choose f f1 f2 f3 f4 using fun q' ↦ row q' ⟨p, k1 q'⟩ ⟨p', k2 q'⟩
      refine four (fun i t ↦ f (if i then 1 else 0) t) (fun i t ↦ f1 _ t) (fun i t ↦ f3 _ t)
        fun t h ↦ two hb ?_
      have h5 : f 0 t = f 1 t := h
      rw [← f4 0 t, h5, f4 1 t]
  · -- every row is contained in the set or disjoint from it, so all columns are mixed
    push Not at hr
    have k1 (p : ZMod a) : (p, q₀) ∈ X := hr q₀ ⟨p₀, hin⟩ p
    have k2 (p : ZMod a) : (p, q₁) ∉ X := fun h ↦ hout (hr q₁ ⟨p, h⟩ p₁)
    choose f f1 f2 f3 f4 using fun p ↦ column p ⟨q₀, k1 p⟩ ⟨q₁, k2 p⟩
    refine four (fun i t ↦ f (if i then 1 else 0) t) (fun i t ↦ f1 _ t) (fun i t ↦ f3 _ t)
      fun t h ↦ two ha ?_
    have h5 : f 0 t = f 1 t := h
    rw [← f4 0 t, h5, f4 1 t]

open Classical in
/-- **The number of independent coverings of the checkerboard lattice** on an `a × b` torus,
`a, b ≥ 2`, with one singlet on every crossed plaquette: it is the number of the six-vertex
configurations minus `a b + 2`. -/
theorem finrank_span_ket_torus_add_eq (a b : ℕ) [NeZero a] [NeZero b] (ha : 2 ≤ a) (hb : 2 ≤ b)
    [LinearOrder ((ZMod a × ZMod b) × Bool)] :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced (torusEnds a b) S} ↦ ket (torusEnds a b) S.val)) + (a * b + 2) =
      Fintype.card {S // IsBalanced (torusEnds a b) S} := by
  have h := finrank_span_ket_add_eq (ends := torusEnds a b) (isFourRegular_torus a b)
    (isFourEdgeConnected_torus a b ha hb)
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at h
  convert h

/-- **The checkerboard lattice on the `2 × 2` torus** has 18 coverings, which span a space of
dimension 12. -/
theorem finrank_span_ket_torus_two [LinearOrder ((ZMod 2 × ZMod 2) × Bool)] :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun S : {S // IsBalanced (torusEnds 2 2) S} ↦ ket (torusEnds 2 2) S.val)) = 12 := by
  classical
  have h := finrank_span_ket_torus_add_eq 2 2 le_rfl le_rfl
  have h1 : Fintype.card {S : (ZMod 2 × ZMod 2) × Bool → Bool // ∀ v : ZMod 2 × ZMod 2,
      #{e | torusEnds 2 2 e (S e) = v} = 2} = 18 := by
    rw [Fintype.card_subtype]
    decide +kernel
  have h2 : Fintype.card {S // IsBalanced (torusEnds 2 2) S} = 18 := by
    rw [← h1]
    exact Fintype.card_congr (Equiv.refl _)
  have h3 := h.trans ((Fintype.card_congr (Equiv.refl _)).trans h2)
  omega

end ManyBody.EulerianState
