/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingBranch

/-!
# The low-degree alternative

Order a longest simple path. No vertex can be left out, since the interior
vertices have exhausted their degree and the ends cannot be extended.
The only possible extra edge closes the cycle. Move to QICLean with HoppingGraph.
-/

namespace ManyBody.Hopping

variable {V : Type*} {G : SimpleGraph V}

/-- An ordering of a path or a cycle. The first position need not be zero. -/
structure Layout (G : SimpleGraph V) where
  pos : V → ℕ
  inj : Function.Injective pos
  step : ∀ ⦃i j⦄, pos i < pos j → ∃ k, G.Adj i k ∧ pos k = pos i + 1
  edge : ∀ ⦃i j⦄, G.Adj i j → pos i < pos j →
    pos j = pos i + 1 ∨ ∀ k, k ≠ i → k ≠ j → pos i < pos k ∧ pos k < pos j

/-- The extra edge joining the two ends of the order. -/
def Layout.Closed (p : Layout G) : Prop :=
  ∃ i j, G.Adj i j ∧ p.pos i + 1 < p.pos j

private theorem interior (hB : ¬ Branching G) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {r : ℕ} (hr : 0 < r) (hs : r < p.length) {x : V} (hx : G.Adj (p.getVert r) x) :
    x = p.getVert (r - 1) ∨ x = p.getVert (r + 1) := by
  have ha := p.adj_getVert_succ (show r - 1 < p.length by lia)
  rw [Nat.sub_add_cancel hr] at ha
  have hne : p.getVert (r - 1) ≠ p.getVert (r + 1) := by
    intro e
    have := hp.getVert_injOn (show r - 1 ≤ p.length by lia) (show r + 1 ≤ p.length by lia) e
    lia
  by_contra! h
  exact hB ⟨_, _, _, _, hx, ha.symm, p.adj_getVert_succ hs, h.1, h.2, hne⟩

variable [Finite V]

private theorem longest (G : SimpleGraph V) [Nonempty V] :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧
      ∀ ⦃x y : V⦄ (w : G.Walk x y), w.IsPath → w.length ≤ p.length := by
  classical
  let _ := Fintype.ofFinite V
  let P (n : ℕ) := ∃ (x y : V) (w : G.Walk x y), w.IsPath ∧ w.length = n
  obtain ⟨a⟩ := ‹Nonempty V›
  have hz : P 0 := ⟨a, a, .nil, .nil, rfl⟩
  obtain ⟨x, y, p, hp, e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) hz
  refine ⟨x, y, p, hp, fun u v w hw ↦ ?_⟩
  rw [e]
  exact Nat.le_findGreatest (P := P) hw.length_lt.le ⟨u, v, w, hw, rfl⟩

/-- Exhaustiveness for arbitrary finite vertex types. -/
theorem exists_layout (hG : G.Connected) (hB : ¬ Branching G) : Nonempty (Layout G) := by
  classical
  have := hG.nonempty
  obtain ⟨a, b, p, hp, hm⟩ := longest G
  let r (i : V) := p.support.idxOf i
  have bound {i} (hi : i ∈ p.support) : r i ≤ p.length := by
    have := List.idxOf_lt_length_of_mem hi
    rw [SimpleGraph.Walk.length_support] at this
    exact Nat.le_of_lt_succ this
  have all (i : V) : i ∈ p.support := by
    by_contra hi
    obtain ⟨w⟩ := hG.preconnected a i
    obtain ⟨d, -, hd, hx⟩ := w.exists_boundary_dart {x | x ∈ p.support}
      p.start_mem_support hi
    change d.fst ∈ p.support at hd
    change d.snd ∉ p.support at hx
    have h := d.adj
    have e : p.getVert (r d.fst) = d.fst := p.getVert_support_idxOf hd
    rw [← e] at h
    rcases (Nat.eq_zero_or_pos (r d.fst)) with h₀ | h₀
    · rw [h₀, p.getVert_zero] at h
      exact (Nat.not_succ_le_self _) (hm (.cons h.symm p) (hp.cons hx))
    rcases (bound hd).eq_or_lt with h₁ | h₁
    · rw [h₁, p.getVert_length] at h
      have := hm _ (hp.concat hx h)
      simp at this
    rcases interior hB hp h₀ h₁ h with e | e <;> exact hx (e ▸ p.getVert_mem_support _)
  have pick (i : V) : p.getVert (r i) = i := p.getVert_support_idxOf (all i)
  have rank {n : ℕ} (hn : n ≤ p.length) : r (p.getVert n) = n :=
    hp.getVert_injOn (bound (all _)) hn (pick _)
  have inj : Function.Injective r := Function.LeftInverse.injective (f := r)
    (g := p.getVert) pick
  have center {i j : V} (h : G.Adj i j) (hi : 0 < r i) (hi' : r i < p.length) :
      r i = r j + 1 ∨ r j = r i + 1 := by
    have hh : G.Adj (p.getVert (r i)) j := by rwa [pick]
    rcases interior hB hp hi hi' hh with e | e
    · rw [e, rank (by lia)]; lia
    · rw [e, rank (by lia)]; lia
  refine ⟨⟨r, inj, ?_, ?_⟩⟩
  · intro i j h
    have hi := h.trans_le (bound (all j))
    exact ⟨_, by simpa [pick] using p.adj_getVert_succ hi, rank hi⟩
  intro i j h hij
  have hi := bound (all i)
  have hj := bound (all j)
  by_cases e : r j = r i + 1
  · exact Or.inl e
  have ei : r i = 0 := by
    by_contra! h₀
    have := center h (by lia) (by lia)
    lia
  have ej : r j = p.length := by
    by_contra! h₁
    have := center h.symm (by lia) (by lia)
    lia
  right
  intro k hki hkj
  have := bound (all k)
  have := mt (@inj k i) hki
  have := mt (@inj k j) hkj
  lia

end ManyBody.Hopping
