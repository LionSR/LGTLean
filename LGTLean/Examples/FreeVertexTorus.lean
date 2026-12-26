/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BaryonOnsetSecondOrder
import LGTLean.Examples.FreeVertexDensity
import LGTLean.Gauge.Lattices.HypercubicTorusConnected

/-!
# A free sublattice of the torus

The torus `(ℤ/L)^d` with two colours, given by a function `s : V → Bool` that is different at the
two ends of every link; `A` are the vertices with `s = false`, `B` those with `s = true`.

* Two different plaquettes have at most one link in common, for `L ≥ 3`
  (`LGT.YangMills.MatterSites.hasSimplePlaquettes_torus`), and two links with the same ends are
  equal (`LGT.YangMills.MatterSites.eq_of_ends_torus`).
* `2 d` links meet at every vertex of `A` (`LGT.YangMills.MatterSites.card_freeEnd_torus`).
* The translations that take one vertex of `A` to another one preserve the colours
  (`LGT.YangMills.MatterSites.colour_add_torus`).
* **For `4 d ∣ L` and `k ≤ 2 d` there is a filling with `k` full neighbours of every vertex of `B`**
  (`LGT.YangMills.MatterSites.exists_filling_torus`): label the vertices by
  `∑_i (2 i + 1) x_i mod 4 d`, `i = 0, …, d - 1`. The neighbours of a vertex have the labels of the
  other parity, each once, and the vertices with the labels `0, …, 2 k - 1` are full.
-/

open ManyBody
open scoped BigOperators

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {L d : ℕ}

/-! ### Plaquettes and links -/

section Plaquettes

private theorem mem_links_square {p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}}
    {e : (Fin d → ZMod L) × Fin d} (he : e ∈ (hypercubicSquares L d p).2.links) :
    (e.2 = p.2.val.1 ∧ (e.1 = p.1 ∨ e.1 = p.1 + Pi.single p.2.val.2 1)) ∨
      (e.2 = p.2.val.2 ∧ (e.1 = p.1 ∨ e.1 = p.1 + Pi.single p.2.val.1 1)) := by
  change e ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links at he
  rw [links_hypercubicPlaquette] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp

/-- Differences of unit vectors. -/
private theorem single_facts (hL : 3 ≤ L) (i j : Fin d) :
    (Pi.single i 1 : Fin d → ZMod L) ≠ 0 ∧ (Pi.single i 1 + Pi.single j 1 : Fin d → ZMod L) ≠ 0 ∧
      ((Pi.single i 1 : Fin d → ZMod L) = Pi.single j 1 → i = j) := by
  obtain ⟨h1, h2⟩ := one_ne_zero_two_ne_zero_of_two_lt (L := L) hL
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun h i
    rw [Pi.single_eq_same] at this
    exact h1 this
  · have := congrFun h i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
      exact h2 (by rw [← one_add_one_eq_two]; exact this)
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.zero_apply,
        add_zero] at this
      exact h1 this
  · by_contra hij
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
    exact h1 this

/-- **Different plaquettes of the torus have at most one link in common**, for `L ≥ 3`. -/
theorem hasSimplePlaquettes_torus (hL : 3 ≤ L) :
    HasSimplePlaquettes (hypercubicSquares L d) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine ⟨fun p ↦ (hypercubicSquares_nodup p).1, fun p ↦ (card_links_hypercubicSquares p).ge,
    fun p q hpq ↦ ?_⟩
  by_contra! hcard
  obtain ⟨e, he, e', he', hee⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
  obtain ⟨h1', h2'⟩ := Finset.mem_inter.1 he'
  have a1 := mem_links_square h1
  have a2 := mem_links_square h2
  have a1' := mem_links_square h1'
  have a2' := mem_links_square h2'
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  obtain ⟨y, ⟨⟨μ', ν'⟩, hμν'⟩⟩ := q
  obtain ⟨z, i⟩ := e
  obtain ⟨z', i'⟩ := e'
  change μ < ν at hμν
  change μ' < ν' at hμν'
  dsimp only at a1 a2 a1' a2'
  -- two links of one direction have different first vertices in the direction of the plaquette
  have key : ∀ {x y z z' : Fin d → ZMod L} {j j' : Fin d}, z ≠ z' →
      (z = x ∨ z = x + Pi.single j 1) → (z' = x ∨ z' = x + Pi.single j 1) →
      (z = y ∨ z = y + Pi.single j' 1) → (z' = y ∨ z' = y + Pi.single j' 1) → x = y ∧ j = j' := by
    intro x y z z' j j' hz b1 b2 b3 b4
    obtain ⟨-, h4, -⟩ := single_facts hL j j'
    obtain ⟨-, -, h5⟩ := single_facts hL j j'
    have h6 : z - z' = Pi.single j 1 ∧ z' = x ∨ z' - z = Pi.single j 1 ∧ z = x := by
      rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;> simp_all
    have h7 : z - z' = Pi.single j' 1 ∧ z' = y ∨ z' - z = Pi.single j' 1 ∧ z = y := by
      rcases b3 with rfl | rfl <;> rcases b4 with rfl | rfl <;> simp_all
    rcases h6 with ⟨h6, rfl⟩ | ⟨h6, rfl⟩ <;> rcases h7 with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · exact ⟨h8, h5 (h6.symm.trans h7)⟩
    · exact absurd (by rw [← h6, ← h7]; abel) h4
    · exact absurd (by rw [← h6, ← h7]; abel) h4
    · exact ⟨h8, h5 (h6.symm.trans h7)⟩
  by_cases hi : i = i'
  · subst hi
    have hz : z ≠ z' := fun h ↦ hee (by rw [h])
    apply hpq
    rcases a1 with ⟨b1, c1⟩ | ⟨b1, c1⟩ <;> rcases a1' with ⟨b2, c2⟩ | ⟨b2, c2⟩ <;>
      rcases a2 with ⟨b3, c3⟩ | ⟨b3, c3⟩ <;> rcases a2' with ⟨b4, c4⟩ | ⟨b4, c4⟩ <;>
      first
      | exact absurd (b1.symm.trans b2) hμν.ne
      | exact absurd (b2.symm.trans b1) hμν.ne
      | exact absurd (b3.symm.trans b4) hμν'.ne
      | exact absurd (b4.symm.trans b3) hμν'.ne
      | (obtain ⟨h3, h4⟩ := key hz c1 c2 c3 c4
         subst h3 h4 b1
         first
         | (subst b3; rfl)
         | exact absurd (b3 ▸ hμν) (lt_asymm hμν'))
  · -- one link of each direction
    have hplane : (i = μ ∧ i' = ν ∨ i = ν ∧ i' = μ) ∧ (i = μ' ∧ i' = ν' ∨ i = ν' ∧ i' = μ') := by
      grind
    obtain ⟨rfl, rfl⟩ : μ = μ' ∧ ν = ν' := by
      obtain ⟨b1, b2⟩ := hplane
      rcases b1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨h3, h4⟩
      · exact absurd (h3 ▸ h4 ▸ hμν) (lt_asymm hμν')
      · exact absurd (h3 ▸ h4 ▸ hμν) (lt_asymm hμν')
      · exact ⟨h4, h3⟩
    have hd : ∀ {z : Fin d → ZMod L} {j : Fin d}, (z = x ∨ z = x + Pi.single j 1) →
        (z = y ∨ z = y + Pi.single j 1) →
          x - y = 0 ∨ x - y = Pi.single j 1 ∨ x - y = -Pi.single j 1 := by
      intro z j b1 b2
      rcases b1 with rfl | rfl <;> rcases b2 with h | h
      · exact .inl (sub_eq_zero.2 h)
      · exact .inr (.inl (by rw [h]; abel))
      · exact .inr (.inr (by rw [← h]; abel))
      · exact .inl (sub_eq_zero.2 (add_right_cancel h))
    have hμ : x - y = 0 ∨ x - y = Pi.single ν 1 ∨ x - y = -Pi.single ν 1 := by grind
    have hν : x - y = 0 ∨ x - y = Pi.single μ 1 ∨ x - y = -Pi.single μ 1 := by grind
    have h0 : x - y = 0 := by
      obtain ⟨-, h4, h5⟩ := single_facts hL μ ν
      rcases hμ with h | h | h
      · exact h
      · rcases hν with h' | h' | h'
        · exact h'
        · exact absurd (h5 (h'.symm.trans h)) hμν.ne
        · exact absurd (by rw [← h, h']; abel) h4
      · rcases hν with h' | h' | h'
        · exact h'
        · refine absurd ?_ h4
          rw [← h', h]; abel
        · exact absurd (h5 (neg_injective (h'.symm.trans h))) hμν.ne
    exact hpq (by rw [sub_eq_zero.1 h0])

variable {s : (Fin d → ZMod L) → Bool}

/-- **A link of the torus is determined by its ends**, for `L ≥ 3`. -/
theorem eq_of_ends_torus (hL : 3 ≤ L) (e e' : (Fin d → ZMod L) × Fin d)
    (h : fullEnd (hypercubicTorus L d) s e = fullEnd (hypercubicTorus L d) s e')
    (h' : freeEnd (hypercubicTorus L d) s e = freeEnd (hypercubicTorus L d) s e') : e = e' := by
  have h1 : ∀ e, ({(hypercubicTorus L d).src e, (hypercubicTorus L d).dst e} :
      Set (Fin d → ZMod L)) =
      {fullEnd (hypercubicTorus L d) s e, freeEnd (hypercubicTorus L d) s e} := fun e ↦ by
    rcases ends_cases (Λ := hypercubicTorus L d) (s := s) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
  exact eq_of_hypercubic_pair_eq hL (by rw [h1, h1, h, h'])

variable (hs : ∀ e, s ((hypercubicTorus L d).dst e) = !s ((hypercubicTorus L d).src e))

include hs

/-- `2 d` links meet at every vertex of `A`. -/
theorem card_freeEnd_torus [NeZero L] (hL : 3 ≤ L) (x : Fin d → ZMod L) (hx : s x = false) :
    (Finset.univ.filter fun e ↦ freeEnd (hypercubicTorus L d) s e = x).card = 2 * d := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [← card_filter_incident_hypercubicTorus x]
  refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)
  have h1 := s_fullEnd hs e
  rcases ends_cases (Λ := hypercubicTorus L d) (s := s) e with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h3]
    refine ⟨fun h ↦ .inr h.symm, fun h ↦ ?_⟩
    rcases h with h | h
    · rw [h2, ← h, hx] at h1; exact absurd h1 Bool.false_ne_true
    · exact h.symm
  · rw [h3]
    refine ⟨fun h ↦ .inl h.symm, fun h ↦ ?_⟩
    rcases h with h | h
    · exact h.symm
    · rw [h2, ← h, hx] at h1; exact absurd h1 Bool.false_ne_true

/-- `2 d` links meet at every vertex of `B`. -/
theorem card_fullEnd_torus [NeZero L] (hL : 3 ≤ L) (x : Fin d → ZMod L) (hx : s x = true) :
    (Finset.univ.filter fun e ↦ fullEnd (hypercubicTorus L d) s e = x).card = 2 * d := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [← card_filter_incident_hypercubicTorus x]
  refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)
  have h1 := s_freeEnd hs e
  rcases ends_cases (Λ := hypercubicTorus L d) (s := s) e with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2]
    refine ⟨fun h ↦ .inl h.symm, fun h ↦ ?_⟩
    rcases h with h | h
    · exact h.symm
    · rw [h3, ← h, hx] at h1; exact absurd h1.symm Bool.false_ne_true
  · rw [h2]
    refine ⟨fun h ↦ .inr h.symm, fun h ↦ ?_⟩
    rcases h with h | h
    · rw [h3, ← h, hx] at h1; exact absurd h1.symm Bool.false_ne_true
    · exact h.symm

/-- **The translations between vertices of `A`** preserve the two colours. -/
theorem colour_add_torus [NeZero L] {x x' : Fin d → ZMod L} (hx : s x = false) (hx' : s x' = false)
    (v : Fin d → ZMod L) : s (v + (x' - x)) = s v := by
  set w := x' - x with hw
  have hstep : ∀ (v : Fin d → ZMod L) (i : Fin d), s (v + Pi.single i 1) = !s v := fun v i ↦
    hs (v, i)
  have h1 : ∀ {v v' : Fin d → ZMod L}, (hypercubicTorus L d).Path v v' →
      (s (v + w) ^^ s v) = (s (v' + w) ^^ s v') := fun p ↦ by
    have h2 : ∀ e : (Fin d → ZMod L) × Fin d,
        (s ((hypercubicTorus L d).dst e + w) ^^ s ((hypercubicTorus L d).dst e)) =
          (s ((hypercubicTorus L d).src e + w) ^^ s ((hypercubicTorus L d).src e)) := fun e ↦ by
      change (s (e.1 + Pi.single e.2 1 + w) ^^ s (e.1 + Pi.single e.2 1)) = (s (e.1 + w) ^^ s e.1)
      rw [add_right_comm, hstep, hstep]
      cases s (e.1 + w) <;> cases s e.1 <;> rfl
    induction p with
    | nil _ => rfl
    | forward e p ih => rw [← ih, h2]
    | backward e p ih => rw [← ih, h2]
  obtain ⟨p⟩ := _root_.LGT.hypercubicTorus_connected x v
  have h3 := h1 p
  rw [show x + w = x' by rw [hw]; abel, hx, hx'] at h3
  revert h3
  cases s (v + w) <;> cases s v <;> simp

end Plaquettes

/-! ### The fillings -/

section Filling

variable [NeZero L] [NeZero d]

/-- The numbers below `4 d` of a given parity and with `r / 2 < k`. -/
private theorem card_filter_label {ε k : ℕ} (hε : ε < 2) (hk : k ≤ 2 * d) :
    (Finset.univ.filter fun r : ZMod (4 * d) ↦ r.val % 2 = ε ∧ r.val / 2 < k).card = k := by
  have hd : 0 < d := NeZero.pos d
  have : NeZero (4 * d) := ⟨by omega⟩
  have hval : ∀ j ∈ Finset.range k, ((2 * j + ε : ℕ) : ZMod (4 * d)).val = 2 * j + ε :=
    fun j hj ↦ ZMod.val_cast_of_lt (by have := Finset.mem_range.1 hj; omega)
  conv_rhs => rw [← Finset.card_range k]
  symm
  refine Finset.card_nbij (fun j ↦ ((2 * j + ε : ℕ) : ZMod (4 * d))) (fun j hj ↦ ?_)
    (fun j hj j' hj' h ↦ ?_) fun r hr ↦ ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := Finset.mem_range.1 hj
    rw [hval j hj]
    omega
  · have h1 := congrArg ZMod.val h
    dsimp only at h1
    rw [hval j hj, hval j' hj'] at h1
    omega
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
    refine ⟨r.val / 2, Finset.mem_coe.2 (Finset.mem_range.2 h2), ?_⟩
    have h3 : 2 * (r.val / 2) + ε = r.val := by omega
    dsimp only
    rw [h3, ZMod.natCast_zmod_val]

/-- **The label of a vertex**, `∑_i (2 i + 1) x_i mod 4 d`. -/
def oddLabel (hL : 4 * d ∣ L) (x : Fin d → ZMod L) : ZMod (4 * d) :=
  ∑ i : Fin d, ((2 * i.val + 1 : ℕ) : ZMod (4 * d)) * ZMod.castHom hL (ZMod (4 * d)) (x i)

omit [NeZero L] [NeZero d] in
theorem oddLabel_add_single (hL : 4 * d ∣ L) (x : Fin d → ZMod L) (i : Fin d) :
    oddLabel hL (x + Pi.single i 1) = oddLabel hL x + ((2 * i.val + 1 : ℕ) : ZMod (4 * d)) :=
  by
  rw [oddLabel, oddLabel]
  simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, mul_zero])
    fun h ↦ absurd (Finset.mem_univ i) h, Pi.single_eq_same, map_one, mul_one]

private theorem val_mod_two (r : ZMod (4 * d)) :
    ((r.val % 2 : ℕ) : ZMod 2) = ZMod.castHom (⟨2 * d, by ring⟩ : 2 ∣ 4 * d) (ZMod 2) r := by
  have : NeZero (4 * d) := ⟨by have := NeZero.pos d; omega⟩
  rw [ZMod.natCast_mod, ZMod.castHom_apply, ZMod.cast_eq_val]

variable {s : (Fin d → ZMod L) → Bool}
  (hs : ∀ e, s ((hypercubicTorus L d).dst e) = !s ((hypercubicTorus L d).src e))

include hs

/-- **A filling with `k` full neighbours of every vertex of `B`**, for `4 d ∣ L` and `k ≤ 2 d`. -/
theorem exists_filling_torus (hL : 4 * d ∣ L) {k : ℕ} (hk : k ≤ 2 * d) :
    ∃ ν : (Fin d → ZMod L) → Bool, ∀ z, s z = true →
      fullNeighbours (hypercubicTorus L d) s ν z = k := by
  classical
  have hd : 0 < d := NeZero.pos d
  have : NeZero (4 * d) := ⟨by omega⟩
  have hL3 : 3 ≤ L := by have := Nat.le_of_dvd (NeZero.pos L) hL; omega
  refine ⟨fun x ↦ decide ((oddLabel hL x).val / 2 < k), fun z hz ↦ ?_⟩
  -- the label of the other end of a link at `z`
  let g : (Fin d → ZMod L) × Fin d → ZMod (4 * d) := fun e ↦
    oddLabel hL (freeEnd (hypercubicTorus L d) s e)
  have hg : ∀ e, fullEnd (hypercubicTorus L d) s e = z →
      (e.1 = z ∧ g e = oddLabel hL z + ((2 * e.2.val + 1 : ℕ) : ZMod (4 * d))) ∨
        (e.1 + Pi.single e.2 1 = z ∧
          g e = oddLabel hL z - ((2 * e.2.val + 1 : ℕ) : ZMod (4 * d))) := fun e he ↦ by
    rcases ends_cases (Λ := hypercubicTorus L d) (s := s) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have h3 : e.1 = z := h1.symm.trans he
      refine ⟨h3, ?_⟩
      simp only [g]
      rw [h2, ← h3]
      exact oddLabel_add_single hL e.1 e.2
    · right
      have h3 : e.1 + Pi.single e.2 1 = z := h1.symm.trans he
      refine ⟨h3, ?_⟩
      simp only [g]
      rw [h2, ← h3, oddLabel_add_single, add_sub_cancel_right]
  set S := Finset.univ.filter fun e ↦ fullEnd (hypercubicTorus L d) s e = z with hS
  have hval : ∀ i : Fin d, ((2 * i.val + 1 : ℕ) : ZMod (4 * d)).val = 2 * i.val + 1 := fun i ↦
    ZMod.val_cast_of_lt (by have := i.isLt; omega)
  have hinj : Set.InjOn g S := fun e he e' he' h ↦ by
    have h1 := hg e (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    have h2 := hg e' (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2
    have hopp : ∀ i j : Fin d, ((2 * i.val + 1 : ℕ) : ZMod (4 * d)) ≠
        -((2 * j.val + 1 : ℕ) : ZMod (4 * d)) := fun i j h ↦ by
      have h3 : ((2 * i.val + 1 + (2 * j.val + 1) : ℕ) : ZMod (4 * d)) = 0 := by
        rw [Nat.cast_add, h, neg_add_cancel]
      have h4 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
      have := i.isLt
      have := j.isLt
      omega
    have hsame : ∀ i j : Fin d, ((2 * i.val + 1 : ℕ) : ZMod (4 * d)) =
        ((2 * j.val + 1 : ℕ) : ZMod (4 * d)) → i = j := fun i j h ↦ by
      have h3 := congrArg ZMod.val h
      rw [hval, hval] at h3
      exact Fin.ext (by omega)
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      rw [h4, h6] at h
    · exact Prod.ext (h3.trans h5.symm) (hsame _ _ (add_left_cancel h))
    · rw [sub_eq_add_neg] at h
      exact absurd (add_left_cancel h) (hopp _ _)
    · rw [sub_eq_add_neg] at h
      exact absurd (add_left_cancel h).symm (hopp _ _)
    · have h7 := hsame _ _ (sub_right_injective h)
      rw [h7] at h3
      exact Prod.ext (add_right_cancel (h3.trans h5.symm)) h7
  -- the parity of the labels
  have hpar : ∀ e ∈ S, (g e).val % 2 = 1 - (oddLabel hL z).val % 2 := fun e he ↦ by
    have h1 : ZMod.castHom (⟨2 * d, by ring⟩ : 2 ∣ 4 * d) (ZMod 2) (g e) =
        ZMod.castHom (⟨2 * d, by ring⟩ : 2 ∣ 4 * d) (ZMod 2) (oddLabel hL z) + 1 := by
      have h2 : ZMod.castHom (⟨2 * d, by ring⟩ : 2 ∣ 4 * d) (ZMod 2)
          ((2 * e.2.val + 1 : ℕ) : ZMod (4 * d)) = 1 := by
        rw [map_natCast]
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rcases hg e (Finset.mem_filter.1 he).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · rw [map_add, h2]
      · rw [map_sub, h2, sub_eq_add_neg]; rfl
    rw [← val_mod_two, ← val_mod_two] at h1
    rcases Nat.mod_two_eq_zero_or_one (g e).val with h2 | h2 <;>
      rcases Nat.mod_two_eq_zero_or_one (oddLabel hL z).val with h3 | h3 <;>
      rw [h2, h3] at h1 ⊢ <;> revert h1 <;> decide
  set ε := 1 - (oddLabel hL z).val % 2 with hε
  have hε2 : ε < 2 := by omega
  have himage : S.image g = Finset.univ.filter fun r : ZMod (4 * d) ↦ r.val % 2 = ε := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpar e he⟩
    · rw [Finset.card_image_of_injOn hinj, card_fullEnd_torus hs hL3 z hz,
        ← card_filter_label (d := d) hε2 le_rfl]
      refine Finset.card_le_card fun r hr ↦ ?_
      have h1 := (Finset.mem_filter.1 hr).2
      have h2 := r.val_lt
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by omega⟩
  -- the full neighbours
  have h1 : (Finset.univ.filter fun e ↦ fullEnd (hypercubicTorus L d) s e = z ∧
      decide ((oddLabel hL (freeEnd (hypercubicTorus L d) s e)).val / 2 < k) = true) =
        S.filter fun e ↦ (g e).val / 2 < k := by
    rw [hS, Finset.filter_filter]
    exact Finset.filter_congr fun e _ ↦ by simp only [decide_eq_true_eq, g]
  have h2 : ((S.filter fun e ↦ (g e).val / 2 < k).image g) =
      Finset.univ.filter fun r : ZMod (4 * d) ↦ r.val % 2 = ε ∧ r.val / 2 < k := by
    rw [← Finset.filter_filter, ← himage, Finset.filter_image]
  calc _ = (S.filter fun e ↦ (g e).val / 2 < k).card := congrArg Finset.card h1
    _ = ((S.filter fun e ↦ (g e).val / 2 < k).image g).card :=
        (Finset.card_image_of_injOn (hinj.mono fun e he ↦
          Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1)).symm
    _ = k := by rw [h2, card_filter_label hε2 hk]

/-- **Full vertices without a common neighbour**: for `4 d ∣ L` and `4 d B ≤ |V|` there is a filling
with `B` full vertices of `A` such that every vertex has at most one full neighbour. -/
theorem exists_filling_of_card (hL : 4 * d ∣ L) (hL3 : 3 ≤ L)
    (hB : 2 * (Finset.univ.filter fun v ↦ s v = true).card = Fintype.card (Fin d → ZMod L)) {B : ℕ}
    (hBV : 4 * d * B ≤ Fintype.card (Fin d → ZMod L)) :
    ∃ ν : (Fin d → ZMod L) → Bool, freeNumber s ν = B ∧
      ∑ z, ((fullNeighbours (hypercubicTorus L d) s ν z).choose 2 : ℝ) = 0 := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨ν, hν⟩ := exists_filling_torus hs hL (k := 1) (by omega)
  have h1 := (sum_choose_two_of_forall_eq hs (card_freeEnd_torus hs hL3) hν).2
  have h2 : B ≤ freeNumber s ν := by
    refine Nat.le_of_mul_le_mul_left (c := 4 * d) ?_ (by omega)
    refine hBV.trans (le_of_eq ?_)
    rw [← hB, ← one_mul (Finset.card _), ← h1]
    ring
  obtain ⟨S, hS, hSB⟩ := Finset.exists_subset_card_eq h2
  refine ⟨fun v ↦ decide (v ∈ S), ?_, Finset.sum_eq_zero fun z _ ↦ ?_⟩
  · rw [← hSB, freeNumber]
    refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.1 (hS h)).2.1, h⟩⟩
  · have h3 : fullNeighbours (hypercubicTorus L d) s (fun v ↦ decide (v ∈ S)) z ≤ 1 := by
      by_cases hz : s z = true
      · rw [← hν z hz]
        refine Finset.card_le_card fun e he ↦ ?_
        obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4,
          (Finset.mem_filter.1 (hS (of_decide_eq_true h5))).2.2⟩
      · rw [fullNeighbours_eq_zero hs (by simpa using hz)]
        exact zero_le_one
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end Filling

end MatterSites

end YangMills

end LGT

end
