/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingMask
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Branching and nonbipartite hopping graphs

A star gives two different masks for one exchange. Commuting out and back permits
toggling two spectators on any exchange. If no triangle of bare exchanges is
available, the bare neighbours of a fixed root give a two-colouring. This extends
the triangle theorem in HoppingGraph. Move to QICLean with that file.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simultaneous real Lie algebra of the graph. -/
abbrev algebra (G : SimpleGraph V) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Finset V) (Finset V) ℝ) (edgeRot G)

variable {G : SimpleGraph V} {i j k a b c u : V} {m n : V → Bool}

theorem edge_mem (h : G.Adj i j) : pairRot i j ∈ algebra G :=
  LieSubalgebra.subset_lieSpan ⟨i, j, h, rfl⟩

theorem le_number (G : SimpleGraph V) : algebra G ≤ numberLie V := by
  apply LieSubalgebra.lieSpan_le.2
  rintro _ ⟨i, j, h, rfl⟩
  exact pairRot_mem_numberLie h.ne

/-- An available mask, normalized to vanish on the endpoints. -/
structure Has (G : SimpleGraph V) (i j : V) (m : V → Bool) : Prop where
  left : m i = false
  right : m j = false
  mem : dressed i j m ∈ algebra G

theorem Has.symm (h : Has G i j m) : Has G j i m := by
  refine ⟨h.right, h.left, ?_⟩
  rw [dressed_swap]
  exact (algebra G).neg_mem h.mem

theorem Has.edge (h : G.Adj i j) : Has G i j (fun _ ↦ false) :=
  ⟨rfl, rfl, by rw [dressed_zero h.ne]; exact edge_mem h⟩

theorem Has.chain (h : Has G i j m) (g : Has G j k n) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : Has G i k (join i j k m n) := by
  refine ⟨by simp [join, hij], by simp [join, hjk.symm], ?_⟩
  rw [← dressed_chain hij hjk hik]
  exact (algebra G).lie_mem h.mem g.mem

theorem exists_mask (hG : G.Connected) (hij : i ≠ j) : ∃ m, Has G i j m := by
  obtain ⟨w⟩ := hG.preconnected i j
  clear hG
  induction w with
  | nil => exact absurd rfl hij
  | @cons i k j h w ih =>
    by_cases hkj : k = j
    · subst k
      exact ⟨_, .edge h⟩
    obtain ⟨m, hm⟩ := ih hkj
    exact ⟨_, (Has.edge h).chain hm h.ne hkj hij⟩

/-- Toggle the two spectator bits in a mask. -/
def toggle (a b : V) (m : V → Bool) (x : V) := m x ^^ ((x == a) ^^ (x == b))

/-- The commutator closure on this pair admits a given change of mask. -/
def Flip (G : SimpleGraph V) (i j a b : V) : Prop :=
  ∀ ⦃m⦄, Has G i j m → Has G i j (toggle a b m)

theorem Flip.symm (h : Flip G i j a b) : Flip G j i a b :=
  fun _ hm ↦ (h hm.symm).symm

theorem Flip.comm (h : Flip G i j a b) : Flip G i j b a := by
  have e : toggle b a = toggle a b := by funext f x; simp [toggle, Bool.xor_comm]
  intro f hf
  rw [e]
  exact h hf

private theorem corner (h : G.Adj u a) (g : G.Adj u b) (hab : a ≠ b) :
    Has G a b (fun x ↦ x == u) := by
  have t := (Has.edge h.symm).chain (.edge g) h.ne.symm g.ne hab
  have e : join a u b (fun _ ↦ false) (fun _ ↦ false) = (fun x ↦ x == u) := by
    funext x
    unfold join
    grind
  rwa [e] at t

/-- The fourth vertex distinguishes two length-two routes in the mask calculus. -/
private theorem star (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Flip G u a b c := by
  have hua := ha.ne
  have hub := hb.ne
  have huc := hc.ne
  have t := (corner ha hb hab).chain (corner hb hc hbc) hab hbc hac
  have e : join a b c (fun x ↦ x == u) (fun x ↦ x == u) = (fun x ↦ x == b) := by
    funext x
    unfold join
    grind
  rw [e] at t
  intro f hf
  have v := (hf.chain (corner ha hc hac) hua hac huc).chain t.symm huc hac.symm hua
  have d : join u c a (join u a c f (fun x ↦ x == u)) (fun x ↦ x == b) = toggle b c f := by
    have hf₁ := hf.left
    have hf₂ := hf.right
    funext x
    simp only [join, toggle]
    grind
  rwa [d] at v

/-- Move the second endpoint. Its old position becomes a spectator. -/
private theorem Flip.transport (h : Flip G i j a b) (hG : G.Connected)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    Flip G i k (if a = k then j else a) (if b = k then j else b) := by
  obtain ⟨n, hn⟩ := exists_mask hG hjk
  intro f hf
  have v := (h (hf.chain hn.symm hik hjk.symm hij)).chain hn hij hjk hik
  have d : join i j k (toggle a b (join i k j f n)) n =
      toggle (if a = k then j else a) (if b = k then j else b) f := by
    have hf₁ := hf.left
    have hf₂ := hf.right
    funext x
    by_cases h : x = j
    · subst x
      cases e : n i <;> cases f₁ : f j <;> simp only [join, toggle, e, f₁] <;> grind
    by_cases hx : x = i ∨ x = k
    · simp only [join, toggle, h, hx, ↓reduceIte]
      grind
    obtain ⟨hi, hk⟩ := not_or.mp hx
    simp only [join, toggle, h, hi, hk, ↓reduceIte, or_self]
    cases e : n x <;> cases f₁ : f x <;> grind
  rwa [d] at v


/-- Three distinct neighbours. Extra edges among them are allowed. -/
def Branching (G : SimpleGraph V) : Prop :=
  ∃ u a b c, G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

omit [DecidableEq V] in
theorem branching_iff_degree [DecidableRel G.Adj] :
    Branching G ↔ ∃ u, 3 ≤ G.degree u := by
  simp only [Branching, ← SimpleGraph.card_neighborFinset_eq_degree,
    show ∀ n : ℕ, 3 ≤ n ↔ 2 < n from fun _ ↦ Iff.rfl, Finset.two_lt_card_iff,
    SimpleGraph.mem_neighborFinset]

private def Flexible (G : SimpleGraph V) (i j : V) : Prop :=
  ∀ ⦃a b⦄, i ≠ a → i ≠ b → j ≠ a → j ≠ b → a ≠ b → Flip G i j a b

private theorem Flexible.symm (h : Flexible G i j) : Flexible G j i :=
  fun _ _ h₁ h₂ h₃ h₄ h₅ ↦ (h h₃ h₄ h₁ h₂ h₅).symm

private theorem Flexible.move (h : Flexible G i j) (hG : G.Connected)
    (hij : i ≠ j) (hik : i ≠ k) : Flexible G i k := by
  by_cases hjk : j = k
  · rwa [← hjk]
  intro a b hia hib hka hkb hab
  by_cases ha : a = j
  · subst a
    simpa [hab.symm, hkb.symm] using
      (h hik hib hjk hab hkb).transport hG hij hik hjk hik hib hjk hab
  by_cases hb : b = j
  · subst b
    simpa [ha, hka.symm] using
      (h hia hik (Ne.symm ha) hjk hka.symm).transport hG hij hik hjk hia hik (Ne.symm ha) hjk
  simpa [hka.symm, hkb.symm] using
    (h hia hib (Ne.symm ha) (Ne.symm hb) hab).transport hG hij hik hjk hia hib
      (Ne.symm ha) (Ne.symm hb)

private theorem Flip.replace (h : Flip G i j a b) (hG : G.Connected) (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b)
    (hic : i ≠ c) (hjc : j ≠ c) (hac : a ≠ c) : Flip G i j a c := by
  by_cases hbc : b = c
  · rwa [← hbc]
  have h₁ : Flip G i b a j := by
    simpa [hab] using h.transport hG hij hib hjb hia hib hja hjb
  have h₂ : Flip G i c a j := by
    simpa [hac, hjc] using h₁.transport hG hib hic hbc hia hij hab.symm hjb.symm
  simpa [hja.symm] using h₂.transport hG hic hij hjc.symm hia hij hac.symm hjc.symm

private theorem flexible (hG : G.Connected) (hB : Branching G) (hij : i ≠ j) :
    Flexible G i j := by
  obtain ⟨u, a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hB
  have h : Flexible G u a := by
    intro x y hux huy hax hay hxy
    have seed := star ha hb hc hab hac hbc
    by_cases hbx : b = x
    · subst x
      exact seed.replace hG ha.ne hb.ne hc.ne hab hac hbc huy hay hxy
    have t := seed.replace hG ha.ne hb.ne hc.ne hab hac hbc hux hax hbx
    exact t.comm.replace hG ha.ne hux hb.ne hax hab (Ne.symm hbx) huy hay hxy
  by_cases hui : u = i
  · subst i
    exact h.move hG ha.ne hij
  exact (h.move hG ha.ne hui).symm.move hG (Ne.symm hui) hij

/-- All even changes of spectator mask, one pair at a time. -/
theorem flip_of_branching (hG : G.Connected) (hB : Branching G) (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    Flip G i j a b := flexible hG hB hij hia hib hja hjb hab

private theorem reduce_mask (hG : G.Connected) (hB : Branching G) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    Has G i j (fun _ ↦ false) ∨ Has G i j (fun x ↦ x == k) := by
  have key (s : Finset V) : ∀ m, Has G i j m → ∃ n, Has G i j n ∧
      ∀ x ∈ s, x ≠ k → n x = false := by
    induction s using Finset.induction_on with
    | empty => exact fun m hm ↦ ⟨m, hm, by simp⟩
    | @insert a s _ ih =>
      intro m hm
      obtain ⟨n, hn, h⟩ := ih m hm
      by_cases ha : n a = false ∨ a = k
      · exact ⟨n, hn, by grind⟩
      have hi := hn.left
      have hj := hn.right
      refine ⟨_, flip_of_branching hG hB hij (a := a) (by grind) hik (by grind) hjk
        (by grind) hn, ?_⟩
      unfold toggle
      grind
  obtain ⟨m, hm⟩ := exists_mask hG hij
  obtain ⟨n, hn, h⟩ := key Finset.univ m hm
  by_cases hk : n k = false
  · left
    rwa [show n = (fun _ ↦ false) by funext x; have := h x (Finset.mem_univ _); grind] at hn
  · right
    have e : n = (fun x ↦ x == k) := by
      funext x
      by_cases hx : x = k
      · subst x
        simp [Bool.eq_true_of_not_eq_false hk]
      · simp [hx, h x (Finset.mem_univ _) hx]
    rwa [e] at hn

private theorem edge_or_edge (hG : G.Connected) (hB : Branching G)
    (hij : i ≠ j) (hik : i ≠ k) (h : G.Adj j k) :
    pairRot i j ∈ algebra G ∨ pairRot i k ∈ algebra G := by
  rcases reduce_mask hG hB hij hik h.ne with hj | hj
  · exact Or.inl (dressed_zero hij ▸ hj.mem)
  right
  have t := (hj.chain (.edge h) hij h.ne hik).mem
  have e : join i j k (fun x ↦ x == k) (fun _ ↦ false) = (fun _ ↦ false) := by
    funext x
    unfold join
    grind
  rwa [e, dressed_zero hik] at t

/-- **Every connected nonbipartite branching graph has simultaneous full control.**
The triangle may be absent from the graph. The conclusion refers to the same
real generators as the numerical observation in arXiv:2610.07173v1, main.tex line 174. -/
theorem full_of_branching (hG : G.Connected) (hB : Branching G) (h : ¬ G.IsBipartite) :
    algebra G = numberLie V := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun i j ↦ i ≠ j ∧ pairRot i j ∈ algebra G
      symm := by
        constructor
        rintro i j ⟨hij, hm⟩
        exact ⟨hij.symm, by rw [pairRot_swap]; exact (algebra G).neg_mem hm⟩
      loopless := ⟨fun i a ↦ a.1 rfl⟩ }
  have le : G ≤ H := fun _ _ hij ↦ ⟨hij.ne, edge_mem hij⟩
  obtain ⟨u⟩ := hG.nonempty
  have tri : ∃ i j, H.Adj u i ∧ H.Adj i j ∧ H.Adj u j := by
    by_contra ht
    apply h
    let C : G.Coloring Bool := .mk (fun i ↦ decide (H.Adj u i)) (by
      intro i j hij he
      have e : H.Adj u i ↔ H.Adj u j := by simpa using he
      by_cases hui : H.Adj u i
      · exact ht ⟨i, j, hui, le hij, e.mp hui⟩
      have huj := mt e.mpr hui
      have hi : u ≠ i := by rintro rfl; exact huj (le hij)
      have hj : u ≠ j := by rintro rfl; exact hui (le hij.symm)
      exact (edge_or_edge hG hB hi hj hij).elim (fun t ↦ hui ⟨hi, t⟩) (fun t ↦ huj ⟨hj, t⟩))
    simpa using C.colorable
  obtain ⟨i, j, hi, hij, hj⟩ := tri
  refine le_antisymm (le_number G) ?_
  rw [← lieSpan_pairRot (hG.mono le) hi hij hj]
  apply LieSubalgebra.lieSpan_le.2
  rintro _ ⟨a, b, hab, rfl⟩
  exact hab.2

end ManyBody.Hopping
