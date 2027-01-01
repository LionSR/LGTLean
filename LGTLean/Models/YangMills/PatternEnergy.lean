/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.TorusWalls
import LGTLean.Models.YangMills.EvenFermionNet
import LGTLean.Reduction.SecondOrderHopping
import LGTLean.Reduction.TwoPatterns

/-!
# The two patterns of massless staggered quarks

Consider a lattice gauge theory with one species of fermions, `N` states of colour, at the vertices
of a bipartite connected lattice. At strong coupling the hopping of massless fermions gives, in the
second order, the energy

`H₀ = Σ_e (a_e E_e² + J w_e)`, `w_e = 1 - (n_x (N - n_y) + n_y (N - n_x)) / N²`,

with the numbers `n_x`, `n_y` of the fermions at the ends of the link `e` (`LGT.wallEnergy`). It
vanishes on two configurations without flux, the **patterns**, in which the vertices are empty and
full in turn (`LGT.YangMills.MatterSites.pattern`). This file proves that the local operators that
commute with a charge conjugation cannot distinguish or connect the two patterns, in the form that
is needed for the gap above them (`LGT.PatternGap.exists_gap`):

* `LGT.YangMills.MatterSites.IsConjugationOp.isPatternSpace`: the spaces of the even operators that
  commute with the charge conjugation and do not change the energies outside their support satisfy
  `LGT.PatternGap.IsPatternSpace`, for the supports that are unions of the sites of a link over a
  connected set of links. Supports with fewer sites than there are vertices are small.
* `LGT.YangMills.MatterSites.le_sum_patternEnergy`: the energy of the other configurations, from
  a bound of the wall energy; on the torus `(ℤ/L)^D`, `L ≥ 2` even, it is at least `2 D J/N`
  (`LGT.YangMills.MatterSites.two_mul_div_le_sum_patternEnergy`).

For the steps that remove the flux the same spaces are used with the electric energies alone
(`LGT.YangMills.MatterSites.isPatternSpace_electric`).

No Gauss law is used: the states are all functions of the links and the fermions. The idle factors
of the sites (`LGTLean/Models/YangMills/MatterSites.lean`) have an energy of their own.

**Scope.** This is the model side of `docs/conjectures/two_pattern_gap.md`. The transformation of
the Hamiltonian to `H₀` with small local corrections is not in this file.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

/-! ### The walls on the torus -/

/-- **The least energy of the walls on the torus**: let `c` be a two-colouring of the torus
`(ℤ/L)^D`, `L ≥ 2`, and let `n_x ≤ N` be numbers of fermions other than the two patterns, in which
the vertices are empty and full in turn. Then `Σ_e w_e ≥ 2 D/N`. -/
theorem two_mul_div_le_sum_wallEnergy {D L : ℕ} [NeZero L] (hL : 2 ≤ L) {N : ℕ} (hN : 0 < N)
    {c : (Fin D → ZMod L) → Bool} (hc : ∀ x i, c (TorusWalls.next x i) = !c x)
    {k : (Fin D → ZMod L) → ℕ} (hk : ∀ x, k x ≤ N)
    (h0 : ∃ x, k x ≠ if c x then N else 0) (h1 : ∃ x, k x ≠ if c x then 0 else N) :
    2 * D / (N : ℝ) ≤ ∑ e : (Fin D → ZMod L) × Fin D,
      wallEnergy N (k e.1) (k (TorusWalls.next e.1 e.2)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine (TorusWalls.two_mul_div_le_sum_walls hL hN (n := fun x ↦ if c x then N - k x else k x)
    (fun x ↦ ?_) ?_ ?_).trans_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
  · split_ifs
    exacts [Nat.sub_le _ _, hk x]
  · obtain ⟨x, hx⟩ := h0
    refine ⟨x, ?_⟩
    have := hk x
    split_ifs at hx ⊢ <;> omega
  · obtain ⟨x, hx⟩ := h1
    refine ⟨x, ?_⟩
    have := hk x
    split_ifs at hx ⊢ <;> omega
  · rw [hc]
    have h2 := hk e.1
    have h3 := hk (TorusWalls.next e.1 e.2)
    rw [wallEnergy]
    cases c e.1
    · simp only [Bool.false_eq_true, Bool.not_false, ite_true, ite_false]
      rw [Nat.cast_sub h3]
      field_simp
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      rw [Nat.cast_sub h2]
      field_simp
      ring

/-- **The energy of the walls of empty and full vertices** on the torus: at least `2 D` for every
configuration other than the two patterns. -/
theorem two_mul_le_sum_wallEnergy {D L : ℕ} [NeZero L] (hL : 2 ≤ L) {N : ℕ} (hN : 0 < N)
    {c : (Fin D → ZMod L) → Bool} (hc : ∀ x i, c (TorusWalls.next x i) = !c x)
    {k : (Fin D → ZMod L) → ℕ} (hk : ∀ x, k x = 0 ∨ k x = N)
    (h0 : ∃ x, k x ≠ if c x then N else 0) (h1 : ∃ x, k x ≠ if c x then 0 else N) :
    (2 * D : ℝ) ≤ ∑ e : (Fin D → ZMod L) × Fin D,
      wallEnergy N (k e.1) (k (TorusWalls.next e.1 e.2)) := by
  let s : (Fin D → ZMod L) → Bool := fun x ↦ decide (k x = if c x then N else 0)
  have hkN : ∀ x, k x ≤ N := fun x ↦ by rcases hk x with h | h <;> omega
  have h2 := TorusWalls.two_mul_le_card_walls hL (s := s) (by
    obtain ⟨x, hx⟩ := h0
    obtain ⟨y, hy⟩ := h1
    refine ⟨x, y, ?_⟩
    have h3 : s x = false := decide_eq_false hx
    have h4 : s y = true := decide_eq_true (by
      rcases hk y with h | h <;> cases h5 : c y <;> simp_all)
    rw [h3, h4]
    exact Bool.false_ne_true)
  calc (2 * D : ℝ) ≤ (TorusWalls.walls s).card := by exact_mod_cast h2
    _ = ∑ e ∈ TorusWalls.walls s, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ TorusWalls.walls s, wallEnergy N (k e.1) (k (TorusWalls.next e.1 e.2)) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have h3 : s e.1 ≠ s (TorusWalls.next e.1 e.2) := (Finset.mem_filter.1 he).2
        have h4 : k (TorusWalls.next e.1 e.2) = k e.1 := by
          have hc' := hc e.1 e.2
          simp only [s, hc'] at h3
          by_contra h4
          refine h3 ?_
          rcases hk e.1 with h | h <;> rcases hk (TorusWalls.next e.1 e.2) with h' | h' <;>
            cases h5 : c e.1 <;> simp_all
        rw [h4, wallEnergy]
        rcases hk e.1 with h | h <;> rw [h] <;> simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
        wallEnergy_nonneg (hkN _) (hkN _)

namespace MatterSites

variable {V E κ n : Type*} [Fintype n] [DecidableEq V] [DecidableEq E]

/-! ### The energies and the patterns -/

/-- An empty or a full vertex. -/
def fill (n : Type*) [Fintype n] (f : Bool) : Finset n := if f then Finset.univ else ∅

theorem fill_inj [Nonempty n] {f f' : Bool} : fill n f = fill n f' ↔ f = f' := by
  have h : (∅ : Finset n) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  cases f <;> cases f' <;> simp [fill, h, h.symm]

theorem card_fill (f : Bool) : (fill n f).card = if f then Fintype.card n else 0 := by
  cases f <;> simp [fill]

/-- There is no wall if one end is empty and the other full. -/
theorem wallEnergy_fill_not [Nonempty n] (f : Bool) :
    wallEnergy (Fintype.card n) (fill n f).card (fill n !f).card = 0 := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  rw [card_fill, card_fill]
  cases f
  · exact wallEnergy_zero_full hN
  · exact (wallEnergy_comm _ _ _).trans (wallEnergy_zero_full hN)

/-- There is a wall if both ends are empty or both full. -/
theorem wallEnergy_fill_self [Nonempty n] (f : Bool) :
    wallEnergy (Fintype.card n) (fill n f).card (fill n f).card ≠ 0 := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  rw [Ne, wallEnergy_eq_zero_iff hN (Finset.card_le_univ _) (Finset.card_le_univ _), card_fill]
  cases f <;> simp [hN, hN.symm]

open Classical in
/-- **The energies of the configurations.** The electric energy of a link `e` is a sum of two
functions `u false e`, `u true e` of the state of the link; with the first one goes the energy of a
wall. In the other terms the excited states of the idle factor of a site have the energy `Ji`. The
electric energy is split because the pair of the two values may determine the representation of the
gauge group to which the state of a link belongs, while the sum need not; for the energy alone
`u true = 0` would do. -/
def patternEnergy (Λ : Lattice V E) (o : κ) (u : Bool → E → κ → ℝ) (J Ji : ℝ) :
    E × Bool ⊕ (E ⊕ V) → (E ⊕ V → κ × Finset n) → ℝ
  | .inl (e, false), x => u false e (x (.inl e)).1 +
      J * wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card (x (.inr (Λ.dst e))).2.card
  | .inl (e, true), x => u true e (x (.inl e)).1
  | .inr s, x => if idleValue o ∅ s x = 1 then 0 else Ji

/-- The sites on which the energies depend. -/
def patternSupport (Λ : Lattice V E) : E × Bool ⊕ (E ⊕ V) → Finset (E ⊕ V) :=
  Sum.elim (fun e ↦ hopSites Λ e.1) fun s ↦ {s}

/-- **The patterns**: no flux, and the vertices are full where `c` is true and empty elsewhere. -/
def pattern (o : κ) (c : V → Bool) : E ⊕ V → κ × Finset n
  | .inl _ => (o, ∅)
  | .inr v => (o, fill n (c v))

/-- **A connected set of links**: every set of vertices that contains both ends or no end of each of
the links contains the ends of all of them or of none. -/
def IsConnectedLinkSet (Λ : Lattice V E) (F : Finset E) : Prop :=
  F.Nonempty ∧ ∀ A : Set V, (∀ e ∈ F, Λ.src e ∈ A ↔ Λ.dst e ∈ A) →
    (∀ e ∈ F, Λ.src e ∈ A) ∨ ∀ e ∈ F, Λ.src e ∉ A

/-- **The supports**: the unions of the sites of the links over connected sets of links. -/
def linkSupports (Λ : Lattice V E) : Set (Finset (E ⊕ V)) :=
  {X | ∃ F : Finset E, IsConnectedLinkSet Λ F ∧ X = F.biUnion (hopSites Λ)}

variable {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je : ℝ} {c : V → Bool}

theorem inl_mem_hopSites {e e' : E} : (.inl e : E ⊕ V) ∈ hopSites Λ e' ↔ e = e' := by
  simp [hopSites]

theorem inr_mem_hopSites {v : V} {e : E} :
    (.inr v : E ⊕ V) ∈ hopSites Λ e ↔ v = Λ.src e ∨ v = Λ.dst e := by
  simp [hopSites]

theorem inl_mem_biUnion {F : Finset E} {e : E} :
    (.inl e : E ⊕ V) ∈ F.biUnion (hopSites Λ) ↔ e ∈ F := by
  simp [Finset.mem_biUnion, inl_mem_hopSites]

/-- The union of two connected sets of links whose sites meet is connected. -/
theorem IsConnectedLinkSet.union {F F' : Finset E} (h : IsConnectedLinkSet Λ F)
    (h' : IsConnectedLinkSet Λ F')
    (hne : (F.biUnion (hopSites Λ) ∩ F'.biUnion (hopSites Λ)).Nonempty) :
    IsConnectedLinkSet Λ (F ∪ F') := by
  refine ⟨h.1.mono Finset.subset_union_left, fun A hA ↦ ?_⟩
  have hA1 : ∀ e ∈ F, Λ.src e ∈ A ↔ Λ.dst e ∈ A := fun e he ↦ hA e (Finset.mem_union_left _ he)
  have hA2 : ∀ e ∈ F', Λ.src e ∈ A ↔ Λ.dst e ∈ A := fun e he ↦ hA e (Finset.mem_union_right _ he)
  -- a common vertex
  obtain ⟨v, e, he, e', he', hv, hv'⟩ : ∃ v, ∃ e ∈ F, ∃ e' ∈ F',
      (v = Λ.src e ∨ v = Λ.dst e) ∧ (v = Λ.src e' ∨ v = Λ.dst e') := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hs
    rcases s with e | v
    · exact ⟨_, e, inl_mem_biUnion.1 h1, e, inl_mem_biUnion.1 h2, .inl rfl, .inl rfl⟩
    · obtain ⟨e, he, h3⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨e', he', h4⟩ := Finset.mem_biUnion.1 h2
      exact ⟨v, e, he, e', he', inr_mem_hopSites.1 h3, inr_mem_hopSites.1 h4⟩
  have hs1 : v ∈ A ↔ Λ.src e ∈ A := by
    rcases hv with rfl | rfl
    exacts [Iff.rfl, (hA1 e he).symm]
  have hs2 : v ∈ A ↔ Λ.src e' ∈ A := by
    rcases hv' with rfl | rfl
    exacts [Iff.rfl, (hA2 e' he').symm]
  rcases h.2 A hA1 with h1 | h1 <;> rcases h'.2 A hA2 with h2 | h2
  · exact .inl fun e he ↦ (Finset.mem_union.1 he).elim (h1 e) (h2 e)
  · exact (h2 e' he' (hs2.1 (hs1.2 (h1 e he)))).elim
  · exact (h1 e he (hs1.1 (hs2.2 (h2 e' he')))).elim
  · exact .inr fun e he ↦ (Finset.mem_union.1 he).elim (h1 e) (h2 e)

theorem union_mem_linkSupports {X Y : Finset (E ⊕ V)} (hX : X ∈ linkSupports Λ)
    (hY : Y ∈ linkSupports Λ) (hne : (X ∩ Y).Nonempty) : X ∪ Y ∈ linkSupports Λ := by
  obtain ⟨F, hF, rfl⟩ := hX
  obtain ⟨F', hF', rfl⟩ := hY
  exact ⟨F ∪ F', hF.union hF' hne, Finset.union_biUnion.symm⟩

theorem patternSupport_nonempty (b : E × Bool ⊕ (E ⊕ V)) : (patternSupport Λ b).Nonempty := by
  rcases b with ⟨e, f⟩ | s
  exacts [⟨.inl e, inl_mem_hopSites.2 rfl⟩, Finset.singleton_nonempty s]

omit [Fintype n] [DecidableEq V] [DecidableEq E] in
theorem idleValue_inl_eq_one {e : E} {x : E ⊕ V → κ × Finset n} :
    idleValue o ∅ (.inl e) x = 1 ↔ (x (.inl e)).2 = ∅ := by
  classical
  rw [idleValue, Sum.elim_inl]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; norm_num

omit [Fintype n] [DecidableEq V] [DecidableEq E] in
theorem idleValue_inr_eq_one {v : V} {x : E ⊕ V → κ × Finset n} :
    idleValue o ∅ (.inr v) x = 1 ↔ (x (.inr v)).1 = o := by
  classical
  rw [idleValue, Sum.elim_inr]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; norm_num

theorem patternEnergy_congr (b : E × Bool ⊕ (E ⊕ V)) {x y : E ⊕ V → κ × Finset n}
    (h : ∀ s ∈ patternSupport Λ b, x s = y s) :
    patternEnergy Λ o u J Ji b x = patternEnergy Λ o u J Ji b y := by
  rcases b with ⟨e, _ | _⟩ | s
  · change _ + _ = _ + _
    rw [h _ (inl_mem_hopSites.2 rfl), h _ (inr_mem_hopSites.2 (.inl rfl)),
      h _ (inr_mem_hopSites.2 (.inr rfl))]
  · change u true e _ = u true e _
    rw [h _ (inl_mem_hopSites.2 rfl)]
  · have h1 := h s (Finset.mem_singleton_self s)
    refine if_congr ?_ rfl rfl
    rcases s with e | v
    · rw [idleValue_inl_eq_one, idleValue_inl_eq_one, h1]
    · rw [idleValue_inr_eq_one, idleValue_inr_eq_one, h1]

/-- **The conditions on the energies**: the two parts of the electric energy vanish on the state `o`
of a link and are at least `Je` on the others, and `J/N ≤ Je`, `J/N ≤ Ji`. -/
structure IsPatternEnergy (n : Type*) [Fintype n] (o : κ) (u : Bool → E → κ → ℝ)
    (J Ji Je : ℝ) : Prop where
  /-- No electric energy without flux. -/
  vacuum : ∀ f e, u f e o = 0
  /-- The electric energy of a link with flux. -/
  le_electric : ∀ f e, ∀ k ≠ o, Je ≤ u f e k
  /-- The energy of the walls. -/
  pos : 0 < J
  /-- The energy of a wall is at most that of a link with flux. -/
  div_le_electric : J / Fintype.card n ≤ Je
  /-- The energy of a wall is at most that of an idle factor. -/
  div_le_idle : J / Fintype.card n ≤ Ji

variable [Nonempty n] (hE : IsPatternEnergy n o u J Ji Je)

include hE

omit [DecidableEq V] [DecidableEq E] in
theorem IsPatternEnergy.div_pos : 0 < J / Fintype.card n :=
  _root_.div_pos hE.pos (by exact_mod_cast Fintype.card_pos)

omit [DecidableEq V] [DecidableEq E] in
/-- **The energies are zero or at least `J/N`.** -/
theorem IsPatternEnergy.eq_zero_or_le (b : E × Bool ⊕ (E ⊕ V)) (x : E ⊕ V → κ × Finset n) :
    patternEnergy Λ o u J Ji b x = 0 ∨ J / Fintype.card n ≤ patternEnergy Λ o u J Ji b x := by
  rcases b with ⟨e, _ | _⟩ | s
  · change _ + _ = _ ∨ _ ≤ _ + _
    have h1 := (x (.inr (Λ.src e))).2.card_le_univ
    have h2 := (x (.inr (Λ.dst e))).2.card_le_univ
    have hw := mul_nonneg hE.pos.le (wallEnergy_nonneg h1 h2)
    by_cases h3 : (x (.inl e)).1 = o
    · rw [h3, hE.vacuum, zero_add]
      by_cases h4 : ((x (.inr (Λ.src e))).2.card = 0 ∧
          (x (.inr (Λ.dst e))).2.card = Fintype.card n) ∨
        ((x (.inr (Λ.src e))).2.card = Fintype.card n ∧ (x (.inr (Λ.dst e))).2.card = 0)
      · left
        rw [(wallEnergy_eq_zero_iff Fintype.card_ne_zero h1 h2).2 h4, mul_zero]
      · right
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_le_wallEnergy h1 h2 h4) hE.pos.le
    · exact .inr ((hE.div_le_electric.trans (hE.le_electric _ e _ h3)).trans
        (le_add_of_nonneg_right hw))
  · change u true e _ = _ ∨ _ ≤ u true e _
    by_cases h3 : (x (.inl e)).1 = o
    · exact .inl (by rw [h3, hE.vacuum])
    · exact .inr (hE.div_le_electric.trans (hE.le_electric _ e _ h3))
  · rw [patternEnergy]
    split_ifs
    exacts [.inl rfl, .inr hE.div_le_idle]

omit [DecidableEq V] [DecidableEq E] in
theorem IsPatternEnergy.nonneg (b : E × Bool ⊕ (E ⊕ V)) (x : E ⊕ V → κ × Finset n) :
    0 ≤ patternEnergy Λ o u J Ji b x := by
  rcases hE.eq_zero_or_le (Λ := Λ) b x with h1 | h1
  exacts [h1.ge, hE.div_pos.le.trans h1]

omit [DecidableEq V] [DecidableEq E] in
/-- **A link without energy** has no flux, and one end is empty and the other full. -/
theorem IsPatternEnergy.of_eq_zero {e : E} {x : E ⊕ V → κ × Finset n}
    (h : patternEnergy Λ o u J Ji (.inl (e, false)) x = 0) : (x (.inl e)).1 = o ∧
      ∃ f, (x (.inr (Λ.src e))).2 = fill n f ∧ (x (.inr (Λ.dst e))).2 = fill n !f := by
  have h1 := (x (.inr (Λ.src e))).2.card_le_univ
  have h2 := (x (.inr (Λ.dst e))).2.card_le_univ
  have hw := mul_nonneg hE.pos.le (wallEnergy_nonneg h1 h2)
  have h0 := hE.div_pos
  change _ + _ = _ at h
  have h3 : (x (.inl e)).1 = o := by
    by_contra h4
    linarith [hE.le_electric false e _ h4, hE.div_le_electric]
  rw [h3, hE.vacuum, zero_add] at h
  have h4 := (wallEnergy_eq_zero_iff Fintype.card_ne_zero h1 h2).1
    ((mul_eq_zero.1 h).resolve_left hE.pos.ne')
  refine ⟨h3, ?_⟩
  rcases h4 with h5 | h5
  · exact ⟨false, Finset.card_eq_zero.1 h5.1, (Finset.card_eq_iff_eq_univ _).1 h5.2⟩
  · exact ⟨true, (Finset.card_eq_iff_eq_univ _).1 h5.1, Finset.card_eq_zero.1 h5.2⟩

omit [DecidableEq V] [DecidableEq E] in
/-- The patterns have no energy. -/
theorem IsPatternEnergy.pattern_eq_zero (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (b : E × Bool ⊕ (E ⊕ V)) : patternEnergy Λ o u J Ji b (pattern (n := n) o c) = 0 := by
  rcases b with ⟨e, _ | _⟩ | s
  · change u false e o + J * wallEnergy _ (fill n _).card (fill n _).card = 0
    rw [hE.vacuum, zero_add, hc, wallEnergy_fill_not, mul_zero]
  · exact hE.vacuum true e
  · refine ite_eq_left ?_
    rcases s with e | v
    exacts [idleValue_inl_eq_one.2 rfl, idleValue_inr_eq_one.2 rfl]

omit hE

/-! ### The patterns on a support -/

include hE in
/-- **A configuration without energy inside a support** is one of the patterns there. -/
theorem IsPatternEnergy.eq_or_eq_pattern (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    {X : Finset (E ⊕ V)} (hX : X ∈ linkSupports Λ) {x : E ⊕ V → κ × Finset n}
    (hx : ∀ b, patternSupport Λ b ⊆ X → patternEnergy Λ o u J Ji b x = 0) :
    (∀ s ∈ X, x s = pattern o c s) ∨ ∀ s ∈ X, x s = pattern o (fun v ↦ !c v) s := by
  classical
  obtain ⟨F, hF, rfl⟩ := hX
  have hlink := fun e he ↦ hE.of_eq_zero (hx (.inl (e, false))
    (Finset.subset_biUnion_of_mem (hopSites Λ) he))
  have hidle : ∀ s ∈ F.biUnion (hopSites Λ), idleValue o ∅ s x = 1 := fun s hs ↦ by
    have h1 := hx (.inr s) (Finset.singleton_subset_iff.2 hs)
    by_contra h2
    rw [patternEnergy, ite_eq_right h2] at h1
    linarith [hE.div_pos, hE.div_le_idle]
  have hinl : ∀ e ∈ F, x (.inl e) = (o, ∅) := fun e he ↦
    Prod.ext (hlink e he).1 (idleValue_inl_eq_one.1 (hidle _ (inl_mem_biUnion.2 he)))
  have hinr : ∀ v, (.inr v : E ⊕ V) ∈ F.biUnion (hopSites Λ) → (x (.inr v)).1 = o :=
    fun v hv ↦ idleValue_inr_eq_one.1 (hidle _ hv)
  have hends {P : V → Prop} (h1 : ∀ e ∈ F, P (Λ.src e) ∧ P (Λ.dst e)) (v : V)
      (hv : (.inr v : E ⊕ V) ∈ F.biUnion (hopSites Λ)) : P v := by
    obtain ⟨e, he, h2⟩ := Finset.mem_biUnion.1 hv
    rcases inr_mem_hopSites.1 h2 with rfl | rfl
    exacts [(h1 e he).1, (h1 e he).2]
  -- the vertices that agree with the first pattern
  have key := hF.2 {v | (x (.inr v)).2 = fill n (c v)} fun e he ↦ by
    obtain ⟨-, f, h1, h2⟩ := hlink e he
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hc, h1, h2, fill_inj, fill_inj, Bool.not_inj_iff]
  refine key.imp (fun h1 s hs ↦ ?_) fun h1 s hs ↦ ?_
  · rcases s with e | v
    · exact hinl e (inl_mem_biUnion.1 hs)
    · refine Prod.ext (hinr v hs) (hends (P := fun v ↦ (x (.inr v)).2 = fill n (c v))
        (fun e he ↦ ⟨h1 e he, ?_⟩) v hs)
      obtain ⟨-, f, h2, h3⟩ := hlink e he
      have h4 : (x (.inr (Λ.src e))).2 = fill n (c (Λ.src e)) := h1 e he
      rw [h2, fill_inj] at h4
      rw [h3, hc, h4]
  · rcases s with e | v
    · exact hinl e (inl_mem_biUnion.1 hs)
    · refine Prod.ext (hinr v hs) (hends (P := fun v ↦ (x (.inr v)).2 = fill n !c v)
        (fun e he ↦ ?_) v hs)
      obtain ⟨-, f, h2, h3⟩ := hlink e he
      have h4 : ¬(x (.inr (Λ.src e))).2 = fill n (c (Λ.src e)) := h1 e he
      rw [h2, fill_inj, ← Ne, ← Bool.eq_not] at h4
      rw [h2, h3, hc, h4]
      exact ⟨rfl, rfl⟩

include hE in
/-- **The boundary of a support**: one pattern inside a support that does not contain all vertices
and the other one outside have a wall. -/
theorem IsPatternEnergy.exists_piecewise_ne_zero_of_notMem
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    {X : Finset (E ⊕ V)} (hX : X ∈ linkSupports Λ) {w : V} (hw : (.inr w : E ⊕ V) ∉ X) :
    ∃ b, patternEnergy Λ o u J Ji b
      (X.piecewise (pattern (n := n) o fun v ↦ !c v) (pattern o c)) ≠ 0 := by
  classical
  obtain ⟨F, hF, rfl⟩ := hX
  -- a link that leaves the support
  set X := F.biUnion (hopSites Λ) with hX
  obtain ⟨e₀, he₀⟩ := hF.1
  have hin : (.inr (Λ.src e₀) : E ⊕ V) ∈ X :=
    Finset.mem_biUnion.2 ⟨e₀, he₀, inr_mem_hopSites.2 (.inl rfl)⟩
  obtain ⟨e, he⟩ : ∃ e, ¬((.inr (Λ.src e) : E ⊕ V) ∈ X ↔ (.inr (Λ.dst e) : E ⊕ V) ∈ X) := by
    by_contra! hall
    rcases hconn {v | (.inr v : E ⊕ V) ∈ X} hall with h1 | h1
    exacts [hw (h1 w), h1 _ hin]
  refine ⟨.inl (e, false), ?_⟩
  set y := X.piecewise (pattern (n := n) o fun v ↦ !c v) (pattern o c) with hy
  have h0 : (y (.inl e)).1 = o := by
    by_cases h1 : (.inl e : E ⊕ V) ∈ X
    · rw [hy, Finset.piecewise_eq_of_mem _ _ _ h1]; rfl
    · rw [hy, Finset.piecewise_eq_of_notMem _ _ _ h1]; rfl
  have h3 : ∃ f, (y (.inr (Λ.src e))).2 = fill n f ∧ (y (.inr (Λ.dst e))).2 = fill n f := by
    by_cases h1 : (.inr (Λ.src e) : E ⊕ V) ∈ X
    · have h2 : (.inr (Λ.dst e) : E ⊕ V) ∉ X := fun h3 ↦ he ⟨fun _ ↦ h3, fun _ ↦ h1⟩
      rw [hy, Finset.piecewise_eq_of_mem _ _ _ h1, Finset.piecewise_eq_of_notMem _ _ _ h2]
      exact ⟨!c (Λ.src e), rfl, congrArg (fill n) (hc e)⟩
    · have h2 : (.inr (Λ.dst e) : E ⊕ V) ∈ X := by_contra fun h3 ↦
        he ⟨fun h4 ↦ (h1 h4).elim, fun h4 ↦ (h3 h4).elim⟩
      rw [hy, Finset.piecewise_eq_of_notMem _ _ _ h1, Finset.piecewise_eq_of_mem _ _ _ h2]
      exact ⟨c (Λ.src e), rfl, congrArg (fill n) (by beta_reduce; rw [hc, Bool.not_not])⟩
  obtain ⟨f, h4, h5⟩ := h3
  change u false e _ + J * wallEnergy _ _ _ ≠ 0
  rw [h0, hE.vacuum, zero_add, h4, h5]
  exact mul_ne_zero hE.pos.ne' (wallEnergy_fill_self f)

include hE in
/-- **The boundary of a support** with fewer sites than there are vertices. -/
theorem IsPatternEnergy.exists_piecewise_ne_zero [Fintype V]
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    {X : Finset (E ⊕ V)} (hX : X ∈ linkSupports Λ) (hcard : X.card < Fintype.card V) :
    ∃ b, patternEnergy Λ o u J Ji b
      (X.piecewise (pattern (n := n) o fun v ↦ !c v) (pattern o c)) ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : V, (.inr w : E ⊕ V) ∉ X := by
    by_contra! hall
    refine hcard.not_ge ?_
    rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.inr : V ↪ E ⊕ V)]
    refine Finset.card_le_card fun s hs ↦ ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hs
    exact hall v
  exact hE.exists_piecewise_ne_zero_of_notMem hc hconn hX hw

/-! ### The charge conjugation -/

omit [Nonempty n] in
/-- **A symmetry of the energies**: a unitary operator with matrix elements only between
configurations with the same electric energies, the same idle factors, and the same numbers of
fermions, or the numbers `k` and `N - k` at every vertex. The gauge transformations and the charge
conjugation are examples. -/
structure IsEnergySymmetry (o : κ) (u : Bool → E → κ → ℝ)
    (U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) : Prop where
  /-- The operator is unitary. -/
  mem_unitary : U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
  /-- The electric energies do not change. -/
  electric : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ f e, u f e (x (.inl e)).1 = u f e (y (.inl e)).1
  /-- The numbers of fermions do not change, or particles and holes are exchanged. -/
  card_eq_or : ∀ x y, U (ketL2 y) x ≠ 0 → (∀ v, (x (.inr v)).2.card = (y (.inr v)).2.card) ∨
    ∀ v, (x (.inr v)).2.card + (y (.inr v)).2.card = Fintype.card n
  /-- The idle factors do not change. -/
  idle : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ s, idleValue o ∅ s x = idleValue o ∅ s y

omit [DecidableEq V] [DecidableEq E] [Nonempty n] in
/-- A symmetry preserves the energies. -/
theorem IsEnergySymmetry.patternEnergy_eq
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hU : IsEnergySymmetry o u U) (b : E × Bool ⊕ (E ⊕ V)) {x y : E ⊕ V → κ × Finset n}
    (hxy : U (ketL2 y) x ≠ 0) :
    patternEnergy Λ o u J Ji b x = patternEnergy Λ o u J Ji b y := by
  rcases b with ⟨e, _ | _⟩ | s
  · change _ + _ = _ + _
    rw [hU.electric x y hxy]
    rcases hU.card_eq_or x y hxy with h | h
    · rw [h, h]
    · have h1 := h (Λ.src e)
      have h2 := h (Λ.dst e)
      have h3 : (x (.inr (Λ.src e))).2.card = Fintype.card n - (y (.inr (Λ.src e))).2.card := by
        omega
      have h4 : (x (.inr (Λ.dst e))).2.card = Fintype.card n - (y (.inr (Λ.dst e))).2.card := by
        omega
      rw [h3, h4, wallEnergy_sub_sub (Finset.card_le_univ _) (Finset.card_le_univ _)]
  · exact hU.electric x y hxy true e
  · rw [patternEnergy, patternEnergy, hU.idle x y hxy s]

omit [Nonempty n] in
/-- **A charge conjugation of the configurations**: a unitary operator with matrix elements only
between configurations with the same electric energies and the same idle factors, and with the
numbers `k` and `N - k` of fermions at every vertex. See
`LGT.YangMills.IsLinkBasis.exists_chargeConjugation`. -/
structure IsConjugationOp (o : κ) (u : Bool → E → κ → ℝ)
    (C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) : Prop
    extends IsEnergySymmetry o u C where
  /-- Particles and holes are exchanged. -/
  card_add : ∀ x y, C (ketL2 y) x ≠ 0 → ∀ v,
    (x (.inr v)).2.card + (y (.inr v)).2.card = Fintype.card n

section Conjugation

variable {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
  (hC : IsConjugationOp o u C)
  {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
  (h𝒲 : ∀ U ∈ 𝒲, IsEnergySymmetry o u U)

section

include hC

include hE in
omit [DecidableEq V] [DecidableEq E] in
/-- **The charge conjugation exchanges the patterns.** -/
theorem IsConjugationOp.map_pattern : ∃ z : ℂ, ‖z‖ = 1 ∧
    C (ketL2 (pattern o c)) = z • ketL2 (pattern o fun v ↦ !c v) := by
  classical
  have h1 : C (ketL2 (pattern o c)) =
      C (ketL2 (pattern o c)) (pattern o fun v ↦ !c v) • ketL2 (pattern o fun v ↦ !c v) := by
    refine lp.ext (funext fun x ↦ ?_)
    change _ = _ * ketL2 _ x
    rw [ketL2_apply]
    split_ifs with hx
    · rw [hx, mul_one]
    · rw [mul_zero]
      by_contra h0
      refine hx (funext fun s ↦ ?_)
      have h2 := hC.idle x _ h0 s
      rcases s with e | v
      · refine Prod.ext (by_contra fun h4 ↦ ?_)
          (idleValue_inl_eq_one.1 (h2.trans (idleValue_inl_eq_one.2 rfl)))
        have h5 := hC.electric x _ h0 true e
        have h6 : u true e (pattern (n := n) o c (.inl e)).1 = 0 := hE.vacuum true e
        linarith [hE.le_electric true e _ h4, hE.div_le_electric, hE.div_pos]
      · refine Prod.ext (idleValue_inr_eq_one.1 (h2.trans (idleValue_inr_eq_one.2 rfl))) ?_
        have h4 : (x (.inr v)).2.card + (fill n (c v)).card = Fintype.card n :=
          hC.card_add x _ h0 v
        change _ = fill n !c v
        rw [card_fill] at h4
        cases hcv : c v <;> rw [hcv] at h4
        · exact (Finset.card_eq_iff_eq_univ _).1 (by simpa using h4)
        · exact Finset.card_eq_zero.1 (by simpa using h4)
  refine ⟨_, ?_, h1⟩
  have hket (x : E ⊕ V → κ × Finset n) : ‖ketL2 x‖ = 1 := orthonormal_ketL2.1 x
  have h2 : ‖C (ketL2 (pattern o c))‖ = 1 := by
    have h3 : ⟪C (ketL2 (pattern o c)), C (ketL2 (pattern o c))⟫_ℂ =
        ⟪ketL2 (pattern (E := E) (n := n) o c), ketL2 (pattern o c)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact congrArg _ (DFunLike.congr_fun (Unitary.mem_iff.1 hC.mem_unitary).1 _)
    rw [@norm_eq_sqrt_re_inner ℂ, h3, ← @norm_eq_sqrt_re_inner ℂ, hket]
  rw [h1, norm_smul, hket, mul_one] at h2
  exact h2

end

include hE h𝒲

/-- **The local operators that commute with the charge conjugation cannot distinguish or connect the
two patterns**, on the supports `LGT.YangMills.MatterSites.linkSupports` with fewer sites than there
are vertices. The lattice is connected and two-coloured by `c`. The operators commute with all
elements of a set `𝒲` of symmetries of the energies that contains the charge conjugation. -/
theorem IsConjugationOp.isPatternSpace [Fintype V] [Fintype E] (hC : IsConjugationOp o u C)
    (hCW : C ∈ 𝒲) (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (q : V → Finset n → ℂ) (r : V ↪ ℕ) :
    letI := rankOrder r
    IsPatternSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
      (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) 𝒲) (Fintype.card V) := by
  classical
  let _ := rankOrder r
  have hc' : ∀ e, (fun v ↦ !c v) (Λ.dst e) = !(fun v ↦ !c v) (Λ.src e) := fun e ↦ by
    beta_reduce
    rw [hc]
  refine isPatternSpace_symmetricSpace (p₀ := pattern o c) (p₁ := pattern o fun v ↦ !c v)
    (isOddOrder_vertexParity q ∅) (fun _ hX _ hY ↦ union_mem_linkSupports hX hY)
    (fun U hU ↦ (h𝒲 U hU).mem_unitary) (fun b x y ↦ patternEnergy_congr b)
    (fun U hU b x y ↦ (h𝒲 U hU).patternEnergy_eq b) hCW
    { energy_zero := hE.pattern_eq_zero hc
      energy_one := hE.pattern_eq_zero hc'
      eq_or_eq := ?_
      separates := ?_
      map := hC.map_pattern hE }
  · exact fun X hX _ x hx ↦ hE.eq_or_eq_pattern hc hX hx
  · exact fun X hX hcard ↦ hE.exists_piecewise_ne_zero hc hconn hX hcard

omit hE

omit [Nonempty n] in
/-- **The same spaces for the electric energies alone**, with `J = 0` in place of the energy of the
walls: an operator on a union of the sites of links does not change the state of another link. This
is used for the steps that remove the flux. -/
theorem isPatternSpace_electric [Fintype V] [Fintype E] (Ji' : ℝ)
    (q : V → Finset n → ℂ) (r : V ↪ ℕ) :
    letI := rankOrder r
    IsPatternSpace (patternEnergy Λ o u 0 Ji') (patternSupport Λ)
      (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) 𝒲) 0 := by
  let _ := rankOrder r
  refine isPatternSpace_symmetricSpace_zero (isOddOrder_vertexParity q ∅)
    (fun _ hX _ hY ↦ union_mem_linkSupports hX hY) (fun U hU ↦ (h𝒲 U hU).mem_unitary)
    (fun X hX A hA ↦ ?_) (fun b x y ↦ patternEnergy_congr b)
    fun U hU b x y ↦ (h𝒲 U hU).patternEnergy_eq b
  have hA1 := ((mem_symmetricSpace hX).1 hA).1
  obtain ⟨F, -, rfl⟩ := hX
  intro b hb x y hxy
  have hout {s : E ⊕ V} (hs : s ∉ F.biUnion (hopSites Λ)) : x s = y s := by
    by_contra h0
    exact hxy (apply_eq_zero_of_mem_fermionRegion hA1 ⟨s, hs, h0⟩)
  rcases b with ⟨e, f⟩ | s
  · have he : e ∉ F := fun he ↦ hb (Finset.subset_biUnion_of_mem (hopSites Λ) he)
    have h1 := hout fun h2 ↦ he (inl_mem_biUnion.1 h2)
    cases f
    · change u false e _ + 0 * _ = u false e _ + 0 * _
      rw [h1, zero_mul, zero_mul]
    · change u true e _ = u true e _
      rw [h1]
  · have h1 := hout fun h2 ↦ hb (Finset.singleton_subset_iff.2 h2)
    exact patternEnergy_congr (.inr s) fun s' hs' ↦ by rwa [Finset.mem_singleton.1 hs']

end Conjugation

/-! ### The energy of the other configurations -/

include hE in
omit [DecidableEq V] [DecidableEq E] in
/-- **The least energy of the configurations other than the patterns**: at least `Δ`, if `Δ` is at
most the energies of a unit of flux and of an idle factor and, if there is no flux and the numbers
of fermions are other than in the two patterns, `J` times the energy of the walls. -/
theorem le_sum_patternEnergy [Fintype V] [Fintype E] (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    {Δ : ℝ} (hΔe : Δ ≤ Je) (hΔi : Δ ≤ Ji)
    {x : E ⊕ V → κ × Finset n}
    (hwall : (∀ e, (x (.inl e)).1 = o) →
      (∃ v, (x (.inr v)).2.card ≠ if c v then Fintype.card n else 0) →
      (∃ v, (x (.inr v)).2.card ≠ if c v then 0 else Fintype.card n) →
        Δ ≤ J * ∑ e, wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card
          (x (.inr (Λ.dst e))).2.card)
    (hx : ∃ b, patternEnergy Λ o u J Ji b x ≠ 0) :
    Δ ≤ ∑ b, patternEnergy Λ o u J Ji b x := by
  have h0 := fun b ↦ hE.nonneg (Λ := Λ) b x
  have hone {b} (h : Δ ≤ patternEnergy Λ o u J Ji b x) :
      Δ ≤ ∑ b, patternEnergy Λ o u J Ji b x :=
    h.trans (Finset.single_le_sum (f := fun b ↦ patternEnergy Λ o u J Ji b x)
      (fun b _ ↦ h0 b) (Finset.mem_univ b))
  by_cases hidle : ∃ s, idleValue o ∅ s x ≠ 1
  · obtain ⟨s, hs⟩ := hidle
    exact hone (b := .inr s) (hΔi.trans (ite_eq_right hs).ge)
  push Not at hidle
  by_cases hflux : ∃ e, (x (.inl e)).1 ≠ o
  · obtain ⟨e, he⟩ := hflux
    exact hone (b := .inl (e, true)) (hΔe.trans (hE.le_electric true e _ he))
  push Not at hflux
  -- only walls
  have hsum : J * ∑ e, wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card
      (x (.inr (Λ.dst e))).2.card ≤ ∑ b, patternEnergy Λ o u J Ji b x := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ h0 _))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun f ↦ patternEnergy Λ o u J Ji (.inl (e, f)) x) (fun f _ ↦ h0 _)
        (Finset.mem_univ false))
    change _ = u false e _ + _
    rw [hflux, hE.vacuum, zero_add]
  have hzero {c' : V → Bool} (hc' : ∀ e, c' (Λ.dst e) = !c' (Λ.src e))
      (h : ∀ v, (x (.inr v)).2.card = if c' v then Fintype.card n else 0) : False := by
    obtain ⟨b, hb⟩ := hx
    refine hb ?_
    have h' : ∀ v, (x (.inr v)).2.card = (fill n (c' v)).card := fun v ↦
      (h v).trans (card_fill _).symm
    rcases b with ⟨e, _ | _⟩ | s
    · change u false e _ + _ = _
      rw [hflux, hE.vacuum, zero_add, h', h', hc', wallEnergy_fill_not, mul_zero]
    · change u true e _ = _
      rw [hflux, hE.vacuum]
    · exact ite_eq_left (hidle s)
  refine (hwall hflux ?_ ?_).trans hsum
  · by_contra! h1
    exact hzero hc h1
  · by_contra! h1
    refine hzero (c' := fun v ↦ !c v) (fun e ↦ by rw [hc]) fun v ↦ (h1 v).trans ?_
    cases c v <;> simp

/-! ### The torus -/

section Torus

omit [Fintype n] [DecidableEq V] [DecidableEq E] [Nonempty n]

variable {D L : ℕ}

/-- **The even vertices of the torus**: those with an even sum of the coordinates `0, …, L - 1`. -/
def evenVertex (L D : ℕ) (x : Fin D → ZMod L) : Bool := decide (Even (∑ i, (x i).val))

/-- **The even vertices are a two-colouring of a torus of even size.** -/
theorem evenVertex_dst (hL : Even L) [NeZero L] (e : (Fin D → ZMod L) × Fin D) :
    evenVertex L D ((hypercubicTorus L D).dst e) =
      !evenVertex L D ((hypercubicTorus L D).src e) := by
  classical
  let f := ZMod.castHom hL.two_dvd (ZMod 2)
  have h0 : ∀ x : Fin D → ZMod L, evenVertex L D x = decide (f (∑ i, x i) = 0) := fun x ↦ by
    refine decide_eq_decide.2 ?_
    rw [← ZMod.natCast_eq_zero_iff_even, map_sum]
    push_cast
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact ZMod.natCast_val _
  have h1 : f (∑ i, (e.1 + Pi.single e.2 1 : Fin D → ZMod L) i) = f (∑ i, e.1 i) + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, map_add, map_one]
  have h2 : ∀ y : ZMod 2, decide (y + 1 = 0) = !decide (y = 0) := by decide
  rw [h0, h0]
  change decide (f (∑ i, (e.1 + Pi.single e.2 1 : Fin D → ZMod L) i) = 0) = _
  rw [h1]
  exact h2 _

/-- **A torus of even size has a two-colouring.** -/
theorem exists_twoColouring [NeZero L] (hL : Even L) : ∃ c : (Fin D → ZMod L) → Bool,
    ∀ e, c ((hypercubicTorus L D).dst e) = !c ((hypercubicTorus L D).src e) :=
  ⟨_, evenVertex_dst hL⟩

/-- **The torus is connected.** -/
theorem hypercubicTorus_connected [NeZero L] (hL : 2 ≤ L) (A : Set (Fin D → ZMod L))
    (hA : ∀ e, (hypercubicTorus L D).src e ∈ A ↔ (hypercubicTorus L D).dst e ∈ A) :
    (∀ v, v ∈ A) ∨ ∀ v, v ∉ A := by
  classical
  by_contra! h
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h
  have h1 := TorusWalls.two_mul_le_card_walls hL (s := fun x ↦ decide (x ∈ A))
    ⟨v, w, by simp [hv, hw]⟩
  have h2 : TorusWalls.walls (fun x ↦ decide (x ∈ A)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun e _ ↦ ?_
    rw [not_not]
    exact decide_eq_decide.2 (hA e)
  rw [h2, Finset.card_empty] at h1
  obtain rfl : D = 0 := by omega
  exact hv (Subsingleton.elim w v ▸ hw)

/-- **The gap of `H₀` on the torus** `(ℤ/L)^D`, `L ≥ 2`: every configuration other than the two
patterns has at least the energy `2 D J/N`, if a link with flux and an excited idle factor have at
least this energy. -/
theorem two_mul_div_le_sum_patternEnergy [NeZero L] (hL : 2 ≤ L) {n : Type*} [Fintype n]
    [Nonempty n] {u : Bool → (Fin D → ZMod L) × Fin D → κ → ℝ} (hE : IsPatternEnergy n o u J Ji Je)
    {c : (Fin D → ZMod L) → Bool}
    (hc : ∀ e, c ((hypercubicTorus L D).dst e) = !c ((hypercubicTorus L D).src e))
    (hJe : 2 * D * J / Fintype.card n ≤ Je) (hJi : 2 * D * J / Fintype.card n ≤ Ji)
    {x : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset n}
    (hx : ∃ b, patternEnergy (hypercubicTorus L D) o u J Ji b x ≠ 0) :
    2 * D * J / Fintype.card n ≤ ∑ b, patternEnergy (hypercubicTorus L D) o u J Ji b x := by
  refine le_sum_patternEnergy hE hc hJe hJi (fun _ h0 h1 ↦ ?_) hx
  have h2 := two_mul_div_le_sum_wallEnergy hL (Fintype.card_pos (α := n)) (c := c)
    (fun x i ↦ hc (x, i)) (fun v ↦ (x (.inr v)).2.card_le_univ) h0 h1
  calc 2 * D * J / Fintype.card n = J * (2 * D / (Fintype.card n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE.pos.le

/-- **The gap of `H₀` on the torus above the gauge-invariant patterns**: if without flux every
vertex is empty or full, every configuration other than the two patterns has at least the energy
`2 D J`. -/
theorem two_mul_le_sum_patternEnergy [NeZero L] (hL : 2 ≤ L) {n : Type*} [Fintype n]
    [Nonempty n] {u : Bool → (Fin D → ZMod L) × Fin D → κ → ℝ} (hE : IsPatternEnergy n o u J Ji Je)
    {c : (Fin D → ZMod L) → Bool}
    (hc : ∀ e, c ((hypercubicTorus L D).dst e) = !c ((hypercubicTorus L D).src e))
    (hJe : 2 * D * J ≤ Je) (hJi : 2 * D * J ≤ Ji)
    {x : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset n}
    (hk : (∀ e, (x (.inl e)).1 = o) → ∀ v, (x (.inr v)).2.card = 0 ∨
      (x (.inr v)).2.card = Fintype.card n)
    (hx : ∃ b, patternEnergy (hypercubicTorus L D) o u J Ji b x ≠ 0) :
    2 * D * J ≤ ∑ b, patternEnergy (hypercubicTorus L D) o u J Ji b x := by
  refine le_sum_patternEnergy hE hc hJe hJi (fun h h0 h1 ↦ ?_) hx
  have h2 := two_mul_le_sum_wallEnergy hL (Fintype.card_pos (α := n)) (c := c)
    (fun x i ↦ hc (x, i)) (hk h) h0 h1
  calc 2 * D * J = J * (2 * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE.pos.le

end Torus

end MatterSites

end YangMills

end LGT

end
