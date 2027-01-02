/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterLatticePlanar
import LGTLean.Models.YangMills.FermionDressing

/-!
# Gauge theories with fermions on a lattice that is placed in the plane

Let a finite lattice with plaquettes be placed in a finite region of the plane, with a bounded
number of links and vertices at a position (`LGT.YangMills.MatterLattice.IsPlacedLattice`), such as
the square with open boundary conditions or a folded torus. Let the matter be canonical fermions,
with a central element `z` of the gauge group that acts as their parity
(`LGT.YangMills.MatterSites.IsFermionic`).

* `LGT.YangMills.MatterLattice.IsPlacedLattice.isGaugeCloseTerms_dress`: the terms with commuting
  matter that the elimination of the strings gives
  (`LGTLean/Models/YangMills/FermionDressing.lean`) are gauge invariant and close, **for every order
  of the vertices**, with numbers that depend on the placement only.
* `LGT.YangMills.MatterSites.isGappedGroundStateOn_dress`: a gap on the physical states with
  fermions is one of the Hamiltonian with commuting matter.
* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_placed`: **the area law with fermions of
  any mass at any coupling**, from a gap `Δ` on the gauge-invariant states and the bound
  `P(ev(k_e) > ε) ≤ 1/4` of the electric energy of every link. Both are hypotheses.

*Proof of the area law.* For the order of the vertices in which those of the region `A` come first,
the sign `W` that eliminates the strings changes the entropy of `A` by at most `log 2` for every
link between `A` and its complement (`LGT.YangMills.MatterSites.configEntropy_signL2_le`), and the
area law for gauge-invariant close terms applies to `W Ψ`
(`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_closeTerms_of_placed`).

**Not covered**: gauge groups without a parity element, such as `SU(3)`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

/-! ### The geometry of the dressed terms -/

namespace MatterLattice

open RepFunctions MatterSites

variable {V E Pq : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype Pq]
  {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
  {b₀ d : ℕ}

omit [DecidableEq V] [DecidableEq E] [Fintype Pq] in
/-- A link is within distance one of its ends. -/
theorem IsPlacement.edist_end_le (h : IsPlacement Λ pos b₀) (e : E) {x : V}
    (hx : x = Λ.src e ∨ x = Λ.dst e) :
    (planeDomainGraph Λ').edist (pos (.inl e)) (pos (.inr x)) ≤ 1 := by
  rw [SimpleGraph.edist_comm]
  rcases hx with rfl | rfl
  exacts [h.edist_src_le e, h.edist_dst_le e]

omit [DecidableEq V] [DecidableEq E] [Fintype Pq] in
/-- The positions of two links that touch are within distance two. -/
theorem IsPlacement.edist_le_of_touches (h : IsPlacement Λ pos b₀) {e e' : E}
    (he : Λ.Touches e e') :
    (planeDomainGraph Λ').edist (pos (.inl e)) (pos (.inl e')) ≤ 2 := by
  obtain ⟨x, h2, h3⟩ : ∃ x, (x = Λ.src e ∨ x = Λ.dst e) ∧ (x = Λ.src e' ∨ x = Λ.dst e') := by
    rcases he with h | h | h | h
    exacts [⟨_, .inl rfl, .inl h⟩, ⟨_, .inl rfl, .inr h⟩, ⟨_, .inr rfl, .inl h⟩,
      ⟨_, .inr rfl, .inr h⟩]
  have h4 := h.edist_end_le e' h3
  rw [SimpleGraph.edist_comm] at h4
  exact SimpleGraph.edist_triangle.trans ((add_le_add (h.edist_end_le e h2) h4).trans
    (by norm_num [one_add_one_eq_two]))

namespace IsPlacedLattice

variable (h : IsPlacedLattice Λ pl pos b₀ d)

include h

/-- At most `2 d` links touch a link. -/
theorem card_touching_singleton_le (e : E) : (Λ.touching {e}).card ≤ 2 * d := by
  refine (Finset.card_le_card (t := (Finset.univ.filter fun e' ↦
    Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) ∪ (Finset.univ.filter fun e' ↦
      Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e)) fun e' he' ↦ ?_).trans ?_
  · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 he'
    rw [Finset.mem_singleton.1 h1] at h2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases h2 with h2 | h2 | h2 | h2
    exacts [.inl ⟨Finset.mem_univ _, .inl h2.symm⟩, .inl ⟨Finset.mem_univ _, .inr h2.symm⟩,
      .inr ⟨Finset.mem_univ _, .inl h2.symm⟩, .inr ⟨Finset.mem_univ _, .inr h2.symm⟩]
  · refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (h.card_link_le _) (h.card_link_le _)

/-- The number of sites of a dressed term. -/
theorem card_dressedTermSites_le (p : Pq ⊕ E) : (dressedTermSites Λ pl p).card ≤ 8 * d + 2 := by
  classical
  rcases p with p | e
  · rw [dressedTermSites, Sum.elim_inl, Finset.card_map]
    have h1 : (pl p).2.links.card ≤ 4 := by
      have := card_loopSites_le h.toIsSquareLattice (.inl p)
      rwa [fermionSites, Sum.elim_inl, Finset.card_map] at this
    refine (Finset.card_le_card (t := (pl p).2.links.biUnion fun e ↦ Λ.touching {e})
      fun e' he' ↦ ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (2 * d)
        fun e _ ↦ h.card_touching_singleton_le e).trans ?_)
    · obtain ⟨e, h2, h3⟩ := Lattice.mem_touching.1 he'
      exact Finset.mem_biUnion.2 ⟨e, h2, Lattice.mem_touching.2
        ⟨e, Finset.mem_singleton_self e, h3⟩⟩
    · nlinarith [Nat.mul_le_mul_right (2 * d) h1]
  · rw [dressedTermSites, Sum.elim_inr, dressedHopSites, Finset.card_disjSum]
    have h1 := h.card_touching_singleton_le e
    have h2 := Finset.card_le_two (a := Λ.src e) (b := Λ.dst e)
    omega

/-- The number of dressed terms at a site. -/
theorem card_filter_dressedTermSites_le (s : E ⊕ V) :
    (Finset.univ.filter fun p : Pq ⊕ E ↦ s ∈ dressedTermSites Λ pl p).card ≤
      2 * d * d + 2 * d := by
  classical
  rcases s with e | x
  · refine (Finset.card_le_card (t := ((Λ.touching {e}).biUnion fun e' ↦
      Finset.univ.filter fun p : Pq ↦ e' ∈ (pl p).2.links).disjSum (Λ.touching {e}))
        fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e'
      · refine Finset.inl_mem_disjSum.2 (Finset.mem_biUnion.2 ?_)
        obtain ⟨e₁, he₁, h2⟩ := Finset.mem_map.1 h1
        obtain rfl := Sum.inl_injective h2
        obtain ⟨e', h3, h4⟩ := Lattice.mem_touching.1 he₁
        exact ⟨e', Lattice.mem_touching.2 ⟨_, Finset.mem_singleton_self _, h4.symm⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ p, h3⟩⟩
      · refine Finset.inr_mem_disjSum.2 ?_
        obtain ⟨_, h2, h3⟩ := Lattice.mem_touching.1 (Finset.inl_mem_disjSum.1 h1)
        rw [Finset.mem_singleton.1 h2] at h3
        exact Lattice.mem_touching.2 ⟨e, Finset.mem_singleton_self e, h3.symm⟩
    · rw [Finset.card_disjSum]
      have h1 := h.card_touching_singleton_le e
      exact add_le_add ((Finset.card_biUnion_le_card_mul _ _ d fun e _ ↦ h.card_loop_le e).trans
        (Nat.mul_le_mul_right d h1)) h1
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun e : E ↦
      Λ.src e = x ∨ Λ.dst e = x).map Function.Embedding.inr) fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e
      · obtain ⟨e', -, h⟩ := Finset.mem_map.1 h1
        exact absurd h Sum.inl_ne_inr
      · refine Finset.mem_map.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩, rfl⟩
        have h2 := Finset.inr_mem_disjSum.1 h1
        rw [Finset.mem_insert, Finset.mem_singleton] at h2
        exact h2.imp Eq.symm Eq.symm
    · rw [Finset.card_map]
      have := h.card_link_le x
      omega

/-- The diameter of a dressed term. -/
theorem edist_dressedTermSites_le (p : Pq ⊕ E) :
    ∀ s ∈ dressedTermSites Λ pl p, ∀ s' ∈ dressedTermSites Λ pl p,
      (planeDomainGraph Λ').edist (pos s) (pos s') ≤ (6 : ℕ) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, ∀ s ∈ dressedTermSites Λ pl p,
      (planeDomainGraph Λ').edist w (pos s) ≤ 3 := by
    rcases p with p | e
    · obtain ⟨w, hw⟩ := h.exists_edist_le p
      refine ⟨w, fun s hs ↦ ?_⟩
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 hs
      obtain ⟨e, h1, h2⟩ := Lattice.mem_touching.1 he'
      exact SimpleGraph.edist_triangle.trans ((add_le_add (hw e h1)
        (h.toIsPlacement.edist_le_of_touches h2)).trans (by norm_num))
    · refine ⟨pos (.inl e), fun s hs ↦ ?_⟩
      have hs' : s ∈ dressedHopSites Λ e := hs
      rcases s with e' | x
      · obtain ⟨_, h1, h2⟩ := Lattice.mem_touching.1 (Finset.inl_mem_disjSum.1 hs')
        rw [Finset.mem_singleton.1 h1] at h2
        exact (h.toIsPlacement.edist_le_of_touches h2).trans (by norm_num)
      · have h1 := Finset.inr_mem_disjSum.1 hs'
        rw [Finset.mem_insert, Finset.mem_singleton] at h1
        exact (h.toIsPlacement.edist_end_le e h1).trans (by norm_num)
  intro s hs s' hs'
  have h1 := hw s hs
  rw [SimpleGraph.edist_comm] at h1
  exact SimpleGraph.edist_triangle.trans ((add_le_add h1 (hw s' hs')).trans (by norm_num))

/-- **The dressed plaquettes and hopping terms are gauge-invariant close terms**, for every order of
the vertices. -/
theorem isGaugeCloseTerms_dress {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {z : G} {c : V → ℂ}
    {f : κ → ℕ} (hF : IsFermionic bm matter τ z c) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hP : RaisesBy b f 0 (leftHom D z)) (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : V ↪ ℕ) (o : κ) (μ₀ : m) :
    IsGaugeCloseTerms b bm Λ matter o μ₀ pos f (dressedTermSites Λ pl)
      (dress b bm Λ matter r z (fermionTerm b bm Λ matter τ r pl))
      (dress b bm Λ matter r z (fermionTermAdjoint b bm Λ matter τ r pl)) (Fintype.card n)
      (loopProducts (Fintype.card n)) (8 * d + 2) (2 * d * d + 2 * d) 6 where
  isSiteTerm := isSiteTerm_dress hF hU hP hl hr hM r h.toIsSquareLattice
  card_le := h.card_dressedTermSites_le
  degree_le := h.card_filter_dressedTermSites_le
  edist_le := h.edist_dressedTermSites_le
  gauge g p := ⟨conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionTerm hF r g p).1) p,
    conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionTerm hF r g p).2) p⟩
  idle := commute_idleSign_dress hF r h.toIsSquareLattice o μ₀

end IsPlacedLattice

omit [Fintype Pq] [DecidableEq E] in
/-- The number of links between the vertices with positions in `A` and the others. -/
theorem IsPlacement.card_crossing_le (h : IsPlacement Λ pos b₀) (A : Finset ↥Λ') :
    (Λ.crossing (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A)).card ≤
      2 * b₀ * (edgeBoundary (planeDomainGraph Λ') A).card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun e ↦ s(pos (.inr (Λ.src e)), pos (.inr (Λ.dst e)))) (fun e he ↦ ?_) (2 * b₀)
    fun y _ ↦ ?_
  · have h1 := Lattice.mem_crossing.1 he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have hne : pos (.inr (Λ.src e)) ≠ pos (.inr (Λ.dst e)) := fun h2 ↦ by rw [h2] at h1; tauto
    refine mk_mem_edgeBoundary_iff.2 ⟨?_, by tauto⟩
    have h2 := h.edist_dst_le e
    rw [h.pos_link, SimpleGraph.edist_comm] at h2
    refine SimpleGraph.edist_eq_one_iff_adj.1 (le_antisymm h2 ?_)
    exact Order.one_le_iff_pos.2 (SimpleGraph.edist_pos_of_ne hne)
  · induction y using Sym2.ind with
    | _ x x' =>
      have key (v : ↥Λ') : (Finset.univ.filter fun e ↦ pos (.inl e) = v).card ≤ b₀ := by
        refine le_trans ?_ (h.card_pos_le v)
        rw [← Finset.card_map (Function.Embedding.inl : E ↪ E ⊕ V)]
        refine Finset.card_le_card fun s hs ↦ ?_
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩
      refine (Finset.card_le_card (t := (Finset.univ.filter fun e ↦ pos (.inl e) = x) ∪
        (Finset.univ.filter fun e ↦ pos (.inl e) = x')) fun e he ↦ ?_).trans
          ((Finset.card_union_le _ _).trans (by have := key x; have := key x'; omega))
      have h1 := (Finset.mem_filter.1 he).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, h.pos_link]
      rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, -⟩
      exacts [.inl ⟨Finset.mem_univ _, h2⟩, .inr ⟨Finset.mem_univ _, h2⟩]

end MatterLattice

/-! ### The transformation of the ground state -/

namespace MatterSites

open RepFunctions GaugeSystem MatterLattice

section Transform

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {z : G} {c : V → ℂ} {f : κ → ℕ} {s : κ → ℂ} {q : V → m → ℂ} {o : κ} {μ₀ : m}
  (h : IsFermionic bm matter τ z c)
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hP : RaisesBy b f 0 (leftHom D z))
  (hs : ∀ k, leftHom D z (b k) = s k • b k) (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r r' : V ↪ ℕ)

include h hs hl hr hM in
/-- The sign `W` preserves the physical states. -/
theorem orderSignL2_mem_physicalSubspace {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    orderSignL2 b bm Λ matter z r ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨orderSignL2_mem_gaugeInvariantL2 h hl hr hM r hψ.1, fun k t hk ↦ ?_⟩
  let _ := rankOrder r
  change signL2 b bm Λ matter z ψ k = 0
  rw [signL2_apply h.mul_self hs hl, hψ.2 k t hk, mul_zero]

include h hq hl hr hM in
/-- The change of the order preserves the physical states. -/
theorem reorderL2_mem_physicalSubspace {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    reorderL2 b bm Λ matter τ r r' ψ ∈
      physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨reorderL2_mem_gaugeInvariantL2 h r r' hl hr hM hψ.1, fun k t hk ↦ ?_⟩
  rw [reorderL2_apply hq (fun v ↦ (h.string v).mul_self) h.isAdjoint_string, hψ.2 k t hk, mul_zero]

include h hs hl in
/-- The sign `W` does not change the probability of a set of configurations. -/
theorem norm_cut_orderSignL2 (S : Set (E ⊕ V → κ × m))
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    ‖cut S (orderSignL2 b bm Λ matter z r ψ)‖ = ‖cut S ψ‖ := by
  let _ := rankOrder r
  change ‖cut S (signL2 b bm Λ matter z ψ)‖ = _
  rw [cut_signL2 h.mul_self hs hl, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    signL2_isometry h.mul_self hs hl]

omit [Fintype E] in
include h hq in
/-- The change of the order does not change the probability of a set of configurations. -/
theorem norm_cut_reorderL2 (S : Set (E ⊕ V → κ × m))
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    ‖cut S (reorderL2 b bm Λ matter τ r r' ψ)‖ = ‖cut S ψ‖ := by
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (h.string v).mul_self
  rw [cut_reorderL2 hq hτ h.isAdjoint_string, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    reorderL2_isometry hq hτ h.isAdjoint_string]

variable {β : Pq → ℂ} {t : E → ℂ} {d : (E ⊕ V → κ × m) → ℝ}
  {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}

include h hU hP hs hl hr hM in
/-- **The ground state of the dressed Hamiltonian.** If `Ψ` is a ground state of the Hamiltonian
with fermions, with a gap `Δ` on the physical states, then `W Ψ` is one of the Hamiltonian with the
dressed terms, with the same gap. -/
theorem isGappedGroundStateOn_dress [Fintype Pq] (hΛ : MatterLattice.IsSquareLattice Λ pl)
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t p)
      Ψ E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, couplingTerm (dress b bm Λ matter r z (fermionTerm b bm Λ matter τ r pl))
        (dress b bm Λ matter r z (fermionTermAdjoint b bm Λ matter τ r pl)) β t p)
      (orderSignL2 b bm Λ matter z r Ψ) E₀ Δ := by
  let _ := rankOrder r
  have h2 : ∀ ψ, orderSignL2 b bm Λ matter z r (orderSignL2 b bm Λ matter z r ψ) = ψ :=
    signL2_signL2 h.mul_self hs hl
  have hK := fun {ψ} ↦
    orderSignL2_mem_physicalSubspace (Λ := Λ) (o := o) (μ₀ := μ₀) h hs hl hr hM r (ψ := ψ)
  refine hΨ.transform (signL2_isometry h.mul_self hs hl) h2
    (fun y ψ ↦ cut_signL2 h.mul_self hs hl _ ψ)
    (fun y hy ↦ finite_support_signL2 h.mul_self hs hl hy) (fun _ ↦ hK) (hK hΨ.mem) fun ψ hψ ↦ ?_
  have h3 := sum_fermionTerm_eq h hU hP hl hr hM r hΛ β t (hK hψ).1
  refine Eq.trans ?_ (congrArg (orderSignL2 b bm Λ matter z r) h3).symm
  exact ((h2 _).trans (congrArg _ (h2 ψ))).symm

include h hU hq hl hr hM in
/-- **The ground state in another order of the vertices.** -/
theorem isGappedGroundStateOn_reorder [Fintype Pq]
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t p)
      Ψ E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r' pl)
        (fermionTermAdjoint b bm Λ matter τ r' pl) β t p)
      (reorderL2 b bm Λ matter τ r r' Ψ) E₀ Δ := by
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (h.string v).mul_self
  have hτa := h.isAdjoint_string
  have h2 := reorderL2_reorderL2 (b := b) (Λ := Λ) (matter := matter) hq hτ hτa r r'
  have hK := fun {ψ} ↦
    reorderL2_mem_physicalSubspace (Λ := Λ) (o := o) (μ₀ := μ₀) h hq hl hr hM r r' (ψ := ψ)
  refine hΨ.transform (reorderL2_isometry hq hτ hτa r r') h2
    (fun y ψ ↦ cut_reorderL2 hq hτ hτa r r' _ ψ) (fun y hy ↦ hy.subset fun k hk h0 ↦ hk ?_)
    (fun _ ↦ hK) (hK hΨ.mem) fun ψ _ ↦ ?_
  · rw [reorderL2_apply hq hτ hτa, h0, mul_zero]
  · have h3 := DFunLike.congr_fun
      (sum_couplingTerm_reorderL2 (Λ := Λ) (pl := pl) h r r' hU hq hM β t)
      (reorderL2 b bm Λ matter τ r r' ψ)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h2] at h3
    exact h3

end Transform

/-- **The area law with fermions of any mass at any coupling, on a lattice that is placed in the
plane.** Let `b` be an orthonormal basis of eigenvectors of the electric energy of a link and of the
translation by `z`. For all numbers `b₀` and `d`, all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ
> 0` and every `ε` there is `C ≥ 0` with the following property. Let a finite lattice be placed in a
connected region of the plane (`LGT.YangMills.MatterLattice.IsPlacedLattice`), let the couplings and
the matter satisfy the bounds, let the matter be canonical fermions with the parity element `z`
(`LGT.YangMills.MatterSites.IsFermionic`), whose parity is diagonal in the basis `bm` with the
eigenvalues `q`, and let `r` be any order of the vertices. Let `Ψ` be a normalized eigenvector, in
the space of the physical states, of the Hamiltonian with the strings of the order `r`, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then for every set `A` of positions the entropy of the fermions at the vertices with positions in
`A` and of the links that begin there is at most `C |∂A|`.

`C` does not depend on the lattice, the region, the positions, `Ψ` or `r`. **Both properties of `Ψ`
are hypotheses.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_placed {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k) (b₀ d : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] {Λ : Lattice V E}
      {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {cτ : V → ℂ} {q : V → m → ℂ}
      {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionic bm matter τ z cτ →
      (∀ v ν, τ v (bm ν) = q v ν • bm ν) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r Ψ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  obtain ⟨C₁, hC₁, hf, H⟩ := hb.exists_configEntropy_le_closeTerms_of_placed hT hTh bm μ₀
  obtain ⟨C, hC, H⟩ := H b₀ (loopProducts (Fintype.card n)) (8 * d + 2) (2 * d * d + 2 * d + 2) 6
    (by omega) (by norm_num) (M₁ := M₁) ha₀ ha₁ hB hΔ ε
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP : RaisesBy b (fun k ↦ casimirHeight C₁ (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + 2 * b₀ * Real.log 2, by positivity, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ pl Λ' pos matter a β t M τ cτ q Ψ E₀ hconn hΛ h hF hq r hΨ hε A
  -- the order in which `A` comes first
  set A' := Finset.univ.filter fun v : V ↦ pos (.inr v) ∈ A with hA'
  set r' := firstRank r A' with hr'
  have h1 := isGappedGroundStateOn_reorder hF hf hq hl hr h.unitary r r' hΨ
  set Ψ' := reorderL2 b bm Λ matter τ r r' Ψ with hΨ'
  have h2 := isGappedGroundStateOn_dress hF hf hP hs hl hr h.unitary r' hΛ.toIsSquareLattice h1
  have hA := H hconn hΛ.toIsPlacement h
    ((hΛ.isGaugeCloseTerms_dress hF hf hP hl hr h.unitary r' o μ₀).mono_degree
      (Nat.le_add_right _ 2)) h2 (fun e ↦ by
    rw [norm_cut_orderSignL2 hF hs hl, hΨ', norm_cut_reorderL2 hF hq]
    exact hε e) A
  have hreg : regionSites Λ A' = sitesOver pos A := by
    ext s
    rcases s with e | v
    · rw [inl_mem_regionSites, mem_sitesOver, hΛ.pos_link, hA', Finset.mem_filter]
      simp
    · rw [inr_mem_regionSites, mem_sitesOver, hA', Finset.mem_filter]
      simp
  -- the sign of the strings costs `log 2` for every link of the boundary
  let _ := rankOrder r'
  have h3 : signL2 b bm Λ matter z (orderSignL2 b bm Λ matter z r' Ψ') = Ψ' :=
    signL2_signL2 hF.mul_self hs hl Ψ'
  have hA1 := configEntropy_signL2_le (bm := bm) (Λ := Λ) (matter := matter)
    hF.mul_self hs hl (firstRank_lt r A') (S := sitesOver pos A)
    (fun e ↦ by rw [← hreg, inl_mem_regionSites]) h2.norm_eq_one
  rw [h3] at hA1
  have hA2 : fermionEntropy Λ q r Ψ A' = configEntropy Ψ' (sitesOver pos A) := by
    rw [fermionEntropy, hreg]
    congr 1
    exact funext fun k ↦ (reorderL2_apply hq (fun v ↦ (hF.string v).mul_self)
      hF.isAdjoint_string r r' Ψ k).symm
  rw [hA2]
  refine hA1.trans ((add_le_add_left hA _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  have h4 : ((Λ.crossing A').card : ℝ) ≤
      2 * b₀ * (edgeBoundary (planeDomainGraph Λ') A).card := by
    exact_mod_cast hΛ.toIsPlacement.card_crossing_le A
  calc _ ≤ 2 * b₀ * (edgeBoundary (planeDomainGraph Λ') A).card * Real.log 2 :=
        mul_le_mul_of_nonneg_right h4 hlog
    _ = _ := by ring

end MatterSites

end YangMills

end LGT

end
