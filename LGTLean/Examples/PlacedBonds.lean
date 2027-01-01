/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PlaneEdgeField
import LGTLean.Net.PolymerNetwork
import QICLean.Algebra.Combinatorics.OverlapGraph

/-!
# The bonds between the links, vertices and edges at a position of the plane

A lattice gauge theory is placed in a region of the plane with an auxiliary field on the edges of
the region (`LGT.YangMills.MatterLattice.IsPlaneGraph`). A link or a vertex is at one position, an
edge is at its two ends. The bonds of a tensor network are the pairs of links, vertices and edges at
a common position (`LGT.YangMills.MatterLattice.FieldBond`), so that every tensor has a number of
bonds that does not depend on the size of the lattice.

* `LGT.YangMills.MatterLattice.ballRegion c r`: all links, vertices and edges at the positions
  within distance `r` of `c`. It is connected by the bonds
  (`LGT.YangMills.MatterLattice.isBondConnected_ballRegion`), and the number of its elements is
  bounded (`LGT.YangMills.MatterLattice.card_ballRegion_le`).
-/

open Finset ManyBody

noncomputable section

namespace SimpleGraph

/-- The degree in the overlap graph, from the size of the sets and the number of sets at a point. -/
theorem degree_overlapGraph_le_mul {X W : Type*} [DecidableEq X] [Fintype W] [DecidableEq W]
    {S : W → Finset X} {q d : ℕ} (hq : ∀ w, #(S w) ≤ q) (hd : ∀ x, #{w | x ∈ S w} ≤ d) (w : W) :
    (overlapGraph S).degree w ≤ q * d := by
  classical
  have h1 : (overlapGraph S).neighborFinset w ⊆
      (S w).biUnion fun x ↦ univ.filter fun w' ↦ x ∈ S w' := fun w' hw' ↦ by
    obtain ⟨-, x, hx⟩ := (mem_neighborFinset _ _ _).1 hw'
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    exact mem_biUnion.2 ⟨x, hx1, mem_filter.2 ⟨mem_univ _, hx2⟩⟩
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ d fun x _ ↦ hd x).trans
    (Nat.mul_le_mul_right d (hq w)))

end SimpleGraph

namespace LGT

namespace YangMills

namespace MatterLattice

open MatterSites

variable {V E P F Q : Type*} {Λ' : Finset (ℤ × ℤ)}

/-- A link or a vertex is at its position, an edge at its two ends. -/
def IsAt (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) (y : (E ⊕ V) ⊕ F) (x : ↥Λ') : Prop :=
  Sum.elim (fun s ↦ φ (pos s) = x) (fun f ↦ φ (Γ.src f) = x ∨ φ (Γ.dst f) = x) y

/-- **The bonds**: pairs of links, vertices and edges at a common position. -/
def FieldBond (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) : Type _ :=
  {b : ((E ⊕ V) ⊕ F) × ((E ⊕ V) ⊕ F) // ∃ x, IsAt φ pos Γ b.1 x ∧ IsAt φ pos Γ b.2 x}

instance [Finite V] [Finite E] [Finite F] (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) :
    Fintype (FieldBond φ pos Γ) :=
  @Fintype.ofFinite _ (inferInstanceAs (Finite (Subtype _)))

instance (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) : DecidableEq (FieldBond φ pos Γ) :=
  Classical.decEq _

/-- A bond ends at the two members of the pair. -/
def fieldIncidence (φ : P ≃ ↥Λ') (pos : E ⊕ V → P) (Γ : Lattice P F) (y : (E ⊕ V) ⊕ F)
    (b : FieldBond φ pos Γ) : Prop := b.val.1 = y ∨ b.val.2 = y

variable {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}

theorem exists_fieldIncidence (b : FieldBond φ pos Γ) : ∃ y, fieldIncidence φ pos Γ y b :=
  ⟨b.val.1, .inl rfl⟩

theorem isAt_fieldPos (y : (E ⊕ V) ⊕ F) : IsAt φ pos Γ y (fieldPos φ pos Γ y) := by
  rcases y with s | f
  exacts [rfl, .inl rfl]

section

variable [Fintype V] [Fintype E] [Fintype F]

open Classical in
variable (φ pos Γ) in
/-- **The links, vertices and edges at the positions within distance `r` of `c`.** -/
def ballRegion (c : ↥Λ') (r : ℕ) : Finset ((E ⊕ V) ⊕ F) :=
  univ.filter fun y ↦ ∃ x, (planeDomainGraph Λ').edist c x ≤ r ∧ IsAt φ pos Γ y x

theorem mem_ballRegion {c : ↥Λ'} {r : ℕ} {y : (E ⊕ V) ⊕ F} : y ∈ ballRegion φ pos Γ c r ↔
    ∃ x, (planeDomainGraph Λ').edist c x ≤ r ∧ IsAt φ pos Γ y x := by
  classical
  simp [ballRegion]

theorem subset_ballRegion {c : ↥Λ'} {r : ℕ} {T : Finset ((E ⊕ V) ⊕ F)}
    (h : ∀ y ∈ T, (planeDomainGraph Λ').edist c (fieldPos φ pos Γ y) ≤ r) :
    T ⊆ ballRegion φ pos Γ c r := fun y hy ↦ mem_ballRegion.2 ⟨_, h y hy, isAt_fieldPos y⟩

variable [DecidableEq P] [DecidableEq F] [Fintype Q] {plaq : Q → Σ x : P, Γ.Path x x}
  {ctr : Q → ↥Λ'} {d' : ℕ} (hΓ : IsPlaneGraph φ Γ plaq ctr d')

include hΓ

theorem edist_ballRegion_le {c : ↥Λ'} {r : ℕ} : ∀ y ∈ ballRegion φ pos Γ c r,
    (planeDomainGraph Λ').edist c (fieldPos φ pos Γ y) ≤ (r + 1 : ℕ) := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_ballRegion.1 hy
  have h0 : (r : ℕ∞) ≤ (r + 1 : ℕ) := by exact_mod_cast r.le_succ
  rcases y with s | f
  · obtain rfl : φ (pos s) = x := hyx
    exact hx.trans h0
  · rcases hyx with rfl | rfl
    · exact hx.trans h0
    · refine SimpleGraph.edist_triangle.trans ((add_le_add hx (c := (planeDomainGraph Λ').edist
        (φ (Γ.dst f)) (φ (Γ.src f))) (d := 1) ?_).trans (by push_cast; exact le_rfl))
      rw [SimpleGraph.edist_comm]
      exact (SimpleGraph.edist_eq_one_iff_adj.2 (hΓ.adj f)).le

theorem ballRegion_nonempty (c : ↥Λ') (r : ℕ) : (ballRegion φ pos Γ c r).Nonempty := by
  obtain ⟨f, hf⟩ := hΓ.exists_edge_at (φ.symm c)
  refine ⟨.inr f, mem_ballRegion.2 ⟨c, by simp, ?_⟩⟩
  exact hf.imp (fun h ↦ by rw [h, φ.apply_symm_apply]) fun h ↦ by rw [h, φ.apply_symm_apply]

/-- **The bonds connect a ball.** -/
theorem isBondConnected_ballRegion (c : ↥Λ') (r : ℕ) :
    IsBondConnected (fieldIncidence φ pos Γ) (ballRegion φ pos Γ c r) := by
  intro U hU hne hproper
  by_contra hno
  -- without a bond that leaves `U`, everything at a position is together in `U` or outside
  have key : ∀ x, (planeDomainGraph Λ').edist c x ≤ r → ∀ y y', IsAt φ pos Γ y x →
      IsAt φ pos Γ y' x → y ∈ U → y' ∈ U := by
    intro x hx y y' hy hy' hyU
    by_contra hy'U
    refine hno ⟨⟨(y, y'), x, hy, hy'⟩, ?_, ⟨y, hyU, .inl rfl⟩,
      ⟨y', mem_ballRegion.2 ⟨x, hx, hy'⟩, hy'U, .inr rfl⟩⟩
    rintro s (rfl | rfl)
    exacts [mem_ballRegion.2 ⟨x, hx, hy⟩, mem_ballRegion.2 ⟨x, hx, hy'⟩]
  -- along a walk in the ball
  have walk : ∀ {a b : ↥Λ'} (p : (planeDomainGraph Λ').Walk a b),
      (∀ x ∈ p.support, (planeDomainGraph Λ').edist c x ≤ r) → ∀ y y', IsAt φ pos Γ y a →
        IsAt φ pos Γ y' b → (y ∈ U ↔ y' ∈ U) := by
    intro a b p
    induction p with
    | nil =>
      intro h y y' hy hy'
      have h1 := h _ (SimpleGraph.Walk.start_mem_support _)
      exact ⟨key _ h1 y y' hy hy', key _ h1 y' y hy' hy⟩
    | @cons a b' b h p ih =>
      intro hs y y' hy hy'
      obtain ⟨f, hf⟩ := hΓ.exists_edge (φ.symm a) (φ.symm b') (by simpa using h)
      have hfa : IsAt φ pos Γ (.inr f) a := by
        rcases hf with ⟨h1, -⟩ | ⟨-, h1⟩
        exacts [.inl (by rw [h1, φ.apply_symm_apply]), .inr (by rw [h1, φ.apply_symm_apply])]
      have hfb : IsAt φ pos Γ (.inr f) b' := by
        rcases hf with ⟨-, h1⟩ | ⟨h1, -⟩
        exacts [.inr (by rw [h1, φ.apply_symm_apply]), .inl (by rw [h1, φ.apply_symm_apply])]
      have h1 := hs a (by simp)
      have h2 := ih (fun x hx ↦ hs x (by simp [hx])) (.inr f) y' hfb hy'
      exact ⟨fun h ↦ h2.1 (key _ h1 _ _ hy hfa h), fun h ↦ key _ h1 _ _ hfa hy (h2.2 h)⟩
  have centre : ∀ x, (planeDomainGraph Λ').edist c x ≤ r → ∀ y y', IsAt φ pos Γ y c →
      IsAt φ pos Γ y' x → (y ∈ U ↔ y' ∈ U) := by
    intro x hx y y' hy hy'
    have hreach : (planeDomainGraph Λ').Reachable c x :=
      SimpleGraph.edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hx)
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    refine walk p (fun v hv ↦ ?_) y y' hy hy'
    refine (SimpleGraph.edist_le (p.takeUntil v hv)).trans (le_trans ?_ (hp.le.trans hx))
    exact_mod_cast p.length_takeUntil_le_length hv
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₀, hx₀, hyx₀⟩ := mem_ballRegion.1 (hU hy₀)
  obtain ⟨f, hf⟩ := hΓ.exists_edge_at (φ.symm c)
  have hfc : IsAt φ pos Γ (.inr f) c :=
    hf.imp (fun h ↦ by rw [h, φ.apply_symm_apply]) fun h ↦ by rw [h, φ.apply_symm_apply]
  have hfU := (centre x₀ hx₀ _ _ hfc hyx₀).2 hy₀
  refine hproper (hU.antisymm fun y hy ↦ ?_)
  obtain ⟨x, hx, hyx⟩ := mem_ballRegion.1 hy
  exact (centre x hx _ _ hfc hyx).1 hfU

/-- The number of links, vertices and edges in a ball. -/
theorem card_ballRegion_le {Λ : Lattice V E} {b₀ : ℕ} (h : IsPlacement Λ (φ ∘ pos) b₀) (c : ↥Λ')
    (r : ℕ) : #(ballRegion φ pos Γ c r) ≤ 2 * (r + 2) ^ 2 * (b₀ + d') := by
  classical
  refine (card_le_card (t := (graphBall (planeDomainGraph Λ') c (r + 1 : ℕ)).biUnion fun x ↦
    univ.filter fun y ↦ fieldPos φ pos Γ y = x) fun y hy ↦ ?_).trans
      ((card_biUnion_le_card_mul _ _ (b₀ + d') fun x _ ↦ card_fieldPos_le h hΓ x).trans
        (Nat.mul_le_mul_right _ (by exact_mod_cast
          card_graphBall_planeDomainGraph_le c (r + 1))))
  refine mem_biUnion.2 ⟨fieldPos φ pos Γ y, ?_, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  rw [mem_graphBall]
  exact edist_ballRegion_le hΓ y hy

open Classical in
/-- The number of balls at a site, if at most `N` have the same centre. -/
theorem card_filter_ballRegion_le {W : Type*} [Fintype W] {c : W → ↥Λ'} {r N : ℕ}
    (hN : ∀ x, #{w | c w = x} ≤ N) (y : (E ⊕ V) ⊕ F) :
    #{w | y ∈ ballRegion φ pos Γ (c w) r} ≤ 2 * (r + 2) ^ 2 * N := by
  classical
  exact card_filter_mem_le (r := r + 1) (fun w ↦ edist_ballRegion_le hΓ) hN y

end

end MatterLattice

end YangMills

end LGT

end
