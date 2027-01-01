/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrthogonalPair

/-!
# Sublattice scars of quantum link models on cell complexes

The sublattice scars of the spin-1/2 `U(1)` quantum link model on the square lattice
(arXiv:2311.06773v1, lines 411–416) are defined for every arrangement of links and plaquettes in
which the plaquettes have two colours, active and inactive, and every link is a side of exactly one
active and one inactive plaquette, with opposite orientations. This holds for a cell decomposition
of a closed oriented surface whose faces are coloured such that faces with a common side have
different colours. Only these incidences are used (`LGT.QuantumLink.ColoredComplex`); the plaquettes
can have any number of sides.

A plaquette is flippable if the electric field circulates around it, and the kinetic operator is
minus the sum over the flips of the flippable plaquettes. The sublattice scars with `O_kin = z` are
the cell scars of `LGTLean/Net/CellLadder.lean` with eigenvalue `-z` for the spins on the active
plaquettes, the cell of an inactive plaquette being the set of the active plaquettes that share a
side with it (`LGT.QuantumLink.ColoredComplex.scarEquiv`). Hence, on every such complex:

* the dimension of the space of the sublattice scars does not increase if `|O_kin|` increases by
  two, and scars with an even nonzero eigenvalue imply zero modes
  (`LGT.QuantumLink.ColoredComplex.finrank_scars_add_two_le`). The images of the scars with
  `O_kin = 2` under the ladder operator are the zero modes of the triangle relation;
* if the active plaquettes are the edges, and the inactive plaquettes the vertices and the faces, of
  a graph on a closed orientable surface of genus `g`, with equal numbers of vertices and faces and
  a common spanning tree of the graph and its dual, then there are scars with
  `O_kin = -2g, -2g + 2, …, 2g` (`LGT.QuantumLink.ColoredComplex.scars_ne_bot`).

The operators are defined here on wave functions by their action on the electric basis. The
comparison with the plaquette operators as Wilson lines is made for the torus only, in
`LGTLean/Models/QuantumLink/Defs.lean`.

## Main definitions

* `LGT.QuantumLink.ColoredComplex`, `LGT.QuantumLink.ColoredComplex.kinetic`,
  `LGT.QuantumLink.ColoredComplex.scars`, `LGT.QuantumLink.ColoredComplex.scarEquiv`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

/-- **Links and plaquettes of two colours**: every link is a side of one active plaquette in `A` and
of one inactive plaquette in `B`. -/
structure ColoredComplex (E A B : Type*) where
  /-- The active plaquette at a link. -/
  active : E → A
  /-- The inactive plaquette at a link. -/
  inactive : E → B
  /-- The value of the electric field on the link when it circulates counterclockwise around the
  active plaquette, and hence clockwise around the inactive one. -/
  orientation : E → Bool
  /-- Every active plaquette has a side. -/
  surjective : Function.Surjective active

namespace ColoredComplex

variable {E A B : Type*} (X : ColoredComplex E A B)

/-- The electric field circulates around the active plaquette `a`, in one of the two directions
`t`. -/
def IsFlippable (a : A) (s : E → Bool) : Prop :=
  ∃ t : Bool, ∀ e, X.active e = a → s e = (X.orientation e == t)

/-- The electric field circulates around the inactive plaquette `b`. -/
def IsFlippable' (b : B) (s : E → Bool) : Prop :=
  ∃ t : Bool, ∀ e, X.inactive e = b → s e = (X.orientation e == t)

variable [DecidableEq A]

/-- The reversal of the links of an active plaquette. -/
def flip (a : A) (s : E → Bool) (e : E) : Bool :=
  if X.active e = a then !s e else s e

/-- The reversal of the links of an inactive plaquette. -/
def flip' [DecidableEq B] (b : B) (s : E → Bool) (e : E) : Bool :=
  if X.inactive e = b then !s e else s e

/-- The configuration in which the field circulates counterclockwise around the active plaquettes in
`σ` and clockwise around the others. -/
def linkConfig (σ : Finset A) (e : E) : Bool :=
  X.orientation e == decide (X.active e ∈ σ)

variable {X}

theorem isFlippable_linkConfig (σ : Finset A) (a : A) : X.IsFlippable a (X.linkConfig σ) :=
  ⟨decide (a ∈ σ), fun e he ↦ by rw [linkConfig, he]⟩

private theorem beq_inj {b t t' : Bool} (h : (b == t) = (b == t')) : t = t' := by
  revert b t t'
  decide

theorem linkConfig_injective : Function.Injective X.linkConfig := fun σ τ h ↦ by
  ext a
  obtain ⟨e, rfl⟩ := X.surjective a
  exact decide_eq_decide.mp (beq_inj (congrFun h e))

/-- A configuration in which all active plaquettes are flippable is determined by the directions of
the circulation. -/
theorem exists_linkConfig_eq [Finite A] {s : E → Bool} (h : ∀ a, X.IsFlippable a s) :
    ∃ σ, X.linkConfig σ = s := by
  have := Fintype.ofFinite A
  choose t ht using h
  refine ⟨univ.filter fun a ↦ t a = true, funext fun e ↦ ?_⟩
  rw [linkConfig, ht _ e rfl]
  simp

theorem flip_linkConfig (σ : Finset A) (a : A) :
    X.flip a (X.linkConfig σ) = X.linkConfig (symmDiff σ {a}) := by
  funext e
  simp only [flip, linkConfig, mem_symmDiff, mem_singleton]
  by_cases h : X.active e = a <;> by_cases h' : X.active e ∈ σ <;> cases X.orientation e <;>
    simp_all

variable [DecidableEq B]

variable (X) in
/-- **The cells**: the active plaquettes that share a side with an inactive plaquette. -/
def cells [Fintype E] (b : B) : Finset A :=
  (univ.filter fun e ↦ X.inactive e = b).image X.active

/-- **An inactive plaquette is flippable if and only if the active plaquettes around it have the
same orientation.** -/
theorem isFlippable'_linkConfig [Fintype E] (σ : Finset A) (b : B) :
    X.IsFlippable' b (X.linkConfig σ) ↔ Disjoint (X.cells b) σ ∨ X.cells b ⊆ σ := by
  have h1 (t : Bool) : (∀ e, X.inactive e = b → X.linkConfig σ e = (X.orientation e == t)) ↔
      ∀ a ∈ X.cells b, decide (a ∈ σ) = t := by
    simp only [cells, mem_image, mem_filter, mem_univ, true_and, forall_exists_index, and_imp]
    constructor
    · rintro h _ e he rfl
      exact beq_inj (h e he)
    · intro h e he
      rw [linkConfig, h _ e he rfl]
  simp only [IsFlippable', h1, Bool.exists_bool, decide_eq_false_iff_not, decide_eq_true_eq]
  rw [disjoint_left]
  rfl

/-! ### The Hamiltonian and its scars -/

open Classical in
variable (X) in
/-- **The kinetic operator** `O_kin = -Σ_□ (U_□ + U_□†)`: minus the sum over the flips of the
flippable plaquettes. -/
def kinetic [Fintype A] [Fintype B] : ((E → Bool) → ℂ) →ₗ[ℂ] ((E → Bool) → ℂ) where
  toFun ψ s := -(∑ a, (if X.IsFlippable a s then ψ (X.flip a s) else 0) +
    ∑ b, if X.IsFlippable' b s then ψ (X.flip' b s) else 0)
  map_add' ψ φ := by
    funext s
    simp only [Pi.add_apply, ite_add_zero, sum_add_distrib]
    ring
  map_smul' z ψ := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, mul_add, mul_sum, mul_ite,
      mul_zero]

variable (X) in
/-- **The sublattice scars** with `O_kin = z`: the eigenvectors supported on the configurations in
which all active plaquettes and no inactive plaquettes are flippable. -/
def scars [Fintype A] [Fintype B] (z : ℂ) : Submodule ℂ ((E → Bool) → ℂ) where
  carrier := {ψ | X.kinetic ψ = z • ψ ∧
    ∀ s, ψ s ≠ 0 → (∀ a, X.IsFlippable a s) ∧ ∀ b, ¬X.IsFlippable' b s}
  zero_mem' := ⟨by simp, fun s h ↦ absurd rfl h⟩
  add_mem' {ψ φ} h h' := ⟨by rw [map_add, h.1, h'.1, smul_add], fun s hs ↦ by
    by_cases h0 : ψ s = 0
    · exact h'.2 s fun h1 ↦ hs (by rw [Pi.add_apply, h0, h1, add_zero])
    · exact h.2 s h0⟩
  smul_mem' c ψ h := ⟨by rw [map_smul, h.1, smul_comm], fun s hs ↦
    h.2 s fun h0 ↦ hs (by rw [Pi.smul_apply, h0, smul_zero])⟩

variable [Fintype A] [Fintype B]

/-- The kinetic operator on a state supported on the configurations of the scars. -/
private theorem kinetic_linkConfig {ψ : (E → Bool) → ℂ}
    (hψ : ∀ s, ψ s ≠ 0 → ∀ b, ¬X.IsFlippable' b s) (σ : Finset A) :
    X.kinetic ψ (X.linkConfig σ) = -flipSum (fun σ ↦ ψ (X.linkConfig σ)) σ := by
  classical
  have h1 : ∑ b, (if X.IsFlippable' b (X.linkConfig σ) then ψ (X.flip' b (X.linkConfig σ))
      else 0) = 0 := by
    refine sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · -- after the flip the plaquette is still flippable
      by_contra h0
      refine hψ _ h0 b ?_
      obtain ⟨t, ht⟩ := h
      refine ⟨!t, fun e he ↦ ?_⟩
      rw [flip', ite_eq_left he, ht e he]
      cases X.orientation e <;> cases t <;> rfl
    · rfl
  change -(_ + _) = _
  rw [h1, add_zero, flipSum_apply]
  refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
  rw [ite_eq_left (isFlippable_linkConfig σ a), flip_linkConfig]

variable [Fintype E]

theorem comp_linkConfig_mem {z : ℂ} {ψ : (E → Bool) → ℂ} (h : ψ ∈ X.scars z) :
    (fun σ ↦ ψ (X.linkConfig σ)) ∈ cellScars X.cells (-z) := by
  constructor
  · funext σ
    have h1 := kinetic_linkConfig (fun s hs ↦ (h.2 s hs).2) σ
    rw [h.1] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination h1
  · intro b σ hσ
    by_contra h0
    exact (h.2 _ h0).2 b ((isFlippable'_linkConfig σ b).mpr hσ)

/-- The state of the link model of a function of the orientations. -/
private def extend (X : ColoredComplex E A B) (φ : Finset A → ℂ) : (E → Bool) → ℂ :=
  Function.extend X.linkConfig φ 0

omit [DecidableEq B] [Fintype A] [Fintype B] [Fintype E] in
private theorem extend_linkConfig (φ : Finset A → ℂ) (σ : Finset A) :
    extend X φ (X.linkConfig σ) = φ σ :=
  linkConfig_injective.extend_apply φ 0 σ

private theorem extend_mem {z : ℂ} {φ : Finset A → ℂ} (h : φ ∈ cellScars X.cells (-z)) :
    extend X φ ∈ X.scars z := by
  classical
  have h1 (s : E → Bool) (hs : extend X φ s ≠ 0) :
      (∀ a, X.IsFlippable a s) ∧ ∀ b, ¬X.IsFlippable' b s := by
    by_cases h2 : ∃ σ, X.linkConfig σ = s
    · obtain ⟨σ, rfl⟩ := h2
      refine ⟨isFlippable_linkConfig σ, fun b hb ↦ hs ?_⟩
      rw [extend_linkConfig]
      exact h.2 b σ ((isFlippable'_linkConfig σ b).mp hb)
    · exact absurd (Function.extend_apply' _ _ _ h2) hs
  refine ⟨funext fun s ↦ ?_, h1⟩
  by_cases h2 : ∃ σ, X.linkConfig σ = s
  · obtain ⟨σ, rfl⟩ := h2
    rw [kinetic_linkConfig fun s hs ↦ (h1 s hs).2]
    simp only [extend_linkConfig, h.1, Pi.smul_apply, smul_eq_mul]
    ring
  · -- a flip of a flippable plaquette does not change which active plaquettes are flippable, or it
    -- leads to a configuration with a flippable inactive plaquette
    have h3 : extend X φ s = 0 := Function.extend_apply' _ _ _ h2
    rw [Pi.smul_apply, h3, smul_zero]
    change -(_ + _) = _
    rw [sum_eq_zero, sum_eq_zero, add_zero, neg_zero]
    · intro b _
      split_ifs with hb
      · by_contra h0
        refine (h1 _ h0).2 b ?_
        obtain ⟨t, ht⟩ := hb
        refine ⟨!t, fun e he ↦ ?_⟩
        rw [flip', ite_eq_left he, ht e he]
        cases X.orientation e <;> cases t <;> rfl
      · rfl
    · intro a _
      split_ifs with ha
      · by_contra h0
        refine h2 (exists_linkConfig_eq fun a' ↦ ?_)
        by_cases h4 : a' = a
        · exact h4 ▸ ha
        · obtain ⟨t, ht⟩ := (h1 _ h0).1 a'
          refine ⟨t, fun e he ↦ ?_⟩
          rw [← ht e he, flip, ite_eq_right (by rw [he]; exact h4)]
      · rfl

variable (X) in
/-- **The sublattice scars with `O_kin = z` are the cell scars with eigenvalue `-z`** of the spins
on the active plaquettes. -/
def scarEquiv (z : ℂ) : X.scars z ≃ₗ[ℂ] cellScars X.cells (-z) where
  toFun ψ := ⟨fun σ ↦ ψ.val (X.linkConfig σ), comp_linkConfig_mem ψ.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨extend X φ.val, extend_mem φ.property⟩
  left_inv ψ := by
    refine Subtype.ext (funext fun s ↦ ?_)
    by_cases h : ∃ σ, X.linkConfig σ = s
    · obtain ⟨σ, rfl⟩ := h
      exact extend_linkConfig _ σ
    · refine (Function.extend_apply' _ _ _ h).trans ?_
      by_contra h0
      exact h (exists_linkConfig_eq (ψ.property.2 s (Ne.symm h0)).1)
  right_inv φ := Subtype.ext (funext fun σ ↦ extend_linkConfig _ σ)

omit [Fintype E] in
/-- **The spectrum of the sublattice scars is symmetric.** -/
theorem finrank_scars_neg [Finite E] (z : ℂ) :
    Module.finrank ℂ (X.scars (-z)) = Module.finrank ℂ (X.scars z) := by
  have := Fintype.ofFinite E
  rw [(X.scarEquiv z).finrank_eq, (X.scarEquiv (-z)).finrank_eq, finrank_cellScars_neg]

omit [Fintype E] in
/-- **The numbers of sublattice scars increase towards `O_kin = 0`** in steps of two, on every
complex. In particular scars with `O_kin = 2` imply at least as many zero modes. -/
theorem finrank_scars_add_two_le [Finite E] (m : ℕ) :
    Module.finrank ℂ (X.scars ((m + 2 : ℕ) : ℂ)) ≤ Module.finrank ℂ (X.scars (m : ℂ)) := by
  have := Fintype.ofFinite E
  rw [(X.scarEquiv _).finrank_eq, (X.scarEquiv _).finrank_eq, finrank_cellScars_neg,
    finrank_cellScars_neg]
  exact finrank_cellScars_add_two_le X.cells m

/-- **Sublattice scars from a graph on a surface.** Let the active plaquettes be the edges, and the
inactive plaquettes the vertices and the faces, of a graph with a dual, with equal numbers of
vertices and faces, and let `|V| - 1` edges form a spanning tree of the graph and of its dual. Then
there are sublattice scars with every value `O_kin = m - 2k`, `0 ≤ k ≤ m`, where
`m = |A| - 2 (|V| - 1)`, which is twice the genus of the surface. -/
theorem scars_ne_bot {V F : Type*} [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype F]
    [Nontrivial V] [Nontrivial F] {X : ColoredComplex E A (V ⊕ F)} (P : DualPair V F A)
    (hX : X.cells = P.cells) (hVF : Fintype.card F = Fintype.card V) {D : Finset A}
    (hD : #D + 1 = Fintype.card V) (hV : P.graph.Connects D) (hF : P.dual.Connects D) {m : ℕ}
    (hm : m + 2 * Fintype.card V = Fintype.card A + 2) {k : ℕ} (hk : k ≤ m) :
    X.scars ((m : ℂ) - 2 * k) ≠ ⊥ := by
  rw [← Submodule.one_le_finrank_iff, (X.scarEquiv _).finrank_eq, finrank_cellScars_neg, hX,
    Submodule.one_le_finrank_iff]
  exact P.cellScars_ne_bot hVF hD hV hF hm k hk

/-- **The values of `O_kin` on the sublattice scars**, if moreover the graph is sparse: the
nonnegative ones are exactly `m, m - 2, …`. -/
theorem scars_ne_bot_iff {V F : Type*} [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype F]
    [Nontrivial V] [Nontrivial F] {X : ColoredComplex E A (V ⊕ F)} (P : DualPair V F A)
    (hX : X.cells = P.cells) (hVF : Fintype.card F = Fintype.card V) {D : Finset A}
    (hD : #D + 1 = Fintype.card V) (hV : P.graph.Connects D) (hF : P.dual.Connects D)
    (hG : P.graph.IsSparse) {m : ℕ} (hm : m + 2 * Fintype.card V = Fintype.card A + 2) (j : ℕ) :
    X.scars (j : ℂ) ≠ ⊥ ↔ ∃ k, j + 2 * k = m := by
  rw [← Submodule.one_le_finrank_iff, (X.scarEquiv _).finrank_eq, finrank_cellScars_neg, hX,
    Submodule.one_le_finrank_iff]
  exact P.cellScars_ne_bot_iff hVF hD hV hF hG hm j

end ColoredComplex

end QuantumLink

end LGT

end
