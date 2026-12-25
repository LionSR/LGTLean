/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlockOperators
import LGTLean.Reduction.UniformSystem

/-!
# The ground state energy of a gauge theory with fermions on a lattice made of copies

Let a lattice `Λ` contain disjoint copies of a lattice `Λ₁`, labelled by a finite set `ι`, and let
`H = d + Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ† U_e ψ + h.c.)` and `H₁` be the Hamiltonians of the
same link and matter spaces on `Λ` and `Λ₁`, with the same couplings on the copies. Here `d` is a
diagonal energy, such as that of the electric field and of the masses, the sum of the energies of
the copies and of that of the other sites, which is at least `-C₀` and zero for the labels `y₀` of
the vertices and `z₀` of the links. With the dimension `r` of the representation of the link
variable

`|ι| E₀(Λ₁) - C₀ - C ≤ E₀(Λ) ≤ |ι| E₀(Λ₁)`,

`C = 2 r Σ' |β_p| + 2 r² Σ' |t_e|` summed over the plaquettes and links that belong to no copy
(`LGT.GaugeSystem.card_mul_sub_le_groundEnergyOn_interactionOp`,
`LGT.GaugeSystem.groundEnergyOn_interactionOp_le_card_mul`). No upper bound of `d` enters. The
energies are those of the states of finite support in given sets of basis states, over all static
charges, so that the bounds also hold for truncated link spaces.

*The argument.* For the lower bound the terms that belong to no copy are estimated by their norms.
For the upper bound the trial state is a product of a state in every copy and of a reference label
`z₀` on the other links; a term that acts on such a link has expectation value zero, because the
link variable has no matrix element from `z₀` to `z₀`.

*The fermions.* A hopping term `ψ†_x U ψ_y` contains the string `∏_l τ_l` over the vertices between
`x` and `y` in the order of the vertices. If the order goes through the copies one after the other
(`LGT.Lattice.IsCopiesOrder`), these vertices belong to the copy of `x` and `y`, so that the hopping
term acts on this copy as the hopping term of `Λ₁`
((`LGT.GaugeSystem.intertwines_fermionHopping`). Such an order exists
(`LGT.Lattice.exists_isCopiesOrder`), and the energy does not depend on the order
(`LGT.GaugeSystem.groundEnergyOn_interactionOp_eq_of_order`), so that the bounds hold for every
order.

The bounds are the library's own.

## Main definitions

* `LGT.Lattice.IsCopies`, `LGT.Lattice.IsCopiesOfPlaquettes`, `LGT.Lattice.IsCopiesOrder` — the
  copies of a lattice, of its plaquettes, and an order that goes through them.
* `LGT.GaugeSystem.copyTerm` — the terms of the copies.

## Main results

* `LGT.GaugeSystem.intertwines_wilsonLoop`, `LGT.GaugeSystem.intertwines_fermionHopping` — Wilson
  loops and hopping terms of a copy.
* `LGT.GaugeSystem.basisInner_interactionOp_eq_zero` — the terms on a link with the label `z₀`.
* `LGT.Lattice.exists_isCopiesOrder` — an order that goes through the copies.
* `LGT.GaugeSystem.groundEnergyOn_interactionOp_le_card_mul`,
  `LGT.GaugeSystem.card_mul_sub_le_groundEnergyOn_interactionOp` — **the ground state energy of a
  lattice made of copies**.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

/-! ### Copies of a lattice -/

namespace Lattice

variable {ι V E V₁ E₁ P P₁ : Type*}

/-- The steps of a concatenation of paths. -/
theorem Path.steps_append {Λ : Lattice V E} : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).steps = p.steps ++ q.steps
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .forward e p, q => by simp [append, steps_append p q]
  | _, _, _, .backward e p, q => by simp [append, steps_append p q]

/-- The steps of the reversed path. -/
theorem Path.steps_reverse {Λ : Lattice V E} : ∀ {x y : V} (p : Λ.Path x y),
    p.reverse.steps = (p.steps.map fun s ↦ (s.1, !s.2)).reverse
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by simp [reverse, steps_append, steps_reverse p]
  | _, _, .backward e p => by simp [reverse, steps_append, steps_reverse p]

/-- The link of a step is a link of the path. -/
theorem Path.mem_links_of_mem_steps [DecidableEq E] {Λ : Lattice V E} : ∀ {x y : V}
    (p : Λ.Path x y) {s : E × Bool}, s ∈ p.steps → s.1 ∈ p.links
  | _, _, .nil _, _, h => absurd h List.not_mem_nil
  | _, _, .forward e p, s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_links_of_mem_steps p h)
  | _, _, .backward e p, s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_links_of_mem_steps p h)

/-- **Copies of a lattice `Λ₁` in a lattice `Λ`**, labelled by `ι`: disjoint embeddings `fV (i, ·)`
of the vertices and `fE (i, ·)` of the links, such that the ends of the image of a link are the
images of its ends. -/
structure IsCopies (Λ : Lattice V E) (Λ₁ : Lattice V₁ E₁) (fV : ι × V₁ → V) (fE : ι × E₁ → E) :
    Prop where
  injective_vertex : Function.Injective fV
  injective_link : Function.Injective fE
  src : ∀ i e, Λ.src (fE (i, e)) = fV (i, Λ₁.src e)
  dst : ∀ i e, Λ.dst (fE (i, e)) = fV (i, Λ₁.dst e)

/-- **The plaquettes of the copies**: `κ (i, p)` follows the images of the links of `p` in the copy
`i`, and every other plaquette follows a link that lies in no copy. -/
structure IsCopiesOfPlaquettes {Λ : Lattice V E} {Λ₁ : Lattice V₁ E₁} (fE : ι × E₁ → E)
    (plaq : P → Σ x : V, Λ.Path x x) (plaq₁ : P₁ → Σ x : V₁, Λ₁.Path x x) (κ : ι × P₁ → P) :
    Prop where
  injective : Function.Injective κ
  steps : ∀ i p, (plaq (κ (i, p))).2.steps =
    (plaq₁ p).2.steps.map fun s ↦ (fE (i, s.1), s.2)
  exists_notMem : ∀ p ∉ Set.range κ, ∃ s ∈ (plaq p).2.steps, s.1 ∉ Set.range fE

/-- **The order of the vertices goes through the copies one after the other**: it restricts to the
given order on every copy, and no other vertex is between two vertices of a copy. -/
structure IsCopiesOrder [LT V] [LT V₁] (fV : ι × V₁ → V) : Prop where
  lt_iff : ∀ i v v', fV (i, v) < fV (i, v') ↔ v < v'
  exists_of_lt : ∀ i v v' w, fV (i, v) < w → w < fV (i, v') → ∃ v'', fV (i, v'') = w

/-- **There is an order of the vertices that goes through the copies one after the other**: first
all copies, each in its order, then the other vertices. -/
theorem exists_isCopiesOrder [Finite ι] [Finite V] [LinearOrder V₁] {fV : ι × V₁ → V}
    (hV : Function.Injective fV) :
    ∃ o : LinearOrder V, @IsCopiesOrder ι V V₁ o.toLT _ fV := by
  classical
  obtain ⟨N, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨N', ⟨g'⟩⟩ := Finite.exists_equiv_fin V
  let f : V → ℕ ×ₗ WithBot V₁ := fun w ↦ if h : ∃ q, fV q = w then
    toLex ((g h.choose.1 : ℕ), ((h.choose.2 : V₁) : WithBot V₁)) else toLex (N + g' w, ⊥)
  have h1 : ∀ i v, f (fV (i, v)) = toLex ((g i : ℕ), (v : WithBot V₁)) := fun i v ↦ by
    have h : ∃ q, fV q = fV (i, v) := ⟨_, rfl⟩
    have h2 : h.choose = (i, v) := hV h.choose_spec
    change dite _ _ _ = _
    rw [dite_eq_left h, h2]
  have h2 : ∀ w, (∀ q, fV q ≠ w) → f w = toLex (N + g' w, ⊥) := fun w hw ↦
    dite_eq_right fun h ↦ hw _ h.choose_spec
  have hf : Function.Injective f := fun w w' h ↦ by
    by_cases hw : ∃ q, fV q = w <;> by_cases hw' : ∃ q, fV q = w'
    · obtain ⟨⟨i, v⟩, rfl⟩ := hw
      obtain ⟨⟨i', v'⟩, rfl⟩ := hw'
      rw [h1, h1, toLex_inj, Prod.mk.injEq, WithBot.coe_inj] at h
      rw [g.injective (Fin.ext h.1), h.2]
    · obtain ⟨⟨i, v⟩, rfl⟩ := hw
      rw [h1, h2 w' fun q hq ↦ hw' ⟨q, hq⟩, toLex_inj, Prod.mk.injEq] at h
      exact absurd h.2 WithBot.coe_ne_bot
    · obtain ⟨⟨i, v⟩, rfl⟩ := hw'
      rw [h1, h2 w fun q hq ↦ hw ⟨q, hq⟩, toLex_inj, Prod.mk.injEq] at h
      exact absurd h.2.symm WithBot.coe_ne_bot
    · rw [h2 w fun q hq ↦ hw ⟨q, hq⟩, h2 w' fun q hq ↦ hw' ⟨q, hq⟩, toLex_inj, Prod.mk.injEq] at h
      exact g'.injective (Fin.ext (by omega))
  let o : LinearOrder V := LinearOrder.lift' f hf
  refine ⟨o, ⟨fun i v v' ↦ ?_, fun i v v' w h3 h4 ↦ ?_⟩⟩
  · change f (fV (i, v)) < f (fV (i, v')) ↔ _
    rw [h1, h1, Prod.Lex.toLex_lt_toLex]
    simp
  · change f (fV (i, v)) < f w at h3
    change f w < f (fV (i, v')) at h4
    by_cases hw : ∃ q, fV q = w
    · obtain ⟨⟨i', v''⟩, rfl⟩ := hw
      rw [h1, h1, Prod.Lex.toLex_lt_toLex] at h3 h4
      have h5 : g i' = g i := by
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> ext <;> simp only at h3 h4 <;> omega
      exact ⟨v'', by rw [g.injective h5]⟩
    · rw [h1, h2 w fun q hq ↦ hw ⟨q, hq⟩, Prod.Lex.toLex_lt_toLex] at h4
      have h5 := (g i).2
      rcases h4 with h4 | h4 <;> simp only at h4 <;> omega

end Lattice

namespace GaugeSystem

open FluxTail

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E V₁ E₁ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq V₁] [DecidableEq E₁]
  {Λ : Lattice V E} {Λ₁ : Lattice V₁ E₁} {AL AM Y Z M M₁ : Type*} [Ring AL] [Algebra ℂ AL]
  [Ring AM] [Algebra ℂ AM] [AddCommGroup M] [Module ℂ M] [AddCommGroup M₁] [Module ℂ M₁]

variable {S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {S₁ : GaugeSystem Λ₁ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M₁)}
  {b : Module.Basis ((V → Y) × (E → Z)) ℂ M} {b₁ : Module.Basis ((V₁ → Y) × (E₁ → Z)) ℂ M₁}
  {ℓ : GaugeLink D AL} {μ : Matter D AM} {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ}
  {ι : Type*} [DecidableEq ι] {fV : ι × V₁ → V} {fE : ι × E₁ → E}

/-! ### Operators of a copy -/

section Copies

variable (hS : S.IsUniform b ℓ μ ρ η) (hS₁ : S₁.IsUniform b₁ ℓ μ ρ η) (hV : Function.Injective fV)
  (hE : Function.Injective fE) (i : ι) (x : (V → Y) × (E → Z))

include hS hS₁

/-- **An operator of a link of a copy acts on the copy as the same operator of the link.** -/
theorem intertwines_linkEmb (e : E₁) (a : AL) :
    Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x) 1 (S.linkEmb (fE (i, e)) a)
      (S₁.linkEmb e a) := .of_basis b₁ fun a' ↦ by
  rw [blockMap_basis, hS.linkEmb, hS₁.linkEmb, map_finsuppSum, one_smul, putBlock_blockEquiv_snd,
    ite_eq_left rfl]
  refine Finsupp.sum_congr fun z _ ↦ ?_
  rw [map_smul, blockMap_basis, update_putBlock_blockEquiv_snd]

/-- An operator of a vertex of a copy acts on the copy as the same operator of the vertex. -/
theorem intertwines_matterEmb (v : V₁) (a : AM) :
    Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x) 1 (S.matterEmb (fV (i, v)) a)
      (S₁.matterEmb v a) := .of_basis b₁ fun a' ↦ by
  rw [blockMap_basis, hS.matterEmb, hS₁.matterEmb, map_finsuppSum, one_smul,
    putBlock_blockEquiv_fst, ite_eq_left rfl]
  refine Finsupp.sum_congr fun z _ ↦ ?_
  rw [map_smul, blockMap_basis, update_putBlock_blockEquiv_fst]

/-- **The Wilson line of the image of a path acts on the copy as the Wilson line of the path.** -/
theorem intertwines_wilsonLine {w w' : V} (p : Λ.Path w w') {v v' : V₁} (p₁ : Λ₁.Path v v')
    (hp : p.steps = p₁.steps.map fun s ↦ (fE (i, s.1), s.2)) (j k : n) :
    Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x) 1 (S.wilsonLine p j k)
      (S₁.wilsonLine p₁ j k) := by
  rw [wilsonLine_eq_prod_steps, wilsonLine_eq_prod_steps, hp, List.map_map]
  generalize p₁.steps = l
  induction l generalizing j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply]
    split_ifs
    · exact .one
    · exact .zero
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply]
    refine .sum _ fun k' _ ↦ .mul_one_left ?_ (ih k')
    by_cases hs : s.2 = true
    · simp only [Function.comp_apply, hs, ite_true]
      rw [hS.Urev_apply, hS₁.Urev_apply]
      exact intertwines_linkEmb hS hS₁ hV hE i x s.1 _
    · simp only [Function.comp_apply, hs]
      refine cast (congrArg₂ (Intertwines _ _) (hS.U_apply _ _ _) (hS₁.U_apply _ _ _)).symm ?_
      exact intertwines_linkEmb hS hS₁ hV hE i x s.1 _

theorem intertwines_wilsonLoop {w : V} (p : Λ.Path w w) {v : V₁} (p₁ : Λ₁.Path v v)
    (hp : p.steps = p₁.steps.map fun s ↦ (fE (i, s.1), s.2)) :
    Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x) 1 (S.wilsonLoop p)
      (S₁.wilsonLoop p₁) :=
  .sum _ fun j _ ↦ intertwines_wilsonLine hS hS₁ hV hE i x p p₁ hp j j

end Copies

/-! ### The Jordan–Wigner strings of a copy -/

section Strings

variable {τ : AM} {ε : Y → ℂ} (hτ : ∀ y, η τ y = Finsupp.single y (ε y))

include hτ

variable [LinearOrder V] [Fintype V] [LinearOrder V₁] [Fintype V₁]

variable (fV ε) in
/-- The product of the signs of the vertices below the vertex `v` of the copy `i` that do not belong
to the copy. -/
def outerSign (i : ι) (x : (V → Y) × (E → Z)) (v : V₁) : ℂ :=
  ∏ w with w < fV (i, v) ∧ ∀ v', fV (i, v') ≠ w, ε (x.1 w)

variable (hS : S.IsUniform b ℓ μ ρ η) (hS₁ : S₁.IsUniform b₁ ℓ μ ρ η)
  (hV : Function.Injective fV) (hE : Function.Injective fE)
  (hO : Lattice.IsCopiesOrder fV) (i : ι) (x : (V → Y) × (E → Z))

omit [DecidableEq E] [DecidableEq V₁] [DecidableEq ι] hτ in
include hO in
theorem outerSign_eq (v v' : V₁) : outerSign fV ε i x v = outerSign fV ε i x v' := by
  have key : ∀ v v' w, (∀ v', fV (i, v') ≠ w) → w < fV (i, v) → w < fV (i, v') :=
    fun v v' w h1 h2 ↦ by
      by_contra h3
      have h4 := lt_of_le_of_ne (not_lt.1 h3) (h1 v')
      obtain ⟨v'', h5⟩ := hO.exists_of_lt i v' v w h4 h2
      exact h1 v'' h5
  refine Finset.prod_congr (Finset.filter_congr fun w _ ↦ ?_) fun _ _ ↦ rfl
  exact ⟨fun h ↦ ⟨key v v' w h.2 h.1, h.2⟩, fun h ↦ ⟨key v' v w h.2 h.1, h.2⟩⟩

include hS hS₁ hO

/-- **The string of a vertex of a copy acts on the copy as the string of the vertex**, up to the
sign of the vertices outside the copy, which is the same for all vertices of the copy. -/
theorem intertwines_jwString (v : V₁) :
    Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x) (outerSign fV ε i x v)
      (S.jwString (fun _ ↦ τ) (fV (i, v))) (S₁.jwString (fun _ ↦ τ) v) := .of_basis b₁ fun a ↦ by
  rw [blockMap_basis, jwString, jwString, hS.jwStringOn_basis hτ, hS₁.jwStringOn_basis hτ, map_smul,
    blockMap_basis, smul_smul]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun w ↦ ∀ v', fV (i, v') ≠ w),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    rw [putBlock_blockEquiv_fst_of_ne hV hE i x a (Finset.mem_filter.1 hw).2.2]
  · symm
    refine Finset.prod_nbij (fun v' ↦ fV (i, v')) (fun v' hv' ↦ ?_) (fun v' _ v'' _ h ↦ ?_)
      (fun w hw ↦ ?_) fun v' _ ↦ ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hO.lt_iff i v' v).2 ?_, ?_⟩
      · exact (Finset.mem_filter.1 hv').2
      · exact fun h ↦ h v' rfl
    · exact (Prod.ext_iff.1 (hV h)).2
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
      push Not at h2
      obtain ⟨v', rfl⟩ := h2
      exact ⟨v', Finset.mem_filter.2 ⟨Finset.mem_univ _, (hO.lt_iff i v' v).1 h1⟩, rfl⟩
    · rw [putBlock_blockEquiv_fst, ite_eq_left rfl]

variable (hε : ∀ y, ε y * ε y = 1)

include hε

/-- **The hopping term along the image of a path acts on the copy as the hopping term along the
path**: the strings of the vertices outside the copy cancel. -/
theorem intertwines_fermionHopping {w w' : V} (p : Λ.Path w w') {v v' : V₁} (p₁ : Λ₁.Path v v')
    (hw : w = fV (i, v)) (hw' : w' = fV (i, v'))
    (hp : p.steps = p₁.steps.map fun s ↦ (fE (i, s.1), s.2)) :
    Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x) 1 (S.fermionHopping (fun _ ↦ τ) p)
      (S₁.fermionHopping (fun _ ↦ τ) p₁) := by
  subst hw hw'
  have h1 : outerSign fV ε i x v * (1 * outerSign fV ε i x v') = 1 := by
    rw [outerSign_eq hO i x v' v, one_mul, outerSign, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ ↦ hε _
  rw [← h1]
  have hc : ∀ (v : V₁) (a : AM), Intertwines (blockMap (blockEquiv Y Z hV hE) b b₁ i x)
      (outerSign fV ε i x v) (S.jwString (fun _ ↦ τ) (fV (i, v)) * S.matterEmb (fV (i, v)) a)
        (S₁.jwString (fun _ ↦ τ) v * S₁.matterEmb v a) := fun v a ↦ by
    simpa using (intertwines_jwString hτ hS hS₁ hV hE hO i x v).mul
      (intertwines_matterEmb hS hS₁ hV hE i x v a)
  refine .sum _ fun j _ ↦ .mul ?_ (.sum _ fun k _ ↦
    .mul (intertwines_wilsonLine hS hS₁ hV hE i x p p₁ hp j k) ?_)
  · rw [jwCreation, jwCreation, hS.creation_apply, hS₁.creation_apply]
    exact hc v _
  · rw [jwAnnihilation, jwAnnihilation, hS.annihilation_apply, hS₁.annihilation_apply]
    exact hc v' _

end Strings

/-! ### Terms that act on a link outside the copies -/

section Outside

variable [DecidableEq Z] {z₀ : Z} (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
  (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
  (hU0 : ∀ e i j, indexUnit b e z₀ z₀ * S.U e i j * indexUnit b e z₀ z₀ = 0)

include hadj hunit hU0

omit [DecidableEq V] in
/-- **A path that follows a link exactly once has no matrix elements between states in which this
link has the label `z₀`**, if the link variable has none. -/
theorem indexUnit_mul_wilsonLine_mul {e : E} : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → e ∈ p.links → ∀ i j,
      indexUnit b e z₀ z₀ * S.wilsonLine p i j * indexUnit b e z₀ z₀ = 0 := by
  have hrev : ∀ e i j, indexUnit b e z₀ z₀ * S.Urev e i j * indexUnit b e z₀ z₀ = 0 :=
    fun e i j ↦ by
      have hP : IsAdjoint b (indexUnit b e z₀ z₀) (indexUnit b e z₀ z₀) := isAdjoint_indexUnit _ _
      have h := (hP.mul (hadj e i j).symm).mul hP
      rw [← mul_assoc, hU0] at h
      exact h.unique IsAdjoint.zero
  have hstep : ∀ {e'} {A : AL} {W : Module.End ℂ M}, (e = e' →
      indexUnit b e z₀ z₀ * S.linkEmb e' A * indexUnit b e z₀ z₀ = 0 ∧
        Commute W (indexUnit b e z₀ z₀)) → (e ≠ e' →
      indexUnit b e z₀ z₀ * W * indexUnit b e z₀ z₀ = 0) →
        indexUnit b e z₀ z₀ * (S.linkEmb e' A * W) * indexUnit b e z₀ z₀ = 0 :=
    fun {e' A W} h1 h2 ↦ by
      by_cases hee : e = e'
      · obtain ⟨h3, h4⟩ := h1 hee
        rw [mul_assoc, mul_assoc, h4.eq, ← mul_assoc, ← mul_assoc, h3, zero_mul]
      · obtain ⟨a, ha⟩ := hunit e z₀ z₀
        have h3 : Commute (indexUnit b e z₀ z₀) (S.linkEmb e' A) := ha ▸ S.link_commute hee _ _
        rw [← mul_assoc, h3.eq, mul_assoc, mul_assoc, ← mul_assoc (indexUnit b e z₀ z₀), h2 hee,
          mul_zero]
  intro x y p
  induction p with
  | nil v => intro _ he; simp [Lattice.Path.links] at he
  | forward e' p ih =>
    intro hp he i j
    rw [Lattice.Path.links, Lattice.Path.length] at hp
    obtain ⟨he', hp⟩ := Lattice.Path.notMem_links_of_card p e' hp
    rw [wilsonLine_forward, mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ hstep (fun hee ↦ ?_) fun hee ↦ ?_
    · subst hee
      exact ⟨hU0 e i k, S.commute_wilsonLine_indexUnit hunit p he' k j _ _⟩
    · exact ih hp ((Finset.mem_insert.1 he).resolve_left hee) k j
  | backward e' p ih =>
    intro hp he i j
    rw [Lattice.Path.links, Lattice.Path.length] at hp
    obtain ⟨he', hp⟩ := Lattice.Path.notMem_links_of_card p e' hp
    rw [wilsonLine_backward, mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ hstep (fun hee ↦ ?_) fun hee ↦ ?_
    · subst hee
      exact ⟨hrev e i k, S.commute_wilsonLine_indexUnit hunit p he' k j _ _⟩
    · exact ih hp ((Finset.mem_insert.1 he).resolve_left hee) k j

variable [LinearOrder V] [Fintype V] {τ : AM}
  (hτ : ∀ v, IsAdjoint b (S.matterEmb v τ) (S.matterEmb v τ))
  (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a)) {P : Type*}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

include hτ hψ

omit [DecidableEq V] in
/-- **The expectation value of a magnetic or hopping term vanishes** in the states in which one of
its links has the label `z₀`, if no plaquette follows a link twice. -/
theorem basisInner_interactionOp_eq_zero (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length)
    {k : P ⊕ E} {e : E} (he : e ∈ linkSupport plaq k) {Ψ : M}
    (hΨ : ∀ x, b.repr Ψ x ≠ 0 → x.2 e = z₀) :
    basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t k Ψ) = 0 := by
  have hP : IsAdjoint b (indexUnit b e z₀ z₀) (indexUnit b e z₀ z₀) := isAdjoint_indexUnit _ _
  have hPΨ : indexUnit b e z₀ z₀ Ψ = Ψ := b.repr.injective <| Finsupp.ext fun x ↦ by
    rw [repr_indexUnit]
    split_ifs with h
    · rw [← h, Function.update_eq_self]
    · by_contra h1
      exact h (hΨ x (Ne.symm h1))
  suffices h : indexUnit b e z₀ z₀ * S.interactionOp (fun _ ↦ τ) plaq β t k *
      indexUnit b e z₀ z₀ = 0 by
    conv_lhs => rw [← hPΨ]
    rw [hP]
    have h1 := LinearMap.congr_fun h Ψ
    rw [Module.End.mul_apply, Module.End.mul_apply] at h1
    rw [h1, LinearMap.zero_apply, map_zero]
  have key : ∀ {A B : Module.End ℂ M}, IsAdjoint b A B →
      indexUnit b e z₀ z₀ * A * indexUnit b e z₀ z₀ = 0 → ∀ c : ℂ,
        indexUnit b e z₀ z₀ * (c • A + star c • B) * indexUnit b e z₀ z₀ = 0 := fun hAB hA c ↦ by
    have h := (hP.mul hAB).mul hP
    rw [← mul_assoc, hA] at h
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hA,
      h.unique IsAdjoint.zero, smul_zero, smul_zero, add_zero]
  cases k with
  | inl p =>
    refine key (S.isAdjoint_wilsonLoop hadj (plaq p).2) ?_ (β p)
    rw [wilsonLoop, trace, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦
      indexUnit_mul_wilsonLine_mul hadj hunit hU0 (plaq p).2 (hp p) he i i
  | inr e' =>
    have he' : e = e' := by simpa [linkSupport] using he
    subst he'
    refine key (S.isAdjoint_fermionHopping (τ := fun _ ↦ τ) hτ hψ hadj _) ?_ (t e)
    obtain ⟨a, ha⟩ := hunit e z₀ z₀
    rw [fermionHopping, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : Commute (indexUnit b e z₀ z₀) (S.jwCreation (fun _ ↦ τ) (Λ.src e) i) :=
      ha ▸ S.commute_linkEmb_jwCreation e a _ i
    have h2 : Commute (indexUnit b e z₀ z₀) (S.jwAnnihilation (fun _ ↦ τ) (Λ.dst e) j) :=
      ha ▸ S.commute_linkEmb_jwAnnihilation e a _ j
    have h3 := indexUnit_mul_wilsonLine_mul hadj hunit hU0 (e := e)
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))
      (by simp [Lattice.Path.links, Lattice.Path.length]) (by simp [Lattice.Path.links]) i j
    rw [mul_assoc] at h3
    rw [← mul_assoc, h1.eq, mul_assoc, mul_assoc, mul_assoc, ← h2.eq,
      ← mul_assoc (S.wilsonLine _ i j), ← mul_assoc, ← mul_assoc, mul_assoc (S.jwCreation _ _ _),
      h3, mul_zero, zero_mul]

end Outside

/-! ### The ground state energy -/

section Energy

variable {P P₁ : Type*} {plaq : P → Σ x : V, Λ.Path x x} {plaq₁ : P₁ → Σ x : V₁, Λ₁.Path x x}
  {κ : ι × P₁ → P} {β : P → ℂ} {β₁ : P₁ → ℂ} {t : E → ℂ} {t₁ : E₁ → ℂ}

/-- The terms of the copies: the plaquettes and the links of the copy `i`. -/
def copyTerm (κ : ι × P₁ → P) (fE : ι × E₁ → E) (q : ι × (P₁ ⊕ E₁)) : P ⊕ E :=
  q.2.elim (fun p ↦ .inl (κ (q.1, p))) fun e ↦ .inr (fE (q.1, e))

omit [DecidableEq E] [DecidableEq E₁] [DecidableEq ι] in
theorem copyTerm_injective (hκ : Function.Injective κ) (hE : Function.Injective fE) :
    Function.Injective (copyTerm κ fE) := by
  rintro ⟨i, p | e⟩ ⟨i', p' | e'⟩ h
  · have h1 := hκ (Sum.inl_injective (show Sum.inl _ = Sum.inl _ from h))
    rw [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (congrArg Sum.inl h1.2)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 := hE (Sum.inr_injective (show Sum.inr _ = Sum.inr _ from h))
    rw [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (congrArg Sum.inr h1.2)

variable [LinearOrder V] [Fintype V] [LinearOrder V₁] [Fintype V₁] {τ : AM} {ε : Y → ℂ}
  (hS : S.IsUniform b ℓ μ ρ η) (hS₁ : S₁.IsUniform b₁ ℓ μ ρ η)
  (hτ : ∀ y, η τ y = Finsupp.single y (ε y)) (hε : ∀ y, ε y * ε y = 1)
  (hΛ : Lattice.IsCopies Λ Λ₁ fV fE) (hO : Lattice.IsCopiesOrder fV)
  (hκ : Lattice.IsCopiesOfPlaquettes fE plaq plaq₁ κ)
  (hβ : ∀ i p, β (κ (i, p)) = β₁ p) (ht : ∀ i e, t (fE (i, e)) = t₁ e)

include hS hS₁ hτ hε hΛ hO hκ hβ ht

/-- **A magnetic or hopping term of a copy acts on the copy as the term of the small lattice.** -/
theorem intertwines_interactionOp (i : ι) (x : (V → Y) × (E → Z)) (k : P₁ ⊕ E₁) :
    Intertwines (blockMap (blockEquiv Y Z hΛ.injective_vertex hΛ.injective_link) b b₁ i x) 1
      (S.interactionOp (fun _ ↦ τ) plaq β t (copyTerm κ fE (i, k)))
      (S₁.interactionOp (fun _ ↦ τ) plaq₁ β₁ t₁ k) := by
  have hV := hΛ.injective_vertex
  have hE := hΛ.injective_link
  cases k with
  | inl p =>
    change Intertwines _ 1 (β (κ (i, p)) • S.wilsonLoop (plaq (κ (i, p))).2 +
      star (β (κ (i, p))) • S.wilsonLoop (plaq (κ (i, p))).2.reverse)
        (β₁ p • S₁.wilsonLoop (plaq₁ p).2 + star (β₁ p) • S₁.wilsonLoop (plaq₁ p).2.reverse)
    rw [hβ]
    refine ((intertwines_wilsonLoop hS hS₁ hV hE i x _ _ (hκ.steps i p)).smul _).add
      ((intertwines_wilsonLoop hS hS₁ hV hE i x _ _ ?_).smul _)
    rw [Lattice.Path.steps_reverse, Lattice.Path.steps_reverse, hκ.steps, List.map_reverse,
      List.map_map, List.map_map]
    rfl
  | inr e =>
    change Intertwines _ 1 (t (fE (i, e)) • S.fermionHopping (fun _ ↦ τ)
        (.forward (fE (i, e)) (.nil _)) +
      star (t (fE (i, e))) • S.fermionHopping (fun _ ↦ τ) (.backward (fE (i, e)) (.nil _)))
        (t₁ e • S₁.fermionHopping (fun _ ↦ τ) (.forward e (.nil _)) +
          star (t₁ e) • S₁.fermionHopping (fun _ ↦ τ) (.backward e (.nil _)))
    rw [ht]
    exact ((intertwines_fermionHopping hτ hS hS₁ hV hE hO i x hε _ _ (hΛ.src i e) (hΛ.dst i e)
      rfl).smul _).add ((intertwines_fermionHopping hτ hS hS₁ hV hE hO i x hε _ _ (hΛ.dst i e)
        (hΛ.src i e) rfl).smul _)

variable [Fintype ι] [Fintype E] [Fintype P] [Fintype E₁] [Fintype P₁]
  (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
  (hadjτ : ∀ v, IsAdjoint b (S.matterEmb v τ) (S.matterEmb v τ))
  (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a))
  (hinv : ℓ.IsInvertible) (hJ : μ.IsJWString τ) (hc : μ.IsCAR)
  {d : (V → Y) × (E → Z) → ℝ} {d₁ : (V₁ → Y) × (E₁ → Z) → ℝ} {T : Set ((V → Y) × (E → Z))}
  {T₁ : Set ((V₁ → Y) × (E₁ → Z))} {d₀ : ℝ}

include hadj hadjτ hψ hinv hJ hc

omit [DecidableEq ι] in
/-- The energy of a lattice made of copies is at most the sum of the energies of the copies, for an
order of the vertices that goes through the copies one after the other. The label `z₀` of a link and
the label `y₀` of a vertex cost no energy `d`, and the link variable has no matrix element between
states in which the link has the label `z₀`. -/
theorem groundEnergyOn_interactionOp_le_card_mul_of_isCopiesOrder [DecidableEq Z] {z₀ : Z} (y₀ : Y)
    (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
    (hU0 : ∀ e i j, indexUnit b e z₀ z₀ * S.U e i j * indexUnit b e z₀ z₀ = 0)
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hd0 : ∀ x, d₀ ≤ d x)
    (hd : ∀ x : (V → Y) × (E → Z), (∀ v ∉ Set.range fV, x.1 v = y₀) →
      (∀ e ∉ Set.range fE, x.2 e = z₀) →
        d x ≤ ∑ i, d₁ (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))))
    (hT : ∀ x : (V → Y) × (E → Z), (∀ v ∉ Set.range fV, x.1 v = y₀) →
      (∀ e ∉ Set.range fE, x.2 e = z₀) →
        (∀ i, (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))) ∈ T₁) → x ∈ T)
    (hT₁ : T₁.Nonempty) :
    groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp (fun _ ↦ τ) plaq β t k) T ≤
      Fintype.card ι * groundEnergyOn b₁
        (diagOp b₁ d₁ + ∑ k, S₁.interactionOp (fun _ ↦ τ) plaq₁ β₁ t₁ k) T₁ := by
  classical
  set σ := blockEquiv Y Z hΛ.injective_vertex hΛ.injective_link with hσ
  have hbk := isBoundedBy_interactionOp (plaq := plaq) (β := β) (t := t) hadj hadjτ hψ
    (fun e ↦ (hS.link e).symm ▸ hinv) (fun v ↦ (hS.matter v).symm ▸ hJ)
    (fun v ↦ (hS.matter v).symm ▸ hc)
  refine groundEnergyOn_le_card_mul (σ := σ)
    (B := fun i ↦ diagOp b (fun x ↦ d₁ ((σ x).2 i)) +
      ∑ k, S.interactionOp (fun _ ↦ τ) plaq β t (copyTerm κ fE (i, k)))
    (fun i x ↦ .add (intertwines_diagOp σ b b₁ i x d₁ fun a ↦ by simp) (.sum _ fun k _ ↦
      intertwines_interactionOp hS hS₁ hτ hε hΛ hO hκ hβ ht i x k))
    (sub_mul_le_of_isBoundedBy hd0 (.sum _ fun k _ ↦ hbk k)) (fun _ ↦ y₀, fun _ ↦ z₀)
    (fun Ψ hΨ ↦ ?_) (fun x hx ↦ hT x (fun v hv ↦ congrFun (congrArg Prod.fst hx) ⟨v, hv⟩)
      fun e he ↦ congrFun (congrArg Prod.snd hx) ⟨e, he⟩) hT₁
  have hΨV : ∀ x, b.repr Ψ x ≠ 0 → ∀ v ∉ Set.range fV, x.1 v = y₀ := fun x hx v hv ↦
    congrFun (congrArg Prod.fst (hΨ x hx)) ⟨v, hv⟩
  have hΨE : ∀ x, b.repr Ψ x ≠ 0 → ∀ e ∉ Set.range fE, x.2 e = z₀ := fun x hx e he ↦
    congrFun (congrArg Prod.snd (hΨ x hx)) ⟨e, he⟩
  simp only [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Complex.add_re,
    Complex.re_sum, re_basisInner_diagOp, Finset.sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · simp only [weightSum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [← Finset.sum_mul]
    have hx' := Finsupp.mem_support_iff.1 hx
    exact mul_le_mul_of_nonneg_right (hd x (hΨV x hx') (hΨE x hx')) (by positivity)
  · have h1 : ∀ k ∉ Set.range (copyTerm κ fE),
        (basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t k Ψ)).re = 0 := fun k hk ↦ by
      have h2 : ∃ e, e ∉ Set.range fE ∧ e ∈ linkSupport plaq k := by
        cases k with
        | inl p =>
          obtain ⟨s, hs, hs'⟩ := hκ.exists_notMem p
            (by rintro ⟨q, rfl⟩; exact hk ⟨(q.1, .inl q.2), rfl⟩)
          exact ⟨s.1, hs', Lattice.Path.mem_links_of_mem_steps _ hs⟩
        | inr e =>
          exact ⟨e, by rintro ⟨q, rfl⟩; exact hk ⟨(q.1, .inr q.2), rfl⟩, by simp [linkSupport]⟩
      obtain ⟨e, he, he'⟩ := h2
      rw [basisInner_interactionOp_eq_zero hadj hunit hU0 hadjτ hψ hp he' fun x hx ↦
        hΨE x hx e he, Complex.zero_re]
    rw [← Fintype.sum_prod_type'
      (f := fun i k ↦ (basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t
        (copyTerm κ fE (i, k)) Ψ)).re)]
    exact (Fintype.sum_of_injective _ (copyTerm_injective hκ.injective hΛ.injective_link) _ _ h1
      fun _ ↦ rfl).symm

omit [DecidableEq ι] in
/-- The energy of a lattice made of copies is at least the sum of the energies of the copies, for
an order of the vertices that goes through the copies one after the other, minus the norms of the
terms that belong to no copy, and minus the energy `C₀` by which `d` is below the sum of the
energies `d₁` of the copies. -/
theorem card_mul_sub_le_groundEnergyOn_interactionOp_of_isCopiesOrder {C₀ : ℝ}
    (hd0 : ∀ x, d₀ ≤ d₁ x)
    (hd : ∀ x : (V → Y) × (E → Z),
      ∑ i, d₁ (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))) ≤ d x + C₀)
    (hadj₁ : ∀ e i j, IsAdjoint b₁ (S₁.Urev e i j) (S₁.U e j i))
    (hadjτ₁ : ∀ v, IsAdjoint b₁ (S₁.matterEmb v τ) (S₁.matterEmb v τ))
    (hψ₁ : ∀ v a, IsAdjoint b₁ (S₁.creation v a) (S₁.annihilation v a))
    (hT : ∀ x ∈ T, ∀ i, (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))) ∈ T₁)
    (hT₀ : T.Nonempty) (hT₁ : T₁.Nonempty) :
    Fintype.card ι * groundEnergyOn b₁
        (diagOp b₁ d₁ + ∑ k, S₁.interactionOp (fun _ ↦ τ) plaq₁ β₁ t₁ k) T₁ -
      (C₀ + (2 * Fintype.card n * (∑ p, ‖β p‖ - Fintype.card ι * ∑ p, ‖β₁ p‖) +
        2 * Fintype.card n ^ 2 * (∑ e, ‖t e‖ - Fintype.card ι * ∑ e, ‖t₁ e‖))) ≤
      groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp (fun _ ↦ τ) plaq β t k) T := by
  classical
  set σ := blockEquiv Y Z hΛ.injective_vertex hΛ.injective_link with hσ
  have hbk := isBoundedBy_interactionOp (plaq := plaq) (β := β) (t := t) hadj hadjτ hψ
    (fun e ↦ (hS.link e).symm ▸ hinv) (fun v ↦ (hS.matter v).symm ▸ hJ)
    (fun v ↦ (hS.matter v).symm ▸ hc)
  have hbk₁ := isBoundedBy_interactionOp (plaq := plaq₁) (β := β₁) (t := t₁) hadj₁ hadjτ₁ hψ₁
    (fun e ↦ (hS₁.link e).symm ▸ hinv) (fun v ↦ (hS₁.matter v).symm ▸ hJ)
    (fun v ↦ (hS₁.matter v).symm ▸ hc)
  set c : P ⊕ E → ℝ := Sum.elim (fun p ↦ 2 * Fintype.card n * ‖β p‖)
    (fun e ↦ 2 * Fintype.card n ^ 2 * ‖t e‖) with hcdef
  refine card_mul_sub_le_groundEnergyOn (σ := σ)
    (B := fun i ↦ diagOp b (fun x ↦ d₁ ((σ x).2 i)) +
      ∑ k, S.interactionOp (fun _ ↦ τ) plaq β t (copyTerm κ fE (i, k)))
    (fun i x ↦ .add (intertwines_diagOp σ b b₁ i x d₁ fun a ↦ by simp) (.sum _ fun k _ ↦
      intertwines_interactionOp hS hS₁ hτ hε hΛ hO hκ hβ ht i x k))
    (sub_mul_le_of_isBoundedBy hd0 (.sum _ fun k _ ↦ hbk₁ k)) (fun Ψ ↦ ?_) hT hT₀ hT₁
  set N := (basisInner b Ψ Ψ).re with hN
  simp only [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Complex.add_re,
    Complex.re_sum, re_basisInner_diagOp, Finset.sum_add_distrib]
  have h1 : ∑ i, weightSum b (fun x ↦ d₁ ((σ x).2 i)) Ψ ≤ weightSum b d Ψ + C₀ * N := by
    rw [hN, re_basisInner_self]
    simp only [weightSum]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hd x) (by positivity)
  have hinj := copyTerm_injective hκ.injective hΛ.injective_link
  have h2 : ∀ g : P ⊕ E → ℝ, ∑ i, ∑ k, g (copyTerm κ fE (i, k)) =
      ∑ k ∈ Finset.univ.image (copyTerm κ fE), g k := fun g ↦ by
    rw [Finset.sum_image hinj.injOn, Fintype.sum_prod_type]
  have h3 : ∑ i, ∑ k, (basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t
      (copyTerm κ fE (i, k)) Ψ)).re ≤
        ∑ k, (basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t k Ψ)).re +
          (∑ k, c k - ∑ i : ι, ∑ k, c (copyTerm κ fE (i, k))) * N := by
    rw [h2 fun k ↦ (basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t k Ψ)).re, h2 c,
      ← Finset.sum_add_sum_compl (Finset.univ.image (copyTerm κ fE)) fun k ↦
        (basisInner b Ψ (S.interactionOp (fun _ ↦ τ) plaq β t k Ψ)).re,
      ← Finset.sum_add_sum_compl (Finset.univ.image (copyTerm κ fE)) c, add_sub_cancel_left,
      add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
    linarith [neg_mul_le_re_of_isBoundedBy (hbk k) Ψ]
  have h4 : ∑ k, c k - ∑ i : ι, ∑ k, c (copyTerm κ fE (i, k)) =
      2 * Fintype.card n * (∑ p, ‖β p‖ - Fintype.card ι * ∑ p, ‖β₁ p‖) +
        2 * Fintype.card n ^ 2 * (∑ e, ‖t e‖ - Fintype.card ι * ∑ e, ‖t₁ e‖) := by
    simp only [Fintype.sum_sum_type, copyTerm, hcdef, Sum.elim_inl, Sum.elim_inr, hβ, ht,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [h4] at h3
  rw [add_mul]
  linarith

omit hO

omit [DecidableEq ι] in
/-- **The energy of a lattice made of copies is at most the sum of the energies of the copies.** The
label `z₀` of a link and the label `y₀` of a vertex cost no energy `d`, and the link variable has no
matrix element between states in which the link has the label `z₀`. -/
theorem groundEnergyOn_interactionOp_le_card_mul [DecidableEq Z] {z₀ : Z} (y₀ : Y)
    (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
    (hU0 : ∀ e i j, indexUnit b e z₀ z₀ * S.U e i j * indexUnit b e z₀ z₀ = 0)
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hd0 : ∀ x, d₀ ≤ d x)
    (hd : ∀ x : (V → Y) × (E → Z), (∀ v ∉ Set.range fV, x.1 v = y₀) →
      (∀ e ∉ Set.range fE, x.2 e = z₀) →
        d x ≤ ∑ i, d₁ (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))))
    (hT : ∀ x : (V → Y) × (E → Z), (∀ v ∉ Set.range fV, x.1 v = y₀) →
      (∀ e ∉ Set.range fE, x.2 e = z₀) →
        (∀ i, (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))) ∈ T₁) → x ∈ T)
    (hT₁ : T₁.Nonempty) :
    groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp (fun _ ↦ τ) plaq β t k) T ≤
      Fintype.card ι * groundEnergyOn b₁
        (diagOp b₁ d₁ + ∑ k, S₁.interactionOp (fun _ ↦ τ) plaq₁ β₁ t₁ k) T₁ := by
  have h := groundEnergyOn_interactionOp_eq_of_order (plaq := plaq) (β := β) (t := t) hS hτ hε hJ
    ‹LinearOrder V›
  obtain ⟨o, hO⟩ := Lattice.exists_isCopiesOrder hΛ.injective_vertex
  rw [h o]
  exact groundEnergyOn_interactionOp_le_card_mul_of_isCopiesOrder hS hS₁ hτ hε hΛ hO hκ hβ ht hadj
    hadjτ hψ hinv hJ hc y₀ hunit hU0 hp hd0 hd hT hT₁

omit [DecidableEq ι] in
/-- **The energy of a lattice made of copies is at least the sum of the energies of the copies**
minus the norms of the terms that belong to no copy, and minus the energy `C₀` by which `d` is below
the sum of the energies `d₁` of the copies. -/
theorem card_mul_sub_le_groundEnergyOn_interactionOp {C₀ : ℝ} (hd0 : ∀ x, d₀ ≤ d₁ x)
    (hd : ∀ x : (V → Y) × (E → Z),
      ∑ i, d₁ (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))) ≤ d x + C₀)
    (hadj₁ : ∀ e i j, IsAdjoint b₁ (S₁.Urev e i j) (S₁.U e j i))
    (hadjτ₁ : ∀ v, IsAdjoint b₁ (S₁.matterEmb v τ) (S₁.matterEmb v τ))
    (hψ₁ : ∀ v a, IsAdjoint b₁ (S₁.creation v a) (S₁.annihilation v a))
    (hT : ∀ x ∈ T, ∀ i, (fun v ↦ x.1 (fV (i, v)), fun e ↦ x.2 (fE (i, e))) ∈ T₁)
    (hT₀ : T.Nonempty) (hT₁ : T₁.Nonempty) :
    Fintype.card ι * groundEnergyOn b₁
        (diagOp b₁ d₁ + ∑ k, S₁.interactionOp (fun _ ↦ τ) plaq₁ β₁ t₁ k) T₁ -
      (C₀ + (2 * Fintype.card n * (∑ p, ‖β p‖ - Fintype.card ι * ∑ p, ‖β₁ p‖) +
        2 * Fintype.card n ^ 2 * (∑ e, ‖t e‖ - Fintype.card ι * ∑ e, ‖t₁ e‖))) ≤
      groundEnergyOn b (diagOp b d + ∑ k, S.interactionOp (fun _ ↦ τ) plaq β t k) T := by
  have h := groundEnergyOn_interactionOp_eq_of_order (plaq := plaq) (β := β) (t := t) hS hτ hε hJ
    ‹LinearOrder V›
  obtain ⟨o, hO⟩ := Lattice.exists_isCopiesOrder hΛ.injective_vertex
  rw [h o]
  exact card_mul_sub_le_groundEnergyOn_interactionOp_of_isCopiesOrder hS hS₁ hτ hε hΛ hO hκ hβ ht
    hadj hadjτ hψ hinv hJ hc hd0 hd hadj₁ hadjτ₁ hψ₁ hT hT₀ hT₁

end Energy

end GaugeSystem

end LGT
