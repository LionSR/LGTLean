/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GoodShell
import LGTLean.Net.GroupClusters

/-!
# A good shell determines the conditional law, for every finite abelian group

The random clusters of the lattice gauge theory of a finite abelian group `B` in two fields, on a
box in three dimensions. The configurations have values in `B` on the links; an open plaquette asks
for the flux zero, an open link for the value zero, and a set of open elements has the number of the
configurations that satisfy its constraints as a factor.

* `LGT.CubicCells.flux`: the flux of a configuration through a plaquette, and
  `LGT.CubicCells.eval_boundary`: it is dual to the boundary of chains.
* `LGT.CubicCells.groupFactor`: the factor.
* `LGT.CubicCells.group_mean_congr_of_isGood`: **if the shell between two sub-boxes `K ⊂ K'` is
  good, the conditional law of the elements in `K`, given all others, depends on the elements in the
  shell only.** `LGT.CubicCells.IsGood` is the same condition as for the group with two elements.

*Proof.* By duality the values on the links of `K` that the outside allows are determined by the
chains on these links, with coefficients in the characters of `B`, that are the sum of a chain on
the open links and of a boundary of open plaquettes outside of `K`. A good shell determines these
chains for every coefficient group (`LGT.CubicCells.groupSpan_inf_eq_of_isGood`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open GroupClusters

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B]

variable (B) in
/-- **The flux of a configuration through a plaquette.** -/
def flux (p : BoxPlaq n) : (BoxLink n → B) →+ B where
  toFun σ := (σ (plaqLinkA p) - σ (plaqLinkC p)) + (σ (plaqLinkB p) - σ (plaqLinkD p))
  map_zero' := by simp
  map_add' σ τ := by
    simp only [Pi.add_apply]
    abel

variable (B) in
/-- The constraints of the open plaquettes and of the open links. -/
def constraint : BoxPlaq n ⊕ BoxLink n → AddSubgroup (BoxLink n → B)
  | .inl p => (flux B p).ker
  | .inr l => (Pi.evalAddMonoidHom (fun _ : BoxLink n ↦ B) l).ker

theorem mem_constraint_inl {p : BoxPlaq n} {σ : BoxLink n → B} :
    σ ∈ constraint B (.inl p) ↔ flux B p σ = 0 := Iff.rfl

theorem mem_constraint_inr {l : BoxLink n} {σ : BoxLink n → B} :
    σ ∈ constraint B (.inr l) ↔ σ l = 0 := Iff.rfl

/-- **The flux is dual to the boundary.** -/
theorem eval_boundary (S : BoxPlaq n → AddChar B ℂ) (σ : BoxLink n → B) :
    eval (OrientedCells.boundary n (AddChar B ℂ) S) σ = ∏ p, S p (flux B p σ) := by
  have h0 : ∀ (l₀ : BoxLink n) (χ : AddChar B ℂ),
      ∏ l, (if l₀ = l then χ else 0 : AddChar B ℂ) (σ l) = χ (σ l₀) := fun l₀ χ ↦ by
    rw [prod_eq_single l₀ (fun l _ hl ↦ by rw [ite_eq_right hl.symm]; rfl)
      fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
  have h1 : ∀ (l₀ : BoxLink n) (χ : AddChar B ℂ),
      ∏ l, (if l₀ = l then χ else 0 : AddChar B ℂ) (-σ l) = χ (-σ l₀) := fun l₀ χ ↦ by
    rw [prod_eq_single l₀ (fun l _ hl ↦ by rw [ite_eq_right hl.symm]; rfl)
      fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
  calc _ = ∏ l, ∏ p, (((if plaqLinkA p = l then S p else 0) -
          if plaqLinkC p = l then S p else 0) + ((if plaqLinkB p = l then S p else 0) -
            if plaqLinkD p = l then S p else 0) : AddChar B ℂ) (σ l) :=
        prod_congr rfl fun l _ ↦ AddChar.sum_apply _ _ _
    _ = ∏ p, S p (flux B p σ) := by
        rw [prod_comm]
        refine prod_congr rfl fun p _ ↦ ?_
        simp only [AddChar.add_apply, AddChar.sub_apply, prod_mul_distrib, h0, h1]
        simp only [← AddChar.map_add_eq_mul]
        congr 1
        simp only [flux, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        abel

variable [Finite B]

/-- **The solutions of the constraints are the annihilator** of the chains that the open elements
span. -/
theorem mem_annihilator_openSpan {P : Set (BoxPlaq n)} {E : Set (BoxLink n)} {σ : BoxLink n → B} :
    σ ∈ annihilator (GroupChains.openSpan (OrientedCells.boundary n (AddChar B ℂ)) P E) ↔
      (∀ p ∈ P, flux B p σ = 0) ∧ ∀ l ∈ E, σ l = 0 := by
  classical
  constructor
  · intro h
    refine ⟨fun p hp ↦ AddChar.forall_apply_eq_zero.1 fun χ ↦ ?_,
      fun l hl ↦ AddChar.forall_apply_eq_zero.1 fun χ ↦ ?_⟩
    · have h1 := h _ (AddSubgroup.mem_sup_left ⟨Pi.single p χ, fun q hq ↦
        Pi.single_eq_of_ne (fun g ↦ hq (by rwa [g])) _, rfl⟩)
      rw [eval_boundary, prod_eq_single p (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq]; rfl)
        fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same] at h1
      exact h1
    · have h1 := h _ (AddSubgroup.mem_sup_right (GroupChains.single_mem_supportedOn hl χ))
      rw [eval, prod_eq_single l (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq]; rfl)
        fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same] at h1
      exact h1
  · rintro ⟨h1, h2⟩ w hw
    obtain ⟨_, ⟨S, hS, rfl⟩, e, he, rfl⟩ := AddSubgroup.mem_sup.1 hw
    rw [eval_add_left, eval_boundary, prod_eq_one, eval, prod_eq_one, one_mul]
    · intro l _
      by_cases hl : l ∈ E
      · rw [h2 l hl, AddChar.map_zero_eq_one]
      · rw [he l hl]; rfl
    · intro p _
      by_cases hp : p ∈ P
      · rw [h1 p hp, AddChar.map_zero_eq_one]
      · rw [hS p hp]; rfl

variable (n B) in
/-- **The factor of the random clusters** of the gauge theory of `B` in two fields. -/
def groupFactor : ClusterFactor (BoxPlaq n ⊕ BoxLink n) := countFactor (constraint B)

theorem mem_solutions_outer {lo hi : Fin 3 → ℕ} {η : Finset (BoxPlaq n ⊕ BoxLink n)}
    {σ : BoxLink n → B} : σ ∈ solutions (constraint B) (η \ cellsIn lo hi) ↔
      σ ∈ annihilator (GroupChains.openSpan (OrientedCells.boundary n (AddChar B ℂ))
        {p | .inl p ∉ η ∨ p ∈ plaqsIn lo hi}ᶜ {l | .inr l ∈ η ∧ l ∉ linksIn lo hi}) := by
  rw [mem_annihilator_openSpan, mem_solutions]
  constructor
  · refine fun h ↦ ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
    · have hp : ¬(.inl p ∉ η ∨ p ∈ plaqsIn lo hi) := hp
      rw [not_or, not_not] at hp
      exact h (.inl p) (mem_sdiff.2 ⟨hp.1, fun g ↦ hp.2 (mem_cellsIn_inl.1 g)⟩)
    · exact h (.inr l) (mem_sdiff.2 ⟨hl.1, fun g ↦ hl.2 (mem_cellsIn_inr.1 g)⟩)
  · rintro ⟨h1, h2⟩ (p | l) he <;> obtain ⟨he, he'⟩ := mem_sdiff.1 he
    · exact h1 p fun g ↦ g.elim (fun g ↦ g he) fun g ↦ he' (mem_cellsIn_inl.2 g)
    · exact h2 l ⟨he, fun g ↦ he' (mem_cellsIn_inr.2 g)⟩

omit [Finite B] in
/-- The constraints of the elements of a sub-box are about the values on its links. -/
theorem constraint_congr {lo hi : Fin 3 → ℕ} {e : BoxPlaq n ⊕ BoxLink n} (he : e ∈ cellsIn lo hi)
    {σ σ' : BoxLink n → B} (h : ∀ l ∈ linksIn lo hi, σ l = σ' l) (hσ : σ ∈ constraint B e) :
    σ' ∈ constraint B e := by
  have hl := fun l hl ↦ h l (links_subset_linksIn e he l hl)
  rcases e with p | l
  · have h1 : ∀ l ∈ ({plaqLinkA p, plaqLinkB p, plaqLinkC p, plaqLinkD p} : Finset (BoxLink n)),
        σ l = σ' l := hl
    rw [mem_constraint_inl] at hσ ⊢
    rw [← hσ]
    simp only [flux, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h1 _ (by simp), h1 _ (by simp), h1 _ (by simp), h1 _ (by simp)]
  · rw [mem_constraint_inr] at hσ ⊢
    rw [← hσ, hl l (mem_singleton_self l)]

/-- **The outside of a good shell can be changed**: a configuration that satisfies the open
conditions of `η` outside of `K` agrees on the links of `K` with one that satisfies those of `η'`,
if `η` and `η'` agree in the shell and it is good. -/
theorem exists_solution_of_isGood {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) {η η' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hη : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η' ∩ (cellsIn lo' hi' \ cellsIn lo hi))
    {σ : BoxLink n → B} (hσ : σ ∈ solutions (constraint B) (η \ cellsIn lo hi)) :
    ∃ σ' ∈ solutions (constraint B) (η' \ cellsIn lo hi), ∀ l ∈ linksIn lo hi, σ' l = σ l := by
  obtain ⟨h1, h2⟩ := shell_elements (η := η) rfl
  obtain ⟨h3, h4⟩ := shell_elements h.symm
  have h0 : ∀ ζ : Finset (BoxPlaq n ⊕ BoxLink n),
      plaqsIn lo hi ⊆ {p | .inl p ∉ ζ ∨ p ∈ plaqsIn lo hi} := fun ζ p hp ↦ .inr hp
  have key := groupSpan_inf_eq_of_isGood (AddChar B ℂ) hn hK (h0 η) (h0 η') h1 h3 h2 h4 hη
  obtain ⟨σ', h5, h6⟩ := exists_eq_on (key.ge.trans inf_le_left) (mem_solutions_outer.1 hσ)
  exact ⟨σ', mem_solutions_outer.2 h5, h6⟩

/-- **A good shell determines the conditional law, for every finite abelian group `B`.** `p` are any
probabilities, `η` and `η'` two sets of open elements that agree in the shell `K' \ K`. If the shell
is good, the conditional means of a function of the elements of `K`, given all elements outside, are
the same. -/
theorem group_mean_congr_of_isGood {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ j, hi' j ≤ n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) (p : BoxPlaq n ⊕ BoxLink n → ℝ)
    {F : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ}
    (hF : ∀ O O', O ∩ cellsIn lo hi = O' ∩ cellsIn lo hi → F O = F O')
    {η η' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hη : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : η ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues (cellsIn lo hi) p η) F =
      FactorClusters.mean (groupFactor n B) (SpinClusters.outerValues (cellsIn lo hi) p η') F := by
  obtain ⟨h1, h2⟩ := shell_elements (η := η) rfl
  obtain ⟨h3, h4⟩ := shell_elements h.symm
  have h0 : ∀ ζ : Finset (BoxPlaq n ⊕ BoxLink n),
      plaqsIn lo hi ⊆ {p | .inl p ∉ ζ ∨ p ∈ plaqsIn lo hi} := fun ζ p hp ↦ .inr hp
  have key := groupSpan_inf_eq_of_isGood (AddChar B ℂ) hn hK (h0 η) (h0 η') h1 h3 h2 h4 hη
  refine mean_congr (L := linksIn lo hi) (fun e he σ σ' ↦ constraint_congr he) hF
    (fun σ hσ ↦ ?_) fun σ hσ ↦ ?_
  · obtain ⟨σ', h5, h6⟩ := exists_eq_on (key.ge.trans inf_le_left) (mem_solutions_outer.1 hσ)
    exact ⟨σ', mem_solutions_outer.2 h5, h6⟩
  · obtain ⟨σ', h5, h6⟩ := exists_eq_on (key.le.trans inf_le_left) (mem_solutions_outer.1 hσ)
    exact ⟨σ', mem_solutions_outer.2 h5, h6⟩

end LGT.CubicCells
