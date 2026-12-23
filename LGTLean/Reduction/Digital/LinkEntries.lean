/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.GaugeMatter
import LGTLean.Reduction.Digital.TrotterMatter

/-!
# Commuting link entries

In the group-element basis the entries of all link variables are diagonal and commute with one
another. This file states that property of a gauge system (`GaugeSystem.LinkEntriesCommute`),
derives it from projections onto the group elements, and draws its consequence for the
Kogut–Susskind Hamiltonian: the entries of all Wilson lines commute, every Wilson loop commutes
with every Wilson loop and with every hopping term, and so the magnetic term commutes with every
gauge–matter part. The commutator `[H_B, H_{GM}]` is therefore absent from `firstordertrott` of
arXiv:1804.02082 (lines 567–573).

Sources: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 567–573 and
1153–1182; Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `Ujmndef` (lines 227–231).

## Main definitions

* `LGT.GaugeSystem.LinkEntriesCommute` — the entries of all link variables commute.

## Main results

* `LGT.GaugeSystem.linkEntriesCommute_of_isGroupElementBasis` — projections onto the group
  elements give commuting link entries.
* `LGT.GaugeSystem.KogutSusskind.commute_magnetic_bondTerm` — a magnetic term commutes with every
  bond term.
-/

open Matrix

namespace LGT.GaugeSystem

section LinkEntries

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- **Commuting link entries**: the entries of all link variables and of all reverse link
variables commute with one another, as in the group-element basis, where they are diagonal.
Under this hypothesis the magnetic and gauge–matter terms commute, the reason why
arXiv:1804.02082 does not list `[H_B, H_{GM}]` in `firstordertrott` (lines 567–573). -/
structure LinkEntriesCommute : Prop where
  /-- Entries of link variables commute. -/
  U_U : ∀ e e' (a b c d : n), Commute (S.U e a b) (S.U e' c d)
  /-- Entries of link variables and reverse link variables commute. -/
  U_Urev : ∀ e e' (a b c d : n), Commute (S.U e a b) (S.Urev e' c d)
  /-- Entries of reverse link variables commute. -/
  Urev_Urev : ∀ e e' (a b c d : n), Commute (S.Urev e a b) (S.Urev e' c d)

/-- An element commuting with the entries of every link variable and every reverse link
variable commutes with the entries of every Wilson line. -/
theorem commute_wilsonLine_apply_of_forall {Z : 𝒜} (hU : ∀ e a b, Commute Z (S.U e a b))
    (hUr : ∀ e a b, Commute Z (S.Urev e a b)) :
    ∀ {x y : V} (p : Λ.Path x y) (i j : n), Commute Z (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hU e i c).mul_right (commute_wilsonLine_apply_of_forall hU hUr p c j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hUr e i c).mul_right (commute_wilsonLine_apply_of_forall hU hUr p c j)

namespace LinkEntriesCommute

variable {S}

/-- With commuting link entries, the entries of Wilson lines commute. -/
theorem commute_wilsonLine (h : S.LinkEntriesCommute) {x y x' y' : V} (p : Λ.Path x y)
    (q : Λ.Path x' y') (i j k l : n) : Commute (S.wilsonLine p i j) (S.wilsonLine q k l) := by
  have hU : ∀ e a b, Commute (S.U e a b) (S.wilsonLine p i j) := fun e a b ↦
    S.commute_wilsonLine_apply_of_forall (fun e' c d ↦ h.U_U e e' a b c d)
      (fun e' c d ↦ h.U_Urev e e' a b c d) p i j
  have hUr : ∀ e a b, Commute (S.Urev e a b) (S.wilsonLine p i j) := fun e a b ↦
    S.commute_wilsonLine_apply_of_forall (fun e' c d ↦ (h.U_Urev e' e c d a b).symm)
      (fun e' c d ↦ h.Urev_Urev e e' a b c d) p i j
  exact S.commute_wilsonLine_apply_of_forall (fun e a b ↦ (hU e a b).symm)
    (fun e a b ↦ (hUr e a b).symm) q k l

/-- **With commuting link entries, Wilson loops commute**, whether or not they share links: the
plaquette terms of `H_B` commute with one another, as in arXiv:1804.02082, line 1160. -/
theorem commute_wilsonLoop (h : S.LinkEntriesCommute) {x y : V}
    (p : Λ.Path x x) (p' : Λ.Path y y) : Commute (S.wilsonLoop p) (S.wilsonLoop p') := by
  unfold wilsonLoop Matrix.trace
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    h.commute_wilsonLine p p' i i j j

variable [LinearOrder V] [Fintype V]

/-- **With commuting link entries, Wilson loops commute with fermionic hopping terms**, whether
or not they share links. -/
theorem commute_wilsonLoop_fermionHopping (h : S.LinkEntriesCommute) (τ : ∀ v, AM v) {z : V}
    (l : Λ.Path z z) {x y : V} (p : Λ.Path x y) :
    Commute (S.wilsonLoop l) (S.fermionHopping τ p) := by
  unfold wilsonLoop Matrix.trace
  exact S.commute_fermionHopping_of_forall τ
    (fun a ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwCreation τ l i i x a)
    (fun a b ↦ Commute.sum_left _ _ _ fun i _ ↦ h.commute_wilsonLine l p i i a b)
    (fun b ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwAnnihilation τ l i i y b)

end LinkEntriesCommute

/-- **Group-element projections give commuting link entries**: if every link has projections
onto the group elements in which its link variables are diagonal (arXiv:1607.08121,
`Ujmndef`, lines 227–231), the entries of all link variables commute. -/
theorem linkEntriesCommute_of_isGroupElementBasis [Fintype G] {Q : ∀ e, G → AL e}
    (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) : S.LinkEntriesCommute := by
  have key : ∀ e e' (x : AL e) (y : AL e'),
      (∀ (he : e = e'), Commute (he ▸ x) y) → Commute (S.linkEmb e x) (S.linkEmb e' y) := by
    intro e e' x y h
    by_cases he : e = e'
    · subst he
      exact (h rfl).map (S.linkEmb e)
    · exact S.link_commute he _ _
  have hUQ : ∀ e (a b c d : n), Commute ((S.link e).U a b) ((S.link e).U c d) := fun e a b c d ↦ by
    rw [(hQ e).U_eq a b]
    exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_U g c d).smul_left _
  have hUrQ : ∀ e (a b c d : n), Commute ((S.link e).U a b) ((S.link e).Urev c d) :=
    fun e a b c d ↦ by
      rw [(hQ e).U_eq a b]
      exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_Urev g c d).smul_left _
  have hUrrQ : ∀ e (a b c d : n), Commute ((S.link e).Urev a b) ((S.link e).Urev c d) :=
    fun e a b c d ↦ by
      rw [(hQ e).Urev_eq a b]
      exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_Urev g c d).smul_left _
  exact ⟨fun e e' a b c d ↦ key e e' _ _ fun he ↦ by subst he; exact hUQ e a b c d,
    fun e e' a b c d ↦ key e e' _ _ fun he ↦ by subst he; exact hUrQ e a b c d,
    fun e e' a b c d ↦ key e e' _ _ fun he ↦ by subst he; exact hUrrQ e a b c d⟩

/-- With commuting link entries, a magnetic term commutes with every bond term: the commutator
`[H_B, H_{GM,i}]` that arXiv:1804.02082 omits from `firstordertrott` (lines 567–573) vanishes. -/
theorem KogutSusskind.commute_magnetic_bondTerm {S : GaugeSystem Λ D AL AM 𝒜} {P H L : Type*}
    {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} [Fintype H]
    {grp : H → L} [DecidableEq L] (hU : S.LinkEntriesCommute) (p : P) (l : L) :
    Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) (K.bondTerm τ grp l) :=
  (commute_bondTerm_of_forall fun _ _ ↦
    hU.commute_wilsonLoop_fermionHopping τ _ _).smul_left _

end LinkEntries

end LGT.GaugeSystem
