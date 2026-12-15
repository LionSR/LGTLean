/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterCubic

/-!
# The vanishing nested commutators of the second-order Trotter error

The second-order bound `KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested`
counts every triple `(a, b, c)` of local terms in which `a` meets `b` and `c` meets `a` or `b`.
Two families of these triples have vanishing nested commutators, and the count of
arXiv:1804.02082 (lines 1159–1180) leaves them out:

* **A plaquette, a link of it and a second plaquette** (line 1160). With commuting link entries
  the Wilson loops commute, and the Jacobi identity gives
  `[[B_p, E_e], B_{p'}] = [B_p, [E_e, B_{p'}]]`, which vanishes unless `e` lies on `p'`.
* **Three bonds** (line 1171). For bonds `l`, `l'` meeting at `u`, with other end points `x` and
  `y`, the commutator `[h_l, h_{l'}]` is a tunnelling term between `x` and `y`
  (`lie_dressedBond_dressedBond`), and `[[h_l, h_{l'}], h_c] = 0` for a bond `c` with no end
  point in `{x, y}` (`GaugeSystem.lie_lie_unitaryBondTerm_eq_zero`), such as a third bond at `u`.

The weights `KogutSusskind.vanishingNestedWeight` are those of `sharpNestedWeight` with zero on
these triples, and the second-order error is at most `|t|³/(12N²)` times their count
(`KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested`). On a regular
lattice whose plaquettes have four links, whose links lie in `ρ` plaquette terms each, and whose
bond classes are perfect matchings, the count is
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ #V q (2q M λ² d_U + M² λ d_U) + #V q (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`
(`KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq`). On the periodic hypercubic
lattice, `#P = (d - 1) 𝒩_links`, `ρ = 4(d - 1)`, `#V = 𝒩_links/d` and `q = 2d`, and the
coefficients of `β² ε` and `λ³` in `|t|³ 𝒩_links/(6N²) (…)` are `16 (d - 1)²` and
`(2d - 1)((4d - 1)/3 + 1/2)`, those of `secondordertrott` (lines 579–586).

**Local fix (omitted triples):** the count contains the triples `[[H_B, H_E], H_{GM}]` and
`[[H_E, H_{GM}], H_M]`, which the source omits and which do not vanish. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `secondordertrott`
(lines 579–586) and Appendix `App:error` (lines 1157–1182).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.IsVanishingTriple` — the triples left out by the source.
* `LGT.GaugeSystem.KogutSusskind.vanishingNestedWeight` — the sharp weights, zero on them.

## Main results

* `LGT.GaugeSystem.LinkEntriesCommute.commute_wilsonLoop` — Wilson loops commute.
* `LGT.GaugeSystem.lie_lie_unitaryBondTerm_eq_zero` — the vanishing of three bonds.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested` —
  the second-order error with these weights.
* `LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq` — the closed form
  on a regular lattice.
-/

open Finset
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

/-- The contribution of one term to the weighted count depends only on the weights of the
triples starting with it. arXiv:1804.02082, `Secondorder` (lines 549–555). -/
theorem nestedCommutatorSumAt_congr {T : Type*} [Fintype T] {p : ℕ} (grp : T → Fin p)
    (r : T → T → Prop) [DecidableRel r] (s : T → T → T → Prop) [∀ a b c, Decidable (s a b c)]
    {ν ν' : T → T → T → ℝ} {a : T} (h : ∀ b c, ν a b c = ν' a b c) :
    nestedCommutatorSumAt grp r s ν a = nestedCommutatorSumAt grp r s ν' a := by
  simp only [nestedCommutatorSumAt, h]

end ProductFormula

namespace LGT

/-! ### Far end points of two meeting bonds -/

/-- **A bond with an end point in `l \ l'` or `l' \ l` meets `l` or `l'`.** -/
theorem not_disjoint_or_of_not_disjoint_sdiff {V : Type*} [DecidableEq V] {s s' t : Finset V}
    (h : ¬(Disjoint t (s \ s') ∧ Disjoint t (s' \ s))) : ¬Disjoint s t ∨ ¬Disjoint s' t := by
  rw [not_and_or] at h
  rcases h with h | h
  · exact Or.inl fun h' ↦ h (h'.symm.mono_right Finset.sdiff_subset)
  · exact Or.inr fun h' ↦ h (h'.symm.mono_right Finset.sdiff_subset)

namespace IsMatchingSplitting

variable {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} {ends : E → Finset V}
  {cls : E → Fin q} (h : IsMatchingSplitting ends cls)
include h

/-- **The bonds at the far end points of two meeting bonds**: for different bonds `l` and `l'`
sharing the end point `u`, with other end points `x` and `y`, the bonds with an end point in
`l \ l' = {x}` or `l' \ l = {y}` are those at `x` and at `y`, no bond joining `x` and `y`; so
`Σ_c g(cls c) = 2 Σ_k g(k)`. arXiv:1804.02082, lines 1171–1180. -/
theorem sum_far {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) (hne : l ≠ l')
    (g : Fin q → ℝ) :
    ∑ c with ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l)),
      g (cls c) = 2 * ∑ k, g k := by
  classical
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp hll'
  obtain ⟨x, hxu, ex⟩ := h.exists_eq_pair hu
  obtain ⟨y, hyu, ey⟩ := h.exists_eq_pair hu'
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (h.ends_injective (ex.trans ey.symm))
  have hx : ends l \ ends l' = {x} := by
    ext w
    simp only [ex, ey, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl, h₁, _⟩
      · exact absurd rfl h₁
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hxu, hxy⟩
  have hy : ends l' \ ends l = {y} := by
    ext w
    simp only [ex, ey, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl, h₁, _⟩
      · exact absurd rfl h₁
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hyu, hxy.symm⟩
  set B := univ.filter fun c ↦ x ∈ ends c
  set C := univ.filter fun c ↦ y ∈ ends c
  have hBC : (univ.filter fun c ↦
      ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))) = B ∪ C := by
    ext c
    simp only [hx, hy, Finset.disjoint_singleton_right, not_and_or, not_not, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union, B, C]
  have hdisj : Disjoint B C := by
    refine Finset.disjoint_left.mpr fun c hcx hcy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, C] at hcx hcy
    have hlc : ¬Disjoint (ends l) (ends c) :=
      Finset.not_disjoint_iff.mpr ⟨x, by simp [ex], hcx⟩
    have hl'c : ¬Disjoint (ends l') (ends c) :=
      Finset.not_disjoint_iff.mpr ⟨y, by simp [ey], hcy⟩
    obtain ⟨w, hw⟩ := h.triangle l l' c hll' hlc hl'c
    simp only [Finset.mem_inter, ex, ey, Finset.mem_insert, Finset.mem_singleton] at hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    have hwu : w = u := by
      rcases hw1 with rfl | rfl
      · rfl
      · rcases hw2 with rfl | rfl
        · rfl
        · exact absurd rfl hxy
    subst hwu
    have hcl : c = l := h.eq_of_mem hxu.symm hw3 hcx (by simp [ex]) (by simp [ex])
    subst hcl
    have : y ∈ ({w, x} : Finset V) := ex ▸ hcy
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hyu rfl
    · exact hxy rfl
  rw [hBC, Finset.sum_union hdisj, h.sum_star, h.sum_star, two_mul]

/-- **The third bonds of a triple of bonds with a nonvanishing nested commutator**: for meeting
bonds `l`, `l'` with `cls l < cls l'`, the bonds with an end point in `l \ l'` or `l' \ l` in
later classes, plus half those in the class of `l`, number `2n + 1`, with `n` the number of
classes after that of `l`: the `n` later bonds at each far end point, and the bond of the class
of `l` at the far end point of `l'`. arXiv:1804.02082, lines 1171–1180. -/
theorem card_far {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) (hlt : cls l < cls l') :
    ((univ.filter fun c ↦ cls l < cls c ∧
        ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))).card :
          ℝ) +
      ((univ.filter fun c ↦ cls c = cls l ∧
        ¬(Disjoint (ends c) (ends l \ ends l') ∧
          Disjoint (ends c) (ends l' \ ends l))).card : ℝ) / 2 =
      2 * (univ.filter fun k ↦ cls l < k).card + 1 := by
  classical
  have hne : l ≠ l' := fun e ↦ (ne_of_lt hlt) (congrArg cls e)
  have e := h.sum_far hll' hne fun k ↦
    (if cls l < k then 1 else 0) + (if k = cls l then 1 else 0) / 2
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_boole, Finset.filter_filter,
    Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton] at e
  have h1 : (univ.filter fun c ↦ cls l < cls c ∧
      ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))) =
      univ.filter fun c ↦
        ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l)) ∧
          cls l < cls c := by
    ext; simp [and_comm]
  have h2 : (univ.filter fun c ↦ cls c = cls l ∧
      ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))) =
      univ.filter fun c ↦
        ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l)) ∧
          cls c = cls l := by
    ext; simp [and_comm]
  rw [h1, h2]
  push_cast at e
  linarith

end IsMatchingSplitting

namespace GaugeSystem

section WilsonLoop

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}

/-- **With commuting link entries, Wilson loops commute**, whether or not they share links: the
plaquette terms of `H_B` commute with one another, as in arXiv:1804.02082, line 1160. -/
theorem LinkEntriesCommute.commute_wilsonLoop (h : S.LinkEntriesCommute) {x y : V}
    (p : Λ.Path x x) (p' : Λ.Path y y) : Commute (S.wilsonLoop p) (S.wilsonLoop p') := by
  unfold wilsonLoop Matrix.trace
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    h.commute_wilsonLine p p' i i j j

end WilsonLoop

section UnitaryBond

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V] [Fintype V]
  {A : StarSubalgebra ℂ 𝒜}

/-- **The nested commutator of three unitary bonds vanishes away from the far end points**: if
`b` and `b'` have different end points and `b''` has no end point in `b \ b'` or in `b' \ b`,
then `[[h_b, h_{b'}], h_{b''}] = 0`. For bonds meeting at `u` with other end points `x` and `y`,
`[h_b, h_{b'}]` is a tunnelling term between `x` and `y` and does not act at `u`; a third bond
at `u` with no end point in `{x, y}` commutes with it. These are the triples absent from the
count of `[[H_{GM,i}, H_{GM,j}], H_{GM,l}]` in arXiv:1804.02082, lines 1171–1180. -/
theorem lie_lie_unitaryBondTerm_eq_zero (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A.toSubalgebra)
    {b b' b'' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts)
    (hx : Disjoint b''.verts (b.verts \ b'.verts)) (hy : Disjoint b''.verts (b'.verts \ b.verts)) :
    ⁅⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆, S.unitaryBondTerm τ b''⁆ = 0 := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondTerm, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem (Finset.disjoint_left.mp hd b.mem_verts_src)
      (Finset.disjoint_left.mp hd b.mem_verts_dst), ring_zero_lie]
  obtain ⟨v, hv, hv', hyz⟩ := b.exists_orient hd hne
  have hbv : b.verts = {v, (b.orient v).dst} := by
    rw [← b.verts_orient v, UnitaryBond.verts_eq_of_src_eq _ hv]
  have hbv' : b'.verts = {v, (b'.orient v).dst} := by
    rw [← b'.verts_orient v, UnitaryBond.verts_eq_of_src_eq _ hv']
  rw [← unitaryBondTerm_orient b v, ← unitaryBondTerm_orient b' v]
  set c := b.orient v
  set c' := b'.orient v
  have h₁ : v ≠ c.dst := hv ▸ c.src_ne_dst
  have h₂ : v ≠ c'.dst := hv' ▸ c'.src_ne_dst
  have hy₁ : c.dst ∉ b''.verts := fun h ↦ Finset.disjoint_left.mp hx h (by
    simp [hbv, hbv', h₁.symm, hyz])
  have hz₁ : c'.dst ∉ b''.verts := fun h ↦ Finset.disjoint_left.mp hy h (by
    simp [hbv, hbv', h₂.symm, hyz.symm])
  simp only [UnitaryBond.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hy₁ hz₁
  rw [unitaryBondTerm, unitaryBondTerm, unitaryBondTerm, hv, hv']
  exact lie_lie_dressedBond_eq_zero hτ hc hA c.mat_mem c.conjTranspose_mem c'.mat_mem
    c'.conjTranspose_mem b''.mat_mem b''.conjTranspose_mem h₁ h₂ hyz hy₁.1 hy₁.2 hz₁.1 hz₁.2
    _ _ _ _ _ _

end UnitaryBond

namespace KogutSusskind

/-! ### The weights -/

section Weight

variable {P E V L : Type*} [DecidableEq E] [DecidableEq V] (links : P → Finset E)
  (ends : L → Finset V)

/-- **The triples whose nested commutator vanishes**, left out by the count of
arXiv:1804.02082, lines 1159–1180: a plaquette `p`, a link `e` and a plaquette `p'` with `e` not
on `p'` (line 1160); three bonds `l`, `l'`, `l''` with no end point of `l''` in `l \ l'` or in
`l' \ l` (line 1171). Here `links p` are the links of the plaquette and `ends l` the end points
of the bond. -/
def IsVanishingTriple : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop
  | .inl _, .inr (.inl e), .inl p' => e ∉ links p'
  | .inr (.inr (.inr l)), .inr (.inr (.inr l')), .inr (.inr (.inr l'')) =>
      Disjoint (ends l'') (ends l \ ends l') ∧ Disjoint (ends l'') (ends l' \ ends l)
  | _, _, _ => False

instance (a b c : P ⊕ E ⊕ V ⊕ L) : Decidable (IsVanishingTriple links ends a b c) := by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;>
    rcases c with _ | _ | _ | _ <;> unfold IsVanishingTriple <;> infer_instance

variable [DecidableEq L] (β ε M lam d : ℝ)

/-- **The weights of the nested commutators, zero on the vanishing triples**: the weights
`sharpNestedWeight` of arXiv:1804.02082, lines 1157–1171, set to zero on the triples of
`IsVanishingTriple`, so that the count reproduces the sums of lines 1159–1180. -/
noncomputable def vanishingNestedWeight (a b c : P ⊕ E ⊕ V ⊕ L) : ℝ :=
  if IsVanishingTriple links ends a b c then 0 else sharpNestedWeight β ε M lam d a b c

/-- The weight `4 β² ε` of `[[B_p, E_e], B_{p'}]` if `e` lies on `p'`, zero otherwise
(arXiv:1804.02082, line 1160). -/
@[simp] theorem vanishingNestedWeight_inl_link_inl (p p' : P) (e : E) :
    vanishingNestedWeight links ends β ε M lam d (.inl p) (.inr (.inl e)) (.inl p') =
      if e ∈ links p' then 4 * β * ε * β else 0 := by
  simp only [vanishingNestedWeight, IsVanishingTriple, sharpNestedWeight_inl_link_inl,
    ite_not]

/-- The weight `λ³ d_U` of `[[h_l, h_{l'}], h_{l''}]` if `l''` has an end point in `l \ l'` or
in `l' \ l`, zero otherwise (arXiv:1804.02082, line 1171). -/
@[simp] theorem vanishingNestedWeight_bond_bond_bond (l l' l'' : L) :
    vanishingNestedWeight links ends β ε M lam d (.inr (.inr (.inr l))) (.inr (.inr (.inr l')))
        (.inr (.inr (.inr l''))) =
      if Disjoint (ends l'') (ends l \ ends l') ∧ Disjoint (ends l'') (ends l' \ ends l) then 0
      else lam ^ 3 * d := by
  simp only [vanishingNestedWeight, IsVanishingTriple, sharpNestedWeight_bond_bond_bond]

/-- The weight `4 β ε²` of `[[B_p, E_e], E_{e'}]` (arXiv:1804.02082, line 1159). -/
@[simp] theorem vanishingNestedWeight_inl_link_link (p : P) (e e' : E) :
    vanishingNestedWeight links ends β ε M lam d (.inl p) (.inr (.inl e)) (.inr (.inl e')) =
      4 * β * ε * ε := by
  simp [vanishingNestedWeight, IsVanishingTriple]

/-- The weight `4 β ε λ d_U` of `[[B_p, E_e], h_l]`, a triple the source omits
(arXiv:1804.02082, lines 1157–1164). -/
@[simp] theorem vanishingNestedWeight_inl_link_bond (p : P) (e : E) (l : L) :
    vanishingNestedWeight links ends β ε M lam d (.inl p) (.inr (.inl e)) (.inr (.inr (.inr l))) =
      4 * β * ε * (lam * d) := by
  simp [vanishingNestedWeight, IsVanishingTriple]

/-- The other weights starting with a plaquette are those of `sharpNestedWeight`. -/
theorem vanishingNestedWeight_inl_of_not (p : P) (b c : P ⊕ E ⊕ V ⊕ L)
    (h : ¬IsVanishingTriple links ends (.inl p) b c) :
    vanishingNestedWeight links ends β ε M lam d (.inl p) b c =
      sharpNestedWeight β ε M lam d (.inl p) b c := by
  rw [vanishingNestedWeight, ite_eq_right h]

/-- **The weights starting with a link or a vertex are those of `sharpNestedWeight`**: no
vanishing triple starts with an electric or a mass term. -/
theorem vanishingNestedWeight_of_link_or_vertex {a : P ⊕ E ⊕ V ⊕ L}
    (ha : (∃ e, a = .inr (.inl e)) ∨ ∃ v, a = .inr (.inr (.inl v))) (b c : P ⊕ E ⊕ V ⊕ L) :
    vanishingNestedWeight links ends β ε M lam d a b c = sharpNestedWeight β ε M lam d a b c := by
  rw [vanishingNestedWeight, ite_eq_right]
  rcases ha with ⟨e, rfl⟩ | ⟨v, rfl⟩ <;> rcases b with _ | _ | _ | _ <;>
    rcases c with _ | _ | _ | _ <;> simp [IsVanishingTriple]

end Weight

/-! ### The second-order error -/

section UnitaryBonds

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  {L : Type*} {grp : H → L} [DecidableEq L] {A : StarSubalgebra ℂ (Matrix m m ℂ)}
  [Fintype H] [DecidableEq E] {q : ℕ} (cls : L → Fin q)

/-- **The nested commutators of the vanishing triples vanish**: with commuting link entries,
`[[B_p, E_e], B_{p'}] = [B_p, [E_e, B_{p'}]] = 0` for `e` not on `p'` (arXiv:1804.02082,
line 1160), and `[[h_l, h_{l'}], h_{l''}] = 0` for unitary bonds `l`, `l'` of different classes
when `l''` has no end point in `l \ l'` or `l' \ l` (line 1171). -/
theorem lie_lie_splitTerm_eq_zero (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A.toSubalgebra)
    (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (a b c : P ⊕ E ⊕ V ⊕ L) (hab : splitGroup cls a < splitGroup cls b)
    (h : IsVanishingTriple (fun p ↦ (K.plaquette p).2.links) (fun l ↦ (bond l).verts) a b c) :
    ⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆ = 0 := by
  have hM : ∀ v, Commute (K.mass v) (τ v) := fun v ↦ by
    rw [hmass]; exact (hτ v).commute_number.smul_left _
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    rcases c with p'' | e'' | v'' | l'' <;> simp only [IsVanishingTriple] at h
  · have hpp : Commute (K.splitTerm τ grp (.inl p)) (K.splitTerm τ grp (.inl p'')) :=
      ((hU.commute_wilsonLoop _ _).smul_left _).smul_right _
    have he : Commute (K.splitTerm τ grp (.inr (.inl e'))) (K.splitTerm τ grp (.inl p'')) :=
      K.commute_splitTerm_of_linkEntriesCommute τ grp hτ hM hU (by simpa using h)
    rw [ring_lie_lie_of_commute hpp, he.lie_eq, Ring.lie_def, mul_zero, zero_mul, sub_zero]
  · have hne : l ≠ l' := by
      rintro rfl
      exact lt_irrefl _ hab
    simp only [splitTerm, hbond]
    exact lie_lie_unitaryBondTerm_eq_zero hτ hc hA (fun h' ↦ hne (hsimple l l' h')) h.1 h.2

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian without the
vanishing triples.** Under the hypotheses of
`norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested` the symmetric product formula
satisfies `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) Σ_{(a,b,c)} ν(a,b,c)` with the weights
`vanishingNestedWeight`: those of `sharpNestedWeight` (arXiv:1804.02082, lines 1157–1171), and
zero on the triples of a plaquette, a link and a second plaquette not containing the link
(line 1160), and on the triples of bonds whose third bond has no end point in the far end points
of the first two (line 1171). The count of these triples is that of lines 1159–1180.

**Local fix (number of components, omitted triples):** as in
`norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested`, `d_U` is the number of colour
components and the count contains the triples `[[H_E, H_{GM}], H_M]` and
`[[H_B, H_E], H_{GM}]` that the source omits. See
`docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_vanishingNested [Fintype L] [Fintype E]
    [Fintype P] (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty)
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian) {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
            NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              (List.ofFn fun i ↦ NormedSpace.exp
                ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).prod *
          ((List.ofFn fun i ↦ NormedSpace.exp
              ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).reverse.prod *
            NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
                NormedSpace.exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
          (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
          (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (fun l ↦ (bond l).verts)
            β ε M lam (Fintype.card n)) := by
  refine norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum cls hτ
    (fun v ↦ by rw [hmass]; exact (hτ v).commute_number.smul_left _) hU hHB hHE hHM
    (fun i ↦ ?_) (fun a b c hab hac hr hs ↦ ?_) t hN
  · rw [Matrix.isHermitian_iff_isSelfAdjoint, gaugeMatter]
    exact isSelfAdjoint_sum _ fun l _ ↦ by
      rw [hbond]; exact isSelfAdjoint_unitaryBondTerm hstar hA _
  rw [vanishingNestedWeight]
  split_ifs with h
  · rw [lie_lie_splitTerm_eq_zero cls hτ hc hA bond hbond hsimple hmass hU a b c hab h,
      norm_zero]
  · exact norm_lie_lie_splitTerm_le_sharpNestedWeight cls hτ hc hstar hA bond hbond hsimple
      htri hmass hE hB hμ hlam a b c hab hac hr hs

end UnitaryBonds

/-! ### The count on a regular lattice -/

section Count

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype H] (grp : H → E) [DecidableEq E]
  [Fintype V] [Fintype P] [Fintype E] {q : ℕ} (cls : E → Fin q) (β ε M lam d : ℝ)

set_option quotPrecheck false in
/-- The weighted count of `TermsInteract` with the weights `vanishingNestedWeight`, written as a
sum over the first term. -/
local notation "𝒩" => ProductFormula.nestedCommutatorSumAt (splitGroup cls) (K.TermsInteract grp)
  (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
  (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp) β ε M lam d)

/-- **The triples starting with a plaquette, without the vanishing ones**: for a plaquette with
four links, each in `ρ` plaquette terms, the triples `[[B_p, E_e], E_{e'}]`, `[[B_p, E_e], h_e]`
and `[[B_p, E_e], B_{p'}]` with `e` on `p'` contribute `4 (16 β ε² + 4 β ε λ d_U + 2 ρ β² ε)`.
arXiv:1804.02082, lines 1159–1160. -/
theorem nestedCommutatorSumAt_inl_vanishing (hlinks : ∀ p, (K.plaquette p).2.links.card = 4)
    {ρ : ℕ} (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card = ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (p : P) :
    𝒩 (.inl p) = 4 * (16 * β * ε ^ 2 + 4 * β * ε * lam * d + 2 * ρ * β ^ 2 * ε) := by
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inl, lt_self_iff_false, termsInteract_inl_inl,
    false_and, filter_false, sum_empty, Sum.elim_inr, Order.lt_one_iff, termsInteract_inl_link,
    true_and, zero_add, Order.lt_two_iff, zero_le, termsInteract_inl_vertex, or_self, and_false,
    add_zero, lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true, termsInteract_inl_bond,
    Fin.ext_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_self, Nat.add_eq_zero_iff, subset_univ,
    filter_mem_eq_of_subset, termsInteract_link_inl, vanishingNestedWeight_inl_link_inl,
    sum_const, card_empty, termsInteract_link_link, vanishingNestedWeight_inl_link_link,
    nsmul_eq_mul, termsInteract_link_vertex, termsInteract_link_bond, hbl, mem_singleton,
    false_or, vanishingNestedWeight_inl_link_bond, termsInteract_vertex_inl, or_false,
    termsInteract_vertex_link, termsInteract_vertex_vertex, termsInteract_vertex_bond,
    termsInteract_bond_inl, termsInteract_bond_link, termsInteract_bond_vertex,
    termsInteract_bond_bond, disjoint_singleton_left, Decidable.not_not]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 4 * (4 * β * ε * ε) + 4 * β * ε * (lam * d) +
    ρ * (4 * β * ε * β) / 2) fun e he ↦ ?_]
  · rw [Finset.sum_const, hlinks, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.filter_congr (q := (· ∈ (K.plaquette p).2.links)) fun e' _ ↦
      or_iff_left_of_imp fun (h : e = e') ↦ h ▸ he, ← Finset.sum_filter, Finset.filter_filter,
      Finset.filter_congr (q := fun p' ↦ e ∈ (K.plaquette p').2.links) fun p' _ ↦
        and_iff_right_of_imp fun h ↦ Or.inr h]
    simp [hlinks, hdeg, Finset.filter_eq]

/-- **The triples of three bonds, without the vanishing ones**: for a bond of the class `k` and
`n = #{j | k < j}` later classes, the triples `[[h_l, h_{l'}], h_{l''}]` with `l''` at a far end
point contribute `2n (2n + 1) λ³ d_U`: the `2n` bonds `l'` meeting `l` in later classes, each
with `2n + 1` third bonds (`IsMatchingSplitting.card_far`). arXiv:1804.02082, lines 1171–1180. -/
theorem nestedCommutatorSumAt_bond_vanishing (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplitting (K.bondVertices grp) cls) (l : E) :
    𝒩 (.inr (.inr (.inr l))) =
      2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) *
        (2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) + 1) * lam ^ 3 * d := by
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inr, Sum.elim_inl, not_lt_zero,
    termsInteract_bond_inl, and_self, filter_false, termsInteract_inl_inl, false_or, false_and,
    sum_empty, Order.lt_one_iff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
    termsInteract_bond_link, hbl, mem_singleton, termsInteract_inl_link, add_zero,
    Order.lt_two_iff, Nat.reduceLeDiff, termsInteract_bond_vertex, termsInteract_inl_vertex,
    or_false, add_lt_add_iff_right, termsInteract_bond_bond, disjoint_singleton_left,
    Decidable.not_not, termsInteract_inl_bond, zero_add, Fin.ext_iff, Nat.right_eq_add,
    one_ne_zero, Nat.add_right_cancel_iff, termsInteract_link_inl, termsInteract_link_link,
    termsInteract_link_vertex, termsInteract_link_bond, termsInteract_vertex_inl, or_self,
    termsInteract_vertex_link, termsInteract_vertex_vertex, termsInteract_vertex_bond,
    vanishingNestedWeight_bond_bond_bond]
  simp only [← Fin.lt_def, ← Fin.ext_iff, hm.not_disjoint_or_eq_iff]
  set ends := K.bondVertices grp
  have key : ∀ (l' : E) (C : E → Prop) [DecidablePred C],
      ∑ c with C c ∧ (¬Disjoint (ends l) (ends c) ∨ ¬Disjoint (ends l') (ends c)),
        (if Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l) then 0
          else lam ^ 3 * d) =
      ((univ.filter fun c ↦ C c ∧
        ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))).card :
          ℝ) * (lam ^ 3 * d) := by
    intro l' C _
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_filter]
    congr 3
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, not_disjoint_or_of_not_disjoint_sdiff h.2⟩, h.2⟩⟩
  rw [Finset.sum_congr rfl (g := fun _ ↦ (2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) + 1) *
    (lam ^ 3 * d)) fun l' hl' ↦ ?_]
  · rw [Finset.sum_const, nsmul_eq_mul, hm.card_meet_lt]
    ring
  obtain ⟨hlt, hll'⟩ := (Finset.mem_filter.mp hl').2
  rw [key, key, ← hm.card_far hll' hlt]
  ring

/-- **The weighted count of the nonvanishing nested commutators on a regular lattice.** Let every
plaquette have four links, every link lie in `ρ` plaquette terms, the bonds be the links and
their classes be perfect matchings (`IsMatchingSplitting`, as for the `2d` classes of
arXiv:1804.02082, line 401). Then the count of `TermsInteract` with the weights
`vanishingNestedWeight` is
`#P (64 β ε² + 16 β ε λ d_U + 8 ρ β² ε) + #E (4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U)
+ #V q (2q M λ² d_U + M² λ d_U) + #V q (q - 1) ((2q - 1)/3 + 1/2) λ³ d_U`. On the periodic
hypercubic lattice (`#P = (d - 1) 𝒩_links`, `ρ = 4(d - 1)`, `#V = 𝒩_links/d`, `q = 2d`) the
coefficients of `β² ε` and `λ³` are those of `secondordertrott` (lines 579–586), obtained in
lines 1160 and 1171–1180. -/
theorem nestedCommutatorSum_vanishingNestedWeight_eq
    (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) {ρ : ℕ}
    (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card = ρ)
    (hbl : ∀ l, K.bondLinks grp l = {l}) (hm : IsMatchingSplitting (K.bondVertices grp) cls) :
    ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
        (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
        (vanishingNestedWeight (fun p ↦ (K.plaquette p).2.links) (K.bondVertices grp)
          β ε M lam d) =
      Fintype.card P * (64 * β * ε ^ 2 + 16 * β * ε * lam * d + 8 * ρ * β ^ 2 * ε) +
        Fintype.card E * (4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
          2 * ε ^ 2 * lam * d) +
        Fintype.card V * q * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) +
        Fintype.card V * (q * (q - 1) * ((2 * q - 1) / 3 + 1 / 2)) * lam ^ 3 * d := by
  have hlink : ∀ e, 𝒩 (.inr (.inl e)) = 4 * ε * M * lam * d +
      4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 + 2 * ε ^ 2 * lam * d := fun e ↦ by
    rw [ProductFormula.nestedCommutatorSumAt_congr _ _ _
      (vanishingNestedWeight_of_link_or_vertex _ _ β ε M lam d (Or.inl ⟨e, rfl⟩))]
    exact nestedCommutatorSumAt_link K grp cls β ε M lam d hbl hm e
  have hvertex : ∀ v, 𝒩 (.inr (.inr (.inl v))) =
      q * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) := fun v ↦ by
    rw [ProductFormula.nestedCommutatorSumAt_congr _ _ _
      (vanishingNestedWeight_of_link_or_vertex _ _ β ε M lam d (Or.inr ⟨v, rfl⟩))]
    exact nestedCommutatorSumAt_vertex K grp cls β ε M lam d hbl hm v
  rw [ProductFormula.nestedCommutatorSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [nestedCommutatorSumAt_inl_vanishing K grp cls β ε M lam d hlinks hdeg hbl, hlink,
    hvertex, nestedCommutatorSumAt_bond_vanishing K grp cls β ε M lam d hbl hm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set n : Fin q → ℝ := fun k ↦ ((univ.filter fun j ↦ k < j).card : ℝ)
  have h := hm.two_mul_sum fun k ↦ 2 * n k * (2 * n k + 1)
  have hk : ∑ k, 2 * n k * (2 * n k + 1) = 4 * ∑ k, n k ^ 2 + 2 * ∑ k, n k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hk, sum_card_lt_sq, sum_card_lt] at h
  have h' : ∑ l, 2 * n (cls l) * (2 * n (cls l) + 1) * lam ^ 3 * d =
      lam ^ 3 * d / 2 * (2 * ∑ l, 2 * n (cls l) * (2 * n (cls l) + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h', h]
  ring

end Count

end KogutSusskind

end GaugeSystem

end LGT
