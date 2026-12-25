/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Reduction.FermionElimination.AuxiliaryModes

/-!
# Elimination of fermionic matter: the order of the links in any dimension

Zohar and Cirac write the elimination of the fermions for two space dimensions and state that "it
can be generalized in a straightforward manner to other dimensions (including, in particular,
`1+1` and `3+1`, or any other dimension)" (arXiv:1805.05347, line 457). This file gives the sign
factors on the hypercubic torus `(ℤ_L)^d`, `L ≥ 2`, for every `d`, in particular for the cubic
lattice.

The order of the links at a vertex `x` is that of the source, first the outgoing links in the
order of the directions, then the incoming links in the same order,
`(x, 1), …, (x, d), (x - 1̂, 1), …, (x - d̂, d)`; for `d = 2` this is `h, v, h', v'`. Then:

* **Sign factors of the links** (`sgnfactors`): for the link in the direction `μ` from `x` to
  `y = x + μ̂` the links of `ξ` are the outgoing links at `x` in the directions `κ > μ`, all
  incoming links at `x`, and the incoming links at `y` in the directions `κ > μ`
  (`LGT.FermionElimination.hypercubicOrder_xiLinks`), `3d - 2μ` links for `μ = 1, …, d`: four and
  two in two dimensions, seven, five and three in three dimensions.
* **Plaquettes** (`HBtr`): for the plaquette in the directions `μ < ν` with links `a`, `b`, `c`, `d`
  as in Fig. 1b, the coefficient is `1` and `ξ_p = P_a P_b ∏_M P`, where `M` consists of the links
  between the two links of the plaquette in the order at each of its four corners
  (`LGT.FermionElimination.hypercubicPlaquetteM`). In two dimensions only the corner `x + ν̂`
  contributes, the links `e`, `f` of Fig. 2d. In general `ξ_p` has `2(d - 1) + 2(ν - μ)`
  operators `P`, so six for the plaquettes of neighbouring directions of the cubic lattice and
  eight for those in the directions `1`, `3`.

The formula for the plaquette holds for every lattice and every order of the links in which, at
each corner, the two links of the plaquette come in the order of the source
(`LGT.FermionElimination.LinkOrder.listCrossings_plaquette_of_gaps`,
`LGT.FermionElimination.LinkOrder.prod_xiLinks_plaquette_of_gaps`); other links may come between
them. The source, in two dimensions, has other links between them only at the upper left corner.

Source: Zohar and Cirac, arXiv:1805.05347, `Ulocdef` and `VVdef` (lines 222–236), `Urtrans` and
`sgnfactors` (lines 244–255), `HBtr` (lines 294–301), line 457, and appendix B, lines 584–615.
The formulas for `d ≥ 3` and periodic boundary conditions are an extension of the source.

* **Straight strings** (`mestr`): the string of `N < L` links in the direction `μ` has the
  coefficient `-i^N` of the source, and `ξ_𝓜` has the operators `P` of the outgoing links after `μ`
  and the incoming links up to `μ` at the vertices `0, …, N - 1`, and of the incoming links after
  `μ` at both ends (`LGT.FermionElimination.hypercubicMesonXi`).

## Main definitions

* `LGT.FermionElimination.hypercubicOrder` — the order of the links at every vertex.
* `LGT.FermionElimination.hypercubicXi`, `LGT.FermionElimination.hypercubicPlaquetteXi` — the
  links of the sign factors of a link and of a plaquette.

## Main results

* `LGT.FermionElimination.hypercubicOrder_xiLinks` — `sgnfactors` in every dimension.
* `LGT.FermionElimination.hypercubicOrder_pathCoeff_plaquette`,
  `LGT.FermionElimination.Setup.pathXi_hypercubicPlaquette` — `HBtr` in every dimension, for both
  orientations of a plaquette.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionElimination

/-! ### Plaquettes for an order with other links between those of the plaquette -/

namespace LinkOrder

section Plaquette

variable {V E : Type*} {Λ : Lattice V E} (O : LinkOrder Λ) [DecidableEq E]
  {a b c d : E} {x₀ x₁ x₂ x₃ : V}
  (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
  (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
  {B₀ M₀ T₀ B₁ M₁ T₁ B₂ M₂ T₂ B₃ M₃ T₃ : List E}
  (h₀ : O.links x₀ = B₀ ++ a :: (M₀ ++ d :: T₀)) (h₁ : O.links x₁ = B₁ ++ b :: (M₁ ++ a :: T₁))
  (h₂ : O.links x₂ = B₂ ++ c :: (M₂ ++ b :: T₂)) (h₃ : O.links x₃ = B₃ ++ c :: (M₃ ++ d :: T₃))

include ha hb hc hd h₀ h₁ h₂ h₃

/-- The links of the sign factors of the four links of a plaquette, read off the orders at its
corners. Source: arXiv:1805.05347, `sgnfactors` (lines 250–253) and lines 584–615. -/
theorem plaquette_xiLinks_of_gaps :
    O.xiLinks a = M₀ ++ d :: T₀ ++ T₁ ∧ O.xiLinks b = M₁ ++ a :: T₁ ++ T₂ ∧
      O.xiLinks c = M₃ ++ d :: T₃ ++ (M₂ ++ b :: T₂) ∧ O.xiLinks d = T₀ ++ T₃ := by
  have h₀' : O.links x₀ = (B₀ ++ a :: M₀) ++ d :: T₀ := by simp [h₀]
  have h₁' : O.links x₁ = (B₁ ++ b :: M₁) ++ a :: T₁ := by simp [h₁]
  have h₂' : O.links x₂ = (B₂ ++ c :: M₂) ++ b :: T₂ := by simp [h₂]
  have h₃' : O.links x₃ = (B₃ ++ c :: M₃) ++ d :: T₃ := by simp [h₃]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xiLinks, ha.1, ha.2, O.after_eq h₀, O.after_eq h₁']
  · rw [xiLinks, hb.1, hb.2, O.after_eq h₁, O.after_eq h₂']
  · rw [xiLinks, hc.1, hc.2, O.after_eq h₃, O.after_eq h₂]
  · rw [xiLinks, hd.1, hd.2, O.after_eq h₀', O.after_eq h₃']

/-- The four links of a plaquette with `x₀ ≠ x₂` and `x₁ ≠ x₃` among the links after them. -/
theorem count_plaquette_of_gaps (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) :
    (∀ l ∈ [M₀, T₀, M₃, T₃, M₂, T₂, M₁, T₁], l.count a = 0) ∧
    (∀ l ∈ [M₀, T₀, M₃, T₃, M₂, T₂, M₁, T₁], l.count b = 0) ∧
    (∀ l ∈ [M₀, T₀, M₃, T₃, M₂, T₂, M₁, T₁], l.count c = 0) ∧
    (∀ l ∈ [M₀, T₀, M₃, T₃, M₂, T₂, M₁, T₁], l.count d = 0) ∧
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ b ≠ c ∧ c ≠ a ∧ c ≠ d := by
  have h₀₁ : x₀ ≠ x₁ := ha.1 ▸ ha.2 ▸ O.src_ne_dst a
  have h₁₂ : x₁ ≠ x₂ := hb.1 ▸ hb.2 ▸ O.src_ne_dst b
  have h₃₂ : x₃ ≠ x₂ := hc.1 ▸ hc.2 ▸ O.src_ne_dst c
  have h₀₃ : x₀ ≠ x₃ := hd.1 ▸ hd.2 ▸ O.src_ne_dst d
  have a₂ : a ∉ O.links x₂ := O.notMem_links (by rw [ha.1]; exact h₀₂.symm)
    (by rw [ha.2]; exact h₁₂.symm)
  have a₃ : a ∉ O.links x₃ := O.notMem_links (by rw [ha.1]; exact h₀₃.symm)
    (by rw [ha.2]; exact h₁₃.symm)
  have b₀ : b ∉ O.links x₀ := O.notMem_links (by rw [hb.1]; exact h₀₁)
    (by rw [hb.2]; exact h₀₂)
  have b₃ : b ∉ O.links x₃ := O.notMem_links (by rw [hb.1]; exact h₁₃.symm)
    (by rw [hb.2]; exact h₃₂)
  have c₀ : c ∉ O.links x₀ := O.notMem_links (by rw [hc.1]; exact h₀₃) (by rw [hc.2]; exact h₀₂)
  have c₁ : c ∉ O.links x₁ := O.notMem_links (by rw [hc.1]; exact h₁₃) (by rw [hc.2]; exact h₁₂)
  have d₁ : d ∉ O.links x₁ := O.notMem_links (by rw [hd.1]; exact h₀₁.symm)
    (by rw [hd.2]; exact h₁₃)
  have d₂ : d ∉ O.links x₂ := O.notMem_links (by rw [hd.1]; exact h₀₂.symm)
    (by rw [hd.2]; exact h₃₂.symm)
  have n₀ := O.nodup_links x₀
  have n₁ := O.nodup_links x₁
  have n₂ := O.nodup_links x₂
  have n₃ := O.nodup_links x₃
  rw [h₀] at b₀ c₀ n₀
  rw [h₁] at c₁ d₁ n₁
  rw [h₂] at a₂ d₂ n₂
  rw [h₃] at a₃ b₃ n₃
  simp only [List.mem_append, List.mem_cons, not_or] at a₂ a₃ b₀ b₃ c₀ c₁ d₁ d₂
  have key {B M T : List E} {e f : E} (h : (B ++ e :: (M ++ f :: T)).Nodup) :
      e ∉ M ∧ e ∉ T ∧ f ∉ M ∧ f ∉ T := by
    have h' := h.of_append_right
    rw [List.nodup_cons, List.nodup_append, List.nodup_cons] at h'
    obtain ⟨he, -, ⟨hf, -⟩, hMf⟩ := h'
    simp only [List.mem_append, List.mem_cons, not_or] at he
    exact ⟨he.1, he.2.2, fun hm ↦ hMf f hm f (List.mem_cons_self ..) rfl, hf⟩
  obtain ⟨p₁, p₂, p₃, p₄⟩ := key n₀
  obtain ⟨q₁, q₂, q₃, q₄⟩ := key n₁
  obtain ⟨r₁, r₂, r₃, r₄⟩ := key n₂
  obtain ⟨s₁, s₂, s₃, s₄⟩ := key n₃
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.count_eq_zero]
  tauto

/-- **The sign factors along a plaquette cross the earlier links twice**, in both orientations.
Source: arXiv:1805.05347, lines 584–615. -/
theorem listCrossings_plaquette_of_gaps (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) :
    listCrossings O.xiLinks [a, b, c, d] = 2 ∧ listCrossings O.xiLinks [d, c, b, a] = 2 := by
  obtain ⟨xa, xb, xc, xd⟩ := O.plaquette_xiLinks_of_gaps ha hb hc hd h₀ h₁ h₂ h₃
  obtain ⟨ca, cb, cc, cd, hab, had, hbd, hbc, hca, hcd⟩ :=
    O.count_plaquette_of_gaps ha hb hc hd h₀ h₁ h₂ h₃ h₀₂ h₁₃
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    at ca cb cc cd
  constructor <;>
    simp [listCrossings, xa, xb, xc, xd, ca, cb, cc, cd, had, hbd, hab.symm, had.symm, hbd.symm,
      hca.symm, hcd.symm]

/-- **The sign factor of a plaquette** is `ξ_p = P_a P_b ∏_M P`, with `M` the links between the
two links of the plaquette in the order at each of its corners, for both orientations. Source:
arXiv:1805.05347, `HBtr`, lines 294–301, and lines 584–615. -/
theorem prod_xiLinks_plaquette_of_gaps {S : Type*} [Ring S] {P : E → S} (hP : IsParityFamily P) :
    (([a, b, c, d].flatMap O.xiLinks).map P).prod =
        ((a :: b :: (M₀ ++ M₁ ++ M₂ ++ M₃)).map P).prod ∧
      (([d, c, b, a].flatMap O.xiLinks).map P).prod =
        ((a :: b :: (M₀ ++ M₁ ++ M₂ ++ M₃)).map P).prod := by
  obtain ⟨xa, xb, xc, xd⟩ := O.plaquette_xiLinks_of_gaps ha hb hc hd h₀ h₁ h₂ h₃
  constructor <;>
  · refine hP.prod_map_eq_of_perm (D := d :: (T₀ ++ T₁ ++ T₂ ++ T₃)) ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, xa, xb, xc, xd]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    abel

end Plaquette

end LinkOrder

/-! ### The directions of a link -/

section Directions

variable {d : ℕ}

/-- The directions before `μ`, in order. -/
def dirsBefore (μ : Fin d) : List (Fin d) :=
  (List.finRange d).filter (· < μ)

/-- The directions after `μ`, in order. -/
def dirsAfter (μ : Fin d) : List (Fin d) :=
  (List.finRange d).filter (μ < ·)

/-- The directions between `μ` and `ν`, in order. -/
def dirsBetween (μ ν : Fin d) : List (Fin d) :=
  (dirsAfter μ).filter (· < ν)

/-- An increasing list is cut at each of its entries. -/
theorem eq_filter_append_cons_filter {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· < ·) → ∀ {a : α}, a ∈ l →
      l = l.filter (· < a) ++ a :: l.filter (a < ·)
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: l, hl, a, h => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 h with rfl | h
    · have h₁ : l.filter (· < a) = [] := List.filter_eq_nil_iff.2 fun y hy ↦ by
        simpa using (hl.1 y hy).le
      have h₂ : l.filter (a < ·) = l := List.filter_eq_self.2 fun y hy ↦ by simpa using hl.1 y hy
      simp [h₁, h₂]
    · have hx := hl.1 a h
      rw [List.filter_cons_of_pos (by simpa using hx),
        List.filter_cons_of_neg (by simpa using hx.le), List.cons_append,
        ← eq_filter_append_cons_filter hl.2 h]

theorem finRange_eq_dirs (μ : Fin d) :
    List.finRange d = dirsBefore μ ++ μ :: dirsAfter μ :=
  eq_filter_append_cons_filter (List.pairwise_lt_finRange d) (List.mem_finRange μ)

theorem dirsAfter_eq {μ ν : Fin d} (h : μ < ν) :
    dirsAfter μ = dirsBetween μ ν ++ ν :: dirsAfter ν := by
  have hs : (dirsAfter μ).Pairwise (· < ·) := (List.pairwise_lt_finRange d).filter _
  have e := eq_filter_append_cons_filter hs (a := ν) (by simp [dirsAfter, h])
  have e' : (dirsAfter μ).filter (ν < ·) = dirsAfter ν := by
    rw [dirsAfter, List.filter_filter, dirsAfter]
    refine List.filter_congr fun κ _ ↦ ?_
    by_cases hκ : ν < κ
    · simp [hκ, h.trans hκ]
    · simp [hκ]
  rwa [e'] at e

theorem length_dirsAfter (μ : Fin d) : (dirsAfter μ).length = d - 1 - μ := by
  rw [← Fin.card_Ioi, ← Finset.filter_lt_eq_Ioi]
  rfl

theorem length_dirsBefore (μ : Fin d) : (dirsBefore μ).length = μ := by
  have h := congrArg List.length (finRange_eq_dirs μ)
  rw [List.length_finRange, List.length_append, List.length_cons, length_dirsAfter] at h
  have := μ.isLt
  omega

theorem length_dirsBetween {μ ν : Fin d} (h : μ < ν) :
    (dirsBetween μ ν).length = ν - μ - 1 := by
  have h' := congrArg List.length (dirsAfter_eq h)
  rw [List.length_append, List.length_cons, length_dirsAfter, length_dirsAfter] at h'
  have := ν.isLt
  have : (μ : ℕ) < ν := h
  omega

theorem finRange_eq_dirs_dirs {μ ν : Fin d} (h : μ < ν) :
    List.finRange d = dirsBefore μ ++ μ :: (dirsBetween μ ν ++ ν :: dirsAfter ν) := by
  rw [← dirsAfter_eq h]
  exact finRange_eq_dirs μ

end Directions

/-! ### The order on the hypercubic torus -/

variable {L d : ℕ}

/-- The outgoing links at `x` in the directions `l`. -/
def outLinks (x : Fin d → ZMod L) (l : List (Fin d)) : List ((Fin d → ZMod L) × Fin d) :=
  l.map fun κ ↦ (x, κ)

/-- The incoming links at `x` in the directions `l`. -/
def inLinks (x : Fin d → ZMod L) (l : List (Fin d)) : List ((Fin d → ZMod L) × Fin d) :=
  l.map fun κ ↦ (x - Pi.single κ 1, κ)

/-- **The order of the links at every vertex of the hypercubic torus**: the outgoing links in the
order of the directions, then the incoming links; for `d = 2` the order `h, v, h', v'` of
arXiv:1805.05347, `Ulocdef` and `VVdef` (lines 222–236), Fig. 2a. -/
def hypercubicOrder (L d : ℕ) [Fact (1 < L)] : LinkOrder (hypercubicTorus L d) where
  links x := outLinks x (List.finRange d) ++ inLinks x (List.finRange d)
  mem_links_iff := by
    rintro x ⟨y, κ⟩
    simp only [outLinks, inLinks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      Prod.mk.injEq]
    refine or_congr ⟨fun ⟨_, h, _⟩ ↦ h.symm, fun h ↦ ⟨κ, h.symm, rfl⟩⟩
      ⟨?_, fun h ↦ ⟨κ, sub_eq_iff_eq_add.2 h.symm, rfl⟩⟩
    rintro ⟨κ, h, rfl⟩
    exact (sub_eq_iff_eq_add.1 h).symm
  nodup_links x := by
    have hs := single_one_ne_zero (L := L) (d := d)
    refine List.Nodup.append ((List.nodup_finRange d).map fun κ κ' h ↦ congrArg Prod.snd h)
      ((List.nodup_finRange d).map fun κ κ' h ↦ congrArg Prod.snd h) ?_
    intro e h h'
    obtain ⟨κ, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨κ', -, h'⟩ := List.mem_map.1 h'
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h'
    exact hs _ (sub_eq_self.1 h₁)
  src_ne_dst := hypercubic_src_ne_dst

theorem hypercubicOrder_links [Fact (1 < L)] (x : Fin d → ZMod L) :
    (hypercubicOrder L d).links x = outLinks x (List.finRange d) ++ inLinks x (List.finRange d) :=
  rfl

@[simp] theorem length_outLinks (x : Fin d → ZMod L) (l : List (Fin d)) :
    (outLinks x l).length = l.length :=
  List.length_map ..

@[simp] theorem length_inLinks (x : Fin d → ZMod L) (l : List (Fin d)) :
    (inLinks x l).length = l.length :=
  List.length_map ..

@[simp] theorem outLinks_append (x : Fin d → ZMod L) (l l' : List (Fin d)) :
    outLinks x (l ++ l') = outLinks x l ++ outLinks x l' :=
  List.map_append

@[simp] theorem inLinks_append (x : Fin d → ZMod L) (l l' : List (Fin d)) :
    inLinks x (l ++ l') = inLinks x l ++ inLinks x l' :=
  List.map_append

@[simp] theorem outLinks_cons (x : Fin d → ZMod L) (κ : Fin d) (l : List (Fin d)) :
    outLinks x (κ :: l) = (x, κ) :: outLinks x l :=
  rfl

@[simp] theorem inLinks_cons (x : Fin d → ZMod L) (κ : Fin d) (l : List (Fin d)) :
    inLinks x (κ :: l) = (x - Pi.single κ 1, κ) :: inLinks x l :=
  rfl

/-- **The links of the sign factor of a link** `(x, μ)`: the outgoing links at `x` in the
directions after `μ`, the incoming links at `x`, and the incoming links at `x + μ̂` in the
directions after `μ`. For `d = 2` these are the upper, left and lower links at `x` and the lower
link at `x + 1̂` for `μ = 1`, and the left and lower links at `x` for `μ = 2`. Source:
arXiv:1805.05347, `sgnfactors`, lines 250–253, for `d = 2`. -/
def hypercubicXi (e : (Fin d → ZMod L) × Fin d) : List ((Fin d → ZMod L) × Fin d) :=
  outLinks e.1 (dirsAfter e.2) ++ inLinks e.1 (List.finRange d) ++
    inLinks (e.1 + Pi.single e.2 1) (dirsAfter e.2)

/-- **The number of operators `P` in the sign factor of a link** in the direction
`μ ∈ {0, …, d - 1}`: `3d - 2 - 2μ`, so four and two for `d = 2` and seven, five and three for
`d = 3`. -/
theorem length_hypercubicXi (e : (Fin d → ZMod L) × Fin d) :
    (hypercubicXi e).length + 2 * e.2 = 3 * d - 2 := by
  have := e.2.isLt
  simp only [hypercubicXi, List.length_append, length_outLinks, length_inLinks, length_dirsAfter,
    List.length_finRange]
  omega

/-- **`sgnfactors` in every dimension.** Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`,
lines 244–255, for `d = 2`, and line 457. -/
theorem hypercubicOrder_xiLinks [Fact (1 < L)] (e : (Fin d → ZMod L) × Fin d) :
    (hypercubicOrder L d).xiLinks e = hypercubicXi e := by
  obtain ⟨x, μ⟩ := e
  have hx : (hypercubicOrder L d).links x = outLinks x (dirsBefore μ) ++
      (x, μ) :: (outLinks x (dirsAfter μ) ++ inLinks x (List.finRange d)) := by
    conv_lhs => rw [hypercubicOrder_links, finRange_eq_dirs μ]
    conv_rhs => rw [finRange_eq_dirs μ]
    simp
  have hy : (hypercubicOrder L d).links (x + Pi.single μ 1) =
      (outLinks (x + Pi.single μ 1) (List.finRange d) ++
        inLinks (x + Pi.single μ 1) (dirsBefore μ)) ++
        (x, μ) :: inLinks (x + Pi.single μ 1) (dirsAfter μ) := by
    conv_lhs => rw [hypercubicOrder_links, finRange_eq_dirs μ]
    conv_rhs => rw [finRange_eq_dirs μ]
    simp
  rw [LinkOrder.xiLinks, (hypercubicOrder L d).after_eq hx, (hypercubicOrder L d).after_eq hy]
  rfl

/-! ### The plaquettes -/

/-- **The links between the two links of a plaquette at its corners**, for the plaquette at `x`
in the directions `μ < ν`: at `x` the outgoing links in the directions between `μ` and `ν`; at
`x + μ̂` the outgoing links after `ν` and the incoming ones before `μ`; at `x + μ̂ + ν̂` the
incoming links between `μ` and `ν`; at `x + ν̂` the outgoing links after `μ` and the incoming ones
before `ν`. For `d = 2` only the last corner contributes, with the links `e`, `f` of
arXiv:1805.05347, Fig. 2d. -/
def hypercubicPlaquetteM (x : Fin d → ZMod L) (μ ν : Fin d) : List ((Fin d → ZMod L) × Fin d) :=
  outLinks x (dirsBetween μ ν) ++
    (outLinks (x + Pi.single μ 1) (dirsAfter ν) ++ inLinks (x + Pi.single μ 1) (dirsBefore μ)) ++
    inLinks (x + Pi.single μ 1 + Pi.single ν 1) (dirsBetween μ ν) ++
    (outLinks (x + Pi.single ν 1) (dirsAfter μ) ++ inLinks (x + Pi.single ν 1) (dirsBefore ν))

/-- **The links of the sign factor `ξ_p = P_a P_b ∏_M P` of a plaquette** in the directions
`μ < ν`, with `a = (x, μ)` and `b = (x + μ̂, ν)`. Source: arXiv:1805.05347, `HBtr`,
lines 294–301, and Fig. 2d, for `d = 2`. -/
def hypercubicPlaquetteXi (x : Fin d → ZMod L) (μ ν : Fin d) :
    List ((Fin d → ZMod L) × Fin d) :=
  (x, μ) :: (x + Pi.single μ 1, ν) :: hypercubicPlaquetteM x μ ν

/-- **The number of operators `P` in the sign factor of a plaquette** in the directions `μ < ν`:
`2(d - 1) + 2(ν - μ)`, so four for `d = 2`, and six or eight for `d = 3`. -/
theorem length_hypercubicPlaquetteXi (x : Fin d → ZMod L) {μ ν : Fin d} (h : μ < ν) :
    (hypercubicPlaquetteXi x μ ν).length = 2 * (d - 1) + 2 * (ν - μ : ℕ) := by
  have := ν.isLt
  have : (μ : ℕ) < ν := h
  simp only [hypercubicPlaquetteXi, hypercubicPlaquetteM, List.length_cons, List.length_append,
    length_outLinks, length_inLinks, length_dirsAfter, length_dirsBefore, length_dirsBetween h]
  omega

theorem linkList_hypercubicPlaquette (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x μ ν).linkList =
      [(x, μ), (x + Pi.single μ 1, ν), (x + Pi.single ν 1, μ), (x, ν)] := by
  simp [Lattice.Path.linkList, hypercubicPlaquette]

section Order

variable [Fact (1 < L)] (x : Fin d → ZMod L) {μ ν : Fin d} (h : μ < ν)

include h

/-- The orders of the links at the four corners of a plaquette. -/
theorem hypercubicOrder_links_plaquette :
    (∃ B T, (hypercubicOrder L d).links x =
        B ++ (x, μ) :: (outLinks x (dirsBetween μ ν) ++ (x, ν) :: T)) ∧
      (∃ B T, (hypercubicOrder L d).links (x + Pi.single μ 1) =
        B ++ (x + Pi.single μ 1, ν) :: ((outLinks (x + Pi.single μ 1) (dirsAfter ν) ++
          inLinks (x + Pi.single μ 1) (dirsBefore μ)) ++ (x, μ) :: T)) ∧
      (∃ B T, (hypercubicOrder L d).links (x + Pi.single μ 1 + Pi.single ν 1) =
        B ++ (x + Pi.single ν 1, μ) ::
          (inLinks (x + Pi.single μ 1 + Pi.single ν 1) (dirsBetween μ ν) ++
            (x + Pi.single μ 1, ν) :: T)) ∧
      ∃ B T, (hypercubicOrder L d).links (x + Pi.single ν 1) =
        B ++ (x + Pi.single ν 1, μ) :: ((outLinks (x + Pi.single ν 1) (dirsAfter μ) ++
          inLinks (x + Pi.single ν 1) (dirsBefore ν)) ++ (x, ν) :: T) := by
  refine ⟨⟨outLinks x (dirsBefore μ), outLinks x (dirsAfter ν) ++ inLinks x (List.finRange d), ?_⟩,
    ⟨outLinks (x + Pi.single μ 1) (dirsBefore ν), inLinks (x + Pi.single μ 1) (dirsAfter μ), ?_⟩,
    ⟨outLinks (x + Pi.single μ 1 + Pi.single ν 1) (List.finRange d) ++
        inLinks (x + Pi.single μ 1 + Pi.single ν 1) (dirsBefore μ),
      inLinks (x + Pi.single μ 1 + Pi.single ν 1) (dirsAfter ν), ?_⟩,
    ⟨outLinks (x + Pi.single ν 1) (dirsBefore μ), inLinks (x + Pi.single ν 1) (dirsAfter ν), ?_⟩⟩
  · rw [hypercubicOrder_links]
    nth_rw 1 [finRange_eq_dirs_dirs h]
    simp
  · rw [hypercubicOrder_links]
    nth_rw 1 [finRange_eq_dirs ν]
    rw [finRange_eq_dirs μ]
    simp
  · rw [hypercubicOrder_links]
    nth_rw 2 [finRange_eq_dirs_dirs h]
    have e : x + Pi.single μ 1 + Pi.single ν 1 - Pi.single μ 1 = x + Pi.single ν 1 := by abel
    simp [e]
  · rw [hypercubicOrder_links]
    nth_rw 1 [finRange_eq_dirs μ]
    rw [finRange_eq_dirs ν]
    simp

omit h in
theorem hypercubicPlaquette_corners_ne (hne : μ ≠ ν) :
    x ≠ x + Pi.single μ 1 + Pi.single ν 1 ∧ x + Pi.single μ 1 ≠ x + Pi.single ν 1 := by
  constructor
  · intro e
    have := congrFun e μ
    simp [hne] at this
  · intro e
    have := congrFun e μ
    simp [hne] at this

/-- The links of a plaquette are not between its links in the orders at its corners, and its
first two links are different. -/
theorem hypercubicPlaquetteM_notMem :
    (x, μ) ≠ (x + Pi.single μ 1, ν) ∧ (x, μ) ∉ hypercubicPlaquetteM x μ ν ∧
      (x + Pi.single μ 1, ν) ∉ hypercubicPlaquetteM x μ ν ∧
      (x + Pi.single ν 1, μ) ∉ hypercubicPlaquetteM x μ ν ∧
      (x, ν) ∉ hypercubicPlaquetteM x μ ν := by
  obtain ⟨⟨_, _, h₀⟩, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩⟩ := hypercubicOrder_links_plaquette x h
  obtain ⟨h₀₂, h₁₃⟩ := hypercubicPlaquette_corners_ne x h.ne
  obtain ⟨ca, cb, cc, cd, hab, -⟩ :=
    (hypercubicOrder L d).count_plaquette_of_gaps (a := (x, μ))
      (b := (x + Pi.single μ 1, ν)) (c := (x + Pi.single ν 1, μ)) (d := (x, ν))
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, add_right_comm _ _ _⟩ ⟨rfl, rfl⟩ h₀ h₁ h₂ h₃ h₀₂ h₁₃
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.count_eq_zero] at ca cb cc cd
  simp only [hypercubicPlaquetteM, List.mem_append (s := _ ++ _ ++ _), not_or]
  refine ⟨hab, ?_⟩
  simp only [List.mem_append, not_or] at ca cb cc cd ⊢
  tauto

/-- The sign factors along a plaquette cross the earlier links twice, in both orientations. -/
theorem listCrossings_hypercubicPlaquette :
    listCrossings (hypercubicOrder L d).xiLinks (hypercubicPlaquette x μ ν).linkList = 2 ∧
      listCrossings (hypercubicOrder L d).xiLinks (hypercubicPlaquette x ν μ).linkList = 2 := by
  obtain ⟨⟨_, _, h₀⟩, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩⟩ := hypercubicOrder_links_plaquette x h
  obtain ⟨h₀₂, h₁₃⟩ := hypercubicPlaquette_corners_ne x h.ne
  rw [linkList_hypercubicPlaquette, linkList_hypercubicPlaquette]
  exact (hypercubicOrder L d).listCrossings_plaquette_of_gaps (a := (x, μ))
    (b := (x + Pi.single μ 1, ν)) (c := (x + Pi.single ν 1, μ)) (d := (x, ν))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, add_right_comm _ _ _⟩ ⟨rfl, rfl⟩ h₀ h₁ h₂ h₃ h₀₂ h₁₃

/-- The operators `P` along a plaquette multiply to `P_a P_b ∏_M P`, in both orientations. -/
theorem prod_xiLinks_hypercubicPlaquette {S : Type*} [Ring S]
    {P : (Fin d → ZMod L) × Fin d → S} (hP : IsParityFamily P) :
    (((hypercubicPlaquette x μ ν).linkList.flatMap (hypercubicOrder L d).xiLinks).map P).prod =
        ((hypercubicPlaquetteXi x μ ν).map P).prod ∧
      (((hypercubicPlaquette x ν μ).linkList.flatMap (hypercubicOrder L d).xiLinks).map P).prod =
        ((hypercubicPlaquetteXi x μ ν).map P).prod := by
  obtain ⟨⟨_, _, h₀⟩, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩⟩ := hypercubicOrder_links_plaquette x h
  rw [linkList_hypercubicPlaquette, linkList_hypercubicPlaquette]
  exact (hypercubicOrder L d).prod_xiLinks_plaquette_of_gaps (a := (x, μ))
    (b := (x + Pi.single μ 1, ν)) (c := (x + Pi.single ν 1, μ)) (d := (x, ν))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, add_right_comm _ _ _⟩ ⟨rfl, rfl⟩ h₀ h₁ h₂ h₃ hP

end Order

/-- **The coefficient of a plaquette is `1`** in every plane of directions and for both
orientations. Source: arXiv:1805.05347, `HBtr` (lines 294–301), for `d = 2`, and line 457. -/
theorem hypercubicOrder_pathCoeff_plaquette [Fact (1 < L)] (x : Fin d → ZMod L) {μ ν : Fin d}
    (h : μ ≠ ν) : (hypercubicOrder L d).pathCoeff (hypercubicPlaquette x μ ν) = 1 := by
  have hk : listCrossings (hypercubicOrder L d).xiLinks
      (hypercubicPlaquette x μ ν).linkList = 2 := by
    rcases h.lt_or_gt with h | h
    exacts [(listCrossings_hypercubicPlaquette x h).1, (listCrossings_hypercubicPlaquette x h).2]
  have hl : (hypercubicPlaquette x μ ν).length = 4 := by
    rw [← Lattice.Path.length_linkList, linkList_hypercubicPlaquette]
    rfl
  have hr : (hypercubicPlaquette x μ ν).backwardCount = 2 := by
    simp [Lattice.Path.backwardCount, hypercubicPlaquette]
  rw [LinkOrder.pathCoeff, hk, hl, hr, neg_pow Complex.I, Complex.I_pow_four]
  norm_num

namespace Setup

variable [Fact (1 < L)] {R : Type*} [Ring R] (S : Setup (hypercubicOrder L d) R)

/-- **The sign factor of a plaquette** in the directions `μ ≠ ν` is `ξ_p = P_a P_b ∏_M P` for the
plaquette with its directions in increasing order; the two orientations have the same sign
factor. Source: arXiv:1805.05347, `HBtr` (lines 294–301), for `d = 2`, and line 457. -/
theorem pathXi_hypercubicPlaquette (x : Fin d → ZMod L) {μ ν : Fin d} (h : μ ≠ ν) :
    S.pathXi (hypercubicPlaquette x μ ν) =
      ((hypercubicPlaquetteXi x (min μ ν) (max μ ν)).map S.P).prod := by
  rcases h.lt_or_gt with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact (prod_xiLinks_hypercubicPlaquette x h S.parity).1
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact (prod_xiLinks_hypercubicPlaquette x h S.parity).2

end Setup

/-! ### Straight strings -/

section Line

variable (x : Fin d → ZMod L) (μ : Fin d)

/-- The vertices `x + j μ̂` of a straight string. -/
def lineVertex (j : ℕ) : Fin d → ZMod L :=
  x + Pi.single μ (j : ZMod L)

theorem lineVertex_zero : lineVertex x μ 0 = x := by
  simp [lineVertex]

theorem lineVertex_succ (j : ℕ) : lineVertex x μ (j + 1) = lineVertex x μ j + Pi.single μ 1 := by
  rw [lineVertex, lineVertex, Nat.cast_succ, Pi.single_add, add_assoc]

theorem lineVertex_injOn {i j : ℕ} (hi : i < L) (hj : j < L)
    (h : lineVertex x μ i = lineVertex x μ j) : i = j := by
  have h' : (i : ZMod L) = j := by simpa [lineVertex] using h
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

/-- **The links of the sign factor `ξ_𝓜` of a straight string** of `N` links in the direction
`μ`: the outgoing links in the directions after `μ` and the incoming links in the directions up to
`μ` at the vertices `0, …, N - 1` of the string, and the incoming links in the directions after
`μ` at its two ends. For `d = 2` and `μ = 1` these are the links circled in Fig. 2e of
arXiv:1805.05347. -/
def hypercubicMesonXi (N : ℕ) : List ((Fin d → ZMod L) × Fin d) :=
  ((List.range N).flatMap fun j ↦ outLinks (lineVertex x μ j) (dirsAfter μ) ++
      inLinks (lineVertex x μ j) (dirsBefore μ ++ [μ])) ++
    (inLinks (lineVertex x μ 0) (dirsAfter μ) ++ inLinks (lineVertex x μ N) (dirsAfter μ))

/-- **The sign factors along a straight string multiply to `ξ_𝓜`**: the operators `P` of the
incoming links after `μ` occur twice at the inner vertices. Source: arXiv:1805.05347, `mestr`
(lines 310–315) and Fig. 2e, for `d = 2`. -/
theorem prod_hypercubicXi_line {S : Type*} [Ring S] {P : (Fin d → ZMod L) × Fin d → S}
    (hP : IsParityFamily P) (N : ℕ) :
    (((List.range N).flatMap fun j ↦ hypercubicXi (lineVertex x μ j, μ)).map P).prod =
      ((hypercubicMesonXi x μ N).map P).prod := by
  induction N with
  | zero => simpa [hypercubicMesonXi] using (hP.prod_map_mul_self _).symm
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.prod_append, ih, ← List.prod_append, ← List.map_append]
    refine hP.prod_map_eq_of_perm (D := inLinks (lineVertex x μ N) (dirsAfter μ)) ?_
    rw [hypercubicMesonXi, hypercubicMesonXi, hypercubicXi, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, finRange_eq_dirs μ, ← lineVertex_succ,
      show dirsBefore μ ++ μ :: dirsAfter μ = (dirsBefore μ ++ [μ]) ++ dirsAfter μ by simp,
      inLinks_append _ (dirsBefore μ ++ [μ])]
    generalize inLinks (lineVertex x μ N) (dirsBefore μ ++ [μ]) = A
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel

/-- **`mestr` in every dimension.** For the straight string of `1 ≤ N < L` links in the direction
`μ` from `x` to `y = x + N μ̂`, `Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N ξ_𝓜 η_x† U_1 ⋯ U_N η_y Ω`. Source:
arXiv:1805.05347, `mes0` and `mestr`, lines 303–316, Fig. 2e, for the horizontal string of the
square lattice, and line 457. -/
theorem Setup.globalConj_hypercubicMeson [NeZero L] [Fact (1 < L)] {R : Type*} [Ring R]
    [Algebra ℂ R] (S : Setup (hypercubicOrder L d) R) {k : Type*} [Fintype k] [DecidableEq k]
    {N : ℕ} (hN : N ≠ 0) (hNL : N < L) {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j ↦ U (lineVertex x μ j, μ)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N)) • (((hypercubicMesonXi x μ N).map S.P).prod *
        ((fun i ↦ ψd i * S.c x) ⬝ᵥ
          (((List.range N).map fun j ↦ U (lineVertex x μ j, μ)).prod *ᵥ
            fun i ↦ S.c (lineVertex x μ N) * ψ i)) * Ω) := by
  have h := S.globalConj_string_of_order hN (v := lineVertex x μ)
    (ℓ := fun j ↦ (lineVertex x μ j, μ)) (fun j _ ↦ ⟨rfl, (lineVertex_succ x μ j).symm⟩)
    (fun i hi j hj ↦ lineVertex_injOn x μ (by omega) (by omega)) (fun j _ ↦ ?_)
    (fun j _ ↦ hU (lineVertex x μ j, μ)) hψ hΩ
  · rw [h, lineVertex_zero]
    simp only [hypercubicOrder_xiLinks, prod_hypercubicXi_line x μ S.parity]
  · refine ⟨outLinks (lineVertex x μ (j + 1)) (dirsBefore μ),
      outLinks (lineVertex x μ (j + 1)) (dirsAfter μ) ++
        inLinks (lineVertex x μ (j + 1)) (dirsBefore μ),
      inLinks (lineVertex x μ (j + 1)) (dirsAfter μ), ?_⟩
    rw [hypercubicOrder_links, finRange_eq_dirs μ]
    simp [lineVertex_succ]

end Line

end FermionElimination

end LGT

end
