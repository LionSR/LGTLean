/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterSharpNested

/-!
# The counts of the Trotter bounds on a regular lattice

The Trotter bounds of `LGTLean.Reduction.Digital.TrotterSharpNested` are weighted counts of
meeting pairs and triples of local terms of the splitting `Trott` of arXiv:1804.02082 (line 560):
plaquettes, links, vertices and bonds. This file evaluates these counts on every lattice whose
plaquettes have four links and meet the same number `μ` of plaquette terms, whose bonds are the
links, and whose `q` classes of bonds are perfect matchings (`LGT.IsMatchingSplitting`), as on
the periodic hypercubic lattice of even side `L > 2` with `q = 2d`.

The first-order counts are `4 #P` pairs of a link and a plaquette, `#E` pairs of a link and its
bond, and `#V q (q - 1)/2` meeting pairs of bonds in different classes. For the second-order
formula the contributions of a link and of a vertex to the count of the nested commutators are
evaluated here; the count itself, without the triples whose nested commutators vanish, is
`LGT.GaugeSystem.KogutSusskind.nestedCommutatorSum_vanishingNestedWeight_eq` in
`LGTLean.Reduction.Digital.TrotterVanishing`.

**Local fix (omitted triples):** the counts contain the triples `[[H_B, H_E], H_GM]` and
`[[H_E, H_GM], H_M]` that the source omits. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.IsMatchingSplitting` — classes of bonds that are perfect matchings, with the counts of
  meeting bonds.
* `ProductFormula.nestedCommutatorSum_eq_sum` — the weighted count as a sum over the first term.
* `LGT.GaugeSystem.KogutSusskind.sum_card_filter_mem_links`,
  `LGT.GaugeSystem.KogutSusskind.sum_card_bondLinks`,
  `LGT.GaugeSystem.KogutSusskind.sum_card_meet_lt` — the first-order counts.
-/

open Finset

namespace LGT

/-! ### Bonds split into perfect matchings -/

/-- **A splitting of the bonds into perfect matchings**: every bond `l` has two end points
`ends l`, different bonds have different end points, three pairwise meeting bonds share an end
point, and at every vertex there is exactly one bond of each class. On the periodic hypercubic
lattice with even side `L > 2` the `2d` classes of arXiv:1804.02082 (the links of one direction
starting at even or at odd vertices, line 401 and `Trott`, line 560) have these properties. -/
structure IsMatchingSplitting {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
    (ends : E → Finset V) (cls : E → Fin q) : Prop where
  /-- Every bond has two end points. -/
  card_ends : ∀ l, (ends l).card = 2
  /-- Different bonds have different end points. -/
  ends_injective : Function.Injective ends
  /-- Three pairwise meeting bonds have a common end point. -/
  triangle : ∀ l l' l'', ¬Disjoint (ends l) (ends l') → ¬Disjoint (ends l) (ends l'') →
    ¬Disjoint (ends l') (ends l'') → (ends l ∩ ends l' ∩ ends l'').Nonempty
  /-- Every vertex is an end point of exactly one bond of each class. -/
  star : ∀ v k, (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card = 1

namespace IsMatchingSplitting

variable {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} {ends : E → Finset V}
  {cls : E → Fin q}

/-- **Exactly one bond of each class from at least one**: if every vertex is an end point of
`q` bonds and of a bond of each of the `q` classes, it is an end point of exactly one bond of
each class. arXiv:1804.02082, `Trott` (line 560). -/
theorem star_of_card (hcard : ∀ v, (univ.filter fun l ↦ v ∈ ends l).card = q)
    (hex : ∀ v k, ∃ l, v ∈ ends l ∧ cls l = k) (v : V) (k : Fin q) :
    (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card = 1 := by
  set f : Fin q → ℕ := fun k ↦ (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card
  have hpos : ∀ k, 1 ≤ f k := fun k ↦ by
    obtain ⟨l, hl⟩ := hex v k
    exact Finset.card_pos.mpr ⟨l, by simpa using hl⟩
  have hsum : ∑ k, f k = (univ.filter fun l ↦ v ∈ ends l).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := univ) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, Finset.filter_filter]
  have hle : f k + (q - 1) ≤ ∑ j, f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    gcongr
    calc q - 1 = ((univ : Finset (Fin q)).erase k).card • 1 := by simp
      _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ fun j _ ↦ hpos j
  have := hpos k
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Fin.pos k).ne'
  rw [hsum, hcard v] at hle
  change f k = 1
  omega

variable (h : IsMatchingSplitting ends cls)
include h

/-- The classes may be renumbered by a permutation. arXiv:1804.02082, `Trott` (line 560). -/
theorem perm (σ : Equiv.Perm (Fin q)) : IsMatchingSplitting ends (σ ∘ cls) where
  card_ends := h.card_ends
  ends_injective := h.ends_injective
  triangle := h.triangle
  star v k := by
    rw [← h.star v (σ.symm k)]
    congr 1
    ext l
    simp [Equiv.eq_symm_apply]

/-- A bond is determined by two different end points. arXiv:1804.02082, lines 395–401. -/
theorem eq_of_mem {l l' : E} {x y : V} (hxy : x ≠ y) (hx : x ∈ ends l) (hy : y ∈ ends l)
    (hx' : x ∈ ends l') (hy' : y ∈ ends l') : l = l' := by
  have e : ∀ l, x ∈ ends l → y ∈ ends l → ends l = {x, y} := fun l hx hy ↦
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by rw [h.card_ends, Finset.card_pair hxy])).symm
  exact h.ends_injective ((e l hx hy).trans (e l' hx' hy').symm)

/-- The end points of a bond at one of them. arXiv:1804.02082, lines 395–401. -/
theorem exists_eq_pair {l : E} {u : V} (hu : u ∈ ends l) : ∃ x, x ≠ u ∧ ends l = {u, x} := by
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.mp (h.card_ends l)
  rw [e, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨b, hab.symm, e⟩
  · exact ⟨a, hab, by rw [e, Finset.pair_comm]⟩

/-- A bond meets itself. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_self (l : E) : ¬Disjoint (ends l) (ends l) := by
  rw [Finset.disjoint_self_iff_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty, ← Finset.card_pos,
    h.card_ends]
  norm_num

/-- **The classes at a vertex**: summing a function of the class over the bonds at a vertex gives
its sum over all classes. arXiv:1804.02082, line 1163. -/
theorem sum_star (v : V) (g : Fin q → ℝ) :
    ∑ l with v ∈ ends l, g (cls l) = ∑ k, g k := by
  rw [← Finset.sum_fiberwise _ cls]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2], Finset.sum_const,
    Finset.filter_filter, h.star, one_smul]

/-- Every vertex is an end point of `q` bonds. arXiv:1804.02082, line 1163. -/
theorem card_star (v : V) : ((univ.filter fun l ↦ v ∈ ends l).card : ℝ) = q := by
  have e := h.sum_star v fun _ ↦ 1
  simpa using e

/-- **Double counting**: `2 Σ_l g(cls l) = #V Σ_k g(k)`, every bond having two end points.
The factor `𝒩_links/d` of arXiv:1804.02082, lines 1120 and 1171. -/
theorem two_mul_sum [Fintype V] (g : Fin q → ℝ) :
    2 * ∑ l, g (cls l) = Fintype.card V * ∑ k, g k := by
  have e : ∑ v, ∑ l with v ∈ ends l, g (cls l) = ∑ l, ((ends l).card : ℝ) * g (cls l) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
  simp only [h.sum_star, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.card_ends] at e
  rw [e, Finset.mul_sum]
  norm_num

/-- **The bonds meeting a bond**: they are the bonds at its two end points, which share only the
bond itself, so `Σ_{l' meets l} g(cls l') + g(cls l) = 2 Σ_k g(k)`. arXiv:1804.02082, line 1161. -/
theorem sum_meet_add (l : E) (g : Fin q → ℝ) :
    ∑ l' with ¬Disjoint (ends l) (ends l'), g (cls l') + g (cls l) = 2 * ∑ k, g k := by
  classical
  obtain ⟨x, y, hxy, e⟩ := Finset.card_eq_two.mp (h.card_ends l)
  have hu : (univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')) =
      univ.filter (fun l' ↦ x ∈ ends l') ∪ univ.filter (fun l' ↦ y ∈ ends l') := by
    ext l'
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left, not_and_or, not_not]
  have hi : univ.filter (fun l' ↦ x ∈ ends l') ∩ univ.filter (fun l' ↦ y ∈ ends l') = {l} := by
    ext l'
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun hl ↦ h.eq_of_mem hxy hl.1 hl.2 (by simp [e]) (by simp [e]), ?_⟩
    rintro rfl
    simp [e]
  rw [hu, ← Finset.sum_singleton (fun l ↦ g (cls l)) l, ← hi, Finset.sum_union_inter,
    h.sum_star, h.sum_star, two_mul]

/-- Every bond meets `2q - 1` bonds, itself included.
The factor `2(2d - 1) + 1` of arXiv:1804.02082, line 1161. -/
theorem card_meet (l : E) :
    ((univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')).card : ℝ) = 2 * q - 1 := by
  classical
  have e := h.sum_meet_add l fun _ ↦ 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at e
  linarith

/-- Meeting a bond or being it is meeting it. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_or_eq_iff (l c : E) :
    (¬Disjoint (ends l) (ends c) ∨ l = c) ↔ ¬Disjoint (ends l) (ends c) :=
  or_iff_left_of_imp fun hc ↦ hc ▸ h.not_disjoint_self l

/-- A bond meets `2 n` bonds of later classes, with `n` the number of later classes.
arXiv:1804.02082, line 1120. -/
theorem card_meet_lt (l : E) :
    ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) =
      2 * (univ.filter fun k ↦ cls l < k).card := by
  classical
  have e := h.sum_meet_add l fun k ↦ if cls l < k then 1 else 0
  simp only [Finset.sum_boole, lt_self_iff_false, ite_false, add_zero, Finset.filter_filter] at e
  rw [← e]
  congr 2
  ext l'
  simp [and_comm]

end IsMatchingSplitting

/-- The numbers of later classes add up to `q (q - 1)/2`.
The sum `Σ_x x` of arXiv:1804.02082, line 1180. -/
theorem sum_card_lt (q : ℕ) :
    ∑ k : Fin q, ((univ.filter fun j ↦ k < j).card : ℝ) = q * (q - 1) / 2 := by
  simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ)) q,
    Finset.sum_range_reflect (fun i ↦ (i : ℝ)) q]
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The squares of the numbers of later classes add up to `q (q - 1) (2q - 1)/6`.
The sum `Σ_x x²` of arXiv:1804.02082, line 1180. -/
theorem sum_card_lt_sq (q : ℕ) :
    ∑ k : Fin q, ((univ.filter fun j ↦ k < j).card : ℝ) ^ 2 = q * (q - 1) * (2 * q - 1) / 6 := by
  simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ) ^ 2) q,
    Finset.sum_range_reflect (fun i ↦ (i : ℝ) ^ 2) q]
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end LGT

namespace ProductFormula

variable {T : Type*} [Fintype T] {p : ℕ}

/-- The contribution of the term `a` to `ProductFormula.nestedCommutatorSum`:
`∑_{b > a, r a b} (∑_{c > a, s a b c} ν a b c + ½ ∑_{c ∼ a, s a b c} ν a b c)`, with `b > a`
meaning that `b` lies in a later part and `c ∼ a` that `c` lies in the part of `a`. The terms of
the sum of arXiv:1804.02082, `Secondorder` (lines 549–555), with first entry in the part of
`a`. -/
noncomputable def nestedCommutatorSumAt (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
    (s : T → T → T → Prop) [∀ a b c, Decidable (s a b c)] (ν : T → T → T → ℝ) (a : T) : ℝ :=
  ∑ b with grp a < grp b ∧ r a b, (∑ c with grp a < grp c ∧ s a b c, ν a b c +
    (∑ c with grp c = grp a ∧ s a b c, ν a b c) / 2)

/-- **The weighted count of the nested commutators as a sum over the first term.**
arXiv:1804.02082, `Secondorder` (lines 549–555). -/
theorem nestedCommutatorSum_eq_sum (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
    (s : T → T → T → Prop) [∀ a b c, Decidable (s a b c)] (ν : T → T → T → ℝ) :
    nestedCommutatorSum grp r s ν = ∑ a, nestedCommutatorSumAt grp r s ν a := by
  rw [nestedCommutatorSum, ← Finset.sum_fiberwise _ grp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2.symm, nestedCommutatorSumAt, Finset.sum_div,
    ← Finset.sum_add_distrib]

end ProductFormula

namespace LGT.GaugeSystem.KogutSusskind

/-- A filtered sum over the local terms of the splitting is the sum of the filtered sums over
the plaquettes, links, vertices and bonds. arXiv:1804.02082, `Trott` (line 560). -/
theorem sum_filter_sum_elim {P E V L : Type*} [Fintype P] [Fintype E] [Fintype V] [Fintype L]
    (Q : P ⊕ E ⊕ V ⊕ L → Prop) [DecidablePred Q] (f : P ⊕ E ⊕ V ⊕ L → ℝ) :
    ∑ a with Q a, f a = ∑ p with Q (.inl p), f (.inl p) + ∑ e with Q (.inr (.inl e)),
      f (.inr (.inl e)) + ∑ v with Q (.inr (.inr (.inl v))), f (.inr (.inr (.inl v))) +
        ∑ l with Q (.inr (.inr (.inr l))), f (.inr (.inr (.inr l))) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type, add_assoc]

section Split

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype H] (grp : H → E)
  [DecidableEq E]

section Interact

variable {L : Type*} (grp' : H → L) [DecidableEq L]

/-- Two plaquette terms interact when their plaquettes share a link (arXiv:1804.02082,
line 1160). -/
@[simp] theorem termsInteract_inl_inl (p p' : P) :
    K.TermsInteract grp' (.inl p) (.inl p') ↔
      ¬Disjoint (K.plaquette p).2.links (K.plaquette p').2.links := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A plaquette term and an electric term interact when the link lies on the plaquette
(arXiv:1804.02082, line 1150). -/
@[simp] theorem termsInteract_inl_link (p : P) (e : E) :
    K.TermsInteract grp' (.inl p) (.inr (.inl e)) ↔ e ∈ (K.plaquette p).2.links := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A plaquette term and a mass term do not interact (arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_inl_vertex (p : P) (v : V) :
    ¬K.TermsInteract grp' (.inl p) (.inr (.inr (.inl v))) := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A plaquette term and a bond do not interact, since their commutator vanishes
(arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_inl_bond (p : P) (l : L) :
    ¬K.TermsInteract grp' (.inl p) (.inr (.inr (.inr l))) := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- An electric term and a plaquette term interact when the link lies on the plaquette
(arXiv:1804.02082, line 1150). -/
@[simp] theorem termsInteract_link_inl (e : E) (p : P) :
    K.TermsInteract grp' (.inr (.inl e)) (.inl p) ↔ e ∈ (K.plaquette p).2.links := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- Two electric terms interact only when they are equal (arXiv:1804.02082,
lines 1104–1150). -/
@[simp] theorem termsInteract_link_link (e e' : E) :
    K.TermsInteract grp' (.inr (.inl e)) (.inr (.inl e')) ↔ e = e' := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- An electric term and a mass term do not interact (arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_link_vertex (e : E) (v : V) :
    ¬K.TermsInteract grp' (.inr (.inl e)) (.inr (.inr (.inl v))) := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- An electric term and a bond interact when the link is a link of the bond
(arXiv:1804.02082, line 1143). -/
@[simp] theorem termsInteract_link_bond (e : E) (l : L) :
    K.TermsInteract grp' (.inr (.inl e)) (.inr (.inr (.inr l))) ↔ e ∈ K.bondLinks grp' l := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A mass term and a plaquette term do not interact (arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_vertex_inl (v : V) (p : P) :
    ¬K.TermsInteract grp' (.inr (.inr (.inl v))) (.inl p) := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A mass term and an electric term do not interact (arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_vertex_link (v : V) (e : E) :
    ¬K.TermsInteract grp' (.inr (.inr (.inl v))) (.inr (.inl e)) := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- Two mass terms interact only when they are equal (arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_vertex_vertex (v w : V) :
    K.TermsInteract grp' (.inr (.inr (.inl v))) (.inr (.inr (.inl w))) ↔ v = w := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A mass term and a bond interact when the vertex is an end point of the bond
(arXiv:1804.02082, line 1136). -/
@[simp] theorem termsInteract_vertex_bond (v : V) (l : L) :
    K.TermsInteract grp' (.inr (.inr (.inl v))) (.inr (.inr (.inr l))) ↔
      v ∈ K.bondVertices grp' l := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A bond and a plaquette term do not interact (arXiv:1804.02082, lines 1104–1150). -/
@[simp] theorem termsInteract_bond_inl (l : L) (p : P) :
    ¬K.TermsInteract grp' (.inr (.inr (.inr l))) (.inl p) := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A bond and an electric term interact when the link is a link of the bond
(arXiv:1804.02082, line 1143). -/
@[simp] theorem termsInteract_bond_link (l : L) (e : E) :
    K.TermsInteract grp' (.inr (.inr (.inr l))) (.inr (.inl e)) ↔ e ∈ K.bondLinks grp' l := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- A bond and a mass term interact when the vertex is an end point of the bond
(arXiv:1804.02082, line 1136). -/
@[simp] theorem termsInteract_bond_vertex (l : L) (v : V) :
    K.TermsInteract grp' (.inr (.inr (.inr l))) (.inr (.inr (.inl v))) ↔
      v ∈ K.bondVertices grp' l := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

/-- Two bonds interact when they share an end point or a link (arXiv:1804.02082,
line 1120). -/
@[simp] theorem termsInteract_bond_bond (l l' : L) :
    K.TermsInteract grp' (.inr (.inr (.inr l))) (.inr (.inr (.inr l'))) ↔
      ¬Disjoint (K.bondVertices grp' l) (K.bondVertices grp' l') ∨
        ¬Disjoint (K.bondLinks grp' l) (K.bondLinks grp' l') := by
  simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond]

end Interact

omit [LinearOrder V] [DecidableEq E] in
/-- The value of the part of a local term: `0, 1, 2` for the magnetic, electric and mass terms
and `3 + i` for a bond of the class `i`. arXiv:1804.02082, `Trott` (line 560). -/
theorem val_splitGroup {L : Type*} {q : ℕ} (cls : L → Fin q) (a : P ⊕ E ⊕ V ⊕ L) :
    (splitGroup cls a).val = Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) fun l ↦ (cls l).val + 3)) a := by
  rcases a with p | e | v | l <;> rfl

section Weight

variable {P E V L : Type*} [DecidableEq L] (β ε M lam d : ℝ)

/-- The weight `4 β ε²` of `[[B_p, E_e], E_{e'}]` (arXiv:1804.02082, line 1159). -/
@[simp] theorem sharpNestedWeight_inl_link_link (p : P) (e e' : E) :
    sharpNestedWeight (V := V) (L := L) β ε M lam d (.inl p) (.inr (.inl e)) (.inr (.inl e')) =
      4 * β * ε * ε := rfl

/-- The weight `4 β ε λ d_U` of `[[B_p, E_e], h_l]`, a triple the source omits
(arXiv:1804.02082, lines 1157–1164). -/
@[simp] theorem sharpNestedWeight_inl_link_bond (p : P) (e : E) (l : L) :
    sharpNestedWeight (V := V) β ε M lam d (.inl p) (.inr (.inl e)) (.inr (.inr (.inr l))) =
      4 * β * ε * (lam * d) := rfl

/-- The weight `4 β² ε` of `[[B_p, E_e], B_{p'}]` (arXiv:1804.02082, line 1160). -/
@[simp] theorem sharpNestedWeight_inl_link_inl (p p' : P) (e : E) :
    sharpNestedWeight (V := V) (L := L) β ε M lam d (.inl p) (.inr (.inl e)) (.inl p') =
      4 * β * ε * β := rfl

/-- The weight `2 ε M λ d_U` of `[[E_e, h_l], M_v]`, a triple the source omits
(arXiv:1804.02082, lines 1157–1164). -/
@[simp] theorem sharpNestedWeight_link_bond_vertex (e : E) (l : L) (v : V) :
    sharpNestedWeight (P := P) β ε M lam d (.inr (.inl e)) (.inr (.inr (.inr l)))
      (.inr (.inr (.inl v))) = 2 * ε * M * lam * d := rfl

/-- The weight `4 ε λ² d_U²` of `[[E_e, h_l], h_{l'}]` (arXiv:1804.02082, line 1161). -/
@[simp] theorem sharpNestedWeight_link_bond_bond (e : E) (l l' : L) :
    sharpNestedWeight (P := P) (V := V) β ε M lam d (.inr (.inl e)) (.inr (.inr (.inr l)))
      (.inr (.inr (.inr l'))) = 4 * ε * (lam * d) * (lam * d) := rfl

/-- The weight `4 ε² λ d_U` of `[[E_e, h_l], E_{e'}]` (arXiv:1804.02082, line 1162). -/
@[simp] theorem sharpNestedWeight_link_bond_link (e e' : E) (l : L) :
    sharpNestedWeight (P := P) (V := V) β ε M lam d (.inr (.inl e)) (.inr (.inr (.inr l)))
      (.inr (.inl e')) = 4 * ε * (lam * d) * ε := rfl

/-- The weight `M λ² d_U` of `[[M_v, h_l], h_{l'}]`, doubled for `l = l'`
(arXiv:1804.02082, line 1163). -/
@[simp] theorem sharpNestedWeight_vertex_bond_bond (v : V) (l l' : L) :
    sharpNestedWeight (P := P) (E := E) β ε M lam d (.inr (.inr (.inl v)))
      (.inr (.inr (.inr l))) (.inr (.inr (.inr l'))) =
        (if l = l' then 2 else 1) * M * lam ^ 2 * d := rfl

/-- The weight `M² λ d_U` of `[[M_v, h_l], M_w]` (arXiv:1804.02082, line 1164). -/
@[simp] theorem sharpNestedWeight_vertex_bond_vertex (v w : V) (l : L) :
    sharpNestedWeight (P := P) (E := E) β ε M lam d (.inr (.inr (.inl v)))
      (.inr (.inr (.inr l))) (.inr (.inr (.inl w))) = M ^ 2 * lam * d := rfl

/-- The weight `λ³ d_U` of `[[h_l, h_{l'}], h_{l''}]` (arXiv:1804.02082, line 1171). -/
@[simp] theorem sharpNestedWeight_bond_bond_bond (l l' l'' : L) :
    sharpNestedWeight (P := P) (E := E) (V := V) β ε M lam d (.inr (.inr (.inr l)))
      (.inr (.inr (.inr l'))) (.inr (.inr (.inr l''))) = lam ^ 3 * d := rfl

end Weight

variable [Fintype V] [Fintype P] [Fintype E] {q : ℕ} (cls : E → Fin q)

variable (β ε M lam d : ℝ)

/-- The weighted count of `TermsInteract` with the sharp weights, written as a sum over the
first term. -/
local notation "𝒩" => ProductFormula.nestedCommutatorSumAt (splitGroup cls) (K.TermsInteract grp)
  (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
  (sharpNestedWeight β ε M lam d)

/-- **The triples starting with an electric term**: for a link whose bond meets `2q - 1` bonds,
the triples `[[E_e, h_e], M_v]`, `[[E_e, h_e], h_{l'}]` and `[[E_e, h_e], E_e]` contribute
`4 ε M λ d_U + 4 (2q - 1) ε λ² d_U² + 2 ε² λ d_U`. arXiv:1804.02082, lines 1161–1162. -/
theorem nestedCommutatorSumAt_link (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplitting (K.bondVertices grp) cls) (e : E) :
    𝒩 (.inr (.inl e)) = 4 * ε * M * lam * d + 4 * (2 * q - 1) * ε * lam ^ 2 * d ^ 2 +
      2 * ε ^ 2 * lam * d := by
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inr, Sum.elim_inl, not_lt_zero,
    termsInteract_link_inl, false_and, filter_false, termsInteract_inl_inl, sum_empty,
    lt_self_iff_false, termsInteract_link_link, termsInteract_inl_link, add_zero,
    Order.lt_two_iff, Std.le_refl, termsInteract_link_vertex, termsInteract_inl_vertex, or_self,
    and_false, lt_add_iff_pos_left, add_pos_iff, zero_le, or_true, termsInteract_link_bond, hbl,
    mem_singleton, termsInteract_inl_bond, or_false, true_and, filter_eq, mem_univ, ↓reduceIte,
    sum_singleton, zero_add, Fin.ext_iff, zero_ne_one, OfNat.ofNat_ne_one, and_self,
    Nat.reduceEqDiff, termsInteract_vertex_inl, termsInteract_vertex_link,
    termsInteract_vertex_vertex, false_or, termsInteract_vertex_bond, termsInteract_bond_inl,
    termsInteract_bond_link, sharpNestedWeight_link_bond_link, sum_const, card_empty,
    termsInteract_bond_vertex, subset_univ, filter_mem_eq_of_subset,
    sharpNestedWeight_link_bond_vertex, nsmul_eq_mul, termsInteract_bond_bond,
    disjoint_singleton_left, Decidable.not_not, sharpNestedWeight_link_bond_bond]
  rw [Finset.filter_congr (q := fun l' ↦ ¬Disjoint (K.bondVertices grp e)
      (K.bondVertices grp l')) fun l' _ ↦ ⟨by rintro (rfl | h | rfl) <;>
        first | exact hm.not_disjoint_self _ | exact h, fun h ↦ Or.inr (Or.inl h)⟩,
    Finset.filter_congr (q := (e = ·)) fun l' _ ↦ ⟨by rintro (h | h) <;> [exact h; exact h.symm],
      Or.inl⟩]
  simp only [Finset.filter_eq, Finset.mem_univ, ite_true, Finset.card_singleton, hm.card_ends,
    hm.card_meet]
  push_cast
  ring

/-- **The triples starting with a mass term**: at a vertex with `q` bonds, each meeting `2q - 1`
bonds, the triples `[[M_v, h_l], h_{l'}]` and `[[M_v, h_l], M_w]` contribute
`q (2q M λ² d_U + M² λ d_U)`. arXiv:1804.02082, lines 1163–1164. -/
theorem nestedCommutatorSumAt_vertex (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplitting (K.bondVertices grp) cls) (v : V) :
    𝒩 (.inr (.inr (.inl v))) = q * (2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d) := by
  rw [ProductFormula.nestedCommutatorSumAt]
  simp only [sum_filter_sum_elim]
  simp only [Fin.lt_def, val_splitGroup, Sum.elim_inr, Sum.elim_inl, not_lt_zero,
    termsInteract_vertex_inl, and_self, filter_false, termsInteract_inl_inl, false_or, false_and,
    sum_empty, Nat.not_ofNat_lt_one, termsInteract_vertex_link, termsInteract_inl_link, add_zero,
    lt_self_iff_false, termsInteract_vertex_vertex, termsInteract_inl_vertex, or_false,
    lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, termsInteract_vertex_bond,
    termsInteract_inl_bond, true_and, zero_add, Fin.ext_iff, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, termsInteract_link_inl, termsInteract_link_link,
    termsInteract_link_vertex, termsInteract_link_bond, hbl, mem_singleton, or_self,
    termsInteract_bond_inl, termsInteract_bond_link, termsInteract_bond_vertex,
    sharpNestedWeight_vertex_bond_vertex, sum_const, card_empty,
    termsInteract_bond_bond, disjoint_singleton_left, Decidable.not_not,
    sharpNestedWeight_vertex_bond_bond, ite_mul, one_mul, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 2 * q * M * lam ^ 2 * d + M ^ 2 * lam * d)
    fun l hl ↦ ?_]
  · rw [Finset.sum_const, nsmul_eq_mul, hm.card_star]
  have hv := (Finset.mem_filter.mp hl).2
  rw [Finset.filter_congr (q := fun l' ↦ ¬Disjoint (K.bondVertices grp l)
      (K.bondVertices grp l')) fun l' _ ↦ ⟨by rintro (h | h | rfl) <;>
        first | exact hm.not_disjoint_self _ | exact h |
          exact Finset.not_disjoint_iff.mpr ⟨v, hv, h⟩, fun h ↦ Or.inr (Or.inl h)⟩,
    Finset.filter_congr (q := (· ∈ K.bondVertices grp l)) fun w _ ↦
      or_iff_right_of_imp fun (h : v = w) ↦ h ▸ hv]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hm.card_ends]
  rw [Finset.sum_congr rfl fun l' _ ↦ (show (if l = l' then 2 * M * lam ^ 2 * d
      else M * lam ^ 2 * d) = M * lam ^ 2 * d + if l = l' then M * lam ^ 2 * d else 0 by
        split_ifs <;> ring), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hm.card_meet, Finset.sum_ite_eq, ite_eq_left (by simpa using hm.not_disjoint_self l)]
  push_cast
  ring

omit [LinearOrder V] [Fintype H] [Fintype V] in
/-- **The links of the plaquettes, counted**: with four links on every plaquette,
`Σ_e #{p | e ∈ p} = 4 #P`, the number of pairs of a link and a plaquette containing it in the
electric–magnetic commutator of arXiv:1804.02082, line 1150. -/
theorem sum_card_filter_mem_links (hlinks : ∀ p, (K.plaquette p).2.links.card = 4) :
    ∑ e, ((univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) =
      4 * Fintype.card P := by
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hlinks, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  ring

omit [LinearOrder V] [Fintype V] [Fintype P] in
/-- With one link for every bond, `Σ_l #(links of l) = #E`. -/
theorem sum_card_bondLinks (hbl : ∀ l, K.bondLinks grp l = {l}) :
    ∑ l, ((K.bondLinks grp l).card : ℝ) = Fintype.card E := by
  simp [hbl]

omit [Fintype P] in
/-- **The meeting pairs of bonds in different classes**: for classes that are perfect matchings,
the pairs of meeting bonds `l`, `l'` with `cls l < cls l'` number `#V q (q - 1)/2`, the count of
the gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of arXiv:1804.02082, line 1120. -/
theorem sum_card_meet_lt (hbl : ∀ l, K.bondLinks grp l = {l})
    (hm : IsMatchingSplitting (K.bondVertices grp) cls) :
    ∑ i, ∑ j with i < j, ∑ l with cls l = i,
      ((univ.filter fun l' ↦ cls l' = j ∧
        (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
          ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ) =
      Fintype.card V * (q * (q - 1) / 2) := by
  simp only [hbl, Finset.disjoint_singleton, not_not, hm.not_disjoint_or_eq_iff]
  calc _ = ∑ i, ∑ l with cls l = i, ∑ j with cls l < j, ((univ.filter fun l' ↦ cls l' = j ∧
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
    _ = ∑ l, ∑ j with cls l < j, ((univ.filter fun l' ↦ cls l' = j ∧
          ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l')).card : ℝ) :=
        Finset.sum_fiberwise _ _ _
    _ = ∑ l, 2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← hm.card_meet_lt, Finset.card_eq_sum_card_fiberwise (f := cls)
          (t := univ.filter fun j ↦ cls l < j) fun l' hl' ↦ by
            simpa using (Finset.mem_filter.mp hl').2.1]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.filter_filter]
        congr 2
        ext l'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨⟨by simpa using (Finset.mem_filter.mp ‹_›).2, h⟩, rfl⟩
        · rintro ⟨⟨_, h⟩, rfl⟩
          exact ⟨rfl, h⟩
    _ = _ := by
        rw [← Finset.mul_sum, hm.two_mul_sum fun k ↦ ((univ.filter fun j ↦ k < j).card : ℝ),
          sum_card_lt]

end Split

end LGT.GaugeSystem.KogutSusskind
