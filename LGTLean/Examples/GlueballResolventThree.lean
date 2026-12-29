/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSquareThree
import LGTLean.Models.YangMills.PlaquetteContractions
import LGTLean.Reduction.GroundStateSectorOn

/-!
# Resolvent of a pair of squares in SU(3)

In the electric spectrum of a pair of circuits of one square, a channel
occurs at the energy of the original glueball. Its weight is one. The
reduced resolvent omits that channel. An oppositely oriented pair instead
has a contribution from the vacuum with a negative denominator.

A pair at distinct squares has norm one. The dependence of the diagonal
matrix element on a common edge is given by the two numbers 1/144 and 3/272
in units of the inverse electric coupling. This computation is part of the
second order problem in `mission.yaml`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites


variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  {L D : ℕ} [NeZero L]

include hb

variable [DecidableEq ι'] (hT : IsColourBasis T)

include hT

omit hb [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] in
theorem _root_.LGT.RepFunctions.IsColourBasis.sum_mul_self_three :
    ∑ e, (T e).val * (T e).val = ((4 / 3 : ℝ) : ℂ) • 1 := by
  rw [hT.sum_mul_self_specialUnitary]
  norm_num

/-- On one edge, projecting two parallel circuits to the antisymmetric
channel gives exactly one circuit in the opposite direction. -/
theorem IsLinkBasis.cut_twoSquares_self [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    cut {x | ev (x e) = 4 / 3} (hb.twoSquares i i) =
      hb.loopOperator (orientedSteps (flipLoop i).1 (flipLoop i).2) (ketL2 fun _ ↦ o) := by
  have hc : antisymmetricCasimir (Fintype.card (Fin 3)) = 4 / 3 := by
    norm_num [antisymmetricCasimir]
  rw [← hc, twoSquares, hb.cut_loopOperator_twice hT mem_lieAlgebra_specialUnitary
    (nodup_orientedSteps i.1 i.2) ((mem_map_fst_orientedSteps i.1 i.2 e).2 he),
    orientedSteps_flipLoop, ← hb.star_loopOperator]
  cases i.2 <;> simp only [orientedSteps, Bool.false_eq_true, ↓reduceIte]
  · exact hb.loopOperator_twice_three (hypercubicTorus L D) (hypercubicSquares L D i.1).2
      (ketL2 fun _ ↦ o)
  · have h' := hb.loopOperator_twice_three (hypercubicTorus L D)
      (hypercubicSquares L D i.1).2.reverse (ketL2 fun _ ↦ o)
    rw [Lattice.Path.steps_reverse] at h'
    simpa only [reverseSteps] using h'

/-- The value at any one of the four edges determines the entire
electric energy of a repeated circuit. -/
theorem IsLinkBasis.energy_twoSquares_self [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links)
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i i x ≠ 0) (a : ℝ) :
    ∑ f, a * ev (x f) = if ev (x e) = 4 / 3 then a * (16 / 3) else a * (40 / 3) := by
  let S := (hypercubicSquares L D i.1).2.links
  have h : ∀ f ∈ S, ev (x f) = if ev (x e) = 4 / 3 then 4 / 3 else 10 / 3 := by
    intro f hf
    have hc : cut {y | ev (y f) = 4 / 3} (hb.twoSquares i i) =
        cut {y | ev (y e) = 4 / 3} (hb.twoSquares i i) := by
      rw [hb.cut_twoSquares_self hT (i := i) hf, hb.cut_twoSquares_self hT he]
    have h1 := congrArg (fun ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ ↦ ψ x) hc
    change cut _ _ x = cut _ _ x at h1
    split_ifs with h2
    · by_contra hn
      rw [cut_apply_of_mem (x := x) (B := {y | ev (y e) = 4 / 3}) h2,
        cut_apply_of_notMem (x := x) (B := {y | ev (y f) = 4 / 3}) hn] at h1
      exact hx h1.symm
    have h3 : ev (x f) ≠ 4 / 3 := by
      intro hn
      rw [cut_apply_of_mem (x := x) (B := {y | ev (y f) = 4 / 3}) hn,
        cut_apply_of_notMem (x := x) (B := {y | ev (y e) = 4 / 3}) h2] at h1
      exact hx h1
    obtain ⟨l, hl, -, hlm⟩ := hb.exists_square_tail (i := i) hf
    have h4 : f ∉ l.map Prod.fst := fun hn ↦ ((hlm _).1 hn).2 rfl
    rw [twoSquares, hl] at hx
    have h5 := hb.support_parallel_loops hT mem_lieAlgebra_specialUnitary h4 h4 hx
    norm_num [antisymmetricCasimir] at h5
    exact h5.resolve_left h3
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun f _ hf ↦ by rw [hb.twoSquares_outside hx hf hf, hb.ev_vacuum, mul_zero]),
    Finset.sum_congr rfl fun f hf ↦ by rw [h f hf], Finset.sum_const,
    show S.card = 4 from card_links_hypercubicSquares _]
  rw [nsmul_eq_mul]
  push_cast
  split_ifs <;> ring

/-- Two circuits in the same direction. Only the symmetric representation
contributes to the reduced resolvent. -/
theorem IsLinkBasis.resolventForm_self_three [Fact (1 < L)] (i : PlaquetteIndex L D × Bool)
    (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i i)
      (hb.twoSquares i i) = ((1 / 8 * a⁻¹ : ℝ) : ℂ) := by
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have hn : ⟪hb.twoSquares i i, hb.twoSquares i i⟫_ℂ = 2 := hb.inner_pair_self_three i.1 i.2 i.2
  rw [resolventForm_split (r := 0) (s := 8 * a) _ {x | ev (x e) = 4 / 3}
    (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), inner_self_cut, hb.cut_twoSquares_self hT he,
    hb.norm_oriented_square (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) (flipLoop i), hn]
  · simp only [_root_.mul_inv_rev, _root_.inv_zero]
    push_cast
    ring
  · rw [hb.energy_twoSquares_self hT he hz, ite_eq_left (show ev (x e) = 4 / 3 from hx), add_zero]
  · rw [hb.energy_twoSquares_self hT he hz, ite_eq_right (show ev (x e) ≠ 4 / 3 from hx)]
    ring

/-- Two circuits in opposite directions. The vacuum contributes −3/16 and
the adjoint loop 3/20, before multiplication by the inverse coupling. -/
theorem IsLinkBasis.resolventForm_neutral_three [Fact (1 < L)] (i : PlaquetteIndex L D × Bool)
    (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i (flipLoop i))
      (hb.twoSquares i (flipLoop i)) = ((-(3 / 80) * a⁻¹ : ℝ) : ℂ) := by
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have h := hb.twoSquares_neutral hT mem_lieAlgebra_specialUnitary i he
  have hn : ⟪hb.twoSquares i (flipLoop i), hb.twoSquares i (flipLoop i)⟫_ℂ = 2 :=
    hb.inner_pair_self_three i.1 i.2 (!i.2)
  rw [resolventForm_split (r := a * (-(16 / 3))) (s := a * (20 / 3)) _ {x | x e = o}
    (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), inner_self_cut, h.1, LocalCutoff.norm_ketL2_eq_one, hn]
  · simp only [_root_.mul_inv_rev, _root_.inv_neg, _root_.inv_div]
    push_cast
    ring
  · have hx' := (h.2 x hz).resolve_right (by
      rw [show x e = o from hx, hb.ev_vacuum]
      norm_num)
    rw [hx', Finset.sum_eq_zero fun _ _ ↦ by rw [hb.ev_vacuum, mul_zero]]
    ring
  · rw [hb.energy_twoSquares_neutral hT mem_lieAlgebra_specialUnitary hz
      (fun he' ↦ hx (show x e = o from congrFun he' e)), Fintype.card_fin]
    push_cast
    ring

/-- The diagonal element at two distinct squares with no common edge. -/
theorem IsLinkBasis.resolventForm_disjoint_three (hL : 3 ≤ L) {i r : PlaquetteIndex L D × Bool}
    (hir : i.1 ≠ r.1)
    (he : Disjoint (hypercubicSquares L D i.1).2.links (hypercubicSquares L D r.1).2.links)
    (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i r)
      (hb.twoSquares i r) = ((3 / 16 * a⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [resolventForm_one_level (r := a * (16 / 3)) _ (fun x hx ↦ ?_),
    inner_self_eq_norm_sq_to_K,
    hb.norm_twoSquares hT.sum_mul_self_three (fun _ ↦ mem_range_scalar_of_commute_specialUnitary)
      hL hir]
  · simp only [_root_.mul_inv_rev, _root_.inv_div]
    push_cast
    ring
  · rw [hb.energy_twoSquares_disjoint hT.sum_mul_self_three he hx]
    ring

/-- At a parallel common edge the antisymmetric and symmetric channels
have weights 1/3 and 2/3 and energy differences 4a and 6a. -/
theorem IsLinkBasis.resolventForm_parallel_three (hL : 3 ≤ L) {i r : PlaquetteIndex L D × Bool}
    (hir : i.1 ≠ r.1) {e : (Fin D → ZMod L) × Fin D}
    (he : (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D r.1).2.links = {e})
    (hd : squareDirection i e = squareDirection r e) (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i r)
      (hb.twoSquares i r) = (((3 / 16 + 1 / 144) * a⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨hi, hr⟩ := Finset.mem_inter.1 (he.symm ▸ Finset.mem_singleton_self e :
    e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D r.1).2.links)
  obtain ⟨hs, hw⟩ := hb.twoSquares_parallel hT.sum_mul_self_three hT mem_lieAlgebra_specialUnitary
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hir hi hr hd
  norm_num [antisymmetricCasimir] at hs hw
  rw [resolventForm_split (r := 4 * a) (s := 6 * a) _ {x | ev (x e) = 4 / 3}
    (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), hw, inner_self_eq_norm_sq_to_K,
    hb.norm_twoSquares hT.sum_mul_self_three (fun _ ↦ mem_range_scalar_of_commute_specialUnitary)
      hL hir]
  · simp only [_root_.mul_inv_rev]
    push_cast
    ring
  · rw [hb.energy_twoSquares_shared hT.sum_mul_self_three he hz, show ev (x e) = 4 / 3 from hx]
    ring
  · rw [hb.energy_twoSquares_shared hT.sum_mul_self_three he hz, (hs x hz).resolve_left hx]
    ring

/-- At an antiparallel common edge the trivial and adjoint channels
have weights 1/9 and 8/9 and energy differences 8a/3 and 17a/3. -/
theorem IsLinkBasis.resolventForm_opposite_three (hL : 3 ≤ L) {i r : PlaquetteIndex L D × Bool}
    (hir : i.1 ≠ r.1) {e : (Fin D → ZMod L) × Fin D}
    (he : (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D r.1).2.links = {e})
    (hd : squareDirection i e ≠ squareDirection r e) (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i r)
      (hb.twoSquares i r) = (((3 / 16 + 3 / 272) * a⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨hs, hw⟩ := hb.twoSquares_opposite hT mem_lieAlgebra_specialUnitary
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hir he hd
  rw [resolventForm_split (r := a * (8 / 3)) (s := a * (17 / 3)) _ {x | x e = o}
    (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), inner_self_cut, hw, inner_self_eq_norm_sq_to_K,
    hb.norm_twoSquares hT.sum_mul_self_three (fun _ ↦ mem_range_scalar_of_commute_specialUnitary)
      hL hir, Fintype.card_fin]
  · simp only [_root_.mul_inv_rev, _root_.inv_div]
    push_cast
    ring
  · rw [hb.energy_twoSquares_shared hT.sum_mul_self_three he hz, show x e = o from hx, hb.ev_vacuum]
    ring
  · rw [hb.energy_twoSquares_shared hT.sum_mul_self_three he hz, (hs x hz).resolve_left hx,
      Fintype.card_fin]
    push_cast
    ring

/-- The extra contribution from common edges in the diagonal resolvent,
relative to two disjoint squares. Only its values for distinct squares
are needed. -/
def sharedCorrection (i j : PlaquetteIndex L D × Bool) : ℝ :=
  ∑ e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links,
    if squareDirection i e = squareDirection j e then 1 / 144 else 3 / 272

omit hb hT [NeZero L] [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] in
theorem sharedCorrection_add_flipLoop [Fact (1 < L)] (i j : PlaquetteIndex L D × Bool) :
    sharedCorrection i j + sharedCorrection i (flipLoop j) =
      ((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links).card *
        (11 / 612 : ℝ) := by
  rw [sharedCorrection, sharedCorrection, show (flipLoop j).1 = j.1 from rfl,
    ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [squareDirection_flipLoop (i := j) (Finset.mem_inter.1 he).2]
  cases squareDirection i e <;> cases squareDirection j e <;> norm_num

/-- Diagonal matrix element, with the factor of inverse electric coupling removed. -/
def pairWeightThree (i j : PlaquetteIndex L D × Bool) : ℝ :=
  if i.1 = j.1 then (if i = j then 1 / 8 else -(3 / 80))
  else 3 / 16 + sharedCorrection i j

theorem IsLinkBasis.resolventForm_diagonal_three (hL : 3 ≤ L) (i j : PlaquetteIndex L D × Bool)
    (a : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i j)
      (hb.twoSquares i j) = ((pairWeightThree i j * a⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [pairWeightThree]
  split_ifs with hp hij
  · subst j
    exact hb.resolventForm_self_three hT i a
  · rw [(eq_or_flipLoop_of_fst hp.symm).resolve_left (Ne.symm hij)]
    exact hb.resolventForm_neutral_three hT i a
  rw [sharedCorrection]
  by_cases hd : Disjoint (hypercubicSquares L D i.1).2.links (hypercubicSquares L D j.1).2.links
  · rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.sum_empty, add_zero]
    exact hb.resolventForm_disjoint_three hT hL hp hd a
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (le_antisymm (card_inter_links_hypercubicSquares_le hL hp)
    (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1
      (mt Finset.disjoint_iff_inter_eq_empty.2 hd))))
  rw [he, Finset.sum_singleton]
  split_ifs with h
  · exact hb.resolventForm_parallel_three hT hL hp he h a
  · exact hb.resolventForm_opposite_three hT hL hp he h a

variable (hc : 0 < c)
include hc

/-- All four-point matrix elements of the reduced resolvent on the
oriented squares. The last term is the common vacuum of two neutral
pairs on different squares. -/
theorem IsLinkBasis.resolventForm_pairs_three (hL : 3 ≤ L)
    (i r j u : PlaquetteIndex L D × Bool) {a : ℝ} (ha : 0 < a) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3)) (hb.twoSquares i r)
      (hb.twoSquares j u) =
      (((if i = j then if r = u then pairWeightThree i r else 0 else
        (if r = j ∧ u = i then pairWeightThree i j else 0) +
        (if i.1 ≠ j.1 ∧ r = flipLoop i ∧ u = flipLoop j then -(3 / 16) else 0))
        * a⁻¹ : ℝ) : ℂ) := by
  have match' : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * (16 / 3))
      (hb.twoSquares i r) (hb.twoSquares j u) ≠ 0 →
      (i = j ∧ r = u) ∨ (r = j ∧ u = i) ∨
      (i.1 ≠ j.1 ∧ r = flipLoop i ∧ u = flipLoop j) := by
    obtain ⟨g, hg, -⟩ := exists_centre_rootN (N := 3)
    let w : ℂˣ := Units.mk0 (rootN 3) rootN_ne_zero
    have hw : w ^ 4 ≠ 1 := by
      intro h
      have h' : (rootN 3) ^ 4 = 1 := by
        simpa [w] using congrArg (fun x : ℂˣ ↦ (x : ℂ)) h
      exact (by decide : ¬3 ∣ 4) ((isPrimitiveRoot_rootN (N := 3)).dvd_of_pow_eq_one 4 h')
    intro hn
    rcases hb.match_twoSquares hc hT (w := w) hg hw hL ha (16 / 3) hn with h | h | ⟨hr, hu⟩
    · exact .inl h
    · exact .inr (.inl ⟨h.2, h.1.symm⟩)
    by_cases h : i.1 = j.1
    · rcases eq_or_flipLoop_of_fst h with h | h
      · exact .inl ⟨h, by rw [hr, hu, h]⟩
      · exact .inr (.inl ⟨by rw [hr, h, flipLoop_flipLoop], hu.trans h.symm⟩)
    · exact .inr (.inr ⟨h, hr, hu⟩)
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    by_cases h : r = u
    · rw [ite_eq_left h, ← hij, ← h]
      exact hb.resolventForm_diagonal_three hT hL i r a
    rw [ite_eq_right h, zero_mul, Complex.ofReal_zero]
    by_contra hn
    rcases match' hn with h' | h' | h'
    · exact h h'.2
    · exact h (h'.1.trans (hij.symm.trans h'.2.symm))
    · exact h'.1 (congrArg Prod.fst hij)
  rw [ite_eq_right hij]
  by_cases h : r = j ∧ u = i
  · have h' : ¬(i.1 ≠ j.1 ∧ r = flipLoop i ∧ u = flipLoop j) := fun h' ↦
      h'.1 (show (flipLoop i).1 = j.1 from congrArg Prod.fst (h'.2.1.symm.trans h.1))
    rw [ite_eq_left h, ite_eq_right h', add_zero, h.1, h.2, hb.twoSquares_comm j i]
    exact hb.resolventForm_diagonal_three hT hL i j a
  rw [ite_eq_right h, zero_add]
  split_ifs with h'
  · rw [h'.2.1, h'.2.2, hb.resolventForm_neutral_distinct hT mem_lieAlgebra_specialUnitary hL
      h'.1, _root_.mul_inv_rev, _root_.inv_div, neg_mul]
  rw [zero_mul, Complex.ofReal_zero]
  by_contra hn
  exact (match' hn).elim (fun hm ↦ hij hm.1) fun hm ↦ hm.elim h h'

end LGT.YangMills
