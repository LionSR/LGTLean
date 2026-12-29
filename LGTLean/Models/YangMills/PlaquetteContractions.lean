/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopContractions
import LGTLean.Models.YangMills.PlaquetteSelection

/-!
# Oriented pairs of squares

For two distinct elementary squares, at most one edge belongs to both
squares. The electric energy outside this intersection and the distribution
of the energy on the common edge can be computed separately. This is the
geometric part of the second order glueball calculation in `mission.yaml`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

open scoped symmDiff

section Geometry

variable {L D : ℕ}

/-- The direction in which a square traverses an edge of its boundary.
Its value off that boundary is immaterial. -/
def squareDirection (i : PlaquetteIndex L D × Bool) (e : (Fin D → ZMod L) × Fin D) : Bool :=
  decide ((e, true) ∈ orientedSteps i.1 i.2)

theorem mem_squareDirection {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    (e, squareDirection i e) ∈ orientedSteps i.1 i.2 := by
  by_cases h : (e, true) ∈ orientedSteps i.1 i.2
  · simp [squareDirection, h]
  obtain ⟨⟨f, s⟩, hs, hfe⟩ := List.mem_map.1 ((mem_map_fst_orientedSteps i.1 i.2 e).2 he)
  change f = e at hfe
  subst f
  cases s
  · simpa [squareDirection, h] using hs
  · exact absurd hs h

theorem orientedSteps_flipLoop (i : PlaquetteIndex L D × Bool) :
    orientedSteps (flipLoop i).1 (flipLoop i).2 = reverseSteps (orientedSteps i.1 i.2) := by
  cases h : i.2 <;> simp [flipLoop, h, orientedSteps, reverseSteps_reverseSteps]

private theorem eq_of_step_mem {E : Type*} {l : List (E × Bool)} (hl : (l.map Prod.fst).Nodup)
    {e : E} {s t : Bool} (hs : (e, s) ∈ l) (ht : (e, t) ∈ l) : s = t := by
  induction l with
  | nil => simp at hs
  | cons u l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.1 hs with h | h <;> rcases List.mem_cons.1 ht with h' | h'
    · exact congrArg Prod.snd (h.trans h'.symm)
    · subst u
      exact False.elim (hl.1 (List.mem_map.2 ⟨_, h', rfl⟩))
    · subst u
      exact False.elim (hl.1 (List.mem_map.2 ⟨_, h, rfl⟩))
    · exact ih hl.2 h h'

theorem squareDirection_flipLoop [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    squareDirection (flipLoop i) e = !squareDirection i e := by
  refine eq_of_step_mem (nodup_orientedSteps (flipLoop i).1 (flipLoop i).2)
    (mem_squareDirection he) ?_
  rw [orientedSteps_flipLoop, reverseSteps, List.mem_reverse]
  exact List.mem_map.2 ⟨(e, squareDirection i e), mem_squareDirection he, rfl⟩

theorem exists_edge_outside (hL : 3 ≤ L) {p q : PlaquetteIndex L D} (hpq : p ≠ q) :
    ∃ e ∈ (hypercubicSquares L D p).2.links, e ∉ (hypercubicSquares L D q).2.links := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hc := card_inter_links_hypercubicSquares_le hL hpq
  by_contra! h
  rw [Finset.inter_eq_left.2 h, card_links_hypercubicSquares] at hc
  omega

end Geometry

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable {L D : ℕ}

include hb


theorem IsLinkBasis.twoSquares_comm (i r : PlaquetteIndex L D × Bool) :
    hb.twoSquares i r = hb.twoSquares r i :=
  DFunLike.congr_fun (hb.commute_loopOperator (orientedSteps i.1 i.2)
    (orientedSteps r.1 r.2)).eq (ketL2 fun _ ↦ o)

theorem IsLinkBasis.twoSquares_flipLoop (i : PlaquetteIndex L D × Bool) :
    hb.twoSquares i (flipLoop i) = hb.loopOperator (orientedSteps i.1 i.2)
      (star (hb.loopOperator (orientedSteps i.1 i.2)) (ketL2 fun _ ↦ o)) := by
  rw [twoSquares, orientedSteps_flipLoop, hb.star_loopOperator]

/-- Outside the two squares the state has zero flux. -/
theorem IsLinkBasis.twoSquares_outside {i r : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i r x ≠ 0)
    {e : (Fin D → ZMod L) × Fin D} (hi : e ∉ (hypercubicSquares L D i.1).2.links)
    (hr : e ∉ (hypercubicSquares L D r.1).2.links) : x e = o := by
  classical
  refine hb.loopOperator_support_notMem (P := fun k ↦ k = o)
    (mt (mem_map_fst_orientedSteps i.1 i.2 e).1 hi) (fun _ hy ↦
      hb.loopOperator_support_notMem (P := fun k ↦ k = o)
        (mt (mem_map_fst_orientedSteps r.1 r.2 e).1 hr) (fun y hz ↦ ?_) hy) hx
  rw [ketL2_apply] at hz
  split_ifs at hz with h
  · rw [h]
  · exact absurd rfl hz

variable {C : ℝ} (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1)

include hC

/-- Only one fundamental flux on a private edge. -/
theorem IsLinkBasis.twoSquares_private [Fact (1 < L)] {i r : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i r x ≠ 0)
    {e : (Fin D → ZMod L) × Fin D} (hi : e ∈ (hypercubicSquares L D i.1).2.links)
    (hr : e ∉ (hypercubicSquares L D r.1).2.links) : ev (x e) = C :=
  hb.loopOperator_support_mem hC (nodup_orientedSteps i.1 i.2)
    ((mem_map_fst_orientedSteps i.1 i.2 e).2 hi) (fun _ hy ↦
      (hb.loopOperator_vacuum_apply_ne_zero hC (nodup_orientedSteps r.1 r.2) hy).2 e
        (mt (mem_map_fst_orientedSteps r.1 r.2 e).1 hr)) hx

/-- The energy splits into a deterministic part on the symmetric difference
and an energy supported on the intersection. -/
theorem IsLinkBasis.energy_twoSquares [Fact (1 < L)] {i r : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i r x ≠ 0) (a : ℝ) :
    let S := (hypercubicSquares L D i.1).2.links
    let T' := (hypercubicSquares L D r.1).2.links
    ∑ e, a * ev (x e) = ((S ∆ T').card : ℝ) * (a * C) + ∑ e ∈ S ∩ T', a * ev (x e) := by
  intro S T'
  have h1 : S ∪ T' = (S ∆ T') ∪ (S ∩ T') := (symmDiff_sup_inf _ _).symm
  have h2 : Disjoint (S ∆ T') (S ∩ T') := disjoint_symmDiff_inf _ _
  have h3 : ∀ e ∈ S ∆ T', ev (x e) = C := fun e he ↦ by
    rcases Finset.mem_symmDiff.1 he with h | h
    · exact hb.twoSquares_private hC hx h.1 h.2
    rw [hb.twoSquares_comm] at hx
    exact hb.twoSquares_private hC hx h.1 h.2
  rw [← Finset.sum_subset (Finset.subset_univ (S ∪ T')) fun e _ he ↦ by
    rw [Finset.mem_union, not_or] at he
    rw [hb.twoSquares_outside hx he.1 he.2, hb.ev_vacuum, mul_zero],
    h1, Finset.sum_union h2, Finset.sum_congr rfl fun e he ↦ by rw [h3 e he],
    Finset.sum_const, nsmul_eq_mul]

omit hC in
/-- Each square on the vacuum is normalized. -/
theorem IsLinkBasis.norm_oriented_square [Nonempty n] [μ.IsMulLeftInvariant]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D₀ g * X = X * D₀ g) → X ∈ Set.range (Matrix.scalar n))
    [Fact (1 < L)] (i : PlaquetteIndex L D × Bool) :
    ‖hb.loopOperator (orientedSteps i.1 i.2) (ketL2 fun _ ↦ o)‖ = 1 := by
  classical
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  rw [hb.norm_loopOperator_of_vacuum hcomm (nodup_orientedSteps i.1 i.2)
    ((mem_map_fst_orientedSteps i.1 i.2 e).2 he) fun y hy ↦ ?_, LocalCutoff.norm_ketL2_eq_one]
  rw [ketL2_apply] at hy
  split_ifs at hy with h
  · rw [h]
  · exact absurd rfl hy

/-- Two distinct squares on the vacuum are normalized, even when they share an edge. -/
theorem IsLinkBasis.norm_twoSquares [Nonempty n] [μ.IsMulLeftInvariant]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D₀ g * X = X * D₀ g) → X ∈ Set.range (Matrix.scalar n))
    (hL : 3 ≤ L) {i r : PlaquetteIndex L D × Bool} (hir : i.1 ≠ r.1) :
    ‖hb.twoSquares i r‖ = 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨e, he, he'⟩ := exists_edge_outside hL hir
  rw [twoSquares, hb.norm_loopOperator_of_vacuum hcomm (nodup_orientedSteps i.1 i.2)
    ((mem_map_fst_orientedSteps i.1 i.2 e).2 he) (fun _ hy ↦
      (hb.loopOperator_vacuum_apply_ne_zero hC (nodup_orientedSteps r.1 r.2) hy).2 e
        (mt (mem_map_fst_orientedSteps r.1 r.2 e).1 he')), hb.norm_oriented_square hcomm r]

omit hC in
/-- Each square can be started with the given common edge. -/
theorem IsLinkBasis.exists_square_tail [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    ∃ m : List (((Fin D → ZMod L) × Fin D) × Bool),
      hb.loopOperator (orientedSteps i.1 i.2) = hb.loopOperator ((e, squareDirection i e) :: m) ∧
      (m.map Prod.fst).Nodup ∧ (∀ f, f ∈ m.map Prod.fst ↔
        f ∈ (hypercubicSquares L D i.1).2.links ∧ f ≠ e) := by
  obtain ⟨m, h, -, hn, hm⟩ := hb.exists_cons_at_step (nodup_orientedSteps i.1 i.2)
    (mem_squareDirection he)
  exact ⟨m, h, hn, fun f ↦ by rw [hm, mem_map_fst_orientedSteps]⟩

variable [Nonempty n] [DecidableEq ι'] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D₀ ↔ X.trace = 0)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D₀ g * X = X * D₀ g) → X ∈ Set.range (Matrix.scalar n))

include hT hD0 hcomm

/-- Distribution of the electric energy on a parallel common edge. -/
theorem IsLinkBasis.twoSquares_parallel [μ.IsMulLeftInvariant] (hL : 3 ≤ L)
    {i r : PlaquetteIndex L D × Bool} (hir : i.1 ≠ r.1)
    {e : (Fin D → ZMod L) × Fin D} (hi : e ∈ (hypercubicSquares L D i.1).2.links)
    (hr : e ∈ (hypercubicSquares L D r.1).2.links)
    (hd : squareDirection i e = squareDirection r e) :
    let ψ := hb.twoSquares i r
    let A := antisymmetricCasimir (Fintype.card n)
    (∀ x, ψ x ≠ 0 → ev (x e) = A ∨ ev (x e) = A + 2) ∧
      ⟪ψ, cut {x | ev (x e) = A} ψ⟫_ℂ = (2 : ℂ)⁻¹ * (1 - (Fintype.card n : ℂ)⁻¹) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨l, hl, hln, hlm⟩ := hb.exists_square_tail hi
  obtain ⟨q, hq, -, hqm⟩ := hb.exists_square_tail hr
  have h1 : e ∉ l.map Prod.fst := fun h ↦ ((hlm _).1 h).2 rfl
  have h2 : e ∉ q.map Prod.fst := fun h ↦ ((hqm _).1 h).2 rfl
  obtain ⟨f, hf, hf'⟩ := exists_edge_outside hL hir
  have h3 := (hlm f).2 ⟨hf, fun he ↦ hf' (he ▸ hr)⟩
  have h4 : f ∉ q.map Prod.fst := fun h ↦ hf' ((hqm _).1 h).1
  have h5 := hb.norm_oriented_square hcomm r
  have h6 := hb.norm_twoSquares hC hcomm hL hir
  rw [← hd] at hq
  rw [hq] at h5
  dsimp only [twoSquares] at h6 ⊢
  rw [hl, hq] at h6 ⊢
  exact ⟨fun _ h ↦ hb.support_parallel_loops hT hD0 h1 h2 h,
    hb.inner_cut_parallel_loops hT hD0 h1 h2 hln h3 h4 h5 h6⟩

omit hC in
/-- Distribution of the electric energy on an oppositely traversed common edge. -/
theorem IsLinkBasis.twoSquares_opposite [μ.IsMulLeftInvariant] (hL : 3 ≤ L)
    {i r : PlaquetteIndex L D × Bool} (hir : i.1 ≠ r.1)
    {e : (Fin D → ZMod L) × Fin D}
    (he : (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D r.1).2.links = {e})
    (hd : squareDirection i e ≠ squareDirection r e) :
    let ψ := hb.twoSquares i r
    (∀ x, ψ x ≠ 0 → x e = o ∨ ev (x e) = Fintype.card n) ∧
      ‖cut {x | x e = o} ψ‖ = (Fintype.card n : ℝ)⁻¹ := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨hi, hr⟩ := Finset.mem_inter.1 (he.symm ▸ Finset.mem_singleton_self e :
    e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D r.1).2.links)
  obtain ⟨l, hl, hln, hlm⟩ := hb.exists_square_tail hi
  obtain ⟨q, hq, hqn, hqm⟩ := hb.exists_square_tail hr
  have h1 : e ∉ l.map Prod.fst := fun h ↦ ((hlm _).1 h).2 rfl
  have h2 : e ∉ q.map Prod.fst := fun h ↦ ((hqm _).1 h).2 rfl
  obtain ⟨f, hf, hf'⟩ := exists_edge_outside hL hir
  have h3 := (hlm f).2 ⟨hf, fun h ↦ hf' (h ▸ hr)⟩
  have h4 : ((l ++ q).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hln, hqn, fun x hx y hy hxy ↦ ?_⟩
    subst y
    have h := Finset.mem_inter.2 ⟨((hlm x).1 hx).1, ((hqm x).1 hy).1⟩
    rw [he, Finset.mem_singleton] at h
    exact ((hlm x).1 hx).2 h
  have hd' : squareDirection r e = !squareDirection i e := by
    revert hd
    cases squareDirection i e <;> cases squareDirection r e <;> decide
  rw [hd'] at hq
  dsimp only [twoSquares]
  rw [hl, hq]
  exact ⟨fun _ h ↦ hb.loopOperator_mul_support_both hT hD0 h1 h2 h,
    hb.norm_cut_opposite_loops hT hD0 hcomm h1 h2 h4 h3⟩

omit hC hcomm in
/-- The neutral pair is supported on the vacuum and on configurations with
adjoint flux on every edge of the square. -/
theorem IsLinkBasis.twoSquares_neutral [Fact (1 < L)] (i : PlaquetteIndex L D × Bool)
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    let ψ := hb.twoSquares i (flipLoop i)
    cut {x | x e = o} ψ = ketL2 (fun _ ↦ o) ∧
    (∀ x, ψ x ≠ 0 → x = (fun _ ↦ o) ∨ ev (x e) = Fintype.card n) := by
  intro ψ
  have h : cut {x | x e = o} ψ = ketL2 (fun _ ↦ o) := by
    rw [show ψ = _ from hb.twoSquares_flipLoop i, hb.cut_loopOperator_star hT hD0
      (nodup_orientedSteps i.1 i.2) ((mem_map_fst_orientedSteps i.1 i.2 e).2 he)]
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨l, hl, -, hlm⟩ := hb.exists_square_tail he
  have h1 : e ∉ l.map Prod.fst := fun hn ↦ ((hlm _).1 hn).2 rfl
  have h2 : e ∉ (reverseSteps l).map Prod.fst := by rwa [map_fst_reverseSteps, List.mem_reverse]
  have h3 : x e = o ∨ ev (x e) = Fintype.card n := by
    rw [show ψ = _ from hb.twoSquares_flipLoop i, hl, hb.star_loopOperator_cons] at hx
    exact hb.loopOperator_mul_support_both hT hD0 h1 h2 hx
  rcases h3 with h3 | h3
  · left
    by_contra hn
    apply hx
    rw [← cut_apply_of_mem (B := {x | x e = o}) h3, h, ketL2_apply, ite_eq_right hn]
  exact .inr h3

omit hC hcomm in
theorem IsLinkBasis.twoSquares_neutral_apply [Fact (1 < L)] (i : PlaquetteIndex L D × Bool) :
    hb.twoSquares i (flipLoop i) (fun _ ↦ o) = 1 := by
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have h := (hb.twoSquares_neutral hT hD0 i he).1
  rw [← cut_apply_of_mem (B := {x | x e = o}) (x := fun _ ↦ o) (by rfl), h, ketL2_apply,
    ite_eq_left rfl]

omit hC hcomm in
theorem IsLinkBasis.energy_twoSquares_neutral [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i (flipLoop i) x ≠ 0)
    (hx' : x ≠ (fun _ ↦ o)) (a : ℝ) :
    ∑ e, a * ev (x e) = 4 * a * Fintype.card n := by
  rw [← Finset.sum_subset (Finset.subset_univ (hypercubicSquares L D i.1).2.links)
    (fun e _ he ↦ by rw [hb.twoSquares_outside hx he he, hb.ev_vacuum, mul_zero]),
    Finset.sum_congr rfl fun e he ↦ by
      rw [((hb.twoSquares_neutral hT hD0 i he).2 x hx).resolve_left hx'],
    Finset.sum_const, card_links_hypercubicSquares, nsmul_eq_mul]
  push_cast
  ring

omit hC hcomm in
/-- The neutral pairs on distinct squares have just one common electric
configuration. Its contribution has the sign of the vacuum denominator. -/
theorem IsLinkBasis.resolventForm_neutral_distinct [NeZero L] (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool}
    (hij : i.1 ≠ j.1) (a ε : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) ε (hb.twoSquares i (flipLoop i))
      (hb.twoSquares j (flipLoop j)) = ((-ε⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨e, hi, hj⟩ := exists_edge_outside hL hij
  rw [resolventForm, tsum_eq_single (fun _ ↦ o) fun x hx ↦ ?_]
  · simp [hb.twoSquares_neutral_apply hT hD0, hb.ev_vacuum]
  by_cases hz : hb.twoSquares j (flipLoop j) x = 0
  · rw [hz, mul_zero, mul_zero]
  have h := hb.twoSquares_outside hz hj hj
  have h0 : hb.twoSquares i (flipLoop i) x = 0 := by
    rw [← cut_apply_of_mem (B := {x | x e = o}) h, (hb.twoSquares_neutral hT hD0 i hi).1,
      ketL2_apply, ite_eq_right hx]
  simp [h0]

omit hT hD0 hcomm [Nonempty n] [DecidableEq ι'] in
theorem IsLinkBasis.energy_twoSquares_disjoint [Fact (1 < L)]
    {i r : PlaquetteIndex L D × Bool}
    (he : Disjoint (hypercubicSquares L D i.1).2.links (hypercubicSquares L D r.1).2.links)
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i r x ≠ 0) (a : ℝ) :
    ∑ e, a * ev (x e) = 8 * a * C := by
  rw [hb.energy_twoSquares hC hx a]
  rw [he.symmDiff_eq_sup, Finset.card_union_of_disjoint he,
    card_links_hypercubicSquares, card_links_hypercubicSquares,
    Finset.disjoint_iff_inter_eq_empty.1 he, Finset.sum_empty]
  push_cast
  ring

omit hT hD0 hcomm [Nonempty n] [DecidableEq ι'] in
theorem IsLinkBasis.energy_twoSquares_shared [Fact (1 < L)]
    {i r : PlaquetteIndex L D × Bool} {e : (Fin D → ZMod L) × Fin D}
    (he : (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D r.1).2.links = {e})
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i r x ≠ 0) (a : ℝ) :
    ∑ f, a * ev (x f) = 6 * a * C + a * ev (x e) := by
  let S := (hypercubicSquares L D i.1).2.links
  let U := (hypercubicSquares L D r.1).2.links
  have h1 : S ∪ U = S ∆ U ∪ S ∩ U := (symmDiff_sup_inf _ _).symm
  have h2 : (S ∆ U).card = 6 := by
    have h := Finset.card_union_add_card_inter S U
    rw [h1, Finset.card_union_of_disjoint (disjoint_symmDiff_inf _ _), he,
      Finset.card_singleton, card_links_hypercubicSquares, card_links_hypercubicSquares] at h
    omega
  rw [hb.energy_twoSquares hC hx a]
  rw [h2, he, Finset.sum_singleton]
  push_cast
  ring

end LGT.YangMills
