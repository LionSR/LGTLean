/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopContractions
import LGTLean.Models.YangMills.PlaquetteSelection
import LGTLean.Models.YangMills.SquareExchange

/-!
# States of two squares and the electric energy on a common link

*Setting.* A compact gauge group acts through its defining representation `D₀`, by unitary `N × N`
matrices. On the torus `(ℤ/L)^D` the states are the square-summable functions of the labels of the
links, for an eigenbasis `b` of the electric energy `E²` of one link with the eigenvalues `ev` and
the constant function `b o` (`IsLinkBasis`). For an oriented square `i = (p, s)`, a plaquette `p`
with an orientation `s`, `W_i = hb.loopOperator (orientedSteps p s)` is the trace of the link
variables around it, and `twoSquares i r = W_i W_r 1`, where `1` is the state without flux.

For `L ≥ 3` squares on two different plaquettes have at most one common link. The colour matrices
`T` are normalized by `tr (T_a T_b) = δ_ab / 2`, the group has the Lie algebra of `SU(N)`, only
scalar matrices commute with `D₀`, and `C` is the value of `E²` on the defining representation. The
file computes the norm of `W_i W_r 1` and the distribution of its electric energy, for squares `i`
and `r` on different plaquettes.

* On a link of exactly one of the two squares `E²` has the value `C`, and off both squares the value
  zero.
* If both run through the common link in the same direction, `E²` has there the values
  `A = (N + 1) (N - 2) / N` (antisymmetric) and `A + 2` (symmetric), and the weight of `A` is
  `(1 - 1/N) / 2`.
* If they run in opposite directions, the link is without flux or has the adjoint value `N`, and the
  part without flux has the norm `1 / N`.
* `W_i W_i† 1` is the state without flux plus states with the adjoint value on all four links.

These numbers determine the second order of the one-glueball energies.

## Main results

* `LGT.YangMills.IsLinkBasis.norm_twoSquares`: `‖W_i W_r 1‖ = 1` for different plaquettes.
* `LGT.YangMills.IsLinkBasis.twoSquares_parallel`, `LGT.YangMills.IsLinkBasis.twoSquares_opposite`,
  `LGT.YangMills.IsLinkBasis.twoSquares_neutral`: the three distributions above.
* `LGT.YangMills.IsLinkBasis.resolventForm_neutral_distinct`: the matrix element of the resolvent
  between `W_i W_i† 1` and `W_j W_j† 1`.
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

/-- For `L ≥ 3` a square has a link that does not belong to a given other square. -/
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


/-- The two Wilson loops commute: `W_i W_r 1 = W_r W_i 1`. -/
theorem IsLinkBasis.twoSquares_comm (i r : PlaquetteIndex L D × Bool) :
    hb.twoSquares i r = hb.twoSquares r i :=
  DFunLike.congr_fun (hb.commute_loopOperator (orientedSteps i.1 i.2)
    (orientedSteps r.1 r.2)).eq (ketL2 fun _ ↦ o)

theorem IsLinkBasis.twoSquares_flipDir (i : PlaquetteIndex L D × Bool) :
    hb.twoSquares i (flipDir i) = hb.loopOperator (orientedSteps i.1 i.2)
      (star (hb.loopOperator (orientedSteps i.1 i.2)) (ketL2 fun _ ↦ o)) := by
  rw [twoSquares, orientedSteps_flipDir, hb.star_loopOperator]

/-- In the state `W_i W_r 1` every link outside the two squares is without flux. -/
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

/-- In the state `W_i W_r 1` a link of the square `i` that is not in the square `r` has the electric
energy `C` of the defining representation. -/
theorem IsLinkBasis.twoSquares_private [Fact (1 < L)] {i r : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i r x ≠ 0)
    {e : (Fin D → ZMod L) × Fin D} (hi : e ∈ (hypercubicSquares L D i.1).2.links)
    (hr : e ∉ (hypercubicSquares L D r.1).2.links) : ev (x e) = C :=
  hb.loopOperator_support_mem hC (nodup_orientedSteps i.1 i.2)
    ((mem_map_fst_orientedSteps i.1 i.2 e).2 hi) (fun _ hy ↦
      (hb.loopOperator_vacuum_apply_ne_zero hC (nodup_orientedSteps r.1 r.2) hy).2 e
        (mt (mem_map_fst_orientedSteps r.1 r.2 e).1 hr)) hx

/-- On the support of `W_i W_r 1` the electric energy is `a C` for every link that lies in exactly
one of the squares, plus the energy of the common links. -/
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
/-- The state `W_i 1` of one square has norm one, if only the scalar matrices commute with the
defining representation. -/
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

/-- For `L ≥ 3` and two squares on different plaquettes the state `W_i W_r 1` has norm one, even if
they have a common link. -/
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
/-- The closed path around a square can be started at any of its links `e`: `W_i` is the loop
operator of `e` followed by the three other links, each visited once. -/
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

/-- **Two squares that run through a common link in the same direction.** On this link the state
`ψ = W_i W_r 1` has the electric energies `A = (N + 1) (N - 2) / N` and `A + 2` only, and the part
`P ψ` of energy `A` has `⟨ψ, P ψ⟩ = (1 - 1/N) / 2`. -/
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
/-- **Two squares that run through their only common link in opposite directions.** On this link the
state `W_i W_r 1` is without flux or has the electric energy `N`, and its part without flux on the
link has the norm `1 / N`. -/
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
/-- The product of a square and its reversal: the part of `W_i W_i† 1` without flux on a link of the
square is the state `1`, and every other configuration of its support has the electric energy `N` on
this link. -/
theorem IsLinkBasis.twoSquares_neutral [Fact (1 < L)] (i : PlaquetteIndex L D × Bool)
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    let ψ := hb.twoSquares i (flipDir i)
    cut {x | x e = o} ψ = ketL2 (fun _ ↦ o) ∧
    (∀ x, ψ x ≠ 0 → x = (fun _ ↦ o) ∨ ev (x e) = Fintype.card n) := by
  intro ψ
  have h : cut {x | x e = o} ψ = ketL2 (fun _ ↦ o) := by
    rw [show ψ = _ from hb.twoSquares_flipDir i, hb.cut_loopOperator_star hT hD0
      (nodup_orientedSteps i.1 i.2) ((mem_map_fst_orientedSteps i.1 i.2 e).2 he)]
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨l, hl, -, hlm⟩ := hb.exists_square_tail he
  have h1 : e ∉ l.map Prod.fst := fun hn ↦ ((hlm _).1 hn).2 rfl
  have h2 : e ∉ (reverseSteps l).map Prod.fst := by rwa [map_fst_reverseSteps, List.mem_reverse]
  have h3 : x e = o ∨ ev (x e) = Fintype.card n := by
    rw [show ψ = _ from hb.twoSquares_flipDir i, hl, hb.star_loopOperator_cons] at hx
    exact hb.loopOperator_mul_support_both hT hD0 h1 h2 hx
  rcases h3 with h3 | h3
  · left
    by_contra hn
    apply hx
    rw [← cut_apply_of_mem (B := {x | x e = o}) h3, h, ketL2_apply, ite_eq_right hn]
  exact .inr h3

omit hC hcomm in
/-- The coefficient of the state without flux in `W_i W_i† 1` is one. -/
theorem IsLinkBasis.twoSquares_neutral_apply [Fact (1 < L)] (i : PlaquetteIndex L D × Bool) :
    hb.twoSquares i (flipDir i) (fun _ ↦ o) = 1 := by
  obtain ⟨e, he⟩ : (hypercubicSquares L D i.1).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have h := (hb.twoSquares_neutral hT hD0 i he).1
  rw [← cut_apply_of_mem (B := {x | x e = o}) (x := fun _ ↦ o) (by rfl), h, ketL2_apply,
    ite_eq_left rfl]

omit hC hcomm in
/-- On the support of `W_i W_i† 1` every configuration with flux has the total electric energy
`4 a N`. -/
theorem IsLinkBasis.energy_twoSquares_neutral [Fact (1 < L)] {i : PlaquetteIndex L D × Bool}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.twoSquares i (flipDir i) x ≠ 0)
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
/-- For `L ≥ 3` and different plaquettes `i, j` the supports of `W_i W_i† 1` and `W_j W_j† 1` have
only the configuration without flux in common. Hence `⟨W_i W_i† 1, (H₀ - ε)⁻¹ W_j W_j† 1⟩ = -1 / ε`
for the electric energy `H₀`. -/
theorem IsLinkBasis.resolventForm_neutral_distinct [NeZero L] (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool}
    (hij : i.1 ≠ j.1) (a ε : ℝ) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) ε (hb.twoSquares i (flipDir i))
      (hb.twoSquares j (flipDir j)) = ((-ε⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨e, hi, hj⟩ := exists_edge_outside hL hij
  rw [resolventForm, tsum_eq_single (fun _ ↦ o) fun x hx ↦ ?_]
  · simp [hb.twoSquares_neutral_apply hT hD0, hb.ev_vacuum]
  by_cases hz : hb.twoSquares j (flipDir j) x = 0
  · rw [hz, mul_zero, mul_zero]
  have h := hb.twoSquares_outside hz hj hj
  have h0 : hb.twoSquares i (flipDir i) x = 0 := by
    rw [← cut_apply_of_mem (B := {x | x e = o}) h, (hb.twoSquares_neutral hT hD0 i hi).1,
      ketL2_apply, ite_eq_right hx]
  simp [h0]

omit hT hD0 hcomm [Nonempty n] [DecidableEq ι'] in
/-- For squares without a common link the electric energy of `W_i W_r 1` is `8 a C`. -/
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
/-- For squares with the single common link `e` the electric energy of `W_i W_r 1` is `6 a C` plus
the energy of `e`. -/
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
