/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.BlockTerms
import LGTLean.Examples.WegnerDual.NearbyPlaquettes
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# The gap of the deformed `ℤ_N` gauge theory with Wegner duality

arXiv:2409.10612 states that the deformed `ℤ₂` gauge theory in `3 + 1` dimensions is gapped at the
point of its deformation where the ground space has dimension `2³ + 1` (Section
`sec:3d-proofofgap-martingale`, by the martingale method; Appendix `sec:3d-delta`), and in Section
`sec:discuss` that for `ℤ_N` there is a similar point. `hasEigenvalue_hamiltonian` proves the gap
for the Hamiltonian of `LGTLean.Examples.WegnerDual.GroundSpace`: for every `N ≥ 2` and all extents
at least `6`, every nonzero eigenvalue of `hamiltonian L N` is at least `1 / (5250 * 18 ^ 28)`. The
constant does not depend on `N` or on the extents, and is far from optimal. For the clock-like
Hamiltonian of arXiv:2512.04174 the bound depends on `N` (`hasEigenvalue_clockHamiltonian`).

**Proof.** The Hamiltonian is compared with the sum of the block terms `C_b Q_b` of
`LGTLean.Examples.WegnerDual.BlockTerms`, whose gap is `3/7`. The energy bounds this sum from above
(`sum_norm_blockTerm_le`), and the two kernels agree (`mem_ker_of_blockTerm_eq_zero`). The source
instead uses overlapping cubes and the projections on their local ground spaces; see
`docs/paper-gaps/gh24_wegner_gap.tex`.
-/

open Finset
open scoped InnerProductSpace ComplexOrder

namespace LGT.WegnerDual

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

lemma proj_range_apply {X : Type*} [AddCommGroup X] [Fintype X] (φ : ZMod N →+ X)
    (hφ : Function.Injective φ) (ψ : EuclideanSpace ℂ X) (σ : X) :
    proj φ.range ψ σ = (N : ℂ)⁻¹ * ∑ a, ψ (σ - φ a) := by
  classical
  let e : ZMod N ≃ φ.range := (φ.ofInjective hφ).toEquiv
  have h1 (i : Fintype φ.range) : @Fintype.card _ i = N := by rw [← Fintype.card_congr e, ZMod.card]
  have h2 (i : Fintype φ.range) : ∑ g ∈ @univ _ i, ψ (σ - g) = ∑ a, ψ (σ - φ a) :=
    (Fintype.sum_equiv e _ _ fun a ↦ rfl).symm
  rw [proj_apply, h1, h2]

variable (hL : ∀ i, 6 ≤ L i)
include hL

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma bdHom_injective (p : Fin 3 × CubicCells.TorusVertex L) : Function.Injective (bdHom N p) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  have h12 : p.1 + 1 ≠ p.1 + 2 := (by decide : ∀ d : Fin 3, d + 1 ≠ d + 2) p.1
  have h := congrFun ha (p.2, p.1 + 1)
  change bd _ _ p.2 a (p.2, p.1 + 1) = 0 at h
  rw [bd_left h12] at h
  simpa [(add_u_ne ((hL (p.1 + 2)).trans' (by omega)) p.2).symm] using h

/-- The contribution of one plaquette to a block term. -/
lemma norm_ind_source_sub_le (b : CubicCells.TorusVertex (half L))
    (p : Fin 3 × CubicCells.TorusVertex L)
    (ψ : EuclideanSpace ℂ (Conf L N)) : open Classical in
    ‖ind (source N b) (ψ - proj (bdHom N p).range ψ)‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ l : Link L, if blockOf l.1 = b + (u 0 + u 1) then
        bond l (p.1 + 1) (p.1 + 2) p.2 ψ.ofLp else 0 := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ (σ : Conf L N) : ‖(ψ - proj (bdHom N p).range ψ) σ‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ a : ZMod N, ‖ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)‖ ^ 2 := by
    have e : (ψ - proj (bdHom N p).range ψ) σ =
        (N : ℂ)⁻¹ * ∑ a : ZMod N, (ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)) := by
      rw [PiLp.sub_apply, proj_range_apply _ (bdHom_injective hL p), sum_sub_distrib, sum_const,
        card_univ, ZMod.card, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne N))]
      rfl
    have h1 := norm_sum_le (univ : Finset (ZMod N))
      fun a ↦ ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N)))
      (f := fun a ↦ ‖ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)‖)
    rw [card_univ, ZMod.card] at h2
    rw [e, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    calc _ ≤ ((N : ℝ)⁻¹) ^ 2 * (N * ∑ a : ZMod N,
          ‖ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2)
            (by positivity)
      _ = _ := by field_simp
  rw [norm_ind_sq]
  have key (σ : Conf L N) : (if σ ∈ source N b then ‖(ψ - proj (bdHom N p).range ψ) σ‖ ^ 2 else 0) ≤
      (N : ℝ)⁻¹ * ∑ l : Link L, if blockOf l.1 = b + (u 0 + u 1) then ∑ a : ZMod N,
        if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)‖ ^ 2 else 0 := by
    have hnn (l : Link L) : 0 ≤ if blockOf l.1 = b + (u 0 + u 1) then ∑ a : ZMod N,
        if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd (p.1 + 1) (p.1 + 2) p.2 a)‖ ^ 2 else 0 := by
      split_ifs
      · simp
      · positivity
      · rfl
    split_ifs with h
    · obtain ⟨l, hl, hσ⟩ := h
      refine (hJ σ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine le_trans ?_ (single_le_sum (fun l _ ↦ hnn l) (mem_univ l))
      simp [hl, hσ]
    · exact mul_nonneg (by positivity) (sum_nonneg fun l _ ↦ hnn l)
  refine (sum_le_sum fun σ _ ↦ key σ).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · rw [sum_comm]; rfl
  · simp

/-- The square norm of a block term. -/
lemma norm_blockTerm_le (b : CubicCells.TorusVertex (half L)) (ψ : EuclideanSpace ℂ (Conf L N)) :
    open Classical in ‖(ind (source N b) * blockProj N b) ψ‖ ^ 2 ≤
      ∑ p : Fin 3 × CubicCells.TorusVertex L, if blockOf p.2 = b then
        ‖ind (source N b) (ψ - proj (bdHom N p).range ψ)‖ ^ 2 else 0 := by
  classical
  have hle (p : Fin 3 × CubicCells.TorusVertex L) (hp : blockOf p.2 = b) :
      (bdHom N p).range ≤ blockGroup N b :=
    Finset.le_sup (f := fun p ↦ (bdHom N p).range) (mem_filter.2 ⟨mem_univ p, hp⟩)
  have h := (norm_ind_sub_proj_sup_le (fun p ↦ (bdHom N p).range)
    ({p | blockOf p.2 = b} : Finset (Fin 3 × CubicCells.TorusVertex L)) (source N b) (fun p hp ↦
      ind_proj_comm fun _ hg σ ↦ sub_mem_source_iff hL (not_touch_self hL b)
        (hle p (mem_filter.1 hp).2 hg) σ) ψ).2
  rw [sum_filter] at h
  convert h using 3
  rw [Module.End.mul_apply, blockProj, blockGroup]; rfl

omit [∀ i, NeZero (L i)] in
/-- A link in the source of the block of a plaquette is at a bounded distance from it. -/
lemma exists_offset {x r : CubicCells.TorusVertex L} (h : blockOf x = blockOf r + (u 0 + u 1)) :
    ∃ t : Fin 5 × Fin 5 × Fin 5, x = r + ((t.1 + 1 : ℕ) • u 0 + (t.2.1 + 1 : ℕ) • u 1 +
      (t.2.2 : ℕ) • u 2 - 2 • u 2) := by
  have h1 (j : Fin 3) : 2 * half L j ≤ L j := by simp only [half]; omega
  have h1' (j : Fin 3) : L j ≤ 2 * half L j + 1 := by simp only [half]; omega
  have h2 (j : Fin 3) : 2 ≤ half L j := by have := hL j; simp only [half]; omega
  have e01 : (0 : Fin 3) ≠ 1 := by decide
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  have e10 : (1 : Fin 3) ≠ 0 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  have e20 : (2 : Fin 3) ≠ 0 := by decide
  have e21 : (2 : Fin 3) ≠ 1 := by decide
  have b0 : block (half L 0) (x 0) = block (half L 0) (r 0) + 1 := by
    have := congrFun h 0
    simpa only [blockOf, Pi.add_apply, u_same, u_ne e01, add_zero] using this
  have b1 : block (half L 1) (x 1) = block (half L 1) (r 1) + 1 := by
    have := congrFun h 1
    simpa only [blockOf, Pi.add_apply, u_same, u_ne e10, zero_add] using this
  have b2 : block (half L 2) (x 2) = block (half L 2) (r 2) := by
    have := congrFun h 2
    simpa only [blockOf, Pi.add_apply, u_ne e20, u_ne e21, add_zero] using this
  obtain ⟨i, hi, h3⟩ := block_next (h1 0) (h1' 0) (h2 0) b0
  obtain ⟨j, hj, h4⟩ := block_next (h1 1) (h1' 1) (h2 1) b1
  obtain ⟨k, hk, h5⟩ := block_same (h1 2) (h1' 2) (h2 2) b2
  refine ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), funext fun d ↦ ?_⟩
  have hd : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases hd d with rfl | rfl | rfl
  · rw [h3]; simp [u_ne e01, u_ne e02]
  · rw [h4]; simp [u_ne e10, u_ne e12]
  · simp [u_ne e20, u_ne e21]
    linear_combination h5

/-- **The block terms are bounded by the energy.** -/
lemma sum_norm_blockTerm_le [∀ i, NeZero (half L i)] (hN : 2 ≤ N)
    (ψ : EuclideanSpace ℂ (Conf L N)) :
    ∑ b, ‖(ind (source N b) * blockProj N b) ψ‖ ^ 2 ≤
      (N : ℝ)⁻¹ * (1125 * 18 ^ 28 * bonds L N ψ.ofLp) := by
  classical
  set f : Link L → Fin 3 × CubicCells.TorusVertex L → ℝ := fun l p ↦
      bond l (p.1 + 1) (p.1 + 2) p.2 ψ.ofLp with hf
  have hfnn (l p) : 0 ≤ f l p := bond_nonneg _ _ _ _ _
  let off (t : Fin 5 × Fin 5 × Fin 5) : CubicCells.TorusVertex L :=
      (t.1 + 1 : ℕ) • u 0 + (t.2.1 + 1 : ℕ) • u 1 +
      (t.2.2 : ℕ) • u 2 - 2 • u 2
  -- the sum over the pairs of a link and a plaquette
  have h1 (b : CubicCells.TorusVertex (half L)) : ‖(ind (source N b) * blockProj N b) ψ‖ ^ 2 ≤
      ∑ p : Fin 3 × CubicCells.TorusVertex L, if blockOf p.2 = b then (N : ℝ)⁻¹ * ∑ l : Link L,
        if blockOf l.1 = blockOf p.2 + (u 0 + u 1) then f l p else 0 else 0 := by
    refine (norm_blockTerm_le hL b ψ).trans (sum_le_sum fun p _ ↦ ?_)
    split_ifs with h
    · subst h; exact norm_ind_source_sub_le hL _ p ψ
    · rfl
  have h2 (p : Fin 3 × CubicCells.TorusVertex L) : (∑ l : Link L,
      if blockOf l.1 = blockOf p.2 + (u 0 + u 1) then f l p else 0) ≤
      ∑ d : Fin 3, ∑ t, f (p.2 + off t, d) p := by
    rw [Fintype.sum_prod_type_right]
    refine sum_le_sum fun d _ ↦ ?_
    calc _ ≤ ∑ x : CubicCells.TorusVertex L, ∑ t, if x = p.2 + off t then f (x, d) p else 0 := by
          refine sum_le_sum fun x _ ↦ ?_
          have hnn (t) : 0 ≤ if x = p.2 + off t then f (x, d) p else 0 := by
            split_ifs
            exacts [hfnn _ _, le_rfl]
          split_ifs with h
          · obtain ⟨t, ht⟩ := exists_offset hL h
            refine le_trans ?_ (single_le_sum (fun t _ ↦ hnn t) (mem_univ t))
            rw [ite_eq_left ht]
          · exact sum_nonneg fun t _ ↦ hnn t
      _ = _ := by rw [sum_comm]; simp
  have h3 (d d' : Fin 3) (t : Fin 5 × Fin 5 × Fin 5) :
      ∑ r, f (r + off t, d) (d', r) ≤ 18 ^ 28 * bonds L N ψ.ofLp := by
    have hd : d' + 1 ≠ d' + 2 := (by decide : ∀ d : Fin 3, d + 1 ≠ d + 2) d'
    have h := (cost_of_offset (N := N) hN hL (off t, d) (r := 0) t.1.2 t.2.1.2 t.2.2.2
      (by simp [off, u_ne (show (0 : Fin 3) ≠ 1 by decide), u_ne (show (0 : Fin 3) ≠ 2 by decide)])
      (by simp [off, u_ne (show (1 : Fin 3) ≠ 0 by decide), u_ne (show (1 : Fin 3) ≠ 2 by decide)])
      (by simp [off, u_ne (show (2 : Fin 3) ≠ 0 by decide), u_ne (show (2 : Fin 3) ≠ 1 by decide)])
      hd).2 ψ.ofLp
    simpa only [zero_add, add_comm (off t)] using h
  calc _ ≤ ∑ b, ∑ p : Fin 3 × CubicCells.TorusVertex L, if blockOf p.2
      = b then (N : ℝ)⁻¹ * ∑ l : Link L,
        if blockOf l.1 = blockOf p.2 + (u 0 + u 1) then f l p else 0 else 0 :=
        sum_le_sum fun b _ ↦ h1 b
    _ = (N : ℝ)⁻¹ * ∑ p : Fin 3 × CubicCells.TorusVertex L, ∑ l : Link L,
        if blockOf l.1 = blockOf p.2 + (u 0 + u 1) then f l p else 0 := by
        rw [sum_comm, mul_sum]; simp
    _ ≤ (N : ℝ)⁻¹ * ∑ p : Fin 3 × CubicCells.TorusVertex L, ∑ d : Fin 3, ∑ t, f (p.2 + off t,
        d) p :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ h2 p) (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ d' : Fin 3, ∑ d : Fin 3, ∑ t, ∑ r, f (r + off t, d) (d', r) := by
        rw [Fintype.sum_prod_type]
        congr 1
        refine sum_congr rfl fun d' _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun d _ ↦ sum_comm
    _ ≤ (N : ℝ)⁻¹ * ∑ _d' : Fin 3, ∑ _d : Fin 3, ∑ _t : Fin 5 × Fin 5 × Fin 5,
          18 ^ 28 * bonds L N ψ.ofLp :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun d' _ ↦ sum_le_sum fun d _ ↦ sum_le_sum fun t _ ↦
          h3 d d' t) (by positivity)
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### The kernels -/

omit hL in
/-- The value of `ψ` does not change under multiples of the boundary of a plaquette, on the
configurations which are not zero at the link `l`. -/
def Fixes (ψ : Conf L N → ℂ) (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) : Prop :=
  ∀ (σ : Conf L N) (a : ZMod N), σ l ≠ 0 → ψ (σ - bd μ ν r a) = ψ σ

omit [∀ i, NeZero (L i)] [NeZero N] hL in
lemma Fixes.trans [Nontrivial (ZMod N)] {ψ : Conf L N → ℂ} {l l' : Link L}
    {μ ν μ' ν' : Fin 3} {r r' : CubicCells.TorusVertex L} (h' : Fixes ψ l μ' ν' r')
        (h : Fixes ψ l' μ ν r)
    (hl' : ∀ a : ZMod N, a ≠ 0 → bd μ' ν' r' a l' ≠ 0) (hl : ∀ a : ZMod N, bd μ ν r a l = 0) :
    Fixes ψ l μ ν r := by
  intro σ a hσ
  by_cases h0 : σ l' = 0
  · obtain ⟨b, hb⟩ := exists_ne (0 : ZMod N)
    rw [← h' (σ - bd μ ν r a) b (by rw [Pi.sub_apply, hl, sub_zero]; exact hσ), sub_right_comm,
      h (σ - bd μ' ν' r' b) a (by rw [Pi.sub_apply, h0, zero_sub]; exact neg_ne_zero.2 (hl' b hb)),
      h' σ b hσ]
  · exact h σ a h0

omit [∀ i, NeZero (L i)] [NeZero N] in
/-- If `ψ` is annihilated by the block terms, every plaquette may be added in the presence of
every link not contained in it. -/
lemma fixes_of_blocks (hN : 2 ≤ N) {ψ : Conf L N → ℂ}
    (hψ : ∀ (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L), μ ≠ ν →
      blockOf l.1 = blockOf r + (u 0 + u 1) → Fixes ψ l μ ν r)
    (l : Link L) {μ ν : Fin 3} (hμν : μ ≠ ν) (r : CubicCells.TorusVertex L) (hl : ∀ a : ZMod N,
        bd μ ν r a l = 0) :
    Fixes ψ l μ ν r := by
  have : Fact (1 < N) := ⟨hN⟩
  have hL1 (i : Fin 3) : Fact (1 < L i) := ⟨(hL i).trans' (by omega)⟩
  have hz (i : Fin 3) : NeZero (half L i) := ⟨by have := hL i; simp only [half]; omega⟩
  -- the blocks all of whose plaquettes may be added
  let S : CubicCells.TorusVertex (half L) → Prop := fun a ↦
      ∀ (μ ν : Fin 3) (r : CubicCells.TorusVertex L), μ ≠ ν → blockOf r = a →
    (∀ c : ZMod N, bd μ ν r c l = 0) → Fixes ψ l μ ν r
  have hstep (a a' : CubicCells.TorusVertex (half L)) (h : Touch a' a) (ha : S a) : S a' := by
    intro μ ν r hμν hr hl
    obtain ⟨i, x, hx⟩ := exists_layer hL h
    obtain ⟨j, hji, -⟩ := exists_third i i
    obtain ⟨k, hki, hkj⟩ := exists_third i j
    obtain ⟨y, hyk, hyi, hy⟩ : ∃ y : CubicCells.TorusVertex L, y k ≠ l.1 k ∧ y i = x i ∧
        ∀ j, j ≠ i → y j = x j ∨ y j = x j + 1 := by
      by_cases hk : x k = l.1 k
      · refine ⟨x + u k, by simp [hk], by simp [u_ne hki.symm], fun j _ ↦ ?_⟩
        by_cases hj : j = k
        · subst hj; right; simp
        · left; simp [u_ne hj]
      · exact ⟨x, hk, rfl, fun j _ ↦ Or.inl rfl⟩
    obtain ⟨h1, h2⟩ := hx y hy hyi
    have hclean (c : ZMod N) : bd i j y c l = 0 := by
      have e1 (d : Fin 3) : l ≠ (y, d) := fun h' ↦ hyk (by rw [h'])
      have e2 (d : Fin 3) : l ≠ (y + u i, d) := fun h' ↦ hyk (by rw [h']; simp [u_ne hki])
      have e3 (d : Fin 3) : l ≠ (y + u j, d) := fun h' ↦ hyk (by rw [h']; simp [u_ne hkj])
      rw [bd_apply]; simp [e1, e2, e3]
    refine (ha i j y hji.symm h1 hclean).trans (hψ (y + u i, j) μ ν r hμν (by rw [h2, hr]))
      (fun c hc ↦ ?_) hl
    rw [bd_layer hL hji rfl]; simpa using hc
  have hbase : S (blockOf l.1 - (u 0 + u 1)) := fun μ ν r hμν hr _ ↦
    hψ l μ ν r hμν (by rw [hr, sub_add_cancel])
  have hshift (g : CubicCells.TorusVertex (half L)) (hg : ∀ a,
      S a → S (a + g)) (n : ℕ) (a) (ha : S a) :
      S (a + n • g) := by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact hg _ ih
  have g0 := hshift (-u 0) fun a ↦ hstep a _ (Or.inr ⟨1, by abel⟩)
  have g1 := hshift (-u 1) fun a ↦ hstep a _ (Or.inr ⟨0, by abel⟩)
  have g2 := hshift (-(u 0 + u 1) + u 2) fun a ↦ hstep a _ (Or.inr ⟨2, by abel⟩)
  have hall (t : CubicCells.TorusVertex (half L)) : S t := by
    set a := blockOf l.1 - (u 0 + u 1) with ha
    set n := (t 2 - a 2).val with hn
    have h := g1 (-(t 1 - a 1) - n).val _ (g0 (-(t 0 - a 0) - n).val _ (g2 n a hbase))
    convert h using 1
    funext d
    have hd : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
    have e01 : (0 : Fin 3) ≠ 1 := by decide
    have e02 : (0 : Fin 3) ≠ 2 := by decide
    have e10 : (1 : Fin 3) ≠ 0 := by decide
    have e12 : (1 : Fin 3) ≠ 2 := by decide
    have e20 : (2 : Fin 3) ≠ 0 := by decide
    have e21 : (2 : Fin 3) ≠ 1 := by decide
    rcases hd d with rfl | rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, u_same, u_ne e01, u_ne e02]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, u_same, u_ne e10, u_ne e12]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, u_same, u_ne e20, u_ne e21]
      simp only [nsmul_eq_mul, hn, ZMod.natCast_zmod_val]
      ring
  exact hall _ μ ν r hμν rfl hl

/-- A function annihilated by all block terms is annihilated by the Hamiltonian. -/
lemma mem_ker_of_blockTerm_eq_zero (hN : 2 ≤ N) {ψ : EuclideanSpace ℂ (Conf L N)}
    (h : ∀ b, (ind (source N b) * blockProj N b) ψ = 0) :
    ψ.ofLp ∈ LinearMap.ker (hamiltonian L N) := by
  classical
  have hfix (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (hμν : μ ≠ ν)
      (hl : blockOf l.1 = blockOf r + (u 0 + u 1)) : Fixes ψ.ofLp l μ ν r := by
    intro σ a hσ
    have h1 (τ : Conf L N) (hτ : τ ∈ source N (blockOf r)) :
        ψ τ = proj (blockGroup N (blockOf r)) ψ τ := by
      have := congrArg (fun φ : EuclideanSpace ℂ (Conf L N) ↦ φ τ) (h (blockOf r))
      simp only [Module.End.mul_apply, ind_apply, ite_eq_left hτ] at this
      exact sub_eq_zero.1 this
    have hg := bd_mem_blockGroup (N := N) hμν r a
    have hs : σ ∈ source N (blockOf r) := ⟨l, hl, hσ⟩
    rw [h1 _ ((sub_mem_source_iff hL (not_touch_self hL _) hg σ).2 hs), proj_sub _ _ hg, ← h1 σ hs]
  refine mem_ker_hamiltonian.2 ?_
  rintro σ _ ⟨μ, ν, r, a, l, hμν, hp, hσ, rfl⟩
  have := fixes_of_blocks hL hN hfix l hμν r (fun a ↦ bd_third hp.1 hp.2.1 r l.1 a) σ (-a) hσ
  rw [bd_neg, sub_neg_eq_add] at this
  exact this.symm

/-! ### The Hamiltonian on the Hilbert space -/

omit hL in
variable (L N) in
/-- The Hamiltonian on the Hilbert space of square-summable wave functions. -/
noncomputable def hamiltonianE : Module.End ℂ (EuclideanSpace ℂ (Conf L N)) :=
  open Classical in ∑ l : Link L, ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L,
      if Perp l (d + 1) (d + 2) r then
    ind {σ | σ l ≠ 0} * (1 - proj (bdHom N (d, r)).range) else 0

lemma hamiltonianE_apply (ψ : EuclideanSpace ℂ (Conf L N)) :
    (hamiltonianE L N ψ).ofLp = hamiltonian L N ψ.ofLp := by
  classical
  funext σ
  simp only [hamiltonianE, hamiltonian, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun d _ ↦ sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · rw [Module.End.mul_apply, ind_apply, term, Module.End.mul_apply, projX_apply, projB_apply,
      LinearMap.sub_apply, PiLp.sub_apply, proj_range_apply _ (bdHom_injective hL _)]
    by_cases h : σ l = 0
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left (show σ ∈ {σ : Conf L N | σ l ≠ 0} from h)]; rfl
  · rfl

omit hL in
lemma hamiltonianE_isSymmetric : (hamiltonianE L N).IsSymmetric := by
  classical
  refine LinearMap.isSymmetric_sum _ fun l _ ↦ LinearMap.isSymmetric_sum _ fun d _ ↦
    LinearMap.isSymmetric_sum _ fun r _ ↦ ?_
  split_ifs with h
  · have hP := proj_isSymmetricProjection (bdHom N (d, r)).range
    have hQ : (1 - proj (bdHom N (d, r)).range).IsSymmetric := fun x y ↦ by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hP.isSymmetric]
      rfl
    have hc : Commute (ind {σ : Conf L N | σ l ≠ 0}) (1 - proj (bdHom N (d, r)).range) := by
      refine (Commute.one_right _).sub_right (ind_proj_comm ?_)
      rintro _ ⟨a, rfl⟩ σ
      have h0 : bdHom N (d, r) a l = 0 := bd_third h.1 h.2.1 r l.1 a
      simp [h0]
    intro x y
    rw [Module.End.mul_apply, (ind_isSymmetricProjection _).isSymmetric, hQ,
      ← Module.End.mul_apply, ← hc.eq]
  · exact LinearMap.IsSymmetric.zero

lemma re_inner_hamiltonianE (ψ : EuclideanSpace ℂ (Conf L N)) :
    (⟪hamiltonianE L N ψ, ψ⟫_ℂ).re = (2 * N : ℝ)⁻¹ * bonds L N ψ.ofLp := by
  rw [← energy_eq_bonds, ← inner_conj_symm, Complex.conj_re, PiLp.inner_apply,
    ← hamiltonianE_apply hL]
  refine congrArg _ (sum_congr rfl fun σ _ ↦ ?_)
  rw [RCLike.inner_apply, mul_comm]; rfl

/-! ### The gap -/

omit hL in
lemma re_inner_sum_projection {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {P : ι → Module.End ℂ E} (hP : ∀ i, (P i).IsSymmetricProjection)
    (v : E) : (⟪(∑ i, P i) v, v⟫_ℂ).re = ∑ i, ‖P i v‖ ^ 2 := by
  rw [LinearMap.sum_apply, sum_inner, Complex.re_sum]
  exact sum_congr rfl fun i _ ↦ re_inner_projection (hP i) v

omit hL in
/-- A positive operator with `A² ≥ γ A` has no eigenvalue strictly between `0` and `γ`. -/
lemma hasEigenvalue_of_sq_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Module.End ℂ E} (hA : A.IsPositive) {γ : ℝ}
    (h : ∀ v, γ * (⟪A v, v⟫_ℂ).re ≤ (⟪A v, A v⟫_ℂ).re) (μ : ℂ) (hμ : A.HasEigenvalue μ) :
    μ = 0 ∨ (γ : ℂ) ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hreal : ((μ.re : ℝ) : ℂ) = μ :=
    Complex.conj_eq_iff_re.1 (hA.isSymmetric.conj_eigenvalue_eq_self hμ)
  have hv0 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv.2) 2
  have e1 : (⟪A v, v⟫_ℂ).re = μ.re * ‖v‖ ^ 2 := by
    rw [hv.apply_eq_smul, ← hreal, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  have e2 : (⟪A v, A v⟫_ℂ).re = μ.re ^ 2 * ‖v‖ ^ 2 := by
    refine (inner_self_eq_norm_sq (𝕜 := ℂ) (A v)).trans ?_
    rw [hv.apply_eq_smul, norm_smul, mul_pow, ← hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.ofReal_re]
  have h0 : 0 ≤ μ.re := by
    have := hA.re_inner_nonneg_left v
    change 0 ≤ (⟪A v, v⟫_ℂ).re at this
    rw [e1] at this
    exact nonneg_of_mul_nonneg_left this hv0
  have h1 := h v
  rw [e1, e2, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 hv0
  rcases h0.eq_or_lt with h0 | h0
  · left; rw [← hreal, ← h0]; simp
  · right
    rw [← hreal]
    exact_mod_cast le_of_mul_le_mul_right (by rwa [sq] at h2) h0

/-- **The deformed `ℤ_N` gauge theory with Wegner duality is gapped**: for every `N ≥ 2` and all
extents at least `6`, every eigenvalue of the Hamiltonian other than zero is at least
`1 / (5250 * 18 ^ 28)`. The statement is for all wave functions, hence also for the
gauge-invariant ones. Compare arXiv:2409.10612, Sections
`sec:3d-proofofgap-martingale` and `sec:discuss`. -/
theorem hasEigenvalue_hamiltonian (hN : 2 ≤ N) (μ : ℂ)
    (hμ : (hamiltonian L N).HasEigenvalue μ) :
    μ = 0 ∨ ((1 / (5250 * 18 ^ 28) : ℝ) : ℂ) ≤ μ := by
  classical
  have hz (i : Fin 3) : NeZero (half L i) := ⟨by have := hL i; simp only [half]; omega⟩
  set A : Module.End ℂ (EuclideanSpace ℂ (Conf L N)) :=
    ∑ b, ind (source N b) * blockProj N b with hAdef
  have hP := blockTerm_isSymmetricProjection (N := N) hL
  have hA : A.IsPositive := LinearMap.isPositive_sum _ fun b _ ↦ (hP b).isPositive
  have hsum (v : EuclideanSpace ℂ (Conf L N)) := re_inner_sum_projection hP v
  have hH (v : EuclideanSpace ℂ (Conf L N)) : ∑ b, ‖(ind (source N b) * blockProj N b) v‖ ^ 2 ≤
      2250 * 18 ^ 28 * (⟪hamiltonianE L N v, v⟫_ℂ).re := by
    refine (sum_norm_blockTerm_le hL hN v).trans (le_of_eq ?_)
    rw [re_inner_hamiltonianE hL, mul_inv]; ring
  have hle : ((1 : ℝ) : ℂ) • A ≤ ((2250 * 18 ^ 28 : ℝ) : ℂ) • hamiltonianE L N := by
    refine ⟨?_, fun v ↦ ?_⟩
    · exact (hamiltonianE_isSymmetric.smul (Complex.conj_ofReal _)).sub
        (hA.isSymmetric.smul (Complex.conj_ofReal _))
    · have := hH v
      rw [← hsum v] at this
      rw [LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, LinearMap.smul_apply,
        inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, map_sub]
      change 0 ≤ (_ : ℂ).re - (_ : ℂ).re
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, one_mul, sub_nonneg]
      exact this
  have hker : LinearMap.ker A = LinearMap.ker (hamiltonianE L N) := by
    refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
    · have h0 := hsum v
      rw [← hAdef, LinearMap.mem_ker.1 hv, inner_zero_left, Complex.zero_re] at h0
      have h1 := (sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).1 h0.symm
      have h2 := mem_ker_of_blockTerm_eq_zero hL hN (ψ := v) fun b ↦
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1 b (mem_univ b)))
      refine LinearMap.mem_ker.2 (WithLp.ofLp_injective 2 ?_)
      rw [hamiltonianE_apply hL, LinearMap.mem_ker.1 h2]; rfl
    · have h1 := hH v
      rw [LinearMap.mem_ker.1 hv, inner_zero_left, Complex.zero_re, mul_zero] at h1
      have h2 := (sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).1
        (h1.antisymm (sum_nonneg fun b _ ↦ sq_nonneg _))
      rw [LinearMap.mem_ker, hAdef, LinearMap.sum_apply]
      exact sum_eq_zero fun b hb ↦ norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2 b hb))
  have hgap := hA.forall_hasEigenvalue_of_scaled_comparison one_pos (by positivity) hle hker
    (hasEigenvalue_of_sq_ge (γ := 3 / 7) hA fun v ↦ blockSum_sq_ge hL hN v)
  obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
  have hμE : (hamiltonianE L N).HasEigenvalue μ := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 ψ)
      ⟨Module.End.mem_eigenspace_iff.2 (WithLp.ofLp_injective 2 ?_), fun h ↦ hψ.2 ?_⟩
    · rw [hamiltonianE_apply hL]; exact hψ.apply_eq_smul
    · exact congrArg WithLp.ofLp h
  have e : (1 * (3 / 7) / (2250 * 18 ^ 28) : ℝ) = 1 / (5250 * 18 ^ 28) := by norm_num
  rw [← e]
  exact hgap μ hμE

end LGT.WegnerDual
