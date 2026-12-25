/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Gauge.PlanarHeatBathGap
import LGTLean.Net.HeatBathHamiltonian

/-!
# A gap at every coupling on the two-dimensional torus

The Wilson weight of a finite gauge group `G` on the links of the `L₁ × L₂` torus
(`LGT.rectangularTorus`) is the product of `w(U_p)` over the plaquettes `p`, with a positive class
function `w`. This file proves that the heat-bath operator of all links,
```
H = ∑ e, (1 - P_{e}),
```
has a gap above its ground state which depends on `w` only, and not on `L₁` and `L₂`
(`exists_forall_hasHeatBathGap_torus`). In terms of the matrix `H` on `ℓ²` of the configurations,
zero is a simple eigenvalue with the eigenvector `√W`, and all other eigenvalues are at least `γ`
(`exists_forall_isGapped_torus`). The group may be nonabelian, and `w = exp(β Re tr ρ)` is allowed
for every representation `ρ` and every `β` (`exists_forall_isGapped_torus_wilson`). No hypothesis is
left.

The proof has one step more than that for rectangles. A torus cut open along a row and a column is a
planar chart (`torusChart`), so the links outside the row and the column have a gap by
`LGT.exists_forall_hasHeatBathGap_region`. Two such regions, cut along different rows and columns,
cover the torus. Their overlap consists of the links inside four rectangles, so the joint weight of
the links of the two cuts is a product of four convolution powers of `w`, which is bounded above and
below by the same constants for all sizes of the torus. By Doeblin's bound the heat baths of the two
regions, one after the other, differ from the heat bath of the torus by an operator whose norm is
less than one, uniformly in the size.

See `docs/mass_gap.md`, section 2.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT

open ConditionalProjection HeatBath ConvolutionPower RectangleIntegration

/-! ### Four rectangles of a chart -/

namespace PlanarChart

/-- The first row or column of the block: `0` or `1`. -/
private def blockStart (b : Bool) : ℕ :=
  cond b 1 0

/-- The number of rows or columns of the block, minus one: the blocks have `1` and `M - 1`. -/
private def blockSize (M : ℕ) (b : Bool) : ℕ :=
  cond b (M - 2) 0

/-- The labels of the links inside the four rectangles into which a rectangle of `M × N` plaquettes
is cut along the lines after its first column and after its first row. -/
private abbrev BlockLabel (M N : ℕ) : Type :=
  Σ k : Bool × Bool, InnerLabel (blockSize M k.1) (blockSize N k.2)

variable {E G : Type*} [Group G] {W : (E → G) → ℝ} {w : G → ℝ} {M N : ℕ}

private def blockLink (C : PlanarChart W w M N) (l : BlockLabel M N) : E :=
  C.innerLink (blockStart l.1.1) (blockStart l.1.2) _ _ l.2

variable [DecidableEq E] (C : PlanarChart W w M N)

private abbrev blockRegion (k : Bool × Bool) : Finset E :=
  C.region (blockStart k.1) (blockStart k.1 + blockSize M k.1 + 1) (blockStart k.2)
    (blockStart k.2 + blockSize N k.2 + 1)

private theorem blockStart_add_le {M : ℕ} (hM : 2 ≤ M) (b : Bool) :
    blockStart b + blockSize M b + 1 ≤ M := by
  cases b <;> simp only [blockStart, blockSize, Bool.cond_true, Bool.cond_false] <;> omega

private theorem blockIndex_unique {M : ℕ} {b b' : Bool} {i : ℕ}
    (h : blockStart b ≤ i ∧ i < blockStart b + blockSize M b + 1)
    (h' : blockStart b' ≤ i ∧ i < blockStart b' + blockSize M b' + 1) : b = b' := by
  cases b <;> cases b' <;>
    simp only [blockStart, blockSize, Bool.cond_true, Bool.cond_false] at h h' <;>
    first | rfl | omega

omit [DecidableEq E] in
private theorem blockLink_injective (hM : 2 ≤ M) (hN : 2 ≤ N) :
    Function.Injective C.blockLink := by
  classical
  rintro ⟨k, l⟩ ⟨k', l'⟩ h
  have hk : k = k' := by
    have h₁ : C.blockLink ⟨k, l⟩ ∈ C.blockRegion k :=
      (C.mem_region_iff_exists_innerLink _).mpr ⟨l, rfl⟩
    have h₂ : C.blockLink ⟨k, l⟩ ∈ C.blockRegion k' :=
      (C.mem_region_iff_exists_innerLink _).mpr ⟨l', h.symm⟩
    have a₁ := blockStart_add_le hM k.1
    have a₂ := blockStart_add_le hN k.2
    have a₃ := blockStart_add_le hM k'.1
    have a₄ := blockStart_add_le hN k'.2
    obtain ⟨i, j, hij, he⟩ | ⟨i, j, hij, he⟩ := C.exists_of_mem_region h₁
    · rw [he, C.h_mem_region a₃ a₄ (by omega) (by omega)] at h₂
      exact Prod.ext (blockIndex_unique (M := M) (i := i) (by omega) (by omega))
        (blockIndex_unique (M := N) (i := j) (by omega) (by omega))
    · rw [he, C.v_mem_region a₃ a₄ (by omega) (by omega)] at h₂
      exact Prod.ext (blockIndex_unique (M := M) (i := i) (by omega) (by omega))
        (blockIndex_unique (M := N) (i := j) (by omega) (by omega))
  subst hk
  exact congrArg _ (C.innerLink_injective (blockStart_add_le hM _) (blockStart_add_le hN _) h)

omit [DecidableEq E] in
/-- The holonomy of a plaquette of one block depends on the links inside that block only. -/
private theorem planarHolonomy_extend_block (hM : 2 ≤ M) (hN : 2 ≤ N) (τ : E → G)
    (s : BlockLabel M N → G) (k : Bool × Bool) {i j : ℕ}
    (hi : blockStart k.1 ≤ i ∧ i < blockStart k.1 + blockSize M k.1 + 1)
    (hj : blockStart k.2 ≤ j ∧ j < blockStart k.2 + blockSize N k.2 + 1) :
    planarHolonomy C.h C.v (Function.extend C.blockLink s τ) i j =
      planarHolonomy C.h C.v (Function.extend
        (C.innerLink (blockStart k.1) (blockStart k.2) (blockSize M k.1) (blockSize N k.2))
        (fun l ↦ s ⟨k, l⟩) τ) i j := by
  classical
  have hinj := C.innerLink_injective (blockStart_add_le hM k.1) (blockStart_add_le hN k.2)
  have key : ∀ e, (∀ k' ≠ k, e ∉ C.blockRegion k') → Function.extend C.blockLink s τ e =
      Function.extend
        (C.innerLink (blockStart k.1) (blockStart k.2) (blockSize M k.1) (blockSize N k.2))
        (fun l ↦ s ⟨k, l⟩) τ e := by
    intro e he
    by_cases h : ∃ l, C.innerLink (blockStart k.1) (blockStart k.2) (blockSize M k.1)
        (blockSize N k.2) l = e
    · obtain ⟨l, rfl⟩ := h
      rw [hinj.extend_apply]
      exact (C.blockLink_injective hM hN).extend_apply s τ ⟨k, l⟩
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply']
      rintro ⟨⟨k', l⟩, rfl⟩
      rcases eq_or_ne k' k with rfl | hk
      · exact h ⟨l, rfl⟩
      · exact he k' hk ((C.mem_region_iff_exists_innerLink _).mpr ⟨l, rfl⟩)
  have a₁ := blockStart_add_le hM k.1
  have a₂ := blockStart_add_le hN k.2
  rw [planarHolonomy, planarHolonomy, key (C.h i j), key (C.v i j), key (C.h i (j + 1)),
    key (C.v (i + 1) j)]
  all_goals
    intro k' hk h
    have a₃ := blockStart_add_le hM k'.1
    have a₄ := blockStart_add_le hN k'.2
    first
      | rw [C.h_mem_region a₃ a₄ (by omega) (by omega)] at h
      | rw [C.v_mem_region a₃ a₄ (by omega) (by omega)] at h
    exact hk (Prod.ext (blockIndex_unique (M := M) (i := i) (by omega) hi)
      (blockIndex_unique (M := N) (i := j) (by omega) hj))

/-- The plaquettes of a block. -/
private abbrev blockPlaquettes (M N : ℕ) (k : Bool × Bool) : Finset (ℕ × ℕ) :=
  Ico (blockStart k.1) (blockStart k.1 + blockSize M k.1 + 1) ×ˢ
    Ico (blockStart k.2) (blockStart k.2 + blockSize N k.2 + 1)

private theorem biUnion_blockPlaquettes (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (univ : Finset (Bool × Bool)).biUnion (blockPlaquettes M N) = range M ×ˢ range N := by
  ext ⟨i, j⟩
  simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_Ico, mem_range]
  constructor
  · rintro ⟨k, h₁, h₂⟩
    have a₁ := blockStart_add_le hM k.1
    have a₂ := blockStart_add_le hN k.2
    omega
  · rintro ⟨hi, hj⟩
    refine ⟨(decide (0 < i), decide (0 < j)), ?_, ?_⟩
    · by_cases h : 0 < i <;> simp [blockStart, blockSize, h] <;> omega
    · by_cases h : 0 < j <;> simp [blockStart, blockSize, h] <;> omega

variable [Fintype G]

omit [DecidableEq E] in
/-- **The sum over the links inside the four blocks** is the product of the four sums. -/
private theorem sum_prod_blocks [DecidableEq G] (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) (τ : E → G) :
    ∑ s : BlockLabel M N → G, ∏ p ∈ range M ×ˢ range N,
        w (planarHolonomy C.h C.v (Function.extend C.blockLink s τ) p.1 p.2) =
      ∏ k : Bool × Bool, (Fintype.card G : ℝ) ^ (blockSize N k.2 * (blockSize M k.1 + 1) +
          (blockSize N k.2 + 1) * blockSize M k.1) *
        convPow w ((blockSize N k.2 + 1) * (blockSize M k.1 + 1))
          (C.rectangleHolonomy (blockStart k.1) (blockStart k.2) (blockSize M k.1)
            (blockSize N k.2) τ) := by
  have hdisj : ∀ k ∈ (univ : Finset (Bool × Bool)), ∀ k' ∈ (univ : Finset (Bool × Bool)), k ≠ k' →
      Disjoint (blockPlaquettes M N k) (blockPlaquettes M N k') := by
    intro k _ k' _ hk
    rw [disjoint_left]
    rintro ⟨i, j⟩ h h'
    simp only [mem_product, mem_Ico] at h h'
    exact hk (Prod.ext (blockIndex_unique h.1 h'.1) (blockIndex_unique h.2 h'.2))
  set Φ : (k : Bool × Bool) → (InnerLabel (blockSize M k.1) (blockSize N k.2) → G) → ℝ :=
    fun k t ↦ ∏ p ∈ blockPlaquettes M N k, w (planarHolonomy C.h C.v (Function.extend
      (C.innerLink (blockStart k.1) (blockStart k.2) (blockSize M k.1) (blockSize N k.2)) t τ)
        p.1 p.2) with hΦ
  have h₁ : ∀ s : BlockLabel M N → G, ∏ p ∈ range M ×ˢ range N,
      w (planarHolonomy C.h C.v (Function.extend C.blockLink s τ) p.1 p.2) =
        ∏ k, Φ k fun l ↦ s ⟨k, l⟩ := by
    intro s
    rw [← biUnion_blockPlaquettes hM hN, prod_biUnion hdisj]
    refine prod_congr rfl fun k _ ↦ prod_congr rfl fun p hp ↦ congrArg w ?_
    simp only [mem_product, mem_Ico] at hp
    exact C.planarHolonomy_extend_block hM hN τ s k hp.1 hp.2
  have h₂ : ∑ s : BlockLabel M N → G, ∏ k, Φ k (fun l ↦ s ⟨k, l⟩) = ∏ k, ∑ t, Φ k t := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact Equiv.sum_comp (Equiv.piCurry fun (k : Bool × Bool)
      (_ : InnerLabel (blockSize M k.1) (blockSize N k.2)) ↦ G) fun t ↦ ∏ k, Φ k (t k)
  rw [sum_congr rfl fun s _ ↦ h₁ s, h₂]
  exact prod_congr rfl fun k _ ↦ C.sum_prod_planarHolonomy_extend hclass
    (blockStart_add_le hM k.1) (blockStart_add_le hN k.2) τ

omit [DecidableEq E] in
/-- The sum over the links inside the four blocks is between two constants whose quotient does not
depend on the size of the rectangle. -/
private theorem exists_sum_prod_blocks_mem_Icc (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) {α β : ℝ} (hα : 0 < α)
    (hw : ∀ g, α ≤ w g ∧ w g ≤ β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ τ : E → G, ∑ s : BlockLabel M N → G, ∏ p ∈ range M ×ˢ range N,
      w (planarHolonomy C.h C.v (Function.extend C.blockLink s τ) p.1 p.2) ∈
        Set.Icc (κ * α ^ 4) (κ * β ^ 4) := by
  classical
  have hmean : 0 < mean w := by
    refine hα.trans_le ?_
    rw [← mean_const (G := G) α]
    exact mean_mono fun g ↦ (hw g).1
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hβ : 0 < β := hα.trans_le ((hw 1).1.trans (hw 1).2)
  set K : Bool × Bool → ℝ := fun k ↦ (Fintype.card G : ℝ) ^ (blockSize N k.2 *
    (blockSize M k.1 + 1) + (blockSize N k.2 + 1) * blockSize M k.1) *
      mean w ^ ((blockSize N k.2 + 1) * (blockSize M k.1 + 1) - 1) with hK
  have hK0 : ∀ k, 0 < K k := fun k ↦ by positivity
  have hprod : ∀ r : ℝ, (∏ k, K k) * r ^ 4 = ∏ k, K k * r := fun r ↦ by
    have h4 : #(univ : Finset (Bool × Bool)) = 4 := rfl
    rw [prod_mul_distrib (g := fun _ ↦ r), prod_const, h4]
  refine ⟨∏ k, K k, prod_pos fun k _ ↦ hK0 k, fun τ ↦ ?_⟩
  rw [C.sum_prod_blocks hM hN hclass, hprod, hprod]
  have hbound : ∀ (k : Bool × Bool) (g : G),
      convPow w ((blockSize N k.2 + 1) * (blockSize M k.1 + 1)) g ∈
        Set.Icc (α * mean w ^ ((blockSize N k.2 + 1) * (blockSize M k.1 + 1) - 1))
          (β * mean w ^ ((blockSize N k.2 + 1) * (blockSize M k.1 + 1) - 1)) := fun k g ↦ by
    have hpos : 0 < (blockSize N k.2 + 1) * (blockSize M k.1 + 1) := by positivity
    have := convPow_succ_mem_Icc hα.le hw ((blockSize N k.2 + 1) * (blockSize M k.1 + 1) - 1) g
    rwa [Nat.sub_add_cancel hpos] at this
  constructor
  · refine prod_le_prod₀ (fun k _ ↦ (mul_pos (hK0 k) hα).le) fun k _ ↦ ?_
    rw [hK, mul_assoc, mul_comm (mean w ^ _)]
    exact mul_le_mul_of_nonneg_left (hbound k _).1 (by positivity)
  · refine prod_le_prod₀ (fun k _ ↦ mul_nonneg (by positivity)
      (convPow_nonneg (fun g ↦ hα.le.trans (hw g).1) _ _)) fun k _ ↦ ?_
    rw [hK, mul_assoc, mul_comm (mean w ^ _)]
    exact mul_le_mul_of_nonneg_left (hbound k _).2 (by positivity)

end PlanarChart

/-! ### The torus -/

section Torus

variable {G : Type*} [Group G] {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- The Wilson weight on the `L₁ × L₂` torus: the product of `w(U_p)` over the plaquettes. -/
noncomputable def torusWeight (w : G → ℝ) (ω : (ZMod L₁ × ZMod L₂) × Bool → G) : ℝ :=
  ∏ v : ZMod L₁ × ZMod L₂, w ((rectangularPlaquette v).holonomy ω)

private theorem natCast_injOn {L i j : ℕ} (hi : i < L) (hj : j < L) (h : (i : ZMod L) = j) :
    i = j := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

private theorem natCast_injOn' {L i j : ℕ} (hi : i ≤ L) (hj₀ : 0 < j) (hj : j < L)
    (h : (i : ZMod L) = j) : i = j := by
  rcases hi.lt_or_eq with hi | rfl
  · exact natCast_injOn hi hj h
  · rw [ZMod.natCast_self, ← Nat.cast_zero] at h
    exact absurd (natCast_injOn (hj₀.trans hj) hj h) hj₀.ne

/-- **The torus cut open along the row and the column through `v₀`** is a planar chart of size
`L₁ × L₂`. The holonomies of the chart are the inverses of those of the plaquettes, up to
conjugation. -/
noncomputable def torusChart {w : G → ℝ} (hclass : ∀ g h, w (h * g * h⁻¹) = w g)
    (v₀ : ZMod L₁ × ZMod L₂) :
    PlanarChart (torusWeight (L₁ := L₁) (L₂ := L₂) w) (fun g ↦ w g⁻¹) L₁ L₂ where
  h i j := ((v₀.1 + i, v₀.2 + j), false)
  v i j := ((v₀.1 + i, v₀.2 + j), true)
  rest _ := 1
  h_inj hi hj hi' hj₀ hj' h := by
    simp only [Prod.mk.injEq, add_right_inj, and_true] at h
    exact ⟨natCast_injOn hi hi' h.1, natCast_injOn' hj hj₀ hj' h.2⟩
  v_inj hi hj hi₀ hi' hj' h := by
    simp only [Prod.mk.injEq, add_right_inj, and_true] at h
    exact ⟨natCast_injOn' hi hi₀ hi' h.1, natCast_injOn hj hj' h.2⟩
  h_ne_v := by simp
  v_ne_h := by simp
  rest_pos _ := one_pos
  rest_congr _ _ _ := rfl
  weight_eq ω := by
    rw [one_mul, torusWeight]
    symm
    refine prod_nbij (fun p ↦ (v₀.1 + p.1, v₀.2 + p.2)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio] at hij hij'
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext (natCast_injOn hij.1 hij'.1 h.1) (natCast_injOn hij.2 hij'.2 h.2)
    · rintro ⟨a, b⟩ -
      refine ⟨((a - v₀.1).val, (b - v₀.2).val), ?_, ?_⟩
      · simp [ZMod.val_lt]
      · simp
    · rintro ⟨i, j⟩ -
      rw [← hclass _ (ω ((v₀.1 + i, v₀.2 + j), false))]
      simp only [planarHolonomy, rectangularPlaquette, Lattice.Path.holonomy, Nat.cast_add,
        Nat.cast_one, add_assoc, mul_one]
      congr 1
      group

variable {w : G → ℝ} (hclass : ∀ g h, w (h * g * h⁻¹) = w g)

theorem horizontal_mem_torusChart_region (v₀ v : ZMod L₁ × ZMod L₂) :
    (v, false) ∈ (torusChart hclass v₀).region 0 L₁ 0 L₂ ↔ v.2 ≠ v₀.2 := by
  have hv : (v, false) = (torusChart hclass v₀).h (v.1 - v₀.1).val (v.2 - v₀.2).val := by
    simp [torusChart]
  rw [hv, PlanarChart.h_mem_region _ le_rfl le_rfl (ZMod.val_lt _) (ZMod.val_lt _).le]
  have h₁ := ZMod.val_lt (v.1 - v₀.1)
  have h₂ := ZMod.val_lt (v.2 - v₀.2)
  rw [← sub_ne_zero, ← (ZMod.val_ne_zero (v.2 - v₀.2))]
  omega

theorem vertical_mem_torusChart_region (v₀ v : ZMod L₁ × ZMod L₂) :
    (v, true) ∈ (torusChart hclass v₀).region 0 L₁ 0 L₂ ↔ v.1 ≠ v₀.1 := by
  have hv : (v, true) = (torusChart hclass v₀).v (v.1 - v₀.1).val (v.2 - v₀.2).val := by
    simp [torusChart]
  rw [hv, PlanarChart.v_mem_region _ le_rfl le_rfl (ZMod.val_lt _).le (ZMod.val_lt _)]
  have h₁ := ZMod.val_lt (v.1 - v₀.1)
  have h₂ := ZMod.val_lt (v.2 - v₀.2)
  rw [← sub_ne_zero, ← (ZMod.val_ne_zero (v.1 - v₀.1))]
  omega

/-! ### The gap on the torus -/

variable [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- Two cuts along different rows and columns: every link is outside one of them. -/
private theorem torusChart_region_union (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) :
    (torusChart (L₁ := L₁) (L₂ := L₂) hclass 0).region 0 L₁ 0 L₂ ∪
      (torusChart hclass 1).region 0 L₁ 0 L₂ = univ := by
  have : Fact (1 < L₁) := ⟨h₁⟩
  have : Fact (1 < L₂) := ⟨h₂⟩
  refine eq_univ_of_forall ?_
  rintro ⟨v, _ | _⟩ <;> rw [mem_union]
  · rw [horizontal_mem_torusChart_region, horizontal_mem_torusChart_region]
    by_cases h : v.2 = 0
    · exact Or.inr (by rw [h]; exact zero_ne_one)
    · exact Or.inl h
  · rw [vertical_mem_torusChart_region, vertical_mem_torusChart_region]
    by_cases h : v.1 = 0
    · exact Or.inr (by rw [h]; exact zero_ne_one)
    · exact Or.inl h

/-- Two cuts of the torus along different rows and columns: the joint weight of the links of the
first one and of those of the second one is constant up to a factor independent of the size. -/
private theorem exists_jointWeight_torus_mem_Icc (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) {α β : ℝ}
    (hα : 0 < α) (hw : ∀ g, α ≤ w g ∧ w g ≤ β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y : (ZMod L₁ × ZMod L₂) × Bool → G,
      keep ((torusChart hclass 0).region 0 L₁ 0 L₂) x = x →
      keep ((torusChart hclass 1).region 0 L₁ 0 L₂) y = y →
        κ * α ^ 4 ≤ jointWeight (torusWeight w) (keep ((torusChart hclass 0).region 0 L₁ 0 L₂))
          (keep ((torusChart hclass 1).region 0 L₁ 0 L₂)) x y ∧
        jointWeight (torusWeight w) (keep ((torusChart hclass 0).region 0 L₁ 0 L₂))
          (keep ((torusChart hclass 1).region 0 L₁ 0 L₂)) x y ≤ κ * β ^ 4 := by
  set C := torusChart (L₁ := L₁) (L₂ := L₂) hclass 0 with hC
  have hclass' : ∀ g h, (fun g ↦ w g⁻¹) (h * g * h⁻¹) = (fun g ↦ w g⁻¹) g := fun g h ↦ by
    have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
    beta_reduce
    rw [this, hclass]
  obtain ⟨κ, hκ, hsum⟩ := C.exists_sum_prod_blocks_mem_Icc h₁ h₂ hclass' hα fun g ↦ hw g⁻¹
  refine ⟨κ, hκ, fun x y hx hy ↦ ?_⟩
  have hunion : C.region 0 L₁ 0 L₂ ∪ (torusChart hclass 1).region 0 L₁ 0 L₂ = univ :=
    torusChart_region_union hclass h₁ h₂
  have hrange : ∀ e, e ∈ C.region 0 L₁ 0 L₂ ∩ (torusChart hclass 1).region 0 L₁ 0 L₂ ↔
      ∃ l, C.blockLink l = e := by
    intro e
    have hmem : (∃ l, C.blockLink l = e) ↔ ∃ k, e ∈ C.blockRegion k := by
      constructor
      · rintro ⟨⟨k, l⟩, h⟩
        exact ⟨k, (C.mem_region_iff_exists_innerLink e).mpr ⟨l, h⟩⟩
      · rintro ⟨k, h⟩
        obtain ⟨l, h⟩ := (C.mem_region_iff_exists_innerLink e).mp h
        exact ⟨⟨k, l⟩, h⟩
    rw [hmem, mem_inter]
    constructor
    · rintro ⟨he, he'⟩
      obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
      · have hj : j ≠ 1 := by
          rintro rfl
          refine (horizontal_mem_torusChart_region hclass _ _).mp he' ?_
          simp
        refine ⟨(decide (0 < i), true), ?_⟩
        rw [C.h_mem_region (PlanarChart.blockStart_add_le h₁ _)
          (PlanarChart.blockStart_add_le h₂ _) (by omega) (by omega)]
        by_cases h : 0 < i <;> simp [PlanarChart.blockStart, PlanarChart.blockSize, h] <;> omega
      · have hi : i ≠ 1 := by
          rintro rfl
          refine (vertical_mem_torusChart_region hclass _ _).mp he' ?_
          simp
        refine ⟨(true, decide (0 < j)), ?_⟩
        rw [C.v_mem_region (PlanarChart.blockStart_add_le h₁ _)
          (PlanarChart.blockStart_add_le h₂ _) (by omega) (by omega)]
        by_cases h : 0 < j <;> simp [PlanarChart.blockStart, PlanarChart.blockSize, h] <;> omega
    · rintro ⟨k, he⟩
      have a₁ := PlanarChart.blockStart_add_le h₁ k.1
      have a₂ := PlanarChart.blockStart_add_le h₂ k.2
      have hone : ∀ {M j : ℕ} {b : Bool}, PlanarChart.blockStart b < j →
          j < PlanarChart.blockStart b + PlanarChart.blockSize M b + 1 → j ≠ 1 := by
        rintro M j (_ | _) h h' rfl <;>
          simp only [PlanarChart.blockStart, PlanarChart.blockSize, Bool.cond_true,
            Bool.cond_false] at h h' <;> omega
      obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
      · refine ⟨(C.h_mem_region le_rfl le_rfl (by omega) (by omega)).mpr (by omega),
          (horizontal_mem_torusChart_region hclass _ _).mpr fun h ↦ ?_⟩
        refine hone hij.2.2.1 hij.2.2.2 (natCast_injOn (L := L₂) (by omega) (by omega) ?_)
        simpa using h
      · refine ⟨(C.v_mem_region le_rfl le_rfl (by omega) (by omega)).mpr (by omega),
          (vertical_mem_torusChart_region hclass _ _).mpr fun h ↦ ?_⟩
        refine hone hij.1 hij.2.1 (natCast_injOn (L := L₁) (by omega) (by omega) ?_)
        simpa using h
  rw [jointWeight_keep_eq_sum (C.blockLink_injective h₁ h₂) hrange hx hy
    (keep_eq_keep_iff.mpr fun e he ↦ absurd (hunion ▸ mem_univ e) he)]
  set τ := (C.region 0 L₁ 0 L₂).piecewise y x with hτ
  have hW : ∀ s : PlanarChart.BlockLabel L₁ L₂ → G,
      torusWeight w (Function.extend C.blockLink s τ) = ∏ p ∈ range L₁ ×ˢ range L₂,
        w (planarHolonomy C.h C.v (Function.extend C.blockLink s τ) p.1 p.2)⁻¹ := fun s ↦
    (C.weight_eq _).trans (one_mul _)
  rw [sum_congr rfl fun s _ ↦ hW s]
  exact hsum τ

/-- **A gap at every coupling on the two-dimensional torus.** Let `G` be a finite gauge group,
abelian or not, and `w` a positive class function on `G`, for instance `w = exp(β Re χ)` with any
`β`. There is `γ > 0`, depending on `w` only, such that on the `L₁ × L₂` torus with the Wilson
weight `∏ p, w(U_p)`, for all `L₁, L₂ ≥ 2`, the heat-bath operator of all links has the gap `γ`:
```
γ (1 - P) ≤ ∑ e, (1 - P_{e}),
```
where `P` is the projection onto the square root of the weight. -/
theorem exists_forall_hasHeatBathGap_torus {w : G → ℝ} (hw : ∀ g, 0 < w g)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂], 2 ≤ L₁ → 2 ≤ L₂ →
      HasHeatBathGap (torusWeight (L₁ := L₁) (L₂ := L₂) w) univ γ := by
  have hclass' : ∀ g h, (fun g ↦ w g⁻¹) (h * g * h⁻¹) = (fun g ↦ w g⁻¹) g := fun g h ↦ by
    have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
    beta_reduce
    rw [this, hclass]
  obtain ⟨γ, hγ, hgap⟩ := exists_forall_hasHeatBathGap_region (w := fun g ↦ w g⁻¹)
    (fun g ↦ hw _) hclass'
  obtain ⟨g₀, hg₀⟩ := Finite.exists_min w
  obtain ⟨g₁, hg₁⟩ := Finite.exists_max w
  have hα := hw g₀
  have hβ := hw g₁
  refine ⟨γ * (w g₀ ^ 4 / w g₁ ^ 4) ^ 2 / 2, by positivity, fun L₁ L₂ _ _ h₁ h₂ v ↦ ?_⟩
  obtain ⟨κ, hκ, hJ⟩ := exists_jointWeight_torus_mem_Icc hclass h₁ h₂ hα fun g ↦ ⟨hg₀ g, hg₁ g⟩
  have hunion := torusChart_region_union (L₁ := L₁) (L₂ := L₂) hclass h₁ h₂
  have hW : ∀ ω, 0 < torusWeight (L₁ := L₁) (L₂ := L₂) w ω := fun ω ↦ prod_pos fun _ _ ↦ hw _
  have hδ := norm_condProj_keep_sub_le_of_union_eq_univ hW hunion (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le (hg₀ g₁) 4) hκ.le) hJ
  have htwo := one_sub_mul_variance_union_le hW hδ v
  rw [sub_sub_cancel, hunion, mul_div_mul_left _ _ hκ.ne'] at htwo
  have hsub : ∀ A : Finset ((ZMod L₁ × ZMod L₂) × Bool),
      ∑ e ∈ A, variance (torusWeight w) {e} v ≤ ∑ e, variance (torusWeight w) {e} v := fun A ↦
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun e _ _ ↦ variance_nonneg _ _ v
  have hA := (hgap _ _ _ _ (torusChart hclass 0) 0 L₁ 0 L₂ le_rfl le_rfl v).trans (hsub _)
  have hB := (hgap _ _ _ _ (torusChart hclass 1) 0 L₁ 0 L₂ le_rfl le_rfl v).trans (hsub _)
  have := mul_le_mul_of_nonneg_left htwo hγ.le
  linarith

/-- **A gapped heat-bath Hamiltonian at every coupling on the two-dimensional torus.** For every
positive class function `w` on the finite group `G` there is `γ > 0` such that on every torus with
`L₁, L₂ ≥ 2` the matrix `H = ∑ e, (1 - P_{e})` of the Wilson weight `W = ∏ p, w(U_p)` has the
eigenvalue zero, with the ground space spanned by `√W`, and all its other eigenvalues are at least
`γ`. -/
theorem exists_forall_isGapped_torus {w : G → ℝ} (hw : ∀ g, 0 < w g)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂], 2 ≤ L₁ → 2 ≤ L₂ →
      ManyBody.IsGapped (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂) w) univ) 0 γ ∧
        ManyBody.groundSpace (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂) w) univ) 0 =
          Submodule.span ℂ {sqrtWeight (torusWeight w)} := by
  obtain ⟨γ, hγ, h⟩ := exists_forall_hasHeatBathGap_torus hw hclass
  refine ⟨γ, hγ, fun L₁ L₂ _ _ h₁ h₂ ↦ ?_⟩
  have hW : ∀ ω, 0 < torusWeight (L₁ := L₁) (L₂ := L₂) w ω := fun ω ↦ prod_pos fun _ _ ↦ hw _
  exact ⟨(h L₁ L₂ h₁ h₂).isGapped hW hγ, (h L₁ L₂ h₁ h₂).groundSpace_univ hW hγ⟩

/-- **The Wilson action.** The gap for the Boltzmann factor `exp(β Re tr ρ(U_p))` of a
representation `ρ` of a finite gauge group, for every real `β`. -/
theorem exists_forall_isGapped_torus_wilson {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℂ) (β : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂], 2 ≤ L₁ → 2 ≤ L₂ →
      ManyBody.IsGapped (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂)
        fun g ↦ Real.exp (β * (ρ g).trace.re)) univ) 0 γ ∧
        ManyBody.groundSpace (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂)
          fun g ↦ Real.exp (β * (ρ g).trace.re)) univ) 0 =
          Submodule.span ℂ {sqrtWeight (torusWeight fun g ↦ Real.exp (β * (ρ g).trace.re))} := by
  refine exists_forall_isGapped_torus (fun g ↦ Real.exp_pos _) fun g h ↦ ?_
  have : (ρ (h * g * h⁻¹)).trace = (ρ g).trace := by
    rw [map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [this]

end Torus

end LGT
