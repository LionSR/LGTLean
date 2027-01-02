/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongFieldHypercubic
import LGTLean.Models.PureGauge.PartEnergy
import LGTLean.Reduction.BlockEnergy

/-!
# The energy per vertex converges in every dimension

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, `a, b, J, h ≥ 0`, on
all states of the links of the torus `(ℤ/L)^d`, `d ≥ 1`, for a finite group `G`, abelian or not. Let
`E₀(L)` be the lowest energy (`LGT.GroupElement.IsLowestTwoField`).

* `LGT.GroupElement.exists_energyDensity_dimensions`: **`E₀(L) / L^d` converges as `L → ∞`**, over
  all `L`.

*Proof.* Let `e_L` be the lowest eigenvalue of the sum of the terms in a cube of side `L`
(`LGT.GroupElement.cubeEnergy`). All terms are nonnegative, so `k^d e_L ≤ e_M` if `k L ≤ M`
(`LGT.GroupElement.mul_cubeEnergy_le`), and `e_L / L^d` converges to its supremum. Cutting the torus
open gives `e_L ≤ E₀(L)`, and a lowest state of the cube, for which the terms across the cut cost at
most `O(L^{d-1})`, gives `E₀(L) ≤ e_L + O(L^{d-1})`.

The limit is not computed here. Two-sided bounds of it follow from
`LGT.GroupElement.exists_groundEnergy_two_fields_dimensions`.
-/

open Finset Filter Topology

noncomputable section

namespace LGT.GroupElement

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-! ### Cubes in the torus -/

/-- The torus `(ℤ/N)^d`, with the map from `ℤ^d` that is shifted by `t`. -/
def shiftPatch (N : ℕ) [NeZero N] (t : Fin d → ℤ) :
    FinitePatch (zLattice d) (infinitePlaquetteSteps (d := d)) where
  V := Fin d → ZMod N
  E := (Fin d → ZMod N) × Fin d
  P := (Fin d → ZMod N) × Plane d
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  fintypeP := inferInstance
  Λ := hypercubicTorus N d
  plaq := hypercubicSquares N d
  vertex x := wrapPoint N (x + t)
  link e := (wrapPoint N (e.1 + t), e.2)
  plaquette p := (wrapPoint N (p.1 + t), p.2)
  src_link _ := rfl
  dst_link e := by
    change wrapPoint N (e.1 + t) + Pi.single e.2 1 = wrapPoint N (e.1 + Pi.single e.2 1 + t)
    rw [← wrapPoint_add_single, add_right_comm]
  steps_plaquette p := by
    have h1 : ∀ μ, wrapPoint N (p.1 + Pi.single μ 1 + t) =
        wrapPoint N (p.1 + t) + Pi.single μ 1 := fun μ ↦ by
      rw [← wrapPoint_add_single, add_right_comm]
    simp [hypercubicSquares, hypercubicPlaquette, infinitePlaquetteSteps, h1]

/-- The points of `ℤ^d` with coordinates in `[l, n)`. -/
def latticeBox (d : ℕ) (l n : ℤ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Ico l n

theorem mem_latticeBox {l n : ℤ} {x : Fin d → ℤ} :
    x ∈ latticeBox d l n ↔ ∀ i, l ≤ x i ∧ x i < n := by
  simp [latticeBox, Fintype.mem_piFinset]

theorem card_latticeBox (l n : ℤ) : (latticeBox d l n).card = (n - l).toNat ^ d := by
  rw [latticeBox, Fintype.card_piFinset_const, Int.card_Ico]

variable (d) in
/-- The vertices with all their links in the cube of side `L`. -/
def cubeVertices (L : ℕ) : Finset (Fin d → ℤ) := latticeBox d 1 L

variable (d) in
/-- The plaquettes in the cube of side `L`. -/
def cubePlaquettes (L : ℕ) : Finset (InfinitePlaquette d) := latticeBox d 0 (L - 1) ×ˢ univ

variable (d) in
/-- The links that start in the cube of side `L`. -/
def cubeLinks (L : ℕ) : Finset (IntLink d) := latticeBox d 0 L ×ˢ univ

theorem wrapPoint_shift_inj {N : ℕ} {t x y : Fin d → ℤ} (h1 : ∀ i, x i - y i < N ∧ y i - x i < N)
    (h : wrapPoint N (x + t) = wrapPoint N (y + t)) : x = y := by
  funext i
  have h2 := congrFun h i
  have h3 := cast_inj_of_lt (x := (x + t) i) (y := (y + t) i)
    (by rw [Pi.add_apply, Pi.add_apply]; linarith [(h1 i).1])
    (by rw [Pi.add_apply, Pi.add_apply]; linarith [(h1 i).2]) h2
  rw [Pi.add_apply, Pi.add_apply] at h3
  exact add_right_cancel h3

theorem add_single_bounds (x : Fin d → ℤ) (μ i : Fin d) :
    x i ≤ (x + Pi.single μ 1 : Fin d → ℤ) i ∧ (x + Pi.single μ 1 : Fin d → ℤ) i ≤ x i + 1 := by
  rw [Pi.add_apply]
  by_cases h : i = μ
  · subst h
    simp
  · simp [h]

/-- **A cube embeds in every torus that is at least as large.** -/
theorem embeds_cube {L N : ℕ} [NeZero N] (hL : L ≤ N) (t : Fin d → ℤ) :
    (shiftPatch N t).Embeds (cubeVertices d L) (cubePlaquettes d L) (cubeLinks d L) := by
  have hF : ∀ {e : IntLink d}, e ∈ cubeLinks d L ↔ ∀ i, 0 ≤ e.1 i ∧ e.1 i < L := fun {e} ↦ by
    rw [cubeLinks, mem_product, and_iff_left (mem_univ _), mem_latticeBox]
  have hT : ∀ {p : InfinitePlaquette d}, p ∈ cubePlaquettes d L ↔
      ∀ i, 0 ≤ p.1 i ∧ p.1 i < L - 1 := fun {p} ↦ by
    rw [cubePlaquettes, mem_product, and_iff_left (mem_univ _), mem_latticeBox]
  have hS : ∀ {x : Fin d → ℤ}, x ∈ cubeVertices d L ↔ ∀ i, 1 ≤ x i ∧ x i < L := mem_latticeBox
  refine ⟨fun e he e' he' h ↦ ?_, fun x hx y hy h ↦ wrapPoint_shift_inj (fun i ↦ ?_) h,
    fun p hp p' hp' h ↦ ?_, fun e he x hx h ↦ wrapPoint_shift_inj (fun i ↦ ?_) h,
    fun e he x hx h ↦ wrapPoint_shift_inj (fun i ↦ ?_) h, fun p hp s hs ↦ ?_, fun x hx e he ↦ ?_⟩
  · have h1 := Prod.ext_iff.1 h
    refine Prod.ext (wrapPoint_shift_inj (fun i ↦ ?_) h1.1) h1.2
    have h2 := hF.1 he i
    have h3 := hF.1 he' i
    omega
  · have h2 := hS.1 hx i
    have h3 := hS.1 hy i
    omega
  · have h1 := Prod.ext_iff.1 h
    refine Prod.ext (wrapPoint_shift_inj (fun i ↦ ?_) h1.1) h1.2
    have h2 := hT.1 hp i
    have h3 := hT.1 hp' i
    omega
  · have h2 := hF.1 he i
    have h3 := hS.1 hx i
    change e.1 i - x i < N ∧ x i - e.1 i < N
    omega
  · have h2 := hF.1 he i
    have h3 := hS.1 hx i
    have h4 := add_single_bounds e.1 e.2 i
    change (e.1 + Pi.single e.2 1 : Fin d → ℤ) i - x i < N ∧
      x i - (e.1 + Pi.single e.2 1 : Fin d → ℤ) i < N
    omega
  · have h1 := hT.1 hp
    rw [hF]
    intro i
    have h2 := h1 i
    simp only [infinitePlaquetteSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨h2.1, by linarith⟩
    · have h4 := add_single_bounds p.1 p.2.val.1 i
      constructor <;> dsimp only <;> linarith
    · have h4 := add_single_bounds p.1 p.2.val.2 i
      constructor <;> dsimp only <;> linarith
    · exact ⟨h2.1, by linarith⟩
  · obtain ⟨y, μ⟩ := (e : (Fin d → ZMod N) × Fin d)
    have hx' := hS.1 hx
    rcases he with h | h
    · exact ⟨(x, μ), hF.2 fun i ↦ ⟨by linarith [(hx' i).1], (hx' i).2⟩,
        Prod.ext (Eq.symm h) rfl⟩
    · refine ⟨(x - Pi.single μ 1, μ), hF.2 fun i ↦ ?_, Prod.ext ?_ rfl⟩
      · have h1 := add_single_bounds (x - Pi.single μ 1) μ i
        rw [sub_add_cancel] at h1
        have h2 := hx' i
        constructor <;> dsimp only <;> linarith
      · have h1 : wrapPoint N (x - Pi.single μ 1 + t) + Pi.single μ 1 = wrapPoint N (x + t) := by
          rw [← wrapPoint_add_single, add_right_comm, sub_add_cancel]
        exact add_right_cancel (h1.trans (Eq.symm h))

/-! ### The energies of cubes -/

variable (G d) in
/-- **The lowest eigenvalue of the sum of the terms in a cube** of side `L`. -/
def cubeEnergy (a b J h : ℝ) (L : ℕ) : ℝ :=
  partEnergy G (zLattice d) (infinitePlaquetteSteps (d := d)) (cubeVertices d L)
    (cubePlaquettes d L) (cubeLinks d L) a b J h

/-- The terms in the cube of side `L`. -/
abbrev CubeTerm (d L : ℕ) : Type :=
  (↥(cubePlaquettes d L) ⊕ ↥(cubeVertices d L)) ⊕ (↥(cubeLinks d L) ⊕ ↥(cubeLinks d L))

theorem sum_comp_le_sum {ι ι' : Type*} [Fintype ι] [Fintype ι'] {τ : ι' → ι}
    (hτ : Function.Injective τ) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) : ∑ j, g (τ j) ≤ ∑ i, g i := by
  exact (sum_map univ ⟨τ, hτ⟩ g).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ hg i)

/-- The image of a point of a small cube in a large one, in the block with the number `t`. -/
theorem block_mem {k L M : ℕ} (hk : k * L ≤ M) (t : Fin d → Fin k) {x : Fin d → ℤ} {l r : ℤ}
    (hx : x ∈ latticeBox d l r) :
    x + (fun i ↦ ((t i : ℕ) : ℤ) * L) ∈ latticeBox d l (M - (L - r)) := by
  rw [mem_latticeBox] at hx ⊢
  intro i
  have h1 := hx i
  have h2 : ((t i : ℕ) : ℤ) + 1 ≤ k := by exact_mod_cast (t i).isLt
  have h3 : (k : ℤ) * L ≤ M := by exact_mod_cast hk
  have h4 : (0 : ℤ) ≤ ((t i : ℕ) : ℤ) * L := by positivity
  have h5 : (((t i : ℕ) : ℤ) + 1) * L ≤ k * L := mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [Pi.add_apply]
  constructor <;> linarith

theorem block_inj {k L : ℕ} {t t' : Fin d → Fin k} {x x' : Fin d → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < L) (hx' : ∀ i, 0 ≤ x' i ∧ x' i < L)
    (h : x + (fun i ↦ ((t i : ℕ) : ℤ) * L) = x' + fun i ↦ ((t' i : ℕ) : ℤ) * L) :
    t = t' ∧ x = x' := by
  have key : ∀ i, (t i : ℕ) = t' i ∧ x i = x' i := fun i ↦ by
    have h1 := congrFun h i
    rw [Pi.add_apply, Pi.add_apply] at h1
    have h2 := hx i
    have h3 := hx' i
    have hL : (0 : ℤ) < L := h2.1.trans_lt h2.2
    have h4 := congrArg (· / (L : ℤ)) h1
    simp only [Int.add_mul_ediv_right _ _ hL.ne', Int.ediv_eq_zero_of_lt h2.1 h2.2,
      Int.ediv_eq_zero_of_lt h3.1 h3.2, zero_add] at h4
    exact ⟨by exact_mod_cast h4, by rw [h4] at h1; exact add_right_cancel h1⟩
  exact ⟨funext fun i ↦ Fin.ext (key i).1, funext fun i ↦ (key i).2⟩

/-- The terms of the small cubes among those of a large one. -/
def blockTerm {k L M : ℕ} (hk : k * L ≤ M) (x : (Fin d → Fin k) × CubeTerm d L) : CubeTerm d M :=
  have hT : ∀ p : ↥(cubePlaquettes d L), ((p.val.1 + fun i ↦ ((x.1 i : ℕ) : ℤ) * L, p.val.2) :
      InfinitePlaquette d) ∈ cubePlaquettes d M := fun p ↦ mem_product.2 ⟨by
    have := block_mem hk x.1 (mem_product.1 p.property).1
    rwa [sub_sub_cancel] at this, mem_univ _⟩
  have hS : ∀ v : ↥(cubeVertices d L), (v.val + fun i ↦ ((x.1 i : ℕ) : ℤ) * L) ∈
      cubeVertices d M := fun v ↦ by
    have := block_mem hk x.1 v.property
    rwa [sub_self, sub_zero] at this
  have hF : ∀ e : ↥(cubeLinks d L), ((e.val.1 + fun i ↦ ((x.1 i : ℕ) : ℤ) * L, e.val.2) :
      IntLink d) ∈ cubeLinks d M := fun e ↦ mem_product.2 ⟨by
    have := block_mem hk x.1 (mem_product.1 e.property).1
    rwa [sub_self, sub_zero] at this, mem_univ _⟩
  Sum.map (Sum.map (fun p ↦ ⟨_, hT p⟩) fun v ↦ ⟨_, hS v⟩)
    (Sum.map (fun e ↦ ⟨_, hF e⟩) fun e ↦ ⟨_, hF e⟩) x.2

theorem blockTerm_injective {k L M : ℕ} (hk : k * L ≤ M) :
    Function.Injective (blockTerm (d := d) hk) := by
  have hF : ∀ {e : IntLink d}, e ∈ cubeLinks d L → ∀ i, 0 ≤ e.1 i ∧ e.1 i < L := fun {e} he ↦
    mem_latticeBox.1 (mem_product.1 he).1
  have hT : ∀ {p : InfinitePlaquette d}, p ∈ cubePlaquettes d L → ∀ i, 0 ≤ p.1 i ∧ p.1 i < L :=
    fun {p} hp i ↦ by
      have := mem_latticeBox.1 (mem_product.1 hp).1 i
      exact ⟨this.1, by linarith [this.2]⟩
  have hS : ∀ {x : Fin d → ℤ}, x ∈ cubeVertices d L → ∀ i, 0 ≤ x i ∧ x i < L := fun {x} hx i ↦ by
    have := mem_latticeBox.1 hx i
    exact ⟨by linarith [this.1], this.2⟩
  rintro ⟨t, (p | v) | (e | e)⟩ ⟨t', (p' | v') | (e' | e')⟩ h <;>
    simp only [blockTerm, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h
  · have h2 := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    obtain ⟨rfl, h1⟩ := block_inj (hT p.property) (hT p'.property) h2.1
    rw [show p = p' from Subtype.ext (Prod.ext h1 h2.2)]
  · obtain ⟨rfl, h1⟩ := block_inj (hS v.property) (hS v'.property) (Subtype.ext_iff.1 h)
    rw [show v = v' from Subtype.ext h1]
  · have h2 := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    obtain ⟨rfl, h1⟩ := block_inj (hF e.property) (hF e'.property) h2.1
    rw [show e = e' from Subtype.ext (Prod.ext h1 h2.2)]
  · have h2 := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    obtain ⟨rfl, h1⟩ := block_inj (hF e.property) (hF e'.property) h2.1
    rw [show e = e' from Subtype.ext (Prod.ext h1 h2.2)]

/-- A term of a block is the term of the large cube. -/
theorem index_blockTerm {k L M N : ℕ} [NeZero N] (hk : k * L ≤ M) (hL : L ≤ N) (hM : M ≤ N)
    (x : (Fin d → Fin k) × CubeTerm d L) :
    (embeds_cube hM 0).index (blockTerm hk x) =
      (embeds_cube hL fun i ↦ ((x.1 i : ℕ) : ℤ) * L).index x.2 := by
  obtain ⟨t, (p | v) | (e | e)⟩ := x
  · exact congrArg (fun y ↦ Sum.inl (Sum.inl (wrapPoint N y, p.val.2))) (add_zero _)
  · exact congrArg (fun y ↦ Sum.inl (Sum.inr (wrapPoint N y))) (add_zero _)
  · exact congrArg (fun y ↦ Sum.inr (Sum.inl (wrapPoint N y, e.val.2))) (add_zero _)
  · exact congrArg (fun y ↦ Sum.inr (Sum.inr (wrapPoint N y, e.val.2))) (add_zero _)

theorem termWeight_blockTerm {k L M : ℕ} (hk : k * L ≤ M) (a b J h : ℝ)
    (x : (Fin d → Fin k) × CubeTerm d L) :
    termWeight a b J h (blockTerm hk x) = termWeight a b J h x.2 := by
  obtain ⟨t, (p | v) | (e | e)⟩ := x <;> rfl

variable {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
include ha hb hJ hh

theorem cubeEnergy_nonneg (L : ℕ) : 0 ≤ cubeEnergy G d a b J h L := by
  obtain ⟨f, hf, hfe⟩ :=
    (embeds_cube (d := d) (Nat.le_succ L) 0).exists_partEnergy_eq (G := G) a b J h
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  refine nonneg_of_mul_nonneg_left (hfe ▸ sum_nonneg fun j _ ↦ ?_) hn
  exact mul_nonneg (termWeight_nonneg ha hb hJ hh j) (excitation_nonneg _ _ f _)

/-- **The energy of a cube is at least that of the smaller cubes in it.** -/
theorem mul_cubeEnergy_le (hd : d ≠ 0) {k L M : ℕ} (hk : k * L ≤ M) :
    (k : ℝ) ^ d * cubeEnergy G d a b J h L ≤ cubeEnergy G d a b J h M := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.cast_zero, zero_pow hd, zero_mul]
    exact cubeEnergy_nonneg ha hb hJ hh M
  have hL : L ≤ M + 1 := (Nat.le_mul_of_pos_left L hk0).trans (hk.trans (Nat.le_succ M))
  obtain ⟨f, hf, hfe⟩ :=
    (embeds_cube (d := d) (Nat.le_succ M) 0).exists_partEnergy_eq (G := G) a b J h
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hn
  change _ ≤ partEnergy G _ _ _ _ _ a b J h * ‖f‖ ^ 2
  rw [← hfe]
  have h1 : ∀ t : Fin d → Fin k, cubeEnergy G d a b J h L * ‖f‖ ^ 2 ≤
      ∑ j, termWeight a b J h j *
        excitation (hypercubicTorus (M + 1) d) (hypercubicSquares (M + 1) d) f
          ((embeds_cube hL fun i ↦ ((t i : ℕ) : ℤ) * L).index j) := fun t ↦
    (embeds_cube hL fun i ↦ ((t i : ℕ) : ℤ) * L).partEnergy_le a b J h f
  have h2 := sum_le_sum fun t (_ : t ∈ univ) ↦ h1 t
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, ← mul_assoc, ← Fintype.sum_prod_type'] at h2
  refine h2.trans (le_trans (le_of_eq ?_) (sum_comp_le_sum (blockTerm_injective (d := d) hk)
    fun j ↦ mul_nonneg (termWeight_nonneg ha hb hJ hh j) (excitation_nonneg _ _ f _)))
  exact sum_congr rfl fun x _ ↦ by
    rw [termWeight_blockTerm, index_blockTerm hk hL (Nat.le_succ M)]
    rfl

omit ha hb hJ hh in
/-- The number of the terms in a cube. -/
theorem card_cubeTerm (d L : ℕ) : Fintype.card (CubeTerm d L) =
    (Fintype.card (Plane d) + 1) * (L - 1) ^ d + 2 * d * L ^ d := by
  have h1 : Fintype.card ↥(cubePlaquettes d L) = (L - 1) ^ d * Fintype.card (Plane d) := by
    rw [Fintype.card_coe, cubePlaquettes, card_product, card_latticeBox, card_univ]
    congr 2
    omega
  have h2 : Fintype.card ↥(cubeVertices d L) = (L - 1) ^ d := by
    rw [Fintype.card_coe, cubeVertices, card_latticeBox]
    congr 1
    omega
  have h3 : Fintype.card ↥(cubeLinks d L) = L ^ d * d := by
    rw [Fintype.card_coe, cubeLinks, card_product, card_latticeBox, card_univ, Fintype.card_fin]
    congr 2
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, h1, h2, h3]
  ring

/-- **The energy of the torus is at least that of the cube.** -/
theorem cubeEnergy_le {L : ℕ} [NeZero L] {E₀ : ℝ}
    {f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)}
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    cubeEnergy G d a b J h L ≤ E₀ := by
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
  refine le_of_mul_le_mul_right ?_ hn
  rw [← eigenvalue_mul_norm hf.energy, re_inner_eq_sum]
  refine ((embeds_cube (le_refl L) 0).partEnergy_le a b J h f).trans ?_
  refine le_trans (le_of_eq ?_) (sum_comp_le_sum (embeds_cube (le_refl L) 0).index.injective
    fun i ↦ mul_nonneg (termWeight_nonneg ha hb hJ hh i) (excitation_nonneg _ _ f i))
  refine sum_congr rfl fun j _ ↦ ?_
  rcases j with (p | v) | (e | e) <;> rfl

/-- **The energy of the torus is at most that of the cube and a boundary term.** -/
theorem le_cubeEnergy_add {L : ℕ} [NeZero L] {E₀ : ℝ}
    {f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)}
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    E₀ ≤ cubeEnergy G d a b J h L + (a + b + J + h) *
      ((Fintype.card (Plane d) + 1) * ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d)) := by
  classical
  obtain ⟨f', hf', hfe⟩ :=
    (embeds_cube (d := d) (le_refl L) 0).exists_partEnergy_eq (G := G) a b J h
  have hn : 0 < ‖f'‖ ^ 2 := by positivity
  set τ := (embeds_cube (d := d) (le_refl L) 0).index with hτ
  set w := a + b + J + h with hw
  have h1 : E₀ * ‖f'‖ ^ 2 ≤ ∑ i, termWeight a b J h i *
      excitation (shiftPatch L (0 : Fin d → ℤ)).Λ (shiftPatch L 0).plaq f' i :=
    (hf.lowest f').trans_eq (re_inner_eq_sum (hypercubicTorus L d) (hypercubicSquares L d) a b J h
      f')
  rw [← sum_add_sum_compl (univ.map τ), sum_map] at h1
  refine le_of_mul_le_mul_right (h1.trans ?_) hn
  rw [add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · change _ = partEnergy G _ _ _ _ _ a b J h * ‖f'‖ ^ 2
    rw [← hfe]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases j with (p | v) | (e | e) <;> rfl
  · refine (sum_le_card_nsmul _ _ (w * ‖f'‖ ^ 2) fun i _ ↦ mul_le_mul (termWeight_le ha hb hJ hh i)
      (excitation_le _ _ f' i) (excitation_nonneg _ _ f' i) (by positivity)).trans (le_of_eq ?_)
    have h2 : ((univ.map τ)ᶜ.card : ℝ) =
        (Fintype.card (Plane d) + 1) * ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d) := by
      rw [card_compl, card_map, card_univ,
        Nat.cast_sub (Fintype.card_le_of_injective τ τ.injective)]
      have h3 := card_cubeTerm d L
      have h4 : Fintype.card (((Fin d → ZMod L) × Plane d ⊕ (Fin d → ZMod L)) ⊕
          ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L) × Fin d)) =
            (Fintype.card (Plane d) + 1) * L ^ d + 2 * d * L ^ d := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card,
          Fintype.card_fin]
        ring
      have h5 : ((Fintype.card (((Fin d → ZMod L) × Plane d ⊕ (Fin d → ZMod L)) ⊕
          ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L) × Fin d)) : ℕ) : ℝ) -
            (Fintype.card (CubeTerm d L) : ℕ) = (Fintype.card (Plane d) + 1) *
              ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d) := by
        rw [h3, h4]
        push_cast
        ring
      exact h5
    rw [nsmul_eq_mul, h2]
    ring

/-- **The lowest energy per vertex converges**, over all sides of the torus, in every dimension. -/
theorem exists_energyDensity_dimensions (hd : d ≠ 0) : ∃ e : ℝ, ∀ E₀ : ℕ → ℝ,
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∃ f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 e) := by
  set w := a + b + J + h with hw
  have hw0 : 0 ≤ w := by positivity
  set c : ℝ := Fintype.card (Plane d) + 1 with hc
  have hbound : ∀ L : ℕ, cubeEnergy G d a b J h L ≤ w * (c + 2 * d) * (L : ℝ) ^ d := fun L ↦ by
    obtain ⟨f, hf, hfe⟩ :=
      (embeds_cube (d := d) (Nat.le_succ L) 0).exists_partEnergy_eq (G := G) a b J h
    have hn : 0 < ‖f‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_right (hfe.ge.trans ?_) hn
    refine (sum_le_card_nsmul _ _ (w * ‖f‖ ^ 2) fun j _ ↦ mul_le_mul (termWeight_le ha hb hJ hh j)
      (excitation_le _ _ f _) (excitation_nonneg _ _ f _) hw0).trans ?_
    rw [card_univ, nsmul_eq_mul, card_cubeTerm]
    have h1 : ((L - 1 : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.sub_le L 1)) d
    have hc0 : 0 ≤ c := by positivity
    push_cast
    calc _ ≤ (c * (L : ℝ) ^ d + 2 * d * (L : ℝ) ^ d) * (w * ‖f‖ ^ 2) := by gcongr
      _ = _ := by ring
  obtain ⟨e, he, -⟩ := FluxTail.exists_tendsto_div_pow (a := fun L ↦ -cubeEnergy G d a b J h L)
    (d := d) (C := w * (c + 2 * d)) (fun L ↦ neg_le_neg (hbound L)) fun k L M hk ↦ by
      rw [mul_neg]
      exact neg_le_neg (mul_cubeEnergy_le ha hb hJ hh hd hk)
  refine ⟨-e, fun E₀ hE ↦ ?_⟩
  have h1 : Tendsto (fun L : ℕ ↦ cubeEnergy G d a b J h L / (L : ℝ) ^ d) atTop (𝓝 (-e)) :=
    he.neg.congr fun L ↦ by rw [neg_div, neg_neg]
  have h2 : Tendsto (fun L : ℕ ↦ ((L - 1 : ℕ) : ℝ) / L) atTop (𝓝 1) := by
    have h3 : Tendsto (fun L : ℕ ↦ 1 - (1 : ℝ) / L) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : (L : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hL, Nat.cast_one, sub_div, div_self this]
  have h3 : Tendsto (fun L : ℕ ↦ cubeEnergy G d a b J h L / (L : ℝ) ^ d +
      w * (c * (1 - (((L - 1 : ℕ) : ℝ) / L) ^ d))) atTop (𝓝 (-e)) := by
    have h4 := h1.add (((h2.pow d).const_sub 1).const_mul c |>.const_mul w)
    rwa [one_pow, sub_self, mul_zero, mul_zero, add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h3 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with L hL
    have : NeZero L := ⟨by omega⟩
    obtain ⟨f, hf⟩ := hE L hL
    exact div_le_div_of_nonneg_right (cubeEnergy_le ha hb hJ hh hf) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with L hL
    have : NeZero L := ⟨by omega⟩
    have hL0 : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    obtain ⟨f, hf⟩ := hE L hL
    rw [div_le_iff₀ hL0]
    refine (le_cubeEnergy_add ha hb hJ hh hf).trans (le_of_eq ?_)
    rw [div_pow, ← hw, ← hc]
    field_simp

end LGT.GroupElement

end
