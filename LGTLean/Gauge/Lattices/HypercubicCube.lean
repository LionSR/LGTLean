/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Gauge.Lattices.HypercubicFlow
import Mathlib.Data.Int.Interval

/-!
# The cube `{0, …, L - 1}^d` in the lattice `ℤ^d`

The open hypercubic lattice `LGT.hypercubicOpen L d` is a part of the infinite lattice
`LGT.hypercubicTorus 0 d`: its vertices, links and squares are vertices, links and squares of `ℤ^d`
(`LGT.cubeVertex`, `LGT.cubeLink`, `LGT.cubeSquare`), and the flow of a square is the same in both
(`LGT.flow_cubeSquare`). The squares of `ℤ^d` with a link in the cube that are not squares of the
cube start in the set `{-1, …, L - 1}^d ∖ {0, …, L - 2}^d` (`LGT.exists_cubeBoundary`), so that
there are at most `(d (d - 1)/2) ((L + 1)^d - (L - 1)^d)` of them. The cube has `(1 - 1/L) L^d`
links in every direction and `(1 - 1/L)² L^d` squares in every plane (`LGT.sum_cubeLink`,
`LGT.sum_cubeSquare`).

## Main definitions

* `LGT.cubeVertex`, `LGT.cubeLink`, `LGT.cubeSquare` — the cube as a part of `ℤ^d`.

## Main results

* `LGT.flow_cubeSquare`, `LGT.flow_cubeSquare_of_notMem` — the flow of a square of the cube.
* `LGT.sum_cubeLink`, `LGT.sum_cubeSquare` — sums over the cube.
* `LGT.exists_cubeBoundary` — the squares at the boundary of the cube.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-- A vertex of the cube `{0, …, L - 1}^d` as a vertex of `ℤ^d`. -/
def cubeVertex (x : Fin d → Fin L) : Fin d → ZMod 0 :=
  fun κ ↦ ((x κ : ℕ) : ℤ)

theorem injective_cubeVertex : Function.Injective (cubeVertex : (Fin d → Fin L) → _) :=
  fun _ _ h ↦ funext fun κ ↦ Fin.ext (Int.ofNat_inj.1 (congrFun h κ))

/-- A link of the cube `{0, …, L - 1}^d` as a link of `ℤ^d`. -/
def cubeLink : HypercubicOpenLink L d ↪ (Fin d → ZMod 0) × Fin d where
  toFun e := (cubeVertex e.1.1, e.1.2)
  inj' _ _ h := Subtype.ext (Prod.ext (injective_cubeVertex (Prod.ext_iff.1 h).1)
    (Prod.ext_iff.1 h).2)

/-- A square of the cube `{0, …, L - 1}^d` as a square of `ℤ^d`. -/
def cubeSquare :
    HypercubicOpenSquare L d ↪ (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2} where
  toFun p := (cubeVertex p.1.1.1, ⟨p.1.1.2.1, p.2⟩)
  inj' _ _ h := Subtype.ext (Subtype.ext (Prod.ext (injective_cubeVertex (Prod.ext_iff.1 h).1)
    (Subtype.ext (congrArg Subtype.val (Prod.ext_iff.1 h).2 :))))

/-- The steps of the cube are those of `ℤ^d`. -/
theorem cubeVertex_step (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) :
    cubeVertex (hypercubicOpenStep x μ h) = cubeVertex x + Pi.single μ 1 := by
  funext κ
  change (((hypercubicOpenStep x μ h κ : Fin L) : ℕ) : ℤ) = ((x κ : ℕ) : ℤ) + _
  by_cases hκ : κ = μ
  · subst hκ
    rw [hypercubicOpenStep_self, Pi.single_eq_same]
    rfl
  · rw [hypercubicOpenStep_of_ne _ _ hκ, Pi.single_eq_of_ne hκ]
    exact (add_zero _).symm

private theorem flow_eq (p : HypercubicOpenSquare L d) :
    (hypercubicPlaquette (cubeVertex p.1.1.1) p.1.1.2.1.1 p.1.1.2.1.2).flow =
      Pi.single (cubeLink p.1.link₁) 1 + Pi.single (cubeLink p.1.link₂) 1 -
        Pi.single (cubeLink p.1.link₃) 1 - Pi.single (cubeLink p.1.link₄) 1 := by
  have h2 : cubeLink p.1.link₂ = (cubeVertex p.1.1.1 + Pi.single p.1.1.2.1.1 1, p.1.1.2.1.2) :=
    Prod.ext (cubeVertex_step _ _ p.1.2.1) rfl
  have h3 : cubeLink p.1.link₃ = (cubeVertex p.1.1.1 + Pi.single p.1.1.2.1.2 1, p.1.1.2.1.1) :=
    Prod.ext (cubeVertex_step _ _ p.1.2.2) rfl
  rw [flow_hypercubicPlaquette, h2, h3]
  rfl

/-- **The flow of a square of the cube** is that of the square of `ℤ^d`. -/
theorem flow_cubeSquare (p : HypercubicOpenSquare L d) (e : HypercubicOpenLink L d) :
    (hypercubicPlaquette (cubeVertex p.1.1.1) p.1.1.2.1.1 p.1.1.2.1.2).flow (cubeLink e) =
      (hypercubicOpenSquare p).2.flow e := by
  have h1 : ∀ l : HypercubicOpenLink L d,
      (Pi.single (cubeLink l) 1 : (Fin d → ZMod 0) × Fin d → ℤ) (cubeLink e) =
        (Pi.single l 1 : HypercubicOpenLink L d → ℤ) e := fun l ↦ by
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr cubeLink.injective.eq_iff rfl rfl
  rw [flow_eq, hypercubicOpenSquare, flow_hypercubicOpenPlaquette]
  simp only [Pi.sub_apply, Pi.add_apply, h1]

/-- A square of the cube has no flow on the links of `ℤ^d` outside the cube. -/
theorem flow_cubeSquare_of_notMem (p : HypercubicOpenSquare L d) {e : (Fin d → ZMod 0) × Fin d}
    (he : e ∉ Set.range (cubeLink : HypercubicOpenLink L d ↪ _)) :
    (hypercubicPlaquette (cubeVertex p.1.1.1) p.1.1.2.1.1 p.1.1.2.1.2).flow e = 0 := by
  have h1 : ∀ l : HypercubicOpenLink L d,
      (Pi.single (cubeLink l) 1 : (Fin d → ZMod 0) × Fin d → ℤ) e = 0 := fun l ↦
    Pi.single_eq_of_ne (fun h2 ↦ he ⟨_, h2.symm⟩) _
  rw [flow_eq]
  simp only [Pi.sub_apply, Pi.add_apply, h1]
  norm_num

/-- A sum over the links of the cube of numbers that depend on the direction only. -/
theorem sum_cubeLink (hL : 0 < L) (a : Fin d → ℝ) :
    ∑ e ∈ univ.map (cubeLink (L := L) (d := d)), a e.2 =
      (1 - 1 / (L : ℝ)) * (L : ℝ) ^ d * ∑ μ, a μ := by
  classical
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  let e₁ : HypercubicOpenLink L d ≃ Σ μ : Fin d, {x : Fin d → Fin L // (x μ : ℕ) + 1 < L} :=
    { toFun := fun e ↦ ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
      invFun := fun s ↦ ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : ∑ e ∈ univ.map (cubeLink (L := L) (d := d)), a e.2 = ∑ s, a (e₁.symm s).1.2 := by
    rw [sum_map]
    exact (e₁.symm.sum_comp fun e ↦ a e.1.2).symm
  rw [h1, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  change ∑ _x : {x : Fin d → Fin L // (x μ : ℕ) + 1 < L}, a μ = _
  rw [sum_const, card_univ, Fintype.card_subtype, card_filter_succ_lt_dir, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_sub hL, Nat.cast_pow, Nat.cast_one]
  congr 1
  have hd := μ.pos
  have h2 : (L : ℝ) ^ d = L ^ (d - 1) * L := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h2]
  field_simp

/-- A sum over the squares of the cube of numbers that depend on the directions only. -/
theorem sum_cubeSquare (hL : 0 < L) (b : {μν : Fin d × Fin d // μν.1 < μν.2} → ℝ) :
    ∑ p ∈ univ.map (cubeSquare (L := L) (d := d)), b p.2 =
      (1 - 1 / (L : ℝ)) ^ 2 * (L : ℝ) ^ d * ∑ q, b q := by
  classical
  let e₂ : HypercubicOpenSquare L d ≃ Σ q : {q : Fin d × Fin d // q.1 < q.2},
      {x : Fin d → Fin L // (x q.1.1 : ℕ) + 1 < L ∧ (x q.1.2 : ℕ) + 1 < L} :=
    { toFun := fun p ↦ ⟨⟨p.1.1.2.1, p.2⟩, ⟨p.1.1.1, p.1.2⟩⟩
      invFun := fun s ↦ ⟨⟨(s.2.1, ⟨s.1.1, s.1.2.ne⟩), s.2.2⟩, s.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : ∑ p ∈ univ.map (cubeSquare (L := L) (d := d)), b p.2 =
      ∑ s, b ⟨(e₂.symm s).1.1.2.1, (e₂.symm s).2⟩ := by
    rw [sum_map]
    exact (e₂.symm.sum_comp fun p ↦ b ⟨p.1.1.2.1, p.2⟩).symm
  rw [h1, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  change ∑ _x : {x : Fin d → Fin L // (x q.1.1 : ℕ) + 1 < L ∧ (x q.1.2 : ℕ) + 1 < L}, b q = _
  rw [sum_const, card_univ, nsmul_eq_mul, card_filter_succ_lt_two q.2.ne hL]

/-- **The boundary of the cube.** The squares of `ℤ^d` that have a link in the cube
`{0, …, L - 1}^d` and are not squares of the cube lie in a set of
`(d (d - 1)/2) ((L + 1)^d - (L - 1)^d)` squares. -/
theorem exists_cubeBoundary (hL : 0 < L) :
    ∃ D : Finset ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}),
      (D.card : ℝ) = d * (d - 1) / 2 * ((L + 1) ^ d - (L - 1) ^ d) ∧
        ∀ p, p ∉ univ.map (cubeSquare : HypercubicOpenSquare L d ↪ _) →
          ∀ e : HypercubicOpenLink L d,
            (hypercubicPlaquette p.1 p.2.1.1 p.2.1.2).flow (cubeLink e) ≠ 0 → p ∈ D := by
  classical
  set B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc (-1) (L - 1) with hB
  set B' : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc 0 (L - 2) with hB'
  have hB'B : B' ⊆ B := Fintype.piFinset_subset _ _ fun _ ↦ Icc_subset_Icc (by omega) (by omega)
  let D : Finset ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}) :=
    ((B \ B' : Finset (Fin d → ℤ)) : Finset (Fin d → ZMod 0)) ×ˢ univ
  refine ⟨D, ?_, ?_⟩
  · have h1 : B.card = (L + 1) ^ d := by
      rw [hB, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    have h2 : B'.card = (L - 1) ^ d := by
      rw [hB', Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    have h3 : (2 : ℝ) * Fintype.card {q : Fin d × Fin d // q.1 < q.2} = d * (d - 1) := by
      have h2 := two_mul_card_lt_pairs d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have h3 := congrArg (Nat.cast (R := ℝ)) h2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd] at h3
        simpa using h3
    have h4 : D.card = (B \ B').card * Fintype.card {q : Fin d × Fin d // q.1 < q.2} :=
      (card_product _ _).trans (by rw [card_univ])
    have h5 : ((B \ B').card : ℝ) = (L + 1) ^ d - (L - 1) ^ d := by
      rw [card_sdiff_of_subset hB'B, Nat.cast_sub (card_le_card hB'B), h1, h2, Nat.cast_pow,
        Nat.cast_pow, Nat.cast_sub hL]
      push_cast
      rfl
    rw [h4, Nat.cast_mul, h5]
    linear_combination (((L : ℝ) + 1) ^ d - (L - 1) ^ d) / 2 * h3
  · rintro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ hp e he
    refine mem_product.2 ⟨mem_sdiff.2 ⟨Fintype.mem_piFinset.2 fun κ ↦ ?_, fun hx ↦ hp ?_⟩,
      mem_univ _⟩
    · -- the link of the cube starts at `x`, `x + μ̂` or `x + ν̂`
      rw [flow_hypercubicPlaquette] at he
      have h1 : ∃ a : Fin d → ZMod 0, (∀ κ, (a κ : ℤ) = 0 ∨ (a κ : ℤ) = 1) ∧
          cubeVertex e.1.1 = x + a := by
        by_contra hne
        push Not at hne
        have hs : ∀ ρ : Fin d, ∀ κ, ((Pi.single ρ 1 : Fin d → ZMod 0) κ : ℤ) = 0 ∨
            ((Pi.single ρ 1 : Fin d → ZMod 0) κ : ℤ) = 1 := fun ρ κ ↦ by
          by_cases h : κ = ρ
          · subst h
            exact Or.inr (Pi.single_eq_same _ _)
          · exact Or.inl (Pi.single_eq_of_ne h _)
        have h2 := hne 0 fun _ ↦ Or.inl rfl
        rw [add_zero] at h2
        refine he ?_
        have h3 : ∀ (y : Fin d → ZMod 0) (ρ : Fin d), cubeVertex e.1.1 ≠ y →
            (Pi.single (y, ρ) 1 : (Fin d → ZMod 0) × Fin d → ℤ) (cubeLink e) = 0 := fun y ρ hy ↦
          Pi.single_eq_of_ne (fun h ↦ hy (congrArg Prod.fst h)) _
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [h3 _ _ h2, h3 _ _ h2, h3 _ _ (hne _ (hs _)), h3 _ _ (hne _ (hs _))]
        norm_num
      obtain ⟨a, ha, hxa⟩ := h1
      have h2 : ∀ m k b : ℤ, 0 ≤ m → m < L → m = k + b → b = 0 ∨ b = 1 → k ∈ Icc (-1) (L - 1 : ℤ) :=
        fun m k b _ _ _ _ ↦ mem_Icc.2 (by omega)
      exact h2 _ _ _ (Int.natCast_nonneg _) (Int.ofNat_lt.2 (e.1.1 κ).2) (congrFun hxa κ) (ha κ)
    · -- a square that starts in `{0, …, L - 2}^d` belongs to the cube
      obtain ⟨y, rfl⟩ : ∃ y : Fin d → ℤ, y = x := ⟨x, rfl⟩
      have h1 : ∀ κ, 0 ≤ y κ ∧ y κ ≤ L - 2 := fun κ ↦ mem_Icc.1 (Fintype.mem_piFinset.1 hx κ)
      have h2 : ∀ κ, (y κ).toNat + 1 < L := fun κ ↦ by have := h1 κ; omega
      refine mem_map.2 ⟨⟨⟨(fun κ ↦ ⟨(y κ).toNat, by have := h2 κ; omega⟩,
        ⟨(μ, ν), hμν.ne⟩), h2 μ, h2 ν⟩, hμν⟩, mem_univ _, Prod.ext (funext fun κ ↦ ?_) rfl⟩
      exact Int.toNat_of_nonneg (h1 κ).1

end LGT
