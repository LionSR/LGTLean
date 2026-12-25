/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.LoopPotential
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The plaquettes of the infinite hypercubic lattice

The links of `ℤ^d` are the pairs `(y, μ)` of a vertex and a direction, `(y, μ)` leads from `y` to
`y + e_μ` (`LGT.InfiniteLink`), and the plaquettes are the triples `(y, μ, ν)` with `μ < ν`
(`LGT.InfinitePlaquette`). They form the locally finite family `LGT.infinitePlaquettes`:

* every link is on at most `2(d-1)` plaquettes (`LGT.card_through_infinitePlaquettes_le`);
* the distances of the links of a plaquette from a vertex `o`, `LGT.linkDistance o`, the sum of the
  distances of the coordinates, differ by at most `2` (`LGT.linkDistance_le_of_mem`);
* `Σ_x 2^{-ρ(x)} ≤ d 3^d` (`LGT.sum_linkDistance_le`), and the ball of radius `R` has at most
  `d (2R+1)^d` links (`LGT.card_le_of_linkDistance_le`).

Hence the magnetic energy of `ℤ^d` has finite range (`LGT.isFiniteRange_infinitePlaquettes`).
-/

open ManyBody

noncomputable section

namespace LGT

/-- **The links of `ℤ^d`**: a vertex and a direction. -/
abbrev InfiniteLink (d : ℕ) : Type := (Fin d → ℤ) × Fin d

/-- **The plaquettes of `ℤ^d`**: a vertex and two directions in increasing order. -/
abbrev InfinitePlaquette (d : ℕ) : Type := (Fin d → ℤ) × {p : Fin d × Fin d // p.1 < p.2}

variable {d : ℕ}

/-- The boundary of a plaquette, `(y, μ) (y + e_μ, ν) (y + e_ν, μ)⁻¹ (y, ν)⁻¹`. -/
def infinitePlaquetteSteps (p : InfinitePlaquette d) : List (InfiniteLink d × Bool) :=
  [((p.1, p.2.val.1), false), ((p.1 + Pi.single p.2.val.1 1, p.2.val.2), false),
    ((p.1 + Pi.single p.2.val.2 1, p.2.val.1), true), ((p.1, p.2.val.2), true)]

theorem mem_loopLinks_infinitePlaquetteSteps {p : InfinitePlaquette d} {x : InfiniteLink d} :
    x ∈ loopLinks (infinitePlaquetteSteps p) ↔ x = (p.1, p.2.val.1) ∨
      x = (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∨
        x = (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∨ x = (p.1, p.2.val.2) := by
  simp only [loopLinks, infinitePlaquetteSteps, List.map_cons, List.map_nil, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false]

theorem add_single_ne (y : Fin d → ℤ) (μ : Fin d) : y + Pi.single μ 1 ≠ y := fun h ↦ by
  have := congrFun h μ
  simp at this

/-- Two different directions in increasing order. -/
def sortDirections {μ ν : Fin d} (h : ν ≠ μ) : {p : Fin d × Fin d // p.1 < p.2} :=
  if h' : μ < ν then ⟨(μ, ν), h'⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.1 h') h⟩

/-- **The plaquettes of `ℤ^d`** as a locally finite family of closed paths. -/
def infinitePlaquettes (d : ℕ) : LoopFamily (InfiniteLink d) (InfinitePlaquette d) where
  steps := infinitePlaquetteSteps
  nodup p := by
    obtain ⟨y, ⟨μ, ν⟩, h⟩ := p
    have h' : μ ≠ ν := ne_of_lt h
    have h1 := add_single_ne y μ
    have h2 := add_single_ne y ν
    simp only [infinitePlaquetteSteps, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false, not_or, not_and, not_false_iff, List.nodup_nil,
      and_true]
    exact ⟨⟨fun _ ↦ h', fun e ↦ (h2 e.symm).elim, fun _ ↦ h'⟩,
      ⟨fun _ ↦ h'.symm, fun e ↦ (h1 e).elim⟩, fun _ ↦ h'⟩
  ne_nil p := by simp [infinitePlaquetteSteps]
  through x :=
    ((((Finset.univ.erase x.2).attach ×ˢ (Finset.univ : Finset Bool)).image fun a ↦
      ((if a.2 then x.1 - Pi.single a.1.val 1 else x.1),
        sortDirections (Finset.mem_erase.1 a.1.property).1)).filter fun p ↦
          x ∈ loopLinks (infinitePlaquetteSteps p))
  mem_through p x := by
    refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨?_, h⟩⟩
    obtain ⟨y, ⟨μ, ν⟩, hμν⟩ := p
    have hne : μ ≠ ν := ne_of_lt hμν
    refine Finset.mem_image.2 ?_
    rcases mem_loopLinks_infinitePlaquetteSteps.1 h with rfl | rfl | rfl | rfl
    · refine ⟨(⟨ν, Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩⟩, false), by simp, ?_⟩
      simp [sortDirections, hμν]
    · refine ⟨(⟨μ, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩⟩, true), by simp, ?_⟩
      simp [sortDirections, not_lt.2 (le_of_lt (show μ < ν from hμν))]
    · refine ⟨(⟨ν, Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩⟩, true), by simp, ?_⟩
      simp [sortDirections, hμν]
    · refine ⟨(⟨μ, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩⟩, false), by simp, ?_⟩
      simp [sortDirections, not_lt.2 (le_of_lt (show μ < ν from hμν))]

/-- **Every link is on at most `2(d-1)` plaquettes.** -/
theorem card_through_infinitePlaquettes_le (x : InfiniteLink d) :
    ((infinitePlaquettes d).through x).card ≤ 2 * (d - 1) := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### Distances -/

/-- The distance of the link `(y, μ)` from the vertex `o`, `Σ_i |y_i - o_i|`. -/
def linkDistance (o : Fin d → ℤ) (x : InfiniteLink d) : ℕ := ∑ i, (x.1 i - o i).natAbs

theorem sum_natAbs_add_single (o y : Fin d → ℤ) (μ : Fin d) :
    ∑ i, ((y + Pi.single μ 1 : Fin d → ℤ) i - o i).natAbs ≤ ∑ i, (y i - o i).natAbs + 1 ∧
      ∑ i, (y i - o i).natAbs ≤ ∑ i, ((y + Pi.single μ 1 : Fin d → ℤ) i - o i).natAbs + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
    ← Finset.add_sum_erase (a := μ) Finset.univ (fun i ↦ (y i - o i).natAbs) (Finset.mem_univ μ)]
  have h : ∑ i ∈ Finset.univ.erase μ, ((y + Pi.single μ 1 : Fin d → ℤ) i - o i).natAbs =
      ∑ i ∈ Finset.univ.erase μ, (y i - o i).natAbs := Finset.sum_congr rfl fun i hi ↦ by
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.1 hi).1, add_zero]
  rw [h, Pi.add_apply, Pi.single_eq_same]
  omega

/-- The distances of the links of a plaquette differ by at most `2`. -/
theorem linkDistance_le_of_mem (o : Fin d → ℤ) (p : InfinitePlaquette d) :
    ∀ x ∈ loopLinks (infinitePlaquetteSteps p), ∀ y ∈ loopLinks (infinitePlaquetteSteps p),
      linkDistance o x ≤ linkDistance o y + 2 := by
  obtain ⟨y, ⟨μ, ν⟩, hμν⟩ := p
  have h1 := sum_natAbs_add_single o y μ
  have h2 := sum_natAbs_add_single o y ν
  intro x hx x' hx'
  rcases mem_loopLinks_infinitePlaquetteSteps.1 hx with rfl | rfl | rfl | rfl <;>
    rcases mem_loopLinks_infinitePlaquetteSteps.1 hx' with rfl | rfl | rfl | rfl <;>
      simp only [linkDistance] <;> omega

theorem sum_Icc_half_pow_natAbs (N : ℕ) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) N, (1 / 2 : ℝ) ^ z.natAbs = 3 - 2 * (1 / 2) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_Icc]
      push_cast
      omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih, Int.natAbs_neg,
      Int.natAbs_natCast]
    ring

theorem sum_half_pow_natAbs_sub_le (s : Finset ℤ) (a : ℤ) :
    ∑ z ∈ s, (1 / 2 : ℝ) ^ (z - a).natAbs ≤ 3 := by
  set t := s.image fun z ↦ z - a with ht
  have h1 : ∑ z ∈ s, (1 / 2 : ℝ) ^ (z - a).natAbs = ∑ z ∈ t, (1 / 2 : ℝ) ^ z.natAbs := by
    rw [ht, Finset.sum_image fun z _ z' _ h ↦ by simpa using h]
  have h2 : t ⊆ Finset.Icc (-((t.sup Int.natAbs : ℕ) : ℤ)) (t.sup Int.natAbs : ℕ) := fun z hz ↦ by
    have : z.natAbs ≤ t.sup Int.natAbs := Finset.le_sup hz
    rw [Finset.mem_Icc]
    omega
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ ↦ by positivity).trans ?_
  rw [sum_Icc_half_pow_natAbs]
  have : (0 : ℝ) ≤ 2 * (1 / 2) ^ (t.sup Int.natAbs) := by positivity
  linarith

/-- **The growth of the balls of `ℤ^d`**: `Σ_x 2^{-ρ(x)} ≤ d 3^d`. -/
theorem sum_linkDistance_le (o : Fin d → ℤ) (Λ : Finset (InfiniteLink d)) :
    ∑ x ∈ Λ, (1 / 2 : ℝ) ^ linkDistance o x ≤ d * 3 ^ d := by
  have h1 : Λ ⊆ Fintype.piFinset (fun i ↦ Λ.image fun x ↦ x.1 i) ×ˢ Finset.univ := fun x hx ↦
    Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_image_of_mem _ hx,
      Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ ↦ by positivity).trans ?_
  rw [Finset.sum_product_right]
  have h2 : ∑ y ∈ Fintype.piFinset (fun i ↦ Λ.image fun x ↦ x.1 i),
      ∏ i, (1 / 2 : ℝ) ^ (y i - o i).natAbs ≤ 3 ^ d := by
    rw [← Finset.prod_univ_sum (fun i ↦ Λ.image fun x ↦ x.1 i)
      fun i z ↦ (1 / 2 : ℝ) ^ (z - o i).natAbs]
    calc _ ≤ ∏ _i : Fin d, (3 : ℝ) := by
          gcongr with i
          exact sum_half_pow_natAbs_sub_le _ (o i)
      _ = 3 ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [linkDistance, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)

/-- **The number of links of a ball** is at most `d (2R+1)^d`. -/
theorem card_le_of_linkDistance_le {o : Fin d → ℤ} {R : ℕ} {Λ : Finset (InfiniteLink d)}
    (h : ∀ x ∈ Λ, linkDistance o x ≤ R) : Λ.card ≤ d * (2 * R + 1) ^ d := by
  have h1 : Λ ⊆ Fintype.piFinset (fun i ↦ Finset.Icc (o i - R) (o i + R)) ×ˢ Finset.univ :=
    fun x hx ↦ Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ by
      have h2 : (x.1 i - o i).natAbs ≤ linkDistance o x :=
        Finset.single_le_sum (f := fun i ↦ (x.1 i - o i).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have h3 := h x hx
      rw [Finset.mem_Icc]
      omega, Finset.mem_univ _⟩
  refine (Finset.card_le_card h1).trans (le_of_eq ?_)
  have h2 : ∀ i, (o i + R + 1 - (o i - R)).toNat = 2 * R + 1 := fun i ↦ by omega
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin]
  simp only [Int.card_Icc, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_comm _ _

variable {κ M n : Type*} [AddCommGroup M] [Module ℂ M] [Fintype n]
  [DecidableEq n] {b : Module.Basis κ ℂ M} {f : κ → ℕ} {U U' : Matrix n n (Module.End ℂ M)}

/-- **The magnetic energy of `ℤ^d` has finite range**, for every coupling: the range is `2`, a
plaquette has `4` links, the strength at a link is `4 n (d-1) B`, and `K = d 3^d`. -/
theorem isFiniteRange_infinitePlaquettes (h : IsUnitaryLink b f U U') (o : Fin d → ℤ)
    {β : InfinitePlaquette d → ℂ} {B : ℝ} (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) :
    IsFiniteRange ((infinitePlaquettes d).potential b U U' β) (linkDistance o) 2 4
      (2 * Fintype.card n * (2 * (d - 1) : ℕ) * B) (d * 3 ^ d) :=
  (infinitePlaquettes d).isFiniteRange β h card_through_infinitePlaquettes_le
    (fun _ ↦ le_rfl) hB hB0 (linkDistance_le_of_mem o) (sum_linkDistance_le o)

end LGT

end
