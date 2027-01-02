/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.LargeTorus
import LGTLean.Net.ColumnChainDegree

/-!
# The triangle relation for all sublattice scars

The triangle relation of `LGTLean/Models/QuantumLink/Triangle.lean` is stated for the sublattice
scars with `O_kin = ±2` whose configurations have `h` or `h ± 1` clockwise active plaquettes,
`h = Lx Ly / 4`. Sau, Stornati, Banerjee and Sen, arXiv:2311.06773v1, lines 721–723, observe that
all of them are of this kind. This file proves it on every torus with even dimensions
`Lx, Ly ≥ 4`, for every eigenvalue of `O_kin`
(`LGT.QuantumLink.nearEqualScars_eq_sublatticeScars`). The triangle relation is therefore an
isomorphism from all sublattice scars with `O_kin = ±2`
(`LGT.QuantumLink.sublatticeTriangleEquiv`), as conjectured there in lines 746–747. How the case of
width four was closed is recorded in `docs/paper-gaps/ssbs23_triangle_relation_scope.tex`.

For `Lx, Ly ≥ 6` the bound is in `LGTLean/Models/QuantumLink/LargeTorus.lean`. For `Ly = 4` every
column has two active plaquettes, and the two inactive plaquettes in it have both of them as
neighbours, together with one active plaquette in each neighbouring column, both in the same row.
This is the ring of columns of `ManyBody.ColumnChain.le_card_of_cellSum_eq_zero`. For `Lx = 4` the
two directions are exchanged.

## Main results

* `LGT.QuantumLink.card_bounds_of_mem_spinScars`.
* `LGT.QuantumLink.nearEqualScars_eq_sublatticeScars`, `LGT.QuantumLink.sublatticeTriangleEquiv`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

/-! ### Tori of width four -/

/-- The residue modulo four with the parity `p` in the half `b`. -/
private def level (p : ZMod 2) (b : Bool) : ZMod 4 :=
  (if p = 0 then 0 else 1) + if b then 2 else 0

private theorem level_eq (y : ZMod 4) : level (ZMod.cast y) (decide (2 ≤ y.val)) = y := by
  revert y
  decide

private theorem cast_level (p : ZMod 2) (b : Bool) : (ZMod.cast (level p b) : ZMod 2) = p := by
  revert p b
  decide

private theorem decide_level (p : ZMod 2) (b : Bool) : decide (2 ≤ (level p b).val) = b := by
  revert p b
  decide

private theorem level_cases (p : ZMod 2) (b : Bool) (y : ZMod 4)
    (h : y = level (p + 1) b + 1 ∨ y = level (p + 1) b - 1) :
    y = level p false ∨ y = level p true := by
  revert p b y
  decide

section

variable {N : ℕ} [hN : Fact (2 ∣ N)] (c : ZMod 2)

private theorem parity_aux {a b c : ZMod 2} : a + b = c ↔ b = c - a := by
  revert a b c
  decide

/-- The active plaquettes of a torus of height four: two in every column. -/
private def rowsFour : ZMod N × Bool ≃ Active N 4 c where
  toFun p := ⟨(p.1, level (c - ZMod.cast p.1) p.2), by
    rw [checkerboard, cast_level]
    ring⟩
  invFun a := (a.val.1, decide (2 ≤ a.val.2.val))
  left_inv p := by simp [decide_level]
  right_inv a := by
    obtain ⟨⟨x, y⟩, h⟩ := a
    refine Subtype.ext (Prod.ext rfl ?_)
    have h1 : (ZMod.cast y : ZMod 2) = c - ZMod.cast x := parity_aux.mp h
    dsimp only
    rw [← h1, level_eq]

/-- The active plaquettes of a torus of length four: two in every row. -/
private def columnsFour : ZMod N × Bool ≃ Active 4 N c where
  toFun p := ⟨(level (c - ZMod.cast p.1) p.2, p.1), by
    rw [checkerboard, cast_level]
    ring⟩
  invFun a := (a.val.2, decide (2 ≤ a.val.1.val))
  left_inv p := by simp [decide_level]
  right_inv a := by
    obtain ⟨⟨x, y⟩, h⟩ := a
    refine Subtype.ext (Prod.ext ?_ rfl)
    have h1 : (ZMod.cast x : ZMod 2) = c - ZMod.cast y :=
      parity_aux.mp ((add_comm _ _).trans h)
    dsimp only
    rw [← h1, level_eq]

variable {c} [NeZero N]

private theorem four_aux {a c : ZMod 2} : a + (c - a + 1) ≠ c := by
  revert a c
  decide

private theorem four_aux' {a c : ZMod 2} : c - (a + 1) = c - a + 1 := by
  revert a c
  decide

/-- **The lower bound on tori of height four.** -/
private theorem le_card_rowsFour (hN4 : 4 ≤ N) {z : ℂ} {φ : Finset (Active N 4 c) → ℂ}
    (h : φ ∈ spinScars N 4 c z) {σ : Finset (Active N 4 c)} (hσ : φ σ ≠ 0) : N ≤ #σ + 1 := by
  refine ColumnChain.le_card_of_cellSum_eq_zero (rowsFour c) hN4 (fun x b ↦ ?_) hσ
  have hr : checkerboard (x, level (c - ZMod.cast x + 1) b) ≠ c := by
    rw [checkerboard, cast_level]
    exact four_aux
  refine ⟨neighbours c (x, level (c - ZMod.cast x + 1) b), fun a ha ↦ ?_, fun k ρ hρ ↦
    cellSum_eq_zero h.1 (fun τ hτ ↦ h.2 ⟨_, hr⟩ τ (.inl hτ)) k hρ⟩
  simp only [neighbours, mem_filter, mem_univ, true_and] at ha
  simp only [Subtype.ext_iff, rowsFour, Equiv.coe_fn_mk]
  rcases ha with h1 | h1 | h1 | h1
  · refine .inr (.inr (.inr ?_))
    rw [h1, cast_add_one, four_aux']
  · refine .inr (.inr (.inl ?_))
    rw [h1, cast_sub_one, four_aux']
  · rcases level_cases _ _ _ (.inl rfl) with h2 | h2
    · exact .inl (h1.trans (Prod.ext rfl h2))
    · exact .inr (.inl (h1.trans (Prod.ext rfl h2)))
  · rcases level_cases _ _ _ (.inr rfl) with h2 | h2
    · exact .inl (h1.trans (Prod.ext rfl h2))
    · exact .inr (.inl (h1.trans (Prod.ext rfl h2)))

/-- **The lower bound on tori of length four.** -/
private theorem le_card_columnsFour (hN4 : 4 ≤ N) {z : ℂ} {φ : Finset (Active 4 N c) → ℂ}
    (h : φ ∈ spinScars 4 N c z) {σ : Finset (Active 4 N c)} (hσ : φ σ ≠ 0) : N ≤ #σ + 1 := by
  refine ColumnChain.le_card_of_cellSum_eq_zero (columnsFour c) hN4 (fun y b ↦ ?_) hσ
  have hr : checkerboard (level (c - ZMod.cast y + 1) b, y) ≠ c := by
    rw [checkerboard, cast_level, add_comm]
    exact four_aux
  refine ⟨neighbours c (level (c - ZMod.cast y + 1) b, y), fun a ha ↦ ?_, fun k ρ hρ ↦
    cellSum_eq_zero h.1 (fun τ hτ ↦ h.2 ⟨_, hr⟩ τ (.inl hτ)) k hρ⟩
  simp only [neighbours, mem_filter, mem_univ, true_and] at ha
  simp only [Subtype.ext_iff, columnsFour, Equiv.coe_fn_mk]
  rcases ha with h1 | h1 | h1 | h1
  · rcases level_cases _ _ _ (.inl rfl) with h2 | h2
    · exact .inl (h1.trans (Prod.ext h2 rfl))
    · exact .inr (.inl (h1.trans (Prod.ext h2 rfl)))
  · rcases level_cases _ _ _ (.inr rfl) with h2 | h2
    · exact .inl (h1.trans (Prod.ext h2 rfl))
    · exact .inr (.inl (h1.trans (Prod.ext h2 rfl)))
  · refine .inr (.inr (.inr ?_))
    rw [h1, cast_add_one, four_aux']
  · refine .inr (.inr (.inl ?_))
    rw [h1, cast_sub_one, four_aux']

end

/-! ### All tori -/

variable {M N : ℕ} [NeZero M] [NeZero N] [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)] {c : ZMod 2}

/-- **The numbers of counterclockwise and clockwise active plaquettes in a sublattice scar** differ
by at most two, on tori with even dimensions `Lx, Ly ≥ 4`. -/
theorem card_bounds_of_mem_spinScars (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) {z : ℂ}
    {φ : Finset (Active M N c) → ℂ} (h : φ ∈ spinScars M N c z) {σ : Finset (Active M N c)}
    (hσ : φ σ ≠ 0) : M * N / 4 ≤ #σ + 1 ∧ #σ ≤ M * N / 4 + 1 := by
  have key {φ : Finset (Active M N c) → ℂ} (h : φ ∈ spinScars M N c z)
      {σ : Finset (Active M N c)} (hσ : φ σ ≠ 0) : M * N / 4 ≤ #σ + 1 := by
    have hM2 := hM.out
    have hN2 := hN.out
    rcases (by omega : N = 4 ∨ M = 4 ∨ (6 ≤ M ∧ 6 ≤ N)) with rfl | rfl | ⟨hM6, hN6⟩
    · rw [Nat.mul_div_cancel _ (by norm_num)]
      exact le_card_rowsFour hM4 h hσ
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact le_card_columnsFour hN4 h hσ
    · exact le_card_of_mem_spinScars_of_six_le hM6 hN6 h hσ
  refine ⟨key h hσ, ?_⟩
  have h1 : flipAll φ ∈ spinScars M N c z :=
    ⟨by rw [flipSum_flipAll, h.1, map_smul], h.2.flipAll⟩
  have h2 := key h1 (σ := σᶜ) (by rwa [flipAll_apply, compl_compl])
  have h3 := card_compl_add_card σ
  rw [card_active_eq] at h3
  omega

/-- **All sublattice scars have `h` or `h ± 1` clockwise active plaquettes**, `h = Lx Ly / 4`, on
tori with even dimensions `Lx, Ly ≥ 4`. Source: arXiv:2311.06773v1, lines 721–723, an observation
on small lattices. -/
theorem nearEqualScars_eq_sublatticeScars (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (z : ℂ) :
    nearEqualScars M N c z = sublatticeScars M N c z := by
  ext ψ
  rw [mem_nearEqualScars_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun σ hσ ↦ ?_⟩⟩
  have h1 := card_bounds_of_mem_spinScars hM4 hN4 (mem_sublatticeScars_iff.mp h).2 hσ
  omega

/-- **The triangle relation for all sublattice scars**, on tori with even dimensions
`Lx, Ly ≥ 4`: `ψ ↦ 𝒪 (ψ - 𝒞 ψ)` is a linear isomorphism from the sublattice scars with
`O_kin = 2 ε`, `ε = ±1`, onto the sublattice scars with `O_kin = 0` and unequal numbers
`Lx Ly / 4 ± 1`, `Lx Ly / 4 ∓ 1` of clockwise and counterclockwise active plaquettes. These spaces
are not zero (`LGT.QuantumLink.unequalScars_ne_bot`). Conjectured in arXiv:2311.06773v1,
`eq:trianglerelation` and lines 746–747. -/
def sublatticeTriangleEquiv (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c : ZMod 2) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (p : ZMod 2) :
    sublatticeScars M N c (2 * ε) ≃ₗ[ℂ] unequalScars M N c :=
  (LinearEquiv.ofEq _ _ (nearEqualScars_eq_sublatticeScars hM4 hN4 _).symm).trans
    (triangleEquiv M N c hε p)

theorem coe_sublatticeTriangleEquiv (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (p : ZMod 2) (ψ : sublatticeScars M N c (2 * ε)) :
    (sublatticeTriangleEquiv hM4 hN4 c hε p ψ).val =
      triangleSign c (ψ.val - chiralityX p ψ.val) :=
  rfl

end QuantumLink

end LGT

end
