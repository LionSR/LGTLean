/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.Triplet
import LGTLean.Net.TorusCellDegree

/-!
# The triangle relation for all sublattice scars on tori with `Lx, Ly ≥ 6`

The triangle relation of `LGTLean/Models/QuantumLink/Triangle.lean` is stated for the sublattice
scars with `O_kin = ±2` whose configurations have `h` or `h ± 1` clockwise active plaquettes,
`h = Lx Ly / 4`. Sau, Stornati, Banerjee and Sen, arXiv:2311.06773v1, lines 721–723, observe that
all of them are of this kind. This file proves it for `Lx, Ly ≥ 6`, for every eigenvalue of `O_kin`
(`LGT.QuantumLink.nearEqualScars_eq_sublatticeScars`), so that the triangle relation is an
isomorphism from all sublattice scars with `O_kin = ±2`
(`LGT.QuantumLink.sublatticeTriangleEquiv`).

The part of a scar with `d` counterclockwise plaquettes is a homogeneous polynomial of degree `d` in
variables attached to the active plaquettes. By `ManyBody.cellSum_eq_zero` it vanishes whenever the
variables around an inactive plaquette are equal. The inactive plaquettes in the even rows are the
vertices of an `Lx / 2 × Ly / 2` torus with the active plaquettes as edges, and
`ManyBody.degreeBound_torus` gives `d ≥ h - 1`. The reversal of all orientations gives
`d ≤ h + 1`.

**Scope restriction (`Lx, Ly ≥ 6`):** the source states the relation for `Ly ≥ 4`. For `Lx = 4` or
`Ly = 4` the lattice of the vertices has double edges, and another argument is needed. See
`docs/paper-gaps/ssbs23_triangle_relation_scope.tex`.

## Main results

* `LGT.QuantumLink.card_bounds_of_mem_spinScars`.
* `LGT.QuantumLink.nearEqualScars_eq_sublatticeScars`, `LGT.QuantumLink.sublatticeTriangleEquiv`.
-/

open Finset ManyBody

noncomputable section

namespace ManyBody

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- The reversal of all spins commutes with the sum of the spin flips. -/
theorem flipSum_flipAll (ψ : Finset A → ℂ) : flipSum (flipAll ψ) = flipAll (flipSum ψ) := by
  funext σ
  simp only [flipSum_apply, flipAll_apply]
  refine sum_congr rfl fun a _ ↦ congrArg ψ ?_
  ext b
  simp only [mem_compl, mem_symmDiff, mem_singleton]
  tauto

/-- The reversal of all spins preserves the vanishing on the constant configurations. -/
theorem VanishesOnConstant.flipAll {ι : Type*} {cell : ι → Finset A} {ψ : Finset A → ℂ}
    (h : VanishesOnConstant cell ψ) : VanishesOnConstant cell (flipAll ψ) := fun b σ hσ ↦ by
  refine h b σᶜ ?_
  rcases hσ with hσ | hσ
  · exact .inr fun a ha ↦ mem_compl.mpr (disjoint_left.mp hσ ha)
  · exact .inl (disjoint_left.mpr fun a ha h ↦ mem_compl.mp h (hσ ha))

/-- **The part of a wave function with `d` spins up as a polynomial.** -/
def degreePart (ψ : Finset A → ℂ) (d : ℕ) : MvPolynomial (A ⊕ Empty) ℂ :=
  ∑ τ ∈ univ.powersetCard d, MvPolynomial.C (ψ τ) * ∏ a ∈ τ, MvPolynomial.X (Sum.inl a)

omit [DecidableEq A] in
theorem eval_degreePart (ψ : Finset A → ℂ) (d : ℕ) (x : A ⊕ Empty → ℂ) :
    MvPolynomial.eval x (degreePart ψ d) =
      ∑ τ ∈ univ.powersetCard d, ψ τ * ∏ a ∈ τ, x (Sum.inl a) := by
  simp [degreePart, map_sum, map_prod]

omit [DecidableEq A] in
theorem totalDegree_degreePart_le (ψ : Finset A → ℂ) (d : ℕ) :
    (degreePart ψ d).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun τ hτ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [(mem_powersetCard.mp hτ).2]

omit [DecidableEq A] in
theorem degreePart_ne_zero {ψ : Finset A → ℂ} {σ : Finset A} (h : ψ σ ≠ 0) :
    degreePart ψ #σ ≠ 0 := fun h0 ↦ by
  classical
  have h1 := eval_degreePart ψ #σ (Sum.elim (fun a ↦ if a ∈ σ then 1 else 0) fun _ ↦ 0)
  rw [h0, map_zero, sum_eq_single σ (fun τ hτ hne ↦ ?_) (by simp)] at h1
  · have h2 : ∏ a ∈ σ, (Sum.elim (fun a ↦ if a ∈ σ then (1 : ℂ) else 0) (fun _ ↦ 0) :
        A ⊕ Empty → ℂ) (Sum.inl a) = 1 := prod_eq_one fun a ha ↦ by simp [ha]
    rw [h2, mul_one] at h1
    exact h h1.symm
  · obtain ⟨a, haτ, haσ⟩ : ∃ a ∈ τ, a ∉ σ := by
      by_contra hc
      push Not at hc
      exact hne (eq_of_subset_of_card_le hc (mem_powersetCard.mp hτ).2.ge)
    rw [prod_eq_zero haτ (by simp [haσ]), mul_zero]

/-- If the sums over a cell vanish, the polynomial vanishes where the variables of the cell are
equal. -/
theorem sum_powersetCard_eq_zero {ψ : Finset A → ℂ} {c : Finset A}
    (h : ∀ k ρ, Disjoint c ρ → cellSum c ρ k ψ = 0) (d : ℕ) {x : A → ℂ} {t : ℂ}
    (hx : ∀ a ∈ c, x a = t) : ∑ τ ∈ univ.powersetCard d, ψ τ * ∏ a ∈ τ, x a = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun τ ↦ τ \ c) fun _ _ ↦ mem_univ _]
  refine sum_eq_zero fun ρ _ ↦ ?_
  by_cases hρ : Disjoint c ρ ∧ #ρ ≤ d
  · have h1 := h (d - #ρ) ρ hρ.1
    rw [← mul_zero ((∏ a ∈ ρ, x a) * t ^ (d - #ρ)), ← h1, cellSum, mul_sum]
    symm
    refine sum_nbij' (fun κ ↦ ρ ∪ κ) (fun τ ↦ τ ∩ c) ?_ ?_ ?_ ?_ ?_
    · intro κ hκ
      rw [mem_powersetCard] at hκ
      have h2 : Disjoint ρ κ := (hρ.1.mono_left hκ.1).symm
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_union_of_disjoint h2,
        hκ.2]
      refine ⟨by omega, ?_⟩
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hκ.1, union_empty,
        sdiff_eq_self_of_disjoint hρ.1.symm]
    · intro τ hτ
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hτ ⊢
      have h2 := card_sdiff_add_card_inter τ c
      rw [hτ.2, hτ.1] at h2
      exact ⟨inter_subset_right, by omega⟩
    · intro κ hκ
      rw [mem_powersetCard] at hκ
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hρ.1.symm, empty_union,
        inter_eq_left.mpr hκ.1]
    · intro τ hτ
      simp only [mem_filter] at hτ
      rw [← hτ.2, sdiff_union_inter]
    · intro κ hκ
      rw [mem_powersetCard] at hκ
      rw [prod_union (hρ.1.mono_left hκ.1).symm, prod_congr rfl fun a ha ↦ hx a (hκ.1 ha),
        prod_const, hκ.2]
      ring
  · refine sum_eq_zero fun τ hτ ↦ absurd ?_ hρ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hτ
    rw [← hτ.2, ← hτ.1]
    exact ⟨disjoint_sdiff, card_le_card sdiff_subset⟩

end ManyBody

namespace LGT

namespace QuantumLink

variable {M N : ℕ} [NeZero M] [NeZero N] [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)] {c : ZMod 2}

omit [NeZero N] hM hN in
/-- The representative of the next residue. -/
private theorem val_add_one (x : ZMod M) :
    ((x + 1).val = x.val + 1 ∧ x.val + 1 < M) ∨ ((x + 1).val = 0 ∧ x.val + 1 = M) := by
  have h := ZMod.val_lt x
  have h1 : (x + 1).val = (x.val + 1) % M := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rcases Nat.lt_or_ge (x.val + 1) M with h2 | h2
  · exact .inl ⟨by rw [h1, Nat.mod_eq_of_lt h2], h2⟩
  · have h3 : x.val + 1 = M := by omega
    exact .inr ⟨by rw [h1, h3, Nat.mod_self], h3⟩

omit [NeZero N] hN in
private theorem val_mod_two (x : ZMod M) : ((x.val : ℕ) : ZMod 2) = ZMod.cast x := by
  rw [← ZMod.cast_natCast hM.out x.val, ZMod.natCast_zmod_val]

omit [NeZero N] hN in
private theorem strip_val_mod_two (x : Strip M) : x.val.val % 2 = 0 := by
  have h := val_mod_two x.val
  rw [x.property, ZMod.natCast_eq_zero_iff] at h
  exact Nat.mod_eq_zero_of_dvd h

/-- The coordinates of an active plaquette, the first one counted from the first column with
vertices, have an odd sum. -/
private theorem val_add_val_mod_two (a : Active M N c) :
    ((a.val.1 - firstColumn M c).val + a.val.2.val) % 2 = 1 := by
  have h : (((a.val.1 - firstColumn M c).val + a.val.2.val : ℕ) : ZMod 2) = (1 : ℕ) := by
    push_cast
    rw [val_mod_two, val_mod_two, cast_sub', cast_firstColumn]
    have h1 : color a.val = c := a.property
    rw [color] at h1
    have h2 : ∀ u v w : ZMod 2, u + v = w → u - (w + 1) + v = 1 := by decide
    exact h2 _ _ _ h1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

/-- **The degree bound on the active plaquettes**: a polynomial that vanishes whenever the variables
around an inactive plaquette in an even row are equal has degree at least `M N / 4 - 1`. -/
theorem degreeBound_active (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) :
    DegreeBound (fun a : Active M N c ↦ {p : Strip M × Strip N | a ∈ neighbours c (vertexAt c p)})
      Set.univ (M * N / 4 - 1) := by
  have hMd : M / 2 * 2 = M := Nat.div_mul_cancel hM.out
  have hNd : N / 2 * 2 = N := Nat.div_mul_cancel hN.out
  have h := degreeBound_torus (a := M / 2) (b := N / 2) (B := N / 2) (by omega) (by omega) le_rfl
  have hD : M / 2 * (N / 2) = M * N / 4 := by
    conv_rhs => rw [← hMd, ← hNd, show M / 2 * 2 * (N / 2 * 2) = M / 2 * (N / 2) * 4 by ring]
    rw [Nat.mul_div_cancel _ (by norm_num)]
  rw [hD] at h
  have hr (a : Active M N c) : (a.val.1 - firstColumn M c).val / 2 < M / 2 := by
    have := ZMod.val_lt (a.val.1 - firstColumn M c)
    omega
  have hy (a : Active M N c) : a.val.2.val / 2 < N / 2 := by
    have := ZMod.val_lt a.val.2
    omega
  have hnone : IsEmpty {a : Active M N c // some ((⟨_, hr a⟩, ⟨_, hy a⟩,
      decide (a.val.2.val % 2 = 1)) : Fin (M / 2) × Fin (N / 2) × Bool) = none} :=
    ⟨fun a ↦ by simpa using a.property⟩
  refine h.transport (fun p ↦ (p.1.val.val / 2, p.2.val.val / 2))
    (fun a ↦ some (⟨_, hr a⟩, ⟨_, hy a⟩, decide (a.val.2.val % 2 = 1))) ?_ ?_ ?_ ?_
  · intro a a' k h1 h2
    have h3 := h1.trans h2.symm
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at h3
    have h4 := val_add_val_mod_two a
    have h5 := val_add_val_mod_two a'
    have h6 : a.val.2.val = a'.val.2.val := by omega
    have h7 : (a.val.1 - firstColumn M c).val = (a'.val.1 - firstColumn M c).val := by omega
    refine Subtype.ext (Prod.ext ?_ (ZMod.val_injective N h6))
    exact sub_left_injective (ZMod.val_injective M h7)
  · rintro ⟨i, j⟩ ⟨hi, hj⟩
    dsimp only at hi hj
    refine ⟨(⟨((2 * i : ℕ) : ZMod M), ?_⟩, ⟨((2 * j : ℕ) : ZMod N), ?_⟩), Set.mem_univ _, ?_⟩
    · rw [ZMod.cast_natCast hM.out, ZMod.natCast_eq_zero_iff]
      exact ⟨i, rfl⟩
    · rw [ZMod.cast_natCast hN.out, ZMod.natCast_eq_zero_iff]
      exact ⟨j, rfl⟩
    · dsimp only
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
      simp
  · rintro ⟨⟨x, y⟩, ha⟩ k hk ⟨i, j⟩ - hp
    obtain rfl := Option.some.inj hk
    have hi := strip_val_mod_two i
    have hj := strip_val_mod_two j
    have hiM := ZMod.val_lt i.val
    have hjN := ZMod.val_lt j.val
    have hp : (⟨(x, y), ha⟩ : Active M N c) ∈ neighbours c (vertexAt c (i, j)) := hp
    rw [neighbours, mem_filter] at hp
    replace hp := hp.2
    simp only [vertexAt, Prod.mk.injEq] at hp
    simp only [torusEnds, Set.mem_ofPred_eq, decide_eq_true_eq]
    rcases hp with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : x - firstColumn M c = i.val + 1 := by rw [h1]; ring
      have h4 := val_add_one i.val
      rw [h3]
      split_ifs <;> omega
    · have h3 : x - firstColumn M c + 1 = i.val := by rw [h1]; ring
      have h4 := val_add_one (x - firstColumn M c)
      rw [h3] at h4
      split_ifs <;> omega
    · have h3 : x - firstColumn M c = i.val := by rw [h1]; ring
      have h4 := val_add_one j.val
      rw [← h2] at h4
      rw [h3]
      split_ifs <;> omega
    · have h3 : x - firstColumn M c = i.val := by rw [h1]; ring
      have h4 := val_add_one y
      rw [show y + 1 = j.val by rw [h2]; ring] at h4
      rw [h3]
      split_ifs <;> omega
  · intro a ha
    simp at ha

/-- **The numbers of counterclockwise and clockwise active plaquettes in a sublattice scar** differ
by at most two, on tori with `Lx, Ly ≥ 6`. -/
theorem card_bounds_of_mem_spinScars (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) {z : ℂ}
    {φ : Finset (Active M N c) → ℂ} (h : φ ∈ spinScars M N c z) {σ : Finset (Active M N c)}
    (hσ : φ σ ≠ 0) : M * N / 4 ≤ #σ + 1 ∧ #σ ≤ M * N / 4 + 1 := by
  have key {φ : Finset (Active M N c) → ℂ} (h : φ ∈ spinScars M N c z)
      {σ : Finset (Active M N c)} (hσ : φ σ ≠ 0) : M * N / 4 ≤ #σ + 1 := by
    have h1 := degreeBound_active (c := c) hM6 hN6 Empty (fun _ ↦ ∅) (fun k ↦ k.elim)
      (degreePart φ #σ) (degreePart_ne_zero hσ) fun p _ x hx ↦ ?_
    · have h2 := totalDegree_degreePart_le φ #σ
      omega
    · have hp : color (vertexAt c p) ≠ c := by
        rw [color_vertexAt]
        simp
      rw [eval_degreePart]
      by_cases hne : (neighbours c (vertexAt c p)).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        exact sum_powersetCard_eq_zero (c := neighbours c (vertexAt c p)) (t := x (Sum.inl a₀))
          (fun k ρ hρ ↦ cellSum_eq_zero h.1 (fun τ hτ ↦ h.2 ⟨_, hp⟩ τ (.inl hτ)) k hρ) _
          fun a ha ↦ hx _ _ ha ha₀
      · rw [not_nonempty_iff_eq_empty] at hne
        exact sum_powersetCard_eq_zero (c := neighbours c (vertexAt c p)) (t := 0)
          (fun k ρ hρ ↦ cellSum_eq_zero h.1 (fun τ hτ ↦ h.2 ⟨_, hp⟩ τ (.inl hτ)) k hρ) _
          fun a ha ↦ absurd ha (by simp [hne])
  refine ⟨key h hσ, ?_⟩
  have h1 : flipAll φ ∈ spinScars M N c z :=
    ⟨by rw [flipSum_flipAll, h.1, map_smul], h.2.flipAll⟩
  have h2 := key h1 (σ := σᶜ) (by rwa [flipAll_apply, compl_compl])
  have h3 := card_compl_add_card σ
  rw [card_active_eq] at h3
  omega

/-- **All sublattice scars have `h` or `h ± 1` clockwise active plaquettes**, `h = Lx Ly / 4`, on
tori with even dimensions `Lx, Ly ≥ 6`. Source: arXiv:2311.06773v1, lines 721–723, an observation
on small lattices. -/
theorem nearEqualScars_eq_sublatticeScars (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) (z : ℂ) :
    nearEqualScars M N c z = sublatticeScars M N c z := by
  ext ψ
  rw [mem_nearEqualScars_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun σ hσ ↦ ?_⟩⟩
  have h1 := card_bounds_of_mem_spinScars hM6 hN6 (mem_sublatticeScars_iff.mp h).2 hσ
  omega

/-- **The triangle relation for all sublattice scars**, on tori with even dimensions
`Lx, Ly ≥ 6`: `ψ ↦ 𝒪 (ψ - 𝒞 ψ)` is a linear isomorphism from the sublattice scars with
`O_kin = 2 ε`, `ε = ±1`, onto the sublattice scars with `O_kin = 0` and unequal numbers
`Lx Ly / 4 ± 1`, `Lx Ly / 4 ∓ 1` of clockwise and counterclockwise active plaquettes. These spaces
are not zero (`LGT.QuantumLink.unequalScars_ne_bot`).

**Scope restriction (`Lx, Ly ≥ 6`):** conjectured in arXiv:2311.06773v1, `eq:trianglerelation` and
lines 746–747, for `Ly ≥ 4`; see `docs/paper-gaps/ssbs23_triangle_relation_scope.tex`. -/
def sublatticeTriangleEquiv (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) (c : ZMod 2) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (p : ZMod 2) :
    sublatticeScars M N c (2 * ε) ≃ₗ[ℂ] unequalScars M N c :=
  (LinearEquiv.ofEq _ _ (nearEqualScars_eq_sublatticeScars hM6 hN6 _).symm).trans
    (triangleEquiv M N c hε p)

theorem coe_sublatticeTriangleEquiv (hM6 : 6 ≤ M) (hN6 : 6 ≤ N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (p : ZMod 2) (ψ : sublatticeScars M N c (2 * ε)) :
    (sublatticeTriangleEquiv hM6 hN6 c hε p ψ).val =
      triangleSign c (ψ.val - chiralityX p ψ.val) :=
  rfl

end QuantumLink

end LGT

end
