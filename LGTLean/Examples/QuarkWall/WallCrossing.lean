/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.QuarkRing
import LGTLean.Reduction.AffineBands

/-!
# The crossing of the two groups of low states as the chemical potential varies

Consider `SU(N)` with staggered quarks on a ring `ℤ/L`, `L ≡ 2` modulo `4`, in the setting of
`LGT.YangMills.HasResolvedWall`. The low states have one wall, a pair of neighbouring vertices of
positive mass that are both empty (quark number `Q = 3NL/4 - N/2`) or both full (quark number
`Q + N`) in an otherwise alternating filling. Let the chemical potential be `μ₀ + (1/2 + u) W/N`,
where `W > 0` is the repulsion of two neighbouring filled vertices. The Hamiltonian depends on `u`
only through the quark number, so that eigenvectors of fixed quark number remain eigenvectors, and
their energies are affine in `u`.

Suppose that the two groups of `L/2` states are known at `u = 0` and at `u = 1`, with gaps `W/2`
and relative width `ε`. Then for all `0 ≤ u ≤ 1` the `L` states together are separated from the
rest of the spectrum. The lowest energies of the two groups differ by `(u - c) W` for a number `c`
with `|c - 1/2| ≤ ε`. All `L` energies lie within `εW/2 + |u - c| W` above the lower of the two
minima, and the energies on the complement are at least `(1/4 - ε) W` above it. For `ε < 1/32` and
`|u - 1/2| ≤ 1/8` the former is less than the latter by at least `W/32`.

## Main definitions

* `LGT.YangMills.HasWallPair`: this description of the `L` states.

## Main results

* `LGT.YangMills.HasResolvedWall.crossing`: interpolation between the two ends.
* `LGT.YangMills.HasWallPair.separation`: the gap near the crossing.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT.YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {V E κ : Type*} [Fintype V] [Fintype E] [DecidableEq V] {N L : ℕ}
    {s : V → Bool} {σ : V → V} {W ε : ℝ}

/-- For each `u ∈ [0, 1]` the eigenvectors `Ψ` with quark number `Q`, where `4Q + 2N = 3NL`, and
`Φ` with quark number `Q + N`, which do not depend on `u`, describe the low states of `d(u) + T`
in `K`. The span of `Ψ` has a basis with the occupation numbers of an empty wall, and that of `Φ`
of a full wall. The levels `A` at `u = 0` and `B` at `u = 1` move with the slopes `-(W/N) Q` and
`-(W/N)(Q + N)`, and the minima cross at `u = c`, `|c - 1/2| ≤ ε`. All these levels are within
`εW/2 + |u - c| W` of the lower minimum, and the energies on the complement are at least
`(1/4 - ε) W` above it. -/
def HasWallPair (s : V → Bool) (σ : V → V) (L N Q : ℕ) (W ε c : ℝ)
    (K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset (Fin N))))
    (d : ℝ → (E ⊕ V → κ × Finset (Fin N)) → ℝ)
    (T : ConfigL2 (E ⊕ V) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset (Fin N))) : Prop :=
  4 * Q + 2 * N = 3 * N * L ∧ |c - 1 / 2| ≤ ε ∧
  ∃ (Ψ Φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset (Fin N)))
    (A B : {v // s v = false} → ℝ) (i j : {v // s v = false}),
    (∀ k, Ψ k ∈ numberSubspace κ V E (Finset.card : Finset (Fin N) → ℕ) Q) ∧
    (∀ k, Φ k ∈ numberSubspace κ V E (Finset.card : Finset (Fin N) → ℕ) (Q + N)) ∧
    (∃ p ψ, IsWallShape N s σ false p ∧ IsNumberProfile p Ψ ψ (ε ^ 2 / 2) (3 * ε)) ∧
    (∃ p φ, IsWallShape N s σ true p ∧ IsNumberProfile p Φ φ (ε ^ 2 / 2) (3 * ε)) ∧
    (∀ k, A i ≤ A k) ∧ (∀ k, B j ≤ B k) ∧
    let l := -(W / N) * Q
    let r := -(W / N) * (Q + N : ℕ)
    (∀ u, A i + u * l - (B j + (u - 1) * r) = (u - c) * W) ∧
    ∀ u, 0 ≤ u → u ≤ 1 →
      IsGappedGroundSpaceOn K (d u) T (Sum.elim Ψ Φ) (movedLevels A B l r u)
        (min (A i + u * l) (B j + (u - 1) * r))
        (ε * (W / 2) + |(u - c) * W|) ((1 / 4 - ε) * W)

variable {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset (Fin N)))}
    {d : ℝ → (E ⊕ V → κ × Finset (Fin N)) → ℝ}
    {T : ConfigL2 (E ⊕ V) (κ × Finset (Fin N)) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset (Fin N))}
    {Q Q' : ℕ} {e f : ℝ} {D : ℕ → Set (E ⊕ V → κ × Finset (Fin N))}

/-- Let `d(u)` be `d(0)` minus `u W/N` times the quark number. If at `u = 0` the low states have
an empty wall and quark number `Q = 3NL/4 - N/2`, and at `u = 1` a full wall and quark number
`Q + N`, both with gap `W/2` and relative width `ε`, then `HasWallPair` holds with some `c`. -/
theorem HasResolvedWall.crossing [Nonempty {v // s v = false}] (hN : 0 < N) (hW : 0 < W)
    (hQ : 4 * Q + 2 * N = 3 * N * L) (hQ' : 4 * Q' = 3 * N * L + 2 * N)
    (hD : ∀ n, (D n).Finite) (hmono : Monotone D) (hex : ∀ x, ∃ n, x ∈ D n)
    (hDK : ∀ n, ∀ z ∈ K, cut (D n) z ∈ K)
    (hd : ∀ u x, d u x = d 0 x - u * (W / N) * totalNumber Finset.card x)
    (h₀ : HasResolvedWall s σ false Q (W / 2) ε e K (d 0) T)
    (h₁ : HasResolvedWall s σ true Q' (W / 2) ε f K (d 1) T) :
    ∃ c, HasWallPair s σ L N Q W ε c K d T := by
  have heq : Q' = Q + N := by omega
  subst Q'
  obtain ⟨Ψ, A, ha, hp, hwp⟩ := h₀
  obtain ⟨Φ, B, hb, hq, hwq⟩ := h₁
  let l := -(W / N) * Q
  let r := -(W / N) * (Q + N : ℕ)
  have hdiff : l - r = W := by
    have hn : (N : ℝ) ≠ 0 := by positivity
    unfold l r
    push_cast
    field_simp
    ring
  have hleft : ∀ i x, Ψ i x ≠ 0 → d 1 x - d 0 x = l := by
    intro i x hx
    have h : totalNumber Finset.card x = Q := by_contra fun h ↦ hx (hp i x h)
    rw [hd 1, h]
    unfold l
    ring
  have hright : ∀ i x, Φ i x ≠ 0 → d 1 x - d 0 x = r := by
    intro i x hx
    have h : totalNumber Finset.card x = Q + N := by_contra fun h ↦ hx (hq i x h)
    rw [hd 1, h]
    unfold r
    ring
  obtain ⟨i, j, c, hc₀, hc₁, hab, hi, hj, hspec⟩ :=
    ha.crossing hb hD hmono hex hDK (by linarith : r < l) hleft hright
  rw [hdiff] at hc₀ hc₁ hab hspec
  rw [Fintype.card_fin] at hwp hwq
  have hc : |c - 1 / 2| ≤ ε := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ hW <;> linarith
  refine ⟨c, hQ, hc, Ψ, Φ, A, B, i, j, hp, hq, hwp, hwq, hi, hj, hab, ?_⟩
  intro u hu hu'
  have he : interpolate (d 0) (d 1) u = d u := by
    funext x
    unfold interpolate
    rw [hd 1, hd u]
    ring
  rw [← he, show (1 / 4 - ε) * W = (1 - ε) * (W / 2) - ε * (W / 2) - W / 4 by ring]
  exact hspec u hu hu'

omit [Fintype E] [DecidableEq V] in
/-- For `ε < 1/32` and `|u - 1/2| ≤ 1/8`, the bound `εW/2 + |u - c| W` for the width of the group
of `L` low levels is smaller by at least `W/32` than the bound `(1/4 - ε) W` for the remaining
energies. -/
theorem HasWallPair.separation {c u : ℝ}
    (h : HasWallPair s σ L N Q W ε c K d T) (hε : ε < 1 / 32) (hW : 0 < W)
    (hu : |u - 1 / 2| ≤ 1 / 8) :
    ε * (W / 2) + |(u - c) * W| + W / 32 ≤ (1 / 4 - ε) * W := by
  have hc := abs_le.mp h.2.1
  have hu' := abs_le.mp hu
  have huc : |u - c| ≤ 1 / 8 + ε := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hW]
  linarith [mul_le_mul_of_nonneg_right huc hW.le, mul_lt_mul_of_pos_right hε hW]

end LGT.YangMills
