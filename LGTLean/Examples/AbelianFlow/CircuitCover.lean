/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Geometry
import LGTLean.Net.SpectralFlow.AdaptiveCircuit
import LGTLean.Net.SpectralFlow.ThreeColours

/-!
# Three circuit layers for the spectral flow on the torus

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed; in this file the group structure of `G` is not used. The distance of two links is the sum
of the two cyclic distances of their base points (`linkGeometry L`). The gates are arbitrary
unitaries on sets of links of diameter at most `t`, each of cost one (`linkBlocks L t`).

For Hermitian matrices `H t`, a direction `F`, a filter index `p` and a bandwidth `s`,
`IsTransport p s H F U` says that the unitary `U` is a limit, along uniform subdivisions of `[0, 1]`
with mesh tending to zero, of the ordered products of the exponentials `exp (i δ K_t)`. Here
`K_t = generator p s (H t) F` is the filtered generator of the spectral flow. Assume that `F` and
the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm at most `M`, one for each link, that
`s > 0`, and that the filter index is `p = ⌊log (1 + r)⌋ + 1` for a radius `r ≥ 1`. Then there is a
unitary circuit `c` of depth at most three, with gates of diameter at most `44 r`, such that

    ‖U - c.op‖ ≤ 2 L ^ 2 · dressingError s M r,

where `dressingError s M r = C exp (-κ r / (1 + log (1 + r)))` with constants depending only on `s`
and `M`. The number of gates is at most `3 ⌊L / (16 r)⌋ ^ 2`, or one if `L ≤ 44 r`, when a single
gate acts on the whole torus. The circuit acts on the links only, without additional registers. For
the error `ε` a radius `r` of order `log (L / ε) log log (L / ε)` suffices.

## Main definitions

* `LGT.AbelianFields.linkBlocks`: the circuit geometry.
* `LGT.AbelianFields.dressingGates`, `LGT.AbelianFields.dressingError`,
  `LGT.AbelianFields.dressingRadius`: the number of gates, the error per link, and the radius for a
  given error.

## Main results

* `LGT.AbelianFields.link_cover`: the torus has an ordered cover by three batches of blocks.
* `LGT.AbelianFields.exists_link_circuit`: the circuit.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {L : ℕ} [NeZero L] {r : ℕ}

/-- The circuit geometry on the links of the `L × L` torus whose gates act on nonempty sets of links
of diameter at most `t`, each of cost one. -/
abbrev linkBlocks (L t : ℕ) [NeZero L] := blocks (linkGeometry L) t

/-- The bound on the number of gates: one if `L ≤ 44 r`, and `3 ⌊L / (16 r)⌋ ^ 2` otherwise. -/
def dressingGates (L r : ℕ) : ℕ := if L ≤ 44 * r then 1 else 3 * (L / (16 * r)) ^ 2

theorem dressingGates_le (L r : ℕ) :
    dressingGates L r ≤ max 1 (3 * (L / (16 * r)) ^ 2) := by
  unfold dressingGates
  split
  exacts [le_max_left .., le_max_right ..]

/-- The `L × L` torus has `2 L ^ 2` links. -/
theorem link_card (L : ℕ) [NeZero L] :
    Fintype.card (TorusLink L L) = 2 * L ^ 2 := by
  simp only [TorusLink, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  ring

/-- For `r > 0` the set of all links has an ordered cover, for the balls of radius `r`, by three
batches with `3 (gridCount L (8 r)) ^ 2` blocks of diameter at most `44 r`. -/
theorem link_cover (L : ℕ) [NeZero L] (hr : 0 < r) :
    BlockCover (fun x ↦ (linkGeometry L).ball x r) (Small (linkGeometry L) (44 * r)) univ
      3 (3 * gridCount L (8 * r) ^ 2) := by
  let π := fun (x : TorusLink L L) (i : Bool) ↦ if i then x.1.2 else x.1.1
  have hc : Coordinates (linkGeometry L) π (8 * r) r (44 * r) := by
    constructor
    · intro x y i
      cases i <;> simp [π, linkGeometry, torusDist, cycleDist]
    · intro x y h
      have h1 := h false
      have h2 := h true
      simp only [π, Bool.false_eq_true, ↓reduceIte, linkGeometry, torusDist, cycleDist] at h1 h2 ⊢
      omega
  exact hc.three Fintype.card_bool hr

/-- The error of the circuit divided by the number `2 L ^ 2` of links. -/
def dressingError (s M : ℝ) (r : ℕ) : ℝ :=
  circuitAmplitude 3 s 8 2 M * Real.exp (-(adaptiveRate (rateBase s 8 2 M) * nearLinear r))

/-- A radius from which on the error of the circuit on the `L × L` torus is at most `ε`. -/
def dressingRadius (s M ε : ℝ) (L : ℕ) : ℕ := circuitRadius 3 s 8 2 M (2 * L ^ 2) ε

theorem dressingRadius_pos (s M ε : ℝ) (L : ℕ) : 1 ≤ dressingRadius s M ε L :=
  circuitRadius_pos ..

/-- For `s > 0` and `M ≥ 0`, the radius is at most `1 + 4 x (1 + log (1 + x))`, where `x` is
`max 0 (log ((1 + 2 C L ^ 2) / ε))` divided by `adaptiveRate (rateBase s 8 2 M)`, and
`C = circuitAmplitude 3 s 8 2 M`. -/
theorem dressingRadius_le {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (ε : ℝ) (L : ℕ) :
    let x := max 0 (Real.log ((1 + circuitAmplitude 3 s 8 2 M * (2 * (L : ℝ) ^ 2)) / ε)) /
      adaptiveRate (rateBase s 8 2 M)
    (dressingRadius s M ε L : ℝ) ≤ 1 + 4 * x * logScale x := by
  have h := circuitRadius_le 3 hs 8 2 hM (2 * L ^ 2) ε
  dsimp only at h
  push_cast at h
  exact h

omit [NeZero L] in
/-- For `s, ε > 0`, `M ≥ 0` and `r ≥ dressingRadius s M ε L`,
`2 L ^ 2 · dressingError s M r ≤ ε`. -/
theorem dressingRadius_spec {s M ε : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hε : 0 < ε) (hr : dressingRadius s M ε L ≤ r) :
    2 * (L : ℝ) ^ 2 * dressingError s M r ≤ ε := by
  unfold dressingRadius at hr
  have h := circuitRadius_spec hs (by norm_num : (0 : ℝ) ≤ 8) hM hε hr
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  rw [dressingError]
  ring

variable {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {s M : ℝ}
  {H : ℝ → Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ}
  {F U : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ}

/-- **Three layers for the spectral flow.** Let `r > 0`, and let `U` be a transport with the filter
index `⌊log (1 + r)⌋ + 1` and bandwidth `s > 0` along Hermitian `H t` in the direction `F`, where
`F` and the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm at most `M`. There is a
unitary circuit `c` with gates of diameter at most `44 r`, of depth at most three with at most
`dressingGates L r` gates, such that `‖U - c.op‖ ≤ 2 L ^ 2 · dressingError s M r`. -/
theorem exists_link_circuit (hr : 0 < r)
    (hU : IsTransport (adaptiveIndex r) s H F U) (hs : 0 < s) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasTerms (matrixNet (fun _ : TorusLink L L ↦ G)) (linkGeometry L) M (H t))
    (hF : HasTerms (matrixNet (fun _ : TorusLink L L ↦ G)) (linkGeometry L) M F) :
    ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L (44 * r)) (fun _ ↦ G),
      c.depth ≤ 3 ∧ c.gateCount ≤ dressingGates L r ∧
      ‖U - c.op‖ ≤ 2 * (L : ℝ) ^ 2 * dressingError s M r := by
  by_cases hL : L ≤ 44 * r
  · have hsmall : Small (linkGeometry L) (44 * r) univ := by
      intro x _ y _
      change cycleDist _ _ + cycleDist _ _ ≤ _
      have := ZMod.natAbs_valMinAbs_le (x.1.1 - y.1.1)
      have := ZMod.natAbs_valMinAbs_le (x.1.2 - y.1.2)
      unfold cycleDist
      omega
    have hm : U ∈ supportedOperators (fun _ : TorusLink L L ↦ G) univ := by
      rw [supportedOperators_univ]
      trivial
    obtain ⟨c, -, hc, hd, hg⟩ := (hasBlocks _ _).single hsmall univ_nonempty hm hU.1
    refine ⟨c, by omega, by simpa [dressingGates, hL], ?_⟩
    have := circuitAmplitude_nonneg 3 hs (by norm_num : (0 : ℝ) ≤ 8) 2 hM
    rw [hc, sub_self, norm_zero, dressingError]
    positivity
  have hk : 1 ≤ L / (16 * r) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨c, hd, hg, he⟩ := hU.block_circuit hs (by norm_num) hM hH hT hF
    (hasBlocks _ _) (link_cover L hr)
  refine ⟨c, hd, ?_, he.trans_eq ?_⟩
  · simpa only [dressingGates, ite_eq_right hL, gridCount, show 2 * (8 * r) = 16 * r by omega,
      max_eq_right hk] using hg
  · rw [link_card, dressingError]
    push_cast
    ring

end LGT.AbelianFields

end
