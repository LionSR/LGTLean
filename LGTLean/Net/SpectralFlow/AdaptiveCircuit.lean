/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockCircuit
import LGTLean.Net.SpectralFlow.MixedWeight
import LGTLean.Net.SpectralFlow.AdaptiveBuffer

/-!
# A block circuit for the spectral flow

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. For Hermitian matrices `H t`, a direction `F`, a
filter index `p` and a bandwidth `s`, `IsTransport p s H F U` says that the unitary `U` is a limit,
along uniform subdivisions of `[0, 1]` with mesh tending to zero, of the ordered products of the
exponentials `exp (i δ K_t)`. Here `K_t = generator p s (H t) F` is the filtered generator of the
spectral flow. Assume that `H t` for `0 ≤ t < 1` and `F` are sums of terms of range one and norm at
most `M`, one for each site (`HasTerms`), and let `s > 0`. Distances are those of a
`Geometry V D m`: a ball of radius `r` has at most `D (1 + r) ^ m` points.

Fix a radius `r` and choose the filter index `p = adaptiveIndex r = ⌊log (1 + r)⌋ + 1`. Suppose that
the set of all sites has an ordered cover by `d` batches with `n` blocks for the balls of radius `r`
(`BlockCover`): the blocks of a batch are so far apart that no ball of radius `r` meets two, and
each ball is contained in the region covered before or in the union of the new batch. Then `U` is
approximated by a unitary circuit `c` on the same sites, with the blocks as gates, of depth at most
`d` and with at most `n` gates, and

    ‖U - c.op‖ ≤ C |V| exp (-κ' r / (1 + log (1 + r))).

The constants `C = circuitAmplitude d s D m M` and `κ' = adaptiveRate (rateBase s D m M)` do not
depend on the number of sites or on the local dimensions. Hence the error is at most `ε` for
`r ≥ circuitRadius d s D m M |V| ε`, which is of order `log (|V| / ε) log log (|V| / ε)`. The
transport `U` depends on `r` through the filter index.

## Main definitions

* `ManyBody.SpectralFlow.circuitAmplitude`: the constant `C`.
* `ManyBody.SpectralFlow.circuitRadius`: the radius for a given error.

## Main results

* `ManyBody.SpectralFlow.IsTransport.block_circuit`: the circuit and its error.
* `ManyBody.SpectralFlow.IsTransport.block_circuit_of_radius`: the circuit for a given error.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

open Regional

variable {s D M ε : ℝ} {m d : ℕ}

/-- The constant in the error of the block circuit with `d` batches, independent of the number of
sites, the local dimensions and the filter index. -/
def circuitAmplitude (d : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  let J := mixedStrength s D m M
  let E := Real.exp (2 * J)
  6 * (coverCost E (E * J) d + E * J) * mixedMass s D m M

theorem circuitAmplitude_nonneg (d : ℕ) (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ circuitAmplitude d s D m M := by
  have := mixedStrength_nonneg hs hD m hM
  unfold circuitAmplitude
  exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (coverCost_nonneg (by positivity) (by positivity) d) (by positivity)))
      (mixedMass_nonneg s hD m M)

/-- A radius `r` at which the block circuit on `N` sites has an error at most `ε`. -/
def circuitRadius (d : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) (N : ℕ) (ε : ℝ) : ℕ :=
  adaptiveBuffer (1 + circuitAmplitude d s D m M * N) (adaptiveRate (rateBase s D m M)) ε

theorem circuitRadius_pos (d : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) (N : ℕ) (ε : ℝ) :
    1 ≤ circuitRadius d s D m M N ε := adaptiveBuffer_pos ..

/-- The radius is at most `1 + 4 x (1 + log (1 + x))` with `x = max 0 (log ((1 + circuitAmplitude d
s D m M * N) / ε)) / adaptiveRate (rateBase s D m M)`. -/
theorem circuitRadius_le (d : ℕ) (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) (N : ℕ) (ε : ℝ) :
    let x := max 0 (Real.log ((1 + circuitAmplitude d s D m M * N) / ε)) /
      adaptiveRate (rateBase s D m M)
    (circuitRadius d s D m M N ε : ℝ) ≤ 1 + 4 * x * logScale x :=
  adaptiveBuffer_le _ _ (adaptiveRate_pos (rateBase_pos hs D m hM))

/-- For `ε > 0` and `r ≥ circuitRadius d s D m M N ε`,
`circuitAmplitude d s D m M * N * exp (-κ' r / (1 + log (1 + r))) ≤ ε`, where
`κ' = adaptiveRate (rateBase s D m M)`. -/
theorem circuitRadius_spec {N r : ℕ} (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hε : 0 < ε) (hr : circuitRadius d s D m M N ε ≤ r) :
    circuitAmplitude d s D m M * N *
      Real.exp (-(adaptiveRate (rateBase s D m M) * nearLinear r)) ≤ ε := by
  have := circuitAmplitude_nonneg d hs hD m hM
  refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Real.exp_pos _).le) ?_
  exact adaptiveBuffer_spec (by positivity) (adaptiveRate_pos (rateBase_pos hs D m hM)) hε hr

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {g : Geometry V D m} {Γ : QuantumCircuit.Geometry V} {P : Finset V → Prop}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ} {n r : ℕ}

/-- **A circuit for the spectral flow.** Let `U` be a transport with the filter index
`adaptiveIndex r` and bandwidth `s > 0`, along Hermitian `H t` in the direction `F`, where `F` and
the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm at most `M`. If the set of all sites
has an ordered cover by `d` batches with `n` blocks for the balls of radius `r`, and the blocks are
gates of `Γ`, then there is a unitary circuit `c` of depth at most `d` with at most `n` gates and
`‖U - c.op‖ ≤ circuitAmplitude d s D m M * |V| * exp (-κ' r / (1 + log (1 + r)))`, where
`κ' = adaptiveRate (rateBase s D m M)`. -/
theorem IsTransport.block_circuit (hU : IsTransport (adaptiveIndex r) s H F U)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F)
    (hΓ : HasBlocks Γ P) (hc : BlockCover (fun x ↦ g.ball x r) P univ d n) :
    ∃ c : QuantumCircuit.UnitaryCircuit Γ X, c.depth ≤ d ∧ c.gateCount ≤ n ∧
      ‖U - c.op‖ ≤ circuitAmplitude d s D m M * Fintype.card V *
        Real.exp (-(adaptiveRate (rateBase s D m M) * nearLinear r)) := by
  let J := mixedStrength s D m M
  let ω x := mixedWeight (g.dist x) (adaptiveIndex r) s D m M
  let τ := mixedMass s D m M * Real.exp (-(adaptiveRate (rateBase s D m M) * nearLinear r))
  have ht : 0 ≤ τ := mul_nonneg (mixedMass_nonneg s hD m M) (Real.exp_pos _).le
  have hω (x) : IsShellWeight (Matrix (Config X) (Config X) ℂ) g (adaptiveIndex r) s M (ω x) J := by
    have hρ : g.IsDistance (g.dist x) := by
      simpa only [Nat.sub_zero] using g.isDistance_sub x 0
    exact hρ.mixed _ (adaptiveIndex_pos _) hs hD hM
  have htail (x) : ∑ y ∈ (g.ball x r)ᶜ, ω x y ≤ τ := by
    refine g.sum_mixedWeight_adaptive hs hD hM (Nat.cast_nonneg r) x _ fun y hy ↦ ?_
    have h := mem_compl.1 hy
    rw [g.mem_ball] at h
    exact_mod_cast (le_of_not_ge h)
  obtain ⟨W, he, h⟩ := hU.exists_regionalFlow (adaptiveIndex_pos _) hs hD hM hH hT hF
  have ha := of_regionalFlow h ht hω (mixedStrength_nonneg hs hD m hM) htail
  obtain ⟨c, -, h1, h2, h3⟩ := hc.compile_norm hΓ (by simp [g.refl])
    (fun x ↦ (hω x).nonneg) (fun x ↦ (mixedWeight_self g (adaptiveIndex_pos _) s M x).ge) htail ha
  rw [he] at h3
  refine ⟨c, h1, h2, h3.trans_eq ?_⟩
  unfold circuitAmplitude J τ
  ring

/-- Under the hypotheses of `IsTransport.block_circuit`, if `ε > 0` and `r` is at least
`circuitRadius d s D m M |V| ε`, then there is a unitary circuit `c` of depth at most `d` with at
most `n` gates and `‖U - c.op‖ ≤ ε`. -/
theorem IsTransport.block_circuit_of_radius (hU : IsTransport (adaptiveIndex r) s H F U)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F)
    (hΓ : HasBlocks Γ P) (hc : BlockCover (fun x ↦ g.ball x r) P univ d n)
    (hε : 0 < ε) (hr : circuitRadius d s D m M (Fintype.card V) ε ≤ r) :
    ∃ c : QuantumCircuit.UnitaryCircuit Γ X, c.depth ≤ d ∧ c.gateCount ≤ n ∧
      ‖U - c.op‖ ≤ ε := by
  obtain ⟨c, hd, hn, he⟩ := hU.block_circuit hs hD hM hH hT hF hΓ hc
  exact ⟨c, hd, hn, he.trans (circuitRadius_spec hs hD hM hε hr)⟩

end ManyBody.SpectralFlow

end
