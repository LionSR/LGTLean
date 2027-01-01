/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockCircuit
import LGTLean.Net.SpectralFlow.MixedWeight
import LGTLean.Net.SpectralFlow.AdaptiveBuffer

/-!
# Adaptive block circuit for spectral flow

A block cover of fixed depth suffices for almost exponential precision in the radius.
The total overhead in the error is linear in volume. At fixed coupling and gap, the
comparison radius for precision ε is O(log(N/ε) log log(N/ε)) for N sites. All gates
act on the original sites, with no auxiliary Hilbert space.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

open Regional

variable {s D M ε : ℝ} {m d : ℕ}

/-- Constant in the operator-norm estimate, independent of volume, site dimensions
and filter index. `d` is the number of batches. -/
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

/-- Radius at error `ε` for `N` sites. -/
def circuitRadius (d : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) (N : ℕ) (ε : ℝ) : ℕ :=
  adaptiveBuffer (1 + circuitAmplitude d s D m M * N) (adaptiveRate (rateBase s D m M)) ε

theorem circuitRadius_pos (d : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) (N : ℕ) (ε : ℝ) :
    1 ≤ circuitRadius d s D m M N ε := adaptiveBuffer_pos ..

theorem circuitRadius_le (d : ℕ) (hs : 0 < s) (D : ℝ) (m : ℕ) (hM : 0 ≤ M) (N : ℕ) (ε : ℝ) :
    let x := max 0 (Real.log ((1 + circuitAmplitude d s D m M * N) / ε)) /
      adaptiveRate (rateBase s D m M)
    (circuitRadius d s D m M N ε : ℝ) ≤ 1 + 4 * x * logScale x :=
  adaptiveBuffer_le _ _ (adaptiveRate_pos (rateBase_pos hs D m hM))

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

/-- **Volume-linear circuit error in operator norm.** Choose the exact filter at the
comparison radius. All gates may depend on the interaction. The depth and count
depend only on the geometric cover. -/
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

/-- **Target precision.** No reference state, band dimension, gate approximation or
ancilla appears in the hypothesis. -/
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
