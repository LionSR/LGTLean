/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.BandTransfer
import LGTLean.Net.Band.LocalDynamics

/-!
# Transport by a sum of local generators

For a small step from `G` to `H`, decompose `H-G` into local terms.
Evolve each term using a Hamiltonian restricted to its own neighbourhood.
The resulting unitary approximately transfers the entire band from `G`
to `H`. Its generator is local and has explicit bounds on every term.
The comparison with the spectral intertwiner is a discrete form of the
construction of arXiv:1102.0842, Proposition 2.4 and Section 4.
-/

open Matrix ManyBody SpectralFilter Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.IsGappedVacua

variable {V ι J J' : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty J]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
  {H G : Matrix (Config σ) (Config σ) ℂ}
  {v : J → EuclideanSpace ℂ (Config σ)} {v' : J' → EuclideanSpace ℂ (Config σ)}
  {E E' δ Δ δ' Δ' s T m M ε : ℝ} {p : ℕ}

local notation "Mat" => Matrix (Config σ) (Config σ) ℂ

/-- A simultaneous one-step transfer. No bound involves the rank. -/
theorem exists_local_transport
    (h : IsGappedVacua H v E δ Δ) (h' : IsGappedVacua G v' E' δ' Δ')
    (hδ : δ < Δ) (hΔ' : 0 ≤ Δ')
    (hv' : ∀ j, ∃ e : ℝ, toEuclideanLin G (v' j) = (e : ℂ) • v' j ∧ e ≤ E' + δ')
    (hp : 1 ≤ p) (hs : 0 < s) (hsep : δ + δ' + M + s ≤ Δ)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hM : Fintype.card ι * m ≤ M) (hsmall : M * T ≤ 1)
    {B : ι → Mat} {Y : ι → Finset V} (hB : H - G = ∑ i, B i)
    (hBh : ∀ i, (B i).IsHermitian) (hBY : ∀ i, B i ∈ supportedOperators σ (Y i))
    (hBn : ∀ i, ‖B i‖ ≤ m)
    (hprop : ∀ i, ∃ K : Mat, K.IsHermitian ∧ K ∈ supportedOperators σ (Y i) ∧
      ∀ t : ℝ, |t| ≤ T → ‖heisenbergEvolution H t (B i) - heisenbergEvolution K t (B i)‖ ≤ ε) :
    ∃ D : ι → Mat, (∀ i, (D i).IsHermitian) ∧
      (∀ i, D i ∈ supportedOperators σ (Y i)) ∧
      (∀ i, ‖D i‖ ≤ filterL1 p s * (m * T)) ∧
      Transfers (hermitianUnitaryPath (∑ i, D i) 1) (Submodule.span ℂ (Set.range v'))
        (Submodule.span ℂ (Set.range v)) (transportError p s M T (Fintype.card ι * ε)) := by
  choose K hK hKY hloc using hprop
  let f (i : ι) (t : ℝ) := heisenbergEvolution (K i) t (B i)
  let F (t : ℝ) := ∑ i, f i t
  let D (i : ι) := transportTerm p s T (K i) (B i)
  have hc : ∀ i, Continuous (f i) := fun i ↦ continuous_hermitianUnitaryPath_conj _ _ _
  have hn : ∀ i t, ‖f i t‖ ≤ ‖B i‖ := fun i t ↦ (norm_heisenbergEvolution (hK i) t _).le
  have hcF : Continuous F := continuous_finsetSum _ fun i _ ↦ hc i
  have hsum : ∑ i, ‖B i‖ ≤ M := by
    refine le_trans (sum_le_sum (s := univ) (fun i _ ↦ hBn i)) ?_
    simpa using hM
  have hmn : ‖H - G‖ ≤ M := by rw [hB]; exact (norm_sum_le _ _).trans hsum
  have hFn : ∀ t, ‖F t‖ ≤ M := fun t ↦
    (norm_sum_le _ _).trans ((sum_le_sum (fun i _ ↦ hn i t)).trans hsum)
  have hD : ∀ i, (D i).IsHermitian := fun i ↦ isHermitian_transportTerm (hK i) (hBh i)
  have hsumD : transportAverage p s T F = ∑ i, D i :=
    transportAverage_sum hp hs hT hc (fun i ↦ norm_nonneg (B i)) hn
  refine ⟨D, hD, fun i ↦ transportTerm_mem_supportedOperators (hKY i) (hBY i), ?_, ?_⟩
  · intro i
    exact (norm_transportTerm_le hp hs hT (hK i) (B i)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBn i) hT)
        (filterL1_nonneg _ _))
  have happ (t : ℝ) (ht : |t| ≤ T) :
      ‖heisenbergEvolution H t (H - G) - F t‖ ≤ Fintype.card ι * ε := by
    have he : heisenbergEvolution H t (H - G) = ∑ i, heisenbergEvolution H t (B i) := by
      rw [hB]
      simp only [heisenbergEvolution, Finset.mul_sum, Finset.sum_mul]
    rw [he, show F t = ∑ i, f i t from rfl, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ ↦ hloc i t ht)).trans ?_)
    simp
  have hDh : (transportAverage p s T F).IsHermitian := by
    rw [hsumD]
    exact isSelfAdjoint_sum _ fun i _ ↦ (hD i).isSelfAdjoint
  have hmaps := h.filteredIntertwiner_maps_span h' hδ hΔ' hp hs (by linarith) hv'
  rw [← hsumD]
  exact transfers_of_mapsTo hmaps
    (CStarRing.norm_le_one_of_mem_unitary (hermitianUnitaryPath_mem_unitary hDh _))
    (norm_filteredIntertwiner_sub_unitary_le hp hs h.isHermitian h'.isHermitian hT
      (by positivity) hmn hsmall hcF hFn hDh happ)

end LGT.IsGappedVacua
