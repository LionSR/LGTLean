/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PureGaugeSymmetryCF
import QICLean.Kraus.Wielandt.KrausRectangularComposition

/-!
# Local symmetries of the normal components of a matrix product state

Proposition `prop:EveryNormCompInv` of Kull, Molnár, Zohar and Cirac: if a local operator `O`,
acting on a fixed number of adjacent sites, fixes the matrix product vectors
`ψ^N = Σ_χ μ_χ^N ψ^N_{A_χB_χ}` for every `N`, then it fixes every normal component. The source
blocks the normal components into a tensor `C` in canonical form and invokes
`lem:BAAAA_CFequ`, a statement about one site, for an operator on several sites. Here the
separation argument of `lem:BAAAA_CFequ` is run directly with the `k` sites of `O` as the marked
slot, as in `LGT.MPS.basis_twist_mul_twist_eq_of_pair_invariant` for two sites: the invariance
at length `k + n` gives `Σ_j c_j(k + n) tr(Δ_j B_j^w) = 0` for all words `w` of length `n`,
where `Δ_j = Σ_{v'} O_{v v'} B_j^{v'} - B_j^v`; the word tuples `(B_j^w)_j` span `⊕_j M_{D_j}`
for large `n`, and `c_j(k + n) ≠ 0` for some large `n`. So `O` acts trivially on the virtual
level, `Σ_{v'} O_{v v'} B_j^{v'} = B_j^v`, and fixes `ψ^N_{B_j}` for every `N`.

The statement is for an arbitrary physical alphabet `α`. For the chain of matter and gauge
sites, `α = α_A × α_B` and the letters of the components are `A_χ^i B_χ^j`; an operator on
adjacent sites is extended by the identity to whole pairs of sites, as in the source's proof
(lines 2296–2307). By translation invariance `O` acts on the first `k` sites. Normality of
`B_χA_χ` is not used.

Proposition `prop:RedToNormal` (line 1161), the existence of pairs `A_χ`, `B_χ` with `A_χB_χ`
and `B_χA_χ` both normal, is `LGT.MPS.exists_normal_pairs` in
`LGTLean.States.ReductionToNormalBlocking`; it uses the lemma in the source's proof (lines
2262–2268), that `E_{AB}` and `E_{BA}` have the same spectral radius
(`Matrix.spectralRadius_rectangularKrausMap_mul_comm`). For one tensor, TNLean's
`MPSTensor.exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized` gives the
decomposition of the blocked tensor `AB` into normal components `C_χ`, without the factorization
`C_χ = A_χB_χ` and without normality of `B_χA_χ`.

The canonical form is TNLean's presentation `IsLeftCanonicalBNTPresentation` (left-canonical
basis tensors, eventual linear independence of the `ψ^N_{B_j}`, no gauges `V_{j,q}`) or, in the
namespace `LGT.MPS.IsBNTExpansion`, any expansion `eq:BNTexpansion` (line 433) in a basis of
normal tensors, with gauges `V_{j,q}` and phases on the copies and basis tensors in any gauge;
the latter is reduced to the former by `LGT.MPS.IsBNTExpansion.exists_presentation_mpv_eq`. The
weights are nonzero and there is a basis tensor, the library's conventions. See
`docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`.

**Local fix (nonzero spectrum):** the source's lemma states that `E_{AB}` and `E_{BA}` have the
same spectrum. Its proof shows only that they have the same nonzero eigenvalues: `E_B(X)` may
vanish when the eigenvalue is `0`, and `E_{AB}` and `E_{BA}` act on spaces of different
dimension `D₁²` and `D₂²`, so the eigenvalue `0` may occur for one only. The spectral radii agree,
which is what the source uses. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

The section on `f ∘ g` and `g ∘ f` and `Matrix.spectralRadius_rectangularKrausMap_mul_comm`
mention no gauge theory; they belong in QICLean next to `Matrix.rectangularKrausMap_comp`, and
`LGT.MPS.basis_sum_smul_evalWord_eq_of_local_invariant` belongs in TNLean next to
`MPSTensor.IsLeftCanonicalBNTPresentation`; they move with the next pins.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Proposition `prop:RedToNormal`
(line 1161, proof at lines 2229–2269), Proposition `prop:EveryNormCompInv` (line 1168, proof at
lines 2281–2313), Lemma `lem:BAAAA_CFequ` (line 1367, proof at lines 1400–1443).

## Main results

* `LinearMap.hasEigenvalue_comp_comm`, `LinearMap.spectralRadius_comp_comm`,
  `Matrix.spectralRadius_rectangularKrausMap_mul_comm` — the lemma in the proof of
  `prop:RedToNormal`.
* `LGT.MPS.basis_sum_smul_evalWord_eq_of_local_invariant` — Proposition
  `prop:EveryNormCompInv` at the virtual level.
* `LGT.MPS.basis_mpv_eq_of_local_invariant` — Proposition `prop:EveryNormCompInv`.
* `LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq_of_local_invariant`,
  `LGT.MPS.IsBNTExpansion.basis_mpv_eq_of_local_invariant` — the same for a tensor in canonical
  form written in any basis of normal tensors, with gauges.
-/

open Matrix
open scoped NNReal ENNReal

/-! ### The nonzero spectra of `fg` and `gf` -/

namespace LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **A nonzero eigenvalue of `f ∘ g` is an eigenvalue of `g ∘ f`.** For an eigenvector `x` of
`f ∘ g` with eigenvalue `μ ≠ 0`, `g x` is nonzero and an eigenvector of `g ∘ f`. Source:
arXiv:1708.00362v2, the lemma in the proof of `prop:RedToNormal` (lines 2262–2268). -/
theorem hasEigenvalue_comp_swap (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (h : Module.End.HasEigenvalue (f ∘ₗ g) μ) : Module.End.HasEigenvalue (g ∘ₗ f) μ := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hfx : f (g x) = μ • x := hx.apply_eq_smul
  have hgx : g x ≠ 0 := fun h0 ↦ hx.2 (by
    rw [h0, map_zero, eq_comm, smul_eq_zero] at hfx
    exact hfx.resolve_left hμ)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := g x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hgx⟩
  rw [comp_apply, hfx, map_smul]

/-- `f ∘ g` and `g ∘ f` have the same nonzero eigenvalues. -/
theorem hasEigenvalue_comp_comm (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue (f ∘ₗ g) μ ↔ Module.End.HasEigenvalue (g ∘ₗ f) μ :=
  ⟨hasEigenvalue_comp_swap f g hμ, hasEigenvalue_comp_swap g f hμ⟩

private theorem spectralRadius_comp_le {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) :
    spectralRadius ℂ (f ∘ₗ g) ≤ spectralRadius ℂ (g ∘ₗ f) := by
  refine iSup₂_le fun k hk ↦ ?_
  by_cases hk0 : k = 0
  · simp [hk0]
  rw [mem_quasispectrum_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hk
  exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ (g ∘ₗ f)) ↦ (‖k‖₊ : ℝ≥0∞)) k
    (spectrum_subset_quasispectrum ℂ _ (Module.End.hasEigenvalue_iff_mem_spectrum.1
      (hasEigenvalue_comp_swap f g hk0 (hk.resolve_left hk0))))

/-- **`f ∘ g` and `g ∘ f` have the same spectral radius** on finite-dimensional complex spaces:
their spectra differ at most in the eigenvalue `0`. Source: arXiv:1708.00362v2, the lemma in the
proof of `prop:RedToNormal` (lines 2262–2268). -/
theorem spectralRadius_comp_comm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) :
    spectralRadius ℂ (f ∘ₗ g) = spectralRadius ℂ (g ∘ₗ f) :=
  le_antisymm (spectralRadius_comp_le f g) (spectralRadius_comp_le g f)

end LinearMap

/-- **The transfer maps of `AB` and `BA` have the same spectral radius.** With
`E_{AB}(X) = Σ_{i,j} A^iB^j X (A^iB^j)†`, `E_{AB} = E_A ∘ E_B` and `E_{BA} = E_B ∘ E_A`. Source:
arXiv:1708.00362v2, the lemma in the proof of `prop:RedToNormal` (lines 2262–2268). -/
theorem Matrix.spectralRadius_rectangularKrausMap_mul_comm {α κ β₁ β₂ : Type*} [Fintype α]
    [Fintype κ] [Fintype β₁] [Fintype β₂] (A : α → Matrix β₁ β₂ ℂ) (B : κ → Matrix β₂ β₁ ℂ) :
    spectralRadius ℂ (rectangularKrausMap fun q : α × κ ↦ A q.1 * B q.2) =
      spectralRadius ℂ (rectangularKrausMap fun q : κ × α ↦ B q.1 * A q.2) := by
  rw [← rectangularKrausMap_comp, ← rectangularKrausMap_comp]
  exact LinearMap.spectralRadius_comp_comm _ _

namespace LGT

namespace MPS

open MPTensor MPSTensor

variable {α : Type*} [Fintype α] {P : SectorDecomposition α}

/-- **Proposition `prop:EveryNormCompInv` at the virtual level.** If an operator `O` on the first
`k` sites fixes the matrix product vector of a canonical form `B = ⊕_j ⊕_q μ_{j,q} B_j` on the
chain of `k + n` sites for every `n`, then `Σ_{v'} O_{v v'} B_j^{v'} = B_j^v` for every normal
component `B_j` and every word `v` of length `k`. The proof is the separation argument of
`lem:BAAAA_CFequ` (lines 1400–1443) with the `k` sites as the marked slot. Source:
arXiv:1708.00362v2, `prop:EveryNormCompInv` (line 1168, proof at lines 2281–2313). -/
theorem basis_sum_smul_evalWord_eq_of_local_invariant (hCF : IsLeftCanonicalBNTPresentation P)
    {k : ℕ} (O : Matrix (Fin k → α) (Fin k → α) ℂ)
    (h : ∀ (n : ℕ) (v : Fin k → α) (w : Fin n → α),
      ∑ v', O v v' * mpv P.toTensor (Fin.append v' w) = mpv P.toTensor (Fin.append v w))
    (b : Fin P.basisCount) (v : Fin k → α) :
    ∑ v', O v v' • Kraus.evalWord (P.basis b) (List.ofFn v') =
      Kraus.evalWord (P.basis b) (List.ofFn v) := by
  classical
  obtain ⟨L₀, hSpan⟩ := hCF.eventuallyRepresentativeWordTupleSpan
  obtain ⟨M, hM, hcoeff⟩ : ∃ M ≥ L₀ + k, P.coeff M b ≠ 0 := by
    have := P.coeff_not_eventually_zero b
    rw [Filter.not_eventually] at this
    exact Filter.frequently_atTop.mp this (L₀ + k)
  obtain ⟨n, rfl⟩ : ∃ n, M = k + n := ⟨M - k, by omega⟩
  let Δ : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ :=
    fun j ↦ P.coeff (k + n) j • (∑ v', O v v' • Kraus.evalWord (P.basis j) (List.ofFn v') -
      Kraus.evalWord (P.basis j) (List.ofFn v))
  have hΔ := block_matrices_eq_zero_of_wordTupleSpanTop_trace P.basis (hSpan n (by omega)) Δ
    (fun w ↦ ?_) b
  · exact sub_eq_zero.mp ((smul_eq_zero.mp hΔ).resolve_left hcoeff)
  have hw := h n v w
  simp only [P.mpv_toTensor_eq_sum_coeff, mpv_eq, coeff_eq, List.ofFn_fin_append,
    Kraus.evalWord_append] at hw
  simp only [Δ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
    Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Matrix.trace_sum,
    Finset.mul_sum]
  rw [sub_eq_zero, ← hw]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Proposition `prop:EveryNormCompInv` for the components.** In the setting of
`LGT.MPS.basis_sum_smul_evalWord_eq_of_local_invariant`, `O` on the first `k` sites fixes the
matrix product vector of every normal component `B_j`, for every length. Source:
arXiv:1708.00362v2, `prop:EveryNormCompInv` (line 1168, proof at lines 2281–2313). -/
theorem basis_mpv_eq_of_local_invariant (hCF : IsLeftCanonicalBNTPresentation P) {k : ℕ}
    (O : Matrix (Fin k → α) (Fin k → α) ℂ)
    (h : ∀ (n : ℕ) (v : Fin k → α) (w : Fin n → α),
      ∑ v', O v v' * mpv P.toTensor (Fin.append v' w) = mpv P.toTensor (Fin.append v w))
    (b : Fin P.basisCount) {n : ℕ} (v : Fin k → α) (w : Fin n → α) :
    ∑ v', O v v' * mpv (P.basis b) (Fin.append v' w) = mpv (P.basis b) (Fin.append v w) := by
  simp only [mpv_eq, coeff_eq, List.ofFn_fin_append, Kraus.evalWord_append]
  rw [← basis_sum_smul_evalWord_eq_of_local_invariant hCF O h b v]
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

namespace IsBNTExpansion

variable {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}

/-- **Proposition `prop:EveryNormCompInv` at the virtual level, for a tensor in canonical
form.** If an operator `O` on the first `k` sites fixes the matrix product vector of
`⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}`, written in a basis of normal tensors `B_j`,
on the chain of `k + n` sites for every `n`, then `Σ_{v'} O_{v v'} B_j^{v'} = B_j^v` for every
basis tensor `B_j` and every word `v` of length `k`. Source: arXiv:1708.00362v2,
`prop:EveryNormCompInv` (line 1168) and `eq:BNTexpansion` (line 433). -/
theorem basis_sum_smul_evalWord_eq_of_local_invariant (hE : IsBNTExpansion P A)
    {k : ℕ} (O : Matrix (Fin k → α) (Fin k → α) ℂ)
    (h : ∀ (n : ℕ) (v : Fin k → α) (w : Fin n → α),
      ∑ v', O v v' * mpv (copySum P A) (Fin.append v' w) = mpv (copySum P A) (Fin.append v w))
    (b : Fin P.basisCount) (v : Fin k → α) :
    ∑ v', O v v' • Kraus.evalWord (P.basis b) (List.ofFn v') =
      Kraus.evalWord (P.basis b) (List.ofFn v) := by
  obtain ⟨B', ζ, hζ, hG, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  simp only [hmpv] at h
  have hB' := _root_.LGT.MPS.basis_sum_smul_evalWord_eq_of_local_invariant
    (P := mulWeights (withBasis P B') ζ hζ) hP O h b v
  obtain ⟨G, hGb⟩ := hG b
  change ∑ v', O v v' • Kraus.evalWord (B' b) (List.ofFn v') =
    Kraus.evalWord (B' b) (List.ofFn v) at hB'
  simp only [evalWord_gauge G hGb] at hB'
  exact (sum_smul_gauge_eq_gauge_iff G _ _ _).1 hB'

/-- **Proposition `prop:EveryNormCompInv` for a tensor in canonical form.** In the setting of
`LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq_of_local_invariant`, `O` on the first `k`
sites fixes the matrix product vector of every basis tensor `B_j`, for every length. Source:
arXiv:1708.00362v2, `prop:EveryNormCompInv` (line 1168) and `eq:BNTexpansion` (line 433). -/
theorem basis_mpv_eq_of_local_invariant (hE : IsBNTExpansion P A) {k : ℕ}
    (O : Matrix (Fin k → α) (Fin k → α) ℂ)
    (h : ∀ (n : ℕ) (v : Fin k → α) (w : Fin n → α),
      ∑ v', O v v' * mpv (copySum P A) (Fin.append v' w) = mpv (copySum P A) (Fin.append v w))
    (b : Fin P.basisCount) {n : ℕ} (v : Fin k → α) (w : Fin n → α) :
    ∑ v', O v v' * mpv (P.basis b) (Fin.append v' w) = mpv (P.basis b) (Fin.append v w) := by
  simp only [mpv_eq, coeff_eq, List.ofFn_fin_append, Kraus.evalWord_append]
  rw [← hE.basis_sum_smul_evalWord_eq_of_local_invariant O h b v]
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end IsBNTExpansion

end MPS

end LGT
