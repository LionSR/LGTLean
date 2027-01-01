/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.BNTExpansion
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# Local symmetries of the normal components of a matrix product state

An operator on a fixed number `k` of adjacent sites that fixes the matrix product vectors of a
tensor in canonical form fixes each of its normal components. This is the separation argument of
Kull, Molnár, Zohar and Cirac, `lem:BAAAA_CFequ`, with the `k` sites as the marked slot: the
invariance at length `k + n` gives `Σ_j c_j(k + n) tr(Δ_j B_j^w) = 0` for all words `w` of length
`n`, where `Δ_j = Σ_s c_s B_j^{u_s} - B_j^v` and `c_j(N) = Σ_q μ_{j,q}^N`; the word tuples
`(B_j^w)_j` span `⊕_j M_{D_j}` for large `n`, and `c_j(k + n) ≠ 0` for some large `n`.

`LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq` states it for one linear relation between
words of length `k`. It is used with `k = 1` for Theorem 1 (`LGTLean.States.LocalSymmetry`), with
`k = 2` for the two-site identity `eq:RLB` of Theorem 2 (`LGTLean.States.PureGaugeSymmetryCF`),
and here with the words of a `k`-site operator for Proposition `prop:EveryNormCompInv`: if `O`
fixes `ψ^N = Σ_χ μ_χ^N ψ^N_{A_χB_χ}` for every `N`, then it fixes every normal component. The
source blocks the components and invokes `lem:BAAAA_CFequ`, a statement about one site.

The physical alphabet is arbitrary. For the chain of matter and gauge sites the letters of the
components are `A_χ^i B_χ^j`; an operator on adjacent sites is extended by the identity to whole
pairs of sites, as in the source's proof (lines 2296–2307). By translation invariance `O` acts on
the first `k` sites. Normality of `B_χA_χ` is not used.

The canonical form is any expansion `eq:BNTexpansion` (line 430) in a basis of normal tensors,
with gauges and phases on the copies and basis tensors in any gauge; TNLean's left-canonical
presentation is the case of `LGT.MPS.isLeftCanonicalBNTExpansion_copyTensor`. The weights are
nonzero and there is a basis tensor, the library's conventions. See
`docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`. Proposition `prop:RedToNormal`, the existence
of the components, is `LGT.MPS.exists_normal_pairs`.

The theorems mention no gauge theory; they belong in TNLean next to
`MPSTensor.IsLeftCanonicalBNTPresentation`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Proposition `prop:EveryNormCompInv`
(line 1168, proof at lines 2281–2313), Lemma `lem:BAAAA_CFequ` (line 1367, proof at lines
1400–1443).

## Main results

* `LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq` — a linear relation between words of a
  tensor in canonical form, against all continuations, holds for every basis tensor.
* `LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq_of_local_invariant`,
  `LGT.MPS.IsBNTExpansion.basis_mpv_eq_of_local_invariant` — Proposition
  `prop:EveryNormCompInv`, at the virtual level and for the matrix product vectors.
-/

open Matrix MPTensor MPSTensor

namespace LGT

namespace MPS

variable {α : Type*} [Fintype α] {P : SectorDecomposition α}

/-- The separation of the blocks for a left-canonical presentation. -/
private theorem basis_sum_smul_evalWord_eq_of_presentation
    (hCF : IsLeftCanonicalBNTPresentation P) {ι : Type*} [Fintype ι] {k : ℕ} (c : ι → ℂ)
    (u : ι → List α) (hu : ∀ s, (u s).length = k) (v : List α) (hv : v.length = k)
    (h : ∀ (n : ℕ) (w : Fin n → α),
      ∑ s, c s * trace (Kraus.evalWord P.toTensor (u s ++ List.ofFn w)) =
        trace (Kraus.evalWord P.toTensor (v ++ List.ofFn w)))
    (b : Fin P.basisCount) :
    ∑ s, c s • Kraus.evalWord (P.basis b) (u s) = Kraus.evalWord (P.basis b) v := by
  classical
  obtain ⟨L₀, hSpan⟩ := exists_forall_ge_wordTupleSpanTop_of_isNormal
    hCF.basis_isNormal hCF.basis_dim_pos hCF.basis_distinct
  obtain ⟨M, hM, hcoeff⟩ : ∃ M ≥ L₀ + k, P.coeff M b ≠ 0 := by
    have := P.coeff_not_eventually_zero b
    rw [Filter.not_eventually] at this
    exact Filter.frequently_atTop.mp this (L₀ + k)
  obtain ⟨n, rfl⟩ : ∃ n, M = k + n := ⟨M - k, by omega⟩
  have htr : ∀ l : List α, l.length = k + n → trace (Kraus.evalWord P.toTensor l) =
      ∑ j, P.coeff (k + n) j * trace (Kraus.evalWord (P.basis j) l) := fun l hl ↦ by
    rw [← hl]
    simpa only [mpv_eq, coeff_eq, List.ofFn_get] using P.mpv_toTensor_eq_sum_coeff l.get
  let Δ : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ :=
    fun j ↦ P.coeff (k + n) j • (∑ s, c s • Kraus.evalWord (P.basis j) (u s) -
      Kraus.evalWord (P.basis j) v)
  have hΔ := block_matrices_eq_zero_of_wordTupleSpanTop_trace P.basis (hSpan n (by omega)) Δ
    (fun w ↦ ?_) b
  · exact sub_eq_zero.mp ((smul_eq_zero.mp hΔ).resolve_left hcoeff)
  have hw : ∑ s, c s * ∑ j, P.coeff (k + n) j *
        trace (Kraus.evalWord (P.basis j) (u s ++ List.ofFn w)) =
      ∑ j, P.coeff (k + n) j * trace (Kraus.evalWord (P.basis j) (v ++ List.ofFn w)) := by
    rw [← htr _ (by simp [hv]), ← h n w]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [htr _ (by simp [hu])]
  simp only [Kraus.evalWord_append] at hw
  simp only [Δ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
    Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Matrix.trace_sum,
    Finset.mul_sum]
  rw [sub_eq_zero, ← hw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

namespace IsBNTExpansion

variable {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}

/-- **Separation of the basis tensors.** Let
`A = ⊕_j ⊕_q μ_{j,q} e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` be a tensor in canonical form, and let
`u_s` and `v` be words of the same length `k` with `Σ_s c_s tr(A^{u_s} A^w) = tr(A^v A^w)` for
every word `w`. Then `Σ_s c_s B_j^{u_s} = B_j^v` for every basis tensor `B_j`. Source:
arXiv:1708.00362v2, `lem:BAAAA_CFequ` (line 1367, proof at lines 1400–1443, the case `k = 1`) and
`eq:BNTexpansion` (line 430). -/
theorem basis_sum_smul_evalWord_eq (hE : IsBNTExpansion P A) {ι : Type*} [Fintype ι] {k : ℕ}
    (c : ι → ℂ) (u : ι → List α) (hu : ∀ s, (u s).length = k) (v : List α) (hv : v.length = k)
    (h : ∀ (n : ℕ) (w : Fin n → α),
      ∑ s, c s * trace (Kraus.evalWord (copySum P A) (u s ++ List.ofFn w)) =
        trace (Kraus.evalWord (copySum P A) (v ++ List.ofFn w)))
    (b : Fin P.basisCount) :
    ∑ s, c s • Kraus.evalWord (P.basis b) (u s) = Kraus.evalWord (P.basis b) v := by
  obtain ⟨B', ζ, hζ, hG, hP, hmpv⟩ := hE.exists_presentation_mpv_eq
  have htr : ∀ l : List α, trace (Kraus.evalWord (copySum P A) l) =
      trace (Kraus.evalWord (mulWeights (P.replaceBasis B') ζ hζ).toTensor l) := fun l ↦ by
    simpa only [mpv_eq, coeff_eq, List.ofFn_get] using hmpv l.length l.get
  simp only [htr] at h
  have hB' := basis_sum_smul_evalWord_eq_of_presentation hP c u hu v hv h b
  obtain ⟨G, hGb⟩ := hG b
  change ∑ s, c s • Kraus.evalWord (B' b) (u s) = Kraus.evalWord (B' b) v at hB'
  simp only [evalWord_gauge G hGb] at hB'
  exact (sum_smul_gauge_eq_gauge_iff G _ _ _).1 hB'

/-- **Proposition `prop:EveryNormCompInv` at the virtual level.** If an operator `O` on the first
`k` sites fixes the matrix product vector of a tensor in canonical form, written in a basis of
normal tensors `B_j`, on the chain of `k + n` sites for every `n`, then
`Σ_{v'} O_{v v'} B_j^{v'} = B_j^v` for every basis tensor `B_j` and every word `v` of length `k`.
Source: arXiv:1708.00362v2, `prop:EveryNormCompInv` (line 1168, proof at lines 2281–2313) and
`eq:BNTexpansion` (line 430). -/
theorem basis_sum_smul_evalWord_eq_of_local_invariant (hE : IsBNTExpansion P A)
    {k : ℕ} (O : Matrix (Fin k → α) (Fin k → α) ℂ)
    (h : ∀ (n : ℕ) (v : Fin k → α) (w : Fin n → α),
      ∑ v', O v v' * mpv (copySum P A) (Fin.append v' w) = mpv (copySum P A) (Fin.append v w))
    (b : Fin P.basisCount) (v : Fin k → α) :
    ∑ v', O v v' • Kraus.evalWord (P.basis b) (List.ofFn v') =
      Kraus.evalWord (P.basis b) (List.ofFn v) :=
  hE.basis_sum_smul_evalWord_eq (O v) List.ofFn (fun _ ↦ List.length_ofFn) _ List.length_ofFn
    (fun n w ↦ by simpa only [mpv_eq, coeff_eq, List.ofFn_fin_append] using h n v w) b

/-- **Proposition `prop:EveryNormCompInv`.** In the setting of
`LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq_of_local_invariant`, `O` on the first `k`
sites fixes the matrix product vector of every basis tensor `B_j`, for every length. Source:
arXiv:1708.00362v2, `prop:EveryNormCompInv` (line 1168) and `eq:BNTexpansion` (line 430). -/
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
