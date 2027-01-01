/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.Band.Amplification
import LGTLean.Net.Band.BandCommutator
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# An exponential test for local indistinguishability

Consider two regions `X ⊆ Y`. Suppose the dynamics in `Y` approximates
the dynamics of observables on `X` to accuracy `ε` up to time `T`.
In a low band of width `δ` with the rest of the spectrum at least
`Δ` above its lower edge, one has

`D(X)² (1 - D(Y)) ≤ (ε + 2 T δ + 3 exp(-T Δ / 2))²`.

Here `D` is half the largest difference of the means of a Hermitian
contraction in two normalized states in the band. The estimate has no
dependence on the rank of the band. In particular any bound on `D(Y)`
strictly below one gives exponential accuracy on `X` when the right
side is exponentially small.

The proof uses the Gaussian average of Hastings, arXiv:cond-mat/0508554,
Appendix B, (B1)–(B2), as implemented by QICLean. The implication for
distinguishability is a consequence of the readout estimate.
This file can move to QICLean with the interface `IsGappedVacua`.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.IsGappedVacua

variable {n J : Type*} [Fintype n] [DecidableEq n] [Nonempty J]
  {H K : Matrix n n ℂ} {v : J → EuclideanSpace ℂ n} {E δ Δ : ℝ}

local notation "W" => Submodule.span ℂ (Set.range v)

/-- **Local representative of a compression.** The approximating Hamiltonian
`K` need only give the correct dynamics of `A` for a finite time. There is
no gap assumption on `K`. -/
theorem norm_filter_sub_compression_le
    (h : IsGappedVacua H v E δ Δ) (hδ : 0 ≤ δ) (hsep : δ < Δ)
    (hK : K.IsHermitian) {A : Matrix n n ℂ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (hprop : ∀ t : ℝ, |t| ≤ T →
      ‖heisenbergEvolution H t A - heisenbergEvolution K t A‖ ≤ ε)
    {x : EuclideanSpace ℂ n} (hx : x ∈ W) :
    ‖toEuclideanLin (gaussianFilteredTerm (T * Δ) Δ K A) x -
      (W).starProjection (toEuclideanLin A x)‖ ≤
      (ε + ‖A‖ * (2 * T * δ + 3 * Real.exp (-(T * Δ) / 2))) * ‖x‖ := by
  obtain ⟨M, hM, hgap, hP, hnorm, _⟩ := h.exists_flat hδ hsep
  have hΔ := hδ.trans_lt hsep
  have hq := mul_pos hT hΔ
  let F (D : Matrix n n ℂ) := gaussianFilteredTerm (T * Δ) Δ D A
  have hdiff : ‖F K - F M‖ ≤ ε + 2 * ‖A‖ * δ * T + 2 * ‖A‖ * Real.exp (-(T * Δ) / 2) := by
    have hr : -(T * Δ) ^ 2 / (2 * (T * Δ)) = -(T * Δ) / 2 := by field_simp
    rw [norm_sub_rev, ← hr]
    refine norm_gaussianFilteredTerm_sub_le hq.le hM hK A hT.le (by positivity) ?_
    intro t ht
    have ht' := abs_le.mpr ht
    change ‖heisenbergEvolution M t A - heisenbergEvolution K t A‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (heisenbergEvolution H t A) _).trans ?_
    rw [add_comm]
    refine add_le_add (hprop t ht') ((norm_heisenberg_sub_le h.isHermitian hM A t).trans ?_)
    gcongr
  have hmem : x ∈ groundSpace M E := by rwa [hP]
  have hres := norm_sub_starProjection_gaussianFilteredTerm_le hq.le hΔ hM
    ((isGapped_iff_eigenvalues hM).mp hgap).2 A hmem
  have heq : (groundSpace M E).starProjection (toEuclideanLin (F M) x) =
      (groundSpace M E).starProjection (toEuclideanLin A x) := by
    have hc := groundCompression_gaussianFilteredTerm (ΔE := Δ) hq.le hM E A
    have he := DFunLike.congr_fun hc x
    simp only [groundCompression, mul_apply_eq_comp,
      Submodule.starProjection_eq_self_iff.mpr hmem] at he
    exact he
  rw [← hP, ← heq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin (F M) x) _).trans ?_
  have hact := Matrix.norm_toEuclideanLin_apply_le (F K - F M) x
  rw [map_sub, LinearMap.sub_apply] at hact
  refine (add_le_add (hact.trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)))
    hres).trans_eq ?_
  ring

section Sites

variable {V : Type*} [Fintype V] [DecidableEq V]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
  {H K : Matrix (Config σ) (Config σ) ℂ} {v : J → EuclideanSpace ℂ (Config σ)}
  {X Y : Finset V}

local notation "𝓦" => Submodule.span ℂ (Set.range v)

/-- **From coarse to precise local indistinguishability.** If the
distinguishability on `Y` is at most `η < 1`, use the dynamics on `Y`
to bound it on `X`. Only normalized Hermitian observables are needed
in either test. -/
theorem distinguishability_le (h : IsGappedVacua H v E δ Δ)
    (hδ : 0 ≤ δ) (hsep : δ < Δ) (hXY : X ⊆ Y)
    (hK : K.IsHermitian) (hKY : K ∈ supportedOperators σ Y)
    {T ε η : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hη : η < 1)
    (hprop : ∀ A ∈ supportedOperators σ X, A.IsHermitian → ‖A‖ ≤ 1 →
      ∀ t : ℝ, |t| ≤ T → ‖heisenbergEvolution H t A - heisenbergEvolution K t A‖ ≤ ε)
    (hY : HasDistinguishabilityLE (𝓦) (supportedOperators σ Y) η) :
    HasDistinguishabilityLE (𝓦) (supportedOperators σ X)
      ((ε + 2 * T * δ + 3 * Real.exp (-(T * Δ) / 2)) / Real.sqrt (1 - η)) := by
  intro A hAX hA hAn x hx hx₁ y hy hy₁
  let d := ((⟪x, toEuclideanLin A x⟫_ℂ).re - (⟪y, toEuclideanLin A y⟫_ℂ).re) / 2
  let e := ε + 2 * T * δ + 3 * Real.exp (-(T * Δ) / 2)
  have he : 0 ≤ e := by unfold e; positivity
  have hp : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.mpr (sub_pos.mpr hη)
  suffices d ≤ e / Real.sqrt (1 - η) by unfold d e at this; linarith
  rcases le_total d 0 with hd | hd
  · exact hd.trans (by positivity)
  have hres (z) (hz : z ∈ 𝓦) (hz₁ : ‖z‖ = 1) :
      ‖toEuclideanLin (gaussianFilteredTerm (T * Δ) Δ K A) z -
        (𝓦).starProjection (toEuclideanLin A z)‖ ≤ e := by
    refine (h.norm_filter_sub_compression_le hδ hsep hK hT hε (hprop A hAX hA hAn) hz).trans ?_
    rw [hz₁, mul_one]
    dsimp only [e]
    rw [add_assoc ε]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hAn)
  have hbound := hY.tradeoff hη.le hA (isHermitian_gaussianFilteredTerm _ _ hK hA)
    (gaussianFilteredTerm_mem_supportedOperators _ _ hKY (supportedOperators_mono hXY hAX))
    hres hx hx₁ hy hy₁ hd (by unfold d; linarith)
  rw [le_div_iff₀ hp]
  exact (pow_le_pow_iff_left₀ (by positivity) he two_ne_zero).mp (by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη.le)]
    exact hbound)

end Sites

end LGT.IsGappedVacua
