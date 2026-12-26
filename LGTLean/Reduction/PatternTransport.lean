/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxSteps
import LGTLean.Reduction.PatternVacua

/-!
# The low states before a transformation

A Hamiltonian `d + T` is transformed to `d + Q` by a unitary operator `U`, for example by the steps
of `LGT.PatternGap.exists_flux_steps`, and for `d + Q` the low states and the gap are known, for
example from `LGT.PatternGap.exists_isGappedGroundSpaceOn`. This file returns to `d + T`.

* `LGT.FluxTail.IsGappedGroundSpaceOn.of_diagonal_add`: a bounded diagonal operator and a constant
  may be moved between the diagonal part and the interaction.
* `LGT.FluxTail.IsGappedGroundSpaceOn.of_isEquivalent`: **the vectors `U* Ψ_j` are the low states of
  `d + T`, with the same energies and the same gap.**
* `LGT.PatternGap.IsQuasiLocal.tsum_labelEnergy_le`: **the energy inside `X₀` in the state `U* φ`**
  is at most `N ε + r e^{c |X₀|} (q ε / c' + J)` if every `h_b` is at most `ε` in `φ`, where `U` is
  quasi-local with the size `r`, `N` is the number of the `b` with `I_b ⊆ X₀`, and at most `q |X|`
  of the `I_b` are contained in a set `X`.

The bound of the second kind is local: it contains neither the total energy nor the number of sites.
With `J` the energy of a flux and `r` of the order of the coupling it says that every link has a
small electric energy.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.UniformTrotter Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

namespace IsGappedGroundSpaceOn

variable {X ι : Type*} {d d₂ : X → ℝ} {T Q V U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {E₀ E' δ Δ : ℝ}

/-- **A diagonal operator and a constant are moved** between the diagonal part of the Hamiltonian
and the interaction: `d + Q = d₂ + V + E'`. -/
theorem of_diagonal_add (h : IsGappedGroundSpaceOn K d₂ V Ψ E E₀ δ Δ)
    (hQ : ∀ (ψ : ℓ²(X, ℂ)) (x : X), Q ψ x = (d₂ x + E' - d x : ℝ) * ψ x + V ψ x) :
    IsGappedGroundSpaceOn K d Q Ψ (fun i ↦ E i + E') (E₀ + E') δ Δ where
  mem := h.mem
  orthonormal := h.orthonormal
  eigen i x := by
    have h1 := h.eigen i x
    rw [hQ]
    push_cast
    linear_combination h1
  le_energy i := by linarith [h.le_energy i]
  energy_le i := by linarith [h.energy_le i]
  gap y hy hfin h0 := by
    have h1 := h.gap y hy hfin h0
    obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    obtain ⟨η₂, hη₂⟩ := exists_diag_of_finite (d := d₂) hfin
    have h2 : η + Q y = η₂ + V y + (E' : ℂ) • y := lp.ext (funext fun x ↦ by
      change η x + Q y x = η₂ x + V y x + E' * y x
      rw [hη, hη₂, hQ]
      push_cast
      ring)
    have h3 := congrArg (fun z ↦ (⟪y, z⟫_ℂ).re) h2
    simp only [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul] at h3
    have h4 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [h4] at h3
    rw [tsum_diag_eq_inner hη₂] at h1
    rw [tsum_diag_eq_inner hη, h3]
    linarith

/-- **The low states of a transformed Hamiltonian.** Let the unitary operator `U` transform `d + T`
to `d + Q`, let `U` and `U*` preserve `K`, and let the restrictions to finite sets that exhaust the
configurations preserve `K`. If `d + Q` has the low states `Ψ_j` and the gap `Δ` on `K`, then
`d + T` has the low states `U* Ψ_j` with the same energies and the gap `Δ` on `K`. -/
theorem of_isEquivalent [Finite ι] (h : IsGappedGroundSpaceOn K d Q Ψ E E₀ δ Δ)
    (hU : IsEquivalent d U T Q) (hUK : ∀ ψ ∈ K, U ψ ∈ K) (hUK' : ∀ ψ ∈ K, star U ψ ∈ K)
    {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
    (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) :
    IsGappedGroundSpaceOn K d T (fun i ↦ star U (Ψ i)) E E₀ δ Δ := by
  have hadj : ∀ ψ φ, ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ := fun ψ φ ↦
    ContinuousLinearMap.adjoint_inner_left U φ ψ
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).2
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).1
  have hUin : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by rw [← hadj, hU2]
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hUin]
  refine ⟨fun i ↦ hUK' _ (h.mem i), ?_, fun i x ↦ ?_, h.le_energy, h.energy_le,
    fun y hy hfin h0 ↦ ?_⟩
  · refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [← hUnorm, hU1]; exact h.orthonormal.1 i
    · change ⟪star U (Ψ i), star U (Ψ j)⟫_ℂ = 0
      rw [hadj, hU1]; exact h.orthonormal.2 hij
  · have h1 := hU.star_apply (χ := Ψ i) (ξ := (E i : ℂ) • Ψ i - Q (Ψ i)) (fun x ↦ by
      have h2 := h.eigen i x
      change (E i : ℂ) * Ψ i x - Q (Ψ i) x = _
      linear_combination -h2) x
    rw [sub_add_cancel, map_smul] at h1
    exact h1
  · obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    have h1 : ∀ x, (U (η + T y)) x = d x * (U y) x + Q (U y) x := fun x ↦ by
      rw [map_add]; exact hU.isConjugate y η hη x
    have h2 := h.gap_of_forall_eq hB hmono hex hBK h1 (hUK y hy) fun j ↦ by
      rw [← hadj]; exact h0 j
    rw [hUin, hUnorm, inner_add_right, Complex.add_re, ← tsum_diag_eq_inner hη] at h2
    exact h2

end IsGappedGroundSpaceOn

end FluxTail

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}

/-- **A local observable before the transformation.** Let `U` be unitary and quasi-local, and let
every `h_b` be at most `ε` in the state `φ`. For a self-adjoint `A ∈ 𝒞_{X₀}` with the bound `α`
relative to the energy the mean values in `U* φ` and in `φ` differ by at most
`r α e^{c |X₀|} (q ε / c' + J) ‖φ‖²`. -/
theorem IsQuasiLocal.abs_inner_sub_le {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c c' r : ℝ}
    (hQ : IsQuasiLocal h I J 𝒞 c c' r U) (hJ : 0 < J) (hpos : ∀ b x, 0 ≤ h b x) (hc' : 0 < c')
    {q : ℝ} (hq : ∀ X : Finset 𝔼, ((Finset.univ.filter fun b ↦ I b ⊆ X).card : ℝ) ≤ q * X.card)
    {X₀ : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {α : ℝ} (hX₀ : X₀.Nonempty)
    (hA : A ∈ 𝒞 X₀) (hAs : IsSelfAdjoint A) (hα : 0 ≤ α) (hAα : HasEnergyColumn h I J X₀ A α)
    {φ : ConfigL2 𝔼 κ} {ε : ℝ} (hε : 0 ≤ ε) (hφ : ∀ b, Summable fun x ↦ h b x * ‖φ x‖ ^ 2)
    (hφε : ∀ b, ∑' x, h b x * ‖φ x‖ ^ 2 ≤ ε * ‖φ‖ ^ 2) :
    |(⟪star U φ, A (star U φ)⟫_ℂ).re - (⟪φ, A φ⟫_ℂ).re| ≤
      r * α * Real.exp (c * X₀.card) * (q * ε / c' + J) * ‖φ‖ ^ 2 := by
  classical
  obtain ⟨e₀, he₀⟩ := hX₀
  have hq0 : 0 ≤ q := by
    have h1 := hq {e₀}
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h1
    exact (Nat.cast_nonneg _).trans h1
  obtain ⟨W', w', hW', hWs', hWX', hWw', hUW⟩ := hQ.single X₀ hα hA hAs hAα
  -- the energy inside a set
  have hE : ∀ X, HasSum (fun x ↦ labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2)
      (∑ b with I b ⊆ X, ∑' x, h b x * ‖φ x‖ ^ 2) := fun X ↦ by
    refine (hasSum_sum fun b _ ↦ (hφ b).hasSum).congr_fun fun x ↦ ?_
    rw [labelEnergy_energyLabel hpos, ← Finset.sum_filter, Finset.sum_mul]
  have hEle : ∀ X, ∑' x, labelEnergy (energyLabel h I X x) * ‖φ x‖ ^ 2 ≤
      q * X.card * ε * ‖φ‖ ^ 2 := fun X ↦ by
    rw [(hE X).tsum_eq]
    refine (Finset.sum_le_card_nsmul _ _ _ fun b _ ↦ hφε b).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq X) (by positivity)
  have h4 : ∀ X, |(⟪φ, W' X φ⟫_ℂ).re| ≤ if e₀ ∈ X then
      Real.exp (c' * X.card) * w' X * ((q * ε / c' + J) * ‖φ‖ ^ 2) else 0 := fun X ↦ by
    split_ifs with hX
    · have h5 := abs_inner_le_energy_add hJ (hWs' X) (hW'.nonneg X) (hW'.column X) (hE X).summable
      refine h5.trans ?_
      have h6 : (X.card : ℝ) ≤ Real.exp (c' * X.card) / c' := by
        rw [le_div_iff₀ hc']
        linarith [Real.add_one_le_exp (c' * X.card)]
      have h7 : 1 ≤ Real.exp (c' * X.card) := Real.one_le_exp (by positivity)
      have h8 : q * X.card * ε + J ≤ Real.exp (c' * X.card) * (q * ε / c' + J) := by
        calc q * X.card * ε + J = X.card * (q * ε) + 1 * J := by ring
          _ ≤ Real.exp (c' * X.card) / c' * (q * ε) + Real.exp (c' * X.card) * J := by gcongr
          _ = _ := by ring
      calc _ ≤ w' X * ((q * X.card * ε + J) * ‖φ‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (hW'.nonneg X)
            linarith [hEle X]
        _ ≤ w' X * (Real.exp (c' * X.card) * (q * ε / c' + J) * ‖φ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) (hW'.nonneg X)
        _ = _ := by ring
    · rw [hWX' X fun h0 ↦ hX (h0 he₀)]
      simp
  have h1 : ⟪star U φ, A (star U φ)⟫_ℂ = ⟪φ, A φ⟫_ℂ + ∑ X, ⟪φ, W' X φ⟫_ℂ := by
    have h2 : ⟪star U φ, A (star U φ)⟫_ℂ = ⟪φ, (U * A * star U) φ⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left U _ φ
    rw [h2, hUW, _root_.add_apply, inner_add_right, _root_.sum_apply, inner_sum]
  rw [h1, Complex.add_re, add_sub_cancel_left, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun X _ ↦ h4 X).trans ?_)
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (hWw' e₀) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The energy inside `X₀` before the transformation.** Let `U` be unitary and quasi-local with
the size `r`, and let every `h_b` be at most `ε` in the state `φ`. If `1 ∈ 𝒞_{X₀}`, the energy of
the `h_b` inside `X₀` in the state `U* φ` is at most
`(N ε + r e^{c |X₀|} (q ε / c' + J)) ‖φ‖²`, where `N` is their number. -/
theorem IsQuasiLocal.tsum_labelEnergy_le {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c c' r : ℝ}
    (hQ : IsQuasiLocal h I J 𝒞 c c' r U) (hJ : 0 < J) (hpos : ∀ b x, 0 ≤ h b x) (hc' : 0 < c')
    (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g : (B → ℝ) → ℂ),
      (∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) → D * A ∈ 𝒞 X)
    {q : ℝ} (hq : ∀ X : Finset 𝔼, ((Finset.univ.filter fun b ↦ I b ⊆ X).card : ℝ) ≤ q * X.card)
    {X₀ : Finset 𝔼} (hX₀ : X₀.Nonempty) (h1𝒞 : 1 ∈ 𝒞 X₀)
    {φ : ConfigL2 𝔼 κ} {ε : ℝ} (hε : 0 ≤ ε) (hφ : ∀ b, Summable fun x ↦ h b x * ‖φ x‖ ^ 2)
    (hφε : ∀ b, ∑' x, h b x * ‖φ x‖ ^ 2 ≤ ε * ‖φ‖ ^ 2) :
    Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖star U φ x‖ ^ 2) ∧
    ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖star U φ x‖ ^ 2 ≤
      ((Finset.univ.filter fun b ↦ I b ⊆ X₀).card * ε +
        r * Real.exp (c * X₀.card) * (q * ε / c' + J)) * ‖φ‖ ^ 2 := by
  classical
  have h1 := PatternGap.tsum_labelEnergy_le (h := h) (I := I) (X₀ := X₀) (ψ := star U φ)
    (R := ((Finset.univ.filter fun b ↦ I b ⊆ X₀).card * ε +
      r * Real.exp (c * X₀.card) * (q * ε / c' + J)) * ‖φ‖ ^ 2) fun M hM ↦ by
    have h2 := hQ.abs_inner_sub_le hJ hpos hc' hq hX₀ (by
      have h3 := h𝒞 X₀ 1 h1𝒞 (cutEnergy h I X₀ M hM)
        (fun l ↦ ((min (labelEnergy l) M : ℝ) : ℂ)) fun ψ x ↦ cutEnergy_apply hM ψ x
      rwa [mul_one] at h3) (isSelfAdjoint_cutEnergy hM) zero_le_one
        (hasEnergyColumn_cutEnergy hM) hε hφ hφε
    have h4 : (⟪φ, cutEnergy h I X₀ M hM φ⟫_ℂ).re ≤
        (Finset.univ.filter fun b ↦ I b ⊆ X₀).card * ε * ‖φ‖ ^ 2 := by
      have h5 : HasSum (fun x ↦ min (labelEnergy (energyLabel h I X₀ x)) M * ‖φ x‖ ^ 2)
          (⟪φ, cutEnergy h I X₀ M hM φ⟫_ℂ).re := by
        refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) φ _)).congr_fun fun x ↦ ?_
        rw [cutEnergy_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h6 : HasSum (fun x ↦ labelEnergy (energyLabel h I X₀ x) * ‖φ x‖ ^ 2)
          (∑ b with I b ⊆ X₀, ∑' x, h b x * ‖φ x‖ ^ 2) := by
        refine (hasSum_sum fun b _ ↦ (hφ b).hasSum).congr_fun fun x ↦ ?_
        rw [labelEnergy_energyLabel hpos, ← Finset.sum_filter, Finset.sum_mul]
      refine (hasSum_le (fun x ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        h5 h6).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ ↦ hφε b).trans (le_of_eq ?_))
      rw [nsmul_eq_mul, mul_assoc]
    have h7 := (abs_le.1 h2).2
    rw [mul_one] at h7
    linarith
  simpa only [labelEnergy_energyLabel hpos] using h1

end PatternGap

end LGT

end
