/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.LocalObservables
import LGTLean.Net.LocalSchriefferWolff.LocalTerms

/-!
# States without charge stay without charge for exponentially long times

Let `G = λ N + Σ_i h_i` with local terms `h_i` and a self-adjoint `N` with integer spectrum, for
example the number of heavy particles with the mass `λ`. Let `P` be the projection on the states
with `N = 0`. A term `h_i` can create a pair of particles, so that `N` is not conserved.

`ManyBody.exists_dressing`: **there is a quasi-local unitary `Y` such that in the states `Y* ψ` with
`N ψ = 0` every local observable that vanishes on the states without particles remains small**, up
to times that are exponentially long in `λ / λ₁`, uniformly in the volume. `λ₁` is of the order of
the strength of the terms at one site. The number of particles near a site is such an observable.

The states `Y* ψ` are dressed: they look like `ψ` for local observables up to an error of the order
`λ₁ / λ`. For the states `ψ` themselves the bound of
`ManyBody.CommutatorSolution.exists_local_approx` contains the volume of the light cone in the term
of the order `1 / λ` as well, so it says nothing at long times.

The proof is that of arXiv:1509.05386, lines 785–848; the statement is not in that source.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset NormedSpace LGT LGT.PeriodicAverage

namespace ManyBody

open Potential CommutatorSolution LocalSplitting

variable {V : Type*} {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A}
  [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A}
  {κ₀ κ' μ lam J : ℝ}

/-- **The dressing.** Let `N` be self-adjoint with `exp (2 π i N) = 1`, acting on every region
through an element of the region. Let the terms `h_i` be localized in nonempty connected sets `T_i`
of a graph, with a self-adjoint sum over each set and `Σ_{i : x ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at
every site. Let `0 < μ < κ' < κ₀` and `λ ≥ λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. Then there is a unitary
`Y` with

* `‖Y X Y* - X‖ ≤ (4 π J / λ) |S| ‖X‖` for `X ∈ 𝔄(S)`;
* `Y` commutes with everything that commutes with `N` and with every `h_i`, for example with the
  gauge transformations;
* for every projection `P` that commutes with all operators that commute with `N`, every
  `B ∈ 𝔄(S)` with `B P = 0` that commutes with `N`, and every `t`, with `G = λ N + Σ_i h_i`:

`‖P Y e^{itG} B e^{-itG} Y* P‖ ≤ |S| ‖B‖ (4 π J / λ + 8 J |t| e^{-(ln 2) λ / λ₁} C(v |t|))`,

if the balls of radius `r` around the sites of `S` have at most `b (1 + r)^d` sites. Here
`C(ρ) = coneVolume b μ d ρ` is a polynomial of the degree `d` and `v` is the Lieb–Robinson
velocity for the strength `3 J`. -/
theorem exists_dressing (hN : IsSelfAdjoint N) (hs : star (gather T h) = gather T h)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) {Γ : SimpleGraph V} (hΓ : ∀ i, IsConnectedIn Γ (T i))
    (hμ0 : 0 < μ) (hμ : μ < κ') (hκ : κ' < κ₀) (hJ0 : 0 < J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary A,
      (∀ (S : Finset V), ∀ X ∈ 𝔄.region S,
        ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * J / lam * #S * ‖X‖) ∧
      (∀ g, Commute g N → (∀ i, Commute g (h i)) → Commute g Y) ∧
      ∀ P : A, IsStarProjection P → (∀ X, Commute N X → Commute P X) →
        ∀ {S : Finset V} {b : ℝ} {d : ℕ}, HasBallGrowth Γ S b d →
          ∀ B ∈ 𝔄.region S, Commute N B → B * P = 0 → ∀ t : ℝ,
            ‖P * (Y * flow (lam • N + ∑ i, h i) t B * star Y) * P‖ ≤
              #S * ‖B‖ * (4 * Real.pi * J / lam + 8 * J * |t| *
                Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ'))) *
                  coneVolume b μ d (lrVelocity (3 * J) κ' μ * |t|)) := by
  have hκ' : 0 ≤ κ' := (hμ0.trans hμ).le
  have hE0 : 0 < energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    have := Real.pi_pos
    rw [energyScale]
    positivity
  have hl : 0 < lam := hE0.trans_le hlam
  have h1n : 1 ≤ lam / energyScale J κ₀ κ' := (one_le_div hE0).mpr hlam
  set n := ⌊lam / energyScale J κ₀ κ'⌋₊ with hndef
  have hn : 0 < n := Nat.floor_pos.mpr h1n
  have hlamn : n * energyScale J κ₀ κ' ≤ lam :=
    (le_div_iff₀ hE0).mp (Nat.floor_le (zero_le_one.trans h1n))
  set H := gather T h with hHdef
  have hH : IsLocal 𝔄.closure H := isLocal_gather fun i ↦ 𝔄.region_le_closure _ (hh i)
  have hcl := 𝔄.isClosed_closure
  set C := CommutatorSolution.periodic hN hper hloc hcl with hCdef
  have hC : C.IsStar := isStar_periodic hN hper hloc hcl
  have hHn : localNorm κ₀ H ≤ J := localNorm_gather_le hJ0.le hJ
  have hHf : HasFiniteNorm κ₀ H := .of_finite _ _ _
  have hP : protectionScale H κ₀ κ' ≤ energyScale J κ₀ κ' := energyScale_mono hHn hκ
  have hlam' : n * C.scale H κ₀ κ' ≤ lam :=
    mul_scale_le_of_protectionScale one_pos (by ring) C.toLocalSplitting H hκ
      (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)).trans hlamn) hHf
  obtain ⟨hDn, hVn⟩ := localNorm_parts_le C.toLocalSplitting κ₀ H hHf
  have hD : localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) ≤ J := hDn.trans hHn
  have hV : localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 2 * J := by linarith
  have hD0 := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z))
  have hV0 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z))
  have ht : ∑ i, h i = totalOn univ H := by rw [totalOn_univ, total_gather]
  have hsupp : SupportedOn (IsConnectedIn Γ) H := fun Z hZ ↦ by
    rw [hHdef, gather]
    exact sum_eq_zero fun i hi ↦ absurd ((mem_filter.mp hi).2 ▸ hΓ i) hZ
  have hpi := Real.pi_pos
  refine ⟨C.rotationOn lam H univ n, hC.rotationOn_mem_unitary hs univ n, fun S X hX ↦ ?_,
    fun g hg hgh ↦ ?_, fun P hPp hPN S b d hball B hB hNB hBP t ↦ ?_⟩
  · refine (norm_conj_rotation_sub_le_card hC hcl hH hs hl hκ' hκ hn hlam' hHf
      (𝔄.region_le_closure S hX)).trans ?_
    calc _ ≤ 4 * (Real.pi / 2) / lam * #S * ‖X‖ * (2 * J) := by gcongr
      _ = _ := by ring
  · have h1 : ∀ X, Commute g X → Commute g (average N X) := fun X hX ↦ by
      rw [Commute, SemiconjBy, ← average_mul_left (X := X) hg, ← average_mul_right (X := X) hg,
        hX.eq]
    have h2 : ∀ X, Commute g X → Commute g (primitive N X) := fun X hX ↦ by
      rw [Commute, SemiconjBy, ← primitive_mul_left (X := X) hg,
        ← primitive_mul_right (X := X) hg, hX.eq]
    exact (C.toLocalSplitting.commute_pairPot hcl hH (fun _ X hX ↦ h1 X hX)
      (fun _ X hX ↦ h2 X hX) (fun Z ↦ Commute.sum_right _ _ _ fun i _ ↦ hgh i) lam univ n).1
  · set Y := C.rotationOn lam H univ n with hY
    set E := lam • N + totalOn univ (C.diagPot lam H n) with hE
    have hNflow : ∀ s : ℝ, flow N s B ∈ 𝔄.closure.region S := fun s ↦ by
      rw [flow_of_commute N B s hNB.symm]
      exact 𝔄.region_le_closure S hB
    -- the effective evolution preserves the states without charge
    have hPE : Commute P E := by
      refine ((hPN N (Commute.refl N)).smul_right lam).add_right ?_
      exact hPN _ (C.commute_totalOn_diagPot hcl hH n univ)
    have hzero : P * flow E t B * P = 0 := by
      have h3 : flow E t B * P = 0 := by
        rw [← flow_mul_right _ _ _ hPE, hBP]
        simp [flow]
      rw [mul_assoc, h3, mul_zero]
    have hPn : ‖P‖ ≤ 1 := hPp.norm_le
    have h4 := norm_conj_flow_sub_flow_effective_le (B := B) (N := fun _ ↦ N) (Λ := univ) hC hN hcl
      hH hs hl hκ' hκ hn hlam' hHf (isSlowWeight_distWeight (Γ := Γ) hμ0.le S) hμ hsupp
      (fun _ _ ↦ IsConnectedIn.union) hNflow t
    rw [← ht] at h4
    have h5 : P * (Y * flow (lam • N + ∑ i, h i) t B * star Y) * P =
        P * (Y * flow (lam • N + ∑ i, h i) t B * star Y - flow E t B) * P := by
      rw [mul_sub, sub_mul, hzero, sub_zero]
    rw [h5]
    refine le_trans (le_trans (norm_mul_le _ _) (mul_le_of_le_one_right (norm_nonneg _) hPn))
      (le_trans (le_trans (norm_mul_le _ _) (mul_le_of_le_one_left (norm_nonneg _) hPn))
        (h4.trans ?_))
    -- the sizes
    set M := localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))
      with hM
    have hM3 : M ≤ 3 * J := by linarith
    have hω := isSlowWeight_distWeight (Γ := Γ) hμ0.le S
    have h6 : coneSum univ (distWeight Γ μ S) (lrRate M κ' μ * |t|) ≤
        #S * coneVolume b μ d (lrVelocity (3 * J) κ' μ * |t|) := by
      refine (coneSum_mono hω.nonneg (mul_le_mul_of_nonneg_right (lrRate_mono hM3 hμ)
        (abs_nonneg t))).trans ?_
      exact coneSum_lrRate_le (by positivity) hμ0 hμ hball univ t
    have h7 : ((1 : ℝ) / 2) ^ n ≤ 2 * Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ'))) :=
      half_pow_floor_le _
    have h8 := coneSum_nonneg (Λ := univ) hω.nonneg (lrRate M κ' μ * |t|)
    calc _ ≤ 2 * ‖B‖ * (2 * J) * (2 * (Real.pi / 2) / lam * #S + |t| *
          (2 * Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ')))) *
            (#S * coneVolume b μ d (lrVelocity (3 * J) κ' μ * |t|))) := by gcongr
      _ = _ := by ring

end ManyBody
