/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratedNet
import LGTLean.Net.InterlacedDrive
import LGTLean.Net.LocalSchriefferWolff.CenteredDrive
import LGTLean.Net.LocalSchriefferWolff.SeveralCharges

/-!
# Exponentially long protection by interlaced symmetry transformations

Let a digital simulation repeat a step `𝒰`, the evolution over the time `τ` of a local Hamiltonian
`H = Σ_Z H_Z`, and let a fixed unitary `R` act after every step. The circuit is `(R 𝒰)^k`. An
operator `K` in a region `S₀` that commutes with `R` is conserved for a time that is exponentially
long in `1 / τ`, although `H` need not commute with it.

**Any symmetry of finite order** (`ManyBody.norm_iterate_step_sub_le`). Let `β` be an endomorphism
of the algebra that preserves the local algebras, with `β^M(H_Z) = H_Z` and `β(K) = K`; for the
circuit, `β(X) = R* X R`. Let every `β`-invariant operator on a region with at most `R₀` sites that
meets `S₀` commute with `K`; only the regions of a class with the supports of `H` that is closed
under unions of regions that meet are needed. With `ν = 2 π / (M τ)` and
`λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')`, for `n ≥ 1`, `n λ₁ ≤ ν` and `n ln 2 ≤ κ' (R₀ + 1)`, the
step `Φ(X) = 𝒰* β(X) 𝒰` satisfies
```
‖Φ^k(K) - K‖ ≤ 2 ‖K‖ ((λ₁ / ν) e^{(κ₀ - κ') |S₀|} + 5 k τ |S₀| 2^{-n} ‖H‖_{κ₀})
```
for every number `k` of steps, in the operator norm and independent of the finite system. The steps
are the evolution of a drive of period `M τ` (`ManyBody.iterate_step_eq`) with a symmetry that acts
on time, and its effective Hamiltonian is `β`-invariant to every order.

The step may be the evolution of `H` itself, of a drive of period `τ`, or a product formula: for
`𝒰 = e^{-iτH_{m-1}} ⋯ e^{-iτH_0}` the bound holds with the potential of the piecewise constant
drive, whose norm is at most that of `Z ↦ m sup_j ‖H_{j,Z}‖`
(`ManyBody.exists_isEvolution_stagesPot`, `ManyBody.norm_stagesPot_le`). The error of the product
formula does not enter: the bound is on the conservation of `K`, not on the distance from the
evolution of `H`.

**Commuting charges** (`ManyBody.norm_conj_rotation_pow_sub_le`). Let `G_v` be commuting
self-adjoint operators at the sites, with integer spectra, and `R = e^{-(2πi / M) Σ_v a_v G_v}` with
integers `a_v`, a transformation at all sites in one step. The condition of non-resonance is: for
the regions `Z` with at most `R₀` sites, `Σ_{u ∈ Z} a_u (g_u - g'_u)` is a multiple of `M` for two
sets of values of the charges only if `g_v = g'_v` (`LGT.SeparatesMod`). It is a condition on the
products of the terms of `H` up to the order `n`, since these are supported on such regions; for the
bounds of the first order in `τ` the single terms are enough
(`LGTLean.Net.ProductFormula.LocalInterlacing`). The time of protection, for a fixed `R₀`, is of the
order `e^{κ' R₀} / ‖H‖`.

**Comparison with an energy penalty.** The bound is that of the energy penalty `λ Σ_v a_v G_v` with
`λ = ν = 2 π / (M τ)` (`LGT.IsGaussFamily.linear_protection`), with the same constants. This is the
penalty whose evolution over one step is the rotation `R`. What the rotations add is a condition on
the angles: they need to separate the charges modulo `M` instead of in the integers.

**Restriction.** One transformation is repeated. If the transformations run through a group that is
not cyclic, the drive need not satisfy `K(t + τ) = β(K(t))` for an endomorphism `β`, and the
argument gives nothing beyond the average of first order; the bound of
`LGTLean.Net.ProductFormula.LocalGroupProtection` for such sequences is linear in time, and
`LGTLean.Net.ProductFormula.AlternatingSchedule` has a schedule through `ℤ₂ × ℤ₂` for which nothing
better is true. For a nonabelian finite group at every site the theorem applies to the projections
on the invariant vectors of the sites, which commute with each other; the repeated unitary is then
an element of the group algebra and not of the group.

**Generality.** Any C*-algebra with a net of closed local algebras over any set of sites, and a
finite system `Λ` in it; bounded terms with a finite norm `‖H‖_{κ₀}`, `κ₀ > 0`.

This file mentions no gauge theory and belongs in QICLean.

Source: Else, Bauer and Nayak, arXiv:1607.05277 (`prethermal.tex`), `mainthm`, lines 235–275, for
the evolution over one period of a drive whose dominant part generates a transformation `X` with
`X^M = 1`: a rotated evolution of the form `X e^{-iDT}` with `[D, X] = 0` up to exponentially small
terms. The conservation of a local operator, the condition on the charges and the constants are not
in the source. One transformation repeated is the "uniform" choice `φ_{k,i} = k φ_{1,i}` of the
angles in Tran, Su, Carney and Taylor, arXiv:2006.16248 (`main-arxiv.tex`), line 844, where a
numerical simulation finds a bounded leakage out of the physical subspace, lines 848–849.

## Main results

* `ManyBody.norm_iterate_step_sub_le` — one symmetry of finite order, any step.
* `ManyBody.exists_isEvolution_stagesPot` — products of exponentials as steps.
* `ManyBody.norm_conj_rotation_pow_sub_le` — commuting charges, `(R 𝒰)^k`.
-/

open Finset NormedSpace MeasureTheory

namespace ManyBody

open Potential PeriodicFunction LocalSplitting

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}

/-- **Conservation by a symmetry that acts on time, in terms of the norm of the drive.** This is
`ManyBody.PeriodicDrive.norm_conj_sub_le_of_twisted` with `‖D‖ ≤ ‖H‖` and `‖V‖ ≤ 2 ‖H‖`: for
`n ≥ 1`, `n λ₁ ≤ ν = 2 π / T`, `λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')`, and `n ln 2 ≤ κ' (R + 1)`,
`‖U(t)* K U(t) - K‖ ≤ 2 ‖K‖ ((λ₁ / ν) e^{(κ₀ - κ') |S₀|} + 5 |t| |S₀| 2^{-n} ‖H‖_{κ₀})`. -/
theorem PeriodicDrive.norm_conj_sub_le_protectionScale {T : ℝ} (hT : 0 < T)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {H : Finset V → PeriodicFunction T A} {κ₀ κ' : ℝ}
    (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hHf : HasFiniteNorm κ₀ H) (hH : ∀ Z (t : ℝ), H Z t ∈ 𝔄.region Z)
    (hHs : ∀ Z (t : ℝ), IsSelfAdjoint (H Z t)) {τ : ℝ} {β : A →⋆ₐ[ℂ] A}
    (hβ : ∀ Z (t : ℝ), H Z (t + τ) = β (H Z t)) {n R : ℕ} (hn : 0 < n)
    (hR : n * Real.log 2 ≤ κ' * (R + 1)) (hν : n * protectionScale H κ₀ κ' ≤ 2 * Real.pi / T)
    {P : Finset V → Prop} (hP : SupportedOn P H)
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {Λ S₀ : Finset V}
    (hS : S₀.Nonempty) (hSΛ : S₀ ⊆ Λ) {K : A} (hK : K ∈ 𝔄.region S₀)
    (hsep : ∀ Z ⊆ Λ, P Z → ¬Disjoint Z S₀ → #Z ≤ R → ∀ X ∈ 𝔄.region Z, β X = X → Commute X K)
    {U : ℝ → A} (hU : IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) U) (t : ℝ) :
    ‖star (U t) * K * U t - K‖ ≤ 2 * ‖K‖ * (protectionScale H κ₀ κ' / (2 * Real.pi / T) *
        Real.exp ((κ₀ - κ') * #S₀) + 5 * |t| * #S₀ * (1 / 2) ^ n * localNorm κ₀ H) := by
  have hν0 : 0 < 2 * Real.pi / T := by positivity
  have h3 := mul_scale_le_protectionScale one_pos (by ring)
    (PeriodicDrive.centeredSplitting 𝔄 hT hcl) H h hHf
  obtain ⟨h4, h5⟩ := localNorm_parts_le (PeriodicDrive.centeredSplitting 𝔄 hT hcl) κ₀ H hHf
  have h6 : localNorm κ₀ (PeriodicDrive.meanPot H) ≤ localNorm κ₀ H := by
    rw [← PeriodicDrive.localNorm_const (T := T)]
    exact h4
  have h7 : localNorm κ₀ (PeriodicDrive.oscillatingPot H) ≤ 2 * localNorm κ₀ H := h5
  rw [one_mul, PeriodicDrive.centeredSplitting_scale] at h3
  have h8 : PeriodicDrive.scale H κ₀ κ' ≤ 2 * protectionScale H κ₀ κ' := by linarith
  have h9 : n * PeriodicDrive.scale H κ₀ κ' ≤ 2 * (2 * Real.pi / T) := by
    calc _ ≤ n * (2 * protectionScale H κ₀ κ') := by gcongr
      _ = 2 * (n * protectionScale H κ₀ κ') := by ring
      _ ≤ _ := by gcongr
  refine (PeriodicDrive.norm_conj_sub_le_of_twisted hT hcl hκ' h hn h9 hHf hH hHs hβ hP hPu hS hSΛ
    hK hsep hU t).trans ?_
  have h10 := exp_neg_le_half_pow hR
  have h11 := localNorm_nonneg κ₀ H
  have h12 := localNorm_nonneg κ₀ (PeriodicDrive.meanPot H)
  have h13 := localNorm_nonneg κ₀ (PeriodicDrive.oscillatingPot H)
  calc _ ≤ 2 * protectionScale H κ₀ κ' / (2 * Real.pi / T) *
          Real.exp ((κ₀ - κ') * #S₀) * ‖K‖ +
        2 * |t| * #S₀ * ‖K‖ * ((1 / 2) ^ n * (2 * localNorm κ₀ H) +
          (1 / 2) ^ n * (localNorm κ₀ H + 2 * localNorm κ₀ H)) := by
        gcongr
    _ = _ := by ring

/-- Two potentials, possibly of different algebras: if the terms of `Ψ` are bounded by those of `Φ`,
the norm of `Ψ` is at most that of `Φ`. -/
theorem finite_and_localNorm_le {B B' : Type*} [NormedRing B] [NormedRing B']
    {Φ : Finset V → B} {Ψ : Finset V → B'} {κ : ℝ} (hΦ : HasFiniteNorm κ Φ)
    (h : ∀ Z, ‖Ψ Z‖ ≤ ‖Φ Z‖) : HasFiniteNorm κ Ψ ∧ localNorm κ Ψ ≤ localNorm κ Φ := by
  have h1 := hΦ.normLE
  have h2 : NormLE κ Ψ (localNorm κ Φ) := fun x Λ ↦ (sum_le_sum fun Z _ ↦ by
    simp only [Pi.one_apply, one_mul]
    gcongr
    exact h Z).trans (h1 x Λ)
  exact ⟨h2.hasFiniteNorm, h2.localNorm_le (localNorm_nonneg _ _)⟩

private theorem norm_bounds_interlaced {τ : ℝ} (hτ : 0 < τ) (M : ℕ) (β : A →⋆ₐ[ℂ] A)
    {H : Finset V → PeriodicFunction τ A} {κ : ℝ} (hH : HasFiniteNorm κ H) :
    HasFiniteNorm κ (fun Z ↦ interlaced hτ M β (H Z)) ∧
      localNorm κ (fun Z ↦ interlaced hτ M β (H Z)) ≤ localNorm κ H :=
  finite_and_localNorm_le hH fun Z ↦ norm_interlaced_le hτ M β (H Z)

section Step

variable {τ : ℝ} (hτ : 0 < τ) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
  {H : Finset V → PeriodicFunction τ A} {κ₀ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ₀)
  (hHf : HasFiniteNorm κ₀ H) (hH : ∀ Z (t : ℝ), H Z t ∈ 𝔄.region Z)
  (hHs : ∀ Z (t : ℝ), IsSelfAdjoint (H Z t))
  {M : ℕ} (hM : 0 < M) {β : A →⋆ₐ[ℂ] A} (hβ : ∀ Z, ∀ X ∈ 𝔄.region Z, β X ∈ 𝔄.region Z)
  (hper : ∀ Z (t : ℝ), (β ^ M) (H Z t) = H Z t)
  {n R : ℕ} (hn : 0 < n) (hR : n * Real.log 2 ≤ κ' * (R + 1))
  {P : Finset V → Prop} (hP : SupportedOn P H)
  (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂))
  {Λ S₀ : Finset V} (hS : S₀.Nonempty) (hSΛ : S₀ ⊆ Λ) {K : A} (hK : K ∈ 𝔄.region S₀)
  (hKβ : β K = K)
  (hsep : ∀ Z ⊆ Λ, P Z → ¬Disjoint Z S₀ → #Z ≤ R → ∀ X ∈ 𝔄.region Z, β X = X → Commute X K)
include hτ hcl hκ' h hHf hH hHs hM hβ hper hn hR hP hPu hS hSΛ hK hKβ hsep

/-- **Exponentially long conservation under steps interlaced with one symmetry transformation.** Let
`U` be the evolution in the finite region `Λ` of a local self-adjoint Hamiltonian `H(t)`, constant
or of period `τ`, and let `β` be an endomorphism that preserves the local algebras, with
`β^M(H_Z(t)) = H_Z(t)`. Let `K ∈ 𝔄(S₀)`, `β(K) = K`, commute with every `β`-invariant operator on
the regions `Z ⊆ Λ` of the class `P` with at most `R` sites that meet `S₀`. For `n ≥ 1`,
`n λ₁ ≤ ν = 2 π / (M τ)` and `n ln 2 ≤ κ' (R + 1)`, the step `Φ(X) = U(τ)* β(X) U(τ)` satisfies
`‖Φ^k(K) - K‖ ≤ 2 ‖K‖ ((λ₁ / ν) e^{(κ₀ - κ') |S₀|} + 5 k τ |S₀| 2^{-n} ‖H‖_{κ₀})` for all `k`,
where `λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')`. -/
theorem norm_iterate_step_sub_le (hν : n * protectionScale H κ₀ κ' ≤ 2 * Real.pi / (M * τ))
    {U : ℝ → A} (hU : IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) U) (k : ℕ) :
    ‖(fun X ↦ star (U τ) * β X * U τ)^[k] K - K‖ ≤
      2 * ‖K‖ * (protectionScale H κ₀ κ' / (2 * Real.pi / (M * τ)) *
          Real.exp ((κ₀ - κ') * #S₀) +
        5 * (k * τ) * #S₀ * (1 / 2) ^ n * localNorm κ₀ H) := by
  have hT : 0 < M * τ := by positivity
  have hν0 : 0 < 2 * Real.pi / (M * τ) := by positivity
  set Q : Finset V → PeriodicFunction (M * τ) A := fun Z ↦ interlaced hτ M β (H Z) with hQ
  have hQn : ∀ Z, ‖Q Z‖ ≤ ‖H Z‖ := fun Z ↦ norm_interlaced_le hτ M β (H Z)
  obtain ⟨hQf, hQl⟩ := norm_bounds_interlaced hτ M β hHf
  have hQm : ∀ Z (t : ℝ), Q Z t ∈ 𝔄.region Z := fun Z ↦
    interlaced_mem hτ M β (H Z) (S := 𝔄.region Z) (hβ Z) (hH Z)
  have hQs : ∀ Z (t : ℝ), IsSelfAdjoint (Q Z t) := fun Z ↦
    interlaced_mem hτ M β (H Z) (S := {X | IsSelfAdjoint X})
      (fun X (hX : IsSelfAdjoint X) ↦ hX.map β) (hHs Z)
  -- the generators of the whole system
  have hsum : ⇑(interlaced hτ M β (totalOn Λ H)) = fun t ↦ ∑ Z ∈ Λ.powerset, Q Z t :=
    funext fun t ↦ by
      change (β ^ _) (totalOn Λ H t) = _
      rw [PeriodicDrive.totalOn_apply, map_sum]
      rfl
  have hsum' : ⇑(totalOn Λ H) = fun t ↦ ∑ Z ∈ Λ.powerset, H Z t :=
    funext fun t ↦ PeriodicDrive.totalOn_apply _ _ _
  obtain ⟨W, hW⟩ := exists_isEvolution (interlaced hτ M β (totalOn Λ H)).aestronglyMeasurable
    (interlaced hτ M β (totalOn Λ H)).norm_apply_le
  have h1 := iterate_step_eq hτ hM (β := β) (h := totalOn Λ H) (U := U) (W := W) (fun t ↦ by
      rw [PeriodicDrive.totalOn_apply, map_sum]
      exact sum_congr rfl fun Z _ ↦ hper Z t) (fun t ↦ by
      rw [PeriodicDrive.totalOn_apply]
      exact isSelfAdjoint_sum _ fun Z _ ↦ hHs Z t)
    (by rwa [hsum']) hW K k
  have h2 : (β ^ k) K = K := by
    clear h1
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      exact (congrArg β ih).trans hKβ
  rw [h1, h2]
  have hsc : protectionScale Q κ₀ κ' ≤ protectionScale H κ₀ κ' := by
    have := sub_pos.mpr h
    rw [protectionScale, protectionScale]
    gcongr
  have h3 := PeriodicDrive.norm_conj_sub_le_protectionScale hT hcl hκ' h hQf hQm hQs (β := β)
    (τ := τ) (fun Z t ↦ interlaced_add hτ β (H Z) hM (hper Z) t) hn hR
    ((mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg n)).trans hν) (P := P) (fun Z hZ ↦ by
      rw [← norm_le_zero_iff]
      exact (hQn Z).trans (by rw [hP Z hZ, norm_zero])) hPu hS hSΛ hK hsep
    (by rwa [← hsum]) (k * τ)
  rw [abs_of_nonneg (by positivity : 0 ≤ k * τ)] at h3
  exact h3.trans (by gcongr)

end Step

/-! ### Product formulas -/

section Stages

variable {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (X : ℕ → Finset V → A)

/-- **The potential of a product formula** `e^{-iτH_{m-1}} ⋯ e^{-iτH_0}` with local
`H_j = Σ_Z X_j(Z)`: the piecewise constant drive with the values `m X_j(Z)`. -/
noncomputable def stagesPot (Z : Finset V) : PeriodicFunction τ A := stages hτ m fun j ↦ X j Z

variable {m X}

omit [DecidableEq V] in
theorem norm_stagesPot_le (hm : 0 < m) {b : Finset V → ℝ} (hb : ∀ j < m, ∀ Z, m * ‖X j Z‖ ≤ b Z)
    (Z : Finset V) : ‖stagesPot hτ m X Z‖ ≤ b Z :=
  norm_le ((by positivity : 0 ≤ m * ‖X 0 Z‖).trans (hb 0 hm Z)) fun t ↦ by
    obtain ⟨j, hj, h⟩ := exists_stages_eq hτ (fun j ↦ X j Z) hm t
    rw [stagesPot, h, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
    exact hb j hj Z

omit [DecidableEq V] in
theorem stagesPot_mem (hm : 0 < m) {S : Submodule ℂ A} {Z : Finset V} (hX : ∀ j < m, X j Z ∈ S)
    (t : ℝ) : stagesPot hτ m X Z t ∈ S := by
  obtain ⟨j, hj, h⟩ := exists_stages_eq hτ (fun j ↦ X j Z) hm t
  rw [stagesPot, h, ← Complex.coe_smul]
  exact S.smul_mem _ (hX j hj)

omit [DecidableEq V] in
theorem isSelfAdjoint_stagesPot (hm : 0 < m) {Z : Finset V} (hX : ∀ j < m, IsSelfAdjoint (X j Z))
    (t : ℝ) : IsSelfAdjoint (stagesPot hτ m X Z t) := by
  obtain ⟨j, hj, h⟩ := exists_stages_eq hτ (fun j ↦ X j Z) hm t
  rw [stagesPot, h]
  exact (IsSelfAdjoint.all (m : ℝ)).smul (hX j hj)

omit [DecidableEq V] in
/-- The evolution of the drive over the time `τ` is the product formula. -/
theorem exists_isEvolution_stagesPot (hm : 0 < m) (Λ : Finset V)
    (hX : ∀ j < m, ∀ Z, IsSelfAdjoint (X j Z)) :
    ∃ U : ℝ → A, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, stagesPot hτ m X Z t) U ∧
      U τ = stepProd (fun j ↦ exp ((-τ) • (Complex.I • totalOn Λ (X j)))) m := by
  set F := stages hτ m fun j ↦ totalOn Λ (X j) with hF
  have h1 : (fun t ↦ ∑ Z ∈ Λ.powerset, stagesPot hτ m X Z t) = F := funext fun t ↦
    (smul_sum (r := (m : ℝ))).symm
  obtain ⟨U, hU⟩ := exists_isEvolution F.aestronglyMeasurable F.norm_apply_le
  refine ⟨U, by rwa [h1], ?_⟩
  have h2 := hU.stages_apply hτ (fun j ↦ totalOn Λ (X j))
    (fun j hj ↦ isSelfAdjoint_sum _ fun Z _ ↦ hX j hj Z) le_rfl
  rwa [mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)] at h2

end Stages

/-! ### Commuting charges at the sites -/

section Rotation

open LGT

variable {G : V → A} (hG : ∀ v, IsSelfAdjoint (G v)) (hint : ∀ v, HasIntegerSpectrum (G v))
  (hcomm : ∀ u v, Commute (G u) (G v)) (a : V → ℤ) {M : ℕ}

include hG in
omit [DecidableEq V] in
theorem chargeRotation_mem_unitary (M : ℕ) (Λ : Finset V) :
    chargeRotation G a M Λ ∈ unitary A :=
  PeriodicAverage.exp_smul_I_smul_mem_unitary (isSelfAdjoint_charge_sum hG a Λ) _

include hG hint hcomm in
omit [DecidableEq V] in
/-- The rotation has the period `M`. -/
theorem chargeRotation_pow_eq_one (hM : 0 < M) (Λ : Finset V) : chargeRotation G a M Λ ^ M = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set N := ∑ u ∈ Λ, (a u : ℝ) • G u with hN
  have h1 : exp ((2 * Real.pi) • (Complex.I • N)) = 1 :=
    exp_two_pi_sum_eq_one Λ G a hcomm fun v ↦ (hint v).exp_eq_one (hG v)
  have h2 : M • ((-(2 * Real.pi / M)) • (Complex.I • N)) = -((2 * Real.pi) • (Complex.I • N)) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_neg, mul_div_cancel₀ _ hM', neg_smul]
  rw [chargeRotation, ← exp_nsmul, ← hN, h2]
  have h3 := exp_add_of_commute (Commute.refl ((2 * Real.pi) • (Complex.I • N))).neg_right
  rw [add_neg_cancel, exp_zero, h1, one_mul] at h3
  exact h3.symm

omit [DecidableEq V] in
theorem _root_.ManyBody.LocalNet.commute_of_mem_closure (𝔄 : LocalNet ℂ V A)
    (hmem : ∀ v, G v ∈ 𝔄.region {v}) {Z : Finset V} {X : A} (hX : X ∈ 𝔄.closure.region Z) (u : V)
    (hu : u ∉ Z) : Commute X (G u) :=
  𝔄.closure.commute_of_disjoint (by simpa using hu) hX (𝔄.region_le_closure _ (hmem u))

omit [DecidableEq V] in
/-- The conjugation `X ↦ R* X R` by the rotation is the flow of the sum of the charges. -/
theorem star_chargeRotation_mul_mul (hG : ∀ v, IsSelfAdjoint (G v)) (M : ℕ) (Λ : Finset V) (X : A) :
    star (chargeRotation G a M Λ) * X * chargeRotation G a M Λ =
      PeriodicAverage.flow (∑ u ∈ Λ, (a u : ℝ) • G u) (2 * Real.pi / M) X := by
  rw [PeriodicAverage.flow, chargeRotation, star_exp, star_smul, star_smul,
    (isSelfAdjoint_charge_sum hG a Λ).star_eq, star_trivial, Complex.star_def, Complex.conj_I,
    neg_smul, neg_smul, smul_neg, neg_neg]

include hcomm in
/-- **The rotation acts on a region by the charges in the region**: if `X` commutes with `G_u` for
`u ∉ Z`, `Z ⊆ Λ`, then `R_Λ* X R_Λ = R_Z* X R_Z`. -/
theorem star_chargeRotation_mul_mul_eq (hG : ∀ v, IsSelfAdjoint (G v)) (M : ℕ) {Z Λ : Finset V}
    {X : A} (hX : ∀ u ∉ Z, Commute X (G u)) :
    star (chargeRotation G a M Λ) * X * chargeRotation G a M Λ =
      star (chargeRotation G a M (Λ ∩ Z)) * X * chargeRotation G a M (Λ ∩ Z) := by
  rw [star_chargeRotation_mul_mul a hG, star_chargeRotation_mul_mul a hG,
    ← sum_inter_add_sum_sdiff Λ Z]
  refine PeriodicAverage.flow_generator_add _ (Commute.sum_left _ _ _ fun u _ ↦
    Commute.sum_right _ _ _ fun w _ ↦ ((hcomm u w).smul_left _).smul_right _) ?_
  exact Commute.sum_right _ _ _ fun u hu ↦ (hX u (mem_sdiff.mp hu).2).smul_right _

variable (hmem : ∀ v, G v ∈ 𝔄.region {v})

include hcomm hmem in
omit [DecidableEq V] in
/-- The conjugation by the rotation preserves the closed local algebras. -/
theorem star_chargeRotation_mul_mul_mem (hG : ∀ v, IsSelfAdjoint (G v)) (M : ℕ) {Z : Finset V}
    (Λ : Finset V) {X : A} (hX : X ∈ 𝔄.closure.region Z) :
    star (chargeRotation G a M Λ) * X * chargeRotation G a M Λ ∈ 𝔄.closure.region Z := by
  classical
  rw [star_chargeRotation_mul_mul_eq hcomm a hG M (𝔄.commute_of_mem_closure hmem hX),
    star_chargeRotation_mul_mul a hG]
  refine PeriodicAverage.flow_mem _ (𝔄.isClosed_closure Z) (sum_mem fun u hu ↦ ?_) hX
  rw [← Complex.coe_smul]
  exact (𝔄.closure.region Z).smul_mem (𝔄.closure.mono
    (singleton_subset_iff.mpr (mem_inter.mp hu).2) (𝔄.region_le_closure _ (hmem u))) _

include hcomm hmem hint in
omit [DecidableEq V] in
/-- **An operator on a region that is invariant under the rotation commutes with the charges that
the rotation separates on this region.** -/
theorem commute_of_star_chargeRotation_mul_mul_eq (hG : ∀ v, IsSelfAdjoint (G v)) {a : V → ℤ}
    (hM : 0 < M) {Z Λ : Finset V} (hZ : Z ⊆ Λ) {X : A} (hX : X ∈ 𝔄.closure.region Z)
    (h : star (chargeRotation G a M Λ) * X * chargeRotation G a M Λ = X) {v : V}
    (hsep : v ∈ Z → SeparatesMod G a M Z v) : Commute X (G v) := by
  classical
  by_cases hvZ : v ∈ Z
  · refine commute_of_commute_chargeRotation hG hcomm hint hM hvZ (hsep hvZ) ?_
    rw [star_chargeRotation_mul_mul_eq hcomm a hG M (𝔄.commute_of_mem_closure hmem hX),
      inter_eq_right.mpr hZ] at h
    have h2 := chargeRotation_mem_unitary hG a M Z
    calc X * chargeRotation G a M Z = chargeRotation G a M Z *
          (star (chargeRotation G a M Z) * X * chargeRotation G a M Z) := by
          rw [← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp h2).2, one_mul]
      _ = _ := by rw [h]
  · exact 𝔄.commute_of_mem_closure hmem hX v hvZ

variable {τ : ℝ} (hτ : 0 < τ)
  {H : Finset V → PeriodicFunction τ A} {κ₀ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ₀)
  (hHf : HasFiniteNorm κ₀ H) (hH : ∀ Z (t : ℝ), H Z t ∈ 𝔄.region Z)
  (hHs : ∀ Z (t : ℝ), IsSelfAdjoint (H Z t)) (hM : 0 < M)
  {n R : ℕ} (hn : 0 < n) (hR : n * Real.log 2 ≤ κ' * (R + 1))
  (hν : n * protectionScale H κ₀ κ' ≤ 2 * Real.pi / (M * τ))
  {P : Finset V → Prop} (hP : SupportedOn P H)
  (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂))
  {Λ S₀ : Finset V} (hS : S₀.Nonempty) (hSΛ : S₀ ⊆ Λ) {K : A} (hK : K ∈ 𝔄.region S₀)
  (hKG : ∀ X, (∀ v ∈ S₀, Commute X (G v)) → Commute X K) {a}
  (hsep : ∀ Z ⊆ Λ, P Z → #Z ≤ R → ∀ v ∈ S₀, v ∈ Z → SeparatesMod G a M Z v)
  {U : ℝ → A} (hU : IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) U)
include hG hint hmem hτ hκ' h hHf hH hHs hM hn hR hν hP hPu hS hSΛ hK hKG hsep hU

omit hcomm in
/-- **Commuting charges are conserved for exponentially long times by one repeated rotation.** Let
`G_v` be self-adjoint operators at the sites with integer spectra, and `R` the rotation
`e^{-(2πi / M) Σ_{v ∈ Λ} a_v G_v}`. Let the integers `a` separate the values of `G_v`, `v ∈ S₀`,
modulo `M` on the regions of the class `P` with at most `R₀` sites that contain `v`. For `n ≥ 1`,
`n λ₁ ≤ ν = 2 π / (M τ)` and `n ln 2 ≤ κ' (R₀ + 1)`, every `K ∈ 𝔄(S₀)` that commutes with all
operators commuting with the `G_v`, `v ∈ S₀`, satisfies for `k` steps of the evolution `U` of
`H(t)`, each followed by `R`,
`‖(R U(τ))^{-k} K (R U(τ))^k - K‖`
`≤ 2 ‖K‖ ((λ₁ / ν) e^{(κ₀ - κ') |S₀|} + 5 k τ |S₀| 2^{-n} ‖H‖_{κ₀})`. -/
theorem norm_conj_rotation_pow_sub_le (k : ℕ) :
    ‖star ((chargeRotation G a M Λ * U τ) ^ k) * K * (chargeRotation G a M Λ * U τ) ^ k - K‖ ≤
      2 * ‖K‖ * (protectionScale H κ₀ κ' / (2 * Real.pi / (M * τ)) *
          Real.exp ((κ₀ - κ') * #S₀) +
        5 * (k * τ) * #S₀ * (1 / 2) ^ n * localNorm κ₀ H) := by
  have hcomm : ∀ u v, Commute (G u) (G v) := fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv
    · exact Commute.refl _
    · exact 𝔄.commute_of_disjoint (by simpa using huv) (hmem u) (hmem v)
  set W := chargeRotation G a M Λ with hW
  have hWu : W ∈ unitary A := chargeRotation_mem_unitary hG a M Λ
  set β : A →⋆ₐ[ℂ] A :=
    (Unitary.conjStarAlgAut ℂ A ⟨star W, Unitary.star_mem hWu⟩).toStarAlgHom with hβ
  have hβX : ∀ X, β X = star W * X * W := fun X ↦ by
    change star W * X * star (star W) = _
    rw [star_star]
  have hβk : ∀ (k : ℕ) X, (β ^ k) X = star (W ^ k) * X * W ^ k := fun k X ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, star_one, one_mul, mul_one]
      rfl
    | succ k ih =>
      have h1 : (β ^ (k + 1)) X = β ((β ^ k) X) := by rw [pow_succ']; rfl
      rw [h1, ih, hβX, pow_succ, star_mul]
      simp only [mul_assoc]
  have hWK : Commute W K := hKG W fun v _ ↦ by
    have h1 : Commute (∑ u ∈ Λ, (a u : ℝ) • G u) (G v) :=
      Commute.sum_left _ _ _ fun u _ ↦ (hcomm u v).smul_left _
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact Commute.exp_left ((h1.smul_left _).smul_left _)
  have h1 := norm_iterate_step_sub_le hτ 𝔄.isClosed_closure hκ' h hHf
    (fun Z t ↦ 𝔄.region_le_closure Z (hH Z t)) hHs hM (β := β) (fun Z X hX ↦ by
      rw [hβX]
      exact star_chargeRotation_mul_mul_mem hcomm a hmem hG M Λ hX)
    (fun Z t ↦ by
      rw [hβk, hW, chargeRotation_pow_eq_one hG hint hcomm a hM, star_one, one_mul, mul_one])
    hn hR hP hPu hS hSΛ (𝔄.region_le_closure _ hK) (by
      rw [hβX, mul_assoc, ← hWK.eq, ← mul_assoc, (Unitary.mem_iff.mp hWu).1, one_mul])
    (fun Z hZΛ hPZ _ hZR X hX hXβ ↦ hKG X fun v hv ↦ by
      rw [hβX] at hXβ
      exact commute_of_star_chargeRotation_mul_mul_eq hint hcomm hmem hG hM hZΛ hX hXβ
        (hsep Z hZΛ hPZ hZR v hv)) hν hU k
  have h2 : (fun X ↦ star (U τ) * β X * U τ)^[k] K =
      star ((W * U τ) ^ k) * K * (W * U τ) ^ k := by
    clear h1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hβX, pow_succ, star_mul, star_mul]
      simp only [mul_assoc]
  rwa [h2] at h1

end Rotation

end ManyBody
