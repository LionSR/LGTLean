/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.InterlacedProtection
import LGTLean.Reduction.GaussPenaltyColouring

/-!
# Exponentially long protection of the Gauss laws by one repeated rotation

A digital simulation of a lattice gauge theory repeats a step `𝒰` of the Hamiltonian
`H₀ + Σ_j W_j`, where the terms `W_j` break the Gauss laws `G_v`. After every step the same
transformation acts, a rotation at every vertex,
```
R = Π_v e^{-(2 π i / M) a_v G_v} ,
```
with integers `a_v`: the circuit is `(R 𝒰)^k`. The Hamiltonian is not changed.

Let every ball of radius `R₀ - 1` in the graph of the interactions have at most `N` vertices, and
let the values of each `G_v` lie in an interval of length less than `m`. There are integers
`1 ≤ a_v ≤ m^{N - 1}` such that, with `M = m^N` and the time `t = k τ` of `k` steps,
```
‖(R 𝒰)^{-k} G_v (R 𝒰)^k - G_v‖ ≤ 2 ‖G_v‖ ((M τ λ₁ / 2 π) e^{κ₀ - κ'} + 10 J t e^{-κ' (R₀ + 1)})
```
if `κ' (R₀ + 1) λ₁ M τ ≤ 2 π ln 2` (`LGT.IsGaussFamily.exists_rotation_protection`). Here `J` is
the strength of the Hamiltonian at a vertex and `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. The number of
vertices of the lattice does not enter: neither `M`, nor the angles, nor the length of the step
depend on it. The time of protection is `(10 J)⁻¹ e^{κ' (R₀ + 1)}`, exponential in the size `R₀` of
the regions on which the rotation separates the Gauss laws; the step has to be shorter than a
constant times `1 / (J R₀ m^N)`.

**The step** may be `e^{-iτH}` or a product formula: for
`𝒰 = e^{-iτ X_{p-1}} ⋯ e^{-iτ X_0}`, `X_j = Σ_i w_j(i) h_i`, with `p |w_j(i)| ≤ ω`, the constant `J`
is multiplied by `ω`. The case `p = 1`, `w = 1` is `e^{-iτH}`; the first-order formula with `p`
stages has `ω = p`. The bound contains the error of the product formula: the theorem compares the
Gauss law after the circuit with the Gauss law, not the circuit with the evolution of `H`.

**Comparison with the linear penalty** `λ Σ_v a_v G_v`
(`LGT.IsGaussFamily.exists_linear_protection`): the bound is the same with `λ = 2 π / (M τ)`. The
rotation needs no additional Hamiltonian, but a step `τ` that is shorter by the factor `M`.
**Comparison with schedules** with the bounds of first order in `τ`
(`LGTLean.Net.ProductFormula.LocalInterlacing`): there the average over the schedule vanishes at the
first order in `τ` and the error grows linearly in time; here the operators that are left at every
order up to `n ≈ κ' (R₀ + 1) / ln 2` conserve the Gauss laws.

**Restriction.** The operators `G_v` commute, have integer spectra, and one unitary is repeated. For
a finite gauge group, abelian or not, `G_v = 1 - P_v` satisfies this, with `P_v` the projection on
the states that are invariant at `v`; then `R` commutes with every gauge-invariant operator but is
not a gauge transformation (`LGTLean.Models.FiniteGroupFermion.GaussRotation`).

Source for the scheme: Tran, Su, Carney and Taylor, arXiv:2006.16248 (`main-arxiv.tex`),
lines 722–850. One repeated transformation is their "uniform" choice `φ_{k,i} = k φ_{1,i}` of the
angles at the sites (line 844), with random `φ_{1,i}`; in a numerical simulation of the Schwinger
model on 4 sites the leakage out of the physical subspace stays bounded for the angles in `U(1)`
(lines 848–849). The source gives no bound; here the angles are the multiples `2 π a_v / M`. The
proof uses the periodic drives of Else, Bauer and Nayak, arXiv:1607.05277.

## Main results

* `LGT.IsGaussFamily.rotation_protection_of_terms` — a rotation that separates the Gauss laws.
* `LGT.IsGaussFamily.exists_rotation_protection` — angles that do not depend on the volume.
* `LGT.GaugeSystem.KogutSusskind.exists_rotation_protection` — a Kogut–Susskind Hamiltonian with
  gauge-breaking terms.
-/

open Finset NormedSpace

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

theorem energyScale_nonneg {J κ₀ κ' : ℝ} (hJ : 0 ≤ J) (h : κ' < κ₀) : 0 ≤ energyScale J κ₀ κ' := by
  have := sub_pos.mpr h
  rw [energyScale]
  positivity

namespace IsGaussFamily

variable {V : Type*} {A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {G : V → A} (hG : IsGaussFamily 𝔄 G)
include hG

/-- **The Gauss laws are conserved for exponentially long times by one repeated gauge
transformation.** Let `h_i` be localized in `T_i`, with `Σ_{i : v ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at
every vertex, and let `𝒰 = e^{-iτX_{p-1}} ⋯ e^{-iτX_0}` with self-adjoint `X_j = Σ_i w_j(i) h_i`,
`p |w_j(i)| ≤ ω`. Let `R = e^{-(2πi / M) Σ_v a_v G_v}` with integers `a` that separate the values of
`G_v`, `v ∈ S₀`, modulo `M` on the regions with at most `R₀` vertices of a class `P` of regions that
contains the `T_i` and the unions of its regions that meet. With
`λ₁ = 60 π e^{-κ'} ω J / (κ₀ - κ')`, `n ≥ 1`, `n λ₁ ≤ 2 π / (M τ)` and `n ln 2 ≤ κ' (R₀ + 1)`, for
every `K` in the region `S₀` that commutes with all operators commuting with the `G_v`, `v ∈ S₀`,
`‖(R 𝒰)^{-k} K (R 𝒰)^k - K‖ ≤ 2 ‖K‖ ((M τ λ₁ / 2 π) e^{(κ₀ - κ') |S₀|} + 5 k τ |S₀| 2^{-n} ω J)`. -/
theorem rotation_protection_of_terms {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A}
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) {p : ℕ} (hp : 0 < p) {w : ℕ → ι → ℝ} {ω : ℝ} (hω : 0 ≤ ω)
    (hw : ∀ j < p, ∀ i, p * |w j i| ≤ ω)
    (hs : ∀ j < p, star (gather T fun i ↦ w j i • h i) = gather T fun i ↦ w j i • h i)
    {κ₀ κ' J τ : ℝ} {n R M : ℕ} (hτ : 0 < τ) (hM : 0 < M) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
    (hn : 0 < n) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hν : n * energyScale (ω * J) κ₀ κ' ≤ 2 * Real.pi / (M * τ))
    (hR : n * Real.log 2 ≤ κ' * (R + 1)) {P : Finset V → Prop} (hP : ∀ i, P (T i))
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {a : V → ℤ} {S₀ : Finset V}
    (hS : S₀.Nonempty)
    (hsep : ∀ Z, P Z → #Z ≤ R → ∀ v ∈ S₀, v ∈ Z → SeparatesMod G a M Z v) {K : A}
    (hK : K ∈ 𝔄.region S₀) (hKG : ∀ X, (∀ v ∈ S₀, Commute X (G v)) → Commute X K) (k : ℕ) :
    ‖star ((chargeRotation G a M univ *
          stepProd (fun j ↦ exp ((-τ) • (Complex.I • ∑ i, w j i • h i))) p) ^ k) * K *
        (chargeRotation G a M univ *
          stepProd (fun j ↦ exp ((-τ) • (Complex.I • ∑ i, w j i • h i))) p) ^ k - K‖ ≤
      2 * ‖K‖ * (energyScale (ω * J) κ₀ κ' / (2 * Real.pi / (M * τ)) *
          Real.exp ((κ₀ - κ') * #S₀) +
        5 * (k * τ) * #S₀ * (1 / 2) ^ n * (ω * J)) := by
  have hν0 : 0 < 2 * Real.pi / (M * τ) := by positivity
  set X : ℕ → Finset V → A := fun j ↦ gather T fun i ↦ w j i • h i with hX
  -- the norm of the piecewise constant drive
  have h1 : ∀ Z, ‖stagesPot hτ p X Z‖ ≤ ‖gather T (fun i ↦ ω * ‖h i‖) Z‖ :=
    norm_stagesPot_le hτ hp fun j hj Z ↦ by
      rw [gather, Real.norm_of_nonneg (sum_nonneg fun i _ ↦ by positivity)]
      calc p * ‖X j Z‖ ≤ p * ∑ i with T i = Z, |w j i| * ‖h i‖ := by
            gcongr
            exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ norm_smul _ _)
        _ = ∑ i with T i = Z, p * |w j i| * ‖h i‖ := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
        _ ≤ _ := sum_le_sum fun i _ ↦ by gcongr; exact hw j hj i
  have h2 : localNorm κ₀ (gather T fun i ↦ ω * ‖h i‖) ≤ ω * J :=
    localNorm_gather_le (by positivity) fun x ↦ by
      calc _ = ω * ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              ring
        _ ≤ _ := by gcongr; exact hJ x
  obtain ⟨h3, h4⟩ := finite_and_localNorm_le (.of_finite κ₀ (gather T fun i ↦ ω * ‖h i‖) _) h1
  have h5 := h4.trans h2
  have h6 : protectionScale (stagesPot hτ p X) κ₀ κ' ≤
      energyScale (ω * J) κ₀ κ' := energyScale_mono h5 hκ
  obtain ⟨U, hU, hUτ⟩ := exists_isEvolution_stagesPot (X := X) hτ hp univ fun j hj Z ↦
    congrFun (hs j hj) Z
  have h7 : (fun j ↦ exp ((-τ) • (Complex.I • totalOn univ (X j)))) =
      fun j ↦ exp ((-τ) • (Complex.I • ∑ i, w j i • h i)) := funext fun j ↦ by
    rw [totalOn_univ, hX, total_gather]
  rw [h7] at hUτ
  have h8 := norm_conj_rotation_pow_sub_le hG.isSelfAdjoint hG.hasIntegerSpectrum hG.mem_region hτ
    hκ' hκ h3 (fun Z t ↦ stagesPot_mem hτ hp (S := Subalgebra.toSubmodule (𝔄.region Z))
      (fun j _ ↦ isLocal_gather (fun i ↦ by
        rw [← Complex.coe_smul]
        exact (𝔄.region (T i)).smul_mem (hh i) _) Z) t)
    (fun Z t ↦ isSelfAdjoint_stagesPot hτ hp (fun j hj ↦ congrFun (hs j hj) Z) t) hM hn hR
    ((mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)).trans hν) (P := P) (fun Z hZ ↦ by
      rw [← norm_le_zero_iff]
      refine (h1 Z).trans_eq ?_
      rw [supportedOn_gather hP _ Z hZ, norm_zero]) hPu hS (subset_univ S₀) hK hKG
    (fun Z _ ↦ hsep Z) hU k
  rw [hUτ] at h8
  exact h8.trans (by gcongr)

/-- **One gauge transformation, with angles that do not depend on the volume, protects all Gauss
laws for an exponentially long time.** Let every ball of radius `R₀ - 1` of the graph `Γ` have at
most `N` vertices, `R₀ ≥ 1`, and let the values of every `G_u` lie in an interval of length less
than `m`. There are integers `1 ≤ a_v ≤ m^{N - 1}` with the following property. Let the terms `h_i`
be localized in sets `T_i` connected in `Γ`, with `Σ_{i : v ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J`, and let
`𝒰 = e^{-iτX_{p-1}} ⋯ e^{-iτX_0}`, `X_j = Σ_i w_j(i) h_i` self-adjoint, `p |w_j(i)| ≤ ω`. For
`ln 2 / 2 ≤ κ' < κ₀`, `λ₁ = 60 π e^{-κ'} ω J / (κ₀ - κ')` and steps `τ` with
`κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (m^N τ)`, the circuit `(R 𝒰)^k`,
`R = Π_v e^{-(2πi / m^N) a_v G_v}`, satisfies at every vertex and for all `k`
`‖(R 𝒰)^{-k} G_v (R 𝒰)^k - G_v‖`
`≤ 2 ‖G_v‖ ((m^N τ λ₁ / 2 π) e^{κ₀ - κ'} + 10 k τ ω J e^{-κ' (R₀ + 1)})`. -/
theorem exists_rotation_protection {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u, ∀ μ ∈ spectrum ℝ (G u), ∀ ν ∈ spectrum ℝ (G u), |μ - ν| < m)
    (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (m : ℤ) ^ (N - 1)) ∧
      ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {p : ℕ} {w : ℕ → ι → ℝ}
        {κ₀ κ' ω J τ : ℝ}, (∀ i, h i ∈ 𝔄.region (T i)) → (∀ i, IsConnectedIn Γ (T i)) → 0 < p →
        0 ≤ ω → (∀ j < p, ∀ i, p * |w j i| ≤ ω) →
        (∀ j < p, star (gather T fun i ↦ w j i • h i) = gather T fun i ↦ w j i • h i) →
        0 < τ → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale (ω * J) κ₀ κ' ≤ 2 * Real.pi / ((m ^ N : ℕ) * τ) →
        ∀ (v : V) (k : ℕ),
        ‖star ((chargeRotation G a (m ^ N) univ *
              stepProd (fun j ↦ exp ((-τ) • (Complex.I • ∑ i, w j i • h i))) p) ^ k) * G v *
            (chargeRotation G a (m ^ N) univ *
              stepProd (fun j ↦ exp ((-τ) • (Complex.I • ∑ i, w j i • h i))) p) ^ k - G v‖ ≤
          2 * ‖G v‖ * (energyScale (ω * J) κ₀ κ' / (2 * Real.pi / ((m ^ N : ℕ) * τ)) *
              Real.exp (κ₀ - κ') +
            10 * (k * τ) * (ω * J) * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨a, ha, hsep⟩ := exists_separatesMod hm1 hm Γ hN
  refine ⟨a, ha, fun {ι _ T h p w κ₀ κ' ω J τ} hh hT hp hω hw hs hτ hκ' hκ hJ0 hJ hν v k ↦ ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ0 : 0 ≤ κ' := by linarith
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h3 : 1 ≤ κ' * (R + 1) / Real.log 2 := by
    rw [one_le_div h2]
    nlinarith
  have hE : 0 ≤ energyScale (ω * J) κ₀ κ' := energyScale_nonneg (by positivity) hκ
  have h4 := hG.rotation_protection_of_terms hh hp hω hw hs hτ (pow_pos hm1 N) hκ0 hκ
    (Nat.floor_pos.mpr h3) hJ0 hJ
    ((mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans h3)) hE).trans hν)
    ((le_div_iff₀ h2).mp (Nat.floor_le (zero_le_one.trans h3))) (P := IsConnectedIn Γ) hT
    (fun _ _ h1 h2 h ↦ h1.union h2 h) (singleton_nonempty v)
    (fun Z hZ hZR u _ hu ↦ hsep Z u hZ hu hZR) (hG.mem_region v)
    (fun X hX ↦ hX v (mem_singleton_self v)) k
  rw [card_singleton, Nat.cast_one, mul_one, mul_one] at h4
  refine h4.trans ?_
  have h5 := LocalSplitting.half_pow_floor_le (κ' * (R + 1) / Real.log 2)
  rw [mul_div_cancel₀ _ h2.ne'] at h5
  have h6 : 5 * (k * τ) * (1 / 2) ^ ⌊κ' * (R + 1) / Real.log 2⌋₊ * (ω * J) ≤
      10 * (k * τ) * (ω * J) * Real.exp (-(κ' * (R + 1))) := by
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 5 * (k * τ) * (ω * J))
    linarith
  gcongr

end IsGaussFamily

namespace GaugeSystem.KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  [Fintype V] {P H : Type*} [Fintype P] [Fintype H] [Fintype E]
  {K : S.KogutSusskind P H} {h : E ⊕ V ⊕ P ⊕ H → 𝒜} {J : Type*} [Fintype J]
  {T : J → Finset V} {W : J → 𝒜} (B : K.TermBounds h T W)

include B in
/-- **The Gauss laws of a digital simulation of a lattice gauge theory are protected for an
exponentially long time by one gauge transformation after every step.** Let `Γ` be a graph on the
vertices in which the supports of the terms of the Kogut–Susskind Hamiltonian `H₀ = Σ_i h_i` and of
the gauge-breaking terms `W_j` are connected, and whose balls of radius `R₀ - 1` have at most `N`
vertices. There are integers `1 ≤ a_v ≤ m^{N - 1}` such that, for `ln 2 / 2 ≤ κ' < κ₀`,
`λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')` and `κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (m^N τ)`, the circuit
`(R e^{-iτ(H₀ + Σ_j W_j)})^k` with `R = Π_v e^{-(2πi / m^N) a_v Q_v}` changes `Q_v` by at most
`2 ‖Q_v‖ ((m^N τ λ₁ / 2 π) e^{κ₀ - κ'} + 10 k τ J(κ₀) e^{-κ' (R₀ + 1)})`,
at every vertex and for every number `k` of steps. -/
theorem exists_rotation_protection (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜}
    (hQ : S.IsGaussLaw τ Q) (hsa : ∀ v, IsSelfAdjoint (Q v))
    (hint : ∀ v, HasIntegerSpectrum (Q v)) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u, ∀ μ ∈ spectrum ℝ (Q u), ∀ ν ∈ spectrum ℝ (Q u), |μ - ν| < m)
    (hs : star (gather K.vertexSupport h) = gather K.vertexSupport h)
    (hW : ∀ j, IsSelfAdjoint (W j))
    (hh : ∀ i, h i ∈ (S.vertexNet hτ hQ).region (K.vertexSupport i))
    (hWT : ∀ j, W j ∈ (S.vertexNet hτ hQ).region (T j)) (Γ : SimpleGraph V)
    (hΓ : ∀ i, IsConnectedIn Γ (K.vertexSupport i)) (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ}
    (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (m : ℤ) ^ (N - 1)) ∧
      ∀ {κ₀ κ' ε : ℝ}, 0 < ε → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (B.strength κ₀) κ₀ κ' ≤
          2 * Real.pi / ((m ^ N : ℕ) * ε) → ∀ (v : V) (k : ℕ),
        ‖star ((chargeRotation Q a (m ^ N) univ *
              exp ((-ε) • (Complex.I • (∑ i, h i + ∑ j, W j)))) ^ k) * Q v *
            (chargeRotation Q a (m ^ N) univ *
              exp ((-ε) • (Complex.I • (∑ i, h i + ∑ j, W j)))) ^ k - Q v‖ ≤
          2 * ‖Q v‖ * (energyScale (B.strength κ₀) κ₀ κ' /
              (2 * Real.pi / ((m ^ N : ℕ) * ε)) * Real.exp (κ₀ - κ') +
            10 * (k * ε) * B.strength κ₀ * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨a, ha, h1⟩ :=
    (hQ.isGaussFamily hτ hsa hint).exists_rotation_protection hm1 hm Γ hR hN
  refine ⟨a, ha, fun {κ₀ κ' ε} hε hκ' hκ hν v k ↦ ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 := h1 (h := Sum.elim h W) (T := Sum.elim K.vertexSupport T) (p := 1) (w := fun _ _ ↦ 1)
    (ω := 1) (by rintro (i | j); exacts [hh i, hWT j]) (by rintro (i | j); exacts [hΓ i, hΓT j])
    one_pos zero_le_one (by simp)
    (fun _ _ ↦ by simpa only [one_smul] using star_gather_sumElim (T := T) hs hW) hε hκ' hκ
    (B.strength_nonneg κ₀) (B.siteStrength_le (by linarith)) (by rwa [one_mul]) v k
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_smul, one_mul, stepProd_succ,
    stepProd_zero, mul_one] using h3

end GaugeSystem.KogutSusskind

end LGT
